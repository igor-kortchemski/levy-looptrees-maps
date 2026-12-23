module

public import LevyMaps.Proofs.Levy.WeightedLimit
public import LevyMaps.Proofs.Looptree.StoppedCodes
public import LevyMaps.Proofs.Theorem62.CodesConverge
public import LevyMaps.Proofs.Labels.Measurability
public import LevyMaps.Proofs.Levy.NoNegJump
public import BGW.Skorokhod.MeasurableJumps
public import BGW.Skorokhod.RestrictContinuity
public import BGW.Skorokhod.MeasurableMaps
public import BGW.Probability.WeakConvergence
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Order.LiminfLimsup

/-!
# Transfer of the convergence of the codes by densities on prefixes
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory BGW.Skorokhod
open scoped unitInterval
open scoped ENNReal BoundedContinuousFunction

private lemma continuousAt_of_leftLim_eq {T : ℝ} (f : D T ℝ) {t : Set.Icc (0 : ℝ) T}
    (h : Function.leftLim f t = f t) : ContinuousAt f t := by
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, (isCadlag f).isRightContinuous t⟩
  have hlim := (isCadlag f).tendsto_nhdsLT_leftLim t
  rw [h] at hlim
  exact hlim

/-- Stopping at an interior time is Borel measurable on the Skorokhod space. -/
private lemma measurable_stop (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    Measurable (BGW.Skorokhod.stop (T := 1) (E := ℝ) a) := by
  have heq : BGW.Skorokhod.stop (T := 1) (E := ℝ) a =
      BGW.Skorokhod.extendConst (T := 1) (E := ℝ) ha ha1 ∘
        BGW.Skorokhod.restrict (T := 1) (E := ℝ) ha1 := by
    funext f
    exact BGW.Skorokhod.stop_eq_extendConst_restrict ha ha1 f
  rw [heq]
  exact ((BGW.Skorokhod.lipschitzWith_one_extendConst ha ha1).continuous.measurable).comp
    (BGW.Skorokhod.measurable_restrict (T := 1) ha1)

/-- A locally uniform limit of functions is a pointwise limit. -/
private lemma tendsto_of_tendstoLocallyUniformly_apply {α β ι : Type*}
    [TopologicalSpace α] [MetricSpace β] {F : ι → α → β} {f : α → β} {p : Filter ι}
    (h : TendstoLocallyUniformly F f p) (x : α) :
    Tendsto (fun n => F n x) p (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t, ht, hF⟩ := h {p : β × β | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε) x
  filter_upwards [hF] with n hn
  have hx : x ∈ t := mem_of_mem_nhds ht
  have hmem : dist (f x) (F n x) < ε := hn x hx
  simpa [dist_comm] using hmem

/-- There is a time `a ∈ (0,1)` beyond all the given times at which neither `Q'` nor `R'` has a
fixed discontinuity. -/
private lemma exists_good_time {Q' R' : Measure (D 1 ℝ)} [IsProbabilityMeasure Q']
    [IsProbabilityMeasure R'] {q : ℕ} {z : Fin q → I} (hz : ∀ j, (z j : ℝ) < 1) :
    ∃ a : I, 0 < (a : ℝ) ∧ (a : ℝ) < 1 ∧ (∀ j, (z j : ℝ) ≤ (a : ℝ)) ∧
      Q' {f : D 1 ℝ | Function.leftLim f a ≠ f a} = 0 ∧
      R' {f : D 1 ℝ | Function.leftLim f a ≠ f a} = 0 := by
  classical
  let badQ : Set I := {t | Q' {f : D 1 ℝ | Function.leftLim f t ≠ f t} ≠ 0}
  let badR : Set I := {t | R' {f : D 1 ℝ | Function.leftLim f t ≠ f t} ≠ 0}
  have hbadQ : badQ.Countable :=
    countable_setOf_measure_jump_ne_zero (T := 1) (E := ℝ) ⟨Q', inferInstance⟩
  have hbadR : badR.Countable :=
    countable_setOf_measure_jump_ne_zero (T := 1) (E := ℝ) ⟨R', inferInstance⟩
  let bad : Set ℝ := Subtype.val '' (badQ ∪ badR)
  have hbad : bad.Countable := (hbadQ.union hbadR).image Subtype.val
  have hdense : Dense badᶜ := hbad.dense_compl ℝ
  have hM : ∃ M : ℝ, 0 ≤ M ∧ M < 1 ∧ ∀ j, (z j : ℝ) ≤ M := by
    by_cases hq : q = 0
    · refine ⟨0, le_rfl, zero_lt_one, fun j => ?_⟩
      have : IsEmpty (Fin q) := by rw [hq]; infer_instance
      exact (this.false j).elim
    · have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hq⟩, Finset.mem_univ _⟩
      refine ⟨Finset.univ.sup' hne (fun j => (z j : ℝ)), ?_, ?_, ?_⟩
      · rw [Finset.le_sup'_iff]
        exact ⟨hne.choose, Finset.mem_univ _, (z hne.choose).2.1⟩
      · exact (Finset.sup'_lt_iff hne).2 (fun j _ => hz j)
      · intro j
        rw [Finset.le_sup'_iff]
        exact ⟨j, Finset.mem_univ _, le_rfl⟩
  obtain ⟨M, hM0, hM1, hzM⟩ := hM
  obtain ⟨r, hrbad, hrIoo⟩ :=
    hdense.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hM1)
  have hnotbad : r ∉ bad := hrbad
  let a : I := ⟨r, hM0.trans hrIoo.1.le, hrIoo.2.le⟩
  have ha0 : 0 < (a : ℝ) := lt_of_le_of_lt hM0 hrIoo.1
  have ha1 : (a : ℝ) < 1 := hrIoo.2
  have hza : ∀ j, (z j : ℝ) ≤ (a : ℝ) := fun j => (hzM j).trans hrIoo.1.le
  have hanot : a ∉ badQ ∪ badR := by
    intro hmem
    exact hnotbad ⟨a, hmem, rfl⟩
  refine ⟨a, ha0, ha1, hza, ?_, ?_⟩
  · by_contra hne
    exact hanot (Or.inl hne)
  · by_contra hne
    exact hanot (Or.inr hne)

/-- Norm clipping to a ball of radius `R ≥ 1`. -/
private noncomputable def clipNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : ℝ) (y : V) : V :=
  (min 1 (R / max ‖y‖ 1)) • y

private lemma continuous_clipNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (R : ℝ) :
    Continuous (clipNorm (V := V) R) := by
  have h1 : Continuous (fun y : V => max ‖y‖ 1) := continuous_norm.max continuous_const
  have h2 : Continuous (fun y : V => R / max ‖y‖ 1) :=
    continuous_const.div h1 (fun y => by positivity)
  have h3 : Continuous (fun y : V => min 1 (R / max ‖y‖ 1)) := continuous_const.min h2
  exact h3.smul continuous_id

private lemma clipNorm_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : ℝ}
    (hR : 1 ≤ R) {y : V} (hy : ‖y‖ ≤ R) : clipNorm R y = y := by
  have hmax : max ‖y‖ 1 ≤ R := max_le hy hR
  have hpos : 0 < max ‖y‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hge : 1 ≤ R / max ‖y‖ 1 := (one_le_div hpos).mpr hmax
  have hmin : min 1 (R / max ‖y‖ 1) = 1 := min_eq_left hge
  simp [clipNorm, hmin]

private lemma clipNorm_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : ℝ}
    (hR : 1 ≤ R) (y : V) : ‖clipNorm R y‖ ≤ R := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  let c : ℝ := min 1 (R / max ‖y‖ 1)
  have hc0 : 0 ≤ c := le_min zero_le_one (div_nonneg hR0 (le_trans zero_le_one (le_max_right _ _)))
  have hc : c ≤ R / max ‖y‖ 1 := min_le_right _ _
  have hnorm : ‖clipNorm R y‖ = c * ‖y‖ := by
    rw [clipNorm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
  rw [hnorm]
  calc c * ‖y‖ ≤ (R / max ‖y‖ 1) * ‖y‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ ≤ R := by
      by_cases h : ‖y‖ ≤ 1
      · have hmax : max ‖y‖ 1 = 1 := max_eq_right h
        rw [hmax, div_one]
        exact mul_le_of_le_one_right hR0 h
      · have hmax : max ‖y‖ 1 = ‖y‖ := max_eq_left (le_of_not_ge h)
        rw [hmax]
        have hypos : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one (le_of_not_ge h)
        rw [div_mul_cancel₀ _ hypos.ne']

/-- A measurable function with values in a normed space can be approximated in measure by a bounded
continuous function. -/
private lemma exists_boundedContinuous_measure_sub_lt
    {α V : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    {ν : Measure α} [IsProbabilityMeasure ν]
    {g : α → V} (hg : AEMeasurable g ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : α →ᵇ V, ν {x | ε < ‖g x - h x‖} ≤ ENNReal.ofReal ε := by
  classical
  let g' : α → V := hg.mk g
  have hg'_meas : Measurable g' := hg.measurable_mk
  have hg'_ae : g =ᵐ[ν] g' := hg.ae_eq_mk
  have hmeas_le : ∀ k : ℕ, MeasurableSet {x : α | ‖g' x‖ ≤ (k : ℝ)} := fun k =>
    isClosed_Iic.measurableSet.preimage (hg'_meas.norm)
  have hmono : Monotone (fun k : ℕ => {x : α | ‖g' x‖ ≤ (k : ℝ)}) := by
    intro a b hab x hx
    change ‖g' x‖ ≤ (a : ℝ) at hx
    change ‖g' x‖ ≤ (b : ℝ)
    exact hx.trans (by exact_mod_cast hab)
  have hunion : (⋃ k : ℕ, {x : α | ‖g' x‖ ≤ (k : ℝ)}) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨Nat.ceil ‖g' x‖, Nat.le_ceil ‖g' x‖⟩
  have htend_enn : Tendsto (fun k : ℕ => ν {x : α | ‖g' x‖ ≤ (k : ℝ)}) atTop
      (𝓝 (1 : ℝ≥0∞)) := by
    have h := tendsto_measure_iUnion_atTop (μ := ν) hmono
    rwa [hunion, measure_univ] at h
  have htend_real : Tendsto (fun k : ℕ => (ν {x : α | ‖g' x‖ ≤ (k : ℝ)}).toReal) atTop
      (𝓝 (1 : ℝ)) := by
    have h := (ENNReal.continuousAt_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).tendsto.comp htend_enn
    simpa [Function.comp_def] using h
  have hev : ∀ᶠ k : ℕ in atTop, (ν {x : α | ‖g' x‖ ≤ (k : ℝ)}).toReal > 1 - ε / 2 := by
    rw [Metric.tendsto_nhds] at htend_real
    have h := htend_real (ε / 2) (by positivity)
    filter_upwards [h] with k hk
    rw [Real.dist_eq, abs_lt] at hk
    linarith [hk.1]
  obtain ⟨k, hk⟩ := hev.exists
  let R : ℝ := max (k : ℝ) 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  have hRk : (k : ℝ) ≤ R := le_max_left _ _
  have htrunc_real : ν.real {x : α | R < ‖g' x‖} ≤ ε / 2 := by
    have hcompl : {x : α | R < ‖g' x‖} ⊆ {x : α | ‖g' x‖ ≤ (k : ℝ)}ᶜ := by
      intro x hx
      change R < ‖g' x‖ at hx
      change ¬ ‖g' x‖ ≤ (k : ℝ)
      linarith
    have hmeas_k := hmeas_le k
    have hm : ν {x : α | R < ‖g' x‖} ≤ ν {x : α | ‖g' x‖ ≤ (k : ℝ)}ᶜ :=
      measure_mono hcompl
    have hreal_le : ν.real {x : α | R < ‖g' x‖} ≤ ν.real ({x : α | ‖g' x‖ ≤ (k : ℝ)}ᶜ) :=
      ENNReal.toReal_mono (measure_ne_top ν _) hm
    rw [probReal_compl_eq_one_sub hmeas_k] at hreal_le
    have hk' : 1 - ν.real {x : α | ‖g' x‖ ≤ (k : ℝ)} < ε / 2 := by
      have : ν.real {x : α | ‖g' x‖ ≤ (k : ℝ)} =
          (ν {x : α | ‖g' x‖ ≤ (k : ℝ)}).toReal := rfl
      linarith
    linarith
  have htrunc_enn : ν {x : α | R < ‖g' x‖} ≤ ENNReal.ofReal (ε / 2) := by
    calc ν {x : α | R < ‖g' x‖} = ENNReal.ofReal (ν {x : α | R < ‖g' x‖}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
      _ = ENNReal.ofReal (ν.real {x : α | R < ‖g' x‖}) := rfl
      _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal htrunc_real
  let gR : α → V := fun x => clipNorm R (g' x)
  have hgR_meas : Measurable gR := (continuous_clipNorm (V := V) R).measurable.comp hg'_meas
  have hgR_bound : ∀ x, ‖gR x‖ ≤ R := fun x => clipNorm_norm_le hR1 (g' x)
  have hgR_int : Integrable gR ν := by
    refine Integrable.mono' (integrable_const R) hgR_meas.aestronglyMeasurable ?_
    filter_upwards with x
    exact hgR_bound x
  have hηpos : 0 < ε * ε / 2 := by positivity
  obtain ⟨h, hInt, hInt_h⟩ :=
    hgR_int.exists_boundedContinuous_integral_sub_le (μ := ν) hηpos
  refine ⟨h, ?_⟩
  let s : Set α := {x | ε < ‖gR x - h x‖}
  have hs_meas : MeasurableSet s := by
    exact measurableSet_lt measurable_const
      ((hgR_meas.sub h.continuous.measurable).norm)
  have hmarkov : ENNReal.ofReal ε * ν s ≤ ENNReal.ofReal (ε * ε / 2) := by
    calc ENNReal.ofReal ε * ν s = ∫⁻ x in s, ENNReal.ofReal ε ∂ν := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in s, ENNReal.ofReal ‖gR x - h x‖ ∂ν := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hs_meas] with x hx
          exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
      _ ≤ ∫⁻ x, ENNReal.ofReal ‖gR x - h x‖ ∂ν := setLIntegral_le_lintegral s _
      _ = ENNReal.ofReal (∫ x, ‖gR x - h x‖ ∂ν) := by
          exact (ofReal_integral_eq_lintegral_ofReal (f := fun x => ‖gR x - h x‖)
            (hgR_int.sub hInt_h).norm (Eventually.of_forall fun _ => norm_nonneg _)).symm
      _ ≤ ENNReal.ofReal (ε * ε / 2) := ENNReal.ofReal_le_ofReal hInt
  have hs_bound : ν s ≤ ENNReal.ofReal (ε / 2) := by
    have hε_ne0 : ENNReal.ofReal ε ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]
      exact hε
    have hε_ne_top : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← ENNReal.mul_le_mul_iff_left hε_ne0 hε_ne_top]
    calc ν s * ENNReal.ofReal ε ≤ ENNReal.ofReal (ε * ε / 2) := by
          rw [mul_comm]
          exact hmarkov
      _ = ENNReal.ofReal (ε / 2) * ENNReal.ofReal ε := by
          rw [mul_comm (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal ε)]
          rw [← ENNReal.ofReal_mul hε.le]
          congr 1
          ring
  have hcomb : ν {x | ε < ‖g' x - h x‖} ≤ ENNReal.ofReal ε := by
    have hsub : {x : α | ε < ‖g' x - h x‖} ⊆ {x : α | R < ‖g' x‖} ∪ s := by
      intro x hx
      by_cases hRx : R < ‖g' x‖
      · exact Or.inl hRx
      · right
        have hxR : ‖g' x‖ ≤ R := le_of_not_gt hRx
        have hgRe : gR x = g' x := clipNorm_eq hR1 hxR
        change ε < ‖gR x - h x‖
        simpa [hgRe] using hx
    calc ν {x | ε < ‖g' x - h x‖}
        ≤ ν ({x : α | R < ‖g' x‖} ∪ s) := measure_mono hsub
      _ ≤ ν {x : α | R < ‖g' x‖} + ν s := measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add htrunc_enn hs_bound
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hcongr : ν {x | ε < ‖g x - h x‖} = ν {x | ε < ‖g' x - h x‖} := by
    apply measure_congr
    filter_upwards [hg'_ae] with x hx
    simp only [hx]
  rwa [hcongr]

/-- If `F n → F` in law, `π` is continuous at almost every point of the law of `F`, and the pairs of
`π (F n)` with variables `C n` in a normed space converge to the graph of a measurable `g`, then
`(F n, C n)` converges to `(F, g (π F))`. -/
private theorem tendstoInDistribution_prod_of_ae_continuous_of_approx
    {E E' V : Type*}
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [MetricSpace E'] [SecondCountableTopology E'] [MeasurableSpace E'] [BorelSpace E']
    [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
    [MeasurableSpace V] [BorelSpace V]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {F : ∀ n, Ω n → E} {C : ∀ n, Ω n → V} {F' : Ω' → E}
    {π : E → E'} {g : E' → V}
    (hF : TendstoInDistribution F atTop F' μ μ')
    (hπ : Measurable π)
    (hπc : ∀ᵐ x ∂(μ'.map F'), ContinuousAt π x)
    (hg : Measurable g)
    (hC : TendstoInDistribution (fun n ω => (π (F n ω), C n ω)) atTop
        (fun ω => (π (F' ω), g (π (F' ω)))) μ μ')
    (happrox : ∀ ε > 0, ∃ h : E' →ᵇ V,
      (μ'.map (fun ω => π (F' ω))) {y | ε < ‖g y - h y‖} ≤ ENNReal.ofReal ε) :
    TendstoInDistribution (fun n ω => (F n ω, C n ω)) atTop
      (fun ω => (F' ω, g (π (F' ω)))) μ μ' := by
  classical
  have hC_meas (n : ℕ) : AEMeasurable (C n) (μ n) :=
    AEMeasurable.snd (hC.forall_aemeasurable n)
  have hpair_meas (n : ℕ) : AEMeasurable (fun ω => (F n ω, C n ω)) (μ n) :=
    (hF.forall_aemeasurable n).prodMk (hC_meas n)
  have htarget_meas : AEMeasurable (fun ω => (F' ω, g (π (F' ω)))) μ' :=
    hF.aemeasurable_limit.prodMk
      (hg.comp_aemeasurable (hπ.comp_aemeasurable hF.aemeasurable_limit))
  refine ⟨hpair_meas, htarget_meas, ?_⟩
  apply (MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto).mpr
  intro φ hφ_bounded hφ_lip
  obtain ⟨Cφ, hCφ⟩ := hφ_bounded
  obtain ⟨Lφ, hLφ⟩ := hφ_lip
  have hφ_cont : Continuous φ := hLφ.continuous
  have hnonempty : Nonempty Ω' := nonempty_of_isProbabilityMeasure μ'
  let ω0 : Ω' := Classical.choice hnonempty
  let z0 : E × V := (F' ω0, g (π (F' ω0)))
  let Bφ : ℝ := |φ z0| + max Cφ 0
  have hBφ_nonneg : 0 ≤ Bφ := by
    dsimp [Bφ]
    positivity
  have hφ_bound : ∀ z : E × V, |φ z| ≤ Bφ := by
    intro z
    have h1 : |φ z - φ z0| ≤ max Cφ 0 := by
      have hd : dist (φ z) (φ z0) ≤ Cφ := hCφ z z0
      have hd' : |φ z - φ z0| ≤ Cφ := by simpa [Real.dist_eq] using hd
      exact hd'.trans (le_max_left _ _)
    have h2 : |φ z| ≤ |φ z - φ z0| + |φ z0| := by
      have := abs_add_le (φ z - φ z0) (φ z0)
      simpa [sub_add_cancel] using this
    dsimp [Bφ]
    linarith
  have hmap_int (n : ℕ) :
      ∫ z, φ z ∂((μ n).map (fun ω => (F n ω, C n ω))) =
        ∫ ω, φ (F n ω, C n ω) ∂μ n :=
    integral_map (hpair_meas n) hφ_cont.aestronglyMeasurable
  have hmap_int' :
      ∫ z, φ z ∂(μ'.map (fun ω => (F' ω, g (π (F' ω))))) =
        ∫ ω, φ (F' ω, g (π (F' ω))) ∂μ' :=
    integral_map htarget_meas hφ_cont.aestronglyMeasurable
  -- integrability of the comparison functions
  let f1 : ∀ n, Ω n → ℝ := fun n ω => φ (F n ω, C n ω)
  let f1' : Ω' → ℝ := fun ω => φ (F' ω, g (π (F' ω)))
  have hf1_meas (n : ℕ) : AEMeasurable (f1 n) (μ n) :=
    hφ_cont.measurable.comp_aemeasurable (hpair_meas n)
  have hf1'_meas : AEMeasurable f1' μ' :=
    hφ_cont.measurable.comp_aemeasurable htarget_meas
  have hf1_int (n : ℕ) : Integrable (f1 n) (μ n) := by
    refine Integrable.mono' (integrable_const Bφ) (hf1_meas n).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hφ_bound (F n x, C n x)
  have hf1'_int : Integrable f1' μ' := by
    refine Integrable.mono' (integrable_const Bφ) hf1'_meas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hφ_bound (F' x, g (π (F' x)))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let D : ℝ := 2 * Bφ + (Lφ : ℝ) + 1
  have hDpos : 0 < D := by
    dsimp [D]
    linarith [hBφ_nonneg, Lφ.coe_nonneg]
  let ε : ℝ := δ / (9 * D)
  have hεpos : 0 < ε := by
    dsimp [ε]
    positivity
  obtain ⟨h, hh⟩ := happrox ε hεpos
  let f2 : ∀ n, Ω n → ℝ := fun n ω => φ (F n ω, h (π (F n ω)))
  let f2' : Ω' → ℝ := fun ω => φ (F' ω, h (π (F' ω)))
  have hf2_meas (n : ℕ) : AEMeasurable (f2 n) (μ n) := by
    have hU : AEMeasurable (fun ω => (F n ω, h (π (F n ω)))) (μ n) :=
      (hF.forall_aemeasurable n).prodMk
        (h.continuous.measurable.comp_aemeasurable
          (hπ.comp_aemeasurable (hF.forall_aemeasurable n)))
    exact hφ_cont.measurable.comp_aemeasurable hU
  have hf2'_meas : AEMeasurable f2' μ' :=
    hφ_cont.measurable.comp_aemeasurable
      (hF.aemeasurable_limit.prodMk
        (h.continuous.measurable.comp_aemeasurable
          (hπ.comp_aemeasurable hF.aemeasurable_limit)))
  have hf2_int (n : ℕ) : Integrable (f2 n) (μ n) := by
    refine Integrable.mono' (integrable_const Bφ) (hf2_meas n).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hφ_bound (F n x, h (π (F n x)))
  have hf2'_int : Integrable f2' μ' := by
    refine Integrable.mono' (integrable_const Bφ) hf2'_meas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hφ_bound (F' x, h (π (F' x)))
  -- convergence of `(F n, h (π (F n)))`
  let U : ∀ n, Ω n → E × V := fun n ω => (F n ω, h (π (F n ω)))
  let U' : Ω' → E × V := fun ω => (F' ω, h (π (F' ω)))
  let κ : E → E × V := fun x => (x, h (π x))
  have hκ_meas : Measurable κ := measurable_id.prodMk (h.continuous.measurable.comp hπ)
  have hκ_contAt : ∀ x, ContinuousAt π x → ContinuousAt κ x := by
    intro x hx
    exact continuousAt_id.prodMk ((h.continuous.continuousAt).comp hx)
  have hκc : ∀ᵐ x ∂(μ'.map F'), ContinuousAt κ x :=
    hπc.mono fun x hx => hκ_contAt x hx
  let P : ℕ → ProbabilityMeasure E := fun n => ⟨(μ n).map (F n), inferInstance⟩
  let Qlim : ProbabilityMeasure E := ⟨μ'.map F', inferInstance⟩
  have hPQ : Tendsto P atTop (𝓝 Qlim) := hF.tendsto
  have hκmap := BGW.Probability.tendsto_map_of_ae_continuousAt (h := κ)
    hPQ (fun _ => hκ_meas.aemeasurable) hκc
  have hmap_eq (n : ℕ) : (P n).map κ = ⟨(μ n).map (U n), inferInstance⟩ := by
    apply Subtype.ext
    change ((μ n).map (F n)).map κ = (μ n).map (U n)
    exact AEMeasurable.map_map_of_aemeasurable hκ_meas.aemeasurable (hF.forall_aemeasurable n)
  have hmap_eq' : Qlim.map κ = ⟨μ'.map U', inferInstance⟩ := by
    apply Subtype.ext
    change (μ'.map F').map κ = μ'.map U'
    exact AEMeasurable.map_map_of_aemeasurable hκ_meas.aemeasurable hF.aemeasurable_limit
  have hU : TendstoInDistribution U atTop U' μ μ' := by
    refine ⟨fun n => hκ_meas.comp_aemeasurable (hF.forall_aemeasurable n),
      hκ_meas.comp_aemeasurable hF.aemeasurable_limit, ?_⟩
    simpa only [hmap_eq, hmap_eq'] using hκmap
  let φ_bcf : (E × V) →ᵇ ℝ :=
    { toFun := φ
      continuous_toFun := hφ_cont
      map_bounded' := ⟨Cφ, hCφ⟩ }
  have hJconv : Tendsto (fun n => ∫ ω, φ (U n ω) ∂μ n) atTop
      (𝓝 (∫ ω, φ (U' ω) ∂μ')) := by
    have h := (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto
      (μ := μ) (μ' := μ') ℝ (fun n => hU.forall_aemeasurable n) hU.aemeasurable_limit).mp hU
      φ_bcf
    exact h
  have hJ_event : ∀ᶠ n in atTop,
      |(∫ ω, f2 n ω ∂μ n) - (∫ ω, f2' ω ∂μ')| < δ / 3 := by
    rw [Metric.tendsto_nhds] at hJconv
    have h := hJconv (δ / 3) (by linarith)
    filter_upwards [h] with n hn
    simpa [f2, f2', U, U', Real.dist_eq] using hn
  -- the bad sets where `C n` is far from `h (π (F n))`
  let bad : ∀ n, Set (Ω n) := fun n =>
    {ω | 2 * ε ≤ ‖C n ω - h (π (F n ω))‖}
  have hbad_eq (n : ℕ) :
      μ n (bad n) = (μ n).map (fun ω => (π (F n ω), C n ω))
        {z : E' × V | 2 * ε ≤ ‖z.2 - h z.1‖} := by
    have hmeas : MeasurableSet {z : E' × V | 2 * ε ≤ ‖z.2 - h z.1‖} :=
      isClosed_Ici.measurableSet.preimage
        (continuous_snd.sub (h.continuous.comp continuous_fst)).norm.measurable
    rw [Measure.map_apply_of_aemeasurable (hC.forall_aemeasurable n) hmeas]
    rfl
  have hlimsup : atTop.limsup (fun n => μ n (bad n)) ≤ ENNReal.ofReal ε := by
    let Fcl : Set (E' × V) := {z | 2 * ε ≤ ‖z.2 - h z.1‖}
    have hFcl_closed : IsClosed Fcl := by
      have hcont : Continuous (fun z : E' × V => ‖z.2 - h z.1‖) :=
        (continuous_snd.sub (h.continuous.comp continuous_fst)).norm
      exact isClosed_Ici.preimage hcont
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hC.tendsto hFcl_closed
    have hlimit_eq : (μ'.map (fun ω => (π (F' ω), g (π (F' ω))))) Fcl =
        (μ'.map (fun ω => π (F' ω))) {y : E' | 2 * ε ≤ ‖g y - h y‖} := by
      let p : Ω' → E' := fun ω => π (F' ω)
      let k : E' → E' × V := fun y => (y, g y)
      have hk : Measurable k := measurable_id.prodMk hg
      have hp : AEMeasurable p μ' := hπ.comp_aemeasurable hF.aemeasurable_limit
      have hcomp : (fun ω => (π (F' ω), g (π (F' ω)))) = k ∘ p := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hk.aemeasurable hp,
        Measure.map_apply hk hFcl_closed.measurableSet]
      rfl
    have hsubset : {y : E' | 2 * ε ≤ ‖g y - h y‖} ⊆ {y : E' | ε < ‖g y - h y‖} := by
      intro y hy
      change 2 * ε ≤ ‖g y - h y‖ at hy
      change ε < ‖g y - h y‖
      linarith
    have hbν : (μ'.map (fun ω => π (F' ω))) {y : E' | 2 * ε ≤ ‖g y - h y‖} ≤
        ENNReal.ofReal ε := (measure_mono hsubset).trans hh
    calc atTop.limsup (fun n => μ n (bad n))
        = atTop.limsup (fun n => (μ n).map (fun ω => (π (F n ω), C n ω)) Fcl) := by
          have hfun : (fun n => μ n (bad n)) =
              fun n => (μ n).map (fun ω => (π (F n ω), C n ω)) Fcl := by
            funext n
            exact hbad_eq n
          rw [hfun]
      _ ≤ (μ'.map (fun ω => (π (F' ω), g (π (F' ω))))) Fcl := hport
      _ = (μ'.map (fun ω => π (F' ω))) {y : E' | 2 * ε ≤ ‖g y - h y‖} := hlimit_eq
      _ ≤ ENNReal.ofReal ε := hbν
  have hbad_event : ∀ᶠ n in atTop, μ n (bad n) ≤ ENNReal.ofReal (2 * ε) := by
    have hlt : ENNReal.ofReal ε < ENNReal.ofReal (2 * ε) := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      linarith
    have h := eventually_lt_of_limsup_lt (hlimsup.trans_lt hlt)
    exact h.mono fun n hn => hn.le
  have hbad_real_event : ∀ᶠ n in atTop, (μ n).real (bad n) ≤ 2 * ε := by
    filter_upwards [hbad_event] with n hn
    have hfin : μ n (bad n) ≠ ∞ := measure_ne_top (μ n) _
    calc (μ n).real (bad n) = (μ n (bad n)).toReal := rfl
      _ ≤ (ENNReal.ofReal (2 * ε)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
      _ = 2 * ε := ENNReal.toReal_ofReal (by linarith)
  -- pointwise Lipschitz bounds
  have hpt_n (n : ℕ) (ω : Ω n) :
      |f1 n ω - f2 n ω| ≤
        (bad n).indicator (fun _ => 2 * Bφ) ω + (Lφ : ℝ) * (2 * ε) := by
    by_cases hω : ω ∈ bad n
    · rw [Set.indicator_of_mem hω]
      have h1 : |f1 n ω| ≤ Bφ := hφ_bound _
      have h2 : |f2 n ω| ≤ Bφ := hφ_bound _
      have htri : |f1 n ω - f2 n ω| ≤ |f1 n ω| + |f2 n ω| := abs_sub _ _
      have hnn : 0 ≤ (Lφ : ℝ) * (2 * ε) := mul_nonneg Lφ.coe_nonneg (by linarith)
      linarith
    · rw [Set.indicator_of_notMem hω, zero_add]
      have hdist_lt : ‖C n ω - h (π (F n ω))‖ < 2 * ε := lt_of_not_ge hω
      have hlip := hLφ.dist_le_mul ((F n ω, C n ω) : E × V) (F n ω, h (π (F n ω)))
      have hdist_eq : dist ((F n ω, C n ω) : E × V) (F n ω, h (π (F n ω))) =
          ‖C n ω - h (π (F n ω))‖ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      have hlip' : |f1 n ω - f2 n ω| ≤ (Lφ : ℝ) * ‖C n ω - h (π (F n ω))‖ := by
        simpa [f1, f2, Real.dist_eq, hdist_eq] using hlip
      exact hlip'.trans (mul_le_mul_of_nonneg_left hdist_lt.le Lφ.coe_nonneg)
  let bad' : Set Ω' := {ω | ε < ‖g (π (F' ω)) - h (π (F' ω))‖}
  have hpt' (ω : Ω') :
      |f1' ω - f2' ω| ≤ bad'.indicator (fun _ => 2 * Bφ) ω + (Lφ : ℝ) * ε := by
    by_cases hω : ω ∈ bad'
    · rw [Set.indicator_of_mem hω]
      have h1 : |f1' ω| ≤ Bφ := hφ_bound _
      have h2 : |f2' ω| ≤ Bφ := hφ_bound _
      have htri : |f1' ω - f2' ω| ≤ |f1' ω| + |f2' ω| := abs_sub _ _
      have hnn : 0 ≤ (Lφ : ℝ) * ε := mul_nonneg Lφ.coe_nonneg hεpos.le
      linarith
    · rw [Set.indicator_of_notMem hω, zero_add]
      have hdist_le : ‖g (π (F' ω)) - h (π (F' ω))‖ ≤ ε := le_of_not_gt hω
      have hlip := hLφ.dist_le_mul ((F' ω, g (π (F' ω))) : E × V)
        (F' ω, h (π (F' ω)))
      have hdist_eq : dist ((F' ω, g (π (F' ω))) : E × V) (F' ω, h (π (F' ω))) =
          ‖g (π (F' ω)) - h (π (F' ω))‖ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      have hlip' : |f1' ω - f2' ω| ≤ (Lφ : ℝ) * ‖g (π (F' ω)) - h (π (F' ω))‖ := by
        simpa [f1', f2', Real.dist_eq, hdist_eq] using hlip
      exact hlip'.trans (mul_le_mul_of_nonneg_left hdist_le Lφ.coe_nonneg)
  have hbad_null (n : ℕ) : NullMeasurableSet (bad n) (μ n) := by
    have hcont : Continuous (fun z : E' × V => ‖z.2 - h z.1‖) :=
      (continuous_snd.sub (h.continuous.comp continuous_fst)).norm
    have hpre : NullMeasurableSet
        ((fun ω => (π (F n ω), C n ω)) ⁻¹' {z : E' × V | 2 * ε ≤ ‖z.2 - h z.1‖}) (μ n) :=
      (hC.forall_aemeasurable n).nullMeasurableSet_preimage
        (isClosed_Ici.measurableSet.preimage hcont.measurable)
    simpa [bad] using hpre
  have hbad'_null : NullMeasurableSet bad' μ' := by
    have hmeas : MeasurableSet {y : E' | ε < ‖g y - h y‖} :=
      measurableSet_lt measurable_const ((hg.sub h.continuous.measurable).norm)
    exact (hπ.comp_aemeasurable hF.aemeasurable_limit).nullMeasurableSet_preimage hmeas
  have hdiff_n (n : ℕ) :
      |(∫ ω, f1 n ω ∂μ n) - (∫ ω, f2 n ω ∂μ n)| ≤
        2 * Bφ * (μ n).real (bad n) + (Lφ : ℝ) * (2 * ε) := by
    have hint_ind : Integrable ((bad n).indicator (fun _ => 2 * Bφ)) (μ n) :=
      (integrable_const (2 * Bφ)).indicator₀ (hbad_null n)
    have hint_rhs : Integrable ((bad n).indicator (fun _ => 2 * Bφ) +
        fun _ => (Lφ : ℝ) * (2 * ε)) (μ n) :=
      hint_ind.add (integrable_const _)
    calc |(∫ ω, f1 n ω ∂μ n) - (∫ ω, f2 n ω ∂μ n)|
        = |∫ ω, (f1 n ω - f2 n ω) ∂μ n| := by
          rw [integral_sub (hf1_int n) (hf2_int n)]
      _ ≤ ∫ ω, |f1 n ω - f2 n ω| ∂μ n := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ((bad n).indicator (fun _ => 2 * Bφ) ω +
            (Lφ : ℝ) * (2 * ε)) ∂μ n :=
          integral_mono ((hf1_int n).sub (hf2_int n)).abs hint_rhs (hpt_n n)
      _ = 2 * Bφ * (μ n).real (bad n) + (Lφ : ℝ) * (2 * ε) := by
          rw [integral_add hint_ind (integrable_const _), integral_indicator₀ (hbad_null n),
            setIntegral_const, integral_const]
          simp [smul_eq_mul, mul_comm]
  have hdiff_n_event : ∀ᶠ n in atTop,
      |(∫ ω, f1 n ω ∂μ n) - (∫ ω, f2 n ω ∂μ n)| ≤
        2 * Bφ * (2 * ε) + (Lφ : ℝ) * (2 * ε) := by
    filter_upwards [hbad_real_event] with n hn
    refine (hdiff_n n).trans ?_
    have hcoef : 0 ≤ 2 * Bφ := by linarith
    have := mul_le_mul_of_nonneg_left hn hcoef
    linarith
  have hbad'_real : μ'.real bad' ≤ ε := by
    have hset : bad' = (fun ω => π (F' ω)) ⁻¹' {y : E' | ε < ‖g y - h y‖} := rfl
    have hmeas : MeasurableSet {y : E' | ε < ‖g y - h y‖} :=
      measurableSet_lt measurable_const ((hg.sub h.continuous.measurable).norm)
    have hμ' : μ' bad' ≤ ENNReal.ofReal ε := by
      have hmap := Measure.map_apply_of_aemeasurable
        (hπ.comp_aemeasurable hF.aemeasurable_limit) hmeas
      have hpre : bad' = (π ∘ F') ⁻¹' {y : E' | ε < ‖g y - h y‖} := rfl
      rw [hpre, ← hmap]
      simpa [Function.comp_def] using hh
    calc μ'.real bad' = (μ' bad').toReal := rfl
      _ ≤ (ENNReal.ofReal ε).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ'
      _ = ε := ENNReal.toReal_ofReal hεpos.le
  have hdiff_limit :
      |(∫ ω, f1' ω ∂μ') - (∫ ω, f2' ω ∂μ')| ≤ 2 * Bφ * ε + (Lφ : ℝ) * ε := by
    have hint_ind : Integrable (bad'.indicator (fun _ => 2 * Bφ)) μ' :=
      (integrable_const (2 * Bφ)).indicator₀ hbad'_null
    have hint_rhs : Integrable (bad'.indicator (fun _ => 2 * Bφ) +
        fun _ => (Lφ : ℝ) * ε) μ' :=
      hint_ind.add (integrable_const _)
    calc |(∫ ω, f1' ω ∂μ') - (∫ ω, f2' ω ∂μ')|
        = |∫ ω, (f1' ω - f2' ω) ∂μ'| := by
          rw [integral_sub hf1'_int hf2'_int]
      _ ≤ ∫ ω, |f1' ω - f2' ω| ∂μ' := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (bad'.indicator (fun _ => 2 * Bφ) ω + (Lφ : ℝ) * ε) ∂μ' :=
          integral_mono (hf1'_int.sub hf2'_int).abs hint_rhs hpt'
      _ = 2 * Bφ * μ'.real bad' + (Lφ : ℝ) * ε := by
          rw [integral_add hint_ind (integrable_const _), integral_indicator₀ hbad'_null,
            setIntegral_const, integral_const]
          simp [smul_eq_mul, mul_comm]
      _ ≤ 2 * Bφ * ε + (Lφ : ℝ) * ε := by
          have hcoef : 0 ≤ 2 * Bφ := by linarith
          have := mul_le_mul_of_nonneg_left hbad'_real hcoef
          linarith
  have hεD : ε * D = δ / 9 := by
    dsimp [ε]
    field_simp [hDpos.ne']
  have hsmall : (6 * Bφ + 3 * (Lφ : ℝ)) * ε ≤ δ / 3 := by
    have hcoef : 6 * Bφ + 3 * (Lφ : ℝ) ≤ 3 * D := by
      dsimp [D]
      linarith [hBφ_nonneg, Lφ.coe_nonneg]
    calc (6 * Bφ + 3 * (Lφ : ℝ)) * ε ≤ (3 * D) * ε := by
          exact mul_le_mul_of_nonneg_right hcoef hεpos.le
      _ = 3 * (ε * D) := by ring
      _ = 3 * (δ / 9) := by rw [hεD]
      _ = δ / 3 := by ring
  filter_upwards [hJ_event, hdiff_n_event] with n hJn hdn
  have htri :
      |(∫ ω, f1 n ω ∂μ n) - (∫ ω, f1' ω ∂μ')| ≤
        |(∫ ω, f1 n ω ∂μ n) - (∫ ω, f2 n ω ∂μ n)| +
          |(∫ ω, f2 n ω ∂μ n) - (∫ ω, f2' ω ∂μ')| +
          |(∫ ω, f2' ω ∂μ') - (∫ ω, f1' ω ∂μ')| := by
    let A := ∫ ω, f1 n ω ∂μ n
    let B := ∫ ω, f2 n ω ∂μ n
    let C := ∫ ω, f2' ω ∂μ'
    let D' := ∫ ω, f1' ω ∂μ'
    have h1 : |A - D'| ≤ |A - B| + |B - C| + |C - D'| := by
      have heq : A - D' = (A - B) + (B - C) + (C - D') := by ring
      rw [heq]
      have h2 := abs_add_le ((A - B) + (B - C)) (C - D')
      have h3 := abs_add_le (A - B) (B - C)
      linarith
    simpa [A, B, C, D'] using h1
  have hbound :
      |(∫ ω, f1 n ω ∂μ n) - (∫ ω, f1' ω ∂μ')| ≤
        (2 * Bφ * (2 * ε) + (Lφ : ℝ) * (2 * ε)) + (2 * Bφ * ε + (Lφ : ℝ) * ε) + δ / 3 := by
    have hcomm : |(∫ ω, f2' ω ∂μ') - (∫ ω, f1' ω ∂μ')| =
        |(∫ ω, f1' ω ∂μ') - (∫ ω, f2' ω ∂μ')| := abs_sub_comm _ _
    linarith [htri, hdn, hJn, hdiff_limit, hcomm]
  have hlt : |(∫ ω, f1 n ω ∂μ n) - (∫ ω, f1' ω ∂μ')| < δ := by
    have halg : (2 * Bφ * (2 * ε) + (Lφ : ℝ) * (2 * ε)) + (2 * Bφ * ε + (Lφ : ℝ) * ε) =
        (6 * Bφ + 3 * (Lφ : ℝ)) * ε := by ring
    have hconst : 0 ≤ Bφ := hBφ_nonneg
    have hL0 : 0 ≤ (Lφ : ℝ) := Lφ.coe_nonneg
    have hbound2 : (2 * Bφ * (2 * ε) + (Lφ : ℝ) * (2 * ε)) + (2 * Bφ * ε + (Lφ : ℝ) * ε) ≤ δ / 3 := by
      rw [halg]
      exact hsmall
    have h3 : δ / 3 < δ := by linarith
    linarith [hbound, hbound2, h3]
  simpa [Real.dist_eq, hmap_int, hmap_int'] using hlt

/-- Suppose that for `0 < a < 1` the law of the path stopped at `a` under `R n` has a continuous density with respect to
its law under `Q n`, which is a function of its value at `a`, and that these densities converge locally
uniformly. If the codes converge under `Q n` at all times and the paths converge in law under `R n`, the
codes converge under `R n` at all times smaller than `1`. -/
theorem CodesConverge.of_weight {Q R : ℕ → Measure (D 1 ℝ)} {Q' R' : Measure (D 1 ℝ)}
    [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure Q'] [∀ n, IsProbabilityMeasure (R n)]
    [IsProbabilityMeasure R'] (hQ : CodesConverge univ Q Q')
    (hjQ : ∀ n, ∀ᵐ f ∂Q n, NoNegJump f) (hjQ' : ∀ᵐ f ∂Q', NoNegJump f)
    (hjR : ∀ n, ∀ᵐ f ∂R n, NoNegJump f) (hjR' : ∀ᵐ f ∂R', NoNegJump f)
    (hR : TendstoInDistribution (fun _ f => f) atTop (fun f => f) R R')
    {w : I → ℕ → ℝ → ℝ} {w' : I → ℝ → ℝ} (hw : ∀ a, 0 < a → a < 1 → ∀ n, Continuous (w a n))
    (hw0 : ∀ a, 0 < a → a < 1 → ∀ n y, 0 ≤ w a n y)
    (hloc : ∀ a, 0 < a → a < 1 → TendstoLocallyUniformly (w a) (w' a) atTop)
    (hlaw : ∀ a : I, 0 < a → a < 1 → ∀ n, (R n).map (stop (a : ℝ)) =
      ((Q n).withDensity fun f => ENNReal.ofReal (w a n (f a))).map (stop (a : ℝ)))
    (hlaw' : ∀ a : I, 0 < a → a < 1 → R'.map (stop (a : ℝ)) =
      (Q'.withDensity fun f => ENNReal.ofReal (w' a (f a))).map (stop (a : ℝ))) :
    CodesConverge {t | t < 1} R R' := by
  classical
  unfold CodesConverge
  intro q z hz
  have hz' : ∀ j, (z j : ℝ) < 1 := fun j => hz j
  -- measurable versions of the codes
  have hGij : ∀ i j : Fin q, ∃ g : D 1 ℝ → ℝ, Measurable g ∧
      ∀ f, NoNegJump f → pathLoopDist (1 / 2) f (z i) (z j) = g f :=
    fun i j => exists_measurable_pathLoopDist (1 / 2) (z i) (z j)
  choose Gij hGij_meas hGij_eq using hGij
  have hHij : ∀ i j : Fin q, ∃ g : D 1 ℝ → ℝ, Measurable g ∧
      ∀ f, NoNegJump f → labelCovariance (1 / 3) f (z i) (z j) = g f :=
    fun i j => exists_measurable_labelCovariance (1 / 3) (z i) (z j)
  choose Hij hHij_meas hHij_eq using hHij
  let codeDist : D 1 ℝ → (Fin q → Fin q → ℝ) :=
    fun f i j => pathLoopDist (1 / 2) f (z i) (z j)
  let codeCov : D 1 ℝ → (Fin q → Fin q → ℝ) :=
    fun f i j => labelCovariance (1 / 3) f (z i) (z j)
  let G : D 1 ℝ → (Fin q → Fin q → ℝ) := fun f i j => Gij i j f
  let H : D 1 ℝ → (Fin q → Fin q → ℝ) := fun f i j => Hij i j f
  have hG_meas : Measurable G := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact hGij_meas i j
  have hH_meas : Measurable H := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact hHij_meas i j
  let V := (Fin q → Fin q → ℝ) × (Fin q → Fin q → ℝ)
  let codes : D 1 ℝ → V := fun f => (G f, H f)
  have hcodes_meas : Measurable codes := hG_meas.prodMk hH_meas
  have hcodes_eq : ∀ f, NoNegJump f → codes f = (codeDist f, codeCov f) := by
    intro f hf
    apply Prod.ext
    · funext i j
      exact (hGij_eq i j f hf).symm
    · funext i j
      exact (hHij_eq i j f hf).symm
  -- choose a good stopping time
  obtain ⟨a, ha0, ha1, hza, hQa, hRa⟩ :=
    exists_good_time (Q' := Q') (R' := R') (q := q) (z := z) hz'
  have hstop_meas : Measurable (BGW.Skorokhod.stop (T := 1) (E := ℝ) (a : ℝ)) :=
    measurable_stop (a : ℝ) ha0.le ha1.le
  have hcontQ' : ∀ᵐ f : D 1 ℝ ∂Q', ContinuousAt f a := by
    have hae : ∀ᵐ f : D 1 ℝ ∂Q', Function.leftLim f a = f a := by
      rw [ae_iff]
      simpa using hQa
    exact hae.mono fun f hf => continuousAt_of_leftLim_eq f hf
  have hcontR' : ∀ᵐ f : D 1 ℝ ∂R', ContinuousAt f a := by
    have hae : ∀ᵐ f : D 1 ℝ ∂R', Function.leftLim f a = f a := by
      rw [ae_iff]
      simpa using hRa
    exact hae.mono fun f hf => continuousAt_of_leftLim_eq f hf
  -- convergence of the path and codes under `Q n`
  have hQ0 : TendstoInDistribution
      (fun _ (f : D 1 ℝ) => (f, (codeDist f, codeCov f))) atTop
      (fun f : D 1 ℝ => (f, (codeDist f, codeCov f))) Q Q' := by
    simpa only [codeDist, codeCov] using hQ q z (fun _ => Set.mem_univ _)
  have hQm : TendstoInDistribution (fun _ (f : D 1 ℝ) => (f, codes f)) atTop
      (fun f : D 1 ℝ => (f, codes f)) Q Q' := by
    refine TendstoInDistribution.congr ?_ ?_ hQ0
    · intro n
      filter_upwards [hjQ n] with f hf
      exact Prod.ext rfl (hcodes_eq f hf).symm
    · filter_upwards [hjQ'] with f hf
      exact Prod.ext rfl (hcodes_eq f hf).symm
  -- pair `(stop a f, codes f)` with `f a` under `Q n`
  let kQ : D 1 ℝ → D 1 ℝ × V := fun f => (f, codes f)
  let Ψ : D 1 ℝ × V → (D 1 ℝ × V) × ℝ :=
    fun p => ((BGW.Skorokhod.stop (T := 1) (E := ℝ) (a : ℝ) p.1, p.2), p.1 a)
  have hkQ_meas : Measurable kQ := measurable_id.prodMk hcodes_meas
  have hΨ_meas : Measurable Ψ := by
    have h1 : Measurable (fun p : D 1 ℝ × V =>
        BGW.Skorokhod.stop (T := 1) (E := ℝ) (a : ℝ) p.1) :=
      hstop_meas.comp measurable_fst
    have h2 : Measurable (fun p : D 1 ℝ × V => p.2) := measurable_snd
    have h3 : Measurable (fun p : D 1 ℝ × V => p.1 a) :=
      (BGW.Skorokhod.measurable_eval (T := 1) (E := ℝ) a).comp measurable_fst
    exact (h1.prodMk h2).prodMk h3
  have hΨ_contAt {f : D 1 ℝ} {v : V} (hf : ContinuousAt f a) : ContinuousAt Ψ (f, v) := by
    have hfst : ContinuousAt (fun p : D 1 ℝ × V => p.1) (f, v) := continuous_fst.continuousAt
    have hsnd : ContinuousAt (fun p : D 1 ℝ × V => p.2) (f, v) := continuous_snd.continuousAt
    have hstop_f : ContinuousAt (fun q : D 1 ℝ =>
        BGW.Skorokhod.stop (T := 1) (E := ℝ) (a : ℝ) q) f :=
      continuousAt_stop (T := 1) (E := ℝ) (a := (a : ℝ)) ha0.le ha1.le hf
    have heval_f : ContinuousAt (fun q : D 1 ℝ => q a) f :=
      continuousAt_eval (T := 1) (E := ℝ) (t := a) (f := f) hf
    have h1 : ContinuousAt (fun p : D 1 ℝ × V =>
        BGW.Skorokhod.stop (T := 1) (E := ℝ) (a : ℝ) p.1) (f, v) :=
      ContinuousAt.comp' (g := fun q : D 1 ℝ =>
        BGW.Skorokhod.stop (T := 1) (E := ℝ) (a : ℝ) q)
        (f := fun p : D 1 ℝ × V => p.1) hstop_f hfst
    have h2 : ContinuousAt (fun p : D 1 ℝ × V => p.1 a) (f, v) :=
      ContinuousAt.comp' (g := fun q : D 1 ℝ => q a) (f := fun p : D 1 ℝ × V => p.1)
        heval_f hfst
    exact (h1.prodMk hsnd).prodMk h2
  have hcont_map : ∀ᵐ x ∂(Q'.map kQ), ContinuousAt Ψ x := by
    rw [ae_map_iff hkQ_meas.aemeasurable (IsGδ.setOfPred_continuousAt Ψ).measurableSet]
    filter_upwards [hcontQ'] with f hf
    exact hΨ_contAt (v := codes f) hf
  let P : ℕ → ProbabilityMeasure (D 1 ℝ × V) :=
    fun n => ⟨(Q n).map kQ, inferInstance⟩
  let Qlim : ProbabilityMeasure (D 1 ℝ × V) := ⟨Q'.map kQ, inferInstance⟩
  have hPQ : Tendsto P atTop (𝓝 Qlim) := hQm.tendsto
  have hΨmap := BGW.Probability.tendsto_map_of_ae_continuousAt (h := Ψ)
    hPQ (fun _ => hΨ_meas.aemeasurable) hcont_map
  have hmap_eq (n : ℕ) : (P n).map Ψ = ⟨(Q n).map (Ψ ∘ kQ), inferInstance⟩ := by
    apply Subtype.ext
    change ((Q n).map kQ).map Ψ = (Q n).map (Ψ ∘ kQ)
    exact Measure.map_map hΨ_meas hkQ_meas
  have hmap_eq' : Qlim.map Ψ = ⟨Q'.map (Ψ ∘ kQ), inferInstance⟩ := by
    apply Subtype.ext
    change (Q'.map kQ).map Ψ = Q'.map (Ψ ∘ kQ)
    exact Measure.map_map hΨ_meas hkQ_meas
  have hPairQ : TendstoInDistribution
      (fun _ (f : D 1 ℝ) => ((BGW.Skorokhod.stop (a : ℝ) f, codes f), f a)) atTop
      (fun f : D 1 ℝ => ((BGW.Skorokhod.stop (a : ℝ) f, codes f), f a)) Q Q' := by
    have hΨk : (Ψ ∘ kQ) =
        fun f : D 1 ℝ => ((BGW.Skorokhod.stop (a : ℝ) f, codes f), f a) := rfl
    refine ⟨fun _ => (hΨ_meas.comp hkQ_meas).aemeasurable,
      (hΨ_meas.comp hkQ_meas).aemeasurable, ?_⟩
    simpa only [hmap_eq, hmap_eq', hΨk] using hΨmap
  -- weighted measures
  let wQ : ℕ → Measure (D 1 ℝ) := fun n =>
    (Q n).withDensity (fun f => ENNReal.ofReal (w a n (f a)))
  let wQ' : Measure (D 1 ℝ) :=
    Q'.withDensity (fun f => ENNReal.ofReal (w' a (f a)))
  have hQw_lintegral : ∀ n, ∫⁻ f, ENNReal.ofReal (w a n (f a)) ∂Q n = 1 := by
    intro n
    have h1 := congrArg (fun μ : Measure (D 1 ℝ) => μ Set.univ) (hlaw a ha0 ha1 n)
    rw [Measure.map_apply hstop_meas MeasurableSet.univ,
      Measure.map_apply hstop_meas MeasurableSet.univ] at h1
    simp only [Set.preimage_univ, measure_univ] at h1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1.symm
  have hQw'_lintegral : ∫⁻ f, ENNReal.ofReal (w' a (f a)) ∂Q' = 1 := by
    have h1 := congrArg (fun μ : Measure (D 1 ℝ) => μ Set.univ) (hlaw' a ha0 ha1)
    rw [Measure.map_apply hstop_meas MeasurableSet.univ,
      Measure.map_apply hstop_meas MeasurableSet.univ] at h1
    simp only [Set.preimage_univ, measure_univ] at h1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1.symm
  have hQw_real : ∀ n, ∫ f, w a n (f a) ∂Q n = 1 := by
    intro n
    have hmeas : AEStronglyMeasurable (fun f : D 1 ℝ => w a n (f a)) (Q n) :=
      ((hw a ha0 ha1 n).measurable.comp
        (BGW.Skorokhod.measurable_eval (T := 1) (E := ℝ) a)).aestronglyMeasurable
    have hnonneg : 0 ≤ᵐ[Q n] fun f => w a n (f a) :=
      Eventually.of_forall (fun f => hw0 a ha0 ha1 n (f a))
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas, hQw_lintegral n]
    simp
  have hw'_apply : ∀ y, Tendsto (fun n => w a n y) atTop (𝓝 (w' a y)) :=
    fun y => tendsto_of_tendstoLocallyUniformly_apply (hloc a ha0 ha1) y
  have hw'_nonneg : ∀ y, 0 ≤ w' a y :=
    fun y => ge_of_tendsto' (hw'_apply y) (fun n => hw0 a ha0 ha1 n y)
  have hw'_meas : Measurable (w' a) := by
    refine measurable_of_tendsto_metrizable (fun n => (hw a ha0 ha1 n).measurable) ?_
    rw [tendsto_pi_nhds]
    exact hw'_apply
  have hQw'_real : ∫ f, w' a (f a) ∂Q' = 1 := by
    have hmeas : AEStronglyMeasurable (fun f : D 1 ℝ => w' a (f a)) (Q') :=
      (hw'_meas.comp
        (BGW.Skorokhod.measurable_eval (T := 1) (E := ℝ) a)).aestronglyMeasurable
    have hnonneg : 0 ≤ᵐ[Q'] fun f => w' a (f a) :=
      Eventually.of_forall (fun f => hw'_nonneg (f a))
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas, hQw'_lintegral]
    simp
  have hwQ_univ : ∀ n, wQ n Set.univ = 1 := by
    intro n
    dsimp [wQ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hQw_lintegral n
  have hwQ'_univ : wQ' Set.univ = 1 := by
    dsimp [wQ']
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hQw'_lintegral
  have weightTransferQwProb (n : ℕ) : IsProbabilityMeasure (wQ n) := ⟨hwQ_univ n⟩
  have weightTransferQw'Prob : IsProbabilityMeasure wQ' := ⟨hwQ'_univ⟩
  let Φ : D 1 ℝ → D 1 ℝ × V := fun f => (BGW.Skorokhod.stop (a : ℝ) f, codes f)
  let Ψp : D 1 ℝ → D 1 ℝ × V := fun f => (f, codes f)
  have hΦ_meas : Measurable Φ := hstop_meas.prodMk hcodes_meas
  have hΨp_meas : Measurable Ψp := measurable_id.prodMk hcodes_meas
  have hIntConv : ∀ H : (D 1 ℝ × V) →ᵇ ℝ,
      Tendsto (fun n => ∫ f, H (BGW.Skorokhod.stop (a : ℝ) f, codes f) * w a n (f a) ∂Q n)
        atTop (𝓝 (∫ f, H (BGW.Skorokhod.stop (a : ℝ) f, codes f) * w' a (f a) ∂Q')) := by
    intro H
    exact tendsto_integral_mul_weight (h := hPairQ)
      (w := fun n => w a n) (w' := w' a)
      (hw a ha0 ha1) (hw0 a ha0 ha1) (hloc a ha0 ha1)
      hQw_real hQw'_real H
  have hStep2 : TendstoInDistribution (fun _ (f : D 1 ℝ) => Φ f) atTop
      (fun f => Φ f) wQ wQ' := by
    refine (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto
      (μ := wQ) (μ' := wQ') ℝ (fun _ => hΦ_meas.aemeasurable)
      hΦ_meas.aemeasurable).mpr ?_
    intro H
    have hrewrite : ∀ n, (∫ f, H (Φ f) ∂wQ n) =
        ∫ f, H (Φ f) * w a n (f a) ∂Q n := by
      intro n
      dsimp [wQ, Φ]
      rw [integral_withDensity_eq_integral_toReal_smul₀]
      · apply integral_congr_ae
        filter_upwards with f
        rw [ENNReal.toReal_ofReal (hw0 a ha0 ha1 n (f a)), smul_eq_mul, mul_comm]
      · exact (ENNReal.measurable_ofReal.comp
          ((hw a ha0 ha1 n).measurable.comp
            (BGW.Skorokhod.measurable_eval (T := 1) (E := ℝ) a))).aemeasurable
      · filter_upwards with f
        exact ENNReal.ofReal_lt_top
    have hrewrite' : (∫ f, H (Φ f) ∂wQ') =
        ∫ f, H (Φ f) * w' a (f a) ∂Q' := by
      dsimp [wQ', Φ]
      rw [integral_withDensity_eq_integral_toReal_smul₀]
      · apply integral_congr_ae
        filter_upwards with f
        rw [ENNReal.toReal_ofReal (hw'_nonneg (f a)), smul_eq_mul, mul_comm]
      · exact (ENNReal.measurable_ofReal.comp
          (hw'_meas.comp
            (BGW.Skorokhod.measurable_eval (T := 1) (E := ℝ) a))).aemeasurable
      · filter_upwards with f
        exact ENNReal.ofReal_lt_top
    simpa only [hrewrite, hrewrite'] using hIntConv H
  -- the codes only depend on the stopped path
  have hcodes_stop : ∀ f, NoNegJump f →
      codes f = codes (BGW.Skorokhod.stop (a : ℝ) f) := by
    intro f hf
    have hstop_noNeg : NoNegJump (BGW.Skorokhod.stop (a : ℝ) f) :=
      NoNegJump.stop hf ha0.le ha1.le
    apply Prod.ext
    · funext i j
      change G f i j = G (BGW.Skorokhod.stop (a : ℝ) f) i j
      rw [show G f i j = pathLoopDist (1 / 2) f (z i) (z j) from (hGij_eq i j f hf).symm,
        show G (BGW.Skorokhod.stop (a : ℝ) f) i j =
          pathLoopDist (1 / 2) (BGW.Skorokhod.stop (a : ℝ) f) (z i) (z j)
          from (hGij_eq i j _ hstop_noNeg).symm]
      exact (NoNegJump.pathLoopDist_stop hf (1 / 2) ha1.le (hza i) (hza j)).symm
    · funext i j
      change H f i j = H (BGW.Skorokhod.stop (a : ℝ) f) i j
      rw [show H f i j = labelCovariance (1 / 3) f (z i) (z j) from (hHij_eq i j f hf).symm,
        show H (BGW.Skorokhod.stop (a : ℝ) f) i j =
          labelCovariance (1 / 3) (BGW.Skorokhod.stop (a : ℝ) f) (z i) (z j)
          from (hHij_eq i j _ hstop_noNeg).symm]
      exact (NoNegJump.labelCovariance_stop hf (1 / 3) ha1.le (hza i) (hza j)).symm
  have hlaw_map_wQ : ∀ n, (wQ n).map Φ = (R n).map Φ := by
    intro n
    have hwQ_noNeg : ∀ᵐ f ∂wQ n, NoNegJump f :=
      (withDensity_absolutelyContinuous (Q n)
        (fun f => ENNReal.ofReal (w a n (f a)))).ae_le (hjQ n)
    have h_eq_wQ : Φ =ᵐ[wQ n] Ψp ∘ BGW.Skorokhod.stop (a : ℝ) := by
      filter_upwards [hwQ_noNeg] with f hf
      simp only [Φ, Ψp, Function.comp_apply, hcodes_stop f hf]
    have h_eq_R : Φ =ᵐ[R n] Ψp ∘ BGW.Skorokhod.stop (a : ℝ) := by
      filter_upwards [hjR n] with f hf
      simp only [Φ, Ψp, Function.comp_apply, hcodes_stop f hf]
    calc
      (wQ n).map Φ = (wQ n).map (Ψp ∘ BGW.Skorokhod.stop (a : ℝ)) :=
        Measure.map_congr h_eq_wQ
      _ = ((wQ n).map (BGW.Skorokhod.stop (a : ℝ))).map Ψp := by
            rw [Measure.map_map hΨp_meas hstop_meas]
      _ = ((R n).map (BGW.Skorokhod.stop (a : ℝ))).map Ψp := by
            rw [(hlaw a ha0 ha1 n).symm]
      _ = (R n).map (Ψp ∘ BGW.Skorokhod.stop (a : ℝ)) := by
            rw [Measure.map_map hΨp_meas hstop_meas]
      _ = (R n).map Φ := Measure.map_congr h_eq_R.symm
  have hlaw_map_wQ' : (wQ').map Φ = R'.map Φ := by
    have hwQ'_noNeg : ∀ᵐ f ∂wQ', NoNegJump f :=
      (withDensity_absolutelyContinuous Q'
        (fun f => ENNReal.ofReal (w' a (f a)))).ae_le hjQ'
    have h_eq_wQ' : Φ =ᵐ[wQ'] Ψp ∘ BGW.Skorokhod.stop (a : ℝ) := by
      filter_upwards [hwQ'_noNeg] with f hf
      simp only [Φ, Ψp, Function.comp_apply, hcodes_stop f hf]
    have h_eq_R' : Φ =ᵐ[R'] Ψp ∘ BGW.Skorokhod.stop (a : ℝ) := by
      filter_upwards [hjR'] with f hf
      simp only [Φ, Ψp, Function.comp_apply, hcodes_stop f hf]
    calc
      (wQ').map Φ = (wQ').map (Ψp ∘ BGW.Skorokhod.stop (a : ℝ)) :=
        Measure.map_congr h_eq_wQ'
      _ = ((wQ').map (BGW.Skorokhod.stop (a : ℝ))).map Ψp := by
            rw [Measure.map_map hΨp_meas hstop_meas]
      _ = (R'.map (BGW.Skorokhod.stop (a : ℝ))).map Ψp := by
            rw [(hlaw' a ha0 ha1).symm]
      _ = R'.map (Ψp ∘ BGW.Skorokhod.stop (a : ℝ)) := by
            rw [Measure.map_map hΨp_meas hstop_meas]
      _ = R'.map Φ := Measure.map_congr h_eq_R'.symm
  have hStep3 : TendstoInDistribution (fun _ (f : D 1 ℝ) => Φ f) atTop
      (fun f => Φ f) R R' := by
    refine ⟨fun _ => hΦ_meas.aemeasurable, hΦ_meas.aemeasurable, ?_⟩
    have h0 := hStep2.tendsto
    have hcongr : ∀ n, (⟨(wQ n).map Φ, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ × V)) =
        ⟨(R n).map Φ, inferInstance⟩ := by
      intro n
      exact Subtype.ext (hlaw_map_wQ n)
    have hlim : (⟨wQ'.map Φ, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ × V)) =
        ⟨R'.map Φ, inferInstance⟩ := Subtype.ext hlaw_map_wQ'
    simpa only [hcongr, hlim] using h0
  have hC : TendstoInDistribution
      (fun _ (f : D 1 ℝ) => (BGW.Skorokhod.stop (a : ℝ) f, codes f)) atTop
      (fun f => (BGW.Skorokhod.stop (a : ℝ) f,
        codes (BGW.Skorokhod.stop (a : ℝ) f))) R R' := by
    refine TendstoInDistribution.congr (fun _ => Filter.EventuallyEq.rfl) ?_ hStep3
    filter_upwards [hjR'] with f hf
    exact Prod.ext rfl (hcodes_stop f hf)
  have hπc : ∀ᵐ x ∂(R'.map (fun f : D 1 ℝ => f)),
      ContinuousAt (BGW.Skorokhod.stop (a : ℝ)) x := by
    rw [Measure.map_id']
    filter_upwards [hcontR'] with f hf
    exact continuousAt_stop (T := 1) (E := ℝ) (a := (a : ℝ)) ha0.le ha1.le hf
  have happrox : ∀ ε > 0, ∃ h : D 1 ℝ →ᵇ V,
      (R'.map (fun f => BGW.Skorokhod.stop (a : ℝ) f)) {y | ε < ‖codes y - h y‖} ≤
        ENNReal.ofReal ε := by
    intro ε hε
    exact exists_boundedContinuous_measure_sub_lt (ν := R'.map (BGW.Skorokhod.stop (a : ℝ)))
      (g := codes) hcodes_meas.aemeasurable hε
  have hFinal0 : TendstoInDistribution (fun _ (f : D 1 ℝ) => (f, codes f)) atTop
      (fun f => (f, codes (BGW.Skorokhod.stop (a : ℝ) f))) R R' :=
    tendstoInDistribution_prod_of_ae_continuous_of_approx
      (F := fun _ f => f) (F' := fun f => f) (C := fun _ f => codes f)
      (π := BGW.Skorokhod.stop (a : ℝ)) (g := codes)
      hR hstop_meas hπc hcodes_meas hC happrox
  have hFinal : TendstoInDistribution (fun _ (f : D 1 ℝ) => (f, codes f)) atTop
      (fun f => (f, codes f)) R R' := by
    refine TendstoInDistribution.congr (fun _ => Filter.EventuallyEq.rfl) ?_ hFinal0
    filter_upwards [hjR'] with f hf
    exact Prod.ext rfl (hcodes_stop f hf).symm
  have hTarget : TendstoInDistribution
      (fun _ (f : D 1 ℝ) =>
        (f, (fun i j : Fin q => pathLoopDist (1 / 2) f (z i) (z j)),
          fun i j : Fin q => labelCovariance (1 / 3) f (z i) (z j))) atTop
      (fun f : D 1 ℝ =>
        (f, (fun i j : Fin q => pathLoopDist (1 / 2) f (z i) (z j)),
          fun i j : Fin q => labelCovariance (1 / 3) f (z i) (z j))) R R' := by
    refine TendstoInDistribution.congr ?_ ?_ hFinal
    · intro n
      filter_upwards [hjR n] with f hf
      exact Prod.ext rfl (hcodes_eq f hf)
    · filter_upwards [hjR'] with f hf
      exact Prod.ext rfl (hcodes_eq f hf)
  simpa only [codeDist, codeCov] using hTarget

end LevyMaps
