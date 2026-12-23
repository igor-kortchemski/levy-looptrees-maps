module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Proofs.Theorem12.CodeSpace
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Deterministic
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Joint convergence with the measured spaces
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical BoundedContinuousFunction

private lemma map_tendsto_of_continuousOn_support
    {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set X} (hS : IsClosed S)
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hμs : ∀ n, (μs n : Measure X) Sᶜ = 0)
    (hμS : (μ : Measure X) Sᶜ = 0)
    {f : X → Y} (hf : ContinuousOn f S) :
    Tendsto (fun n => (μs n).map f) atTop (𝓝 (μ.map f)) := by
  classical
  have hSmeas : MeasurableSet S := hS.measurableSet
  have hf_ae (ν : Measure X) (hν : ν Sᶜ = 0) : AEMeasurable f ν := by
    have hres : ν.restrict S = ν := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν)
    rw [← hres]
    exact hf.aemeasurable hSmeas
  have hf_ae_n : ∀ n, AEMeasurable f (μs n : Measure X) := fun n => hf_ae _ (hμs n)
  have hf_ae_lim : AEMeasurable f (μ : Measure X) := hf_ae _ hμS
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  let gS : S →ᵇ ℝ :=
    { toFun := fun p => φ (f p.1)
      continuous_toFun := φ.continuous.comp hf.domRestrict
      map_bounded' := ⟨2 * ‖φ‖, fun p q => by
        have hp : |φ (f p.1)| ≤ ‖φ‖ := by
          simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm (f p.1)
        have hq : |φ (f q.1)| ≤ ‖φ‖ := by
          simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm (f q.1)
        rw [Real.dist_eq]
        calc |φ (f p.1) - φ (f q.1)| ≤ |φ (f p.1)| + |φ (f q.1)| := by
              simpa using abs_sub_le (φ (f p.1)) 0 (φ (f q.1))
          _ ≤ ‖φ‖ + ‖φ‖ := add_le_add hp hq
          _ = 2 * ‖φ‖ := by ring⟩ }
  obtain ⟨G, -, hG⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed gS hS
  have hG_apply (p : X) (hp : p ∈ S) : G p = φ (f p) := by
    have := congrArg (fun g : S →ᵇ ℝ => g ⟨p, hp⟩) hG
    simpa [BoundedContinuousFunction.domRestrict_apply, gS] using this
  have hEq (P : ProbabilityMeasure X) (hP : (P : Measure X) Sᶜ = 0) :
      ∫ x, G x ∂(P : Measure X) = ∫ y, φ y ∂(P.map f : Measure Y) := by
    change ∫ x, (G : X → ℝ) x ∂(P : Measure X) =
      ∫ y, (φ : Y → ℝ) y ∂((P : Measure X).map f)
    rw [integral_map (hf_ae (P : Measure X) hP) φ.continuous.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr hP] with x hx
    exact hG_apply x hx
  have hconv := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) G
  have hEqLim := hEq μ hμS
  rw [show (∫ y, φ y ∂((μ.map f : ProbabilityMeasure Y) : Measure Y)) =
      ∫ x, G x ∂(μ : Measure X) from hEqLim.symm]
  refine hconv.congr' ?_
  filter_upwards with n
  exact hEq (μs n) (hμs n)

private lemma exists_measurable_factor_of_fiber_constant
    {X D Y : Type*}
    [MeasurableSpace X] [MeasurableSpace D] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace D] [StandardBorelSpace (X × D)]
    [Nonempty X] [Nonempty D] [Nonempty (X × D)]
    [StandardBorelSpace Y] [Nonempty Y] [TopologicalSpace Y] [BorelSpace Y]
    (μ : Measure (X × D)) [IsProbabilityMeasure μ]
    (F : X → Y) (g : X × D → Y) (hg : Measurable g)
    (hFg : g =ᵐ[μ] fun p => F p.1) :
    ∃ F' : X → Y, Measurable F' ∧ F' =ᵐ[μ.map Prod.fst] F := by
  classical
  let ν : Measure X := μ.map Prod.fst
  let K : Kernel X D := ProbabilityTheory.condDistrib Prod.snd Prod.fst μ
  have : IsMarkovKernel K := by dsimp [K]; infer_instance
  have : IsFiniteKernel K :=
    ⟨⟨1, ENNReal.one_lt_top, fun u => by simp⟩⟩
  let κ : Kernel X Y := ProbabilityTheory.condDistrib g Prod.fst μ
  have : IsMarkovKernel κ := by dsimp [κ]; infer_instance
  let κ2 : Kernel X Y := (K ⊗ₖ Kernel.deterministic g hg).map Prod.snd
  have : IsMarkovKernel κ2 := ProbabilityTheory.Kernel.IsMarkovKernel.map (K ⊗ₖ Kernel.deterministic g hg) measurable_snd
  have : IsFiniteKernel κ2 :=
    ⟨⟨1, ENNReal.one_lt_top, fun u => by simp⟩⟩
  have hK : ν ⊗ₘ K = μ := by
    have h := ProbabilityTheory.compProd_map_condDistrib
      (μ := μ) (X := Prod.fst) (Y := Prod.snd)
      measurable_fst.aemeasurable measurable_snd.aemeasurable
    change (μ.map Prod.fst) ⊗ₘ (ProbabilityTheory.condDistrib Prod.snd Prod.fst μ) = μ
    simpa using h
  have hκ2_apply (u : X) {s : Set Y} (hs : MeasurableSet s) :
      κ2 u s = K u {d | g (u, d) ∈ s} := by
    rw [Kernel.map_apply' _ measurable_snd u hs]
    change ((K ⊗ₖ Kernel.deterministic g hg) u) (Prod.snd ⁻¹' s) = _
    rw [Kernel.compProd_apply (measurable_snd hs) K (Kernel.deterministic g hg)]
    have hset : MeasurableSet {d : D | g (u, d) ∈ s} :=
      hs.preimage (hg.comp (measurable_const.prodMk measurable_id))
    have hfun : (fun d => (Kernel.deterministic g hg (u, d)) (Prod.mk d ⁻¹' (Prod.snd ⁻¹' s))) =
        {d : D | g (u, d) ∈ s}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext d
      rw [Kernel.deterministic_apply, Measure.dirac_apply]
      by_cases h : g (u, d) ∈ s <;> simp [Set.indicator, h]
    rw [hfun]
    exact lintegral_indicator_one (μ := K u) hset
  have hcomp : μ.map (fun p : X × D => (p.1, g p)) = ν ⊗ₘ κ2 := by
    apply Measure.ext
    intro s hs
    have hpre : MeasurableSet ((fun p : X × D => (p.1, g p)) ⁻¹' s) :=
      (measurable_fst.prodMk hg) hs
    rw [Measure.map_apply (measurable_fst.prodMk hg) hs, ← hK,
      Measure.compProd_apply hpre, Measure.compProd_apply hs]
    apply lintegral_congr
    intro u
    have ht : MeasurableSet (Prod.mk u ⁻¹' s) :=
      hs.preimage (measurable_const.prodMk measurable_id)
    rw [hκ2_apply u ht]
    congr 1
  have hκ_eq : κ =ᵐ[ν] κ2 := by
    have h := ProbabilityTheory.condDistrib_ae_eq_iff_measure_eq_compProd
      (μ := μ) (X := Prod.fst) (Y := g)
      measurable_fst.aemeasurable hg.aemeasurable (κ := κ2)
    exact h.mpr hcomp
  let Nbad : Set (X × D) := toMeasurable μ {p | g p ≠ F p.1}
  have hNbad_meas : MeasurableSet Nbad := measurableSet_toMeasurable _ _
  have hNbad_zero : μ Nbad = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hFg
  let E0 : Set (X × D) := Nbadᶜ
  have hE0_meas : MeasurableSet E0 := hNbad_meas.compl
  have hE0_full : ∀ᵐ p ∂μ, p ∈ E0 := by
    rw [ae_iff]
    have h : μ Nbad = 0 := hNbad_zero
    simpa [E0] using h
  have hE0_eq (p : X × D) (hp : p ∈ E0) : g p = F p.1 := by
    by_contra h
    have hmem : p ∈ Nbad := subset_toMeasurable μ {p | g p ≠ F p.1} h
    exact hp hmem
  have hK_ae : ∀ᵐ u ∂ν, K u {d | (u, d) ∈ E0} = 1 := by
    have h1 : ∀ᵐ u ∂ν, ∀ᵐ d ∂K u, (u, d) ∈ E0 := by
      apply Measure.ae_ae_of_ae_compProd
      simpa [hK] using hE0_full
    filter_upwards [h1] with u hu
    exact (mem_ae_iff_prob_eq_one (hE0_meas.preimage (measurable_const.prodMk measurable_id))).mp hu
  have hκ2_zero_one : ∀ᵐ u ∂ν, IsZeroOneMeasure (κ2 u) := by
    filter_upwards [hK_ae] with u hKu
    refine ⟨fun s hs => ?_⟩
    rw [hκ2_apply u hs]
    by_cases hFs : F u ∈ s
    · right
      have hsub : {d | (u, d) ∈ E0} ⊆ {d | g (u, d) ∈ s} := by
        intro d hd
        have hd' : g (u, d) ∈ s := by
          rw [hE0_eq (u, d) hd]
          exact hFs
        exact hd'
      have hle : (1 : ℝ≥0∞) ≤ K u {d | g (u, d) ∈ s} := by
        rw [← hKu]
        exact measure_mono hsub
      have hle1 : K u {d | g (u, d) ∈ s} ≤ 1 := by
        calc K u {d | g (u, d) ∈ s} ≤ K u univ := measure_mono (subset_univ _)
          _ = 1 := by simp
      exact le_antisymm hle1 hle
    · left
      have hdisj : {d | g (u, d) ∈ s} ⊆ {d | (u, d) ∉ E0} := by
        intro d hd hdE
        have hd' : g (u, d) ∈ s := hd
        have hFeq := hE0_eq (u, d) hdE
        exact hFs (hFeq ▸ hd')
      have hzero : K u {d | (u, d) ∉ E0} = 0 := by
        have hmeas : MeasurableSet {d : D | (u, d) ∈ E0} :=
          hE0_meas.preimage (measurable_const.prodMk measurable_id)
        have hcompl : K u {d | (u, d) ∉ E0} = K u {d | (u, d) ∈ E0}ᶜ := rfl
        rw [hcompl, measure_compl hmeas (measure_ne_top _ _), hKu]
        simp
      exact measure_mono_null hdisj hzero
  let bad : Set X := {u | ¬ IsZeroOneMeasure (κ2 u)}
  have hbad_zero : ν bad = 0 := ae_iff.mp hκ2_zero_one
  let N : Set X := toMeasurable ν bad
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_zero : ν N = 0 := by
    rw [measure_toMeasurable, hbad_zero]
  have hN_sub : bad ⊆ N := subset_toMeasurable ν bad
  let y0 : Y := Classical.ofNonempty
  have hex (u : X) (hu : u ∉ N) : ∃ y : Y, κ2 u = Measure.dirac y := by
    have hzo : IsZeroOneMeasure (κ2 u) := by
      by_contra h
      exact hu (hN_sub h)
    have : NeZero (κ2 u) := ⟨by
      intro hzero
      have huniv : (κ2 u) univ = 1 := by simp
      rw [hzero] at huniv
      simp at huniv⟩
    exact IsZeroOneMeasure.exists_eq_dirac
  let F' : X → Y := fun u => if hu : u ∈ N then y0 else Classical.choose (hex u hu)
  have hF'_spec (u : X) (hu : u ∉ N) : κ2 u = Measure.dirac (F' u) := by
    dsimp [F']
    rw [dite_eq_right hu]
    exact Classical.choose_spec (hex u hu)
  have hF'_pre (s : Set Y) (hs : MeasurableSet s) :
      F' ⁻¹' s = (Nᶜ ∩ {u | (κ2 u : Measure Y) s = 1}) ∪ (if y0 ∈ s then N else ∅) := by
    ext u
    rw [Set.mem_preimage]
    by_cases hu : u ∈ N
    · simp [F', hu, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    · have hspec := hF'_spec u hu
      have hmem : u ∈ (Nᶜ ∩ {u | (κ2 u : Measure Y) s = 1}) ∪ (if y0 ∈ s then N else ∅)
          ↔ (κ2 u : Measure Y) s = 1 := by
        simp [Set.mem_union, Set.mem_inter_iff, hu]
      rw [hmem]
      rw [hspec, Measure.dirac_apply' _ hs]
      by_cases hF : F' u ∈ s <;> simp [hF]
  have hF'_meas : Measurable F' := by
    apply measurable_of_isOpen
    intro s hs
    rw [hF'_pre s hs.measurableSet]
    refine MeasurableSet.union ?_ ?_
    · exact hN_meas.compl.inter
        ((κ2.measurable_coe hs.measurableSet) (measurableSet_singleton 1))
    · by_cases h : y0 ∈ s <;> simp [h, hN_meas]
  have hN_ae : ∀ᵐ u ∂ν, u ∉ N := by
    rw [ae_iff]
    simpa using hN_zero
  have hκ2_det : κ2 =ᵐ[ν] Kernel.deterministic F' hF'_meas := by
    filter_upwards [hN_ae] with u hu
    rw [hF'_spec u hu]
    rfl
  have hκ_det : κ =ᵐ[ν] Kernel.deterministic F' hF'_meas := hκ_eq.trans hκ2_det
  have hgraph : ν.map (fun u => (u, F' u)) = μ.map (fun p => (p.1, g p)) := by
    calc ν.map (fun u => (u, F' u))
        = ν ⊗ₘ Kernel.deterministic F' hF'_meas := (Measure.compProd_deterministic hF'_meas).symm
      _ = ν ⊗ₘ κ := (Measure.compProd_congr hκ_det).symm
      _ = μ.map (fun p => (p.1, g p)) := by
        change ν ⊗ₘ ProbabilityTheory.condDistrib g Prod.fst μ = _
        exact ProbabilityTheory.compProd_map_condDistrib
          (μ := μ) (X := Prod.fst) (Y := g)
          measurable_fst.aemeasurable hg.aemeasurable
  have hF'_eq_F : F' =ᵐ[ν] F := by
    filter_upwards [hK_ae, hN_ae] with u hKu hu
    have hdiracF : κ2 u = Measure.dirac (F u) := by
      apply Measure.ext
      intro s hs
      rw [hκ2_apply u hs, Measure.dirac_apply' _ hs]
      by_cases hFs : F u ∈ s
      · have hsub : {d | (u, d) ∈ E0} ⊆ {d | g (u, d) ∈ s} := by
          intro d hd
          have hd' : g (u, d) ∈ s := by
            rw [hE0_eq (u, d) hd]
            exact hFs
          exact hd' 
        have hle : (1 : ℝ≥0∞) ≤ K u {d | g (u, d) ∈ s} := by
          rw [← hKu]; exact measure_mono hsub
        have hle1 : K u {d | g (u, d) ∈ s} ≤ 1 := by
          calc K u {d | g (u, d) ∈ s} ≤ K u univ := measure_mono (subset_univ _)
            _ = 1 := by simp
        have hone : K u {d | g (u, d) ∈ s} = 1 := le_antisymm hle1 hle
        simp [hFs, hone]
      · have hdisj : {d | g (u, d) ∈ s} ⊆ {d | (u, d) ∉ E0} := by
          intro d hd hdE
          have hd' : g (u, d) ∈ s := hd
          have hFeq := hE0_eq (u, d) hdE
          exact hFs (hFeq ▸ hd')
        have hmeas : MeasurableSet {d : D | (u, d) ∈ E0} :=
          hE0_meas.preimage (measurable_const.prodMk measurable_id)
        have hzero : K u {d | (u, d) ∉ E0} = 0 := by
          have hcompl : K u {d | (u, d) ∉ E0} = K u {d | (u, d) ∈ E0}ᶜ := rfl
          rw [hcompl, measure_compl hmeas (measure_ne_top _ _), hKu]
          simp
        have hz : K u {d | g (u, d) ∈ s} = 0 := measure_mono_null hdisj hzero
        simp [hFs, hz]
    have hspec := hF'_spec u hu
    have hd : Measure.dirac (F' u) = Measure.dirac (F u) := by rw [← hspec, hdiracF]
    exact (dirac_eq_dirac_iff).mp hd
  exact ⟨F', hF'_meas, hF'_eq_F⟩

private lemma isTightMeasureSet_range_of_tendsto
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.IsCompletelyMetrizableSpace E] [SecondCountableTopology E]
    {P : ℕ → ProbabilityMeasure E} {P' : ProbabilityMeasure E}
    (h : Tendsto P atTop (𝓝 P')) :
    IsTightMeasureSet {μ : Measure E | μ ∈ Set.range fun n => (P n : Measure E)} := by
  let : MetricSpace E := TopologicalSpace.completelyMetrizableMetric E
  let : CompleteSpace E := TopologicalSpace.complete_completelyMetrizableMetric E
  have hK : IsCompact (insert P' (Set.range P)) := h.isCompact_insert_range
  have hc : IsCompact (closure (insert P' (Set.range P))) := by
    rw [hK.isClosed.closure_eq]
    exact hK
  have htight := isTightMeasureSet_of_isCompact_closure (𝓧 := E) (S := insert P' (Set.range P)) hc
  refine htight.subset ?_
  rintro μ ⟨n, rfl⟩
  exact ⟨P n, mem_insert_of_mem _ (mem_range_self n), rfl⟩

private lemma tendsto_triple_of_graph_limit
    {X D Y Z : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace D]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace.IsCompletelyMetrizableSpace Y] [SecondCountableTopology Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace.IsCompletelyMetrizableSpace Z] [SecondCountableTopology Z]
    {μs : ℕ → ProbabilityMeasure (X × D)} {μ : ProbabilityMeasure (X × D)}
    {Vs : ℕ → X × D → Y} {V : X × D → Y} {W : X × D → Z}
    (hVs : ∀ n, AEMeasurable (Vs n) (μs n)) (hV : AEMeasurable V μ)
    (hW : Measurable W)
    {F : X → Y} (hF : Measurable F)
    (hUV : Tendsto (fun n => (μs n).map (fun p => (p.1, Vs n p))) atTop
      (𝓝 (μ.map (fun p => (p.1, V p)))))
    (hUV_graph : μ.map (fun p => (p.1, V p)) = (μ.map Prod.fst).map (fun u => (u, F u)))
    (hUW : Tendsto (fun n => (μs n).map (fun p => (p.1, W p))) atTop
      (𝓝 (μ.map (fun p => (p.1, W p))))) :
    Tendsto (fun n => (μs n).map (fun p => ((p.1, Vs n p), W p))) atTop
      (𝓝 (μ.map (fun p => ((p.1, V p), W p)))) := by
  classical
  let α : ℕ → ProbabilityMeasure (X × Y) :=
    fun n => (μs n).map (fun p => (p.1, Vs n p))
  let β : ℕ → ProbabilityMeasure (X × Z) :=
    fun n => (μs n).map (fun p => (p.1, W p))
  let lam : ℕ → ProbabilityMeasure ((X × Y) × Z) :=
    fun n => (μs n).map (fun p => ((p.1, Vs n p), W p))
  have htriple_ae (n : ℕ) : AEMeasurable (fun p : X × D => ((p.1, Vs n p), W p)) (μs n) :=
    (measurable_fst.aemeasurable.prodMk (hVs n)).prodMk hW.aemeasurable
  have hfst_eq (n : ℕ) :
      Measure.fst (lam n : Measure ((X × Y) × Z)) = (α n : Measure (X × Y)) := by
    exact AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (htriple_ae n)
  have hfst_pm (n : ℕ) : (lam n).map Prod.fst = α n := by
    apply ProbabilityMeasure.toMeasure_injective
    exact hfst_eq n
  have hpairW_meas : Measurable (fun p : X × D => (p.1, W p)) := measurable_fst.prodMk hW
  have hsnd_eq (n : ℕ) :
      Measure.snd (lam n : Measure ((X × Y) × Z)) = ((β n).map Prod.snd : Measure Z) := by
    have h1 : Measure.snd (lam n : Measure ((X × Y) × Z)) =
        (μs n : Measure (X × D)).map (fun p => W p) := by
      exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (htriple_ae n)
    have h2 : ((β n).map Prod.snd : Measure Z) =
        (μs n : Measure (X × D)).map (fun p => W p) := by
      change (((μs n : Measure (X × D)).map (fun p => (p.1, W p))).map Prod.snd) = _
      rw [Measure.map_map measurable_snd hpairW_meas]
      rfl
    rw [h1, ← h2]
  let Sprob : Set (ProbabilityMeasure ((X × Y) × Z)) := Set.range lam
  let Scoe : Set (Measure ((X × Y) × Z)) :=
    {ν | ∃ p ∈ Sprob, ν = (p : Measure ((X × Y) × Z))}
  have hSfst : IsTightMeasureSet (Measure.fst '' Scoe) := by
    have hset : Measure.fst '' Scoe = Set.range fun n => (α n : Measure (X × Y)) := by
      ext ν
      constructor
      · rintro ⟨_, ⟨p, ⟨n, rfl⟩, rfl⟩, rfl⟩
        exact ⟨n, (hfst_eq n).symm⟩
      · rintro ⟨n, rfl⟩
        exact ⟨(lam n : Measure _), ⟨lam n, ⟨n, rfl⟩, rfl⟩, hfst_eq n⟩
    rw [hset]
    exact isTightMeasureSet_range_of_tendsto hUV
  have hSsnd : IsTightMeasureSet (Measure.snd '' Scoe) := by
    have hβsnd : Tendsto (fun n => (β n).map Prod.snd) atTop
        (𝓝 (((μ.map (fun p => (p.1, W p))) : ProbabilityMeasure (X × Z)).map Prod.snd)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hUW continuous_snd
    have hset : Measure.snd '' Scoe = Set.range fun n => ((β n).map Prod.snd : Measure Z) := by
      ext ν
      constructor
      · rintro ⟨_, ⟨p, ⟨n, rfl⟩, rfl⟩, rfl⟩
        exact ⟨n, (hsnd_eq n).symm⟩
      · rintro ⟨n, rfl⟩
        exact ⟨(lam n : Measure _), ⟨lam n, ⟨n, rfl⟩, rfl⟩, hsnd_eq n⟩
    rw [hset]
    exact isTightMeasureSet_range_of_tendsto hβsnd
  have htightCoe : IsTightMeasureSet Scoe := IsTightMeasureSet.prodMk hSfst hSsnd
  have hKcompact : IsCompact (closure Sprob) := by
    refine isCompact_closure_of_isTightMeasureSet (E := (X × Y) × Z) (S := Sprob) ?_
    have hset : {((ν : ProbabilityMeasure ((X × Y) × Z)) : Measure _) | ν ∈ Sprob} = Scoe := by
      ext ν
      constructor <;> rintro ⟨p, hp, rfl⟩ <;> exact ⟨p, hp, rfl⟩
    rwa [hset]
  -- target measure
  let μlimV : ProbabilityMeasure (X × Y) := μ.map (fun p => (p.1, V p))
  let μlimW : ProbabilityMeasure (X × Z) := μ.map (fun p => (p.1, W p))
  let μlimVW : ProbabilityMeasure ((X × Y) × Z) :=
    μ.map (fun p => ((p.1, V p), W p))
  -- V equals F of first coordinate μ-a.e.
  have hcF_meas : Measurable (fun u : X => (u, F u)) := measurable_id.prodMk hF
  have hUV_graph_m : ((μ : Measure (X × D)).map (fun p => (p.1, V p))) =
      ((μ : Measure (X × D)).map Prod.fst).map (fun u => (u, F u)) :=
    congrArg (fun P : ProbabilityMeasure (X × Y) => (P : Measure (X × Y))) hUV_graph
  have hVF : V =ᵐ[(μ : Measure (X × D))] fun p : X × D => F p.1 := by
    let gV : X × D → Y := hV.mk V
    have hgV_meas : Measurable gV := hV.measurable_mk
    have hgV_ae : V =ᵐ[(μ : Measure (X × D))] gV := hV.ae_eq_mk
    have hmap_g : (μ : Measure (X × D)).map (fun p => (p.1, V p)) =
        (μ : Measure (X × D)).map (fun p => (p.1, gV p)) := by
      apply Measure.map_congr
      filter_upwards [hgV_ae] with p hp
      simp [hp]
    have hgraph_g : (μ : Measure (X × D)).map (fun p => (p.1, gV p)) =
        ((μ : Measure (X × D)).map Prod.fst).map (fun u => (u, F u)) := by
      rw [← hmap_g, hUV_graph_m]
    have hGF_meas : MeasurableSet {q : X × Y | q.2 = F q.1} :=
      measurableSet_eq_fun measurable_snd (hF.comp measurable_fst)
    have hzero : (μ : Measure (X × D)) {p : X × D | gV p ≠ F p.1} = 0 := by
      have hcomp : ((μ : Measure (X × D)).map (fun p => (p.1, gV p)))
          {q : X × Y | q.2 ≠ F q.1} = 0 := by
        have htarget_meas : MeasurableSet {q : X × Y | q.2 ≠ F q.1} := hGF_meas.compl
        rw [hgraph_g, Measure.map_apply hcF_meas htarget_meas]
        have hpre : ((fun u : X => (u, F u)) ⁻¹' {q : X × Y | q.2 ≠ F q.1}) = ∅ := by
          ext u
          simp
        rw [hpre]
        simp
      have htarget_meas : MeasurableSet {q : X × Y | q.2 ≠ F q.1} := hGF_meas.compl
      have hmap_apply := Measure.map_apply
        (μ := (μ : Measure (X × D))) (measurable_fst.prodMk hgV_meas) htarget_meas
      rw [hcomp] at hmap_apply
      have hset : (fun p : X × D => (p.1, gV p)) ⁻¹' {q : X × Y | q.2 ≠ F q.1} =
          {p : X × D | gV p ≠ F p.1} := by
        ext p
        simp
      rw [hset] at hmap_apply
      exact hmap_apply.symm
    have hF_ae : ∀ᵐ p ∂(μ : Measure (X × D)), gV p = F p.1 := by
      rw [ae_iff]
      simpa using hzero
    filter_upwards [hgV_ae, hF_ae] with p hp hgF
    rw [hp, hgF]
  let φ : X × Z → (X × Y) × Z := fun q => ((q.1, F q.1), q.2)
  have hφ_meas : Measurable φ :=
    (measurable_fst.prodMk (hF.comp measurable_fst)).prodMk measurable_snd
  let ψ : (X × Y) × Z → X × Z := fun q => (q.1.1, q.2)
  have hψ_meas : Measurable ψ :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hψ_cont : Continuous ψ :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hUVW_graph : (μlimVW : Measure ((X × Y) × Z)) =
      (μlimW : Measure (X × Z)).map φ := by
    change (μ : Measure (X × D)).map (fun p => ((p.1, V p), W p)) =
      ((μ : Measure (X × D)).map (fun p => (p.1, W p))).map φ
    have hmap1 : (μ : Measure (X × D)).map (fun p => ((p.1, V p), W p)) =
        (μ : Measure (X × D)).map (fun p => ((p.1, F p.1), W p)) := by
      apply Measure.map_congr
      filter_upwards [hVF] with p hp
      simp [hp]
    rw [hmap1, Measure.map_map hφ_meas hpairW_meas]
    rfl
  have hψ_eq (n : ℕ) : (lam n).map ψ = β n := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((μs n : Measure (X × D)).map (fun p => ((p.1, Vs n p), W p))).map ψ =
      (μs n : Measure (X × D)).map (fun p => (p.1, W p))
    rw [AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable (htriple_ae n)]
    rfl
  have hGF_meas : MeasurableSet {q : X × Y | q.2 = F q.1} :=
    measurableSet_eq_fun measurable_snd (hF.comp measurable_fst)
  let G : Set ((X × Y) × Z) := {q | q.1 ∈ {q : X × Y | q.2 = F q.1}}
  have hG_meas : MeasurableSet G := measurable_fst hGF_meas
  have hμlimV_GF : (μlimV : Measure (X × Y)) {q : X × Y | q.2 = F q.1} = 1 := by
    rw [show (μlimV : Measure (X × Y)) = (μ : Measure (X × D)).map (fun p => (p.1, V p)) from rfl,
      hUV_graph_m, Measure.map_apply hcF_meas hGF_meas]
    have hpre : ((fun u : X => (u, F u)) ⁻¹' {q : X × Y | q.2 = F q.1}) = univ := by
      ext u
      simp
    rw [hpre, measure_univ]
  refine Filter.tendsto_of_subseq_tendsto ?_
  intro ns hns
  obtain ⟨P, hPmem, ms, hms, hPlim⟩ := hKcompact.tendsto_subseq
    (x := fun k => lam (ns k)) (fun k => subset_closure ⟨ns k, rfl⟩)
  refine ⟨ms, ?_⟩
  have hns' : Tendsto (fun k => ns (ms k)) atTop atTop := hns.comp hms.tendsto_atTop
  have hP_fst : P.map Prod.fst = μlimV := by
    have h1 : Tendsto (fun k => (lam (ns (ms k))).map Prod.fst) atTop (𝓝 (P.map Prod.fst)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPlim continuous_fst
    have h2 : Tendsto (fun k => (lam (ns (ms k))).map Prod.fst) atTop (𝓝 μlimV) := by
      have hcomp := hUV.comp hns'
      simpa [hfst_pm, Function.comp_def] using hcomp
    exact tendsto_nhds_unique h1 h2
  have hP_fst_m : (P : Measure ((X × Y) × Z)).map Prod.fst = (μlimV : Measure (X × Y)) :=
    congrArg (fun Q : ProbabilityMeasure (X × Y) => (Q : Measure (X × Y))) hP_fst
  have hP_ψ : P.map ψ = μlimW := by
    have h1 : Tendsto (fun k => (lam (ns (ms k))).map ψ) atTop (𝓝 (P.map ψ)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPlim hψ_cont
    have h2 : Tendsto (fun k => (lam (ns (ms k))).map ψ) atTop (𝓝 μlimW) := by
      have hcomp := hUW.comp hns'
      simpa [hψ_eq, Function.comp_def] using hcomp
    exact tendsto_nhds_unique h1 h2
  have hP_ψ_m : (P : Measure ((X × Y) × Z)).map ψ = (μlimW : Measure (X × Z)) :=
    congrArg (fun Q : ProbabilityMeasure (X × Z) => (Q : Measure (X × Z))) hP_ψ
  have hP_G' : (P : Measure ((X × Y) × Z)) G = 1 := by
    rw [show G = Prod.fst ⁻¹' {q : X × Y | q.2 = F q.1} from rfl,
      ← Measure.map_apply measurable_fst hGF_meas, hP_fst_m]
    exact hμlimV_GF
  have hP_G_ae : ∀ᵐ q ∂(P : Measure ((X × Y) × Z)), q ∈ G :=
    (mem_ae_iff_prob_eq_one hG_meas).mpr hP_G'
  have hP_eq : P = μlimVW := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext
    intro A hA
    let B : Set (X × Z) := φ ⁻¹' A
    have hB_meas : MeasurableSet B := hφ_meas hA
    have hGA : G ∩ A = G ∩ ψ ⁻¹' B := by
      ext q
      constructor
      · rintro ⟨hqG, hqA⟩
        refine ⟨hqG, ?_⟩
        change φ (ψ q) ∈ A
        have hq_eq : φ (ψ q) = q := by
          rcases q with ⟨⟨u, v⟩, w⟩
          change ((u, F u), w) = ((u, v), w)
          rw [show F u = v from hqG.symm]
        rwa [hq_eq]
      · rintro ⟨hqG, hqB⟩
        refine ⟨hqG, ?_⟩
        change φ (ψ q) ∈ A at hqB
        have hq_eq : φ (ψ q) = q := by
          rcases q with ⟨⟨u, v⟩, w⟩
          change ((u, F u), w) = ((u, v), w)
          rw [show F u = v from hqG.symm]
        rwa [hq_eq] at hqB
    calc (P : Measure ((X × Y) × Z)) A
        = (P : Measure ((X × Y) × Z)) (G ∩ A) :=
          (Measure.measure_inter_eq_of_ae hP_G_ae).symm
      _ = (P : Measure ((X × Y) × Z)) (G ∩ ψ ⁻¹' B) := by rw [hGA]
      _ = (P : Measure ((X × Y) × Z)) (ψ ⁻¹' B) :=
          Measure.measure_inter_eq_of_ae hP_G_ae
      _ = (P.map ψ : Measure (X × Z)) B :=
          (Measure.map_apply hψ_meas hB_meas).symm
      _ = (μlimW : Measure (X × Z)) B := by
          rw [show (P.map ψ : Measure (X × Z)) = (μlimW : Measure (X × Z)) from hP_ψ_m]
      _ = (μlimVW : Measure ((X × Y) × Z)) A := by
          rw [hUVW_graph, Measure.map_apply hφ_meas hA]
  change Tendsto (fun n => lam (ns (ms n))) atTop (𝓝 μlimVW)
  rw [← hP_eq]
  exact hPlim

/-- Convergence of the codes gives the joint convergence with the measured looptree and the measured map. -/
theorem tendstoInDistribution_mapAndLooptree
    (Λ : ℕ → ProbabilityMeasure MapCode) (Λ' : ProbabilityMeasure MapCode)
    (hΛ : Tendsto Λ atTop (𝓝 Λ'))
    (hd : ∀ j, ∀ᵐ p ∂(Λ j : Measure MapCode), p.2 ∈ pseudometricCodes)
    (hd' : ∀ᵐ p ∂(Λ' : Measure MapCode), p.2 ∈ pseudometricCodes)
    (hLoop : TendstoInDistribution (fun _ (p : MapCode) => labelledLooptree p.1) atTop
      (fun p => labelledLooptree p.1) (fun j => (Λ j : Measure MapCode)) (Λ' : Measure MapCode)) :
    TendstoInDistribution (fun _ => mapAndLooptree) atTop mapAndLooptree
      (fun j => (Λ j : Measure MapCode)) (Λ' : Measure MapCode) := by
  classical
  let V : MapCode → D 1 ℝ × MeasuredGHSpace.{0} × C(I, ℝ) :=
    fun p => labelledLooptree p.1
  let W : MapCode → C(I × I, ℝ) × MeasuredGHSpace.{0} :=
    fun p => (p.2, codeSpace p.2)
  have hV_ae : AEMeasurable V (Λ' : Measure MapCode) := hLoop.aemeasurable_limit
  let g : MapCode → D 1 ℝ × MeasuredGHSpace.{0} × C(I, ℝ) := hV_ae.mk V
  have hg_meas : Measurable g := hV_ae.measurable_mk
  have hg_ae : V =ᵐ[(Λ' : Measure MapCode)] g := hV_ae.ae_eq_mk
  let f0 : D 1 ℝ := ⟨fun _ => 0, IsCadlag.const⟩
  have : Nonempty (D 1 ℝ) := ⟨f0⟩
  have : Nonempty (C(I, ℝ)) := ⟨0⟩
  have : Nonempty (MeasuredGHSpace.{0}) :=
    ⟨(labelledLooptree (f0, (0 : C(I, ℝ)))).2.1⟩
  have hFg : g =ᵐ[(Λ' : Measure MapCode)] (fun p : MapCode => labelledLooptree p.1) := by
    filter_upwards [hg_ae.symm] with p hp
    exact hp
  obtain ⟨F', hF'_meas, hF'_eq⟩ := exists_measurable_factor_of_fiber_constant
    (μ := (Λ' : Measure MapCode))
    (F := labelledLooptree) (g := g) hg_meas hFg
  have hV_F' : V =ᵐ[(Λ' : Measure MapCode)] (fun p : MapCode => F' p.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hF'_eq] with p hp
    exact hp.symm
  have hcF'_meas : Measurable (fun u : D 1 ℝ × C(I, ℝ) => (u, F' u)) :=
    measurable_id.prodMk hF'_meas
  have hUV_graph : (Λ'.map (fun p : MapCode => (p.1, V p))) =
      ((Λ'.map Prod.fst).map (fun u => (u, F' u))) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (Λ' : Measure MapCode).map (fun p => (p.1, V p)) =
      ((Λ' : Measure MapCode).map Prod.fst).map (fun u => (u, F' u))
    have h1 : (Λ' : Measure MapCode).map (fun p => (p.1, V p)) =
        (Λ' : Measure MapCode).map (fun p => (p.1, F' p.1)) := by
      apply Measure.map_congr
      filter_upwards [hV_F'] with p hp
      simp [hp]
    rw [h1, Measure.map_map hcF'_meas measurable_fst]
    rfl
  -- joint convergence of p.1 and V
  let π : D 1 ℝ × MeasuredGHSpace.{0} × C(I, ℝ) → D 1 ℝ × C(I, ℝ) :=
    fun v => (v.1, v.2.2)
  let c : D 1 ℝ × MeasuredGHSpace.{0} × C(I, ℝ) →
      (D 1 ℝ × C(I, ℝ)) × (D 1 ℝ × MeasuredGHSpace.{0} × C(I, ℝ)) :=
    fun v => (π v, v)
  have hπ_cont : Continuous π :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hc_cont : Continuous c := hπ_cont.prodMk continuous_id
  have hUV0 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => (Λ n).map V) ((Λ').map V) hLoop.tendsto hc_cont
  have hUV_eq (n : ℕ) :
      ((Λ n).map V).map c = (Λ n).map (fun p : MapCode => (p.1, V p)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((Λ n : Measure MapCode)).map V).map c =
      (Λ n : Measure MapCode).map (fun p => (p.1, V p))
    rw [AEMeasurable.map_map_of_aemeasurable hc_cont.measurable.aemeasurable
      (hLoop.forall_aemeasurable n)]
    rfl
  have hUV_eq' :
      ((Λ').map V).map c = (Λ').map (fun p : MapCode => (p.1, V p)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((Λ' : Measure MapCode)).map V).map c =
      (Λ' : Measure MapCode).map (fun p => (p.1, V p))
    rw [AEMeasurable.map_map_of_aemeasurable hc_cont.measurable.aemeasurable hLoop.aemeasurable_limit]
    rfl
  have hUV : Tendsto (fun n => (Λ n).map (fun p : MapCode => (p.1, V p))) atTop
      (𝓝 ((Λ').map (fun p : MapCode => (p.1, V p)))) := by
    have h := hUV0
    -- rewrite both sides
    have h1 : Tendsto (fun n => ((Λ n).map V).map c) atTop
        (𝓝 (((Λ').map V).map c)) := hUV0
    simpa [hUV_eq, hUV_eq'] using h
  -- joint convergence of p.1 and W
  let S : Set MapCode := {p | p.2 ∈ pseudometricCodes}
  have hSclosed : IsClosed S :=
    isClosed_pseudometricCodes.preimage continuous_snd
  have hS_ae (n : ℕ) : (Λ n : Measure MapCode) Sᶜ = 0 := by
    dsimp [S]
    exact ae_iff.mp (hd n)
  have hS_ae' : (Λ' : Measure MapCode) Sᶜ = 0 := by
    dsimp [S]
    exact ae_iff.mp hd'
  have hcs : ContinuousOn (fun p : MapCode => codeSpace p.2) S :=
    continuousOn_codeSpace.comp continuous_snd.continuousOn (fun p hp => hp)
  have hfUW : ContinuousOn (fun p : MapCode => (p.1, W p)) S :=
    continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk hcs)
  have hUW : Tendsto (fun n => (Λ n).map (fun p : MapCode => (p.1, W p))) atTop
      (𝓝 ((Λ').map (fun p : MapCode => (p.1, W p)))) :=
    map_tendsto_of_continuousOn_support hSclosed hΛ hS_ae hS_ae' hfUW
  have hW_meas : Measurable W := measurable_snd.prodMk (measurable_codeSpace.comp measurable_snd)
  have hJoint := tendsto_triple_of_graph_limit
    (μs := fun n => Λ n) (μ := Λ')
    (Vs := fun _ => V) (V := V) (W := W)
    (fun n => hLoop.forall_aemeasurable n) hLoop.aemeasurable_limit hW_meas
    hF'_meas hUV hUV_graph hUW
  -- forget the first coordinate p.1
  let forget : ((D 1 ℝ × C(I, ℝ)) × (D 1 ℝ × MeasuredGHSpace.{0} × C(I, ℝ))) ×
      (C(I × I, ℝ) × MeasuredGHSpace.{0}) →
      (D 1 ℝ × MeasuredGHSpace.{0} × C(I, ℝ)) × (C(I × I, ℝ) × MeasuredGHSpace.{0}) :=
    fun q => (q.1.2, q.2)
  have hforget_cont : Continuous forget :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have hfinal0 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ hJoint hforget_cont
  have hEq (P : ProbabilityMeasure MapCode) (hVAe : AEMeasurable V P) :
      P.map mapAndLooptree =
        (P.map (fun p : MapCode => ((p.1, V p), W p))).map forget := by
    apply ProbabilityMeasure.toMeasure_injective
    change (P : Measure MapCode).map mapAndLooptree =
      (((P : Measure MapCode)).map (fun p => ((p.1, V p), W p))).map forget
    have hjoint_ae : AEMeasurable (fun p : MapCode => ((p.1, V p), W p)) P :=
      (measurable_fst.aemeasurable.prodMk hVAe).prodMk hW_meas.aemeasurable
    rw [AEMeasurable.map_map_of_aemeasurable hforget_cont.measurable.aemeasurable hjoint_ae]
    rfl
  have hseq (n : ℕ) : (Λ n).map mapAndLooptree =
      ((Λ n).map (fun p : MapCode => ((p.1, V p), W p))).map forget :=
    hEq (Λ n) (by simpa [V] using hLoop.forall_aemeasurable n)
  have hlim : (Λ').map mapAndLooptree =
      ((Λ').map (fun p : MapCode => ((p.1, V p), W p))).map forget :=
    hEq Λ' (by simpa [V] using hLoop.aemeasurable_limit)
  have hfinal : Tendsto (fun n => (Λ n).map mapAndLooptree) atTop
      (𝓝 ((Λ').map mapAndLooptree)) := by
    rw [hlim]
    exact hfinal0.congr' (Filter.Eventually.of_forall fun n => (hseq n).symm)
  refine ⟨?_, ?_, ?_⟩
  · intro n
    change AEMeasurable (fun p : MapCode => (labelledLooptree p.1, p.2, codeSpace p.2))
      (Λ n : Measure MapCode)
    exact (hLoop.forall_aemeasurable n).prodMk hW_meas.aemeasurable
  · change AEMeasurable (fun p : MapCode => (labelledLooptree p.1, p.2, codeSpace p.2))
      (Λ' : Measure MapCode)
    exact hLoop.aemeasurable_limit.prodMk hW_meas.aemeasurable
  · exact hfinal
end LevyMaps
