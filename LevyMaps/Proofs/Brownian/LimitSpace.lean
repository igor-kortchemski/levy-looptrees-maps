module

public import LevyMaps.Proofs.Brownian.LabelledExcursion
public import LevyMaps.Proofs.Brownian.ChainDistance
public import LevyMaps.Proofs.Theorem12.CodeSpace

/-!
# The limit space without jumps
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.ContinuumTrees
open scoped unitInterval NNReal ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))} {B : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
  {Λ : ProbabilityMeasure MapCode}

private lemma measurableEmbedding_brownianMap {T : LevyTriple} (hβ : 0 < T.β) :
    MeasurableEmbedding (fun p : C(I, ℝ) × C(I, ℝ) =>
      (ofContinuous (T := 1) (√(2 * T.β) • p.1), brownianFactor T.β • p.2)) := by
  have hσ : 0 < √(2 * T.β) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < brownianFactor T.β := brownianFactor_pos hβ
  have hcont : Continuous (fun p : C(I, ℝ) × C(I, ℝ) =>
      (ofContinuous (T := 1) (√(2 * T.β) • p.1), brownianFactor T.β • p.2)) :=
    ((BGW.Skorokhod.lipschitzWith_one_ofContinuous (T := 1) (E := ℝ)).continuous.comp
      (continuous_const_smul _)).prodMap (continuous_const_smul _)
  apply Continuous.measurableEmbedding hcont
  intro p q h
  have h1 : ofContinuous (T := 1) (√(2 * T.β) • p.1) =
      ofContinuous (T := 1) (√(2 * T.β) • q.1) := congrArg Prod.fst h
  have h1' : √(2 * T.β) • p.1 = √(2 * T.β) • q.1 :=
    (BGW.Skorokhod.isClosedEmbedding_ofContinuous (T := 1) (E := ℝ)).injective h1
  have h2 : brownianFactor T.β • p.2 = brownianFactor T.β • q.2 := congrArg Prod.snd h
  have hp1 : p.1 = q.1 := by
    have := congrArg (fun f : C(I, ℝ) => (√(2 * T.β))⁻¹ • f) h1'
    simpa only [inv_smul_smul₀ hσ.ne'] using this
  have hp2 : p.2 = q.2 := by
    have := congrArg (fun f : C(I, ℝ) => (brownianFactor T.β)⁻¹ • f) h2
    simpa only [inv_smul_smul₀ hb.ne'] using this
  exact Prod.ext hp1 hp2

private lemma measurable_brownianMapCode (b : ℝ) :
    Measurable (fun p : C(I, ℝ) × C(I, ℝ) =>
      b • (BrownianMap.dStarCode p.1 p.2).1) := by
  have h := measurable_subtype_coe.comp BrownianMap.measurable_dStarCode
  exact h.const_smul b

private lemma smul_mem_pseudometricCodes {b : ℝ} (hb : 0 ≤ b) {c : C(I × I, ℝ)}
    (hc : c ∈ pseudometricCodes) : b • c ∈ pseudometricCodes := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    simp [ContinuousMap.smul_apply, smul_eq_mul, hc.1 s]
  · intro s t
    simp [ContinuousMap.smul_apply, hc.2.1]
  · intro s t u
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hc.2.2 s t u) hb

private lemma mapDistStar_scaled_eq_dStar_smul {β : ℝ} (hβ : 0 < β)
    {e z : C(I, ℝ)} (h0 : e 0 = 0) (hnonneg : ∀ t : I, 0 ≤ e t) (s t : I) :
    mapDistStar (ofContinuous (T := 1) (√(2 * β) • e))
        (brownianFactor β • z) s t =
      (brownianFactor β • (BrownianMap.dStarCode e z).1) (s, t) := by
  have hσ : 0 < √(2 * β) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 ≤ brownianFactor β := (brownianFactor_pos hβ).le
  have h0' : (√(2 * β) • e) 0 = 0 := by simp [h0]
  have hnonneg' : ∀ t : I, 0 ≤ (√(2 * β) • e) t := fun t => by
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_nonneg hσ.le (hnonneg t)
  calc
    mapDistStar (ofContinuous (T := 1) (√(2 * β) • e))
        (brownianFactor β • z) s t
      = BrownianMap.dStar (√(2 * β) • e) (brownianFactor β • z) s t :=
        mapDistStar_eq_dStar h0' hnonneg' (brownianFactor β • z) s t
    _ = brownianFactor β * BrownianMap.dStar e z s t :=
        BrownianMap.dStar_smul e z hσ hb s t
    _ = (brownianFactor β • (BrownianMap.dStarCode e z).1) (s, t) := by
        simp [ContinuousMap.smul_apply, smul_eq_mul]


/-- The joint law of the labelled excursion and its chain distance, without jumps, as the image of the
standard labelled Brownian excursion. -/
theorem mapStarLaw_eq_map (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (hBrownian : T.π = 0)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hSphere : BrownianMap.IsLabelledExcursionLaw B) (hΛ : IsMapStarLaw L Λ) :
    (Λ : Measure MapCode) = (B : Measure (C(I, ℝ) × C(I, ℝ))).map (fun p =>
      ((ofContinuous (T := 1) (√(2 * T.β) • p.1), brownianFactor T.β • p.2),
        brownianFactor T.β • (BrownianMap.dStarCode p.1 p.2).1)) := by
  have hβ : 0 < T.β := beta_pos hT hBrownian
  let F : C(I, ℝ) × C(I, ℝ) → D 1 ℝ × C(I, ℝ) := fun p =>
    (ofContinuous (T := 1) (√(2 * T.β) • p.1), brownianFactor T.β • p.2)
  let c : C(I, ℝ) × C(I, ℝ) → C(I × I, ℝ) := fun p =>
    brownianFactor T.β • (BrownianMap.dStarCode p.1 p.2).1
  have hFemb : MeasurableEmbedding F := measurableEmbedding_brownianMap hβ
  have hcmeas : Measurable c := measurable_brownianMapCode (brownianFactor T.β)
  obtain ⟨Φ, hΦmeas, hΦcomp⟩ := hFemb.exists_measurable_extend hcmeas fun _ => ⟨0⟩
  have hΦF : ∀ q, Φ (F q) = c q := fun q => congrFun hΦcomp q
  have hL_eq : (L : Measure (D 1 ℝ × C(I, ℝ))) =
      (B : Measure (C(I, ℝ) × C(I, ℝ))).map F :=
    labelledLaw_eq_map hT hX hint hQ hBrownian hL hSphere
  obtain ⟨κ, hκ, hBeq, hlabel⟩ := hSphere
  let S₁ : Set (C(I, ℝ)) := {e | e 0 = 0 ∧ ∀ t : I, 0 ≤ e t}
  have hS₁meas : MeasurableSet S₁ := by
    have h : S₁ = {e : C(I, ℝ) | e 0 = 0} ∩
        ⋂ t : I, {e : C(I, ℝ) | 0 ≤ e t} := by
      ext e
      simp [S₁]
    rw [h]
    exact (isClosed_eq (continuous_eval_const (0 : I)) continuous_const).measurableSet.inter
      (isClosed_iInter fun t => isClosed_le continuous_const
        (continuous_eval_const t)).measurableSet
  have hB_S₁ : ∀ᵐ q ∂(B : Measure (C(I, ℝ) × C(I, ℝ))), q.1 ∈ S₁ := by
    rw [hBeq]
    refine Measure.ae_compProd_of_ae_fst κ hS₁meas ?_
    filter_upwards [StandardBrownianExcursion.ae_endpoints_nonneg] with e he
    exact ⟨he.1, he.2.2⟩
  let U : Set (C(I, ℝ) × C(I, ℝ)) := {q | q.1 ∈ S₁}
  let Tset : Set (D 1 ℝ × C(I, ℝ)) := F '' U
  have hUmeas : MeasurableSet U := hS₁meas.preimage measurable_fst
  have hTmeas : MeasurableSet Tset := hFemb.measurableSet_image' hUmeas
  have hBT : ∀ᵐ p ∂(B : Measure (C(I, ℝ) × C(I, ℝ))).map F, p ∈ Tset := by
    refine (ae_map_iff (f := F) (μ := (B : Measure (C(I, ℝ) × C(I, ℝ))))
      (p := fun p : D 1 ℝ × C(I, ℝ) => p ∈ Tset)
      hFemb.measurable.aemeasurable hTmeas).mpr ?_
    filter_upwards [hB_S₁] with q hq
    exact ⟨q, hq, rfl⟩
  have hL_T : ∀ᵐ p ∂(L : Measure (D 1 ℝ × C(I, ℝ))), p ∈ Tset := by
    rw [hL_eq]
    exact hBT
  have hΛ_fst_T : ∀ᵐ p ∂(Λ : Measure MapCode), p.1 ∈ Tset := by
    refine (ae_map_iff (f := Prod.fst) (μ := (Λ : Measure MapCode))
      (p := fun y : D 1 ℝ × C(I, ℝ) => y ∈ Tset)
      measurable_fst.aemeasurable hTmeas).mp ?_
    rw [hΛ.1]
    exact hL_T
  have hΛ_second : ∀ᵐ p ∂(Λ : Measure MapCode), p.2 = Φ p.1 := by
    filter_upwards [hΛ.2, hΛ_fst_T] with p hp hTp
    obtain ⟨q, hqU, hqF⟩ := hTp
    have hp1 : p.1 = F q := hqF.symm
    apply ContinuousMap.ext
    rintro ⟨s, t⟩
    have hmap : mapDistStar p.1.1 p.1.2 s t =
        (brownianFactor T.β • (BrownianMap.dStarCode q.1 q.2).1) (s, t) := by
      rw [hp1]
      exact mapDistStar_scaled_eq_dStar_smul hβ hqU.1 hqU.2 s t
    have hphi : Φ p.1 (s, t) =
        (brownianFactor T.β • (BrownianMap.dStarCode q.1 q.2).1) (s, t) := by
      rw [hp1, hΦF q]
    rw [hp s t, hmap, hphi]
  have hΛ_id : ∀ᵐ p ∂(Λ : Measure MapCode), p = (p.1, Φ p.1) := by
    filter_upwards [hΛ_second] with p hp
    exact Prod.ext rfl hp
  change (Λ : Measure MapCode) = (B : Measure (C(I, ℝ) × C(I, ℝ))).map
    (fun p => (F p, c p))
  calc
    (Λ : Measure MapCode) = (Λ : Measure MapCode).map id := Measure.map_id.symm
    _ = (Λ : Measure MapCode).map (fun p : MapCode => (p.1, Φ p.1)) :=
        Measure.map_congr hΛ_id
    _ = ((Λ : Measure MapCode).map Prod.fst).map
          (fun p : D 1 ℝ × C(I, ℝ) => (p, Φ p)) :=
        (Measure.map_map (measurable_id.prodMk hΦmeas) measurable_fst).symm
    _ = (L : Measure (D 1 ℝ × C(I, ℝ))).map
          (fun p : D 1 ℝ × C(I, ℝ) => (p, Φ p)) := by rw [hΛ.1]
    _ = (B : Measure (C(I, ℝ) × C(I, ℝ))).map
          ((fun p : D 1 ℝ × C(I, ℝ) => (p, Φ p)) ∘ F) := by
        rw [hL_eq]
        exact Measure.map_map (measurable_id.prodMk hΦmeas) hFemb.measurable
    _ = (B : Measure (C(I, ℝ) × C(I, ℝ))).map (fun q => (F q, c q)) := by
        apply Measure.map_congr
        filter_upwards with q
        change (F q, Φ (F q)) = (F q, c q)
        rw [hΦF q]

/-- The space coded by a multiple of the chain distance is the scaled sphere. -/
theorem codeSpace_smul_dStarCode {b : ℝ} (hb : 0 < b) (p : C(I, ℝ) × C(I, ℝ)) :
    codeSpace (b • (BrownianMap.dStarCode p.1 p.2).1) =
      MeasuredGHSpace.scale b hb (BrownianMap.sphere p) := by
  let d0 := BrownianMap.dStarCode p.1 p.2
  let c := b • d0.1
  have hc : c ∈ pseudometricCodes :=
    smul_mem_pseudometricCodes hb.le ⟨d0.2.self, d0.2.comm, d0.2.triangle⟩
  let d : CodedMetricMeasure.ContinuousPseudometric I := codePseudometric c hc
  have hsphere : BrownianMap.sphere p = toMeasuredGHSpace d0.compactMeasuredSpace := rfl
  apply eq_of_dist_eq_zero
  change dist (codeSpace c) (MeasuredGHSpace.scale b hb (BrownianMap.sphere p)) = 0
  rw [codeSpace, dite_eq_left hc, hsphere, MeasuredGHSpace.scale_toMeasuredGHSpace,
    MeasuredGHSpace.dist_toMeasuredGHSpace]
  let pMap : I → CodedMetricMeasure.Space d := CodedMetricMeasure.project d
  let qMap : I → ScaledMetric ⟨b, hb⟩ d0.Quotient :=
    fun s => ScaledMetric.toScaled ⟨b, hb⟩ (d0.proj s)
  have hXlaw : ((quotientSpace d).law : Measure (quotientSpace d)) =
      (volume : Measure I).map pMap := rfl
  have hYlaw : ((CompactMeasuredSpace.scale b hb d0.compactMeasuredSpace).law :
      Measure (CompactMeasuredSpace.scale b hb d0.compactMeasuredSpace)) =
      (volume : Measure I).map qMap := by
    change (((volume : Measure I).map d0.proj).map
      (ScaledMetric.toScaled ⟨b, hb⟩)) = (volume : Measure I).map qMap
    have hmap := Measure.map_map (μ := (volume : Measure I)) (f := d0.proj)
      (g := ScaledMetric.toScaled ⟨b, hb⟩)
      (ScaledMetric.measurable_toScaled ⟨b, hb⟩)
      (BrownianMap.PseudometricCode.continuous_proj d0).measurable
    simpa only [qMap, Function.comp_def] using hmap
  have hpmeas : Measurable pMap := CodedMetricMeasure.measurable_project d
  have hqmeas : Measurable qMap :=
    (ScaledMetric.measurable_toScaled ⟨b, hb⟩).comp
      (BrownianMap.PseudometricCode.continuous_proj d0).measurable
  have hpsurj : Function.Surjective pMap := CodedMetricMeasure.project_surjective d
  have hqsurj : Function.Surjective qMap := by
    intro y
    obtain ⟨s, hs⟩ := d0.proj_surjective (ScaledMetric.ofScaled ⟨b, hb⟩ y)
    exact ⟨s, congrArg (ScaledMetric.toScaled ⟨b, hb⟩) hs⟩
  have hle : ghpDistance ((volume : Measure I).map pMap)
      ((volume : Measure I).map qMap) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε2 : 0 < ε / 2 := by linarith
    have hdis : ∀ s t : I,
        |dist (pMap s) (pMap t) - dist (qMap s) (qMap t)| ≤ 2 * (ε / 2) := by
      intro s t
      have hp : dist (pMap s) (pMap t) = c (s, t) :=
        CodedMetricMeasure.dist_project d s t
      have hq : dist (qMap s) (qMap t) = b * d0.1 (s, t) := by
        simpa only [qMap, ScaledMetric.dist_toScaled] using
          congrArg (fun x => b * x) (BrownianMap.PseudometricCode.dist_proj d0 s t)
      have hc_apply : c (s, t) = b * d0.1 (s, t) := by
        simp only [c, ContinuousMap.smul_apply, smul_eq_mul]
      rw [hp, hq, hc_apply, sub_self, abs_zero]
      linarith
    have hmap := BGW.MetricMeasure.ghpDistance_map_le_of_distortion
      (volume : Measure I) pMap qMap hpmeas hqmeas hpsurj hqsurj hε2 hdis
    linarith
  change ghpDistance (((quotientSpace d).law : Measure (quotientSpace d)))
    (((CompactMeasuredSpace.scale b hb d0.compactMeasuredSpace).law :
      Measure (CompactMeasuredSpace.scale b hb d0.compactMeasuredSpace))) = 0
  rw [hXlaw, hYlaw]
  exact le_antisymm hle (ghpDistance_nonneg _ _)

/-- Without jumps, the space coded by the chain distance is the scaled Brownian sphere. -/
theorem map_codeSpace_eq_scaledSphereLaw (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (hBrownian : T.π = 0)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hSphere : BrownianMap.IsLabelledExcursionLaw B) (hΛ : IsMapStarLaw L Λ) :
    (Λ.map fun p => codeSpace p.2) = scaledSphereLaw T.β (beta_pos hT hBrownian) B := by
  apply ProbabilityMeasure.toMeasure_injective
  have hβ : 0 < T.β := beta_pos hT hBrownian
  have hFemb : MeasurableEmbedding (fun p : C(I, ℝ) × C(I, ℝ) =>
      (ofContinuous (T := 1) (√(2 * T.β) • p.1), brownianFactor T.β • p.2)) :=
    measurableEmbedding_brownianMap hβ
  have hcmeas : Measurable (fun p : C(I, ℝ) × C(I, ℝ) =>
      brownianFactor T.β • (BrownianMap.dStarCode p.1 p.2).1) :=
    measurable_brownianMapCode (brownianFactor T.β)
  calc
    ((Λ.map fun p => codeSpace p.2 : ProbabilityMeasure MeasuredGHSpace.{0}) :
        Measure MeasuredGHSpace.{0})
      = (Λ : Measure MapCode).map (fun p => codeSpace p.2) := rfl
    _ = ((B : Measure (C(I, ℝ) × C(I, ℝ))).map
          (fun p => ((ofContinuous (T := 1) (√(2 * T.β) • p.1),
            brownianFactor T.β • p.2),
            brownianFactor T.β • (BrownianMap.dStarCode p.1 p.2).1))).map
          (fun p => codeSpace p.2) := by
        rw [mapStarLaw_eq_map hT hX hint hQ hBrownian hL hSphere hΛ]
    _ = (B : Measure (C(I, ℝ) × C(I, ℝ))).map
          (fun p => codeSpace
            (brownianFactor T.β • (BrownianMap.dStarCode p.1 p.2).1)) := by
        exact Measure.map_map (measurable_codeSpace.comp measurable_snd)
          (hFemb.measurable.prodMk hcmeas)
    _ = (B : Measure (C(I, ℝ) × C(I, ℝ))).map
          (fun p => MeasuredGHSpace.scale (brownianFactor T.β)
            (brownianFactor_pos hβ) (BrownianMap.sphere p)) := by
        apply Measure.map_congr
        filter_upwards with p
        exact codeSpace_smul_dStarCode (brownianFactor_pos hβ) p
    _ = ((B : Measure (C(I, ℝ) × C(I, ℝ))).map BrownianMap.sphere).map
          (MeasuredGHSpace.scale (brownianFactor T.β) (brownianFactor_pos hβ)) := by
        exact (Measure.map_map (MeasuredGHSpace.measurable_scale _ _)
          BrownianMap.measurable_sphere).symm
    _ = (scaledSphereLaw T.β hβ B : Measure MeasuredGHSpace.{0}) := rfl

end LevyMaps
