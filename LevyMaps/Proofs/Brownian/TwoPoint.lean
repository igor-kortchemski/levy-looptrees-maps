module

public import LevyMaps.Proofs.Brownian.LabelledExcursion
public import LevyMaps.Proofs.Brownian.ChainDistance
public import BrownianMap.Identification.TwoPointLaw
public import BrownianMap.Identification.SphereLimit
public import BrownianMap.Snake.Existence

/-!
# The two-point identity without jumps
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

private lemma dist_const_C_le (a b : ℝ) :
    dist (ContinuousMap.const I a) (ContinuousMap.const I b) ≤ |a - b| := by
  rw [ContinuousMap.dist_le (abs_nonneg _)]
  intro t
  simp [Real.dist_eq]

private lemma continuous_const_C :
    Continuous (fun a : ℝ => ContinuousMap.const I a) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
    simpa [Real.dist_eq] using dist_const_C_le a b).continuous

private lemma continuous_labelsAboveMin :
    Continuous (labelsAboveMin : C(I, ℝ) → C(I, ℝ)) := by
  unfold labelsAboveMin
  have hinf : Continuous (fun z : C(I, ℝ) => sInf (Set.range z)) := by
    simpa only [iInf] using BrownianMap.continuous_iInf_eval_code
  exact Continuous.sub continuous_id (continuous_const_C.comp hinf)

private lemma labelsAboveMin_smul_apply (z : C(I, ℝ)) {b : ℝ} (hb : 0 ≤ b) (t : I) :
    labelsAboveMin (b • z) t = b * (z t - ⨅ r : I, z r) := by
  unfold labelsAboveMin
  simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  change b * z t - sInf (Set.range fun r : I => b * z r) =
    b * (z t - ⨅ r : I, z r)
  have hsInf : sInf (Set.range fun r : I => b * z r) = b * ⨅ r : I, z r := by
    change (⨅ r : I, b * z r) = b * ⨅ r : I, z r
    rw [Real.mul_iInf_of_nonneg hb]
  rw [hsInf]
  ring

/-- The two-point identity for the labelled excursion of a Lévy process without jumps. -/
theorem reduction_brownianTwoPointIdentity (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (hBrownian : T.π = 0)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L) :
    BrownianTwoPointIdentity L := by
  obtain ⟨B₀, hB₀, -⟩ := BrownianMap.existsUnique_isLabelledExcursionLaw
  have hβ : 0 < T.β := beta_pos hT hBrownian
  let a : ℝ := √(2 * T.β)
  let b : ℝ := brownianFactor T.β
  have ha : 0 < a := by
    dsimp [a]
    exact Real.sqrt_pos.2 (by positivity)
  have hb : 0 < b := by
    dsimp [b]
    exact brownianFactor_pos hβ
  let F : C(I, ℝ) × C(I, ℝ) → D 1 ℝ × C(I, ℝ) := fun p =>
    (ofContinuous (T := 1) (a • p.1), b • p.2)
  have hcont_ofContinuous : Continuous (ofContinuous (T := 1) : C(I, ℝ) → D 1 ℝ) :=
    lipschitzWith_one_ofContinuous.continuous
  have hF_cont : Continuous F := by
    dsimp [F]
    have h1 : Continuous fun p : C(I, ℝ) × C(I, ℝ) =>
        ofContinuous (T := 1) (a • p.1) :=
      hcont_ofContinuous.comp ((continuous_const_smul a).comp continuous_fst)
    have h2 : Continuous fun p : C(I, ℝ) × C(I, ℝ) => b • p.2 :=
      (continuous_const_smul b).comp continuous_snd
    exact h1.prodMk h2
  have hF_meas : Measurable F := hF_cont.measurable
  have hof_inj : Function.Injective (ofContinuous (T := 1) : C(I, ℝ) → D 1 ℝ) := by
    intro f g h
    ext t
    exact DFunLike.congr_fun h t
  have hF_inj : Function.Injective F := by
    rintro ⟨e, z⟩ ⟨e', z'⟩ h
    dsimp [F] at h
    have h1 : ofContinuous (T := 1) (a • e) = ofContinuous (T := 1) (a • e') :=
      congrArg Prod.fst h
    have h2 : b • z = b • z' := congrArg Prod.snd h
    have he : e = e' := by
      apply ContinuousMap.ext
      intro t
      have h1t := congrArg (fun f : C(I, ℝ) => f t) (hof_inj h1)
      exact mul_left_cancel₀ ha.ne'
        (by simpa [ContinuousMap.smul_apply, smul_eq_mul] using h1t)
    have hz : z = z' := by
      apply ContinuousMap.ext
      intro t
      have h2t := congrArg (fun f : C(I, ℝ) => f t) h2
      exact mul_left_cancel₀ hb.ne'
        (by simpa [ContinuousMap.smul_apply, smul_eq_mul] using h2t)
    exact Prod.ext he hz
  let G : (C(I, ℝ) × C(I, ℝ)) × (I × I) → (D 1 ℝ × C(I, ℝ)) × (I × I) :=
    Prod.map F id
  have hG_cont : Continuous G := hF_cont.prodMap continuous_id
  have hG_inj : Function.Injective G := by
    rintro ⟨p, t⟩ ⟨q, u⟩ h
    dsimp [G] at h
    have h1 : F p = F q := congrArg (fun x : (D 1 ℝ × C(I, ℝ)) × (I × I) => x.1) h
    have h2 : t = u := congrArg (fun x : (D 1 ℝ × C(I, ℝ)) × (I × I) => x.2) h
    exact Prod.ext (hF_inj h1) h2
  have hPI : PolishSpace I := isClosed_Icc.polishSpace
  have hGemb : MeasurableEmbedding G := hG_cont.measurableEmbedding hG_inj
  let μ0 : Measure ((C(I, ℝ) × C(I, ℝ)) × (I × I)) :=
    (B₀ : Measure (C(I, ℝ) × C(I, ℝ))).prod (volume : Measure (I × I))
  let ℓ : Measure ((D 1 ℝ × C(I, ℝ)) × (I × I)) :=
    (L : Measure (D 1 ℝ × C(I, ℝ))).prod (volume : Measure (I × I))
  let A : ((D 1 ℝ × C(I, ℝ)) × (I × I)) → ℝ := fun p =>
    mapDistStar p.1.1 p.1.2 p.2.1 p.2.2
  let Z : ((D 1 ℝ × C(I, ℝ)) × (I × I)) → ℝ := fun p =>
    labelsAboveMin p.1.2 p.2.1
  have hLawG : ℓ = μ0.map G := by
    have hLmap := labelledLaw_eq_map hT hX hint hQ hBrownian hL hB₀
    have hprod := Measure.map_prod_map (μa := (B₀ : Measure (C(I, ℝ) × C(I, ℝ))))
      (μc := (volume : Measure (I × I))) (f := F) (g := id) hF_meas measurable_id
    dsimp [ℓ, μ0]
    rw [hLmap]
    simpa only [G, F, a, b, Measure.map_id] using hprod
  have hBpaths : ∀ᵐ p ∂(B₀ : Measure (C(I, ℝ) × C(I, ℝ))),
      p.1 0 = 0 ∧ ∀ t : I, 0 ≤ p.1 t := by
    have hfst : (B₀ : Measure (C(I, ℝ) × C(I, ℝ))).map Prod.fst =
        (StandardBrownianExcursion.law : Measure C(I, ℝ)) := by
      exact congrArg (fun μ : ProbabilityMeasure C(I, ℝ) => (μ : Measure C(I, ℝ)))
        hB₀.map_fst
    have haep : ∀ᵐ e ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)),
        e 0 = 0 ∧ ∀ t : I, 0 ≤ e t := by
      filter_upwards [StandardBrownianExcursion.ae_endpoints_nonneg] with e he
      exact ⟨he.1, he.2.2⟩
    rw [← hfst] at haep
    exact ae_of_ae_map measurable_fst.aemeasurable haep
  have hμ0paths : ∀ᵐ x ∂μ0, x.1.1 0 = 0 ∧ ∀ t : I, 0 ≤ x.1.1 t := by
    have hfst : μ0.map Prod.fst = (B₀ : Measure (C(I, ℝ) × C(I, ℝ))) := by
      simp [μ0]
    rw [← hfst] at hBpaths
    exact ae_of_ae_map measurable_fst.aemeasurable hBpaths
  have hDstar_meas : Measurable fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
      BrownianMap.dStar x.1.1 x.1.2 x.2.1 x.2.2 :=
    BrownianMap.measurable_dStar_joint
  have hDmin_meas : Measurable fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
      x.1.2 x.2.1 - ⨅ r : I, x.1.2 r := by
    have heval : Continuous fun p : C(I, ℝ) × I => p.1 p.2 := continuous_eval
    have hlabel : Continuous fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) => x.1.2 :=
      continuous_snd.comp continuous_fst
    have hfirst : Continuous fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) => x.1.2 x.2.1 :=
      heval.comp (hlabel.prodMk (continuous_fst.comp continuous_snd))
    have hsecond : Continuous fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
        ⨅ r : I, x.1.2 r :=
      BrownianMap.continuous_iInf_eval_code.comp hlabel
    exact (hfirst.sub hsecond).measurable
  have hDscaled :
      μ0.map (fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
        b * BrownianMap.dStar x.1.1 x.1.2 x.2.1 x.2.2) =
      μ0.map (fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
        b * (x.1.2 x.2.1 - ⨅ r : I, x.1.2 r)) := by
    have hDlaw := BrownianMap.dStar_twoPoint_law B₀ hB₀
    have hscaled := congrArg (fun ν : Measure ℝ => ν.map (fun y : ℝ => b * y)) hDlaw
    rw [Measure.map_map (measurable_const_mul b) hDstar_meas,
      Measure.map_map (measurable_const_mul b) hDmin_meas] at hscaled
    simpa [Function.comp_def] using hscaled
  have hA0_ae : (A ∘ G) =ᵐ[μ0]
      fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
        b * BrownianMap.dStar x.1.1 x.1.2 x.2.1 x.2.2 := by
    filter_upwards [hμ0paths] with x hx
    dsimp [A, G, F]
    have hae0 : (a • x.1.1) 0 = 0 := by
      simp [ContinuousMap.smul_apply, hx.1]
    have haenn : ∀ t : I, 0 ≤ (a • x.1.1) t := by
      intro t
      simpa [ContinuousMap.smul_apply, smul_eq_mul] using
        mul_nonneg ha.le (hx.2 t)
    rw [mapDistStar_eq_dStar hae0 haenn]
    rw [BrownianMap.dStar_smul _ _ ha hb.le]
  have hZ0_eq : (Z ∘ G) = fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
      b * (x.1.2 x.2.1 - ⨅ r : I, x.1.2 r) := by
    funext x
    dsimp [Z, G, F]
    exact labelsAboveMin_smul_apply x.1.2 hb.le x.2.1
  have hZ_meas : Measurable Z := by
    dsimp [Z]
    have hlabel : Continuous fun p : (D 1 ℝ × C(I, ℝ)) × (I × I) => p.1.2 :=
      continuous_snd.comp continuous_fst
    have hpair : Continuous fun p : (D 1 ℝ × C(I, ℝ)) × (I × I) =>
        (labelsAboveMin p.1.2, p.2.1) :=
      (continuous_labelsAboveMin.comp hlabel).prodMk (continuous_fst.comp continuous_snd)
    have heval : Continuous fun q : C(I, ℝ) × I => q.1 q.2 := continuous_eval
    exact (heval.comp hpair).measurable
  have hA0_meas : AEMeasurable (A ∘ G) μ0 := by
    have hcomp : Measurable fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
        b * BrownianMap.dStar x.1.1 x.1.2 x.2.1 x.2.2 :=
      (measurable_const_mul b).comp hDstar_meas
    exact hcomp.aemeasurable.congr hA0_ae.symm
  have hAC : μ0.map (A ∘ G) = μ0.map (Z ∘ G) := by
    calc
      μ0.map (A ∘ G) = μ0.map (fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
          b * BrownianMap.dStar x.1.1 x.1.2 x.2.1 x.2.2) :=
        Measure.map_congr hA0_ae
      _ = μ0.map (fun x : (C(I, ℝ) × C(I, ℝ)) × (I × I) =>
          b * (x.1.2 x.2.1 - ⨅ r : I, x.1.2 r)) := hDscaled
      _ = μ0.map (Z ∘ G) :=
        (Measure.map_congr (Filter.EventuallyEq.of_eq hZ0_eq)).symm
  have hA_meas : AEMeasurable A ℓ := by
    rw [hLawG]
    exact (hGemb.aemeasurable_map_iff (f := G) (g := A) (μ := μ0)).2 hA0_meas
  have hA_measG : AEMeasurable A (μ0.map G) := by
    rwa [← hLawG]
  have hZ_measG : AEMeasurable Z (μ0.map G) := hZ_meas.aemeasurable
  have hG_aemeas : AEMeasurable G μ0 := hG_cont.measurable.aemeasurable
  have hmapℓ : ℓ.map A = ℓ.map Z := by
    rw [hLawG]
    rw [AEMeasurable.map_map_of_aemeasurable hA_measG hG_aemeas]
    rw [AEMeasurable.map_map_of_aemeasurable hZ_measG hG_aemeas]
    exact hAC
  unfold BrownianTwoPointIdentity MapStarTwoPointIdentity
  dsimp only
  exact ⟨hA_meas, hZ_meas.aemeasurable, hmapℓ⟩

end LevyMaps
