module

public import LevyMaps.Proofs.Brownian.GaussianExcursion
public import LevyMaps.Proofs.Brownian.ContinuousExcursion
public import LevyMaps.Proofs.Labels.Uniqueness
public import BGW.ContinuumTrees.CodingScaling
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# The labelled excursion of a Lévy process without jumps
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

private lemma brownianFactor_sq (β : ℝ) (hβ : 0 < β) :
    brownianFactor β ^ 2 = √(2 * β) / 3 := by
  have h2β : 0 ≤ 2 * β := by positivity
  unfold brownianFactor
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hpow : ((2 * β) ^ (1 / 4 : ℝ)) ^ 2 = (2 * β) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul h2β]
    norm_num
  rw [hpow, Real.sqrt_eq_rpow]

private lemma isGaussianProcess_map_smul {μ : Measure C(I, ℝ)} {c : ℝ}
    (hμ : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ) :
    IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (μ.map (fun z : C(I, ℝ) => c • z)) := by
  let g : C(I, ℝ) → C(I, ℝ) := fun z => c • z
  have hg : Measurable g := (continuous_id.const_smul c).measurable
  change IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (μ.map g)
  constructor
  intro J
  let Y : C(I, ℝ) → (J → ℝ) := fun z => J.restrict (fun t : I => z t)
  have hY : Measurable Y := by
    rw [measurable_pi_iff]
    intro i
    simpa [Y, Finset.restrict_def] using ContinuousMap.measurable_eval (i : I)
  have hcomp : Y ∘ g = (fun v : J → ℝ => c • v) ∘ Y := by
    funext z
    ext i
    simp [Y, g, Finset.restrict_def]
  have h0 : HasGaussianLaw (Y ∘ g) μ := by
    rw [hcomp]
    exact (hμ.hasGaussianLaw J).fun_smul c
  exact ⟨hY.aemeasurable, by
    change IsGaussian ((μ.map g).map Y)
    rw [Measure.map_map hY hg]
    exact h0.isGaussian_map⟩

private lemma map_compProd_comap {Ω S E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace E]
    (μ : Measure Ω) [SFinite μ] (κ : Kernel S E) [IsSFiniteKernel κ]
    {Y : Ω → S} (hY : Measurable Y) :
    (μ ⊗ₘ κ.comap Y hY).map (fun p => (Y p.1, p.2)) = μ.map Y ⊗ₘ κ := by
  have hm : Measurable (fun p : Ω × E => (Y p.1, p.2)) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs,
    Measure.compProd_apply (hs.preimage hm),
    Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hY]
  rfl

/-- The labelled excursion of a Lévy process without jumps is the standard labelled Brownian
excursion, with the excursion multiplied by `√(2 β)` and the labels by `(2 β)^(1/4) / √3`. -/
theorem labelledLaw_eq_map (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (hBrownian : T.π = 0)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hSphere : BrownianMap.IsLabelledExcursionLaw B) :
    (L : Measure (D 1 ℝ × C(I, ℝ))) = (B : Measure (C(I, ℝ) × C(I, ℝ))).map
      (fun p => (ofContinuous (T := 1) (√(2 * T.β) • p.1), brownianFactor T.β • p.2)) := by
  have hβ : 0 < T.β := beta_pos hT hBrownian
  have hσ_nonneg : 0 ≤ √(2 * T.β) := Real.sqrt_nonneg _
  let ι : C(I, ℝ) → D 1 ℝ := fun e => ofContinuous (T := 1) (√(2 * T.β) • e)
  let b : ℝ := brownianFactor T.β
  let g : C(I, ℝ) → C(I, ℝ) := fun z => b • z
  have hι_meas : Measurable ι :=
    ((lipschitzWith_one_ofContinuous (T := (1 : ℝ)) (E := ℝ)).continuous.comp
      (continuous_id.const_smul (√(2 * T.β)))).measurable
  have hg_meas : Measurable g := (continuous_id.const_smul b).measurable
  have hE : (Q : Measure (D 1 ℝ)).map vervaatD =
      (StandardBrownianExcursion.law : Measure C(I, ℝ)).map ι := by
    exact excursionLaw_eq_brownianExcursion hT hX hint hQ hBrownian
  obtain ⟨κ, hκ_markov, hL_eq, hκprops⟩ := hL
  obtain ⟨κ', hκ'_markov, hB_eq, hκ'props⟩ := hSphere
  have : IsMarkovKernel κ := hκ_markov
  have : IsMarkovKernel κ' := hκ'_markov
  have hκprops_N :
      ∀ᵐ e ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)),
        IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (κ (ι e)) ∧
          (∀ t, ∫ z, z t ∂κ (ι e) = 0) ∧
            ∀ s t, ∫ z, z s * z t ∂κ (ι e) = labelCovariance (1 / 3) (ι e) s t := by
    rw [hE] at hκprops
    exact ae_of_ae_map hι_meas.aemeasurable hκprops
  have hae :
      ∀ᵐ e ∂(StandardBrownianExcursion.law : Measure C(I, ℝ)),
        (IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (κ (ι e)) ∧
          (∀ t, ∫ z, z t ∂κ (ι e) = 0) ∧
            ∀ s t, ∫ z, z s * z t ∂κ (ι e) = labelCovariance (1 / 3) (ι e) s t) ∧
          BrownianMap.IsBrownianLabelLaw e (κ' e) ∧ e 0 = 0 ∧ e 1 = 0 ∧
            ∀ t : I, 0 ≤ e t := by
    filter_upwards [hκprops_N, hκ'props,
      BGW.ContinuumTrees.StandardBrownianExcursion.ae_endpoints_nonneg] with e he h'e hend
    exact ⟨he, h'e, hend.1, hend.2.1, hend.2.2⟩
  have hae_eq :
      κ'.map g =ᵐ[(StandardBrownianExcursion.law : Measure C(I, ℝ))] κ.comap ι hι_meas := by
    filter_upwards [hae] with e he
    rw [Kernel.map_apply _ hg_meas, Kernel.comap_apply]
    symm
    rcases he with ⟨⟨hκe_gauss, hκe_mean, hκe_cov⟩, hκ'e, he0, _, henonneg⟩
    refine eq_of_isGaussianProcess hκe_gauss
      (isGaussianProcess_map_smul hκ'e.gaussian) hκe_mean ?_ ?_
    · intro t
      rw [integral_map hg_meas.aemeasurable
        (ContinuousMap.measurable_eval t).aestronglyMeasurable]
      have hfun : (fun z : C(I, ℝ) => (g z) t) = fun z : C(I, ℝ) => b * z t := by
        funext z
        simp [g]
      rw [hfun, integral_const_mul, hκ'e.mean t, mul_zero]
    · intro s t
      have hleft : ∫ w, w s * w t ∂(κ' e).map g =
          b ^ 2 * Coding.intervalMin e s t := by
        rw [integral_map (μ := κ' e) (f := fun w : C(I, ℝ) => w s * w t)
          hg_meas.aemeasurable
          ((ContinuousMap.measurable_eval s).mul
            (ContinuousMap.measurable_eval t)).aestronglyMeasurable]
        have hfun : (fun z : C(I, ℝ) => (g z) s * (g z) t) =
            fun z : C(I, ℝ) => b ^ 2 * (z s * z t) := by
          funext z
          simp [g]
          ring
        rw [hfun, integral_const_mul, hκ'e.covariance s t]
      have hright : ∫ w, w s * w t ∂κ (ι e) =
          (1 / 3) * Coding.intervalMin (√(2 * T.β) • e) s t := by
        rw [hκe_cov s t]
        change labelCovariance (1 / 3) (ofContinuous (T := 1) (√(2 * T.β) • e)) s t =
          (1 / 3) * Coding.intervalMin (√(2 * T.β) • e) s t
        rw [labelCovariance_ofContinuous (by simp [he0])
          (fun t => mul_nonneg hσ_nonneg (henonneg t))]
      rw [hright, hleft, Coding.intervalMin_smul e (√(2 * T.β)) hσ_nonneg s t]
      rw [show b ^ 2 = √(2 * T.β) / 3 from brownianFactor_sq T.β hβ]
      ring
  rw [hL_eq, hB_eq]
  change ((Q : Measure (D 1 ℝ)).map vervaatD) ⊗ₘ κ =
    ((StandardBrownianExcursion.law : Measure C(I, ℝ)) ⊗ₘ κ').map
      (fun p : C(I, ℝ) × C(I, ℝ) => (ι p.1, g p.2))
  rw [hE]
  rw [← map_compProd_comap (StandardBrownianExcursion.law : Measure C(I, ℝ)) κ hι_meas]
  rw [← Measure.compProd_congr (μ := (StandardBrownianExcursion.law : Measure C(I, ℝ))) hae_eq]
  rw [Measure.compProd_map (μ := (StandardBrownianExcursion.law : Measure C(I, ℝ))) (κ := κ') hg_meas]
  have hm1 : Measurable (fun p : C(I, ℝ) × C(I, ℝ) => (ι p.1, p.2)) :=
    (hι_meas.comp measurable_fst).prodMk measurable_snd
  have hm2 : Measurable (Prod.map (id : C(I, ℝ) → C(I, ℝ)) g) :=
    measurable_id.prodMap hg_meas
  rw [Measure.map_map hm1 hm2]
  rfl

end LevyMaps
