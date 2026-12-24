module

public import LevyMaps.Proofs.Brownian.GaussianBridge
public import LevyMaps.Statements.BrownianSphere
public import BGW.Skorokhod.VervaatComparison
public import BGW.StableTrees.BrownianExcursion
public import BGW.StableTrees.BrownianIdentification
public import BGW.ContinuumTrees.StandardBrownianExcursion

/-!
# The excursion of a Lévy process without jumps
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

/-- The excursion of a Lévy process without jumps is `√(2 β)` times the standard Brownian
excursion. -/
theorem excursionLaw_eq_brownianExcursion (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (hBrownian : T.π = 0) :
    (Q : Measure (D 1 ℝ)).map vervaatD = (StandardBrownianExcursion.law : Measure C(I, ℝ)).map
      (fun e => ofContinuous (T := 1) (√(2 * T.β) • e)) := by
  have hβ : 0 < T.β := beta_pos hT hBrownian
  have hc : 0 < √(2 * T.β) := by positivity
  have hscale : Measurable (fun e : C(I, ℝ) => ofContinuous (T := 1) (√(2 * T.β) • e)) :=
    BrownianD.measurable_ofContinuous.comp
      (continuous_id.const_smul (√(2 * T.β))).measurable
  rw [bridgeLaw_eq_brownianBridge hT hX hint hQ hBrownian,
    StandardBrownianExcursion.law_eq_vervaatBridge]
  change Measure.map vervaatD
      (Measure.map (fun g : C(I, ℝ) => ofContinuous (T := 1) (√(2 * T.β) • g))
        (Measure.map BrownianBridge.path gaussianLimit)) =
    Measure.map (fun e : C(I, ℝ) => ofContinuous (T := 1) (√(2 * T.β) • e))
      (Measure.map VervaatBridge.path gaussianLimit)
  rw [Measure.map_map measurable_vervaatD hscale,
    Measure.map_map (measurable_vervaatD.comp hscale) BrownianBridge.measurable_path,
    Measure.map_map hscale VervaatBridge.measurable_path]
  congr 1
  funext ω
  have hloop : BrownianBridge.path ω 0 = BrownianBridge.path ω 1 := by
    rw [BrownianBridge.path_zero, BrownianBridge.path_one]
  have hloop' : (√(2 * T.β) • BrownianBridge.path ω) 0 =
      (√(2 * T.β) • BrownianBridge.path ω) 1 := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, hloop]
  simp only [Function.comp_apply]
  rw [vervaatD_ofContinuous _ hloop']
  have hsmul := BGW.StableTrees.BrownianIdentification.vervaat_smul hc
    ⟨BrownianBridge.path ω, hloop⟩
  simpa [VervaatBridge.path] using
    congrArg (fun e : C(I, ℝ) => ofContinuous (T := 1) e) hsmul

end LevyMaps
