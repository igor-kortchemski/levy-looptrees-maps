module

public import LevyMaps.Proofs.Levy.BridgeConvergence
public import LevyMaps.Proofs.Levy.BridgeMinimum
public import BGW.Probability.WeakConvergence
public import BGW.Skorokhod.VervaatMeasurable

/-!
# Convergence in law of the excursions
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory Filter BGW.Skorokhod
open scoped NNReal Topology

/-- The bridge law of the definitions of Theorem 1.1 is that of the bridge to `0`. -/
theorem IsBridgeLaw.isBridgeLawTo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → DLoc}
    {Q : Measure (D 1 ℝ)} (hQ : IsBridgeLaw X P Q) : IsBridgeLawTo X P 0 Q where
  isProbabilityMeasure := hQ.isProbabilityMeasure
  terminal := hQ.terminal
  prefix_law a ha h0 := by simpa only [zero_sub] using hQ.prefix_law a ha h0

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
  {X' : Ω' → DLoc}

/-- If the transition densities converge uniformly at every positive time, the bridges to `0` and the
excursions converge jointly in law for the Skorokhod topology. -/
theorem tendstoInDistribution_bridge_excursion (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    {Q : ℕ → Measure (D 1 ℝ)} [∀ n, IsProbabilityMeasure (Q n)] {Q' : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q'] (hQ : ∀ n, IsBridgeLaw (X n) (P n) (Q n)) (hQ' : IsBridgeLaw X' P' Q') :
    TendstoInDistribution (fun _ f => (f, vervaatD f)) atTop (fun f => (f, vervaatD f)) Q Q' := by
  have hm : Measurable fun f : D 1 ℝ => (f, vervaatD f) := measurable_id.prodMk measurable_vervaatD
  have h := (tendstoInDistribution_bridgeTo hT hX hint hT' hX' hint' hconv 0
    (fun n => (hQ n).isBridgeLawTo) hQ'.isBridgeLawTo).tendsto
  have hcont : ∀ᵐ f : D 1 ℝ ∂Q', ContinuousAt (fun f => (f, vervaatD f)) f := by
    filter_upwards [hQ'.ae_continuousAt_vervaatD hT' hX' hint'] with f hf
    exact continuousAt_id.prodMk hf
  refine ⟨fun _ => hm.aemeasurable, hm.aemeasurable, ?_⟩
  have h' := BGW.Probability.tendsto_map_of_ae_continuousAt
    (P := fun n => (⟨Q n, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ))) (Q := ⟨Q', inferInstance⟩)
    (L := atTop) (by simpa only [Measure.map_id'] using h) (fun _ => hm.aemeasurable) hcont
  exact h'

end LevyMaps
