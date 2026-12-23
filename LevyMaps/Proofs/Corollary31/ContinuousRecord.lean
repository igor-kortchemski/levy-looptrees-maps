module

public import LevyMaps.Proofs.Corollary31.RecordRange
public import LevyMaps.Proofs.Levy.SuffixRange
public import LevyMaps.Proofs.Corollary31.WordDefinitions
public import LevyMaps.Proofs.Corollary31.DriftBridge

/-!
# The continuous part of the stable excursion with drift
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

namespace Cor31

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open BGW.Probability.BridgeConvergence (prefixLaw endValue)

/-- The stable excursion with drift has zero continuous record contribution, on
one full-measure set for all times. This makes coefficients `1/2` and `1` in
the looptree distance agree. The Brownian endpoint is excluded. -/
theorem stableDriftExcursion_continuousPart_eq_zero {α ϑ : ℝ} (hα : 1 < α ∧ α < 2) :
    ∀ᵐ f ∂(stableDriftBridgeLaw α ϑ).toMeasure, ∀ t : I, continuousPart (vervaatD f) t = 0 := by
  obtain ⟨hT, -, h⟩ := reduction_stableDriftBridge_spec (ϑ := ϑ) hα
  obtain ⟨P, hP, hX⟩ := exists_isLevyProcess hT
  obtain ⟨hint, hQ⟩ := h hX
  exact hQ.ae_continuousPart_vervaatD_eq_zero hT hX hint
    fun t => ae_volume_image_runSup_eq_zero hα hX t

end Cor31

end LevyMaps
