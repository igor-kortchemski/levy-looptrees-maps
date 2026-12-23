module

public import LevyMaps.Statements.Corollary31Definitions
public import LevyMaps.Proofs.Corollary31.DriftBridge
public import LevyMaps.Proofs.Corollary31.Conclusion

/-!
# Corollary 3.1: biconditioned Boltzmann maps and stable bridges with drift
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

/-- Conditional form of Corollary 3.1. Under convergence of the biconditioned bridges
to the bridge of the stable process with drift, the rescaled looptrees converge and
have limit dimensions `α`. The maps are tight and every subsequential limit has
dimensions `2 * α`. The extra bridge hypothesis isolates the invariance principle. -/
theorem corollary31_conditional (R : Cor31Regime) (hB : R.BridgesConverge) :
    R.Conclusions := by
  exact reduction_corollary31_conditional R hB

/-- Bridge version of the invariance principle used in Corollary 3.1. The coding
bridges converge before the Vervaat transform. The paper states the resulting
excursion convergence in (3.3). -/
theorem corollary31_bridges_converge (R : Cor31Regime) : R.BridgesConverge := by
  exact reduction_corollary31_bridges_converge R

/-- **Corollary 3.1.** With the scale for general tail-mass constant `c` and along
positive-mass sizes, the rescaled looptrees converge for GHP with all four limit
dimensions `α`. The maps are tight with all four dimensions of every limit equal to
`2 * α`. -/
theorem corollary31 (R : Cor31Regime) : R.Conclusions := by
  exact corollary31_conditional R (corollary31_bridges_converge R)

namespace Cor31

/-- Identifies the stable bridge shifted by the linear drift with the library's
zero-bridge definition. Admissibility and Fourier integrability are available for
this triple, as required by Theorems 1.1 and 1.2. -/
theorem stableDriftBridge_spec {α ϑ : ℝ} (hα : 1 < α ∧ α < 2) :
    (stableDriftTriple α ϑ).Admissible ∧
    (∀ l : ℝ, 0 ≤ l → (stableDriftTriple α ϑ).psi l = l ^ α + ϑ * l) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : Ω → DLoc}, IsLevyProcess (stableDriftTriple α ϑ) X P →
        HasIntegrableCharFun X P ∧
        IsBridgeLaw X P (stableDriftBridgeLaw α ϑ).toMeasure := by
  exact reduction_stableDriftBridge_spec hα

/-- At admissible stable parameters the measured looptree observation is almost
everywhere measurable for the drifted bridge. This justifies the law in the corollary. -/
theorem stableDriftExcursion_measuredLooptree_aemeasurable {α ϑ : ℝ} (hα : 1 < α ∧ α < 2) :
    AEMeasurable (measuredPathLooptree 1 ∘ vervaatD) (stableDriftBridgeLaw α ϑ).toMeasure := by
  exact reduction_stableDriftExcursion_measuredLooptree_aemeasurable hα

end Cor31

end LevyMaps
