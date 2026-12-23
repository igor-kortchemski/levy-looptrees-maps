module

public import LevyMaps.Proofs.Theorem12.RegularBridge
public import LevyMaps.Proofs.Theorem12.RegularWindows

/-!
# Local minima and jumps of the excursions
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod
open Filter Topology Set
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

/-- Almost every excursion of a Lévy process satisfying the assumptions of the paper is regular. -/
theorem IsBridgeLaw.ae_regularExcursion (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, RegularExcursion (vervaatD f) := by
  filter_upwards [hQ.ae_isLoopExcursion hT hX hint (transitionDensity_one_pos hT hX hint 0) (ae_runSup_pos hT hX),
    IsBridgeLaw.ae_zero hX hQ, hQ.terminal, hQ.ae_leftLim_one hT hX hint (transitionDensity_one_pos hT hX hint 0), hQ.ae_unique_minimum hT hX hint, BridgeLocal.ae_bridge_before hT hX hint hQ,
    BridgeLocal.ae_bridge_after hT hX hint hQ, hQ.ae_inf_ne hT hX hint, hQ.ae_leftLim_ne_inf_right hT hX hint,
    hQ.ae_leftLim_ne_inf_left hT hX hint] with f hexc h0 h1 hl hmin hb ha hi hr hle
  exact RegularBridge.regularExcursion ⟨h0, h1, hl, hexc, hmin.1, hmin.2.1.1, hmin.2.1.2, hmin.2.2, hb, ha, hi, hr, hle⟩

end LevyMaps
