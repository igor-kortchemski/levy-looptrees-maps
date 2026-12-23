module

public import LevyMaps.Statements.MapDefinitions
public import BGW.Looptrees.Contracted

/-!
# The measured discrete looptree
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open MeasureTheory BGW.MetricMeasure
open scoped Classical

/-- The measured discrete looptree of a plane tree. The edges to the last child are
contracted, so its points correspond to the leaves, and its mass is uniform on them. -/
def discreteLooptree (τ : BGW.PlaneTree) : MeasuredGHSpace.{0} :=
  let V := BGW.Looptrees.ContractedLoopPoint τ
  letI _discreteLooptreeFintype : Fintype V := Fintype.ofFinite V
  letI _discreteLooptreeMeasurableSpace : MeasurableSpace V := borel V
  letI _discreteLooptreeBorelSpace : BorelSpace V := ⟨rfl⟩
  toMeasuredGHSpace <| CompactMeasuredSpace.of V
    ⟨Measure.uniformOfFinset Finset.univ, isProbabilityMeasure_uniformOfFinset_univ⟩

end LevyMaps
