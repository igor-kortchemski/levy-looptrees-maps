module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Proofs.Brownian.TwoPoint

/-!
# The two-point identity in the Brownian case

The identity in law that identifies the limit in the Brownian case of Theorems 2.3(5) and 6.3.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

section TwoPoint

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}

/-- **The Brownian two-point identity.** For the labelled excursion of an admissible Lévy process
without jumps, the chain distance between two independent uniform times has the law of the label at
a uniform time minus the least label. -/
theorem brownianTwoPointIdentity (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (hBrownian : T.π = 0)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L) :
    BrownianTwoPointIdentity L := by
  exact reduction_brownianTwoPointIdentity hT hX hint hQ hBrownian hL

end TwoPoint

end LevyMaps
