module

public import LevyMaps.Statements.MapLimitDefinitions
public import BrownianMap.Snake.Law

/-!
# The scaled Brownian sphere

The limit in the Brownian case of Theorems 2.3(5) and 6.3 is the Brownian sphere of the library
`BrownianMap`, with distances multiplied by an explicit factor.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

/-- An admissible Lévy process without jumps has a positive Gaussian parameter. -/
theorem beta_pos {T : LevyTriple} (hT : T.Admissible) (hBrownian : T.π = 0) : 0 < T.β := by
  rcases hT.infinite_variation with h | h
  · exact h
  · simp [hBrownian] at h

/-- The factor `(2 β)^(1/4) / √3` between the standard Brownian sphere and the limit of the maps.
It corrects the factor `√(β/3)` of the paper: for the exponent `β q² - d q` the excursion is `√(2 β)` times
the standard Brownian excursion. -/
def brownianFactor (β : ℝ) : ℝ := (2 * β) ^ (1 / 4 : ℝ) / √3

theorem brownianFactor_pos {β : ℝ} (hβ : 0 < β) : 0 < brownianFactor β := by
  unfold brownianFactor
  positivity

/-- The law of the Brownian sphere with distances multiplied by `(2 β)^(1/4) / √3`, when `B` is the
law of the standard labelled Brownian excursion. -/
def scaledSphereLaw (β : ℝ) (hβ : 0 < β) (B : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) :
    ProbabilityMeasure MeasuredGHSpace.{0} :=
  (BrownianMap.sphereLaw B).map
    (MeasuredGHSpace.scale (brownianFactor β) (brownianFactor_pos hβ))

end LevyMaps
