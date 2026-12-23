module

public import LevyMaps.Proofs.Theorem62.ZeroBridges
public import LevyMaps.Proofs.Theorem62.CodesConverge

/-!
# Convergence of the codes of the bridges to `0`
-/

@[expose] public section

namespace LevyMaps

open Set Filter MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal Topology unitInterval

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
  {X' : Ω' → DLoc}

/-- The codes of the bridges to `0` converge in law at all times. -/
theorem codesConverge_bridge (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    {Q : ℕ → Measure (D 1 ℝ)} [∀ n, IsProbabilityMeasure (Q n)] {Q' : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q'] (hQ : ∀ n, IsBridgeLaw (X n) (P n) (Q n)) (hQ' : IsBridgeLaw X' P' Q') :
    CodesConverge univ Q Q' := by
  have h := codesConverge_map_of_isWordLimit (Φ := fun f => f)
    (fun n => IsBridgeLaw.isWordLimit_id (hT n) (hX n) (hint n) (hQ n))
    (tendstoInDistribution_bridgeTo hT hX hint hT' hX' hint' hconv 0
      (fun n => (hQ n).isBridgeLawTo) hQ'.isBridgeLawTo)
    measurable_id (fun _ => ae_of_all _ fun _ => continuousAt_id) (ae_of_all _ fun _ => continuousAt_id)
    (fun n => (hQ n).isBridgeLawTo.ae_noNegJump (hT n) (hX n) (hint n))
    (hQ'.isBridgeLawTo.ae_noNegJump hT' hX' hint')
  simpa only [Measure.map_id'] using h

end LevyMaps
