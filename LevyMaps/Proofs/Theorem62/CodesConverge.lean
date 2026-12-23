module

public import LevyMaps.Statements.LabelledLooptree
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Convergence of the path with its codes at finitely many times
-/

@[expose] public section

namespace LevyMaps

open Set Filter MeasureTheory BGW.Skorokhod
open scoped unitInterval

/-- The path under `Q n` converges in law to the path under `Q'`, jointly with the distances and the label
covariances at any finite family of times in `S`. -/
def CodesConverge (S : Set I) (Q : ℕ → Measure (D 1 ℝ)) (Q' : Measure (D 1 ℝ))
    [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure Q'] : Prop :=
  ∀ (q : ℕ) (z : Fin q → I), (∀ j, z j ∈ S) → TendstoInDistribution
    (fun _ f => (f, (fun i j : Fin q => pathLoopDist (1 / 2) f (z i) (z j)),
      fun i j : Fin q => labelCovariance (1 / 3) f (z i) (z j))) atTop
    (fun f => (f, (fun i j : Fin q => pathLoopDist (1 / 2) f (z i) (z j)),
      fun i j : Fin q => labelCovariance (1 / 3) f (z i) (z j))) Q Q'

end LevyMaps
