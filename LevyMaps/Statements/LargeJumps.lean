module

public import LevyMaps.Proofs.Levy.Record

/-!
# The large jumps of a path
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BlumenthalGetoor
open scoped NNReal ENNReal unitInterval

/-- The times in `[0,t]` of the jumps larger than `x`, where `pathJump f s` is the jump `f(s) - f(s-)`, equal to `0` at
`s = 0`. This set is finite if `0 < x`. -/
def bigJumpTimes (x : ℝ) (f : DLoc) (t : ℝ≥0) : Set ℝ≥0 := {s | s ≤ t ∧ x < pathJump f s}

/-- The value at time `t` of the path from which the jumps larger than `x` are deleted, without compensation. -/
def removeJumps (x : ℝ) (f : DLoc) (t : ℝ≥0) : ℝ := DLoc.eval t f - ∑ᶠ s ∈ bigJumpTimes x f t, pathJump f s

end LevyMaps
