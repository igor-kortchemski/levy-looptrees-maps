module

public import LevyMaps.Statements.Definitions

/-!
# The looptree distance of an arbitrary path

The distance used in Theorem 6.2 for paths that are not excursions.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open BGW.Skorokhod
open scoped unitInterval Classical

/-- The path has no negative jump. -/
def NoNegJump (f : D 1 ℝ) : Prop := ∀ t : I, Function.leftLim f t ≤ f t

/-- The looptree distance with parameter `a` of a path without negative jumps, not necessarily an
excursion: the sum over all times `r` of the distance on the cycle at `r` between the positions of `s` and
`t`, plus `a d_C(s,t)`. The formula makes sense for every path, but is a distance only for `a ≥ 0` and
paths without negative jumps. -/
def pathLoopDist (a : ℝ) (f : D 1 ℝ) (s t : I) : ℝ :=
  (∑' r : I, cycleDist f r (residual f r s) (residual f r t)) + a * continuousPartDist f s t

end LevyMaps
