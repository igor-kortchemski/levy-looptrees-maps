module

public import LevyMaps.Statements.PathLooptree
public import BGW.Skorokhod.Measurable

/-!
# The increments of a path on a regular mesh: definition
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open BGW.Skorokhod
open scoped unitInterval

/-- The increment of `f` between `i / m` and `(i + 1) / m`. -/
def meshIncrement (m : ℕ) (f : D 1 ℝ) (i : Fin m) : ℝ :=
  f (Set.projIcc 0 1 zero_le_one (((i : ℝ) + 1) / m)) - f (Set.projIcc 0 1 zero_le_one ((i : ℝ) / m))

/-- The increments on a mesh depend measurably on the path. -/
theorem measurable_meshIncrement (m : ℕ) : Measurable fun f : D 1 ℝ => meshIncrement m f :=
  Measurable.of_eval fun _ => (measurable_eval _).sub (measurable_eval _)

end LevyMaps
