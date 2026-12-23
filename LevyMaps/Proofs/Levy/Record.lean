module

public import LevyMaps.Statements.Definitions

/-! # Running supremum of a path, and widths of its records -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod Set
open scoped NNReal Classical

/-- The running supremum `S_t = sup_{[0,t]} f`. -/
noncomputable def runSup (f : DLoc) (t : ℝ≥0) : ℝ :=
  sSup ((fun s => DLoc.eval s f) '' Icc 0 t)

/-- The jump `f(r) - f(r-)`. -/
noncomputable def pathJump (f : DLoc) (r : ℝ≥0) : ℝ :=
  DLoc.eval r f - Function.leftLim (fun s => DLoc.eval s f) r

/-- The overshoot `(f(r) - S_{r-})⁺` above the previous supremum at time `r`. -/
noncomputable def recordOvershoot (f : DLoc) (r : ℝ≥0) : ℝ :=
  max 0 (DLoc.eval r f - Function.leftLim (runSup f) r)

/-- The measure of the range of the running supremum on `[0, t]`, plus the sum over its jump times
of the smaller of the overshoot and the undershoot. -/
noncomputable def recordWidth (f : DLoc) (t : ℝ≥0) : ℝ :=
  volume.real (runSup f '' Icc 0 t) +
    ∑' r : ℝ≥0, if 0 < r ∧ r ≤ t then
      min (recordOvershoot f r) (pathJump f r - recordOvershoot f r) else 0

end LevyMaps
