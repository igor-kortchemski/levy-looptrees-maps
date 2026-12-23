module

public import LevyMaps.Statements.PathLooptree
public import LevyMaps.Proofs.Theorem12.TwoPointCosts

/-!
# Cutoff of the small jumps in the codes of a path and of a word: definitions
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open BGW.Skorokhod
open scoped unitInterval

/-- The sum of the heights of `f(s)` and `f(t)` above their common level, for `s ≤ t`. -/
def pathHeight (f : D 1 ℝ) (s t : I) : ℝ :=
  f s - max (pathInf f 0 s) (pathInf f s t) + (f t - pathInf f s t)

/-- The distance between two points at distance `h` along a cycle of length `l`. -/
def distCost (h l : ℝ) : ℝ := min h (l - h)

/-- The variance at distance `h` of a Brownian bridge of length `l`. -/
def varCost (h l : ℝ) : ℝ := h - h ^ 2 / l

/-- The code of `f` with cost `c` where the jumps of size at most `ε`, like the continuous part, contribute
`a` times the variation of their residuals. -/
def cutoffCode (c : ℝ → ℝ → ℝ) (a ε : ℝ) (f : D 1 ℝ) (s t : I) : ℝ :=
  (∑' r : I, if ε < f r - Function.leftLim f r then
    c |residual f r s - residual f r t| (f r - Function.leftLim f r) - a * |residual f r s - residual f r t|
      else 0) + a * pathHeight f s t

/-- The distance between the positions `s ≤ t` in the looptree of a word of degrees. -/
def wordLoopDist (k : ℕ → ℕ) (s t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, min (residualGap k s t i) (k i - residualGap k s t i)

/-- One half of the variance of the difference of the labels at the positions `s ≤ t` of a word of degrees,
for independent uniform label bridges. -/
def wordLabelVar (k : ℕ → ℕ) (s t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, residualGap k s t i * (k i - residualGap k s t i) / (k i + 1)

end LevyMaps
