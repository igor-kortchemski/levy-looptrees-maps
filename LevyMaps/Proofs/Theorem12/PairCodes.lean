module

public import LevyMaps.Proofs.Theorem12.CutoffCodes
public import LevyMaps.Proofs.Theorem12.WordPath
public import LevyMaps.Proofs.Theorem12.RotatedCosts
public import LevyMaps.Proofs.Looptree.PathVariance
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The codes at pairs of times

The distance code (index `0`) and the variance code (index `1`) of a path, of a path with a cutoff, and of a
word, as functions of an unordered pair of times.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval

/-- The distance code with coefficient `1/2` and the variance code with coefficient `1/3` of a path. -/
def pathCode (f : D 1 ℝ) (b : Fin 2) (z : I × I) : ℝ :=
  if b = 0 then pathLoopDist (1 / 2) f (min z.1 z.2) (max z.1 z.2)
  else pathLabelVar (1 / 3) f (min z.1 z.2) (max z.1 z.2)

/-- The same codes with cutoff `ε`. -/
def pathCutoffCode (ε : ℝ) (f : D 1 ℝ) (b : Fin 2) (z : I × I) : ℝ :=
  if b = 0 then cutoffCode distCost (1 / 2) ε f (min z.1 z.2) (max z.1 z.2)
  else cutoffCode varCost (1 / 3) ε f (min z.1 z.2) (max z.1 z.2)

/-- The codes of a word of length `n`, rescaled by `r`. -/
def wordCode (n : ℕ) (r : ℝ) (k : ℕ → ℕ) (b : Fin 2) (z : I × I) : ℝ :=
  (if b = 0 then wordLoopDist k ⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊ ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊
    else wordLabelVar k ⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊ ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊) / r

/-- The word read from the position `m x p` of the arrangement `p` of the degrees `x`. -/
def rotatedWord {n : ℕ} (m : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ)
    (ω : (Fin n → ℕ) × Equiv.Perm (Fin n)) : ℕ → ℕ :=
  arrangedWord ω.1 (rotatePerm ω.2 (m ω.1 ω.2))

theorem rotatedWord_zero {n : ℕ} (ω : (Fin n → ℕ) × Equiv.Perm (Fin n)) :
    rotatedWord (fun _ _ => 0) ω = arrangedWord ω.1 ω.2 := by
  simp [rotatedWord, rotatePerm]

end LevyMaps
