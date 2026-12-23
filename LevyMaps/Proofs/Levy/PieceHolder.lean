module

public import LevyMaps.Statements.Definitions

/-!
# Paths with small oscillation outside few times
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal unitInterval

/-- On `[s,t]` there are at most `N` times such that the function `g` varies by at most `x` between any two times which
none of them separates. A time `j` separates `u ≤ v` if `u < j ≤ v`. -/
def HasPieces {α : Type*} [LinearOrder α] (g : α → ℝ) (s t : α) (N : ℕ) (x : ℝ) : Prop :=
  ∃ J : Finset α, J.card ≤ N ∧ ∀ u v : α, s ≤ u → u ≤ v → v ≤ t → (∀ j ∈ J, ¬ (u < j ∧ j ≤ v)) → |g v - g u| ≤ x

/-- On every interval `[s,t]` the path varies by at most `C (t - s)^a` between the points of a set of at most `N` times,
where `N` and `C` depend only on the path. A large jump is allowed at each of these times. -/
def PieceHolder (f : D 1 ℝ) (a : ℝ) : Prop :=
  ∃ (N : ℕ) (C : ℝ), ∀ s t : I, s ≤ t → HasPieces (fun u : I => f u) s t N (C * ((t : ℝ) - s) ^ a)

end LevyMaps
