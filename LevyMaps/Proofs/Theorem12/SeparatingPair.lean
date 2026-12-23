module

public import LevyMaps.Statements.Definitions

/-!
# Intervals that separate a point from the others in the limiting map
-/

@[expose] public section

namespace LevyMaps

open Set BGW.Skorokhod
open scoped unitInterval

/-- The two ends of `[a,b]` code the same point of the looptree: either the path takes at `a` and `b` its minimum
on `[a,b]`, or it jumps at `a` and `b` is the first later time at which it takes the value `f(a-)`. -/
def SamePoint (f : D 1 ℝ) (a b : I) : Prop :=
  (f a = f b ∧ ∀ t, a ≤ t → t ≤ b → f a ≤ f t) ∨
    (Function.leftLim f a < f a ∧ a < b ∧ f b = Function.leftLim f a ∧
      ∀ t, a ≤ t → t < b → Function.leftLim f a < f t)

/-- The two ends of `[a,b]` are on one loop: after a jump at `j < a`, the left limits at `a` and `b` are successive
minima of the path since the time `j`, strictly between `f(j-)` and `f(j)`. -/
def SameLoop (f : D 1 ℝ) (a b : I) : Prop :=
  ∃ j < a, Function.leftLim f a < f j ∧ Function.leftLim f b < Function.leftLim f a ∧
    Function.leftLim f j < Function.leftLim f b ∧
    (∀ t, j ≤ t → t < a → Function.leftLim f a ≤ f t) ∧ ∀ t, j ≤ t → t < b → Function.leftLim f b ≤ f t

/-- The interval `[a,b]` contains `u` and its ends are at the same point or on one loop of the looptree. -/
def SeparatingPair (f : D 1 ℝ) (a u b : I) : Prop :=
  a ≤ u ∧ u ≤ b ∧ (SamePoint f a b ∨ SameLoop f a b)

/-- The labels `z` and the pseudo-distance `d` satisfy the separation property: from a point of an interval whose
ends are at the same point or on one loop, one leaves the interval only through labels at most the larger one at
the ends. -/
def Separates (f : D 1 ℝ) (z : I → ℝ) (d : I → I → ℝ) : Prop :=
  ∀ a u b t : I, SeparatingPair f a u b → (t < a ∨ b < t) → z u - max (z a) (z b) ≤ d u t

end LevyMaps
