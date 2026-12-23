module

public import LevyMaps.Statements.Definitions

/-!
# Intervals that contain the balls of a looptree
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory BGW.Skorokhod
open scoped unitInterval

/-- The supremum of the strict ancestors of `u` at distance at least `ε`, as in Lemma 4.4. For a regular excursion it is the last such ancestor. The supremum of the empty set in the unit interval is `0`.
The endpoints handle radii beyond the root distance separately. -/
def ballAncestor (f : D 1 ℝ) (u : I) (ε : ℝ) : I :=
  sSup {s : I | Prec f s u ∧ ε ≤ looptreeDist 1 f s u}

/-- The infimum of the ancestors of `u` after `s`, for Lemma 4.4. In the case where it is used, it is the next ancestor after `s`. Include `u` itself so the infimum still describes the
next point on the spine if there is no later strict ancestor. -/
def ballNextAncestor (f : D 1 ℝ) (u s : I) : I :=
  sInf (insert u {t : I | s < t ∧ Prec f t u})

/-- The left endpoint for Lemma 4.4. Beyond the root
distance use `0`. At equality use the first ancestor with the selected
pre-jump height, allowing the infimum up to `u` to be higher than that height.
When the radius cuts a cycle, use only the passage level defined from the
next ancestor, since the route from the selected ancestor can use either arc. -/
def ballLeft (f : D 1 ℝ) (u : I) (ε : ℝ) : I :=
  if looptreeDist 1 f 0 u < ε then 0
  else
    let s := ballAncestor f u ε
    if looptreeDist 1 f s u = ε then
      sInf {v : I | Prec f v u ∧ Function.leftLim f v = Function.leftLim f s}
    else
      let t := ballNextAncestor f u s
      sInf {v : I | s < v ∧ v ≤ u ∧
        f v ≤ Function.leftLim f t + (ε - looptreeDist 1 f t u)}

/-- The right endpoint for Lemma 4.4. Beyond the root
distance use `1`. At equality take strict passage below the selected
ancestor's pre-jump height. When the radius cuts a cycle, subtract the
remaining radius from the next ancestor's pre-jump height, since the path
descends along this side. Strict passage includes the whole boundary of the
closed ball. An empty passage set has infimum `1` in the unit interval. -/
def ballRight (f : D 1 ℝ) (u : I) (ε : ℝ) : I :=
  if looptreeDist 1 f 0 u < ε then 1
  else
    let s := ballAncestor f u ε
    if looptreeDist 1 f s u = ε then
      sInf {v : I | u < v ∧ f v < Function.leftLim f s}
    else
      let t := ballNextAncestor f u s
      sInf {v : I | u < v ∧ f v < Function.leftLim f t - (ε - looptreeDist 1 f t u)}

end LevyMaps
