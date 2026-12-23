module

public import LevyMaps.Statements.JointLimit
public import LevyMaps.Statements.BallIntervals
public import LevyMaps.Proofs.Theorem62.CodeToLooptree
public import LevyMaps.Proofs.Looptree.BallInclusion
public import LevyMaps.Proofs.Theorem12.MapCodeZero
public import LevyMaps.Proofs.Theorem12.ReflectionLaw

/-!
# Looptree ball intervals, identifications in joint limits, and reflection

Lemmas 4.4, 4.7 and 4.8.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.RandomMaps
open scoped NNReal ENNReal unitInterval

/-! ## Lemma 4.4 -/

/-- **Lemma 4.4, deterministic form.** For a regular
excursion each closed ball lies within the corrected interval. For the centers
`0` and `1`, which are the root, the interval is `[0,1]`. The endpoints handle a
missing ancestor and use the passage levels specified in `ballLeft` and `ballRight`. -/
theorem RegularExcursion.looptree_ball_subset {f : D 1 ℝ} (hf : RegularExcursion f) :
    ∀ u : I, ∀ ε : ℝ, 0 < ε →
      {v : I | looptreeDist 1 f u v ≤ ε} ⊆ Icc (ballLeft f u ε) (ballRight f u ε) := by
  exact hf.closedBall_subset_Icc

section Excursion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}

/-- **Lemma 4.4.** Almost surely the closed ball of the
normalized excursion lies in the corrected interval, simultaneously for every
center and every positive radius. The corrections are in `ballLeft` and
`ballRight`. -/
theorem IsBridgeLaw.ae_looptree_ball_subset
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ∀ u : I, ∀ ε : ℝ, 0 < ε →
      {v : I | looptreeDist 1 (vervaatD f) u v ≤ ε} ⊆
        Icc (ballLeft (vervaatD f) u ε) (ballRight (vervaatD f) u ε) := by
  filter_upwards [IsBridgeLaw.ae_regularExcursion hT hX hint hQ] with f hf
  exact hf.closedBall_subset_Icc

/-! ## Lemma 4.8 -/

/-- **Lemma 4.8.** For every joint limit in the setup of
`jointMapLimit_spec`, almost surely all pairs of times identified by the looptree
are identified by the limiting map distance. The path and distance are taken
from the same subsequential law. As in `PointedMap.code`, the discrete time
indices are the positions of the tree and can visit a vertex more than once. -/
theorem jointMapLimit_ae_dist_eq_zero_of_looptreeDist_eq_zero
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)] (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {φ : ℕ → ℕ} {Λ : ProbabilityMeasure MapCode} (hΛ : IsJointMapLimit μ r φ Λ) :
    ∀ᵐ x ∂(Λ : Measure MapCode), ∀ s t : I,
      looptreeDist 1 x.1.1 s t = 0 → x.2 (s, t) = 0 := by
  exact IsJointMapLimit.ae_dist_eq_zero hT hX hint hQ hN μ hμ hr hr' hB hΛ

/-! ## Lemma 4.7 -/

/-- **Lemma 4.7, distance form.** The law of the
whole continuous looptree distance is invariant under reflecting both times
about `1 / 2`. This strengthens the printed assertion about volumes.
`loopCode 1` is the continuous realization of `looptreeDist 1` on excursions.
`IdentDistrib` includes almost-everywhere measurability of both random functions. -/
theorem IsBridgeLaw.identDistrib_looptreeDist_reflect
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    IdentDistrib
      (fun f => loopCode 1 (vervaatD f))
      (fun f => (loopCode 1 (vervaatD f)).comp
        ⟨fun p => (unitInterval.symm p.1, unitInterval.symm p.2),
          (unitInterval.symmHomeomorph.prodCongr unitInterval.symmHomeomorph).continuous⟩)
      (Q : Measure (D 1 ℝ)) (Q : Measure (D 1 ℝ)) := by
  exact IsBridgeLaw.identDistrib_loopCode_symm hT hX hint hQ

/-- **Lemma 4.7.** For every fixed `u`, the volumes
of the closed balls about `u` restricted to `[0,u]` have the same process law
as the volumes about `1-u` restricted to `[1-u,1]`. The volumes are functions
of every nonnegative radius, with the product σ-algebra. `IdentDistrib`
asserts both almost-everywhere measurability and equality of the image laws. -/
theorem IsBridgeLaw.identDistrib_looptreeBallVolumes_reflect
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (u : I) :
    IdentDistrib
      (fun (f : D 1 ℝ) (r : ℝ≥0) =>
        volume {t : I | t ≤ u ∧ looptreeDist 1 (vervaatD f) u t ≤ (r : ℝ)})
      (fun (f : D 1 ℝ) (r : ℝ≥0) =>
        volume {t : I | unitInterval.symm u ≤ t ∧
          looptreeDist 1 (vervaatD f) (unitInterval.symm u) t ≤ (r : ℝ)})
      (Q : Measure (D 1 ℝ)) (Q : Measure (D 1 ℝ)) := by
  exact IsBridgeLaw.identDistrib_ballVolumes_symm hT hX hint hQ u

end Excursion

end LevyMaps
