module

public import LevyMaps.Statements.LabelledLooptree
public import LevyMaps.Proofs.Looptree.PathDistanceAgreement
public import LevyMaps.Proofs.Theorem62.BridgeLaw
public import LevyMaps.Proofs.Theorem62.Convergence
public import LevyMaps.Proofs.Theorem62.LabelledLaw

/-!
# Theorem 6.2: convergence of Lévy looptrees and their labels
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
open scoped NNReal unitInterval Classical

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {T : ι → LevyTriple} {X : ∀ i, Ω i → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
  {X' : Ω' → DLoc}

/-- **Theorem 6.2.** Suppose that for every `t > 0` the transition densities of the Lévy processes `X i`
at time `t` converge uniformly to that of `X'`. Then the path, its looptree `Loop^{1/2}` and its labels
`Z^{1/3}` converge jointly in law, for the Skorokhod, Gromov–Hausdorff–Prokhorov and uniform topologies,
for the processes on `[0,1]`, for their bridges to any fixed `x`, and for their excursions.

The looptree distance is the sum over all jumps, because (2.6) is not the right distance for paths that go
below their starting point; the two agree for excursions. The paper assumes convergence for `t ≥ 0`, but
there is no density at `t = 0`. -/
theorem labelledLooptrees_converge (hT : ∀ i, (T i).Admissible)
    (hX : ∀ i, IsLevyProcess (T i) (X i) (P i)) (hint : ∀ i, HasIntegrableCharFun (X i) (P i))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun i => transitionDensity (X i) (P i) t)
      (transitionDensity X' P' t) l) :
    LabelledLooptreesConverge l (fun i => (P i).map fun ω => DLoc.restrict 1 (X i ω))
      (P'.map fun ω => DLoc.restrict 1 (X' ω)) ∧
    (∀ (x : ℝ) (Q : ι → Measure (D 1 ℝ)) (Q' : Measure (D 1 ℝ)),
      (∀ i, IsBridgeLawTo (X i) (P i) x (Q i)) → IsBridgeLawTo X' P' x Q' →
        LabelledLooptreesConverge l Q Q') ∧
    ∀ (Q : ι → Measure (D 1 ℝ)) (Q' : Measure (D 1 ℝ)),
      (∀ i, IsBridgeLaw (X i) (P i) (Q i)) → IsBridgeLaw X' P' Q' →
        LabelledLooptreesConverge l (fun i => (Q i).map vervaatD) (Q'.map vervaatD) := by
  exact labelledLooptrees_converge_aux hT hX hint hT' hX' hint' hconv

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {T₀ : LevyTriple} {X₀ : Ω₀ → DLoc}

/-- Companion to Theorem 6.2: for every `x` the bridge to `x` exists and is unique. -/
theorem existsUnique_isBridgeLawTo (hT : T₀.Admissible) (hX : IsLevyProcess T₀ X₀ P₀)
    (hint : HasIntegrableCharFun X₀ P₀) (x : ℝ) :
    ∃! Q : Measure (D 1 ℝ), IsBridgeLawTo X₀ P₀ x Q := by
  exact existsUnique_isBridgeLawTo_aux hT hX hint x

/-- Companion to Theorem 6.2: for the process on `[0,1]`, its bridges and its excursion, almost every path
has no negative jump, its looptree distance is a continuous pseudo-distance (so the zero pseudo-distance
is not used), and the joint law of the path and its labels exists and is unique. -/
theorem labelledLooptree_spec (hT : T₀.Admissible) (hX : IsLevyProcess T₀ X₀ P₀)
    (hint : HasIntegrableCharFun X₀ P₀) {Q : Measure (D 1 ℝ)}
    (hQ : Q = P₀.map (fun ω => DLoc.restrict 1 (X₀ ω)) ∨ (∃ x, IsBridgeLawTo X₀ P₀ x Q) ∨
      ∃ Q₀, IsBridgeLaw X₀ P₀ Q₀ ∧ Q = Q₀.map vervaatD) :
    (∀ᵐ f ∂Q, NoNegJump f ∧
      ∀ a : ℝ, 0 ≤ a → (pathLoopPseudometric a f).distance = pathLoopDist a f) ∧
    ∃! L : Measure (D 1 ℝ × C(I, ℝ)), IsLabelledLaw (1 / 3) Q L := by
  exact labelledLooptree_spec_aux hT hX hint hQ

/-- Companion to Theorem 6.2: for a path without negative jumps that stays above its starting point, such
as an excursion, the looptree distance is the one of (2.6), used in Theorem 1.1. -/
theorem pathLoopDist_eq_looptreeDist {f : D 1 ℝ} (hf : NoNegJump f) (h0 : ∀ t, f 0 ≤ f t) (a : ℝ)
    (s t : I) : pathLoopDist a f s t = looptreeDist a f s t := by
  exact hf.pathLoopDist_eq_looptreeDist h0 a s t

end LevyMaps
