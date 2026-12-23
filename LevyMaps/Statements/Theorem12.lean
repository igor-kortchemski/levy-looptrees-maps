module

public import LevyMaps.Statements.MapDefinitions
public import LevyMaps.Proofs.Theorem12.CodingSteps
public import LevyMaps.Proofs.Theorem12.Dimensions
public import LevyMaps.Proofs.Theorem12.Subsequence

/-!
# Theorem 1.2: the dimensions of Lévy maps
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory BlumenthalGetoor BGW.Skorokhod BGW.MetricMeasure
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}

/-- **Theorem 1.2.** Let `M_k` be random rooted pointed bipartite plane maps with `N_k` edges satisfying
(2.10), whose coding bridges divided by `r_k → ∞` converge in law to the bridge of `X`. If the maps with
distances multiplied by `(2 r_k)^{-1/2}` converge in law along a subsequence, for the
Gromov–Hausdorff–Prokhorov topology, then almost every space for the limit law has Hausdorff and lower
Minkowski dimension `2 γ`, and packing and upper Minkowski dimension `2 η`. -/
theorem levyMap_dimensions (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, DependsOnFaceDegrees (μ k)) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ν : ProbabilityMeasure MeasuredGHSpace.{0}}
    (hν : Tendsto (fun j => rescaledMapLaw (μ (φ j)) (r (φ j)) (hr (φ j))) atTop (𝓝 ν)) :
    ∀ᵐ M ∂(ν : Measure MeasuredGHSpace.{0}), ∀ E : CompactMeasuredSpace.{0},
      toMeasuredGHSpace E = M →
        (dimH (univ : Set E) : EReal) = (2 * lowerIndex T.psi : ℝ) ∧
        lowerMinkowskiDim (univ : Set E) = (2 * lowerIndex T.psi : ℝ) ∧
        packingDim (univ : Set E) = (2 * upperIndex T.psi : ℝ) ∧
        upperMinkowskiDim (univ : Set E) = (2 * upperIndex T.psi : ℝ) := by
  exact levyMap_dimensions_aux hT hX hint hQ hN μ hμ hr hr' hB hφ hν

/-- Companion to Theorem 1.2: from every subsequence one can extract a further one along which the
rescaled maps converge in law. -/
theorem exists_subseq_tendsto_rescaledMapLaw (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, DependsOnFaceDegrees (μ k)) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (χ : ℕ → ℕ) (ν : ProbabilityMeasure MeasuredGHSpace.{0}), StrictMono χ ∧
      Tendsto (fun j => rescaledMapLaw (μ (φ (χ j))) (r (φ (χ j))) (hr (φ (χ j)))) atTop (𝓝 ν) := by
  exact exists_subseq_tendsto_rescaledMapLaw_aux hT hX hint hQ hN μ hμ hr hr' hB hφ

/-- Companion to Theorem 1.2: the coding path has `n + 1` increments, all at least `-1`, with sum `-1`. -/
theorem codingSteps_spec {n : ℕ} (m : PointedMap n) :
    (codingSteps m).card = n + 1 ∧ (codingSteps m).sum = -1 ∧ ∀ x ∈ codingSteps m, -1 ≤ x := by
  exact codingSteps_spec_aux m

end LevyMaps
