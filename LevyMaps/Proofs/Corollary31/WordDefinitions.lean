module

public import LevyMaps.Statements.Corollary31Definitions

/-!
# Conditioned walks for Corollary 3.1
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

namespace Cor31

open BGW.Probability.RandomWalk

/-- The nonnegative step law obtained by deleting the steps `-1` from the original law.
It is a probability whenever `ν (Ici 0)` is positive and finite. -/
def nonnegativeLaw (ν : Measure ℤ) : Measure ℤ :=
  ProbabilityTheory.cond ν (Ici 0)

/-- The endpoint event for an integer walk of length `m`. -/
def endpointEvent (m : ℕ) (b : ℤ) : Set (Fin m → ℤ) :=
  {y | (∑ i, y i) = b}

/-- The product increment law conditioned on its uncentered endpoint, when the endpoint
has positive probability. -/
def endpointLaw (ν : Measure ℤ) (m : ℕ) (b : ℤ) : Measure (Fin m → ℤ) :=
  ProbabilityTheory.cond (intIncrementLaw ν m) (endpointEvent m b)

/-- A finite word viewed on natural indices and centered by the real step mean.
Values beyond its length are zero and are unused on the unit interval. -/
def centeredIncrements {m : ℕ} (μ : ℝ) (y : Fin m → ℤ) (j : ℕ) : ℝ :=
  if hj : j < m then (y ⟨j, hj⟩ : ℝ) - μ else 0

/-- The rescaled, real-centered walk bridge to the uncentered integer endpoint `b`.
All `m` increments are used, including the step at time `1`. -/
def centeredBridgeLaw (ν : Measure ℤ) [IsProbabilityMeasure ν] (m : ℕ) (b : ℤ)
    (a : ℝ) (h : intIncrementLaw ν m (endpointEvent m b) ≠ 0) : ProbabilityMeasure (D 1 ℝ) :=
  let η : ProbabilityMeasure (Fin m → ℤ) := ⟨endpointLaw ν m b, cond_isProbabilityMeasure h⟩
  η.map fun y => realStepPath 1 m a (centeredIncrements (mean ν) y)

/-- For `l ≤ N`, the uniform law of the positions of `l` negative steps among `N` steps. -/
def negativePositionsLaw (N l : ℕ) : Measure (Finset (Fin N)) :=
  uniformOn {J | J.card = l}

/-- The number of retained (nonnegative) positions strictly before `j`. -/
def retainedCount {N : ℕ} (J : Finset (Fin N)) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin N => (i : ℕ) < j ∧ i ∉ J).card

/-- Merge a negative-position set and an ordered word of retained steps.
The fallback is unreachable on `J.card = l`. -/
def insertNegative {N l : ℕ} (J : Finset (Fin N)) (y : Fin (N - l) → ℤ)
    (i : Fin N) : ℤ :=
  if i ∈ J then -1 else
    if hi : retainedCount J i < N - l then y ⟨retainedCount J i, hi⟩ else 0

/-- The word law of the map after independently permuting its coding steps. -/
def mapBridgeWordLaw {n : ℕ} (μ : Measure (PointedMap n)) : Measure (Fin (n + 1) → ℤ) :=
  (μ.prod (Measure.uniformOfFinset Finset.univ)).map
    (fun p : PointedMap n × Equiv.Perm (Fin (n + 1)) => arrangedSteps p.1 p.2)

/-- The rescaled centered path constructed from the finite word at its full-length clock. -/
def centeredPath {m : ℕ} (μ r : ℝ) (y : Fin m → ℤ) : D 1 ℝ :=
  realStepPath 1 m r (centeredIncrements μ y)

/-- The discrete reweighting on a prefix at time `s`. Rounding recovers the integer
partial sum on the centered lattice. It also extends the formula to all real inputs. -/
def movingRatio (ν : Measure ℤ) (m : ℕ) (b : ℤ) (a s x : ℝ) : ℝ :=
  let j := ⌊s * m⌋₊
  let k := ⌊a * x + j * mean ν + 1 / 2⌋
  intWalkProb ν (m - j) (b - k) / intWalkProb ν m b

end Cor31

end LevyMaps
