module

public import LevyMaps.Statements.MapCode
public import LevyMaps.Statements.Theorem11
public import LevyMaps.Statements.Theorem12
public import LevyMaps.Statements.Theorem62
public import BGW.Looptrees.Cactus
public import BGW.StableTrees.DiscreteBridgeConvergence
public import BGW.StableTrees.StableBridgeAt
public import BGW.StableTrees.StableProcessLaw
public import BGW.StableTrees.RealAttractionInteger
public import BGW.StableTrees.Scalar.AbstractLocalLimit
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Tight
public import LevyMaps.Statements.DiscreteLooptree

/-!
# Definitions for Corollary 3.1
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

/-- The scale in (3.2) for step masses asymptotic to `c * k^(-1-α)`. The printed scale
uses the special case `c = α`. -/
def cor31Scale (α c : ℝ) (n : ℕ) : ℝ :=
  (c * Real.Gamma (-α) * n) ^ (1 / α)

/-- For `1 < α < 2`, the Laplace exponent of this triple is `λ^α + ϑ * λ`, as in
Corollary 3.1. -/
def stableDriftTriple (α ϑ : ℝ) : LevyTriple :=
  { stableTriple α with d := -ϑ }

/-- The weight of a rooted pointed map with the required vertex count, including the point.
The product in the paper runs over faces with multiplicity. -/
def bicondBoltzmannWeight (q : ℕ → ℝ≥0) (K : ℕ) {n : ℕ} (M : PointedMap n) : ℝ≥0 :=
  if orientedVertexCount M = K then ((faceDegrees M).map (fun d => q (d / 2))).prod
  else 0

/-- The finite weighted sum of point masses of maps with `n` edges and `K` vertices. -/
def bicondBoltzmannMass (q : ℕ → ℝ≥0) (n K : ℕ) : Measure (PointedMap n) :=
  haveI _cor31MapFinite : Finite (PointedMap n) := OrientedRootedPointedBipartiteMap.instFinite n
  letI _cor31MapFintype : Fintype (PointedMap n) := Fintype.ofFinite _
  ∑ M : PointedMap n, (bicondBoltzmannWeight q K M : ℝ≥0∞) • Measure.dirac M

/-- The weighted law for Corollary 3.1, obtained by dividing by the total mass.
The model is defined at sizes with positive total weight. -/
def bicondBoltzmannLaw (q : ℕ → ℝ≥0) (n K : ℕ)
    (h₀ : bicondBoltzmannMass q n K univ ≠ 0) : ProbabilityMeasure (PointedMap n) :=
  ⟨ProbabilityTheory.cond (bicondBoltzmannMass q n K) univ, by
    refine cond_isProbabilityMeasure_of_finite h₀ ?_
    unfold bicondBoltzmannMass
    rw [Measure.finsetSum_apply]
    apply ENNReal.sum_ne_top.mpr
    intro M _
    simp [Measure.smul_apply]⟩

/-- In Corollary 3.1 the finite word has sum `-1` and exactly `K - 1` negative steps.
For downward skip-free increments the negative steps are precisely the steps `-1`. -/
def bicondBridgeEvent (n K : ℕ) : Set (Fin (n + 1) → ℤ) :=
  {x | (∑ i, x i) = -1 ∧ (Finset.univ.filter fun i => x i = -1).card = K - 1}

/-- The product law of `m` independent increments, before either conditioning. -/
def intIncrementLaw (ν : Measure ℤ) (m : ℕ) : Measure (Fin m → ℤ) :=
  Measure.pi (fun _ : Fin m => ν)

/-- A finite product of the increment probability is a probability. -/
instance cor31IntIncrementIsProbability (ν : Measure ℤ) [IsProbabilityMeasure ν] (m : ℕ) :
    IsProbabilityMeasure (intIncrementLaw ν m) := by
  unfold intIncrementLaw
  infer_instance

/-- The walk law conditioned on the two counts. This is the bridge prior to taking its
cyclic shift. The conditional measure is used at positive-mass events. -/
def bicondBridgeWordLaw (ν : PMF ℤ) (n K : ℕ) : Measure (Fin (n + 1) → ℤ) :=
  ProbabilityTheory.cond (intIncrementLaw ν.toMeasure (n + 1)) (bicondBridgeEvent n K)

/-- The parameter regime of Corollary 3.1. The step law is the one induced by the
Boltzmann weights. The edge counts run through a strictly increasing sequence of
positive-mass sizes, and the normalization is the mass-function version of (3.2). -/
structure Cor31Regime where
  q : ℕ → ℝ≥0
  Z : ℝ
  Z_gt_one : 1 < Z
  ν : PMF ℤ
  mass_neg_one : (ν (-1)).toReal = Z⁻¹
  mass_nonneg : ∀ k : ℕ, (ν (k : ℤ)).toReal =
    Z ^ k * ((2 * k + 1).choose (k + 1) : ℝ) * (q (k + 1) : ℝ)
  skipFree : ∀ j < (-1 : ℤ), ν j = 0
  integrable : Integrable (fun j : ℤ => (j : ℝ)) ν.toMeasure
  critical : ∫ j : ℤ, (j : ℝ) ∂ν.toMeasure = 0
  α : ℝ
  alpha_mem : 1 < α ∧ α < 2
  c : ℝ
  c_pos : 0 < c
  mass_tail : Tendsto (fun k : ℕ => (ν (k : ℤ)).toReal * (k : ℝ) ^ (1 + α)) atTop (𝓝 c)
  ϑ : ℝ
  N : ℕ → ℕ
  edges_increasing : StrictMono N
  K : ℕ → ℕ
  map_pos : ∀ k, bicondBoltzmannMass q (N k) (K k) univ ≠ 0
  edges_pos : ∀ k, 0 < N k
  regime : Tendsto (fun k => ((K k : ℝ) - (ν (-1)).toReal * N k) /
    (cor31Scale α c (N k) * (1 - (ν (-1)).toReal))) atTop (𝓝 ϑ)

/-- At the positive sizes of Corollary 3.1, the scale is positive by the two-step
Gamma recurrence from `2 - α > 0`. -/
theorem Cor31Regime.scale_pos (R : Cor31Regime) (k : ℕ) :
    0 < cor31Scale R.α R.c (R.N k) := by
  obtain ⟨h₁, h₂⟩ := R.alpha_mem
  have heq : Real.Gamma (2 - R.α) =
      (R.α * (R.α - 1)) * Real.Gamma (-R.α) := by
    rw [show 2 - R.α = (1 - R.α) + 1 by ring, Real.Gamma_add_one (by linarith : 1 - R.α ≠ 0),
      show 1 - R.α = -R.α + 1 by ring, Real.Gamma_add_one (by linarith : -R.α ≠ 0)]
    ring
  have hpos : 0 < (R.α * (R.α - 1)) * Real.Gamma (-R.α) := by
    rw [← heq]
    exact Real.Gamma_pos_of_pos (by linarith)
  have hg : 0 < Real.Gamma (-R.α) := pos_of_mul_pos_right hpos
    (mul_nonneg (by linarith) (by linarith))
  exact Real.rpow_pos_of_pos (mul_pos (mul_pos R.c_pos hg) (by exact_mod_cast R.edges_pos k)) _

/-- The Boltzmann probability at the `k`-th valid size in Corollary 3.1. -/
def Cor31Regime.mapLaw (R : Cor31Regime) (k : ℕ) : ProbabilityMeasure (PointedMap (R.N k)) :=
  bicondBoltzmannLaw R.q (R.N k) (R.K k) (R.map_pos k)

/-- For `1 < α < 2`, the bridge to zero of the drifted stable process. Subtracting the linear function
`ϑ * t` from the unit stable bridge to `ϑ` preserves precisely the bridge densities
of the drifted process. -/
def stableDriftBridgeLaw (α ϑ : ℝ) : ProbabilityMeasure (D 1 ℝ) :=
  (stableBridgeAtLaw α ϑ).map (addLinear (-ϑ))

/-- The law of the measured discrete looptree with distances divided by `r`. -/
def cor31RescaledLooptreeLaw {n : ℕ} (μ : ProbabilityMeasure (PointedMap n))
    (r : ℝ) (hr : 0 < r) : ProbabilityMeasure MeasuredGHSpace.{0} :=
  μ.map fun M => MeasuredGHSpace.scale r⁻¹ (inv_pos.mpr hr) (discreteLooptree M.treeCode.tree.tree)

/-- All four dimensions in Corollary 3.1 equal the given real number. -/
def cor31HasDimensions (E : Type) [MetricSpace E] (d : ℝ) : Prop :=
  (dimH (univ : Set E) : EReal) = d ∧
  packingDim (univ : Set E) = d ∧
  lowerMinkowskiDim (univ : Set E) = d ∧
  upperMinkowskiDim (univ : Set E) = d

/-- The bridge convergence used in both steps of Corollary 3.1, with the printed
clock `⌊n t⌋` and the corrected scale. It concerns the bridge before the cyclic shift. -/
def Cor31Regime.BridgesConverge (R : Cor31Regime) : Prop :=
  Tendsto (fun k => bridgePathLaw (n := R.N k) (R.mapLaw k).toMeasure (cor31Scale R.α R.c (R.N k)))
    atTop (𝓝 (stableDriftBridgeLaw R.α R.ϑ))

/-- The conclusions of Corollary 3.1 for measured spaces and the GHP topology.
The looptree uses the printed coefficient `1`. Its dimensions are expressed on the
excursion sampled from the specified bridge. Tightness and the conclusions for
every subsequential limit of the maps are both explicit. -/
def Cor31Regime.Conclusions (R : Cor31Regime) : Prop :=
  let Q := stableDriftBridgeLaw R.α R.ϑ
  let r := fun k => cor31Scale R.α R.c (R.N k)
  let maps := fun k => rescaledMapLaw (n := R.N k) (R.mapLaw k).toMeasure (r k) (R.scale_pos k)
  Tendsto (fun k => cor31RescaledLooptreeLaw (R.mapLaw k) (r k) (R.scale_pos k))
    atTop (𝓝 (Q.map (measuredPathLooptree 1 ∘ vervaatD))) ∧
  (∀ᵐ f ∂(Q : Measure (D 1 ℝ)), cor31HasDimensions (Looptree (vervaatD f)) R.α) ∧
  IsTightMeasureSet (range fun k => (maps k : Measure MeasuredGHSpace.{0})) ∧
  (∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MeasuredGHSpace.{0}), StrictMono χ ∧
      Tendsto (maps ∘ φ ∘ χ) atTop (𝓝 Λ)) ∧
  ∀ (φ : ℕ → ℕ) (Λ : ProbabilityMeasure MeasuredGHSpace.{0}), StrictMono φ →
    Tendsto (maps ∘ φ) atTop (𝓝 Λ) →
      ∀ᵐ M ∂(Λ : Measure MeasuredGHSpace.{0}), ∀ E : CompactMeasuredSpace.{0},
        toMeasuredGHSpace E = M → cor31HasDimensions E (2 * R.α)

end LevyMaps
