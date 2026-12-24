module

public import LevyMaps.Statements.LooptreeGeometry
public import LevyMaps.Statements.Theorem62
public import LevyMaps.Proofs.Theorem12.LabelLimit
public import LevyMaps.Proofs.Theorem12.RotatedPaths
public import BGW.Looptrees.Contracted
public import Mathlib.Data.Pi.Interval
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import LevyMaps.Statements.DiscreteLooptree

/-!
# Definitions for Theorems 2.1, 2.3 and 6.3
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

/-- The degree word of the excursion, obtained by cutting the bridge at its first minimum.
A degree is the corresponding step plus one. The word is extended by zero. -/
def bridgeExcursionWord {n : ℕ} (x : Fin (n + 1) → ℕ) : ℕ → ℕ :=
  rotatedWord minIndex (x, 1)

/-- The ordered labels of a good labelling of the excursion looptree with n edges.
The root has label zero, positions at graph distance zero have the same label, and
along each oriented contour edge the change of label is at least -1.
The bounds -n ≤ z i ≤ n follow from these conditions on the closed contour. -/
def goodLabellings (n : ℕ) (w : ℕ → ℕ) : Finset (Fin (n + 1) → ℤ) :=
  (Finset.Icc (fun _ => -(n : ℤ)) (fun _ => (n : ℤ))).filter fun z =>
    z 0 = 0 ∧
    (∀ i j : Fin (n + 1), i ≤ j → wordLoopDist w i j = 0 → z i = z j) ∧
    ∀ i : Fin n, z i.castSucc - 1 ≤ z i.succ

/-- Sample a bridge row with law ν, then choose uniformly among the root-zero good
labellings of its excursion. The second coordinate follows the n contour edges. -/
def goodLabelledBridgeLaw {n : ℕ} (ν : ProbabilityMeasure (Fin (n + 1) → ℕ)) :
    ProbabilityMeasure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ)) := by
  let K := Kernel.ofFunOfCountable fun x : Fin (n + 1) → ℕ =>
    Measure.uniformOfFinset (goodLabellings n (bridgeExcursionWord x))
  haveI goodLabellingMarkov : IsMarkovKernel K := by
    constructor
    intro x
    constructor
    change Measure.uniformOfFinset (goodLabellings n (bridgeExcursionWord x)) univ = 1
    have h : (0 : Fin (n + 1) → ℤ) ∈ goodLabellings n (bridgeExcursionWord x) := by
      simp [goodLabellings, Finset.mem_Icc, Pi.le_def]
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by exact_mod_cast (Finset.card_ne_zero.mpr ⟨_, h⟩)) (by simp)
  exact ⟨(ν : Measure _) ⊗ₘ K, inferInstance⟩

/-- The measured discrete looptree of the excursion word, with distances divided by r.
On words outside the excursion domain the decoding uses the one-vertex tree. -/
def rescaledWordLooptree (n : ℕ) (r : ℝ) (hr : 0 < r) (w : ℕ → ℕ) :
    MeasuredGHSpace.{0} :=
  let steps := List.ofFn fun i : Fin (n + 1) => (w i : ℤ) - 1
  let t : PlaneTree := if h : ∃ t : PlaneTree, t.increments = steps then h.choose else PlaneTree.leaf
  MeasuredGHSpace.scale r⁻¹ (inv_pos.mpr hr) (discreteLooptree t)

/-- The looptree distance matrix at the last visits of distinct vertices, with the
root repeated at zero. This uses the paper's distinct-vertex clock and bilinear interpolation. -/
def wordLooptreeMatrix (n : ℕ) (r : ℝ) (w : ℕ → ℕ) : C(I × I, ℝ) :=
  let visits := (List.range (n + 1)).filter fun i => w i == 0
  let pos := fun i : ℕ => if i = 0 then 0 else visits.getD (i - 1) 0
  gridMatrix visits.length fun i j =>
    wordLoopDist w (pos (min i j)) (pos (max i j)) / r

/-- The label bound of Theorem 2.3(3). Take the larger of the minima on the
two closed arcs between the times in contour order. -/
def mapDistCirc (z : C(I, ℝ)) (s t : I) : ℝ :=
  z s + z t - 2 * max (sInf (z '' uIcc s t)) (sInf (z '' (Iic (min s t) ∪ Ici (max s t))))

/-- The chain formula for the largest pseudo-distance bounded by the two-arc
label bound and identifying all pairs at looptree distance zero. Each chain
has at least one paid link, with free moves between consecutive links at
looptree distance zero. The labels of the given excursion set the scale. -/
def mapDistStar (f : D 1 ℝ) (z : C(I, ℝ)) (s t : I) : ℝ :=
  sInf {c : ℝ | ∃ (n : ℕ) (u v : Fin (n + 1) → I),
    u 0 = s ∧ v (Fin.last n) = t ∧
    (∀ i : Fin n, looptreeDist 1 f (v i.castSucc) (u i.succ) = 0) ∧
    c = ∑ i, mapDistCirc z (u i) (v i)}

/-- Subtract the minimum from the continuous label function, as in Theorem 2.3(1). -/
def labelsAboveMin (z : C(I, ℝ)) : C(I, ℝ) :=
  z - ContinuousMap.const I (sInf (Set.range z))

/-- The actual distances to the distinguished vertex. Interpolate the distances
from the contour positions of the tree on the same clock as the map code.
The distinguished vertex is the target of these distances. -/
def PointedMap.pointDistCode {n : ℕ} (r : ℝ) (m : PointedMap n) : C(I, ℝ) :=
  gridPath (n + 1) fun i => ((mapSimpleGraph m.raw.rotation).dist
    (m.cornerVertex i) m.raw.point : ℝ) / √(2 * r)

/-- The two-point law of a joint map limit, with both time coordinates sampled
independently of the entire code and of each other. This is the scalar
replacement for the process identity in Theorems 2.3(4) and 6.3. -/
def MapTwoPointIdentity (Λ : ProbabilityMeasure MapCode) : Prop :=
  let law := (Λ : Measure MapCode).prod ((volume : Measure I).prod volume)
  IdentDistrib (fun p : MapCode × (I × I) => p.1.2 p.2)
    (fun p : MapCode × (I × I) => labelsAboveMin p.1.1.2 p.2.1) law law

/-- The two-point law of the chain distance with the given labelled excursion
law. In both regimes the formula uses the scale of that excursion. -/
def MapStarTwoPointIdentity (L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) : Prop :=
  let law := (L : Measure (D 1 ℝ × C(I, ℝ))).prod ((volume : Measure I).prod volume)
  IdentDistrib (fun p : (D 1 ℝ × C(I, ℝ)) × (I × I) =>
      mapDistStar p.1.1 p.1.2 p.2.1 p.2.2)
    (fun p : (D 1 ℝ × C(I, ℝ)) × (I × I) => labelsAboveMin p.1.2 p.2.1) law law

/-- The two-point identity for the Brownian labelled excursion, in the scale of its labels. It is
used for Theorem 2.3(5) and proved in `brownianTwoPointIdentity`. -/
abbrev BrownianTwoPointIdentity (L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) : Prop :=
  MapStarTwoPointIdentity L

/-- The named hypothesis of Theorem 2.3(5) for the stable labelled excursion.
It is the two-point identity for the stable map in the scale of the labels. -/
abbrev StableTwoPointIdentity (L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) : Prop :=
  MapStarTwoPointIdentity L

/-- The law of the labelled excursion together with its chain distance. The
first marginal is specified, and the continuous distance coordinate agrees
pointwise with the chain formula almost surely. -/
def IsMapStarLaw (L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) (Λ : ProbabilityMeasure MapCode) : Prop :=
  (Λ : Measure MapCode).map Prod.fst = (L : Measure (D 1 ℝ × C(I, ℝ))) ∧
    ∀ᵐ p ∂(Λ : Measure MapCode), ∀ s t : I, p.2 (s, t) = mapDistStar p.1.1 p.1.2 s t

/-- Realizability as a joint map limit over the bridge law Q. The number of
edges, map law and scale may change at each index. Any subsequence of a
realizing sequence can itself be used as the sequence of witnesses. -/
def HasJointMapApproximation (Q : ProbabilityMeasure (D 1 ℝ)) (Λ : ProbabilityMeasure MapCode) : Prop :=
  ∃ (N : ℕ → ℕ) (μ : ∀ k, Measure (PointedMap (N k)))
    (hprob : ∀ k, IsProbabilityMeasure (μ k)) (r : ℕ → ℝ),
    letI _mapLawProbability := hprob
    StrictMono N ∧ (∀ k, DependsOnFaceDegrees (μ k)) ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q) ∧ IsJointMapLimit μ r id Λ

/-- E is the law of the excursion of an admissible Lévy process with Laplace exponent c q^α.
This concerns the excursion alone: other processes, such as an exponentially tilted stable
process, have the same excursion but another exponent. -/
def IsStableExcursionLaw (α c : ℝ) (E : Measure (D 1 ℝ)) : Prop :=
  ∃ (S : LevyTriple) (P₀ : Measure DLoc) (Q₀ : Measure (D 1 ℝ)),
    IsProbabilityMeasure P₀ ∧ S.Admissible ∧ IsLevyProcess S id P₀ ∧ HasIntegrableCharFun id P₀ ∧
      IsBridgeLaw id P₀ Q₀ ∧ (∀ q : ℝ, 0 ≤ q → S.psi q = c * q ^ α) ∧ E = Q₀.map vervaatD

/-- Adjoin to a joint code the measured looptree of Theorem 6.2 and the
measured map quotient of Theorem 6.3. The law keeps the common excursion
and label coordinates. -/
def mapAndLooptree (p : MapCode) :
    (D 1 ℝ × MeasuredGHSpace.{0} × C(I, ℝ)) × C(I × I, ℝ) × MeasuredGHSpace.{0} :=
  (labelledLooptree p.1, p.2, codeSpace p.2)

end LevyMaps
