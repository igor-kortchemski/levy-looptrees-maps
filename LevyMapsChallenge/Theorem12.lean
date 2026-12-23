module

public import Mathlib

/-!
# Random Lévy looptrees and Lévy maps: Theorem 1.2

The dimensions of the subsequential scaling limits of random bipartite plane maps whose coding bridges
converge to the bridge of a Lévy process without negative jumps. Everything is stated with Mathlib only.
-/

@[expose] public section

noncomputable section

namespace LevyMaps.Challenge12

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval Classical

/-! ## Lévy processes and their bridges -/

/-- The characteristics of a Lévy process without negative jumps: drift coefficient `d`,
Gaussian parameter `β` and Lévy measure `π`. -/
structure LevyTriple where
  /-- The drift coefficient. -/
  d : ℝ
  /-- The Gaussian parameter. -/
  β : ℝ
  /-- The Lévy measure. -/
  π : Measure ℝ

/-- The Laplace exponent `ψ(λ) = -d λ + β λ² + ∫ (e^{-λ r} - 1 + λ r) π(dr)`. -/
def LevyTriple.psi (T : LevyTriple) (l : ℝ) : ℝ :=
  -T.d * l + T.β * l ^ 2 + ∫ r, (Real.exp (-(l * r)) - 1 + l * r) ∂T.π

/-- The standing assumptions: `β ≥ 0`, `π` is carried by `(0, ∞)`, `∫ (r ∧ r²) π(dr) < ∞`, and
infinite variation, that is `β > 0` or `∫_{(0,1)} r π(dr) = ∞`. -/
structure LevyTriple.Admissible (T : LevyTriple) : Prop where
  beta_nonneg : 0 ≤ T.β
  measure_Iic_zero : T.π (Iic 0) = 0
  integrable_min : Integrable (fun r : ℝ => min r (r ^ 2)) T.π
  infinite_variation : 0 < T.β ∨ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r ∂T.π = ∞

/-- The lower exponent `γ = sup {c ≥ 0 : λ^{-c} ψ(λ) → ∞ as λ → ∞}`. -/
def lowerIndex (psi : ℝ → ℝ) : ℝ :=
  sSup {c | 0 ≤ c ∧ Tendsto (fun l : ℝ => l ^ (-c) * psi l) atTop atTop}

/-- The upper exponent `η = inf {c ≥ 0 : λ^{-c} ψ(λ) → 0 as λ → ∞}`. -/
def upperIndex (psi : ℝ → ℝ) : ℝ :=
  sInf {c | 0 ≤ c ∧ Tendsto (fun l : ℝ => l ^ (-c) * psi l) atTop (𝓝 0)}

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `X` is a càdlàg Lévy process started at `0` with `E[e^{-λ X_1}] = e^{ψ(λ)}` for `λ ≥ 0`. -/
structure IsLevyProcess (T : LevyTriple) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (X t)
  cadlag : ∀ ω, IsCadlag fun t => X t ω
  start : ∀ᵐ ω ∂P, X 0 ω = 0
  indep : HasIndepIncrements X P
  stationary : ∀ s t : ℝ≥0, IdentDistrib (fun ω => X (s + t) ω - X s ω) (X t) P P
  laplace : ∀ l : ℝ, 0 ≤ l →
    Integrable (fun ω => Real.exp (-l * X 1 ω)) P ∧
      ∫ ω, Real.exp (-l * X 1 ω) ∂P = Real.exp (T.psi l)

/-- For every `t > 0`, the characteristic function of `X_t` is integrable. -/
def HasIntegrableCharFun (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ t : ℝ≥0, 0 < t → Integrable (charFun (P.map (X t)))

/-- For `t > 0` and under `HasIntegrableCharFun`, the transition density
`p_t(x) = (2π)⁻¹ ∫ e^{-iux} E[e^{iu X_t}] du` (this integral is real; the real part only makes it an
element of `ℝ`). -/
def transitionDensity (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ u : ℝ, Complex.exp (-(u * x * Complex.I)) * charFun (P.map (X t)) u).re

/-- `b` is, under `Q`, a càdlàg bridge of `X` from `0` to `0` with unit duration: `b_1 = 0`, and
for `0 < a < 1` the law of `(b_t)_{t ≤ a}` has density `p_{1-a}(-X_a) / p_1(0)` with respect to
that of `(X_t)_{t ≤ a}`. That `b_0 = 0` almost surely follows from `prefix_law`, since `X_0 = 0`
almost surely. -/
structure IsBridge {Ω' : Type*} [MeasurableSpace Ω'] (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (b : I → Ω' → ℝ) (Q : Measure Ω') : Prop where
  measurable : ∀ t, Measurable (b t)
  cadlag : ∀ ω, IsCadlag fun t => b t ω
  terminal : ∀ᵐ ω ∂Q, b 1 ω = 0
  prefix_law : ∀ a : I, 0 < a → a < 1 →
    Q.map (fun ω (t : Iic a) => b t ω) =
      (P.withDensity fun ω => ENNReal.ofReal
        (transitionDensity X P (1 - unitInterval.toNNReal a) (-X (unitInterval.toNNReal a) ω) /
          transitionDensity X P 1 0)).map
        fun ω (t : Iic a) => X (unitInterval.toNNReal t) ω

/-! ## Convergence in law

A notion of convergence of sequences in a set `S`, given by a metric, determines the continuous functions on
`S`: those which preserve the convergent sequences. Convergence in law is the convergence of the expectations
of the bounded continuous functions. -/

/-- `Φ` is bounded and continuous for the convergence `Conv` of sequences. -/
def IsBoundedContinuous {S : Type*} (Conv : (ℕ → S) → S → Prop) (Φ : S → ℝ) : Prop :=
  (∃ C, ∀ x, |Φ x| ≤ C) ∧ ∀ x y, Conv x y → Tendsto (fun k => Φ (x k)) atTop (𝓝 (Φ y))

/-- The random elements `Y k` of `S`, on the probability spaces `(Ω k, P k)`, converge in law to the random
element `Y'` on `(Ω', P')`, for the convergence `Conv` on `S`. It is part of the definition that the
`Y k` and `Y'` are measurable up to null sets, as far as continuous functions can see. -/
structure ConvergesInLaw {S : Type*} (Conv : (ℕ → S) → S → Prop) {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) (Y : ∀ k, Ω k → S) {Ω' : Type*}
    [MeasurableSpace Ω'] (P' : Measure Ω') (Y' : Ω' → S) : Prop where
  aemeasurable : ∀ Φ, IsBoundedContinuous Conv Φ → ∀ k, AEMeasurable (fun ω => Φ (Y k ω)) (P k)
  aemeasurable_limit : ∀ Φ, IsBoundedContinuous Conv Φ → AEMeasurable (fun ω => Φ (Y' ω)) P'
  tendsto : ∀ Φ, IsBoundedContinuous Conv Φ →
    Tendsto (fun k => ∫ ω, Φ (Y k ω) ∂P k) atTop (𝓝 (∫ ω, Φ (Y' ω) ∂P'))

/-- Convergence of càdlàg paths for the Skorokhod `J1` topology: there are increasing bijections `τ k` of
`[0,1]` such that `τ k t → t` and `f k (τ k t) → g t`, uniformly in `t`. -/
def SkorokhodConv (f : ℕ → I → ℝ) (g : I → ℝ) : Prop :=
  (∀ k, IsCadlag (f k)) ∧ IsCadlag g ∧ ∃ τ : ℕ → I ≃o I,
    TendstoUniformly (fun k t => (τ k t : ℝ)) (fun t => (t : ℝ)) atTop ∧
      TendstoUniformly (fun k t => f k (τ k t)) g atTop

/-! ## Compact metric spaces with a probability measure -/

/-- A compact metric space with a Borel probability measure. It is not empty, because of the measure. -/
structure MeasuredSpace where
  /-- The points. -/
  carrier : Type
  /-- The distance. -/
  metric : MetricSpace carrier
  compact : CompactSpace carrier
  /-- The probability measure, on the Borel sets. -/
  law : @Measure carrier (borel carrier)
  isProbabilityMeasure : @IsProbabilityMeasure carrier (borel carrier) law

attribute [instance] MeasuredSpace.metric MeasuredSpace.compact

/-- The Gromov–Hausdorff–Prokhorov distance: the infimum, over the isometric embeddings of `E` and `F` in a
common metric space, of the Lévy–Prokhorov distance of the image measures plus the Hausdorff distance
of the images. -/
def ghpDist (E F : MeasuredSpace) : ℝ :=
  sInf {ρ | ∃ (Z : Type) (_ : MetricSpace Z) (i : E.carrier → Z) (j : F.carrier → Z),
    Isometry i ∧ Isometry j ∧
      ρ = @levyProkhorovDist Z (borel Z) _ (@Measure.map _ _ (borel _) (borel Z) i E.law)
          (@Measure.map _ _ (borel _) (borel Z) j F.law) +
        Metric.hausdorffDist (range i) (range j)}

/-- Convergence for the Gromov–Hausdorff–Prokhorov topology. -/
def GHPConv (E : ℕ → MeasuredSpace) (F : MeasuredSpace) : Prop :=
  Tendsto (fun k => ghpDist (E k) F) atTop (𝓝 0)

/-! ## Rooted pointed bipartite plane maps -/

/-- The cycles of a permutation. -/
abbrev Cycles {D : Type*} (f : Equiv.Perm D) : Type _ := Quotient (Equiv.Perm.SameCycle.setoid f)

/-- The cycle that contains `d`. -/
def cycleOf {D : Type*} (f : Equiv.Perm D) (d : D) : Cycles f := Quotient.mk _ d

/-- The graph on the cycles of `vertex` in which the cycles of `d` and `edge d` are joined for each `d`,
without loops and multiple edges. -/
def vertexGraph {D : Type*} (edge vertex : Equiv.Perm D) : SimpleGraph (Cycles vertex) :=
  SimpleGraph.fromRel fun u v => ∃ d, cycleOf vertex d = u ∧ cycleOf vertex (edge d) = v

/-- A bipartite plane map with `n` edges, rooted at an oriented edge, with a distinguished vertex, whose `2 n`
oriented edges are numbered. The permutation `edge` reverses the oriented edges, and `vertex` turns around
the origin of an oriented edge: the vertices are the cycles of `vertex`, and the faces those of
`d ↦ vertex (edge d)`. The map is connected, and is drawn on the sphere by Euler's formula. -/
structure PointedMap (n : ℕ) where
  /-- The reversal of the oriented edges. -/
  edge : Equiv.Perm (Fin (2 * n))
  /-- The rotation around the vertices. -/
  vertex : Equiv.Perm (Fin (2 * n))
  edge_edge : ∀ d, edge (edge d) = d
  edge_ne : ∀ d, edge d ≠ d
  bipartite : ∃ c : Cycles vertex → Bool, ∀ d, c (cycleOf vertex (edge d)) ≠ c (cycleOf vertex d)
  connected : (vertexGraph edge vertex).Connected
  euler : Nat.card (Cycles vertex) + Nat.card (Cycles (edge.trans vertex)) = n + 2
  /-- The oriented root edge. -/
  root : Fin (2 * n)
  /-- The distinguished vertex. -/
  point : Cycles vertex

/-- Every set of maps is measurable (there are finitely many maps with `n` edges). -/
instance PointedMap.instMeasurableSpace (n : ℕ) : MeasurableSpace (PointedMap n) := ⊤

/-- Every set of permutations is measurable. -/
instance instMeasurableSpacePerm (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- The same rooted pointed plane map, up to the numbering of the oriented edges. -/
def SameMap {n : ℕ} (m m' : PointedMap n) : Prop :=
  ∃ e : Equiv.Perm (Fin (2 * n)), (∀ d, e (m.edge d) = m'.edge (e d)) ∧
    (∀ d, e (m.vertex d) = m'.vertex (e d)) ∧ e m.root = m'.root ∧
    ∀ d, cycleOf m.vertex d = m.point → cycleOf m'.vertex (e d) = m'.point

/-- The degrees of the faces, with multiplicity. -/
def faceDegrees {n : ℕ} (m : PointedMap n) : Multiset ℕ :=
  (Finset.univ : Finset (Cycles (m.edge.trans m.vertex))).val.map fun F =>
    Nat.card {d // cycleOf (m.edge.trans m.vertex) d = F}

/-- Property (2.10): the probability of a map, that is of its class for `SameMap`, depends only on the
number of faces of each degree. -/
def DependsOnFaceDegrees {n : ℕ} (μ : Measure (PointedMap n)) : Prop :=
  ∀ m m' : PointedMap n, faceDegrees m = faceDegrees m' →
    μ {m₁ | SameMap m₁ m} = μ {m₁ | SameMap m₁ m'}

/-- The increments of the coding path of a map with `n` edges, with multiplicity: `k - 1` for each face
of degree `2 k`, and `-1` for the others, `n + 1` in total. -/
def codingSteps {n : ℕ} (m : PointedMap n) : Multiset ℤ :=
  (faceDegrees m).map (fun k => ((k / 2 : ℕ) : ℤ) - 1) +
    Multiset.replicate (n + 1 - (faceDegrees m).card) (-1)

/-- The rescaled coding bridge `t ↦ B_{⌊n t⌋} / r`, where `B_j` is the sum of the first `j` increments of the
coding path, taken in the order given by the permutation `p` of an arbitrary enumeration. As in the
paper, the last of the `n + 1` increments is not used. -/
def codingBridge {n : ℕ} (r : ℝ) (ω : PointedMap n × Equiv.Perm (Fin (n + 1))) (t : I) : ℝ :=
  ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < ⌊(n : ℝ) * t⌋₊),
    (codingSteps ω.1).toList.getD (ω.2 i) 0 : ℤ) : ℝ) / r

/-- The graph distance on the vertices of a map, multiplied by `(2 r)^{-1/2}`. -/
abbrev rescaledMetric {n : ℕ} (r : ℝ) (hr : 0 < r) (m : PointedMap n) : MetricSpace (Cycles m.vertex) where
  dist u v := (√(2 * r))⁻¹ * (vertexGraph m.edge m.vertex).dist u v
  dist_self u := by simp
  dist_comm u v := by rw [SimpleGraph.dist_comm]
  dist_triangle u v w := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast m.connected.dist_triangle) (by positivity)
  eq_of_dist_eq_zero {u v} h := by
    have h2 : (√(2 * r))⁻¹ ≠ 0 := by positivity
    exact (m.connected.preconnected u v).dist_eq_zero_iff.1
      (by exact_mod_cast (mul_eq_zero.1 h).resolve_left h2)

/-- The vertices of a map, with the graph distance multiplied by `(2 r)^{-1/2}` and the uniform probability
measure. -/
def rescaledMap {n : ℕ} (r : ℝ) (hr : 0 < r) (m : PointedMap n) : MeasuredSpace :=
  let d := rescaledMetric r hr m
  { carrier := Cycles m.vertex
    metric := d
    compact := @Finite.compactSpace _ d.toUniformSpace.toTopologicalSpace _
    law := @uniformOn _ (@borel _ d.toUniformSpace.toTopologicalSpace) univ
    isProbabilityMeasure := by
      let t : TopologicalSpace (Cycles m.vertex) := d.toUniformSpace.toTopologicalSpace
      let b : MeasurableSpace (Cycles m.vertex) := @borel _ t
      have hb : @BorelSpace _ t b := @BorelSpace.mk _ t b rfl
      have ht : @T1Space _ t := by infer_instance
      have hs : MeasurableSingletonClass (Cycles m.vertex) :=
        ⟨fun x => (@isClosed_singleton _ t ht x).measurableSet⟩
      exact ProbabilityTheory.isProbabilityMeasure_uniformOn finite_univ ⟨m.point, trivial⟩ }

/-! ## Dimensions -/

section Dimensions

variable {E : Type*} [PseudoEMetricSpace E]

/-- `log N(ε) / log (1/ε)`, where `N(ε)` is the least number of closed balls of radius `ε`,
centred in `A`, that cover `A`. -/
def boxRatio (A : Set E) (ε : ℝ≥0) : EReal :=
  ENNReal.log (Metric.coveringNumber ε A : ℝ≥0∞) / (Real.log (1 / (ε : ℝ)) : EReal)

/-- The lower Minkowski dimension. -/
def lowerMinkowskiDim (A : Set E) : EReal := liminf (boxRatio A) (𝓝[>] 0)

/-- The upper Minkowski dimension. -/
def upperMinkowskiDim (A : Set E) : EReal := limsup (boxRatio A) (𝓝[>] 0)

/-- The packing dimension: the infimum of `sup_i (upper Minkowski dimension of A_i)` over the
countable covers `(A_i)` of `A`. This classical characterization is taken as the definition. -/
def packingDim (A : Set E) : EReal :=
  ⨅ (s : ℕ → Set E) (_ : A ⊆ ⋃ i, s i), ⨆ i, upperMinkowskiDim (s i)

end Dimensions

/-- **Theorem 1.2.** The exponents satisfy `1 ≤ γ ≤ η ≤ 2`. Let `X` be a Lévy process satisfying the
standing assumptions `Admissible` and `HasIntegrableCharFun`, and let `M_k` be random rooted pointed
bipartite plane maps with `N_k` edges, `N_k` strictly increasing, satisfying (2.10), with laws `μ k`,
whose coding bridges, with increments in uniform random order, divided by `r_k → ∞`, converge in law to
the bridge `b` of `X` for the Skorokhod topology. From every subsequence one can extract a further one
along which the maps, with distances multiplied by `(2 r_k)^{-1/2}`, converge in law for the
Gromov–Hausdorff–Prokhorov topology. For every such limit `E`, almost surely, `E` has Hausdorff and lower
Minkowski dimension `2 γ`, and packing and upper Minkowski dimension `2 η`. -/
theorem levyMap_dimensions {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : ℝ≥0 → Ω → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {b : I → Ω' → ℝ} (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hb : IsBridge X P b Q)
    {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)] (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : ConvergesInLaw SkorokhodConv
      (fun k => (μ k).prod (uniformOn (univ : Set (Equiv.Perm (Fin (N k + 1))))))
      (fun k => codingBridge (r k)) Q (fun ω t => b t ω)) :
    (1 ≤ lowerIndex T.psi ∧ lowerIndex T.psi ≤ upperIndex T.psi ∧ upperIndex T.psi ≤ 2) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ E : I → MeasuredSpace,
      ConvergesInLaw GHPConv (fun j => μ (φ (χ j)))
        (fun j => rescaledMap (r (φ (χ j))) (hr (φ (χ j)))) volume E) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
      [IsProbabilityMeasure P₀] (E : Ω₀ → MeasuredSpace),
      ConvergesInLaw GHPConv (fun j => μ (φ j)) (fun j => rescaledMap (r (φ j)) (hr (φ j))) P₀ E →
        ∀ᵐ ω ∂P₀, (dimH (univ : Set (E ω).carrier) : EReal) = (2 * lowerIndex T.psi : ℝ) ∧
          lowerMinkowskiDim (univ : Set (E ω).carrier) = (2 * lowerIndex T.psi : ℝ) ∧
          packingDim (univ : Set (E ω).carrier) = (2 * upperIndex T.psi : ℝ) ∧
          upperMinkowskiDim (univ : Set (E ω).carrier) = (2 * upperIndex T.psi : ℝ) := by
  sorry

end LevyMaps.Challenge12
