module

public import LevyMaps.Statements.LooptreeLemmas
public import LevyMaps.Statements.MapCode
public import LevyMaps.Analysis.BlumenthalGetoor
public import LevyMaps.Proofs.Theorem12.MapCodeDist
public import LevyMaps.Proofs.Theorem12.MapCodeLaw
public import LevyMaps.Proofs.Theorem12.JointLimit
public import LevyMaps.Proofs.Theorem12.LimitBallVolume
public import LevyMaps.Proofs.Theorem12.LabelHolderTime

/-!
# Joint limits of the path, the labels and the distances of the maps

Properties of the joint limits, from Theorems 2.1 and 2.3 and Lemma 4.9, and Propositions 4.2 and 5.6.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure BGW.RandomMaps
  BlumenthalGetoor
open scoped NNReal ENNReal unitInterval

/-- Companion to `PointedMap.cornerDist`: the distances do not depend on the representative of the map. For every
representative `R` of a map with `n` edges and all `i, j < n`, the number `cornerDist i j` is the graph distance in `R` between
the origins of the edges that the bijection draws from the corners `i` and `j` of `R`. -/
theorem PointedMap.cornerDist_ofRaw {n : ℕ} (R : RawOrientedPointedMap n) (i j : Fin n) :
    PointedMap.cornerDist (n := n) (OrientedRootedPointedBipartiteMap.ofRaw R) i j =
      (mapSimpleGraph R.rotation).dist (orbit R.rotation.vertex (bdgjsSourceDart R i))
        (orbit R.rotation.vertex (bdgjsSourceDart R j)) := by
  exact PointedMap.cornerDist_ofRaw_eq R i j

/-! ### Properties of the joint limits -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
  {Q : ProbabilityMeasure (D 1 ℝ)}

/-- **Joint limits of the maps of Theorem 1.2.** Every subsequence has a further subsequence along which the rescaled
path, labels and distances converge in law. For every such limit `Λ`, along `φ`:

* the path and the labels have the law of the excursion with its Gaussian labels of parameter `1/3`;
* almost surely the function on the square is a pseudo-distance, it is at most `Z_s + Z_t - 2 m` where `m` is the larger
  of the infima of the labels `Z` on the two arcs `[s,t]` and `[0,s] ∪ [t,1]`, and it satisfies the separation property;
* the rescaled maps converge in law along `φ` to the space coded by this function.

The law of the path and the labels is that of Theorem 2.1(1). The existence of the limits, the pseudo-distance and the
convergence of the maps are Theorem 2.3(2), the bound with the two arcs is Theorem 2.3(3), and the separation property is
Lemma 4.9. The bound is stated for `s ≤ t`, where both arcs are nonempty;
the other case follows by symmetry of the pseudo-distance. The quotient `[0,1] / {D = 0}` of the paper is `codeSpace`,
with the image of the Lebesgue measure. -/
theorem jointMapLimit_spec (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)] (hμ : ∀ k, DependsOnFaceDegrees (μ k)) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hr' : Tendsto r atTop atTop) (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode),
      StrictMono χ ∧ IsJointMapLimit μ r (φ ∘ χ) Λ) ∧
    ∀ (φ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode), IsJointMapLimit μ r φ Λ →
      IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) ((Λ : Measure MapCode).map Prod.fst) ∧
      (∀ᵐ x ∂(Λ : Measure MapCode), x.2 ∈ pseudometricCodes ∧
        (∀ s t : I, s ≤ t → x.2 (s, t) ≤ x.1.2 s + x.1.2 t -
          2 * max (sInf (x.1.2 '' Icc s t)) (sInf (x.1.2 '' (Iic s ∪ Ici t)))) ∧
        Separates x.1.1 x.1.2 fun s t => x.2 (s, t)) ∧
      Tendsto (fun j => rescaledMapLaw (μ (φ j)) (r (φ j)) (hr (φ j))) atTop
        (𝓝 (Λ.map fun x => codeSpace x.2)) := by
  exact jointMapLimit_properties hT hX hint hQ hN μ hμ hr hr' hB

/-- **Proposition 4.2.** For every joint limit of the maps of Theorem 1.2, almost surely, for almost every `u`, for every
`0 < δ < 1` and all large `n`, the ball of radius `2^{-n}` around `u` for the limit `D` of the distances has volume less
than `1 / ψ(2^{2n(1-δ)})`.

"Almost every `u`", after the limit is fixed, means that `u` is a uniform variable independent of the path, the labels
and `D` together. The paper only asks for independence of the excursion, which is not enough to give this statement. The
condition `δ < 1` is added: for `δ ≥ 1` the exponent `ψ` is evaluated near `0` or `1`, where it can be negative. -/
theorem jointMapLimit_ae_volume_ball_lt (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) {N : ℕ → ℕ} (hN : StrictMono N)
    (μ : ∀ k, Measure (PointedMap (N k))) [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, DependsOnFaceDegrees (μ k)) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) {φ : ℕ → ℕ} {Λ : ProbabilityMeasure MapCode}
    (hΛ : IsJointMapLimit μ r φ Λ) :
    ∀ᵐ x ∂(Λ : Measure MapCode), ∀ᵐ u : I, ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ n : ℕ in atTop,
      volume {t : I | x.2 (u, t) ≤ (2 : ℝ) ^ (-(n : ℝ))} <
        ENNReal.ofReal (T.psi ((2 : ℝ) ^ (2 * (n : ℝ) * (1 - δ))))⁻¹ := by
  obtain ⟨hL, hx, -⟩ := (jointMapLimit_properties hT hX hint hQ hN μ hμ hr hr' hB).2 φ Λ hΛ
  exact IsBridgeLaw.ae_volume_ball_lt_of_separates hT hX hint hQ hL (hx.mono fun x h => ⟨h.1, h.2.2⟩)

/-- **Proposition 5.6.** For every joint limit of the maps of Theorem 1.2, almost surely, for every `0 < a < 1 / (2 η)`,
where `η` is the upper index of `ψ`, the limit `D` of the distances satisfies `D(s,t) ≤ C |t - s|^a` for all `s, t`, with
a random constant `C`. The condition on `a` is written `a (2 η) < 1`. -/
theorem jointMapLimit_ae_exists_holder (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) {N : ℕ → ℕ} (hN : StrictMono N)
    (μ : ∀ k, Measure (PointedMap (N k))) [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, DependsOnFaceDegrees (μ k)) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) {φ : ℕ → ℕ} {Λ : ProbabilityMeasure MapCode}
    (hΛ : IsJointMapLimit μ r φ Λ) :
    ∀ᵐ x ∂(Λ : Measure MapCode), ∀ a : ℝ, 0 < a → a * (2 * upperIndex T.psi) < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ s t : I, x.2 (s, t) ≤ C * |(t : ℝ) - s| ^ a := by
  obtain ⟨hL, hx, -⟩ := (jointMapLimit_properties hT hX hint hQ hN μ hμ hr hr' hB).2 φ Λ hΛ
  have hZ := ae_of_ae_map measurable_fst.aemeasurable (IsLabelledLaw.ae_exists_holder_time hT hX hint hQ hL)
  filter_upwards [hZ, hx] with x hZ hx a ha hη
  obtain ⟨C, hC, h⟩ := hZ a ha hη
  -- the bound with the inner arc, for `s ≤ t`
  have key : ∀ s t : I, s ≤ t → x.2 (s, t) ≤ 2 * C * |(t : ℝ) - s| ^ a := by
    intro s t hst
    have hne : (x.1.2 '' Icc s t).Nonempty := (nonempty_Icc.2 hst).image _
    obtain ⟨u, hu, hum⟩ := (isCompact_Icc.image x.1.2.continuous).sInf_mem hne
    have h1 := hx.2.1 s t hst
    have h2 := le_max_left (sInf (x.1.2 '' Icc s t)) (sInf (x.1.2 '' (Iic s ∪ Ici t)))
    have hsu : (s : ℝ) ≤ u := hu.1
    have hut : (u : ℝ) ≤ t := hu.2
    have h3 : x.1.2 s - x.1.2 u ≤ C * |(t : ℝ) - s| ^ a :=
      (le_abs_self _).trans <| (h s u).trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (by
          rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith) ha.le) hC.le
    have h4 : x.1.2 t - x.1.2 u ≤ C * |(t : ℝ) - s| ^ a :=
      (le_abs_self _).trans <| (h t u).trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith) ha.le) hC.le
    linarith
  refine ⟨2 * C, by positivity, fun s t => ?_⟩
  rcases le_total s t with hst | hst
  · exact key s t hst
  · have hsymm : x.2 (s, t) = x.2 (t, s) := hx.1.2.1 s t
    rw [hsymm, abs_sub_comm]
    exact key t s hst

end LevyMaps
