module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Statements.BrownianSphere
public import LevyMaps.Proofs.Brownian.TwoPoint
public import LevyMaps.Proofs.Brownian.LimitSpace
public import LevyMaps.Proofs.Theorem23.RadialLimit
public import LevyMaps.Proofs.Theorem23.JointLimits
public import LevyMaps.Proofs.Theorem23.WithLooptrees
public import LevyMaps.Proofs.Theorem23.Uniqueness

/-!
# Theorem 2.3: scaling limits of the maps
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

section DiscreteMaps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
  {B : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))}
  {N : ℕ → ℕ} {μ : ∀ k, Measure (PointedMap (N k))} [∀ k, IsProbabilityMeasure (μ k)]
  {r : ℕ → ℝ}

/-- **Theorem 2.3(1).** The distances to the distinguished vertex converge jointly
with the excursion and its labels to the labels minus their minimum.
The radial distances use the repeated contour positions of the map code.
The distinguished vertex is kept apart from those positions. -/
theorem pointDistCode_converges (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    TendstoInDistribution
      (fun k (m : PointedMap (N k)) => ((m.code (r k)).1, m.pointDistCode (r k)))
      atTop (fun p => (p, labelsAboveMin p.2)) μ (L : Measure _) := by
  exact reduction_pointDistCode_converges hT hX hint hQ hL hN hμ hr hr' hB

/-- **Theorem 2.3(1)–(4).** Every subsequence has a further joint limit. Every such
limit has the labelled excursion marginal, a continuous pseudo-distance bounded by
the two-arc expression, and the scalar two-point law. Along each joint limit the distances
to the distinguished vertex and the measured maps converge jointly with the code; the
measured maps converge to the quotient of the limit. The convergence of the laws of the
measured maps alone is also stated, for the law used in the other theorems.
The repeated contour positions are those of the map code. Clause (4) uses two
independent uniform times in place of the printed identity of processes.
Existence, the first marginal, the pseudo-distance, the arc bound and GHP
convergence are also in the joint map limit specification. -/
theorem jointMapLimit_theorem23 (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode),
      StrictMono χ ∧ IsJointMapLimit μ r (φ ∘ χ) Λ) ∧
    ∀ (φ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode), IsJointMapLimit μ r φ Λ →
      IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) ((Λ : Measure MapCode).map Prod.fst) ∧
      (∀ᵐ p ∂(Λ : Measure MapCode), p.2 ∈ pseudometricCodes ∧
        ∀ s t : I, p.2 (s, t) ≤ mapDistCirc p.1.2 s t) ∧
      TendstoInDistribution
        (fun j (m : PointedMap (N (φ j))) =>
          (m.code (r (φ j)), m.pointDistCode (r (φ j)),
            MeasuredGHSpace.scale (√(2 * r (φ j)))⁻¹
              (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hr (φ j))))) (mapSpace m)))
        atTop (fun p => (p, labelsAboveMin p.1.2, codeSpace p.2))
        (fun j => μ (φ j)) (Λ : Measure MapCode) ∧
      Tendsto (fun j => rescaledMapLaw (μ (φ j)) (r (φ j)) (hr (φ j))) atTop
        (𝓝 (Λ.map fun p => codeSpace p.2)) ∧
      MapTwoPointIdentity Λ := by
  exact reduction_jointMapLimit_theorem23 hT hX hint hQ hN hμ hr hr' hB

/-- **Theorem 2.3, jointly with Theorem 2.1(2).** Suppose that the number of odd steps of
the coding bridges, divided by the squared scale, converges in probability to 2 * a * β.
Then along each joint limit the path, the labels, the distances in the map, the distances
to the distinguished vertex, the distance matrix of the looptree on its distinct vertices,
the measured looptree and the measured map converge jointly. The limits are functions of
the limit code, with looptree coefficient (a + 1) / 2. -/
theorem jointMapLimit_looptree_converges (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {a : ℝ} (ha : 0 ≤ a) (ha0 : T.β = 0 → a = 0)
    (hodd : ∀ ε : ℝ, 0 < ε → Tendsto (fun k =>
      μ k {m | ε < |(((codingSteps m).filter fun x => Odd x).card : ℝ) / (r k) ^ 2 - 2 * a * T.β|})
        atTop (𝓝 0)) :
    ∀ (φ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode), IsJointMapLimit μ r φ Λ →
      (∀ᵐ p ∂(Λ : Measure MapCode), ∀ s t : I,
        loopCode ((a + 1) / 2) p.1.1 (s, t) = looptreeDist ((a + 1) / 2) p.1.1 s t) ∧
      TendstoInDistribution
        (fun j (m : PointedMap (N (φ j))) =>
          ((m.code (r (φ j)), m.pointDistCode (r (φ j))),
            wordLooptreeMatrix (N (φ j)) (r (φ j)) m.treeCode.word,
            rescaledWordLooptree (N (φ j)) (r (φ j)) (hr (φ j)) m.treeCode.word,
            MeasuredGHSpace.scale (√(2 * r (φ j)))⁻¹
              (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hr (φ j))))) (mapSpace m)))
        atTop
        (fun p => ((p, labelsAboveMin p.1.2), loopCode ((a + 1) / 2) p.1.1,
          measuredPathLooptree ((a + 1) / 2) p.1.1, codeSpace p.2))
        (fun j => μ (φ j)) (Λ : Measure MapCode) := by
  exact reduction_jointMapLimit_looptree_converges hT hX hint hQ hN hμ hr hr' hB ha ha0 hodd

/-- **Theorem 2.3(5), Brownian case.** If the Lévy measure vanishes, the whole sequence of rescaled
codes converges to the joint law with the chain distance, and the rescaled measured maps converge
to the Brownian sphere with distances multiplied by `(2 β)^(1/4) / √3`. -/
theorem mapCodes_converge_brownian (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (hBrownian : T.π = 0)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hSphere : BrownianMap.IsLabelledExcursionLaw B)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    ∃ Λ : ProbabilityMeasure MapCode, IsMapStarLaw L Λ ∧
      IsJointMapLimit μ r id Λ ∧
      (Λ.map fun p => codeSpace p.2) = scaledSphereLaw T.β (beta_pos hT hBrownian) B ∧
      Tendsto (fun k => rescaledMapLaw (μ k) (r k) (hr k)) atTop
        (𝓝 (scaledSphereLaw T.β (beta_pos hT hBrownian) B)) := by
  obtain ⟨Λ, hΛ, hlim, hconv⟩ := reduction_mapCodes_converge_brownian hT hX hint hQ hBrownian hL
    (reduction_brownianTwoPointIdentity hT hX hint hQ hBrownian hL) hN hμ hr hr' hB
  have hspace := map_codeSpace_eq_scaledSphereLaw hT hX hint hQ hBrownian hL hSphere hΛ
  exact ⟨Λ, hΛ, hlim, hspace, hspace ▸ hconv⟩

/-- **Theorem 2.3(5), stable case.** For Laplace exponent c q^α with c positive
and 1 < α < 2, the stable two-point identity implies convergence of the whole
sequence to the joint law with the chain distance, and to its measured quotient.
Using the actual excursion absorbs the factor c^(1/(2 α)) in the chain distance. -/
theorem mapCodes_converge_stable (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c)
    (hStable : ∀ q : ℝ, 0 ≤ q → T.psi q = c * q ^ α)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hStableTwoPoint : StableTwoPointIdentity L)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    ∃ Λ : ProbabilityMeasure MapCode, IsMapStarLaw L Λ ∧
      IsJointMapLimit μ r id Λ ∧
      Tendsto (fun k => rescaledMapLaw (μ k) (r k) (hr k)) atTop (𝓝 (Λ.map fun p => codeSpace p.2)) := by
  exact reduction_mapCodes_converge_stable hT hX hint hQ hα hc hStable hL hStableTwoPoint hN hμ hr
    hr' hB

end DiscreteMaps

end LevyMaps
