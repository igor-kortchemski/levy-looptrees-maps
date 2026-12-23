module

public import LevyMaps.Statements.Definitions
public import LevyMaps.Proofs.Theorem11.Bridge
public import LevyMaps.Proofs.Theorem11.Density
public import LevyMaps.Proofs.Theorem11.Dimensions
public import LevyMaps.Proofs.Theorem11.Distance
public import LevyMaps.Proofs.Theorem11.GaussianIntegrability
public import LevyMaps.Proofs.Theorem11.Indices
public import LevyMaps.Proofs.Theorem11.LevyExistence
public import LevyMaps.Proofs.Theorem11.Stable

/-!
# Theorem 1.1 and its companion statements
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory BlumenthalGetoor BGW.Skorokhod
open scoped NNReal ENNReal unitInterval Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

/-- **Theorem 1.1.** Almost surely, the looptree coded by the normalized excursion of `X` has
Hausdorff and lower Minkowski dimension `γ`, and packing and upper Minkowski dimension `η`. -/
theorem looptree_dimensions (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂Q,
      (dimH (univ : Set (Looptree (vervaatD f))) : EReal) = (lowerIndex T.psi : EReal) ∧
      lowerMinkowskiDim (univ : Set (Looptree (vervaatD f))) = (lowerIndex T.psi : EReal) ∧
      packingDim (univ : Set (Looptree (vervaatD f))) = (upperIndex T.psi : EReal) ∧
      upperMinkowskiDim (univ : Set (Looptree (vervaatD f))) = (upperIndex T.psi : EReal) := by
  exact looptree_dimensions_aux hT hX hint hQ

/-- Companion: `1 ≤ γ ≤ η ≤ 2`. -/
theorem index_bounds (hT : T.Admissible) :
    1 ≤ lowerIndex T.psi ∧ lowerIndex T.psi ≤ upperIndex T.psi ∧ upperIndex T.psi ≤ 2 := by
  exact index_bounds_aux hT

/-- Companion: every admissible triple is that of a Lévy process. -/
theorem exists_isLevyProcess (hT : T.Admissible) :
    ∃ P : Measure DLoc, IsProbabilityMeasure P ∧ IsLevyProcess T id P := by
  exact exists_isLevyProcess_aux hT

/-- Companion: the integrability condition holds when `β > 0`. -/
theorem hasIntegrableCharFun_of_beta_pos (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hβ : 0 < T.β) : HasIntegrableCharFun X P := by
  exact hasIntegrableCharFun_of_beta_pos_aux hT hX hβ

/-- Companion: the hypotheses also hold for processes without Gaussian part, such as the
`α`-stable ones with `1 < α < 2`, for which `ψ(λ) = λ^α`. -/
theorem stableTriple_spec {α : ℝ} (hα : 1 < α ∧ α < 2) :
    (stableTriple α).Admissible ∧ (∀ l : ℝ, 0 ≤ l → (stableTriple α).psi l = l ^ α) ∧
      ∀ {X : Ω → DLoc}, IsLevyProcess (stableTriple α) X P → HasIntegrableCharFun X P := by
  exact ⟨stableTriple_admissible hα, fun _ hl => stableTriple_psi hα hl,
    fun hX => hasIntegrableCharFun_stable hα hX⟩

/-- Companion: `p_t` is a nonnegative density of `X_t`, and `p_1(0) > 0`. -/
theorem transitionDensity_spec (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) :
    (∀ t : ℝ≥0, 0 < t → P.map (fun ω => DLoc.eval t (X ω)) =
      volume.withDensity fun x => ENNReal.ofReal (transitionDensity X P t x)) ∧
    (∀ (t : ℝ≥0) (x : ℝ), 0 < t → 0 ≤ transitionDensity X P t x) ∧
    0 < transitionDensity X P 1 0 := by
  exact ⟨fun _ ht => map_eval_eq_withDensity hX hint ht,
    fun _ x ht => transitionDensity_nonneg hX hint ht x,
    transitionDensity_one_zero_pos hT hX hint fun t _ hl => laplace_eval hX t hl⟩

/-- Companion: the bridge law exists and is unique. -/
theorem existsUnique_isBridgeLaw (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) : ∃! Q : Measure (D 1 ℝ), IsBridgeLaw X P Q := by
  exact existsUnique_isBridgeLaw_aux hT hX hint (transitionDensity_spec hT hX hint).2.2

/-- Companion: almost surely, the excursion is nonnegative, vanishes at both ends and has no
negative jump, the sums in the looptree distance converge, and this distance is a continuous
pseudo-distance, so the zero pseudo-distance is not used in `Looptree`. -/
theorem looptree_distance_spec (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂Q,
      (vervaatD f 0 = 0 ∧ vervaatD f 1 = 0 ∧ (∀ t, 0 ≤ vervaatD f t) ∧
        ∀ t, Function.leftLim (vervaatD f) t ≤ vervaatD f t) ∧
      (∀ b t : I, Summable fun r : I =>
        if Prec (vervaatD f) b r ∧ Prec (vervaatD f) r t then
          cycleDist (vervaatD f) r 0 (residual (vervaatD f) r t) else 0) ∧
      ∀ a : ℝ, 0 ≤ a → (looptreePseudometric a (vervaatD f)).distance =
        looptreeDist a (vervaatD f) := by
  exact looptree_distance_spec_aux hT hX hint hQ

end LevyMaps
