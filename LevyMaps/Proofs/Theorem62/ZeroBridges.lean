module

public import LevyMaps.Proofs.Theorem62.FixedTimeCodes
public import LevyMaps.Proofs.Theorem12.BridgeApproximation
public import LevyMaps.Proofs.Theorem12.VervaatWord
public import LevyMaps.Proofs.Levy.ExcursionConvergence
public import LevyMaps.Proofs.Levy.UniformCover
public import LevyMaps.Proofs.Levy.BridgeMinimum

/-!
# Theorem 6.2 for the excursions
-/

@[expose] public section

namespace LevyMaps

open Set Filter MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal Topology unitInterval

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple}
  {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

/-- A bridge is a limit of random words. -/
theorem IsBridgeLaw.isWordLimit_id (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) : IsWordLimit (fun f => f) Q := by
  rcases IsBridgeLaw.exists_tendsto_arrangedWords hT hX hint hQ with
    ⟨ν, hprob, hsum, hlarge, hlim⟩
  refine ⟨ν, fun _ _ _ => 0, hprob, hsum, hlarge, ?_, ?_⟩
  · intro j x p _
    simp [rotatedWord_zero]
  · intro F
    simpa only [arrangedLaw] using hlim F

/-- A bridge is a limit of random words on which the Vervaat transformation acts as a rotation. -/
theorem IsBridgeLaw.isWordLimit_vervaatD (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) : IsWordLimit vervaatD Q := by
  rcases IsBridgeLaw.exists_tendsto_arrangedWords hT hX hint hQ with
    ⟨ν, hprob, hsum, hlarge, hlim⟩
  refine ⟨ν, fun _ x p => minIndex x p, hprob, hsum, hlarge, ?_, ?_⟩
  · intro j x p hx
    simpa only [rotatedWord] using vervaatD_wordPath x hx p (by positivity : 0 < (((j : ℝ) + 1) ^ 3))
  · intro F
    simpa only [arrangedLaw] using hlim F

end

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
  {X' : Ω' → DLoc}

/-- The labelled looptrees of the excursions converge in law. -/
theorem labelledLooptreesConverge_excursion (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    {Q : ℕ → Measure (D 1 ℝ)} {Q' : Measure (D 1 ℝ)} (hQ : ∀ n, IsBridgeLaw (X n) (P n) (Q n))
    (hQ' : IsBridgeLaw X' P' Q') :
    LabelledLooptreesConverge atTop (fun n => (Q n).map vervaatD) (Q'.map vervaatD) := by
  classical
  let : ∀ n, IsProbabilityMeasure (Q n) := fun n => (hQ n).isProbabilityMeasure
  let : IsProbabilityMeasure Q' := hQ'.isProbabilityMeasure
  obtain ⟨K, _hKpos, hcover⟩ :=
    exists_forall_measure_not_oscCover_excursion_le hT hX hint hT' hX' hint' hconv hQ
  refine labelledLooptreesConverge_of_isWordLimit (Φ := vervaatD)
    (fun n => IsBridgeLaw.isWordLimit_vervaatD (hT n) (hX n) (hint n) (hQ n))
    (tendstoInDistribution_bridgeTo hT hX hint hT' hX' hint' hconv 0
      (fun n => (hQ n).isBridgeLawTo) hQ'.isBridgeLawTo)
    measurable_vervaatD
    (fun n => IsBridgeLaw.ae_continuousAt_vervaatD (hT n) (hX n) (hint n) (hQ n))
    (IsBridgeLaw.ae_continuousAt_vervaatD hT' hX' hint' hQ')
    (fun n => IsBridgeLaw.ae_noNegJump_vervaatD (hT n) (hX n) (hint n) (hQ n))
    (IsBridgeLaw.ae_noNegJump_vervaatD hT' hX' hint' hQ')
    (K := K) ?_
  intro n r hr hr1 m hm
  have hmeas : MeasurableSet {f : D 1 ℝ | ¬ OscCover f r (2 * m + 4)} :=
    (measurableSet_oscCover (by norm_num : (0 : ℝ) < 1) r (2 * m + 4)).compl
  rw [Measure.map_apply measurable_vervaatD hmeas]
  exact hcover n r hr hr1 m hm

end LevyMaps
