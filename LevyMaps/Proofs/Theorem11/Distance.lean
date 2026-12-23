module

public import LevyMaps.Proofs.Levy.Occupation
public import LevyMaps.Proofs.Looptree.LoopPart
public import LevyMaps.Proofs.Looptree.Pseudometric
public import LevyMaps.Proofs.Theorem11.Density
public import LevyMaps.Proofs.Theorem11.Excursion

/-!
# Proof of the looptree distance
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

open Classical in
/-- Almost surely, the excursion is nonnegative, vanishes at both ends and has no negative jump, the
sums in the looptree distance converge, and this distance is a continuous pseudo-distance. -/
theorem looptree_distance_spec_aux (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂Q,
      (vervaatD f 0 = 0 ∧ vervaatD f 1 = 0 ∧ (∀ t, 0 ≤ vervaatD f t) ∧
        ∀ t, Function.leftLim (vervaatD f) t ≤ vervaatD f t) ∧
      (∀ b t : I, Summable fun r : I =>
        if Prec (vervaatD f) b r ∧ Prec (vervaatD f) r t then
          cycleDist (vervaatD f) r 0 (residual (vervaatD f) r t) else 0) ∧
      ∀ a : ℝ, 0 ≤ a → (looptreePseudometric a (vervaatD f)).distance =
        looptreeDist a (vervaatD f) := by
  have hpos : 0 < transitionDensity X P 1 0 :=
    transitionDensity_one_zero_pos hT hX hint fun t _ hl => laplace_eval hX t hl
  filter_upwards [hQ.ae_isLoopExcursion hT hX hint hpos (ae_runSup_pos hT hX)] with f hf
  exact ⟨hf, fun b t => summable_branch hf b t, fun _ ha => looptreePseudometric_distance hf ha⟩

end LevyMaps
