module

public import LevyMaps.Proofs.Levy.Oscillation
public import LevyMaps.Proofs.Levy.UniformMaximal

/-!
# Oscillation covers under a quadratic bound on the characteristic exponent
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal

universe u

/-- If the characteristic exponent is at most `C (1 + u²)` then, for `0 < r ≤ 1` and `0 < b ≤ 1`, the
path on `[0,b]` has a cover by `m` intervals of oscillation at most `2 r`, outside an event of
probability at most `K / (m r²)`, where `K` depends only on `C`. -/
theorem exists_measure_not_oscCover_le_of_charExponent_le (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {T : LevyTriple} {X : Ω → DLoc}, T.Admissible → IsLevyProcess T X P →
      (∀ v : ℝ, ‖T.charExponent v‖ ≤ C * (1 + v ^ 2)) → ∀ r : ℝ, 0 < r → r ≤ 1 →
        ∀ b : ℝ≥0, 0 < b → b ≤ 1 → ∀ m : ℕ, 0 < m → ∃ B : Set (D (b : ℝ) ℝ), MeasurableSet B ∧
          P {ω | DLoc.restrict b (X ω) ∈ B} ≤ ENNReal.ofReal (K / (m * r ^ 2)) ∧
          ∀ g ∉ B, OscCover g r m := by
  obtain ⟨K0, hK0pos, hK0⟩ := exists_measure_sup_le_of_charExponent_le C
  refine ⟨48 * max K0 1, by positivity, ?_⟩
  intro Ω _ P _ T X hT hX hC r hr hr1 b hb hb1 m hm
  have hmax : ∀ {Y : Ω → DLoc}, IsLevyProcess T Y P → ∀ (t : ℝ≥0) {x : ℝ}, 0 < x → x ≤ 1 →
      P {ω | ∃ u ≤ t, x < |DLoc.eval u (Y ω)|} ≤
        ENNReal.ofReal (K0 * (t : ℝ) * (x⁻¹) ^ 2) := by
    intro Y hY t x hx0 hx1
    have h := hK0 P hT hY hC t hx0 hx1
    have heq : K0 * (t : ℝ) / x ^ 2 = K0 * (t : ℝ) * (x⁻¹) ^ 2 := by
      field_simp [ne_of_gt hx0]
    rwa [heq] at h
  have hGge1 : ∀ x : ℝ, 0 < x → x ≤ 1 → 1 ≤ (x⁻¹) ^ 2 := by
    intro x hx0 hx1
    have hxinv : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).mpr hx1
    nlinarith [hxinv, inv_nonneg.mpr hx0.le]
  obtain ⟨B, hBmeas, hBprob, hcover⟩ :=
    exists_measure_not_oscCover_le_of_bound hT hX K0 hK0pos (fun x => (x⁻¹) ^ 2)
      hmax hGge1 r hr hr1 b hb hb1 m hm
  refine ⟨B, hBmeas, ?_, hcover⟩
  have heq : 48 * max K0 1 * (r⁻¹) ^ 2 / (m : ℝ) =
      (48 * max K0 1) / (m * r ^ 2) := by
    have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    field_simp [ne_of_gt hr, hmne]
  rwa [heq] at hBprob

end LevyMaps
