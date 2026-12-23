module

public import Mathlib.Probability.BrownianMotion.Basic
public import LevyMaps.Probability.DyadicRuin

/-!
# Dyadic ruin estimates for Brownian motion

Lemma 4.12.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- **Lemma 4.12.** For standard Brownian motion, almost surely
at all sufficiently small dyadic scales `r`, the level `-r log(1/r)^(10 K)`
is reached before time `r^(2(1-1/log(log(1/r))))`. For each `0 ≤ k ≤ K`,
writing `a = r log(1/r)^(10 k)`, the level `-a` is reached before the positive
level `a log(1/r)^3`. For at least `c K` positive indices up to `K`, the final
interval of length `a²` up to the first hit of `-a` is below `-r` (its left endpoint is excluded)
and `+a` has yet to be reached. The same constant `c` works for every Brownian
motion. The paper's integer is written as a natural floor, which agrees for
small `r`. As in the printed lemma, the scales are dyadic, and the barrier in
the second assertion is a level. -/
theorem brownian_ae_dyadic_ruin :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}, IsBrownianReal W P →
        ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
          let r : ℝ := ((2 : ℝ)⁻¹) ^ n
          let L := Real.log (1 / r)
          let K : ℕ := ⌊L / (Real.log L) ^ (3 : ℕ)⌋₊
          let a := fun k : ℕ => r * L ^ (10 * k)
          (∃ t : ℝ≥0, W t ω = -a K ∧ (t : ℝ) < r ^ (2 * (1 - 1 / Real.log L))) ∧
          (∀ k : ℕ, k ≤ K →
            ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -a k} t ∧
              ∀ s : ℝ≥0, s ≤ t → W s ω < a k * L ^ (3 : ℕ)) ∧
          ∃ good : Finset ℕ, c * (K : ℝ) ≤ (good.card : ℝ) ∧
            ∀ k ∈ good, 1 ≤ k ∧ k ≤ K ∧
              ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -a k} t ∧
                (a k) ^ (2 : ℕ) ≤ (t : ℝ) ∧
                (∀ s : ℝ≥0, s ≤ t → (t : ℝ) - (a k) ^ (2 : ℕ) < (s : ℝ) → W s ω < -r) ∧
                (∀ s : ℝ≥0, s ≤ t → W s ω < a k) := by
  exact exists_brownian_ae_dyadic_ruin

end LevyMaps
