module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Linear interpolation of values on a grid
-/

@[expose] public section

namespace LevyMaps

open Set
open scoped unitInterval

/-- The weight of the grid point `i / n` at the time `t` for the linear interpolation. -/
noncomputable def gridWeight (n i : ℕ) (t : I) : ℝ := max 0 (1 - |(n : ℝ) * t - i|)

/-- The linear interpolation of the values `x i` at the times `i / n`, `i ≤ n`. -/
noncomputable def gridPath (n : ℕ) (x : ℕ → ℝ) : C(I, ℝ) where
  toFun t := ∑ i ∈ Finset.range (n + 1), gridWeight n i t * x i
  continuous_toFun := by simp only [gridWeight]; fun_prop

/-- The bilinear interpolation of the values `x i l` at the pairs of times `(i / n, l / n)`, `i, l ≤ n`. -/
noncomputable def gridMatrix (n : ℕ) (x : ℕ → ℕ → ℝ) : C(I × I, ℝ) where
  toFun p := ∑ i ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
    gridWeight n i p.1 * gridWeight n l p.2 * x i l
  continuous_toFun := by simp only [gridWeight]; fun_prop

theorem gridWeight_nonneg (n i : ℕ) (t : I) : 0 ≤ gridWeight n i t := le_max_left _ _

theorem abs_sub_lt_of_gridWeight_ne_zero {n i : ℕ} {t : I} (h : gridWeight n i t ≠ 0) :
    |(n : ℝ) * t - i| < 1 := by
  by_contra h'
  exact h (max_eq_left (by linarith [not_lt.mp h']))

/-- The weights at the time `t` have sum `1`. -/
theorem sum_gridWeight {n : ℕ} (hn : 0 < n) (t : I) : ∑ i ∈ Finset.range (n + 1), gridWeight n i t = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℝ) * t := mul_nonneg hn'.le t.2.1
  have h1 : (n : ℝ) * t ≤ n := mul_le_of_le_one_right hn'.le t.2.2
  set m := ⌊(n : ℝ) * t⌋₊ with hm
  have hm0 : (m : ℝ) ≤ n * t := Nat.floor_le h0
  have hm1 : (n : ℝ) * t < m + 1 := Nat.lt_floor_add_one _
  have hzero : ∀ i, i ≠ m → i ≠ m + 1 → gridWeight n i t = 0 := by
    intro i hi hi'
    by_contra h
    have h2 := abs_lt.mp (abs_sub_lt_of_gridWeight_ne_zero h)
    have h3 : (i : ℝ) < m + 2 := by linarith
    have h4 : (m : ℝ) < i + 1 := by linarith
    have h5 : i < m + 2 := by exact_mod_cast h3
    have h6 : m < i + 1 := by exact_mod_cast h4
    omega
  have hwm : gridWeight n m t = 1 - (n * t - m) := by
    rw [gridWeight, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  have hmn : m ≤ n := by exact_mod_cast hm0.trans h1
  rcases hmn.lt_or_eq with hlt | heq
  · have hwm1 : gridWeight n (m + 1) t = n * t - m := by
      rw [gridWeight, Nat.cast_add, Nat.cast_one, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub, Finset.sum_pair (by omega), hwm, hwm1]
    · ring
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hzero i hi.1 hi.2
  · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega)), hwm]
    · have : (m : ℝ) = n := by exact_mod_cast heq
      linarith
    · intro i hi him
      exact hzero i him (by have := Finset.mem_range.mp hi; omega)

/-- The interpolation is within `ε` of a value `y` at `t` if the values at the grid points at distance less than
`1 / n` from `t` are. -/
theorem abs_gridPath_sub_le {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) (t : I) (y : ℝ) {ε : ℝ}
    (h : ∀ i ≤ n, |(n : ℝ) * t - i| < 1 → |x i - y| ≤ ε) : |gridPath n x t - y| ≤ ε := by
  have h1 : gridPath n x t - y = ∑ i ∈ Finset.range (n + 1), gridWeight n i t * (x i - y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_gridWeight hn, one_mul]
    rfl
  calc |gridPath n x t - y| ≤ ∑ i ∈ Finset.range (n + 1), gridWeight n i t * ε := by
        rw [h1]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [abs_mul, abs_of_nonneg (gridWeight_nonneg n i t)]
        by_cases hw : gridWeight n i t = 0
        · simp [hw]
        · exact mul_le_mul_of_nonneg_left
            (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (abs_sub_lt_of_gridWeight_ne_zero hw))
            (gridWeight_nonneg n i t)
    _ = ε := by rw [← Finset.sum_mul, sum_gridWeight hn, one_mul]

theorem gridPath_div {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) {i : ℕ} (t : I) (ht : (t : ℝ) = i / n) :
    gridPath n x t = x i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := abs_gridPath_sub_le hn x t (x i) (ε := 0) fun l _ hl => by
    rw [ht, mul_div_cancel₀ _ hn', abs_lt] at hl
    have h1 : (i : ℝ) < l + 1 := by linarith
    have h2 : (l : ℝ) < i + 1 := by linarith
    have h3 : i < l + 1 := by exact_mod_cast h1
    have h4 : l < i + 1 := by exact_mod_cast h2
    have : l = i := by omega
    simp [this]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem abs_gridMatrix_sub_le {n : ℕ} (hn : 0 < n) (x : ℕ → ℕ → ℝ) (s t : I) (y : ℝ) {ε : ℝ}
    (h : ∀ i ≤ n, ∀ l ≤ n, |(n : ℝ) * s - i| < 1 → |(n : ℝ) * t - l| < 1 → |x i l - y| ≤ ε) :
    |gridMatrix n x (s, t) - y| ≤ ε := by
  have h1 : gridMatrix n x (s, t) = gridPath n (fun i => gridPath n (x i) t) s := by
    change ∑ i ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1), _ =
      ∑ i ∈ Finset.range (n + 1), gridWeight n i s * ∑ l ∈ Finset.range (n + 1), _
    simp only [Finset.mul_sum, mul_assoc]
  rw [h1]
  exact abs_gridPath_sub_le hn _ s y fun i hi hs =>
    abs_gridPath_sub_le hn _ t y fun l hl ht => h i hi l hl hs ht

theorem measurable_gridPath (n : ℕ) [MeasurableSpace C(I, ℝ)] [BorelSpace C(I, ℝ)] :
    Measurable (gridPath n) := by
  refine Continuous.measurable (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  change Continuous fun p : (ℕ → ℝ) × I => ∑ i ∈ Finset.range (n + 1), gridWeight n i p.2 * p.1 i
  simp only [gridWeight]
  fun_prop

theorem measurable_gridMatrix (n : ℕ) [MeasurableSpace C(I × I, ℝ)] [BorelSpace C(I × I, ℝ)] :
    Measurable (gridMatrix n) := by
  refine Continuous.measurable (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  change Continuous fun p : (ℕ → ℕ → ℝ) × I × I => ∑ i ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
    gridWeight n i p.2.1 * gridWeight n l p.2.2 * p.1 i l
  simp only [gridWeight]
  fun_prop

end LevyMaps
