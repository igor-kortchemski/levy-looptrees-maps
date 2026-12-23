module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Unconditional Poisson count tails

The Poisson count estimate in the proof of Corollary 5.3 is proved directly
for Mathlib's actual Poisson measure. The factorial bound holds for every rate
and every natural cutoff, including zero. For positive cutoffs it implies the
paper's coefficient `(exp 1 / N)^N`, without using a restricted Chernoff bound
at a rate outside its stated range.
-/

@[expose] public section

namespace LevyMaps.PoissonTail

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- A countable discrete tail is the disjoint sum of its singleton masses. -/
theorem measure_tail_eq_tsum (μ : Measure ℕ) (N : ℕ) :
    μ (Ici N) = ∑' k : ℕ, μ {N + k} := by
  have hset : Ici N = ⋃ k : ℕ, ({N + k} : Set ℕ) := by
    ext n
    simp only [mem_Ici, mem_iUnion, mem_singleton_iff]
    constructor
    · intro hn
      exact ⟨n - N, (Nat.add_sub_of_le hn).symm⟩
    · rintro ⟨k, rfl⟩
      exact Nat.le_add_right N k
  have hdisjoint : Pairwise (fun i j : ℕ => Disjoint ({N + i} : Set ℕ) {N + j}) := by
    intro i j hij
    apply disjoint_singleton.mpr
    intro h
    exact hij (Nat.add_left_cancel h)
  rw [hset]
  exact measure_iUnion hdisjoint (fun k => measurableSet_singleton (N + k))

/-- The real masses satisfy a shifted coefficient comparison. -/
theorem mass_add_le (r : ℝ≥0) (N k : ℕ) :
    Real.exp (-(r : ℝ)) * (r : ℝ) ^ (N + k) / ((N + k).factorial : ℝ) ≤
      ((r : ℝ) ^ N / (N.factorial : ℝ)) *
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)) := by
  have hfacNat : N.factorial * k.factorial ≤ (N + k).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos (N + k))
      (Nat.factorial_mul_factorial_dvd_factorial_add N k)
  have hfac : (N.factorial : ℝ) * (k.factorial : ℝ) ≤ ((N + k).factorial : ℝ) := by
    exact_mod_cast hfacNat
  have hden : 0 < (N.factorial : ℝ) * (k.factorial : ℝ) :=
    mul_pos (by exact_mod_cast Nat.factorial_pos N) (by exact_mod_cast Nat.factorial_pos k)
  calc
    Real.exp (-(r : ℝ)) * (r : ℝ) ^ (N + k) / ((N + k).factorial : ℝ) ≤
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ (N + k) /
          ((N.factorial : ℝ) * (k.factorial : ℝ)) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg r.coe_nonneg _)) hden hfac
    _ = ((r : ℝ) ^ N / (N.factorial : ℝ)) *
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ)) := by
      rw [pow_add, div_mul_div_comm]
      congr 1
      ring

/-- The same shifted bound for genuine extended singleton probabilities. -/
theorem singleton_add_le (r : ℝ≥0) (N k : ℕ) :
    poissonMeasure r {N + k} ≤
      ENNReal.ofReal ((r : ℝ) ^ N / (N.factorial : ℝ)) * poissonMeasure r {k} := by
  have hC : 0 ≤ (r : ℝ) ^ N / (N.factorial : ℝ) :=
    div_nonneg (pow_nonneg r.coe_nonneg N) (Nat.cast_nonneg _)
  rw [poissonMeasure_singleton, poissonMeasure_singleton, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (mass_add_le r N k)

/-- Singleton masses exhaust the whole Poisson probability measure. -/
theorem tsum_singletons (r : ℝ≥0) : (∑' k : ℕ, poissonMeasure r {k}) = 1 := by
  have hzero : Ici (0 : ℕ) = univ := by ext n; simp
  have h := measure_tail_eq_tsum (poissonMeasure r) 0
  rw [hzero, measure_univ] at h
  simpa only [zero_add] using h.symm

/-- Unconditional factorial Poisson tail bound, including rate zero and cutoff zero. -/
theorem poisson_tail_le (r : ℝ≥0) (N : ℕ) :
    poissonMeasure r (Ici N) ≤ ENNReal.ofReal ((r : ℝ) ^ N / (N.factorial : ℝ)) := by
  rw [measure_tail_eq_tsum]
  calc
    (∑' k : ℕ, poissonMeasure r {N + k}) ≤
        ∑' k : ℕ, ENNReal.ofReal ((r : ℝ) ^ N / (N.factorial : ℝ)) *
          poissonMeasure r {k} := ENNReal.tsum_le_tsum (singleton_add_le r N)
    _ = ENNReal.ofReal ((r : ℝ) ^ N / (N.factorial : ℝ)) *
        ∑' k : ℕ, poissonMeasure r {k} := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((r : ℝ) ^ N / (N.factorial : ℝ)) := by
      rw [tsum_singletons, mul_one]

/-- The real-valued probability form of the same factorial bound. -/
theorem poisson_tail_real_le (r : ℝ≥0) (N : ℕ) :
    (poissonMeasure r).real (Ici N) ≤ (r : ℝ) ^ N / (N.factorial : ℝ) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (poisson_tail_le r N)
  have hC : 0 ≤ (r : ℝ) ^ N / (N.factorial : ℝ) :=
    div_nonneg (pow_nonneg r.coe_nonneg N) (Nat.cast_nonneg _)
  change (poissonMeasure r (Ici N)).toReal ≤ _
  simpa only [ENNReal.toReal_ofReal hC] using h

/-- A single exponential-series term gives the source's convenient coefficient. -/
theorem inverse_factorial_le_paper_constant {N : ℕ} (hN : 0 < N) :
    (1 : ℝ) / (N.factorial : ℝ) ≤ (Real.exp 1 / (N : ℝ)) ^ N := by
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have he : Real.exp (N : ℝ) = Real.exp 1 ^ N := by
    simpa only [mul_one, one_mul] using Real.exp_nat_mul (1 : ℝ) N
  rw [he] at h
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos (show (0 : ℝ) < N by exact_mod_cast hN) N)).2
  simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one, one_mul] using h

/-- The paper's stated count coefficient is valid for every rate, not just rates below `N`. -/
theorem poisson_tail_real_le_paper_constant (r : ℝ≥0) {N : ℕ} (hN : 0 < N) :
    (poissonMeasure r).real (Ici N) ≤
      (Real.exp 1 / (N : ℝ)) ^ N * (r : ℝ) ^ N := by
  have h := mul_le_mul_of_nonneg_right (inverse_factorial_le_paper_constant hN)
    (pow_nonneg r.coe_nonneg N)
  calc
    (poissonMeasure r).real (Ici N) ≤ (r : ℝ) ^ N / (N.factorial : ℝ) :=
      poisson_tail_real_le r N
    _ = ((1 : ℝ) / (N.factorial : ℝ)) * (r : ℝ) ^ N := by
      rw [one_div, div_eq_mul_inv, mul_comm]
    _ ≤ (Real.exp 1 / (N : ℝ)) ^ N * (r : ℝ) ^ N := h

end LevyMaps.PoissonTail
