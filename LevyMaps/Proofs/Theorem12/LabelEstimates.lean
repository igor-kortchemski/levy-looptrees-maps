module

public import LevyMaps.Proofs.Theorem12.GridPath
public import LevyMaps.Proofs.Theorem12.LabelModulus
public import LevyMaps.Proofs.Theorem12.WordCharFun
public import LevyMaps.Proofs.Theorem12.WordCodesLimit
public import LevyMaps.Statements.LabelledLooptree
public import LevyMaps.Proofs.Labels.Covariance
public import LevyMaps.Proofs.Levy.RandomTimes
public import LevyMaps.Proofs.Levy.JointCodeConvergence
public import LevyMaps.Proofs.Levy.CutoffConvergence
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Exponential

/-!
# Estimates for the joint convergence of the path and of the labels of a random word
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval

variable {N : ℕ → ℕ} {r : ℕ → ℝ} {ν : ∀ j, Measure (Fin (N j) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)]

instance instIsProbabilityMeasureLabelledWordLaw {n : ℕ} (ν : Measure (Fin n → ℕ)) [IsProbabilityMeasure ν]
    (m : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) : IsProbabilityMeasure (labelledWordLaw ν m) := by
  unfold labelledWordLaw; infer_instance


section LabelLimitHelpers

open scoped BGW.RandomMaps.LabelBridge BoundedContinuousFunction

private lemma gridPath_zero (n : ℕ) (x : ℕ → ℝ) : gridPath n x (0 : I) = x 0 := by
  change ∑ i ∈ Finset.range (n + 1), gridWeight n i (0 : I) * x i = x 0
  rw [Finset.sum_eq_single 0]
  · simp [gridWeight]
  · intro i hi h0
    have hi' : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr h0
    have hle : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi'
    have habs : |(n : ℝ) * ((0 : I) : ℝ) - (i : ℝ)| = (i : ℝ) := by simp
    have hzero : gridWeight n i (0 : I) = 0 := by
      simp only [gridWeight]
      rw [habs, max_eq_left (by linarith)]
    rw [hzero, zero_mul]
  · intro h
    simp at h

private lemma floor_mul_min {n : ℕ} {s t : I} :
    ⌊(n : ℝ) * (min s t : I)⌋₊ = min ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ := by
  apply le_antisymm
  · exact le_min
      (Nat.floor_mono (mul_le_mul_of_nonneg_left (show (min s t : I) ≤ s from min_le_left _ _) (Nat.cast_nonneg n)))
      (Nat.floor_mono (mul_le_mul_of_nonneg_left (show (min s t : I) ≤ t from min_le_right _ _) (Nat.cast_nonneg n)))
  · apply Nat.le_floor
    have h1 : (min ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℕ) ≤
        (⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
    have h2 : (min ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℕ) ≤
        (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
    have hs : (⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) * (s : ℝ) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) s.2.1)
    have ht : (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t.2.1)
    have hle : (min ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℕ) ≤
        (n : ℝ) * (min s t : I) := by
      have hmin_eq : (n : ℝ) * (min s t : I) = min ((n : ℝ) * (s : ℝ)) ((n : ℝ) * (t : ℝ)) := by
        rw [show ((min s t : I) : ℝ) = min (s : ℝ) (t : ℝ) from rfl]
        exact mul_min_of_nonneg (s : ℝ) (t : ℝ) (Nat.cast_nonneg n)
      rw [hmin_eq]
      exact le_min (h1.trans hs) (h2.trans ht)
    exact hle

private lemma floor_mul_max {n : ℕ} {s t : I} :
    ⌊(n : ℝ) * (max s t : I)⌋₊ = max ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ := by
  apply le_antisymm
  · rcases le_total s t with hst | hts
    · rw [max_eq_right hst, max_eq_right (Nat.floor_mono (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ (t : ℝ) from hst) (Nat.cast_nonneg n)))]
    · rw [max_eq_left hts, max_eq_left (Nat.floor_mono (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ (s : ℝ) from hts) (Nat.cast_nonneg n)))]
  · exact max_le
      (Nat.floor_mono (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ (max s t : I) from le_max_left _ _) (Nat.cast_nonneg n)))
      (Nat.floor_mono (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ (max s t : I) from le_max_right _ _) (Nat.cast_nonneg n)))

private lemma abs_gridPath_sub_gridValue_le {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) (t : I) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ i < n, |x (i + 1) - x i| ≤ ε) :
    |gridPath n x t - x ⌊(n : ℝ) * (t : ℝ)⌋₊| ≤ ε := by
  set i0 := ⌊(n : ℝ) * (t : ℝ)⌋₊ with hi0
  refine abs_gridPath_sub_le hn x t (x i0) ?_
  intro i hi hclose
  by_cases hii : i = i0
  · subst i
    simpa using hε
  · by_cases hsucc : i = i0 + 1
    · subst i
      have hi0lt : i0 < n := by
        by_contra hnot
        have hge : n ≤ i0 := le_of_not_gt hnot
        have hle : i0 + 1 ≤ n := by simpa using hi
        omega
      have := h i0 hi0lt
      simpa [abs_sub_comm] using this
    · exfalso
      have hn0 : (0 : ℝ) ≤ (n : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg n) t.2.1
      have hle_floor : (i0 : ℝ) ≤ (n : ℝ) * (t : ℝ) := Nat.floor_le hn0
      have hlt_floor : (n : ℝ) * (t : ℝ) < (i0 : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlt : |(n : ℝ) * (t : ℝ) - (i : ℝ)| < 1 := hclose
      rw [abs_lt] at hlt
      have hi_lt_or : i < i0 ∨ i0 < i := lt_or_gt_of_ne hii
      rcases hi_lt_or with hlt_i | hgt_i
      · have hi_le : (i : ℝ) + 1 ≤ (i0 : ℝ) := by
          have : i + 1 ≤ i0 := Nat.succ_le_of_lt hlt_i
          exact_mod_cast this
        linarith [hlt.2]
      · have hsucc_le : i0 + 1 ≤ i := Nat.succ_le_of_lt hgt_i
        have hne : i0 + 1 ≠ i := Ne.symm hsucc
        have hgt_nat : i0 + 2 ≤ i := by omega
        have hgt_real : (i0 : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast hgt_nat
        linarith [hlt.1]

private lemma abs_gridPath_sub_le_of_grid_modulus {n : ℕ} (hn : 0 < n) {δ ε : ℝ}
    (hδn : 4 ≤ δ * (n : ℝ)) (x : ℕ → ℝ)
    (hmod : ∀ s t, s ≤ t → t ≤ n → (t : ℝ) - s ≤ δ * (n : ℝ) → |x t - x s| ≤ ε)
    {s t : I} (hst : dist s t ≤ δ / 4) :
    |gridPath n x s - gridPath n x t| ≤ 3 * ε := by
  have hε : 0 ≤ ε := by
    have h1 : 1 ≤ δ * (n : ℝ) := by linarith
    have hmod01 := hmod 0 1 (by omega) (by omega) (by push_cast; linarith)
    exact le_trans (abs_nonneg _) hmod01
  have hstep : ∀ i < n, |x (i + 1) - x i| ≤ ε := by
    intro i hi
    have hi1 : i + 1 ≤ n := Nat.succ_le_of_lt hi
    have hdist : ((i + 1 : ℕ) : ℝ) - (i : ℝ) ≤ δ * (n : ℝ) := by
      push_cast
      nlinarith
    have := hmod i (i + 1) (Nat.le_succ i) hi1 hdist
    simpa [abs_sub_comm] using this
  set i := ⌊(n : ℝ) * (s : ℝ)⌋₊ with hi
  set j := ⌊(n : ℝ) * (t : ℝ)⌋₊ with hj
  have hgrid_s : |gridPath n x s - x i| ≤ ε := abs_gridPath_sub_gridValue_le hn x s hε hstep
  have hgrid_t : |gridPath n x t - x j| ≤ ε := abs_gridPath_sub_gridValue_le hn x t hε hstep
  have hst' : |(s : ℝ) - (t : ℝ)| ≤ δ / 4 := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hst
  have hclose_floor : |(i : ℝ) - (j : ℝ)| ≤ δ * (n : ℝ) := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hs0 : (0 : ℝ) ≤ (n : ℝ) * (s : ℝ) := mul_nonneg (Nat.cast_nonneg n) s.2.1
    have ht0 : (0 : ℝ) ≤ (n : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg n) t.2.1
    have hsi : (i : ℝ) ≤ (n : ℝ) * (s : ℝ) := Nat.floor_le hs0
    have hti : (j : ℝ) ≤ (n : ℝ) * (t : ℝ) := Nat.floor_le ht0
    have hsj : (n : ℝ) * (s : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have htj : (n : ℝ) * (t : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hns : |(n : ℝ) * (s : ℝ) - (n : ℝ) * (t : ℝ)| ≤ (δ * (n : ℝ)) / 4 := by
      have hfac : (n : ℝ) * (s : ℝ) - (n : ℝ) * (t : ℝ) = (n : ℝ) * ((s : ℝ) - (t : ℝ)) := by ring
      rw [hfac, abs_mul, abs_of_nonneg hnpos.le]
      have := mul_le_mul_of_nonneg_left hst' hnpos.le
      nlinarith
    have hns' : -((δ * (n : ℝ)) / 4) ≤ (n : ℝ) * (s : ℝ) - (n : ℝ) * (t : ℝ) := (abs_le.mp hns).1
    have hns'' : (n : ℝ) * (s : ℝ) - (n : ℝ) * (t : ℝ) ≤ (δ * (n : ℝ)) / 4 := (abs_le.mp hns).2
    have h1 : (i : ℝ) - (j : ℝ) < δ * (n : ℝ) := by
      have hquarter : (δ * (n : ℝ)) / 4 + 1 ≤ δ * (n : ℝ) := by
        have : 0 ≤ δ * (n : ℝ) := by linarith
        linarith
      linarith
    have h2 : (j : ℝ) - (i : ℝ) < δ * (n : ℝ) := by
      have hquarter : (δ * (n : ℝ)) / 4 + 1 ≤ δ * (n : ℝ) := by
        have : 0 ≤ δ * (n : ℝ) := by linarith
        linarith
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hx_ij : |x j - x i| ≤ ε := by
    have hdi : i ≤ n := by
      have hs1 : (n : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left (s : I).2.2 (Nat.cast_nonneg n)
        simpa using this
      exact le_trans (Nat.floor_mono hs1) (by simp)
    have hdj : j ≤ n := by
      have ht1 : (n : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left (t : I).2.2 (Nat.cast_nonneg n)
        simpa using this
      exact le_trans (Nat.floor_mono ht1) (by simp)
    rcases le_total i j with hij | hji
    · have hdiff : (j : ℝ) - (i : ℝ) ≤ δ * (n : ℝ) := by
        have h := (abs_le.mp hclose_floor).1
        linarith
      exact hmod i j hij hdj hdiff
    · have hdiff : (i : ℝ) - (j : ℝ) ≤ δ * (n : ℝ) := by
        have h := (abs_le.mp hclose_floor).2
        linarith
      have := hmod j i hji hdi hdiff
      simpa [abs_sub_comm] using this
  calc
    |gridPath n x s - gridPath n x t|
        = |(gridPath n x s - x i) + (x i - x j) + (x j - gridPath n x t)| := by ring_nf
    _ ≤ |gridPath n x s - x i| + |x i - x j| + |x j - gridPath n x t| := by
        calc
          |(gridPath n x s - x i) + (x i - x j) + (x j - gridPath n x t)|
              ≤ |(gridPath n x s - x i) + (x i - x j)| + |x j - gridPath n x t| := abs_add_le _ _
          _ ≤ |gridPath n x s - x i| + |x i - x j| + |x j - gridPath n x t| := by
              linarith [abs_add_le (gridPath n x s - x i) (x i - x j)]
    _ ≤ ε + ε + ε := by
        have hx' : |x i - x j| ≤ ε := by simpa [abs_sub_comm] using hx_ij
        have hgt : |x j - gridPath n x t| ≤ ε := by simpa [abs_sub_comm] using hgrid_t
        linarith
    _ = 3 * ε := by ring

private lemma abs_sub_le_of_chain {x : ℕ → ℝ} {C : ℝ} {M : ℕ} {a : ℕ → ℕ} {T : ℕ}
    (ha0 : a 0 = 0) (haM : a M = T) (hstep : ∀ r < M, |x (a (r + 1)) - x (a r)| ≤ C) :
    |x T - x 0| ≤ (M : ℝ) * C := by
  have hchain : ∀ m ≤ M, |x (a m) - x (a 0)| ≤ (m : ℝ) * C := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        have hm' : m ≤ M := Nat.le_of_succ_le hm
        have hmM : m < M := Nat.lt_of_succ_le hm
        have ih' := ih hm'
        calc
          |x (a (m + 1)) - x (a 0)|
              = |(x (a (m + 1)) - x (a m)) + (x (a m) - x (a 0))| := by ring_nf
          _ ≤ |x (a (m + 1)) - x (a m)| + |x (a m) - x (a 0)| := abs_add_le _ _
          _ ≤ C + (m : ℝ) * C := add_le_add (hstep m hmM) ih'
          _ = ((m + 1 : ℕ) : ℝ) * C := by push_cast; ring
  have h := hchain M le_rfl
  rwa [ha0, haM] at h

private lemma abs_gridPath_le_of_grid_modulus {n : ℕ} (hn : 0 < n) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 ≤ ε) (hδn : 4 ≤ δ * (n : ℝ)) (x : ℕ → ℝ) (h0 : x 0 = 0)
    (hmod : ∀ s t, s ≤ t → t ≤ n → (t : ℝ) - s ≤ δ * (n : ℝ) → |x t - x s| ≤ ε)
    (t : I) : |gridPath n x t| ≤ (2 / δ + 4) * ε := by
  classical
  have hstep : ∀ i < n, |x (i + 1) - x i| ≤ ε := by
    intro i hi
    have hi1 : i + 1 ≤ n := Nat.succ_le_of_lt hi
    have hdist : ((i + 1 : ℕ) : ℝ) - (i : ℝ) ≤ δ * (n : ℝ) := by
      push_cast
      nlinarith
    have := hmod i (i + 1) (Nat.le_succ i) hi1 hdist
    simpa [abs_sub_comm] using this
  set i := ⌊(n : ℝ) * (t : ℝ)⌋₊ with hi
  have hi_le : i ≤ n := by
    have ht1 : (n : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left (t : I).2.2 (Nat.cast_nonneg n)
      simpa using this
    exact le_trans (Nat.floor_mono ht1) (by simp)
  have hgrid_t : |gridPath n x t - x i| ≤ ε := abs_gridPath_sub_gridValue_le hn x t hε hstep
  let L : ℕ := ⌊δ * (n : ℝ)⌋₊
  have hLpos : 0 < L := by
    have : (1 : ℝ) ≤ δ * (n : ℝ) := by linarith
    exact Nat.floor_pos.mpr this
  have hLge : δ * (n : ℝ) / 2 ≤ (L : ℝ) := by
    have hlt : δ * (n : ℝ) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  let M : ℕ := Nat.ceil (2 / δ) + 2
  have hML : n ≤ M * L := by
    have hceil : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
    have hMge : 2 / δ + 2 ≤ (M : ℝ) := by
      dsimp [M]
      push_cast
      linarith
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hprod : (n : ℝ) ≤ (M : ℝ) * (L : ℝ) := by
      have h1 : (2 / δ) * (L : ℝ) ≥ (n : ℝ) := by
        calc
          (2 / δ) * (L : ℝ) ≥ (2 / δ) * (δ * (n : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hLge (by positivity)
          _ = (n : ℝ) := by field_simp [hδ.ne']
      have h2 : (2 / δ) * (L : ℝ) ≤ (M : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg L)
      linarith
    have hprod' : (n : ℝ) ≤ ((M * L : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact hprod
    exact Nat.cast_le.mp hprod' 
  let a : ℕ → ℕ := fun r => min i (r * L)
  have ha0 : a 0 = 0 := by simp [a]
  have haM : a M = i := by
    have : i ≤ M * L := le_trans hi_le hML
    simp [a, this]
  have hgap : ∀ r < M, |x (a (r + 1)) - x (a r)| ≤ ε := by
    intro r _
    have hle_a : a r ≤ a (r + 1) := by
      simp only [a]
      exact min_le_min le_rfl (Nat.mul_le_mul_right L (Nat.le_succ r))
    have hdiff_nat : a (r + 1) - a r ≤ L := by
      simp only [a]
      by_cases hile : i ≤ r * L
      · have h1 : min i (r * L) = i := min_eq_left hile
        have h2 : min i ((r + 1) * L) = i := by
          rw [min_eq_left]
          rw [show (r + 1) * L = r * L + L by ring]
          exact le_trans hile (Nat.le_add_right _ _)
        omega
      · have h1 : min i (r * L) = r * L := min_eq_right (le_of_not_ge hile)
        have h2 : min i ((r + 1) * L) ≤ (r + 1) * L := min_le_right _ _
        have heq : (r + 1) * L = r * L + L := by ring
        omega
    have hdiff_real : ((a (r + 1) : ℕ) : ℝ) - (a r : ℝ) ≤ δ * (n : ℝ) := by
      have hcast : ((a (r + 1) : ℕ) : ℝ) - (a r : ℝ) = ((a (r + 1) - a r : ℕ) : ℝ) :=
        (Nat.cast_sub hle_a).symm
      rw [hcast]
      have : ((a (r + 1) - a r : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdiff_nat
      have hLle : (L : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by linarith)
      linarith
    have hta : a (r + 1) ≤ n := le_trans (min_le_left _ _) hi_le
    have hxa := hmod (a r) (a (r + 1)) hle_a hta hdiff_real
    simpa [abs_sub_comm] using hxa
  have hchain := abs_sub_le_of_chain (x := x) (C := ε) (M := M) (a := a) (T := i) ha0 haM hgap
  rw [h0, sub_zero] at hchain
  have hMbound : (M : ℝ) ≤ 2 / δ + 3 := by
    dsimp [M]
    have hceil_lt : (Nat.ceil (2 / δ) : ℝ) < 2 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    linarith
  have hx_bound : |x i| ≤ (2 / δ + 3) * ε :=
    hchain.trans (mul_le_mul_of_nonneg_right hMbound hε)
  calc
    |gridPath n x t| = |(gridPath n x t - x i) + x i| := by ring_nf
    _ ≤ |gridPath n x t - x i| + |x i| := abs_add_le _ _
    _ ≤ ε + (2 / δ + 3) * ε := add_le_add hgrid_t hx_bound
    _ = (2 / δ + 4) * ε := by ring


private lemma wordLabel_zero (k : ℕ → ℕ) (β : ∀ i, BGW.RandomMaps.LabelBridge (k i)) :
    wordLabel k β 0 = 0 := by
  simp [wordLabel]

private lemma labelLaw_zero (k : ℕ → ℕ) : labelLaw k {z : ℕ → ℤ | z 0 = 0} = 1 := by
  have hmeas : MeasurableSet {z : ℕ → ℤ | z 0 = 0} :=
    (measurableSet_singleton (0 : ℤ)).preimage (measurable_pi_apply 0)
  rw [labelLaw, Measure.map_apply (measurable_wordLabel k) hmeas]
  have hpre : (fun (β : ∀ i, BGW.RandomMaps.LabelBridge (k i)) (b : ℕ) => wordLabel k β b) ⁻¹'
      {z : ℕ → ℤ | z 0 = 0} = Set.univ := by
    ext β
    simp [wordLabel_zero]
  rw [hpre, measure_univ]

private lemma labelledWordLaw_zero {n : ℕ} (ν : Measure (Fin n → ℕ)) [IsProbabilityMeasure ν]
    (m : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) :
    labelledWordLaw ν m {w | w.2 0 = 0} = 1 := by
  have hmeas : MeasurableSet {z : ℕ → ℤ | z 0 = 0} :=
    (measurableSet_singleton (0 : ℤ)).preimage (measurable_pi_apply 0)
  have hset : {w : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (ℕ → ℤ) | w.2 0 = 0} =
      Set.univ ×ˢ {z : ℕ → ℤ | z 0 = 0} := by
    ext w
    simp
  rw [labelledWordLaw, hset, Measure.compProd_apply_prod MeasurableSet.univ hmeas]
  have hkernel : ∀ a : (Fin n → ℕ) × Equiv.Perm (Fin n),
      labelKernel m a {z : ℕ → ℤ | z 0 = 0} = 1 := by
    intro a
    change labelLaw (rotatedWord m a) {z : ℕ → ℤ | z 0 = 0} = 1
    exact labelLaw_zero _
  simp [hkernel]

private lemma isOpenPosMeasure_volume_I : Measure.IsOpenPosMeasure (volume : Measure I) := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨x, hxU⟩ := hne
  rw [Metric.isOpen_iff] at hU
  obtain ⟨r, hr, hball⟩ := hU x hxU
  let a : I := ⟨max 0 ((x : ℝ) - r / 2),
    le_max_left _ _,
    max_le (by norm_num) (by linarith [(x : I).2.2, hr])⟩
  let b : I := ⟨min 1 ((x : ℝ) + r / 2),
    by
      rw [min_def]
      split_ifs with h
      · norm_num
      · linarith [(x : I).2.1, hr],
    min_le_left _ _⟩
  have hab : a < b := by
    change max 0 ((x : ℝ) - r / 2) < min 1 ((x : ℝ) + r / 2)
    apply lt_min
    · apply max_lt
      · norm_num
      · linarith [(x : I).2.2, hr]
    · apply max_lt
      · linarith [(x : I).2.1, hr]
      · linarith
  have hsub : Set.Ico a b ⊆ U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor
    · have hy1 : (a : ℝ) ≤ (y : ℝ) := hy.1
      have ha1 : (x : ℝ) - r / 2 ≤ (a : ℝ) := le_max_right _ _
      linarith
    · have hy2 : (y : ℝ) < (b : ℝ) := hy.2
      have hb2 : (b : ℝ) ≤ (x : ℝ) + r / 2 := min_le_right _ _
      linarith
  have hpos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (by exact_mod_cast hab)
  have hvol : volume (Set.Ico a b) = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) :=
    unitInterval.volume_Ico a b
  have hle : volume (Set.Ico a b) ≤ volume U := measure_mono hsub
  rw [hvol] at hle
  exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos) hle)

private lemma isTightMeasureSet_range_of_eventually
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure E} [∀ n, IsFiniteMeasure (μ n)]
    (h : ∀ ε > 0, ∃ K : Set E, IsCompact K ∧ ∀ᶠ n in atTop, μ n Kᶜ ≤ ε) :
    IsTightMeasureSet (Set.range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, hEv⟩ := h ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
  have hsingle : ∀ n : Fin N, ∃ K : Set E, IsCompact K ∧ μ n Kᶜ ≤ ε := by
    intro n
    have htight : IsTightMeasureSet {μ n} := isTightMeasureSet_singleton
    obtain ⟨Kn, hKn, hKnle⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight) ε hε
    exact ⟨Kn, hKn, by simpa using hKnle (μ n) (Set.mem_singleton _)⟩
  choose Kn hKn using hsingle
  let Ktot : Set E := K ∪ ⋃ n : Fin N, Kn n
  have hKtot : IsCompact Ktot := hK.union (isCompact_iUnion fun n => (hKn n).1)
  refine ⟨Ktot, hKtot, fun m hm => ?_⟩
  rcases hm with ⟨n, rfl⟩
  by_cases hn : n < N
  · have hKn_sub : Kn ⟨n, hn⟩ ⊆ Ktot := by
      intro x hx
      exact Set.mem_union_right K (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hx⟩)
    have hsub : Ktotᶜ ⊆ (Kn ⟨n, hn⟩)ᶜ := Set.compl_subset_compl.mpr hKn_sub
    refine (measure_mono hsub).trans ?_
    exact (hKn ⟨n, hn⟩).2
  · have hK_sub : K ⊆ Ktot := Set.subset_union_left
    have hsub : Ktotᶜ ⊆ Kᶜ := Set.compl_subset_compl.mpr hK_sub
    refine (measure_mono hsub).trans ?_
    exact hN n (le_of_not_gt hn)

private lemma isCompact_grid_moduli (B : ℝ) (δ ε : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k) (_hε : ∀ k, 0 < ε k) (hε_tendsto : Tendsto ε atTop (𝓝 0)) :
    IsCompact {f : C(I, ℝ) |
      (∀ x, |f x| ≤ B) ∧ ∀ k x y, dist x y ≤ δ k → |f x - f y| ≤ ε k} := by
  classical
  let S : Set C(I, ℝ) := {f : C(I, ℝ) |
      (∀ x, |f x| ≤ B) ∧ ∀ k x y, dist x y ≤ δ k → |f x - f y| ≤ ε k}
  let Sfun : Set (I → ℝ) := ContinuousMap.toFun '' S
  have hEq_fun : Sfun.Equicontinuous := by
    have hUnif : UniformEquicontinuous ((↑) : Sfun → I → ℝ) := by
      rw [Metric.uniformEquicontinuous_iff]
      intro ε' hε'
      obtain ⟨k, hk⟩ := (hε_tendsto.eventually (Iio_mem_nhds hε')).exists
      refine ⟨δ k, hδ k, fun x y hxy f => ?_⟩
      rcases f.2 with ⟨g, hgS, hgf⟩
      have hdist : dist x y ≤ δ k := le_of_lt hxy
      have h := hgS.2 k x y hdist
      rw [← hgf, Real.dist_eq]
      exact lt_of_le_of_lt h hk
    exact hUnif.equicontinuous
  have hEq_cl : (closure Sfun).Equicontinuous := Set.Equicontinuous.closure hEq_fun
  have hSfun_subset : Sfun ⊆ Set.univ.pi (fun _ : I => Set.Icc (-B) B) := by
    rintro _ ⟨g, hg, rfl⟩ x _
    exact abs_le.mp (hg.1 x)
  have hP_compact : IsCompact (Set.univ.pi (fun _ : I => Set.Icc (-B) B)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hSfun_closed : IsClosed Sfun := by
    rw [← closure_subset_iff_isClosed]
    intro g hg
    have hg_cont : Continuous g := hEq_cl.continuous_of_mem hg
    have hg_bound : ∀ x, |g x| ≤ B := by
      have hmem : g ∈ Set.univ.pi (fun _ : I => Set.Icc (-B) B) :=
        closure_minimal hSfun_subset hP_compact.isClosed hg
      intro x
      simpa [abs_le] using hmem x (Set.mem_univ x)
    have hg_mod : ∀ k x y, dist x y ≤ δ k → |g x - g y| ≤ ε k := by
      intro k x y hxy
      let Cset : Set (I → ℝ) := {h | |h x - h y| ≤ ε k}
      have hC_closed : IsClosed Cset := by
        have hcont : Continuous (fun h : I → ℝ => |h x - h y|) := by
          exact continuous_abs.comp ((continuous_apply x).sub (continuous_apply y))
        exact isClosed_le hcont continuous_const
      have hsub : Sfun ⊆ Cset := by
        rintro _ ⟨h, hh, rfl⟩
        exact hh.2 k x y hxy
      exact closure_minimal hsub hC_closed hg
    exact ⟨⟨g, hg_cont⟩, ⟨hg_bound, hg_mod⟩, rfl⟩
  have hS1 : IsCompact Sfun :=
    hP_compact.of_isClosed_subset hSfun_closed hSfun_subset
  have hS_unif : UniformEquicontinuous ((↑) : S → I → ℝ) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε' hε'
    obtain ⟨k, hk⟩ := (hε_tendsto.eventually (Iio_mem_nhds hε')).exists
    refine ⟨δ k, hδ k, fun x y hxy f => ?_⟩
    have h := f.2.2 k x y (le_of_lt hxy)
    rw [Real.dist_eq]
    exact lt_of_le_of_lt h hk
  exact ArzelaAscoli.isCompact_of_equicontinuous S hS1 hS_unif.equicontinuous

private lemma wordPath_eq_of_mul_eq {n : ℕ} (r : ℝ) (k : ℕ → ℕ) {t : I} {i : ℕ}
    (ht : (n : ℝ) * (t : ℝ) = (i : ℝ)) :
    wordPath n r k t = (wordWalk k i : ℝ) / r := by
  change (wordWalk k ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r = _
  rw [ht]
  simp

private lemma wordPath_div_nat {n : ℕ} (hn : 0 < n) (r : ℝ) (k : ℕ → ℕ) {i : ℕ} (hi : i ≤ n) :
    wordPath n r k ⟨(i : ℝ) / n,
      div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg n),
      (div_le_one (Nat.cast_pos.mpr hn)).2 (by exact_mod_cast hi)⟩ =
      (wordWalk k i : ℝ) / r := by
  apply wordPath_eq_of_mul_eq
  field_simp [(Nat.cast_pos.mpr hn).ne']

omit [∀ j, IsProbabilityMeasure (ν j)] in
private lemma exists_eventually_measure_degree_bound
    (hr : Tendsto r atTop atTop)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ i : ℕ, A * r j < (rotatedWord (m j) ω i : ℝ)} ≤ ENNReal.ofReal η := by
  obtain ⟨A0, hA0⟩ := hbdd η hη
  refine ⟨2 * max A0 0 + 2, by positivity, ?_⟩
  filter_upwards [hA0, hr.eventually (eventually_ge_atTop (1 : ℝ))] with j hjA0 hrj
  have hrpos : 0 < r j := by linarith
  have hsub : {ω : (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j)) |
      ∃ i : ℕ, (2 * max A0 0 + 2) * r j < (rotatedWord (m j) ω i : ℝ)} ⊆
      {ω | ∃ u : I, A0 < |arrangedPath (r j) ω u|} := by
    intro ω hω
    obtain ⟨i, hi⟩ := hω
    by_contra hnot
    have hbound_all : ∀ u : I, |arrangedPath (r j) ω u| ≤ A0 := by
      intro u
      by_contra hle
      have hgt : A0 < |arrangedPath (r j) ω u| := lt_of_not_ge hle
      exact hnot (by simp only [Set.mem_ofPred_eq]; exact ⟨u, hgt⟩)
    by_cases hiN : i < N j
    · have hNjpos : 0 < N j := Nat.pos_of_ne_zero (by omega)
      let q : Equiv.Perm (Fin (N j)) := rotatePerm ω.2 (m j ω.1 ω.2)
      obtain ⟨j', hj'⟩ := ω.2.surjective (q ⟨i, hiN⟩)
      have hrot : rotatedWord (m j) ω i = ω.1 (q ⟨i, hiN⟩) := by
        simp [rotatedWord, arrangedWord, hiN, q]
      have happ : arrangedWord ω.1 ω.2 j' = ω.1 (q ⟨i, hiN⟩) := by
        simp [arrangedWord, j'.isLt, hj']
      let jn : ℕ := j'.val
      have hjn_lt : jn < N j := j'.isLt
      have hjn_le : jn + 1 ≤ N j := Nat.succ_le_of_lt hjn_lt
      let t0 : I := ⟨(jn : ℝ) / (N j : ℝ), by positivity,
        (div_le_one (Nat.cast_pos.mpr hNjpos)).2 (by exact_mod_cast hjn_lt.le)⟩
      let t1 : I := ⟨((jn + 1 : ℕ) : ℝ) / (N j : ℝ), by positivity,
        (div_le_one (Nat.cast_pos.mpr hNjpos)).2 (by exact_mod_cast hjn_le)⟩
      have hvp0 : arrangedPath (r j) ω t0 = (wordWalk (arrangedWord ω.1 ω.2) jn : ℝ) / r j := by
        unfold arrangedPath
        exact wordPath_div_nat hNjpos (r j) (arrangedWord ω.1 ω.2) (le_of_lt hjn_lt)
      have hvp1 : arrangedPath (r j) ω t1 = (wordWalk (arrangedWord ω.1 ω.2) (jn + 1) : ℝ) / r j := by
        unfold arrangedPath
        exact wordPath_div_nat hNjpos (r j) (arrangedWord ω.1 ω.2) hjn_le
      have hstep : wordWalk (arrangedWord ω.1 ω.2) (jn + 1) =
          wordWalk (arrangedWord ω.1 ω.2) jn + ((arrangedWord ω.1 ω.2 jn : ℤ) - 1) := by
        rw [wordWalk, wordWalk, Finset.sum_range_succ]
      have hdiff : arrangedPath (r j) ω t1 - arrangedPath (r j) ω t0 =
          ((arrangedWord ω.1 ω.2 jn : ℝ) - 1) / r j := by
        rw [hvp1, hvp0, hstep]
        push_cast
        field_simp [hrpos.ne']
        ring
      have hb0 : |arrangedPath (r j) ω t0| ≤ A0 := hbound_all t0
      have hb1 : |arrangedPath (r j) ω t1| ≤ A0 := hbound_all t1
      have hdiff_le : |((arrangedWord ω.1 ω.2 jn : ℝ) - 1) / r j| ≤ 2 * max A0 0 := by
        rw [← hdiff]
        calc
          |arrangedPath (r j) ω t1 - arrangedPath (r j) ω t0|
              ≤ |arrangedPath (r j) ω t1| + |arrangedPath (r j) ω t0| := abs_sub _ _
          _ ≤ A0 + A0 := add_le_add hb1 hb0
          _ ≤ 2 * max A0 0 := by
              have hA := le_max_left A0 0
              linarith
      have hrot_val : rotatedWord (m j) ω i = arrangedWord ω.1 ω.2 jn := by
        rw [hrot, ← happ]
      have hi' : (2 * max A0 0 + 2) * r j < (arrangedWord ω.1 ω.2 jn : ℝ) := by
        rwa [hrot_val] at hi
      have hjump_gt : 2 * max A0 0 + 1 < ((arrangedWord ω.1 ω.2 jn : ℝ) - 1) / r j := by
        rw [lt_div_iff₀ hrpos]
        nlinarith [hi', hrj]
      have := (abs_le.mp hdiff_le).2
      linarith
    · have hzero : rotatedWord (m j) ω i = 0 := by
        simp [rotatedWord, arrangedWord, hiN]
      rw [hzero] at hi
      have hpos : 0 ≤ (2 * max A0 0 + 2) * r j :=
        mul_nonneg (by positivity) hrpos.le
      exact (not_lt_of_ge hpos) (by simpa using hi)
  exact (measure_mono hsub).trans hjA0

private lemma wordLoopDist_le_sum_range {k : ℕ → ℕ} :
    ∀ (M : ℕ) (a : ℕ → ℕ) (t : ℕ), a 0 = 0 → a M = t →
      (∀ r < M, a r ≤ a (r + 1)) →
      wordLoopDist k 0 t ≤ ∑ r ∈ Finset.range M, wordLoopDist k (a r) (a (r + 1))
  | 0, a, t, ha0, haM, _ => by
      have ht : t = 0 := by omega
      subst t
      rw [ha0, wordLoopDist_self]
      simp
  | M + 1, a, t, ha0, haM, hmono => by
      have hrec := wordLoopDist_le_sum_range (k := k) M a (a M) ha0 rfl
        (fun r hr => hmono r (Nat.lt_succ_of_lt hr))
      have hle : a M ≤ a (M + 1) := hmono M (Nat.lt_succ_self M)
      have htri := wordLoopDist_triangle k 0 (a M) (a (M + 1))
      have htri' : wordLoopDist k 0 (a (M + 1)) ≤
          wordLoopDist k 0 (a M) + wordLoopDist k (a M) (a (M + 1)) := by
        simpa [min_eq_left (Nat.zero_le _), max_eq_left (Nat.zero_le _),
          min_eq_left hle, max_eq_right hle] using htri
      calc
        wordLoopDist k 0 t = wordLoopDist k 0 (a (M + 1)) := by rw [haM]
        _ ≤ wordLoopDist k 0 (a M) + wordLoopDist k (a M) (a (M + 1)) := htri'
        _ ≤ (∑ r ∈ Finset.range M, wordLoopDist k (a r) (a (r + 1))) +
              wordLoopDist k (a M) (a (M + 1)) := add_le_add hrec le_rfl
        _ = ∑ r ∈ Finset.range (M + 1), wordLoopDist k (a r) (a (r + 1)) := by
            rw [Finset.sum_range_succ]

private lemma exists_eventually_measure_wordLoopDist_bound
    (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q]
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q)
    {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ t ≤ N j,
        A * r j < wordLoopDist (rotatedWord (m j) ω) 0 t} ≤ ENNReal.ofReal η := by
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨δ, hδpos, hδev⟩ := exists_eventually_measure_wordLoopDist_le
    (N := N) (r := r) (μ := fun j => arrangedLaw (ν j))
    (k := fun j ω => rotatedWord (m j) ω) hN hr hpath (ε := 1) one_pos hη2
  refine ⟨2 / δ + 4, by positivity, ?_⟩
  filter_upwards [hδev, hN.eventually (eventually_gt_atTop 0),
    hr.eventually (eventually_ge_atTop (1 : ℝ)),
    (hN.eventually (eventually_ge_atTop (Nat.ceil (4 / δ) + 1 : ℕ)))] with j hδj hNj hrj hNjbig
  have hrpos : 0 < r j := by linarith
  have hδn : 4 ≤ δ * (N j : ℝ) := by
    have h1 : (Nat.ceil (4 / δ) : ℝ) ≤ (N j : ℝ) := by exact_mod_cast (le_trans (by norm_num) hNjbig)
    have h2 : 4 / δ ≤ (Nat.ceil (4 / δ) : ℝ) := Nat.le_ceil _
    have h3 : 4 / δ ≤ (N j : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left h3 hδpos.le
    field_simp [hδpos.ne'] at this
    linarith
  let L : ℕ := ⌊δ * (N j : ℝ)⌋₊
  have hLpos : 0 < L := Nat.floor_pos.mpr (by linarith)
  have hLge : δ * (N j : ℝ) / 2 ≤ (L : ℝ) := by
    have hlt : δ * (N j : ℝ) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  let M : ℕ := Nat.ceil (2 / δ) + 2
  have hML : N j ≤ M * L := by
    have hceil : 2 / δ ≤ (Nat.ceil (2 / δ) : ℝ) := Nat.le_ceil _
    have hMge : 2 / δ + 2 ≤ (M : ℝ) := by
      dsimp [M]
      push_cast
      linarith
    have hprod : (N j : ℝ) ≤ (M : ℝ) * (L : ℝ) := by
      have h1 : (2 / δ) * (L : ℝ) ≥ (N j : ℝ) := by
        calc
          (2 / δ) * (L : ℝ) ≥ (2 / δ) * (δ * (N j : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hLge (by positivity)
          _ = (N j : ℝ) := by field_simp [hδpos.ne']
      have h2 : (2 / δ) * (L : ℝ) ≤ (M : ℝ) * (L : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg L)
      linarith
    have hprod' : (N j : ℝ) ≤ ((M * L : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact hprod
    exact Nat.cast_le.mp hprod'
  have hsub : {ω : (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j)) | ∃ t ≤ N j,
        (2 / δ + 4) * r j < wordLoopDist (rotatedWord (m j) ω) 0 t} ⊆
      {ω | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * (N j : ℝ) ∧
        1 * r j < wordLoopDist (rotatedWord (m j) ω) s t} := by
    intro ω hω
    obtain ⟨t, htN, hbig⟩ := hω
    by_contra hgood
    let a : ℕ → ℕ := fun s => min t (s * L)
    have ha0 : a 0 = 0 := by simp [a]
    have haM : a M = t := by
      have : t ≤ M * L := le_trans htN hML
      simp [a, this]
    have hmono : ∀ s < M, a s ≤ a (s + 1) := by
      intro s _
      simp only [a]
      exact min_le_min le_rfl (Nat.mul_le_mul_right L (Nat.le_succ s))
    have hgap_le : ∀ s < M, a (s + 1) - a s ≤ L := by
      intro s _
      simp only [a]
      by_cases hile : t ≤ s * L
      · have h1 : min t (s * L) = t := min_eq_left hile
        have h2 : min t ((s + 1) * L) = t := by
          rw [min_eq_left]
          rw [show (s + 1) * L = s * L + L by ring]
          exact le_trans hile (Nat.le_add_right _ _)
        omega
      · have h1 : min t (s * L) = s * L := min_eq_right (le_of_not_ge hile)
        have h2 : min t ((s + 1) * L) ≤ (s + 1) * L := min_le_right _ _
        have heq : (s + 1) * L = s * L + L := by ring
        omega
    have hterm : ∀ s < M, wordLoopDist (rotatedWord (m j) ω) (a s) (a (s + 1)) ≤ r j := by
      intro s hsM
      have hle_a : a s ≤ a (s + 1) := hmono s hsM
      have hdiff_nat : a (s + 1) - a s ≤ L := hgap_le s hsM
      have hdiff_real : ((a (s + 1) : ℕ) : ℝ) - (a s) ≤ δ * (N j : ℝ) := by
        have hcast : ((a (s + 1) : ℕ) : ℝ) - (a s : ℝ) = ((a (s + 1) - a s : ℕ) : ℝ) :=
          (Nat.cast_sub hle_a).symm
        rw [hcast]
        have h1 : ((a (s + 1) - a s : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hdiff_nat
        have h2 : (L : ℝ) ≤ δ * (N j : ℝ) := Nat.floor_le (by linarith)
        linarith
      have hta : a (s + 1) ≤ N j := le_trans (min_le_left _ _) htN
      by_contra hnot
      have hgt : r j < wordLoopDist (rotatedWord (m j) ω) (a s) (a (s + 1)) := lt_of_not_ge hnot
      exact hgood (by
        simp only [Set.mem_ofPred_eq]
        exact ⟨a s, a (s + 1), hle_a, hta, hdiff_real, by simpa using hgt⟩)
    have hchain := wordLoopDist_le_sum_range (k := rotatedWord (m j) ω) M a t ha0 haM hmono
    have hsum_le : (∑ s ∈ Finset.range M, wordLoopDist (rotatedWord (m j) ω) (a s) (a (s + 1)))
        ≤ (M : ℝ) * r j := by
      calc
        (∑ s ∈ Finset.range M, wordLoopDist (rotatedWord (m j) ω) (a s) (a (s + 1)))
            ≤ ∑ s ∈ Finset.range M, r j := Finset.sum_le_sum fun s hs => hterm s (Finset.mem_range.mp hs)
        _ = (M : ℝ) * r j := by simp
    have hMbound : (M : ℝ) ≤ 2 / δ + 3 := by
      dsimp [M]
      have hceil_lt : (Nat.ceil (2 / δ) : ℝ) < 2 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
      push_cast
      linarith
    have hbound : wordLoopDist (rotatedWord (m j) ω) 0 t ≤ (2 / δ + 4) * r j := by
      calc
        wordLoopDist (rotatedWord (m j) ω) 0 t
            ≤ (M : ℝ) * r j := hchain.trans hsum_le
        _ ≤ (2 / δ + 3) * r j := mul_le_mul_of_nonneg_right hMbound hrpos.le
        _ ≤ (2 / δ + 4) * r j := by
            have hpos : 0 ≤ 2 / δ + 3 := by positivity
            nlinarith
    linarith
  refine (measure_mono hsub).trans (hδj.trans ?_)
  exact ENNReal.ofReal_le_ofReal (by linarith)


/-- The label at the position `0` is `0`. -/
lemma labelledWordLaw_ne_zero_zero {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν] (m : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) :
    labelledWordLaw ν m {w : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (ℕ → ℤ) | w.2 0 ≠ 0} = 0 := by
  have hm : Measurable (fun w : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (ℕ → ℤ) => w.2 0) :=
    (measurable_pi_apply (0 : ℕ)).comp measurable_snd
  have hmeas : MeasurableSet {w : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (ℕ → ℤ) | w.2 0 = 0} :=
    (measurableSet_singleton (0 : ℤ)).preimage hm
  have h := labelledWordLaw_zero ν m
  have hc := measure_compl hmeas (measure_ne_top (labelledWordLaw ν m) _)
  rw [h, measure_univ, tsub_self] at hc
  have hset : {w : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (ℕ → ℤ) | w.2 0 ≠ 0} =
      {w | w.2 0 = 0}ᶜ := by
    ext w
    simp
  rw [hset, hc]

/-- The interpolated labels have a uniform modulus of continuity in probability. -/
lemma exists_eventually_measure_gridPath_modulus
    (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q]
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ j in atTop, labelledWordLaw (ν j) (m j)
      {w | ∃ s t : I, dist s t ≤ δ ∧
        ε < |gridPath (N j) (fun i => (w.2 i : ℝ) / √(2 * r j)) s -
             gridPath (N j) (fun i => (w.2 i : ℝ) / √(2 * r j)) t|} ≤ ENNReal.ofReal η := by
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δ0, hδ0pos, hδ0ev⟩ := exists_eventually_measure_label_sub_le
    (N := N) (r := r) (ν := ν) hN hr hsum hbdd m hpath hε3 hη
  refine ⟨δ0 / 4, by positivity, ?_⟩
  filter_upwards [hδ0ev, hN.eventually (eventually_ge_atTop (Nat.ceil (4 / δ0) + 1 : ℕ)),
    hr.eventually (eventually_ge_atTop (1 : ℝ))] with j hδ0j hNjbig hrj
  have hδn : 4 ≤ δ0 * (N j : ℝ) := by
    have h1 : (Nat.ceil (4 / δ0) : ℝ) ≤ (N j : ℝ) := by
      exact_mod_cast (le_trans (by norm_num) hNjbig)
    have h2 : 4 / δ0 ≤ (Nat.ceil (4 / δ0) : ℝ) := Nat.le_ceil _
    have h3 : 4 / δ0 ≤ (N j : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left h3 hδ0pos.le
    field_simp [hδ0pos.ne'] at this
    linarith
  have hNjpos : 0 < N j := by
    have hpos : (0 : ℝ) < (N j : ℝ) := by
      by_contra hle
      have hle' : (N j : ℝ) ≤ 0 := le_of_not_gt hle
      have := mul_nonpos_of_nonneg_of_nonpos hδ0pos.le hle'
      linarith
    exact Nat.cast_pos.mp hpos
  have hrpos : 0 < r j := by linarith
  have hsub : {w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ) |
      ∃ s t : I, dist s t ≤ δ0 / 4 ∧
        ε < |gridPath (N j) (fun i => (w.2 i : ℝ) / √(2 * r j)) s -
             gridPath (N j) (fun i => (w.2 i : ℝ) / √(2 * r j)) t|} ⊆
      {w | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ0 * (N j : ℝ) ∧
        ε / 3 * √(2 * r j) < |(w.2 s : ℝ) - w.2 t|} := by
    intro w hw
    by_contra hnot
    obtain ⟨s, t, hst, hεst⟩ := hw
    have hnsqrt : 0 < √(2 * r j) := Real.sqrt_pos.mpr (by linarith)
    let x : ℕ → ℝ := fun i => (w.2 i : ℝ) / √(2 * r j)
    have hmod : ∀ a b : ℕ, a ≤ b → b ≤ N j → (b : ℝ) - a ≤ δ0 * (N j : ℝ) → |x b - x a| ≤ ε / 3 := by
      intro a b hab hbN hclose_ab
      by_contra hbig
      have hgt : ε / 3 < |x b - x a| := lt_of_not_ge hbig
      apply hnot
      refine ⟨a, b, hab, hbN, hclose_ab, ?_⟩
      have hxeq : |x b - x a| = |(w.2 a : ℝ) - w.2 b| / √(2 * r j) := by
        have hsub : x b - x a = ((w.2 b : ℝ) - (w.2 a : ℝ)) / √(2 * r j) := by
          simp [x, sub_div]
        rw [hsub, abs_div, abs_of_pos hnsqrt, abs_sub_comm]
      rw [hxeq] at hgt
      have := mul_lt_mul_of_pos_right hgt hnsqrt
      rw [div_mul_cancel₀ _ hnsqrt.ne'] at this
      exact this
    have hst' : |(s : ℝ) - (t : ℝ)| ≤ δ0 / 4 := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hst
    have hmod_lt : |gridPath (N j) x s - gridPath (N j) x t| ≤ 3 * (ε / 3) :=
      abs_gridPath_sub_le_of_grid_modulus hNjpos hδn x hmod hst'
    have htri : |gridPath (N j) x s - gridPath (N j) x t| ≤ ε := by
      simpa [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] using hmod_lt
    linarith
  exact (measure_mono hsub).trans hδ0j

/-- The interpolated labels are uniformly bounded in probability. -/
lemma exists_eventually_measure_gridPath_bound
    (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q]
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q)
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ j in atTop, labelledWordLaw (ν j) (m j)
      {w | ∃ t : I, B < |gridPath (N j) (fun i => (w.2 i : ℝ) / √(2 * r j)) t|} ≤
        ENNReal.ofReal η := by
  obtain ⟨δ, hδpos, hδev⟩ := exists_eventually_measure_label_sub_le
    (N := N) (r := r) (ν := ν) hN hr hsum hbdd m hpath one_pos hη
  refine ⟨2 / δ + 4, by positivity, ?_⟩
  filter_upwards [hδev, hN.eventually (eventually_ge_atTop (Nat.ceil (4 / δ) + 1 : ℕ)),
    hr.eventually (eventually_ge_atTop (1 : ℝ))] with j hδj hNjbig hrj
  have hδn : 4 ≤ δ * (N j : ℝ) := by
    have h1 : (Nat.ceil (4 / δ) : ℝ) ≤ (N j : ℝ) := by
      exact_mod_cast (le_trans (by norm_num) hNjbig)
    have h2 : 4 / δ ≤ (Nat.ceil (4 / δ) : ℝ) := Nat.le_ceil _
    have h3 : 4 / δ ≤ (N j : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left h3 hδpos.le
    field_simp [hδpos.ne'] at this
    linarith
  have hNjpos : 0 < N j := by
    have hpos : (0 : ℝ) < (N j : ℝ) := by
      by_contra hle
      have hle' : (N j : ℝ) ≤ 0 := le_of_not_gt hle
      have := mul_nonpos_of_nonneg_of_nonpos hδpos.le hle'
      linarith
    exact Nat.cast_pos.mp hpos
  have hrpos : 0 < r j := by linarith
  have hsub : {w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ) |
      ∃ t : I, 2 / δ + 4 < |gridPath (N j) (fun i => (w.2 i : ℝ) / √(2 * r j)) t|} ⊆
      {w | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * (N j : ℝ) ∧
        √(2 * r j) < |(w.2 s : ℝ) - w.2 t|} ∪ {w | w.2 0 ≠ 0} := by
    intro w hw
    by_contra hnot
    have hnot1 : w ∉ {w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ) |
        ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * (N j : ℝ) ∧
          √(2 * r j) < |(w.2 s : ℝ) - w.2 t|} := fun h => hnot (Or.inl h)
    have hnot2 : w.2 0 = 0 := by
      by_contra hne
      exact hnot (Or.inr hne)
    have hnsqrt : 0 < √(2 * r j) := Real.sqrt_pos.mpr (by linarith)
    let x : ℕ → ℝ := fun i => (w.2 i : ℝ) / √(2 * r j)
    have hx0 : x 0 = 0 := by
      simp [x, hnot2]
    have hmod : ∀ a b : ℕ, a ≤ b → b ≤ N j → (b : ℝ) - a ≤ δ * (N j : ℝ) → |x b - x a| ≤ 1 := by
      intro a b hab hbN hclose_ab
      by_contra hbig
      have hgt : 1 < |x b - x a| := lt_of_not_ge hbig
      apply hnot1
      refine ⟨a, b, hab, hbN, hclose_ab, ?_⟩
      have hxeq : |x b - x a| = |(w.2 a : ℝ) - w.2 b| / √(2 * r j) := by
        have hsub : x b - x a = ((w.2 b : ℝ) - (w.2 a : ℝ)) / √(2 * r j) := by
          simp [x, sub_div]
        rw [hsub, abs_div, abs_of_pos hnsqrt, abs_sub_comm]
      rw [hxeq] at hgt
      have := mul_lt_mul_of_pos_right hgt hnsqrt
      rw [div_mul_cancel₀ _ hnsqrt.ne'] at this
      simpa using this
    obtain ⟨t, hbig⟩ := hw
    have hle := abs_gridPath_le_of_grid_modulus hNjpos hδpos zero_le_one hδn x hx0 hmod t
    have hle' : |gridPath (N j) x t| ≤ 2 / δ + 4 := by
      simpa using hle
    linarith
  have hzero := labelledWordLaw_ne_zero_zero (ν j) (m j)
  calc
    labelledWordLaw (ν j) (m j)
        {w | ∃ t : I, 2 / δ + 4 < |gridPath (N j) (fun i => (w.2 i : ℝ) / √(2 * r j)) t|}
        ≤ labelledWordLaw (ν j) (m j)
          ({w | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * (N j : ℝ) ∧
            √(2 * r j) < |(w.2 s : ℝ) - w.2 t|} ∪ {w | w.2 0 ≠ 0}) := measure_mono hsub
    _ ≤ labelledWordLaw (ν j) (m j)
          {w | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * (N j : ℝ) ∧
            √(2 * r j) < |(w.2 s : ℝ) - w.2 t|} +
        labelledWordLaw (ν j) (m j) {w | w.2 0 ≠ 0} := measure_union_le _ _
    _ ≤ ENNReal.ofReal η + 0 := by
        rw [hzero, add_zero]
        simpa [one_mul] using hδj
    _ = ENNReal.ofReal η := by simp

/-- The degrees and the distances from the root are at most of order `r` in probability. -/
lemma exists_eventually_measure_degree_loop_bound
    (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop)
    (_hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q]
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q)
    {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | ¬ ((∀ i : ℕ, (rotatedWord (m j) ω i : ℝ) ≤ A * r j) ∧
        (∀ t ≤ N j, wordLoopDist (rotatedWord (m j) ω) 0 t ≤ A * r j))} ≤
          ENNReal.ofReal η := by
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨A1, hA1pos, hA1ev⟩ := exists_eventually_measure_degree_bound hr hbdd m hη2
  obtain ⟨A2, hA2pos, hA2ev⟩ :=
    exists_eventually_measure_wordLoopDist_bound hN hr m hpath hη2
  refine ⟨max A1 A2, lt_of_lt_of_le hA1pos (le_max_left _ _), ?_⟩
  filter_upwards [hA1ev, hA2ev, hr.eventually (eventually_ge_atTop (1 : ℝ))] with j hA1j hA2j hrj
  have hsub : {ω : (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j)) |
      ¬ ((∀ i : ℕ, (rotatedWord (m j) ω i : ℝ) ≤ max A1 A2 * r j) ∧
        (∀ t ≤ N j, wordLoopDist (rotatedWord (m j) ω) 0 t ≤ max A1 A2 * r j))} ⊆
      {ω | ∃ i : ℕ, A1 * r j < (rotatedWord (m j) ω i : ℝ)} ∪
        {ω | ∃ t ≤ N j, A2 * r j < wordLoopDist (rotatedWord (m j) ω) 0 t} := by
    intro ω hω
    by_contra hnot
    have h1 : ∀ i : ℕ, (rotatedWord (m j) ω i : ℝ) ≤ A1 * r j := by
      intro i
      by_contra hgt
      exact hnot (Or.inl ⟨i, lt_of_not_ge hgt⟩)
    have h2 : ∀ t ≤ N j, wordLoopDist (rotatedWord (m j) ω) 0 t ≤ A2 * r j := by
      intro t ht
      by_contra hgt
      exact hnot (Or.inr ⟨t, ht, lt_of_not_ge hgt⟩)
    apply hω
    constructor
    · intro i
      exact (h1 i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    · intro t ht
      exact (h2 t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  calc
    arrangedLaw (ν j) {ω | ¬ ((∀ i : ℕ, (rotatedWord (m j) ω i : ℝ) ≤ max A1 A2 * r j) ∧
        (∀ t ≤ N j, wordLoopDist (rotatedWord (m j) ω) 0 t ≤ max A1 A2 * r j))}
        ≤ arrangedLaw (ν j)
          ({ω | ∃ i : ℕ, A1 * r j < (rotatedWord (m j) ω i : ℝ)} ∪
            {ω | ∃ t ≤ N j, A2 * r j < wordLoopDist (rotatedWord (m j) ω) 0 t}) := measure_mono hsub
    _ ≤ arrangedLaw (ν j) {ω | ∃ i : ℕ, A1 * r j < (rotatedWord (m j) ω i : ℝ)} +
        arrangedLaw (ν j) {ω | ∃ t ≤ N j, A2 * r j < wordLoopDist (rotatedWord (m j) ω) 0 t} :=
          measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hA1j hA2j
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- The law of `q` independent uniform times. -/
noncomputable abbrev labelLimitTimeLaw (q : ℕ) : Measure (Fin q → I) :=
  Measure.pi fun _ : Fin q => (volume : Measure I)

private instance labelLimitTimeLawProbability (q : ℕ) :
    IsProbabilityMeasure (labelLimitTimeLaw q) := by
  unfold labelLimitTimeLaw
  infer_instance

private lemma measurePreserving_eval_pair {q : ℕ} {a b : Fin q} (hab : a ≠ b) :
    MeasurePreserving (fun V : Fin q → I => (V a, V b))
      (labelLimitTimeLaw q) (volume : Measure (I × I)) := by
  let μ := labelLimitTimeLaw q
  have hmeas : Measurable (fun V : Fin q → I => (V a, V b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  refine ⟨hmeas, ?_⟩
  rw [Measure.volume_eq_prod I I]
  symm
  refine Measure.ext_prod ?_
  intro s t hs ht
  rw [Measure.map_apply hmeas (hs.prod ht)]
  have hpre : (fun V : Fin q → I => (V a, V b)) ⁻¹' (s ×ˢ t) =
      Set.pi (↑({a, b} : Finset (Fin q)))
        (fun i => if i = a then s else if i = b then t else Set.univ) := by
    ext V
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hVa, hVb⟩ i (hi | hi)
      · subst hi; simpa using hVa
      · subst hi; simpa [hab.symm] using hVb
    · intro h
      constructor
      · have := h a (Or.inl rfl); simpa using this
      · have := h b (Or.inr rfl); simpa [hab.symm] using this
  rw [hpre]
  rw [Measure.pi_pi_finset]
  rw [Finset.prod_pair hab]
  simp [hab.symm]


private lemma labelMeasurable_wordCode_fixed (n : ℕ) (r : ℝ) (k : ℕ → ℕ) (b : Fin 2) :
    Measurable (fun z : I × I => wordCode n r k b z) := by
  classical
  let Φ : ℕ × ℕ → ℝ := fun p =>
    (if b = 0 then wordLoopDist k p.1 p.2 else wordLabelVar k p.1 p.2) / r
  have hΦ : Measurable Φ := measurable_of_countable Φ
  let ψ : I × I → ℕ × ℕ := fun z =>
    (⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊, ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊)
  have hmin : Continuous (fun z : I × I => (min z.1 z.2 : I)) :=
    continuous_fst.min continuous_snd
  have hmax : Continuous (fun z : I × I => (max z.1 z.2 : I)) :=
    continuous_fst.max continuous_snd
  have hψ : Measurable ψ := by
    refine Measurable.prodMk ?_ ?_
    · exact Nat.measurable_floor.comp
        (continuous_const.mul (continuous_subtype_val.comp hmin)).measurable
    · exact Nat.measurable_floor.comp
        (continuous_const.mul (continuous_subtype_val.comp hmax)).measurable
  have hEq : (fun z : I × I => wordCode n r k b z) = Φ ∘ ψ := by
    funext z
    simp [wordCode, ψ, Φ]
  rw [hEq]
  exact hΦ.comp hψ

private noncomputable def labelWordCutoffCode (n : ℕ) (r : ℝ) (k : ℕ → ℕ)
    (c : ℝ → ℝ → ℝ) (a ε : ℝ) (s t : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n,
    if ε < ((k i : ℝ) - 1) / r then
      c |(wordResidual k i s : ℝ) / r - (wordResidual k i t : ℝ) / r|
          (((k i : ℝ) - 1) / r) -
        a * |(wordResidual k i s : ℝ) / r - (wordResidual k i t : ℝ) / r|
    else 0) +
  a * (((wordWalk k s : ℝ) / r) -
        max (((wordInf k 0 s : ℝ) / r)) (((wordInf k s t : ℝ) / r)) +
        (((wordWalk k t : ℝ) / r) - ((wordInf k s t : ℝ) / r)))

private lemma labelCutoffCode_wordPath_eq (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℕ → ℕ)
    (c : ℝ → ℝ → ℝ) (a ε : ℝ) (hε : 0 < ε) {s t : I} (hst : s ≤ t) :
    cutoffCode c a ε (wordPath n r k) s t =
      labelWordCutoffCode n r k c a ε ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ := by
  classical
  let F : ℝ × ℝ × ℝ → ℝ := fun x =>
    c |x.1 - x.2.1| x.2.2 - a * |x.1 - x.2.1|
  have htsum := tsum_largeJumps_wordPath (n := n) (r := r) hr k hε F s t
  have htsum' :
      (∑' u : I, if ε < wordPath n r k u - Function.leftLim (wordPath n r k) u then
        c |residual (wordPath n r k) u s - residual (wordPath n r k) u t|
            (wordPath n r k u - Function.leftLim (wordPath n r k) u) -
          a * |residual (wordPath n r k) u s - residual (wordPath n r k) u t|
        else 0) =
      (∑ i ∈ Finset.range n,
        if ε < ((k i : ℝ) - 1) / r then
          c |(wordResidual k i ⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / r -
                (wordResidual k i ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r|
              (((k i : ℝ) - 1) / r) -
            a * |(wordResidual k i ⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / r -
                (wordResidual k i ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r|
        else 0) := by
    simpa [F] using htsum
  have hph : pathHeight (wordPath n r k) s t =
      (((wordWalk k ⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / r) -
        max (((wordInf k 0 ⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / r))
          (((wordInf k ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r)) +
        (((wordWalk k ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r) -
          ((wordInf k ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r))) := by
    unfold pathHeight
    rw [pathInf_wordPath n hr k (s := (0 : I)) (t := s) bot_le,
      pathInf_wordPath n hr k (s := s) (t := t) hst]
    have hzero : ⌊(n : ℝ) * ((0 : I) : ℝ)⌋₊ = 0 := by simp
    simp [wordPath]
  unfold cutoffCode labelWordCutoffCode
  rw [htsum', hph]

private lemma labelMeasurable_pathCutoffCode_wordPath (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) (b : Fin 2) :
    Measurable (fun z : I × I => pathCutoffCode ε (wordPath n r k) b z) := by
  classical
  let ψ : I × I → ℕ × ℕ := fun z =>
    (⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊, ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊)
  have hmin : Continuous (fun z : I × I => (min z.1 z.2 : I)) :=
    continuous_fst.min continuous_snd
  have hmax : Continuous (fun z : I × I => (max z.1 z.2 : I)) :=
    continuous_fst.max continuous_snd
  have hψ : Measurable ψ := by
    refine Measurable.prodMk ?_ ?_
    · exact Nat.measurable_floor.comp
        (continuous_const.mul (continuous_subtype_val.comp hmin)).measurable
    · exact Nat.measurable_floor.comp
        (continuous_const.mul (continuous_subtype_val.comp hmax)).measurable
  let c : Fin 2 → ℝ → ℝ → ℝ := fun b => if b = 0 then distCost else varCost
  let a : Fin 2 → ℝ := fun b => if b = 0 then (1 / 2 : ℝ) else (1 / 3 : ℝ)
  let Φ : ℕ × ℕ → ℝ := fun p => labelWordCutoffCode n r k (c b) (a b) ε p.1 p.2
  have hΦ : Measurable Φ := measurable_of_countable Φ
  have hEq : (fun z : I × I => pathCutoffCode ε (wordPath n r k) b z) = Φ ∘ ψ := by
    funext z
    have hst : min z.1 z.2 ≤ max z.1 z.2 := min_le_max
    by_cases hb : b = 0
    · subst b
      simpa [pathCutoffCode, ψ, c, a, Φ] using
        (labelCutoffCode_wordPath_eq n hr k distCost (1 / 2) ε hε hst)
    · simpa [pathCutoffCode, hb, ψ, c, a, Φ] using
        (labelCutoffCode_wordPath_eq n hr k varCost (1 / 3) ε hε hst)
  rw [hEq]
  exact hΦ.comp hψ

private lemma labelMeasurable_ite_of_countable_set
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [Zero γ]
    {S : Set α} [DecidablePred (· ∈ S)] (hS : S.Countable) (f : α → β → γ)
    (hf : ∀ a ∈ S, Measurable (fun b => f a b)) :
    Measurable (fun x : α × β => if x.1 ∈ S then f x.1 x.2 else 0) := by
  classical
  intro U hU
  let A : Set (α × β) := ⋃ a ∈ S, ({a} ×ˢ ((fun b => f a b) ⁻¹' U))
  have hA : MeasurableSet A := by
    apply MeasurableSet.biUnion hS
    intro a ha
    exact (MeasurableSet.singleton a).prod (hf a ha hU)
  let B : Set (α × β) := (if (0 : γ) ∈ U then Sᶜ else ∅) ×ˢ (univ : Set β)
  have hB : MeasurableSet B := by
    by_cases h0 : (0 : γ) ∈ U
    · simp only [B, ite_eq_left h0]
      exact hS.measurableSet.compl.prod MeasurableSet.univ
    · simp [B, h0]
  have heq : (fun x : α × β => if x.1 ∈ S then f x.1 x.2 else 0) ⁻¹' U = A ∪ B := by
    ext x
    have hmemA : x ∈ A ↔ x.1 ∈ S ∧ f x.1 x.2 ∈ U := by
      simp only [A, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, ha, hxa, hfa⟩
        subst hxa
        exact ⟨ha, hfa⟩
      · rintro ⟨ha, hfa⟩
        exact ⟨x.1, ha, rfl, hfa⟩
    by_cases hx : x.1 ∈ S <;> by_cases h0 : (0 : γ) ∈ U <;>
      simp [B, hmemA, hx, h0]
  rw [heq]
  exact hA.union hB

private lemma labelContinuousAt_of_leftLim_eq {p : D 1 ℝ} {t : I}
    (hp : Function.leftLim p t = p t) : ContinuousAt p t := by
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · show Tendsto p (𝓝[<] t) (𝓝 (p t))
    simpa [hp] using (isCadlag p).tendsto_nhdsLT_leftLim t
  · exact (isCadlag p).isRightContinuous t

private lemma labelTendsto_probabilityMeasure_prod_right
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {α β : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [PseudoMetricSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    [SecondCountableTopologyEither α β]
    {P : ι → ProbabilityMeasure α} {P₀ : ProbabilityMeasure α}
    (R : Measure β) [IsProbabilityMeasure R]
    (hP : Tendsto P l (𝓝 P₀)) :
    Tendsto (fun i => (⟨(P i : Measure α).prod R, inferInstance⟩ : ProbabilityMeasure (α × β)))
      l (@nhds (ProbabilityMeasure (α × β)) ProbabilityMeasure.instTopologicalSpace
        ⟨(P₀ : Measure α).prod R, inferInstance⟩) := by
  classical
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro H hH_bounded hH_lip
  obtain ⟨C, hC⟩ := hH_bounded
  obtain ⟨L, hL⟩ := hH_lip
  let a : α × β := ((nonempty_of_isProbabilityMeasure (P₀ : Measure α)).some,
    (nonempty_of_isProbabilityMeasure R).some)
  let B : ℝ := max (|H a| + C) 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hH_bound : ∀ z : α × β, ‖H z‖ ≤ B := by
    intro z
    have h1 : |H z| ≤ |H a| + C := by
      have hdist : dist (H z) (H a) ≤ C := hC z a
      rw [Real.dist_eq] at hdist
      have htri := abs_sub_abs_le_abs_sub (H z) (H a)
      linarith
    have h2 : |H z| ≤ B := le_trans h1 (le_max_left _ _)
    simpa [Real.norm_eq_abs] using h2
  have hH_integrable_prod : ∀ i, Integrable H ((P i : Measure α).prod R) := by
    intro i
    refine Integrable.mono' (integrable_const B) hL.continuous.aestronglyMeasurable ?_
    filter_upwards with z
    simpa [hB_nonneg] using hH_bound z
  have hH_integrable_slice : ∀ x : α, Integrable (fun y => H (x, y)) R := by
    intro x
    refine Integrable.mono' (integrable_const B)
      (hL.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
    filter_upwards with y
    simpa [hB_nonneg] using hH_bound (x, y)
  let g : α → ℝ := fun x => ∫ y, H (x, y) ∂R
  have hg_bound : ∃ C : ℝ, ∀ x x', dist (g x) (g x') ≤ C := by
    refine ⟨max C 0, fun x x' => ?_⟩
    have hdiff : g x - g x' = ∫ y, (H (x, y) - H (x', y)) ∂R := by
      simp only [g]
      rw [integral_sub (hH_integrable_slice x) (hH_integrable_slice x')]
    have h1 : |g x - g x'| ≤ ∫ y, |H (x, y) - H (x', y)| ∂R := by
      rw [hdiff]
      simpa using abs_integral_le_integral_abs
    have h2 : (∫ y, |H (x, y) - H (x', y)| ∂R) ≤ C := by
      calc
        (∫ y, |H (x, y) - H (x', y)| ∂R)
            ≤ ∫ _ : β, C ∂R := by
              refine integral_mono ?_ (integrable_const C) ?_
              · exact (hH_integrable_slice x).sub (hH_integrable_slice x') |>.abs
              · intro y
                have hd := hC (x, y) (x', y)
                rwa [Real.dist_eq] at hd
        _ = C := by simp
    have h3 : |g x - g x'| ≤ max C 0 := le_trans h1 (le_trans h2 (le_max_left _ _))
    simpa [Real.dist_eq] using h3
  have hg_lip : LipschitzWith L g := by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    have hdiff : g x - g x' = ∫ y, (H (x, y) - H (x', y)) ∂R := by
      simp only [g]
      rw [integral_sub (hH_integrable_slice x) (hH_integrable_slice x')]
    have h1 : |g x - g x'| ≤ ∫ y, |H (x, y) - H (x', y)| ∂R := by
      rw [hdiff]
      simpa using abs_integral_le_integral_abs
    have h2 : (∫ y, |H (x, y) - H (x', y)| ∂R) ≤ (L : ℝ) * dist x x' := by
      calc
        (∫ y, |H (x, y) - H (x', y)| ∂R)
            ≤ ∫ _ : β, ((L : ℝ) * dist x x') ∂R := by
              refine integral_mono ?_ (integrable_const _) ?_
              · exact (hH_integrable_slice x).sub (hH_integrable_slice x') |>.abs
              · intro y
                have hd := hL.dist_le_mul (x, y) (x', y)
                have hdist : dist (x, y) (x', y) = dist x x' := by simp
                rw [hdist] at hd
                rwa [Real.dist_eq] at hd
        _ = (L : ℝ) * dist x x' := by simp
    simpa [Real.dist_eq] using h1.trans h2
  have hlim := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hP) g hg_bound ⟨L, hg_lip⟩
  have hprod_eq : ∀ i,
      (∫ z, H z ∂(⟨(P i : Measure α).prod R, inferInstance⟩ : ProbabilityMeasure (α × β)))
        = ∫ x, g x ∂(P i : Measure α) := by
    intro i
    change ∫ z, H z ∂((P i : Measure α).prod R) = ∫ x, g x ∂(P i : Measure α)
    exact integral_prod H (hH_integrable_prod i)
  have hprod_eq₀ :
      (∫ z, H z ∂(⟨(P₀ : Measure α).prod R, inferInstance⟩ : ProbabilityMeasure (α × β)))
        = ∫ x, g x ∂(P₀ : Measure α) := by
    change ∫ z, H z ∂((P₀ : Measure α).prod R) = ∫ x, g x ∂(P₀ : Measure α)
    exact integral_prod H (by
      refine Integrable.mono' (integrable_const B) hL.continuous.aestronglyMeasurable ?_
      filter_upwards with z
      simpa [hB_nonneg] using hH_bound z)
  simpa [hprod_eq, hprod_eq₀] using hlim


/-- The pairs of distinct indices. -/
abbrev labelOffDiag (q : ℕ) := {ab : Fin q × Fin q // ab.1 ≠ ab.2}

private theorem tendstoInDistribution_wordCode_one_family_pos
    (hr : Tendsto r atTop atTop) (hrpos : ∀ j, 0 < r j)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q] (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q) (q : ℕ) :
    TendstoInDistribution
      (fun j (w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I)) =>
        (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2,
          fun ab : labelOffDiag q =>
            wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 (w.2 ab.1.1, w.2 ab.1.2))) atTop
      (fun w : D 1 ℝ × (Fin q → I) =>
        (w.1, w.2, fun ab : labelOffDiag q => pathCode w.1 1 (w.2 ab.1.1, w.2 ab.1.2)))
      (fun j => (arrangedLaw (ν j)).prod (labelLimitTimeLaw q))
      (Q.prod (labelLimitTimeLaw q)) := by
  classical
  let F : ∀ j, (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I)) →
      D 1 ℝ × (Fin q → I) := fun j w =>
    (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2)
  let C : ∀ j, (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I)) →
      labelOffDiag q → ℝ := fun j w jj =>
    wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 (w.2 jj.1.1, w.2 jj.1.2)
  let G : ℝ → (D 1 ℝ × (Fin q → I)) → (labelOffDiag q → ℝ) := fun ε f jj =>
    pathCutoffCode ε f.1 1 (f.2 jj.1.1, f.2 jj.1.2)
  let G₀ : (D 1 ℝ × (Fin q → I)) → (labelOffDiag q → ℝ) := fun f jj =>
    pathCode f.1 1 (f.2 jj.1.1, f.2 jj.1.2)
  let Sjump : Set ℝ :=
    {ε | 0 < ε ∧ Q {f : D 1 ℝ | ∃ t : I, f t - Function.leftLim f t = ε} ≠ 0}
  have hS_countable : Sjump.Countable := by
    simpa [Sjump] using countable_setOf_measure_jumpSize_ne_zero Q
  have hF : TendstoInDistribution F atTop (fun f : D 1 ℝ × (Fin q → I) => f)
      (fun j => (arrangedLaw (ν j)).prod (labelLimitTimeLaw q))
      (Q.prod (labelLimitTimeLaw q)) := by
    have hmap_eq (j : ℕ) :
        (((arrangedLaw (ν j)).prod (labelLimitTimeLaw q)).map (F j)) =
          ((arrangedLaw (ν j)).map
            (fun ω => wordPath (N j) (r j) (rotatedWord (m j) ω))).prod
            (labelLimitTimeLaw q) := by
      have h1 := Measure.map_prod_map_of_aemeasurable
        (μa := arrangedLaw (ν j))
        (μc := labelLimitTimeLaw q)
        (f := fun ω => wordPath (N j) (r j) (rotatedWord (m j) ω))
        (g := id)
        (hpath.forall_aemeasurable j) aemeasurable_id
      rw [Measure.map_id] at h1
      have hFmap : Prod.map (fun ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) id = F j := by
        funext w
        rfl
      rw [hFmap] at h1
      exact h1.symm
    have hprod_lim := labelTendsto_probabilityMeasure_prod_right
      (α := D 1 ℝ) (β := Fin q → I)
      (R := labelLimitTimeLaw q)
      (hP := hpath.tendsto)
    refine ⟨?_, ?_, ?_⟩
    · intro j
      exact (measurable_of_countable (fun ω : (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j)) =>
        wordPath (N j) (r j) (rotatedWord (m j) ω))).comp measurable_fst |>.prodMk measurable_snd |>.aemeasurable
    · exact aemeasurable_id
    · have hsrc :
          (fun i : ℕ => (((arrangedLaw (ν i)).prod (labelLimitTimeLaw q)).map (F i)).toProbabilityMeasure) =
          (fun i : ℕ => (((arrangedLaw (ν i)).map
              (fun ω => wordPath (N i) (r i) (rotatedWord (m i) ω))).prod
              (labelLimitTimeLaw q)).toProbabilityMeasure) := by
        funext i
        exact Subtype.ext (hmap_eq i)
      have htgt :
          (((Q.prod (labelLimitTimeLaw q)).map
              (fun f : D 1 ℝ × (Fin q → I) => f)).toProbabilityMeasure) =
          (((Q.map id).prod (labelLimitTimeLaw q)).toProbabilityMeasure) := by
        exact Subtype.ext (by simp [Measure.map_id])
      change Tendsto (fun i : ℕ =>
        (((arrangedLaw (ν i)).prod (labelLimitTimeLaw q)).map (F i)).toProbabilityMeasure) atTop
        (𝓝 (((Q.prod (labelLimitTimeLaw q)).map
          (fun f : D 1 ℝ × (Fin q → I) => f)).toProbabilityMeasure))
      rw [hsrc, htgt]
      exact hprod_lim
  have hC : ∀ j, AEMeasurable (C j)
      ((arrangedLaw (ν j)).prod (labelLimitTimeLaw q)) := by
    intro j
    have hmeas : Measurable (C j) := by
      apply measurable_from_prod_countable_right
      intro x
      rw [measurable_pi_iff]
      intro jj
      have hcomp : Measurable (fun V : Fin q → I => (V jj.1.1, V jj.1.2)) :=
        (measurable_pi_apply jj.1.1).prodMk (measurable_pi_apply jj.1.2)
      exact (labelMeasurable_wordCode_fixed (N j) (r j) (rotatedWord (m j) x) 1).comp hcomp
    exact hmeas.aemeasurable
  have hGm : ∀ ε > 0, ∀ j, AEMeasurable (G ε)
      (((arrangedLaw (ν j)).prod (labelLimitTimeLaw q)).map (F j)) := by
    intro ε hε j
    let Xj : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) → D 1 ℝ := fun ω =>
      wordPath (N j) (r j) (rotatedWord (m j) ω)
    let Srange : Set (D 1 ℝ) := Set.range Xj
    have hSrange_count : Srange.Countable := Set.countable_range Xj
    have hfib : ∀ p ∈ Srange, Measurable (fun z : Fin q → I =>
        (fun jj : labelOffDiag q => pathCutoffCode ε p 1 (z jj.1.1, z jj.1.2))) := by
      rintro p ⟨ω, rfl⟩
      rw [measurable_pi_iff]
      intro jj
      have hcomp : Measurable (fun z : Fin q → I => (z jj.1.1, z jj.1.2)) :=
        (measurable_pi_apply jj.1.1).prodMk (measurable_pi_apply jj.1.2)
      exact (labelMeasurable_pathCutoffCode_wordPath (N j) (hrpos j) (rotatedWord (m j) ω) hε 1).comp hcomp
    let Gext : D 1 ℝ × (Fin q → I) → (labelOffDiag q → ℝ) := fun y =>
      if y.1 ∈ Srange then G ε y else 0
    have hGext_meas : Measurable Gext := by
      have h := labelMeasurable_ite_of_countable_set (S := Srange) hSrange_count
        (f := fun (p : D 1 ℝ) (z : Fin q → I) => G ε (p, z))
        (by
          intro p hp
          simpa [G] using hfib p hp)
      simpa [Gext] using h
    have hXj_meas : Measurable Xj := measurable_of_countable Xj
    have hFj_meas : Measurable (F j) :=
      (hXj_meas.comp measurable_fst).prodMk measurable_snd
    have hnull : (((arrangedLaw (ν j)).prod
          (labelLimitTimeLaw q)).map (F j))
        (Srange ×ˢ Set.univ)ᶜ = 0 := by
      rw [Measure.map_apply hFj_meas (hSrange_count.measurableSet.prod MeasurableSet.univ).compl]
      have hempty : (F j) ⁻¹' (Srange ×ˢ Set.univ)ᶜ = ∅ := by
        ext w
        simp [F, Srange, Xj]
      rw [hempty, measure_empty]
    have hGext_ae : G ε =ᵐ[
        (((arrangedLaw (ν j)).prod (labelLimitTimeLaw q)).map (F j))]
        Gext := by
      have hTae : (Srange ×ˢ (Set.univ : Set (Fin q → I))) ∈
          ae (((arrangedLaw (ν j)).prod
            (labelLimitTimeLaw q)).map (F j)) :=
        mem_ae_iff.mpr hnull
      filter_upwards [hTae] with y hy
      have hy1 : y.1 ∈ Srange := hy.1
      simp [Gext, hy1]
    exact (hGext_meas.aemeasurable).congr hGext_ae.symm
  have hGc : ∀ ε > 0, ε ∉ Sjump → ∀ᵐ f ∂(Q.prod (labelLimitTimeLaw q)),
      ContinuousAt (G ε) f := by
    intro ε hε hεS
    let Sbad : Set (D 1 ℝ) := {p | ∃ t : I, p t - Function.leftLim p t = ε}
    have hQnull : Q Sbad = 0 := by
      by_contra hne
      exact hεS ⟨hε, hne⟩
    have hNoEq : ∀ᵐ f ∂(Q.prod (labelLimitTimeLaw q)),
        ∀ t : I, f.1 t - Function.leftLim f.1 t ≠ ε := by
      have hQae : ∀ᵐ p : D 1 ℝ ∂Q, ¬ ∃ t : I, p t - Function.leftLim p t = ε :=
        compl_mem_ae_iff.mpr hQnull
      have hprod := (measurePreserving_fst (μ := Q)
        (ν := labelLimitTimeLaw q)).quasiMeasurePreserving.ae hQae
      filter_upwards [hprod] with f hf t ht
      exact hf ⟨t, ht⟩
    let Big : ℕ → labelOffDiag q → Set (D 1 ℝ × (Fin q → I)) := fun n jj =>
      {f | 1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 jj.1.1)) (f.1 (f.2 jj.1.1)) ∨
           1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 jj.1.2)) (f.1 (f.2 jj.1.2))}
    have hBig_meas : ∀ n jj, MeasurableSet (Big n jj) := by
      intro n jj
      have hza : Measurable (fun f : D 1 ℝ × (Fin q → I) => f.2 jj.1.1) :=
        ((continuous_apply jj.1.1 : Continuous (fun z : Fin q → I => z jj.1.1)).measurable).comp measurable_snd
      have hzb : Measurable (fun f : D 1 ℝ × (Fin q → I) => f.2 jj.1.2) :=
        ((continuous_apply jj.1.2 : Continuous (fun z : Fin q → I => z jj.1.2)).measurable).comp measurable_snd
      have hlefta : Measurable (fun f : D 1 ℝ × (Fin q → I) =>
          Function.leftLim f.1 (f.2 jj.1.1)) :=
        measurable_unitLeftLim.comp (measurable_fst.prodMk hza)
      have hleftb : Measurable (fun f : D 1 ℝ × (Fin q → I) =>
          Function.leftLim f.1 (f.2 jj.1.2)) :=
        measurable_unitLeftLim.comp (measurable_fst.prodMk hzb)
      have hevala : Measurable (fun f : D 1 ℝ × (Fin q → I) => f.1 (f.2 jj.1.1)) :=
        measurable_eval₂.comp (measurable_fst.prodMk hza)
      have hevalb : Measurable (fun f : D 1 ℝ × (Fin q → I) => f.1 (f.2 jj.1.2)) :=
        measurable_eval₂.comp (measurable_fst.prodMk hzb)
      exact (measurableSet_lt measurable_const (hlefta.dist hevala)).union
        (measurableSet_lt measurable_const (hleftb.dist hevalb))
    have hBig_ae : ∀ n jj, ∀ᵐ f ∂(Q.prod (labelLimitTimeLaw q)),
        f ∉ Big n jj := by
      intro n jj
      apply (Measure.ae_prod_iff_ae_ae (hBig_meas n jj).compl).mpr
      refine Eventually.of_forall fun p => ?_
      let Jset : Set I := {t : I | 1 / ((n : ℝ) + 1) < dist (Function.leftLim p t) (p t)}
      have hJfin : Jset.Finite := finite_setOf_jump_gt p (by positivity)
      have hJzero : (volume : Measure I) Jset = 0 := hJfin.measure_zero volume
      have hpairAE : ∀ᵐ z : I × I ∂(volume : Measure (I × I)), z.1 ∉ Jset ∧ z.2 ∉ Jset := by
        have hmp1 : MeasurePreserving Prod.fst (volume : Measure (I × I)) (volume : Measure I) :=
          measurePreserving_fst
        have hmp2 : MeasurePreserving Prod.snd (volume : Measure (I × I)) (volume : Measure I) :=
          measurePreserving_snd
        exact (hmp1.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hJzero)).and
          (hmp2.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hJzero))
      have hzAE := (measurePreserving_eval_pair jj.2).quasiMeasurePreserving.ae hpairAE
      filter_upwards [hzAE] with z hz
      simpa [Big, Jset] using hz
    have hBig : ∀ᵐ f ∂(Q.prod (labelLimitTimeLaw q)),
        ∀ n jj, f ∉ Big n jj := by
      have hAll := ae_all_iff.mpr (fun nj : ℕ × labelOffDiag q => hBig_ae nj.1 nj.2)
      filter_upwards [hAll] with f hf n jj
      exact hf (n, jj)
    filter_upwards [hNoEq, hBig] with f hNoEq hBig
    rw [continuousAt_pi]
    intro jj
    let a : I := f.2 jj.1.1
    let b : I := f.2 jj.1.2
    have hcont_a : ContinuousAt f.1 a := by
      apply labelContinuousAt_of_leftLim_eq
      by_contra hne
      have hpos : 0 < dist (Function.leftLim f.1 a) (f.1 a) := dist_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_gt ((dist (Function.leftLim f.1 a) (f.1 a))⁻¹)
      have hden : (dist (Function.leftLim f.1 a) (f.1 a))⁻¹ < (n + 1 : ℝ) :=
        hn.trans (by norm_num)
      have hlt : 1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 a) (f.1 a) := by
        rw [div_lt_iff₀ (by positivity)]
        have hmul := mul_lt_mul_of_pos_left hden hpos
        field_simp at hmul ⊢
        nlinarith
      have hmem : f ∈ Big n jj := by
        change 1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 jj.1.1)) (f.1 (f.2 jj.1.1)) ∨
          1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 jj.1.2)) (f.1 (f.2 jj.1.2))
        exact Or.inl (by simpa [a] using hlt)
      exact hBig n jj hmem
    have hcont_b : ContinuousAt f.1 b := by
      apply labelContinuousAt_of_leftLim_eq
      by_contra hne
      have hpos : 0 < dist (Function.leftLim f.1 b) (f.1 b) := dist_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_gt ((dist (Function.leftLim f.1 b) (f.1 b))⁻¹)
      have hden : (dist (Function.leftLim f.1 b) (f.1 b))⁻¹ < (n + 1 : ℝ) :=
        hn.trans (by norm_num)
      have hlt : 1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 b) (f.1 b) := by
        rw [div_lt_iff₀ (by positivity)]
        have hmul := mul_lt_mul_of_pos_left hden hpos
        field_simp at hmul ⊢
        nlinarith
      have hmem : f ∈ Big n jj := by
        change 1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 jj.1.1)) (f.1 (f.2 jj.1.1)) ∨
          1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 jj.1.2)) (f.1 (f.2 jj.1.2))
        exact Or.inr (by simpa [b] using hlt)
      exact hBig n jj hmem
    have hmap : ContinuousAt (fun y : D 1 ℝ × (Fin q → I) => (y.1, (y.2 jj.1.1, y.2 jj.1.2))) f := by
      fun_prop
    have hcc : ContinuousAt (fun p : D 1 ℝ × (I × I) =>
        cutoffCode varCost (1 / 3) ε p.1 (min p.2.1 p.2.2) (max p.2.1 p.2.2))
        (f.1, (a, b)) :=
      continuousAt_cutoffCode_var (f := f.1) (s := a) (t := b) hcont_a hcont_b hε hNoEq (1 / 3 : ℝ)
    have hcomp := hcc.comp (f := fun y : D 1 ℝ × (Fin q → I) =>
      (y.1, (y.2 jj.1.1, y.2 jj.1.2))) (x := f) hmap
    simpa [G, Function.comp_def, pathCutoffCode, a, b] using hcomp
  have hG : ∀ᵐ f ∂(Q.prod (labelLimitTimeLaw q)),
      Tendsto (fun ε => G ε f) (𝓝[>] 0) (𝓝 (G₀ f)) := by
    have hNoNeg : ∀ᵐ f ∂(Q.prod (labelLimitTimeLaw q)),
        NoNegJump f.1 :=
      (measurePreserving_fst (μ := Q)
        (ν := labelLimitTimeLaw q)).quasiMeasurePreserving.ae hjump
    filter_upwards [hNoNeg] with f hf
    rw [tendsto_pi_nhds]
    intro jj
    let a : I := f.2 jj.1.1
    let b : I := f.2 jj.1.2
    have hst : a ≤ b ∨ b ≤ a := le_total a b
    have hlim := NoNegJump.tendsto_cutoffCode_var (f := f.1) (s := min a b) (t := max a b) hf
      min_le_max (1 / 3 : ℝ)
    simpa [G, G₀, pathCutoffCode, pathCode, a, b, min_eq_left, min_eq_right, max_eq_left, max_eq_right,
      hst] using hlim
  have hclose : ∀ jj : labelOffDiag q, ∀ l > 0, ∀ η > 0,
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ n in atTop,
        ((arrangedLaw (ν n)).prod (labelLimitTimeLaw q))
          {w | l < |C n w jj - G ε (F n w) jj|} ≤ ENNReal.ofReal η := by
    rintro jj l hl η hη
    obtain ⟨ε₀, hε₀, hbound⟩ := exists_eventually_measure_wordCode_one_sub_le
      (N := N) (r := r) (ν := ν) hr hsum hbdd (m := m) hl hη
    refine ⟨ε₀, hε₀, fun ε hε0 hεε => ?_⟩
    filter_upwards [hbound ε hε0 hεε] with n hn
    let T : (((Fin (N n) → ℕ) × Equiv.Perm (Fin (N n))) × (Fin q → I)) →
        (((Fin (N n) → ℕ) × Equiv.Perm (Fin (N n))) × (I × I)) := fun w =>
      (w.1, (w.2 jj.1.1, w.2 jj.1.2))
    have hT : MeasurePreserving T
        ((arrangedLaw (ν n)).prod (labelLimitTimeLaw q))
        ((arrangedLaw (ν n)).prod (volume : Measure (I × I))) :=
      (MeasurePreserving.id (arrangedLaw (ν n))).prod (measurePreserving_eval_pair jj.2)
    let S : Set (((Fin (N n) → ℕ) × Equiv.Perm (Fin (N n))) × (I × I)) :=
      {w | l < |wordCode (N n) (r n) (rotatedWord (m n) w.1) 1 w.2 -
        pathCutoffCode ε (wordPath (N n) (r n) (rotatedWord (m n) w.1)) 1 w.2|}
    have hpre : {w | l < |C n w jj - G ε (F n w) jj|} = T ⁻¹' S := by
      ext w
      simp [T, S, C, F, G]
    calc
      ((arrangedLaw (ν n)).prod (labelLimitTimeLaw q))
          {w | l < |C n w jj - G ε (F n w) jj|}
          = ((arrangedLaw (ν n)).prod (labelLimitTimeLaw q)) (T ⁻¹' S) := by rw [hpre]
      _ ≤ (((arrangedLaw (ν n)).prod (labelLimitTimeLaw q)).map T) S :=
        Measure.le_map_apply hT.measurable.aemeasurable S
      _ = ((arrangedLaw (ν n)).prod (volume : Measure (I × I))) S := by rw [hT.map_eq]
      _ ≤ ENNReal.ofReal η := hn
  have hcut := tendstoInDistribution_of_cutoff
    (E := D 1 ℝ × (Fin q → I))
    (J := labelOffDiag q)
    (Ω := fun j => ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I))
    (μ := fun j => (arrangedLaw (ν j)).prod (labelLimitTimeLaw q))
    (Q := Q.prod (labelLimitTimeLaw q))
    (F := F) (C := C) (G := G) (G₀ := G₀) (S := Sjump)
    hS_countable hF hC hGm hGc hG hclose
  let assemble : ((D 1 ℝ × (Fin q → I)) × (labelOffDiag q → ℝ)) →
      D 1 ℝ × (Fin q → I) × (labelOffDiag q → ℝ) := fun x =>
    (x.1.1, x.1.2, x.2)
  have hassemble : Continuous assemble := by
    refine Continuous.prodMk (continuous_fst.comp continuous_fst) ?_
    exact Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd
  have hfin := hcut.continuous_comp hassemble
  simpa [assemble, F, C, G, G₀, Function.comp_def] using hfin

/-- Joint convergence of the path and of its variance codes at the pairs of a family of independent uniform times. -/
theorem tendstoInDistribution_wordCode_one_family
    (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q] (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q) (q : ℕ) :
    TendstoInDistribution
      (fun j (w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I)) =>
        (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2,
          fun ab : labelOffDiag q =>
            wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 (w.2 ab.1.1, w.2 ab.1.2))) atTop
      (fun w : D 1 ℝ × (Fin q → I) =>
        (w.1, w.2, fun ab : labelOffDiag q => pathCode w.1 1 (w.2 ab.1.1, w.2 ab.1.2)))
      (fun j => (arrangedLaw (ν j)).prod (labelLimitTimeLaw q))
      (Q.prod (labelLimitTimeLaw q)) := by
  classical
  let r' : ℕ → ℝ := fun j => max (r j) 1
  have hr'tend : Tendsto r' atTop atTop :=
    tendsto_atTop_mono (fun j => le_max_left _ _) hr
  have hr'pos : ∀ j, 0 < r' j := fun j =>
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have heqr : ∀ᶠ j in atTop, r' j = r j := by
    filter_upwards [hr.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    exact max_eq_left hj
  have hbdd' : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r' j) ω u|} ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨A, hA⟩ := hbdd η hη
    refine ⟨A, ?_⟩
    filter_upwards [hA, heqr] with j hj hjr
    rwa [hjr]
  have hpath' : TendstoInDistribution (fun j ω => wordPath (N j) (r' j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q := by
    refine ⟨fun j => (measurable_of_countable _).aemeasurable, hpath.aemeasurable_limit, ?_⟩
    refine hpath.tendsto.congr' ?_
    filter_upwards [heqr] with j hj
    apply Subtype.ext
    simp [hj]
  have hmain := tendstoInDistribution_wordCode_one_family_pos (N := N) (ν := ν) hr'tend hr'pos
    hsum hbdd' m hjump hpath' q
  refine ⟨?_, hmain.aemeasurable_limit, ?_⟩
  · intro j
    have hmeas : Measurable
        (fun w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I) =>
          (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2,
            fun ab : labelOffDiag q =>
              wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 (w.2 ab.1.1, w.2 ab.1.2))) := by
      have hpath_meas : Measurable
          (fun w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I) =>
            wordPath (N j) (r j) (rotatedWord (m j) w.1)) :=
        (measurable_of_countable (fun ω : (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j)) =>
          wordPath (N j) (r j) (rotatedWord (m j) ω))).comp measurable_fst
      have htimes : Measurable
          (fun w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I) => w.2) :=
        measurable_snd
      have hcode : Measurable
          (fun w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I) =>
            fun ab : labelOffDiag q =>
              wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 (w.2 ab.1.1, w.2 ab.1.2)) := by
        rw [measurable_pi_iff]
        intro ab
        apply measurable_from_prod_countable_right
        intro x
        have hcomp : Measurable (fun V : Fin q → I => (V ab.1.1, V ab.1.2)) :=
          (measurable_pi_apply ab.1.1).prodMk (measurable_pi_apply ab.1.2)
        exact (labelMeasurable_wordCode_fixed (N j) (r j) (rotatedWord (m j) x) 1).comp hcomp
      exact hpath_meas.prodMk (htimes.prodMk hcode)
    exact hmeas.aemeasurable
  · refine hmain.tendsto.congr' ?_
    filter_upwards [heqr] with j hj
    apply Subtype.ext
    simp [hj]


private lemma labelPathInf_self_I (f : D 1 ℝ) (t : I) : pathInf f t t = f t := by
  unfold pathInf
  have himg : f '' Icc t t = {f t} := by
    rw [Icc_self]
    ext y
    simp
  rw [himg, csInf_singleton]

private lemma labelResidual_nonneg_I {f : D 1 ℝ} (hf : NoNegJump f) (r t : I) :
    0 ≤ residual f r t := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · exact sub_nonneg.mpr hprec.2
    · subst r
      rw [labelPathInf_self_I]
      exact sub_nonneg.mpr (hf t)
  · exact le_rfl

private lemma labelContinuousPart_zero_I (f : D 1 ℝ) : continuousPart f 0 = 0 := by
  unfold continuousPart
  have hIic : Iic (0 : I) = {(0 : I)} := by
    ext x
    constructor
    · intro hx
      exact le_antisymm hx bot_le
    · intro hx
      rw [mem_singleton_iff] at hx
      subst hx
      exact le_rfl
  have himg : (fun s : I => pathInf f s 0) '' Iic (0 : I) = {f 0} := by
    rw [hIic, Set.image_singleton, labelPathInf_self_I]
  rw [himg, measureReal_def, measure_singleton]
  simp

private lemma labelResidual_zero_right_I {f : D 1 ℝ} (hf : NoNegJump f) (r : I) :
    residual f r 0 = 0 := by
  have hsum := NoNegJump.continuousPart_add_tsum_residual hf 0
  have hrhs : f 0 - pathInf f 0 0 = 0 := by rw [labelPathInf_self_I, sub_self]
  have hCnonneg : 0 ≤ continuousPart f 0 := measureReal_nonneg
  have hRsum_nonneg : 0 ≤ ∑' s : I, residual f s 0 :=
    tsum_nonneg fun s => labelResidual_nonneg_I hf s 0
  have hzero : continuousPart f 0 + ∑' s : I, residual f s 0 = 0 := by
    rw [hsum, hrhs]
  have hRsum0 : ∑' s : I, residual f s 0 = 0 := by linarith
  have hle : residual f r 0 ≤ ∑' s : I, residual f s 0 :=
    (NoNegJump.summable_residual hf 0).le_tsum r
      (fun s _ => labelResidual_nonneg_I hf s 0)
  have hnonneg := labelResidual_nonneg_I hf r 0
  linarith

private lemma labelCovariance_zero_left_I {f : D 1 ℝ} (hf : NoNegJump f) (a : ℝ) (t : I) :
    labelCovariance a f 0 t = 0 := by
  have hC0 := labelContinuousPart_zero_I f
  have hres0 := labelResidual_zero_right_I hf
  have hbdd : BddBelow (continuousPart f '' uIcc (0 : I) t) := ⟨0, by
    rintro y ⟨q, _, rfl⟩
    exact measureReal_nonneg⟩
  have hsInf : sInf (continuousPart f '' uIcc (0 : I) t) = 0 := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨0, Set.left_mem_uIcc, hC0⟩
    · refine le_csInf ⟨continuousPart f 0, 0, Set.left_mem_uIcc, rfl⟩ ?_
      rintro y ⟨q, _, rfl⟩
      exact measureReal_nonneg
  have hterm : ∀ r : I, min (residual f r 0) (residual f r t) -
      residual f r 0 * residual f r t / (f r - Function.leftLim f r) = 0 := by
    intro r
    have hmin : min (residual f r 0) (residual f r t) = 0 := by
      rw [hres0 r, min_eq_left (labelResidual_nonneg_I hf r t)]
    rw [hmin, hres0 r]
    simp
  have htsum : (∑' r : I, (min (residual f r 0) (residual f r t) -
      residual f r 0 * residual f r t / (f r - Function.leftLim f r))) = 0 := by
    rw [tsum_congr hterm, tsum_zero]
  unfold labelCovariance
  rw [hsInf, htsum]
  ring

private lemma labelContinuousPartDist_comm (f : D 1 ℝ) (s t : I) :
    continuousPartDist f s t = continuousPartDist f t s := by
  unfold continuousPartDist
  rw [uIcc_comm s t]
  ring

private lemma pathLabelVar_comm' (a : ℝ) (f : D 1 ℝ) (s t : I) :
    pathLabelVar a f s t = pathLabelVar a f t s := by
  unfold pathLabelVar
  have hterm : ∀ r : I,
      |residual f r s - residual f r t| -
        |residual f r s - residual f r t| ^ 2 / (f r - Function.leftLim f r) =
      |residual f r t - residual f r s| -
        |residual f r t - residual f r s| ^ 2 / (f r - Function.leftLim f r) := by
    intro r
    rw [abs_sub_comm (residual f r s) (residual f r t)]
  rw [tsum_congr hterm, labelContinuousPartDist_comm f s t]

private lemma pathLabelVar_min_max_eq' (a : ℝ) (f : D 1 ℝ) (s t : I) :
    pathLabelVar a f (min s t) (max s t) = pathLabelVar a f s t := by
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst]
  · rw [min_eq_right hts, max_eq_left hts, pathLabelVar_comm' a f s t]

private lemma sum_covariance_eq_pathLabelVar {f : D 1 ℝ} (hf : NoNegJump f)
    {q : ℕ} (u : Fin q → ℝ) (hu : ∑ a, u a = 0) (V : Fin q → I) :
    -(1 / 2) * (∑ a : Fin q, ∑ b : Fin q, u a * u b * labelCovariance (1 / 3) f (V a) (V b)) =
      (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
        pathLabelVar (1 / 3) f (min (V a) (V b)) (max (V a) (V b)) := by
  have hterm : ∀ a b : Fin q,
      u a * u b * labelCovariance (1 / 3) f (V a) (V b) =
        (1 / 2) * (u a * u b * labelCovariance (1 / 3) f (V a) (V a)) +
        (1 / 2) * (u a * u b * labelCovariance (1 / 3) f (V b) (V b)) -
        (1 / 2) * (u a * u b * pathLabelVar (1 / 3) f (V a) (V b)) := by
    intro a b
    have h := NoNegJump.labelCovariance_increment hf (1 / 3) (V a) (V b)
    have hCov : labelCovariance (1 / 3) f (V a) (V b) =
        (labelCovariance (1 / 3) f (V a) (V a) + labelCovariance (1 / 3) f (V b) (V b) -
          pathLabelVar (1 / 3) f (V a) (V b)) / 2 := by linarith
    rw [hCov]
    ring
  have hdiag_a : (∑ a : Fin q, ∑ b : Fin q, u a * u b *
      labelCovariance (1 / 3) f (V a) (V a)) = 0 := by
    rw [Finset.sum_comm]
    calc
      (∑ b : Fin q, ∑ a : Fin q, u a * u b * labelCovariance (1 / 3) f (V a) (V a))
          = ∑ b : Fin q, u b * (∑ a : Fin q, u a * labelCovariance (1 / 3) f (V a) (V a)) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              ring
      _ = (∑ b : Fin q, u b) * (∑ a : Fin q, u a * labelCovariance (1 / 3) f (V a) (V a)) := by
              rw [Finset.sum_mul]
      _ = 0 := by rw [hu, zero_mul]
  have hdiag_b : (∑ a : Fin q, ∑ b : Fin q, u a * u b *
      labelCovariance (1 / 3) f (V b) (V b)) = 0 := by
    calc
      (∑ a : Fin q, ∑ b : Fin q, u a * u b * labelCovariance (1 / 3) f (V b) (V b))
          = ∑ a : Fin q, u a * (∑ b : Fin q, u b * labelCovariance (1 / 3) f (V b) (V b)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              ring
      _ = (∑ a : Fin q, u a) * (∑ b : Fin q, u b * labelCovariance (1 / 3) f (V b) (V b)) := by
              rw [Finset.sum_mul]
      _ = 0 := by rw [hu, zero_mul]
  have hpath_eq : (∑ a : Fin q, ∑ b : Fin q, u a * u b * pathLabelVar (1 / 3) f (V a) (V b)) =
      ∑ a : Fin q, ∑ b : Fin q, u a * u b *
        pathLabelVar (1 / 3) f (min (V a) (V b)) (max (V a) (V b)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [pathLabelVar_min_max_eq']
  have hsum_cov : (∑ a : Fin q, ∑ b : Fin q, u a * u b *
      labelCovariance (1 / 3) f (V a) (V b)) =
      (∑ a : Fin q, ∑ b : Fin q, (1 / 2) * (u a * u b * labelCovariance (1 / 3) f (V a) (V a))) +
      (∑ a : Fin q, ∑ b : Fin q, (1 / 2) * (u a * u b * labelCovariance (1 / 3) f (V b) (V b))) -
      (∑ a : Fin q, ∑ b : Fin q, (1 / 2) * (u a * u b * pathLabelVar (1 / 3) f (V a) (V b))) := by
    calc
      (∑ a : Fin q, ∑ b : Fin q, u a * u b * labelCovariance (1 / 3) f (V a) (V b))
          = ∑ a : Fin q, ∑ b : Fin q,
              ((1 / 2) * (u a * u b * labelCovariance (1 / 3) f (V a) (V a)) +
               (1 / 2) * (u a * u b * labelCovariance (1 / 3) f (V b) (V b)) -
               (1 / 2) * (u a * u b * pathLabelVar (1 / 3) f (V a) (V b))) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
      _ = _ := by
              simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hhalf_a : (∑ a : Fin q, ∑ b : Fin q, (1 / 2) * (u a * u b * labelCovariance (1 / 3) f (V a) (V a))) =
      (1 / 2) * (∑ a : Fin q, ∑ b : Fin q, u a * u b * labelCovariance (1 / 3) f (V a) (V a)) := by
    simp_rw [← Finset.mul_sum]
  have hhalf_b : (∑ a : Fin q, ∑ b : Fin q, (1 / 2) * (u a * u b * labelCovariance (1 / 3) f (V b) (V b))) =
      (1 / 2) * (∑ a : Fin q, ∑ b : Fin q, u a * u b * labelCovariance (1 / 3) f (V b) (V b)) := by
    simp_rw [← Finset.mul_sum]
  have hhalf_p : (∑ a : Fin q, ∑ b : Fin q, (1 / 2) * (u a * u b * pathLabelVar (1 / 3) f (V a) (V b))) =
      (1 / 2) * (∑ a : Fin q, ∑ b : Fin q, u a * u b * pathLabelVar (1 / 3) f (V a) (V b)) := by
    simp_rw [← Finset.mul_sum]
  rw [hsum_cov, hhalf_a, hhalf_b, hhalf_p, hdiag_a, hdiag_b, hpath_eq]
  ring

private lemma labelSumImageKernel {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (w : α → ℝ) (K : β → β → ℝ) :
    (∑ s ∈ S.image f, ∑ t ∈ S.image f,
      (∑ i ∈ S, if f i = s then w i else 0) *
      (∑ j ∈ S, if f j = t then w j else 0) * K s t) =
    ∑ i ∈ S, ∑ j ∈ S, w i * w j * K (f i) (f j) := by
  classical
  let T : Finset β := S.image f
  let w' : β → ℝ := fun s => ∑ i ∈ S, if f i = s then w i else 0
  have hsum_ite : ∀ g : β → ℝ, ∑ s ∈ T, w' s * g s = ∑ i ∈ S, w i * g (f i) := by
    intro g
    calc
      ∑ s ∈ T, w' s * g s
          = ∑ s ∈ T, ∑ i ∈ S, (if f i = s then w i else 0) * g s := by
              refine Finset.sum_congr rfl ?_
              intro s _
              simp only [w', Finset.sum_mul]
      _ = ∑ i ∈ S, ∑ s ∈ T, (if f i = s then w i else 0) * g s := Finset.sum_comm
      _ = ∑ i ∈ S, w i * g (f i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              have hmem : f i ∈ T := Finset.mem_image_of_mem f hi
              rw [Finset.sum_eq_single (f i)]
              · simp
              · intro s _ hsf
                have hne : f i ≠ s := fun h => hsf h.symm
                simp [hne]
              · intro hnot
                exact (hnot hmem).elim
  change ∑ s ∈ T, ∑ t ∈ T, w' s * w' t * K s t = _
  calc
    ∑ s ∈ T, ∑ t ∈ T, w' s * w' t * K s t
        = ∑ s ∈ T, w' s * (∑ t ∈ T, w' t * K s t) := by
            refine Finset.sum_congr rfl ?_
            intro s _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro t _
            ring
    _ = ∑ s ∈ T, w' s * (∑ j ∈ S, w j * K s (f j)) := by
            refine Finset.sum_congr rfl ?_
            intro s _
            rw [hsum_ite (fun t => K s t)]
    _ = ∑ i ∈ S, w i * (∑ j ∈ S, w j * K (f i) (f j)) := by
            rw [hsum_ite (fun s => ∑ j ∈ S, w j * K s (f j))]
    _ = ∑ i ∈ S, ∑ j ∈ S, w i * w j * K (f i) (f j) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro j _
            ring

private lemma pathLabelVar_quadForm_le_zero {f : D 1 ℝ} (hf : NoNegJump f)
    {q : ℕ} (u : Fin q → ℝ) (hu : ∑ a, u a = 0) (V : Fin q → I) :
    (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
      pathLabelVar (1 / 3) f (min (V a) (V b)) (max (V a) (V b)) ≤ 0 := by
  have hsum_cov_nonneg : 0 ≤ ∑ a : Fin q, ∑ b : Fin q, u a * u b *
      labelCovariance (1 / 3) f (V a) (V b) := by
    let S : Finset I := Finset.univ.image V
    let w : I → ℝ := fun t => ∑ a : Fin q, if V a = t then u a else 0
    have hgroup := labelSumImageKernel (Finset.univ : Finset (Fin q)) V u
      (fun s t => labelCovariance (1 / 3) f s t)
    rw [← hgroup]
    exact NoNegJump.sum_labelCovariance_nonneg hf (by norm_num) S w
  have h := sum_covariance_eq_pathLabelVar hf u hu V
  linarith

private lemma gaussian_cexp_linear {f : D 1 ℝ} (hf : NoNegJump f)
    {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ)
    (hmean : ∀ t, ∫ z, z t ∂μ = 0)
    (hcov : ∀ s t, ∫ z, z s * z t ∂μ = labelCovariance (1 / 3) f s t)
    {q : ℕ} (u : Fin q → ℝ) (hu : ∑ a, u a = 0) (V : Fin q → I) :
    ∫ z, Complex.exp (((∑ a, u a * z (V a) : ℝ) : ℂ) * Complex.I) ∂μ =
      Complex.exp (((1 / 4) * ∑ a, ∑ b, u a * u b *
        pathLabelVar (1 / 3) f (min (V a) (V b)) (max (V a) (V b)) : ℝ) : ℂ) := by
  classical
  let J : Finset I := Finset.univ.image V
  have hVmem : ∀ a : Fin q, V a ∈ J := fun a => Finset.mem_image_of_mem V (Finset.mem_univ a)
  let ℓ : (J → ℝ) →L[ℝ] ℝ :=
    ∑ a : Fin q, u a • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) ⟨V a, hVmem a⟩)
  let X : C(I, ℝ) → ℝ := fun z => ℓ (J.restrict (fun t : I => z t))
  have hX_eq : ∀ z : C(I, ℝ), X z = ∑ a : Fin q, u a * z (V a) := by
    intro z
    change (∑ a : Fin q, u a • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ)
      ⟨V a, hVmem a⟩)) (J.restrict (fun t : I => z t)) = _
    simp [Finset.restrict_def]
  have hX_gauss : HasGaussianLaw X μ := by
    have hJ := hGP.hasGaussianLaw J
    exact hJ.map ℓ
  have hX2 : MemLp X 2 μ := hX_gauss.memLp_two
  have hXint : Integrable X μ := hX2.integrable one_le_two
  have hmeanX : ∫ z, X z ∂μ = 0 := by
    simp_rw [hX_eq]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [integral_const_mul, hmean (V a), mul_zero]
    · intro a _
      exact (hGP.hasGaussianLaw_eval (V a)).integrable.const_mul (u a)
  have hvar : Var[X; μ] = ∑ a : Fin q, ∑ b : Fin q, u a * u b *
      labelCovariance (1 / 3) f (V a) (V b) := by
    rw [variance_eq_sub hX2, hmeanX]
    simp
    have hsq : (fun z : C(I, ℝ) => X z ^ 2) =
        fun z => ∑ a : Fin q, ∑ b : Fin q, u a * u b * (z (V a) * z (V b)) := by
      funext z
      rw [hX_eq z, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hsq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_const_mul, hcov (V a) (V b)]
        simp only [one_div]
      · intro b _
        exact ((hGP.hasGaussianLaw_eval (V a)).memLp_two.integrable_mul
          (hGP.hasGaussianLaw_eval (V b)).memLp_two).const_mul (u a * u b)
    · intro a _
      exact integrable_finsetSum Finset.univ fun b _ =>
        ((hGP.hasGaussianLaw_eval (V a)).memLp_two.integrable_mul
          (hGP.hasGaussianLaw_eval (V b)).memLp_two).const_mul (u a * u b)
  have hhexp : (-Var[X; μ] / 2) =
      (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
        pathLabelVar (1 / 3) f (min (V a) (V b)) (max (V a) (V b)) := by
    rw [hvar]
    have h := sum_covariance_eq_pathLabelVar hf u hu V
    linarith
  have hchar_int : ∫ z, Complex.exp (((∑ a, u a * z (V a) : ℝ) : ℂ) * Complex.I) ∂μ =
      charFunDual (μ.map X) (ContinuousLinearMap.id ℝ ℝ) := by
    rw [charFunDual_apply]
    rw [integral_map hX_gauss.aemeasurable (by fun_prop)]
    congr 1
    funext z
    simp [hX_eq z]
  calc
    ∫ z, Complex.exp (((∑ a, u a * z (V a) : ℝ) : ℂ) * Complex.I) ∂μ
        = charFunDual (μ.map X) (ContinuousLinearMap.id ℝ ℝ) := hchar_int
    _ = Complex.exp ((-Var[X; μ] / 2 : ℝ) : ℂ) := by
        have hcomp : (ContinuousLinearMap.id ℝ ℝ) ∘ X = X := rfl
        rw [hX_gauss.charFunDual_map_eq (ContinuousLinearMap.id ℝ ℝ), hcomp, hmeanX]
        congr 1
        push_cast
        ring
    _ = Complex.exp (((1 / 4) * ∑ a, ∑ b, u a * u b *
          pathLabelVar (1 / 3) f (min (V a) (V b)) (max (V a) (V b)) : ℝ) : ℂ) := by
        rw [hhexp]

/-- The limiting labels vanish at `0`. -/
lemma IsLabelledLaw.ae_eval_zero_eq_zero {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure L]
    (hL : IsLabelledLaw (1 / 3) Q L) (hjump : ∀ᵐ f ∂Q, NoNegJump f) :
    ∀ᵐ p ∂L, p.2 0 = 0 := by
  rcases hL with ⟨κ, hκmarkov, hL_eq, hκprop⟩
  have labelLimitMarkovKernel : IsMarkovKernel κ := hκmarkov
  have heval : Measurable (fun z : C(I, ℝ) => z (0 : I)) := ContinuousMap.measurable_eval 0
  have hmeas' : MeasurableSet {z : C(I, ℝ) | z 0 ≠ 0} :=
    ((measurableSet_singleton (0 : ℝ)).compl).preimage heval
  have hzero_Q : ∀ᵐ f ∂Q, κ f {z : C(I, ℝ) | z 0 ≠ 0} = 0 := by
    filter_upwards [hκprop, hjump] with f hf hfno
    have hcov00 : ∫ z, z 0 * z 0 ∂κ f = labelCovariance (1 / 3) f 0 0 := hf.2.2 0 0
    have hcov00zero : labelCovariance (1 / 3) f 0 0 = 0 :=
      labelCovariance_zero_left_I hfno (1 / 3) 0
    have hmem : MemLp (fun z : C(I, ℝ) => z 0) 2 (κ f) :=
      (hf.1.hasGaussianLaw_eval (0 : I)).memLp_two
    have hint : Integrable (fun z : C(I, ℝ) => (z 0) ^ 2) (κ f) := by
      simpa [sq] using hmem.integrable_sq
    have hzero_int : ∫ z, (z 0) ^ 2 ∂κ f = 0 := by
      have h : ∫ z, (z 0) ^ 2 ∂κ f = ∫ z, z 0 * z 0 ∂κ f := by
        congr 1; funext z; ring
      rw [h, hcov00, hcov00zero]
    have hnonneg : (0 : C(I, ℝ) → ℝ) ≤ᵐ[κ f] fun z => (z 0) ^ 2 :=
      Eventually.of_forall fun z => sq_nonneg (z 0)
    have hsq_ae : (fun z : C(I, ℝ) => (z 0) ^ 2) =ᵐ[κ f] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (f := fun z : C(I, ℝ) => (z 0) ^ 2) hnonneg hint).mp
        hzero_int
    have hne : ∀ᵐ z ∂κ f, ¬ z 0 ≠ 0 := by
      filter_upwards [hsq_ae] with z hz hne
      have hpos : (0 : ℝ) < (z 0) ^ 2 := sq_pos_of_ne_zero hne
      rw [Pi.zero_apply] at hz
      linarith
    exact measure_eq_zero_iff_ae_notMem.mpr (by
      filter_upwards [hne] with z hz
      simpa using hz)
  -- finish via hL_eq
  have hmeasL : MeasurableSet {p : D 1 ℝ × C(I, ℝ) | p.2 0 ≠ 0} :=
    hmeas'.preimage measurable_snd
  have hLzero : L {p : D 1 ℝ × C(I, ℝ) | p.2 0 ≠ 0} = 0 := by
    rw [hL_eq, Measure.compProd_apply hmeasL]
    have hpre : ∀ f : D 1 ℝ, Prod.mk f ⁻¹' {p : D 1 ℝ × C(I, ℝ) | p.2 0 ≠ 0} =
        {z : C(I, ℝ) | z 0 ≠ 0} := by
      intro f
      ext z
      simp
    simp_rw [hpre]
    exact (lintegral_eq_zero_iff' (Kernel.measurable_coe κ hmeas').aemeasurable).mpr hzero_Q
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hLzero] with p hp
  simpa using hp



private lemma pathLabelVar_self' (a : ℝ) (f : D 1 ℝ) (s : I) : pathLabelVar a f s s = 0 := by
  unfold pathLabelVar
  have hterm : ∀ r : I,
      |residual f r s - residual f r s| -
        |residual f r s - residual f r s| ^ 2 / (f r - Function.leftLim f r) = 0 := by
    intro r
    simp
  rw [tsum_congr hterm, tsum_zero]
  have himg : continuousPart f '' uIcc s s = {continuousPart f s} := by
    rw [uIcc_self]
    ext y
    simp
  unfold continuousPartDist
  rw [himg, csInf_singleton]
  ring

private lemma integrable_of_norm_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → E}
    (hmeas : AEStronglyMeasurable f μ) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) : Integrable f μ :=
  Integrable.of_bound hmeas M (Eventually.of_forall hM)

private lemma integrable_of_norm_le_ae {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → E}
    (hmeas : AEStronglyMeasurable f μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖f x‖ ≤ M) : Integrable f μ :=
  Integrable.of_bound hmeas M hM

private lemma norm_exp_I_mul_real_le_one (x : ℝ) : ‖Complex.exp (((x : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
  rw [Complex.norm_exp_ofReal_mul_I]


private lemma labelAbsBridgeValueLe {k : ℕ} (b : BGW.RandomMaps.LabelBridge k)
    (j : Fin (k + 1)) : |b.value j| ≤ (k : ℤ) := by
  have lower : ∀ j : Fin (k + 1), -(j.1 : ℤ) ≤ b.value j := by
    intro j
    induction j using Fin.induction with
    | zero => simp [b.start]
    | succ j ih =>
      have h := b.step j
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  have upper : ∀ j : Fin (k + 1), b.value j ≤ (k : ℤ) - j.1 := by
    intro j
    induction j using Fin.reverseInduction with
    | last => simp [b.finish]
    | cast j ih =>
      have h := b.step j
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  have hlow := lower j
  have hup := upper j
  have hj : 0 ≤ (j.1 : ℤ) := Int.natCast_nonneg j.1
  exact abs_le.mpr ⟨by omega, by omega⟩

private lemma labelIntegralUniformOnEqSum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∫ x, f x ∂ProbabilityTheory.uniformOn Set.univ = (∑ x, f x) / (Fintype.card α : ℝ) := by
  have hmeas : ProbabilityTheory.uniformOn (Set.univ : Set α) =
      (((Fintype.card α : ℕ) : ENNReal)⁻¹) • MeasureTheory.Measure.count := by
    ext s hs
    simp [ProbabilityTheory.uniformOn_univ, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hmeas, MeasureTheory.integral_smul_measure, MeasureTheory.integral_count]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [div_eq_mul_inv, mul_comm]

private noncomputable def labelBridgeStep (k : ℕ → ℕ) (s t i : ℕ)
    (b : BGW.RandomMaps.LabelBridge (k i)) : ℝ :=
  (b.value ⟨k i - wordResidual k i t, by
    have h := wordResidual_le k i t
    omega⟩ : ℝ) -
  (b.value ⟨k i - wordResidual k i s, by
    have h := wordResidual_le k i s
    omega⟩ : ℝ)

private lemma labelWordLabel_sub_eq_sum_bridgeStep (k : ℕ → ℕ)
    (β : ∀ i, BGW.RandomMaps.LabelBridge (k i)) {s t : ℕ} (hst : s ≤ t) :
    ((wordLabel k β t : ℝ) - (wordLabel k β s : ℝ)) =
      ∑ i ∈ Finset.range t, labelBridgeStep k s t i (β i) := by
  let fT : ℕ → ℝ := fun i => ((β i).value ⟨k i - wordResidual k i t, by
    have h := wordResidual_le k i t
    omega⟩ : ℝ)
  let fS : ℕ → ℝ := fun i => ((β i).value ⟨k i - wordResidual k i s, by
    have h := wordResidual_le k i s
    omega⟩ : ℝ)
  have hwordT : (wordLabel k β t : ℝ) = ∑ i ∈ Finset.range t, fT i := by
    unfold wordLabel
    push_cast
    rfl
  have hwordS : (wordLabel k β s : ℝ) = ∑ i ∈ Finset.range s, fS i := by
    unfold wordLabel
    push_cast
    rfl
  have hfS0 : ∀ i ∈ Finset.Ico s t, fS i = 0 := by
    intro i hi
    have hsi : s ≤ i := (Finset.mem_Ico.mp hi).1
    have hres : wordResidual k i s = 0 := by
      rw [wordResidual, ite_eq_right (not_lt.mpr hsi)]
    have hidx : (⟨k i - wordResidual k i s, by
        have h := wordResidual_le k i s
        omega⟩ : Fin (k i + 1)) = Fin.last (k i) := by
      ext
      simp [hres]
    dsimp [fS]
    rw [hidx]
    simp [(β i).finish]
  have hterm : ∀ i ∈ Finset.range t, fT i - fS i = labelBridgeStep k s t i (β i) := by
    intro i hi
    rfl
  rw [hwordT, hwordS]
  calc
    (∑ i ∈ Finset.range t, fT i) - (∑ i ∈ Finset.range s, fS i)
        = ((∑ i ∈ Finset.range s, fT i) + (∑ i ∈ Finset.Ico s t, fT i)) -
            ∑ i ∈ Finset.range s, fS i := by
          rw [← Finset.sum_range_add_sum_Ico (fun i => fT i) hst]
    _ = (∑ i ∈ Finset.range s, (fT i - fS i)) + ∑ i ∈ Finset.Ico s t, fT i := by
          rw [Finset.sum_sub_distrib]
          ring
    _ = (∑ i ∈ Finset.range s, (fT i - fS i)) + ∑ i ∈ Finset.Ico s t, (fT i - fS i) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          rw [hfS0 i hi, sub_zero]
    _ = ∑ i ∈ Finset.range t, (fT i - fS i) :=
          Finset.sum_range_add_sum_Ico (fun i => fT i - fS i) hst
    _ = ∑ i ∈ Finset.range t, labelBridgeStep k s t i (β i) := by
          exact Finset.sum_congr rfl hterm

private lemma labelIntegralBridgeStepEqZero (k : ℕ → ℕ) (s t i : ℕ) :
    ∫ b : BGW.RandomMaps.LabelBridge (k i), labelBridgeStep k s t i b
      ∂ProbabilityTheory.uniformOn Set.univ = 0 := by
  rw [labelIntegralUniformOnEqSum]
  have hsum := sum_labelBridge_increment (k := k i)
    (i := ⟨k i - wordResidual k i s, by
      have h := wordResidual_le k i s
      omega⟩)
    (j := ⟨k i - wordResidual k i t, by
      have h := wordResidual_le k i t
      omega⟩)
  have hsum' : (∑ b : BGW.RandomMaps.LabelBridge (k i), labelBridgeStep k s t i b) = 0 := by
    simpa [labelBridgeStep] using hsum
  rw [hsum']
  simp

private lemma labelAbsBridgeStepLe (k : ℕ → ℕ) (s t i : ℕ)
    (b : BGW.RandomMaps.LabelBridge (k i)) :
    |labelBridgeStep k s t i b| ≤ 2 * (k i : ℝ) := by
  unfold labelBridgeStep
  have h1 := labelAbsBridgeValueLe b ⟨k i - wordResidual k i t, by
    have h := wordResidual_le k i t; omega⟩
  have h2 := labelAbsBridgeValueLe b ⟨k i - wordResidual k i s, by
    have h := wordResidual_le k i s; omega⟩
  have h1' : |(b.value ⟨k i - wordResidual k i t, by
      have h := wordResidual_le k i t; omega⟩ : ℝ)| ≤ (k i : ℝ) := by
    exact_mod_cast h1
  have h2' : |(b.value ⟨k i - wordResidual k i s, by
      have h := wordResidual_le k i s; omega⟩ : ℝ)| ≤ (k i : ℝ) := by
    exact_mod_cast h2
  calc
    |(b.value ⟨k i - wordResidual k i t, by
      have h := wordResidual_le k i t; omega⟩ : ℝ) -
      (b.value ⟨k i - wordResidual k i s, by
      have h := wordResidual_le k i s; omega⟩ : ℝ)|
        ≤ _ + _ := abs_sub _ _
    _ ≤ (k i : ℝ) + (k i : ℝ) := add_le_add h1' h2'
    _ = 2 * (k i : ℝ) := by ring

private noncomputable def labelBridgePiMeasure (k : ℕ → ℕ) :
    Measure (∀ i, BGW.RandomMaps.LabelBridge (k i)) :=
  Measure.infinitePi fun i =>
    (ProbabilityTheory.uniformOn Set.univ : Measure (BGW.RandomMaps.LabelBridge (k i)))

private noncomputable instance labelBridgePiMeasureProbability (k : ℕ → ℕ) :
    IsProbabilityMeasure (labelBridgePiMeasure k) := by
  unfold labelBridgePiMeasure
  infer_instance

private lemma measurable_labelLaw_eval (u : ℕ) :
    Measurable (fun z : ℕ → ℤ => (z u : ℝ)) :=
  (measurable_of_countable (f := fun x : ℤ => (x : ℝ))).comp (measurable_pi_apply u)

private lemma measurableSet_labelLaw_eval_abs_le (u : ℕ) (C : ℝ) :
    MeasurableSet {z : ℕ → ℤ | |(z u : ℝ)| ≤ C} :=
  measurableSet_le (continuous_abs.measurable.comp (measurable_labelLaw_eval u)) measurable_const

private lemma labelIntegralLabelLaw (k : ℕ → ℕ) {f : (ℕ → ℤ) → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂labelLaw k =
      ∫ β, f (fun b => wordLabel k β b) ∂labelBridgePiMeasure k := by
  rw [labelLaw, labelBridgePiMeasure]
  exact MeasureTheory.integral_map (measurable_wordLabel k).aemeasurable hf.aestronglyMeasurable

private lemma abs_wordLabel_le (k : ℕ → ℕ) (β : ∀ i, BGW.RandomMaps.LabelBridge (k i))
    (b : ℕ) : |(wordLabel k β b : ℝ)| ≤ ∑ i ∈ Finset.range b, (k i : ℝ) := by
  have hcast : (wordLabel k β b : ℝ) = ∑ i ∈ Finset.range b,
      ((β i).value ⟨k i - wordResidual k i b, by
        have h := wordResidual_le k i b; omega⟩ : ℝ) := by
    unfold wordLabel
    push_cast
    rfl
  rw [hcast]
  calc
    |∑ i ∈ Finset.range b, ((β i).value ⟨k i - wordResidual k i b, by
        have h := wordResidual_le k i b; omega⟩ : ℝ)|
        ≤ ∑ i ∈ Finset.range b, |((β i).value ⟨k i - wordResidual k i b, by
            have h := wordResidual_le k i b; omega⟩ : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range b, (k i : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact_mod_cast labelAbsBridgeValueLe (β i) ⟨k i - wordResidual k i b, by
          have h := wordResidual_le k i b; omega⟩

private lemma labelLaw_ae_abs_eval_le (k : ℕ → ℕ) (u : ℕ) :
    ∀ᵐ z ∂labelLaw k, |(z u : ℝ)| ≤ ∑ i ∈ Finset.range u, (k i : ℝ) := by
  rw [labelLaw, ae_map_iff (measurable_wordLabel k).aemeasurable
    (measurableSet_labelLaw_eval_abs_le u _)]
  exact Eventually.of_forall fun β => abs_wordLabel_le k β u

private lemma integral_labelLaw_eval (k : ℕ → ℕ) (t : ℕ) :
    Integrable (fun z : ℕ → ℤ => (z t : ℝ)) (labelLaw k) := by
  refine integrable_of_norm_le_ae (M := ∑ i ∈ Finset.range t, (k i : ℝ))
    (measurable_labelLaw_eval t).aestronglyMeasurable ?_
  have hae := labelLaw_ae_abs_eval_le k t
  filter_upwards [hae] with z hz
  simpa [Real.norm_eq_abs] using hz

private lemma integral_labelLaw_zero_mean (k : ℕ → ℕ) (t : ℕ) :
    ∫ z, (z t : ℝ) ∂labelLaw k = 0 := by
  have hmeas : Measurable (fun z : ℕ → ℤ => (z t : ℝ)) :=
    (measurable_of_countable (f := fun x : ℤ => (x : ℝ))).comp (measurable_pi_apply t)
  rw [labelIntegralLabelLaw k hmeas]
  have hfun : (fun β : ∀ i, BGW.RandomMaps.LabelBridge (k i) => ((fun b => wordLabel k β b) t : ℝ)) =
      fun β => ∑ i ∈ Finset.range t, labelBridgeStep k 0 t i (β i) := by
    funext β
    have h := labelWordLabel_sub_eq_sum_bridgeStep k β (Nat.zero_le t)
    simpa [wordLabel_zero] using h
  rw [hfun]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hmp : MeasurePreserving (fun β : ∀ j, BGW.RandomMaps.LabelBridge (k j) => β i)
        (labelBridgePiMeasure k) (ProbabilityTheory.uniformOn Set.univ) := by
      simpa [labelBridgePiMeasure] using measurePreserving_eval_infinitePi
        (fun i => (ProbabilityTheory.uniformOn Set.univ : Measure (BGW.RandomMaps.LabelBridge (k i)))) i
    have hInt : ∫ β : ∀ i, BGW.RandomMaps.LabelBridge (k i), labelBridgeStep k 0 t i (β i)
        ∂(labelBridgePiMeasure k) =
        ∫ b, labelBridgeStep k 0 t i b
          ∂((labelBridgePiMeasure k).map (fun β : ∀ i, BGW.RandomMaps.LabelBridge (k i) => β i)) :=
      (integral_map (μ := labelBridgePiMeasure k)
        (φ := fun β : ∀ i, BGW.RandomMaps.LabelBridge (k i) => β i)
        (f := fun b => labelBridgeStep k 0 t i b)
        (measurable_pi_apply i).aemeasurable
        (Measurable.aestronglyMeasurable (measurable_of_countable (fun b => labelBridgeStep k 0 t i b)))).symm
    rw [hmp.map_eq] at hInt
    rw [hInt, labelIntegralBridgeStepEqZero]
  · intro i _
    let π := labelBridgePiMeasure k
    have hmeas' : Measurable (fun β : ∀ j, BGW.RandomMaps.LabelBridge (k j) =>
        labelBridgeStep k 0 t i (β i)) :=
      (measurable_of_countable (fun b : BGW.RandomMaps.LabelBridge (k i) => labelBridgeStep k 0 t i b)).comp
        (measurable_pi_apply i)
    refine integrable_of_norm_le (M := 2 * (k i : ℝ)) hmeas'.aestronglyMeasurable ?_
    intro β
    simpa [Real.norm_eq_abs] using labelAbsBridgeStepLe k 0 t i (β i)

private lemma integrable_labelLaw_sq (k : ℕ → ℕ) (u : ℕ) :
    Integrable (fun z : ℕ → ℤ => (z u : ℝ) ^ 2) (labelLaw k) := by
  have hmeas : Measurable (fun z : ℕ → ℤ => (z u : ℝ) ^ 2) :=
    (measurable_labelLaw_eval u).pow_const 2
  refine integrable_of_norm_le_ae (M := (∑ i ∈ Finset.range u, (k i : ℝ)) ^ 2)
    hmeas.aestronglyMeasurable ?_
  have hae := labelLaw_ae_abs_eval_le k u
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range u, (k i : ℝ) :=
    Finset.sum_nonneg fun i _ => Nat.cast_nonneg (k i)
  filter_upwards [hae] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hz 2

private lemma integrable_labelLaw_mul (k : ℕ → ℕ) (s t : ℕ) :
    Integrable (fun z : ℕ → ℤ => (z s : ℝ) * (z t : ℝ)) (labelLaw k) := by
  have hmeas : Measurable (fun z : ℕ → ℤ => (z s : ℝ) * (z t : ℝ)) :=
    (measurable_labelLaw_eval s).mul (measurable_labelLaw_eval t)
  refine integrable_of_norm_le_ae (M := (∑ i ∈ Finset.range s, (k i : ℝ)) *
    (∑ i ∈ Finset.range t, (k i : ℝ))) hmeas.aestronglyMeasurable ?_
  have hs := labelLaw_ae_abs_eval_le k s
  have ht := labelLaw_ae_abs_eval_le k t
  have hsn : 0 ≤ ∑ i ∈ Finset.range s, (k i : ℝ) :=
    Finset.sum_nonneg fun i _ => Nat.cast_nonneg (k i)
  filter_upwards [hs, ht] with z hs' ht'
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hs' ht' (abs_nonneg _) hsn

private lemma integral_labelLaw_mul_eq (k : ℕ → ℕ) (s t : ℕ) :
    ∫ z, (z s : ℝ) * (z t : ℝ) ∂labelLaw k = 2 * wordLabelCov k s t := by
  have hz : ∀ u : ℕ, ∫ z, (z u : ℝ) ^ 2 ∂labelLaw k = 2 * wordLabelVar k 0 u := by
    intro u
    have h := integral_labelLaw_sub_sq k (Nat.zero_le u)
    have hEq : (fun z : ℕ → ℤ => ((z u : ℝ) - z 0) ^ 2) =ᵐ[labelLaw k]
        fun z : ℕ → ℤ => (z u : ℝ) ^ 2 := by
      have hzero : ∀ᵐ z ∂labelLaw k, (z 0 : ℤ) = 0 := by
        have h0 := labelLaw_zero k
        have hmeas : MeasurableSet {z : ℕ → ℤ | z 0 = 0} :=
          (measurableSet_singleton (0 : ℤ)).preimage (measurable_pi_apply 0)
        have hcompl : labelLaw k {z : ℕ → ℤ | z 0 = 0}ᶜ = 0 := by
          rw [measure_compl hmeas (measure_ne_top _ _), h0, measure_univ, tsub_self]
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcompl] with z hz
        simpa using hz
      filter_upwards [hzero] with z hz0
      simp [hz0]
    rw [← integral_congr_ae hEq, h]
  have hsub := integral_labelLaw_sub_sq k (min_le_max : min s t ≤ max s t)
  have hexpand : ∫ z, ((z (max s t) : ℝ) - z (min s t)) ^ 2 ∂labelLaw k =
      ∫ z, (z (max s t) : ℝ) ^ 2 ∂labelLaw k + ∫ z, (z (min s t) : ℝ) ^ 2 ∂labelLaw k -
        2 * ∫ z, (z (max s t) : ℝ) * (z (min s t) : ℝ) ∂labelLaw k := by
    have hEq : (fun z : ℕ → ℤ => ((z (max s t) : ℝ) - z (min s t)) ^ 2) =
        fun z => (z (max s t) : ℝ) ^ 2 + (z (min s t) : ℝ) ^ 2 -
          2 * ((z (max s t) : ℝ) * (z (min s t) : ℝ)) := by
      funext z; ring
    rw [hEq]
    have h1 : Integrable (fun z : ℕ → ℤ => (z (max s t) : ℝ) ^ 2 +
        (z (min s t) : ℝ) ^ 2) (labelLaw k) :=
      (integrable_labelLaw_sq k (max s t)).add (integrable_labelLaw_sq k (min s t))
    have h2 : Integrable (fun z : ℕ → ℤ => 2 * ((z (max s t) : ℝ) * (z (min s t) : ℝ)))
        (labelLaw k) := (integrable_labelLaw_mul k (max s t) (min s t)).const_mul 2
    rw [integral_sub h1 h2, integral_add (integrable_labelLaw_sq k (max s t))
      (integrable_labelLaw_sq k (min s t)), integral_const_mul]
  have hmax : ∫ z, (z (max s t) : ℝ) ^ 2 ∂labelLaw k = 2 * wordLabelVar k 0 (max s t) := hz (max s t)
  have hmin : ∫ z, (z (min s t) : ℝ) ^ 2 ∂labelLaw k = 2 * wordLabelVar k 0 (min s t) := hz (min s t)
  rcases le_total s t with hst | hts
  · simp only [min_eq_left hst, max_eq_right hst] at hexpand hmax hmin hsub
    rw [hexpand, hmax, hmin] at hsub
    have hsub' : 2 * wordLabelVar k 0 t + 2 * wordLabelVar k 0 s -
        2 * ∫ z, (z t : ℝ) * (z s : ℝ) ∂labelLaw k = 2 * wordLabelVar k s t := by
      linarith [hsub]
    have hmul_st : ∫ z, (z s : ℝ) * (z t : ℝ) ∂labelLaw k =
        ∫ z, (z t : ℝ) * (z s : ℝ) ∂labelLaw k := by
      congr 1; funext z; ring
    rw [hmul_st]
    unfold wordLabelCov
    simp only [min_eq_left hst, max_eq_right hst]
    ring_nf
    linarith
  · simp only [min_eq_right hts, max_eq_left hts] at hexpand hmax hmin hsub
    rw [hexpand, hmax, hmin] at hsub
    have hsub' : 2 * wordLabelVar k 0 s + 2 * wordLabelVar k 0 t -
        2 * ∫ z, (z s : ℝ) * (z t : ℝ) ∂labelLaw k = 2 * wordLabelVar k t s := by
      linarith [hsub]
    -- need wordLabelVar k t s = wordLabelVar k s t? Actually wordLabelCov uses wordLabelVar(min,max)=wordLabelVar(k) t s here.
    -- The definition of wordLabelCov uses min/max, so we can rewrite the goal directly.
    unfold wordLabelCov
    simp only [min_eq_right hts, max_eq_left hts]
    ring_nf
    linarith


private lemma wordLabelCov_quadForm_nonneg (k : ℕ → ℕ) {q : ℕ} (u : Fin q → ℝ)
    (t0 : Fin q → ℕ) :
    0 ≤ ∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelCov k (t0 a) (t0 b) := by
  let X : (ℕ → ℤ) → ℝ := fun z => ∑ a : Fin q, u a * (z (t0 a) : ℝ)
  have hX_meas : Measurable X := by
    refine Finset.measurable_fun_sum Finset.univ fun a _ => ?_
    exact measurable_const.mul (measurable_labelLaw_eval (t0 a))
  have hInt : Integrable (fun z : ℕ → ℤ => X z ^ 2) (labelLaw k) := by
    have hEq : (fun z : ℕ → ℤ => X z ^ 2) =
        fun z => ∑ a : Fin q, ∑ b : Fin q, (u a * u b) * ((z (t0 a) : ℝ) * (z (t0 b) : ℝ)) := by
      funext z
      dsimp [X]
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hEq]
    refine integrable_finsetSum Finset.univ fun a _ => ?_
    exact integrable_finsetSum Finset.univ fun b _ =>
      (integrable_labelLaw_mul k (t0 a) (t0 b)).const_mul (u a * u b)
  have hcalc : ∫ z, X z ^ 2 ∂labelLaw k =
      2 * ∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelCov k (t0 a) (t0 b) := by
    have hEq : (fun z : ℕ → ℤ => X z ^ 2) =
        fun z => ∑ a : Fin q, ∑ b : Fin q, (u a * u b) * ((z (t0 a) : ℝ) * (z (t0 b) : ℝ)) := by
      funext z
      dsimp [X]
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hEq, integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, integral_finsetSum]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_const_mul, integral_labelLaw_mul_eq]
        ring
      · intro b _
        exact (integrable_labelLaw_mul k (t0 a) (t0 b)).const_mul (u a * u b)
    · intro a _
      exact integrable_finsetSum Finset.univ fun b _ =>
        (integrable_labelLaw_mul k (t0 a) (t0 b)).const_mul (u a * u b)
  have h2 : 0 ≤ 2 * ∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelCov k (t0 a) (t0 b) := by
    rw [← hcalc]
    exact integral_nonneg fun z => sq_nonneg (X z)
  linarith


private noncomputable def labelExpTrunc (e : ℝ) : ℂ :=
  Complex.ofReal (min (Real.exp e) 1)

private lemma norm_labelExpTrunc_le_one (e : ℝ) : ‖labelExpTrunc e‖ ≤ 1 := by
  have h0 : 0 ≤ min (Real.exp e) 1 := le_min (Real.exp_pos e).le zero_le_one
  have h1 : min (Real.exp e) 1 ≤ 1 := min_le_right _ _
  rw [labelExpTrunc, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma labelExpTrunc_of_nonpos {e : ℝ} (he : e ≤ 0) :
    labelExpTrunc e = Complex.ofReal (Real.exp e) := by
  rw [labelExpTrunc, min_eq_left]
  exact Real.exp_le_one_iff.mpr he

private lemma wordLabelVar_self (k : ℕ → ℕ) (s : ℕ) : wordLabelVar k s s = 0 := by
  simp [wordLabelVar, residualGap]

private lemma wordCode_diag (n : ℕ) (r : ℝ) (k : ℕ → ℕ) (z : I) :
    wordCode n r k 1 (z, z) = 0 := by
  simp [wordCode, wordLabelVar_self]

private lemma pathCode_diag (f : D 1 ℝ) (z : I) : pathCode f 1 (z, z) = 0 := by
  simp [pathCode, pathLabelVar_self']

private lemma sum_full_eq_offDiag {q : ℕ} (u : Fin q → ℝ) (f : Fin q → Fin q → ℝ)
    (hdiag : ∀ a, f a a = 0) :
    (∑ a : Fin q, ∑ b : Fin q, u a * u b * f a b) =
      ∑ a : Fin q, ∑ b : Fin q, u a * u b * (if a ≠ b then f a b else 0) := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    simp [hdiag]
  · simp [hab]


private lemma sum_wordLabelCov_eq_wordLabelVar {q : ℕ} (k : ℕ → ℕ) (u : Fin q → ℝ)
    (hu : ∑ a, u a = 0) (t : Fin q → ℕ) :
    -(1 / 2) * (∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelCov k (t a) (t b)) =
      (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
        wordLabelVar k (min (t a) (t b)) (max (t a) (t b)) := by
  have hterm : ∀ a b : Fin q,
      u a * u b * wordLabelCov k (t a) (t b) =
        (1 / 2) * (u a * u b * wordLabelVar k 0 (t a)) +
        (1 / 2) * (u a * u b * wordLabelVar k 0 (t b)) -
        (1 / 2) * (u a * u b * wordLabelVar k (min (t a) (t b)) (max (t a) (t b))) := by
    intro a b
    unfold wordLabelCov
    ring
  have hdiag_a : (∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelVar k 0 (t a)) = 0 := by
    rw [Finset.sum_comm]
    calc
      (∑ b : Fin q, ∑ a : Fin q, u a * u b * wordLabelVar k 0 (t a))
          = ∑ b : Fin q, u b * (∑ a : Fin q, u a * wordLabelVar k 0 (t a)) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              ring
      _ = (∑ b : Fin q, u b) * (∑ a : Fin q, u a * wordLabelVar k 0 (t a)) := by
              rw [Finset.sum_mul]
      _ = 0 := by rw [hu, zero_mul]
  have hdiag_b : (∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelVar k 0 (t b)) = 0 := by
    calc
      (∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelVar k 0 (t b))
          = ∑ a : Fin q, u a * (∑ b : Fin q, u b * wordLabelVar k 0 (t b)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              ring
      _ = (∑ a : Fin q, u a) * (∑ b : Fin q, u b * wordLabelVar k 0 (t b)) := by
              rw [Finset.sum_mul]
      _ = 0 := by rw [hu, zero_mul]
  have hsum : (∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelCov k (t a) (t b)) =
      (∑ a : Fin q, ∑ b : Fin q, (1 / 2) * (u a * u b * wordLabelVar k 0 (t a))) +
      (∑ a : Fin q, ∑ b : Fin q, (1 / 2) * (u a * u b * wordLabelVar k 0 (t b))) -
      (∑ a : Fin q, ∑ b : Fin q, (1 / 2) * (u a * u b *
        wordLabelVar k (min (t a) (t b)) (max (t a) (t b)))) := by
    calc
      (∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelCov k (t a) (t b))
          = ∑ a : Fin q, ∑ b : Fin q,
              ((1 / 2) * (u a * u b * wordLabelVar k 0 (t a)) +
               (1 / 2) * (u a * u b * wordLabelVar k 0 (t b)) -
               (1 / 2) * (u a * u b * wordLabelVar k (min (t a) (t b)) (max (t a) (t b)))) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
      _ = _ := by simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hhalf_a : (∑ a : Fin q, ∑ b : Fin q, (1 / 2) * (u a * u b * wordLabelVar k 0 (t a))) =
      (1 / 2) * (∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelVar k 0 (t a)) := by
    simp_rw [← Finset.mul_sum]
  have hhalf_b : (∑ a : Fin q, ∑ b : Fin q, (1 / 2) * (u a * u b * wordLabelVar k 0 (t b))) =
      (1 / 2) * (∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelVar k 0 (t b)) := by
    simp_rw [← Finset.mul_sum]
  have hhalf_p : (∑ a : Fin q, ∑ b : Fin q, (1 / 2) * (u a * u b *
      wordLabelVar k (min (t a) (t b)) (max (t a) (t b)))) =
      (1 / 2) * (∑ a : Fin q, ∑ b : Fin q, u a * u b *
        wordLabelVar k (min (t a) (t b)) (max (t a) (t b))) := by
    simp_rw [← Finset.mul_sum]
  rw [hsum, hhalf_a, hhalf_b, hhalf_p, hdiag_a, hdiag_b]
  ring

/-- This exponent is nonpositive. -/
lemma wordCode_exp_nonpos {q : ℕ} (k : ℕ → ℕ) (u : Fin q → ℝ) (hu : ∑ a, u a = 0)
    (t : Fin q → ℕ) {r : ℝ} (hr : 0 < r) :
    (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
      (wordLabelVar k (min (t a) (t b)) (max (t a) (t b)) / r) ≤ 0 := by
  have hcov_nonneg := wordLabelCov_quadForm_nonneg k u t
  have hEq := sum_wordLabelCov_eq_wordLabelVar k u hu t
  have hfactor : (∑ a : Fin q, ∑ b : Fin q, u a * u b *
      (wordLabelVar k (min (t a) (t b)) (max (t a) (t b)) / r)) =
      (∑ a : Fin q, ∑ b : Fin q, u a * u b *
        wordLabelVar k (min (t a) (t b)) (max (t a) (t b))) / r := by
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hfactor]
  have h1 : (1 / 4) * (∑ a : Fin q, ∑ b : Fin q, u a * u b *
      wordLabelVar k (min (t a) (t b)) (max (t a) (t b))) =
      -(1 / 2) * (∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelCov k (t a) (t b)) := by
    linarith
  calc
    (1 / 4) * ((∑ a : Fin q, ∑ b : Fin q, u a * u b *
        wordLabelVar k (min (t a) (t b)) (max (t a) (t b))) / r)
        = ((1 / 4) * (∑ a : Fin q, ∑ b : Fin q, u a * u b *
            wordLabelVar k (min (t a) (t b)) (max (t a) (t b)))) / r := by ring
    _ = (-(1 / 2) * (∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelCov k (t a) (t b))) / r := by
        rw [h1]
    _ ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg ?_ hr.le
        nlinarith [hcov_nonneg]

private lemma labelExpTrunc_eq_exp_of_nonpos {e : ℝ} (he : e ≤ 0) :
    labelExpTrunc e = Complex.exp (e : ℂ) := by
  rw [labelExpTrunc_of_nonpos he]
  exact Complex.ofReal_exp e

private lemma tendsto_code_expectation
    (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q] (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q) {q : ℕ} (u : Fin q → ℝ)
    (H : (D 1 ℝ × (Fin q → I)) →ᵇ ℂ) :
    Tendsto (fun j => ∫ w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I),
        H (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2) *
          labelExpTrunc ((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
            wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 (w.2 a, w.2 b))
        ∂((arrangedLaw (ν j)).prod (labelLimitTimeLaw q)))
      atTop (𝓝 (∫ w : D 1 ℝ × (Fin q → I),
        H (w.1, w.2) * labelExpTrunc ((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
          pathCode w.1 1 (w.2 a, w.2 b))
        ∂(Q.prod (labelLimitTimeLaw q)))) := by
  classical
  let extC : (labelOffDiag q → ℝ) → (Fin q × Fin q → ℝ) := fun c p =>
    if h : p.1 ≠ p.2 then c ⟨p, h⟩ else 0
  have hextC_cont : Continuous extC := by
    apply continuous_pi
    intro p
    by_cases hp : p.1 ≠ p.2
    · have hfun : (fun c : labelOffDiag q → ℝ => extC c p) = fun c => c ⟨p, hp⟩ := by
        funext c
        simp [extC, hp]
      rw [hfun]
      exact continuous_apply _
    · have hfun : (fun c : labelOffDiag q → ℝ => extC c p) = fun _ => (0 : ℝ) := by
        funext c
        simp [extC, hp]
      rw [hfun]
      exact continuous_const
  let expMat : (Fin q × Fin q → ℝ) → ℂ := fun c =>
    labelExpTrunc ((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b * c (a, b))
  have hexpMat_cont : Continuous expMat := by
    have hsum_cont : Continuous (fun c : Fin q × Fin q → ℝ =>
        (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b * c (a, b)) := by
      refine Continuous.mul continuous_const ?_
      refine continuous_finsetSum Finset.univ fun a _ => continuous_finsetSum Finset.univ fun b _ => ?_
      exact continuous_const.mul (continuous_apply (a, b))
    have hmin : Continuous (fun e : ℝ => min (Real.exp e) 1) :=
      Real.continuous_exp.min continuous_const
    exact Complex.continuous_ofReal.comp (hmin.comp hsum_cont)
  let Ψ : D 1 ℝ × (Fin q → I) × (labelOffDiag q → ℝ) → ℂ := fun x =>
    H (x.1, x.2.1) * expMat (extC x.2.2)
  have hΨ_cont : Continuous Ψ := by
    refine Continuous.mul ?_ ?_
    · exact H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    · exact hexpMat_cont.comp (hextC_cont.comp (continuous_snd.comp continuous_snd))
  have hΨ_bound : ∀ x, ‖Ψ x‖ ≤ ‖H‖ := by
    intro x
    dsimp [Ψ]
    rw [norm_mul]
    calc
      ‖H (x.1, x.2.1)‖ * ‖expMat (extC x.2.2)‖
          ≤ ‖H‖ * 1 := by
            gcongr
            · simpa using H.norm_coe_le_norm (x.1, x.2.1)
            · exact norm_labelExpTrunc_le_one _
      _ = ‖H‖ := mul_one _
  let Ψb : (D 1 ℝ × (Fin q → I) × (labelOffDiag q → ℝ)) →ᵇ ℂ :=
    { toFun := Ψ
      continuous_toFun := hΨ_cont
      map_bounded' := ⟨2 * ‖H‖, fun x y => by
        calc
          dist (Ψ x) (Ψ y) ≤ ‖Ψ x‖ + ‖Ψ y‖ := dist_le_norm_add_norm _ _
          _ ≤ ‖H‖ + ‖H‖ := add_le_add (hΨ_bound x) (hΨ_bound y)
          _ = 2 * ‖H‖ := by ring⟩ }
  have hT := tendstoInDistribution_wordCode_one_family (N := N) (ν := ν) hr hsum hbdd m hjump hpath q
  have hint := (tendstoInDistribution_iff_forall_integral_rclike_tendsto (E :=
    D 1 ℝ × (Fin q → I) × (labelOffDiag q → ℝ)) ℂ hT.forall_aemeasurable hT.aemeasurable_limit).mp hT Ψb
  have hsrc : ∀ j, ∫ w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I),
        Ψb (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2,
          fun ab : labelOffDiag q => wordCode (N j) (r j) (rotatedWord (m j) w.1) 1
            (w.2 ab.1.1, w.2 ab.1.2))
        ∂((arrangedLaw (ν j)).prod (labelLimitTimeLaw q)) =
      ∫ w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I),
        H (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2) *
          labelExpTrunc ((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
            wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 (w.2 a, w.2 b))
        ∂((arrangedLaw (ν j)).prod (labelLimitTimeLaw q)) := by
    intro j
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp [Ψb, Ψ, expMat]
    congr 2
    have hmat : extC (fun ab : labelOffDiag q =>
        wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 (w.2 ab.1.1, w.2 ab.1.2)) =
        fun p : Fin q × Fin q => wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 (w.2 p.1, w.2 p.2) := by
      funext p
      dsimp [extC]
      by_cases hab : p.1 ≠ p.2
      · simp [hab]
      · have hae : p.1 = p.2 := not_not.mp hab
        rw [hae]
        simp [wordCode_diag]
    rw [hmat]
  have htgt : ∫ w : D 1 ℝ × (Fin q → I),
        Ψb (w.1, w.2, fun ab : labelOffDiag q => pathCode w.1 1 (w.2 ab.1.1, w.2 ab.1.2))
        ∂(Q.prod (labelLimitTimeLaw q)) =
      ∫ w : D 1 ℝ × (Fin q → I),
        H (w.1, w.2) * labelExpTrunc ((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
          pathCode w.1 1 (w.2 a, w.2 b))
        ∂(Q.prod (labelLimitTimeLaw q)) := by
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp [Ψb, Ψ, expMat]
    congr 2
    have hmat : extC (fun ab : labelOffDiag q => pathCode w.1 1 (w.2 ab.1.1, w.2 ab.1.2)) =
        fun p : Fin q × Fin q => pathCode w.1 1 (w.2 p.1, w.2 p.2) := by
      funext p
      dsimp [extC]
      by_cases hab : p.1 ≠ p.2
      · simp [hab]
      · have hae : p.1 = p.2 := not_not.mp hab
        rw [hae]
        simp [pathCode_diag]
    rw [hmat]
  have hconv := hint
  simp_rw [hsrc] at hconv
  rwa [htgt] at hconv

/-- Convergence of the characteristic functions computed from the variance codes. -/
lemma tendsto_code_exp
    (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q] (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q) {q : ℕ} (u : Fin q → ℝ)
    (hu : ∑ a, u a = 0) (H : (D 1 ℝ × (Fin q → I)) →ᵇ ℂ) :
    Tendsto (fun j => ∫ w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I),
        H (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2) *
          Complex.exp (((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
            wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 (w.2 a, w.2 b) : ℝ) : ℂ)
        ∂((arrangedLaw (ν j)).prod (labelLimitTimeLaw q)))
      atTop (𝓝 (∫ w : D 1 ℝ × (Fin q → I),
        H (w.1, w.2) * Complex.exp (((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
          pathCode w.1 1 (w.2 a, w.2 b) : ℝ) : ℂ)
        ∂(Q.prod (labelLimitTimeLaw q)))) := by
  have hbase := tendsto_code_expectation hr hsum hbdd m hjump hpath u H
  have hsrc_ev : ∀ᶠ j in atTop,
      ∫ w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I),
        H (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2) *
          labelExpTrunc ((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
            wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 (w.2 a, w.2 b))
        ∂((arrangedLaw (ν j)).prod (labelLimitTimeLaw q)) =
      ∫ w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I),
        H (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2) *
          Complex.exp (((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
            wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 (w.2 a, w.2 b) : ℝ) : ℂ)
        ∂((arrangedLaw (ν j)).prod (labelLimitTimeLaw q)) := by
    filter_upwards [hr.eventually (eventually_gt_atTop (0 : ℝ))] with j hrj
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    let k := rotatedWord (m j) w.1
    let t : Fin q → ℕ := fun a => ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊
    have hcode : (∑ a : Fin q, ∑ b : Fin q, u a * u b *
        wordCode (N j) (r j) k 1 (w.2 a, w.2 b)) =
        ∑ a : Fin q, ∑ b : Fin q, u a * u b *
          (wordLabelVar k (min (t a) (t b)) (max (t a) (t b)) / r j) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      congr 2
      dsimp only [t]
      change wordLabelVar k ⌊(N j : ℝ) * (min (w.2 a) (w.2 b) : I)⌋₊
          ⌊(N j : ℝ) * (max (w.2 a) (w.2 b) : I)⌋₊ / r j =
        wordLabelVar k (min ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ ⌊(N j : ℝ) * (w.2 b : ℝ)⌋₊)
          (max ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ ⌊(N j : ℝ) * (w.2 b : ℝ)⌋₊) / r j
      rw [floor_mul_min, floor_mul_max]
    dsimp only [k, t] at hcode ⊢
    rw [hcode]
    have he : (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
        (wordLabelVar k (min (t a) (t b)) (max (t a) (t b)) / r j) ≤ 0 :=
      wordCode_exp_nonpos k u hu t hrj
    rw [labelExpTrunc_eq_exp_of_nonpos he]
  have htgt_eq :
      ∫ w : D 1 ℝ × (Fin q → I),
        H (w.1, w.2) * labelExpTrunc ((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
          pathCode w.1 1 (w.2 a, w.2 b))
        ∂(Q.prod (labelLimitTimeLaw q)) =
      ∫ w : D 1 ℝ × (Fin q → I),
        H (w.1, w.2) * Complex.exp (((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
          pathCode w.1 1 (w.2 a, w.2 b) : ℝ) : ℂ)
        ∂(Q.prod (labelLimitTimeLaw q)) := by
    have hae : ∀ᵐ f ∂Q, NoNegJump f := hjump
    have hae_prod : ∀ᵐ w ∂(Q.prod (labelLimitTimeLaw q)), NoNegJump w.1 :=
      (measurePreserving_fst (μ := Q) (ν := labelLimitTimeLaw q)).quasiMeasurePreserving.ae hae
    refine integral_congr_ae ?_
    filter_upwards [hae_prod] with w hwno
    congr 1
    have hcode : (∑ a : Fin q, ∑ b : Fin q, u a * u b *
        pathCode w.1 1 (w.2 a, w.2 b)) =
        ∑ a : Fin q, ∑ b : Fin q, u a * u b *
          pathLabelVar (1 / 3) w.1 (min (w.2 a) (w.2 b)) (max (w.2 a) (w.2 b)) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp [pathCode]
    rw [hcode]
    have he : (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
        pathLabelVar (1 / 3) w.1 (min (w.2 a) (w.2 b)) (max (w.2 a) (w.2 b)) ≤ 0 :=
      pathLabelVar_quadForm_le_zero hwno u hu w.2
    rw [labelExpTrunc_eq_exp_of_nonpos he]
  rw [htgt_eq] at hbase
  exact hbase.congr' hsrc_ev


private lemma integral_L_eq_integral_Q_exp
    {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {κ : Kernel (D 1 ℝ) C(I, ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ᵐ f ∂Q, IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (κ f) ∧
      (∀ t, ∫ z, z t ∂κ f = 0) ∧ ∀ s t, ∫ z, z s * z t ∂κ f = labelCovariance (1 / 3) f s t)
    (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    {q : ℕ} (u : Fin q → ℝ) (hu : ∑ a, u a = 0)
    (H : (D 1 ℝ × (Fin q → I)) →ᵇ ℂ) :
    ∫ p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I),
        H (p.1.1, p.2) * Complex.exp (((∑ a, u a * p.1.2 (p.2 a) : ℝ) : ℂ) * Complex.I)
          ∂((Q ⊗ₘ κ).prod (labelLimitTimeLaw q))
      = ∫ f : D 1 ℝ, ∫ V : Fin q → I,
        H (f, V) * Complex.exp (((1 / 4) * ∑ a, ∑ b, u a * u b *
          pathLabelVar (1 / 3) f (min (V a) (V b)) (max (V a) (V b)) : ℝ) : ℂ)
          ∂(labelLimitTimeLaw q) ∂Q := by
  classical
  let F : (D 1 ℝ × C(I, ℝ)) → (Fin q → I) → ℂ := fun p1 V =>
    H (p1.1, V) * Complex.exp (((∑ a, u a * p1.2 (V a) : ℝ) : ℂ) * Complex.I)
  let G : (D 1 ℝ × C(I, ℝ)) → ℂ := fun p1 => ∫ V, F p1 V ∂(labelLimitTimeLaw q)
  have hF_cont_V : ∀ p1, Continuous (fun V : Fin q → I => F p1 V) := by
    intro p1
    dsimp [F]
    refine Continuous.mul ?_ ?_
    · exact H.continuous.comp (continuous_const.prodMk continuous_id)
    · apply Continuous.comp (by fun_prop : Continuous Complex.exp) ?_
      apply Continuous.mul ?_ continuous_const
      apply Complex.continuous_ofReal.comp
      exact continuous_finsetSum Finset.univ fun a _ =>
        continuous_const.mul
          (continuous_eval.comp (continuous_const.prodMk ((continuous_apply a).comp continuous_id)))
  have hF_cont_p1 : ∀ V, Continuous (fun p1 : D 1 ℝ × C(I, ℝ) => F p1 V) := by
    intro V
    dsimp [F]
    refine Continuous.mul ?_ ?_
    · exact H.continuous.comp (continuous_fst.prodMk continuous_const)
    · apply Continuous.comp (by fun_prop : Continuous Complex.exp) ?_
      apply Continuous.mul ?_ continuous_const
      apply Complex.continuous_ofReal.comp
      exact continuous_finsetSum Finset.univ fun a _ =>
        continuous_const.mul
          ((continuous_eval_const (V a)).comp continuous_snd)
  have hG_cont : Continuous G := by
    apply continuous_of_dominated (F := F) (bound := fun _ => ‖H‖)
    · intro x
      exact (hF_cont_V x).aestronglyMeasurable
    · intro x
      filter_upwards with V
      dsimp [F]
      rw [norm_mul]
      have hexp : ‖Complex.exp (((∑ a, u a * x.2 (V a) : ℝ) : ℂ) * Complex.I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I _
      rw [hexp, mul_one]
      simpa using H.norm_coe_le_norm (x.1, V)
    · exact integrable_const _
    · filter_upwards with V
      exact hF_cont_p1 V
  have hG_bound : ∀ p1, ‖G p1‖ ≤ ‖H‖ := by
    intro p1
    calc
      ‖G p1‖ = ‖∫ V, F p1 V ∂(labelLimitTimeLaw q)‖ := rfl
      _ ≤ ∫ V, ‖F p1 V‖ ∂(labelLimitTimeLaw q) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Fin q → I, ‖H‖ ∂(labelLimitTimeLaw q) := by
          refine integral_mono ?_ (integrable_const _) ?_
          · refine Integrable.mono' (integrable_const ‖H‖)
              (hF_cont_V p1).norm.aestronglyMeasurable ?_
            filter_upwards with V
            dsimp [F]
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
            simpa using H.norm_coe_le_norm (p1.1, V)
          · intro V
            dsimp [F]
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
            simpa using H.norm_coe_le_norm (p1.1, V)
      _ = ‖H‖ := by simp
  have hG_int : Integrable G (Q ⊗ₘ κ) :=
    integrable_of_norm_le hG_cont.aestronglyMeasurable hG_bound
  have hLHS_int : Integrable (fun p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I) =>
      H (p.1.1, p.2) * Complex.exp (((∑ a, u a * p.1.2 (p.2 a) : ℝ) : ℂ) * Complex.I))
      ((Q ⊗ₘ κ).prod (labelLimitTimeLaw q)) := by
    refine integrable_of_norm_le (M := ‖H‖) ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine Continuous.mul ?_ ?_
      · exact H.continuous.comp (continuous_fst.fst.prodMk continuous_snd)
      · apply Continuous.comp (by fun_prop : Continuous Complex.exp) ?_
        apply Continuous.mul ?_ continuous_const
        apply Complex.continuous_ofReal.comp
        exact continuous_finsetSum Finset.univ fun a _ =>
          continuous_const.mul
            (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
              ((continuous_apply a).comp continuous_snd)))
    · intro p
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      simpa using H.norm_coe_le_norm (p.1.1, p.2)
  rw [MeasureTheory.integral_prod _ hLHS_int]
  rw [Measure.integral_compProd hG_int]
  have hQ_ae := hκ.and hjump
  have hinner_eq : ∀ᵐ f ∂Q,
      (∫ z : C(I, ℝ), G (f, z) ∂κ f) =
        ∫ V : Fin q → I, H (f, V) * Complex.exp (((1 / 4) * ∑ a, ∑ b, u a * u b *
          pathLabelVar (1 / 3) f (min (V a) (V b)) (max (V a) (V b)) : ℝ) : ℂ)
          ∂(labelLimitTimeLaw q) := by
    filter_upwards [hQ_ae] with f hf
    rcases hf with ⟨hfG, hfno⟩
    have hG_at : ∀ z : C(I, ℝ), G (f, z) =
        ∫ V, H (f, V) * Complex.exp (((∑ a, u a * z (V a) : ℝ) : ℂ) * Complex.I)
          ∂(labelLimitTimeLaw q) := by
      intro z
      rfl
    simp_rw [hG_at]
    let Φ : C(I, ℝ) → (Fin q → I) → ℂ := fun z V =>
      H (f, V) * Complex.exp (((∑ a, u a * z (V a) : ℝ) : ℂ) * Complex.I)
    have hΦ_cont : Continuous (fun p : C(I, ℝ) × (Fin q → I) => Φ p.1 p.2) := by
      refine Continuous.mul ?_ ?_
      · exact H.continuous.comp (continuous_const.prodMk continuous_snd)
      · apply Continuous.comp (by fun_prop : Continuous Complex.exp) ?_
        apply Continuous.mul ?_ continuous_const
        apply Complex.continuous_ofReal.comp
        exact continuous_finsetSum Finset.univ fun a _ =>
          continuous_const.mul
            (continuous_eval.comp (continuous_fst.prodMk
              ((continuous_apply a).comp continuous_snd)))
    have hΦ_int : Integrable (fun p : C(I, ℝ) × (Fin q → I) => Φ p.1 p.2)
        ((κ f).prod (labelLimitTimeLaw q)) := by
      refine integrable_of_norm_le (M := ‖H‖) hΦ_cont.aestronglyMeasurable ?_
      intro p
      dsimp [Φ]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      simpa using H.norm_coe_le_norm (f, p.2)
    have hswap1 : ∫ z : C(I, ℝ), ∫ V, Φ z V ∂(labelLimitTimeLaw q) ∂κ f =
        ∫ p : (Fin q → I) × C(I, ℝ), Φ p.2 p.1 ∂((labelLimitTimeLaw q).prod (κ f)) := by
      have h := integral_integral_symm (f := fun z V => Φ z V) (μ := κ f)
        (ν := labelLimitTimeLaw q) hΦ_int
      simpa only [Function.uncurry] using h
    have hΦ_swap_int : Integrable (fun p : (Fin q → I) × C(I, ℝ) => Φ p.2 p.1)
        ((labelLimitTimeLaw q).prod (κ f)) := by
      have h := hΦ_int.swap
      change Integrable (fun p : (Fin q → I) × C(I, ℝ) => Φ p.2 p.1) _
      exact h
    have hswap2 : ∫ p : (Fin q → I) × C(I, ℝ), Φ p.2 p.1 ∂((labelLimitTimeLaw q).prod (κ f)) =
        ∫ V : Fin q → I, ∫ z : C(I, ℝ), Φ z V ∂κ f ∂(labelLimitTimeLaw q) :=
      integral_prod (fun p : (Fin q → I) × C(I, ℝ) => Φ p.2 p.1) hΦ_swap_int
    rw [hswap1, hswap2]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp [Φ]
    rw [integral_const_mul]
    have hchar := gaussian_cexp_linear hfno hfG.1 hfG.2.1 hfG.2.2 u hu V
    rw [hchar]
  rw [integral_congr_ae hinner_eq]


private lemma measurableSet_badGrid (n : ℕ) (δ B : ℝ) :
    MeasurableSet {w : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (ℕ → ℤ) |
      ∃ s t : ℕ, s ≤ t ∧ t ≤ n ∧ (t : ℝ) - s ≤ δ * (n : ℝ) ∧
        B < |(w.2 s : ℝ) - w.2 t|} := by
  classical
  let P : ℕ → ℕ → Set (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (ℕ → ℤ)) := fun s t =>
    {w | s ≤ t ∧ t ≤ n ∧ (t : ℝ) - s ≤ δ * (n : ℝ) ∧ B < |(w.2 s : ℝ) - w.2 t|}
  have hP : ∀ s t, MeasurableSet (P s t) := by
    intro s t
    have hs : Measurable (fun w : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (ℕ → ℤ) => (w.2 s : ℝ)) :=
      (measurable_of_countable (f := fun x : ℤ => (x : ℝ))).comp
        ((measurable_pi_apply s).comp measurable_snd)
    have ht : Measurable (fun w : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (ℕ → ℤ) => (w.2 t : ℝ)) :=
      (measurable_of_countable (f := fun x : ℤ => (x : ℝ))).comp
        ((measurable_pi_apply t).comp measurable_snd)
    have hcond : MeasurableSet {w : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (ℕ → ℤ) |
        B < |(w.2 s : ℝ) - w.2 t|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hs.sub ht))
    have hset : P s t = (if s ≤ t then (if t ≤ n then (if (t : ℝ) - s ≤ δ * (n : ℝ) then
        {w | B < |(w.2 s : ℝ) - w.2 t|} else ∅) else ∅) else ∅) := by
      ext w
      simp only [P, Set.mem_ofPred_eq]
      split_ifs <;> simp_all
    rw [hset]
    split_ifs <;> simp [hcond]
  have hset : {w : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (ℕ → ℤ) |
      ∃ s t : ℕ, s ≤ t ∧ t ≤ n ∧ (t : ℝ) - s ≤ δ * (n : ℝ) ∧
        B < |(w.2 s : ℝ) - w.2 t|} = ⋃ s : ℕ, ⋃ t : ℕ, P s t := by
    ext w
    simp [P]
  rw [hset]
  exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun t => hP s t

/-- The interpolated labels can be replaced by the labels at the integer parts. -/
lemma tendsto_gridPath_sub_gridValue
    (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q]
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q) {q : ℕ} (u : Fin q → ℝ)
    (H : (D 1 ℝ × (Fin q → I)) →ᵇ ℂ) :
    Tendsto (fun j => ∫ w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I),
        H (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2) *
          (Complex.exp (((∑ a : Fin q, u a *
              (gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ)) : ℂ) * Complex.I) -
            Complex.exp (((∑ a : Fin q, u a *
              (((w.1.2 ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ : ℤ) : ℝ) / √(2 * r j)) : ℝ) : ℂ) * Complex.I))
        ∂((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q))) atTop (𝓝 0) := by
  classical
  let M : ℝ := ‖H‖
  let S : ℝ := ∑ a : Fin q, |u a|
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun a _ => abs_nonneg _
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  let ε0 : ℝ := ε / (4 * (M + 1) * (S + 1))
  let η0 : ℝ := ε / (8 * (M + 1))
  have hε0 : 0 < ε0 := by dsimp [ε0]; positivity
  have hη0 : 0 < η0 := by dsimp [η0]; positivity
  obtain ⟨δ, hδpos, hδev⟩ := exists_eventually_measure_label_sub_le
    (N := N) (r := r) (ν := ν) hN hr hsum hbdd m hpath hε0 hη0
  rw [← Filter.eventually_atTop]
  filter_upwards [hδev, hN.eventually (eventually_ge_atTop (Nat.ceil (1 / δ) + 1 : ℕ)),
    hr.eventually (eventually_gt_atTop (0 : ℝ))] with j hbad_enn hNjbig hrpos
  let badWord : Set (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) :=
    {w | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * (N j : ℝ) ∧
      ε0 * √(2 * r j) < |(w.2 s : ℝ) - w.2 t|}
  have hbadWord_meas : MeasurableSet badWord :=
    measurableSet_badGrid (N j) δ (ε0 * √(2 * r j))
  let bad : Set ((((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I)) :=
    {w | w.1 ∈ badWord}
  have hbad_meas : MeasurableSet bad := hbadWord_meas.preimage measurable_fst
  have hbad_measure : (labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q) bad ≤ ENNReal.ofReal η0 := by
    have hmp : MeasurePreserving Prod.fst
        ((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q)) (labelledWordLaw (ν j) (m j)) :=
      measurePreserving_fst
    have hpre : bad = Prod.fst ⁻¹' badWord := rfl
    calc
      ((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q)) bad
          = ((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q))
              (Prod.fst ⁻¹' badWord) := by rw [hpre]
      _ = (((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q)).map Prod.fst) badWord :=
          (Measure.map_apply measurable_fst hbadWord_meas).symm
      _ = (labelledWordLaw (ν j) (m j)) badWord := by rw [hmp.map_eq]
      _ ≤ ENNReal.ofReal η0 := hbad_enn
  have hbad_real : ((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q)).real bad ≤ η0 := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_measure
    simpa [Measure.real, ENNReal.toReal_ofReal hη0.le] using hto
  have hNgpos : 0 < N j := by
    have h1 : (Nat.ceil (1 / δ) : ℝ) ≤ (N j : ℝ) := by
      exact_mod_cast (le_trans (by norm_num) hNjbig)
    have h2 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have h3 : 1 / δ ≤ (N j : ℝ) := by linarith
    have h4 : 1 ≤ δ * (N j : ℝ) := by
      have := mul_le_mul_of_nonneg_left h3 hδpos.le
      field_simp [hδpos.ne'] at this
      linarith
    have hpos : (0 : ℝ) < (N j : ℝ) := by
      by_contra hle
      have hle' : (N j : ℝ) ≤ 0 := le_of_not_gt hle
      have := mul_nonpos_of_nonneg_of_nonpos hδpos.le hle'
      linarith
    exact_mod_cast hpos
  let F : ∀ j, ((((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I)) → ℂ :=
    fun j w => H (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2) *
      (Complex.exp (((∑ a, u a *
          (gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ)) : ℂ) * Complex.I) -
        Complex.exp (((∑ a, u a *
          (((w.1.2 ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ : ℤ) : ℝ) / √(2 * r j)) : ℝ) : ℂ) * Complex.I))
  let bound : ((((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I)) → ℝ :=
    fun w => M * (S * ε0) + bad.indicator (fun _ => 2 * M) w
  have hF_bound : ∀ w, ‖F j w‖ ≤ bound w := by
    intro w
    by_cases hw : w ∈ bad
    · have hb : bound w = M * (S * ε0) + 2 * M := by simp [bound, Set.indicator, hw]
      rw [hb]
      let E1 : ℝ := ∑ a : Fin q, u a *
        (gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ)
      let E2 : ℝ := ∑ a : Fin q, u a *
        (((w.1.2 ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ : ℤ) : ℝ) / √(2 * r j))
      have hF_eq : F j w = H (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2) *
          (Complex.exp ((E1 : ℂ) * Complex.I) - Complex.exp ((E2 : ℂ) * Complex.I)) := by
        dsimp [F, E1, E2]
        push_cast
        ring
      rw [hF_eq, norm_mul]
      have hexp1 : ‖Complex.exp ((E1 : ℂ) * Complex.I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I E1
      have hexp2 : ‖Complex.exp ((E2 : ℂ) * Complex.I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I E2
      have hH : ‖H (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2)‖ ≤ M := by
        simpa [M] using H.norm_coe_le_norm (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2)
      have hdiff : ‖Complex.exp ((E1 : ℂ) * Complex.I) - Complex.exp ((E2 : ℂ) * Complex.I)‖ ≤ 2 := by
        calc
          ‖Complex.exp ((E1 : ℂ) * Complex.I) - Complex.exp ((E2 : ℂ) * Complex.I)‖
              ≤ ‖Complex.exp ((E1 : ℂ) * Complex.I)‖ + ‖Complex.exp ((E2 : ℂ) * Complex.I)‖ :=
                norm_sub_le _ _
          _ = 2 := by rw [hexp1, hexp2]; norm_num
      have hle1 : M * (S * ε0) ≥ 0 := mul_nonneg hM_nonneg (mul_nonneg hS_nonneg hε0.le)
      calc
        ‖H (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2)‖ *
            ‖Complex.exp ((E1 : ℂ) * Complex.I) - Complex.exp ((E2 : ℂ) * Complex.I)‖
            ≤ M * 2 := mul_le_mul hH hdiff (norm_nonneg _) hM_nonneg
        _ ≤ M * (S * ε0) + 2 * M := by nlinarith
    · have hb : bound w = M * (S * ε0) := by simp [bound, Set.indicator, hw]
      rw [hb]
      have hnot : w.1 ∉ badWord := hw
      have hnsqrt : 0 < √(2 * r j) := Real.sqrt_pos.mpr (by linarith)
      let x : ℕ → ℝ := fun i => (w.1.2 i : ℝ) / √(2 * r j)
      have hmod : ∀ a b : ℕ, a ≤ b → b ≤ N j → (b : ℝ) - a ≤ δ * (N j : ℝ) → |x b - x a| ≤ ε0 := by
        intro a b hab hbN hclose
        by_contra hbig
        have hgt : ε0 < |x b - x a| := lt_of_not_ge hbig
        apply hnot
        refine ⟨a, b, hab, hbN, hclose, ?_⟩
        have hxeq : |x b - x a| = |(w.1.2 a : ℝ) - w.1.2 b| / √(2 * r j) := by
          have hsub : x b - x a = ((w.1.2 b : ℝ) - (w.1.2 a : ℝ)) / √(2 * r j) := by
            simp [x, sub_div]
          rw [hsub, abs_div, abs_of_pos hnsqrt, abs_sub_comm]
        rw [hxeq] at hgt
        have := mul_lt_mul_of_pos_right hgt hnsqrt
        rw [div_mul_cancel₀ _ hnsqrt.ne'] at this
        simpa using this
      have hδN : 1 ≤ δ * (N j : ℝ) := by
        have h1 : (Nat.ceil (1 / δ) : ℝ) ≤ (N j : ℝ) := by
          exact_mod_cast (le_trans (by norm_num) hNjbig)
        have h2 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
        have h3 : 1 / δ ≤ (N j : ℝ) := by linarith
        have := mul_le_mul_of_nonneg_left h3 hδpos.le
        field_simp [hδpos.ne'] at this
        linarith
      have hadj : ∀ i < N j, |x (i + 1) - x i| ≤ ε0 := by
        intro i hi
        have hclose : ((i + 1 : ℕ) : ℝ) - (i : ℝ) ≤ δ * (N j : ℝ) := by
          push_cast
          linarith
        have := hmod i (i + 1) (Nat.le_succ i) (Nat.succ_le_of_lt hi) hclose
        simpa [abs_sub_comm] using this
      have hdiff : ∀ a : Fin q,
          |gridPath (N j) x (w.2 a) - x ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊| ≤ ε0 :=
        fun a => abs_gridPath_sub_gridValue_le hNgpos x (w.2 a) hε0.le hadj
      let E1 : ℝ := ∑ a : Fin q, u a * (gridPath (N j) x (w.2 a) : ℝ)
      let E2 : ℝ := ∑ a : Fin q, u a * x ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊
      have hF_eq : F j w = H (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2) *
          (Complex.exp ((E1 : ℂ) * Complex.I) - Complex.exp ((E2 : ℂ) * Complex.I)) := by
        dsimp [F, E1, E2, x]
        push_cast
        ring
      rw [hF_eq, norm_mul]
      have hsumdiff : |E1 - E2| ≤ S * ε0 := by
        dsimp [E1, E2]
        calc
          |(∑ a : Fin q, u a * (gridPath (N j) x (w.2 a) : ℝ)) -
              (∑ a : Fin q, u a * x ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊)|
              = |∑ a : Fin q, u a *
                  ((gridPath (N j) x (w.2 a) : ℝ) - x ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊)| := by
                  rw [← Finset.sum_sub_distrib]
                  congr 1
                  refine Finset.sum_congr rfl fun a _ => ?_
                  ring
          _ ≤ ∑ a : Fin q, |u a * ((gridPath (N j) x (w.2 a) : ℝ) -
                x ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ a : Fin q, |u a| * ε0 := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hdiff a) (abs_nonneg _)
          _ = S * ε0 := by rw [← Finset.sum_mul]
      have hexp_diff : ‖Complex.exp ((E1 : ℂ) * Complex.I) - Complex.exp ((E2 : ℂ) * Complex.I)‖ ≤ S * ε0 := by
        have hfac : Complex.exp ((E1 : ℂ) * Complex.I) - Complex.exp ((E2 : ℂ) * Complex.I) =
            Complex.exp ((E2 : ℂ) * Complex.I) *
              (Complex.exp (((E1 - E2 : ℝ) : ℂ) * Complex.I) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hsub := Real.norm_exp_I_mul_ofReal_sub_one_le (x := E1 - E2)
        rw [mul_comm] at hsub
        exact hsub.trans hsumdiff
      have hH : ‖H (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2)‖ ≤ M := by
        simpa [M] using H.norm_coe_le_norm (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2)
      exact mul_le_mul hH hexp_diff (norm_nonneg _) hM_nonneg
  have hbound_int : Integrable bound
      ((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q)) := by
    dsimp [bound]
    let μ := (labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q)
    have h1 : Integrable
        (fun _ : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
          M * (S * ε0)) μ := integrable_const _
    have h2 : Integrable
        (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
          bad.indicator (fun _ => 2 * M) w) μ :=
      (integrable_const (2 * M)).indicator hbad_meas
    exact h1.add h2
  have hnorm : ‖∫ w, F j w ∂((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q))‖ ≤
      M * (S * ε0) + 2 * M * η0 := by
    have h1 := norm_integral_le_of_norm_le hbound_int (Eventually.of_forall hF_bound)
    have h2 : ∫ w, bound w ∂((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q)) =
        M * (S * ε0) + 2 * M * ((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q)).real bad := by
      dsimp [bound]
      rw [integral_add (integrable_const _) ((integrable_const (2 * M)).indicator hbad_meas),
        integral_const, integral_indicator_const _ hbad_meas]
      simp [Measure.real]
      ring
    rw [h2] at h1
    calc
      ‖∫ w, F j w ∂((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q))‖
          ≤ M * (S * ε0) + 2 * M *
              ((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q)).real bad := h1
      _ ≤ M * (S * ε0) + 2 * M * η0 := by
          have hcoef : 0 ≤ 2 * M := by positivity
          gcongr
  have hsmall : M * (S * ε0) + 2 * M * η0 < ε := by
    have hMpos : 0 < M + 1 := by linarith
    have hSpos : 0 < S + 1 := by linarith
    have h1 : M * (S * ε0) ≤ ε / 4 := by
      dsimp [ε0]
      have hEq : M * (S * (ε / (4 * (M + 1) * (S + 1)))) =
          (M / (M + 1)) * (S / (S + 1)) * (ε / 4) := by
        field_simp [hMpos.ne', hSpos.ne']
      rw [hEq]
      have hMr : M / (M + 1) ≤ 1 := by rw [div_le_one hMpos]; linarith
      have hSr : S / (S + 1) ≤ 1 := by rw [div_le_one hSpos]; linarith
      have hMr0 : 0 ≤ M / (M + 1) := div_nonneg hM_nonneg hMpos.le
      have hSr0 : 0 ≤ S / (S + 1) := div_nonneg hS_nonneg hSpos.le
      have hε4 : 0 ≤ ε / 4 := by positivity
      calc
        (M / (M + 1)) * (S / (S + 1)) * (ε / 4)
            ≤ 1 * 1 * (ε / 4) := by gcongr
        _ = ε / 4 := by ring
    have h2 : 2 * M * η0 ≤ ε / 4 := by
      dsimp [η0]
      have hEq : 2 * M * (ε / (8 * (M + 1))) = (M / (M + 1)) * (ε / 4) := by
        field_simp [hMpos.ne']
        ring
      rw [hEq]
      have hMr : M / (M + 1) ≤ 1 := by rw [div_le_one hMpos]; linarith
      have hε4 : 0 ≤ ε / 4 := by positivity
      have := mul_le_mul_of_nonneg_right hMr hε4
      simpa using this
    linarith
  calc
    dist ‖∫ w, F j w ∂((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q))‖ 0
        = ‖∫ w, F j w ∂((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q))‖ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    _ ≤ M * (S * ε0) + 2 * M * η0 := hnorm
    _ < ε := hsmall


private lemma measurable_eval_nat :
    Measurable (fun p : ℕ × (ℕ → ℤ) => p.2 p.1) :=
  measurable_from_prod_countable_right fun k => measurable_pi_apply k

/-- The label at the integer part of a time is measurable. -/
lemma measurable_eval_floor_pi {q : ℕ} (n : ℕ) (a : Fin q) :
    Measurable (fun p : (ℕ → ℤ) × (Fin q → I) =>
      p.1 ⌊(n : ℝ) * (p.2 a : ℝ)⌋₊) := by
  have hk : Measurable (fun p : (ℕ → ℤ) × (Fin q → I) =>
      ⌊(n : ℝ) * (p.2 a : ℝ)⌋₊) :=
    Nat.measurable_floor.comp
      ((continuous_const.mul ((continuous_subtype_val).comp
        ((continuous_apply a).comp continuous_snd))).measurable)
  exact measurable_eval_nat.comp (hk.prodMk measurable_fst)

/-- The rescaled label at the integer part of a time is measurable. -/
lemma measurable_gridValue_scaled {q : ℕ} (n : ℕ) (r : ℝ) (a : Fin q) :
    Measurable (fun p : (ℕ → ℤ) × (Fin q → I) =>
      ((p.1 ⌊(n : ℝ) * (p.2 a : ℝ)⌋₊ : ℤ) : ℝ) / √(2 * r)) := by
  have h := measurable_eval_floor_pi (q := q) n a
  have hcast : Measurable (fun p : (ℕ → ℤ) × (Fin q → I) =>
      ((p.1 ⌊(n : ℝ) * (p.2 a : ℝ)⌋₊ : ℤ) : ℝ)) :=
    (measurable_of_countable (f := fun x : ℤ => (x : ℝ))).comp h
  exact hcast.div_const _

/-- The interpolated label at a time is measurable. -/
lemma measurable_gridPath_scaled {q : ℕ} (n : ℕ) (r : ℝ) (a : Fin q) :
    Measurable (fun p : (ℕ → ℤ) × (Fin q → I) =>
      gridPath n (fun i => (p.1 i : ℝ) / √(2 * r)) (p.2 a)) := by
  have hlabels : Measurable (fun p : (ℕ → ℤ) × (Fin q → I) =>
      fun i : ℕ => (p.1 i : ℝ) / √(2 * r)) := by
    rw [measurable_pi_iff]
    intro i
    exact ((measurable_of_countable (f := fun x : ℤ => (x : ℝ))).comp
      ((measurable_pi_apply i).comp measurable_fst)).div_const _
  have hgrid : Measurable (fun p : (ℕ → ℤ) × (Fin q → I) =>
      gridPath n (fun i => (p.1 i : ℝ) / √(2 * r))) :=
    measurable_gridPath n |>.comp hlabels
  have heval : Measurable (fun p : (ℕ → ℤ) × (Fin q → I) => p.2 a) :=
    (continuous_apply a : Continuous (fun V : Fin q → I => V a)).measurable.comp measurable_snd
  have heval2 : Measurable (fun q : C(I, ℝ) × I => q.1 q.2) := continuous_eval.measurable
  exact heval2.comp (hgrid.prodMk heval)

/-- The variance code in terms of the integer parts of the times. -/
lemma wordCode_floor_eq {q : ℕ} (n : ℕ) (r : ℝ) (k : ℕ → ℕ)
    (V : Fin q → I) (a b : Fin q) :
    wordCode n r k 1 (V a, V b) =
      wordLabelVar k (min ⌊(n : ℝ) * (V a : ℝ)⌋₊ ⌊(n : ℝ) * (V b : ℝ)⌋₊)
        (max ⌊(n : ℝ) * (V a : ℝ)⌋₊ ⌊(n : ℝ) * (V b : ℝ)⌋₊) / r := by
  change wordLabelVar k ⌊(n : ℝ) * (min (V a) (V b) : I)⌋₊
      ⌊(n : ℝ) * (max (V a) (V b) : I)⌋₊ / r =
    wordLabelVar k (min ⌊(n : ℝ) * (V a : ℝ)⌋₊ ⌊(n : ℝ) * (V b : ℝ)⌋₊)
      (max ⌊(n : ℝ) * (V a : ℝ)⌋₊ ⌊(n : ℝ) * (V b : ℝ)⌋₊) / r
  rw [floor_mul_min, floor_mul_max]


/-- The Gaussian exponent of a combination of labels with coefficients of sum zero, in terms of the variance codes. -/
lemma wordLabelCov_exponent_eq_wordCode {q : ℕ} (n : ℕ) (r : ℝ) (hr : 0 < r)
    (k : ℕ → ℕ) (u : Fin q → ℝ) (hu : ∑ a, u a = 0) (V : Fin q → I)
    (t : Fin q → ℕ) (ht : ∀ a, t a = ⌊(n : ℝ) * (V a : ℝ)⌋₊) :
    (-(∑ a : Fin q, ∑ b : Fin q, u a * u b * (wordLabelCov k (t a) (t b) / r)) / 2) =
      (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b * wordCode n r k 1 (V a, V b) := by
  have hsumcov := sum_wordLabelCov_eq_wordLabelVar k u hu t
  have h1 : (∑ a : Fin q, ∑ b : Fin q, u a * u b * (wordLabelCov k (t a) (t b) / r)) =
      (∑ a : Fin q, ∑ b : Fin q, u a * u b * wordLabelCov k (t a) (t b)) / r := by
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have h2 : (∑ a : Fin q, ∑ b : Fin q, u a * u b * wordCode n r k 1 (V a, V b)) =
      (∑ a : Fin q, ∑ b : Fin q, u a * u b *
        wordLabelVar k (min (t a) (t b)) (max (t a) (t b))) / r := by
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [ht a, ht b, wordCode_floor_eq]
    ring
  rw [h1, h2]
  field_simp [hr.ne']
  linarith

/-- The limiting characteristic function is that of the Gaussian labels. -/
lemma integral_Q_pathCode_eq_integral_L
    {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {κ : Kernel (D 1 ℝ) C(I, ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ᵐ f ∂Q, IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (κ f) ∧
      (∀ t, ∫ z, z t ∂κ f = 0) ∧ ∀ s t, ∫ z, z s * z t ∂κ f = labelCovariance (1 / 3) f s t)
    (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    {q : ℕ} (u : Fin q → ℝ) (hu : ∑ a, u a = 0)
    (H : (D 1 ℝ × (Fin q → I)) →ᵇ ℂ)
    (hmeasC : AEMeasurable (fun p : D 1 ℝ × (Fin q → I) =>
      (fun ab : labelOffDiag q => pathCode p.1 1 (p.2 ab.1.1, p.2 ab.1.2)))
      (Q.prod (labelLimitTimeLaw q))) :
    ∫ p : D 1 ℝ × (Fin q → I),
      H (p.1, p.2) * Complex.exp (((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
        pathCode p.1 1 (p.2 a, p.2 b) : ℝ) : ℂ) ∂(Q.prod (labelLimitTimeLaw q))
      = ∫ p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I),
        H (p.1.1, p.2) * Complex.exp (((∑ a, u a * p.1.2 (p.2 a) : ℝ) : ℂ) * Complex.I)
        ∂((Q ⊗ₘ κ).prod (labelLimitTimeLaw q)) := by
  classical
  let extC : (labelOffDiag q → ℝ) → (Fin q × Fin q → ℝ) := fun c p =>
    if h : p.1 ≠ p.2 then c ⟨p, h⟩ else 0
  have hextC_cont : Continuous extC := by
    apply continuous_pi
    intro p
    by_cases hp : p.1 ≠ p.2
    · have hfun : (fun c : labelOffDiag q → ℝ => extC c p) = fun c => c ⟨p, hp⟩ := by
        funext c; simp [extC, hp]
      rw [hfun]; exact continuous_apply _
    · have hfun : (fun c : labelOffDiag q → ℝ => extC c p) = fun _ => (0 : ℝ) := by
        funext c; simp [extC, hp]
      rw [hfun]; exact continuous_const
  let Cfn : D 1 ℝ × (Fin q → I) → (labelOffDiag q → ℝ) := fun p ab =>
    pathCode p.1 1 (p.2 ab.1.1, p.2 ab.1.2)
  let expMat : (labelOffDiag q → ℝ) → ℂ := fun c =>
    labelExpTrunc ((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b * extC c (a, b))
  have hexpMat_cont : Continuous expMat := by
    have hsum_cont : Continuous (fun c : labelOffDiag q → ℝ =>
        (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b * extC c (a, b)) := by
      refine Continuous.mul continuous_const ?_
      refine continuous_finsetSum Finset.univ fun a _ => continuous_finsetSum Finset.univ fun b _ => ?_
      exact continuous_const.mul
        (((continuous_apply (a, b)).comp hextC_cont))
    have hmin : Continuous (fun e : ℝ => min (Real.exp e) 1) :=
      Real.continuous_exp.min continuous_const
    exact Complex.continuous_ofReal.comp (hmin.comp hsum_cont)
  let Fp : D 1 ℝ × (Fin q → I) → ℂ := fun p =>
    H (p.1, p.2) * Complex.exp (((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
      pathCode p.1 1 (p.2 a, p.2 b) : ℝ) : ℂ)
  have hFp_eq : ∀ᵐ p ∂(Q.prod (labelLimitTimeLaw q)),
      Fp p = H (p.1, p.2) * expMat (Cfn p) := by
    have hae_prod : ∀ᵐ p ∂(Q.prod (labelLimitTimeLaw q)), NoNegJump p.1 :=
      (measurePreserving_fst (μ := Q) (ν := labelLimitTimeLaw q)).quasiMeasurePreserving.ae hjump
    filter_upwards [hae_prod] with p hp
    dsimp [Fp, expMat, Cfn]
    congr 2
    have hdiag : ∀ a : Fin q, pathCode p.1 1 (p.2 a, p.2 a) = 0 :=
      fun a => pathCode_diag p.1 (p.2 a)
    have hsum := sum_full_eq_offDiag u (fun a b => pathCode p.1 1 (p.2 a, p.2 b)) hdiag
    have hext : (∑ a : Fin q, ∑ b : Fin q, u a * u b *
        extC (Cfn p) (a, b)) =
        ∑ a : Fin q, ∑ b : Fin q, u a * u b *
          (if a ≠ b then pathCode p.1 1 (p.2 a, p.2 b) else 0) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp [extC, Cfn]
    rw [hext, ← hsum]
    -- now exponent is a real; show nonpositive and trunc = exp
    have he : (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
        pathCode p.1 1 (p.2 a, p.2 b) ≤ 0 := by
      have hcode : (∑ a : Fin q, ∑ b : Fin q, u a * u b *
          pathCode p.1 1 (p.2 a, p.2 b)) =
          ∑ a : Fin q, ∑ b : Fin q, u a * u b *
            pathLabelVar (1 / 3) p.1 (min (p.2 a) (p.2 b)) (max (p.2 a) (p.2 b)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp [pathCode]
      rw [hcode]
      exact pathLabelVar_quadForm_le_zero hp u hu p.2
    exact (labelExpTrunc_eq_exp_of_nonpos he).symm
  have hFp_aesm : AEStronglyMeasurable Fp (Q.prod (labelLimitTimeLaw q)) := by
    have hmeas : AEMeasurable (fun p : D 1 ℝ × (Fin q → I) => H (p.1, p.2) * expMat (Cfn p))
        (Q.prod (labelLimitTimeLaw q)) := by
      have hH : Continuous (fun p : D 1 ℝ × (Fin q → I) => H (p.1, p.2)) :=
        H.continuous.comp (continuous_fst.prodMk continuous_snd)
      exact hH.measurable.aemeasurable.mul (hexpMat_cont.measurable.comp_aemeasurable hmeasC)
    exact hmeas.aestronglyMeasurable.congr (by filter_upwards [hFp_eq] with p hp; exact hp.symm)
  have hFp_bound : ∀ᵐ p ∂(Q.prod (labelLimitTimeLaw q)), ‖Fp p‖ ≤ ‖H‖ := by
    have hae_prod : ∀ᵐ p ∂(Q.prod (labelLimitTimeLaw q)), NoNegJump p.1 :=
      (measurePreserving_fst (μ := Q) (ν := labelLimitTimeLaw q)).quasiMeasurePreserving.ae hjump
    filter_upwards [hae_prod] with p hp
    dsimp [Fp]
    rw [norm_mul]
    have hcode : (∑ a : Fin q, ∑ b : Fin q, u a * u b *
        pathCode p.1 1 (p.2 a, p.2 b)) =
        ∑ a : Fin q, ∑ b : Fin q, u a * u b *
          pathLabelVar (1 / 3) p.1 (min (p.2 a) (p.2 b)) (max (p.2 a) (p.2 b)) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp [pathCode]
    have he : (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
        pathCode p.1 1 (p.2 a, p.2 b) ≤ 0 := by
      rw [hcode]
      exact pathLabelVar_quadForm_le_zero hp u hu p.2
    have hexp_norm : ‖Complex.exp (((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
        pathCode p.1 1 (p.2 a, p.2 b) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      simp only [Complex.ofReal_re]
      exact Real.exp_le_one_iff.mpr he
    calc
      ‖H (p.1, p.2)‖ * ‖Complex.exp (((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
          pathCode p.1 1 (p.2 a, p.2 b) : ℝ) : ℂ)‖
          ≤ ‖H‖ * 1 := mul_le_mul (by simpa using H.norm_coe_le_norm (p.1, p.2)) hexp_norm
            (norm_nonneg _) (norm_nonneg _)
      _ = ‖H‖ := mul_one _
  have hFp_int : Integrable Fp (Q.prod (labelLimitTimeLaw q)) :=
    integrable_of_norm_le_ae hFp_aesm hFp_bound
  rw [MeasureTheory.integral_prod _ hFp_int]
  have hinner : ∀ᵐ f ∂Q,
      (∫ V : Fin q → I, Fp (f, V) ∂(labelLimitTimeLaw q)) =
        ∫ V : Fin q → I, H (f, V) * Complex.exp (((1 / 4) * ∑ a, ∑ b, u a * u b *
          pathLabelVar (1 / 3) f (min (V a) (V b)) (max (V a) (V b)) : ℝ) : ℂ)
          ∂(labelLimitTimeLaw q) := by
    filter_upwards with f
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp [Fp]
    simp [pathCode]
  rw [integral_congr_ae hinner]
  exact (integral_L_eq_integral_Q_exp hκ hjump u hu H).symm


end LabelLimitHelpers

end LevyMaps
