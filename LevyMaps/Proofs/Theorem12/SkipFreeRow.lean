module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Algebra.BigOperators.Field

/-!
# A row of degrees with prescribed large steps

A row `x` of `m` reals is replaced by a row of `n` degrees: an entry `x i` gives a step close to
`m ^ 3 |x i|`, or no step if this is smaller than `m`; steps `-1` are added so that the sum of the steps is
`-1`. The degrees other than `0` and `1` are then larger than `m`, and after division of the steps by
`m ^ 3` the sums, the energies and the entries are almost unchanged.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

/-- The step `⌊m ^ 3 |x|⌋`, or `0` if it is smaller than `m`. -/
def skipFreeStep (m : ℕ) (x : ℝ) : ℕ := if m ≤ ⌊(m : ℝ) ^ 3 * |x|⌋₊ then ⌊(m : ℝ) ^ 3 * |x|⌋₊ else 0

/-- The row of `n` degrees associated with the row `x` of `m` reals: first the degrees of the steps
`skipFreeStep m (x i)`, then zeros until the sum of the steps is `-1`, then ones. If `n` is too small,
one zero followed by ones. -/
def skipFreeRow {m : ℕ} (n : ℕ) (x : Fin m → ℝ) (i : Fin n) : ℕ :=
  if m + ∑ l, skipFreeStep m (x l) + 1 ≤ n then
    if h : (i : ℕ) < m then skipFreeStep m (x ⟨i, h⟩) + 1
    else if (i : ℕ) < m + ∑ l, skipFreeStep m (x l) + 1 then 0 else 1
  else if (i : ℕ) = 0 then 0 else 1

private lemma le_skipFreeStep_of_ne_zero {m : ℕ} {x : ℝ} (h : skipFreeStep m x ≠ 0) :
    m ≤ skipFreeStep m x := by
  unfold skipFreeStep at h ⊢
  by_cases hc : m ≤ ⌊(m : ℝ) ^ 3 * |x|⌋₊
  · simp [hc]
  · simp [hc] at h

private lemma cast_skipFreeStep_le (m : ℕ) (x : ℝ) :
    (skipFreeStep m x : ℝ) ≤ (m : ℝ) ^ 3 * |x| := by
  unfold skipFreeStep
  by_cases hc : m ≤ ⌊(m : ℝ) ^ 3 * |x|⌋₊
  · rw [ite_eq_left hc]
    exact Nat.floor_le (by positivity)
  · rw [ite_eq_right hc, Nat.cast_zero]
    positivity

private lemma abs_sub_skipFreeStep_le (m : ℕ) (hm : 1 ≤ m) (x : ℝ) :
    |(m : ℝ) ^ 3 * |x| - (skipFreeStep m x : ℝ)| ≤ (m : ℝ) + 1 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  unfold skipFreeStep
  by_cases hc : m ≤ ⌊(m : ℝ) ^ 3 * |x|⌋₊
  · rw [ite_eq_left hc]
    have hle : ((⌊(m : ℝ) ^ 3 * |x|⌋₊ : ℕ) : ℝ) ≤ (m : ℝ) ^ 3 * |x| :=
      Nat.floor_le (by positivity)
    have hlt : (m : ℝ) ^ 3 * |x| < (⌊(m : ℝ) ^ 3 * |x|⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one ((m : ℝ) ^ 3 * |x|)
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  · rw [ite_eq_right hc]
    have hfloor_lt : ⌊(m : ℝ) ^ 3 * |x|⌋₊ < m := Nat.lt_of_not_le hc
    have hlt_floor : (m : ℝ) ^ 3 * |x| < (⌊(m : ℝ) ^ 3 * |x|⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one ((m : ℝ) ^ 3 * |x|)
    have hcast : (⌊(m : ℝ) ^ 3 * |x|⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hfloor_lt : ⌊(m : ℝ) ^ 3 * |x|⌋₊ + 1 ≤ m)
    have hnonneg : 0 ≤ (m : ℝ) ^ 3 * |x| := by positivity
    rw [Nat.cast_zero, sub_zero, abs_of_nonneg hnonneg]
    linarith

private lemma abs_abs_sub_skipFreeStep_div_le {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    |(|x| - (skipFreeStep m x : ℝ) / (m : ℝ) ^ 3)| ≤ ((m : ℝ) + 1) / (m : ℝ) ^ 3 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hrpos : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  have h := abs_sub_skipFreeStep_le m hm x
  have h1 : |x| - (skipFreeStep m x : ℝ) / (m : ℝ) ^ 3 =
      ((m : ℝ) ^ 3 * |x| - (skipFreeStep m x : ℝ)) / (m : ℝ) ^ 3 := by
    field_simp [hrpos.ne']
  rw [h1, abs_div, abs_of_pos hrpos]
  exact div_le_div_of_nonneg_right h hrpos.le

private lemma abs_sub_abs_le_max {x δ : ℝ} (h : -δ ≤ x) :
    |(x - |x|)| ≤ 2 * max δ 0 := by
  have hmax0 : 0 ≤ max δ 0 := le_max_right _ _
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, sub_self, abs_zero]
    linarith
  · have hxneg : x - |x| = 2 * x := by
      rw [abs_of_nonpos hx]
      ring
    have hnegx : -x ≤ max δ 0 := le_trans (by linarith) (le_max_left δ 0)
    rw [hxneg, abs_of_nonpos (by linarith : 2 * x ≤ 0)]
    linarith

private lemma abs_sq_sub_skipFreeStep_div_sq_le {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    |x ^ 2 - ((skipFreeStep m x : ℝ) / (m : ℝ) ^ 3) ^ 2| ≤
      2 * (((m : ℝ) + 1) / (m : ℝ) ^ 3) * |x| := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hrpos : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  set r : ℝ := (m : ℝ) ^ 3 with hr
  set a : ℝ := (skipFreeStep m x : ℝ) with ha
  have hround : |(|x| - a / r)| ≤ ((m : ℝ) + 1) / r := by
    simpa [r, a] using abs_abs_sub_skipFreeStep_div_le hm x
  have hle : a / r ≤ |x| := by
    rw [div_le_iff₀ hrpos]
    have h := cast_skipFreeStep_le m x
    simpa [a, r, mul_comm] using h
  have hsum_le : |x| + a / r ≤ 2 * |x| := by linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hnonneg : 0 ≤ |x| + a / r := by positivity
  have hfac : |x| ^ 2 - (a / r) ^ 2 = (|x| - a / r) * (|x| + a / r) := by ring
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  calc
    |x ^ 2 - (a / r) ^ 2|
        = |(|x| ^ 2 - (a / r) ^ 2)| := by rw [hx2]
    _ = |(|x| - a / r)| * (|x| + a / r) := by
          rw [hfac, abs_mul, abs_of_nonneg hnonneg]
    _ ≤ ((m : ℝ) + 1) / r * (2 * |x|) := by
          exact mul_le_mul hround hsum_le hnonneg (by positivity)
    _ = 2 * (((m : ℝ) + 1) / r) * |x| := by ring

private lemma sum_abs_le_sqrt_mul_sqrt {m : ℕ} {x : Fin m → ℝ} {K : ℝ}
    (hx : ∑ i, x i ^ 2 ≤ K) :
    ∑ i, |x i| ≤ Real.sqrt (max K 0) * Real.sqrt (m : ℝ) := by
  have hsq : ∑ i, x i ^ 2 ≤ max K 0 := le_trans hx (le_max_left K 0)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s := Finset.univ)
    (f := fun i : Fin m => |x i|) (g := fun _ : Fin m => (1 : ℝ))
  have hcs' : ∑ i : Fin m, |x i| ≤
      Real.sqrt (∑ i : Fin m, x i ^ 2) * Real.sqrt (m : ℝ) := by
    simpa [sq_abs, Finset.sum_const, Fintype.card_fin] using hcs
  calc ∑ i, |x i| ≤ Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (m : ℝ) := hcs'
    _ ≤ Real.sqrt (max K 0) * Real.sqrt (m : ℝ) := by
          gcongr

private lemma sum_range_three {α : Type*} [AddCommMonoid α] (f : ℕ → α) {m P n : ℕ}
    (h : m + P + 1 ≤ n) :
    ∑ k ∈ Finset.range n, f k =
      (∑ k ∈ Finset.range m, f k) +
        (∑ j ∈ Finset.range (P + 1), f (m + j)) +
        (∑ j ∈ Finset.range (n - (m + P + 1)), f (m + P + 1 + j)) := by
  have hn : n = m + P + 1 + (n - (m + P + 1)) := by omega
  conv_lhs => rw [hn]
  rw [Finset.sum_range_add f (m + P + 1) (n - (m + P + 1))]
  have hsplit : (∑ k ∈ Finset.range (m + P + 1), f k) =
      (∑ k ∈ Finset.range m, f k) + (∑ j ∈ Finset.range (P + 1), f (m + j)) := by
    simpa [Nat.add_assoc] using Finset.sum_range_add f m (P + 1)
  rw [hsplit]

private lemma skipFreeRow_of_lt {m n : ℕ} {x : Fin m → ℝ}
    (h : m + ∑ l, skipFreeStep m (x l) + 1 ≤ n) {k : ℕ} (hkm : k < m) (hkn : k < n) :
    skipFreeRow n x ⟨k, hkn⟩ = skipFreeStep m (x ⟨k, hkm⟩) + 1 := by
  simp [skipFreeRow, h, hkm]

private lemma skipFreeRow_eq_zero_of_mid {m n : ℕ} {x : Fin m → ℝ}
    (h : m + ∑ l, skipFreeStep m (x l) + 1 ≤ n) {k : ℕ} (hkm : ¬ k < m) (hkn : k < n)
    (hkmid : k < m + ∑ l, skipFreeStep m (x l) + 1) :
    skipFreeRow n x ⟨k, hkn⟩ = 0 := by
  simp [skipFreeRow, h, hkm, hkmid]

private lemma skipFreeRow_eq_one_of_ge {m n : ℕ} {x : Fin m → ℝ}
    (h : m + ∑ l, skipFreeStep m (x l) + 1 ≤ n) {k : ℕ} (hkm : ¬ k < m) (hkn : k < n)
    (hkmid : ¬ k < m + ∑ l, skipFreeStep m (x l) + 1) :
    skipFreeRow n x ⟨k, hkn⟩ = 1 := by
  simp [skipFreeRow, h, hkm, hkmid]

private lemma skipFreeRow_of_not_le {m n : ℕ} {x : Fin m → ℝ}
    (h : ¬ m + ∑ l, skipFreeStep m (x l) + 1 ≤ n) {k : ℕ} (hkn : k < n) :
    skipFreeRow n x ⟨k, hkn⟩ = if k = 0 then 0 else 1 := by
  simp [skipFreeRow, h]

private lemma sum_sq_skipFreeRow_div_eq {m n : ℕ} {x : Fin m → ℝ}
    (h : m + ∑ l, skipFreeStep m (x l) + 1 ≤ n) :
    ∑ i : Fin n, (((skipFreeRow n x i : ℝ) - 1) / (m : ℝ) ^ 3) ^ 2 =
      (∑ l : Fin m, ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2) +
        ((((∑ l : Fin m, skipFreeStep m (x l)) + 1 : ℕ) : ℝ) / ((m : ℝ) ^ 3) ^ 2) := by
  classical
  set r : ℝ := (m : ℝ) ^ 3 with hr
  set P : ℕ := ∑ l, skipFreeStep m (x l) with hP
  have h' : m + P + 1 ≤ n := by simpa [hP] using h
  let F : ℕ → ℝ := fun k =>
    if hk : k < n then (((skipFreeRow n x ⟨k, hk⟩ : ℝ) - 1) / r) ^ 2 else 0
  have hFsum : ∑ i : Fin n, (((skipFreeRow n x i : ℝ) - 1) / r) ^ 2 =
      ∑ k ∈ Finset.range n, F k := by
    simpa [F] using Finset.sum_fin_eq_sum_range
      (fun i : Fin n => (((skipFreeRow n x i : ℝ) - 1) / r) ^ 2)
  rw [hFsum, sum_range_three F h']
  have hfirst : ∑ k ∈ Finset.range m, F k =
      ∑ l : Fin m, ((skipFreeStep m (x l) : ℝ) / r) ^ 2 := by
    let G : ℕ → ℝ := fun k =>
      if hk : k < m then ((skipFreeStep m (x ⟨k, hk⟩) : ℝ) / r) ^ 2 else 0
    have hG : ∑ k ∈ Finset.range m, G k =
        ∑ l : Fin m, ((skipFreeStep m (x l) : ℝ) / r) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range G m]
      refine Finset.sum_congr rfl ?_
      intro l _
      simp [G, l.isLt]
    have hEq : ∑ k ∈ Finset.range m, F k = ∑ k ∈ Finset.range m, G k := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hkm := Finset.mem_range.mp hk
      have hkn : k < n := by omega
      have hval := skipFreeRow_of_lt h hkm hkn
      simp only [F, G, dite_eq_left hkn, dite_eq_left hkm, hval, Nat.cast_add, Nat.cast_one]
      ring
    exact hEq.trans hG
  have hsecond : ∑ j ∈ Finset.range (P + 1), F (m + j) =
      ((P + 1 : ℕ) : ℝ) / r ^ 2 := by
    have hterm : ∀ j ∈ Finset.range (P + 1), F (m + j) = (1 : ℝ) / r ^ 2 := by
      intro j hj
      have hjlt : j < P + 1 := Finset.mem_range.mp hj
      have hkn : m + j < n := by omega
      have hkm : ¬ m + j < m := by omega
      have hmid : m + j < m + P + 1 := by omega
      have hrawmid : m + j < m + ∑ l, skipFreeStep m (x l) + 1 := by simpa [hP] using hmid
      have hval := skipFreeRow_eq_zero_of_mid h hkm hkn hrawmid
      simp only [F, dite_eq_left hkn, hval, Nat.cast_zero, zero_sub]
      rw [div_pow]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hthird : ∑ j ∈ Finset.range (n - (m + P + 1)), F (m + P + 1 + j) = 0 := by
    have hterm : ∀ j ∈ Finset.range (n - (m + P + 1)),
        F (m + P + 1 + j) = 0 := by
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      have hkn : m + P + 1 + j < n := by omega
      have hkm : ¬ m + P + 1 + j < m := by omega
      have hmid : ¬ m + P + 1 + j < m + P + 1 := by omega
      have hrawmid : ¬ m + P + 1 + j < m + ∑ l, skipFreeStep m (x l) + 1 := by
        simpa [hP] using hmid
      have hval := skipFreeRow_eq_one_of_ge h hkm hkn hrawmid
      simp only [F, dite_eq_left hkn, hval]
      norm_num
    rw [Finset.sum_eq_zero hterm]
  rw [hfirst, hsecond, hthird]
  ring

private lemma entry_skipFreeRow_close {m : ℕ} (hm : 1 ≤ m) {x : Fin m → ℝ} {δ : ℝ}
    (hδ : ∀ i, -δ ≤ x i)
    (hcase : m + ∑ l, skipFreeStep m (x l) + 1 ≤ m ^ 5) :
    ∀ i : Fin (m ^ 5),
      |(if h : (i : ℕ) < m then x ⟨i, h⟩ else 0) -
        (((skipFreeRow (m ^ 5) x i : ℝ) - 1) / (m : ℝ) ^ 3)| ≤
        ((m : ℝ) + 1) / (m : ℝ) ^ 3 + 2 * max δ 0 := by
  intro i
  by_cases hi : (i : ℕ) < m
  · simp only [dite_eq_left hi]
    have hrow := skipFreeRow_of_lt hcase hi i.isLt
    rw [hrow]
    have hcast : (((skipFreeStep m (x ⟨i, hi⟩) + 1 : ℕ) : ℝ) - 1) =
        (skipFreeStep m (x ⟨i, hi⟩) : ℝ) := by
      push_cast
      ring
    rw [hcast]
    have hround := abs_abs_sub_skipFreeStep_div_le hm (x ⟨i, hi⟩)
    have habs := abs_sub_abs_le_max (hδ ⟨i, hi⟩)
    have htri : |x ⟨i, hi⟩ - (skipFreeStep m (x ⟨i, hi⟩) : ℝ) / (m : ℝ) ^ 3| ≤
        |(x ⟨i, hi⟩ - |x ⟨i, hi⟩|)| +
          |(|x ⟨i, hi⟩| - (skipFreeStep m (x ⟨i, hi⟩) : ℝ) / (m : ℝ) ^ 3)| := by
      have h := abs_add_le (x ⟨i, hi⟩ - |x ⟨i, hi⟩|)
        (|x ⟨i, hi⟩| - (skipFreeStep m (x ⟨i, hi⟩) : ℝ) / (m : ℝ) ^ 3)
      have hsum : (x ⟨i, hi⟩ - |x ⟨i, hi⟩|) +
          (|x ⟨i, hi⟩| - (skipFreeStep m (x ⟨i, hi⟩) : ℝ) / (m : ℝ) ^ 3) =
          x ⟨i, hi⟩ - (skipFreeStep m (x ⟨i, hi⟩) : ℝ) / (m : ℝ) ^ 3 := by ring
      rwa [hsum] at h
    linarith
  · rw [dite_eq_right hi]
    by_cases hmid : (i : ℕ) < m + ∑ l, skipFreeStep m (x l) + 1
    · have hrow := skipFreeRow_eq_zero_of_mid hcase hi i.isLt hmid
      rw [hrow]
      have hval : |(0 : ℝ) - (((0 : ℕ) : ℝ) - 1) / (m : ℝ) ^ 3| = 1 / (m : ℝ) ^ 3 := by
        have hpos : (0 : ℝ) - (((0 : ℕ) : ℝ) - 1) / (m : ℝ) ^ 3 =
            1 / (m : ℝ) ^ 3 := by
          push_cast
          ring
        rw [hpos, abs_of_pos (by positivity)]
      rw [hval]
      have hone_le : 1 / (m : ℝ) ^ 3 ≤ ((m : ℝ) + 1) / (m : ℝ) ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      have hmax0 : 0 ≤ max δ 0 := le_max_right _ _
      linarith
    · have hrow := skipFreeRow_eq_one_of_ge hcase hi i.isLt hmid
      rw [hrow]
      have hval : (0 : ℝ) - (((1 : ℕ) : ℝ) - 1) / (m : ℝ) ^ 3 = 0 := by
        push_cast
        ring
      rw [hval, abs_zero]
      have hnonneg : 0 ≤ ((m : ℝ) + 1) / (m : ℝ) ^ 3 := by positivity
      have hmax0 : 0 ≤ max δ 0 := le_max_right _ _
      linarith


theorem sum_skipFreeRow {m n : ℕ} (hn : 1 ≤ n) (x : Fin m → ℝ) : ∑ i, skipFreeRow n x i + 1 = n := by
  classical
  set P : ℕ := ∑ l, skipFreeStep m (x l) with hP
  let F : ℕ → ℕ := fun k => if hk : k < n then skipFreeRow n x ⟨k, hk⟩ else 0
  have hFsum : (∑ i : Fin n, skipFreeRow n x i) = ∑ k ∈ Finset.range n, F k := by
    simpa [F] using Finset.sum_fin_eq_sum_range (fun i : Fin n => skipFreeRow n x i)
  rw [hFsum]
  by_cases hcase : m + P + 1 ≤ n
  · have hraw : m + ∑ l, skipFreeStep m (x l) + 1 ≤ n := by simpa [hP] using hcase
    rw [sum_range_three F hcase]
    have hfirst : ∑ k ∈ Finset.range m, F k = P + m := by
      let G : ℕ → ℕ := fun k =>
        if hk : k < m then skipFreeStep m (x ⟨k, hk⟩) + 1 else 0
      have hG : ∑ k ∈ Finset.range m, G k = ∑ l : Fin m, (skipFreeStep m (x l) + 1) := by
        rw [← Fin.sum_univ_eq_sum_range G m]
        refine Finset.sum_congr rfl ?_
        intro l _
        simp [G, l.isLt]
      have hEq : ∑ k ∈ Finset.range m, F k = ∑ k ∈ Finset.range m, G k := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hkm := Finset.mem_range.mp hk
        have hkn : k < n := by omega
        have hval := skipFreeRow_of_lt hraw hkm hkn
        simp only [F, G, dite_eq_left hkn, dite_eq_left hkm, hval]
      calc ∑ k ∈ Finset.range m, F k = ∑ k ∈ Finset.range m, G k := hEq
        _ = ∑ l : Fin m, (skipFreeStep m (x l) + 1) := hG
        _ = P + m := by
              rw [Finset.sum_add_distrib, hP]
              simp
    have hsecond : ∑ j ∈ Finset.range (P + 1), F (m + j) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      have hjlt : j < P + 1 := Finset.mem_range.mp hj
      have hkn : m + j < n := by omega
      have hkm : ¬ m + j < m := by omega
      have hmid : m + j < m + P + 1 := by omega
      have hrawmid : m + j < m + ∑ l, skipFreeStep m (x l) + 1 := by simpa [hP] using hmid
      have hval := skipFreeRow_eq_zero_of_mid hraw hkm hkn hrawmid
      simp only [F, dite_eq_left hkn, hval]
    have hthird : ∑ j ∈ Finset.range (n - (m + P + 1)), F (m + P + 1 + j) =
        n - (m + P + 1) := by
      have hterm : ∀ j ∈ Finset.range (n - (m + P + 1)),
          F (m + P + 1 + j) = 1 := by
        intro j hj
        have hjlt := Finset.mem_range.mp hj
        have hkn : m + P + 1 + j < n := by omega
        have hkm : ¬ m + P + 1 + j < m := by omega
        have hmid : ¬ m + P + 1 + j < m + P + 1 := by omega
        have hrawmid : ¬ m + P + 1 + j < m + ∑ l, skipFreeStep m (x l) + 1 := by
          simpa [hP] using hmid
        have hval := skipFreeRow_eq_one_of_ge hraw hkm hkn hrawmid
        simp only [F, dite_eq_left hkn, hval]
      rw [Finset.sum_congr rfl hterm]
      simp
    rw [hfirst, hsecond, hthird]
    omega
  · have hraw : ¬ m + ∑ l, skipFreeStep m (x l) + 1 ≤ n := by simpa [hP] using hcase
    have hterm : ∀ k ∈ Finset.range n, F k = if k = 0 then 0 else 1 := by
      intro k hk
      have hkn := Finset.mem_range.mp hk
      have hval := skipFreeRow_of_not_le hraw hkn
      simp only [F, dite_eq_left hkn, hval]
    rw [Finset.sum_congr rfl hterm]
    cases n with
    | zero => omega
    | succ N =>
        rw [Finset.sum_range_succ']
        simp

private lemma sum_skipFreeRow_sub_one {m n : ℕ} (hn : 1 ≤ n) (x : Fin m → ℝ) :
    ∑ i : Fin n, ((skipFreeRow n x i : ℝ) - 1) = -1 := by
  have hnat : ∑ i : Fin n, skipFreeRow n x i = n - 1 := by
    have := sum_skipFreeRow hn x
    omega
  have hreal : ∑ i : Fin n, (skipFreeRow n x i : ℝ) = (n : ℝ) - 1 := by
    rw [← Nat.cast_sum, hnat, Nat.cast_sub hn]
    simp
  rw [Finset.sum_sub_distrib, hreal]
  simp

theorem skipFreeRow_le_one_or {m n : ℕ} (x : Fin m → ℝ) (i : Fin n) :
    skipFreeRow n x i ≤ 1 ∨ m ≤ skipFreeRow n x i := by
  unfold skipFreeRow
  by_cases h1 : m + ∑ l, skipFreeStep m (x l) + 1 ≤ n
  · rw [ite_eq_left h1]
    by_cases h2 : (i : ℕ) < m
    · rw [dite_eq_left h2]
      by_cases ha : skipFreeStep m (x ⟨i, h2⟩) = 0
      · left
        simp [ha]
      · right
        have := le_skipFreeStep_of_ne_zero ha
        omega
    · rw [dite_eq_right h2]
      split_ifs
      · left; omega
      · left; omega
  · rw [ite_eq_right h1]
    split_ifs <;> (left; omega)

private lemma measurable_skipFreeStep (m : ℕ) :
    Measurable (fun x : ℝ => skipFreeStep m x) := by
  unfold skipFreeStep
  have hfloor : Measurable (fun x : ℝ => ⌊(m : ℝ) ^ 3 * |x|⌋₊) :=
    (measurable_const.mul continuous_abs.measurable).nat_floor
  have hset : MeasurableSet {x : ℝ | m ≤ ⌊(m : ℝ) ^ 3 * |x|⌋₊} := by
    simpa using hfloor (show MeasurableSet {n : ℕ | m ≤ n} from MeasurableSet.of_discrete)
  exact Measurable.ite hset hfloor measurable_const

private lemma measurable_skipFreeSum (m : ℕ) :
    Measurable (fun x : Fin m → ℝ => ∑ l, skipFreeStep m (x l)) := by
  have h : Measurable (fun x : Fin m → ℝ => ∑ l : Fin m, skipFreeStep m (x l)) := by
    simpa using Finset.measurable_sum (s := Finset.univ)
      (f := fun l : Fin m => fun x : Fin m → ℝ => skipFreeStep m (x l))
      (fun l _ => (measurable_skipFreeStep m).comp
        (measurable_pi_apply (X := fun _ : Fin m => ℝ) l))
  exact h

theorem measurable_skipFreeRow (m n : ℕ) : Measurable (skipFreeRow n : (Fin m → ℝ) → Fin n → ℕ) := by
  classical
  rw [measurable_pi_iff]
  intro i
  let P : (Fin m → ℝ) → ℕ := fun x => ∑ l, skipFreeStep m (x l)
  have hP : Measurable P := measurable_skipFreeSum m
  let Q : (Fin m → ℝ) → ℕ := fun x => m + P x + 1
  have hQ : Measurable Q := (hP.const_add m).add_const 1
  have houter : MeasurableSet {x : Fin m → ℝ | m + ∑ l, skipFreeStep m (x l) + 1 ≤ n} := by
    have hpre : MeasurableSet (Q ⁻¹' {k : ℕ | k ≤ n}) :=
      hQ (show MeasurableSet {k : ℕ | k ≤ n} from MeasurableSet.of_discrete)
    simpa [Q, P] using hpre
  have hmid : MeasurableSet {x : Fin m → ℝ | (i : ℕ) < m + ∑ l, skipFreeStep m (x l) + 1} := by
    have hpre : MeasurableSet (Q ⁻¹' {k : ℕ | (i : ℕ) < k}) :=
      hQ (show MeasurableSet {k : ℕ | (i : ℕ) < k} from MeasurableSet.of_discrete)
    simpa [Q, P] using hpre
  by_cases hi : (i : ℕ) < m
  · have hfunc : (fun x : Fin m → ℝ => skipFreeRow n x i) =
        fun x => if m + ∑ l, skipFreeStep m (x l) + 1 ≤ n then
          skipFreeStep m (x ⟨i, hi⟩) + 1
        else if (i : ℕ) = 0 then 0 else 1 := by
      funext x
      simp only [skipFreeRow, dite_eq_left hi]
    have hA : Measurable (fun x : Fin m → ℝ => skipFreeStep m (x ⟨i, hi⟩) + 1) :=
      ((measurable_skipFreeStep m).comp (measurable_pi_apply (X := fun _ : Fin m => ℝ) ⟨i, hi⟩)).add_const 1
    have hB : Measurable (fun x : Fin m → ℝ => if (i : ℕ) = 0 then 0 else 1) := measurable_const
    rw [hfunc]
    exact Measurable.ite houter hA hB
  · have hfunc : (fun x : Fin m → ℝ => skipFreeRow n x i) =
        fun x => if m + ∑ l, skipFreeStep m (x l) + 1 ≤ n then
          (if (i : ℕ) < m + ∑ l, skipFreeStep m (x l) + 1 then 0 else 1)
        else if (i : ℕ) = 0 then 0 else 1 := by
      funext x
      simp only [skipFreeRow, dite_eq_right hi]
    have hinner : Measurable (fun x : Fin m → ℝ =>
        if (i : ℕ) < m + ∑ l, skipFreeStep m (x l) + 1 then 0 else 1) :=
      Measurable.ite hmid measurable_const measurable_const
    have hB : Measurable (fun x : Fin m → ℝ => if (i : ℕ) = 0 then 0 else 1) := measurable_const
    rw [hfunc]
    exact Measurable.ite houter hinner hB

/-- For `m` large, uniformly over the rows of bounded energy, the row of `m ^ 5` degrees has after scaling
almost the same energy and entries, the latter up to twice the largest negative part, and its sum is
almost `0`. -/
theorem exists_forall_skipFreeRow_close (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ x : Fin m → ℝ, ∑ i, x i ^ 2 ≤ K → ∀ δ : ℝ, (∀ i, -δ ≤ x i) →
      |∑ i, ((skipFreeRow (m ^ 5) x i : ℝ) - 1) / (m : ℝ) ^ 3| ≤ ε ∧
      |∑ i, x i ^ 2 - ∑ i, (((skipFreeRow (m ^ 5) x i : ℝ) - 1) / (m : ℝ) ^ 3) ^ 2| ≤ ε ∧
      ∀ i : Fin (m ^ 5), |(if h : (i : ℕ) < m then x ⟨i, h⟩ else 0) -
        ((skipFreeRow (m ^ 5) x i : ℝ) - 1) / (m : ℝ) ^ 3| ≤ ε + 2 * max δ 0 := by
  classical
  let K' : ℝ := max K 0
  let C : ℝ := Real.sqrt K'
  have hC0 : 0 ≤ C := Real.sqrt_nonneg K'
  let M0 : ℝ := max 2 (max (4 * C + 1) (max (20 * C / ε + 1) (4 / ε + 1)))
  refine ⟨Nat.ceil M0, ?_⟩
  intro m hmM x hx δ hδ
  have hM0_le : M0 ≤ (m : ℝ) := le_trans (Nat.le_ceil M0) (by exact_mod_cast hmM)
  have hm2R : (2 : ℝ) ≤ m := le_trans (le_max_left _ _) hM0_le
  have hm1R : (1 : ℝ) ≤ m := by linarith
  have hm1N : 1 ≤ m := by exact_mod_cast hm1R
  have hmpos : (0 : ℝ) < m := by linarith
  have hA1 : 4 * C + 1 ≤ (m : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM0_le)
  have hA2 : 20 * C / ε + 1 ≤ (m : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hM0_le))
  have hA3 : 4 / ε + 1 ≤ (m : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) hM0_le))
  have hC_le : C ≤ (m : ℝ) / 4 := by linarith
  have hfive : 5 * C / (m : ℝ) ≤ ε / 4 := by
    have h20 : 20 * C / ε ≤ (m : ℝ) := by linarith
    have hmul : 20 * C ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp h20
    rw [div_le_iff₀ hmpos]
    nlinarith
  have hinv : 1 / (m : ℝ) ≤ ε / 4 := by
    have h4 : 4 / ε ≤ (m : ℝ) := by linarith
    have hmul : 4 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp h4
    rw [div_le_iff₀ hmpos]
    nlinarith
  have h1plus : ((m : ℝ) + 1) / (m : ℝ) ^ 3 ≤ ε := by
    have hmul4 : 4 ≤ (m : ℝ) * ε := by
      have := (div_le_iff₀ hmpos).mp hinv
      linarith
    have hden : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
    rw [div_le_iff₀ hden]
    have hlow : 4 * (m : ℝ) ^ 2 ≤ ε * (m : ℝ) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_right hmul4 (sq_nonneg (m : ℝ))
      nlinarith
    have hquad : (m : ℝ) + 1 ≤ 4 * (m : ℝ) ^ 2 := by nlinarith [hm2R]
    linarith
  have hinv6 : 1 / (m : ℝ) ^ 6 ≤ ε / 4 := by
    have hm_le_m6 : (m : ℝ) ≤ (m : ℝ) ^ 6 := by
      have := pow_le_pow_right₀ hm1R (show 1 ≤ 6 by norm_num)
      simpa using this
    have hrecip : 1 / (m : ℝ) ^ 6 ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le hmpos hm_le_m6
    linarith
  have hs : ∑ l : Fin m, |x l| ≤ C * Real.sqrt (m : ℝ) := by
    simpa [C, K'] using sum_abs_le_sqrt_mul_sqrt (m := m) (x := x) (K := K) hx
  have hP_le : (((∑ l : Fin m, skipFreeStep m (x l)) : ℕ) : ℝ) ≤
      (m : ℝ) ^ 3 * (C * Real.sqrt (m : ℝ)) := by
    calc (((∑ l : Fin m, skipFreeStep m (x l)) : ℕ) : ℝ)
        = ∑ l : Fin m, (skipFreeStep m (x l) : ℝ) := by simp
      _ ≤ ∑ l : Fin m, ((m : ℝ) ^ 3 * |x l|) :=
            Finset.sum_le_sum (fun l _ => cast_skipFreeStep_le m (x l))
      _ = (m : ℝ) ^ 3 * ∑ l : Fin m, |x l| := by rw [Finset.mul_sum]
      _ ≤ (m : ℝ) ^ 3 * (C * Real.sqrt (m : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
    rw [Real.sqrt_le_self_iff]
    exact Or.inr hm1R
  have hP_le' : (((∑ l : Fin m, skipFreeStep m (x l)) : ℕ) : ℝ) ≤ C * (m : ℝ) ^ 4 := by
    calc (((∑ l : Fin m, skipFreeStep m (x l)) : ℕ) : ℝ)
        ≤ (m : ℝ) ^ 3 * (C * Real.sqrt (m : ℝ)) := hP_le
      _ ≤ (m : ℝ) ^ 3 * (C * (m : ℝ)) := by
            have hinner : C * Real.sqrt (m : ℝ) ≤ C * (m : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_le hC0
            exact mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = C * (m : ℝ) ^ 4 := by ring
  have hsq_ge : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith [sq_nonneg ((m : ℝ) - 2), hm2R]
  have hfourth_ge : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
    nlinarith [sq_nonneg ((m : ℝ) ^ 2 - 4), hsq_ge]
  have hm5_ge : 16 * (m : ℝ) ≤ (m : ℝ) ^ 5 := by
    have hm_nonneg : 0 ≤ (m : ℝ) := by linarith
    calc 16 * (m : ℝ) ≤ (m : ℝ) ^ 4 * (m : ℝ) :=
          mul_le_mul_of_nonneg_right hfourth_ge hm_nonneg
      _ = (m : ℝ) ^ 5 := by ring
  have hm1plus : (m : ℝ) + 1 ≤ 3 / 4 * (m : ℝ) ^ 5 := by
    have h1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    have h2 : 2 * (m : ℝ) ≤ 3 / 4 * (16 * (m : ℝ)) := by linarith
    have h3 : 3 / 4 * (16 * (m : ℝ)) ≤ 3 / 4 * (m : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_left hm5_ge (by norm_num)
    linarith
  have hC_term : C * (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 5 / 4 := by
    have hm4_nonneg : 0 ≤ (m : ℝ) ^ 4 := by positivity
    calc C * (m : ℝ) ^ 4 ≤ ((m : ℝ) / 4) * (m : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right hC_le hm4_nonneg
      _ = (m : ℝ) ^ 5 / 4 := by ring
  have hcase_real : (m : ℝ) + (((∑ l : Fin m, skipFreeStep m (x l)) : ℕ) : ℝ) + 1 ≤
      (m : ℝ) ^ 5 := by
    linarith [hP_le', hC_term, hm1plus]
  have hcase_raw : m + ∑ l, skipFreeStep m (x l) + 1 ≤ m ^ 5 := by
    exact_mod_cast hcase_real
  have hn : 1 ≤ m ^ 5 := by omega
  have hsum_sub := sum_skipFreeRow_sub_one hn x
  have hsum_y : ∑ i : Fin (m ^ 5), (((skipFreeRow (m ^ 5) x i : ℝ) - 1) / (m : ℝ) ^ 3) =
      (-1) / (m : ℝ) ^ 3 := by
    rw [← Finset.sum_div, hsum_sub]
  have hfirst_abs : |∑ i : Fin (m ^ 5),
        (((skipFreeRow (m ^ 5) x i : ℝ) - 1) / (m : ℝ) ^ 3)| = 1 / (m : ℝ) ^ 3 := by
    rw [hsum_y]
    have hrpos : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
    rw [abs_div, abs_of_pos hrpos]
    norm_num
  have hr_ge_m : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
    have := pow_le_pow_right₀ hm1R (show 1 ≤ 3 by norm_num)
    simpa using this
  have hrecip3 : 1 / (m : ℝ) ^ 3 ≤ 1 / (m : ℝ) :=
    one_div_le_one_div_of_le hmpos hr_ge_m
  have hfirst_le : 1 / (m : ℝ) ^ 3 ≤ ε := by linarith
  have hsq_formula : ∑ i : Fin (m ^ 5),
        (((skipFreeRow (m ^ 5) x i : ℝ) - 1) / (m : ℝ) ^ 3) ^ 2 =
      (∑ l : Fin m, ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2) +
        ((((∑ l : Fin m, skipFreeStep m (x l)) + 1 : ℕ) : ℝ) / ((m : ℝ) ^ 3) ^ 2) :=
    sum_sq_skipFreeRow_div_eq hcase_raw
  have hsum_term_bound : ∑ l : Fin m,
        |x l ^ 2 - ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2| ≤
      2 * (((m : ℝ) + 1) / (m : ℝ) ^ 3) * (C * Real.sqrt (m : ℝ)) := by
    calc ∑ l : Fin m, |x l ^ 2 - ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2|
        ≤ ∑ l : Fin m, 2 * (((m : ℝ) + 1) / (m : ℝ) ^ 3) * |x l| :=
          Finset.sum_le_sum (fun l _ => abs_sq_sub_skipFreeStep_div_sq_le hm1N (x l))
      _ = 2 * (((m : ℝ) + 1) / (m : ℝ) ^ 3) * (∑ l : Fin m, |x l|) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (((m : ℝ) + 1) / (m : ℝ) ^ 3) * (C * Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
  have hzero_bound : ((((∑ l : Fin m, skipFreeStep m (x l)) + 1 : ℕ) : ℝ) /
        ((m : ℝ) ^ 3) ^ 2) ≤
      ((m : ℝ) ^ 3 * (C * Real.sqrt (m : ℝ)) + 1) / ((m : ℝ) ^ 3) ^ 2 := by
    have hnum : (((∑ l : Fin m, skipFreeStep m (x l)) + 1 : ℕ) : ℝ) ≤
        (m : ℝ) ^ 3 * (C * Real.sqrt (m : ℝ)) + 1 := by
      have hcast : (((∑ l : Fin m, skipFreeStep m (x l)) + 1 : ℕ) : ℝ) =
          (((∑ l : Fin m, skipFreeStep m (x l)) : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith [hP_le]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hdiff_bound : |(∑ l : Fin m, x l ^ 2) -
        ∑ i : Fin (m ^ 5), (((skipFreeRow (m ^ 5) x i : ℝ) - 1) / (m : ℝ) ^ 3) ^ 2| ≤
      2 * (((m : ℝ) + 1) / (m : ℝ) ^ 3) * (C * Real.sqrt (m : ℝ)) +
        (((m : ℝ) ^ 3 * (C * Real.sqrt (m : ℝ)) + 1) / ((m : ℝ) ^ 3) ^ 2) := by
    have hsub : (∑ l : Fin m, x l ^ 2) -
          ∑ i : Fin (m ^ 5), (((skipFreeRow (m ^ 5) x i : ℝ) - 1) / (m : ℝ) ^ 3) ^ 2 =
          (∑ l : Fin m, (x l ^ 2 - ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2)) -
          ((((∑ l : Fin m, skipFreeStep m (x l)) + 1 : ℕ) : ℝ) / ((m : ℝ) ^ 3) ^ 2) := by
      rw [hsq_formula]
      have hdist : (∑ l : Fin m, (x l ^ 2 - ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2)) =
          (∑ l : Fin m, x l ^ 2) -
            (∑ l : Fin m, ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2) := by
        simp
      rw [hdist]
      ring
    rw [hsub]
    have htri : |(∑ l : Fin m, (x l ^ 2 - ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2)) -
          ((((∑ l : Fin m, skipFreeStep m (x l)) + 1 : ℕ) : ℝ) / ((m : ℝ) ^ 3) ^ 2)| ≤
        |∑ l : Fin m, (x l ^ 2 - ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2)| +
          ((((∑ l : Fin m, skipFreeStep m (x l)) + 1 : ℕ) : ℝ) / ((m : ℝ) ^ 3) ^ 2) := by
      let Z : ℝ := ((((∑ l : Fin m, skipFreeStep m (x l)) + 1 : ℕ) : ℝ) / ((m : ℝ) ^ 3) ^ 2)
      have h := abs_add_le (∑ l : Fin m, (x l ^ 2 - ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2)) (-Z)
      have h' : (∑ l : Fin m, (x l ^ 2 - ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2)) - Z =
          (∑ l : Fin m, (x l ^ 2 - ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2)) + (-Z) := by ring
      have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
      have hneg : |(-Z)| = Z := by rw [abs_neg, abs_of_nonneg hZ0]
      rw [← h', hneg] at h
      exact h
    have htri2 : |∑ l : Fin m, (x l ^ 2 - ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2)| ≤
        ∑ l : Fin m, |x l ^ 2 - ((skipFreeStep m (x l) : ℝ) / (m : ℝ) ^ 3) ^ 2| :=
      Finset.abs_sum_le_sum_abs _ _
    exact le_trans htri (by linarith [htri2, hsum_term_bound, hzero_bound])
  have hterm1 : 2 * (((m : ℝ) + 1) / (m : ℝ) ^ 3) * (C * Real.sqrt (m : ℝ)) ≤
      4 * C / (m : ℝ) := by
    have hsqrt_mul : C * Real.sqrt (m : ℝ) ≤ C * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hsqrt_le hC0
    have h1 : 2 * (((m : ℝ) + 1) / (m : ℝ) ^ 3) * (C * Real.sqrt (m : ℝ)) ≤
        2 * (((m : ℝ) + 1) / (m : ℝ) ^ 3) * (C * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_mul (by positivity)
    have h2 : 2 * (((m : ℝ) + 1) / (m : ℝ) ^ 3) * (C * (m : ℝ)) =
        2 * ((m : ℝ) + 1) * C / (m : ℝ) ^ 2 := by
      field_simp [hmpos.ne']
    have h3 : 2 * ((m : ℝ) + 1) * C / (m : ℝ) ^ 2 ≤ 4 * C / (m : ℝ) := by
      have hm1le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
      have hmul : 2 * ((m : ℝ) + 1) * C ≤ 4 * (m : ℝ) * C := by nlinarith [hm1le, hC0]
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 2) hmpos]
      have hmul' := mul_le_mul_of_nonneg_right hmul hmpos.le
      have hrew : (4 * (m : ℝ) * C) * (m : ℝ) = 4 * C * (m : ℝ) ^ 2 := by ring
      rwa [hrew] at hmul'
    exact le_trans h1 (le_trans (le_of_eq h2) h3)
  have hterm2 : ((m : ℝ) ^ 3 * (C * Real.sqrt (m : ℝ)) + 1) / ((m : ℝ) ^ 3) ^ 2 ≤
      C / (m : ℝ) + 1 / (m : ℝ) ^ 6 := by
    have hsplit : ((m : ℝ) ^ 3 * (C * Real.sqrt (m : ℝ)) + 1) / ((m : ℝ) ^ 3) ^ 2 =
        C * Real.sqrt (m : ℝ) / (m : ℝ) ^ 3 + 1 / (m : ℝ) ^ 6 := by
      have hpow : ((m : ℝ) ^ 3) ^ 2 = (m : ℝ) ^ 6 := by ring
      rw [hpow]
      field_simp [hmpos.ne']
    have hfirst : C * Real.sqrt (m : ℝ) / (m : ℝ) ^ 3 ≤ C / (m : ℝ) := by
      have hsqrt_mul : C * Real.sqrt (m : ℝ) ≤ C * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_le hC0
      have h1 : C * Real.sqrt (m : ℝ) / (m : ℝ) ^ 3 ≤ C * (m : ℝ) / (m : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right hsqrt_mul (by positivity)
      have h2 : C * (m : ℝ) / (m : ℝ) ^ 3 = C / (m : ℝ) ^ 2 := by
        field_simp [hmpos.ne']
      have hm_le_m2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
        have := pow_le_pow_right₀ hm1R (show 1 ≤ 2 by norm_num)
        simpa using this
      have hrec : 1 / (m : ℝ) ^ 2 ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hmpos hm_le_m2
      have h3 : C / (m : ℝ) ^ 2 ≤ C / (m : ℝ) := by
        calc C / (m : ℝ) ^ 2 = C * (1 / (m : ℝ) ^ 2) := by ring
          _ ≤ C * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hrec hC0
          _ = C / (m : ℝ) := by ring
      exact le_trans h1 (le_trans (le_of_eq h2) h3)
    rw [hsplit]
    exact add_le_add hfirst le_rfl
  have hE_le : 2 * (((m : ℝ) + 1) / (m : ℝ) ^ 3) * (C * Real.sqrt (m : ℝ)) +
        (((m : ℝ) ^ 3 * (C * Real.sqrt (m : ℝ)) + 1) / ((m : ℝ) ^ 3) ^ 2) ≤ ε := by
    calc 2 * (((m : ℝ) + 1) / (m : ℝ) ^ 3) * (C * Real.sqrt (m : ℝ)) +
          (((m : ℝ) ^ 3 * (C * Real.sqrt (m : ℝ)) + 1) / ((m : ℝ) ^ 3) ^ 2)
        ≤ 4 * C / (m : ℝ) + (C / (m : ℝ) + 1 / (m : ℝ) ^ 6) :=
          add_le_add hterm1 hterm2
      _ = 5 * C / (m : ℝ) + 1 / (m : ℝ) ^ 6 := by ring
      _ ≤ ε / 4 + ε / 4 := add_le_add hfive hinv6
      _ ≤ ε := by linarith
  have hentry := entry_skipFreeRow_close hm1N (x := x) (δ := δ) hδ hcase_raw
  refine ⟨?_, ?_, ?_⟩
  · rw [hfirst_abs]
    exact hfirst_le
  · exact le_trans hdiff_bound hE_le
  · intro i
    have hi := hentry i
    linarith

end LevyMaps
