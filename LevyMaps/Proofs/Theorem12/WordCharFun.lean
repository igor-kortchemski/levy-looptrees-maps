module

public import LevyMaps.Proofs.Theorem12.LabelledWord
public import LevyMaps.Proofs.Labels.DiscreteBridge
public import LevyMaps.Proofs.Labels.LargeBridge
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.Sequences
public import Mathlib.Probability.UniformOn

/-!
# The labels of a large word are almost Gaussian
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.RandomMaps Filter Topology
open scoped ENNReal BGW.RandomMaps.LabelBridge

/-- One half of the covariance of the labels at two positions of a word. -/
noncomputable def wordLabelCov (k : ℕ → ℕ) (s t : ℕ) : ℝ :=
  (wordLabelVar k 0 s + wordLabelVar k 0 t - wordLabelVar k (min s t) (max s t)) / 2


private lemma uniformOn_univ_eq_inv_smul_count (α : Type*) [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] :
    (uniformOn (Set.univ : Set α) : Measure α) =
      (Fintype.card α : ℝ≥0∞)⁻¹ • (Measure.count : Measure α) := by
  ext s hs
  rw [uniformOn_univ, Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma integral_uniformOn_univ_complex {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Nonempty α] (f : α → ℂ) :
    ∫ x, f x ∂(uniformOn (Set.univ : Set α) : Measure α) =
      ((Fintype.card α : ℝ)⁻¹) • (∑ x, f x) := by
  rw [uniformOn_univ_eq_inv_smul_count α, integral_smul_measure, integral_count]
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma card_labelBridge_pos (k : ℕ) : 0 < (Fintype.card (LabelBridge k) : ℝ) := by
  exact_mod_cast Fintype.card_pos_iff.mpr ⟨LabelBridge.zero k⟩

private lemma card_labelBridge_ne_zero (k : ℕ) : (Fintype.card (LabelBridge k) : ℝ) ≠ 0 :=
  (card_labelBridge_pos k).ne'

private lemma avg_abs_le_sqrt_avg_sq {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (1 / (Fintype.card α : ℝ)) * ∑ a, |f a| ≤
      Real.sqrt ((1 / (Fintype.card α : ℝ)) * ∑ a, f a ^ 2) := by
  have hcard : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty α›
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun _ => (1 : ℝ)) (fun a => |f a|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hcs' : (∑ a, |f a|) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ a, f a ^ 2 := by
    simpa [sq_abs] using hcs
  have hsq : ((1 / (Fintype.card α : ℝ)) * ∑ a, |f a|) ^ 2 ≤
      (1 / (Fintype.card α : ℝ)) * ∑ a, f a ^ 2 := by
    have hc2 : 0 ≤ 1 / (Fintype.card α : ℝ) ^ 2 := by positivity
    calc
      ((1 / (Fintype.card α : ℝ)) * ∑ a, |f a|) ^ 2
          = (1 / (Fintype.card α : ℝ) ^ 2) * (∑ a, |f a|) ^ 2 := by ring
      _ ≤ (1 / (Fintype.card α : ℝ) ^ 2) *
            ((Fintype.card α : ℝ) * ∑ a, f a ^ 2) :=
          mul_le_mul_of_nonneg_left hcs' hc2
      _ = (1 / (Fintype.card α : ℝ)) * ∑ a, f a ^ 2 := by
          field_simp [hcard.ne']
  exact Real.le_sqrt_of_sq_le hsq

private lemma avg_abs_cube_le_sqrt_avg_sq_mul_avg_fourth {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) :
    (1 / (Fintype.card α : ℝ)) * ∑ a, |f a| ^ 3 ≤
      Real.sqrt (((1 / (Fintype.card α : ℝ)) * ∑ a, f a ^ 2) *
        ((1 / (Fintype.card α : ℝ)) * ∑ a, f a ^ 4)) := by
  have hcard : 0 < (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty α›
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun a => |f a|) (fun a => f a ^ 2)
  have hleft : ∑ a, |f a| * f a ^ 2 = ∑ a, |f a| ^ 3 := by
    apply Finset.sum_congr rfl
    intro a _
    calc
      |f a| * f a ^ 2 = |f a| * |f a| ^ 2 := by rw [sq_abs (f a)]
      _ = |f a| ^ 3 := by ring
  have hf2 : ∑ a, |f a| ^ 2 = ∑ a, f a ^ 2 := by
    apply Finset.sum_congr rfl
    intro a _
    exact sq_abs (f a)
  have hf4 : ∑ a, (f a ^ 2) ^ 2 = ∑ a, f a ^ 4 := by
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hleft, hf2, hf4] at hcs
  have hsq : ((1 / (Fintype.card α : ℝ)) * ∑ a, |f a| ^ 3) ^ 2 ≤
      ((1 / (Fintype.card α : ℝ)) * ∑ a, f a ^ 2) *
        ((1 / (Fintype.card α : ℝ)) * ∑ a, f a ^ 4) := by
    have hc2 : 0 ≤ 1 / (Fintype.card α : ℝ) ^ 2 := by positivity
    calc
      ((1 / (Fintype.card α : ℝ)) * ∑ a, |f a| ^ 3) ^ 2
          = (1 / (Fintype.card α : ℝ) ^ 2) * (∑ a, |f a| ^ 3) ^ 2 := by ring
      _ ≤ (1 / (Fintype.card α : ℝ) ^ 2) *
            ((∑ a, f a ^ 2) * ∑ a, f a ^ 4) :=
          mul_le_mul_of_nonneg_left hcs hc2
      _ = ((1 / (Fintype.card α : ℝ)) * ∑ a, f a ^ 2) *
            ((1 / (Fintype.card α : ℝ)) * ∑ a, f a ^ 4) := by ring
  exact Real.le_sqrt_of_sq_le hsq

private lemma norm_exp_I_mul_sub_taylor_le (y : ℝ) :
    ‖Complex.exp (((y : ℝ) : ℂ) * Complex.I) -
        (1 + ((y : ℝ) : ℂ) * Complex.I - (y : ℂ) ^ 2 / 2)‖ ≤ 4 * |y| ^ 3 := by
  let x : ℂ := (y : ℂ) * Complex.I
  have hxnorm : ‖x‖ = |y| := by
    simp [x, Complex.norm_real, Real.norm_eq_abs]
  have hsum : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℂ)) =
      1 + ((y : ℝ) : ℂ) * Complex.I - (y : ℂ) ^ 2 / 2 := by
    simp only [x, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_two,
      div_one, zero_add]
    rw [mul_pow, Complex.I_sq]
    ring
  have hrew : Complex.exp (((y : ℝ) : ℂ) * Complex.I) -
      (1 + ((y : ℝ) : ℂ) * Complex.I - (y : ℂ) ^ 2 / 2) =
      Complex.exp x - ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℂ) := by
    rw [hsum]
  rw [hrew]
  rcases le_total |y| 1 with hy | hy
  · have h := Complex.norm_exp_sub_sum_le_norm_mul_exp x 3
    rw [hxnorm] at h
    have hexp : Real.exp |y| ≤ 3 := by
      calc
        Real.exp |y| ≤ Real.exp 1 := Real.exp_le_exp.mpr hy
        _ ≤ 3 := Real.exp_one_lt_three.le
    calc
      ‖Complex.exp x - ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℂ)‖
          ≤ |y| ^ 3 * Real.exp |y| := h
      _ ≤ |y| ^ 3 * 3 := mul_le_mul_of_nonneg_left hexp (pow_nonneg (abs_nonneg y) 3)
      _ ≤ 4 * |y| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg y) 3]
  · have htri : ‖Complex.exp x - ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℂ)‖ ≤
        2 + |y| + |y| ^ 2 / 2 := by
      calc
        ‖Complex.exp x - ∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℂ)‖
            ≤ ‖Complex.exp x‖ +
                ‖∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + (1 + |y| + |y| ^ 2 / 2) := by
          apply add_le_add
          · rw [Complex.norm_exp]
            simp [x]
          · calc
              ‖∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℂ)‖
                  ≤ ∑ m ∈ Finset.range 3, ‖x ^ m / (m.factorial : ℂ)‖ :=
                    norm_sum_le _ _
              _ = 1 + |y| + |y| ^ 2 / 2 := by
                simp [x, Finset.sum_range_succ, Complex.norm_real, Real.norm_eq_abs]
        _ = 2 + |y| + |y| ^ 2 / 2 := by ring
    have hy1 : 1 ≤ |y| := hy
    have h1 : 2 ≤ 2 * |y| ^ 3 := by
      have := one_le_pow₀ hy1 (n := 3)
      linarith
    have h2 : |y| ≤ |y| ^ 3 := by
      calc
        |y| = |y| * 1 := by ring
        _ ≤ |y| * |y| ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg |y|]) (abs_nonneg y)
        _ = |y| ^ 3 := by ring
    have h3 : |y| ^ 2 / 2 ≤ |y| ^ 3 := by
      nlinarith [pow_nonneg (abs_nonneg y) 2]
    linarith

private lemma norm_one_sub_exp_neg_le_sq {z : ℝ} (hz : 0 ≤ z) :
    ‖(1 - (z : ℂ)) - Complex.exp (((-z : ℝ) : ℂ))‖ ≤ z ^ 2 := by
  rcases le_total z 1 with hz1 | hz1
  · have hzabs : |z| ≤ 1 := by rwa [abs_of_nonneg hz]
    have h := Real.abs_exp_sub_one_sub_id_le (x := -z) (by simpa using hzabs)
    have h' : |Real.exp (-z) - (1 - z)| ≤ z ^ 2 := by
      have hcongr : |Real.exp (-z) - 1 - (-z)| = |Real.exp (-z) - (1 - z)| := by
        congr 1
        ring
      rw [hcongr] at h
      simpa [sq] using h
    have hcast : Complex.exp (((-z : ℝ) : ℂ)) =
        ((Real.exp (-z) : ℝ) : ℂ) := by simp
    rw [hcast, show (1 - (z : ℂ)) = (((1 - z : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact h'
  · have hexp_le : Real.exp (-z) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have hespos : 0 < Real.exp (-z) := Real.exp_pos _
    have hcast : Complex.exp (((-z : ℝ) : ℂ)) =
        ((Real.exp (-z) : ℝ) : ℂ) := by simp
    rw [hcast, show (1 - (z : ℂ)) = (((1 - z : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 1 - z - Real.exp (-z) ≤ 0 := by linarith
    rw [abs_of_nonpos h1]
    have h2 : -(1 - z - Real.exp (-z)) = z - 1 + Real.exp (-z) := by ring
    rw [h2]
    have h3 : z - 1 + Real.exp (-z) ≤ z := by linarith
    exact h3.trans (by nlinarith)

private lemma bridgeAvg_increment_sq {k : ℕ} {i j : Fin (k + 1)} (hij : i ≤ j) :
    (1 / (Fintype.card (LabelBridge k) : ℝ)) *
        ∑ b : LabelBridge k, ((b.value j : ℝ) - (b.value i : ℝ)) ^ 2 =
      2 * ((j : ℝ) - (i : ℝ)) * ((k : ℝ) - ((j : ℝ) - (i : ℝ))) / ((k : ℝ) + 1) := by
  have hcard := card_labelBridge_ne_zero k
  rw [sum_labelBridge_increment_sq hij]
  field_simp [hcard]

private lemma bridgeAvg_value_sq {k : ℕ} (j : Fin (k + 1)) :
    (1 / (Fintype.card (LabelBridge k) : ℝ)) *
        ∑ b : LabelBridge k, (b.value j : ℝ) ^ 2 =
      2 * (j : ℝ) * ((k : ℝ) - (j : ℝ)) / ((k : ℝ) + 1) := by
  have h := bridgeAvg_increment_sq (k := k) (i := 0) (j := j) (by simp)
  have hterm : ∀ b : LabelBridge k,
      ((b.value j : ℝ) - (b.value (0 : Fin (k + 1)) : ℝ)) ^ 2 = (b.value j : ℝ) ^ 2 := by
    intro b
    rw [b.start]
    ring
  simp_rw [hterm] at h
  simpa [Fin.val_zero, sub_zero] using h

private lemma bridgeAvg_value_mul_value_of_le {k : ℕ} {j l : Fin (k + 1)} (hjl : j ≤ l) :
    (1 / (Fintype.card (LabelBridge k) : ℝ)) *
        ∑ b : LabelBridge k, (b.value j : ℝ) * (b.value l : ℝ) =
      2 * (j : ℝ) * ((k : ℝ) - (l : ℝ)) / ((k : ℝ) + 1) := by
  let C : ℝ := (Fintype.card (LabelBridge k) : ℝ)
  have hC : C ≠ 0 := card_labelBridge_ne_zero k
  let Aj : ℝ := 2 * (j : ℝ) * ((k : ℝ) - (j : ℝ)) / ((k : ℝ) + 1)
  let Al : ℝ := 2 * (l : ℝ) * ((k : ℝ) - (l : ℝ)) / ((k : ℝ) + 1)
  let Ad : ℝ := 2 * ((l : ℝ) - (j : ℝ)) * ((k : ℝ) - ((l : ℝ) - (j : ℝ))) / ((k : ℝ) + 1)
  have h2 : 2 * ((1 / C) * ∑ b : LabelBridge k, (b.value j : ℝ) * (b.value l : ℝ)) =
      Aj + Al - Ad := by
    have hfactor : (1 / C) * ∑ b : LabelBridge k,
        2 * ((b.value j : ℝ) * (b.value l : ℝ)) =
        2 * ((1 / C) * ∑ b : LabelBridge k, (b.value j : ℝ) * (b.value l : ℝ)) := by
      rw [← Finset.mul_sum]
      ring
    have hsum : ∑ b : LabelBridge k, 2 * ((b.value j : ℝ) * (b.value l : ℝ)) =
        (∑ b : LabelBridge k, (b.value j : ℝ) ^ 2) +
          (∑ b : LabelBridge k, (b.value l : ℝ) ^ 2) -
          ∑ b : LabelBridge k, ((b.value l : ℝ) - (b.value j : ℝ)) ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b _
      ring
    calc
      2 * ((1 / C) * ∑ b : LabelBridge k, (b.value j : ℝ) * (b.value l : ℝ))
          = (1 / C) * ∑ b : LabelBridge k, 2 * ((b.value j : ℝ) * (b.value l : ℝ)) := hfactor.symm
      _ = (1 / C) * ((∑ b : LabelBridge k, (b.value j : ℝ) ^ 2) +
            (∑ b : LabelBridge k, (b.value l : ℝ) ^ 2) -
            ∑ b : LabelBridge k, ((b.value l : ℝ) - (b.value j : ℝ)) ^ 2) := by rw [hsum]
      _ = (1 / C) * (∑ b : LabelBridge k, (b.value j : ℝ) ^ 2) +
            (1 / C) * (∑ b : LabelBridge k, (b.value l : ℝ) ^ 2) -
            (1 / C) * (∑ b : LabelBridge k, ((b.value l : ℝ) - (b.value j : ℝ)) ^ 2) := by ring
      _ = Aj + Al - Ad := by
        rw [bridgeAvg_value_sq (k := k) j, bridgeAvg_value_sq (k := k) l,
          bridgeAvg_increment_sq (k := k) hjl]
  have hhalf : (1 / C) * ∑ b : LabelBridge k, (b.value j : ℝ) * (b.value l : ℝ) =
      (Aj + Al - Ad) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  rw [hhalf]
  have hjlR : (j : ℝ) ≤ (l : ℝ) := by exact_mod_cast hjl
  dsimp [Aj, Al, Ad]
  field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
  ring

private lemma bridgeAvg_value_mul_value {k : ℕ} (j l : Fin (k + 1)) :
    (1 / (Fintype.card (LabelBridge k) : ℝ)) *
        ∑ b : LabelBridge k, (b.value j : ℝ) * (b.value l : ℝ) =
      2 * min (j : ℝ) (l : ℝ) * ((k : ℝ) - max (j : ℝ) (l : ℝ)) /
        ((k : ℝ) + 1) := by
  rcases le_total j l with hjl | hlj
  · have h := bridgeAvg_value_mul_value_of_le (k := k) hjl
    have hjlR : (j : ℝ) ≤ (l : ℝ) := by exact_mod_cast hjl
    simpa [min_eq_left hjlR, max_eq_right hjlR] using h
  · have h := bridgeAvg_value_mul_value_of_le (k := k) hlj
    have hsym : ∑ b : LabelBridge k, (b.value j : ℝ) * (b.value l : ℝ) =
        ∑ b : LabelBridge k, (b.value l : ℝ) * (b.value j : ℝ) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    have h' : (1 / (Fintype.card (LabelBridge k) : ℝ)) *
        ∑ b : LabelBridge k, (b.value j : ℝ) * (b.value l : ℝ) =
        2 * (l : ℝ) * ((k : ℝ) - (j : ℝ)) / ((k : ℝ) + 1) := by
      rw [hsym]
      exact h
    have hljR : (l : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlj
    rw [h', min_eq_right hljR, max_eq_left hljR]

private lemma wordResidual_zero_of_le {k : ℕ → ℕ} {i b : ℕ} (h : b ≤ i) :
    wordResidual k i b = 0 := by
  unfold wordResidual
  rw [ite_eq_right (not_lt.mpr h)]

private lemma wordResidual_le_cast (k : ℕ → ℕ) (i b : ℕ) :
    (wordResidual k i b : ℝ) ≤ (k i : ℝ) := by
  have h : wordResidual k i b ≤ k i := le_trans (wordResidual_le k i b) (Nat.sub_le _ _)
  exact_mod_cast h

private noncomputable def wordLetterIndex {q : ℕ} (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ)
    (a : Fin q) : Fin (k i + 1) :=
  ⟨k i - wordResidual k i (t a), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

private noncomputable def bridgeHalfCov (k : ℕ) (j l : Fin (k + 1)) : ℝ :=
  min (j : ℝ) (l : ℝ) * ((k : ℝ) - max (j : ℝ) (l : ℝ)) / ((k : ℝ) + 1)

private noncomputable def wordLetterHalfCov {q : ℕ} (k : ℕ → ℕ) (t : Fin q → ℕ)
    (i : ℕ) (a b : Fin q) : ℝ :=
  min (wordResidual k i (t a) : ℝ) (wordResidual k i (t b) : ℝ) *
    ((k i : ℝ) - max (wordResidual k i (t a) : ℝ) (wordResidual k i (t b) : ℝ)) /
    ((k i : ℝ) + 1)

private lemma wordLetterHalfCov_eq_bridgeHalfCov {q : ℕ} (k : ℕ → ℕ) (t : Fin q → ℕ)
    (i : ℕ) (a b : Fin q) :
    wordLetterHalfCov k t i a b =
      bridgeHalfCov (k i) (wordLetterIndex k t i a) (wordLetterIndex k t i b) := by
  let ra : ℕ := wordResidual k i (t a)
  let rb : ℕ := wordResidual k i (t b)
  have hra : ra ≤ k i := le_trans (wordResidual_le k i (t a)) (Nat.sub_le _ _)
  have hrb : rb ≤ k i := le_trans (wordResidual_le k i (t b)) (Nat.sub_le _ _)
  have hminR : (min (k i - ra) (k i - rb) : ℝ) =
      (k i : ℝ) - max (ra : ℝ) (rb : ℝ) := by
    have hmin : min (k i - ra) (k i - rb) = k i - max ra rb := by omega
    have hmaxle : max ra rb ≤ k i := max_le hra hrb
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hmin
    simpa [Nat.cast_sub hra, Nat.cast_sub hrb, Nat.cast_sub hmaxle, Nat.cast_max] using hcast
  have hmaxR : (max (k i - ra) (k i - rb) : ℝ) =
      (k i : ℝ) - min (ra : ℝ) (rb : ℝ) := by
    have hmax : max (k i - ra) (k i - rb) = k i - min ra rb := by omega
    have hminle : min ra rb ≤ k i := le_trans (min_le_left _ _) hra
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) hmax
    simpa [Nat.cast_sub hra, Nat.cast_sub hrb, Nat.cast_sub hminle, Nat.cast_min] using hcast
  have hsecond : (k i : ℝ) - (max (k i - ra) (k i - rb) : ℝ) =
      min (ra : ℝ) (rb : ℝ) := by
    rw [hmaxR]
    linarith
  have hidx_a : ((wordLetterIndex k t i a : ℕ) : ℝ) = (k i : ℝ) - (ra : ℝ) := by
    simp [wordLetterIndex, ra, Nat.cast_sub hra]
  have hidx_b : ((wordLetterIndex k t i b : ℕ) : ℝ) = (k i : ℝ) - (rb : ℝ) := by
    simp [wordLetterIndex, rb, Nat.cast_sub hrb]
  change min (ra : ℝ) (rb : ℝ) * ((k i : ℝ) - max (ra : ℝ) (rb : ℝ)) /
      ((k i : ℝ) + 1) =
    min ((wordLetterIndex k t i a : ℕ) : ℝ) ((wordLetterIndex k t i b : ℕ) : ℝ) *
      ((k i : ℝ) - max ((wordLetterIndex k t i a : ℕ) : ℝ)
        ((wordLetterIndex k t i b : ℕ) : ℝ)) / ((k i : ℝ) + 1)
  rw [hidx_a, hidx_b, hminR, hsecond]
  ring

private noncomputable def wordLetterArg {q : ℕ} (u : Fin q → ℝ) (r : ℝ)
    (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) (b : LabelBridge (k i)) : ℝ :=
  ∑ a, u a * (b.value (wordLetterIndex k t i a) : ℝ) / √(2 * r)

private noncomputable def wordLetterCharAvg {q : ℕ} (u : Fin q → ℝ) (r : ℝ)
    (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) : ℂ :=
  (∑ b : LabelBridge (k i),
      Complex.exp (((wordLetterArg u r k t i b : ℝ) : ℂ) * Complex.I)) /
    (Fintype.card (LabelBridge (k i)) : ℂ)

private noncomputable def wordLetterVar {q : ℕ} (u : Fin q → ℝ) (r : ℝ)
    (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) : ℝ :=
  (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
    ∑ b : LabelBridge (k i), (wordLetterArg u r k t i b) ^ 2

private lemma wordLetterVar_nonneg {q : ℕ} (u : Fin q → ℝ) {r : ℝ}
    (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) :
    0 ≤ wordLetterVar u r k t i := by
  unfold wordLetterVar
  have hcard : 0 ≤ 1 / (Fintype.card (LabelBridge (k i)) : ℝ) := by positivity
  exact mul_nonneg hcard (Finset.sum_nonneg fun b _ => sq_nonneg _)

private lemma wordLetterVar_eq_sum_halfCov {q : ℕ} (u : Fin q → ℝ) {r : ℝ} (hr : 0 < r)
    (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) :
    wordLetterVar u r k t i =
      (1 / r) * ∑ a, ∑ b, u a * u b * wordLetterHalfCov k t i a b := by
  let C : ℝ := (Fintype.card (LabelBridge (k i)) : ℝ)
  have hC : C ≠ 0 := card_labelBridge_ne_zero (k i)
  have hsr : √(2 * r) * √(2 * r) = 2 * r := by
    rw [← sq, Real.sq_sqrt (by positivity)]
  let term : Fin q → Fin q → LabelBridge (k i) → ℝ := fun a b β =>
    (u a * (β.value (wordLetterIndex k t i a) : ℝ) / √(2 * r)) *
      (u b * (β.value (wordLetterIndex k t i b) : ℝ) / √(2 * r))
  have hpoint : ∀ β : LabelBridge (k i),
      (wordLetterArg u r k t i β) ^ 2 =
        ∑ a, ∑ b, term a b β := by
    intro β
    unfold wordLetterArg
    rw [sq, Finset.sum_mul_sum]
  have hswap : ∑ β : LabelBridge (k i), ∑ a, ∑ b, term a b β =
      ∑ a, ∑ b, ∑ β : LabelBridge (k i), term a b β := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  have hpair : ∀ a b, (1 / C) * ∑ β : LabelBridge (k i), term a b β =
      (u a * u b / r) * wordLetterHalfCov k t i a b := by
    intro a b
    have hterm : ∀ β : LabelBridge (k i),
        term a b β = (u a * u b / (2 * r)) *
          ((β.value (wordLetterIndex k t i a) : ℝ) *
            (β.value (wordLetterIndex k t i b) : ℝ)) := by
      intro β
      dsimp [term]
      rw [div_mul_div_comm, hsr]
      ring
    have hsum : ∑ β : LabelBridge (k i), term a b β =
        (u a * u b / (2 * r)) *
          ∑ β : LabelBridge (k i),
            ((β.value (wordLetterIndex k t i a) : ℝ) *
              (β.value (wordLetterIndex k t i b) : ℝ)) := by
      simp_rw [hterm]
      rw [← Finset.mul_sum]
    rw [hsum]
    have hsub : C = (Fintype.card (LabelBridge (k i)) : ℝ) := rfl
    have hbridge := bridgeAvg_value_mul_value (k := k i)
      (wordLetterIndex k t i a) (wordLetterIndex k t i b)
    have hbridge' : (1 / C) * ∑ β : LabelBridge (k i),
        ((β.value (wordLetterIndex k t i a) : ℝ) *
          (β.value (wordLetterIndex k t i b) : ℝ)) =
          2 * wordLetterHalfCov k t i a b := by
      change (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
          ∑ β : LabelBridge (k i),
            ((β.value (wordLetterIndex k t i a) : ℝ) *
              (β.value (wordLetterIndex k t i b) : ℝ)) =
        2 * wordLetterHalfCov k t i a b
      rw [hbridge, wordLetterHalfCov_eq_bridgeHalfCov k t i a b]
      unfold bridgeHalfCov
      ring
    calc
      (1 / C) * ((u a * u b / (2 * r)) *
            ∑ β : LabelBridge (k i),
              ((β.value (wordLetterIndex k t i a) : ℝ) *
                (β.value (wordLetterIndex k t i b) : ℝ)))
          = (u a * u b / (2 * r)) *
              ((1 / C) * ∑ β : LabelBridge (k i),
                ((β.value (wordLetterIndex k t i a) : ℝ) *
                  (β.value (wordLetterIndex k t i b) : ℝ))) := by ring
      _ = (u a * u b / (2 * r)) * (2 * wordLetterHalfCov k t i a b) := by rw [hbridge']
      _ = (u a * u b / r) * wordLetterHalfCov k t i a b := by
        field_simp [hr.ne']
  have hmain : wordLetterVar u r k t i =
      (1 / C) * ∑ a, ∑ b, ∑ β : LabelBridge (k i), term a b β := by
    unfold wordLetterVar
    simp_rw [hpoint]
    rw [hswap]
  rw [hmain]
  calc
    (1 / C) * ∑ a, ∑ b, ∑ β : LabelBridge (k i), term a b β
        = ∑ a, ∑ b, (1 / C) * ∑ β : LabelBridge (k i), term a b β := by
      simp only [Finset.mul_sum]
    _ = ∑ a, ∑ b, (u a * u b / r) * wordLetterHalfCov k t i a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact hpair a b
    _ = (1 / r) * ∑ a, ∑ b, u a * u b * wordLetterHalfCov k t i a b := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring



private lemma wordLetterCharAvg_eq_integral {q : ℕ} (u : Fin q → ℝ) (r : ℝ)
    (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) :
    wordLetterCharAvg u r k t i =
      ∫ b : LabelBridge (k i),
        Complex.exp (((wordLetterArg u r k t i b : ℝ) : ℂ) * Complex.I)
        ∂(uniformOn (Set.univ : Set (LabelBridge (k i))) : Measure (LabelBridge (k i))) := by
  rw [integral_uniformOn_univ_complex]
  unfold wordLetterCharAvg
  rw [div_eq_mul_inv, mul_comm, Complex.real_smul]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]

private lemma sum_labelBridge_value_eq_zero {k : ℕ} (j : Fin (k + 1)) :
    ∑ b : LabelBridge k, (b.value j : ℝ) = 0 := by
  have h := sum_labelBridge_increment (k := k) (i := 0) (j := j)
  have hterm : ∀ b : LabelBridge k,
      ((b.value j : ℝ) - (b.value (0 : Fin (k + 1)) : ℝ)) = (b.value j : ℝ) := by
    intro b
    rw [b.start]
    ring
  simp_rw [hterm] at h
  simpa using h

private lemma avg_wordLetterArg_eq_zero {q : ℕ} (u : Fin q → ℝ) (r : ℝ)
    (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) :
    (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
      ∑ b : LabelBridge (k i), wordLetterArg u r k t i b = 0 := by
  unfold wordLetterArg
  have hswap : ∑ b : LabelBridge (k i), ∑ a,
        u a * (b.value (wordLetterIndex k t i a) : ℝ) / √(2 * r) =
      ∑ a, ∑ b : LabelBridge (k i),
        u a * (b.value (wordLetterIndex k t i a) : ℝ) / √(2 * r) := by
    rw [Finset.sum_comm]
  rw [hswap]
  have hzero : ∀ a : Fin q,
      ∑ b : LabelBridge (k i), u a * (b.value (wordLetterIndex k t i a) : ℝ) / √(2 * r) = 0 := by
    intro a
    have hfactor : ∑ b : LabelBridge (k i),
        u a * (b.value (wordLetterIndex k t i a) : ℝ) / √(2 * r) =
        (u a / √(2 * r)) * ∑ b : LabelBridge (k i),
          (b.value (wordLetterIndex k t i a) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hfactor, sum_labelBridge_value_eq_zero]
    ring
  rw [Finset.sum_eq_zero (fun a _ => hzero a), mul_zero]

private noncomputable def wordLetterDist {q : ℕ} (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) : ℕ :=
  Finset.univ.sup fun a : Fin q =>
    min (wordResidual k i (t a)) (k i - wordResidual k i (t a))

private lemma wordLetterDist_le_k {q : ℕ} (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) :
    wordLetterDist k t i ≤ k i := by
  unfold wordLetterDist
  exact Finset.sup_le fun a _ => le_trans (min_le_right _ _) (Nat.sub_le _ _)

private lemma min_residual_le_wordLetterDist {q : ℕ} (k : ℕ → ℕ) (t : Fin q → ℕ)
    (i : ℕ) (a : Fin q) :
    min (wordResidual k i (t a)) (k i - wordResidual k i (t a)) ≤ wordLetterDist k t i := by
  unfold wordLetterDist
  exact Finset.le_sup (f := fun a : Fin q =>
    min (wordResidual k i (t a)) (k i - wordResidual k i (t a))) (Finset.mem_univ a)

private lemma wordLetterHalfCov_nonneg {q : ℕ} (k : ℕ → ℕ) (t : Fin q → ℕ)
    (i : ℕ) (a b : Fin q) : 0 ≤ wordLetterHalfCov k t i a b := by
  unfold wordLetterHalfCov
  have hra := wordResidual_le_cast k i (t a)
  have hrb := wordResidual_le_cast k i (t b)
  have hmin : 0 ≤ min (wordResidual k i (t a) : ℝ) (wordResidual k i (t b) : ℝ) :=
    le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmax : max (wordResidual k i (t a) : ℝ) (wordResidual k i (t b) : ℝ) ≤ (k i : ℝ) :=
    max_le hra hrb
  have hdiff : 0 ≤ (k i : ℝ) - max (wordResidual k i (t a) : ℝ)
      (wordResidual k i (t b) : ℝ) := sub_nonneg.mpr hmax
  have hden : 0 < (k i : ℝ) + 1 := by positivity
  exact div_nonneg (mul_nonneg hmin hdiff) hden.le

private lemma wordLetterHalfCov_le_dist {q : ℕ} (k : ℕ → ℕ) (t : Fin q → ℕ)
    (i : ℕ) (a b : Fin q) :
    wordLetterHalfCov k t i a b ≤ (wordLetterDist k t i : ℝ) := by
  let K : ℝ := (k i : ℝ)
  let ra : ℝ := wordResidual k i (t a)
  let rb : ℝ := wordResidual k i (t b)
  have hraK : ra ≤ K := wordResidual_le_cast k i (t a)
  have hrbK : rb ≤ K := wordResidual_le_cast k i (t b)
  have hra0 : 0 ≤ ra := Nat.cast_nonneg _
  have hrb0 : 0 ≤ rb := Nat.cast_nonneg _
  have hdistA' : min ra (K - ra) ≤ (wordLetterDist k t i : ℝ) := by
    have hdistA := min_residual_le_wordLetterDist k t i a
    have hcast : ((min (wordResidual k i (t a))
        (k i - wordResidual k i (t a)) : ℕ) : ℝ) ≤ (wordLetterDist k t i : ℝ) := by
      exact_mod_cast hdistA
    have hsub : ((k i - wordResidual k i (t a) : ℕ) : ℝ) = K - ra := by
      rw [Nat.cast_sub (le_trans (wordResidual_le k i (t a)) (Nat.sub_le _ _))]
    simpa [ra, K, Nat.cast_min, hsub] using hcast
  have hdistB' : min rb (K - rb) ≤ (wordLetterDist k t i : ℝ) := by
    have hdistB := min_residual_le_wordLetterDist k t i b
    have hcast : ((min (wordResidual k i (t b))
        (k i - wordResidual k i (t b)) : ℕ) : ℝ) ≤ (wordLetterDist k t i : ℝ) := by
      exact_mod_cast hdistB
    have hsub : ((k i - wordResidual k i (t b) : ℕ) : ℝ) = K - rb := by
      rw [Nat.cast_sub (le_trans (wordResidual_le k i (t b)) (Nat.sub_le _ _))]
    simpa [rb, K, Nat.cast_min, hsub] using hcast
  unfold wordLetterHalfCov
  change min ra rb * (K - max ra rb) / (K + 1) ≤ (wordLetterDist k t i : ℝ)
  have hden : (0 : ℝ) < K + 1 := by positivity
  rcases le_total ra rb with hrab | hrb
  · rw [min_eq_left hrab, max_eq_right hrab]
    have hdiff : K - rb ≤ K - ra := by linarith
    have hstep1 : ra * (K - rb) / (K + 1) ≤ ra * (K - ra) / (K + 1) := by
      gcongr
    have hle_ra : ra * (K - ra) / (K + 1) ≤ ra := by
      rw [div_le_iff₀ hden]
      nlinarith
    have hle_kra : ra * (K - ra) / (K + 1) ≤ K - ra := by
      rw [div_le_iff₀ hden]
      nlinarith
    have hmin : ra * (K - ra) / (K + 1) ≤ min ra (K - ra) := le_min hle_ra hle_kra
    exact (hstep1.trans hmin).trans hdistA'
  · rw [min_eq_right hrb, max_eq_left hrb]
    have hdiff : K - ra ≤ K - rb := by linarith
    have hstep1 : rb * (K - ra) / (K + 1) ≤ rb * (K - rb) / (K + 1) := by
      gcongr
    have hle_rb : rb * (K - rb) / (K + 1) ≤ rb := by
      rw [div_le_iff₀ hden]
      nlinarith
    have hle_krb : rb * (K - rb) / (K + 1) ≤ K - rb := by
      rw [div_le_iff₀ hden]
      nlinarith
    have hmin : rb * (K - rb) / (K + 1) ≤ min rb (K - rb) := le_min hle_rb hle_krb
    exact (hstep1.trans hmin).trans hdistB'

private lemma wordLetterVar_le {q : ℕ} (u : Fin q → ℝ) {r : ℝ} (hr : 0 < r)
    (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) :
    wordLetterVar u r k t i ≤
      (∑ a, |u a|) ^ 2 * ((wordLetterDist k t i : ℝ) / r) := by
  let U : ℝ := ∑ a, |u a|
  let d : ℝ := (wordLetterDist k t i : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hvar := wordLetterVar_eq_sum_halfCov u hr k t i
  have hle_abs : ∑ a, ∑ b, u a * u b * wordLetterHalfCov k t i a b ≤
      ∑ a, ∑ b, |u a * u b * wordLetterHalfCov k t i a b| := by
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    exact le_abs_self _
  have habs_le : ∑ a, ∑ b, |u a * u b * wordLetterHalfCov k t i a b| ≤
      U ^ 2 * d := by
    calc
      ∑ a, ∑ b, |u a * u b * wordLetterHalfCov k t i a b|
          = ∑ a, ∑ b, |u a| * |u b| * wordLetterHalfCov k t i a b := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [abs_mul, abs_mul, abs_of_nonneg (wordLetterHalfCov_nonneg k t i a b)]
      _ ≤ ∑ a, ∑ b, |u a| * |u b| * d := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left (wordLetterHalfCov_le_dist k t i a b)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = U ^ 2 * d := by
        calc
          ∑ a, ∑ b, |u a| * |u b| * d
              = ∑ a, (|u a| * (∑ b, |u b|)) * d := by
            apply Finset.sum_congr rfl
            intro a _
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = (∑ a, |u a| * (∑ b, |u b|)) * d := by rw [← Finset.sum_mul]
          _ = (∑ a, |u a|) * (∑ b, |u b|) * d := by rw [← Finset.sum_mul]
          _ = U ^ 2 * d := by dsimp [U]; ring
  have hbound : wordLetterVar u r k t i ≤ (1 / r) * (U ^ 2 * d) := by
    rw [hvar]
    have h1 : (1 / r) * ∑ a, ∑ b, u a * u b * wordLetterHalfCov k t i a b ≤
        (1 / r) * ∑ a, ∑ b, |u a * u b * wordLetterHalfCov k t i a b| :=
      mul_le_mul_of_nonneg_left hle_abs (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left habs_le (by positivity))
  calc
    wordLetterVar u r k t i ≤ (1 / r) * (U ^ 2 * d) := hbound
    _ = U ^ 2 * (d / r) := by ring



private lemma pow_four_eq_abs_pow_four (x : ℝ) : x ^ 4 = |x| ^ 4 := by
  rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
  ring

private lemma min_residual_le_wordLetterDist_real {q : ℕ} (k : ℕ → ℕ) (t : Fin q → ℕ)
    (i : ℕ) (a : Fin q) :
    min (wordResidual k i (t a) : ℝ)
        ((k i : ℝ) - (wordResidual k i (t a) : ℝ)) ≤ (wordLetterDist k t i : ℝ) := by
  have hdist := min_residual_le_wordLetterDist k t i a
  have hcast : ((min (wordResidual k i (t a))
      (k i - wordResidual k i (t a)) : ℕ) : ℝ) ≤ (wordLetterDist k t i : ℝ) := by
    exact_mod_cast hdist
  have hsub : ((k i - wordResidual k i (t a) : ℕ) : ℝ) =
      (k i : ℝ) - (wordResidual k i (t a) : ℝ) := by
    rw [Nat.cast_sub (le_trans (wordResidual_le k i (t a)) (Nat.sub_le _ _))]
  simpa [Nat.cast_min, hsub] using hcast

private lemma exists_bridgeAvg_value_fourth_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ} (j : Fin (k + 1)),
      (1 / (Fintype.card (LabelBridge k) : ℝ)) *
          ∑ b : LabelBridge k, (b.value j : ℝ) ^ 4 ≤
        C * (min (j : ℝ) ((k : ℝ) - (j : ℝ))) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := exists_sum_labelBridge_increment_pow_le 2
  refine ⟨C, hCpos, ?_⟩
  intro k j
  have h := hC (k := k) (i := 0) (j := j) (by simp)
  have hterm : ∀ b : LabelBridge k,
      ((b.value j : ℝ) - (b.value (0 : Fin (k + 1)) : ℝ)) ^ (2 * 2) =
        (b.value j : ℝ) ^ 4 := by
    intro b
    rw [b.start]
    norm_num
  simp_rw [hterm] at h
  have h' : ∑ b : LabelBridge k, (b.value j : ℝ) ^ 4 ≤
      Fintype.card (LabelBridge k) *
        (C * min (j : ℝ) ((k : ℝ) - (j : ℝ)) ^ 2) := by
    simpa [Fin.val_zero, sub_zero] using h
  calc
    (1 / (Fintype.card (LabelBridge k) : ℝ)) *
        ∑ b : LabelBridge k, (b.value j : ℝ) ^ 4
        ≤ (1 / (Fintype.card (LabelBridge k) : ℝ)) *
            (Fintype.card (LabelBridge k) *
              (C * min (j : ℝ) ((k : ℝ) - (j : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left h' (by positivity)
    _ = C * min (j : ℝ) ((k : ℝ) - (j : ℝ)) ^ 2 := by
      field_simp [card_labelBridge_ne_zero k]

private lemma exists_wordLetterAvg_fourth_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (u : Fin q → ℝ) {r : ℝ}, 0 < r →
      ∀ (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ),
        (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
            ∑ b : LabelBridge (k i), (wordLetterArg u r k t i b) ^ 4 ≤
          C * (∑ a, |u a|) ^ 4 * (q : ℝ) ^ 4 *
            ((wordLetterDist k t i : ℝ) / r) ^ 2 := by
  obtain ⟨C4, hC4pos, hC4⟩ := exists_bridgeAvg_value_fourth_le
  refine ⟨C4 / 4, by positivity, ?_⟩
  intro q u r hr k t i
  let U : ℝ := ∑ a, |u a|
  let d : ℝ := (wordLetterDist k t i : ℝ)
  let B : Fin q → LabelBridge (k i) → ℝ := fun a b =>
    (b.value (wordLetterIndex k t i a) : ℝ)
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  have hsr : 0 ≤ √(2 * r) := Real.sqrt_nonneg _
  have hpoint : ∀ b : LabelBridge (k i),
      (wordLetterArg u r k t i b) ^ 4 ≤
        U ^ 4 / (4 * r ^ 2) * (q : ℝ) ^ 3 * ∑ a, (B a b) ^ 4 := by
    intro b
    have hargabs : |wordLetterArg u r k t i b| ≤
        (U / √(2 * r)) * ∑ a, |B a b| := by
      unfold wordLetterArg
      have htriangle : |∑ a, u a * (b.value (wordLetterIndex k t i a) : ℝ) / √(2 * r)| ≤
          ∑ a, |u a * (b.value (wordLetterIndex k t i a) : ℝ) / √(2 * r)| :=
        Finset.abs_sum_le_sum_abs _ _
      refine htriangle.trans ?_
      have hterm : ∀ a, |u a * (b.value (wordLetterIndex k t i a) : ℝ) / √(2 * r)| =
          |u a| * |B a b| / √(2 * r) := by
        intro a
        rw [abs_div, abs_mul, abs_of_nonneg hsr]
      simp_rw [hterm]
      rw [← Finset.sum_div]
      have hsumle : ∑ a, |u a| * |B a b| ≤ U * ∑ a, |B a b| := by
        have hle : ∀ a, |u a| * |B a b| ≤ |u a| * ∑ c, |B c b| := by
          intro a
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun c _ => abs_nonneg (B c b)) (Finset.mem_univ a))
            (abs_nonneg (u a))
        calc
          ∑ a, |u a| * |B a b| ≤ ∑ a, |u a| * ∑ c, |B c b| :=
            Finset.sum_le_sum fun a _ => hle a
          _ = (∑ a, |u a|) * ∑ c, |B c b| := by rw [← Finset.sum_mul]
          _ = U * ∑ a, |B a b| := rfl
      calc
        (∑ a, |u a| * |B a b|) / √(2 * r)
            ≤ (U * ∑ a, |B a b|) / √(2 * r) :=
              div_le_div_of_nonneg_right hsumle hsr
        _ = (U / √(2 * r)) * ∑ a, |B a b| := by ring
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hargabs 4
    have hsum_pow : (∑ a, |B a b|) ^ 4 ≤ (q : ℝ) ^ 3 * ∑ a, (B a b) ^ 4 := by
      have h := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin q)))
        (f := fun a => |B a b|) (fun a _ => abs_nonneg _) 3
      have habs4 : ∀ a, |B a b| ^ 4 = (B a b) ^ 4 := by
        intro a
        rw [show |B a b| ^ 4 = (|B a b| ^ 2) ^ 2 by ring, sq_abs]
        ring
      have hcard : ((Finset.univ : Finset (Fin q)).card : ℝ) = (q : ℝ) := by simp
      simpa [hcard, habs4] using h
    have hs4 : (√(2 * r)) ^ 4 = 4 * r ^ 2 := by
      calc
        (√(2 * r)) ^ 4 = ((√(2 * r)) ^ 2) ^ 2 := by ring
        _ = (2 * r) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = 4 * r ^ 2 := by ring
    calc
      (wordLetterArg u r k t i b) ^ 4 = |wordLetterArg u r k t i b| ^ 4 :=
        pow_four_eq_abs_pow_four _
      _ ≤ ((U / √(2 * r)) * ∑ a, |B a b|) ^ 4 := hpow
      _ = U ^ 4 / (4 * r ^ 2) * (∑ a, |B a b|) ^ 4 := by
        rw [mul_pow, div_pow, hs4]
      _ ≤ U ^ 4 / (4 * r ^ 2) * ((q : ℝ) ^ 3 * ∑ a, (B a b) ^ 4) := by
        gcongr
      _ = U ^ 4 / (4 * r ^ 2) * (q : ℝ) ^ 3 * ∑ a, (B a b) ^ 4 := by ring
  have hsum_b : ∑ b : LabelBridge (k i), (wordLetterArg u r k t i b) ^ 4 ≤
      ∑ b : LabelBridge (k i),
        (U ^ 4 / (4 * r ^ 2) * (q : ℝ) ^ 3 * ∑ a, (B a b) ^ 4) :=
    Finset.sum_le_sum fun b _ => hpoint b
  have havg_step : (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
        ∑ b : LabelBridge (k i), (wordLetterArg u r k t i b) ^ 4 ≤
      U ^ 4 / (4 * r ^ 2) * (q : ℝ) ^ 3 *
        ∑ a : Fin q, ((1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
          ∑ b : LabelBridge (k i), (B a b) ^ 4) := by
    calc
      (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
          ∑ b : LabelBridge (k i), (wordLetterArg u r k t i b) ^ 4
          ≤ (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
              ∑ b : LabelBridge (k i),
                (U ^ 4 / (4 * r ^ 2) * (q : ℝ) ^ 3 * ∑ a, (B a b) ^ 4) :=
            mul_le_mul_of_nonneg_left hsum_b (by positivity)
      _ = (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
            ((U ^ 4 / (4 * r ^ 2) * (q : ℝ) ^ 3) *
              ∑ b : LabelBridge (k i), ∑ a, (B a b) ^ 4) := by
            congr 1
            rw [Finset.mul_sum]
      _ = (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
            ((U ^ 4 / (4 * r ^ 2) * (q : ℝ) ^ 3) *
              ∑ a : Fin q, ∑ b : LabelBridge (k i), (B a b) ^ 4) := by
            rw [Finset.sum_comm]
      _ = U ^ 4 / (4 * r ^ 2) * (q : ℝ) ^ 3 *
            ∑ a : Fin q, ((1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
              ∑ b : LabelBridge (k i), (B a b) ^ 4) := by
            rw [← Finset.mul_sum]
            ring
  have hB_bound : ∀ a : Fin q,
      (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
          ∑ b : LabelBridge (k i), (B a b) ^ 4 ≤ C4 * d ^ 2 := by
    intro a
    have hb := hC4 (k := k i) (j := wordLetterIndex k t i a)
    have hmin_eq : min ((wordLetterIndex k t i a : ℕ) : ℝ)
        ((k i : ℝ) - ((wordLetterIndex k t i a : ℕ) : ℝ)) =
        min (wordResidual k i (t a) : ℝ)
          ((k i : ℝ) - (wordResidual k i (t a) : ℝ)) := by
      have hra := wordResidual_le_cast k i (t a)
      have hidx : ((wordLetterIndex k t i a : ℕ) : ℝ) =
          (k i : ℝ) - (wordResidual k i (t a) : ℝ) := by
        simp [wordLetterIndex, Nat.cast_sub (le_trans (wordResidual_le k i (t a)) (Nat.sub_le _ _))]
      rw [hidx]
      have hsub : (k i : ℝ) - ((k i : ℝ) - (wordResidual k i (t a) : ℝ)) =
          (wordResidual k i (t a) : ℝ) := by linarith
      rw [hsub, min_comm]
    have hmin_le : min (wordResidual k i (t a) : ℝ)
        ((k i : ℝ) - (wordResidual k i (t a) : ℝ)) ≤ d := by
      simpa [d] using min_residual_le_wordLetterDist_real k t i a
    have hmin_nonneg : 0 ≤ min (wordResidual k i (t a) : ℝ)
        ((k i : ℝ) - (wordResidual k i (t a) : ℝ)) :=
      le_min (Nat.cast_nonneg _) (sub_nonneg.mpr (wordResidual_le_cast k i (t a)))
    calc
      (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
          ∑ b : LabelBridge (k i), (B a b) ^ 4
          ≤ C4 * (min ((wordLetterIndex k t i a : ℕ) : ℝ)
              ((k i : ℝ) - ((wordLetterIndex k t i a : ℕ) : ℝ))) ^ 2 := hb
      _ = C4 * (min (wordResidual k i (t a) : ℝ)
              ((k i : ℝ) - (wordResidual k i (t a) : ℝ))) ^ 2 := by rw [hmin_eq]
      _ ≤ C4 * d ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin_nonneg hmin_le 2) hC4pos.le
  have hsum_B : ∑ a : Fin q, ((1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
      ∑ b : LabelBridge (k i), (B a b) ^ 4) ≤ (q : ℝ) * C4 * d ^ 2 := by
    calc
      ∑ a : Fin q, ((1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
          ∑ b : LabelBridge (k i), (B a b) ^ 4)
          ≤ ∑ _a : Fin q, (C4 * d ^ 2) := Finset.sum_le_sum fun a _ => hB_bound a
      _ = (q : ℝ) * (C4 * d ^ 2) := by simp
      _ = (q : ℝ) * C4 * d ^ 2 := by ring
  calc
    (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
        ∑ b : LabelBridge (k i), (wordLetterArg u r k t i b) ^ 4
        ≤ U ^ 4 / (4 * r ^ 2) * (q : ℝ) ^ 3 *
            ∑ a : Fin q, ((1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
              ∑ b : LabelBridge (k i), (B a b) ^ 4) := havg_step
    _ ≤ U ^ 4 / (4 * r ^ 2) * (q : ℝ) ^ 3 * ((q : ℝ) * C4 * d ^ 2) := by
      gcongr
    _ = (C4 / 4) * U ^ 4 * (q : ℝ) ^ 4 * (d / r) ^ 2 := by
      field_simp [hr.ne']



private lemma wordLetterCharAvg_sub_exp_le {q : ℕ} (u : Fin q → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r : ℝ}, 0 < r → ∀ (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ),
      ‖wordLetterCharAvg u r k t i -
          Complex.exp ((-(wordLetterVar u r k t i / 2 : ℝ) : ℝ) : ℂ)‖ ≤
        C * (((wordLetterDist k t i : ℝ) / r) *
          Real.sqrt ((wordLetterDist k t i : ℝ) / r) +
          ((wordLetterDist k t i : ℝ) / r) ^ 2) := by
  obtain ⟨C4, hC4pos, hC4⟩ := exists_wordLetterAvg_fourth_le
  let U : ℝ := ∑ a, |u a|
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
  let C3 : ℝ := U ^ 3 * Real.sqrt C4 * (q : ℝ) ^ 2
  let C : ℝ := max (4 * C3) (4 * C4 * U ^ 4 * (q : ℝ) ^ 4 + U ^ 4) + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro r hr k t i
  let x : ℝ := (wordLetterDist k t i : ℝ) / r
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hr.le
  have hcardpos := card_labelBridge_pos (k i)
  have hcardne := card_labelBridge_ne_zero (k i)
  let arg : LabelBridge (k i) → ℝ := wordLetterArg u r k t i
  have hmean_avg := avg_wordLetterArg_eq_zero u r k t i
  have hsum_arg : ∑ b : LabelBridge (k i), arg b = 0 := by
    have h1 : (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hmean_avg).resolve_left h1
  have hsum_argC : ∑ b : LabelBridge (k i), ((arg b : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, hsum_arg]
    simp
  have hsum_arg2C : ∑ b : LabelBridge (k i), (((arg b : ℝ) : ℂ) ^ 2) =
      ((∑ b : LabelBridge (k i), (arg b) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Complex.ofReal_pow]
  have hsplit : ∑ b : LabelBridge (k i),
        (1 + ((arg b : ℝ) : ℂ) * Complex.I - (((arg b : ℝ) : ℂ) ^ 2) / 2) =
      (∑ b : LabelBridge (k i), (1 : ℂ)) +
        (∑ b : LabelBridge (k i), ((arg b : ℝ) : ℂ)) * Complex.I -
        (∑ b : LabelBridge (k i), (((arg b : ℝ) : ℂ) ^ 2)) / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_div]
  have hsum_one : ∑ b : LabelBridge (k i), (1 : ℂ) =
      (Fintype.card (LabelBridge (k i)) : ℂ) := by simp
  have havg_expand :
      (∑ b : LabelBridge (k i),
        (1 + ((arg b : ℝ) : ℂ) * Complex.I - (((arg b : ℝ) : ℂ) ^ 2) / 2)) /
          (Fintype.card (LabelBridge (k i)) : ℂ) =
        1 - ((wordLetterVar u r k t i / 2 : ℝ) : ℂ) := by
    rw [hsplit, hsum_one, hsum_argC, hsum_arg2C]
    simp only [add_zero, zero_mul]
    unfold wordLetterVar
    push_cast
    have hCc : (Fintype.card (LabelBridge (k i)) : ℂ) ≠ 0 := by
      exact_mod_cast (card_labelBridge_pos (k i)).ne'
    field_simp [hCc]
    ring
  have hchar_diff :
      wordLetterCharAvg u r k t i - (1 - ((wordLetterVar u r k t i / 2 : ℝ) : ℂ)) =
        (∑ b : LabelBridge (k i),
          (Complex.exp (((arg b : ℝ) : ℂ) * Complex.I) -
            (1 + ((arg b : ℝ) : ℂ) * Complex.I - (((arg b : ℝ) : ℂ) ^ 2) / 2))) /
          (Fintype.card (LabelBridge (k i)) : ℂ) := by
    show (∑ b : LabelBridge (k i),
        Complex.exp (((arg b : ℝ) : ℂ) * Complex.I)) /
          (Fintype.card (LabelBridge (k i)) : ℂ) -
        (1 - ((wordLetterVar u r k t i / 2 : ℝ) : ℂ)) = _
    rw [← havg_expand, ← sub_div, ← Finset.sum_sub_distrib]
  have hnorm_taylor :
      ‖wordLetterCharAvg u r k t i - (1 - ((wordLetterVar u r k t i / 2 : ℝ) : ℂ))‖ ≤
        4 * ((1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
          ∑ b : LabelBridge (k i), |arg b| ^ 3) := by
    rw [hchar_diff, norm_div]
    have hnorm_card : ‖(Fintype.card (LabelBridge (k i)) : ℂ)‖ =
        (Fintype.card (LabelBridge (k i)) : ℝ) := by simp
    rw [hnorm_card]
    have hnum : ‖∑ b : LabelBridge (k i),
          (Complex.exp (((arg b : ℝ) : ℂ) * Complex.I) -
            (1 + ((arg b : ℝ) : ℂ) * Complex.I - (((arg b : ℝ) : ℂ) ^ 2) / 2))‖ ≤
        4 * ∑ b : LabelBridge (k i), |arg b| ^ 3 := by
      calc
        ‖∑ b : LabelBridge (k i),
            (Complex.exp (((arg b : ℝ) : ℂ) * Complex.I) -
              (1 + ((arg b : ℝ) : ℂ) * Complex.I - (((arg b : ℝ) : ℂ) ^ 2) / 2))‖
            ≤ ∑ b : LabelBridge (k i),
                ‖Complex.exp (((arg b : ℝ) : ℂ) * Complex.I) -
                  (1 + ((arg b : ℝ) : ℂ) * Complex.I - (((arg b : ℝ) : ℂ) ^ 2) / 2)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ b : LabelBridge (k i), 4 * |arg b| ^ 3 :=
            Finset.sum_le_sum fun b _ => norm_exp_I_mul_sub_taylor_le (arg b)
        _ = 4 * ∑ b : LabelBridge (k i), |arg b| ^ 3 := by rw [← Finset.mul_sum]
    have hdenpos : 0 < (Fintype.card (LabelBridge (k i)) : ℝ) := hcardpos
    have hrhs : 4 * ((1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
          ∑ b : LabelBridge (k i), |arg b| ^ 3) =
        (4 * ∑ b : LabelBridge (k i), |arg b| ^ 3) /
          (Fintype.card (LabelBridge (k i)) : ℝ) := by ring
    rw [hrhs]
    exact div_le_div_of_nonneg_right hnum hdenpos.le
  have hvar' : wordLetterVar u r k t i ≤ U ^ 2 * x := by
    simpa [x, U] using wordLetterVar_le (q := q) u hr k t i
  have havgfour := hC4 (q := q) u hr k t i
  have hfour' : (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
      ∑ b : LabelBridge (k i), (arg b) ^ 4 ≤
      C4 * U ^ 4 * (q : ℝ) ^ 4 * x ^ 2 := by
    simpa [x, U, arg] using havgfour
  have havgfour_nonneg : 0 ≤ (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
      ∑ b : LabelBridge (k i), (arg b) ^ 4 := by
    have hcard0 : 0 ≤ 1 / (Fintype.card (LabelBridge (k i)) : ℝ) := by positivity
    exact mul_nonneg hcard0 (Finset.sum_nonneg fun b _ => by positivity)
  have hvar_nonneg : 0 ≤ wordLetterVar u r k t i :=
    wordLetterVar_nonneg (u := u) (r := r) (k := k) (t := t) (i := i)
  have hcube := avg_abs_cube_le_sqrt_avg_sq_mul_avg_fourth (f := arg)
  have hcube' : (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
        ∑ b : LabelBridge (k i), |arg b| ^ 3 ≤
      Real.sqrt (wordLetterVar u r k t i *
        ((1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
          ∑ b : LabelBridge (k i), (arg b) ^ 4)) := by
    simpa [wordLetterVar, arg] using hcube
  let E : ℝ := (U ^ 2 * x) * (C4 * U ^ 4 * (q : ℝ) ^ 4 * x ^ 2)
  have hE_nonneg : 0 ≤ E := by dsimp [E]; positivity
  have hC3_nonneg : 0 ≤ C3 := by dsimp [C3]; positivity
  let Rval : ℝ := C3 * (x * Real.sqrt x)
  have hRval_nonneg : 0 ≤ Rval := by dsimp [Rval]; positivity
  have hsqrt_le : Real.sqrt (wordLetterVar u r k t i *
        ((1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
          ∑ b : LabelBridge (k i), (arg b) ^ 4)) ≤ Real.sqrt E := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul hvar' hfour' havgfour_nonneg (mul_nonneg (sq_nonneg U) hx0)
  have hE_eq : E = Rval ^ 2 := by
    dsimp [E, Rval, C3]
    have hxSq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0
    have hC4Sq : (Real.sqrt C4) ^ 2 = C4 := Real.sq_sqrt hC4pos.le
    rw [show (U ^ 3 * Real.sqrt C4 * (q : ℝ) ^ 2 * (x * Real.sqrt x)) ^ 2 =
        (U ^ 3) ^ 2 * (Real.sqrt C4) ^ 2 * ((q : ℝ) ^ 2) ^ 2 *
          (x * Real.sqrt x) ^ 2 by ring]
    rw [hC4Sq, mul_pow, hxSq]
    ring
  have hsqrt_eq : Real.sqrt E = Rval := by
    rw [hE_eq, Real.sqrt_sq hRval_nonneg]
  have hcube_le : (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
        ∑ b : LabelBridge (k i), |arg b| ^ 3 ≤ C3 * (x * Real.sqrt x) := by
    calc
      (1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
          ∑ b : LabelBridge (k i), |arg b| ^ 3
          ≤ Real.sqrt (wordLetterVar u r k t i *
              ((1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
                ∑ b : LabelBridge (k i), (arg b) ^ 4)) := hcube'
      _ ≤ Real.sqrt E := hsqrt_le
      _ = C3 * (x * Real.sqrt x) := hsqrt_eq
  have htaylor_le :
      ‖wordLetterCharAvg u r k t i - (1 - ((wordLetterVar u r k t i / 2 : ℝ) : ℂ))‖ ≤
        4 * C3 * (x * Real.sqrt x) + 4 * C4 * U ^ 4 * (q : ℝ) ^ 4 * x ^ 2 := by
    calc
      ‖wordLetterCharAvg u r k t i - (1 - ((wordLetterVar u r k t i / 2 : ℝ) : ℂ))‖
          ≤ 4 * ((1 / (Fintype.card (LabelBridge (k i)) : ℝ)) *
              ∑ b : LabelBridge (k i), |arg b| ^ 3) := hnorm_taylor
      _ ≤ 4 * (C3 * (x * Real.sqrt x)) :=
          mul_le_mul_of_nonneg_left hcube_le (by norm_num)
      _ = 4 * C3 * (x * Real.sqrt x) := by ring
      _ ≤ 4 * C3 * (x * Real.sqrt x) +
          4 * C4 * U ^ 4 * (q : ℝ) ^ 4 * x ^ 2 := by
          have hnonneg : 0 ≤ 4 * C4 * U ^ 4 * (q : ℝ) ^ 4 * x ^ 2 := by positivity
          linarith
  have hexp_second :
      ‖(1 - ((wordLetterVar u r k t i / 2 : ℝ) : ℂ)) -
          Complex.exp ((-(wordLetterVar u r k t i / 2 : ℝ) : ℝ) : ℂ)‖ ≤
        (U ^ 2 * x) ^ 2 := by
    have hz0 : 0 ≤ wordLetterVar u r k t i / 2 := by linarith
    have hbase := norm_one_sub_exp_neg_le_sq (z := wordLetterVar u r k t i / 2) hz0
    have hvar_sq : (wordLetterVar u r k t i / 2) ^ 2 ≤ wordLetterVar u r k t i ^ 2 := by
      nlinarith [hvar_nonneg]
    have hvar_le_sq : wordLetterVar u r k t i ^ 2 ≤ (U ^ 2 * x) ^ 2 := by
      exact pow_le_pow_left₀ hvar_nonneg hvar' 2
    exact hbase.trans (hvar_sq.trans hvar_le_sq)
  have htotal :
      ‖wordLetterCharAvg u r k t i -
          Complex.exp ((-(wordLetterVar u r k t i / 2 : ℝ) : ℝ) : ℂ)‖ ≤
        4 * C3 * (x * Real.sqrt x) +
          (4 * C4 * U ^ 4 * (q : ℝ) ^ 4 + U ^ 4) * x ^ 2 := by
    have hsplit_norm :
        wordLetterCharAvg u r k t i -
            Complex.exp ((-(wordLetterVar u r k t i / 2 : ℝ) : ℝ) : ℂ) =
          (wordLetterCharAvg u r k t i - (1 - ((wordLetterVar u r k t i / 2 : ℝ) : ℂ))) +
          ((1 - ((wordLetterVar u r k t i / 2 : ℝ) : ℂ)) -
            Complex.exp ((-(wordLetterVar u r k t i / 2 : ℝ) : ℝ) : ℂ)) := by ring
    have hsecond_sq : (U ^ 2 * x) ^ 2 = U ^ 4 * x ^ 2 := by ring
    calc
      ‖wordLetterCharAvg u r k t i -
          Complex.exp ((-(wordLetterVar u r k t i / 2 : ℝ) : ℝ) : ℂ)‖
          ≤ ‖wordLetterCharAvg u r k t i - (1 - ((wordLetterVar u r k t i / 2 : ℝ) : ℂ))‖ +
              ‖(1 - ((wordLetterVar u r k t i / 2 : ℝ) : ℂ)) -
                Complex.exp ((-(wordLetterVar u r k t i / 2 : ℝ) : ℝ) : ℂ)‖ := by
            rw [hsplit_norm]
            exact norm_add_le _ _
      _ ≤ (4 * C3 * (x * Real.sqrt x) +
            4 * C4 * U ^ 4 * (q : ℝ) ^ 4 * x ^ 2) + U ^ 4 * x ^ 2 := by
            rw [hsecond_sq] at hexp_second
            exact add_le_add htaylor_le hexp_second
      _ = 4 * C3 * (x * Real.sqrt x) +
            (4 * C4 * U ^ 4 * (q : ℝ) ^ 4 + U ^ 4) * x ^ 2 := by ring
  have hC1 : 4 * C3 ≤ C := by
    dsimp [C]
    exact le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
  have hC2 : 4 * C4 * U ^ 4 * (q : ℝ) ^ 4 + U ^ 4 ≤ C := by
    dsimp [C]
    exact le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)
  have hxsqrt_nonneg : 0 ≤ x * Real.sqrt x := mul_nonneg hx0 (Real.sqrt_nonneg x)
  have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
  calc
    ‖wordLetterCharAvg u r k t i -
        Complex.exp ((-(wordLetterVar u r k t i / 2 : ℝ) : ℝ) : ℂ)‖
        ≤ 4 * C3 * (x * Real.sqrt x) +
            (4 * C4 * U ^ 4 * (q : ℝ) ^ 4 + U ^ 4) * x ^ 2 := htotal
    _ ≤ C * (x * Real.sqrt x) + C * x ^ 2 := by
      exact add_le_add (mul_le_mul_of_nonneg_right hC1 hxsqrt_nonneg)
        (mul_le_mul_of_nonneg_right hC2 hx2_nonneg)
    _ = C * (x * Real.sqrt x + x ^ 2) := by ring


private lemma residualGap_zero_left (k : ℕ → ℕ) (t i : ℕ) :
    residualGap k 0 t i = (wordResidual k i t : ℝ) := by
  unfold residualGap
  have hzero : wordResidual k i 0 = 0 := wordResidual_zero_of_le (Nat.zero_le i)
  rw [hzero, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma wordLabelVar_zero_eq_sum_range {k : ℕ → ℕ} {s T : ℕ} (hsT : s ≤ T) :
    wordLabelVar k 0 s =
      ∑ i ∈ Finset.range T,
        (wordResidual k i s : ℝ) * ((k i : ℝ) - (wordResidual k i s : ℝ)) /
          ((k i : ℝ) + 1) := by
  unfold wordLabelVar
  have hterm : ∀ i ∈ Finset.range T,
      residualGap k 0 s i * ((k i : ℝ) - residualGap k 0 s i) / ((k i : ℝ) + 1) =
        (wordResidual k i s : ℝ) * ((k i : ℝ) - (wordResidual k i s : ℝ)) /
          ((k i : ℝ) + 1) := by
    intro i _
    rw [residualGap_zero_left]
  calc
    ∑ i ∈ Finset.range s,
        residualGap k 0 s i * ((k i : ℝ) - residualGap k 0 s i) / ((k i : ℝ) + 1)
        = ∑ i ∈ Finset.range T,
            residualGap k 0 s i * ((k i : ℝ) - residualGap k 0 s i) / ((k i : ℝ) + 1) := by
          refine Finset.sum_subset ?_ ?_
          · intro x hx
            exact Finset.mem_range.mpr
              (lt_of_lt_of_le (Finset.mem_range.mp hx) hsT)
          · intro x hxT hxs
            have hge : s ≤ x := Nat.le_of_not_gt (by simpa [Finset.mem_range] using hxs)
            have hres : wordResidual k x s = 0 := wordResidual_zero_of_le hge
            have hres0 : wordResidual k x 0 = 0 := wordResidual_zero_of_le (Nat.zero_le x)
            rw [residualGap, hres, hres0]
            simp
    _ = ∑ i ∈ Finset.range T,
        (wordResidual k i s : ℝ) * ((k i : ℝ) - (wordResidual k i s : ℝ)) /
          ((k i : ℝ) + 1) := Finset.sum_congr rfl hterm

private lemma wordLabelVar_eq_sum_range {k : ℕ → ℕ} {s t T : ℕ} (hst : s ≤ t) (htT : t ≤ T) :
    wordLabelVar k s t =
      ∑ i ∈ Finset.range T,
        |(wordResidual k i s : ℝ) - (wordResidual k i t : ℝ)| *
          ((k i : ℝ) - |(wordResidual k i s : ℝ) - (wordResidual k i t : ℝ)|) /
          ((k i : ℝ) + 1) := by
  unfold wordLabelVar
  calc
    ∑ i ∈ Finset.range t,
        residualGap k s t i * ((k i : ℝ) - residualGap k s t i) / ((k i : ℝ) + 1)
        = ∑ i ∈ Finset.range T,
            residualGap k s t i * ((k i : ℝ) - residualGap k s t i) / ((k i : ℝ) + 1) := by
          refine Finset.sum_subset ?_ ?_
          · intro x hx
            exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) htT)
          · intro x hxT hxt
            have hte : t ≤ x := Nat.le_of_not_gt (by simpa [Finset.mem_range] using hxt)
            have hsx : s ≤ x := hst.trans hte
            have hres_t : wordResidual k x t = 0 := wordResidual_zero_of_le hte
            have hres_s : wordResidual k x s = 0 := wordResidual_zero_of_le hsx
            rw [residualGap, hres_t, hres_s]
            simp
    _ = ∑ i ∈ Finset.range T,
        |(wordResidual k i s : ℝ) - (wordResidual k i t : ℝ)| *
          ((k i : ℝ) - |(wordResidual k i s : ℝ) - (wordResidual k i t : ℝ)|) /
          ((k i : ℝ) + 1) := by
          apply Finset.sum_congr rfl
          intro i _
          rfl

private lemma halfCov_identity {K x y : ℝ} (hx0 : 0 ≤ x) (hxK : x ≤ K)
    (_hy0 : 0 ≤ y) (_hyK : y ≤ K) :
    min x y * (K - max x y) / (K + 1) =
      (x * (K - x) + y * (K - y) - |x - y| * (K - |x - y|)) / (2 * (K + 1)) := by
  have hK : K + 1 ≠ 0 := by linarith
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]
    field_simp [hK]
    ring
  · rw [min_eq_right hyx, max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
    field_simp [hK]
    ring

private lemma sum_wordLetterHalfCov_eq_wordLabelCov {q : ℕ} (k : ℕ → ℕ) (t : Fin q → ℕ)
    (a b : Fin q) :
    ∑ i ∈ Finset.range (Finset.univ.sup t), wordLetterHalfCov k t i a b =
      wordLabelCov k (t a) (t b) := by
  let T : ℕ := Finset.univ.sup t
  let S : ℕ := t a
  let U : ℕ := t b
  have hST : S ≤ T := Finset.le_sup (f := t) (Finset.mem_univ a)
  have hUT : U ≤ T := Finset.le_sup (f := t) (Finset.mem_univ b)
  let fS : ℕ → ℝ := fun i => (wordResidual k i S : ℝ) *
    ((k i : ℝ) - (wordResidual k i S : ℝ)) / ((k i : ℝ) + 1)
  let fU : ℕ → ℝ := fun i => (wordResidual k i U : ℝ) *
    ((k i : ℝ) - (wordResidual k i U : ℝ)) / ((k i : ℝ) + 1)
  let fD : ℕ → ℝ := fun i => |(wordResidual k i S : ℝ) - (wordResidual k i U : ℝ)| *
    ((k i : ℝ) - |(wordResidual k i S : ℝ) - (wordResidual k i U : ℝ)|) / ((k i : ℝ) + 1)
  have hterm : ∀ i ∈ Finset.range T, wordLetterHalfCov k t i a b =
      (fS i + fU i - fD i) / 2 := by
    intro i _
    have hra0 : 0 ≤ (wordResidual k i S : ℝ) := Nat.cast_nonneg _
    have hraK : (wordResidual k i S : ℝ) ≤ (k i : ℝ) := wordResidual_le_cast k i S
    have hrb0 : 0 ≤ (wordResidual k i U : ℝ) := Nat.cast_nonneg _
    have hrbK : (wordResidual k i U : ℝ) ≤ (k i : ℝ) := wordResidual_le_cast k i U
    have hid := halfCov_identity (K := (k i : ℝ)) hra0 hraK hrb0 hrbK
    dsimp [wordLetterHalfCov, fS, fU, fD, S, U]
    rw [hid]
    field_simp [show (k i : ℝ) + 1 ≠ 0 by positivity]
    ring
  have hsumD : ∑ i ∈ Finset.range T, fD i =
      wordLabelVar k (min S U) (max S U) := by
    rcases le_total S U with hSU | hUS
    · have h := wordLabelVar_eq_sum_range (k := k) (s := S) (t := U) (T := T) hSU
        (hUT.trans (le_refl _) |> fun _ => by simpa [T] using hUT)
      -- h has max/min not needed; directly match
      have h' : wordLabelVar k S U =
          ∑ i ∈ Finset.range T, fD i := by
        simpa [fD] using h
      rw [min_eq_left hSU, max_eq_right hSU]
      exact h'.symm
    · have hUT' : U ≤ T := hUT
      have h := wordLabelVar_eq_sum_range (k := k) (s := U) (t := S) (T := T) hUS
        (hST.trans (le_refl _) |> fun _ => by simpa [T] using hST)
      have hfD_symm : ∀ i, fD i = |(wordResidual k i U : ℝ) - (wordResidual k i S : ℝ)| *
          ((k i : ℝ) - |(wordResidual k i U : ℝ) - (wordResidual k i S : ℝ)|) /
          ((k i : ℝ) + 1) := by
        intro i
        dsimp [fD]
        rw [abs_sub_comm]
      have h' : wordLabelVar k U S = ∑ i ∈ Finset.range T, fD i := by
        rw [h]
        apply Finset.sum_congr rfl
        intro i _
        exact (hfD_symm i).symm
      rw [min_eq_right hUS, max_eq_left hUS]
      exact h'.symm
  have hsumS : ∑ i ∈ Finset.range T, fS i = wordLabelVar k 0 S := by
    simpa [fS, T] using (wordLabelVar_zero_eq_sum_range (k := k) (s := S) (T := T) hST).symm
  have hsumU : ∑ i ∈ Finset.range T, fU i = wordLabelVar k 0 U := by
    simpa [fU, T] using (wordLabelVar_zero_eq_sum_range (k := k) (s := U) (T := T) hUT).symm
  calc
    ∑ i ∈ Finset.range T, wordLetterHalfCov k t i a b
        = ∑ i ∈ Finset.range T, (fS i + fU i - fD i) / 2 := Finset.sum_congr rfl hterm
    _ = (∑ i ∈ Finset.range T, (fS i + fU i - fD i)) / 2 := by rw [Finset.sum_div]
    _ = (∑ i ∈ Finset.range T, fS i + ∑ i ∈ Finset.range T, fU i -
          ∑ i ∈ Finset.range T, fD i) / 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = (wordLabelVar k 0 S + wordLabelVar k 0 U -
          wordLabelVar k (min S U) (max S U)) / 2 := by
        rw [hsumS, hsumU, hsumD]
    _ = wordLabelCov k (t a) (t b) := by
        unfold wordLabelCov
        rfl

private lemma sum_wordLetterVar_eq {q : ℕ} (u : Fin q → ℝ) {r : ℝ} (hr : 0 < r)
    (k : ℕ → ℕ) (t : Fin q → ℕ) :
    ∑ i ∈ Finset.range (Finset.univ.sup t), wordLetterVar u r k t i =
      (1 / r) * ∑ a, ∑ b, u a * u b * wordLabelCov k (t a) (t b) := by
  let T : ℕ := Finset.univ.sup t
  have h1 : ∑ i ∈ Finset.range T, wordLetterVar u r k t i =
      ∑ i ∈ Finset.range T, (1 / r) * ∑ a, ∑ b,
        u a * u b * wordLetterHalfCov k t i a b := by
    apply Finset.sum_congr rfl
    intro i _
    exact wordLetterVar_eq_sum_halfCov u hr k t i
  rw [h1]
  calc
    ∑ i ∈ Finset.range T, (1 / r) * ∑ a, ∑ b,
        u a * u b * wordLetterHalfCov k t i a b
        = (1 / r) * ∑ i ∈ Finset.range T, ∑ a, ∑ b,
            u a * u b * wordLetterHalfCov k t i a b := by
          rw [Finset.mul_sum]
    _ = (1 / r) * ∑ a, ∑ b, ∑ i ∈ Finset.range T,
            u a * u b * wordLetterHalfCov k t i a b := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
    _ = (1 / r) * ∑ a, ∑ b, u a * u b *
            ∑ i ∈ Finset.range T, wordLetterHalfCov k t i a b := by
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
    _ = (1 / r) * ∑ a, ∑ b, u a * u b * wordLabelCov k (t a) (t b) := by
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [show T = Finset.univ.sup t from rfl]
          rw [sum_wordLetterHalfCov_eq_wordLabelCov k t a b]



private lemma wordLabel_sum_letters {q : ℕ} (u : Fin q → ℝ) (k : ℕ → ℕ) (t : Fin q → ℕ)
    (β : ∀ i : ℕ, LabelBridge (k i)) :
    ∑ a : Fin q, u a * (wordLabel k β (t a) : ℝ) =
      ∑ i ∈ Finset.range (Finset.univ.sup t), ∑ a : Fin q,
        u a * ((β i).value (wordLetterIndex k t i a) : ℝ) := by
  let T : ℕ := Finset.univ.sup t
  have hword : ∀ a : Fin q,
      u a * (wordLabel k β (t a) : ℝ) =
        ∑ i ∈ Finset.range (t a),
          u a * ((β i).value (wordLetterIndex k t i a) : ℝ) := by
    intro a
    unfold wordLabel
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hidx : (⟨k i - wordResidual k i (t a), by omega⟩ : Fin (k i + 1)) =
        wordLetterIndex k t i a := by
      apply Fin.ext
      rfl
    rw [hidx]
  have hextend : ∀ a : Fin q,
      ∑ i ∈ Finset.range (t a),
          u a * ((β i).value (wordLetterIndex k t i a) : ℝ) =
        ∑ i ∈ Finset.range T,
          u a * ((β i).value (wordLetterIndex k t i a) : ℝ) := by
    intro a
    have htaT : t a ≤ T := Finset.le_sup (f := t) (Finset.mem_univ a)
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) htaT)
    · intro x _ hxt
      have hge : t a ≤ x := Nat.le_of_not_gt (by simpa [Finset.mem_range] using hxt)
      have hres : wordResidual k x (t a) = 0 := wordResidual_zero_of_le hge
      have hidx : wordLetterIndex k t x a = Fin.last (k x) := by
        apply Fin.ext
        simp [wordLetterIndex, hres]
      rw [hidx, (β x).finish]
      simp
  calc
    ∑ a : Fin q, u a * (wordLabel k β (t a) : ℝ)
        = ∑ a : Fin q, ∑ i ∈ Finset.range (t a),
            u a * ((β i).value (wordLetterIndex k t i a) : ℝ) :=
          Finset.sum_congr rfl fun a _ => hword a
    _ = ∑ a : Fin q, ∑ i ∈ Finset.range T,
            u a * ((β i).value (wordLetterIndex k t i a) : ℝ) :=
          Finset.sum_congr rfl fun a _ => hextend a
    _ = ∑ i ∈ Finset.range T, ∑ a : Fin q,
            u a * ((β i).value (wordLetterIndex k t i a) : ℝ) := Finset.sum_comm

private lemma wordLabel_sum_letters_div {q : ℕ} (u : Fin q → ℝ) (r : ℝ) (k : ℕ → ℕ)
    (t : Fin q → ℕ) (β : ∀ i : ℕ, LabelBridge (k i)) :
    ∑ a : Fin q, u a * (wordLabel k β (t a) : ℝ) / √(2 * r) =
      ∑ i ∈ Finset.range (Finset.univ.sup t), ∑ a : Fin q,
        u a * ((β i).value (wordLetterIndex k t i a) : ℝ) / √(2 * r) := by
  calc
    ∑ a : Fin q, u a * (wordLabel k β (t a) : ℝ) / √(2 * r)
        = (∑ a : Fin q, u a * (wordLabel k β (t a) : ℝ)) / √(2 * r) := by
          rw [← Finset.sum_div]
    _ = (∑ i ∈ Finset.range (Finset.univ.sup t), ∑ a : Fin q,
          u a * ((β i).value (wordLetterIndex k t i a) : ℝ)) / √(2 * r) := by
          rw [wordLabel_sum_letters]
    _ = ∑ i ∈ Finset.range (Finset.univ.sup t), (∑ a : Fin q,
          u a * ((β i).value (wordLetterIndex k t i a) : ℝ)) / √(2 * r) := by
          rw [Finset.sum_div]
    _ = ∑ i ∈ Finset.range (Finset.univ.sup t), ∑ a : Fin q,
          u a * ((β i).value (wordLetterIndex k t i a) : ℝ) / √(2 * r) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_div]

private lemma sum_subtype_range {T : ℕ} (f : ℕ → ℝ) :
    (∑ i : (Finset.range T), f i.1) = ∑ i ∈ Finset.range T, f i := by
  simpa using (Finset.sum_attach (Finset.range T) f)

private lemma prod_subtype_range {T : ℕ} (f : ℕ → ℂ) :
    (∏ i : (Finset.range T), f i.1) = ∏ i ∈ Finset.range T, f i := by
  simpa using (Finset.prod_attach (Finset.range T) f)

private lemma integral_labelLaw_eq_prod {q : ℕ} (u : Fin q → ℝ) {r : ℝ} (_hr : 0 < r)
    (k : ℕ → ℕ) (t : Fin q → ℕ) :
    ∫ z : ℕ → ℤ,
      Complex.exp (((∑ a, u a * (z (t a) : ℝ) / √(2 * r) : ℝ) : ℂ) * Complex.I)
        ∂labelLaw k =
      ∏ i ∈ Finset.range (Finset.univ.sup t), wordLetterCharAvg u r k t i := by
  let T : ℕ := Finset.univ.sup t
  let s : Finset ℕ := Finset.range T
  let μ : ∀ i : ℕ, Measure (LabelBridge (k i)) :=
    fun i => (uniformOn (Set.univ : Set (LabelBridge (k i))) : Measure (LabelBridge (k i)))
  let F : (ℕ → ℤ) → ℂ := fun z =>
    Complex.exp (((∑ a, u a * (z (t a) : ℝ) / √(2 * r) : ℝ) : ℂ) * Complex.I)
  let hfin : ((i : s) → LabelBridge (k i)) → ℂ := fun y =>
    Complex.exp (((∑ i : s, ∑ a : Fin q,
      u a * ((y i).value (wordLetterIndex k t i.1 a) : ℝ) / √(2 * r) : ℝ) : ℂ) * Complex.I)
  let fcoord : (i : s) → LabelBridge (k i.1) → ℂ := fun i b =>
    Complex.exp (((∑ a : Fin q,
      u a * (b.value (wordLetterIndex k t i.1 a) : ℝ) / √(2 * r) : ℝ) : ℂ) * Complex.I)
  have hFmeas : Measurable F := by
    dsimp [F]
    refine Complex.continuous_exp.measurable.comp ?_
    refine Measurable.mul ?_ measurable_const
    refine Complex.continuous_ofReal.measurable.comp ?_
    refine Finset.measurable_sum _ fun a _ => ?_
    have hzR : Measurable (fun z : ℕ → ℤ => (z (t a) : ℝ)) := by
      exact Measurable.of_discrete.comp (measurable_pi_apply (t a))
    exact (measurable_const.mul hzR).div_const _
  have hfin_meas : Measurable hfin := by
    dsimp [hfin]
    refine Complex.continuous_exp.measurable.comp ?_
    refine Measurable.mul ?_ measurable_const
    refine Complex.continuous_ofReal.measurable.comp ?_
    refine Finset.measurable_sum _ fun i _ => ?_
    refine Finset.measurable_sum _ fun a _ => ?_
    have hy : Measurable (fun y : ((i : s) → LabelBridge (k i)) =>
        (y i).value (wordLetterIndex k t i.1 a)) := by
      exact (Measurable.of_discrete (f := fun b : LabelBridge (k i) =>
        b.value (wordLetterIndex k t i.1 a))).comp (measurable_pi_apply i)
    have hyR : Measurable (fun y : ((i : s) → LabelBridge (k i)) =>
        ((y i).value (wordLetterIndex k t i.1 a) : ℝ)) :=
      (Measurable.of_discrete (f := fun n : ℤ => (n : ℝ))).comp hy
    exact (measurable_const.mul hyR).div_const _
  have hlabel_meas : Measurable (fun β : (∀ i : ℕ, LabelBridge (k i)) =>
      fun b : ℕ => wordLabel k β b) := measurable_wordLabel k
  have hcongr : ∀ β : (∀ i : ℕ, LabelBridge (k i)),
      F (fun b => wordLabel k β b) = hfin (s.restrict β) := by
    intro β
    have hsum_eq : (∑ a : Fin q, u a * (wordLabel k β (t a) : ℝ) / √(2 * r)) =
        ∑ i : s, ∑ a : Fin q,
          u a * ((β i).value (wordLetterIndex k t i.1 a) : ℝ) / √(2 * r) := by
      dsimp [s, T]
      rw [wordLabel_sum_letters_div]
      exact (sum_subtype_range (fun i => ∑ a : Fin q,
        u a * ((β i).value (wordLetterIndex k t i a) : ℝ) / √(2 * r))).symm
    dsimp [F, hfin]
    rw [hsum_eq]
    simp
  have hprod_fun : hfin = fun y : ((i : s) → LabelBridge (k i)) =>
      ∏ i : s, fcoord i (y i) := by
    funext y
    dsimp [hfin, fcoord]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  have hint_prod :
      ∫ y : ((i : s) → LabelBridge (k i)), hfin y ∂Measure.pi (fun i : s => μ i) =
        ∏ i : s, ∫ b : LabelBridge (k i.1), fcoord i b ∂μ i := by
    rw [hprod_fun]
    exact integral_fintype_prod_eq_prod fcoord
  have hcoord_int : ∀ i : s,
      ∫ b : LabelBridge (k i.1), fcoord i b ∂μ i =
        wordLetterCharAvg u r k t i.1 := by
    intro i
    rw [show μ i = (uniformOn (Set.univ : Set (LabelBridge (k i.1))) :
        Measure (LabelBridge (k i.1))) from rfl]
    exact (wordLetterCharAvg_eq_integral u r k t i.1).symm
  calc
    ∫ z : ℕ → ℤ,
        Complex.exp (((∑ a, u a * (z (t a) : ℝ) / √(2 * r) : ℝ) : ℂ) * Complex.I)
          ∂labelLaw k
        = ∫ β : (∀ i : ℕ, LabelBridge (k i)),
            F (fun b => wordLabel k β b) ∂Measure.infinitePi μ := by
          rw [labelLaw, integral_map hlabel_meas.aemeasurable hFmeas.aestronglyMeasurable]
    _ = ∫ β : (∀ i : ℕ, LabelBridge (k i)),
            hfin (s.restrict β) ∂Measure.infinitePi μ := by
          apply integral_congr_ae
          filter_upwards with β
          exact hcongr β
    _ = ∫ y : ((i : s) → LabelBridge (k i)), hfin y ∂Measure.pi (fun i : s => μ i) :=
          integral_restrict_infinitePi (μ := μ) (s := s) hfin_meas.aestronglyMeasurable
    _ = ∏ i : s, wordLetterCharAvg u r k t i.1 := by
          rw [hint_prod]
          apply Fintype.prod_congr
          intro i
          exact hcoord_int i
    _ = ∏ i ∈ Finset.range (Finset.univ.sup t), wordLetterCharAvg u r k t i := by
          exact prod_subtype_range (fun i => wordLetterCharAvg u r k t i)



private lemma prod_wordLetter_exp_eq {q : ℕ} (u : Fin q → ℝ) {r : ℝ} (hr : 0 < r)
    (k : ℕ → ℕ) (t : Fin q → ℕ) :
    ∏ i ∈ Finset.range (Finset.univ.sup t),
        Complex.exp ((-(wordLetterVar u r k t i / 2 : ℝ) : ℝ) : ℂ) =
      Complex.exp ((-(∑ a, ∑ b, u a * u b *
        (wordLabelCov k (t a) (t b) / r)) / 2 : ℝ) : ℂ) := by
  have hsum_rw : (1 / r) * ∑ a, ∑ b, u a * u b * wordLabelCov k (t a) (t b) =
      ∑ a, ∑ b, u a * u b * (wordLabelCov k (t a) (t b) / r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hreal : ∑ i ∈ Finset.range (Finset.univ.sup t),
        (-(wordLetterVar u r k t i / 2 : ℝ)) =
      -(∑ a, ∑ b, u a * u b * (wordLabelCov k (t a) (t b) / r)) / 2 := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, sum_wordLetterVar_eq u hr k t, hsum_rw]
    ring
  rw [← Complex.exp_sum]
  congr 1
  rw [← Complex.ofReal_sum, hreal]

private lemma norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (φ g : ι → ℂ) (hφ : ∀ i ∈ s, ‖φ i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖∏ i ∈ s, φ i - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖φ i - g i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hφa : ‖φ a‖ ≤ 1 := hφ a (Finset.mem_insert_self a s)
      have hga : ‖g a‖ ≤ 1 := hg a (Finset.mem_insert_self a s)
      have hφs : ∀ i ∈ s, ‖φ i‖ ≤ 1 := fun i hi => hφ i (Finset.mem_insert_of_mem hi)
      have hgs : ∀ i ∈ s, ‖g i‖ ≤ 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have ihs := ih hφs hgs
      have hdecomp : (∏ i ∈ insert a s, φ i) - (∏ i ∈ insert a s, g i) =
          φ a * ((∏ i ∈ s, φ i) - (∏ i ∈ s, g i)) +
            (φ a - g a) * (∏ i ∈ s, g i) := by
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        ring
      have hprod_g_le_one : ‖∏ i ∈ s, g i‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) hgs
      calc
        ‖∏ i ∈ insert a s, φ i - ∏ i ∈ insert a s, g i‖
            = ‖φ a * ((∏ i ∈ s, φ i) - (∏ i ∈ s, g i)) +
                (φ a - g a) * (∏ i ∈ s, g i)‖ := by rw [hdecomp]
        _ ≤ ‖φ a * ((∏ i ∈ s, φ i) - (∏ i ∈ s, g i))‖ +
              ‖(φ a - g a) * (∏ i ∈ s, g i)‖ := norm_add_le _ _
        _ ≤ 1 * ‖(∏ i ∈ s, φ i) - (∏ i ∈ s, g i)‖ +
              ‖φ a - g a‖ * 1 := by
            rw [norm_mul, norm_mul]
            exact add_le_add
              (mul_le_mul_of_nonneg_right hφa (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hprod_g_le_one (norm_nonneg _))
        _ ≤ ∑ i ∈ s, ‖φ i - g i‖ + ‖φ a - g a‖ := by
            rw [one_mul, mul_one]
            exact add_le_add ihs le_rfl
        _ = ∑ i ∈ insert a s, ‖φ i - g i‖ := by
            rw [Finset.sum_insert ha]
            ring



private noncomputable def bridgeCharAvg {q : ℕ} (k : ℕ) (v : Fin q → ℝ)
    (idx : Fin q → Fin (k + 1)) : ℂ :=
  (∑ b : LabelBridge k,
      Complex.exp (((∑ a : Fin q,
        v a * (b.value (idx a) : ℝ) / √(k : ℝ) : ℝ) : ℂ) * Complex.I)) /
    (Fintype.card (LabelBridge k) : ℂ)

private noncomputable def bridgeComboVar {q : ℕ} (k : ℕ) (v : Fin q → ℝ)
    (idx : Fin q → Fin (k + 1)) : ℝ :=
  (1 / (Fintype.card (LabelBridge k) : ℝ)) *
    ∑ b : LabelBridge k,
      (∑ a : Fin q, v a * (b.value (idx a) : ℝ) / √(k : ℝ)) ^ 2

private lemma bridgeComboVar_eq_formula {q : ℕ} (k : ℕ) (v : Fin q → ℝ)
    (idx : Fin q → Fin (k + 1)) (hk : 0 < k) :
    bridgeComboVar k v idx =
      (2 / (k : ℝ)) * ∑ a : Fin q, ∑ b : Fin q,
        v a * v b * bridgeHalfCov k (idx a) (idx b) := by
  let C : ℝ := (Fintype.card (LabelBridge k) : ℝ)
  have hC : C ≠ 0 := card_labelBridge_ne_zero k
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  let arg : LabelBridge k → ℝ := fun β =>
    ∑ a : Fin q, v a * (β.value (idx a) : ℝ) / √(k : ℝ)
  let term : Fin q → Fin q → LabelBridge k → ℝ := fun a b β =>
    (v a * (β.value (idx a) : ℝ) / √(k : ℝ)) *
      (v b * (β.value (idx b) : ℝ) / √(k : ℝ))
  have hpoint : ∀ β : LabelBridge k,
      (arg β) ^ 2 = ∑ a : Fin q, ∑ b : Fin q, term a b β := by
    intro β
    dsimp [arg]
    rw [sq, Finset.sum_mul_sum]
  have hswap : ∑ β : LabelBridge k, ∑ a : Fin q, ∑ b : Fin q, term a b β =
      ∑ a : Fin q, ∑ b : Fin q, ∑ β : LabelBridge k, term a b β := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  have hpair : ∀ a b : Fin q, (1 / C) * ∑ β : LabelBridge k, term a b β =
      (v a * v b / (k : ℝ)) * (2 * bridgeHalfCov k (idx a) (idx b)) := by
    intro a b
    have hterm : ∀ β : LabelBridge k,
        term a b β = (v a * v b / (k : ℝ)) *
          ((β.value (idx a) : ℝ) * (β.value (idx b) : ℝ)) := by
      intro β
      dsimp [term]
      have hs2 : √(k : ℝ) * √(k : ℝ) = (k : ℝ) := by
        rw [← sq, Real.sq_sqrt hkR.le]
      rw [div_mul_div_comm, hs2]
      ring
    have hsum : ∑ β : LabelBridge k, term a b β =
        (v a * v b / (k : ℝ)) *
          ∑ β : LabelBridge k,
            ((β.value (idx a) : ℝ) * (β.value (idx b) : ℝ)) := by
      simp_rw [hterm]
      rw [← Finset.mul_sum]
    rw [hsum]
    have hbridge := bridgeAvg_value_mul_value (k := k) (idx a) (idx b)
    have hbridge' : (1 / C) * ∑ β : LabelBridge k,
        ((β.value (idx a) : ℝ) * (β.value (idx b) : ℝ)) =
          2 * bridgeHalfCov k (idx a) (idx b) := by
      change (1 / (Fintype.card (LabelBridge k) : ℝ)) *
          ∑ β : LabelBridge k,
            ((β.value (idx a) : ℝ) * (β.value (idx b) : ℝ)) = _
      rw [hbridge]
      unfold bridgeHalfCov
      ring
    calc
      (1 / C) * ((v a * v b / (k : ℝ)) *
            ∑ β : LabelBridge k,
              ((β.value (idx a) : ℝ) * (β.value (idx b) : ℝ)))
          = (v a * v b / (k : ℝ)) *
              ((1 / C) * ∑ β : LabelBridge k,
                ((β.value (idx a) : ℝ) * (β.value (idx b) : ℝ))) := by ring
      _ = (v a * v b / (k : ℝ)) * (2 * bridgeHalfCov k (idx a) (idx b)) := by rw [hbridge']
  have hmain : bridgeComboVar k v idx =
      (1 / C) * ∑ a : Fin q, ∑ b : Fin q, ∑ β : LabelBridge k, term a b β := by
    unfold bridgeComboVar
    simp_rw [show ∀ β : LabelBridge k,
        (∑ a : Fin q, v a * (β.value (idx a) : ℝ) / √(k : ℝ)) ^ 2 =
          ∑ a : Fin q, ∑ b : Fin q, term a b β from hpoint]
    rw [hswap]
  rw [hmain]
  calc
    (1 / C) * ∑ a : Fin q, ∑ b : Fin q, ∑ β : LabelBridge k, term a b β
        = ∑ a : Fin q, ∑ b : Fin q,
            (1 / C) * ∑ β : LabelBridge k, term a b β := by
          simp only [Finset.mul_sum]
    _ = ∑ a : Fin q, ∑ b : Fin q,
          (v a * v b / (k : ℝ)) * (2 * bridgeHalfCov k (idx a) (idx b)) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          exact hpair a b
    _ = (2 / (k : ℝ)) * ∑ a : Fin q, ∑ b : Fin q,
          v a * v b * bridgeHalfCov k (idx a) (idx b) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring

private lemma bridgeHalfCov_eq_normalized {k : ℕ} (hk : 0 < k) (j l : Fin (k + 1)) :
    bridgeHalfCov k j l =
      ((k : ℝ) ^ 2 / ((k : ℝ) + 1)) *
        (min ((j : ℝ) / (k : ℝ)) ((l : ℝ) / (k : ℝ)) *
          (1 - max ((j : ℝ) / (k : ℝ)) ((l : ℝ) / (k : ℝ)))) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold bridgeHalfCov
  rw [min_div_div_right hkR.le, max_div_div_right hkR.le]
  field_simp [hkR.ne', show (k : ℝ) + 1 ≠ 0 by positivity]

private lemma bridgeComboVar_eq_normalized {q : ℕ} (k : ℕ) (v : Fin q → ℝ)
    (idx : Fin q → Fin (k + 1)) (hk : 0 < k) :
    bridgeComboVar k v idx =
      (2 * ((k : ℝ) / ((k : ℝ) + 1))) *
        ∑ a : Fin q, ∑ b : Fin q, v a * v b *
          (min ((idx a : ℝ) / (k : ℝ)) ((idx b : ℝ) / (k : ℝ)) *
            (1 - max ((idx a : ℝ) / (k : ℝ)) ((idx b : ℝ) / (k : ℝ)))) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  let N : Fin q → Fin q → ℝ := fun a b =>
    min ((idx a : ℝ) / (k : ℝ)) ((idx b : ℝ) / (k : ℝ)) *
      (1 - max ((idx a : ℝ) / (k : ℝ)) ((idx b : ℝ) / (k : ℝ)))
  have hpull : ∑ a : Fin q, ∑ b : Fin q,
        v a * v b * (((k : ℝ) ^ 2 / ((k : ℝ) + 1)) * N a b) =
      ((k : ℝ) ^ 2 / ((k : ℝ) + 1)) *
        ∑ a : Fin q, ∑ b : Fin q, v a * v b * N a b := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [bridgeComboVar_eq_formula k v idx hk]
  calc
    (2 / (k : ℝ)) * ∑ a : Fin q, ∑ b : Fin q,
        v a * v b * bridgeHalfCov k (idx a) (idx b)
        = (2 / (k : ℝ)) * ∑ a : Fin q, ∑ b : Fin q,
            v a * v b * (((k : ℝ) ^ 2 / ((k : ℝ) + 1)) * N a b) := by
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [bridgeHalfCov_eq_normalized hk]
    _ = (2 / (k : ℝ)) * (((k : ℝ) ^ 2 / ((k : ℝ) + 1)) *
          ∑ a : Fin q, ∑ b : Fin q, v a * v b * N a b) := by
          rw [hpull]
    _ = (2 * ((k : ℝ) / ((k : ℝ) + 1))) *
          ∑ a : Fin q, ∑ b : Fin q, v a * v b * N a b := by
          field_simp [hkR.ne', hk1]



private lemma norm_exp_I_mul_sub_exp_I_mul_le (x y : ℝ) :
    ‖Complex.exp (((x : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((y : ℝ) : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hfactor : Complex.exp (((x : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((y : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((y : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((((x - y : ℝ) : ℂ) * Complex.I)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfactor, norm_mul,
    show ((y : ℝ) : ℂ) * Complex.I = Complex.I * ((y : ℝ) : ℂ) by ring,
    Complex.norm_exp_I_mul_ofReal, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)
  rw [show (((x - y : ℝ) : ℂ) * Complex.I) = Complex.I * ((x - y : ℝ) : ℂ) by ring]
  simpa [Real.norm_eq_abs] using h

private lemma avg_abs_bridgeValue_div_sqrt_le_sqrt_two {k : ℕ} (hk : 0 < k)
    (j : Fin (k + 1)) :
    (1 / (Fintype.card (LabelBridge k) : ℝ)) *
        ∑ b : LabelBridge k, |(b.value j : ℝ)| / √(k : ℝ) ≤ Real.sqrt 2 := by
  let C : ℝ := (Fintype.card (LabelBridge k) : ℝ)
  have hCpos : 0 < C := card_labelBridge_pos k
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have havg_nonneg : 0 ≤ (1 / C) * ∑ b : LabelBridge k, |(b.value j : ℝ)| := by
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ => abs_nonneg _)
  have hcs_sq : ((1 / C) * ∑ b : LabelBridge k, |(b.value j : ℝ)|) ^ 2 ≤
      (1 / C) * ∑ b : LabelBridge k, (b.value j : ℝ) ^ 2 := by
    have h := avg_abs_le_sqrt_avg_sq (f := fun b : LabelBridge k => (b.value j : ℝ))
    -- h : avg |f| ≤ sqrt (avg f^2)
    have hR : 0 ≤ (1 / C) * ∑ b : LabelBridge k, (b.value j : ℝ) ^ 2 := by
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ => sq_nonneg _)
    have hpow := pow_le_pow_left₀ havg_nonneg h 2
    calc
      ((1 / C) * ∑ b : LabelBridge k, |(b.value j : ℝ)|) ^ 2
          ≤ (Real.sqrt ((1 / C) * ∑ b : LabelBridge k, (b.value j : ℝ) ^ 2)) ^ 2 := hpow
      _ = (1 / C) * ∑ b : LabelBridge k, (b.value j : ℝ) ^ 2 := Real.sq_sqrt hR
  have hb2 : (1 / C) * ∑ b : LabelBridge k, (b.value j : ℝ) ^ 2 =
      2 * (j : ℝ) * ((k : ℝ) - (j : ℝ)) / ((k : ℝ) + 1) := by
    simpa [C] using bridgeAvg_value_sq (k := k) j
  have hjle : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hnum_le : 2 * (j : ℝ) * ((k : ℝ) - (j : ℝ)) ≤ 2 * (k : ℝ) * ((k : ℝ) + 1) := by
    have hkj0 : 0 ≤ (k : ℝ) - (j : ℝ) := by linarith
    have hmul : (j : ℝ) * ((k : ℝ) - (j : ℝ)) ≤ (k : ℝ) * ((k : ℝ) + 1) := by
      have h1 : (j : ℝ) * ((k : ℝ) - (j : ℝ)) ≤ (k : ℝ) * ((k : ℝ) - (j : ℝ)) :=
        mul_le_mul_of_nonneg_right hjle hkj0
      have h2 : (k : ℝ) * ((k : ℝ) - (j : ℝ)) ≤ (k : ℝ) * ((k : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      exact h1.trans h2
    nlinarith
  have hden : 0 < (k : ℝ) + 1 := by positivity
  have hb2_le : (1 / C) * ∑ b : LabelBridge k, (b.value j : ℝ) ^ 2 ≤ 2 * (k : ℝ) := by
    rw [hb2]
    rw [div_le_iff₀ hden]
    nlinarith
  have hsq : (((1 / C) * ∑ b : LabelBridge k, |(b.value j : ℝ)|) / √(k : ℝ)) ^ 2 ≤ 2 := by
    have hdiv : (((1 / C) * ∑ b : LabelBridge k, |(b.value j : ℝ)|) / √(k : ℝ)) ^ 2 =
        ((1 / C) * ∑ b : LabelBridge k, |(b.value j : ℝ)|) ^ 2 / (k : ℝ) := by
      rw [div_pow, Real.sq_sqrt hkR.le]
    rw [hdiv]
    have h1 : ((1 / C) * ∑ b : LabelBridge k, |(b.value j : ℝ)|) ^ 2 / (k : ℝ) ≤
        ((1 / C) * ∑ b : LabelBridge k, (b.value j : ℝ) ^ 2) / (k : ℝ) := by
      exact div_le_div_of_nonneg_right hcs_sq hkR.le
    have h2 : ((1 / C) * ∑ b : LabelBridge k, (b.value j : ℝ) ^ 2) / (k : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hkR]
      linarith
    exact h1.trans h2
  have hrew : (1 / C) * ∑ b : LabelBridge k, |(b.value j : ℝ)| / √(k : ℝ) =
      ((1 / C) * ∑ b : LabelBridge k, |(b.value j : ℝ)|) / √(k : ℝ) := by
    rw [← Finset.sum_div]
    ring
  rw [hrew]
  exact Real.le_sqrt_of_sq_le hsq

private lemma norm_bridgeCharAvg_sub_le {q : ℕ} {k : ℕ} (hk : 0 < k)
    (v w : Fin q → ℝ) (idx : Fin q → Fin (k + 1)) :
    ‖bridgeCharAvg k v idx - bridgeCharAvg k w idx‖ ≤
      Real.sqrt 2 * ∑ a : Fin q, |v a - w a| := by
  let C : ℝ := (Fintype.card (LabelBridge k) : ℝ)
  have hCpos : 0 < C := card_labelBridge_pos k
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkS : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hkR
  let B : Fin q → LabelBridge k → ℝ := fun a b => (b.value (idx a) : ℝ)
  let Sv : LabelBridge k → ℝ := fun b => ∑ a : Fin q, v a * B a b / √(k : ℝ)
  let Sw : LabelBridge k → ℝ := fun b => ∑ a : Fin q, w a * B a b / √(k : ℝ)
  have hdiff_fun : bridgeCharAvg k v idx - bridgeCharAvg k w idx =
      (∑ b : LabelBridge k,
        (Complex.exp (((Sv b : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((Sw b : ℝ) : ℂ) * Complex.I))) /
        (Fintype.card (LabelBridge k) : ℂ) := by
    dsimp [bridgeCharAvg, Sv, Sw, B]
    rw [← sub_div, ← Finset.sum_sub_distrib]
  have hnorm_sum :
      ‖bridgeCharAvg k v idx - bridgeCharAvg k w idx‖ ≤
        (1 / C) * ∑ b : LabelBridge k, ‖Complex.exp (((Sv b : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((Sw b : ℝ) : ℂ) * Complex.I)‖ := by
    rw [hdiff_fun, norm_div]
    have hnorm_card : ‖(Fintype.card (LabelBridge k) : ℂ)‖ =
        (Fintype.card (LabelBridge k) : ℝ) := by simp
    rw [hnorm_card]
    have hnum := norm_sum_le (s := (Finset.univ : Finset (LabelBridge k)))
      (f := fun b : LabelBridge k =>
        Complex.exp (((Sv b : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((Sw b : ℝ) : ℂ) * Complex.I))
    have hdiv := div_le_div_of_nonneg_right hnum hCpos.le
    simpa [C, one_div, div_eq_mul_inv, mul_comm] using hdiv
  have hnorm_point : ∀ b : LabelBridge k,
      ‖Complex.exp (((Sv b : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((Sw b : ℝ) : ℂ) * Complex.I)‖ ≤
        |Sv b - Sw b| := fun b => norm_exp_I_mul_sub_exp_I_mul_le (Sv b) (Sw b)
  have hSv_sub_Sw : ∀ b : LabelBridge k,
      Sv b - Sw b = ∑ a : Fin q, (v a - w a) * B a b / √(k : ℝ) := by
    intro b
    dsimp [Sv, Sw]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hpoint_abs : ∀ b : LabelBridge k,
      |Sv b - Sw b| ≤ ∑ a : Fin q, |v a - w a| * |B a b| / √(k : ℝ) := by
    intro b
    rw [hSv_sub_Sw b]
    calc
      |∑ a : Fin q, (v a - w a) * B a b / √(k : ℝ)|
          ≤ ∑ a : Fin q, |(v a - w a) * B a b / √(k : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : Fin q, |v a - w a| * |B a b| / √(k : ℝ) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [abs_div, abs_mul, abs_of_nonneg hkS.le]
  have hsum_point : ∑ b : LabelBridge k,
        ‖Complex.exp (((Sv b : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((Sw b : ℝ) : ℂ) * Complex.I)‖ ≤
      ∑ a : Fin q, |v a - w a| *
        ∑ b : LabelBridge k, |B a b| / √(k : ℝ) := by
    calc
      ∑ b : LabelBridge k,
          ‖Complex.exp (((Sv b : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((Sw b : ℝ) : ℂ) * Complex.I)‖
          ≤ ∑ b : LabelBridge k, |Sv b - Sw b| :=
            Finset.sum_le_sum fun b _ => hnorm_point b
      _ ≤ ∑ b : LabelBridge k, ∑ a : Fin q, |v a - w a| * |B a b| / √(k : ℝ) :=
            Finset.sum_le_sum fun b _ => hpoint_abs b
      _ = ∑ a : Fin q, ∑ b : LabelBridge k, |v a - w a| * |B a b| / √(k : ℝ) :=
            Finset.sum_comm
      _ = ∑ a : Fin q, |v a - w a| *
            ∑ b : LabelBridge k, |B a b| / √(k : ℝ) := by
            apply Finset.sum_congr rfl
            intro a _
            calc
              ∑ b : LabelBridge k, |v a - w a| * |B a b| / √(k : ℝ)
                  = (∑ b : LabelBridge k, |v a - w a| * |B a b|) / √(k : ℝ) := by
                    rw [← Finset.sum_div]
              _ = (|v a - w a| * ∑ b : LabelBridge k, |B a b|) / √(k : ℝ) := by
                    rw [← Finset.mul_sum]
              _ = |v a - w a| * ((∑ b : LabelBridge k, |B a b|) / √(k : ℝ)) := by
                    ring
              _ = |v a - w a| * ∑ b : LabelBridge k, |B a b| / √(k : ℝ) := by
                    rw [Finset.sum_div]
  have hfinal : (1 / C) * ∑ b : LabelBridge k,
        ‖Complex.exp (((Sv b : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((Sw b : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.sqrt 2 * ∑ a : Fin q, |v a - w a| := by
    have h1 : (1 / C) * ∑ b : LabelBridge k,
          ‖Complex.exp (((Sv b : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((Sw b : ℝ) : ℂ) * Complex.I)‖ ≤
        (1 / C) * ∑ a : Fin q, |v a - w a| *
          ∑ b : LabelBridge k, |B a b| / √(k : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_point (by positivity)
    have h2 : (1 / C) * ∑ a : Fin q, |v a - w a| *
          ∑ b : LabelBridge k, |B a b| / √(k : ℝ) ≤
        ∑ a : Fin q, |v a - w a| * Real.sqrt 2 := by
      have hpull : (1 / C) * ∑ a : Fin q, |v a - w a| *
          ∑ b : LabelBridge k, |B a b| / √(k : ℝ) =
          ∑ a : Fin q, |v a - w a| *
            ((1 / C) * ∑ b : LabelBridge k, |B a b| / √(k : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      rw [hpull]
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (avg_abs_bridgeValue_div_sqrt_le_sqrt_two hk (idx a))
        (abs_nonneg _)
    have h3 : ∑ a : Fin q, |v a - w a| * Real.sqrt 2 =
        Real.sqrt 2 * ∑ a : Fin q, |v a - w a| := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    exact (h1.trans h2).trans_eq h3
  exact hnorm_sum.trans hfinal



private lemma tendsto_bridgeComboVar {q : ℕ} {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {v : ℕ → Fin q → ℝ} {vlim : Fin q → ℝ}
    (hv : ∀ a : Fin q, Tendsto (fun n => v n a) atTop (𝓝 (vlim a)))
    {idx : ∀ n, Fin q → Fin (k n + 1)} {s : Fin q → ℝ}
    (hs : ∀ a : Fin q, Tendsto (fun n => ((idx n a : ℕ) : ℝ) / (k n : ℝ)) atTop (𝓝 (s a))) :
    Tendsto (fun n => bridgeComboVar (k n) (v n) (idx n)) atTop
      (𝓝 (2 * ∑ a : Fin q, ∑ b : Fin q,
        vlim a * vlim b * (min (s a) (s b) - s a * s b))) := by
  let sn : ℕ → Fin q → ℝ := fun n a => ((idx n a : ℕ) : ℝ) / (k n : ℝ)
  have hkR : Tendsto (fun n => (k n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk
  have hden : Tendsto (fun n => (k n : ℝ) + 1) atTop atTop :=
    hkR.atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun n => 1 / ((k n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hratio_one : Tendsto (fun n => (k n : ℝ) / ((k n : ℝ) + 1)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n => 1 - 1 / ((k n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    have hsub' : Tendsto (fun n => 1 - 1 / ((k n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using hsub
    refine hsub'.congr' ?_
    filter_upwards [hk.eventually_gt_atTop 0] with n hn
    have hkpos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast hn
    have hden0 : (k n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden0]
    ring
  have hprefactor : Tendsto (fun n => 2 * ((k n : ℝ) / ((k n : ℝ) + 1))) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.mul hratio_one
  have hsum_terms : Tendsto (fun n => ∑ a : Fin q, ∑ b : Fin q,
        v n a * v n b *
          (min (sn n a) (sn n b) * (1 - max (sn n a) (sn n b)))) atTop
      (𝓝 (∑ a : Fin q, ∑ b : Fin q,
        vlim a * vlim b *
          (min (s a) (s b) * (1 - max (s a) (s b))))) := by
    refine tendsto_finsetSum Finset.univ ?_
    intro a _
    refine tendsto_finsetSum Finset.univ ?_
    intro b _
    have hmin : Tendsto (fun n => min (sn n a) (sn n b)) atTop (𝓝 (min (s a) (s b))) :=
      (hs a).min (hs b)
    have hmax : Tendsto (fun n => max (sn n a) (sn n b)) atTop (𝓝 (max (s a) (s b))) :=
      (hs a).max (hs b)
    have hmm : Tendsto (fun n => min (sn n a) (sn n b) *
          (1 - max (sn n a) (sn n b))) atTop
        (𝓝 (min (s a) (s b) * (1 - max (s a) (s b)))) :=
      hmin.mul (tendsto_const_nhds.sub hmax)
    exact ((hv a).mul (hv b)).mul hmm
  have hprod : Tendsto (fun n => 2 * ((k n : ℝ) / ((k n : ℝ) + 1)) *
        ∑ a : Fin q, ∑ b : Fin q,
          v n a * v n b *
            (min (sn n a) (sn n b) * (1 - max (sn n a) (sn n b)))) atTop
      (𝓝 (2 * ∑ a : Fin q, ∑ b : Fin q,
        vlim a * vlim b *
          (min (s a) (s b) * (1 - max (s a) (s b))))) := by
    simpa using hprefactor.mul hsum_terms
  have hlim_eq : 2 * ∑ a : Fin q, ∑ b : Fin q,
        vlim a * vlim b *
          (min (s a) (s b) * (1 - max (s a) (s b))) =
      2 * ∑ a : Fin q, ∑ b : Fin q,
        vlim a * vlim b * (min (s a) (s b) - s a * s b) := by
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [show min (s a) (s b) * (1 - max (s a) (s b)) =
        min (s a) (s b) - max (s a) (s b) * min (s a) (s b) by ring,
      max_mul_min]
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [hk.eventually_gt_atTop 0] with n hn
  exact (bridgeComboVar_eq_normalized (k n) (v n) (idx n) hn).symm



private lemma exists_uniform_bridgeCharAvg_sub_exp_le {q : ℕ} (M : ℝ) (_hM : 0 ≤ M)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ K : ℕ, ∀ (k : ℕ), K ≤ k → 0 < k → ∀ (v : Fin q → ℝ), (∀ a, |v a| ≤ M) →
      ∀ idx : Fin q → Fin (k + 1),
        ‖bridgeCharAvg k v idx -
          Complex.exp ((-(bridgeComboVar k v idx / 2 : ℝ) : ℝ) : ℂ)‖ ≤ θ := by
  by_contra h
  push Not at h
  have hseq : ∀ n : ℕ, ∃ (k : ℕ) (v : Fin q → ℝ) (idx : Fin q → Fin (k + 1)),
      n + 1 ≤ k ∧ (∀ a : Fin q, |v a| ≤ M) ∧
        θ < ‖bridgeCharAvg k v idx -
          Complex.exp ((-(bridgeComboVar k v idx / 2 : ℝ) : ℝ) : ℂ)‖ := by
    intro n
    obtain ⟨k, hkge, hkpos, v, hv, idx, herr⟩ := h (n + 1)
    exact ⟨k, v, idx, hkge, hv, herr⟩
  choose k v idx hkge hv herr using hseq
  have hk_tend : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hkge n)) tendsto_id
  have hkpos : ∀ n, 0 < k n := fun n => lt_of_lt_of_le (Nat.succ_pos n) (hkge n)
  let sn : ℕ → Fin q → ℝ := fun n a => ((idx n a : ℕ) : ℝ) / (k n : ℝ)
  let S : Set ((Fin q → ℝ) × (Fin q → ℝ)) :=
    (Set.pi Set.univ (fun _ : Fin q => Set.Icc (-M) M)) ×ˢ
      (Set.pi Set.univ (fun _ : Fin q => Set.Icc (0 : ℝ) 1))
  have hScompact : IsCompact S := by
    refine IsCompact.prod ?_ ?_
    · exact isCompact_univ_pi fun _ => isCompact_Icc
    · exact isCompact_univ_pi fun _ => isCompact_Icc
  let p : ℕ → (Fin q → ℝ) × (Fin q → ℝ) := fun n => (v n, sn n)
  have hpS : ∀ n, p n ∈ S := by
    intro n
    constructor
    · intro a _
      have habs := abs_le.mp (hv n a)
      exact ⟨habs.1, habs.2⟩
    · intro a _
      have hkn : 0 < (k n : ℝ) := by exact_mod_cast hkpos n
      constructor
      · exact div_nonneg (Nat.cast_nonneg _) hkn.le
      · rw [div_le_one hkn]
        exact_mod_cast Nat.le_of_lt_succ (idx n a).isLt
  obtain ⟨p_lim, hp_lim_mem, φ, hφ_mono, hp_tend⟩ := hScompact.tendsto_subseq hpS
  let vlim : Fin q → ℝ := p_lim.1
  let slim : Fin q → ℝ := p_lim.2
  let k' : ℕ → ℕ := fun n => k (φ n)
  let v' : ℕ → Fin q → ℝ := fun n => v (φ n)
  let idx' : (n : ℕ) → Fin q → Fin (k' n + 1) := fun n => idx (φ n)
  have hφ_tend : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have hk'_tend : Tendsto k' atTop atTop := hk_tend.comp hφ_tend
  have hk'_pos : ∀ n, 0 < k' n := fun n => hkpos (φ n)
  have hfst_tend : Tendsto (fun n => (p (φ n)).1) atTop (𝓝 p_lim.1) := by
    have h := (continuous_fst.continuousAt (x := p_lim)).tendsto.comp hp_tend
    simpa [Function.comp_def] using h
  have hsnd_tend : Tendsto (fun n => (p (φ n)).2) atTop (𝓝 p_lim.2) := by
    have h := (continuous_snd.continuousAt (x := p_lim)).tendsto.comp hp_tend
    simpa [Function.comp_def] using h
  have hv'_tend : ∀ a : Fin q, Tendsto (fun n => v' n a) atTop (𝓝 (vlim a)) := by
    intro a
    have h := (tendsto_pi_nhds.mp hfst_tend) a
    simpa [v', vlim, p] using h
  have hs'_tend : ∀ a : Fin q,
      Tendsto (fun n => ((idx' n a : ℕ) : ℝ) / (k' n : ℝ)) atTop (𝓝 (slim a)) := by
    intro a
    have h := (tendsto_pi_nhds.mp hsnd_tend) a
    simpa [idx', k', slim, p, sn] using h
  let L : ℂ := Complex.exp ((-∑ a : Fin q, ∑ b : Fin q,
    vlim a * vlim b * (min (slim a) (slim b) - slim a * slim b) : ℝ) : ℂ)
  have hchar_lim : Tendsto (fun n => bridgeCharAvg (k' n) vlim (idx' n)) atTop (𝓝 L) := by
    have h := tendsto_charFun_labelBridge (J := Fin q) (k := k') hk'_tend
      (i := idx') (s := slim) hs'_tend vlim
    simpa [bridgeCharAvg, L] using h
  have hdiff_v : Tendsto (fun n =>
      bridgeCharAvg (k' n) (v' n) (idx' n) -
        bridgeCharAvg (k' n) vlim (idx' n)) atTop (𝓝 0) := by
    have habs_each : ∀ a : Fin q,
        Tendsto (fun n => |v' n a - vlim a|) atTop (𝓝 0) := by
      intro a
      have hsub : Tendsto (fun n => v' n a - vlim a) atTop (𝓝 (vlim a - vlim a)) :=
        (hv'_tend a).sub tendsto_const_nhds
      have hzero : Tendsto (fun n => v' n a - vlim a) atTop (𝓝 0) := by
        simpa using hsub
      simpa using hzero.abs
    have hsum_abs : Tendsto (fun n => ∑ a : Fin q, |v' n a - vlim a|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun a _ => habs_each a)
    have hbound_tend : Tendsto (fun n =>
        Real.sqrt 2 * ∑ a : Fin q, |v' n a - vlim a|) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hsum_abs
    have hnorm_tend : Tendsto (fun n =>
        ‖bridgeCharAvg (k' n) (v' n) (idx' n) -
          bridgeCharAvg (k' n) vlim (idx' n)‖) atTop (𝓝 0) := by
      exact squeeze_zero (fun n => norm_nonneg _)
        (fun n => norm_bridgeCharAvg_sub_le (hk'_pos n) (v' n) vlim (idx' n)) hbound_tend
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
  have hchar_v'_lim : Tendsto (fun n => bridgeCharAvg (k' n) (v' n) (idx' n)) atTop (𝓝 L) := by
    have h := hdiff_v.add hchar_lim
    simpa using h
  let Ssum : ℝ := ∑ a : Fin q, ∑ b : Fin q,
    vlim a * vlim b * (min (slim a) (slim b) - slim a * slim b)
  have hvar_tend : Tendsto (fun n => bridgeComboVar (k' n) (v' n) (idx' n)) atTop
      (𝓝 (2 * Ssum)) := by
    simpa [Ssum] using tendsto_bridgeComboVar hk'_tend hv'_tend hs'_tend
  have hexp_var_tend : Tendsto (fun n =>
      Complex.exp ((-(bridgeComboVar (k' n) (v' n) (idx' n) / 2 : ℝ) : ℝ) : ℂ)) atTop
      (𝓝 (Complex.exp ((-Ssum : ℝ) : ℂ))) := by
    have hcont : Continuous fun x : ℝ => Complex.exp ((-(x / 2 : ℝ) : ℝ) : ℂ) := by fun_prop
    have h := (hcont.continuousAt.tendsto).comp hvar_tend
    have harg : -((2 * Ssum) / 2) = -Ssum := by ring
    simpa [Function.comp_def, harg] using h
  have herr_tend : Tendsto (fun n =>
      bridgeCharAvg (k' n) (v' n) (idx' n) -
        Complex.exp ((-(bridgeComboVar (k' n) (v' n) (idx' n) / 2 : ℝ) : ℝ) : ℂ))
      atTop (𝓝 (L - Complex.exp ((-Ssum : ℝ) : ℂ))) := hchar_v'_lim.sub hexp_var_tend
  have hlim_eq : L - Complex.exp ((-Ssum : ℝ) : ℂ) = 0 := by
    simp [L, Ssum]
  have herr_zero : Tendsto (fun n =>
      ‖bridgeCharAvg (k' n) (v' n) (idx' n) -
        Complex.exp ((-(bridgeComboVar (k' n) (v' n) (idx' n) / 2 : ℝ) : ℝ) : ℂ)‖)
      atTop (𝓝 0) := by
    rw [hlim_eq] at herr_tend
    have h := herr_tend.norm
    simpa using h
  have hevent : ∀ᶠ n in atTop,
      ‖bridgeCharAvg (k' n) (v' n) (idx' n) -
        Complex.exp ((-(bridgeComboVar (k' n) (v' n) (idx' n) / 2 : ℝ) : ℝ) : ℂ)‖ < θ :=
    herr_zero.eventually (Iio_mem_nhds hθ)
  obtain ⟨n, hn⟩ := hevent.exists
  have hgt := herr (φ n)
  exact (not_lt_of_gt hgt) hn



private lemma norm_wordLetterCharAvg_le_one {q : ℕ} (u : Fin q → ℝ) (r : ℝ)
    (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) :
    ‖wordLetterCharAvg u r k t i‖ ≤ 1 := by
  let C : ℝ := (Fintype.card (LabelBridge (k i)) : ℝ)
  have hCpos : 0 < C := card_labelBridge_pos (k i)
  unfold wordLetterCharAvg
  rw [norm_div]
  have hnorm_card : ‖(Fintype.card (LabelBridge (k i)) : ℂ)‖ =
      (Fintype.card (LabelBridge (k i)) : ℝ) := by simp
  rw [hnorm_card]
  have hsum_norm : ‖∑ b : LabelBridge (k i),
        Complex.exp (((wordLetterArg u r k t i b : ℝ) : ℂ) * Complex.I)‖ ≤
      (Fintype.card (LabelBridge (k i)) : ℝ) := by
    calc
      ‖∑ b : LabelBridge (k i),
          Complex.exp (((wordLetterArg u r k t i b : ℝ) : ℂ) * Complex.I)‖
          ≤ ∑ b : LabelBridge (k i),
              ‖Complex.exp (((wordLetterArg u r k t i b : ℝ) : ℂ) * Complex.I)‖ :=
            norm_sum_le _ _
      _ = ∑ _b : LabelBridge (k i), (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro b _
            simp
      _ = (Fintype.card (LabelBridge (k i)) : ℝ) := by simp
  exact (div_le_one hCpos).mpr hsum_norm

private lemma norm_wordLetterExp_neg_var_le_one {q : ℕ} (u : Fin q → ℝ) {r : ℝ}
    (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) :
    ‖Complex.exp ((-(wordLetterVar u r k t i / 2 : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  simp only [Complex.ofReal_re]
  rw [Real.exp_le_one_iff]
  have hvar := wordLetterVar_nonneg (u := u) (r := r) (k := k) (t := t) (i := i)
  linarith

private lemma wordLetter_rescale_coeff {q : ℕ} (u : Fin q → ℝ) {r : ℝ} (hr : 0 < r)
    {k : ℕ → ℕ} (_t : Fin q → ℕ) (i : ℕ) (hki : 0 < k i) (a : Fin q) :
    (u a * √((k i : ℝ) / (2 * r))) / √(k i : ℝ) = u a / √(2 * r) := by
  have hkR : (0 : ℝ) < (k i : ℝ) := by exact_mod_cast hki
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  have hkS : √(k i : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkR).ne'
  have h2rS : √(2 * r) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hkS, h2rS]

private lemma wordLetterCharAvg_eq_bridgeCharAvg {q : ℕ} (u : Fin q → ℝ) {r : ℝ}
    (hr : 0 < r) (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) (hki : 0 < k i) :
    wordLetterCharAvg u r k t i =
      bridgeCharAvg (k i) (fun a => u a * √((k i : ℝ) / (2 * r)))
        (fun a => wordLetterIndex k t i a) := by
  let v : Fin q → ℝ := fun a => u a * √((k i : ℝ) / (2 * r))
  have hinner : ∀ b : LabelBridge (k i),
      wordLetterArg u r k t i b =
        ∑ a : Fin q, v a * (b.value (wordLetterIndex k t i a) : ℝ) / √(k i : ℝ) := by
    intro b
    unfold wordLetterArg
    apply Finset.sum_congr rfl
    intro a _
    have hratio := wordLetter_rescale_coeff u hr t i hki a
    dsimp [v]
    calc
      u a * (b.value (wordLetterIndex k t i a) : ℝ) / √(2 * r)
          = (u a / √(2 * r)) * (b.value (wordLetterIndex k t i a) : ℝ) := by ring
      _ = ((u a * √((k i : ℝ) / (2 * r))) / √(k i : ℝ)) *
            (b.value (wordLetterIndex k t i a) : ℝ) := by rw [hratio]
      _ = (u a * √((k i : ℝ) / (2 * r))) *
            (b.value (wordLetterIndex k t i a) : ℝ) / √(k i : ℝ) := by ring
  unfold wordLetterCharAvg bridgeCharAvg
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [hinner b]

private lemma wordLetterVar_eq_bridgeComboVar {q : ℕ} (u : Fin q → ℝ) {r : ℝ}
    (hr : 0 < r) (k : ℕ → ℕ) (t : Fin q → ℕ) (i : ℕ) (hki : 0 < k i) :
    wordLetterVar u r k t i =
      bridgeComboVar (k i) (fun a => u a * √((k i : ℝ) / (2 * r)))
        (fun a => wordLetterIndex k t i a) := by
  let v : Fin q → ℝ := fun a => u a * √((k i : ℝ) / (2 * r))
  have hinner : ∀ b : LabelBridge (k i),
      wordLetterArg u r k t i b =
        ∑ a : Fin q, v a * (b.value (wordLetterIndex k t i a) : ℝ) / √(k i : ℝ) := by
    intro b
    unfold wordLetterArg
    apply Finset.sum_congr rfl
    intro a _
    have hratio := wordLetter_rescale_coeff u hr t i hki a
    dsimp [v]
    calc
      u a * (b.value (wordLetterIndex k t i a) : ℝ) / √(2 * r)
          = (u a / √(2 * r)) * (b.value (wordLetterIndex k t i a) : ℝ) := by ring
      _ = ((u a * √((k i : ℝ) / (2 * r))) / √(k i : ℝ)) *
            (b.value (wordLetterIndex k t i a) : ℝ) := by rw [hratio]
      _ = (u a * √((k i : ℝ) / (2 * r))) *
            (b.value (wordLetterIndex k t i a) : ℝ) / √(k i : ℝ) := by ring
  unfold wordLetterVar bridgeComboVar
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [hinner b]

private lemma sum_wordLetterDist_le {q : ℕ} (hq : 0 < q) (k : ℕ → ℕ) (t : Fin q → ℕ)
    {A0 r : ℝ} (_hr : 0 < r) (ht : ∀ a : Fin q, wordLoopDist k 0 (t a) ≤ A0 * r) :
    ∑ i ∈ Finset.range (Finset.univ.sup t), (wordLetterDist k t i : ℝ) ≤
      (q : ℝ) * (A0 * r) := by
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  let T : ℕ := Finset.univ.sup t
  let f : ℕ → Fin q → ℕ := fun i a =>
    min (wordResidual k i (t a)) (k i - wordResidual k i (t a))
  have hd_le_sum : ∀ i, (wordLetterDist k t i : ℝ) ≤ ∑ a : Fin q, (f i a : ℝ) := by
    intro i
    obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin q))
      hne (f i)
    have hd_eq : (wordLetterDist k t i : ℝ) = (f i a : ℝ) := by
      unfold wordLetterDist
      exact_mod_cast hmax
    rw [hd_eq]
    exact Finset.single_le_sum (fun b _ => Nat.cast_nonneg (f i b)) ha
  have hstep1 : ∑ i ∈ Finset.range T, (wordLetterDist k t i : ℝ) ≤
      ∑ i ∈ Finset.range T, ∑ a : Fin q, (f i a : ℝ) :=
    Finset.sum_le_sum fun i _ => hd_le_sum i
  have hstep2 : ∑ i ∈ Finset.range T, ∑ a : Fin q, (f i a : ℝ) =
      ∑ a : Fin q, ∑ i ∈ Finset.range T, (f i a : ℝ) := Finset.sum_comm
  have hstep3 : ∀ a : Fin q, wordLoopDist k 0 (t a) =
      ∑ i ∈ Finset.range T, (f i a : ℝ) := by
    intro a
    have htaT : t a ≤ T := Finset.le_sup (f := t) (Finset.mem_univ a)
    have hterm_loop : ∀ i,
        min (residualGap k 0 (t a) i) ((k i : ℝ) - residualGap k 0 (t a) i) =
          (f i a : ℝ) := by
      intro i
      rw [residualGap_zero_left]
      dsimp [f]
      rw [Nat.cast_min, Nat.cast_sub (le_trans (wordResidual_le k i (t a)) (Nat.sub_le _ _))]
    calc
      wordLoopDist k 0 (t a)
          = ∑ i ∈ Finset.range (t a),
              min (residualGap k 0 (t a) i) ((k i : ℝ) - residualGap k 0 (t a) i) := rfl
      _ = ∑ i ∈ Finset.range (t a), (f i a : ℝ) :=
            Finset.sum_congr rfl fun i _ => hterm_loop i
      _ = ∑ i ∈ Finset.range T, (f i a : ℝ) := by
            refine Finset.sum_subset ?_ ?_
            · intro x hx
              exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) htaT)
            · intro x _ hxt
              have hge : t a ≤ x := Nat.le_of_not_gt (by simpa [Finset.mem_range] using hxt)
              have hres : wordResidual k x (t a) = 0 := wordResidual_zero_of_le hge
              simp [f, hres]
  have hstep4 : ∑ a : Fin q, wordLoopDist k 0 (t a) ≤ ∑ _a : Fin q, (A0 * r) :=
    Finset.sum_le_sum fun a _ => ht a
  have hsum_const : ∑ _a : Fin q, (A0 * r) = (q : ℝ) * (A0 * r) := by simp
  calc
    ∑ i ∈ Finset.range T, (wordLetterDist k t i : ℝ)
        ≤ ∑ i ∈ Finset.range T, ∑ a : Fin q, (f i a : ℝ) := hstep1
    _ = ∑ a : Fin q, ∑ i ∈ Finset.range T, (f i a : ℝ) := hstep2
    _ = ∑ a : Fin q, wordLoopDist k 0 (t a) := Finset.sum_congr rfl fun a _ => (hstep3 a).symm
    _ ≤ ∑ _a : Fin q, (A0 * r) := hstep4
    _ = (q : ℝ) * (A0 * r) := hsum_const


/-- For words whose degrees and whose distances from the root to the positions `t a` are at most `A r`, the
labels at these positions divided by `√(2 r)` have a characteristic function close to that of the centred
Gaussian vector with the same covariances, uniformly as `r → ∞`. -/
theorem exists_forall_charFun_labelLaw_sub_le {q : ℕ} (u : Fin q → ℝ) (A : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r → ∀ k : ℕ → ℕ, (∀ i, (k i : ℝ) ≤ A * r) → ∀ t : Fin q → ℕ,
      (∀ a, wordLoopDist k 0 (t a) ≤ A * r) →
        ‖∫ z, Complex.exp (((∑ a, u a * z (t a) / √(2 * r) : ℝ) : ℂ) * Complex.I) ∂labelLaw k -
          Complex.exp ((-(∑ a, ∑ b, u a * u b * (wordLabelCov k (t a) (t b) / r)) / 2 : ℝ) : ℂ)‖ ≤ η := by
  by_cases hq : q = 0
  · subst q
    refine ⟨1, by norm_num, ?_⟩
    intro r hr k hk t ht
    simp
    exact hη.le
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hqRpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
    let A0 : ℝ := max A 1
    have hA0pos : 0 < A0 := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
    have hAleA0 : A ≤ A0 := le_max_left A 1
    obtain ⟨Csmall, hCsmallpos, hCsmall⟩ := wordLetterCharAvg_sub_exp_le (q := q) u
    let Uabs : ℝ := ∑ a : Fin q, |u a|
    have hUabs0 : 0 ≤ Uabs := Finset.sum_nonneg fun a _ => abs_nonneg _
    let ε : ℝ := min 1 ((η / (4 * Csmall * (q : ℝ) * A0)) ^ 2)
    have hdenε : 0 < 4 * Csmall * (q : ℝ) * A0 := by positivity
    have hεpos : 0 < ε := lt_min zero_lt_one (by positivity)
    have hεle1 : ε ≤ 1 := min_le_left _ _
    have hsqrtε_le : Real.sqrt ε ≤ η / (4 * Csmall * (q : ℝ) * A0) := by
      have hεle : ε ≤ (η / (4 * Csmall * (q : ℝ) * A0)) ^ 2 := by
        dsimp [ε]
        exact min_le_right (1 : ℝ) ((η / (4 * Csmall * (q : ℝ) * A0)) ^ 2)
      calc
        Real.sqrt ε ≤ Real.sqrt ((η / (4 * Csmall * (q : ℝ) * A0)) ^ 2) :=
          Real.sqrt_le_sqrt hεle
        _ = η / (4 * Csmall * (q : ℝ) * A0) :=
          Real.sqrt_sq (by positivity)
    let θ : ℝ := η * ε / (4 * (q : ℝ) * A0)
    have hθpos : 0 < θ := by dsimp [θ]; positivity
    let M : ℝ := (Uabs + 1) * Real.sqrt (A0 / 2)
    have hM0 : 0 ≤ M := by dsimp [M]; positivity
    obtain ⟨K, hK⟩ := exists_uniform_bridgeCharAvg_sub_exp_le (q := q) M hM0 hθpos
    let R : ℝ := max 1 ((K : ℝ) / ε)
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨R, hRpos, ?_⟩
    intro r hr k hk t ht
    have hrpos : 0 < r := lt_of_lt_of_le hRpos hr
    have hKr : (K : ℝ) / ε ≤ r := (le_max_right _ _).trans hr
    have hεr_ge_K : (K : ℝ) ≤ ε * r := by
      have hKle : (K : ℝ) ≤ r * ε := (div_le_iff₀ hεpos).mp hKr
      rwa [mul_comm] at hKle
    have hkA0 : ∀ i, (k i : ℝ) ≤ A0 * r := fun i =>
      (hk i).trans (mul_le_mul_of_nonneg_right hAleA0 hrpos.le)
    have htA0 : ∀ a, wordLoopDist k 0 (t a) ≤ A0 * r := fun a =>
      (ht a).trans (mul_le_mul_of_nonneg_right hAleA0 hrpos.le)
    let T : ℕ := Finset.univ.sup t
    let s : Finset ℕ := Finset.range T
    let φ : ℕ → ℂ := fun i => wordLetterCharAvg u r k t i
    let g : ℕ → ℂ := fun i =>
      Complex.exp ((-(wordLetterVar u r k t i / 2 : ℝ) : ℝ) : ℂ)
    let err : ℕ → ℝ := fun i => ‖φ i - g i‖
    let small : Finset ℕ := s.filter (fun i => (wordLetterDist k t i : ℝ) ≤ ε * r)
    let large : Finset ℕ := s.filter (fun i => ¬ ((wordLetterDist k t i : ℝ) ≤ ε * r))
    have hInt : ∫ z : ℕ → ℤ,
        Complex.exp (((∑ a, u a * z (t a) / √(2 * r) : ℝ) : ℂ) * Complex.I) ∂labelLaw k =
        ∏ i ∈ s, φ i := by
      simpa [s, T, φ] using integral_labelLaw_eq_prod (q := q) u hrpos k t
    have hGauss : Complex.exp ((-(∑ a, ∑ b, u a * u b *
          (wordLabelCov k (t a) (t b) / r)) / 2 : ℝ) : ℂ) = ∏ i ∈ s, g i := by
      simpa [s, T, g] using (prod_wordLetter_exp_eq (q := q) u hrpos k t).symm
    have htel : ‖(∏ i ∈ s, φ i) - (∏ i ∈ s, g i)‖ ≤ ∑ i ∈ s, err i := by
      exact norm_prod_sub_prod_le s φ g
        (fun i _ => norm_wordLetterCharAvg_le_one u r k t i)
        (fun i _ => norm_wordLetterExp_neg_var_le_one (q := q) (u := u) (r := r)
          (k := k) (t := t) (i := i))
    have hd_sum_le := sum_wordLetterDist_le (q := q) hqpos k t (A0 := A0) hrpos htA0
    have hx_sum_le : ∑ i ∈ s, (wordLetterDist k t i : ℝ) / r ≤ (q : ℝ) * A0 := by
      have hdiv := div_le_div_of_nonneg_right hd_sum_le hrpos.le
      have hsum_div : ∑ i ∈ s, (wordLetterDist k t i : ℝ) / r =
          (∑ i ∈ s, (wordLetterDist k t i : ℝ)) / r := by rw [Finset.sum_div]
      rw [hsum_div]
      calc
        (∑ i ∈ s, (wordLetterDist k t i : ℝ)) / r
            ≤ ((q : ℝ) * (A0 * r)) / r := hdiv
        _ = (q : ℝ) * A0 := by field_simp [hrpos.ne']
    have hsmall : ∑ i ∈ small, err i ≤ η / 2 := by
      have hpoint : ∀ i ∈ small, err i ≤
          Csmall * (((wordLetterDist k t i : ℝ) / r) *
            Real.sqrt ((wordLetterDist k t i : ℝ) / r) +
            ((wordLetterDist k t i : ℝ) / r) ^ 2) := by
        intro i _
        exact hCsmall hrpos k t i
      have hterm_bound : ∀ i ∈ small,
          ((wordLetterDist k t i : ℝ) / r) *
            Real.sqrt ((wordLetterDist k t i : ℝ) / r) +
            ((wordLetterDist k t i : ℝ) / r) ^ 2 ≤
          2 * Real.sqrt ε * ((wordLetterDist k t i : ℝ) / r) := by
        intro i hi
        let x : ℝ := (wordLetterDist k t i : ℝ) / r
        have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hrpos.le
        have hxleε : x ≤ ε := by
          have hd : (wordLetterDist k t i : ℝ) ≤ ε * r := (Finset.mem_filter.mp hi).2
          dsimp [x]
          exact (div_le_iff₀ hrpos).mpr hd
        have hεle_sqrt : ε ≤ Real.sqrt ε := by
          apply Real.le_sqrt_of_sq_le
          nlinarith [hεpos, hεle1]
        have hxle_sqrt : x ≤ Real.sqrt ε := hxleε.trans hεle_sqrt
        have h1 : x * Real.sqrt x ≤ Real.sqrt ε * x := by
          have hsqrtx := Real.sqrt_le_sqrt hxleε
          calc
            x * Real.sqrt x ≤ x * Real.sqrt ε :=
              mul_le_mul_of_nonneg_left hsqrtx hx0
            _ = Real.sqrt ε * x := by ring
        have h2 : x ^ 2 ≤ Real.sqrt ε * x := by
          calc
            x ^ 2 = x * x := by ring
            _ ≤ Real.sqrt ε * x := mul_le_mul_of_nonneg_right hxle_sqrt hx0
        dsimp [x] at h1 h2 ⊢
        nlinarith
      have hsum_bound : ∑ i ∈ small,
            (((wordLetterDist k t i : ℝ) / r) *
              Real.sqrt ((wordLetterDist k t i : ℝ) / r) +
              ((wordLetterDist k t i : ℝ) / r) ^ 2) ≤
          2 * Real.sqrt ε * ∑ i ∈ small, (wordLetterDist k t i : ℝ) / r := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm_bound
      have hsum_small_le : ∑ i ∈ small, (wordLetterDist k t i : ℝ) / r ≤
          ∑ i ∈ s, (wordLetterDist k t i : ℝ) / r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i _ _
        exact div_nonneg (Nat.cast_nonneg _) hrpos.le
      have hchoose : 2 * Csmall * Real.sqrt ε * ((q : ℝ) * A0) ≤ η / 2 := by
        calc
          2 * Csmall * Real.sqrt ε * ((q : ℝ) * A0)
              ≤ 2 * Csmall * (η / (4 * Csmall * (q : ℝ) * A0)) * ((q : ℝ) * A0) := by
                gcongr
          _ = η / 2 := by
                field_simp [hCsmallpos.ne', hqRpos.ne', hA0pos.ne']
                ring
      calc
        ∑ i ∈ small, err i
            ≤ Csmall * ∑ i ∈ small,
                (((wordLetterDist k t i : ℝ) / r) *
                  Real.sqrt ((wordLetterDist k t i : ℝ) / r) +
                  ((wordLetterDist k t i : ℝ) / r) ^ 2) := by
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum hpoint
        _ ≤ Csmall * (2 * Real.sqrt ε *
              ∑ i ∈ small, (wordLetterDist k t i : ℝ) / r) :=
              mul_le_mul_of_nonneg_left hsum_bound hCsmallpos.le
        _ ≤ Csmall * (2 * Real.sqrt ε * ((q : ℝ) * A0)) := by
              have hxsmall : ∑ i ∈ small, (wordLetterDist k t i : ℝ) / r ≤ (q : ℝ) * A0 :=
                hsum_small_le.trans hx_sum_le
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hxsmall (by positivity)) hCsmallpos.le
        _ = 2 * Csmall * Real.sqrt ε * ((q : ℝ) * A0) := by ring
        _ ≤ η / 2 := hchoose
    have hlarge_count : (large.card : ℝ) ≤ ((q : ℝ) * A0) / ε := by
      have hsum_large : (large.card : ℝ) * (ε * r) ≤
          ∑ i ∈ large, (wordLetterDist k t i : ℝ) := by
        have hterm : ∀ i ∈ large, ε * r ≤ (wordLetterDist k t i : ℝ) := by
          intro i hi
          have hnot : ¬ ((wordLetterDist k t i : ℝ) ≤ ε * r) :=
            (Finset.mem_filter.mp hi).2
          exact le_of_lt (lt_of_not_ge hnot)
        calc
          (large.card : ℝ) * (ε * r) = ∑ _i ∈ large, (ε * r) := by simp
          _ ≤ ∑ i ∈ large, (wordLetterDist k t i : ℝ) := Finset.sum_le_sum hterm
      have hsum_subset : ∑ i ∈ large, (wordLetterDist k t i : ℝ) ≤
          ∑ i ∈ s, (wordLetterDist k t i : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i _ _
        exact Nat.cast_nonneg _
      have h1 : (large.card : ℝ) * (ε * r) ≤ (q : ℝ) * (A0 * r) :=
        hsum_large.trans (hsum_subset.trans hd_sum_le)
      have h1' : (large.card : ℝ) * ε ≤ (q : ℝ) * A0 := by
        have hleft : ((large.card : ℝ) * ε) * r ≤ ((q : ℝ) * A0) * r := by
          calc
            ((large.card : ℝ) * ε) * r = (large.card : ℝ) * (ε * r) := by ring
            _ ≤ (q : ℝ) * (A0 * r) := h1
            _ = ((q : ℝ) * A0) * r := by ring
        exact (mul_le_mul_iff_left₀ hrpos).mp hleft
      rw [le_div_iff₀ hεpos]
      exact h1'
    have hlarge : ∑ i ∈ large, err i ≤ η / 4 := by
      have hpoint : ∀ i ∈ large, err i ≤ θ := by
        intro i hi
        have hd_gt : ε * r < (wordLetterDist k t i : ℝ) := by
          have hnot : ¬ ((wordLetterDist k t i : ℝ) ≤ ε * r) :=
            (Finset.mem_filter.mp hi).2
          exact lt_of_not_ge hnot
        have hk_ge_d : (wordLetterDist k t i : ℝ) ≤ (k i : ℝ) := by
          exact_mod_cast wordLetterDist_le_k k t i
        have hki_pos : 0 < k i := by
          have hkiR : 0 < (k i : ℝ) :=
            lt_of_lt_of_le (mul_pos hεpos hrpos) (le_of_lt (hd_gt.trans_le hk_ge_d))
          exact_mod_cast hkiR
        have hKle : K ≤ k i := by
          have hKR : (K : ℝ) ≤ (k i : ℝ) :=
            hεr_ge_K.trans (le_of_lt (hd_gt.trans_le hk_ge_d))
          exact_mod_cast hKR
        let v : Fin q → ℝ := fun a => u a * Real.sqrt ((k i : ℝ) / (2 * r))
        let idx : Fin q → Fin (k i + 1) := fun a => wordLetterIndex k t i a
        have hv_bound : ∀ a, |v a| ≤ M := by
          intro a
          have hua : |u a| ≤ Uabs :=
            Finset.single_le_sum (fun b _ => abs_nonneg (u b)) (Finset.mem_univ a)
          have hsqrt_nonneg : 0 ≤ Real.sqrt ((k i : ℝ) / (2 * r)) := Real.sqrt_nonneg _
          have hratio_le : (k i : ℝ) / (2 * r) ≤ A0 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [hkA0 i, hrpos]
          have hsqrt_le : Real.sqrt ((k i : ℝ) / (2 * r)) ≤ Real.sqrt (A0 / 2) :=
            Real.sqrt_le_sqrt hratio_le
          have hv_eq : |v a| = |u a| * Real.sqrt ((k i : ℝ) / (2 * r)) := by
            dsimp [v]
            rw [abs_mul, abs_of_nonneg hsqrt_nonneg]
          rw [hv_eq]
          have h1 : |u a| * Real.sqrt ((k i : ℝ) / (2 * r)) ≤
              Uabs * Real.sqrt (A0 / 2) :=
            mul_le_mul hua hsqrt_le hsqrt_nonneg hUabs0
          have h2 : Uabs * Real.sqrt (A0 / 2) ≤ (Uabs + 1) * Real.sqrt (A0 / 2) := by
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
          exact h1.trans h2
        have hbridge := hK (k i) hKle hki_pos v hv_bound idx
        have heq : φ i - g i = bridgeCharAvg (k i) v idx -
            Complex.exp ((-(bridgeComboVar (k i) v idx / 2 : ℝ) : ℝ) : ℂ) := by
          dsimp [φ, g, v, idx]
          rw [wordLetterCharAvg_eq_bridgeCharAvg (q := q) u hrpos k t i hki_pos,
            wordLetterVar_eq_bridgeComboVar (q := q) u hrpos k t i hki_pos]
        dsimp [err]
        rw [heq]
        exact hbridge
      calc
        ∑ i ∈ large, err i ≤ ∑ _i ∈ large, θ := Finset.sum_le_sum hpoint
        _ = (large.card : ℝ) * θ := by simp
        _ ≤ (((q : ℝ) * A0) / ε) * θ :=
            mul_le_mul_of_nonneg_right hlarge_count hθpos.le
        _ = η / 4 := by
            dsimp [θ]
            field_simp [hεpos.ne', hqRpos.ne', hA0pos.ne']
    have hsplit_sum : ∑ i ∈ s, err i =
        ∑ i ∈ small, err i + ∑ i ∈ large, err i := by
      dsimp [small, large]
      rw [← Finset.sum_filter_add_sum_filter_not s
        (fun i => (wordLetterDist k t i : ℝ) ≤ ε * r) err]
    have hsum_err_le : ∑ i ∈ s, err i ≤ η := by
      rw [hsplit_sum]
      linarith
    rw [hInt, hGauss]
    calc
      ‖(∏ i ∈ s, φ i) - (∏ i ∈ s, g i)‖ ≤ ∑ i ∈ s, err i := htel
      _ ≤ η := hsum_err_le

end LevyMaps
