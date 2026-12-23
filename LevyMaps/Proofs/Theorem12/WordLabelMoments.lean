module

public import LevyMaps.Proofs.Theorem12.LabelledWord
public import LevyMaps.Proofs.Labels.DiscreteBridge
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Moments of the labels of a word
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory

private noncomputable instance wordLabelMomentsFintypeLabelBridge (k : ℕ) :
    Fintype (BGW.RandomMaps.LabelBridge k) :=
  BGW.RandomMaps.LabelBridge.instFintype k


private theorem abs_labelBridge_value_le {k : ℕ} (b : BGW.RandomMaps.LabelBridge k)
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

private lemma integral_uniformOn_univ_eq_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∫ x, f x ∂ProbabilityTheory.uniformOn Set.univ = (∑ x, f x) / (Fintype.card α : ℝ) := by
  have hmeas : ProbabilityTheory.uniformOn (Set.univ : Set α) =
      (((Fintype.card α : ℕ) : ENNReal)⁻¹) • MeasureTheory.Measure.count := by
    ext s hs
    simp [ProbabilityTheory.uniformOn_univ, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [hmeas, MeasureTheory.integral_smul_measure, MeasureTheory.integral_count]
  simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [div_eq_mul_inv, mul_comm]

private noncomputable def bridgeStep (k : ℕ → ℕ) (s t i : ℕ)
    (b : BGW.RandomMaps.LabelBridge (k i)) : ℝ :=
  (b.value ⟨k i - wordResidual k i t, by
    have h := wordResidual_le k i t
    omega⟩ : ℝ) -
  (b.value ⟨k i - wordResidual k i s, by
    have h := wordResidual_le k i s
    omega⟩ : ℝ)

private lemma wordLabel_sub_eq_sum_bridgeStep (k : ℕ → ℕ)
    (β : ∀ i, BGW.RandomMaps.LabelBridge (k i)) {s t : ℕ} (hst : s ≤ t) :
    ((wordLabel k β t : ℝ) - (wordLabel k β s : ℝ)) =
      ∑ i ∈ Finset.range t, bridgeStep k s t i (β i) := by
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
  have hterm : ∀ i ∈ Finset.range t, fT i - fS i = bridgeStep k s t i (β i) := by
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
    _ = ∑ i ∈ Finset.range t, bridgeStep k s t i (β i) := by
          exact Finset.sum_congr rfl hterm

private lemma integral_bridge_diff_sq {k : ℕ} (a c : Fin (k + 1)) :
    ∫ b : BGW.RandomMaps.LabelBridge k,
        ((b.value a : ℝ) - (b.value c : ℝ)) ^ 2
      ∂ProbabilityTheory.uniformOn Set.univ =
      2 * |(a : ℝ) - (c : ℝ)| * ((k : ℝ) - |(a : ℝ) - (c : ℝ)|) / ((k : ℝ) + 1) := by
  rw [integral_uniformOn_univ_eq_sum]
  have hcard : (Fintype.card (BGW.RandomMaps.LabelBridge k) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rcases le_total a c with hac | hca
  · have h := sum_labelBridge_increment_sq (k := k) (i := a) (j := c) hac
    have hsum : (∑ b : BGW.RandomMaps.LabelBridge k,
          ((b.value a : ℝ) - (b.value c : ℝ)) ^ 2) =
        Fintype.card (BGW.RandomMaps.LabelBridge k) *
          (2 * ((c : ℝ) - (a : ℝ)) * ((k : ℝ) - ((c : ℝ) - (a : ℝ))) / ((k : ℝ) + 1)) := by
      convert h using 2 with b
      ring
    have habs : |(a : ℝ) - (c : ℝ)| = (c : ℝ) - (a : ℝ) := by
      rw [abs_of_nonpos]
      · ring
      · have hle : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast hac
        linarith
    rw [hsum, habs]
    field_simp [hcard, hk1]
  · have h := sum_labelBridge_increment_sq (k := k) (i := c) (j := a) hca
    have hsum : (∑ b : BGW.RandomMaps.LabelBridge k,
          ((b.value a : ℝ) - (b.value c : ℝ)) ^ 2) =
        Fintype.card (BGW.RandomMaps.LabelBridge k) *
          (2 * ((a : ℝ) - (c : ℝ)) * ((k : ℝ) - ((a : ℝ) - (c : ℝ))) / ((k : ℝ) + 1)) := h
    have habs : |(a : ℝ) - (c : ℝ)| = (a : ℝ) - (c : ℝ) := by
      rw [abs_of_nonneg]
      · have hle : (c : ℝ) ≤ (a : ℝ) := by exact_mod_cast hca
        linarith
    rw [hsum, habs]
    field_simp [hcard, hk1]

private lemma residualGap_le_nat (k : ℕ → ℕ) (s t i : ℕ) :
    residualGap k s t i ≤ (k i : ℝ) := by
  unfold residualGap
  have hs : (wordResidual k i s : ℝ) ≤ (k i : ℝ) := by
    exact_mod_cast (le_trans (wordResidual_le k i s) (Nat.sub_le (k i) 1))
  have ht : (wordResidual k i t : ℝ) ≤ (k i : ℝ) := by
    exact_mod_cast (le_trans (wordResidual_le k i t) (Nat.sub_le (k i) 1))
  have hsn : (0 : ℝ) ≤ (wordResidual k i s : ℝ) := Nat.cast_nonneg _
  have htn : (0 : ℝ) ≤ (wordResidual k i t : ℝ) := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

private lemma integral_bridgeStep_eq_zero (k : ℕ → ℕ) (s t i : ℕ) :
    ∫ b : BGW.RandomMaps.LabelBridge (k i), bridgeStep k s t i b
      ∂ProbabilityTheory.uniformOn Set.univ = 0 := by
  rw [integral_uniformOn_univ_eq_sum]
  have hsum := sum_labelBridge_increment (k := k i)
    (i := ⟨k i - wordResidual k i s, by
      have h := wordResidual_le k i s
      omega⟩)
    (j := ⟨k i - wordResidual k i t, by
      have h := wordResidual_le k i t
      omega⟩)
  have hsum' : (∑ b : BGW.RandomMaps.LabelBridge (k i), bridgeStep k s t i b) = 0 := by
    simpa [bridgeStep] using hsum
  rw [hsum']
  simp

private lemma integral_bridgeStep_sq (k : ℕ → ℕ) (s t i : ℕ) :
    ∫ b : BGW.RandomMaps.LabelBridge (k i), (bridgeStep k s t i b) ^ 2
      ∂ProbabilityTheory.uniformOn Set.univ =
      2 * residualGap k s t i * ((k i : ℝ) - residualGap k s t i) /
        ((k i : ℝ) + 1) := by
  let a : Fin (k i + 1) := ⟨k i - wordResidual k i t, by
    have h := wordResidual_le k i t
    omega⟩
  let c : Fin (k i + 1) := ⟨k i - wordResidual k i s, by
    have h := wordResidual_le k i s
    omega⟩
  have h := integral_bridge_diff_sq (k := k i) a c
  have hdiff : (a : ℝ) - (c : ℝ) =
      (wordResidual k i s : ℝ) - (wordResidual k i t : ℝ) := by
    dsimp [a, c]
    have hle1 : wordResidual k i t ≤ k i := by
      exact le_trans (wordResidual_le k i t) (Nat.sub_le (k i) 1)
    have hle2 : wordResidual k i s ≤ k i := by
      exact le_trans (wordResidual_le k i s) (Nat.sub_le (k i) 1)
    rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
    ring
  have hgap : |(a : ℝ) - (c : ℝ)| = residualGap k s t i := by
    rw [hdiff]
    rfl
  rw [hgap] at h
  have hbridge : (fun b : BGW.RandomMaps.LabelBridge (k i) =>
      ((b.value a : ℝ) - (b.value c : ℝ)) ^ 2) =
      fun b => (bridgeStep k s t i b) ^ 2 := by
    funext b
    rfl
  rw [hbridge] at h
  exact h

private lemma integral_bridge_diff_pow_le {q : ℕ} {Cq : ℝ}
    (hbound : ∀ {k : ℕ} {a b : Fin (k + 1)}, a ≤ b →
      ∑ x : BGW.RandomMaps.LabelBridge k,
          ((x.value b : ℝ) - (x.value a : ℝ)) ^ (2 * q) ≤
        Fintype.card (BGW.RandomMaps.LabelBridge k) *
          (Cq * min ((b : ℝ) - (a : ℝ)) ((k : ℝ) - ((b : ℝ) - (a : ℝ))) ^ q))
    {k : ℕ} (a c : Fin (k + 1)) :
    ∫ x : BGW.RandomMaps.LabelBridge k,
        ((x.value a : ℝ) - (x.value c : ℝ)) ^ (2 * q)
      ∂ProbabilityTheory.uniformOn Set.univ ≤
      Cq * min |(a : ℝ) - (c : ℝ)| ((k : ℝ) - |(a : ℝ) - (c : ℝ)|) ^ q := by
  rw [integral_uniformOn_univ_eq_sum]
  have hcard : (Fintype.card (BGW.RandomMaps.LabelBridge k) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hcard_nonneg : 0 ≤ (Fintype.card (BGW.RandomMaps.LabelBridge k) : ℝ) := by positivity
  have heven : Even (2 * q) := ⟨q, by ring⟩
  rcases le_total a c with hac | hca
  · have h := hbound (k := k) (a := a) (b := c) hac
    have hsum : (∑ x : BGW.RandomMaps.LabelBridge k,
          ((x.value a : ℝ) - (x.value c : ℝ)) ^ (2 * q)) =
        ∑ x : BGW.RandomMaps.LabelBridge k,
          ((x.value c : ℝ) - (x.value a : ℝ)) ^ (2 * q) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [show (x.value a : ℝ) - (x.value c : ℝ) =
          -((x.value c : ℝ) - (x.value a : ℝ)) by ring, heven.neg_pow]
    have hsum_le : (∑ x : BGW.RandomMaps.LabelBridge k,
          ((x.value a : ℝ) - (x.value c : ℝ)) ^ (2 * q)) ≤
        Fintype.card (BGW.RandomMaps.LabelBridge k) *
          (Cq * min |(a : ℝ) - (c : ℝ)| ((k : ℝ) - |(a : ℝ) - (c : ℝ)|) ^ q) := by
      have habs : |(a : ℝ) - (c : ℝ)| = (c : ℝ) - (a : ℝ) := by
        rw [abs_of_nonpos]
        · ring
        · have hle : (a : ℝ) ≤ (c : ℝ) := by exact_mod_cast hac
          linarith
      rw [hsum, habs]
      exact h
    calc
      (∑ x : BGW.RandomMaps.LabelBridge k,
          ((x.value a : ℝ) - (x.value c : ℝ)) ^ (2 * q)) /
            (Fintype.card (BGW.RandomMaps.LabelBridge k) : ℝ)
          ≤ (Fintype.card (BGW.RandomMaps.LabelBridge k) *
              (Cq * min |(a : ℝ) - (c : ℝ)| ((k : ℝ) - |(a : ℝ) - (c : ℝ)|) ^ q)) /
              (Fintype.card (BGW.RandomMaps.LabelBridge k) : ℝ) := by
            exact div_le_div_of_nonneg_right hsum_le (le_of_lt (lt_of_le_of_ne hcard_nonneg (Ne.symm hcard)))
      _ = Cq * min |(a : ℝ) - (c : ℝ)| ((k : ℝ) - |(a : ℝ) - (c : ℝ)|) ^ q := by
            field_simp [hcard]
  · have h := hbound (k := k) (a := c) (b := a) hca
    have hsum_le : (∑ x : BGW.RandomMaps.LabelBridge k,
          ((x.value a : ℝ) - (x.value c : ℝ)) ^ (2 * q)) ≤
        Fintype.card (BGW.RandomMaps.LabelBridge k) *
          (Cq * min |(a : ℝ) - (c : ℝ)| ((k : ℝ) - |(a : ℝ) - (c : ℝ)|) ^ q) := by
      have habs : |(a : ℝ) - (c : ℝ)| = (a : ℝ) - (c : ℝ) := by
        rw [abs_of_nonneg]
        · have hle : (c : ℝ) ≤ (a : ℝ) := by exact_mod_cast hca
          linarith
      rw [habs]
      exact h
    calc
      (∑ x : BGW.RandomMaps.LabelBridge k,
          ((x.value a : ℝ) - (x.value c : ℝ)) ^ (2 * q)) /
            (Fintype.card (BGW.RandomMaps.LabelBridge k) : ℝ)
          ≤ (Fintype.card (BGW.RandomMaps.LabelBridge k) *
              (Cq * min |(a : ℝ) - (c : ℝ)| ((k : ℝ) - |(a : ℝ) - (c : ℝ)|) ^ q)) /
              (Fintype.card (BGW.RandomMaps.LabelBridge k) : ℝ) := by
            exact div_le_div_of_nonneg_right hsum_le (le_of_lt (lt_of_le_of_ne hcard_nonneg (Ne.symm hcard)))
      _ = Cq * min |(a : ℝ) - (c : ℝ)| ((k : ℝ) - |(a : ℝ) - (c : ℝ)|) ^ q := by
            field_simp [hcard]

private lemma integral_bridgeStep_pow_le (k : ℕ → ℕ) (s t i : ℕ)
    {q : ℕ} {Cq : ℝ}
    (hbound : ∀ {k : ℕ} {a b : Fin (k + 1)}, a ≤ b →
      ∑ x : BGW.RandomMaps.LabelBridge k,
          ((x.value b : ℝ) - (x.value a : ℝ)) ^ (2 * q) ≤
        Fintype.card (BGW.RandomMaps.LabelBridge k) *
          (Cq * min ((b : ℝ) - (a : ℝ)) ((k : ℝ) - ((b : ℝ) - (a : ℝ))) ^ q)) :
    ∫ b : BGW.RandomMaps.LabelBridge (k i), (bridgeStep k s t i b) ^ (2 * q)
      ∂ProbabilityTheory.uniformOn Set.univ ≤
      Cq * (min (residualGap k s t i) ((k i : ℝ) - residualGap k s t i)) ^ q := by
  let a : Fin (k i + 1) := ⟨k i - wordResidual k i t, by
    have h := wordResidual_le k i t
    omega⟩
  let c : Fin (k i + 1) := ⟨k i - wordResidual k i s, by
    have h := wordResidual_le k i s
    omega⟩
  have h := integral_bridge_diff_pow_le (q := q) (Cq := Cq) hbound (k := k i) a c
  have hdiff : (a : ℝ) - (c : ℝ) =
      (wordResidual k i s : ℝ) - (wordResidual k i t : ℝ) := by
    dsimp [a, c]
    have hle1 : wordResidual k i t ≤ k i := by
      exact le_trans (wordResidual_le k i t) (Nat.sub_le (k i) 1)
    have hle2 : wordResidual k i s ≤ k i := by
      exact le_trans (wordResidual_le k i s) (Nat.sub_le (k i) 1)
    rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
    ring
  have hgap : |(a : ℝ) - (c : ℝ)| = residualGap k s t i := by
    rw [hdiff]
    rfl
  rw [hgap] at h
  have hfun : (fun b : BGW.RandomMaps.LabelBridge (k i) =>
      ((b.value a : ℝ) - (b.value c : ℝ)) ^ (2 * q)) =
      fun b => (bridgeStep k s t i b) ^ (2 * q) := by
    funext b
    rfl
  rw [hfun] at h
  exact h

private lemma rpow_sub_ge_mul {D d r : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d) (hr : 1 ≤ r) :
    D ^ (r - 1) * d ≤ (D + d) ^ r - D ^ r := by
  by_cases hd0 : d = 0
  · subst d
    simp
  have hdp : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  have hconv := convexOn_rpow hr
  have hx : D ∈ Set.Ici (0 : ℝ) := hD
  have hy : D + d ∈ Set.Ici (0 : ℝ) := show (0 : ℝ) ≤ D + d from by linarith
  have hxy : D < D + d := by linarith
  have hderiv := Real.hasDerivAt_rpow_const (x := D) (p := r) (Or.inr hr)
  have hslope : r * D ^ (r - 1) ≤ slope (fun x : ℝ => x ^ r) D (D + d) :=
    hconv.le_slope_of_hasDerivAt hx hy hxy hderiv
  have hdiff : slope (fun x : ℝ => x ^ r) D (D + d) = ((D + d) ^ r - D ^ r) / d := by
    rw [slope_def_field]
    ring
  rw [hdiff] at hslope
  have hnonneg : 0 ≤ D ^ (r - 1) := Real.rpow_nonneg hD _
  have h1 : D ^ (r - 1) ≤ r * D ^ (r - 1) := by
    have : 0 ≤ (r - 1) * D ^ (r - 1) := mul_nonneg (sub_nonneg.mpr hr) hnonneg
    linarith
  have h2 : D ^ (r - 1) ≤ ((D + d) ^ r - D ^ r) / d := h1.trans hslope
  rw [le_div_iff₀ hdp] at h2
  linarith

private lemma rpow_increment_le {D d : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d)
    {m j : ℕ} (hm : 2 ≤ m) (hj2 : 2 ≤ j) (hjm : j ≤ m) :
    D ^ (((m - j : ℕ) : ℝ) / 2) * d ^ ((j : ℝ) / 2) ≤
      (D + d) ^ ((m : ℝ) / 2) - D ^ ((m : ℝ) / 2) := by
  have hr : (1 : ℝ) ≤ (m : ℝ) / 2 := by
    have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  by_cases hd0 : d = 0
  · subst d
    have hjpos : 0 < (j : ℝ) / 2 := by
      have hj' : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      linarith
    rw [Real.zero_rpow hjpos.ne']
    rw [mul_zero, add_zero, sub_self]
  have hdp : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  have hmj_nonneg : 0 ≤ (((m - j : ℕ) : ℝ) / 2) := by positivity
  have hj_nonneg : 0 ≤ (j : ℝ) / 2 := by positivity
  rcases le_total D d with hDd | hdD
  · have hbase : D ^ (((m - j : ℕ) : ℝ) / 2) ≤ d ^ (((m - j : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow hD hDd hmj_nonneg
    have hmul := mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hd ((j : ℝ) / 2))
    have hexp : (((m - j : ℕ) : ℝ) / 2) + (j : ℝ) / 2 = (m : ℝ) / 2 := by
      rw [Nat.cast_sub hjm]
      ring
    have hcombine : d ^ (((m - j : ℕ) : ℝ) / 2) * d ^ ((j : ℝ) / 2) = d ^ ((m : ℝ) / 2) := by
      rw [← Real.rpow_add hdp, hexp]
    have hsub : d ^ ((m : ℝ) / 2) ≤ (D + d) ^ ((m : ℝ) / 2) - D ^ ((m : ℝ) / 2) := by
      have hadd := Real.add_rpow_le_rpow_add hD hd hr
      linarith
    exact hmul.trans (hcombine ▸ hsub)
  · have hDpos : 0 < D := lt_of_lt_of_le hdp hdD
    have hj_split : d ^ ((j : ℝ) / 2) = d ^ (((j - 2 : ℕ) : ℝ) / 2) * d := by
      have hexp : (((j - 2 : ℕ) : ℝ) / 2) + 1 = (j : ℝ) / 2 := by
        rw [Nat.cast_sub hj2]
        ring
      rw [← hexp, Real.rpow_add hdp, Real.rpow_one]
    have hbase : d ^ (((j - 2 : ℕ) : ℝ) / 2) ≤ D ^ (((j - 2 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow hd hdD (by positivity)
    have hstep : D ^ (((m - j : ℕ) : ℝ) / 2) * d ^ ((j : ℝ) / 2) ≤
        D ^ (((m - j : ℕ) : ℝ) / 2) * (D ^ (((j - 2 : ℕ) : ℝ) / 2) * d) := by
      rw [hj_split]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbase hd)
        (Real.rpow_nonneg hD _)
    have hexp2 : (((m - j : ℕ) : ℝ) / 2) + (((j - 2 : ℕ) : ℝ) / 2) = (m : ℝ) / 2 - 1 := by
      rw [Nat.cast_sub hjm, Nat.cast_sub hj2]
      ring
    have hcombine : D ^ (((m - j : ℕ) : ℝ) / 2) *
          (D ^ (((j - 2 : ℕ) : ℝ) / 2) * d) = D ^ ((m : ℝ) / 2 - 1) * d := by
      rw [← mul_assoc, ← Real.rpow_add hDpos, hexp2]
    have hfinal := rpow_sub_ge_mul hD hd hr
    exact hstep.trans (hcombine ▸ hfinal)

private lemma sqrt_pow_increment_le {D d : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d)
    {m j : ℕ} (hm : 2 ≤ m) (hj2 : 2 ≤ j) (hjm : j ≤ m) :
    Real.sqrt D ^ (m - j) * Real.sqrt d ^ j ≤
      Real.sqrt (D + d) ^ m - Real.sqrt D ^ m := by
  have hexpmj : (((m - j : ℕ) : ℝ) / 2) = (1 / 2 : ℝ) * (m - j : ℕ) := by ring
  have hexpj : ((j : ℝ) / 2) = (1 / 2 : ℝ) * (j : ℕ) := by ring
  have hexpm : ((m : ℝ) / 2) = (1 / 2 : ℝ) * (m : ℕ) := by ring
  have hL : Real.sqrt D ^ (m - j) * Real.sqrt d ^ j =
      D ^ (((m - j : ℕ) : ℝ) / 2) * d ^ ((j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, hexpmj, hexpj]
    rw [← Real.rpow_mul_natCast hD, ← Real.rpow_mul_natCast hd]
  have hR : Real.sqrt (D + d) ^ m - Real.sqrt D ^ m =
      (D + d) ^ ((m : ℝ) / 2) - D ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, hexpm]
    rw [← Real.rpow_mul_natCast (by linarith), ← Real.rpow_mul_natCast hD]
  rw [hL, hR]
  exact rpow_increment_le hD hd hm hj2 hjm

private lemma abs_pow_odd_le_sqrt {D x : ℝ} (hD : 0 < D) (r : ℕ) :
    |x| ^ (2 * r + 1) ≤
      (Real.sqrt D * x ^ (2 * r) + (Real.sqrt D)⁻¹ * x ^ (2 * r + 2)) / 2 := by
  set y : ℝ := Real.sqrt D
  have hy : 0 < y := Real.sqrt_pos.mpr hD
  set u : ℝ := y * x ^ (2 * r)
  set v : ℝ := y⁻¹ * x ^ (2 * r + 2)
  have hx1 : 0 ≤ x ^ (2 * r) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg x) r
  have hx2 : 0 ≤ x ^ (2 * r + 2) := by
    have hpow : 2 * r + 2 = 2 * (r + 1) := by ring
    rw [hpow, pow_mul]
    exact pow_nonneg (sq_nonneg x) (r + 1)
  have hu : 0 ≤ u := mul_nonneg hy.le hx1
  have hv : 0 ≤ v := mul_nonneg (inv_nonneg.mpr hy.le) hx2
  have hsqrt_le : Real.sqrt (u * v) ≤ (u + v) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (u - v)]
  have huv : u * v = x ^ (4 * r + 2) := by
    dsimp [u, v]
    field_simp [hy.ne']
    rw [pow_add]
    ring
  have hsuv : Real.sqrt (u * v) = |x| ^ (2 * r + 1) := by
    rw [huv]
    have hpow : x ^ (4 * r + 2) = (x ^ (2 * r + 1)) ^ 2 := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hpow, Real.sqrt_sq_eq_abs, abs_pow]
  rw [← hsuv]
  exact hsqrt_le

private lemma odd_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {D A Bc : ℝ} (hD : 0 ≤ D)
    (hzero : D = 0 → ∀ ω, Y ω = 0)
    (hYint : ∀ k : ℕ, Integrable (fun ω => (Y ω) ^ k) μ)
    (r : ℕ)
    (h1 : ∫ ω, (Y ω) ^ (2 * r) ∂μ ≤ A * Real.sqrt D ^ (2 * r))
    (h2 : ∫ ω, (Y ω) ^ (2 * r + 2) ∂μ ≤ Bc * Real.sqrt D ^ (2 * r + 2)) :
    |∫ ω, (Y ω) ^ (2 * r + 1) ∂μ| ≤
      (A + Bc) / 2 * Real.sqrt D ^ (2 * r + 1) := by
  by_cases hD0 : D = 0
  · subst D
    have hY0 : ∀ ω, Y ω = 0 := hzero rfl
    have hfun : (fun ω => (Y ω) ^ (2 * r + 1)) = fun _ : Ω => 0 := by
      funext ω
      rw [hY0 ω]
      exact zero_pow (by omega)
    rw [hfun]
    simp [zero_pow (show 2 * r + 1 ≠ 0 by omega)]
  have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hD0)
  set y : ℝ := Real.sqrt D
  have hy : 0 < y := Real.sqrt_pos.mpr hDpos
  have hpt : ∀ ω, |Y ω| ^ (2 * r + 1) ≤
      (y * (Y ω) ^ (2 * r) + y⁻¹ * (Y ω) ^ (2 * r + 2)) / 2 := by
    intro ω
    simpa [y] using abs_pow_odd_le_sqrt hDpos r (x := Y ω)
  have h_abs_eq : ∀ ω, |(Y ω) ^ (2 * r + 1)| = |Y ω| ^ (2 * r + 1) := by
    intro ω
    rw [abs_pow]
  have h_int_rhs : Integrable (fun ω =>
      (y * (Y ω) ^ (2 * r) + y⁻¹ * (Y ω) ^ (2 * r + 2)) / 2) μ := by
    have hfirst : Integrable (fun ω => y * (Y ω) ^ (2 * r)) μ :=
      (hYint (2 * r)).const_mul y
    have hsecond : Integrable (fun ω => y⁻¹ * (Y ω) ^ (2 * r + 2)) μ :=
      (hYint (2 * r + 2)).const_mul y⁻¹
    exact (hfirst.add hsecond).div_const 2
  have hmono : ∫ ω, |(Y ω) ^ (2 * r + 1)| ∂μ ≤
      ∫ ω, (y * (Y ω) ^ (2 * r) + y⁻¹ * (Y ω) ^ (2 * r + 2)) / 2 ∂μ := by
    apply MeasureTheory.integral_mono
    · exact (hYint (2 * r + 1)).abs
    · exact h_int_rhs
    · intro ω
      dsimp only
      rw [h_abs_eq ω]
      exact hpt ω
  have h_abs_int : |∫ ω, (Y ω) ^ (2 * r + 1) ∂μ| ≤
      ∫ ω, |(Y ω) ^ (2 * r + 1)| ∂μ :=
    MeasureTheory.abs_integral_le_integral_abs (μ := μ) (f := fun ω => (Y ω) ^ (2 * r + 1))
  have heval : ∫ ω, (y * (Y ω) ^ (2 * r) + y⁻¹ * (Y ω) ^ (2 * r + 2)) / 2 ∂μ =
      (y * ∫ ω, (Y ω) ^ (2 * r) ∂μ + y⁻¹ * ∫ ω, (Y ω) ^ (2 * r + 2) ∂μ) / 2 := by
    rw [MeasureTheory.integral_div]
    congr 1
    rw [MeasureTheory.integral_add ((hYint (2 * r)).const_mul y)
      ((hYint (2 * r + 2)).const_mul y⁻¹)]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hbound1 : y * ∫ ω, (Y ω) ^ (2 * r) ∂μ ≤ y * (A * y ^ (2 * r)) := by
    exact mul_le_mul_of_nonneg_left h1 hy.le
  have hbound2 : y⁻¹ * ∫ ω, (Y ω) ^ (2 * r + 2) ∂μ ≤ y⁻¹ * (Bc * y ^ (2 * r + 2)) := by
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hy.le)
  have hcombine1 : y * (A * y ^ (2 * r)) = A * y ^ (2 * r + 1) := by
    calc
      y * (A * y ^ (2 * r)) = A * (y * y ^ (2 * r)) := by ring
      _ = A * y ^ (2 * r + 1) := by
        rw [mul_comm y (y ^ (2 * r)), ← pow_succ]
  have hcombine2 : y⁻¹ * (Bc * y ^ (2 * r + 2)) = Bc * y ^ (2 * r + 1) := by
    have hpow : y ^ (2 * r + 2) = y ^ (2 * r + 1) * y := by
      rw [pow_succ]
    calc
      y⁻¹ * (Bc * y ^ (2 * r + 2)) = Bc * (y ^ (2 * r + 1) * (y⁻¹ * y)) := by
        rw [hpow]
        ring
      _ = Bc * y ^ (2 * r + 1) := by
        rw [inv_mul_cancel₀ hy.ne', mul_one]
  calc
    |∫ ω, (Y ω) ^ (2 * r + 1) ∂μ|
        ≤ ∫ ω, |(Y ω) ^ (2 * r + 1)| ∂μ := h_abs_int
    _ ≤ ∫ ω, (y * (Y ω) ^ (2 * r) + y⁻¹ * (Y ω) ^ (2 * r + 2)) / 2 ∂μ := hmono
    _ = (y * ∫ ω, (Y ω) ^ (2 * r) ∂μ + y⁻¹ * ∫ ω, (Y ω) ^ (2 * r + 2) ∂μ) / 2 := heval
    _ ≤ (y * (A * y ^ (2 * r)) + y⁻¹ * (Bc * y ^ (2 * r + 2))) / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          linarith
    _ = (A + Bc) / 2 * y ^ (2 * r + 1) := by
          rw [hcombine1, hcombine2]
          ring
    _ = (A + Bc) / 2 * Real.sqrt D ^ (2 * r + 1) := by rfl

private noncomputable def evenStep (E : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 0 then E (k / 2) else (E (k / 2) + E (k / 2 + 1)) / 2

private noncomputable def momentStep (E : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then 0 else evenStep E k

private noncomputable def evenMomentConstStep (B : ℕ → ℝ) (p : ℕ)
    (ih : ∀ m, m < p → ℝ) : ℝ :=
  if p = 0 then 1 else
    let Eprev : ℕ → ℝ := fun k => if h : k < p then ih k h else 0
    ∑ j ∈ Finset.Icc 2 (2 * p),
      (Nat.choose (2 * p) j : ℝ) * momentStep Eprev (2 * p - j) * B j

private noncomputable def evenMomentConst (B : ℕ → ℝ) (p : ℕ) : ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf (evenMomentConstStep B) p

private noncomputable def momentConst (B : ℕ → ℝ) (k : ℕ) : ℝ :=
  momentStep (evenMomentConst B) k

private lemma evenStep_eq_momentConst (B : ℕ → ℝ) {p : ℕ}
    (E : ℕ → ℝ) (hE : ∀ m < p, E m = evenMomentConst B m)
    {k : ℕ} (hk0 : 2 ≤ k) (hkp : k ≤ 2 * p - 2) :
    evenStep E k = evenStep (evenMomentConst B) k := by
  have hk_le : k ≤ 2 * (p - 1) := by omega
  by_cases hpar : k % 2 = 0
  · have hdiv : k / 2 < p := by
      have h := Nat.div_le_of_le_mul hk_le
      omega
    simp only [evenStep, hpar, ite_true]
    exact hE (k / 2) hdiv
  · have hmod1 : k % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · exact (hpar h0).elim
      · exact h1
    have hk_eq : k = 2 * (k / 2) + 1 := by
      have h := Nat.div_add_mod k 2
      omega
    have hk_lt : k < 2 * (p - 1) := by
      have hle : k ≤ 2 * (p - 1) := hk_le
      have hne : k ≠ 2 * (p - 1) := by omega
      omega
    have hdiv_lt : k / 2 < p - 1 := Nat.div_lt_of_lt_mul hk_lt
    have hdiv : k / 2 < p := by omega
    have hdiv2 : k / 2 + 1 < p := by omega
    simp only [evenStep, hpar, ite_false]
    rw [hE (k / 2) hdiv, hE (k / 2 + 1) hdiv2]

private lemma momentStep_eq_momentConst (B : ℕ → ℝ) {p : ℕ}
    (E : ℕ → ℝ) (hE : ∀ m < p, E m = evenMomentConst B m)
    {k : ℕ} (hkp : k ≤ 2 * p - 2) :
    momentStep E k = momentConst B k := by
  by_cases hk0 : k = 0
  · subst k
    simp [momentStep, momentConst]
  by_cases hk1 : k = 1
  · subst k
    simp [momentStep, momentConst]
  have hk2 : 2 ≤ k := by omega
  simp only [momentStep, momentConst, hk0, hk1, ite_false]
  exact evenStep_eq_momentConst B E hE hk2 hkp

private lemma evenMomentConst_zero (B : ℕ → ℝ) : evenMomentConst B 0 = 1 := by
  rw [evenMomentConst, WellFounded.fix_eq]
  simp [evenMomentConstStep]

private lemma evenMomentConst_eq_sum (B : ℕ → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    evenMomentConst B p =
      ∑ j ∈ Finset.Icc 2 (2 * p),
        (Nat.choose (2 * p) j : ℝ) * momentConst B (2 * p - j) * B j := by
  have hp0 : p ≠ 0 := by omega
  rw [evenMomentConst, WellFounded.fix_eq]
  simp only [evenMomentConstStep, hp0, ite_false]
  apply Finset.sum_congr rfl
  intro j hj
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjp : j ≤ 2 * p := (Finset.mem_Icc.mp hj).2
  have hkp : 2 * p - j ≤ 2 * p - 2 := by omega
  have hstep := momentStep_eq_momentConst (B := B) (p := p)
    (fun k => if h : k < p then
      WellFounded.fix Nat.lt_wfRel.wf (evenMomentConstStep B) k else 0)
    (fun m hm => by
      dsimp only [evenMomentConst]
      rw [dite_eq_left hm])
    (k := 2 * p - j) hkp
  rw [hstep]

private lemma momentConst_zero (B : ℕ → ℝ) : momentConst B 0 = 1 := by
  simp [momentConst, momentStep]

private lemma momentConst_one (B : ℕ → ℝ) : momentConst B 1 = 0 := by
  simp [momentConst, momentStep]

private lemma momentConst_odd (B : ℕ → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    momentConst B (2 * r + 1) = (momentConst B (2 * r) + momentConst B (2 * r + 2)) / 2 := by
  have h0 : 2 * r + 1 ≠ 0 := by omega
  have h1 : 2 * r + 1 ≠ 1 := by omega
  have hmod : (2 * r + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * r + 1) / 2 = r := by omega
  have h2r0 : 2 * r ≠ 0 := by omega
  have h2r1 : 2 * r ≠ 1 := by omega
  have h2r2_0 : 2 * r + 2 ≠ 0 := by omega
  have h2r2_1 : 2 * r + 2 ≠ 1 := by omega
  have h2rmod : (2 * r) % 2 = 0 := by omega
  have h2r2mod : (2 * r + 2) % 2 = 0 := by omega
  have h2rdiv : (2 * r) / 2 = r := by omega
  have h2r2div : (2 * r + 2) / 2 = r + 1 := by omega
  simp only [momentConst, momentStep, evenStep, h0, h1, hmod, hdiv,
    h2r0, h2r1, h2r2_0, h2r2_1, h2rmod, h2r2mod, h2rdiv, h2r2div, ite_false, ite_true]

private lemma indepFun_sum_range_succ
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X μ)
    (hmeas : ∀ i, Measurable (X i)) (n : ℕ) :
    ProbabilityTheory.IndepFun (fun ω => ∑ i ∈ Finset.range n, X i ω) (X n) μ := by
  have hfun : (∑ j ∈ Finset.range n, X j) =
      fun ω => ∑ i ∈ Finset.range n, X i ω := by
    funext ω
    simp [Finset.sum_apply]
  rw [← hfun]
  exact hindep.indepFun_finsetSum_of_notMem hmeas (s := Finset.range n) (i := n) (by simp)

private lemma even_moment_step
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S x : Ω → ℝ} {D δ : ℝ} {A C : ℕ → ℝ} {q : ℕ}
    (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hSx : ProbabilityTheory.IndepFun S x μ)
    (hcentx : ∫ ω, x ω ∂μ = 0)
    (hIntS : ∀ k, Integrable (fun ω => (S ω) ^ k) μ)
    (hIntx : ∀ k, Integrable (fun ω => (x ω) ^ k) μ)
    (hA_nonneg : ∀ m, 0 ≤ A m) (hC_nonneg : ∀ j, 0 ≤ C j)
    (hA_even : A (2 * q) =
      ∑ j ∈ Finset.Icc 2 (2 * q),
        (Nat.choose (2 * q) j : ℝ) * A (2 * q - j) * C j)
    (hprev : ∀ k ≤ 2 * q, |∫ ω, (S ω) ^ k ∂μ| ≤ A k * Real.sqrt D ^ k)
    (hxbound : ∀ j, 2 ≤ j → j ≤ 2 * q →
      |∫ ω, (x ω) ^ j ∂μ| ≤ C j * Real.sqrt δ ^ j)
    (hq1 : 1 ≤ q) :
    |∫ ω, (S ω + x ω) ^ (2 * q) ∂μ| ≤
      A (2 * q) * Real.sqrt (D + δ) ^ (2 * q) := by
  let m : ℕ := 2 * q
  have hm2 : 2 ≤ m := by omega
  let K : ℕ → ℝ := fun j => ∫ ω, (S ω) ^ (m - j) * (x ω) ^ j ∂μ
  have hpowIndep : ∀ j : ℕ,
      ProbabilityTheory.IndepFun (fun ω => (S ω) ^ (m - j))
        (fun ω => (x ω) ^ j) μ := by
    intro j
    exact hSx.comp (measurable_id.pow_const (m - j)) (measurable_id.pow_const j)
  have hpoint : ∀ ω, (S ω + x ω) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * ((S ω) ^ (m - j) * (x ω) ^ j) := by
    intro ω
    rw [add_comm (S ω) (x ω), add_pow]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hIntTerm : ∀ j ∈ Finset.range (m + 1),
      Integrable (fun ω => (Nat.choose m j : ℝ) *
        ((S ω) ^ (m - j) * (x ω) ^ j)) μ := by
    intro j hj
    have hid : Integrable (fun ω => (S ω) ^ (m - j) * (x ω) ^ j) μ :=
      (hpowIndep j).integrable_mul (hIntS (m - j)) (hIntx j)
    exact hid.const_mul (Nat.choose m j : ℝ)
  have hI_eq : ∫ ω, (S ω + x ω) ^ m ∂μ =
      ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * K j := by
    calc
      ∫ ω, (S ω + x ω) ^ m ∂μ
          = ∫ ω, ∑ j ∈ Finset.range (m + 1),
              (Nat.choose m j : ℝ) * ((S ω) ^ (m - j) * (x ω) ^ j) ∂μ := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with ω
            exact hpoint ω
      _ = ∑ j ∈ Finset.range (m + 1),
            ∫ ω, (Nat.choose m j : ℝ) * ((S ω) ^ (m - j) * (x ω) ^ j) ∂μ := by
            rw [MeasureTheory.integral_finsetSum _ hIntTerm]
      _ = ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * K j := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [MeasureTheory.integral_const_mul]
  have hK_factor : ∀ j : ℕ, K j =
      (∫ ω, (S ω) ^ (m - j) ∂μ) * (∫ ω, (x ω) ^ j ∂μ) := by
    intro j
    simpa [K] using (hpowIndep j).integral_fun_mul_eq_mul_integral
      (hIntS (m - j)).aestronglyMeasurable (hIntx j).aestronglyMeasurable
  have hK0 : K 0 = ∫ ω, (S ω) ^ m ∂μ := by
    simp [K]
  have hK1 : K 1 = 0 := by
    have hfac := hK_factor 1
    have hx1 : ∫ ω, (x ω) ^ 1 ∂μ = 0 := by simpa using hcentx
    rw [hfac, hx1, mul_zero]
  have hsplit : (∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * K j) =
      K 0 + ∑ j ∈ Finset.Icc 2 m, (Nat.choose m j : ℝ) * K j := by
    have hset : Finset.range (m + 1) = Finset.range 2 ∪ Finset.Icc 2 m := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_union]
    · have hrange2 : (∑ j ∈ Finset.range 2, (Nat.choose m j : ℝ) * K j) =
          (Nat.choose m 0 : ℝ) * K 0 + (Nat.choose m 1 : ℝ) * K 1 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        ring
      rw [hrange2]
      have hc0 : (Nat.choose m 0 : ℝ) = 1 := by simp
      rw [hc0, hK1, one_mul, mul_zero, add_zero]
    · exact Finset.disjoint_left.mpr (by
        intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Icc] at hj1 hj2
        omega)
  have hKbound : ∀ j ∈ Finset.Icc 2 m,
      |K j| ≤ A (m - j) * C j *
        (Real.sqrt D ^ (m - j) * Real.sqrt δ ^ j) := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hbS := hprev (m - j) (by omega : m - j ≤ 2 * q)
    have hbX := hxbound j hj2 (by omega : j ≤ 2 * q)
    have hAS : 0 ≤ A (m - j) := hA_nonneg _
    have hCj : 0 ≤ C j := hC_nonneg j
    have hsqrtD : 0 ≤ Real.sqrt D ^ (m - j) := pow_nonneg (Real.sqrt_nonneg D) _
    rw [hK_factor j, abs_mul]
    have hmul := mul_le_mul hbS hbX (abs_nonneg _) (mul_nonneg hAS hsqrtD)
    calc
      |∫ ω, (S ω) ^ (m - j) ∂μ| * |∫ ω, (x ω) ^ j ∂μ|
          ≤ (A (m - j) * Real.sqrt D ^ (m - j)) *
              (C j * Real.sqrt δ ^ j) := hmul
      _ = A (m - j) * C j * (Real.sqrt D ^ (m - j) * Real.sqrt δ ^ j) := by ring
  have htermBound : ∀ j ∈ Finset.Icc 2 m,
      |(Nat.choose m j : ℝ) * K j| ≤
        ((Nat.choose m j : ℝ) * A (m - j) * C j) *
          (Real.sqrt (D + δ) ^ m - Real.sqrt D ^ m) := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hchoose : 0 ≤ (Nat.choose m j : ℝ) := Nat.cast_nonneg _
    have hinc := sqrt_pow_increment_le hD hδ hm2 hj2 hjm
    have hAC : 0 ≤ A (m - j) * C j := mul_nonneg (hA_nonneg _) (hC_nonneg j)
    calc
      |(Nat.choose m j : ℝ) * K j|
          = (Nat.choose m j : ℝ) * |K j| := by
            rw [abs_mul, abs_of_nonneg hchoose]
      _ ≤ (Nat.choose m j : ℝ) * (A (m - j) * C j *
            (Real.sqrt D ^ (m - j) * Real.sqrt δ ^ j)) :=
            mul_le_mul_of_nonneg_left (hKbound j hj) hchoose
      _ ≤ (Nat.choose m j : ℝ) * (A (m - j) * C j *
            (Real.sqrt (D + δ) ^ m - Real.sqrt D ^ m)) := by
            apply mul_le_mul_of_nonneg_left _ hchoose
            exact mul_le_mul_of_nonneg_left hinc hAC
      _ = ((Nat.choose m j : ℝ) * A (m - j) * C j) *
            (Real.sqrt (D + δ) ^ m - Real.sqrt D ^ m) := by ring
  have hsum_le : (∑ j ∈ Finset.Icc 2 m, |(Nat.choose m j : ℝ) * K j|) ≤
      A m * (Real.sqrt (D + δ) ^ m - Real.sqrt D ^ m) := by
    calc
      (∑ j ∈ Finset.Icc 2 m, |(Nat.choose m j : ℝ) * K j|)
          ≤ ∑ j ∈ Finset.Icc 2 m,
              ((Nat.choose m j : ℝ) * A (m - j) * C j) *
                (Real.sqrt (D + δ) ^ m - Real.sqrt D ^ m) :=
            Finset.sum_le_sum fun j hj => htermBound j hj
      _ = (∑ j ∈ Finset.Icc 2 m,
              (Nat.choose m j : ℝ) * A (m - j) * C j) *
                (Real.sqrt (D + δ) ^ m - Real.sqrt D ^ m) := by
            rw [Finset.sum_mul]
      _ = A m * (Real.sqrt (D + δ) ^ m - Real.sqrt D ^ m) := by
            rw [← hA_even]
  have hI_abs : |∫ ω, (S ω + x ω) ^ m ∂μ| ≤
      |∫ ω, (S ω) ^ m ∂μ| +
        ∑ j ∈ Finset.Icc 2 m, |(Nat.choose m j : ℝ) * K j| := by
    rw [hI_eq, hsplit]
    calc
      |K 0 + ∑ j ∈ Finset.Icc 2 m, (Nat.choose m j : ℝ) * K j|
          ≤ |K 0| + |∑ j ∈ Finset.Icc 2 m, (Nat.choose m j : ℝ) * K j| :=
            abs_add_le _ _
      _ ≤ |K 0| + ∑ j ∈ Finset.Icc 2 m, |(Nat.choose m j : ℝ) * K j| := by
            gcongr
            exact Finset.abs_sum_le_sum_abs _ _
      _ = |∫ ω, (S ω) ^ m ∂μ| +
            ∑ j ∈ Finset.Icc 2 m, |(Nat.choose m j : ℝ) * K j| := by rw [hK0]
  have hb0 := hprev m le_rfl
  calc
    |∫ ω, (S ω + x ω) ^ (2 * q) ∂μ|
        ≤ |∫ ω, (S ω) ^ m ∂μ| +
            ∑ j ∈ Finset.Icc 2 m, |(Nat.choose m j : ℝ) * K j| := hI_abs
    _ ≤ A m * Real.sqrt D ^ m +
          A m * (Real.sqrt (D + δ) ^ m - Real.sqrt D ^ m) := by
          linarith [hb0, hsum_le]
    _ = A (2 * q) * Real.sqrt (D + δ) ^ (2 * q) := by
          have : A m * Real.sqrt D ^ m +
              A m * (Real.sqrt (D + δ) ^ m - Real.sqrt D ^ m) =
              A m * Real.sqrt (D + δ) ^ m := by ring
          simpa [m] using this

private lemma evenStep_nonneg_of_lt {E : ℕ → ℝ} {p k : ℕ}
    (hk2 : 2 ≤ k) (hkp : k ≤ 2 * p - 2) (hE : ∀ m < p, 0 ≤ E m) :
    0 ≤ evenStep E k := by
  have hk_le : k ≤ 2 * (p - 1) := by omega
  unfold evenStep
  by_cases hpar : k % 2 = 0
  · simp only [hpar, ite_true]
    apply hE
    have h := Nat.div_le_of_le_mul hk_le
    omega
  · simp only [hpar, ite_false]
    have hmod1 : k % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · exact (hpar h0).elim
      · exact h1
    have hk_eq : k = 2 * (k / 2) + 1 := by
      have h := Nat.div_add_mod k 2
      omega
    have hk_lt : k < 2 * (p - 1) := by
      have hle : k ≤ 2 * (p - 1) := hk_le
      have hne : k ≠ 2 * (p - 1) := by omega
      omega
    have hdiv_lt : k / 2 < p - 1 := Nat.div_lt_of_lt_mul hk_lt
    have hdiv : k / 2 < p := by omega
    have hdiv2 : k / 2 + 1 < p := by omega
    exact div_nonneg (add_nonneg (hE _ hdiv) (hE _ hdiv2)) (by norm_num)

private lemma momentStep_nonneg_of_lt {E : ℕ → ℝ} {p k : ℕ}
    (hkp : k ≤ 2 * p - 2) (hE : ∀ m < p, 0 ≤ E m) :
    0 ≤ momentStep E k := by
  by_cases h0 : k = 0
  · simp [momentStep, h0]
  by_cases h1 : k = 1
  · simp [momentStep, h1]
  have hk2 : 2 ≤ k := by omega
  simp only [momentStep, h0, h1, ite_false]
  exact evenStep_nonneg_of_lt hk2 hkp hE

private lemma momentStep_nonneg_all {E : ℕ → ℝ} (hE : ∀ k, 0 ≤ E k) (k : ℕ) :
    0 ≤ momentStep E k := by
  by_cases h0 : k = 0
  · simp [momentStep, h0]
  by_cases h1 : k = 1
  · simp [momentStep, h1]
  simp only [momentStep, h0, h1, ite_false]
  unfold evenStep
  by_cases hpar : k % 2 = 0
  · simp only [hpar, ite_true]
    exact hE _
  · simp only [hpar, ite_false]
    exact div_nonneg (add_nonneg (hE _) (hE _)) (by norm_num)

private lemma evenMomentConst_nonneg (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) :
    ∀ p, 0 ≤ evenMomentConst B p := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases hp0 : p = 0
    · subst p
      rw [evenMomentConst_zero]
      norm_num
    · have hp1 : 1 ≤ p := by omega
      rw [evenMomentConst_eq_sum B hp1]
      apply Finset.sum_nonneg
      intro j hj
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjp : j ≤ 2 * p := (Finset.mem_Icc.mp hj).2
      have hkp : 2 * p - j ≤ 2 * p - 2 := by omega
      have hmoment : 0 ≤ momentConst B (2 * p - j) := by
        unfold momentConst
        exact momentStep_nonneg_of_lt hkp ih
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hmoment) (hB j)

private lemma momentConst_nonneg (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) (k : ℕ) :
    0 ≤ momentConst B k := by
  unfold momentConst
  exact momentStep_nonneg_all (evenMomentConst_nonneg B hB) k

private lemma momentConst_even (B : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q) :
    momentConst B (2 * q) = evenMomentConst B q := by
  unfold momentConst momentStep evenStep
  have h0 : 2 * q ≠ 0 := by omega
  have h1 : 2 * q ≠ 1 := by omega
  have hmod : (2 * q) % 2 = 0 := by omega
  have hdiv : (2 * q) / 2 = q := by omega
  simp only [h0, h1, hmod, hdiv, ite_false, ite_true]

private theorem moment_sum_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {d C A : ℕ → ℝ} {p : ℕ}
    (hmeas : ∀ i, Measurable (X i))
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hcent : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hd : ∀ i, 0 ≤ d i)
    (hzero : ∀ i, d i = 0 → ∀ ω, X i ω = 0)
    (hIntS : ∀ n m, Integrable (fun ω => (∑ i ∈ Finset.range n, X i ω) ^ m) μ)
    (hIntX : ∀ i m, Integrable (fun ω => (X i ω) ^ m) μ)
    (hA0 : A 0 = 1) (hA1 : A 1 = 0) (hA_nonneg : ∀ m, 0 ≤ A m)
    (hA_odd : ∀ r, 1 ≤ r → A (2 * r + 1) = (A (2 * r) + A (2 * r + 2)) / 2)
    (hA_even : ∀ q, 1 ≤ q →
      A (2 * q) = ∑ j ∈ Finset.Icc 2 (2 * q),
        (Nat.choose (2 * q) j : ℝ) * A (2 * q - j) * C j)
    (hC_nonneg : ∀ j, 0 ≤ C j)
    (hXbound : ∀ i, ∀ j, 2 ≤ j → j ≤ 2 * p →
      |∫ ω, (X i ω) ^ j ∂μ| ≤ C j * Real.sqrt (d i) ^ j) :
    ∀ n m, m ≤ 2 * p →
      |∫ ω, (∑ i ∈ Finset.range n, X i ω) ^ m ∂μ| ≤
        A m * Real.sqrt (∑ i ∈ Finset.range n, d i) ^ m := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have hD0 : (∑ i ∈ Finset.range 0, d i) = 0 := by simp
    rw [hD0, Real.sqrt_zero]
    by_cases hm0 : m = 0
    · subst m
      simp [hA0]
    · have hpow : (0 : ℝ) ^ m = 0 := zero_pow hm0
      simp [hpow]
  | succ n ih =>
    intro m hm
    let S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, X i ω
    let x : Ω → ℝ := X n
    let D : ℝ := ∑ i ∈ Finset.range n, d i
    let δ : ℝ := d n
    have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hd i
    have hδ : 0 ≤ δ := hd n
    have h_integrand_eq : ∀ ω, (∑ i ∈ Finset.range (n + 1), X i ω) = S ω + x ω := by
      intro ω
      simp [S, x, Finset.sum_range_succ]
    have htarget : |∫ ω, (∑ i ∈ Finset.range (n + 1), X i ω) ^ m ∂μ| =
        |∫ ω, (S ω + x ω) ^ m ∂μ| := by
      congr 1
      apply MeasureTheory.integral_congr_ae
      filter_upwards with ω
      rw [h_integrand_eq ω]
    have hD_succ : (∑ i ∈ Finset.range (n + 1), d i) = D + δ := by
      simp [D, δ, Finset.sum_range_succ]
    rw [htarget, hD_succ]
    have hIH : ∀ k ≤ 2 * p, |∫ ω, (S ω) ^ k ∂μ| ≤ A k * Real.sqrt D ^ k := by
      intro k hk
      simpa [S, D] using ih k hk
    have hIntS_n : ∀ k, Integrable (fun ω => (S ω) ^ k) μ := by
      intro k
      simpa [S] using hIntS n k
    have hIntX_n : ∀ k, Integrable (fun ω => (x ω) ^ k) μ := by
      intro k
      simpa [x] using hIntX n k
    have hSx : ProbabilityTheory.IndepFun S x μ := by
      simpa [S, x] using indepFun_sum_range_succ hindep hmeas n
    have hcentx : ∫ ω, x ω ∂μ = 0 := by simpa [x] using hcent n
    have heven : ∀ q, 1 ≤ q → q ≤ p →
        |∫ ω, (S ω + x ω) ^ (2 * q) ∂μ| ≤
          A (2 * q) * Real.sqrt (D + δ) ^ (2 * q) := by
      intro q hq1 hqp
      exact even_moment_step hD hδ hSx hcentx hIntS_n hIntX_n hA_nonneg hC_nonneg
        (hA_even q hq1)
        (fun k hk => hIH k (by omega))
        (fun j hj2 hjq => hXbound n j hj2 (by omega))
        hq1
    by_cases hm0 : m = 0
    · subst m
      simp [hA0]
    by_cases hm1 : m = 1
    · subst m
      have hbound1 := hIH 1 (by omega : 1 ≤ 2 * p)
      have hSabs0 : |∫ ω, S ω ∂μ| ≤ 0 := by
        simpa [pow_one, hA1] using hbound1
      have hS0 : ∫ ω, S ω ∂μ = 0 :=
        abs_eq_zero.mp (le_antisymm hSabs0 (abs_nonneg _))
      have hI1 : ∫ ω, S ω + x ω ∂μ = 0 := by
        rw [MeasureTheory.integral_add (by simpa [pow_one] using hIntS_n 1)
          (by simpa [pow_one] using hIntX_n 1), hS0, hcentx, add_zero]
      simp [hA1, hI1]
    have hm2 : 2 ≤ m := by omega
    by_cases hpar : m % 2 = 0
    · have hm_eq : m = 2 * (m / 2) := by
        have h := Nat.div_add_mod m 2
        omega
      have hq1 : 1 ≤ m / 2 := by omega
      have hqp : m / 2 ≤ p := by omega
      rw [hm_eq]
      exact heven (m / 2) hq1 hqp
    · have hmod1 : m % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
        · exact (hpar h0).elim
        · exact h1
      have hm_eq : m = 2 * (m / 2) + 1 := by
        have h := Nat.div_add_mod m 2
        omega
      have hr1 : 1 ≤ m / 2 := by omega
      have hrp1 : m / 2 + 1 ≤ p := by omega
      have hzeroY : D + δ = 0 → ∀ ω, S ω + x ω = 0 := by
        intro hDδ ω
        have hD0 : D = 0 := le_antisymm (by linarith [hD, hδ, hDδ]) hD
        have hδ0 : δ = 0 := le_antisymm (by linarith [hD, hδ, hDδ]) hδ
        have hdi : ∀ i ∈ Finset.range n, d i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hd i)).mp hD0
        have hS0 : S ω = 0 := by
          dsimp [S]
          apply Finset.sum_eq_zero
          intro i hi
          exact hzero i (hdi i hi) ω
        have hx0 : x ω = 0 := by
          dsimp [x]
          exact hzero n hδ0 ω
        rw [hS0, hx0, add_zero]
      have hYint : ∀ k, Integrable (fun ω => (S ω + x ω) ^ k) μ := by
        intro k
        have hfun : (fun ω => (S ω + x ω) ^ k) =
            fun ω => (∑ i ∈ Finset.range (n + 1), X i ω) ^ k := by
          funext ω
          rw [← h_integrand_eq ω]
        rw [hfun]
        exact hIntS (n + 1) k
      have h1 : ∫ ω, (S ω + x ω) ^ (2 * (m / 2)) ∂μ ≤
          A (2 * (m / 2)) * Real.sqrt (D + δ) ^ (2 * (m / 2)) := by
        have h := heven (m / 2) hr1 (by omega)
        exact le_trans (le_abs_self _) h
      have h2 : ∫ ω, (S ω + x ω) ^ (2 * (m / 2) + 2) ∂μ ≤
          A (2 * (m / 2) + 2) * Real.sqrt (D + δ) ^ (2 * (m / 2) + 2) := by
        have h := heven (m / 2 + 1) (by omega) hrp1
        have hpow_eq : 2 * (m / 2 + 1) = 2 * (m / 2) + 2 := by omega
        simpa [hpow_eq] using le_trans (le_abs_self _) h
      have hodd := odd_moment_bound (Y := fun ω => S ω + x ω) (D := D + δ)
        (A := A (2 * (m / 2))) (Bc := A (2 * (m / 2) + 2))
        (by linarith [hD, hδ]) hzeroY hYint (m / 2) h1 h2
      rw [hm_eq, hA_odd (m / 2) hr1]
      exact hodd

private lemma integral_infinitePi_eval
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (i : ι) {f : Ω i → ℝ} (hf : Measurable f) :
    ∫ ω, f (ω i) ∂Measure.infinitePi P = ∫ x, f x ∂P i := by
  have hmap := (measurePreserving_eval_infinitePi P i).map_eq
  rw [← hmap]
  exact (MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
    hf.aestronglyMeasurable).symm

private lemma integral_labelLaw
    (k : ℕ → ℕ) {f : (ℕ → ℤ) → ℝ} (hf : Measurable f) :
    ∫ z, f z ∂labelLaw k =
      ∫ β, f (fun b => wordLabel k β b) ∂Measure.infinitePi
        (fun i => (ProbabilityTheory.uniformOn Set.univ :
          Measure (BGW.RandomMaps.LabelBridge (k i)))) := by
  rw [labelLaw]
  exact MeasureTheory.integral_map (measurable_wordLabel k).aemeasurable hf.aestronglyMeasurable

private noncomputable def bridgePiMeasure (k : ℕ → ℕ) :
    Measure (∀ i, BGW.RandomMaps.LabelBridge (k i)) :=
  Measure.infinitePi fun i =>
    (ProbabilityTheory.uniformOn Set.univ : Measure (BGW.RandomMaps.LabelBridge (k i)))

private noncomputable instance wordLabelMomentsBridgePiMeasureIsProbability (k : ℕ → ℕ) :
    IsProbabilityMeasure (bridgePiMeasure k) := by
  unfold bridgePiMeasure
  infer_instance

private noncomputable def bridgeConst (q : ℕ) : ℝ :=
  Classical.choose (exists_sum_labelBridge_increment_pow_le q)

private lemma bridgeConst_pos (q : ℕ) : 0 < bridgeConst q :=
  (Classical.choose_spec (exists_sum_labelBridge_increment_pow_le q)).1

private lemma bridgeConst_bound (q : ℕ) :
    ∀ {k : ℕ} {a b : Fin (k + 1)}, a ≤ b →
      ∑ x : BGW.RandomMaps.LabelBridge k,
          ((x.value b : ℝ) - (x.value a : ℝ)) ^ (2 * q) ≤
        Fintype.card (BGW.RandomMaps.LabelBridge k) *
          (bridgeConst q * min ((b : ℝ) - (a : ℝ)) ((k : ℝ) - ((b : ℝ) - (a : ℝ))) ^ q) :=
  (Classical.choose_spec (exists_sum_labelBridge_increment_pow_le q)).2

private noncomputable def momentC (j : ℕ) : ℝ :=
  if j = 0 then 1
  else if j = 1 then 0
  else if j % 2 = 0 then bridgeConst (j / 2)
  else (bridgeConst (j / 2) + bridgeConst (j / 2 + 1)) / 2

private lemma momentC_nonneg (j : ℕ) : 0 ≤ momentC j := by
  unfold momentC
  split_ifs with h0 h1 hpar
  · norm_num
  · norm_num
  · exact le_of_lt (bridgeConst_pos (j / 2))
  · exact div_nonneg (add_nonneg (le_of_lt (bridgeConst_pos _))
      (le_of_lt (bridgeConst_pos _))) (by norm_num)

private noncomputable def dLoop (k : ℕ → ℕ) (s t i : ℕ) : ℝ :=
  min (residualGap k s t i) ((k i : ℝ) - residualGap k s t i)

private lemma dLoop_nonneg (k : ℕ → ℕ) (s t i : ℕ) : 0 ≤ dLoop k s t i := by
  unfold dLoop
  exact le_min (abs_nonneg _) (by linarith [residualGap_le_nat k s t i])

private lemma dLoop_eq_zero_residualGap (k : ℕ → ℕ) (s t i : ℕ)
    (hmin : dLoop k s t i = 0) : residualGap k s t i = 0 := by
  have h := hmin
  unfold dLoop at h
  have hle := residualGap_le_nat k s t i
  have hcases : residualGap k s t i = 0 ∨ (k i : ℝ) - residualGap k s t i = 0 := by
    rcases le_total (residualGap k s t i) ((k i : ℝ) - residualGap k s t i) with hle' | hle'
    · left
      rwa [min_eq_left hle'] at h
    · right
      rwa [min_eq_right hle'] at h
  rcases hcases with h0 | hsub0
  · exact h0
  · by_contra hne
    have hki_pos : 1 ≤ k i := by
      by_contra hk0
      have hki0 : k i = 0 := by omega
      have : residualGap k s t i ≤ 0 := by simpa [hki0] using hle
      have h0 : residualGap k s t i = 0 := le_antisymm this (abs_nonneg _)
      exact hne h0
    have hgap_le : residualGap k s t i ≤ ((k i - 1 : ℕ) : ℝ) := by
      unfold residualGap
      have hs : (wordResidual k i s : ℝ) ≤ ((k i - 1 : ℕ) : ℝ) := by
        exact_mod_cast wordResidual_le k i s
      have ht : (wordResidual k i t : ℝ) ≤ ((k i - 1 : ℕ) : ℝ) := by
        exact_mod_cast wordResidual_le k i t
      have hsn : (0 : ℝ) ≤ (wordResidual k i s : ℝ) := Nat.cast_nonneg _
      have htn : (0 : ℝ) ≤ (wordResidual k i t : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith
    have hcast : ((k i - 1 : ℕ) : ℝ) = (k i : ℝ) - 1 := by
      rw [Nat.cast_sub hki_pos]
      norm_num
    linarith

private lemma bridgeStep_eq_zero_of_dLoop_eq_zero (k : ℕ → ℕ) (s t i : ℕ)
    (hmin : dLoop k s t i = 0) (b : BGW.RandomMaps.LabelBridge (k i)) :
    bridgeStep k s t i b = 0 := by
  have hgap0 := dLoop_eq_zero_residualGap k s t i hmin
  have hresEq : wordResidual k i s = wordResidual k i t := by
    unfold residualGap at hgap0
    have h : (wordResidual k i s : ℝ) - (wordResidual k i t : ℝ) = 0 := by
      exact abs_eq_zero.mp hgap0
    exact_mod_cast sub_eq_zero.mp h
  dsimp [bridgeStep]
  have hidx : (⟨k i - wordResidual k i t, by
        have h := wordResidual_le k i t
        omega⟩ : Fin (k i + 1)) =
      ⟨k i - wordResidual k i s, by
        have h := wordResidual_le k i s
        omega⟩ := by
    ext
    simp [hresEq]
  rw [hidx, sub_self]

private lemma integral_stepX_eq_zero (k : ℕ → ℕ) (s t i : ℕ) :
    ∫ ω, bridgeStep k s t i (ω i) ∂bridgePiMeasure k = 0 := by
  rw [bridgePiMeasure, integral_infinitePi_eval
    (fun i => (ProbabilityTheory.uniformOn Set.univ :
      Measure (BGW.RandomMaps.LabelBridge (k i)))) i
    (Measurable.of_discrete (f := bridgeStep k s t i))]
  exact integral_bridgeStep_eq_zero k s t i

private lemma integral_stepX_sq (k : ℕ → ℕ) (s t i : ℕ) :
    ∫ ω, (bridgeStep k s t i (ω i)) ^ 2 ∂bridgePiMeasure k =
      2 * residualGap k s t i * ((k i : ℝ) - residualGap k s t i) /
        ((k i : ℝ) + 1) := by
  rw [bridgePiMeasure, integral_infinitePi_eval
    (fun i => (ProbabilityTheory.uniformOn Set.univ :
      Measure (BGW.RandomMaps.LabelBridge (k i)))) i
    (Measurable.of_discrete (f := fun b => (bridgeStep k s t i b) ^ 2))]
  exact integral_bridgeStep_sq k s t i

private lemma integral_stepX_even_le (k : ℕ → ℕ) (s t i q : ℕ) :
    ∫ ω, (bridgeStep k s t i (ω i)) ^ (2 * q) ∂bridgePiMeasure k ≤
      bridgeConst q * (dLoop k s t i) ^ q := by
  have hleft : ∫ ω, (bridgeStep k s t i (ω i)) ^ (2 * q) ∂bridgePiMeasure k =
      ∫ b : BGW.RandomMaps.LabelBridge (k i), (bridgeStep k s t i b) ^ (2 * q)
        ∂ProbabilityTheory.uniformOn Set.univ := by
    rw [bridgePiMeasure, integral_infinitePi_eval
      (fun i => (ProbabilityTheory.uniformOn Set.univ :
        Measure (BGW.RandomMaps.LabelBridge (k i)))) i
      (Measurable.of_discrete (f := fun b => (bridgeStep k s t i b) ^ (2 * q)))]
  rw [hleft]
  exact integral_bridgeStep_pow_le k s t i (Cq := bridgeConst q) (bridgeConst_bound q)

private lemma integral_stepX_pow_le (k : ℕ → ℕ) (s t i j : ℕ) (hj : 2 ≤ j) :
    |∫ ω, (bridgeStep k s t i (ω i)) ^ j ∂bridgePiMeasure k| ≤
      momentC j * Real.sqrt (dLoop k s t i) ^ j := by
  rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
  · have hj_eq : j = 2 * (j / 2) := by
      have h := Nat.div_add_mod j 2
      omega
    have hsqrt : Real.sqrt (dLoop k s t i) ^ j = (dLoop k s t i) ^ (j / 2) := by
      conv_lhs => rw [hj_eq]
      rw [pow_mul, Real.sq_sqrt (dLoop_nonneg k s t i)]
    have hC : momentC j = bridgeConst (j / 2) := by
      unfold momentC
      have hj0 : j ≠ 0 := by omega
      have hj1 : j ≠ 1 := by omega
      simp [hj0, hj1, hpar]
    have h_int_eq : ∫ ω, (bridgeStep k s t i (ω i)) ^ j ∂bridgePiMeasure k =
        ∫ ω, (bridgeStep k s t i (ω i)) ^ (2 * (j / 2)) ∂bridgePiMeasure k := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with ω
      conv_lhs => rw [hj_eq]
    have hnonneg : 0 ≤ ∫ ω, (bridgeStep k s t i (ω i)) ^ (2 * (j / 2)) ∂bridgePiMeasure k := by
      apply MeasureTheory.integral_nonneg
      intro ω
      change 0 ≤ (bridgeStep k s t i (ω i)) ^ (2 * (j / 2))
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) (j / 2)
    calc
      |∫ ω, (bridgeStep k s t i (ω i)) ^ j ∂bridgePiMeasure k|
          = |∫ ω, (bridgeStep k s t i (ω i)) ^ (2 * (j / 2)) ∂bridgePiMeasure k| := by
              rw [h_int_eq]
      _ = ∫ ω, (bridgeStep k s t i (ω i)) ^ (2 * (j / 2)) ∂bridgePiMeasure k :=
              abs_of_nonneg hnonneg
      _ ≤ bridgeConst (j / 2) * (dLoop k s t i) ^ (j / 2) :=
              integral_stepX_even_le k s t i (j / 2)
      _ = momentC j * Real.sqrt (dLoop k s t i) ^ j := by
              rw [hC, hsqrt]
  · have hj_eq : j = 2 * (j / 2) + 1 := by
      have h := Nat.div_add_mod j 2
      omega
    have hq1 : 1 ≤ j / 2 := by omega
    let P : Measure (BGW.RandomMaps.LabelBridge (k i)) :=
      ProbabilityTheory.uniformOn Set.univ
    have hYint : ∀ m : ℕ,
        Integrable (fun b : BGW.RandomMaps.LabelBridge (k i) => (bridgeStep k s t i b) ^ m) P := by
      intro m
      exact Integrable.of_finite
    have hsqrt1 : Real.sqrt (dLoop k s t i) ^ (2 * (j / 2)) =
        (dLoop k s t i) ^ (j / 2) := by
      rw [pow_mul, Real.sq_sqrt (dLoop_nonneg k s t i)]
    have h1 : ∫ b : BGW.RandomMaps.LabelBridge (k i),
          (bridgeStep k s t i b) ^ (2 * (j / 2)) ∂P ≤
        bridgeConst (j / 2) * Real.sqrt (dLoop k s t i) ^ (2 * (j / 2)) := by
      rw [hsqrt1]
      simpa [P, dLoop] using
        (integral_bridgeStep_pow_le k s t i (Cq := bridgeConst (j / 2))
          (bridgeConst_bound (j / 2)))
    have hpow2 : 2 * (j / 2) + 2 = 2 * (j / 2 + 1) := by omega
    have hsqrt2 : Real.sqrt (dLoop k s t i) ^ (2 * (j / 2) + 2) =
        (dLoop k s t i) ^ (j / 2 + 1) := by
      rw [hpow2, pow_mul, Real.sq_sqrt (dLoop_nonneg k s t i)]
    have h2 : ∫ b : BGW.RandomMaps.LabelBridge (k i),
          (bridgeStep k s t i b) ^ (2 * (j / 2) + 2) ∂P ≤
        bridgeConst (j / 2 + 1) * Real.sqrt (dLoop k s t i) ^ (2 * (j / 2) + 2) := by
      rw [hsqrt2, hpow2]
      simpa [P, dLoop] using
        (integral_bridgeStep_pow_le k s t i (Cq := bridgeConst (j / 2 + 1))
          (bridgeConst_bound (j / 2 + 1)))
    have hodd := odd_moment_bound
      (Y := fun b : BGW.RandomMaps.LabelBridge (k i) => bridgeStep k s t i b)
      (D := dLoop k s t i) (A := bridgeConst (j / 2)) (Bc := bridgeConst (j / 2 + 1))
      (dLoop_nonneg k s t i) (bridgeStep_eq_zero_of_dLoop_eq_zero k s t i) hYint
      (j / 2) h1 h2
    have hleft : ∫ ω, (bridgeStep k s t i (ω i)) ^ j ∂bridgePiMeasure k =
        ∫ b : BGW.RandomMaps.LabelBridge (k i), (bridgeStep k s t i b) ^ j ∂P := by
      rw [bridgePiMeasure]
      have h := integral_infinitePi_eval
        (fun i => (ProbabilityTheory.uniformOn Set.univ :
          Measure (BGW.RandomMaps.LabelBridge (k i)))) i
        (Measurable.of_discrete (f := fun b => (bridgeStep k s t i b) ^ j))
      simpa [P] using h
    have hC' : momentC (2 * (j / 2) + 1) =
        (bridgeConst (j / 2) + bridgeConst (j / 2 + 1)) / 2 := by
      unfold momentC
      have h0 : 2 * (j / 2) + 1 ≠ 0 := by omega
      have h1' : 2 * (j / 2) + 1 ≠ 1 := by omega
      have hmod : ¬ (2 * (j / 2) + 1) % 2 = 0 := by omega
      have hdiv : (2 * (j / 2) + 1) / 2 = j / 2 := by omega
      rw [ite_eq_right h0, ite_eq_right h1', ite_eq_right hmod, hdiv]
    rw [hleft, hj_eq, hC']
    exact hodd

private lemma iIndepFun_stepX (k : ℕ → ℕ) (s t : ℕ) :
    ProbabilityTheory.iIndepFun (fun i ω => bridgeStep k s t i (ω i)) (bridgePiMeasure k) := by
  unfold bridgePiMeasure
  exact ProbabilityTheory.iIndepFun_infinitePi
    (fun i => Measurable.of_discrete (f := bridgeStep k s t i))

private lemma measurable_stepX (k : ℕ → ℕ) (s t i : ℕ) :
    Measurable (fun ω : ∀ j, BGW.RandomMaps.LabelBridge (k j) => bridgeStep k s t i (ω i)) :=
  (Measurable.of_discrete (f := bridgeStep k s t i)).comp (measurable_pi_apply i)

private lemma abs_bridgeStep_le (k : ℕ → ℕ) (s t i : ℕ)
    (b : BGW.RandomMaps.LabelBridge (k i)) :
    |bridgeStep k s t i b| ≤ 2 * (k i : ℝ) := by
  let a : Fin (k i + 1) := ⟨k i - wordResidual k i t, by
    have h := wordResidual_le k i t
    omega⟩
  let c : Fin (k i + 1) := ⟨k i - wordResidual k i s, by
    have h := wordResidual_le k i s
    omega⟩
  have ha : |(b.value a : ℝ)| ≤ (k i : ℝ) := by
    exact_mod_cast abs_labelBridge_value_le b a
  have hc : |(b.value c : ℝ)| ≤ (k i : ℝ) := by
    exact_mod_cast abs_labelBridge_value_le b c
  have htri : |(b.value a : ℝ) - (b.value c : ℝ)| ≤
      |(b.value a : ℝ)| + |(b.value c : ℝ)| := by
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (b.value a : ℝ), le_abs_self (b.value c : ℝ)]
    · linarith [le_abs_self (b.value a : ℝ), neg_abs_le (b.value c : ℝ)]
  have hbridge : bridgeStep k s t i b = (b.value a : ℝ) - (b.value c : ℝ) := rfl
  rw [hbridge]
  linarith

private lemma integrable_stepX_pow (k : ℕ → ℕ) (s t i m : ℕ) :
    Integrable (fun ω : ∀ j, BGW.RandomMaps.LabelBridge (k j) =>
      (bridgeStep k s t i (ω i)) ^ m) (bridgePiMeasure k) := by
  have hmeas : AEStronglyMeasurable
      (fun ω : ∀ j, BGW.RandomMaps.LabelBridge (k j) =>
        (bridgeStep k s t i (ω i)) ^ m) (bridgePiMeasure k) :=
    ((measurable_stepX k s t i).pow_const m).aestronglyMeasurable
  have hbd : ∀ ω : ∀ j, BGW.RandomMaps.LabelBridge (k j),
      ‖(bridgeStep k s t i (ω i)) ^ m‖ ≤ (2 * (k i : ℝ)) ^ m := by
    intro ω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_bridgeStep_le k s t i (ω i)) m
  exact (memLp_one_iff_integrable).mp
    (MemLp.of_bound hmeas _ (Filter.Eventually.of_forall hbd))

private lemma integrable_sum_stepX_pow (k : ℕ → ℕ) (s t n m : ℕ) :
    Integrable (fun ω : ∀ j, BGW.RandomMaps.LabelBridge (k j) =>
      (∑ i ∈ Finset.range n, bridgeStep k s t i (ω i)) ^ m) (bridgePiMeasure k) := by
  have hsum_meas : Measurable (fun ω : ∀ j, BGW.RandomMaps.LabelBridge (k j) =>
      ∑ i ∈ Finset.range n, bridgeStep k s t i (ω i)) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_stepX k s t i
  have hmeas : AEStronglyMeasurable
      (fun ω : ∀ j, BGW.RandomMaps.LabelBridge (k j) =>
        (∑ i ∈ Finset.range n, bridgeStep k s t i (ω i)) ^ m) (bridgePiMeasure k) :=
    (hsum_meas.pow_const m).aestronglyMeasurable
  have hbd : ∀ ω : ∀ j, BGW.RandomMaps.LabelBridge (k j),
      ‖(∑ i ∈ Finset.range n, bridgeStep k s t i (ω i)) ^ m‖ ≤
        (∑ i ∈ Finset.range n, 2 * (k i : ℝ)) ^ m := by
    intro ω
    rw [Real.norm_eq_abs, abs_pow]
    have hsum_abs : |∑ i ∈ Finset.range n, bridgeStep k s t i (ω i)| ≤
        ∑ i ∈ Finset.range n, 2 * (k i : ℝ) := by
      calc
        |∑ i ∈ Finset.range n, bridgeStep k s t i (ω i)|
            ≤ ∑ i ∈ Finset.range n, |bridgeStep k s t i (ω i)| :=
                Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range n, 2 * (k i : ℝ) :=
                Finset.sum_le_sum fun i _ => abs_bridgeStep_le k s t i (ω i)
    have hbase : 0 ≤ ∑ i ∈ Finset.range n, 2 * (k i : ℝ) :=
      Finset.sum_nonneg fun i _ => by positivity
    exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs m
  exact (memLp_one_iff_integrable).mp
    (MemLp.of_bound hmeas _ (Filter.Eventually.of_forall hbd))

private theorem integral_sum_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i, Measurable (X i))
    (hindep : ProbabilityTheory.iIndepFun X μ)
    (hcent : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hInt : ∀ i, Integrable (X i) μ)
    (hIntSq : ∀ i, Integrable (fun ω => (X i ω) ^ 2) μ)
    (hIntSqSum : ∀ n, Integrable (fun ω => (∑ i ∈ Finset.range n, X i ω) ^ 2) μ) :
    ∀ n, ∫ ω, (∑ i ∈ Finset.range n, X i ω) ^ 2 ∂μ =
      ∑ i ∈ Finset.range n, ∫ ω, (X i ω) ^ 2 ∂μ := by
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, X i ω
    let x : Ω → ℝ := X n
    have hS_meas : Measurable S := Finset.measurable_fun_sum _ fun i _ => hmeas i
    have hx_meas : Measurable x := hmeas n
    have hIntS : Integrable S μ := by
      simpa [S] using integrable_finsetSum (Finset.range n) (fun i _ => hInt i)
    have hIntx : Integrable x μ := by simpa [x] using hInt n
    have hIntSqS : Integrable (fun ω => (S ω) ^ 2) μ := by
      simpa [S] using hIntSqSum n
    have hIntSqx : Integrable (fun ω => (x ω) ^ 2) μ := by
      simpa [x] using hIntSq n
    have hSx_indep : ProbabilityTheory.IndepFun S x μ := by
      simpa [S, x] using indepFun_sum_range_succ hindep hmeas n
    have hIntSx : Integrable (fun ω => S ω * x ω) μ :=
      hSx_indep.integrable_mul hIntS hIntx
    have hInt2Sx : Integrable (fun ω => 2 * (S ω * x ω)) μ := hIntSx.const_mul 2
    have hScenter : ∫ ω, S ω ∂μ = 0 := by
      dsimp [S]
      rw [MeasureTheory.integral_finsetSum _ (fun i _ => hInt i)]
      simp [hcent]
    have hxcenter : ∫ ω, x ω ∂μ = 0 := by simpa [x] using hcent n
    have hfactor : ∫ ω, S ω * x ω ∂μ =
        (∫ ω, S ω ∂μ) * (∫ ω, x ω ∂μ) :=
      hSx_indep.integral_fun_mul_eq_mul_integral hS_meas.aestronglyMeasurable
        hx_meas.aestronglyMeasurable
    have hfun : (fun ω => (S ω + x ω) ^ 2) =
        fun ω => (S ω) ^ 2 + (2 * (S ω * x ω) + (x ω) ^ 2) := by
      funext ω
      ring
    have hIntRest : Integrable (fun ω => 2 * (S ω * x ω) + (x ω) ^ 2) μ := by
      apply (hInt2Sx.add hIntSqx).congr
      apply Filter.Eventually.of_forall
      intro ω
      rfl
    have h_int_eq : ∫ ω, (S ω + x ω) ^ 2 ∂μ =
        ∫ ω, (S ω) ^ 2 ∂μ + ∫ ω, (x ω) ^ 2 ∂μ := by
      rw [hfun]
      rw [MeasureTheory.integral_add hIntSqS hIntRest]
      rw [MeasureTheory.integral_add hInt2Sx hIntSqx]
      rw [MeasureTheory.integral_const_mul]
      rw [hfactor, hScenter, hxcenter]
      ring
    have hfun_succ : (fun ω => (S ω + x ω) ^ 2) =
        fun ω => (∑ i ∈ Finset.range (n + 1), X i ω) ^ 2 := by
      funext ω
      simp [S, x, Finset.sum_range_succ]
    have hsum_succ : ∫ ω, (S ω + x ω) ^ 2 ∂μ =
        ∫ ω, (∑ i ∈ Finset.range (n + 1), X i ω) ^ 2 ∂μ := by
      rw [hfun_succ]
    rw [← hsum_succ, h_int_eq, ih, Finset.sum_range_succ]

/-- The variance of the difference of the labels at two positions. -/
theorem integral_labelLaw_sub_sq (k : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    ∫ z, ((z t : ℝ) - z s) ^ 2 ∂labelLaw k = 2 * wordLabelVar k s t := by
  have hzt : Measurable fun z : ℕ → ℤ => (z t : ℝ) :=
    (Measurable.of_discrete (f := fun x : ℤ => (x : ℝ))).comp (measurable_pi_apply t)
  have hzs : Measurable fun z : ℕ → ℤ => (z s : ℝ) :=
    (Measurable.of_discrete (f := fun x : ℤ => (x : ℝ))).comp (measurable_pi_apply s)
  have hmeas_f : Measurable fun z : ℕ → ℤ => ((z t : ℝ) - z s) ^ 2 :=
    (hzt.sub hzs).pow_const 2
  rw [integral_labelLaw k hmeas_f]
  rw [show Measure.infinitePi (fun i => (ProbabilityTheory.uniformOn Set.univ :
      Measure (BGW.RandomMaps.LabelBridge (k i)))) = bridgePiMeasure k from rfl]
  have hfun : (fun β : ∀ i, BGW.RandomMaps.LabelBridge (k i) =>
      (((fun b => wordLabel k β b) t : ℝ) - ((fun b => wordLabel k β b) s : ℝ)) ^ 2) =
      fun β => (∑ i ∈ Finset.range t, bridgeStep k s t i (β i)) ^ 2 := by
    funext β
    change ((wordLabel k β t : ℝ) - (wordLabel k β s : ℝ)) ^ 2 = _
    rw [wordLabel_sub_eq_sum_bridgeStep k β hst]
  rw [hfun]
  have hsum : ∫ β, (∑ i ∈ Finset.range t, bridgeStep k s t i (β i)) ^ 2
        ∂bridgePiMeasure k =
      ∑ i ∈ Finset.range t, ∫ β, (bridgeStep k s t i (β i)) ^ 2 ∂bridgePiMeasure k :=
    integral_sum_sq (μ := bridgePiMeasure k)
      (X := fun i β => bridgeStep k s t i (β i))
      (measurable_stepX k s t)
      (iIndepFun_stepX k s t)
      (integral_stepX_eq_zero k s t)
      (fun i => by simpa [pow_one] using integrable_stepX_pow k s t i 1)
      (fun i => integrable_stepX_pow k s t i 2)
      (fun n => integrable_sum_stepX_pow k s t n 2) t
  rw [hsum]
  calc
    (∑ i ∈ Finset.range t,
        ∫ β, (bridgeStep k s t i (β i)) ^ 2 ∂bridgePiMeasure k)
        = ∑ i ∈ Finset.range t,
            2 * residualGap k s t i * ((k i : ℝ) - residualGap k s t i) /
              ((k i : ℝ) + 1) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact integral_stepX_sq k s t i
    _ = 2 * wordLabelVar k s t := by
          unfold wordLabelVar
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring

/-- The even moments of the difference of the labels at two positions are bounded by the powers of their
distance in the looptree. -/
theorem exists_integral_labelLaw_sub_pow_le (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ → ℕ) {s t : ℕ}, s ≤ t →
      ∫ z, ((z t : ℝ) - z s) ^ (2 * p) ∂labelLaw k ≤ C * wordLoopDist k s t ^ p := by
  let C0 : ℝ := max 1 (momentConst momentC (2 * p))
  refine ⟨C0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro k s t hst
  have hzt : Measurable fun z : ℕ → ℤ => (z t : ℝ) :=
    (Measurable.of_discrete (f := fun x : ℤ => (x : ℝ))).comp (measurable_pi_apply t)
  have hzs : Measurable fun z : ℕ → ℤ => (z s : ℝ) :=
    (Measurable.of_discrete (f := fun x : ℤ => (x : ℝ))).comp (measurable_pi_apply s)
  have hmeas_f : Measurable fun z : ℕ → ℤ => ((z t : ℝ) - z s) ^ (2 * p) :=
    (hzt.sub hzs).pow_const (2 * p)
  rw [integral_labelLaw k hmeas_f]
  rw [show Measure.infinitePi (fun i => (ProbabilityTheory.uniformOn Set.univ :
      Measure (BGW.RandomMaps.LabelBridge (k i)))) = bridgePiMeasure k from rfl]
  have hfun : (fun β : ∀ i, BGW.RandomMaps.LabelBridge (k i) =>
      (((fun b => wordLabel k β b) t : ℝ) - ((fun b => wordLabel k β b) s : ℝ)) ^ (2 * p)) =
      fun β => (∑ i ∈ Finset.range t, bridgeStep k s t i (β i)) ^ (2 * p) := by
    funext β
    change ((wordLabel k β t : ℝ) - (wordLabel k β s : ℝ)) ^ (2 * p) = _
    rw [wordLabel_sub_eq_sum_bridgeStep k β hst]
  rw [hfun]
  have hmoment := moment_sum_bound
    (μ := bridgePiMeasure k)
    (X := fun i β => bridgeStep k s t i (β i))
    (d := dLoop k s t)
    (C := momentC)
    (A := momentConst momentC)
    (p := p)
    (measurable_stepX k s t)
    (iIndepFun_stepX k s t)
    (integral_stepX_eq_zero k s t)
    (dLoop_nonneg k s t)
    (fun i hi ω => bridgeStep_eq_zero_of_dLoop_eq_zero k s t i hi (ω i))
    (fun n m => integrable_sum_stepX_pow k s t n m)
    (fun i m => integrable_stepX_pow k s t i m)
    (momentConst_zero momentC)
    (momentConst_one momentC)
    (momentConst_nonneg momentC momentC_nonneg)
    (fun r hr => momentConst_odd momentC hr)
    (fun q hq => by
      rw [momentConst_even momentC hq]
      exact evenMomentConst_eq_sum momentC hq)
    momentC_nonneg
    (fun i j hj2 hj => integral_stepX_pow_le k s t i j hj2)
    t (2 * p) le_rfl
  have hsum_eq : (∑ i ∈ Finset.range t, dLoop k s t i) = wordLoopDist k s t := by
    unfold wordLoopDist dLoop
    rfl
  rw [hsum_eq] at hmoment
  have hDnonneg : 0 ≤ wordLoopDist k s t := by
    rw [← hsum_eq]
    exact Finset.sum_nonneg fun i _ => dLoop_nonneg k s t i
  have hnonneg_int : 0 ≤ ∫ β, (∑ i ∈ Finset.range t, bridgeStep k s t i (β i)) ^ (2 * p)
      ∂bridgePiMeasure k := by
    apply MeasureTheory.integral_nonneg
    intro β
    change 0 ≤ (∑ i ∈ Finset.range t, bridgeStep k s t i (β i)) ^ (2 * p)
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) p
  have hsqrt_pow : Real.sqrt (wordLoopDist k s t) ^ (2 * p) =
      wordLoopDist k s t ^ p := by
    rw [pow_mul, Real.sq_sqrt hDnonneg]
  calc
    ∫ β, (∑ i ∈ Finset.range t, bridgeStep k s t i (β i)) ^ (2 * p)
        ∂bridgePiMeasure k
        = |∫ β, (∑ i ∈ Finset.range t, bridgeStep k s t i (β i)) ^ (2 * p)
            ∂bridgePiMeasure k| := (abs_of_nonneg hnonneg_int).symm
    _ ≤ momentConst momentC (2 * p) * Real.sqrt (wordLoopDist k s t) ^ (2 * p) := hmoment
    _ = momentConst momentC (2 * p) * wordLoopDist k s t ^ p := by rw [hsqrt_pow]
    _ ≤ C0 * wordLoopDist k s t ^ p := by
          apply mul_le_mul_of_nonneg_right
          · dsimp [C0]
            exact le_max_right 1 _
          · exact pow_nonneg hDnonneg p

end LevyMaps
