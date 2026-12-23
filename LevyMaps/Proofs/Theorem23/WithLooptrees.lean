module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Proofs.Theorem23.JointLimits
public import LevyMaps.Proofs.Theorem21.LooptreeLimit
public import LevyMaps.Proofs.Theorem12.MapCodeLaw
public import LevyMaps.Proofs.Theorem12.BridgeClock
public import LevyMaps.Proofs.Theorem21.GoodLabellings
public import LevyMaps.Proofs.Theorem12.LabelEstimates
public import LevyMaps.Proofs.Theorem12.RotatedPaths
public import LevyMaps.Statements.Theorem12
public import LevyMaps.Proofs.Theorem12.CodingSteps
public import LevyMaps.Proofs.Theorem12.MapCodeDist
public import BGW.Tree.Excursion
public import BGW.MetricMeasure.GHPSeparability
public import BGW.MetricMeasure.GHPCompleteness
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Deterministic
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Joint convergence of the maps and the looptrees
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical



private lemma mapLimit_finRotate_val {n : ℕ} (i : Fin n) :
    ((finRotate n i : Fin n) : ℕ) = ((i : ℕ) + 1) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    rcases i with ⟨k, hk⟩
    by_cases h : k < n
    · rw [finRotate_of_lt h]
      exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ h)).symm
    · have hk' : k = n := by omega
      have hi : (⟨k, hk⟩ : Fin (n + 1)) = Fin.last n := by
        apply Fin.ext; simp [Fin.last, hk']
      rw [hi, finRotate_last]
      simp [Fin.last]

private lemma mapLimit_finRotate_pow_val (n m : ℕ) (i : Fin n) :
    ((finRotate n ^ m) i : ℕ) = ((i : ℕ) + m) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, mapLimit_finRotate_val, ih]
      rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma mapLimit_rotate_ofFn_sub_one {M : ℕ} (x : Fin M → ℕ) (p : Equiv.Perm (Fin M))
    (m : ℕ) :
    (List.ofFn fun i : Fin M => (x (p i) : ℤ) - 1).rotate m =
      List.ofFn fun i : Fin M =>
        (arrangedWord x (rotatePerm p m) i : ℤ) - 1 := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    rw [List.getElem_rotate]
    simp only [List.length_ofFn, List.getElem_ofFn]
    have hkM : k < M := by simpa using hk'
    have hM : 0 < M := by omega
    have hfin : ((finRotate M ^ m) ⟨k, hkM⟩ : Fin M) =
        ⟨(k + m) % M, Nat.mod_lt _ hM⟩ := by
      apply Fin.ext
      simp only [mapLimit_finRotate_pow_val]
    simp only [rotatePerm, Equiv.Perm.mul_apply, hfin, arrangedWord, hkM, dite_eq_left]

private lemma wordWalk_succ_add (s : ℕ → ℕ) (i : ℕ) :
    wordWalk s (i + 1) = wordWalk s i + ((s i : ℤ) - 1) := by
  unfold wordWalk
  rw [Finset.sum_range_succ]

private lemma sum_fin_filter_lt_eq_sum_range_int {m k : ℕ} (hk : k ≤ m) (F : ℕ → ℤ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), F i) =
      ∑ j ∈ Finset.range k, F j := by
  classical
  calc
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), F i)
        = ∑ j ∈ Finset.range m,
            if hj : j < m then (if j < k then F j else 0) else 0 := by
          rw [Finset.sum_filter]
          rw [Finset.sum_fin_eq_sum_range (fun i : Fin m =>
            if (i : ℕ) < k then F i else 0)]
    _ = ∑ j ∈ Finset.range k, F j := by
          have hEq : (∑ j ∈ Finset.range k, F j) =
              ∑ j ∈ Finset.range k,
                if hj : j < m then (if j < k then F j else 0) else 0 := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjk : j < k := Finset.mem_range.mp hj
            have hjm : j < m := lt_of_lt_of_le hjk hk
            simp [hjm, hjk]
          rw [hEq]
          symm
          apply Finset.sum_subset (Finset.range_subset_range.mpr hk)
          intro j hjrange hjnot
          have hjm : j < m := Finset.mem_range.mp hjrange
          have hjk : ¬ j < k := by
            intro h
            exact hjnot (Finset.mem_range.mpr h)
          simp [hjm, hjk]

private lemma bridgePath_arrangedWord_apply {n : ℕ} (r : ℝ)
    (ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) (t : Set.Icc (0 : ℝ) 1) :
    bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1) t =
      (wordWalk (arrangedWord ω.1 ω.2) ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r := by
  let k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hk : k ≤ n := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hle : (n : ℝ) * (t : ℝ) ≤ n := by
      calc
        (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left t.2.2 hn0
        _ = n := mul_one _
    have hfloor := Nat.floor_mono hle
    simpa [k] using hfloor
  have hInt :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < k),
        ((arrangedWord ω.1 ω.2 i : ℤ) - 1)) =
        wordWalk (arrangedWord ω.1 ω.2) k := by
    rw [wordWalk]
    exact sum_fin_filter_lt_eq_sum_range_int (m := n + 1) (Nat.le_succ_of_le hk) (fun j =>
      ((arrangedWord ω.1 ω.2 j : ℤ) - 1))
  change ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < k),
      ((arrangedWord ω.1 ω.2 i : ℤ) - 1) : ℤ) : ℝ) / r =
    (wordWalk (arrangedWord ω.1 ω.2) k : ℝ) / r
  rw [hInt]


private noncomputable def bridgeClockReal (n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ ((n : ℝ) - 1) / (n : ℝ) then
    (n : ℝ) / ((n : ℝ) + 1) * t
  else
    (2 * (n : ℝ) * t - ((n : ℝ) - 1)) / ((n : ℝ) + 1)

private lemma bridgeClockReal_mem_Icc {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bridgeClockReal n t ∧ bridgeClockReal n t ≤ 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold bridgeClockReal
  by_cases h : t ≤ ((n : ℝ) - 1) / (n : ℝ)
  · rw [ite_eq_left h]
    constructor
    · positivity
    · have hcoef : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hden]
        linarith
      calc
        (n : ℝ) / ((n : ℝ) + 1) * t
            ≤ (n : ℝ) / ((n : ℝ) + 1) * 1 :=
              mul_le_mul_of_nonneg_left ht1 (by positivity)
        _ ≤ 1 := by simpa using hcoef
  · rw [ite_eq_right h]
    have hgt : ((n : ℝ) - 1) / (n : ℝ) < t := lt_of_not_ge h
    constructor
    · apply div_nonneg _ hden.le
      have hmul := mul_lt_mul_of_pos_left hgt hnR
      have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
        field_simp [hnR.ne']
      rw [hc] at hmul
      have hnonneg : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      nlinarith
    · rw [div_le_one hden]
      have hnum : 2 * (n : ℝ) * t - ((n : ℝ) - 1) ≤ (n : ℝ) + 1 := by
        have hmul := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 2 * (n : ℝ))
        nlinarith
      exact hnum

private lemma bridgeClockReal_strictMono {n : ℕ} (hn : 0 < n) :
    StrictMono (bridgeClockReal n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  intro s t hst
  unfold bridgeClockReal
  by_cases hs : s ≤ ((n : ℝ) - 1) / (n : ℝ)
  · by_cases ht : t ≤ ((n : ℝ) - 1) / (n : ℝ)
    · rw [ite_eq_left hs, ite_eq_left ht]
      exact mul_lt_mul_of_pos_left hst (by positivity)
    · rw [ite_eq_left hs, ite_eq_right ht]
      have hs_le : (n : ℝ) / ((n : ℝ) + 1) * s ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
        calc
          (n : ℝ) / ((n : ℝ) + 1) * s
              ≤ (n : ℝ) / ((n : ℝ) + 1) * (((n : ℝ) - 1) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hs (by positivity)
          _ = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
                field_simp [hnR.ne']
      have ht_gt : ((n : ℝ) - 1) / ((n : ℝ) + 1) <
          (2 * (n : ℝ) * t - ((n : ℝ) - 1)) / ((n : ℝ) + 1) := by
        apply div_lt_div_of_pos_right _ hden
        have htgt : ((n : ℝ) - 1) / (n : ℝ) < t := lt_of_not_ge ht
        have hmul := mul_lt_mul_of_pos_left htgt hnR
        have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
          field_simp [hnR.ne']
        rw [hc] at hmul
        nlinarith
      exact lt_of_le_of_lt hs_le ht_gt
  · have ht : ¬ t ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      intro htt
      exact hs (le_trans hst.le htt)
    rw [ite_eq_right hs, ite_eq_right ht]
    apply div_lt_div_of_pos_right _ hden
    have := mul_lt_mul_of_pos_left hst (by positivity : 0 < 2 * (n : ℝ))
    nlinarith

private lemma bridgeClockReal_surj {n : ℕ} (hn : 0 < n) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, bridgeClockReal n t = y := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  intro y hy
  by_cases hyc : y ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1)
  · refine ⟨((n : ℝ) + 1) / (n : ℝ) * y, ?_, ?_⟩
    · constructor
      · exact mul_nonneg (by positivity) hy.1
      · have ht_le : ((n : ℝ) + 1) / (n : ℝ) * y ≤ ((n : ℝ) - 1) / (n : ℝ) := by
          calc
            ((n : ℝ) + 1) / (n : ℝ) * y
                ≤ ((n : ℝ) + 1) / (n : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left hyc (by positivity)
            _ = ((n : ℝ) - 1) / (n : ℝ) := by
                  field_simp [hnR.ne']
        have hle1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hnR]
          linarith
        exact ht_le.trans hle1
    · unfold bridgeClockReal
      have ht_le : ((n : ℝ) + 1) / (n : ℝ) * y ≤ ((n : ℝ) - 1) / (n : ℝ) := by
        calc
          ((n : ℝ) + 1) / (n : ℝ) * y
              ≤ ((n : ℝ) + 1) / (n : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hyc (by positivity)
          _ = ((n : ℝ) - 1) / (n : ℝ) := by
                field_simp [hnR.ne']
      rw [ite_eq_left ht_le]
      field_simp [hnR.ne']
  · have hyc' : ((n : ℝ) - 1) / ((n : ℝ) + 1) < y := lt_of_not_ge hyc
    let t : ℝ := (((n : ℝ) + 1) * y + ((n : ℝ) - 1)) / (2 * (n : ℝ))
    have hnum_nonneg : 0 ≤ ((n : ℝ) + 1) * y + ((n : ℝ) - 1) := by
      have hnm1 : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact add_nonneg (mul_nonneg (by positivity) hy.1) hnm1
    have ht0 : 0 ≤ t := div_nonneg hnum_nonneg (by positivity)
    have ht1 : t ≤ 1 := by
      rw [div_le_one (by positivity : 0 < 2 * (n : ℝ))]
      have hy1 := mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ (n : ℝ) + 1)
      nlinarith
    have ht_gt_thr : ((n : ℝ) - 1) / (n : ℝ) < t := by
      have hnum : 0 < ((n : ℝ) + 1) * y - ((n : ℝ) - 1) := by
        have hmul := mul_lt_mul_of_pos_left hyc' hden
        have hc : ((n : ℝ) + 1) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) = (n : ℝ) - 1 := by
          field_simp [hden.ne']
        rw [hc] at hmul
        linarith
      have hdiff : t - ((n : ℝ) - 1) / (n : ℝ) =
          (((n : ℝ) + 1) * y - ((n : ℝ) - 1)) / (2 * (n : ℝ)) := by
        dsimp [t]
        field_simp [hnR.ne']
        ring
      have hpos : 0 < (((n : ℝ) + 1) * y - ((n : ℝ) - 1)) / (2 * (n : ℝ)) :=
        div_pos hnum (by positivity)
      linarith
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    unfold bridgeClockReal
    rw [ite_eq_right (not_le.mpr ht_gt_thr)]
    dsimp [t]
    field_simp [hnR.ne', hden.ne']
    ring

private noncomputable def bridgeClock (n : ℕ) (hn : 0 < n) : TimeChange (1 : ℝ) :=
  let φ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨bridgeClockReal n (t : ℝ),
      bridgeClockReal_mem_Icc hn t.2.1 t.2.2⟩
  StrictMono.orderIsoOfSurjective φ
    (fun s t hst => bridgeClockReal_strictMono hn hst)
    (by
      intro y
      obtain ⟨t, ht, hval⟩ := bridgeClockReal_surj hn (y : ℝ) y.2
      exact ⟨⟨t, ht⟩, Subtype.ext hval⟩)

private lemma bridgeClock_apply_of_le {n : ℕ} (hn : 0 < n) {t : Set.Icc (0 : ℝ) 1}
    (h : (t : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ)) :
    ((bridgeClock n hn t : Set.Icc (0 : ℝ) 1) : ℝ) =
      (n : ℝ) / ((n : ℝ) + 1) * (t : ℝ) := by
  change bridgeClockReal n (t : ℝ) = _
  unfold bridgeClockReal
  rw [ite_eq_left h]

private lemma bridgeClock_apply_of_gt {n : ℕ} (hn : 0 < n) {t : Set.Icc (0 : ℝ) 1}
    (h : ((n : ℝ) - 1) / (n : ℝ) < (t : ℝ)) :
    ((bridgeClock n hn t : Set.Icc (0 : ℝ) 1) : ℝ) =
      (2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1)) / ((n : ℝ) + 1) := by
  change bridgeClockReal n (t : ℝ) = _
  unfold bridgeClockReal
  rw [ite_eq_right (not_le.mpr h)]

private lemma bridgeClock_abs_sub_le {n : ℕ} (hn : 0 < n) (t : Set.Icc (0 : ℝ) 1) :
    |(((bridgeClock n hn t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ))| ≤
      2 / ((n : ℝ) + 1) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases h : (t : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ)
  · rw [bridgeClock_apply_of_le hn h]
    have hval : (n : ℝ) / ((n : ℝ) + 1) * (t : ℝ) - (t : ℝ) =
        -((t : ℝ) / ((n : ℝ) + 1)) := by
      field_simp [hden.ne']
      ring
    rw [hval, abs_neg, abs_of_nonneg (div_nonneg t.2.1 hden.le)]
    have hle : (t : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right t.2.2 hden.le
    have hle2 : 1 / ((n : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) := by
      gcongr
      norm_num
    linarith
  · have hgt : ((n : ℝ) - 1) / (n : ℝ) < (t : ℝ) := lt_of_not_ge h
    rw [bridgeClock_apply_of_gt hn hgt]
    have hval : (2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1)) / ((n : ℝ) + 1) - (t : ℝ) =
        -((((n : ℝ) - 1) * (1 - (t : ℝ))) / ((n : ℝ) + 1)) := by
      field_simp [hden.ne']
      ring
    rw [hval, abs_neg]
    have hnum_nonneg : 0 ≤ ((n : ℝ) - 1) * (1 - (t : ℝ)) := by
      have hnm1 : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact mul_nonneg hnm1 (by linarith [t.2.2])
    rw [abs_of_nonneg (div_nonneg hnum_nonneg hden.le)]
    apply div_le_div_of_nonneg_right _ hden.le
    have h1t : 1 - (t : ℝ) ≤ 1 / (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hgt hnR
      have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
        field_simp [hnR.ne']
      rw [hc] at hmul
      have hle : 1 - 1 / (n : ℝ) ≤ (t : ℝ) := by
        have hthr : ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
          field_simp [hnR.ne']
        exact (hthr ▸ hgt).le
      linarith
    have hprod : ((n : ℝ) - 1) * (1 - (t : ℝ)) ≤ 1 := by
      calc
        ((n : ℝ) - 1) * (1 - (t : ℝ)) ≤ (n : ℝ) * (1 - (t : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [t.2.2])
        _ ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left h1t hnR.le
        _ = 1 := by field_simp [hnR.ne']
    linarith

private lemma abs_wordWalk_sub_adjacent {n : ℕ} (hn : 0 < n) (s : ℕ → ℕ)
    {i j : ℕ} (hi1 : n - 1 ≤ i) (hi2 : i ≤ n)
    (hj1 : n - 1 ≤ j) (hj2 : j ≤ n + 1) :
    |(wordWalk s i : ℝ) - (wordWalk s j : ℝ)| ≤
      |(((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)| + |(((s n : ℤ) - 1 : ℤ) : ℝ)| := by
  have hWn : wordWalk s n = wordWalk s (n - 1) + ((s (n - 1) : ℤ) - 1) := by
    have h := wordWalk_succ_add s (n - 1)
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    simpa [hn1] using h
  have hWn1 : wordWalk s (n + 1) = wordWalk s n + ((s n : ℤ) - 1) :=
    wordWalk_succ_add s n
  let A : ℝ := (((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)
  let B : ℝ := (((s n : ℤ) - 1 : ℤ) : ℝ)
  have hcastWn : (wordWalk s n : ℝ) = (wordWalk s (n - 1) : ℝ) + A := by
    rw [hWn]
    push_cast
    simp [A]
  have hcastWn1 : (wordWalk s (n + 1) : ℝ) = (wordWalk s n : ℝ) + B := by
    rw [hWn1]
    push_cast
    simp [B]
  have hcastWn1' : (wordWalk s (n + 1) : ℝ) =
      (wordWalk s (n - 1) : ℝ) + A + B := by
    rw [hcastWn1, hcastWn]
  have hA : |A| ≤ |A| + |B| := le_add_of_nonneg_right (abs_nonneg B)
  have hB : |B| ≤ |A| + |B| := le_add_of_nonneg_left (abs_nonneg A)
  have hAB : |A + B| ≤ |A| + |B| := abs_add_le A B
  have hi_cases : i = n - 1 ∨ i = n := by omega
  have hj_cases : j = n - 1 ∨ j = n ∨ j = n + 1 := by omega
  rcases hi_cases with hi | hi <;> rcases hj_cases with hj | hj | hj
  · rw [hi, hj, sub_self, abs_zero]
    positivity
  · rw [hi, hj, hcastWn]
    rw [show (wordWalk s (n - 1) : ℝ) - ((wordWalk s (n - 1) : ℝ) + A) = -A by ring]
    rw [abs_neg]
    exact hA
  · rw [hi, hj, hcastWn1']
    rw [show (wordWalk s (n - 1) : ℝ) - ((wordWalk s (n - 1) : ℝ) + A + B) = -(A + B) by ring]
    rw [abs_neg]
    exact hAB
  · rw [hi, hj, hcastWn]
    rw [show (wordWalk s (n - 1) : ℝ) + A - (wordWalk s (n - 1) : ℝ) = A by ring]
    exact hA
  · rw [hi, hj, hcastWn]
    rw [show (wordWalk s (n - 1) : ℝ) + A - ((wordWalk s (n - 1) : ℝ) + A) = 0 by ring,
      abs_zero]
    positivity
  · rw [hi, hj, hcastWn1, hcastWn]
    rw [show (wordWalk s (n - 1) : ℝ) + A - ((wordWalk s (n - 1) : ℝ) + A + B) = -B by ring]
    rw [abs_neg]
    exact hB

private lemma dist_bridgePath_arrangedPath_le {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) :
    dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1))
      (arrangedPath r ω) ≤
      2 / ((n : ℝ) + 1) +
        (|(((arrangedWord ω.1 ω.2 (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
          |(((arrangedWord ω.1 ω.2 n : ℤ) - 1 : ℤ) : ℝ)|) / r := by
  let s : ℕ → ℕ := arrangedWord ω.1 ω.2
  let τ : TimeChange (1 : ℝ) := bridgeClock n hn
  have hdisp : (⨆ t : Set.Icc (0 : ℝ) 1,
      |((τ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|) ≤ 2 / ((n : ℝ) + 1) :=
    ciSup_le fun t => bridgeClock_abs_sub_le hn t
  have hpath : (⨆ t : Set.Icc (0 : ℝ) 1,
      dist (bridgePath n r (fun i : Fin (n + 1) => (s i : ℤ) - 1) t)
        (arrangedPath r ω (τ t))) ≤
      (|(((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
        |(((s n : ℤ) - 1 : ℤ) : ℝ)|) / r := by
    refine ciSup_le fun t => ?_
    let k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
    let k' : ℕ := ⌊((n + 1 : ℕ) : ℝ) * ((τ t : Set.Icc (0 : ℝ) 1) : ℝ)⌋₊
    have hBP : bridgePath n r (fun i : Fin (n + 1) => (s i : ℤ) - 1) t =
        (wordWalk s k : ℝ) / r := by
      have hb := bridgePath_arrangedWord_apply r ω t
      change bridgePath n r (fun i : Fin (n + 1) => (s i : ℤ) - 1) t = _
      simpa [s, k] using hb
    have hAP : arrangedPath r ω (τ t) = (wordWalk s k' : ℝ) / r := by
      change (wordWalk s ⌊((n + 1 : ℕ) : ℝ) * ((τ t : Set.Icc (0 : ℝ) 1) : ℝ)⌋₊ : ℝ) / r = _
      rfl
    have hdist_eq : dist ((wordWalk s k : ℝ) / r) ((wordWalk s k' : ℝ) / r) =
        |(wordWalk s k : ℝ) - (wordWalk s k' : ℝ)| / r := by
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hr]
    rw [hBP, hAP, hdist_eq]
    by_cases hle : (t : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ)
    · have hmul : ((n + 1 : ℕ) : ℝ) * ((τ t : Set.Icc (0 : ℝ) 1) : ℝ) =
          (n : ℝ) * (t : ℝ) := by
        rw [bridgeClock_apply_of_le hn hle]
        push_cast
        field_simp
      have hk'eq : k' = k := by
        dsimp [k', k]
        rw [hmul]
      rw [hk'eq, sub_self, abs_zero, zero_div]
      positivity
    · have hgt : ((n : ℝ) - 1) / (n : ℝ) < (t : ℝ) := lt_of_not_ge hle
      have hmul : ((n + 1 : ℕ) : ℝ) * ((τ t : Set.Icc (0 : ℝ) 1) : ℝ) =
          2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) := by
        rw [bridgeClock_apply_of_gt hn hgt]
        have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        push_cast
        field_simp [hden.ne']
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hk1 : n - 1 ≤ k := by
        rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n) t.2.1)]
        have hm := mul_lt_mul_of_pos_left hgt hnR
        have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
          field_simp [hnR.ne']
        rw [hc] at hm
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn]
          norm_num
        rw [hcast]
        exact hm.le
      have hk2 : k ≤ n := by
        have hle1 : (n : ℝ) * (t : ℝ) ≤ n := by
          calc
            (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n)
            _ = n := mul_one _
        have := Nat.floor_mono hle1
        simpa [k] using this
      have hk'1 : n - 1 ≤ k' := by
        have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have hm := mul_lt_mul_of_pos_left hgt hnR
        have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
          field_simp [hnR.ne']
        rw [hc] at hm
        have hu_gt : (n : ℝ) - 1 < 2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) := by
          nlinarith
        dsimp [k']
        rw [hmul, Nat.le_floor_iff (le_trans hn1 hu_gt.le)]
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn]
          norm_num
        rw [hcast]
        exact hu_gt.le
      have hk'2 : k' ≤ n + 1 := by
        have ht1' : 2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) ≤ ((n + 1 : ℕ) : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left t.2.2 (by positivity : 0 ≤ 2 * (n : ℝ))
          push_cast
          nlinarith
        have hu_le : 2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) ≤ ((n + 1 : ℕ) : ℝ) := ht1'
        have hfloor := Nat.floor_mono hu_le
        dsimp [k']
        rw [hmul]
        have hnat : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
          have hfloor_eq : ⌊(n : ℝ) + ((1 : ℕ) : ℝ)⌋₊ = ⌊(n : ℝ)⌋₊ + 1 :=
            Nat.floor_add_natCast (by positivity : (0 : ℝ) ≤ (n : ℝ)) 1
          simpa using hfloor_eq
        simpa [hnat] using hfloor
      have hnum := abs_wordWalk_sub_adjacent hn s hk1 hk2 hk'1 hk'2
      exact div_le_div_of_nonneg_right hnum hr.le
  have hA_nonneg : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
  have hB_nonneg : 0 ≤
      (|(((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
        |(((s n : ℤ) - 1 : ℤ) : ℝ)|) / r := by positivity
  have hdist : dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1))
      (arrangedPath r ω) ≤
      max (⨆ t : Set.Icc (0 : ℝ) 1, |((τ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|)
        (⨆ t : Set.Icc (0 : ℝ) 1,
          dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1) t)
            (arrangedPath r ω (τ t))) := by
    rw [dist_eq_j1Dist]
    exact j1Dist_le_timeChange_cost zero_le_one _ _ τ
  calc
    dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1))
        (arrangedPath r ω)
        ≤ max (⨆ t : Set.Icc (0 : ℝ) 1, |((τ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|)
            (⨆ t : Set.Icc (0 : ℝ) 1,
              dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1) t)
                (arrangedPath r ω (τ t))) := hdist
    _ ≤ 2 / ((n : ℝ) + 1) +
          (|(((arrangedWord ω.1 ω.2 (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
            |(((arrangedWord ω.1 ω.2 n : ℤ) - 1 : ℤ) : ℝ)|) / r := by
          apply max_le
          · exact hdisp.trans (le_add_of_nonneg_right hB_nonneg)
          · have hpath' : (⨆ t : Set.Icc (0 : ℝ) 1,
                dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1) t)
                  (arrangedPath r ω (τ t))) ≤
                (|(((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
                  |(((s n : ℤ) - 1 : ℤ) : ℝ)|) / r := hpath
            exact hpath'.trans (le_add_of_nonneg_left hA_nonneg)



private lemma isTreeExcursion_rotatedWord_steps {M : ℕ} (x : Fin M → ℕ)
    (p : Equiv.Perm (Fin M)) (hx : ∑ i, x i + 1 = M) :
    BGW.IsTreeExcursion
      (List.ofFn fun i : Fin M => (rotatedWord minIndex (x, p) i : ℤ) - 1) := by
  let X : List ℤ := BGW.stepWord fun i : Fin M => x (p i)
  have hX : X ∈ BGW.bridgeWords M := by
    apply (BGW.stepWord_mem_bridgeWords_iff (fun i : Fin M => x (p i))).mpr
    change (∑ i : Fin M, x (p i)) + 1 = M
    rw [Equiv.sum_comp p (fun i : Fin M => x i)]
    exact hx
  have his : BGW.IsTreeExcursion (X.rotate (vervaatIndex X)) :=
    BGW.Skorokhod.isTreeExcursion_rotate_vervaatIndex hX
  have hrot := mapLimit_rotate_ofFn_sub_one x p (vervaatIndex X)
  have his' : BGW.IsTreeExcursion
      (List.ofFn fun i : Fin M =>
        (arrangedWord x (rotatePerm p (vervaatIndex X)) i : ℤ) - 1) := by
    rw [← hrot]
    exact his
  simpa only [rotatedWord, minIndex, X, BGW.stepWord] using his'


private lemma dist_bridgePath_rotated_succ_le {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (x : Fin (n + 1) → ℕ) (p : Equiv.Perm (Fin (n + 1)))
    (hx : ∑ i, x i + 1 = n + 1) :
    dist (bridgePath n r (fun i : Fin (n + 1) =>
        (rotatedWord minIndex (x, p) i : ℤ) - 1))
      (wordPath (n + 1) r (rotatedWord minIndex (x, p))) ≤
      2 / ((n : ℝ) + 1) + 2 / r := by
  let q : Equiv.Perm (Fin (n + 1)) := rotatePerm p (minIndex x p)
  have harr : arrangedWord x q = rotatedWord minIndex (x, p) := rfl
  have htree : BGW.IsTreeExcursion
      (List.ofFn fun i : Fin (n + 1) => (rotatedWord minIndex (x, p) i : ℤ) - 1) :=
    isTreeExcursion_rotatedWord_steps x p hx
  have hbound := dist_bridgePath_arrangedPath_le hn hr (ω := (x, q))
  have hpath : arrangedPath r (x, q) = wordPath (n + 1) r (rotatedWord minIndex (x, p)) := by
    change wordPath (n + 1) r (arrangedWord x q) = _
    rw [harr]
  rw [harr, hpath] at hbound
  let L := List.ofFn fun i : Fin (n + 1) =>
    (rotatedWord minIndex (x, p) i : ℤ) - 1
  have hLlen : L.length = n + 1 := by simp [L]
  have htreeL : BGW.IsTreeExcursion L := by simpa [L] using htree
  have hltLast : n < L.length := by omega
  have hltPen : n - 1 < L.length := by omega
  have hsumLast := List.sum_take_succ L n hltLast
  have hsumPen := List.sum_take_succ L (n - 1) hltPen
  have htakeAll : L.take (n + 1) = L := List.take_of_length_le (by omega)
  rw [htakeAll] at hsumLast
  have htotal : L.sum = -1 := htreeL.2.1
  have hnonnegN : 0 ≤ (L.take n).sum := htreeL.2.2 n (by omega)
  have hnonnegPen : 0 ≤ (L.take (n - 1)).sum := htreeL.2.2 (n - 1) (by omega)
  have hlastGe : -1 ≤ L[n]'hltLast := htreeL.1 _ (List.getElem_mem hltLast)
  have hpenGe : -1 ≤ L[n - 1]'hltPen := htreeL.1 _ (List.getElem_mem hltPen)
  have hlastInt : L[n]'hltLast = -1 := by
    rw [hsumLast] at htotal
    omega
  have hprefixN : (L.take n).sum = 0 := by
    rw [hlastInt] at hsumLast
    omega
  have hpenLe : L[n - 1]'hltPen ≤ 1 := by
    have hsp := hsumPen
    have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hidx, hprefixN] at hsp
    omega
  have hlastAbs : |L[n]'hltLast| ≤ 1 := by
    rw [hlastInt]
    norm_num
  have hpenAbs : |L[n - 1]'hltPen| ≤ 1 := by
    exact abs_le.mpr ⟨by omega, hpenLe⟩
  have hlastVal : L[n]'hltLast =
      ((rotatedWord minIndex (x, p) n : ℤ) - 1) := by
    simp only [L, List.getElem_ofFn]
  have hpenVal : L[n - 1]'hltPen =
      ((rotatedWord minIndex (x, p) (n - 1) : ℤ) - 1) := by
    simp only [L, List.getElem_ofFn]
  have hlastReal : |(((rotatedWord minIndex (x, p) n : ℤ) - 1 : ℤ) : ℝ)| ≤ 1 := by
    rw [← hlastVal, ← Int.cast_abs]
    exact_mod_cast hlastAbs
  have hpenReal : |(((rotatedWord minIndex (x, p) (n - 1) : ℤ) - 1 : ℤ) : ℝ)| ≤ 1 := by
    rw [← hpenVal, ← Int.cast_abs]
    exact_mod_cast hpenAbs
  refine hbound.trans ?_
  have hnum : |(((rotatedWord minIndex (x, p) (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
      |(((rotatedWord minIndex (x, p) n : ℤ) - 1 : ℤ) : ℝ)| ≤ 2 := by
    linarith
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hnum hr.le)

private lemma tendsto_measure_dist_bridgePath_rotated_succ_zero
    {N : ℕ → ℕ} {ν : ∀ j, Measure (Fin (N j + 1) → ℕ)}
    [∀ j, IsProbabilityMeasure (ν j)] {r : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hrpos : ∀ j, 0 < r j) (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i = N j) :
    ∀ ε > 0, Tendsto
      (fun j => labelledWordLaw (ν j) minIndex
        {w | ε ≤ dist (bridgePath (N j) (r j) (fun i : Fin (N j + 1) =>
            (rotatedWord minIndex w.1 i : ℤ) - 1))
          (wordPath (N j + 1) (r j) (rotatedWord minIndex w.1))})
      atTop (𝓝 0) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_cases htop : η = ⊤
  · exact Eventually.of_forall fun j => by simp [htop]
  have hN1nat : Tendsto (fun j => N j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hN
  have hN1real : Tendsto (fun j : ℕ => ((N j + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN1nat
  have h1 : Tendsto (fun j : ℕ => 2 / ((N j + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hN1real
  have h2 : Tendsto (fun j : ℕ => 2 / r j) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hr
  have hsum_tendsto : Tendsto (fun j : ℕ =>
      2 / ((N j + 1 : ℕ) : ℝ) + 2 / r j) atTop (𝓝 0) := by
    simpa using h1.add h2
  have hbound_ev : ∀ᶠ j in atTop, 2 / ((N j + 1 : ℕ) : ℝ) + 2 / r j < ε :=
    hsum_tendsto.eventually (gt_mem_nhds hε)
  filter_upwards [hbound_ev, hN.eventually (eventually_gt_atTop 0)] with j hb hjpos
  have hgood_ae : ∀ᵐ w ∂labelledWordLaw (ν j) minIndex, ∑ i, w.1.1 i = N j := by
    have harr : ∀ᵐ ω ∂arrangedLaw (ν j), ∑ i, ω.1 i = N j := by
      dsimp [arrangedLaw]
      exact Measure.quasiMeasurePreserving_fst.ae (hsum j)
    have hmp : MeasurePreserving Prod.fst (labelledWordLaw (ν j) minIndex)
        (arrangedLaw (ν j)) := by
      refine ⟨measurable_fst, ?_⟩
      rw [labelledWordLaw]
      exact Measure.fst_compProd _ _
    exact hmp.quasiMeasurePreserving.ae harr
  have hbadmeas :
      labelledWordLaw (ν j) minIndex {w | ¬ (∑ i, w.1.1 i = N j)} = 0 :=
    ae_iff.mp hgood_ae
  let W := ((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)
  have hsub : {w : W | ε ≤ dist (bridgePath (N j) (r j) (fun i : Fin (N j + 1) =>
          (rotatedWord minIndex w.1 i : ℤ) - 1))
        (wordPath (N j + 1) (r j) (rotatedWord minIndex w.1))} ⊆
      {w : W | ¬ (∑ i, w.1.1 i = N j)} := by
    intro w hw hsumw
    have hx : ∑ i, w.1.1 i + 1 = N j + 1 := by omega
    have hboundw := dist_bridgePath_rotated_succ_le hjpos (hrpos j) w.1.1 w.1.2 hx
    have hb' : 2 / ((N j : ℝ) + 1) + 2 / r j < ε := by
      simpa [Nat.cast_add, Nat.cast_one] using hb
    have hlt : dist (bridgePath (N j) (r j) (fun i : Fin (N j + 1) =>
          (rotatedWord minIndex w.1 i : ℤ) - 1))
        (wordPath (N j + 1) (r j) (rotatedWord minIndex w.1)) < ε :=
      lt_of_le_of_lt hboundw hb' 
    exact not_lt_of_ge hw hlt
  have hzero : labelledWordLaw (ν j) minIndex
      {w : W | ε ≤ dist (bridgePath (N j) (r j) (fun i : Fin (N j + 1) =>
          (rotatedWord minIndex w.1 i : ℤ) - 1))
        (wordPath (N j + 1) (r j) (rotatedWord minIndex w.1))} = 0 :=
    measure_mono_null hsub hbadmeas
  rw [hzero]
  exact bot_le

private lemma tendstoInDistribution_of_tendsto_measure_dist
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} [l.IsCountablyGenerated]
    {X Y : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z μ Q)
    (hdist : ∀ ε > 0, Tendsto (fun i => μ i {ω | ε ≤ dist (Y i ω) (X i ω)}) l (𝓝 0))
    (hY : ∀ i, AEMeasurable (Y i) (μ i)) :
    TendstoInDistribution Y l Z μ Q := by
  have hZ : AEMeasurable Z Q := hXZ.aemeasurable_limit
  have hX : ∀ i, AEMeasurable (X i) (μ i) := hXZ.forall_aemeasurable
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  let x₀ : E := hE.some
  have hIntProb : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ] (a : ℝ),
      ∫ _ : E, a ∂ρ = a := by
    intro ρ _ a
    rw [integral_const]
    simp [Measure.real]
  refine ⟨hY, hZ, ?_⟩
  have hF_tendsto : ∀ (F : E → ℝ),
      (∃ C : ℝ, ∀ x y, dist (F x) (F y) ≤ C) →
      (∃ L : ℝ≥0, LipschitzWith L F) →
      Tendsto (fun i => ∫ x, F x ∂(μ i).map (Y i)) l
        (𝓝 (∫ x, F x ∂Q.map Z)) := by
    intro F hF_bounded hF_lip
    obtain ⟨C, hFC⟩ := hF_bounded
    obtain ⟨L, hFL⟩ := hF_lip
    let M : ℝ := max C 0
    have hM : 0 ≤ M := le_max_right _ _
    have hFb : ∀ x y, dist (F x) (F y) ≤ M := fun x y =>
      (hFC x y).trans (le_max_left _ _)
    have hF_cont : Continuous F := hFL.continuous
    obtain rfl | hL := eq_zero_or_pos L
    · have hconst : ∀ x, F x = F x₀ := by
        intro x
        have hle := hFL.dist_le_mul x x₀
        have hzero : dist (F x) (F x₀) = 0 := by
          apply le_antisymm _ dist_nonneg
          simpa using hle
        exact eq_of_dist_eq_zero hzero
      have hIY : ∀ i, ∫ x, F x ∂(μ i).map (Y i) = F x₀ := by
        intro i
        rw [show F = fun _ => F x₀ from funext hconst]
        exact hIntProb _ _
      have hIZ : ∫ x, F x ∂Q.map Z = F x₀ := by
        rw [show F = fun _ => F x₀ from funext hconst]
        exact hIntProb _ _
      simp_rw [hIY, hIZ]
      exact tendsto_const_nhds
    · let IY : ι → ℝ := fun i => ∫ x, F x ∂(μ i).map (Y i)
      let IX : ι → ℝ := fun i => ∫ x, F x ∂(μ i).map (X i)
      let IZ : ℝ := ∫ x, F x ∂Q.map Z
      have hIX_tendsto : Tendsto IX l (𝓝 IZ) := by
        have hx := (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := E)).mp hXZ.tendsto
        simpa [IX, IZ] using hx F ⟨C, hFC⟩ ⟨L, hFL⟩
      have hIY_tendsto : Tendsto IY l (𝓝 IZ) := by
        simp_rw [Metric.tendsto_nhds, Real.dist_eq]
        suffices ∀ ε > 0, ∀ᶠ i in l, |IY i - IZ| < (L : ℝ) * ε by
          intro ε hε
          have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
          convert! this (ε / (L : ℝ)) (by positivity)
          field_simp
        intro ε hε
        let δ : ℝ := ε / 2
        have hδ : 0 < δ := by dsimp [δ]; positivity
        have hDistReal : Tendsto
            (fun i => (μ i).real {ω | δ ≤ dist (Y i ω) (X i ω)}) l (𝓝 0) := by
          simpa only [Measure.real] using
            (ENNReal.tendsto_toReal_zero_iff
              (fun i => measure_ne_top (μ i) _)).mpr (hdist δ hδ)
        have hIXdiff : Tendsto (fun i => |IX i - IZ|) l (𝓝 0) := by
          simpa using (hIX_tendsto.sub_const IZ).abs
        have hRHS : Tendsto
            (fun i => (L : ℝ) * δ +
              M * (μ i).real {ω | δ ≤ dist (Y i ω) (X i ω)} + |IX i - IZ|)
            l (𝓝 ((L : ℝ) * δ)) := by
          have h := ((tendsto_const_nhds (x := (L : ℝ) * δ)).add
            (hDistReal.const_mul M)).add hIXdiff
          simpa using h
        have hlimlt : (L : ℝ) * δ < (L : ℝ) * ε := by
          have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
          have hδε : δ < ε := by dsimp [δ]; linarith
          exact mul_lt_mul_of_pos_left hδε hLpos
        have hlev := hRHS.eventually_lt_const hlimlt
        have hle (i) : |IY i - IZ| ≤
            (L : ℝ) * δ + M * (μ i).real {ω | δ ≤ dist (Y i ω) (X i ω)} +
              |IX i - IZ| := by
          have hstep : |IY i - IX i| ≤
              (L : ℝ) * δ + M * (μ i).real {ω | δ ≤ dist (Y i ω) (X i ω)} := by
            dsimp only [IY, IX]
            rw [integral_map (hY i) hF_cont.measurable.aestronglyMeasurable,
              integral_map (hX i) hF_cont.measurable.aestronglyMeasurable]
            let A : Set (Ω i) := {ω | δ ≤ dist (Y i ω) (X i ω)}
            have hIntY : Integrable (fun ω => F (Y i ω)) (μ i) := by
              refine Integrable.of_bound
                (hF_cont.measurable.comp_aemeasurable (hY i)).aestronglyMeasurable
                (‖F x₀‖ + M) (ae_of_all _ fun ω => ?_)
              have hb : |F (Y i ω) - F x₀| ≤ M := by
                simpa [Real.dist_eq] using hFb (Y i ω) x₀
              have htri := abs_add_le (F (Y i ω) - F x₀) (F x₀)
              have heq : (F (Y i ω) - F x₀) + F x₀ = F (Y i ω) := by ring
              rw [heq] at htri
              calc
                ‖F (Y i ω)‖ = |F (Y i ω)| := Real.norm_eq_abs _
                _ ≤ |F (Y i ω) - F x₀| + |F x₀| := htri
                _ ≤ M + |F x₀| := add_le_add hb le_rfl
                _ = ‖F x₀‖ + M := by rw [Real.norm_eq_abs]; ring
            have hIntX : Integrable (fun ω => F (X i ω)) (μ i) := by
              refine Integrable.of_bound
                (hF_cont.measurable.comp_aemeasurable (hX i)).aestronglyMeasurable
                (‖F x₀‖ + M) (ae_of_all _ fun ω => ?_)
              have hb : |F (X i ω) - F x₀| ≤ M := by
                simpa [Real.dist_eq] using hFb (X i ω) x₀
              have htri := abs_add_le (F (X i ω) - F x₀) (F x₀)
              have heq : (F (X i ω) - F x₀) + F x₀ = F (X i ω) := by ring
              rw [heq] at htri
              calc
                ‖F (X i ω)‖ = |F (X i ω)| := Real.norm_eq_abs _
                _ ≤ |F (X i ω) - F x₀| + |F x₀| := htri
                _ ≤ M + |F x₀| := add_le_add hb le_rfl
                _ = ‖F x₀‖ + M := by rw [Real.norm_eq_abs]; ring
            have hIntDiff : Integrable (fun ω => F (Y i ω) - F (X i ω)) (μ i) :=
              hIntY.sub hIntX
            have hdist_ae : AEMeasurable (fun ω => dist (Y i ω) (X i ω)) (μ i) :=
              (hY i).dist (hX i)
            have hA_null : NullMeasurableSet A (μ i) :=
              hdist_ae.nullMeasurableSet_preimage
                (measurableSet_le measurable_const measurable_id)
            have hpt : ∀ ω, ‖F (Y i ω) - F (X i ω)‖ ≤
                (L : ℝ) * δ + A.indicator (fun _ => M) ω := by
              intro ω
              by_cases hω : ω ∈ A
              · rw [Set.indicator_of_mem hω]
                have hnorm : ‖F (Y i ω) - F (X i ω)‖ =
                    dist (F (Y i ω)) (F (X i ω)) := by
                  rw [Real.norm_eq_abs, Real.dist_eq]
                rw [hnorm]
                have hnonneg : 0 ≤ (L : ℝ) * δ :=
                  mul_nonneg (by exact_mod_cast hL.le) hδ.le
                have hb := hFb (Y i ω) (X i ω)
                linarith
              · rw [Set.indicator_of_notMem hω, add_zero]
                have hlt : dist (Y i ω) (X i ω) < δ := lt_of_not_ge hω
                have hnorm : ‖F (Y i ω) - F (X i ω)‖ =
                    dist (F (Y i ω)) (F (X i ω)) := by
                  rw [Real.norm_eq_abs, Real.dist_eq]
                rw [hnorm]
                calc
                  dist (F (Y i ω)) (F (X i ω))
                      ≤ (L : ℝ) * dist (Y i ω) (X i ω) := hFL.dist_le_mul _ _
                  _ ≤ (L : ℝ) * δ :=
                        mul_le_mul_of_nonneg_left hlt.le (by exact_mod_cast hL.le)
            have hRHSInt : Integrable (fun ω =>
                (L : ℝ) * δ + A.indicator (fun _ => M) ω) (μ i) :=
              (integrable_const _).add ((integrable_const M).indicator₀ hA_null)
            have hrealuniv : (μ i).real Set.univ = 1 := by simp [Measure.real]
            calc
              |∫ ω, F (Y i ω) ∂μ i - ∫ ω, F (X i ω) ∂μ i|
                  = ‖∫ ω, (F (Y i ω) - F (X i ω)) ∂μ i‖ := by
                    rw [Real.norm_eq_abs, ← integral_sub hIntY hIntX]
              _ ≤ ∫ ω, ‖F (Y i ω) - F (X i ω)‖ ∂μ i :=
                    norm_integral_le_integral_norm _
              _ ≤ ∫ ω, ((L : ℝ) * δ + A.indicator (fun _ => M) ω) ∂μ i :=
                    integral_mono hIntDiff.norm hRHSInt hpt
              _ = (L : ℝ) * δ + M * (μ i).real A := by
                    rw [integral_add (integrable_const _)
                          ((integrable_const M).indicator₀ hA_null),
                      integral_const, integral_indicator₀ hA_null, setIntegral_const]
                    simp only [smul_eq_mul, hrealuniv, one_mul]
                    ring
          exact (abs_sub_le (IY i) (IX i) (IZ)).trans (add_le_add hstep le_rfl)
        filter_upwards [hlev] with i hi
        exact (hle i).trans_lt hi
      exact hIY_tendsto
  apply (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := E)).mpr
  intro F hb hl
  exact hF_tendsto F hb hl


private lemma isTightMeasureSet_range_of_tendsto
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.IsCompletelyMetrizableSpace E] [SecondCountableTopology E]
    {P : ℕ → ProbabilityMeasure E} {P' : ProbabilityMeasure E}
    (h : Tendsto P atTop (𝓝 P')) :
    IsTightMeasureSet {μ : Measure E | μ ∈ Set.range fun n => (P n : Measure E)} := by
  let : MetricSpace E := TopologicalSpace.completelyMetrizableMetric E
  let : CompleteSpace E := TopologicalSpace.complete_completelyMetrizableMetric E
  have hK : IsCompact (insert P' (Set.range P)) := h.isCompact_insert_range
  have hc : IsCompact (closure (insert P' (Set.range P))) := by
    rw [hK.isClosed.closure_eq]
    exact hK
  have htight := isTightMeasureSet_of_isCompact_closure (𝓧 := E) (S := insert P' (Set.range P)) hc
  refine htight.subset ?_
  rintro μ ⟨n, rfl⟩
  exact ⟨P n, mem_insert_of_mem _ (mem_range_self n), rfl⟩



private noncomputable instance nodeWithLooptreesPointedMapFinite (n : ℕ) :
    Finite (PointedMap n) :=
  BGW.RandomMaps.OrientedRootedPointedBipartiteMap.instFinite n

private noncomputable instance nodeWithLooptreesPointedMapFintype (n : ℕ) :
    Fintype (PointedMap n) :=
  Fintype.ofFinite _

/-! ### The law of an arranged coding row -/

private lemma map_uniformOn_perm_mul' {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    ((uniformOn (Set.univ : Set (Equiv.Perm (Fin m)))).map (fun p => p * τ)) =
      (uniformOn (Set.univ : Set (Equiv.Perm (Fin m)))) := by
  classical
  apply Measure.ext_of_singleton
  intro q
  have hmeas : Measurable (fun p : Equiv.Perm (Fin m) => p * τ) := measurable_of_countable _
  rw [Measure.map_apply hmeas (measurableSet_singleton q)]
  have hpre : (fun p : Equiv.Perm (Fin m) => p * τ) ⁻¹' {q} = {q * τ⁻¹} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hp
      calc
        p = p * τ * τ⁻¹ := by simp
        _ = q * τ⁻¹ := by rw [hp]
    · intro hp
      subst p
      simp
  rw [hpre, uniformOn_univ, uniformOn_univ]
  simp

private noncomputable def arrangedRowOf {n : ℕ} (m : PointedMap n)
    (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℕ :=
  ((arrangedSteps m p i + 1).toNat)

private noncomputable def arrangedRowLaw {n : ℕ} (μ : Measure (PointedMap n)) [IsProbabilityMeasure μ] :
    Measure (Fin (n + 1) → ℕ) :=
  (μ.prod (uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1)))))).map
    (fun mp : PointedMap n × Equiv.Perm (Fin (n + 1)) => arrangedRowOf mp.1 mp.2)

private noncomputable def arrangedRowPM {n : ℕ} (μ : Measure (PointedMap n)) [IsProbabilityMeasure μ] :
    ProbabilityMeasure (Fin (n + 1) → ℕ) :=
  ⟨arrangedRowLaw μ, by unfold arrangedRowLaw; infer_instance⟩

private lemma arrangedRowLaw_exchangeable {n : ℕ} (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] (q : Equiv.Perm (Fin (n + 1))) :
    (arrangedRowLaw μ).map (fun x : Fin (n + 1) → ℕ => x ∘ q) = arrangedRowLaw μ := by
  classical
  let U : Measure (Equiv.Perm (Fin (n + 1))) := uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))
  let f : PointedMap n × Equiv.Perm (Fin (n + 1)) → (Fin (n + 1) → ℕ) :=
    fun mp => arrangedRowOf mp.1 mp.2
  let τ : PointedMap n × Equiv.Perm (Fin (n + 1)) → PointedMap n × Equiv.Perm (Fin (n + 1)) :=
    fun mp => (mp.1, mp.2 * q)
  have hfmeas : Measurable f := measurable_of_countable f
  have hqmeas : Measurable (fun x : Fin (n + 1) → ℕ => x ∘ q) := measurable_of_countable _
  have hτmeas : Measurable τ := measurable_of_countable τ
  have hU : U.map (fun p : Equiv.Perm (Fin (n + 1)) => p * q) = U :=
    map_uniformOn_perm_mul' q
  have hprod : (μ.prod U).map (Prod.map id (fun p : Equiv.Perm (Fin (n + 1)) => p * q)) = μ.prod U := by
    rw [← Measure.map_prod_map μ U measurable_id (measurable_of_countable _)]
    simp [hU]
  calc
    (arrangedRowLaw μ).map (fun x : Fin (n + 1) → ℕ => x ∘ q)
        = ((μ.prod U).map f).map (fun x : Fin (n + 1) → ℕ => x ∘ q) := rfl
    _ = (μ.prod U).map ((fun x : Fin (n + 1) → ℕ => x ∘ q) ∘ f) := by
          rw [Measure.map_map hqmeas hfmeas]
    _ = (μ.prod U).map (f ∘ τ) := by
          congr 1
    _ = ((μ.prod U).map τ).map f := by rw [Measure.map_map hfmeas hτmeas]
    _ = (μ.prod U).map f := by
          rw [show τ = Prod.map id (fun p : Equiv.Perm (Fin (n + 1)) => p * q) from rfl]
          simp only [hprod]
    _ = arrangedRowLaw μ := rfl

private lemma codingSteps_toList_length {n : ℕ} (m : PointedMap n) :
    (codingSteps m).toList.length = n + 1 := by
  rw [Multiset.length_toList]
  exact (codingSteps_spec m).1

private lemma codingSteps_toList_sum {n : ℕ} (m : PointedMap n) :
    (codingSteps m).toList.sum = -1 := by
  have h := (codingSteps_spec m).2.1
  have hcoe : ((codingSteps m).toList : Multiset ℤ) = codingSteps m := Multiset.coe_toList _
  rw [← hcoe] at h
  simpa using h

private lemma arrangedSteps_getElem {n : ℕ} (m : PointedMap n)
    (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    arrangedSteps m p i =
      (codingSteps m).toList[(p i : ℕ)]'(by
        rw [codingSteps_toList_length]; exact (p i).isLt) := by
  unfold arrangedSteps
  exact List.getD_eq_getElem _ _ (by rw [codingSteps_toList_length]; exact (p i).isLt)

private lemma arrangedSteps_ge {n : ℕ} (m : PointedMap n)
    (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    -1 ≤ arrangedSteps m p i := by
  rw [arrangedSteps_getElem]
  exact (codingSteps_spec m).2.2 _ (Multiset.mem_toList.mp (List.getElem_mem _))

private lemma arrangedSteps_sum {n : ℕ} (m : PointedMap n)
    (p : Equiv.Perm (Fin (n + 1))) :
    ∑ i : Fin (n + 1), arrangedSteps m p i = -1 := by
  let l := (codingSteps m).toList
  have hlen : l.length = n + 1 := codingSteps_toList_length m
  have h1 : (∑ i : Fin (n + 1), arrangedSteps m p i) =
      ∑ i : Fin (n + 1), l[(p i : ℕ)]'(by rw [hlen]; exact (p i).isLt) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact arrangedSteps_getElem m p i
  have h2 : (∑ i : Fin (n + 1), l[(p i : ℕ)]'(by rw [hlen]; exact (p i).isLt)) =
      ∑ j : Fin (n + 1), l[(j : ℕ)]'(by rw [hlen]; exact j.isLt) := by
    refine Equiv.sum_comp p (fun j : Fin (n + 1) => l[(j : ℕ)]'(by rw [hlen]; exact j.isLt))
  have h3 : (∑ j : Fin (n + 1), l[(j : ℕ)]'(by rw [hlen]; exact j.isLt)) = l.sum := by
    have hof : List.ofFn (fun j : Fin l.length => l[j.1]'j.2) = l := by
      simp
    have hsumlen : (∑ j : Fin (n + 1), l[(j : ℕ)]'(by rw [hlen]; exact j.isLt)) =
        (∑ j : Fin l.length, l[(j : ℕ)]'j.2) := by
      let e : Fin (n + 1) ≃ Fin l.length := finCongr hlen.symm
      calc
        (∑ j : Fin (n + 1), l[(j : ℕ)]'(by rw [hlen]; exact j.isLt))
            = ∑ j : Fin (n + 1), l[(e j : ℕ)]'((e j).isLt) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                simp [e]
        _ = ∑ j : Fin l.length, l[(j : ℕ)]'j.isLt := Equiv.sum_comp e _
    calc
      (∑ j : Fin (n + 1), l[(j : ℕ)]'(by rw [hlen]; exact j.isLt))
          = (∑ j : Fin l.length, l[(j : ℕ)]'j.2) := hsumlen
      _ = (List.ofFn (fun j : Fin l.length => l[j.1]'j.2)).sum := by
              simp
      _ = l.sum := by rw [hof]
  rw [h1, h2, h3, codingSteps_toList_sum]

private lemma arrangedRow_sum {n : ℕ} (m : PointedMap n)
    (p : Equiv.Perm (Fin (n + 1))) :
    ∑ i : Fin (n + 1), arrangedRowOf m p i = n := by
  have hnat : ∀ i : Fin (n + 1),
      ((arrangedRowOf m p i : ℕ) : ℤ) = arrangedSteps m p i + 1 := by
    intro i
    have h0 : 0 ≤ arrangedSteps m p i + 1 := by
      have := arrangedSteps_ge m p i; omega
    unfold arrangedRowOf
    rw [Int.toNat_of_nonneg h0]
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_sum, hnat]
  rw [Finset.sum_add_distrib, arrangedSteps_sum]
  simp

private lemma int_toNat_add_one_sub_one {z : ℤ} (hz : -1 ≤ z) :
    (((z + 1).toNat : ℤ) - 1) = z := by
  have h0 : 0 ≤ z + 1 := by omega
  rw [Int.toNat_of_nonneg h0]
  ring

private lemma arrangedRowOf_sub_one {n : ℕ} (m : PointedMap n)
    (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ((arrangedRowOf m p i : ℤ) - 1) = arrangedSteps m p i :=
  int_toNat_add_one_sub_one (arrangedSteps_ge m p i)

private lemma even_toNat_add_one_iff_odd {z : ℤ} (hz : -1 ≤ z) :
    Even ((z + 1).toNat) ↔ Odd z := by
  have hcast : (((z + 1).toNat : ℕ) : ℤ) = z + 1 := Int.toNat_of_nonneg (by omega)
  constructor
  · intro h
    rcases h with ⟨k, hk⟩
    have hkz : z + 1 = (k : ℤ) + (k : ℤ) := by
      have := congrArg (fun t : ℕ => (t : ℤ)) hk
      simpa [hcast] using this
    rcases k with _ | k
    · refine ⟨-1, by omega⟩
    · refine ⟨(k : ℤ), by omega⟩
  · rintro ⟨k, hk⟩
    have hk1 : 0 ≤ k + 1 := by omega
    let m : ℕ := (k + 1).toNat
    have hm : (m : ℤ) = k + 1 := Int.toNat_of_nonneg hk1
    have h2 : (((2 * m : ℕ) : ℤ)) = z + 1 := by
      push_cast
      rw [hm]
      omega
    have hto : (z + 1).toNat = 2 * m := by
      apply Nat.cast_injective (R := ℤ)
      rw [Int.toNat_of_nonneg (by omega)]
      exact h2.symm
    rw [hto]
    exact ⟨m, by omega⟩

private lemma list_filter_length_eq_sum_if (l : List ℤ) (p : ℤ → Prop) [DecidablePred p] :
    (l.filter p).length =
      ∑ j : Fin l.length, if p (l[(j : ℕ)]'j.isLt) then (1 : ℕ) else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      have hsum :
          (∑ j : Fin (List.length (a :: t)),
              if p ((a :: t)[(j : ℕ)]'j.isLt) then (1 : ℕ) else 0) =
            (if p a then (1 : ℕ) else 0) +
              ∑ j : Fin (List.length t),
                if p (t[(j : ℕ)]'j.isLt) then (1 : ℕ) else 0 := by
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
        rfl
      rw [hsum]
      by_cases h : p a
      · have hfilt : (List.filter (fun b => decide (p b)) (a :: t)).length =
            (List.filter (fun b => decide (p b)) t).length + 1 := by
          rw [List.filter_cons, decide_eq_true h]
          simp
        rw [ite_eq_left h, hfilt, ih]
        omega
      · have hfilt : (List.filter (fun b => decide (p b)) (a :: t)).length =
            (List.filter (fun b => decide (p b)) t).length := by
          rw [List.filter_cons, decide_eq_false h]
          simp
        rw [ite_eq_right h, hfilt, ih]
        omega

private lemma arrangedRow_even_card_eq {n : ℕ} (m : PointedMap n)
    (p : Equiv.Perm (Fin (n + 1))) :
    (Finset.univ.filter fun i : Fin (n + 1) => Even (arrangedRowOf m p i)).card =
      ((codingSteps m).filter fun z : ℤ => Odd z).card := by
  classical
  let l := (codingSteps m).toList
  have hlen : l.length = n + 1 := codingSteps_toList_length m
  have hL : (Finset.univ.filter fun i : Fin (n + 1) => Even (arrangedRowOf m p i)).card =
      ∑ i : Fin (n + 1), if Even (arrangedRowOf m p i) then (1 : ℕ) else 0 := by
    exact Finset.card_filter (fun i : Fin (n + 1) => Even (arrangedRowOf m p i))
      (Finset.univ : Finset (Fin (n + 1)))
  have hcard : ((codingSteps m).filter fun z : ℤ => Odd z).card =
      (l.filter fun z : ℤ => Odd z).length := by
    have hcoe : ((l.filter fun z : ℤ => Odd z : List ℤ) : Multiset ℤ) =
        (codingSteps m).filter fun z : ℤ => Odd z := by
      rw [← Multiset.coe_toList (codingSteps m)]
      rfl
    rw [← hcoe]
    simp
  have hR : ((codingSteps m).filter fun z : ℤ => Odd z).card =
      ∑ j : Fin (n + 1),
        if Odd (l[(j : ℕ)]'(by rw [hlen]; exact j.isLt)) then (1 : ℕ) else 0 := by
    rw [hcard]
    have hsum := list_filter_length_eq_sum_if l (fun z : ℤ => Odd z)
    let e : Fin (n + 1) ≃ Fin l.length := finCongr hlen.symm
    calc
      (l.filter fun z : ℤ => Odd z).length
          = ∑ j : Fin l.length, if Odd (l[(j : ℕ)]'j.isLt) then (1 : ℕ) else 0 := hsum
      _ = ∑ j : Fin (n + 1),
            if Odd (l[(e j : ℕ)]'((e j).isLt)) then (1 : ℕ) else 0 :=
              (Equiv.sum_comp e (fun j : Fin l.length =>
                if Odd (l[(j : ℕ)]'j.isLt) then (1 : ℕ) else 0)).symm
      _ = ∑ j : Fin (n + 1),
            if Odd (l[(j : ℕ)]'(by rw [hlen]; exact j.isLt)) then (1 : ℕ) else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [e]
  rw [hL, hR]
  calc
    (∑ i : Fin (n + 1), if Even (arrangedRowOf m p i) then (1 : ℕ) else 0)
        = ∑ i : Fin (n + 1), if Odd (arrangedSteps m p i) then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hrow : arrangedRowOf m p i = ((arrangedSteps m p i + 1).toNat) := rfl
            rw [hrow, if_congr (even_toNat_add_one_iff_odd (arrangedSteps_ge m p i)) rfl rfl]
    _ = ∑ i : Fin (n + 1),
          if Odd (l[(p i : ℕ)]'(by rw [hlen]; exact (p i).isLt)) then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [arrangedSteps_getElem]
    _ = ∑ j : Fin (n + 1),
          if Odd (l[(j : ℕ)]'(by rw [hlen]; exact j.isLt)) then (1 : ℕ) else 0 := by
            exact Equiv.sum_comp p (fun j : Fin (n + 1) =>
              if Odd (l[(j : ℕ)]'(by rw [hlen]; exact j.isLt)) then (1 : ℕ) else 0)


private lemma sum_arrangedWord {n : ℕ} (x : Fin (n + 1) → ℕ)
    (p : Equiv.Perm (Fin (n + 1))) :
    ∑ i : Fin (n + 1), arrangedWord x p i = ∑ i, x i := by
  calc
    (∑ i : Fin (n + 1), arrangedWord x p i) = ∑ i : Fin (n + 1), x (p i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [arrangedWord, i.isLt]
    _ = ∑ i : Fin (n + 1), x i := Equiv.sum_comp p x

private noncomputable def arrangedWordPM {n : ℕ} (ν : ProbabilityMeasure (Fin (n + 1) → ℕ)) :
    ProbabilityMeasure (Fin (n + 1) → ℕ) :=
  ⟨(arrangedLaw (ν : Measure (Fin (n + 1) → ℕ))).map
    (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
      fun i : Fin (n + 1) => arrangedWord ω.1 ω.2 i), by infer_instance⟩

private lemma uniformOfFinset_univ_eq_uniformOn_univ {α : Type*} [MeasurableSpace α]
    [Fintype α] [MeasurableSingletonClass α] :
    (Measure.uniformOfFinset (Finset.univ : Finset α) : Measure α) =
      uniformOn (univ : Set α) := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.uniformOfFinset_apply_singleton]
  simp [uniformOn_univ]

private lemma measurable_fin_sum_eq {n : ℕ} (k : ℕ) :
    MeasurableSet {x : Fin (n + 1) → ℕ | ∑ i, x i = k} := by
  have hmeas : Measurable (fun x : Fin (n + 1) → ℕ => ∑ i, x i) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i
  exact hmeas (measurableSet_singleton k)

private lemma arrangedRowPM_sum {n : ℕ} (μ : Measure (PointedMap n)) [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂(arrangedRowPM μ : Measure (Fin (n + 1) → ℕ)), ∑ i, x i = n := by
  have hbad : (arrangedRowPM μ : Measure (Fin (n + 1) → ℕ))
      ({x | ∑ i, x i = n}ᶜ) = 0 := by
    change ((μ.prod (uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1)))))).map
      (fun mp : PointedMap n × Equiv.Perm (Fin (n + 1)) => arrangedRowOf mp.1 mp.2))
      ({x | ∑ i, x i = n}ᶜ) = 0
    rw [Measure.map_apply (measurable_of_countable _) (measurable_fin_sum_eq n).compl]
    have hpre : (fun mp : PointedMap n × Equiv.Perm (Fin (n + 1)) => arrangedRowOf mp.1 mp.2) ⁻¹'
        ({x | ∑ i, x i = n}ᶜ) = ∅ := by
      ext mp
      simp [arrangedRow_sum]
    rw [hpre, measure_empty]
  exact ae_iff.mpr hbad

private lemma arrangedWordPM_sum {n : ℕ} (ν : ProbabilityMeasure (Fin (n + 1) → ℕ))
    (hsum : ∀ᵐ x ∂(ν : Measure (Fin (n + 1) → ℕ)), ∑ i, x i = n) :
    ∀ᵐ x ∂(arrangedWordPM ν : Measure (Fin (n + 1) → ℕ)), ∑ i, x i = n := by
  let f : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) → (Fin (n + 1) → ℕ) :=
    fun ω => fun i => arrangedWord ω.1 ω.2 i
  have hfmeas : Measurable f := measurable_of_countable f
  have hbad : (arrangedWordPM ν : Measure (Fin (n + 1) → ℕ))
      ({x | ∑ i, x i = n}ᶜ) = 0 := by
    change ((arrangedLaw (ν : Measure (Fin (n + 1) → ℕ))).map f)
      ({x | ∑ i, x i = n}ᶜ) = 0
    rw [Measure.map_apply hfmeas (measurable_fin_sum_eq n).compl]
    have hpre : f ⁻¹' ({x | ∑ i, x i = n}ᶜ) =
        {ω | ¬ (∑ i, ω.1 i = n)} := by
      ext ω
      simp [f, sum_arrangedWord]
    rw [hpre]
    have hqmp : ∀ᵐ ω ∂(arrangedLaw (ν : Measure (Fin (n + 1) → ℕ))), ∑ i, ω.1 i = n := by
      simpa [arrangedLaw] using Measure.quasiMeasurePreserving_fst.ae hsum
    exact ae_iff.mp hqmp
  exact ae_iff.mpr hbad

private lemma arrangedRowPM_bridgePath_eq {n : ℕ} (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] (ρ : ℝ) :
    (arrangedRowPM μ : Measure (Fin (n + 1) → ℕ)).map
      (fun x : Fin (n + 1) → ℕ => bridgePath n ρ (fun i => (x i : ℤ) - 1)) =
      (bridgePathLaw μ ρ : Measure (D 1 ℝ)) := by
  let U : Measure (Equiv.Perm (Fin (n + 1))) := uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))
  let row : PointedMap n × Equiv.Perm (Fin (n + 1)) → (Fin (n + 1) → ℕ) :=
    fun mp => arrangedRowOf mp.1 mp.2
  let F : (Fin (n + 1) → ℕ) → D 1 ℝ := fun x => bridgePath n ρ (fun i => (x i : ℤ) - 1)
  have hrow : Measurable row := measurable_of_countable row
  have hF : Measurable F := measurable_of_countable F
  have hfun : (fun mp : PointedMap n × Equiv.Perm (Fin (n + 1)) => F (row mp)) =
      (fun mp : PointedMap n × Equiv.Perm (Fin (n + 1)) =>
        bridgePath n ρ (arrangedSteps mp.1 mp.2)) := by
    funext mp
    simp only [F, row]
    congr 1
    funext i
    exact arrangedRowOf_sub_one mp.1 mp.2 i
  change ((μ.prod U).map row).map F = (bridgePathLaw μ ρ : Measure (D 1 ℝ))
  rw [Measure.map_map hF hrow]
  change (μ.prod U).map (fun mp : PointedMap n × Equiv.Perm (Fin (n + 1)) => F (row mp)) =
    (bridgePathLaw μ ρ : Measure (D 1 ℝ))
  rw [hfun]
  change (μ.prod U).map (fun mp : PointedMap n × Equiv.Perm (Fin (n + 1)) =>
    bridgePath n ρ (arrangedSteps mp.1 mp.2)) =
    (μ.prod (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))))).map
      (fun mp : PointedMap n × Equiv.Perm (Fin (n + 1)) =>
        bridgePath n ρ (arrangedSteps mp.1 mp.2))
  rw [uniformOfFinset_univ_eq_uniformOn_univ]

private lemma arrangedWordPM_bridgePath_eq {n : ℕ} (ν : ProbabilityMeasure (Fin (n + 1) → ℕ)) :
    (arrangedWordPM ν : Measure (Fin (n + 1) → ℕ)).map
      (fun x : Fin (n + 1) → ℕ => bridgePath n 1 (fun i => (x i : ℤ) - 1)) =
      (arrangedLaw (ν : Measure (Fin (n + 1) → ℕ))).map
        (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
          bridgePath n 1 (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1)) := by
  let U : Measure (Equiv.Perm (Fin (n + 1))) := uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))
  let g : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) → (Fin (n + 1) → ℕ) :=
    fun ω => fun i => arrangedWord ω.1 ω.2 i
  let F : (Fin (n + 1) → ℕ) → D 1 ℝ := fun x => bridgePath n 1 (fun i => (x i : ℤ) - 1)
  have hg : Measurable g := measurable_of_countable g
  have hF : Measurable F := measurable_of_countable F
  change ((arrangedLaw (ν : Measure (Fin (n + 1) → ℕ))).map g).map F = _
  rw [Measure.map_map hF hg]
  rfl

private def rowExtend {N : ℕ} (x : Fin (N + 1) → ℕ) : ℕ → ℕ :=
  fun i => if h : i < N + 1 then x ⟨i, h⟩ else 0

private lemma floor_nat_mul_div {N : ℕ} (hN : 0 < N) (k : ℕ) (_hk : k ≤ N) :
    ⌊(N : ℝ) * ((k : ℝ) / (N : ℝ))⌋₊ = k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmul : (N : ℝ) * ((k : ℝ) / (N : ℝ)) = (k : ℝ) := by
    field_simp [hNpos.ne']
  rw [hmul, Nat.floor_natCast]

private lemma bridgePath_apply_grid {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℕ)
    (k : ℕ) (hk : k ≤ N) :
    bridgePath N 1 (fun i : Fin (N + 1) => (x i : ℤ) - 1)
      ⟨(k : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg k) (by exact_mod_cast hN.le),
        (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast hk)⟩ =
      (wordWalk (rowExtend x) k : ℝ) := by
  let t : I := ⟨(k : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg k) (by exact_mod_cast hN.le),
    (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast hk)⟩
  change ((∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) =>
      (i : ℕ) < ⌊(N : ℝ) * (t : ℝ)⌋₊), ((x i : ℤ) - 1) : ℤ) : ℝ) / 1 =
    (wordWalk (rowExtend x) k : ℝ)
  rw [floor_nat_mul_div hN k hk]
  have hsum := sum_fin_filter_lt_eq_sum_range_int (m := N + 1) (k := k)
    (Nat.le_succ_of_le hk) (fun j : ℕ => ((rowExtend x j : ℤ) - 1))
  have hL : (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => (i : ℕ) < k),
      ((x i : ℤ) - 1)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 1) => (i : ℕ) < k),
        ((rowExtend x i : ℤ) - 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [rowExtend, i.isLt]
  rw [hL, hsum]
  simp [wordWalk]

private lemma bridgePath_injective_of_sum {N : ℕ} (hN : 0 < N) {x y : Fin (N + 1) → ℕ}
    (hx : ∑ i, x i = N) (hy : ∑ i, y i = N)
    (hF : bridgePath N 1 (fun i : Fin (N + 1) => (x i : ℤ) - 1) =
      bridgePath N 1 (fun i : Fin (N + 1) => (y i : ℤ) - 1)) :
    x = y := by
  have hpref : ∀ k ≤ N, wordWalk (rowExtend x) k = wordWalk (rowExtend y) k := by
    intro k hk
    have hval : (wordWalk (rowExtend x) k : ℝ) = (wordWalk (rowExtend y) k : ℝ) := by
      rw [← bridgePath_apply_grid hN x k hk, ← bridgePath_apply_grid hN y k hk]
      exact congrArg (fun f : D 1 ℝ =>
        f ⟨(k : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg k) (by exact_mod_cast hN.le),
          (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast hk)⟩) hF
    exact_mod_cast hval
  have hcast : ∀ i : Fin N, x i.castSucc = y i.castSucc := by
    intro i
    have h1 := hpref i.1 (Nat.le_of_lt i.isLt)
    have h2 := hpref (i.1 + 1) (Nat.succ_le_of_lt i.isLt)
    have hsx := wordWalk_succ_add (rowExtend x) i.1
    have hsy := wordWalk_succ_add (rowExtend y) i.1
    have hrowx : rowExtend x i.1 = x i.castSucc := by
      unfold rowExtend
      rw [dite_eq_left (Nat.lt_succ_of_lt i.isLt)]
      congr 1
    have hrowy : rowExtend y i.1 = y i.castSucc := by
      unfold rowExtend
      rw [dite_eq_left (Nat.lt_succ_of_lt i.isLt)]
      congr 1
    have hzi : ((x i.castSucc : ℕ) : ℤ) = ((y i.castSucc : ℕ) : ℤ) := by
      rw [← hrowx, ← hrowy]
      omega
    exact_mod_cast hzi
  have hlast : x (Fin.last N) = y (Fin.last N) := by
    have hx' := hx
    have hy' := hy
    rw [Fin.sum_univ_castSucc] at hx' hy'
    have hsum : (∑ i : Fin N, x i.castSucc) = (∑ i : Fin N, y i.castSucc) :=
      Finset.sum_congr rfl fun i _ => hcast i
    rw [hsum] at hx'
    omega
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · exact hcast j
  · exact hlast

private lemma measure_eq_of_bridgePath_eq {N : ℕ} (hN : 0 < N)
    {μ1 μ2 : Measure (Fin (N + 1) → ℕ)} [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2]
    (hsum1 : ∀ᵐ x ∂μ1, ∑ i, x i = N) (hsum2 : ∀ᵐ x ∂μ2, ∑ i, x i = N)
    (hmap : μ1.map (fun x : Fin (N + 1) → ℕ =>
        bridgePath N 1 (fun i => (x i : ℤ) - 1)) =
      μ2.map (fun x : Fin (N + 1) → ℕ =>
        bridgePath N 1 (fun i => (x i : ℤ) - 1))) :
    μ1 = μ2 := by
  let F : (Fin (N + 1) → ℕ) → D 1 ℝ :=
    fun x => bridgePath N 1 (fun i => (x i : ℤ) - 1)
  have hF : Measurable F := measurable_of_countable F
  have hbad1 : μ1 {x | ¬ (∑ i, x i = N)} = 0 := ae_iff.mp hsum1
  have hbad2 : μ2 {x | ¬ (∑ i, x i = N)} = 0 := ae_iff.mp hsum2
  apply Measure.ext_of_singleton
  intro y
  have hsing : MeasurableSet ({F y} : Set (D 1 ℝ)) := measurableSet_singleton (F y)
  by_cases hy : ∑ i, y i = N
  · have hμ1 : μ1 {y} = (μ1.map F) {F y} := by
      rw [Measure.map_apply hF hsing]
      apply le_antisymm
      · exact measure_mono (by intro z hz; exact congrArg F hz)
      · have hsub : F ⁻¹' {F y} ⊆ {y} ∪ {x | ¬ (∑ i, x i = N)} := by
          intro x hx
          by_cases hsumx : ∑ i, x i = N
          · left
            apply bridgePath_injective_of_sum hN hsumx hy
            simpa [F] using hx
          · right; exact hsumx
        calc
          μ1 (F ⁻¹' {F y}) ≤ μ1 ({y} ∪ {x | ¬ (∑ i, x i = N)}) := measure_mono hsub
          _ ≤ μ1 {y} + μ1 {x | ¬ (∑ i, x i = N)} := measure_union_le _ _
          _ = μ1 {y} := by rw [hbad1, add_zero]
    have hμ2 : μ2 {y} = (μ2.map F) {F y} := by
      rw [Measure.map_apply hF hsing]
      apply le_antisymm
      · exact measure_mono (by intro z hz; exact congrArg F hz)
      · have hsub : F ⁻¹' {F y} ⊆ {y} ∪ {x | ¬ (∑ i, x i = N)} := by
          intro x hx
          by_cases hsumx : ∑ i, x i = N
          · left
            apply bridgePath_injective_of_sum hN hsumx hy
            simpa [F] using hx
          · right; exact hsumx
        calc
          μ2 (F ⁻¹' {F y}) ≤ μ2 ({y} ∪ {x | ¬ (∑ i, x i = N)}) := measure_mono hsub
          _ ≤ μ2 {y} + μ2 {x | ¬ (∑ i, x i = N)} := measure_union_le _ _
          _ = μ2 {y} := by rw [hbad2, add_zero]
    rw [hμ1, hμ2, hmap]
  · have hμ1y : μ1 {y} = 0 := by
      have hsub : {y} ⊆ {x | ¬ (∑ i, x i = N)} := by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz; exact hy
      exact measure_mono_null hsub hbad1
    have hμ2y : μ2 {y} = 0 := by
      have hsub : {y} ⊆ {x | ¬ (∑ i, x i = N)} := by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        subst hz; exact hy
      exact measure_mono_null hsub hbad2
    rw [hμ1y, hμ2y]



private lemma arrangedWordPM_eq_arrangedRowPM {n : ℕ} (hNpos : 0 < n)
    (μ : Measure (PointedMap n)) [IsProbabilityMeasure μ]
    (νraw : ProbabilityMeasure (Fin (n + 1) → ℕ))
    (hsum : ∀ᵐ x ∂(νraw : Measure (Fin (n + 1) → ℕ)), ∑ i, x i + 1 = n + 1)
    (hbridge : (bridgePathLaw μ 1 : Measure (D 1 ℝ)) =
      (arrangedLaw (νraw : Measure (Fin (n + 1) → ℕ))).map
        (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
          bridgePath n 1 (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1))) :
    arrangedWordPM νraw = arrangedRowPM μ := by
  have hsum' : ∀ᵐ x ∂(νraw : Measure (Fin (n + 1) → ℕ)), ∑ i, x i = n := by
    filter_upwards [hsum] with x hx
    omega
  apply ProbabilityMeasure.toMeasure_injective
  apply measure_eq_of_bridgePath_eq hNpos
  · exact arrangedWordPM_sum νraw hsum'
  · exact arrangedRowPM_sum μ
  · rw [arrangedWordPM_bridgePath_eq, arrangedRowPM_bridgePath_eq (μ := μ) (ρ := 1), ← hbridge]

private lemma measurable_rotatedWord_bridge {n : ℕ} :
    Measurable (fun x : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
      rotatedWord minIndex x) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_of_countable (fun x : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
    rotatedWord minIndex x i)

private lemma measurable_bridgeExcursionWord {n : ℕ} :
    Measurable (fun x : Fin (n + 1) → ℕ => bridgeExcursionWord x) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold bridgeExcursionWord
  exact measurable_of_countable (fun x : Fin (n + 1) → ℕ => rotatedWord minIndex (x, 1) i)

private lemma map_treeCode_word_eq_bridgeExcursion {n : ℕ}
    (μ : Measure (PointedMap n)) [IsProbabilityMeasure μ]
    (νraw : ProbabilityMeasure (Fin (n + 1) → ℕ))
    (hjoint : μ.map (fun m : PointedMap n => (m.treeCode.word, m.treeCode.label)) =
      (labelledWordLaw (νraw : Measure (Fin (n + 1) → ℕ)) minIndex).map
        (fun w => (rotatedWord minIndex w.1, fun i => if i < n + 1 then w.2 i else 0))) :
    μ.map (fun m : PointedMap n => m.treeCode.word) =
      (arrangedWordPM νraw : Measure (Fin (n + 1) → ℕ)).map
        (fun x : Fin (n + 1) → ℕ => bridgeExcursionWord x) := by
  classical
  let W := ((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) × (ℕ → ℤ)
  have hmeas_rot : Measurable (fun w : W => rotatedWord minIndex w.1) := by
    exact (measurable_rotatedWord_bridge (n := n)).comp measurable_fst
  have hmeas_trunc : Measurable (fun w : W => fun i => if i < n + 1 then w.2 i else 0) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i < n + 1
    · have h1 : Measurable (fun w : W => w.2 i) := (measurable_pi_apply i).comp measurable_snd
      have hEq : (fun w : W => (if i < n + 1 then w.2 i else (0 : ℤ))) = fun w : W => w.2 i := by
        funext w
        simp [hi]
      rw [hEq]
      exact h1
    · have hEq : (fun w : W => (if i < n + 1 then w.2 i else (0 : ℤ))) = fun _ : W => (0 : ℤ) := by
        funext w
        simp [hi]
      rw [hEq]
      exact measurable_const
  have hmeas_G : Measurable (fun w : W =>
      (rotatedWord minIndex w.1, fun i => if i < n + 1 then w.2 i else 0)) :=
    hmeas_rot.prodMk hmeas_trunc
  have hstep1 : μ.map (fun m : PointedMap n => m.treeCode.word) =
      (μ.map (fun m : PointedMap n => (m.treeCode.word, m.treeCode.label))).map Prod.fst := by
    rw [Measure.map_map measurable_fst (measurable_of_countable _)]
    rfl
  have hstep2 : (labelledWordLaw (νraw : Measure (Fin (n + 1) → ℕ)) minIndex).map
      (fun w : W => rotatedWord minIndex w.1) =
      (arrangedLaw (νraw : Measure (Fin (n + 1) → ℕ))).map
        (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) => rotatedWord minIndex ω) := by
    have hmap_fst : (labelledWordLaw (νraw : Measure (Fin (n + 1) → ℕ)) minIndex).map Prod.fst =
        arrangedLaw (νraw : Measure (Fin (n + 1) → ℕ)) := by
      rw [labelledWordLaw]
      exact Measure.fst_compProd _ _
    calc
      (labelledWordLaw (νraw : Measure (Fin (n + 1) → ℕ)) minIndex).map
          (fun w : W => rotatedWord minIndex w.1)
          = (labelledWordLaw (νraw : Measure (Fin (n + 1) → ℕ)) minIndex).map
              ((fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
                rotatedWord minIndex ω) ∘ Prod.fst) := rfl
      _ = ((labelledWordLaw (νraw : Measure (Fin (n + 1) → ℕ)) minIndex).map Prod.fst).map
            (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) => rotatedWord minIndex ω) := by
              rw [Measure.map_map (measurable_rotatedWord_bridge (n := n)) measurable_fst]
      _ = (arrangedLaw (νraw : Measure (Fin (n + 1) → ℕ))).map
            (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) => rotatedWord minIndex ω) := by
              rw [hmap_fst]
  have hperm_meas : Measurable (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
      fun i : Fin (n + 1) => ω.1 (ω.2 i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_of_countable (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
      ω.1 (ω.2 i))
  have hmap_perm : (arrangedWordPM νraw : Measure (Fin (n + 1) → ℕ)) =
      (arrangedLaw (νraw : Measure (Fin (n + 1) → ℕ))).map
        (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
          fun i : Fin (n + 1) => ω.1 (ω.2 i)) := by
    change (arrangedLaw (νraw : Measure (Fin (n + 1) → ℕ))).map
        (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
          fun i : Fin (n + 1) => arrangedWord ω.1 ω.2 i) = _
    apply Measure.map_congr
    filter_upwards with ω
    funext i
    simp [arrangedWord, i.isLt]
  calc
    μ.map (fun m : PointedMap n => m.treeCode.word)
        = (μ.map (fun m : PointedMap n => (m.treeCode.word, m.treeCode.label))).map Prod.fst := hstep1
    _ = (labelledWordLaw (νraw : Measure (Fin (n + 1) → ℕ)) minIndex).map
          (fun w : W => rotatedWord minIndex w.1) := by
            rw [hjoint, Measure.map_map measurable_fst hmeas_G]
            rfl
    _ = (arrangedLaw (νraw : Measure (Fin (n + 1) → ℕ))).map
          (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) => rotatedWord minIndex ω) := hstep2
    _ = (arrangedWordPM νraw : Measure (Fin (n + 1) → ℕ)).map
          (fun x : Fin (n + 1) → ℕ => bridgeExcursionWord x) := by
            rw [hmap_perm, Measure.map_map (measurable_bridgeExcursionWord (n := n)) hperm_meas]
            apply Measure.map_congr
            filter_upwards with ω
            exact (rotatedWord_minIndex_eq (n := n) ω).symm



private lemma tendsto_joint_of_graph_limit
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μs : ∀ n, ProbabilityMeasure (Ω n)}
    {X Y Z : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace.IsCompletelyMetrizableSpace Y] [SecondCountableTopology Y]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [TopologicalSpace.IsCompletelyMetrizableSpace Z] [SecondCountableTopology Z]
    {Ws : ∀ n, Ω n → X} {Vs : ∀ n, Ω n → Y} {Zs : ∀ n, Ω n → Z}
    (hWs : ∀ n, Measurable (Ws n)) (hVs : ∀ n, Measurable (Vs n)) (hZs : ∀ n, Measurable (Zs n))
    {G : X → Y} (hG : Measurable G) {μXZ : ProbabilityMeasure (X × Z)}
    (hWV : Tendsto (fun n => (μs n).map (fun ω => (Ws n ω, Vs n ω))) atTop
      (𝓝 ((μXZ.map Prod.fst).map (fun x : X => (x, G x)))))
    (hWZ : Tendsto (fun n => (μs n).map (fun ω => (Ws n ω, Zs n ω))) atTop (𝓝 μXZ)) :
    Tendsto (fun n => (μs n).map (fun ω => ((Ws n ω, Vs n ω), Zs n ω))) atTop
      (𝓝 (μXZ.map (fun p : X × Z => ((p.1, G p.1), p.2)))) := by
  classical
  let α : ℕ → ProbabilityMeasure (X × Y) := fun n => (μs n).map (fun ω => (Ws n ω, Vs n ω))
  let β : ℕ → ProbabilityMeasure (X × Z) := fun n => (μs n).map (fun ω => (Ws n ω, Zs n ω))
  let lam : ℕ → ProbabilityMeasure ((X × Y) × Z) :=
    fun n => (μs n).map (fun ω => ((Ws n ω, Vs n ω), Zs n ω))
  have htriple_ae (n : ℕ) : AEMeasurable (fun ω : Ω n => ((Ws n ω, Vs n ω), Zs n ω)) (μs n) :=
    (((hWs n).prodMk (hVs n)).prodMk (hZs n)).aemeasurable
  have hfst_eq (n : ℕ) :
      Measure.fst (lam n : Measure ((X × Y) × Z)) = (α n : Measure (X × Y)) :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (htriple_ae n)
  have hfst_pm (n : ℕ) : (lam n).map Prod.fst = α n := by
    apply ProbabilityMeasure.toMeasure_injective
    exact hfst_eq n
  have hpairZ_meas (n : ℕ) : Measurable (fun ω : Ω n => (Ws n ω, Zs n ω)) :=
    (hWs n).prodMk (hZs n)
  have hsnd_eq (n : ℕ) :
      Measure.snd (lam n : Measure ((X × Y) × Z)) = ((β n).map Prod.snd : Measure Z) := by
    have h1 : Measure.snd (lam n : Measure ((X × Y) × Z)) =
        (μs n : Measure (Ω n)).map (fun ω => Zs n ω) := by
      exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (htriple_ae n)
    have h2 : ((β n).map Prod.snd : Measure Z) =
        (μs n : Measure (Ω n)).map (fun ω => Zs n ω) := by
      change (((μs n : Measure (Ω n)).map (fun ω => (Ws n ω, Zs n ω))).map Prod.snd) = _
      rw [Measure.map_map measurable_snd (hpairZ_meas n)]
      rfl
    rw [h1, ← h2]
  let Sprob : Set (ProbabilityMeasure ((X × Y) × Z)) := Set.range lam
  let Scoe : Set (Measure ((X × Y) × Z)) :=
    {ν | ∃ p ∈ Sprob, ν = (p : Measure ((X × Y) × Z))}
  have hSfst : IsTightMeasureSet (Measure.fst '' Scoe) := by
    have hset : Measure.fst '' Scoe = Set.range fun n => (α n : Measure (X × Y)) := by
      ext ν
      constructor
      · rintro ⟨_, ⟨p, ⟨n, rfl⟩, rfl⟩, rfl⟩
        exact ⟨n, (hfst_eq n).symm⟩
      · rintro ⟨n, rfl⟩
        exact ⟨(lam n : Measure _), ⟨lam n, ⟨n, rfl⟩, rfl⟩, hfst_eq n⟩
    rw [hset]
    exact isTightMeasureSet_range_of_tendsto hWV
  have hSsnd : IsTightMeasureSet (Measure.snd '' Scoe) := by
    have hβsnd : Tendsto (fun n => (β n).map Prod.snd) atTop
        (𝓝 (μXZ.map Prod.snd)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hWZ continuous_snd
    have hset : Measure.snd '' Scoe = Set.range fun n => ((β n).map Prod.snd : Measure Z) := by
      ext ν
      constructor
      · rintro ⟨_, ⟨p, ⟨n, rfl⟩, rfl⟩, rfl⟩
        exact ⟨n, (hsnd_eq n).symm⟩
      · rintro ⟨n, rfl⟩
        exact ⟨(lam n : Measure _), ⟨lam n, ⟨n, rfl⟩, rfl⟩, hsnd_eq n⟩
    rw [hset]
    exact isTightMeasureSet_range_of_tendsto hβsnd
  have htightCoe : IsTightMeasureSet Scoe := IsTightMeasureSet.prodMk hSfst hSsnd
  have hKcompact : IsCompact (closure Sprob) := by
    refine isCompact_closure_of_isTightMeasureSet (E := (X × Y) × Z) (S := Sprob) ?_
    have hset : {((ν : ProbabilityMeasure ((X × Y) × Z)) : Measure _) | ν ∈ Sprob} = Scoe := by
      ext ν
      constructor <;> rintro ⟨p, hp, rfl⟩ <;> exact ⟨p, hp, rfl⟩
    rwa [hset]
  let μlimV : ProbabilityMeasure (X × Y) := (μXZ.map Prod.fst).map (fun x : X => (x, G x))
  let μlimVW : ProbabilityMeasure ((X × Y) × Z) :=
    μXZ.map (fun p : X × Z => ((p.1, G p.1), p.2))
  let φ : X × Z → (X × Y) × Z := fun p => ((p.1, G p.1), p.2)
  let ψ : (X × Y) × Z → X × Z := fun q => (q.1.1, q.2)
  have hφ_meas : Measurable φ := (measurable_fst.prodMk (hG.comp measurable_fst)).prodMk measurable_snd
  have hψ_meas : Measurable ψ := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hψ_cont : Continuous ψ := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hψ_eq (n : ℕ) : (lam n).map ψ = β n := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((μs n : Measure (Ω n)).map (fun ω => ((Ws n ω, Vs n ω), Zs n ω))).map ψ =
      (μs n : Measure (Ω n)).map (fun ω => (Ws n ω, Zs n ω))
    rw [AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable (htriple_ae n)]
    rfl
  have hGF_meas : MeasurableSet {q : X × Y | q.2 = G q.1} :=
    measurableSet_eq_fun measurable_snd (hG.comp measurable_fst)
  let Gset : Set ((X × Y) × Z) := {q | q.1 ∈ {q : X × Y | q.2 = G q.1}}
  have hG_meas : MeasurableSet Gset := measurable_fst hGF_meas
  have hμlimV_GF : (μlimV : Measure (X × Y)) {q : X × Y | q.2 = G q.1} = 1 := by
    rw [show (μlimV : Measure (X × Y)) =
      Measure.map (fun a : X => (id a, G a)) ((μXZ : Measure (X × Z)).map Prod.fst) from rfl]
    rw [Measure.map_apply (measurable_id.prodMk hG) hGF_meas]
    have hpre : ((fun a : X => (id a, G a)) ⁻¹' {q : X × Y | q.2 = G q.1}) = univ := by
      ext x; simp
    rw [hpre, measure_univ]
  refine Filter.tendsto_of_subseq_tendsto ?_
  intro ns hns
  obtain ⟨P, hPmem, ms, hms, hPlim⟩ := hKcompact.tendsto_subseq
    (x := fun k => lam (ns k)) (fun k => subset_closure ⟨ns k, rfl⟩)
  refine ⟨ms, ?_⟩
  have hns' : Tendsto (fun k => ns (ms k)) atTop atTop := hns.comp hms.tendsto_atTop
  have hP_fst : P.map Prod.fst = μlimV := by
    have h1 : Tendsto (fun k => (lam (ns (ms k))).map Prod.fst) atTop (𝓝 (P.map Prod.fst)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPlim continuous_fst
    have h2 : Tendsto (fun k => (lam (ns (ms k))).map Prod.fst) atTop (𝓝 μlimV) := by
      have hcomp := hWV.comp hns'
      simpa [hfst_pm, μlimV, Function.comp_def] using hcomp
    exact tendsto_nhds_unique h1 h2
  have hP_fst_m : (P : Measure ((X × Y) × Z)).map Prod.fst = (μlimV : Measure (X × Y)) :=
    congrArg (fun Q : ProbabilityMeasure (X × Y) => (Q : Measure (X × Y))) hP_fst
  have hP_ψ : P.map ψ = μXZ := by
    have h1 : Tendsto (fun k => (lam (ns (ms k))).map ψ) atTop (𝓝 (P.map ψ)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hPlim hψ_cont
    have h2 : Tendsto (fun k => (lam (ns (ms k))).map ψ) atTop (𝓝 μXZ) := by
      have hcomp := hWZ.comp hns'
      simpa [hψ_eq, Function.comp_def] using hcomp
    exact tendsto_nhds_unique h1 h2
  have hP_ψ_m : (P : Measure ((X × Y) × Z)).map ψ = (μXZ : Measure (X × Z)) :=
    congrArg (fun Q : ProbabilityMeasure (X × Z) => (Q : Measure (X × Z))) hP_ψ
  have hP_G' : (P : Measure ((X × Y) × Z)) Gset = 1 := by
    rw [show Gset = Prod.fst ⁻¹' {q : X × Y | q.2 = G q.1} from rfl,
      ← Measure.map_apply measurable_fst hGF_meas, hP_fst_m]
    exact hμlimV_GF
  have hP_G_ae : ∀ᵐ q ∂(P : Measure ((X × Y) × Z)), q ∈ Gset :=
    (mem_ae_iff_prob_eq_one hG_meas).mpr hP_G'
  have hP_eq : P = μlimVW := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext
    intro A hA
    let B : Set (X × Z) := φ ⁻¹' A
    have hB_meas : MeasurableSet B := hφ_meas hA
    have hGA : Gset ∩ A = Gset ∩ ψ ⁻¹' B := by
      ext q
      constructor
      · rintro ⟨hqG, hqA⟩
        refine ⟨hqG, ?_⟩
        change φ (ψ q) ∈ A
        have hq_eq : φ (ψ q) = q := by
          rcases q with ⟨⟨u, v⟩, w⟩
          change ((u, G u), w) = ((u, v), w)
          rw [show G u = v from hqG.symm]
        rwa [hq_eq]
      · rintro ⟨hqG, hqB⟩
        refine ⟨hqG, ?_⟩
        change φ (ψ q) ∈ A at hqB
        have hq_eq : φ (ψ q) = q := by
          rcases q with ⟨⟨u, v⟩, w⟩
          change ((u, G u), w) = ((u, v), w)
          rw [show G u = v from hqG.symm]
        rwa [hq_eq] at hqB
    calc (P : Measure ((X × Y) × Z)) A
        = (P : Measure ((X × Y) × Z)) (Gset ∩ A) :=
          (Measure.measure_inter_eq_of_ae hP_G_ae).symm
      _ = (P : Measure ((X × Y) × Z)) (Gset ∩ ψ ⁻¹' B) := by rw [hGA]
      _ = (P : Measure ((X × Y) × Z)) (ψ ⁻¹' B) :=
          Measure.measure_inter_eq_of_ae hP_G_ae
      _ = (Measure.map ψ (P : Measure ((X × Y) × Z))) B :=
          (Measure.map_apply hψ_meas hB_meas).symm
      _ = (μXZ : Measure (X × Z)) B := by rw [hP_ψ_m]
      _ = (μlimVW : Measure ((X × Y) × Z)) A := by
          change (μXZ : Measure (X × Z)) B =
            Measure.map φ (μXZ : Measure (X × Z)) A
          rw [Measure.map_apply hφ_meas hA]
  change Tendsto (fun n => lam (ns (ms n))) atTop (𝓝 μlimVW)
  rw [← hP_eq]
  exact hPlim



private lemma IsLabelledLaw.map_fst_eq {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw a Q L) :
    L.map Prod.fst = Q := by
  obtain ⟨κ, hκ, hLeq, -⟩ := hL
  subst hLeq
  simpa [Measure.fst] using Measure.fst_compProd Q κ

private lemma goodLabelledBridgeLaw_fst_eq {n : ℕ} (ν : ProbabilityMeasure (Fin (n + 1) → ℕ))
    (hexch : ∀ p : Equiv.Perm (Fin (n + 1)),
      (ν : Measure (Fin (n + 1) → ℕ)).map (fun x => x ∘ p) = (ν : Measure (Fin (n + 1) → ℕ)))
    (hsum : ∀ᵐ x ∂(ν : Measure (Fin (n + 1) → ℕ)), ∑ i, x i = n) :
    (goodLabelledBridgeLaw ν : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ))).map
      Prod.fst = (ν : Measure (Fin (n + 1) → ℕ)) := by
  let W := ((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) × (ℕ → ℤ)
  let Fp : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) → (Fin (n + 1) → ℕ) :=
    fun x => x.1 ∘ x.2
  have hFp : Measurable Fp := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_of_countable
      (fun x : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) => x.1 (x.2 i))
  have hpair_meas : Measurable (fun w : W =>
      (Fp w.1, fun i : Fin (n + 1) => w.2 i)) := by
    refine (hFp.comp measurable_fst).prodMk ?_
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply (i : ℕ)).comp measurable_snd
  have hmap_fst : (labelledWordLaw (ν : Measure (Fin (n + 1) → ℕ)) minIndex).map Prod.fst =
      arrangedLaw (ν : Measure (Fin (n + 1) → ℕ)) := by
    rw [labelledWordLaw]
    exact Measure.fst_compProd _ _
  have harr : (arrangedLaw (ν : Measure (Fin (n + 1) → ℕ))).map Fp =
      (ν : Measure (Fin (n + 1) → ℕ)) := by
    simpa [Fp, Function.comp_def] using map_arrangedLaw_of_exchangeable ν hexch
  have hgood : (goodLabelledBridgeLaw ν : Measure _) =
      (labelledWordLaw (ν : Measure (Fin (n + 1) → ℕ)) minIndex).map
        (fun w : W => (Fp w.1, fun i : Fin (n + 1) => w.2 i)) := by
    simpa [W, Fp] using goodLabelledBridgeLaw_eq_map ν hexch hsum
  calc
    (goodLabelledBridgeLaw ν : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ))).map Prod.fst
        = ((labelledWordLaw (ν : Measure (Fin (n + 1) → ℕ)) minIndex).map
            (fun w : W => (Fp w.1, fun i : Fin (n + 1) => w.2 i))).map Prod.fst := by
              rw [hgood]
    _ = (labelledWordLaw (ν : Measure (Fin (n + 1) → ℕ)) minIndex).map (Fp ∘ Prod.fst) := by
          rw [Measure.map_map measurable_fst hpair_meas]
          rfl
    _ = ((labelledWordLaw (ν : Measure (Fin (n + 1) → ℕ)) minIndex).map Prod.fst).map Fp := by
          rw [Measure.map_map hFp measurable_fst]
    _ = (arrangedLaw (ν : Measure (Fin (n + 1) → ℕ))).map Fp := by rw [hmap_fst]
    _ = (ν : Measure (Fin (n + 1) → ℕ)) := harr

private lemma treeCode_word_increments {n : ℕ} (m : PointedMap n) :
    List.ofFn (fun i : Fin (n + 1) => ((m.treeCode.word i.1 : ℕ) : ℤ) - 1) =
      m.treeCode.tree.tree.increments := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, PlaneTree.length_increments]
    exact m.size_treeCode.symm
  · intro i hi hi'
    have hdeg : i < m.treeCode.tree.tree.degrees.length := by
      simpa [PlaneTree.length_degrees, m.size_treeCode] using hi'
    simp only [List.getElem_ofFn, PlaneTree.increments, List.getElem_map]
    unfold TreeCode.word treeWord
    rw [List.getD_eq_getElem _ _ hdeg]

private lemma treeCode_word_isTreeExcursion {n : ℕ} (m : PointedMap n) :
    BGW.IsTreeExcursion
      (List.ofFn (fun i : Fin (n + 1) => ((m.treeCode.word i.1 : ℕ) : ℤ) - 1)) := by
  rw [treeCode_word_increments]
  exact BGW.PlaneTree.isTreeExcursion_increments _

private lemma treeCode_word_sum {n : ℕ} (m : PointedMap n) :
    ∑ i : Fin (n + 1), m.treeCode.word i.1 = n := by
  have h := (treeCode_word_isTreeExcursion m).2.1
  have hz : ((∑ i : Fin (n + 1), m.treeCode.word i.1 : ℕ) : ℤ) - (n + 1 : ℤ) = -1 := by
    rw [← h, List.sum_ofFn]
    simp [Finset.sum_sub_distrib]
  apply Nat.cast_injective (R := ℤ)
  omega

private lemma treeCode_word_extend {n : ℕ} (m : PointedMap n) :
    rowExtend (fun i : Fin (n + 1) => m.treeCode.word i.1) = m.treeCode.word := by
  funext i
  by_cases hi : i < n + 1
  · simp [rowExtend, hi]
  · have hsz : m.treeCode.size = n + 1 := m.size_treeCode
    have hge : m.treeCode.size ≤ i := by omega
    have hlen : m.treeCode.tree.tree.degrees.length ≤ i := by
      simpa [TreeCode.size, PlaneTree.length_degrees] using hge
    rw [rowExtend]
    rw [dite_eq_right (by omega : ¬ i < n + 1)]
    unfold TreeCode.word treeWord
    exact (List.getD_eq_default _ _ hlen).symm

private lemma bridgeExcursionWord_extend {n : ℕ} (x : Fin (n + 1) → ℕ) :
    rowExtend (fun i : Fin (n + 1) => bridgeExcursionWord x i.1) = bridgeExcursionWord x := by
  funext i
  by_cases hi : i < n + 1
  · simp [rowExtend, hi]
  · rw [rowExtend, dite_eq_right (by omega : ¬ i < n + 1)]
    unfold bridgeExcursionWord rotatedWord arrangedWord
    simp [hi]

private lemma arrangedWord_fin_one {n : ℕ} (x : Fin (n + 1) → ℕ) :
    arrangedWord x (1 : Equiv.Perm (Fin (n + 1))) = rowExtend x := by
  funext i
  by_cases hi : i < n + 1
  · simp [arrangedWord, rowExtend, hi]
  · simp [arrangedWord, rowExtend, hi]

private lemma dist_mapPath_bridge_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (m : PointedMap n) :
    dist (bridgePath n r (fun i : Fin (n + 1) => ((m.treeCode.word i.1 : ℕ) : ℤ) - 1))
      (wordPath (n + 1) r m.treeCode.word) ≤ 2 / ((n : ℝ) + 1) + 2 / r := by
  have hn0 : 0 < n := by omega
  let w : ℕ → ℕ := m.treeCode.word
  let wFin : Fin (n + 1) → ℕ := fun i => w i.1
  let ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) := (wFin, 1)
  have hw_ext : rowExtend wFin = w := treeCode_word_extend m
  have hbound := dist_bridgePath_arrangedPath_le hn0 hr (ω := ω)
  have hbridge : bridgePath n r (fun i : Fin (n + 1) => (arrangedWord wFin 1 i : ℤ) - 1) =
      bridgePath n r (fun i : Fin (n + 1) => (w i : ℤ) - 1) := by
    congr 1
    funext i
    rw [arrangedWord_fin_one]
    simp [wFin, hw_ext]
  have hpath : arrangedPath r ω = wordPath (n + 1) r w := by
    change wordPath (n + 1) r (arrangedWord wFin 1) = wordPath (n + 1) r w
    rw [arrangedWord_fin_one, hw_ext]
  rw [hbridge, hpath] at hbound
  have hbound' : dist (bridgePath n r (fun i : Fin (n + 1) => (w i : ℤ) - 1))
      (wordPath (n + 1) r w) ≤
      2 / ((n : ℝ) + 1) +
        (|(((w (n - 1) : ℕ) : ℤ) - 1 : ℝ)| + |(((w n : ℕ) : ℤ) - 1 : ℝ)|) / r := by
    simpa [ω, wFin, arrangedWord_fin_one, hw_ext] using hbound
  let L := List.ofFn fun i : Fin (n + 1) => ((w i : ℕ) : ℤ) - 1
  have hLlen : L.length = n + 1 := by simp [L]
  have htreeL : BGW.IsTreeExcursion L := by
    simpa [L, w] using treeCode_word_isTreeExcursion m
  have hltLast : n < L.length := by omega
  have hltPen : n - 1 < L.length := by omega
  have hsumLast := List.sum_take_succ L n hltLast
  have hsumPen := List.sum_take_succ L (n - 1) hltPen
  have htakeAll : L.take (n + 1) = L := List.take_of_length_le (by omega)
  rw [htakeAll] at hsumLast
  have htotal : L.sum = -1 := htreeL.2.1
  have hnonnegN : 0 ≤ (L.take n).sum := htreeL.2.2 n (by omega)
  have hnonnegPen : 0 ≤ (L.take (n - 1)).sum := htreeL.2.2 (n - 1) (by omega)
  have hlastGe : -1 ≤ L[n]'hltLast := htreeL.1 _ (List.getElem_mem hltLast)
  have hpenGe : -1 ≤ L[n - 1]'hltPen := htreeL.1 _ (List.getElem_mem hltPen)
  have hlastInt : L[n]'hltLast = -1 := by
    rw [hsumLast] at htotal; omega
  have hprefixN : (L.take n).sum = 0 := by
    rw [hlastInt] at hsumLast; omega
  have hpenLe : L[n - 1]'hltPen ≤ 1 := by
    have hsp := hsumPen
    have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hn0
    rw [hidx, hprefixN] at hsp
    omega
  have hlastReal : |(((w n : ℕ) : ℤ) - 1 : ℝ)| ≤ 1 := by
    have h0 : |(L[n]'hltLast : ℝ)| ≤ 1 := by
      have : |L[n]'hltLast| ≤ 1 := by rw [hlastInt]; norm_num
      rw [← Int.cast_abs]
      exact_mod_cast this
    have hval : L[n]'hltLast = ((w n : ℕ) : ℤ) - 1 := by
      simp only [L, List.getElem_ofFn]
    simpa [hval] using h0
  have hpenReal : |(((w (n - 1) : ℕ) : ℤ) - 1 : ℝ)| ≤ 1 := by
    have h0 : |(L[n - 1]'hltPen : ℝ)| ≤ 1 := by
      have : |L[n - 1]'hltPen| ≤ 1 := abs_le.mpr ⟨by omega, hpenLe⟩
      rw [← Int.cast_abs]
      exact_mod_cast this
    have hval : L[n - 1]'hltPen = ((w (n - 1) : ℕ) : ℤ) - 1 := by
      simp only [L, List.getElem_ofFn]
    simpa [hval] using h0
  refine hbound'.trans ?_
  have hnum : |(((w (n - 1) : ℕ) : ℤ) - 1 : ℝ)| + |(((w n : ℕ) : ℤ) - 1 : ℝ)| ≤ 2 := by
    linarith
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hnum hr.le)

private noncomputable def rowFin {n : ℕ} (w : ℕ → ℕ) : Fin (n + 1) → ℕ := fun i => w i

private lemma measurable_rowFin {n : ℕ} : Measurable (rowFin (n := n)) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_pi_apply (i : ℕ) : Measurable (fun w : ℕ → ℕ => w i.1))

private noncomputable def looptreePathCoord {n : ℕ} (r : ℝ) (hr : 0 < r) (w : Fin (n + 1) → ℕ) :
    D 1 ℝ × (C(I × I, ℝ) × MeasuredGHSpace.{0}) :=
  (bridgePath n r (fun i : Fin (n + 1) => ((w i : ℕ) : ℤ) - 1),
   (wordLooptreeMatrix n r (rowExtend w), rescaledWordLooptree n r hr (rowExtend w)))

private lemma measurable_looptreePathCoord {n : ℕ} (r : ℝ) (hr : 0 < r) :
    Measurable (looptreePathCoord (n := n) r hr) :=
  measurable_of_countable _

private lemma map_treeCode_wordFin_eq {n : ℕ}
    (μ : Measure (PointedMap n)) [IsProbabilityMeasure μ]
    (νraw : ProbabilityMeasure (Fin (n + 1) → ℕ))
    (hjoint : μ.map (fun m : PointedMap n => (m.treeCode.word, m.treeCode.label)) =
      (labelledWordLaw (νraw : Measure (Fin (n + 1) → ℕ)) minIndex).map
        (fun w => (rotatedWord minIndex w.1, fun i => if i < n + 1 then w.2 i else 0))) :
    μ.map (fun m : PointedMap n => rowFin (n := n) m.treeCode.word) =
      (arrangedWordPM νraw : Measure (Fin (n + 1) → ℕ)).map
        (fun x : Fin (n + 1) → ℕ => rowFin (n := n) (bridgeExcursionWord x)) := by
  have hword := map_treeCode_word_eq_bridgeExcursion μ νraw hjoint
  calc
    μ.map (fun m : PointedMap n => rowFin (n := n) m.treeCode.word)
        = (μ.map (fun m : PointedMap n => m.treeCode.word)).map (rowFin (n := n)) := by
          rw [Measure.map_map measurable_rowFin (measurable_of_countable _)]
          rfl
    _ = ((arrangedWordPM νraw : Measure (Fin (n + 1) → ℕ)).map
          (fun x : Fin (n + 1) → ℕ => bridgeExcursionWord x)).map (rowFin (n := n)) := by
          rw [hword]
    _ = (arrangedWordPM νraw : Measure (Fin (n + 1) → ℕ)).map
          (fun x : Fin (n + 1) → ℕ => rowFin (n := n) (bridgeExcursionWord x)) := by
          rw [Measure.map_map measurable_rowFin (measurable_bridgeExcursionWord (n := n))]
          rfl


private lemma exists_measurable_factor_of_fiber_constant
    {X D Y : Type*}
    [MeasurableSpace X] [MeasurableSpace D] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace D] [StandardBorelSpace (X × D)]
    [Nonempty X] [Nonempty D] [Nonempty (X × D)]
    [StandardBorelSpace Y] [Nonempty Y] [TopologicalSpace Y] [BorelSpace Y]
    (μ : Measure (X × D)) [IsProbabilityMeasure μ]
    (F : X → Y) (g : X × D → Y) (hg : Measurable g)
    (hFg : g =ᵐ[μ] fun p => F p.1) :
    ∃ F' : X → Y, Measurable F' ∧ F' =ᵐ[μ.map Prod.fst] F := by
  classical
  let ν : Measure X := μ.map Prod.fst
  let K : Kernel X D := ProbabilityTheory.condDistrib Prod.snd Prod.fst μ
  have : IsMarkovKernel K := by dsimp [K]; infer_instance
  have : IsFiniteKernel K :=
    ⟨⟨1, ENNReal.one_lt_top, fun u => by simp⟩⟩
  let κ : Kernel X Y := ProbabilityTheory.condDistrib g Prod.fst μ
  have : IsMarkovKernel κ := by dsimp [κ]; infer_instance
  let κ2 : Kernel X Y := (K ⊗ₖ Kernel.deterministic g hg).map Prod.snd
  have : IsMarkovKernel κ2 := ProbabilityTheory.Kernel.IsMarkovKernel.map (K ⊗ₖ Kernel.deterministic g hg) measurable_snd
  have : IsFiniteKernel κ2 :=
    ⟨⟨1, ENNReal.one_lt_top, fun u => by simp⟩⟩
  have hK : ν ⊗ₘ K = μ := by
    have h := ProbabilityTheory.compProd_map_condDistrib
      (μ := μ) (X := Prod.fst) (Y := Prod.snd)
      measurable_fst.aemeasurable measurable_snd.aemeasurable
    change (μ.map Prod.fst) ⊗ₘ (ProbabilityTheory.condDistrib Prod.snd Prod.fst μ) = μ
    simpa using h
  have hκ2_apply (u : X) {s : Set Y} (hs : MeasurableSet s) :
      κ2 u s = K u {d | g (u, d) ∈ s} := by
    rw [Kernel.map_apply' _ measurable_snd u hs]
    change ((K ⊗ₖ Kernel.deterministic g hg) u) (Prod.snd ⁻¹' s) = _
    rw [Kernel.compProd_apply (measurable_snd hs) K (Kernel.deterministic g hg)]
    have hset : MeasurableSet {d : D | g (u, d) ∈ s} :=
      hs.preimage (hg.comp (measurable_const.prodMk measurable_id))
    have hfun : (fun d => (Kernel.deterministic g hg (u, d)) (Prod.mk d ⁻¹' (Prod.snd ⁻¹' s))) =
        {d : D | g (u, d) ∈ s}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext d
      rw [Kernel.deterministic_apply, Measure.dirac_apply]
      by_cases h : g (u, d) ∈ s <;> simp [Set.indicator, h]
    rw [hfun]
    exact lintegral_indicator_one (μ := K u) hset
  have hcomp : μ.map (fun p : X × D => (p.1, g p)) = ν ⊗ₘ κ2 := by
    apply Measure.ext
    intro s hs
    have hpre : MeasurableSet ((fun p : X × D => (p.1, g p)) ⁻¹' s) :=
      (measurable_fst.prodMk hg) hs
    rw [Measure.map_apply (measurable_fst.prodMk hg) hs, ← hK,
      Measure.compProd_apply hpre, Measure.compProd_apply hs]
    apply lintegral_congr
    intro u
    have ht : MeasurableSet (Prod.mk u ⁻¹' s) :=
      hs.preimage (measurable_const.prodMk measurable_id)
    rw [hκ2_apply u ht]
    congr 1
  have hκ_eq : κ =ᵐ[ν] κ2 := by
    have h := ProbabilityTheory.condDistrib_ae_eq_iff_measure_eq_compProd
      (μ := μ) (X := Prod.fst) (Y := g)
      measurable_fst.aemeasurable hg.aemeasurable (κ := κ2)
    exact h.mpr hcomp
  let Nbad : Set (X × D) := toMeasurable μ {p | g p ≠ F p.1}
  have hNbad_meas : MeasurableSet Nbad := measurableSet_toMeasurable _ _
  have hNbad_zero : μ Nbad = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hFg
  let E0 : Set (X × D) := Nbadᶜ
  have hE0_meas : MeasurableSet E0 := hNbad_meas.compl
  have hE0_full : ∀ᵐ p ∂μ, p ∈ E0 := by
    rw [ae_iff]
    have h : μ Nbad = 0 := hNbad_zero
    simpa [E0] using h
  have hE0_eq (p : X × D) (hp : p ∈ E0) : g p = F p.1 := by
    by_contra h
    have hmem : p ∈ Nbad := subset_toMeasurable μ {p | g p ≠ F p.1} h
    exact hp hmem
  have hK_ae : ∀ᵐ u ∂ν, K u {d | (u, d) ∈ E0} = 1 := by
    have h1 : ∀ᵐ u ∂ν, ∀ᵐ d ∂K u, (u, d) ∈ E0 := by
      apply Measure.ae_ae_of_ae_compProd
      simpa [hK] using hE0_full
    filter_upwards [h1] with u hu
    exact (mem_ae_iff_prob_eq_one (hE0_meas.preimage (measurable_const.prodMk measurable_id))).mp hu
  have hκ2_zero_one : ∀ᵐ u ∂ν, IsZeroOneMeasure (κ2 u) := by
    filter_upwards [hK_ae] with u hKu
    refine ⟨fun s hs => ?_⟩
    rw [hκ2_apply u hs]
    by_cases hFs : F u ∈ s
    · right
      have hsub : {d | (u, d) ∈ E0} ⊆ {d | g (u, d) ∈ s} := by
        intro d hd
        have hd' : g (u, d) ∈ s := by
          rw [hE0_eq (u, d) hd]
          exact hFs
        exact hd'
      have hle : (1 : ℝ≥0∞) ≤ K u {d | g (u, d) ∈ s} := by
        rw [← hKu]
        exact measure_mono hsub
      have hle1 : K u {d | g (u, d) ∈ s} ≤ 1 := by
        calc K u {d | g (u, d) ∈ s} ≤ K u univ := measure_mono (subset_univ _)
          _ = 1 := by simp
      exact le_antisymm hle1 hle
    · left
      have hdisj : {d | g (u, d) ∈ s} ⊆ {d | (u, d) ∉ E0} := by
        intro d hd hdE
        have hd' : g (u, d) ∈ s := hd
        have hFeq := hE0_eq (u, d) hdE
        exact hFs (hFeq ▸ hd')
      have hzero : K u {d | (u, d) ∉ E0} = 0 := by
        have hmeas : MeasurableSet {d : D | (u, d) ∈ E0} :=
          hE0_meas.preimage (measurable_const.prodMk measurable_id)
        have hcompl : K u {d | (u, d) ∉ E0} = K u {d | (u, d) ∈ E0}ᶜ := rfl
        rw [hcompl, measure_compl hmeas (measure_ne_top _ _), hKu]
        simp
      exact measure_mono_null hdisj hzero
  let bad : Set X := {u | ¬ IsZeroOneMeasure (κ2 u)}
  have hbad_zero : ν bad = 0 := ae_iff.mp hκ2_zero_one
  let N : Set X := toMeasurable ν bad
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_zero : ν N = 0 := by
    rw [measure_toMeasurable, hbad_zero]
  have hN_sub : bad ⊆ N := subset_toMeasurable ν bad
  let y0 : Y := Classical.ofNonempty
  have hex (u : X) (hu : u ∉ N) : ∃ y : Y, κ2 u = Measure.dirac y := by
    have hzo : IsZeroOneMeasure (κ2 u) := by
      by_contra h
      exact hu (hN_sub h)
    have : NeZero (κ2 u) := ⟨by
      intro hzero
      have huniv : (κ2 u) univ = 1 := by simp
      rw [hzero] at huniv
      simp at huniv⟩
    exact IsZeroOneMeasure.exists_eq_dirac
  let F' : X → Y := fun u => if hu : u ∈ N then y0 else Classical.choose (hex u hu)
  have hF'_spec (u : X) (hu : u ∉ N) : κ2 u = Measure.dirac (F' u) := by
    dsimp [F']
    rw [dite_eq_right hu]
    exact Classical.choose_spec (hex u hu)
  have hF'_pre (s : Set Y) (hs : MeasurableSet s) :
      F' ⁻¹' s = (Nᶜ ∩ {u | (κ2 u : Measure Y) s = 1}) ∪ (if y0 ∈ s then N else ∅) := by
    ext u
    rw [Set.mem_preimage]
    by_cases hu : u ∈ N
    · simp [F', hu, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    · have hspec := hF'_spec u hu
      have hmem : u ∈ (Nᶜ ∩ {u | (κ2 u : Measure Y) s = 1}) ∪ (if y0 ∈ s then N else ∅)
          ↔ (κ2 u : Measure Y) s = 1 := by
        simp [Set.mem_union, Set.mem_inter_iff, hu]
      rw [hmem]
      rw [hspec, Measure.dirac_apply' _ hs]
      by_cases hF : F' u ∈ s <;> simp [hF]
  have hF'_meas : Measurable F' := by
    apply measurable_of_isOpen
    intro s hs
    rw [hF'_pre s hs.measurableSet]
    refine MeasurableSet.union ?_ ?_
    · exact hN_meas.compl.inter
        ((κ2.measurable_coe hs.measurableSet) (measurableSet_singleton 1))
    · by_cases h : y0 ∈ s <;> simp [h, hN_meas]
  have hN_ae : ∀ᵐ u ∂ν, u ∉ N := by
    rw [ae_iff]
    simpa using hN_zero
  have hκ2_det : κ2 =ᵐ[ν] Kernel.deterministic F' hF'_meas := by
    filter_upwards [hN_ae] with u hu
    rw [hF'_spec u hu]
    rfl
  have hκ_det : κ =ᵐ[ν] Kernel.deterministic F' hF'_meas := hκ_eq.trans hκ2_det
  have hgraph : ν.map (fun u => (u, F' u)) = μ.map (fun p => (p.1, g p)) := by
    calc ν.map (fun u => (u, F' u))
        = ν ⊗ₘ Kernel.deterministic F' hF'_meas := (Measure.compProd_deterministic hF'_meas).symm
      _ = ν ⊗ₘ κ := (Measure.compProd_congr hκ_det).symm
      _ = μ.map (fun p => (p.1, g p)) := by
        change ν ⊗ₘ ProbabilityTheory.condDistrib g Prod.fst μ = _
        exact ProbabilityTheory.compProd_map_condDistrib
          (μ := μ) (X := Prod.fst) (Y := g)
          measurable_fst.aemeasurable hg.aemeasurable
  have hF'_eq_F : F' =ᵐ[ν] F := by
    filter_upwards [hK_ae, hN_ae] with u hKu hu
    have hdiracF : κ2 u = Measure.dirac (F u) := by
      apply Measure.ext
      intro s hs
      rw [hκ2_apply u hs, Measure.dirac_apply' _ hs]
      by_cases hFs : F u ∈ s
      · have hsub : {d | (u, d) ∈ E0} ⊆ {d | g (u, d) ∈ s} := by
          intro d hd
          have hd' : g (u, d) ∈ s := by
            rw [hE0_eq (u, d) hd]
            exact hFs
          exact hd' 
        have hle : (1 : ℝ≥0∞) ≤ K u {d | g (u, d) ∈ s} := by
          rw [← hKu]; exact measure_mono hsub
        have hle1 : K u {d | g (u, d) ∈ s} ≤ 1 := by
          calc K u {d | g (u, d) ∈ s} ≤ K u univ := measure_mono (subset_univ _)
            _ = 1 := by simp
        have hone : K u {d | g (u, d) ∈ s} = 1 := le_antisymm hle1 hle
        simp [hFs, hone]
      · have hdisj : {d | g (u, d) ∈ s} ⊆ {d | (u, d) ∉ E0} := by
          intro d hd hdE
          have hd' : g (u, d) ∈ s := hd
          have hFeq := hE0_eq (u, d) hdE
          exact hFs (hFeq ▸ hd')
        have hmeas : MeasurableSet {d : D | (u, d) ∈ E0} :=
          hE0_meas.preimage (measurable_const.prodMk measurable_id)
        have hzero : K u {d | (u, d) ∉ E0} = 0 := by
          have hcompl : K u {d | (u, d) ∉ E0} = K u {d | (u, d) ∈ E0}ᶜ := rfl
          rw [hcompl, measure_compl hmeas (measure_ne_top _ _), hKu]
          simp
        have hz : K u {d | g (u, d) ∈ s} = 0 := measure_mono_null hdisj hzero
        simp [hFs, hz]
    have hspec := hF'_spec u hu
    have hd : Measure.dirac (F' u) = Measure.dirac (F u) := by rw [← hspec, hdiracF]
    exact (dirac_eq_dirac_iff).mp hd
  exact ⟨F', hF'_meas, hF'_eq_F⟩

private lemma arrangedRowPM_map_evenCard_eq {n : ℕ} (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] :
    (arrangedRowPM μ : Measure (Fin (n + 1) → ℕ)).map
      (fun x : Fin (n + 1) → ℕ => (Finset.univ.filter fun i => Even (x i)).card) =
    μ.map (fun m : PointedMap n => ((codingSteps m).filter fun z : ℤ => Odd z).card) := by
  let U : Measure (Equiv.Perm (Fin (n + 1))) :=
    uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))
  let row : PointedMap n × Equiv.Perm (Fin (n + 1)) → (Fin (n + 1) → ℕ) :=
    fun mp => arrangedRowOf mp.1 mp.2
  let ecard : (Fin (n + 1) → ℕ) → ℕ := fun x =>
    (Finset.univ.filter fun i => Even (x i)).card
  let ocard : PointedMap n → ℕ := fun m =>
    ((codingSteps m).filter fun z : ℤ => Odd z).card
  have hrow : Measurable row := measurable_of_countable row
  have hecard : Measurable ecard := measurable_of_countable ecard
  have hocard : Measurable ocard := measurable_of_countable ocard
  calc
    (arrangedRowPM μ : Measure (Fin (n + 1) → ℕ)).map ecard
        = ((μ.prod U).map row).map ecard := rfl
    _ = (μ.prod U).map (ecard ∘ row) := by rw [Measure.map_map hecard hrow]
    _ = (μ.prod U).map (ocard ∘ Prod.fst) := by
          apply Measure.map_congr
          filter_upwards with mp
          exact arrangedRow_even_card_eq mp.1 mp.2
    _ = ((μ.prod U).map Prod.fst).map ocard := by
          rw [Measure.map_map hocard measurable_fst]
    _ = μ.map ocard := by
          rw [Measure.map_fst_prod, measure_univ, one_smul]


private abbrev LoopyY := C(I × I, ℝ) × MeasuredGHSpace.{0}

private abbrev LoopyZ := C(I × I, ℝ) × C(I, ℝ) × C(I, ℝ) × MeasuredGHSpace.{0}

section DiscreteMaps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
  {N : ℕ → ℕ} {μ : ∀ k, Measure (PointedMap (N k))} [∀ k, IsProbabilityMeasure (μ k)]
  {r : ℕ → ℝ}

/-- Theorem 2.3 jointly with Theorem 2.1(2). -/
theorem reduction_jointMapLimit_looptree_converges (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {a : ℝ} (ha : 0 ≤ a) (ha0 : T.β = 0 → a = 0)
    (hodd : ∀ ε : ℝ, 0 < ε → Tendsto (fun k =>
      μ k {m | ε < |(((codingSteps m).filter fun x => Odd x).card : ℝ) / (r k) ^ 2 - 2 * a * T.β|})
        atTop (𝓝 0)) :
    ∀ (φ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode), IsJointMapLimit μ r φ Λ →
      (∀ᵐ p ∂(Λ : Measure MapCode), ∀ s t : I,
        loopCode ((a + 1) / 2) p.1.1 (s, t) = looptreeDist ((a + 1) / 2) p.1.1 s t) ∧
      TendstoInDistribution
        (fun j (m : PointedMap (N (φ j))) =>
          ((m.code (r (φ j)), m.pointDistCode (r (φ j))),
            wordLooptreeMatrix (N (φ j)) (r (φ j)) m.treeCode.word,
            rescaledWordLooptree (N (φ j)) (r (φ j)) (hr (φ j)) m.treeCode.word,
            MeasuredGHSpace.scale (√(2 * r (φ j)))⁻¹
              (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hr (φ j))))) (mapSpace m)))
        atTop
        (fun p => ((p, labelsAboveMin p.1.2), loopCode ((a + 1) / 2) p.1.1,
          measuredPathLooptree ((a + 1) / 2) p.1.1, codeSpace p.2))
        (fun j => μ (φ j)) (Λ : Measure MapCode) := by
  classical
  intro φ Λ hΛ
  have hφ : StrictMono φ := hΛ.1
  obtain ⟨hLab, hPs, hTIDred, hResc, hTwo⟩ :=
    (reduction_jointMapLimit_theorem23 hT hX hint hQ hN hμ hr hr' hB).2 φ Λ hΛ
  let L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) := Λ.map Prod.fst
  have hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) (L : Measure _) := by
    simpa [L] using hLab
  let Q0 : Measure (D 1 ℝ) := (Q : Measure (D 1 ℝ)).map vervaatD
  have hfstL : (L : Measure (D 1 ℝ × C(I, ℝ))).map Prod.fst = Q0 := by
    simpa [Q0] using IsLabelledLaw.map_fst_eq hL
  have hNge1 : ∀ k, 1 ≤ N k := by
    intro k
    by_contra h
    have hN0 : N k = 0 := by have := hN.monotone (Nat.zero_le k); omega
    have hempty : (Set.univ : Set (PointedMap (N k))) = ∅ := by
      ext m
      exact ⟨fun _ => by have := m.one_le_edges; omega, fun h => h.elim⟩
    have h1 : μ k (Set.univ : Set (PointedMap (N k))) = 1 := measure_univ
    rw [hempty, measure_empty] at h1
    exact zero_ne_one h1
  have htree : ∀ k, ∃ ν : ProbabilityMeasure (Fin (N k + 1) → ℕ),
      (∀ᵐ x ∂(ν : Measure (Fin (N k + 1) → ℕ)), ∑ i, x i + 1 = N k + 1) ∧
      (∀ rr : ℝ, (bridgePathLaw (μ k) rr : Measure (D 1 ℝ)) =
        (arrangedLaw (ν : Measure (Fin (N k + 1) → ℕ))).map
          (fun ω : (Fin (N k + 1) → ℕ) × Equiv.Perm (Fin (N k + 1)) =>
            bridgePath (N k) rr (fun i : Fin (N k + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1))) ∧
      ((μ k).map (fun m : PointedMap (N k) => (m.treeCode.word, m.treeCode.label)) =
        (labelledWordLaw (ν : Measure (Fin (N k + 1) → ℕ)) minIndex).map
          (fun w => (rotatedWord minIndex w.1, fun i => if i < N k + 1 then w.2 i else 0))) := by
    intro k
    obtain ⟨ν, hνprob, hsum, hbridge, hrescaled, hjoint, hzero⟩ :=
      DependsOnFaceDegrees.exists_law_treeCode (hNge1 k) (μ k) (hμ k)
    let νp : ProbabilityMeasure (Fin (N k + 1) → ℕ) := ⟨ν, hνprob⟩
    exact ⟨νp, hsum, hbridge, hjoint⟩
  choose νraw hsum_raw hbridge_raw hjoint_raw using htree
  let ν' : ∀ k, ProbabilityMeasure (Fin (N k + 1) → ℕ) := fun k => arrangedWordPM (νraw k)
  have hν'eq : ∀ k, ν' k = arrangedRowPM (μ k) := by
    intro k
    exact arrangedWordPM_eq_arrangedRowPM (by have := hNge1 k; omega) (μ k) (νraw k)
      (hsum_raw k) (hbridge_raw k 1)
  have hexch : ∀ j (p : Equiv.Perm (Fin (N (φ j) + 1))),
      ((ν' (φ j) : Measure (Fin (N (φ j) + 1) → ℕ)).map (fun x => x ∘ p)) =
        (ν' (φ j) : Measure (Fin (N (φ j) + 1) → ℕ)) := by
    intro j p
    rw [hν'eq (φ j)]
    exact arrangedRowLaw_exchangeable (μ (φ j)) p
  have hsum_j : ∀ j, ∀ᵐ x ∂(ν' (φ j) : Measure (Fin (N (φ j) + 1) → ℕ)),
      ∑ i, x i = N (φ j) := by
    intro j
    rw [hν'eq (φ j)]
    exact arrangedRowPM_sum (μ (φ j))
  have hodd_measure : ∀ k (ε : ℝ),
      (ν' k : Measure (Fin (N k + 1) → ℕ))
        {x | ε < |((Finset.univ.filter fun i => Even (x i)).card : ℝ) / (r k) ^ 2 - 2 * a * T.β|} =
      (μ k) {m | ε < |(((codingSteps m).filter fun z : ℤ => Odd z).card : ℝ) /
        (r k) ^ 2 - 2 * a * T.β|} := by
    intro k ε
    rw [hν'eq k]
    let S : Set ℕ := {n | ε < |(n : ℝ) / (r k) ^ 2 - 2 * a * T.β|}
    have hS : MeasurableSet S := trivial
    have hmap := arrangedRowPM_map_evenCard_eq (μ k)
    have hmeas_e : Measurable (fun x : Fin (N k + 1) → ℕ =>
        (Finset.univ.filter fun i => Even (x i)).card) := measurable_of_countable _
    have hmeas_o : Measurable (fun m : PointedMap (N k) =>
        ((codingSteps m).filter fun z : ℤ => Odd z).card) := measurable_of_countable _
    have hEq := congrArg (fun η : Measure ℕ => η S) hmap
    rw [Measure.map_apply hmeas_e hS, Measure.map_apply hmeas_o hS] at hEq
    exact hEq
  have hodd_j : ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
      (ν' (φ j) : Measure (Fin (N (φ j) + 1) → ℕ))
        {x | ε < |((Finset.univ.filter fun i => Even (x i)).card : ℝ) /
          (r (φ j)) ^ 2 - 2 * a * T.β|}) atTop (𝓝 0) := by
    intro ε hε
    have h0 := (hodd ε hε).comp hφ.tendsto_atTop
    refine h0.congr' (Eventually.of_forall fun j => ?_)
    exact (hodd_measure (φ j) ε).symm
  have hB_step : ∀ k, (ν' k : Measure (Fin (N k + 1) → ℕ)).map
      (fun x : Fin (N k + 1) → ℕ => bridgePath (N k) (r k) (fun i => (x i : ℤ) - 1)) =
      (bridgePathLaw (μ k) (r k) : Measure (D 1 ℝ)) := by
    intro k
    rw [hν'eq k]
    exact arrangedRowPM_bridgePath_eq (μ k) (r k)
  have hB_seq : TendstoInDistribution
      (fun j (x : Fin (N (φ j) + 1) → ℕ) =>
        bridgePath (N (φ j)) (r (φ j)) (fun i => (x i : ℤ) - 1))
      atTop id (fun j => (ν' (φ j) : Measure (Fin (N (φ j) + 1) → ℕ))) (Q : Measure (D 1 ℝ)) := by
    refine ⟨fun j => (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
    have hseq : (fun j => (⟨(ν' (φ j) : Measure (Fin (N (φ j) + 1) → ℕ)).map
        (fun x : Fin (N (φ j) + 1) → ℕ =>
          bridgePath (N (φ j)) (r (φ j)) (fun i => (x i : ℤ) - 1)), inferInstance⟩ :
        ProbabilityMeasure (D 1 ℝ))) =
        fun j => bridgePathLaw (μ (φ j)) (r (φ j)) := by
      funext j
      apply ProbabilityMeasure.toMeasure_injective
      exact hB_step (φ j)
    rw [hseq]
    have hQid : (⟨(Q : Measure (D 1 ℝ)).map id, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ)) = Q := by
      apply ProbabilityMeasure.toMeasure_injective
      simp
    rw [hQid]
    exact hB.comp hφ.tendsto_atTop
  have hNcomp : Tendsto (fun j => N (φ j)) atTop atTop :=
    hN.tendsto_atTop.comp hφ.tendsto_atTop
  have hloop := labelledBridge_looptree_converges_array
    (N := fun j => N (φ j)) (ν := fun j => ν' (φ j)) (r := fun j => r (φ j))
    hT hX hint hQ hL hNcomp hexch hsum_j (fun j => hr (φ j))
    (hr'.comp hφ.tendsto_atTop) hB_seq ha ha0 hodd_j
  obtain ⟨hloop_dist, hloop_TID⟩ := hloop
  let c : ℝ := (a + 1) / 2
  let G : D 1 ℝ → LoopyY := fun f => (loopCode c f, measuredPathLooptree c f)
  let projD : (D 1 ℝ × C(I, ℝ)) × LoopyY → D 1 ℝ × LoopyY := fun q => (q.1.1, q.2)
  have hprojD_cont : Continuous projD :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hlimFull_ae : AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) => (p, G p.1)) (L : Measure _) := by
    simpa [G, c, LoopyY] using hloop_TID.aemeasurable_limit
  have hG_L : AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) => G p.1) (L : Measure _) :=
    measurable_snd.comp_aemeasurable hlimFull_ae
  let gmk : D 1 ℝ × C(I, ℝ) → LoopyY := hG_L.mk (fun p => G p.1)
  have hgmk_meas : Measurable gmk := hG_L.measurable_mk
  have hgmk_eq : gmk =ᵐ[(L : Measure _)] fun p => G p.1 := hG_L.ae_eq_mk.symm
  let : Nonempty (D 1 ℝ) := ⟨⟨fun _ => 0, IsCadlag.const⟩⟩
  let : Nonempty LoopyY := ⟨(0, (labelledLooptree (⟨fun _ => 0, IsCadlag.const⟩, (0 : C(I, ℝ)))).2.1)⟩
  obtain ⟨Gm, hGm_meas, hGm_eq⟩ := exists_measurable_factor_of_fiber_constant
    (μ := (L : Measure (D 1 ℝ × C(I, ℝ)))) (F := G) (g := gmk) hgmk_meas hgmk_eq
  have hGm_Q : Gm =ᵐ[Q0] G := by
    simpa [Q0, hfstL] using hGm_eq
  have hqmpL : QuasiMeasurePreserving Prod.fst (L : Measure (D 1 ℝ × C(I, ℝ))) Q0 :=
    ⟨measurable_fst, by rw [hfstL]⟩
  have hGm_L : ∀ᵐ p ∂(L : Measure (D 1 ℝ × C(I, ℝ))), Gm p.1 = G p.1 :=
    hqmpL.ae hGm_Q
  have hLlim_eq : (L : Measure (D 1 ℝ × C(I, ℝ))).map (fun p => (p.1, G p.1)) =
      Q0.map (fun f : D 1 ℝ => (f, Gm f)) := by
    have hmap1 : (L : Measure (D 1 ℝ × C(I, ℝ))).map (fun p => (p.1, G p.1)) =
        (L : Measure (D 1 ℝ × C(I, ℝ))).map (fun p => (p.1, Gm p.1)) := by
      apply Measure.map_congr
      filter_upwards [hGm_L] with p hp
      simp [hp]
    calc
      (L : Measure (D 1 ℝ × C(I, ℝ))).map (fun p => (p.1, G p.1))
          = (L : Measure (D 1 ℝ × C(I, ℝ))).map (fun p => (p.1, Gm p.1)) := hmap1
      _ = ((L : Measure (D 1 ℝ × C(I, ℝ))).map Prod.fst).map
            (fun f : D 1 ℝ => (f, Gm f)) := by
              exact (Measure.map_map (measurable_id.prodMk hGm_meas) measurable_fst).symm
      _ = Q0.map (fun f : D 1 ℝ => (f, Gm f)) := by rw [hfstL]
  have hloop_proj_TID := hloop_TID.continuous_comp hprojD_cont
  have hloop_proj_tend := hloop_proj_TID.tendsto
  let src : ∀ j, ((Fin (N (φ j) + 1) → ℕ) × (Fin (N (φ j) + 1) → ℤ)) →
      (D 1 ℝ × C(I, ℝ)) × LoopyY := fun j p =>
    let w := bridgeExcursionWord p.1
    ((bridgePath (N (φ j)) (r (φ j)) (fun i : Fin (N (φ j) + 1) => (w i : ℤ) - 1),
      gridPath (N (φ j)) fun i => if hi : i < N (φ j) + 1 then
        (p.2 ⟨i, hi⟩ : ℝ) / √(2 * r (φ j)) else 0),
     (wordLooptreeMatrix (N (φ j)) (r (φ j)) w,
      rescaledWordLooptree (N (φ j)) (r (φ j)) (hr (φ j)) w))
  have hsrc_fun : (fun j (p : (Fin (N (φ j) + 1) → ℕ) × (Fin (N (φ j) + 1) → ℤ)) =>
      projD (src j p)) = (fun j p => looptreePathCoord (r (φ j)) (hr (φ j))
        (rowFin (n := N (φ j)) (bridgeExcursionWord p.1))) := by
    funext j p
    have hw : rowExtend (rowFin (n := N (φ j)) (bridgeExcursionWord p.1)) = bridgeExcursionWord p.1 := by
      change rowExtend (fun i : Fin (N (φ j) + 1) => bridgeExcursionWord p.1 i.1) =
        bridgeExcursionWord p.1
      exact bridgeExcursionWord_extend (n := N (φ j)) (x := p.1)
    simp [src, projD, looptreePathCoord, rowFin, hw]
  let Fcoord : ∀ j, (Fin (N (φ j) + 1) → ℕ) → D 1 ℝ × LoopyY :=
    fun j w => looptreePathCoord (r (φ j)) (hr (φ j)) w
  have hFcoord_meas : ∀ j, Measurable (Fcoord j) :=
    fun j => measurable_looptreePathCoord (r (φ j)) (hr (φ j))
  have hsrc_good : ∀ j,
      (goodLabelledBridgeLaw (ν' (φ j)) : Measure
          ((Fin (N (φ j) + 1) → ℕ) × (Fin (N (φ j) + 1) → ℤ))).map
        (fun p => projD (src j p)) =
      (ν' (φ j) : Measure (Fin (N (φ j) + 1) → ℕ)).map
        (fun x => Fcoord j (rowFin (n := N (φ j)) (bridgeExcursionWord x))) := by
    intro j
    let g0 : (Fin (N (φ j) + 1) → ℕ) → D 1 ℝ × LoopyY :=
      fun x => Fcoord j (rowFin (n := N (φ j)) (bridgeExcursionWord x))
    have hg0_meas : Measurable g0 := measurable_of_countable g0
    have hfst_eq := goodLabelledBridgeLaw_fst_eq (ν' (φ j)) (hexch j) (hsum_j j)
    have h1 : Measure.map (fun p : (Fin (N (φ j) + 1) → ℕ) × (Fin (N (φ j) + 1) → ℤ) =>
          projD (src j p)) (goodLabelledBridgeLaw (ν' (φ j)) : Measure _) =
        Measure.map (fun p : (Fin (N (φ j) + 1) → ℕ) × (Fin (N (φ j) + 1) → ℤ) =>
          g0 p.1) (goodLabelledBridgeLaw (ν' (φ j)) : Measure _) := by
      apply Measure.map_congr
      filter_upwards with p
      have := congrFun (congrFun hsrc_fun j) p
      simpa [g0, Function.comp_def] using this
    have h2 : Measure.map (fun p : (Fin (N (φ j) + 1) → ℕ) × (Fin (N (φ j) + 1) → ℤ) =>
          g0 p.1) (goodLabelledBridgeLaw (ν' (φ j)) : Measure _) =
        (ν' (φ j) : Measure _).map g0 := by
      let Ggood : Measure ((Fin (N (φ j) + 1) → ℕ) × (Fin (N (φ j) + 1) → ℤ)) :=
        goodLabelledBridgeLaw (ν' (φ j))
      let fstF : ((Fin (N (φ j) + 1) → ℕ) × (Fin (N (φ j) + 1) → ℤ)) →
          (Fin (N (φ j) + 1) → ℕ) := Prod.fst
      have hm : Measure.map (fun p : (Fin (N (φ j) + 1) → ℕ) × (Fin (N (φ j) + 1) → ℤ) =>
          g0 p.1) Ggood = Measure.map g0 (Measure.map fstF Ggood) := by
        simpa [fstF, Function.comp_def] using
          (Measure.map_map hg0_meas measurable_fst (μ := Ggood)).symm
      rw [hm, show Measure.map fstF Ggood = (ν' (φ j) : Measure _) from hfst_eq]
    exact h1.trans h2
  have hsrc_mu : ∀ j,
      (ν' (φ j) : Measure (Fin (N (φ j) + 1) → ℕ)).map
        (fun x => Fcoord j (rowFin (n := N (φ j)) (bridgeExcursionWord x))) =
      (μ (φ j)).map (fun m : PointedMap (N (φ j)) =>
        Fcoord j (rowFin (n := N (φ j)) m.treeCode.word)) := by
    intro j
    let νA : Measure (Fin (N (φ j) + 1) → ℕ) := arrangedWordPM (νraw (φ j))
    let νM : Measure (PointedMap (N (φ j))) := μ (φ j)
    let fstep : (Fin (N (φ j) + 1) → ℕ) → Fin (N (φ j) + 1) → ℕ :=
      fun x => rowFin (n := N (φ j)) (bridgeExcursionWord x)
    have hfstep : Measurable fstep := measurable_of_countable _
    have hwlaw : Measure.map (fun m : PointedMap (N (φ j)) =>
          rowFin (n := N (φ j)) m.treeCode.word) νM =
        Measure.map (fun x => rowFin (n := N (φ j)) (bridgeExcursionWord x)) νA :=
      map_treeCode_wordFin_eq (μ (φ j)) (νraw (φ j)) (hjoint_raw (φ j))
    have h1 : (ν' (φ j) : Measure (Fin (N (φ j) + 1) → ℕ)).map
          (fun x => Fcoord j (fstep x)) =
        Measure.map (Fcoord j) (Measure.map fstep νA) := by
      change Measure.map (fun x => Fcoord j (fstep x)) νA =
        Measure.map (Fcoord j) (Measure.map fstep νA)
      simpa [Function.comp_def] using
        (Measure.map_map (hFcoord_meas j) hfstep (μ := νA)).symm
    have h2 : Measure.map fstep νA =
        Measure.map (fun m : PointedMap (N (φ j)) => rowFin (n := N (φ j)) m.treeCode.word) νM :=
      hwlaw.symm
    have h3 : Measure.map (Fcoord j)
          (Measure.map (fun m : PointedMap (N (φ j)) => rowFin (n := N (φ j)) m.treeCode.word) νM) =
        Measure.map (fun m : PointedMap (N (φ j)) => Fcoord j (rowFin (n := N (φ j)) m.treeCode.word)) νM := by
      simpa [Function.comp_def] using
        (Measure.map_map (hFcoord_meas j) (measurable_of_countable (fun m : PointedMap (N (φ j)) => rowFin (n := N (φ j)) m.treeCode.word)) (μ := νM))
    exact h1.trans (congrArg (fun η => Measure.map (Fcoord j) η) h2 |>.trans h3)
  have hOpenY : OpensMeasurableSpace (D 1 ℝ × LoopyY) := inferInstance
  let X' : ∀ j, PointedMap (N (φ j)) → D 1 ℝ × LoopyY :=
    fun j m => Fcoord j (rowFin (n := N (φ j)) m.treeCode.word)
  have hX'_TID : TendstoInDistribution X' atTop
      (fun f : D 1 ℝ => (f, Gm f)) (fun j => μ (φ j)) Q0 := by
    refine ⟨fun j => (measurable_of_countable _).aemeasurable,
      (measurable_id.prodMk hGm_meas).aemeasurable, ?_⟩
    have hlim_pm : (⟨Q0.map (fun f : D 1 ℝ => (f, Gm f)), inferInstance⟩ :
        ProbabilityMeasure (D 1 ℝ × LoopyY)) =
        ⟨(L : Measure (D 1 ℝ × C(I, ℝ))).map (fun p => (p.1, G p.1)), inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      exact hLlim_eq.symm
    rw [hlim_pm]
    refine hloop_proj_tend.congr' (Eventually.of_forall fun j => ?_)
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (fun p => projD (src j p)) (goodLabelledBridgeLaw (ν' (φ j)) : Measure _) =
      (μ (φ j)).map (X' j)
    rw [hsrc_good j, hsrc_mu j]
  let P' : ∀ j, PointedMap (N (φ j)) → D 1 ℝ × LoopyY := X'
  let P : ∀ j, PointedMap (N (φ j)) → D 1 ℝ × LoopyY :=
    fun j m => (((m.code (r (φ j))).1.1), (P' j m).2)
  have hP'_meas : ∀ j, Measurable (P' j) := fun j => measurable_of_countable _
  have hP_meas : ∀ j, Measurable (P j) := fun j => measurable_of_countable _
  have hdist_bound : ∀ j (m : PointedMap (N (φ j))),
      dist (P j m) (P' j m) ≤ 2 / ((N (φ j) : ℝ) + 1) + 2 / r (φ j) := by
    intro j m
    have hbound := dist_mapPath_bridge_le (n := N (φ j)) (hNge1 (φ j)) (hr (φ j)) m
    rw [Prod.dist_eq]
    have hP1 : (P j m).1 = wordPath (N (φ j) + 1) (r (φ j)) m.treeCode.word := rfl
    have hP'1 : (P' j m).1 = bridgePath (N (φ j)) (r (φ j))
        (fun i : Fin (N (φ j) + 1) => (m.treeCode.word i.1 : ℤ) - 1) := by
      simp [P', X', Fcoord, looptreePathCoord, rowFin]
    have hP2 : dist (P j m).2 (P' j m).2 = 0 := dist_self _
    rw [hP1, hP'1, hP2, max_eq_left dist_nonneg, dist_comm]
    exact hbound
  have hdist_tail : ∀ ε > 0, Tendsto (fun j => (μ (φ j))
      {m : PointedMap (N (φ j)) | ε ≤ dist (P j m) (P' j m)}) atTop (𝓝 0) := by
    intro ε hε
    have hNreal : Tendsto (fun j : ℕ => ((N (φ j) : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hNcomp
    have hbound0 : Tendsto (fun j : ℕ =>
        2 / ((N (φ j) : ℝ) + 1) + 2 / r (φ j)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => 2 / (((N (φ j) : ℝ) + 1))) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (2 : ℝ))).div_atTop (hNreal.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun j : ℕ => 2 / r (φ j)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (2 : ℝ))).div_atTop (hr'.comp hφ.tendsto_atTop)
      simpa using h1.add h2
    have hev : ∀ᶠ j in atTop, 2 / ((N (φ j) : ℝ) + 1) + 2 / r (φ j) < ε :=
      hbound0.eventually (gt_mem_nhds hε)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with j hj
    have hzero : (μ (φ j)) {m : PointedMap (N (φ j)) | ε ≤ dist (P j m) (P' j m)} = 0 := by
      have hsub : {m : PointedMap (N (φ j)) | ε ≤ dist (P j m) (P' j m)} ⊆ ∅ := by
        intro m hm
        have hle := hdist_bound j m
        exact not_lt_of_ge hm (hle.trans_lt hj)
      rw [Set.subset_empty_iff.mp hsub, measure_empty]
    exact hzero.symm
  have hWV_TID : TendstoInDistribution (fun j (m : PointedMap (N (φ j))) => P j m)
      atTop (fun f : D 1 ℝ => (f, Gm f)) (fun j => μ (φ j)) Q0 :=
    tendstoInDistribution_of_tendsto_measure_dist (X := P') (Y := P)
      (Z := fun f : D 1 ℝ => (f, Gm f)) (μ := fun j => μ (φ j)) (Q := Q0)
      hX'_TID hdist_tail (fun j => (hP_meas j).aemeasurable)
  let fun1 : (MapCode × C(I, ℝ) × MeasuredGHSpace.{0}) → D 1 ℝ × LoopyZ :=
    fun q => (q.1.1.1, (q.1.2, (q.1.1.2, (q.2.1, q.2.2))))
  have hfun1_cont : Continuous fun1 := by fun_prop
  have hWZ_TID := hTIDred.continuous_comp hfun1_cont
  have hWZ_tend := hWZ_TID.tendsto
  let μXZ : ProbabilityMeasure (D 1 ℝ × LoopyZ) :=
    ⟨(Λ : Measure MapCode).map (fun p : MapCode =>
      fun1 (p, labelsAboveMin p.1.2, codeSpace p.2)), inferInstance⟩
  have hpathΛ : (Λ : Measure MapCode).map (fun p : MapCode => p.1.1) = Q0 := by
    calc
      (Λ : Measure MapCode).map (fun p : MapCode => p.1.1)
          = ((Λ : Measure MapCode).map Prod.fst).map (fun q : D 1 ℝ × C(I, ℝ) => q.1) := by
              rw [Measure.map_map measurable_fst measurable_fst]
              rfl
      _ = (L : Measure (D 1 ℝ × C(I, ℝ))).map Prod.fst := rfl
      _ = Q0 := hfstL
  have hinner_ae : AEMeasurable (fun p : MapCode =>
      fun1 (p, labelsAboveMin p.1.2, codeSpace p.2)) (Λ : Measure MapCode) :=
    hfun1_cont.measurable.comp_aemeasurable hTIDred.aemeasurable_limit
  have hμXZ_fst : μXZ.map Prod.fst = (⟨Q0, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Λ : Measure MapCode).map (fun p : MapCode =>
      fun1 (p, labelsAboveMin p.1.2, codeSpace p.2))).map Prod.fst = Q0
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hinner_ae]
    change (Λ : Measure MapCode).map (fun p : MapCode => p.1.1) = Q0
    exact hpathΛ
  let Ws : ∀ j, PointedMap (N (φ j)) → D 1 ℝ := fun j m => (m.code (r (φ j))).1.1
  let Vs : ∀ j, PointedMap (N (φ j)) → LoopyY := fun j m => (P j m).2
  let Zs : ∀ j, PointedMap (N (φ j)) → LoopyZ := fun j m =>
    ((m.code (r (φ j))).2, ((m.code (r (φ j))).1.2,
      (m.pointDistCode (r (φ j)),
       MeasuredGHSpace.scale (√(2 * r (φ j)))⁻¹
         (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hr (φ j))))) (mapSpace m))))
  have hOpenZ : OpensMeasurableSpace (D 1 ℝ × LoopyZ) := inferInstance
  let srcZ : ∀ j, PointedMap (N (φ j)) → D 1 ℝ × LoopyZ := fun j m => (Ws j m, Zs j m)
  have hWZ_glue : Tendsto (fun j =>
      ProbabilityMeasure.map (⟨μ (φ j), inferInstance⟩ :
        ProbabilityMeasure (PointedMap (N (φ j)))) (srcZ j)) atTop
      (𝓝 μXZ) := by
    have h := hWZ_TID.tendsto
    refine h.congr' (Eventually.of_forall fun j => ?_)
    apply ProbabilityMeasure.toMeasure_injective
    change (μ (φ j)).map (fun m => fun1 (m.code (r (φ j)), m.pointDistCode (r (φ j)),
        MeasuredGHSpace.scale (√(2 * r (φ j)))⁻¹
          (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hr (φ j))))) (mapSpace m))) =
      (μ (φ j)).map (srcZ j)
    apply Measure.map_congr
    filter_upwards with m
    simp [fun1, Ws, Zs, srcZ]
  let srcV : ∀ j, PointedMap (N (φ j)) → D 1 ℝ × LoopyY := fun j m => (Ws j m, Vs j m)
  have hWV_glue : Tendsto (fun j =>
      ProbabilityMeasure.map (⟨μ (φ j), inferInstance⟩ :
        ProbabilityMeasure (PointedMap (N (φ j)))) (srcV j)) atTop
      (𝓝 ((μXZ.map Prod.fst).map (fun x : D 1 ℝ => (x, Gm x)))) := by
    have h := hWV_TID.tendsto
    have hlim : (μXZ.map Prod.fst).map (fun x : D 1 ℝ => (x, Gm x)) =
        ProbabilityMeasure.map (⟨Q0, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ))
          (fun f : D 1 ℝ => (f, Gm f)) := by
      rw [hμXZ_fst]
    rw [hlim]
    refine h.congr' (Eventually.of_forall fun j => ?_)
    apply ProbabilityMeasure.toMeasure_injective
    change (μ (φ j)).map (fun m => P j m) = (μ (φ j)).map (srcV j)
    apply Measure.map_congr
    filter_upwards with m
    rfl
  have hglue := tendsto_joint_of_graph_limit
    (Ω := fun j => PointedMap (N (φ j)))
    (μs := fun j => (⟨μ (φ j), inferInstance⟩ : ProbabilityMeasure (PointedMap (N (φ j)))))
    (X := D 1 ℝ) (Y := LoopyY) (Z := LoopyZ)
    (Ws := Ws) (Vs := Vs) (Zs := Zs)
    (fun j => measurable_of_countable _) (fun j => measurable_of_countable _)
    (fun j => measurable_of_countable _) hGm_meas (μXZ := μXZ) hWV_glue hWZ_glue
  let qlim : MapCode → ((D 1 ℝ × LoopyY) × LoopyZ) := fun p =>
    ((p.1.1, Gm p.1.1), (p.2, (p.1.2, (labelsAboveMin p.1.2, codeSpace p.2))))
  have hglue_eq : Tendsto (fun j =>
      ProbabilityMeasure.map (⟨μ (φ j), inferInstance⟩ :
        ProbabilityMeasure (PointedMap (N (φ j))))
        (fun m => ((Ws j m, Vs j m), Zs j m))) atTop
      (𝓝 (⟨(Λ : Measure MapCode).map qlim, inferInstance⟩ :
        ProbabilityMeasure ((D 1 ℝ × LoopyY) × LoopyZ))) := by
    have h := hglue
    have hmap_meas : Measurable (fun p : D 1 ℝ × LoopyZ => ((p.1, Gm p.1), p.2)) :=
      (measurable_fst.prodMk (hGm_meas.comp measurable_fst)).prodMk measurable_snd
    have hlim : μXZ.map (fun p : D 1 ℝ × LoopyZ => ((p.1, Gm p.1), p.2)) =
        (⟨(Λ : Measure MapCode).map qlim, inferInstance⟩ :
          ProbabilityMeasure ((D 1 ℝ × LoopyY) × LoopyZ)) := by
      apply ProbabilityMeasure.toMeasure_injective
      change ((Λ : Measure MapCode).map (fun p : MapCode =>
        fun1 (p, labelsAboveMin p.1.2, codeSpace p.2))).map
        (fun p : D 1 ℝ × LoopyZ => ((p.1, Gm p.1), p.2)) =
        (Λ : Measure MapCode).map qlim
      rw [AEMeasurable.map_map_of_aemeasurable hmap_meas.aemeasurable hinner_ae]
      apply Measure.map_congr
      filter_upwards with p
      simp [qlim, fun1, LoopyZ]
    rw [hlim] at h
    exact h
  have hlab_ae : AEMeasurable (fun p : MapCode => labelsAboveMin p.1.2) (Λ : Measure MapCode) :=
    (continuous_fst.comp continuous_snd).measurable.comp_aemeasurable hTIDred.aemeasurable_limit
  have hpathGm_meas : Measurable (fun p : MapCode => (p.1.1, Gm p.1.1)) :=
    ((measurable_fst.comp measurable_fst).prodMk
      (hGm_meas.comp (measurable_fst.comp measurable_fst)))
  have hp2_ae : AEMeasurable (fun p : MapCode => p.2) (Λ : Measure MapCode) :=
    measurable_snd.aemeasurable
  have hplab_ae : AEMeasurable (fun p : MapCode => p.1.2) (Λ : Measure MapCode) :=
    (measurable_snd.comp measurable_fst).aemeasurable
  have hcode_ae : AEMeasurable (fun p : MapCode => codeSpace p.2) (Λ : Measure MapCode) :=
    (measurable_codeSpace.comp measurable_snd).aemeasurable
  have hZinf_ae : AEMeasurable (fun p : MapCode =>
      (p.2, (p.1.2, (labelsAboveMin p.1.2, codeSpace p.2)))) (Λ : Measure MapCode) :=
    hp2_ae.prodMk (hplab_ae.prodMk (hlab_ae.prodMk hcode_ae))
  have hqlim_ae : AEMeasurable qlim (Λ : Measure MapCode) :=
    hpathGm_meas.aemeasurable.prodMk hZinf_ae
  have hq_meas : ∀ j, Measurable (fun m : PointedMap (N (φ j)) =>
      ((Ws j m, Vs j m), Zs j m)) := fun j => measurable_of_countable _
  have hglue_TID : TendstoInDistribution
      (fun j (m : PointedMap (N (φ j))) => ((Ws j m, Vs j m), Zs j m))
      atTop qlim (fun j => μ (φ j)) (Λ : Measure MapCode) :=
    ⟨fun j => (hq_meas j).aemeasurable, hqlim_ae, hglue_eq⟩
  let O := (MapCode × C(I, ℝ)) × (C(I × I, ℝ) × (MeasuredGHSpace.{0} × MeasuredGHSpace.{0}))
  let asm : ((D 1 ℝ × LoopyY) × LoopyZ) → O := fun q =>
    ((((q.1.1, q.2.2.1), q.2.1), q.2.2.2.1), (q.1.2.1, (q.1.2.2, q.2.2.2.2)))
  have hasm_cont : Continuous asm := by fun_prop
  have hdistΛ : ∀ᵐ p ∂(Λ : Measure MapCode), ∀ s t : I,
      loopCode ((a + 1) / 2) p.1.1 (s, t) = looptreeDist ((a + 1) / 2) p.1.1 s t := by
    have h := ae_of_ae_map (μ := (Λ : Measure MapCode)) (f := Prod.fst)
      measurable_fst.aemeasurable hloop_dist
    simpa [c] using h
  have hGm_Λ : ∀ᵐ p ∂(Λ : Measure MapCode), Gm p.1.1 = G p.1.1 := by
    have htmp : ∀ᵐ f ∂(Λ : Measure MapCode).map (fun p : MapCode => p.1.1), Gm f = G f := by
      rw [hpathΛ]
      exact hGm_Q
    have hfpath : AEMeasurable (fun p : MapCode => p.1.1) (Λ : Measure MapCode) :=
      (continuous_fst.comp continuous_fst).measurable.aemeasurable
    exact ae_of_ae_map hfpath htmp
  have hfinal_TID := hglue_TID.continuous_comp hasm_cont
  refine ⟨hdistΛ, ?_⟩
  refine hfinal_TID.congr (fun j => Eventually.of_forall fun m => ?_) ?_
  · have hw : rowExtend (rowFin (n := N (φ j)) m.treeCode.word) = m.treeCode.word := by
      change rowExtend (fun i : Fin (N (φ j) + 1) => m.treeCode.word i.1) = m.treeCode.word
      exact treeCode_word_extend m
    simp [asm, Ws, Vs, Zs, P, P', X', Fcoord, looptreePathCoord, rowFin, hw]
  · filter_upwards [hGm_Λ] with p hp
    simp [asm, qlim, G, hp, c]
end DiscreteMaps

end LevyMaps
