module

public import LevyMaps.Proofs.Theorem12.CutoffCodes
public import LevyMaps.Geometry.CycleDistance
public import LevyMaps.Proofs.Theorem12.WordPath
public import LevyMaps.Proofs.Levy.Oscillation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import BGW.Skorokhod.PolishTightness

/-!
# The looptree distance of a word: triangle inequality and modulus
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory BGW.Skorokhod

private lemma wordResidual_mem_Icc (k : ℕ → ℕ) (i b : ℕ) :
    (wordResidual k i b : ℝ) ∈ Set.Icc (0 : ℝ) (k i) := by
  constructor
  · exact Nat.cast_nonneg _
  · have hle := wordResidual_le k i b
    by_cases hk : k i = 0
    · have hzero : wordResidual k i b = 0 := by
        rw [hk] at hle
        simpa using hle
      simp [hzero, hk]
    · have hcast : (wordResidual k i b : ℝ) ≤ ((k i - 1 : ℕ) : ℝ) := by
        exact_mod_cast hle
      have hsub : ((k i - 1 : ℕ) : ℝ) ≤ (k i : ℝ) := by
        exact_mod_cast Nat.sub_le (k i) 1
      exact hcast.trans hsub

private lemma wordLoopTerm_eq_cycleDist (k : ℕ → ℕ) (a b i : ℕ) :
    min (residualGap k a b i) ((k i : ℝ) - residualGap k a b i) =
      CycleDistance.cycleDist (k i : ℝ) (wordResidual k i a : ℝ)
        (wordResidual k i b : ℝ) := rfl

private lemma residualGap_min_max (k : ℕ → ℕ) (a b i : ℕ) :
    residualGap k (min a b) (max a b) i = residualGap k a b i := by
  by_cases hab : a ≤ b
  · rw [min_eq_left hab, max_eq_right hab]
  · have hba : b ≤ a := le_of_not_ge hab
    rw [min_eq_right hba, max_eq_left hba]
    simp only [residualGap, abs_sub_comm]

private lemma wordLoopTerm_min_max_eq (k : ℕ → ℕ) (a b i : ℕ) :
    min (residualGap k (min a b) (max a b) i)
        ((k i : ℝ) - residualGap k (min a b) (max a b) i) =
      CycleDistance.cycleDist (k i : ℝ) (wordResidual k i a : ℝ)
        (wordResidual k i b : ℝ) := by
  have h : min (residualGap k (min a b) (max a b) i)
      ((k i : ℝ) - residualGap k (min a b) (max a b) i) =
      min (residualGap k a b i) ((k i : ℝ) - residualGap k a b i) := by
    rw [residualGap_min_max]
  rw [h, wordLoopTerm_eq_cycleDist]

private lemma wordLoopTerm_triangle (k : ℕ → ℕ) (s t u i : ℕ) :
    min (residualGap k (min s u) (max s u) i)
        ((k i : ℝ) - residualGap k (min s u) (max s u) i) ≤
      min (residualGap k (min s t) (max s t) i)
          ((k i : ℝ) - residualGap k (min s t) (max s t) i) +
        min (residualGap k (min t u) (max t u) i)
          ((k i : ℝ) - residualGap k (min t u) (max t u) i) := by
  rw [wordLoopTerm_min_max_eq k s u i, wordLoopTerm_min_max_eq k s t i,
    wordLoopTerm_min_max_eq k t u i]
  exact CycleDistance.cycleDist_triangle (wordResidual_mem_Icc k i s)
    (wordResidual_mem_Icc k i t) (wordResidual_mem_Icc k i u)

private lemma residualGap_eq_zero_of_b_le {k : ℕ → ℕ} {a b i : ℕ}
    (hab : a ≤ b) (hbi : b ≤ i) : residualGap k a b i = 0 := by
  have hia : ¬ i < a := by omega
  have hib : ¬ i < b := by omega
  simp [residualGap, wordResidual, hia, hib]

private lemma wordLoopDist_eq_sum_range_of_le (k : ℕ → ℕ) {a b M : ℕ}
    (hab : a ≤ b) (hbM : b ≤ M) :
    wordLoopDist k a b =
      ∑ i ∈ Finset.range M,
        min (residualGap k a b i) ((k i : ℝ) - residualGap k a b i) := by
  rw [wordLoopDist]
  apply Finset.sum_subset (Finset.range_subset_range.mpr hbM)
  intro i _ hi
  have hbi : b ≤ i := by
    by_contra hlt
    exact hi (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
  rw [residualGap_eq_zero_of_b_le hab hbi, sub_zero]
  simp

private lemma wordLoopDist_le_sum_residualGap (k : ℕ → ℕ) (s t : ℕ) :
    wordLoopDist k s t ≤ ∑ i ∈ Finset.range t, residualGap k s t i := by
  rw [wordLoopDist]
  exact Finset.sum_le_sum fun _ _ => min_le_left _ _

theorem wordLoopDist_self (k : ℕ → ℕ) (s : ℕ) : wordLoopDist k s s = 0 := by
  simp [wordLoopDist, residualGap]

theorem wordLoopDist_nonneg (k : ℕ → ℕ) (s t : ℕ) : 0 ≤ wordLoopDist k s t := by
  rw [wordLoopDist]
  apply Finset.sum_nonneg
  intro i _
  rw [wordLoopTerm_eq_cycleDist]
  exact CycleDistance.cycleDist_nonneg (wordResidual_mem_Icc k i s)
    (wordResidual_mem_Icc k i t)

/-- The triangle inequality, for the distance extended by symmetry. -/
theorem wordLoopDist_triangle (k : ℕ → ℕ) (s t u : ℕ) :
    wordLoopDist k (min s u) (max s u) ≤
      wordLoopDist k (min s t) (max s t) + wordLoopDist k (min t u) (max t u) := by
  let M : ℕ := max s (max t u)
  have hsM : s ≤ M := le_max_left s (max t u)
  have htM : t ≤ M := (le_max_left t u).trans (le_max_right s (max t u))
  have huM : u ≤ M := (le_max_right t u).trans (le_max_right s (max t u))
  have hsu : min s u ≤ max s u := (min_le_left s u).trans (le_max_left s u)
  have hst : min s t ≤ max s t := (min_le_left s t).trans (le_max_left s t)
  have htu : min t u ≤ max t u := (min_le_left t u).trans (le_max_left t u)
  have hmsu : max s u ≤ M := max_le hsM huM
  have hmst : max s t ≤ M := max_le hsM htM
  have hmtu : max t u ≤ M := max_le htM huM
  rw [wordLoopDist_eq_sum_range_of_le k hsu hmsu,
    wordLoopDist_eq_sum_range_of_le k hst hmst,
    wordLoopDist_eq_sum_range_of_le k htu hmtu,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => wordLoopTerm_triangle k s t u i

/-- The positions of one piece of a path are close in the looptree. -/
theorem wordLoopDist_le_of_osc (k : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) {h : ℤ}
    (hosc : ∀ u, s ≤ u → u ≤ t → wordWalk k s - wordWalk k u ≤ h ∧ wordWalk k t - wordWalk k u ≤ h) :
    wordLoopDist k s t ≤ 2 * h := by
  have hsum_gap : wordLoopDist k s t ≤ ∑ i ∈ Finset.range t, residualGap k s t i :=
    wordLoopDist_le_sum_residualGap k s t
  obtain ⟨u, humem, hueq⟩ := Finset.exists_mem_eq_inf'
    (s := insert t (Finset.Icc s t)) (Finset.insert_nonempty _ _) (wordWalk k)
  have hsu : s ≤ u ∧ u ≤ t := by
    rcases Finset.mem_insert.mp humem with rfl | hmem
    · exact ⟨hst, le_rfl⟩
    · exact Finset.mem_Icc.mp hmem
  have hosc_s := (hosc u hsu.1 hsu.2).1
  have hosc_t := (hosc u hsu.1 hsu.2).2
  have hinf_eq : wordInf k s t = wordWalk k u := hueq
  have hint : wordWalk k s - max (wordInf k 0 s) (wordInf k s t) +
      (wordWalk k t - wordInf k s t) ≤ 2 * h := by
    have hmax : wordInf k s t ≤ max (wordInf k 0 s) (wordInf k s t) := le_max_right _ _
    rw [hinf_eq] at hmax ⊢
    omega
  have hgap_cast : ∑ i ∈ Finset.range t, residualGap k s t i =
      ((∑ i ∈ Finset.range t,
        |(wordResidual k i s : ℤ) - (wordResidual k i t : ℤ)| : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [residualGap, Int.cast_abs]
    push_cast
    rfl
  have hsum_abs := congrArg (fun z : ℤ => (z : ℝ)) (sum_abs_wordResidual_sub k hst)
  calc
    wordLoopDist k s t ≤ ∑ i ∈ Finset.range t, residualGap k s t i := hsum_gap
    _ = ((∑ i ∈ Finset.range t,
        |(wordResidual k i s : ℤ) - (wordResidual k i t : ℤ)| : ℤ) : ℝ) := hgap_cast
    _ ≤ ((2 * h : ℤ) : ℝ) := by
      rw [show (∑ i ∈ Finset.range t,
        |(wordResidual k i s : ℤ) - (wordResidual k i t : ℤ)| : ℤ) =
        wordWalk k s - max (wordInf k 0 s) (wordInf k s t) +
          (wordWalk k t - wordInf k s t) from sum_abs_wordResidual_sub k hst]
      exact_mod_cast hint
    _ = 2 * (h : ℝ) := by push_cast; ring


private lemma wordInf_le_of_mem' {k : ℕ → ℕ} {a b j : ℕ} (haj : a ≤ j) (hjb : j ≤ b) :
    wordInf k a b ≤ wordWalk k j :=
  Finset.inf'_le (wordWalk k) (Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr ⟨haj, hjb⟩)))

private lemma le_wordInf' {k : ℕ → ℕ} {a b : ℕ} {m : ℤ}
    (h : ∀ j ∈ insert b (Finset.Icc a b), m ≤ wordWalk k j) : m ≤ wordInf k a b :=
  Finset.le_inf' (Finset.insert_nonempty _ _) (wordWalk k) h

private lemma wordInf_mono_right' {k : ℕ → ℕ} {a b b' : ℕ}
    (hab' : a ≤ b') (hb'b : b' ≤ b) :
    wordInf k a b ≤ wordInf k a b' := by
  apply le_wordInf'
  intro j hj
  rcases Finset.mem_insert.mp hj with hjb | hj
  · rw [hjb]
    exact wordInf_le_of_mem' hab' hb'b
  · exact wordInf_le_of_mem' (Finset.mem_Icc.mp hj).1 (le_trans (Finset.mem_Icc.mp hj).2 hb'b)

private lemma wordInf_mono_left' {k : ℕ → ℕ} {a a' b : ℕ}
    (haa' : a ≤ a') (ha'b : a' ≤ b) :
    wordInf k a b ≤ wordInf k a' b := by
  apply le_wordInf'
  intro j hj
  rcases Finset.mem_insert.mp hj with hjb | hj
  · rw [hjb]
    exact wordInf_le_of_mem' (le_trans haa' ha'b) (le_refl b)
  · exact wordInf_le_of_mem' (le_trans haa' (Finset.mem_Icc.mp hj).1) (Finset.mem_Icc.mp hj).2

private lemma wordInf_split' {k : ℕ → ℕ} {a s b : ℕ} (has : a ≤ s) (hsb : s ≤ b) :
    wordInf k a b = min (wordInf k a s) (wordInf k s b) := by
  apply le_antisymm
  · apply le_min
    · exact wordInf_mono_right' has hsb
    · exact wordInf_mono_left' has hsb
  · apply le_wordInf'
    intro j hj
    rcases Finset.mem_insert.mp hj with hjb | hj
    · rw [hjb]
      exact le_trans (min_le_right _ _) (wordInf_le_of_mem' hsb (le_refl b))
    · have hja := (Finset.mem_Icc.mp hj).1
      have hjb' := (Finset.mem_Icc.mp hj).2
      by_cases hjs : j ≤ s
      · exact le_trans (min_le_left _ _) (wordInf_le_of_mem' hja hjs)
      · have hsj : s ≤ j := by omega
        exact le_trans (min_le_right _ _) (wordInf_le_of_mem' hsj hjb')

private lemma wordInf_succ_left' (k : ℕ → ℕ) (s : ℕ) :
    wordInf k s (s + 1) = min (wordWalk k s) (wordWalk k (s + 1)) := by
  apply le_antisymm
  · apply le_min
    · exact wordInf_le_of_mem' (le_refl s) (Nat.le_succ s)
    · exact wordInf_le_of_mem' (Nat.le_succ s) (le_refl (s + 1))
  · apply le_wordInf'
    intro j hj
    rcases Finset.mem_insert.mp hj with hjb | hj
    · rw [hjb]
      exact min_le_right _ _
    · have hjs := (Finset.mem_Icc.mp hj).1
      have hjb' := (Finset.mem_Icc.mp hj).2
      by_cases hjeq : j = s
      · rw [hjeq]
        exact min_le_left _ _
      · have hjeq' : j = s + 1 := by omega
        rw [hjeq']
        exact min_le_right _ _

private lemma wordWalk_succ' (k : ℕ → ℕ) (i : ℕ) :
    wordWalk k (i + 1) = wordWalk k i + ((k i : ℤ) - 1) := by
  rw [wordWalk, wordWalk, Finset.sum_range_succ]

private lemma int_toNat_le_succ_of_le_succ {x y : ℤ} (h : y ≤ x + 1) :
    y.toNat ≤ x.toNat + 1 := by
  by_cases hx : 0 ≤ x
  · have hxeq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx
    have hy' : y ≤ (x.toNat : ℤ) + 1 := by rwa [hxeq]
    by_cases hy0 : 0 ≤ y
    · have hz : (y.toNat : ℤ) ≤ (x.toNat : ℤ) + 1 := by
        rw [Int.toNat_of_nonneg hy0]
        exact hy'
      exact_mod_cast hz
    · have hyneg : y ≤ 0 := le_of_not_ge hy0
      rw [Int.toNat_of_nonpos hyneg]
      omega
  · have hxneg : x < 0 := lt_of_not_ge hx
    have hx0 : x.toNat = 0 := Int.toNat_of_nonpos hxneg.le
    have hyneg : y ≤ 0 := by omega
    rw [hx0, Int.toNat_of_nonpos hyneg]
    omega

private lemma wordResidual_before_eq_of_one_le {k : ℕ → ℕ} {i p : ℕ}
    (hpi : p < i) (hki : 1 ≤ k i) :
    wordResidual k p i = wordResidual k p (i + 1) := by
  rw [wordResidual, wordResidual,
    ite_eq_left hpi, ite_eq_left (lt_trans hpi (Nat.lt_succ_self i))]
  congr 1
  have hsplit := wordInf_split' (k := k) (a := p + 1) (s := i) (b := i + 1)
    (Nat.succ_le_of_lt hpi) (Nat.le_succ i)
  have hsucc : wordInf k i (i + 1) = wordWalk k i := by
    rw [wordInf_succ_left', wordWalk_succ']
    have hnonneg : 0 ≤ (k i : ℤ) - 1 := by omega
    have hmin : min (wordWalk k i) (wordWalk k i + ((k i : ℤ) - 1)) = wordWalk k i :=
      min_eq_left (by omega)
    exact hmin
  have hA_le : wordInf k (p + 1) i ≤ wordWalk k i :=
    wordInf_le_of_mem' (Nat.succ_le_of_lt hpi) le_rfl
  rw [hsplit, hsucc, min_eq_left hA_le]

private lemma wordResidual_before_bounds_of_zero {k : ℕ → ℕ} {i p : ℕ}
    (hpi : p < i) (hki : k i = 0) :
    wordResidual k p (i + 1) ≤ wordResidual k p i ∧
      wordResidual k p i ≤ wordResidual k p (i + 1) + 1 := by
  have hsplit := wordInf_split' (k := k) (a := p + 1) (s := i) (b := i + 1)
    (Nat.succ_le_of_lt hpi) (Nat.le_succ i)
  have hsucc : wordInf k i (i + 1) = wordWalk k i - 1 := by
    rw [wordInf_succ_left', wordWalk_succ', hki]
    norm_num
    ring
  have hA_le : wordInf k (p + 1) i ≤ wordWalk k i :=
    wordInf_le_of_mem' (Nat.succ_le_of_lt hpi) le_rfl
  have hB : wordInf k (p + 1) (i + 1) = min (wordInf k (p + 1) i) (wordWalk k i - 1) := by
    rw [hsplit, hsucc]
  have hnew_le_old : wordResidual k p (i + 1) ≤ wordResidual k p i := by
    rw [wordResidual, wordResidual, ite_eq_left hpi,
      ite_eq_left (lt_trans hpi (Nat.lt_succ_self i)), hB]
    apply Int.toNat_le.mpr
    have hmin_le : min (wordInf k (p + 1) i) (wordWalk k i - 1) ≤ wordInf k (p + 1) i :=
      min_le_left _ _
    omega
  have hold_le_new : wordResidual k p i ≤ wordResidual k p (i + 1) + 1 := by
    rw [wordResidual, wordResidual, ite_eq_left hpi,
      ite_eq_left (lt_trans hpi (Nat.lt_succ_self i)), hB]
    apply int_toNat_le_succ_of_le_succ
    have hmin_ge : wordInf k (p + 1) i - 1 ≤
        min (wordInf k (p + 1) i) (wordWalk k i - 1) :=
      le_min (by omega) (by omega)
    omega
  exact ⟨hnew_le_old, hold_le_new⟩

private lemma wordResidual_before_change_imp {k : ℕ → ℕ} {i p : ℕ}
    (hpi : p < i) (hki : k i = 0)
    (hne : wordResidual k p i ≠ wordResidual k p (i + 1)) :
    wordInf k (p + 1) i = wordWalk k i ∧ wordWalk k p < wordWalk k i := by
  have hsplit := wordInf_split' (k := k) (a := p + 1) (s := i) (b := i + 1)
    (Nat.succ_le_of_lt hpi) (Nat.le_succ i)
  have hsucc : wordInf k i (i + 1) = wordWalk k i - 1 := by
    rw [wordInf_succ_left', wordWalk_succ', hki]
    norm_num
    ring
  have hA_le : wordInf k (p + 1) i ≤ wordWalk k i :=
    wordInf_le_of_mem' (Nat.succ_le_of_lt hpi) le_rfl
  have hB : wordInf k (p + 1) (i + 1) =
      min (wordInf k (p + 1) i) (wordWalk k i - 1) := by
    rw [hsplit, hsucc]
  have hAW : wordInf k (p + 1) i = wordWalk k i := by
    by_contra hneAW
    have hlt : wordInf k (p + 1) i ≤ wordWalk k i - 1 := by omega
    have hmin : min (wordInf k (p + 1) i) (wordWalk k i - 1) = wordInf k (p + 1) i :=
      min_eq_left hlt
    apply hne
    rw [wordResidual, wordResidual,
      ite_eq_left hpi, ite_eq_left (lt_trans hpi (Nat.lt_succ_self i)), hB, hmin]
  have hWp_lt : wordWalk k p < wordWalk k i := by
    by_contra hge
    have hle : wordWalk k i ≤ wordWalk k p := le_of_not_gt hge
    apply hne
    have hBval : wordInf k (p + 1) (i + 1) = wordWalk k i - 1 := by
      rw [hB, hAW, min_eq_right (by omega)]
    rw [wordResidual, wordResidual,
      ite_eq_left hpi, ite_eq_left (lt_trans hpi (Nat.lt_succ_self i)),
      hAW, hBval]
    have hz1 : (wordWalk k i - wordWalk k p).toNat = 0 := Int.toNat_of_nonpos (by omega)
    have hz2 : (wordWalk k i - 1 - wordWalk k p).toNat = 0 := Int.toNat_of_nonpos (by omega)
    rw [hz1, hz2]
  exact ⟨hAW, hWp_lt⟩

private lemma wordResidual_before_unique_change {k : ℕ → ℕ} {i p q : ℕ}
    (hpi : p < i) (hqi : q < i) (hki : k i = 0)
    (hp : wordResidual k p i ≠ wordResidual k p (i + 1))
    (hq : wordResidual k q i ≠ wordResidual k q (i + 1)) : p = q := by
  by_contra hpq
  obtain ⟨hAp, hWp⟩ := wordResidual_before_change_imp hpi hki hp
  obtain ⟨hAq, hWq⟩ := wordResidual_before_change_imp hqi hki hq
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hle : wordInf k (p + 1) i ≤ wordWalk k q :=
      wordInf_le_of_mem' (by omega) hqi.le
    rw [hAp] at hle
    omega
  · have hle : wordInf k (q + 1) i ≤ wordWalk k p :=
      wordInf_le_of_mem' (by omega) hpi.le
    rw [hAq] at hle
    omega

private lemma wordResidual_self_succ (k : ℕ → ℕ) (i : ℕ) :
    wordResidual k i (i + 1) = k i - 1 := by
  unfold wordResidual
  rw [ite_eq_left (Nat.lt_succ_self i)]
  have hinf : wordInf k (i + 1) (i + 1) = wordWalk k (i + 1) := by
    simp [wordInf]
  rw [hinf, wordWalk_succ']
  have hzero : wordWalk k i + ((k i : ℤ) - 1) - wordWalk k i = (k i : ℤ) - 1 := by ring
  rw [hzero]
  by_cases hk : k i = 0
  · simp [hk]
  · have hkpos : 1 ≤ k i := Nat.pos_of_ne_zero hk
    have hcast : (k i : ℤ) - 1 = ((k i - 1 : ℕ) : ℤ) := by omega
    rw [hcast, Int.toNat_natCast]

private lemma residualGap_self_succ_of_one_le {k : ℕ → ℕ} {i p : ℕ}
    (hpi : p < i) (hki : 1 ≤ k i) :
    residualGap k i (i + 1) p = 0 := by
  rw [residualGap, wordResidual_before_eq_of_one_le hpi hki, sub_self, abs_zero]

private lemma residualGap_self_succ_of_zero {k : ℕ → ℕ} {i p : ℕ}
    (hpi : p < i) (hki : k i = 0) :
    residualGap k i (i + 1) p ≤ 1 := by
  obtain ⟨h1, h2⟩ := wordResidual_before_bounds_of_zero hpi hki
  rw [residualGap]
  have hcast1 : (wordResidual k p (i + 1) : ℝ) ≤ wordResidual k p i := by exact_mod_cast h1
  have hcast2 : (wordResidual k p i : ℝ) ≤ (wordResidual k p (i + 1) : ℝ) + 1 := by
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

private lemma wordLoopDist_step_le (k : ℕ → ℕ) (i : ℕ) :
    wordLoopDist k i (i + 1) ≤ 1 := by
  rw [wordLoopDist, Finset.sum_range_succ]
  by_cases hki : k i = 0
  · have hlast : min (residualGap k i (i + 1) i)
        ((k i : ℝ) - residualGap k i (i + 1) i) = 0 := by
      have hres0 : wordResidual k i i = 0 := by
        rw [wordResidual, ite_eq_right (not_lt.mpr le_rfl)]
      have hres1 : wordResidual k i (i + 1) = 0 := by
        rw [wordResidual_self_succ, hki]
      rw [residualGap, hres0, hres1, Nat.cast_zero, sub_zero, abs_zero]
      simp [hki]
    rw [hlast, add_zero]
    have hsum : ∑ p ∈ Finset.range i, residualGap k i (i + 1) p ≤ 1 := by
      let S := (Finset.range i).filter fun p =>
        wordResidual k p i ≠ wordResidual k p (i + 1)
      have hcard : S.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro p hp q hq
        have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        exact wordResidual_before_unique_change (Finset.mem_range.mp hp'.1)
          (Finset.mem_range.mp hq'.1) hki hp'.2 hq'.2
      have hpiece : ∀ p ∈ Finset.range i,
          residualGap k i (i + 1) p ≤ (if p ∈ S then (1 : ℝ) else 0) := by
        intro p hp
        by_cases hmem : p ∈ S
        · rw [ite_eq_left hmem]
          exact residualGap_self_succ_of_zero (Finset.mem_range.mp hp) hki
        · rw [ite_eq_right hmem]
          have hnot : ¬ (p ∈ Finset.range i ∧
              wordResidual k p i ≠ wordResidual k p (i + 1)) := by
            simpa [S] using hmem
          have heq : wordResidual k p i = wordResidual k p (i + 1) := by
            by_contra hne
            exact hnot ⟨hp, hne⟩
          rw [residualGap, heq, sub_self, abs_zero]
      have hsum1 : ∑ p ∈ Finset.range i, residualGap k i (i + 1) p ≤
          ∑ p ∈ Finset.range i, (if p ∈ S then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hpiece
      have hsum2 : ∑ p ∈ Finset.range i, (if p ∈ S then (1 : ℝ) else 0) ≤ 1 := by
        have hset : (Finset.range i).filter (fun p => p ∈ S) = S := by
          ext p
          simp only [Finset.mem_filter, S]
          tauto
        have hsum_eq : ∑ p ∈ Finset.range i, (if p ∈ S then (1 : ℝ) else 0) =
            (S.card : ℝ) := by
          rw [← Finset.natCast_card_filter (R := ℝ), hset]
        rw [hsum_eq]
        exact_mod_cast hcard
      exact hsum1.trans hsum2
    calc
      ∑ p ∈ Finset.range i, min (residualGap k i (i + 1) p)
          ((k p : ℝ) - residualGap k i (i + 1) p)
        ≤ ∑ p ∈ Finset.range i, residualGap k i (i + 1) p :=
          Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ ≤ 1 := hsum
  · have hkpos : 1 ≤ k i := Nat.pos_of_ne_zero hki
    have hbefore : ∑ p ∈ Finset.range i,
        min (residualGap k i (i + 1) p) ((k p : ℝ) - residualGap k i (i + 1) p) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [residualGap_self_succ_of_one_le (Finset.mem_range.mp hp) hkpos]
      simp
    rw [hbefore, zero_add]
    have hgap_i : residualGap k i (i + 1) i = ((k i - 1 : ℕ) : ℝ) := by
      rw [residualGap, wordResidual, ite_eq_right (not_lt.mpr le_rfl),
        wordResidual_self_succ]
      simp
    rw [hgap_i]
    have hk1le : ((k i - 1 : ℕ) : ℝ) ≤ (k i : ℝ) := by
      exact_mod_cast Nat.sub_le (k i) 1
    have hsecond : (k i : ℝ) - ((k i - 1 : ℕ) : ℝ) = 1 := by
      have hsub : (k i : ℝ) = ((k i - 1 : ℕ) : ℝ) + 1 := by
        have : k i = (k i - 1) + 1 := by omega
        exact_mod_cast this
      rw [hsub]
      ring
    rw [hsecond]
    exact min_le_right _ _

private noncomputable def wordTime (N : ℕ) (hN : 0 < N) (p : ℕ) (hp : p ≤ N) : Set.Icc (0 : ℝ) 1 :=
  ⟨(p : ℝ) / (N : ℝ),
    div_nonneg (Nat.cast_nonneg p) (Nat.cast_pos.mpr hN).le,
    (div_le_one (Nat.cast_pos.mpr hN)).2 (by exact_mod_cast hp)⟩

private lemma wordTime_coe (N : ℕ) (hN : 0 < N) (p : ℕ) (hp : p ≤ N) :
    (wordTime N hN p hp : ℝ) = (p : ℝ) / (N : ℝ) := rfl

private lemma wordPath_wordTime (N : ℕ) (hN : 0 < N) (r : ℝ) (k : ℕ → ℕ)
    {p : ℕ} (hp : p ≤ N) :
    wordPath N r k (wordTime N hN p hp) = (wordWalk k p : ℝ) / r := by
  change (wordWalk k ⌊(N : ℝ) * ((p : ℝ) / (N : ℝ))⌋₊ : ℝ) / r =
    (wordWalk k p : ℝ) / r
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hmul : (N : ℝ) * ((p : ℝ) / (N : ℝ)) = (p : ℝ) := by
    field_simp [hN0]
  rw [hmul, Nat.floor_natCast]

private lemma wordPath_wordTime_abs_lt {N : ℕ} {r : ℝ} {k : ℕ → ℕ} {η : ℝ}
    (hN : 0 < N) (hr : 0 < r) {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (h : dist (wordPath N r k (wordTime N hN a ha))
      (wordPath N r k (wordTime N hN b hb)) < η) :
    |(wordWalk k a : ℝ) - (wordWalk k b : ℝ)| < η * r := by
  rw [wordPath_wordTime, wordPath_wordTime, Real.dist_eq] at h
  have hsub : (wordWalk k a : ℝ) / r - (wordWalk k b : ℝ) / r =
      ((wordWalk k a : ℝ) - (wordWalk k b : ℝ)) / r := by ring
  rw [hsub, abs_div, abs_of_pos hr] at h
  exact (div_lt_iff₀ hr).mp h

private lemma wordModulus_exists_partition_block :
    ∀ {v : ℕ} (τ : Fin (v + 1) → ℝ), StrictMono τ →
      ∀ {x : ℝ}, τ 0 ≤ x → x < τ (Fin.last v) →
        ∃ i : Fin v, τ i.castSucc ≤ x ∧ x < τ i.succ
  | 0, τ, _, x, hx0, hx1 => by
      have hlast : Fin.last 0 = (0 : Fin 1) := rfl
      rw [hlast] at hx1
      linarith
  | v + 1, τ, hmono, x, hx0, hx1 => by
      let pen : Fin (v + 2) := Fin.castSucc (Fin.last v)
      by_cases hxpen : x < τ pen
      · let τ' : Fin (v + 1) → ℝ := fun j => τ j.castSucc
        have hmono' : StrictMono τ' := hmono.comp Fin.strictMono_castSucc
        have hx0' : τ' 0 ≤ x := by
          simpa [τ'] using hx0
        have hx1' : x < τ' (Fin.last v) := by
          simpa [τ', pen] using hxpen
        obtain ⟨i, h1, h2⟩ := wordModulus_exists_partition_block τ' hmono' hx0' hx1'
        refine ⟨i.castSucc, ?_, ?_⟩
        · simpa [τ'] using h1
        · have hsucc : (Fin.castSucc i).succ = (i.succ).castSucc := by
            ext
            simp [Fin.val_succ]
          have h2' : x < τ ((i.succ).castSucc) := by
            simpa [τ'] using h2
          rw [hsucc]
          exact h2'
      · have hxpen' : τ pen ≤ x := le_of_not_gt hxpen
        refine ⟨Fin.last v, ?_, ?_⟩
        · simpa [pen] using hxpen'
        · have hlastsucc : (Fin.last v : Fin (v + 1)).succ = Fin.last (v + 1) := by
            ext
            simp
          simpa [hlastsucc] using hx1

private lemma wordPartition_gap_lt {v : ℕ} {τ : Fin (v + 1) → ℝ} {d : ℝ}
    (hmono : StrictMono τ)
    (hgap : ∀ i : Fin v, d < τ i.succ - τ i.castSucc)
    {a b : Fin (v + 1)} (hab : a < b) : d < τ b - τ a := by
  have ha_lt_v : a.val < v := by
    have hlt : a.val < b.val := Fin.lt_def.mp hab
    omega
  let i : Fin v := ⟨a.val, ha_lt_v⟩
  have hi_cast : i.castSucc = a := by ext; rfl
  have hsucc_le : τ i.succ ≤ τ b := by
    apply hmono.monotone
    change (i.succ : Fin (v + 1)).val ≤ b.val
    simp only [i, Fin.val_succ]
    have habval : a.val < b.val := Fin.lt_def.mp hab
    omega
  have hg := hgap i
  rw [hi_cast] at hg
  linarith

private lemma wordLoopDist_le_of_path_block {N : ℕ} {r : ℝ} {k : ℕ → ℕ} {η : ℝ}
    (_hN : 0 < N) (_hr : 0 < r) (_hη : 0 ≤ η) {a b : ℕ} (hab : a ≤ b)
    (hosc : ∀ u, a ≤ u → u ≤ b →
      |(wordWalk k a : ℝ) - (wordWalk k u : ℝ)| < η * r ∧
        |(wordWalk k b : ℝ) - (wordWalk k u : ℝ)| < η * r) :
    wordLoopDist k a b ≤ 2 * (Nat.ceil (η * r) : ℝ) := by
  have hceil : ∀ u, a ≤ u → u ≤ b → wordWalk k a - wordWalk k u ≤ (Nat.ceil (η * r) : ℤ) := by
    intro u h1 h2
    have hreal : ((wordWalk k a - wordWalk k u : ℤ) : ℝ) <
        ((Nat.ceil (η * r) : ℤ) : ℝ) := by
      push_cast
      exact ((abs_lt.mp (hosc u h1 h2).1).2).trans_le (Nat.le_ceil (η * r))
    exact le_of_lt (Int.cast_lt.mp hreal)
  have hceil_b : ∀ u, a ≤ u → u ≤ b → wordWalk k b - wordWalk k u ≤ (Nat.ceil (η * r) : ℤ) := by
    intro u h1 h2
    have hreal : ((wordWalk k b - wordWalk k u : ℤ) : ℝ) <
        ((Nat.ceil (η * r) : ℤ) : ℝ) := by
      push_cast
      exact ((abs_lt.mp (hosc u h1 h2).2).2).trans_le (Nat.le_ceil (η * r))
    exact le_of_lt (Int.cast_lt.mp hreal)
  have hmain := wordLoopDist_le_of_osc k hab (h := (Nat.ceil (η * r) : ℤ))
    (fun u h1 h2 => ⟨hceil u h1 h2, hceil_b u h1 h2⟩)
  simpa using hmain

private lemma wordLoopDist_triangle_ordered {k : ℕ → ℕ} {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    wordLoopDist k a c ≤ wordLoopDist k a b + wordLoopDist k b c := by
  have h := wordLoopDist_triangle k a b c
  have hac : a ≤ c := hab.trans hbc
  simpa [min_eq_left hac, max_eq_right hac, min_eq_left hab, max_eq_right hab,
    min_eq_left hbc, max_eq_right hbc] using h

private lemma wordLoopDist_le_of_cadlagModulus_le {N : ℕ} {r : ℝ} {k : ℕ → ℕ}
    (hN : 0 < N) (hr : 0 < r) {d η : ℝ} (hd : 0 < d) (hd1 : d < 1) (hη : 0 < η)
    (hmod : cadlagModulus (wordPath N r k) d ≤ η / 2)
    {s t : ℕ} (hst : s ≤ t) (htN : t ≤ N)
    (hclose : (t : ℝ) - (s : ℝ) ≤ (d / 2) * (N : ℝ)) :
    wordLoopDist k s t ≤ 4 * (Nat.ceil (η * r) : ℝ) + 1 := by
  classical
  by_cases hst_eq : s = t
  · subst t
    rw [wordLoopDist_self]
    have hc : (0 : ℝ) ≤ (Nat.ceil (η * r) : ℝ) := Nat.cast_nonneg _
    linarith
  have hst_lt : s < t := lt_of_le_of_ne hst hst_eq
  have hsN : s ≤ N := hst.trans htN
  have hmodlt : cadlagModulus (wordPath N r k) d < η :=
    lt_of_le_of_lt hmod (half_lt_self hη)
  obtain ⟨v, τ, hτ0, hτlast, hτmono, hτgap, hτosc⟩ :=
    exists_partition_of_cadlagModulus_lt (wordPath N r k) hd hd1 hmodlt
  let x : Set.Icc (0 : ℝ) 1 := wordTime N hN s hsN
  let y : Set.Icc (0 : ℝ) 1 := wordTime N hN t htN
  have hx_coe : (x : ℝ) = (s : ℝ) / (N : ℝ) := rfl
  have hy_coe : (y : ℝ) = (t : ℝ) / (N : ℝ) := rfl
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hxy : (x : ℝ) ≤ (y : ℝ) := by
    rw [hx_coe, hy_coe]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hst) hNpos.le
  have hyx : (y : ℝ) - (x : ℝ) ≤ d / 2 := by
    rw [hx_coe, hy_coe]
    have hsub : (t : ℝ) / (N : ℝ) - (s : ℝ) / (N : ℝ) =
        ((t : ℝ) - (s : ℝ)) / (N : ℝ) := by ring
    rw [hsub, div_le_iff₀ hNpos]
    exact hclose
  have huniq : ∀ i j : Fin (v + 1), i ≠ 0 → (x : ℝ) < τ i → τ i ≤ (y : ℝ) →
      j ≠ 0 → (x : ℝ) < τ j → τ j ≤ (y : ℝ) → i = j := by
    intro i j hi0 hxi hiy hj0 hxj hjy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hg := wordPartition_gap_lt hτmono hτgap hlt
      have hle : τ j - τ i ≤ (y : ℝ) - (x : ℝ) := by linarith
      linarith
    · have hg := wordPartition_gap_lt hτmono hτgap hgt
      have hle : τ i - τ j ≤ (y : ℝ) - (x : ℝ) := by linarith
      linarith
  have hHnonneg : (0 : ℝ) ≤ (Nat.ceil (η * r) : ℝ) := Nat.cast_nonneg _
  by_cases hB : ∃ j : Fin (v + 1), j ≠ 0 ∧ (x : ℝ) < τ j ∧ τ j ≤ (y : ℝ)
  · obtain ⟨j, hj0, hxj, hjy⟩ := hB
    have hjvalpos : 0 < j.val := by
      have : j.val ≠ 0 := by
        intro h
        apply hj0
        ext
        simpa using h
      exact Nat.pos_of_ne_zero this
    let im : Fin v := ⟨j.val - 1, by have := j.isLt; omega⟩
    have him_succ : im.succ = j := by
      ext
      simp [im]
      omega
    have hτim_le_x : τ im.castSucc ≤ (x : ℝ) := by
      by_contra hlt
      have hxlt : (x : ℝ) < τ im.castSucc := lt_of_not_ge hlt
      by_cases him0 : im.castSucc = 0
      · have hτ0' : τ im.castSucc = 0 := by rw [him0, hτ0]
        linarith [x.2.1]
      · have him_lt_j : im.castSucc < j := by
          apply Fin.lt_def.mpr
          change j.val - 1 < j.val
          omega
        have hle_y : τ im.castSucc ≤ (y : ℝ) :=
          (hτmono.monotone him_lt_j.le).trans hjy
        have heq := huniq im.castSucc j him0 hxlt hle_y hj0 hxj hjy
        have hv : j.val - 1 = j.val := by
          simpa [im] using congrArg Fin.val heq
        omega
    let X : ℝ := (N : ℝ) * τ j
    have hXpos : 0 < X := by
      have hτpos : 0 < τ j := lt_of_le_of_lt x.2.1 hxj
      exact mul_pos hNpos hτpos
    let q : ℕ := Nat.ceil X - 1
    have hs_lt_X : (s : ℝ) < X := by
      have h := hxj
      rw [hx_coe] at h
      have h' := (div_lt_iff₀ hNpos).mp h
      simpa [X, mul_comm] using h'
    have hX_le_t : X ≤ (t : ℝ) := by
      have h := hjy
      rw [hy_coe] at h
      have h' := (le_div_iff₀ hNpos).mp h
      simpa [X, mul_comm] using h'
    have hceil_ge : s + 1 ≤ Nat.ceil X := (Nat.add_one_le_ceil_iff).mpr hs_lt_X
    have hceilpos : 1 ≤ Nat.ceil X := by omega
    have hsq : s ≤ q := by
      dsimp [q]
      omega
    have hq_lt_X : (q : ℝ) < X := by
      have hlt := Nat.ceil_lt_add_one hXpos.le
      have hqcast : (q : ℝ) = (Nat.ceil X : ℝ) - 1 := by
        dsimp [q]
        rw [Nat.cast_sub hceilpos]
        norm_num
      rw [hqcast]
      linarith
    have hqt : q < t := by
      have hreal : (q : ℝ) < (t : ℝ) := hq_lt_X.trans_le hX_le_t
      exact_mod_cast hreal
    have hqN : q ≤ N := hqt.le.trans htN
    have hblock_mem : ∀ p (hpN : p ≤ N), s ≤ p → p ≤ q →
        τ im.castSucc ≤ (wordTime N hN p hpN : ℝ) ∧
          (wordTime N hN p hpN : ℝ) < τ im.succ := by
      intro p hpN hsp hpq
      constructor
      · change τ im.castSucc ≤ (p : ℝ) / (N : ℝ)
        refine hτim_le_x.trans ?_
        rw [hx_coe]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hsp) hNpos.le
      · change (p : ℝ) / (N : ℝ) < τ im.succ
        rw [him_succ]
        have hpR : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
        have hltX : (p : ℝ) < X := hpR.trans_lt hq_lt_X
        rw [div_lt_iff₀ hNpos]
        simpa [X, mul_comm] using hltX
    have hleft_osc : ∀ u, s ≤ u → u ≤ q →
        |(wordWalk k s : ℝ) - (wordWalk k u : ℝ)| < η * r ∧
          |(wordWalk k q : ℝ) - (wordWalk k u : ℝ)| < η * r := by
      intro u hsu huq
      have huN : u ≤ N := huq.trans hqN
      have hu_mem := hblock_mem u huN hsu huq
      have hm_s := hblock_mem s hsN le_rfl hsq
      have hm_q := hblock_mem q hqN hsq le_rfl
      have hdist_s := hτosc im x (wordTime N hN u huN) hm_s.1 hm_s.2 hu_mem.1 hu_mem.2
      have hdist_q := hτosc im (wordTime N hN q hqN) (wordTime N hN u huN)
        hm_q.1 hm_q.2 hu_mem.1 hu_mem.2
      exact ⟨wordPath_wordTime_abs_lt hN hr hsN huN hdist_s,
        wordPath_wordTime_abs_lt hN hr hqN huN hdist_q⟩
    have hleft := wordLoopDist_le_of_path_block hN hr hη.le hsq hleft_osc
    by_cases hjlast : j = Fin.last v
    · have hjtau : τ j = 1 := by rw [hjlast]; exact hτlast
      have hy_eq_one : (y : ℝ) = 1 := le_antisymm y.2.2 (by linarith)
      have ht_eq_N : t = N := by
        have h := congrArg (fun z : ℝ => z * (N : ℝ)) hy_eq_one
        rw [hy_coe, div_mul_cancel₀ _ hNpos.ne', one_mul] at h
        exact_mod_cast h
      have hq_eq : q = t - 1 := by
        dsimp [q, X]
        rw [hjtau, mul_one, Nat.ceil_natCast, ht_eq_N]
      have hq_succ : q + 1 = t := by omega
      have hstep' : wordLoopDist k q t ≤ 1 := by
        rw [← hq_succ]
        exact wordLoopDist_step_le k q
      have htri := wordLoopDist_triangle_ordered (k := k) hsq hqt.le
      linarith
    · have hj_lt_v : j.val < v := by
        have hne_val : j.val ≠ v := by
          intro h
          apply hjlast
          ext
          simpa using h
        have := j.isLt
        omega
      let jv : Fin v := ⟨j.val, hj_lt_v⟩
      have hjv_cast : jv.castSucc = j := by ext; rfl
      have hy_lt_succ : (y : ℝ) < τ jv.succ := by
        by_contra hge
        have hle : τ jv.succ ≤ (y : ℝ) := le_of_not_gt hge
        have hsucc_ne0 : jv.succ ≠ 0 := by
          intro h0
          have hv : j.val + 1 = 0 := by
            simpa [jv] using congrArg Fin.val h0
          omega
        have hj_lt_js : j < jv.succ :=
          Fin.lt_def.mpr (by simp [jv])
        have hxj_succ : (x : ℝ) < τ jv.succ := hxj.trans (hτmono hj_lt_js)
        have heq := huniq j jv.succ hj0 hxj hjy hsucc_ne0 hxj_succ hle
        have hv : j.val = j.val + 1 := by
          simpa [jv] using congrArg Fin.val heq
        omega
      have hq1_t : q + 1 ≤ t := by omega
      have hq1N : q + 1 ≤ N := hq1_t.trans htN
      have hX_le_q1 : X ≤ ((q + 1 : ℕ) : ℝ) := by
        have hq1cast : ((q + 1 : ℕ) : ℝ) = (Nat.ceil X : ℝ) := by
          dsimp [q]
          rw [show Nat.ceil X - 1 + 1 = Nat.ceil X from Nat.sub_add_cancel hceilpos]
        rw [hq1cast]
        exact Nat.le_ceil X
      have hblock_right : ∀ p (hpN : p ≤ N), q + 1 ≤ p → p ≤ t →
          τ jv.castSucc ≤ (wordTime N hN p hpN : ℝ) ∧
            (wordTime N hN p hpN : ℝ) < τ jv.succ := by
        intro p hpN hq1p hpt
        constructor
        · change τ jv.castSucc ≤ (p : ℝ) / (N : ℝ)
          rw [hjv_cast]
          have hpR : ((q + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hq1p
          have hXR : X ≤ (p : ℝ) := hX_le_q1.trans hpR
          rw [le_div_iff₀ hNpos]
          simpa [X, mul_comm] using hXR
        · change (p : ℝ) / (N : ℝ) < τ jv.succ
          have hpR : (p : ℝ) ≤ (t : ℝ) := by exact_mod_cast hpt
          have hle_y : (p : ℝ) / (N : ℝ) ≤ (y : ℝ) := by
            rw [hy_coe]
            exact div_le_div_of_nonneg_right hpR hNpos.le
          exact hle_y.trans_lt hy_lt_succ
      have hright_osc : ∀ u, q + 1 ≤ u → u ≤ t →
          |(wordWalk k (q + 1) : ℝ) - (wordWalk k u : ℝ)| < η * r ∧
            |(wordWalk k t : ℝ) - (wordWalk k u : ℝ)| < η * r := by
        intro u hq1u hut
        have huN : u ≤ N := hut.trans htN
        have hu_mem := hblock_right u huN hq1u hut
        have hm_a := hblock_right (q + 1) hq1N le_rfl hq1_t
        have hm_t := hblock_right t htN hq1_t le_rfl
        have hdist_a := hτosc jv (wordTime N hN (q + 1) hq1N) (wordTime N hN u huN)
          hm_a.1 hm_a.2 hu_mem.1 hu_mem.2
        have hdist_t := hτosc jv y (wordTime N hN u huN) hm_t.1 hm_t.2 hu_mem.1 hu_mem.2
        exact ⟨wordPath_wordTime_abs_lt hN hr hq1N huN hdist_a,
          wordPath_wordTime_abs_lt hN hr htN huN hdist_t⟩
      have hright := wordLoopDist_le_of_path_block hN hr hη.le hq1_t hright_osc
      have htri1 := wordLoopDist_triangle_ordered (k := k) hsq hqt.le
      have htri2 := wordLoopDist_triangle_ordered (k := k) (Nat.le_succ q) hq1_t
      have hstep := wordLoopDist_step_le k q
      linarith
  · rcases lt_or_ge (y : ℝ) 1 with hy1 | hy1
    · have hx_lt_last : (x : ℝ) < τ (Fin.last v) := by
        rw [hτlast]
        exact lt_of_le_of_lt hxy hy1
      have hx0 : τ 0 ≤ (x : ℝ) := by rw [hτ0]; exact x.2.1
      obtain ⟨i, hxi, hxi'⟩ := wordModulus_exists_partition_block τ hτmono hx0 hx_lt_last
      have hy_lt : (y : ℝ) < τ i.succ := by
        by_contra hge
        have hle : τ i.succ ≤ (y : ℝ) := le_of_not_gt hge
        have hsucc_ne0 : i.succ ≠ 0 := by
          intro h0
          have hv := congrArg Fin.val h0
          simp at hv
        exact hB ⟨i.succ, hsucc_ne0, hxi', hle⟩
      have hblock : ∀ u, s ≤ u → u ≤ t →
          |(wordWalk k s : ℝ) - (wordWalk k u : ℝ)| < η * r ∧
            |(wordWalk k t : ℝ) - (wordWalk k u : ℝ)| < η * r := by
        intro u hsu htu
        have huN : u ≤ N := htu.trans htN
        let zu : Set.Icc (0 : ℝ) 1 := wordTime N hN u huN
        have hτi_le_u : τ i.castSucc ≤ (zu : ℝ) := by
          change τ i.castSucc ≤ (u : ℝ) / (N : ℝ)
          refine hxi.trans ?_
          rw [hx_coe]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hsu) hNpos.le
        have hu_lt_τ : (zu : ℝ) < τ i.succ := by
          change (u : ℝ) / (N : ℝ) < τ i.succ
          have huR : (u : ℝ) ≤ (t : ℝ) := by exact_mod_cast htu
          have hle_y : (u : ℝ) / (N : ℝ) ≤ (y : ℝ) := by
            rw [hy_coe]
            exact div_le_div_of_nonneg_right huR hNpos.le
          exact hle_y.trans_lt hy_lt
        have hτi_le_y : τ i.castSucc ≤ (y : ℝ) := hxi.trans hxy
        have hdist_s := hτosc i x zu hxi hxi' hτi_le_u hu_lt_τ
        have hdist_t := hτosc i y zu hτi_le_y hy_lt hτi_le_u hu_lt_τ
        exact ⟨wordPath_wordTime_abs_lt hN hr hsN huN hdist_s,
          wordPath_wordTime_abs_lt hN hr htN huN hdist_t⟩
      have hleft := wordLoopDist_le_of_path_block hN hr hη.le hst hblock
      linarith
    · have hx_eq_one : (x : ℝ) = 1 := by
        have hy_eq_one : (y : ℝ) = 1 := le_antisymm y.2.2 hy1
        by_contra hne
        have hx_lt_one : (x : ℝ) < 1 := lt_of_le_of_ne (hxy.trans hy_eq_one.le) hne
        have hvpos : 0 < v := by
          by_contra hv0
          have hv_eq : v = 0 := Nat.eq_zero_of_not_pos hv0
          have hlast0 : Fin.last v = 0 := by ext; simp [hv_eq]
          have h0one : τ 0 = 1 := by simpa [hlast0] using hτlast
          linarith
        let lastIdx : Fin (v + 1) := Fin.last v
        have hlast_ne0 : lastIdx ≠ 0 := by
          intro h
          have hv := congrArg Fin.val h
          simp [lastIdx] at hv
          omega
        have hτlast_one : τ lastIdx = 1 := hτlast
        have hlast_bound : τ lastIdx ≤ (y : ℝ) := by rw [hτlast_one, hy_eq_one]
        have hxlt_last : (x : ℝ) < τ lastIdx := by rw [hτlast_one]; exact hx_lt_one
        exact hB ⟨lastIdx, hlast_ne0, hxlt_last, hlast_bound⟩
      have hsN_eq : s = N := by
        have hreal : (s : ℝ) = (N : ℝ) := by
          have h := congrArg (fun z : ℝ => z * (N : ℝ)) hx_eq_one
          rw [hx_coe, div_mul_cancel₀ _ hNpos.ne', one_mul] at h
          exact h
        exact_mod_cast hreal
      have htN_eq : t = N := by
        have hy_eq_one : (y : ℝ) = 1 := by linarith
        have hreal : (t : ℝ) = (N : ℝ) := by
          have h := congrArg (fun z : ℝ => z * (N : ℝ)) hy_eq_one
          rw [hy_coe, div_mul_cancel₀ _ hNpos.ne', one_mul] at h
          exact h
        exact_mod_cast hreal
      omega

variable {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)] {μ : ∀ j, Measure (Ω j)}
  [∀ j, IsProbabilityMeasure (μ j)]

/-- If the rescaled paths of random words converge in law for the Skorokhod topology, positions that are close in
time are close in the looptree, with probability close to one. -/
theorem exists_eventually_measure_wordLoopDist_le {N : ℕ → ℕ} {r : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hr : Tendsto r atTop atTop) {k : ∀ j, Ω j → ℕ → ℕ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (k j ω)) atTop (fun f => f) μ Q)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ j in atTop, μ j {ω | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * N j ∧
      ε * r j < wordLoopDist (k j ω) s t} ≤ ENNReal.ofReal η := by
  classical
  let ηpath : ℝ := ε / 24
  have hηpath : 0 < ηpath := by dsimp [ηpath]; positivity
  let L : ℕ → ProbabilityMeasure (D 1 ℝ) := fun j =>
    ⟨(μ j).map (fun ω => wordPath (N j) (r j) (k j ω)), inferInstance⟩
  have hconv : Tendsto L atTop (𝓝 (⟨Q, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ))) := by
    simpa [L] using hpath.tendsto
  have hScomp : IsCompact (insert (⟨Q, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ)) (range L)) :=
    hconv.isCompact_insert_range
  have htight : IsTightMeasureSet
      {((ν : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) |
        ν ∈ insert (⟨Q, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ)) (range L)} := by
    rw [isTightMeasureSet_iff_isCompact_closure_D]
    rw [hScomp.isClosed.closure_eq]
    exact hScomp
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  obtain ⟨K, hKcomp, hKmeas⟩ := htight (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨d, hd0, hd1, hmodK⟩ :=
    exists_uniform_cadlagModulus_of_isCompact hKcomp (by norm_num : (0 : ℝ) < 1)
      (show 0 < ηpath / 2 by positivity)
  let δ : ℝ := d / 2
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδpos, ?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    hr.eventually (eventually_ge_atTop (6 / ε))] with j hNjpos hrge
  have hrpos : 0 < r j := by
    have h6pos : 0 < 6 / ε := by positivity
    linarith
  have h6 : (6 : ℝ) ≤ ε * r j := by
    have h := (div_le_iff₀ hε).mp hrge
    nlinarith
  have hsub : {ω : Ω j | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * N j ∧
      ε * r j < wordLoopDist (k j ω) s t} ⊆
      {ω | wordPath (N j) (r j) (k j ω) ∉ K} := by
    intro ω hω hmem
    obtain ⟨s, t, hst, htN, hclose, hlarge⟩ := hω
    have hmod := hmodK _ hmem
    have hclose' : (t : ℝ) - (s : ℝ) ≤ (d / 2) * (N j : ℝ) := by
      simpa [δ] using hclose
    have hdet := wordLoopDist_le_of_cadlagModulus_le hNjpos hrpos hd0 hd1 hηpath hmod
      hst htN hclose'
    have hfinal : 4 * (Nat.ceil (ηpath * r j) : ℝ) + 1 ≤ ε * r j := by
      have hceil_lt : (Nat.ceil (ηpath * r j) : ℝ) < ηpath * r j + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hηpath.le hrpos.le)
      have hHlt : 4 * (Nat.ceil (ηpath * r j) : ℝ) + 1 < ε * r j := by
        have h1 : 4 * (Nat.ceil (ηpath * r j) : ℝ) + 1 < 4 * (ηpath * r j + 1) + 1 := by
          linarith
        have h2 : 4 * (ηpath * r j + 1) + 1 = ε / 6 * r j + 5 := by
          dsimp [ηpath]
          field_simp
          ring
        rw [h2] at h1
        have h4 : ε / 6 * r j + 5 ≤ ε * r j := by nlinarith
        linarith
      exact hHlt.le
    have hle := hdet.trans hfinal
    linarith
  calc
    μ j {ω : Ω j | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * N j ∧
        ε * r j < wordLoopDist (k j ω) s t}
      ≤ μ j {ω | wordPath (N j) (r j) (k j ω) ∉ K} := measure_mono hsub
    _ = (μ j).map (fun ω => wordPath (N j) (r j) (k j ω)) (Kᶜ) := by
      exact (Measure.map_apply_of_aemeasurable (hpath.forall_aemeasurable j)
        (hKcomp.isClosed.measurableSet.compl)).symm
    _ = ((L j : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) Kᶜ := rfl
    _ ≤ ENNReal.ofReal η := by
      apply hKmeas ((L j : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ))
      exact ⟨L j, Set.mem_insert_of_mem _ ⟨j, rfl⟩, rfl⟩

end LevyMaps
