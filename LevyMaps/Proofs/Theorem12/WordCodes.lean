module

public import LevyMaps.Proofs.Theorem12.RecordRanks
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Residuals of a word of degrees

A sequence of degrees `k` codes a walk `W` with steps `k - 1`. The residual of the step `i` at the
position `b > i` is the height of the infimum of `W` on `(i, b]` above `W i`. These residuals are the
overshoots at the records of the walk read backwards from `b`, and their variations between two positions
sum to an explicit function of the walk.
-/

@[expose] public section

namespace LevyMaps

/-- The walk with steps `k i - 1`. -/
def wordWalk (k : ℕ → ℕ) (i : ℕ) : ℤ := ∑ j ∈ Finset.range i, ((k j : ℤ) - 1)

/-- The infimum of the walk between the positions `a` and `b`; its value at `b` if `b < a`. -/
def wordInf (k : ℕ → ℕ) (a b : ℕ) : ℤ :=
  (insert b (Finset.Icc a b)).inf' (Finset.insert_nonempty _ _) (wordWalk k)

/-- The residual at the position `b` of the step `i`. -/
def wordResidual (k : ℕ → ℕ) (i b : ℕ) : ℕ :=
  if i < b then (wordInf k (i + 1) b - wordWalk k i).toNat else 0

private theorem wordWalk_zero (k : ℕ → ℕ) : wordWalk k 0 = 0 := by
  simp [wordWalk]

private theorem wordWalk_succ (k : ℕ → ℕ) (i : ℕ) :
    wordWalk k (i + 1) = wordWalk k i + ((k i : ℤ) - 1) := by
  rw [wordWalk, wordWalk, Finset.sum_range_succ]

private theorem wordInf_le_self (k : ℕ → ℕ) (a b : ℕ) : wordInf k a b ≤ wordWalk k b :=
  Finset.inf'_le (wordWalk k) (Finset.mem_insert_self b (Finset.Icc a b))

private theorem wordInf_le_of_mem {k : ℕ → ℕ} {a b j : ℕ} (haj : a ≤ j) (hjb : j ≤ b) :
    wordInf k a b ≤ wordWalk k j :=
  Finset.inf'_le (wordWalk k) (Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr ⟨haj, hjb⟩)))

private theorem wordInf_self (k : ℕ → ℕ) (a : ℕ) : wordInf k a a = wordWalk k a := by
  simp [wordInf]

private theorem le_wordInf {k : ℕ → ℕ} {a b : ℕ} {m : ℤ}
    (h : ∀ j ∈ insert b (Finset.Icc a b), m ≤ wordWalk k j) : m ≤ wordInf k a b :=
  Finset.le_inf' (Finset.insert_nonempty _ _) (wordWalk k) h

private theorem wordInf_mono_right {k : ℕ → ℕ} {a b b' : ℕ}
    (hab' : a ≤ b') (hb'b : b' ≤ b) :
    wordInf k a b ≤ wordInf k a b' := by
  apply le_wordInf
  intro j hj
  rcases Finset.mem_insert.mp hj with hjb | hj
  · rw [hjb]
    exact wordInf_le_of_mem hab' hb'b
  · exact wordInf_le_of_mem (Finset.mem_Icc.mp hj).1 (le_trans (Finset.mem_Icc.mp hj).2 hb'b)

private theorem wordInf_mono_left {k : ℕ → ℕ} {a a' b : ℕ}
    (haa' : a ≤ a') (ha'b : a' ≤ b) :
    wordInf k a b ≤ wordInf k a' b := by
  apply le_wordInf
  intro j hj
  rcases Finset.mem_insert.mp hj with hjb | hj
  · rw [hjb]
    exact wordInf_le_of_mem (le_trans haa' ha'b) (le_refl b)
  · exact wordInf_le_of_mem (le_trans haa' (Finset.mem_Icc.mp hj).1) (Finset.mem_Icc.mp hj).2

private theorem wordInf_split {k : ℕ → ℕ} {a s b : ℕ} (has : a ≤ s) (hsb : s ≤ b) :
    wordInf k a b = min (wordInf k a s) (wordInf k s b) := by
  apply le_antisymm
  · apply le_min
    · exact wordInf_mono_right has hsb
    · exact wordInf_mono_left has hsb
  · apply le_wordInf
    intro j hj
    rcases Finset.mem_insert.mp hj with hjb | hj
    · rw [hjb]
      exact le_trans (min_le_right _ _) (wordInf_le_of_mem hsb (le_refl b))
    · have hja := (Finset.mem_Icc.mp hj).1
      have hjb' := (Finset.mem_Icc.mp hj).2
      by_cases hjs : j ≤ s
      · exact le_trans (min_le_left _ _) (wordInf_le_of_mem hja hjs)
      · have hsj : s ≤ j := by omega
        exact le_trans (min_le_right _ _) (wordInf_le_of_mem hsj hjb')

private theorem wordInf_succ_left (k : ℕ → ℕ) (s : ℕ) :
    wordInf k s (s + 1) = min (wordWalk k s) (wordWalk k (s + 1)) := by
  apply le_antisymm
  · apply le_min
    · exact wordInf_le_of_mem (le_refl s) (Nat.le_succ s)
    · exact wordInf_le_self k s (s + 1)
  · apply le_wordInf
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

private theorem wordInf_eq_min_succ {k : ℕ → ℕ} {c b : ℕ} (hcb : c < b) :
    wordInf k c b = min (wordWalk k c) (wordInf k (c + 1) b) := by
  apply le_antisymm
  · apply le_min
    · exact wordInf_le_of_mem (le_refl c) (le_of_lt hcb)
    · exact wordInf_mono_left (Nat.le_succ c) (Nat.succ_le_of_lt hcb)
  · apply le_wordInf
    intro j hj
    rcases Finset.mem_insert.mp hj with hjb | hj
    · rw [hjb]
      exact le_trans (min_le_right _ _) (wordInf_le_self k (c + 1) b)
    · have hjc := (Finset.mem_Icc.mp hj).1
      have hjb' := (Finset.mem_Icc.mp hj).2
      by_cases hjeq : j = c
      · rw [hjeq]
        exact min_le_left _ _
      · have hcj : c + 1 ≤ j := by omega
        exact le_trans (min_le_right _ _) (wordInf_le_of_mem hcj hjb')

private theorem wordResidual_le_aux (k : ℕ → ℕ) (i b : ℕ) : wordResidual k i b ≤ k i - 1 := by
  unfold wordResidual
  by_cases hib : i < b
  · rw [ite_eq_left hib]
    have hle : wordInf k (i + 1) b ≤ wordWalk k (i + 1) :=
      wordInf_le_of_mem (le_refl (i + 1)) (Nat.succ_le_of_lt hib)
    rw [wordWalk_succ] at hle
    have hd : wordInf k (i+1) b - wordWalk k i ≤ (k i : ℤ) - 1 := by omega
    by_cases hk : k i = 0
    · rw [hk] at hd ⊢
      have hneg : wordInf k (i+1) b - wordWalk k i ≤ (0:ℤ) := by omega
      rw [Int.toNat_of_nonpos hneg]
    · have hkpos : 1 ≤ k i := by omega
      have hid : ((k i : ℤ) - 1) = ((k i - 1 : ℕ) : ℤ) := by omega
      rw [hid] at hd
      exact Int.toNat_le.mpr hd
  · rw [ite_eq_right hib]
    exact Nat.zero_le _

private theorem wordResidual_eq_zero_aux {k : ℕ → ℕ} {i b : ℕ}
    (h : ¬(1 ≤ k i ∧ wordWalk k i ≤ wordInf k (i + 1) b)) : wordResidual k i b = 0 := by
  unfold wordResidual
  by_cases hib : i < b
  · rw [ite_eq_left hib]
    apply Int.toNat_of_nonpos
    have hm : wordInf k (i+1) b ≤ wordWalk k (i+1) :=
      wordInf_le_of_mem (le_refl (i+1)) (Nat.succ_le_of_lt hib)
    rw [wordWalk_succ] at hm
    by_cases hk : k i = 0
    · rw [hk] at hm
      omega
    · have hkpos : 1 ≤ k i := by omega
      have hnot : ¬ wordWalk k i ≤ wordInf k (i+1) b := fun hle => h ⟨hkpos, hle⟩
      omega
  · rw [ite_eq_right hib]

private theorem list_filter_map_cons {α β : Type} (p : α → Bool) (f : α → β) (a : α) (l : List α) :
    ((a :: l).filter p).map f =
      if p a = true then f a :: (l.filter p).map f else (l.filter p).map f := by
  rw [List.filter_cons]
  split <;> simp

private theorem recordRanks_reverse_eq_aux (k : ℕ → ℕ) (b : ℕ) :
    ∀ c ≤ b,
      recordRanks ((wordWalk k c - wordInf k c b).toNat) ((List.range c).reverse.map k) =
        (((List.range c).reverse.filter fun i => 1 ≤ k i ∧ wordWalk k i ≤ wordInf k (i + 1) b).map
          fun i => (k i, wordResidual k i b)) := by
  intro c hc
  induction c with
  | zero => simp [recordRanks]
  | succ c ih =>
      have hcle : c ≤ b := le_of_lt (Nat.lt_of_succ_le hc)
      have hc_lt_b : c < b := Nat.lt_of_succ_le hc
      let m : ℤ := wordInf k (c + 1) b
      let d : ℕ := (wordWalk k (c + 1) - m).toNat
      let P : ℕ → Bool := fun i => 1 ≤ k i ∧ wordWalk k i ≤ wordInf k (i + 1) b
      let Q : ℕ → ℕ × ℕ := fun i => (k i, wordResidual k i b)
      have hws : wordWalk k (c + 1) = wordWalk k c + ((k c : ℤ) - 1) := wordWalk_succ k c
      have hm_le_w : m ≤ wordWalk k (c + 1) :=
        wordInf_le_of_mem (le_refl (c + 1)) (Nat.succ_le_of_lt hc_lt_b)
      have hd : (d : ℤ) = wordWalk k (c + 1) - m :=
        Int.toNat_of_nonneg (by omega)
      have hrev_range : (List.range (c + 1)).reverse = c :: (List.range c).reverse := by
        rw [List.range_succ, List.reverse_append]
        simp
      have hsplit : wordInf k c b = min (wordWalk k c) m :=
        wordInf_eq_min_succ hc_lt_b
      have hiff : d < k c ↔ 1 ≤ k c ∧ wordWalk k c ≤ m := by
        constructor
        · intro h
          have h' : (d : ℤ) < (k c : ℤ) := Nat.cast_lt.mpr h
          rw [hd, hws] at h'
          omega
        · intro h
          have h' : (d : ℤ) < (k c : ℤ) := by
            rw [hd, hws]
            omega
          exact Nat.cast_lt.mp h'
      have hP_bool : P c = true ↔ 1 ≤ k c ∧ wordWalk k c ≤ m := by
        simp [P, m]
      rw [hrev_range, List.map_cons, recordRanks]
      rw [show (((c :: (List.range c).reverse).filter P).map Q) =
          if P c = true then Q c :: (((List.range c).reverse.filter P).map Q)
          else ((List.range c).reverse.filter P).map Q by
        exact list_filter_map_cons P Q c ((List.range c).reverse)]
      by_cases hdk : d < k c
      · rw [ite_eq_left hdk]
        have hP : 1 ≤ k c ∧ wordWalk k c ≤ m := hiff.mp hdk
        have hPb : P c = true := hP_bool.mpr hP
        rw [ite_eq_left hPb]
        have hmc : wordInf k c b = wordWalk k c := by
          rw [hsplit, min_eq_left hP.2]
        have hdc0 : (wordWalk k c - wordInf k c b).toNat = 0 := by
          rw [hmc, sub_self, Int.toNat_zero]
        have hres : k c - 1 - d = wordResidual k c b := by
          rw [wordResidual, ite_eq_left hc_lt_b]
          apply Nat.cast_injective (R := ℤ)
          have hdm : d ≤ k c - 1 := by omega
          have hkcast : ((k c - 1 : ℕ) : ℤ) = (k c : ℤ) - 1 := by omega
          have hrhs : (((wordInf k (c + 1) b - wordWalk k c).toNat : ℕ) : ℤ) =
              wordInf k (c + 1) b - wordWalk k c :=
            Int.toNat_sub_of_le hP.2
          rw [Nat.cast_sub hdm, hkcast, hrhs]
          omega
        have hRc : recordRanks 0 ((List.range c).reverse.map k) =
            ((List.range c).reverse.filter P).map Q := by
          rw [← hdc0]
          exact ih hcle
        rw [hres, hRc]
      · rw [ite_eq_right hdk]
        have hP : ¬ (1 ≤ k c ∧ wordWalk k c ≤ m) := fun hp => hdk (hiff.mpr hp)
        have hPn : P c ≠ true := by
          intro hp
          exact hP (hP_bool.mp hp)
        rw [ite_eq_right hPn]
        have hge : k c ≤ d := Nat.le_of_not_gt hdk
        have hgt : m < wordWalk k c := by
          have hdge : (k c : ℤ) ≤ (d : ℤ) := Nat.cast_le.mpr hge
          rw [hd, hws] at hdge
          omega
        have hmc : wordInf k c b = m := by
          rw [hsplit, min_eq_right (le_of_lt hgt)]
        have hstep : d + 1 - k c = (wordWalk k c - wordInf k c b).toNat := by
          apply Nat.cast_injective (R := ℤ)
          have hkdl : k c ≤ d + 1 := by omega
          rw [Nat.cast_sub hkdl, Nat.cast_add, Nat.cast_one, hmc]
          have hcastD : ((wordWalk k c - m).toNat : ℤ) = wordWalk k c - m :=
            Int.toNat_sub_of_le (le_of_lt hgt)
          rw [hcastD]
          omega
        rw [hstep, ih hcle]



private theorem toNat_sub_min_add (I W m : ℤ) (hIW : I ≤ W) :
    (min W m - I).toNat + (m - W).toNat = (m - I).toNat := by
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add]
  by_cases hmW : m ≤ W
  · have hmin : min W m = m := min_eq_right hmW
    rw [hmin, Int.toNat_of_nonpos (by omega : m - W ≤ 0)]
    simp
  · have hWm : W ≤ m := by omega
    have hmI : I ≤ m := le_trans hIW hWm
    have hmin : min W m = W := min_eq_left hWm
    rw [hmin, Int.toNat_sub_of_le hIW, Int.toNat_sub_of_le hWm, Int.toNat_sub_of_le hmI]
    omega

private theorem toNat_sub_min_of_le (I W m : ℤ) (hm : m ≤ W) :
    (m - min I W).toNat = (m - I).toNat := by
  by_cases hIW : I ≤ W
  · rw [min_eq_left hIW]
  · have hWI : W ≤ I := by omega
    rw [min_eq_right hWI, Int.toNat_of_nonpos (by omega : m - W ≤ 0),
      Int.toNat_of_nonpos (by omega : m - I ≤ 0)]

private theorem min_add_toNat_sub (a b : ℤ) :
    min a b + ((b - a).toNat : ℤ) = b := by
  by_cases hab : a ≤ b
  · rw [min_eq_left hab, Int.toNat_sub_of_le hab]
    omega
  · have hba : b ≤ a := by omega
    rw [min_eq_right hba, Int.toNat_of_nonpos (by omega : b - a ≤ 0)]
    omega

private theorem sub_toNat_sub_sub (a b c : ℤ) :
    (a - b) - ((c - b).toNat : ℤ) = a - max b c := by
  by_cases hbc : c ≤ b
  · rw [max_eq_left hbc, Int.toNat_of_nonpos (by omega : c - b ≤ 0)]
    omega
  · have hcb : b ≤ c := by omega
    rw [max_eq_right hcb, Int.toNat_sub_of_le hcb]
    omega

private theorem sum_wordResidual_aux (k : ℕ → ℕ) (s : ℕ) (m₀ : ℤ)
    (hm : m₀ ≤ wordWalk k s) :
    ∑ i ∈ Finset.range s,
        (min (wordInf k (i + 1) s) m₀ - wordWalk k i).toNat =
      (m₀ - wordInf k 0 s).toNat := by
  induction s generalizing m₀ with
  | zero =>
      have hm0 : m₀ ≤ 0 := by simpa [wordWalk_zero] using hm
      simp [wordInf_self, wordWalk_zero, Int.toNat_of_nonpos hm0]
  | succ s ih =>
      let J : ℤ := wordInf k s (s + 1)
      let m' : ℤ := min J m₀
      have hJ : J = min (wordWalk k s) (wordWalk k (s + 1)) := wordInf_succ_left k s
      have hJle : J ≤ wordWalk k s := by
        rw [hJ]
        exact min_le_left _ _
      have hm' : m' ≤ wordWalk k s := le_trans (min_le_left _ _) hJle
      have hfirst := ih m' hm'
      rw [Finset.sum_range_succ]
      have hsum : ∑ i ∈ Finset.range s,
          (min (wordInf k (i + 1) (s + 1)) m₀ - wordWalk k i).toNat =
          ∑ i ∈ Finset.range s,
            (min (wordInf k (i + 1) s) m' - wordWalk k i).toNat := by
        apply Finset.sum_congr rfl
        intro i hi
        have his : i < s := Finset.mem_range.mp hi
        have hsplit : wordInf k (i + 1) (s + 1) =
            min (wordInf k (i + 1) s) J :=
          wordInf_split (Nat.succ_le_of_lt his) (Nat.le_succ s)
        rw [hsplit]
        rw [min_assoc]
      rw [hsum, hfirst]
      have hlast : (min (wordInf k (s + 1) (s + 1)) m₀ - wordWalk k s).toNat =
          (m₀ - wordWalk k s).toNat := by
        rw [wordInf_self, min_eq_right hm]
      rw [hlast]
      have hI_split : wordInf k 0 (s + 1) =
          min (wordInf k 0 s) J :=
        wordInf_split (Nat.zero_le s) (Nat.le_succ s)
      have hIle : wordInf k 0 s ≤ wordWalk k s := wordInf_le_self k 0 s
      have hm'eq : m' = min (wordWalk k s) m₀ := by
        dsimp [m']
        rw [hJ, min_assoc, min_eq_right hm]
      have hminIJ : min (wordInf k 0 s) J = min (wordInf k 0 s) (wordWalk k (s + 1)) := by
        rw [hJ, ← min_assoc, min_eq_left hIle]
      rw [hI_split, hminIJ]
      have htoNat : (m₀ - min (wordInf k 0 s) (wordWalk k (s + 1))).toNat =
          (m₀ - wordInf k 0 s).toNat :=
        toNat_sub_min_of_le (wordInf k 0 s) (wordWalk k (s + 1)) m₀ hm
      rw [htoNat]
      rw [hm'eq]
      exact toNat_sub_min_add (wordInf k 0 s) (wordWalk k s) m₀ hIle



private theorem sum_wordResidual_eq (k : ℕ → ℕ) (b : ℕ) :
    ∑ i ∈ Finset.range b, (wordResidual k i b : ℤ) =
      wordWalk k b - wordInf k 0 b := by
  have h := sum_wordResidual_aux k b (wordWalk k b) le_rfl
  have hsum : ∑ i ∈ Finset.range b, wordResidual k i b =
      (wordWalk k b - wordInf k 0 b).toNat := by
    rw [← h]
    apply Finset.sum_congr rfl
    intro i hi
    have hib : i < b := Finset.mem_range.mp hi
    rw [wordResidual, ite_eq_left hib]
    have hb : wordInf k (i + 1) b ≤ wordWalk k b := wordInf_le_self k (i + 1) b
    rw [min_eq_left hb]
  rw [← Nat.cast_sum, hsum, Int.toNat_sub_of_le (wordInf_le_self k 0 b)]

private theorem sum_wordResidual_range_of_wordInf (k : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    ∑ i ∈ Finset.range s, wordResidual k i t =
      (wordInf k s t - wordInf k 0 s).toNat := by
  have hle : wordInf k s t ≤ wordWalk k s :=
    wordInf_le_of_mem (le_refl s) hst
  have h := sum_wordResidual_aux k s (wordInf k s t) hle
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  have his : i < s := Finset.mem_range.mp hi
  rw [wordResidual, ite_eq_left (lt_of_lt_of_le his hst)]
  rw [wordInf_split (Nat.succ_le_of_lt his) hst]

private theorem sum_wordResidual_range_of_wordInf_cast (k : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    ∑ i ∈ Finset.range s, (wordResidual k i t : ℤ) =
      ((wordInf k s t - wordInf k 0 s).toNat : ℤ) := by
  rw [← Nat.cast_sum, sum_wordResidual_range_of_wordInf k hst]

private theorem wordResidual_le_of_le {k : ℕ → ℕ} {i s t : ℕ}
    (his : i < s) (hst : s ≤ t) : wordResidual k i t ≤ wordResidual k i s := by
  rw [wordResidual, wordResidual,
    ite_eq_left (lt_of_lt_of_le his hst), ite_eq_left his]
  apply Int.toNat_le_toNat
  rw [wordInf_split (Nat.succ_le_of_lt his) hst]
  exact sub_le_sub_right (min_le_left _ _) (wordWalk k i)

private theorem sum_abs_wordResidual_sub_aux (k : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    ∑ i ∈ Finset.range t, |(wordResidual k i s : ℤ) - wordResidual k i t| =
      wordWalk k s - max (wordInf k 0 s) (wordInf k s t) + (wordWalk k t - wordInf k s t) := by
  have hsplit : ∑ i ∈ Finset.range t,
      |(wordResidual k i s : ℤ) - wordResidual k i t| =
      (∑ i ∈ Finset.range s,
        |(wordResidual k i s : ℤ) - wordResidual k i t|) +
      (∑ i ∈ Finset.Ico s t,
        |(wordResidual k i s : ℤ) - wordResidual k i t|) := by
    rw [← Finset.sum_range_add_sum_Ico
      (fun i => |(wordResidual k i s : ℤ) - wordResidual k i t|) hst]
  have h_range_abs : ∑ i ∈ Finset.range s,
        |(wordResidual k i s : ℤ) - wordResidual k i t| =
      ∑ i ∈ Finset.range s,
        ((wordResidual k i s : ℤ) - wordResidual k i t) := by
    apply Finset.sum_congr rfl
    intro i hi
    have his : i < s := Finset.mem_range.mp hi
    have hle := wordResidual_le_of_le (k := k) his hst
    apply abs_of_nonneg
    have hcast : (wordResidual k i t : ℤ) ≤ (wordResidual k i s : ℤ) := Nat.cast_le.mpr hle
    omega
  have h_Ico_abs : ∑ i ∈ Finset.Ico s t,
        |(wordResidual k i s : ℤ) - wordResidual k i t| =
      ∑ i ∈ Finset.Ico s t, (wordResidual k i t : ℤ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hsi : s ≤ i := (Finset.mem_Ico.mp hi).1
    have hz : wordResidual k i s = 0 := by
      rw [wordResidual, ite_eq_right (not_lt.mpr hsi)]
    rw [hz, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (Int.natCast_nonneg _)]
  have h_sum_s : ∑ i ∈ Finset.range s, (wordResidual k i s : ℤ) =
      wordWalk k s - wordInf k 0 s := sum_wordResidual_eq k s
  have h_sum_st : ∑ i ∈ Finset.range s, (wordResidual k i t : ℤ) =
      ((wordInf k s t - wordInf k 0 s).toNat : ℤ) :=
    sum_wordResidual_range_of_wordInf_cast k hst
  have h_range_sum : ∑ i ∈ Finset.range s,
      ((wordResidual k i s : ℤ) - wordResidual k i t) =
      wordWalk k s - max (wordInf k 0 s) (wordInf k s t) := by
    rw [Finset.sum_sub_distrib, h_sum_s, h_sum_st]
    exact sub_toNat_sub_sub (wordWalk k s) (wordInf k 0 s) (wordInf k s t)
  have h_Ico_sum : ∑ i ∈ Finset.Ico s t, (wordResidual k i t : ℤ) =
      wordWalk k t - wordInf k s t := by
    have hadd := Finset.sum_range_add_sum_Ico
      (fun i => (wordResidual k i t : ℤ)) hst
    have h_sum_t : ∑ i ∈ Finset.range t, (wordResidual k i t : ℤ) =
        wordWalk k t - wordInf k 0 t := sum_wordResidual_eq k t
    have hIt : wordInf k 0 t = min (wordInf k 0 s) (wordInf k s t) :=
      wordInf_split (Nat.zero_le s) hst
    rw [h_sum_t, h_sum_st, hIt] at hadd
    have hmin := min_add_toNat_sub (wordInf k 0 s) (wordInf k s t)
    omega
  rw [hsplit, h_range_abs, h_Ico_abs, h_range_sum, h_Ico_sum]

private theorem exists_wordResidual_split_aux (k : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    ∃ a ≤ s, (∀ i < a, wordResidual k i s = wordResidual k i t) ∧
      ∀ i, a < i → i < s → wordResidual k i t = 0 := by
  let m₀ := wordInf k s t
  let S := (Finset.range s).filter fun i => wordWalk k i < m₀
  have hzero_t : ∀ i, i < s → m₀ ≤ wordWalk k i → wordResidual k i t = 0 := by
    intro i his hge
    rw [wordResidual, ite_eq_left (lt_of_lt_of_le his hst)]
    apply Int.toNat_of_nonpos
    have hle : wordInf k (i + 1) t ≤ m₀ :=
      wordInf_mono_left (Nat.succ_le_of_lt his) hst
    omega
  by_cases hS : S.Nonempty
  · let a := S.max' hS
    have ha_mem : a ∈ S := Finset.max'_mem S hS
    have has : a < s := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1
    have hal : wordWalk k a < m₀ := (Finset.mem_filter.mp ha_mem).2
    refine ⟨a, le_of_lt has, ?_, ?_⟩
    · intro i hi
      have his : i < s := lt_trans hi has
      rw [wordResidual, wordResidual,
        ite_eq_left his, ite_eq_left (lt_of_lt_of_le his hst)]
      congr 1
      rw [wordInf_split (Nat.succ_le_of_lt his) hst]
      have hle_a : wordInf k (i + 1) s ≤ wordWalk k a :=
        wordInf_le_of_mem (Nat.succ_le_of_lt hi) (le_of_lt has)
      have hmin : min (wordInf k (i + 1) s) m₀ = wordInf k (i + 1) s :=
        min_eq_left (le_of_lt (lt_of_le_of_lt hle_a hal))
      rw [hmin]
    · intro i hai his
      have hnotlt : ¬ wordWalk k i < m₀ := by
        intro hlt
        have himem : i ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr his, hlt⟩
        have hle : i ≤ a := Finset.le_max' S i himem
        exact (not_lt_of_ge hle) hai
      exact hzero_t i his (by omega)
  · refine ⟨0, Nat.zero_le s, ?_, ?_⟩
    · intro i hi
      omega
    · intro i _ his
      have hnotlt : ¬ wordWalk k i < m₀ := by
        intro hlt
        exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr his, hlt⟩⟩
      exact hzero_t i his (by omega)

theorem wordResidual_le (k : ℕ → ℕ) (i b : ℕ) : wordResidual k i b ≤ k i - 1 := by
  exact wordResidual_le_aux k i b

/-- The records of the walk read backwards from `b` are the steps `i < b` of positive degree with
`W i ≤ W` on `(i, b]`, and their overshoots are the residuals. -/
theorem recordRanks_reverse_eq (k : ℕ → ℕ) (b : ℕ) :
    recordRanks 0 ((List.range b).reverse.map k) =
      ((List.range b).reverse.filter fun i => 1 ≤ k i ∧ wordWalk k i ≤ wordInf k (i + 1) b).map
        fun i => (k i, wordResidual k i b) := by
  have h := recordRanks_reverse_eq_aux k b b le_rfl
  rw [wordInf_self, sub_self, Int.toNat_zero] at h
  exact h

theorem wordResidual_eq_zero {k : ℕ → ℕ} {i b : ℕ}
    (h : ¬(1 ≤ k i ∧ wordWalk k i ≤ wordInf k (i + 1) b)) : wordResidual k i b = 0 := by
  exact wordResidual_eq_zero_aux h

/-- The variations of the residuals between two positions sum to an explicit function of the walk. -/
theorem sum_abs_wordResidual_sub (k : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    ∑ i ∈ Finset.range t, |(wordResidual k i s : ℤ) - wordResidual k i t| =
      wordWalk k s - max (wordInf k 0 s) (wordInf k s t) + (wordWalk k t - wordInf k s t) := by
  exact sum_abs_wordResidual_sub_aux k hst

/-- Between two positions `s ≤ t` at most one residual varies without vanishing at `s` or `t`: before
that step the residuals agree, and between that step and `s` the residuals at `t` vanish. -/
theorem exists_wordResidual_split (k : ℕ → ℕ) {s t : ℕ} (hst : s ≤ t) :
    ∃ a ≤ s, (∀ i < a, wordResidual k i s = wordResidual k i t) ∧
      ∀ i, a < i → i < s → wordResidual k i t = 0 := by
  exact exists_wordResidual_split_aux k hst

end LevyMaps
