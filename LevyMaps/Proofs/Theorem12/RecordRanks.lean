module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Ranks at the records of a skip-free walk

A list of degrees `k` is read as a walk with steps `k - 1`. At a weak record of the walk, the overshoot
above the previous maximum belongs to `{0, …, k - 1}`. Among the arrangements of a fixed multiset of
degrees whose walk ends at `-1`, given the degrees at the records, all the vectors of overshoots are
equally likely.
-/

@[expose] public section

namespace LevyMaps

/-- The degrees and the overshoots at the weak records of the walk with steps `k - 1`, when the walk
starts at distance `d` below its current maximum. -/
def recordRanks : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | d, k :: x => if d < k then (k, k - 1 - d) :: recordRanks 0 x else recordRanks (d + 1 - k) x

/-- An overshoot at a record of degree `k` is less than `k`. -/
theorem lt_of_mem_recordRanks {d : ℕ} {x : List ℕ} {q : ℕ × ℕ} (hq : q ∈ recordRanks d x) :
    q.2 < q.1 := by
  induction x generalizing d with
  | nil =>
      cases hq
  | cons k x ih =>
      by_cases hdk : d < k
      · rw [recordRanks, ite_eq_left hdk] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · simp
          omega
        · exact ih hq
      · rw [recordRanks, ite_eq_right hdk] at hq
        exact ih hq

private theorem recordRanks_nil_of_append {d : ℕ} {u v : List ℕ}
    (h : recordRanks d (u ++ v) = []) : recordRanks d u = [] := by
  induction u generalizing d with
  | nil => rfl
  | cons k u ih =>
      rw [List.cons_append] at h
      by_cases hdk : d < k
      · rw [recordRanks, ite_eq_left hdk] at h
        simp at h
      · rw [recordRanks, ite_eq_right hdk] at h
        rw [recordRanks, ite_eq_right hdk]
        exact ih h

private theorem recordRanks_nil_of_le {d d' : ℕ} {y : List ℕ}
    (h : recordRanks d y = []) (hle : d ≤ d') : recordRanks d' y = [] := by
  induction y generalizing d d' with
  | nil => rfl
  | cons k y ih =>
      by_cases hdk : d < k
      · rw [recordRanks, ite_eq_left hdk] at h
        simp at h
      · rw [recordRanks, ite_eq_right hdk] at h
        have hk : k ≤ d := by omega
        rw [recordRanks, ite_eq_right (by omega)]
        exact ih h (by omega)

private theorem recordRanks_nil_sum_le {d : ℕ} {y : List ℕ}
    (h : recordRanks d y = []) : y.sum ≤ d + y.length := by
  induction y generalizing d with
  | nil => simp
  | cons k y ih =>
      by_cases hdk : d < k
      · rw [recordRanks, ite_eq_left hdk] at h
        simp at h
      · rw [recordRanks, ite_eq_right hdk] at h
        have hk : k ≤ d := by omega
        have hle := ih h
        simp only [List.sum_cons, List.length_cons]
        omega

private theorem recordRanks_nil_iff_prefix_pos (d : ℕ) (y : List ℕ) :
    recordRanks d y = [] ↔
      ∀ n, 0 < n → n ≤ y.length → 0 < d + n - (y.take n).sum := by
  induction y generalizing d with
  | nil =>
      constructor
      · intro _ n hn hle
        simp at hle
        omega
      · intro _; rfl
  | cons k y ih =>
      constructor
      · intro h n hn hle
        by_cases hdk : d < k
        · rw [recordRanks, ite_eq_left hdk] at h
          simp at h
        · rw [recordRanks, ite_eq_right hdk] at h
          have hk : k ≤ d := by omega
          have hfirst : 0 < d + 1 - k := by omega
          obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
          cases t with
          | zero =>
              simpa using hfirst
          | succ t =>
              have htpos : 0 < t + 1 := by omega
              have htle : t + 1 ≤ y.length := by
                simp only [List.length_cons] at hle
                omega
              have hpos := (ih (d + 1 - k)).1 h (t + 1) htpos htle
              simp only [List.take_succ_cons, List.sum_cons]
              omega
      · intro H
        have H1 := H 1 (by omega) (by simp)
        simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil] at H1
        have hk : k ≤ d := by omega
        rw [recordRanks, ite_eq_right (by omega)]
        apply (ih (d + 1 - k)).2
        intro t htpos htle
        have Hn := H (t + 1) (by omega) (by simp [htle])
        simp only [List.take_succ_cons, List.sum_cons] at Hn
        omega

private theorem recordRanks_append_of_nil {d : ℕ} {y z : List ℕ}
    (h : recordRanks d y = []) :
    recordRanks d (y ++ z) = recordRanks (d + y.length - y.sum) z := by
  induction y generalizing d with
  | nil => simp
  | cons k y ih =>
      by_cases hdk : d < k
      · rw [recordRanks, ite_eq_left hdk] at h
        simp at h
      · rw [recordRanks, ite_eq_right hdk] at h
        have hk : k ≤ d := by omega
        have hle := recordRanks_nil_sum_le h
        rw [List.cons_append, recordRanks, ite_eq_right hdk]
        rw [ih h]
        congr 1
        simp only [List.length_cons, List.sum_cons]
        omega

private theorem recordRanks_nil_append {d : ℕ} {y z : List ℕ}
    (hy : recordRanks d y = []) (hz : recordRanks (d + y.length - y.sum) z = []) :
    recordRanks d (y ++ z) = [] := by
  rw [recordRanks_append_of_nil hy, hz]

private def eraseAux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d, k :: x =>
      if d < k then eraseAux 0 x
      else k :: eraseAux (d + 1 - k) x

private theorem eraseAux_recordRanks_nil (d : ℕ) (x : List ℕ) :
    recordRanks d (eraseAux d x) = [] := by
  induction x generalizing d with
  | nil => simp [eraseAux, recordRanks]
  | cons k x ih =>
      by_cases hdk : d < k
      · simp only [eraseAux, ite_eq_left hdk]
        exact recordRanks_nil_of_le (ih 0) (Nat.zero_le d)
      · rw [eraseAux, ite_eq_right hdk, recordRanks, ite_eq_right hdk]
        exact ih (d + 1 - k)

private theorem eraseAux_append_of_nil {d : ℕ} {u z : List ℕ}
    (h : recordRanks d u = []) :
    eraseAux d (u ++ z) = u ++ eraseAux (d + u.length - u.sum) z := by
  induction u generalizing d with
  | nil => simp
  | cons k u ih =>
      by_cases hdk : d < k
      · rw [recordRanks, ite_eq_left hdk] at h
        simp at h
      · rw [recordRanks, ite_eq_right hdk] at h
        have hk : k ≤ d := by omega
        have hle := recordRanks_nil_sum_le h
        have hEq : (d + 1 - k) + u.length - u.sum =
            d + (k :: u).length - (k :: u).sum := by
          simp only [List.length_cons, List.sum_cons]
          omega
        calc
          eraseAux d ((k :: u) ++ z)
              = eraseAux d (k :: (u ++ z)) := by rw [List.cons_append]
          _ = k :: eraseAux (d + 1 - k) (u ++ z) := by simp [eraseAux, hdk]
          _ = k :: (u ++ eraseAux ((d + 1 - k) + u.length - u.sum) z) := by
            rw [ih h]
          _ = k :: (u ++ eraseAux (d + (k :: u).length - (k :: u).sum) z) := by
            rw [hEq]

private theorem eraseAux_eq_of_recordRanks_nil {d : ℕ} {y : List ℕ}
    (h : recordRanks d y = []) : eraseAux d y = y := by
  have h' := eraseAux_append_of_nil (d := d) (z := []) h
  simpa [eraseAux] using h'

private theorem coe_cons_eq_singleton_add (k : ℕ) (x : List ℕ) :
    ((k :: x : List ℕ) : Multiset ℕ) = ({k} : Multiset ℕ) + (x : Multiset ℕ) := by
  rw [Multiset.singleton_add, Multiset.cons_coe]

private theorem coe_append_eq_add (x y : List ℕ) :
    ((x ++ y : List ℕ) : Multiset ℕ) = (x : Multiset ℕ) + (y : Multiset ℕ) := by
  simp

private theorem eraseAux_add_ks (d : ℕ) (x : List ℕ) :
    (eraseAux d x : Multiset ℕ) +
        (((recordRanks d x).map Prod.fst : List ℕ) : Multiset ℕ) =
      (x : Multiset ℕ) := by
  induction x generalizing d with
  | nil => simp [eraseAux, recordRanks]
  | cons k x ih =>
      by_cases hdk : d < k
      · have h0 := ih 0
        rw [recordRanks, ite_eq_left hdk]
        simp only [eraseAux, ite_eq_left hdk, List.map_cons]
        rw [coe_cons_eq_singleton_add, coe_cons_eq_singleton_add]
        rw [← h0]
        ac_rfl
      · have h0 := ih (d + 1 - k)
        rw [recordRanks, ite_eq_right hdk]
        simp only [eraseAux, ite_eq_right hdk]
        rw [coe_cons_eq_singleton_add, coe_cons_eq_singleton_add]
        rw [← h0]
        ac_rfl

private theorem depth_append_of_recordFree {u v : List ℕ}
    (hu : recordRanks 0 u = []) (hv : recordRanks 0 v = []) :
    (u ++ v).length - (u ++ v).sum =
      (u.length - u.sum) + (v.length - v.sum) := by
  have hsu : u.sum ≤ u.length := by
    simpa using recordRanks_nil_sum_le hu
  have hsv : v.sum ≤ v.length := by
    simpa using recordRanks_nil_sum_le hv
  simp only [List.length_append, List.sum_append]
  omega

private def stepSum (l : List (ℕ × ℕ)) : ℕ :=
  (l.map fun q => q.1 - 1).sum

private def depthsSum (l : List (ℕ × ℕ)) : ℕ :=
  (l.map fun q => q.1 - 1 - q.2).sum

private theorem sum_map_fst_eq_stepSum_add_length (l : List (ℕ × ℕ))
    (hl : ∀ q ∈ l, q.2 < q.1) :
    (l.map Prod.fst).sum = stepSum l + l.length := by
  induction l with
  | nil => simp [stepSum]
  | cons q l ih =>
      have hq : q.2 < q.1 := hl q (by simp)
      have hk : 1 ≤ q.1 := by omega
      have hrest : ∀ p ∈ l, p.2 < p.1 := fun p hp => hl p (by simp [hp])
      have ih' := ih hrest
      simp only [stepSum, List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
      omega

private theorem depthsSum_le_stepSum (l : List (ℕ × ℕ)) :
    depthsSum l ≤ stepSum l := by
  induction l with
  | nil => simp [depthsSum, stepSum]
  | cons q l ih =>
      simp only [depthsSum, stepSum] at ih
      simp only [depthsSum, stepSum, List.map_cons, List.sum_cons]
      have hq : q.1 - 1 - q.2 ≤ q.1 - 1 := Nat.sub_le _ _
      omega

private def splitIndex (D : ℕ) (Y : List ℕ) : ℕ :=
  Nat.findGreatest (fun n => n - (Y.take n).sum ≤ D) Y.length

private def splitLeft (D : ℕ) (Y : List ℕ) : List ℕ :=
  Y.take (splitIndex D Y)

private def splitRight (D : ℕ) (Y : List ℕ) : List ℕ :=
  Y.drop (splitIndex D Y)

private theorem splitIndex_le (D : ℕ) (Y : List ℕ) : splitIndex D Y ≤ Y.length :=
  Nat.findGreatest_le _

private theorem splitIndex_depth_le (D : ℕ) (Y : List ℕ) :
    splitIndex D Y - (Y.take (splitIndex D Y)).sum ≤ D := by
  exact Nat.findGreatest_spec (P := fun n => n - (Y.take n).sum ≤ D)
    (Nat.zero_le Y.length) (by simp)

private theorem splitIndex_greatest {D : ℕ} {Y : List ℕ} {n : ℕ}
    (hmn : splitIndex D Y < n) (hn : n ≤ Y.length) :
    ¬ n - (Y.take n).sum ≤ D :=
  Nat.findGreatest_is_greatest
    (P := fun i => i - (Y.take i).sum ≤ D) (n := Y.length) hmn hn

private theorem splitIndex_depth_eq {Y : List ℕ} (hY : recordRanks 0 Y = []) {D : ℕ}
    (hD : D ≤ Y.length - Y.sum) :
    splitIndex D Y - (Y.take (splitIndex D Y)).sum = D := by
  set m := splitIndex D Y
  have hm_le : m ≤ Y.length := splitIndex_le D Y
  have hmP : m - (Y.take m).sum ≤ D := splitIndex_depth_le D Y
  by_cases hmlen : m = Y.length
  · have htake_m : Y.take m = Y := by
      rw [hmlen]
      exact List.take_length
    rw [htake_m] at hmP ⊢
    omega
  · have hlt : m < Y.length := Nat.lt_of_le_of_ne hm_le hmlen
    have hnot := splitIndex_greatest (D := D) (Y := Y) (n := m + 1)
      (by omega) (by omega)
    have hltD : D < (m + 1) - (Y.take (m + 1)).sum := by omega
    have hprefix : recordRanks 0 (Y.take m) = [] := by
      have hYeq : Y.take m ++ Y.drop m = Y := List.take_append_drop m Y
      rw [← hYeq] at hY
      exact recordRanks_nil_of_append hY
    have hsum_le : (Y.take m).sum ≤ m := by
      have hlen_take : (Y.take m).length = m := by
        simp [List.length_take, hm_le]
      have hle := recordRanks_nil_sum_le hprefix
      simpa [hlen_take] using hle
    have htake_succ : Y.take (m + 1) = Y.take m ++ [Y[m]] :=
      List.take_succ_eq_append_getElem hlt
    have hsum_next_ge : (Y.take m).sum ≤ (Y.take (m + 1)).sum := by
      rw [htake_succ, List.sum_append, List.sum_singleton]
      omega
    have hnext_le : (m + 1) - (Y.take (m + 1)).sum ≤
        (m - (Y.take m).sum) + 1 := by
      omega
    omega

private theorem split_recordFree {Y : List ℕ} (hY : recordRanks 0 Y = []) {D : ℕ}
    (hD : D ≤ Y.length - Y.sum) :
    Y = splitLeft D Y ++ splitRight D Y ∧
    recordRanks 0 (splitLeft D Y) = [] ∧
    recordRanks 0 (splitRight D Y) = [] ∧
    (splitLeft D Y).length - (splitLeft D Y).sum = D ∧
    (splitRight D Y).length - (splitRight D Y).sum = Y.length - Y.sum - D := by
  set m := splitIndex D Y
  set u := splitLeft D Y
  set v := splitRight D Y
  have hYuv : Y = u ++ v := by
    simp [u, v, splitLeft, splitRight, List.take_append_drop]
  have hu_free : recordRanks 0 u = [] := by
    rw [hYuv] at hY
    exact recordRanks_nil_of_append hY
  have hm_depth : u.length - u.sum = D := by
    have hspec := splitIndex_depth_eq (Y := Y) (by simpa [hYuv] using hY) (D := D) hD
    have hlen : u.length = splitIndex D Y := by
      calc
        u.length = (Y.take (splitIndex D Y)).length := rfl
        _ = min (splitIndex D Y) Y.length := List.length_take
        _ = splitIndex D Y := Nat.min_eq_left (splitIndex_le D Y)
    have hsum : u.sum = (Y.take (splitIndex D Y)).sum := by
      simp [u, splitLeft]
    rw [hlen, hsum]
    exact hspec
  have hv_free : recordRanks 0 v = [] := by
    rw [recordRanks_nil_iff_prefix_pos 0 v]
    intro t htpos htle
    have hmt_le : m + t ≤ Y.length := by
      have hlenv : v.length = Y.length - m := by
        simp [v, splitRight, m, List.length_drop]
      omega
    have hmt_m : m < m + t := by omega
    have hnot := splitIndex_greatest (D := D) (Y := Y) hmt_m hmt_le
    have hgt : D < (m + t) - (Y.take (m + t)).sum := by omega
    have htake_add : Y.take (m + t) = Y.take m ++ v.take t := by
      have := List.take_add (l := Y) (i := m) (j := t)
      simpa [v, splitRight, m] using this
    have hsum_take : (Y.take (m + t)).sum = (Y.take m).sum + (v.take t).sum := by
      rw [htake_add, List.sum_append]
    have hmP : u.length - u.sum = D := hm_depth
    have hprefix : recordRanks 0 u = [] := hu_free
    have hsum_le : u.sum ≤ u.length := by
      simpa using recordRanks_nil_sum_le hprefix
    have hm_eq : (Y.take m).length = u.length := by simp [u, splitLeft, m]
    have hm_len : (Y.take m).length = m := by
      rw [List.length_take]
      exact Nat.min_eq_left (splitIndex_le D Y)
    have hsum_m : (Y.take m).sum = u.sum := by simp [u, splitLeft, m]
    simp only [Nat.zero_add]
    omega
  have hdep_add : u.length - u.sum + (v.length - v.sum) = Y.length - Y.sum := by
    have hlen : Y.length = u.length + v.length := by simp [hYuv]
    have hsum : Y.sum = u.sum + v.sum := by simp [hYuv]
    have hu_le : u.sum ≤ u.length := by simpa using recordRanks_nil_sum_le hu_free
    have hv_le : v.sum ≤ v.length := by simpa using recordRanks_nil_sum_le hv_free
    omega
  refine ⟨hYuv, hu_free, hv_free, hm_depth, ?_⟩
  omega

private theorem split_unique {Y u v : List ℕ} (_hY : recordRanks 0 Y = [])
    (hu : recordRanks 0 u = []) (hv : recordRanks 0 v = [])
    (hYuv : Y = u ++ v) {D : ℕ} (hdu : u.length - u.sum = D) :
    u = splitLeft D Y ∧ v = splitRight D Y := by
  set m := splitIndex D Y
  set r := u.length
  have htake_r : Y.take r = u := by
    rw [hYuv]
    exact List.take_append_length
  have hr_le : r ≤ Y.length := by
    have := congrArg List.length hYuv
    simp only [List.length_append] at this
    omega
  have hrP : r - (Y.take r).sum ≤ D := by
    rw [htake_r]
    omega
  have hr_le_m : r ≤ m := Nat.le_findGreatest hr_le hrP
  have hm_le_r : m ≤ r := by
    by_contra hnot
    have hrm : r < m := by omega
    have htpos : 0 < m - r := by omega
    have hm_le_len : m ≤ Y.length := splitIndex_le D Y
    have hlenY : Y.length = u.length + v.length := by
      have := congrArg List.length hYuv
      simpa using this
    have htle : m - r ≤ v.length := by omega
    have hpos := (recordRanks_nil_iff_prefix_pos 0 v).1 hv (m - r) htpos htle
    simp only [Nat.zero_add] at hpos
    have htake_m : Y.take m = u ++ v.take (m - r) := by
      calc
        Y.take m = Y.take (u.length + (m - r)) := by
          congr 1
          omega
        _ = (u ++ v).take (u.length + (m - r)) := by rw [hYuv]
        _ = u ++ v.take (m - r) := List.take_length_add_append (m - r)
    have hsum_m : (Y.take m).sum = u.sum + (v.take (m - r)).sum := by
      rw [htake_m, List.sum_append]
    have hu_le : u.sum ≤ u.length := by simpa using recordRanks_nil_sum_le hu
    have hmP := splitIndex_depth_le D Y
    have hgt : D < m - (Y.take m).sum := by
      omega
    have hm_def : m = splitIndex D Y := rfl
    rw [hm_def] at hgt
    omega
  have hrm : r = m := le_antisymm hr_le_m hm_le_r
  have hdrop_r : Y.drop r = v := by
    rw [hYuv]
    simp [r]
  constructor
  · rw [← htake_r, hrm]
    rfl
  · rw [← hdrop_r, hrm]
    rfl

private def assemble : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], Y => Y
  | (k, r) :: l, Y =>
      splitLeft (k - 1 - r) Y ++ [k] ++ assemble l (splitRight (k - 1 - r) Y)

private theorem assemble_recordRanks (l : List (ℕ × ℕ)) (Y : List ℕ)
    (hl : ∀ q ∈ l, q.2 < q.1) (hY : recordRanks 0 Y = [])
    (hdep : depthsSum l ≤ Y.length - Y.sum) :
    recordRanks 0 (assemble l Y) = l := by
  induction l generalizing Y with
  | nil => simpa [assemble] using hY
  | cons q l ih =>
      rcases q with ⟨k, r⟩
      have hq : r < k := hl (k, r) (by simp)
      have hDk : k - 1 - r < k := by omega
      have hvalid_tail : ∀ p ∈ l, p.2 < p.1 := fun p hp => hl p (by simp [hp])
      have hcons : depthsSum ((k, r) :: l) = (k - 1 - r) + depthsSum l := by
        simp [depthsSum]
      have hDsum : k - 1 - r ≤ Y.length - Y.sum := by omega
      obtain ⟨hYuv, hu, hv, hdu, hdv⟩ := split_recordFree hY hDsum
      have hdepv : depthsSum l ≤ (splitRight (k - 1 - r) Y).length -
          (splitRight (k - 1 - r) Y).sum := by
        omega
      have ihv := ih (splitRight (k - 1 - r) Y) hvalid_tail hv hdepv
      change recordRanks 0 (splitLeft (k - 1 - r) Y ++ [k] ++
        assemble l (splitRight (k - 1 - r) Y)) = (k, r) :: l
      rw [List.append_assoc]
      rw [recordRanks_append_of_nil hu]
      have hdepth0 : 0 + (splitLeft (k - 1 - r) Y).length -
          (splitLeft (k - 1 - r) Y).sum = k - 1 - r := by
        simpa using hdu
      rw [hdepth0]
      change recordRanks (k - 1 - r) (k :: assemble l (splitRight (k - 1 - r) Y)) =
        (k, r) :: l
      rw [recordRanks, ite_eq_left hDk]
      have hrD : k - 1 - (k - 1 - r) = r := by omega
      rw [hrD, ihv]

private theorem assemble_multiset (l : List (ℕ × ℕ)) (Y : List ℕ) :
    (assemble l Y : Multiset ℕ) =
      (Y : Multiset ℕ) + (((l.map Prod.fst : List ℕ)) : Multiset ℕ) := by
  induction l generalizing Y with
  | nil => simp [assemble]
  | cons q l ih =>
      rcases q with ⟨k, r⟩
      set D := k - 1 - r
      set u := splitLeft D Y
      set v := splitRight D Y
      have hYuv : Y = u ++ v := by
        simp [u, v, splitLeft, splitRight, D, List.take_append_drop]
      have h_asm : ((u ++ [k] ++ assemble l v : List ℕ) : Multiset ℕ) =
          (u : Multiset ℕ) + ({k} : Multiset ℕ) + (assemble l v : Multiset ℕ) := by
        rw [coe_append_eq_add, coe_append_eq_add, Multiset.coe_singleton]
      have hmap : (((Prod.fst (k, r) :: l.map Prod.fst : List ℕ)) : Multiset ℕ) =
          ({k} : Multiset ℕ) + (((l.map Prod.fst : List ℕ)) : Multiset ℕ) := by
        rw [coe_cons_eq_singleton_add]
      change (((u ++ [k] ++ assemble l v : List ℕ)) : Multiset ℕ) =
        (Y : Multiset ℕ) + ((((k, r) :: l).map Prod.fst : List ℕ) : Multiset ℕ)
      rw [h_asm, ih v]
      have hYm : (Y : Multiset ℕ) = (u : Multiset ℕ) + (v : Multiset ℕ) := by
        rw [hYuv, coe_append_eq_add]
      rw [hYm]
      simp only [List.map_cons]
      rw [hmap]
      ac_rfl

private theorem erase_assemble (l : List (ℕ × ℕ)) (Y : List ℕ)
    (hl : ∀ q ∈ l, q.2 < q.1) (hY : recordRanks 0 Y = [])
    (hdep : depthsSum l ≤ Y.length - Y.sum) :
    eraseAux 0 (assemble l Y) = Y := by
  induction l generalizing Y with
  | nil => simpa [assemble] using eraseAux_eq_of_recordRanks_nil hY
  | cons q l ih =>
      rcases q with ⟨k, r⟩
      have hq : r < k := hl (k, r) (by simp)
      have hDk : k - 1 - r < k := by omega
      have hvalid_tail : ∀ p ∈ l, p.2 < p.1 := fun p hp => hl p (by simp [hp])
      have hcons : depthsSum ((k, r) :: l) = (k - 1 - r) + depthsSum l := by
        simp [depthsSum]
      have hDsum : k - 1 - r ≤ Y.length - Y.sum := by omega
      obtain ⟨hYuv, hu, hv, hdu, hdv⟩ := split_recordFree hY hDsum
      have hdepv : depthsSum l ≤ (splitRight (k - 1 - r) Y).length -
          (splitRight (k - 1 - r) Y).sum := by omega
      have ihv := ih (splitRight (k - 1 - r) Y) hvalid_tail hv hdepv
      change eraseAux 0 (splitLeft (k - 1 - r) Y ++ [k] ++
        assemble l (splitRight (k - 1 - r) Y)) = Y
      rw [List.append_assoc]
      rw [eraseAux_append_of_nil hu]
      have hdepth0 : 0 + (splitLeft (k - 1 - r) Y).length -
          (splitLeft (k - 1 - r) Y).sum = k - 1 - r := by
        simpa using hdu
      rw [hdepth0]
      change splitLeft (k - 1 - r) Y ++
        eraseAux (k - 1 - r) (k :: assemble l (splitRight (k - 1 - r) Y)) = Y
      rw [show eraseAux (k - 1 - r) (k :: assemble l (splitRight (k - 1 - r) Y)) =
          eraseAux 0 (assemble l (splitRight (k - 1 - r) Y)) by
        simp [eraseAux, hDk]]
      rw [ihv]
      exact hYuv.symm

private theorem exists_decomp_of_recordRanks_cons {d : ℕ} {x : List ℕ} {k r : ℕ}
    {l : List (ℕ × ℕ)} (h : recordRanks d x = (k, r) :: l) :
    ∃ u z : List ℕ, x = u ++ k :: z ∧ recordRanks d u = [] ∧
      d + u.length - u.sum = k - 1 - r ∧ recordRanks 0 z = l ∧
      eraseAux d x = u ++ eraseAux 0 z := by
  induction x generalizing d with
  | nil => simp [recordRanks] at h
  | cons a x ih =>
      by_cases hda : d < a
      · rw [recordRanks, ite_eq_left hda] at h
        simp only [List.cons.injEq, Prod.mk.injEq] at h
        rcases h with ⟨⟨hka, hra⟩, hl⟩
        subst hka
        subst hra
        refine ⟨[], x, ?_, ?_, ?_, ?_, ?_⟩
        · simp
        · simp [recordRanks]
        · simp only [List.length_nil, List.sum_nil, Nat.add_zero, Nat.sub_zero]
          have : a - 1 - (a - 1 - d) = d := by omega
          exact this.symm
        · exact hl
        · simp [eraseAux, hda]
      · rw [recordRanks, ite_eq_right hda] at h
        obtain ⟨u, z, hx, hu, hdist, hz, herase⟩ := ih h
        refine ⟨a :: u, z, ?_, ?_, ?_, hz, ?_⟩
        · rw [hx, List.cons_append]
        · rw [recordRanks, ite_eq_right hda]
          exact hu
        · have hu_free : recordRanks d (a :: u) = [] := by
            rw [recordRanks, ite_eq_right hda]
            exact hu
          have hsum_le := recordRanks_nil_sum_le hu_free
          simp only [List.length_cons, List.sum_cons]
          omega
        · simp only [eraseAux, ite_eq_right hda]
          rw [herase, List.cons_append]

private theorem depthsSum_le_erase_depth {l : List (ℕ × ℕ)} {x : List ℕ}
    (hx : recordRanks 0 x = l) :
    depthsSum l ≤ (eraseAux 0 x).length - (eraseAux 0 x).sum := by
  induction l generalizing x with
  | nil => simp [depthsSum]
  | cons q l ih =>
      rcases q with ⟨k, r⟩
      obtain ⟨u, z, hxeq, hu, hdist, hz, herase⟩ :=
        exists_decomp_of_recordRanks_cons hx
      have hY'free : recordRanks 0 (eraseAux 0 z) = [] := eraseAux_recordRanks_nil 0 z
      have hdep_add := depth_append_of_recordFree hu hY'free
      have hdu : u.length - u.sum = k - 1 - r := by simpa using hdist
      have hih := ih hz
      simp only [depthsSum] at hih
      simp only [depthsSum, List.map_cons, List.sum_cons]
      rw [herase, hdep_add, hdu]
      omega

private theorem assemble_erase (l : List (ℕ × ℕ)) (x : List ℕ)
    (hl : ∀ q ∈ l, q.2 < q.1) (hx : recordRanks 0 x = l) :
    assemble l (eraseAux 0 x) = x := by
  induction l generalizing x with
  | nil =>
      rw [eraseAux_eq_of_recordRanks_nil hx]
      simp [assemble]
  | cons q l ih =>
      rcases q with ⟨k, r⟩
      have hvalid_tail : ∀ p ∈ l, p.2 < p.1 := fun p hp => hl p (by simp [hp])
      obtain ⟨u, z, hxeq, hu, hdist, hz, herase⟩ :=
        exists_decomp_of_recordRanks_cons hx
      have hYfree : recordRanks 0 (eraseAux 0 x) = [] := eraseAux_recordRanks_nil 0 x
      have hY'free : recordRanks 0 (eraseAux 0 z) = [] := eraseAux_recordRanks_nil 0 z
      have hdu : u.length - u.sum = k - 1 - r := by simpa using hdist
      have hsplit := split_unique hYfree hu hY'free herase (D := k - 1 - r) hdu
      have hdep_z : depthsSum l ≤ (eraseAux 0 z).length - (eraseAux 0 z).sum :=
        depthsSum_le_erase_depth hz
      have ihz := ih z hvalid_tail hz
      have hright : splitRight (k - 1 - r) (eraseAux 0 x) = eraseAux 0 z :=
        hsplit.2.symm
      have hleft : splitLeft (k - 1 - r) (eraseAux 0 x) = u :=
        hsplit.1.symm
      change splitLeft (k - 1 - r) (eraseAux 0 x) ++ [k] ++
        assemble l (splitRight (k - 1 - r) (eraseAux 0 x)) = x
      rw [hleft, hright, ihz]
      simpa using hxeq.symm

private def recordFreeTarget (m : Multiset ℕ) (ks : List ℕ) : Type :=
  {Y : List ℕ // (Y : Multiset ℕ) + (ks : Multiset ℕ) = m ∧ recordRanks 0 Y = []}

private theorem depthsSum_le_depth_of_add_eq {m : Multiset ℕ} {Y : List ℕ}
    {l : List (ℕ × ℕ)} (hm : m.sum + 1 = m.card) (hl : ∀ q ∈ l, q.2 < q.1)
    (hYadd : (Y : Multiset ℕ) + (((l.map Prod.fst : List ℕ)) : Multiset ℕ) = m) :
    depthsSum l ≤ Y.length - Y.sum := by
  let ks := l.map Prod.fst
  have hcard : Y.length + ks.length = m.card := by
    have := congrArg Multiset.card hYadd
    simpa [ks, Multiset.card_add, Multiset.coe_card] using this
  have hsum : Y.sum + ks.sum = m.sum := by
    have := congrArg Multiset.sum hYadd
    simpa [ks, Multiset.sum_add, Multiset.sum_coe] using this
  have hstep : ks.sum = stepSum l + l.length := by
    simpa [ks] using sum_map_fst_eq_stepSum_add_length l hl
  have hkslen : ks.length = l.length := by simp [ks]
  have hdep := depthsSum_le_stepSum l
  have hlen_eq : Y.length = Y.sum + stepSum l + 1 := by
    omega
  omega

private def recordRanksEquiv {m : Multiset ℕ} (hm : m.sum + 1 = m.card)
    (l : List (ℕ × ℕ)) (hl : ∀ q ∈ l, q.2 < q.1) :
    {x : List ℕ // (x : Multiset ℕ) = m ∧ recordRanks 0 x = l} ≃
      recordFreeTarget m (l.map Prod.fst) where
  toFun x :=
    ⟨eraseAux 0 x.1, by
      refine ⟨?_, eraseAux_recordRanks_nil 0 x.1⟩
      calc
        (eraseAux 0 x.1 : Multiset ℕ) +
            (((l.map Prod.fst : List ℕ)) : Multiset ℕ)
            = (eraseAux 0 x.1 : Multiset ℕ) +
                ((((recordRanks 0 x.1).map Prod.fst : List ℕ)) : Multiset ℕ) := by
              rw [x.2.2]
        _ = (x.1 : Multiset ℕ) := eraseAux_add_ks 0 x.1
        _ = m := x.2.1⟩
  invFun Y :=
    ⟨assemble l Y.1, by
      refine ⟨?_, ?_⟩
      · rw [assemble_multiset]
        exact Y.2.1
      · apply assemble_recordRanks l Y.1 hl Y.2.2
        exact depthsSum_le_depth_of_add_eq hm hl Y.2.1⟩
  left_inv x := by
    apply Subtype.ext
    exact assemble_erase l x.1 hl x.2.2
  right_inv Y := by
    apply Subtype.ext
    apply erase_assemble l Y.1 hl Y.2.2
    exact depthsSum_le_depth_of_add_eq hm hl Y.2.1

/-- For the arrangements of a multiset of degrees with sum one less than its cardinality, the number of
arrangements with given degrees and overshoots at the records depends only on the degrees. -/
theorem card_recordRanks_eq {m : Multiset ℕ} (hm : m.sum + 1 = m.card) {l l' : List (ℕ × ℕ)}
    (hl : ∀ q ∈ l, q.2 < q.1) (hl' : ∀ q ∈ l', q.2 < q.1) (h : l.map Prod.fst = l'.map Prod.fst) :
    Nat.card {x : List ℕ // (x : Multiset ℕ) = m ∧ recordRanks 0 x = l} =
      Nat.card {x : List ℕ // (x : Multiset ℕ) = m ∧ recordRanks 0 x = l'} := by
  calc
    Nat.card {x : List ℕ // (x : Multiset ℕ) = m ∧ recordRanks 0 x = l}
        = Nat.card (recordFreeTarget m (l.map Prod.fst)) :=
          Nat.card_congr (recordRanksEquiv hm l hl)
    _ = Nat.card (recordFreeTarget m (l'.map Prod.fst)) := by rw [h]
    _ = Nat.card {x : List ℕ // (x : Multiset ℕ) = m ∧ recordRanks 0 x = l'} :=
          (Nat.card_congr (recordRanksEquiv hm l' hl')).symm

end LevyMaps
