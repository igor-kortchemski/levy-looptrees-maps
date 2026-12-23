module

public import LevyMaps.Proofs.Theorem21.SmallDegrees
public import Mathlib.Data.List.FinRange

/-!
# Records of a uniform arrangement and sampling of child slots without replacement
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

/-- The child slots of a row of degrees: a parent and the rank of one of its children. -/
abbrev Slot {m : ℕ} (x : Fin m → ℕ) : Type := Σ i : Fin m, Fin (x i)

/-- An enumeration of all the child slots; a uniform one is a sampling without replacement. -/
abbrev SlotOrder {m : ℕ} (x : Fin m → ℕ) : Type := Fin (∑ i, x i) ≃ Slot x

/-- The records of a word of parents, each with its overshoot, started from the depth `d`. -/
def slotRecords {m : ℕ} (x : Fin m → ℕ) : ℕ → List (Fin m) → List (Fin m × ℕ)
  | _, [] => []
  | d, v :: l =>
      if d < x v then (v, x v - 1 - d) :: slotRecords x 0 l else slotRecords x (d + 1 - x v) l

/-- The first `h` slots of an enumeration, as pairs of a parent and a rank. -/
def slotPrefix {m : ℕ} {x : Fin m → ℕ} (σ : SlotOrder x) (h : ℕ) : List (Fin m × ℕ) :=
  (List.ofFn fun i => ((σ i).1, ((σ i).2 : ℕ))).take h

/-- The proportion of the enumerations of the slots with a given property. -/
def slotProb {m : ℕ} (x : Fin m → ℕ) (E : Set (SlotOrder x)) : ℝ :=
  (Nat.card E : ℝ) / Nat.card (SlotOrder x)

/-- Forgetting the names of the parents gives the records of the arrangement. -/
theorem map_slotRecords_eq_arrangedRecords {m : ℕ} (x : Fin m → ℕ) (p : Equiv.Perm (Fin m)) :
    (slotRecords x 0 (List.ofFn p)).map (fun q => (x q.1, q.2)) = arrangedRecords x p := by
  unfold arrangedRecords
  have h : ∀ (d : ℕ) (l : List (Fin m)),
      (slotRecords x d l).map (fun q => (x q.1, q.2)) = recordRanks d (l.map x) := by
    intro d l
    induction l generalizing d with
    | nil => rfl
    | cons v l ih =>
        rw [List.map_cons]
        unfold slotRecords
        split_ifs with hd
        · simp [recordRanks, hd, ih 0]
        · simp [recordRanks, hd, ih (d + 1 - x v)]
  simpa only [List.map_ofFn, Function.comp_def] using h 0 (List.ofFn p)

/-- The parents at the records are distinct, so there are at most as many records as slots. -/
theorem length_slotRecords_le {m : ℕ} (x : Fin m → ℕ) (p : Equiv.Perm (Fin m)) :
    ((slotRecords x 0 (List.ofFn p)).map Prod.fst).Nodup ∧
      (slotRecords x 0 (List.ofFn p)).length ≤ ∑ i, x i := by
  have hsublist : ∀ (d : ℕ) (l : List (Fin m)),
      ((slotRecords x d l).map Prod.fst).Sublist l := by
    intro d l
    induction l generalizing d with
    | nil => exact List.Sublist.slnil
    | cons v l ih =>
        unfold slotRecords
        split_ifs with hd
        · simp only [List.map_cons]
          exact List.Sublist.cons_cons v (ih 0)
        · exact List.Sublist.cons v (ih (d + 1 - x v))
  have hnodup : (List.ofFn p).Nodup := List.nodup_ofFn_ofInjective p.injective
  have hlen : ∀ (d : ℕ) (l : List (Fin m)),
      (slotRecords x d l).length ≤ (l.map x).sum := by
    intro d l
    induction l generalizing d with
    | nil => simp [slotRecords]
    | cons v l ih =>
        unfold slotRecords
        split_ifs with hd
        · simp only [List.length_cons, List.map_cons, List.sum_cons]
          have hv : 1 ≤ x v := by omega
          have := ih 0
          omega
        · simp only [List.map_cons, List.sum_cons]
          have hv : 0 ≤ x v := Nat.zero_le _
          have := ih (d + 1 - x v)
          omega
  refine ⟨?_, ?_⟩
  · exact (hsublist 0 (List.ofFn p)).nodup hnodup
  · calc
      (slotRecords x 0 (List.ofFn p)).length
          ≤ ((List.ofFn p).map x).sum := hlen 0 (List.ofFn p)
      _ = (List.ofFn fun i => x (p i)).sum := by rw [List.map_ofFn]; rfl
      _ = ∑ i, x (p i) := List.sum_ofFn
      _ = ∑ i, x i := Equiv.sum_comp p x

private theorem slotRecords_map_eq_recordRanks {m : ℕ} (x : Fin m → ℕ) (d : ℕ)
    (l : List (Fin m)) :
    (slotRecords x d l).map (fun q => (x q.1, q.2)) = recordRanks d (l.map x) := by
  induction l generalizing d with
  | nil => rfl
  | cons v l ih =>
      rw [List.map_cons]
      unfold slotRecords
      split_ifs with hd
      · simp [recordRanks, hd, ih 0]
      · simp [recordRanks, hd, ih (d + 1 - x v)]

private theorem slotRecords_eq_nil_iff_recordRanks {m : ℕ} (x : Fin m → ℕ) {d : ℕ}
    {l : List (Fin m)} :
    slotRecords x d l = [] ↔ recordRanks d (l.map x) = [] := by
  constructor
  · intro h
    rw [← slotRecords_map_eq_recordRanks x d l, h]
    simp
  · intro h
    rw [← slotRecords_map_eq_recordRanks x d l] at h
    exact List.map_eq_nil_iff.mp h

private theorem slotRecords_fst_sublist {m : ℕ} (x : Fin m → ℕ) (d : ℕ)
    (l : List (Fin m)) : ((slotRecords x d l).map Prod.fst).Sublist l := by
  induction l generalizing d with
  | nil => exact List.Sublist.slnil
  | cons v l ih =>
      unfold slotRecords
      split_ifs with hd
      · simp only [List.map_cons]
        exact List.Sublist.cons_cons v (ih 0)
      · exact List.Sublist.cons v (ih (d + 1 - x v))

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

private theorem slotRecords_nil_of_le {m : ℕ} (x : Fin m → ℕ) {d d' : ℕ}
    {y : List (Fin m)} (h : slotRecords x d y = []) (hle : d ≤ d') :
    slotRecords x d' y = [] := by
  rw [slotRecords_eq_nil_iff_recordRanks] at h ⊢
  exact recordRanks_nil_of_le h hle

private theorem slotRecords_nil_sum_le {m : ℕ} (x : Fin m → ℕ) {d : ℕ}
    {y : List (Fin m)} (h : slotRecords x d y = []) :
    (y.map x).sum ≤ d + y.length := by
  rw [slotRecords_eq_nil_iff_recordRanks] at h
  simpa using recordRanks_nil_sum_le h

private theorem slotRecords_append_of_nil {m : ℕ} (x : Fin m → ℕ) {d : ℕ}
    {u z : List (Fin m)} (h : slotRecords x d u = []) :
    slotRecords x d (u ++ z) =
      slotRecords x (d + u.length - (u.map x).sum) z := by
  induction u generalizing d with
  | nil => simp
  | cons v u ih =>
      by_cases hdv : d < x v
      · unfold slotRecords at h
        rw [ite_eq_left hdv] at h
        simp at h
      · unfold slotRecords at h
        rw [ite_eq_right hdv] at h
        have hxv : x v ≤ d := Nat.le_of_not_lt hdv
        have hle := slotRecords_nil_sum_le x h
        rw [List.cons_append]
        rw [show slotRecords x d (v :: (u ++ z)) =
            slotRecords x (d + 1 - x v) (u ++ z) from by simp [slotRecords, hdv]]
        rw [ih h]
        congr 1
        have h1 : (d + 1 - x v) + u.length = d + (u.length + 1) - x v := by omega
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        rw [h1, Nat.sub_sub]

private def eraseSlots {m : ℕ} (x : Fin m → ℕ) : ℕ → List (Fin m) → List (Fin m)
  | _, [] => []
  | d, v :: l =>
      if d < x v then eraseSlots x 0 l
      else v :: eraseSlots x (d + 1 - x v) l

private theorem eraseSlots_slotRecords_nil {m : ℕ} (x : Fin m → ℕ) (d : ℕ)
    (l : List (Fin m)) : slotRecords x d (eraseSlots x d l) = [] := by
  induction l generalizing d with
  | nil => simp [eraseSlots, slotRecords]
  | cons v l ih =>
      by_cases hdv : d < x v
      · simp only [eraseSlots, ite_eq_left hdv]
        exact slotRecords_nil_of_le x (ih 0) (Nat.zero_le d)
      · rw [eraseSlots, ite_eq_right hdv]
        unfold slotRecords
        rw [ite_eq_right hdv]
        exact ih (d + 1 - x v)

private theorem eraseSlots_append_of_nil {m : ℕ} (x : Fin m → ℕ) {d : ℕ}
    {u z : List (Fin m)} (h : slotRecords x d u = []) :
    eraseSlots x d (u ++ z) =
      u ++ eraseSlots x (d + u.length - (u.map x).sum) z := by
  induction u generalizing d with
  | nil => simp
  | cons v u ih =>
      by_cases hdv : d < x v
      · unfold slotRecords at h
        rw [ite_eq_left hdv] at h
        simp at h
      · unfold slotRecords at h
        rw [ite_eq_right hdv] at h
        have hle := slotRecords_nil_sum_le x h
        have hEq : (d + 1 - x v) + u.length - (u.map x).sum =
            d + (v :: u).length - ((v :: u).map x).sum := by
          have hxv : x v ≤ d := Nat.le_of_not_lt hdv
          have h1 : (d + 1 - x v) + u.length = d + (u.length + 1) - x v := by omega
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          rw [h1, Nat.sub_sub]
        calc
          eraseSlots x d ((v :: u) ++ z)
              = eraseSlots x d (v :: (u ++ z)) := by rw [List.cons_append]
          _ = v :: eraseSlots x (d + 1 - x v) (u ++ z) := by
              simp [eraseSlots, hdv]
          _ = v :: (u ++ eraseSlots x ((d + 1 - x v) + u.length - (u.map x).sum) z) := by
              rw [ih h]
          _ = v :: (u ++ eraseSlots x (d + (v :: u).length - ((v :: u).map x).sum) z) := by
              rw [hEq]

private theorem eraseSlots_eq_of_nil {m : ℕ} (x : Fin m → ℕ) {d : ℕ}
    {y : List (Fin m)} (h : slotRecords x d y = []) : eraseSlots x d y = y := by
  have h' := eraseSlots_append_of_nil x (d := d) (z := []) h
  simpa [eraseSlots] using h'

private theorem eraseSlots_length_add_slotRecords_length {m : ℕ} (x : Fin m → ℕ) (d : ℕ)
    (l : List (Fin m)) :
    (eraseSlots x d l).length + (slotRecords x d l).length = l.length := by
  induction l generalizing d with
  | nil => simp [eraseSlots, slotRecords]
  | cons v l ih =>
      by_cases hdv : d < x v
      · have hi := ih 0
        simp only [eraseSlots, slotRecords, ite_eq_left hdv, List.length_cons]
        omega
      · have hi := ih (d + 1 - x v)
        simp only [eraseSlots, slotRecords, ite_eq_right hdv, List.length_cons]
        omega

private theorem eraseSlots_sublist {m : ℕ} (x : Fin m → ℕ) (d : ℕ)
    (l : List (Fin m)) : (eraseSlots x d l).Sublist l := by
  induction l generalizing d with
  | nil => exact List.Sublist.slnil
  | cons v l ih =>
      by_cases hdv : d < x v
      · rw [eraseSlots, ite_eq_left hdv]
        exact List.Sublist.cons v (ih 0)
      · rw [eraseSlots, ite_eq_right hdv]
        exact List.Sublist.cons_cons v (ih (d + 1 - x v))

private theorem eraseSlots_not_mem_slotRecords {m : ℕ} (x : Fin m → ℕ) (d : ℕ)
    {l : List (Fin m)} (hl : l.Nodup) {v : Fin m}
    (hv : v ∈ eraseSlots x d l) : v ∉ (slotRecords x d l).map Prod.fst := by
  induction l generalizing d with
  | nil => simp [eraseSlots] at hv
  | cons a l ih =>
      have hnd : l.Nodup := (List.nodup_cons.mp hl).2
      have ha : a ∉ l := (List.nodup_cons.mp hl).1
      by_cases hda : d < x a
      · simp only [eraseSlots, ite_eq_left hda] at hv
        simp only [slotRecords, ite_eq_left hda, List.map_cons]
        intro hmem
        rcases List.mem_cons.mp hmem with hhead | hrest
        · have hvEq : v = a := by simpa using hhead
          have ha_mem : a ∈ l := by
            rw [← hvEq]
            exact (eraseSlots_sublist x 0 l).subset hv
          exact ha ha_mem
        · exact ih 0 hnd hv hrest
      · simp only [eraseSlots, ite_eq_right hda] at hv
        simp only [slotRecords, ite_eq_right hda]
        intro hmem
        rcases List.mem_cons.mp hv with hhead | hvtail
        · have hvEq : v = a := by simpa using hhead
          have ha_mem : a ∈ l := by
            rw [hvEq] at hmem
            exact (slotRecords_fst_sublist x (d + 1 - x a) l).subset hmem
          exact ha ha_mem
        · exact ih (d + 1 - x a) hnd hvtail hmem

private theorem eraseSlots_nodup {m : ℕ} (x : Fin m → ℕ) (d : ℕ)
    {l : List (Fin m)} (hl : l.Nodup) : (eraseSlots x d l).Nodup :=
  (eraseSlots_sublist x d l).nodup hl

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

private def slotSplitLeft {m : ℕ} (x : Fin m → ℕ) (D : ℕ) (Y : List (Fin m)) :
    List (Fin m) :=
  Y.take (splitIndex D (Y.map x))

private def slotSplitRight {m : ℕ} (x : Fin m → ℕ) (D : ℕ) (Y : List (Fin m)) :
    List (Fin m) :=
  Y.drop (splitIndex D (Y.map x))

private theorem map_slotSplitLeft {m : ℕ} (x : Fin m → ℕ) (D : ℕ) (Y : List (Fin m)) :
    (slotSplitLeft x D Y).map x = splitLeft D (Y.map x) := by
  simp [slotSplitLeft, splitLeft, List.map_take]

private theorem map_slotSplitRight {m : ℕ} (x : Fin m → ℕ) (D : ℕ) (Y : List (Fin m)) :
    (slotSplitRight x D Y).map x = splitRight D (Y.map x) := by
  simp [slotSplitRight, splitRight, List.map_drop]

private theorem slotSplit_recordFree {m : ℕ} {x : Fin m → ℕ} {Y : List (Fin m)}
    (hY : slotRecords x 0 Y = []) {D : ℕ}
    (hD : D ≤ Y.length - (Y.map x).sum) :
    Y = slotSplitLeft x D Y ++ slotSplitRight x D Y ∧
    slotRecords x 0 (slotSplitLeft x D Y) = [] ∧
    slotRecords x 0 (slotSplitRight x D Y) = [] ∧
    (slotSplitLeft x D Y).length - (slotSplitLeft x D Y |>.map x).sum = D ∧
    (slotSplitRight x D Y).length - (slotSplitRight x D Y |>.map x).sum =
      Y.length - (Y.map x).sum - D := by
  have hYd : recordRanks 0 (Y.map x) = [] := (slotRecords_eq_nil_iff_recordRanks x).mp hY
  obtain ⟨_, hu, hv, hdu, hdv⟩ := split_recordFree hYd (by simpa using hD)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [slotSplitLeft, slotSplitRight, List.take_append_drop]
  · rw [slotRecords_eq_nil_iff_recordRanks, map_slotSplitLeft]
    exact hu
  · rw [slotRecords_eq_nil_iff_recordRanks, map_slotSplitRight]
    exact hv
  · simpa [slotSplitLeft, splitLeft, List.map_take] using hdu
  · simpa [slotSplitRight, splitRight, List.map_drop] using hdv

private theorem slotSplit_unique {m : ℕ} {x : Fin m → ℕ} {Y u v : List (Fin m)}
    (hY : slotRecords x 0 Y = [])
    (hu : slotRecords x 0 u = []) (hv : slotRecords x 0 v = [])
    (hYuv : Y = u ++ v) {D : ℕ} (hdu : u.length - (u.map x).sum = D) :
    u = slotSplitLeft x D Y ∧ v = slotSplitRight x D Y := by
  have hYd := (slotRecords_eq_nil_iff_recordRanks x).mp hY
  have hud := (slotRecords_eq_nil_iff_recordRanks x).mp hu
  have hvd := (slotRecords_eq_nil_iff_recordRanks x).mp hv
  have hYuvd : Y.map x = u.map x ++ v.map x := by rw [hYuv, List.map_append]
  obtain ⟨hleft, hright⟩ := split_unique hYd hud hvd hYuvd (by simpa using hdu)
  set m := splitIndex D (Y.map x)
  have hm_le : m ≤ Y.length := by
    simpa [m] using splitIndex_le D (Y.map x)
  have hlen_split : (splitLeft D (Y.map x)).length = m := by
    simp [splitLeft, m, List.length_take, hm_le]
  have hlen_u : u.length = m := by
    have := congrArg List.length hleft
    simpa [hlen_split, List.length_map] using this
  constructor
  · have htake : Y.take u.length = u := by
      rw [hYuv]
      exact List.take_append_length
    rw [← htake, hlen_u]
    rfl
  · have hdrop : Y.drop u.length = v := by
      rw [hYuv]
      simp
    rw [← hdrop, hlen_u]
    rfl

private def slotAssemble {m : ℕ} (x : Fin m → ℕ) :
    List (Fin m × ℕ) → List (Fin m) → List (Fin m)
  | [], Y => Y
  | (v, r) :: l, Y =>
      slotSplitLeft x (x v - 1 - r) Y ++ [v] ++
        slotAssemble x l (slotSplitRight x (x v - 1 - r) Y)

private def assemble : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], Y => Y
  | (k, r) :: l, Y =>
      splitLeft (k - 1 - r) Y ++ [k] ++ assemble l (splitRight (k - 1 - r) Y)

private theorem map_slotAssemble {m : ℕ} (x : Fin m → ℕ)
    (l : List (Fin m × ℕ)) (Y : List (Fin m)) :
    (slotAssemble x l Y).map x =
      assemble (l.map fun q => (x q.1, q.2)) (Y.map x) := by
  induction l generalizing Y with
  | nil => simp [slotAssemble, assemble]
  | cons q l ih =>
      rcases q with ⟨v, r⟩
      simp [slotAssemble, assemble, map_slotSplitLeft, map_slotSplitRight, ih]

private theorem depth_append_of_slotFree {m : ℕ} (x : Fin m → ℕ) {u v : List (Fin m)}
    (hu : slotRecords x 0 u = []) (hv : slotRecords x 0 v = []) :
    (u ++ v).length - ((u ++ v).map x).sum =
      (u.length - (u.map x).sum) + (v.length - (v.map x).sum) := by
  have hsu : (u.map x).sum ≤ u.length := by
    simpa using slotRecords_nil_sum_le x (d := 0) hu
  have hsv : (v.map x).sum ≤ v.length := by
    simpa using slotRecords_nil_sum_le x (d := 0) hv
  simp only [List.length_append, List.map_append, List.sum_append]
  omega

private theorem slotAssemble_slotRecords {m : ℕ} (x : Fin m → ℕ)
    (l : List (Fin m × ℕ)) (Y : List (Fin m))
    (hl : ∀ q ∈ l, q.2 < x q.1) (hY : slotRecords x 0 Y = [])
    (hdep : depthsSum (l.map fun q => (x q.1, q.2)) ≤ Y.length - (Y.map x).sum) :
    slotRecords x 0 (slotAssemble x l Y) = l := by
  induction l generalizing Y with
  | nil => simpa [slotAssemble] using hY
  | cons q l ih =>
      rcases q with ⟨v, r⟩
      have hq : r < x v := hl (v, r) (by simp)
      have hDk : x v - 1 - r < x v := by omega
      have hvalid_tail : ∀ p ∈ l, p.2 < x p.1 := fun p hp => hl p (by simp [hp])
      have hdep' : (x v - 1 - r) +
          depthsSum (l.map fun q => (x q.1, q.2)) ≤ Y.length - (Y.map x).sum := by
        simpa [depthsSum, List.map_cons] using hdep
      have hDsum : x v - 1 - r ≤ Y.length - (Y.map x).sum := by omega
      obtain ⟨hYuv, hu, hv, hdu, hdv⟩ := slotSplit_recordFree (x := x) hY hDsum
      have hdepv : depthsSum (l.map fun q => (x q.1, q.2)) ≤
          (slotSplitRight x (x v - 1 - r) Y).length -
            ((slotSplitRight x (x v - 1 - r) Y).map x).sum := by
        omega
      have ihv := ih (slotSplitRight x (x v - 1 - r) Y) hvalid_tail hv hdepv
      change slotRecords x 0 (slotSplitLeft x (x v - 1 - r) Y ++ [v] ++
        slotAssemble x l (slotSplitRight x (x v - 1 - r) Y)) = (v, r) :: l
      rw [List.append_assoc]
      rw [slotRecords_append_of_nil x hu]
      have hdepth0 : 0 + (slotSplitLeft x (x v - 1 - r) Y).length -
          ((slotSplitLeft x (x v - 1 - r) Y).map x).sum = x v - 1 - r := by
        simpa using hdu
      rw [hdepth0]
      change slotRecords x (x v - 1 - r)
        (v :: slotAssemble x l (slotSplitRight x (x v - 1 - r) Y)) = (v, r) :: l
      rw [show slotRecords x (x v - 1 - r)
          (v :: slotAssemble x l (slotSplitRight x (x v - 1 - r) Y)) =
          (v, x v - 1 - (x v - 1 - r)) ::
            slotRecords x 0 (slotAssemble x l (slotSplitRight x (x v - 1 - r) Y)) by
        simp [slotRecords, hDk]]
      have hrD : x v - 1 - (x v - 1 - r) = r := by omega
      rw [hrD, ihv]

private theorem eraseSlots_slotAssemble {m : ℕ} (x : Fin m → ℕ)
    (l : List (Fin m × ℕ)) (Y : List (Fin m))
    (hl : ∀ q ∈ l, q.2 < x q.1) (hY : slotRecords x 0 Y = [])
    (hdep : depthsSum (l.map fun q => (x q.1, q.2)) ≤ Y.length - (Y.map x).sum) :
    eraseSlots x 0 (slotAssemble x l Y) = Y := by
  induction l generalizing Y with
  | nil => simpa [slotAssemble] using eraseSlots_eq_of_nil x hY
  | cons q l ih =>
      rcases q with ⟨v, r⟩
      have hq : r < x v := hl (v, r) (by simp)
      have hDk : x v - 1 - r < x v := by omega
      have hvalid_tail : ∀ p ∈ l, p.2 < x p.1 := fun p hp => hl p (by simp [hp])
      have hdep' : (x v - 1 - r) +
          depthsSum (l.map fun q => (x q.1, q.2)) ≤ Y.length - (Y.map x).sum := by
        simpa [depthsSum, List.map_cons] using hdep
      have hDsum : x v - 1 - r ≤ Y.length - (Y.map x).sum := by omega
      obtain ⟨hYuv, hu, hv, hdu, hdv⟩ := slotSplit_recordFree (x := x) hY hDsum
      have hdepv : depthsSum (l.map fun q => (x q.1, q.2)) ≤
          (slotSplitRight x (x v - 1 - r) Y).length -
            ((slotSplitRight x (x v - 1 - r) Y).map x).sum := by
        omega
      have ihv := ih (slotSplitRight x (x v - 1 - r) Y) hvalid_tail hv hdepv
      change eraseSlots x 0 (slotSplitLeft x (x v - 1 - r) Y ++ [v] ++
        slotAssemble x l (slotSplitRight x (x v - 1 - r) Y)) = Y
      rw [List.append_assoc]
      rw [eraseSlots_append_of_nil x hu]
      have hdepth0 : 0 + (slotSplitLeft x (x v - 1 - r) Y).length -
          ((slotSplitLeft x (x v - 1 - r) Y).map x).sum = x v - 1 - r := by
        simpa using hdu
      rw [hdepth0]
      change slotSplitLeft x (x v - 1 - r) Y ++
        eraseSlots x (x v - 1 - r)
          (v :: slotAssemble x l (slotSplitRight x (x v - 1 - r) Y)) = Y
      have hstep : eraseSlots x (x v - 1 - r)
          (v :: slotAssemble x l (slotSplitRight x (x v - 1 - r) Y)) =
          eraseSlots x 0 (slotAssemble x l (slotSplitRight x (x v - 1 - r) Y)) := by
        simp [eraseSlots, hDk]
      rw [hstep, ihv]
      exact hYuv.symm

private theorem exists_decomp_slotRecords_cons {m : ℕ} {x : Fin m → ℕ} {d : ℕ}
    {p : List (Fin m)} {v : Fin m} {r : ℕ} {l : List (Fin m × ℕ)}
    (h : slotRecords x d p = (v, r) :: l) :
    ∃ u z : List (Fin m), p = u ++ v :: z ∧ slotRecords x d u = [] ∧
      d + u.length - (u.map x).sum = x v - 1 - r ∧
      slotRecords x 0 z = l ∧ eraseSlots x d p = u ++ eraseSlots x 0 z := by
  induction p generalizing d with
  | nil => simp [slotRecords] at h
  | cons a p ih =>
      by_cases hda : d < x a
      · unfold slotRecords at h
        rw [ite_eq_left hda] at h
        simp only [List.cons.injEq, Prod.mk.injEq] at h
        rcases h with ⟨⟨hva, hra⟩, hl⟩
        subst hva
        subst hra
        refine ⟨[], p, ?_, ?_, ?_, ?_, ?_⟩
        · simp
        · simp [slotRecords]
        · simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.add_zero, Nat.sub_zero]
          omega
        · exact hl
        · simp [eraseSlots, hda]
      · unfold slotRecords at h
        rw [ite_eq_right hda] at h
        obtain ⟨u, z, hp, hu, hdist, hz, herase⟩ := ih h
        refine ⟨a :: u, z, ?_, ?_, ?_, hz, ?_⟩
        · rw [hp, List.cons_append]
        · unfold slotRecords
          rw [ite_eq_right hda]
          exact hu
        · have hu_free : slotRecords x d (a :: u) = [] := by
            unfold slotRecords
            rw [ite_eq_right hda]
            exact hu
          have hsum_le := slotRecords_nil_sum_le x hu_free
          have hxa : x a ≤ d := Nat.le_of_not_lt hda
          have h1 : (d + 1 - x a) + u.length = d + (u.length + 1) - x a := by omega
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h2 : d + (u.length + 1) - (x a + (u.map x).sum) =
              ((d + 1 - x a) + u.length) - (u.map x).sum := by
            rw [← Nat.sub_sub, h1]
          rw [h2]
          exact hdist
        · simp only [eraseSlots, ite_eq_right hda]
          rw [herase, List.cons_append]

private theorem slotDepths_le_erase_depth {m : ℕ} (x : Fin m → ℕ)
    {l : List (Fin m × ℕ)} {p : List (Fin m)} (hp : slotRecords x 0 p = l) :
    depthsSum (l.map fun q => (x q.1, q.2)) ≤
      (eraseSlots x 0 p).length - ((eraseSlots x 0 p).map x).sum := by
  induction l generalizing p with
  | nil => simp [depthsSum]
  | cons q l ih =>
      rcases q with ⟨v, r⟩
      obtain ⟨u, z, hpeq, hu, hdist, hz, herase⟩ :=
        exists_decomp_slotRecords_cons (x := x) hp
      have hY'free : slotRecords x 0 (eraseSlots x 0 z) = [] :=
        eraseSlots_slotRecords_nil x 0 z
      have hdep_add := depth_append_of_slotFree x hu hY'free
      have hdu : u.length - (u.map x).sum = x v - 1 - r := by simpa using hdist
      have hih := ih hz
      simp only [depthsSum] at hih
      simp only [depthsSum, List.map_cons, List.sum_cons]
      rw [herase, hdep_add, hdu]
      omega

private theorem slotAssemble_erase {m : ℕ} (x : Fin m → ℕ)
    (l : List (Fin m × ℕ)) (p : List (Fin m))
    (hl : ∀ q ∈ l, q.2 < x q.1) (hp : slotRecords x 0 p = l) :
    slotAssemble x l (eraseSlots x 0 p) = p := by
  induction l generalizing p with
  | nil =>
      rw [eraseSlots_eq_of_nil x hp]
      simp [slotAssemble]
  | cons q l ih =>
      rcases q with ⟨v, r⟩
      have hvalid_tail : ∀ p ∈ l, p.2 < x p.1 := fun p hp => hl p (by simp [hp])
      obtain ⟨u, z, hpeq, hu, hdist, hz, herase⟩ :=
        exists_decomp_slotRecords_cons (x := x) hp
      have hYfree : slotRecords x 0 (eraseSlots x 0 p) = [] :=
        eraseSlots_slotRecords_nil x 0 p
      have hY'free : slotRecords x 0 (eraseSlots x 0 z) = [] :=
        eraseSlots_slotRecords_nil x 0 z
      have hdu : u.length - (u.map x).sum = x v - 1 - r := by simpa using hdist
      have hsplit := slotSplit_unique (x := x) hYfree hu hY'free herase (D := x v - 1 - r) hdu
      have hdep_z : depthsSum (l.map fun q => (x q.1, q.2)) ≤
          (eraseSlots x 0 z).length - ((eraseSlots x 0 z).map x).sum :=
        slotDepths_le_erase_depth x hz
      have ihz := ih z hvalid_tail hz
      have hleft : slotSplitLeft x (x v - 1 - r) (eraseSlots x 0 p) = u :=
        hsplit.1.symm
      have hright : slotSplitRight x (x v - 1 - r) (eraseSlots x 0 p) =
          eraseSlots x 0 z := hsplit.2.symm
      change slotSplitLeft x (x v - 1 - r) (eraseSlots x 0 p) ++ [v] ++
        slotAssemble x l (slotSplitRight x (x v - 1 - r) (eraseSlots x 0 p)) = p
      rw [hleft, hright, ihz, hpeq]
      simp [List.append_assoc]

private def stepList (a : List ℕ) : List ℤ := a.map fun (k : ℕ) => (k : ℤ) - 1

private lemma stepList_length (a : List ℕ) : (stepList a).length = a.length := by
  simp [stepList]

private lemma stepList_sum (a : List ℕ) :
    (stepList a).sum = (a.sum : ℤ) - a.length := by
  induction a with
  | nil => simp [stepList]
  | cons k t ih =>
      have hih : (stepList t).sum = (t.sum : ℤ) - t.length := ih
      calc
        (stepList (k :: t)).sum
            = ((k : ℤ) - 1) + (stepList t).sum := by simp [stepList]
        _ = ((k : ℤ) - 1) + ((t.sum : ℤ) - t.length) := by rw [hih]
        _ = (((k + t.sum : ℕ) : ℤ) - ((t.length + 1 : ℕ) : ℤ)) := by
              push_cast
              ring

private lemma stepList_entries {a : List ℕ} {x : ℤ} (hx : x ∈ stepList a) : -1 ≤ x := by
  rcases List.mem_map.mp hx with ⟨k, -, hkx⟩
  subst hkx
  have hk : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.zero_le k
  omega

private theorem recordRanks_nil_iff_isForestCode_reverse {a : List ℕ}
    (hℓ : 0 < a.length - a.sum) :
    recordRanks 0 a = [] ↔
      BGW.IsForestCode (a.length - a.sum) (stepList a).reverse := by
  let ℓ := a.length - a.sum
  have hsum_le : a.sum ≤ a.length := by omega
  have hs_sum : (stepList a).sum = -(ℓ : ℤ) := by
    rw [stepList_sum]
    dsimp [ℓ]
    omega
  rw [recordRanks_nil_iff_prefix_pos 0 a]
  constructor
  · intro h
    refine ⟨fun x hx => stepList_entries (List.mem_reverse.mp hx), ?_, ?_⟩
    · simpa [List.sum_reverse] using hs_sum
    intro i hi
    have hi_len : i < a.length := by simpa [stepList] using hi
    let n := a.length - i
    have hnpos : 0 < n := by dsimp [n]; omega
    have hnle : n ≤ a.length := by dsimp [n]; omega
    have hpos := h n hnpos hnle
    simp only [Nat.zero_add] at hpos
    have htlt : (a.take n).sum < n := by omega
    have hrev_sum : ((stepList a).reverse.take i).sum =
        (stepList a).sum - ((stepList a).take n).sum := by
      rw [List.take_reverse, stepList_length]
      rw [show a.length - i = n by rfl, List.sum_reverse]
      have hsplit := List.sum_take_add_sum_drop (stepList a) n
      omega
    have ht_sum : ((stepList a).take n).sum =
        ((a.take n).sum : ℤ) - n := by
      have htake : (stepList a).take n = stepList (a.take n) := by
        simp [stepList, List.map_take]
      rw [htake, stepList_sum]
      simp [List.length_take, hnle]
    rw [hrev_sum, hs_sum, ht_sum]
    have hcast : ((a.take n).sum : ℤ) < (n : ℤ) := by exact_mod_cast htlt
    omega
  · rintro ⟨-, -, hpre⟩
    intro n hnpos hnle
    have hin_lt : a.length - n < (stepList a).reverse.length := by
      simp [stepList_length]
      omega
    have h := hpre (a.length - n) hin_lt
    have hrev_sum : ((stepList a).reverse.take (a.length - n)).sum =
        (stepList a).sum - ((stepList a).take n).sum := by
      rw [List.take_reverse, stepList_length]
      rw [show a.length - (a.length - n) = n by omega, List.sum_reverse]
      have hsplit := List.sum_take_add_sum_drop (stepList a) n
      omega
    have ht_sum : ((stepList a).take n).sum =
        ((a.take n).sum : ℤ) - n := by
      have htake : (stepList a).take n = stepList (a.take n) := by
        simp [stepList, List.map_take]
      rw [htake, stepList_sum]
      simp [List.length_take, hnle]
    rw [hrev_sum, hs_sum, ht_sum] at h
    have hlt_int : ((a.take n).sum : ℤ) < (n : ℤ) := by omega
    have hlt_nat : (a.take n).sum < n := by exact_mod_cast hlt_int
    simp only [Nat.zero_add]
    omega

private lemma exists_perm_ofFn_eq {n : ℕ} {l : List (Fin n)} (hl : l.Nodup)
    (hlen : l.length = n) : ∃ p : Equiv.Perm (Fin n), List.ofFn p = l := by
  have hall : ∀ x : Fin n, x ∈ l := by
    intro x
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) x.isLt
    by_contra hx
    have hsub : l.toFinset ⊆ (Finset.univ.erase x) := by
      intro y hy
      simp only [List.mem_toFinset] at hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro hyx
      subst hyx
      exact hx hy
    have hcard : l.toFinset.card ≤ (Finset.univ.erase x).card := Finset.card_le_card hsub
    have hc : l.toFinset.card = n := by
      rw [List.toFinset_card_of_nodup hl, hlen]
    have herase : (Finset.univ.erase x).card = n - 1 := by simp
    have hle' : n ≤ n - 1 := by
      calc
        n = l.toFinset.card := hc.symm
        _ ≤ (Finset.univ.erase x).card := hcard
        _ = n - 1 := herase
    omega
  let e : Fin l.length ≃ Fin n := List.Nodup.getEquivOfForallMemList l hl hall
  let p : Equiv.Perm (Fin n) := (finCongr hlen.symm).trans e
  refine ⟨p, ?_⟩
  apply List.ext_getElem
  · simp [hlen]
  · intro k hk1 hk2
    have hk1' : k < n := by simpa using hk1
    have hk : k < l.length := by simpa [hlen] using hk2
    simp only [List.getElem_ofFn]
    change ((finCongr hlen.symm).trans (List.Nodup.getEquivOfForallMemList l hl hall))
      ⟨k, hk1'⟩ = l[k]
    rw [Equiv.trans_apply]
    have hfin : (finCongr hlen.symm) ⟨k, hk1'⟩ = ⟨k, hk⟩ := by
      ext
      simp [finCongr]
    rw [hfin]
    rfl

private lemma sum_map_eq_sum_of_nodup_length {n : ℕ} (y : Fin n → ℕ) {l : List (Fin n)}
    (hl : l.Nodup) (hlen : l.length = n) :
    (l.map y).sum = ∑ i, y i := by
  obtain ⟨p, rfl⟩ := exists_perm_ofFn_eq hl hlen
  rw [List.map_ofFn, List.sum_ofFn]
  exact Equiv.sum_comp p y

private lemma list_ofFn_injective {α : Type*} {n : ℕ} {f g : Fin n → α}
    (h : List.ofFn f = List.ofFn g) : f = g := by
  funext i
  have h' := congrArg (fun l : List α => l[(i : ℕ)]?) h
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte] at h'
  simpa using Option.some.inj h'

private lemma card_nodup_length_lists (n : ℕ) :
    Nat.card {l : List (Fin n) // l.Nodup ∧ l.length = n} = Nat.factorial n := by
  let e : Equiv.Perm (Fin n) ≃ {l : List (Fin n) // l.Nodup ∧ l.length = n} :=
  { toFun := fun p => ⟨List.ofFn p, List.nodup_ofFn_ofInjective p.injective, by simp⟩
    invFun := fun l => Classical.choose (exists_perm_ofFn_eq l.2.1 l.2.2)
    left_inv := fun p => by
      let q : Equiv.Perm (Fin n) := Classical.choose
        (exists_perm_ofFn_eq (l := List.ofFn p) (List.nodup_ofFn_ofInjective p.injective)
          (by simp))
      have hq : List.ofFn q = List.ofFn p := by
        dsimp [q]
        exact Classical.choose_spec (exists_perm_ofFn_eq (l := List.ofFn p)
          (List.nodup_ofFn_ofInjective p.injective) (by simp))
      have hfun : (q : Fin n → Fin n) = (p : Fin n → Fin n) := list_ofFn_injective hq
      exact Equiv.ext (congrFun hfun)
    right_inv := fun l => by
      apply Subtype.ext
      exact Classical.choose_spec (exists_perm_ofFn_eq l.2.1 l.2.2) }
  calc
    Nat.card {l : List (Fin n) // l.Nodup ∧ l.length = n}
        = Nat.card (Equiv.Perm (Fin n)) := Nat.card_congr e.symm
    _ = Nat.factorial n := by simpa using Nat.card_perm (α := Fin n)

private lemma ofFn_comp_finCycle {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    List.ofFn (fun j => (p * finCycle i) j) = (List.ofFn p).rotate i.val := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  apply List.ext_getElem
  · simp [List.length_rotate]
  · intro k hk1 hk2
    simp only [List.length_ofFn] at hk1
    simp only [List.getElem_ofFn, List.getElem_rotate]
    rw [Equiv.Perm.mul_apply]
    apply p.injective
    apply Fin.ext
    simp [finCycle_apply, Fin.add_def]

private def circleIndex (n i : ℕ) : ℕ := if i = 0 then 0 else n - i

private lemma circleIndex_lt {n i : ℕ} (hi : i < n) : circleIndex n i < n := by
  unfold circleIndex
  split_ifs with h
  · omega
  · omega

private lemma circleIndex_circleIndex {n i : ℕ} (hi : i < n) :
    circleIndex n (circleIndex n i) = i := by
  by_cases h0 : i = 0
  · subst i
    simp [circleIndex]
  · have hpos : circleIndex n i = n - i := by simp [circleIndex, h0]
    have hne : n - i ≠ 0 := by omega
    rw [hpos]
    simp [circleIndex, hne]
    omega

private lemma reverse_rotate_eq_rotate_circleIndex (s : List ℤ) {i : ℕ} (hi : i < s.length) :
    (s.rotate i).reverse = s.reverse.rotate (circleIndex s.length i) := by
  rw [List.reverse_rotate]
  unfold circleIndex
  split_ifs with h0
  · subst i
    simpa [List.length_reverse] using List.rotate_length s.reverse
  · rw [Nat.mod_eq_of_lt hi]

private lemma forestCode_rotations_card {z : List ℤ} {ℓ n : ℕ} (hlen : z.length = n)
    (hge : ∀ a ∈ z, -1 ≤ a) (hℓ : 1 ≤ ℓ) (hs : z.sum = -(ℓ : ℤ)) :
    Nat.card {j : Fin n // BGW.IsForestCode ℓ (z.rotate j.val)} = ℓ := by
  have h := BGW.ncard_rotate_isForestCode (x := z) hge hℓ hs
  let e : {j : Fin n // BGW.IsForestCode ℓ (z.rotate j.val)} ≃
      {j : ℕ // j < z.length ∧ BGW.IsForestCode ℓ (z.rotate j)} :=
  { toFun := fun j => ⟨(j.val : ℕ), by rw [hlen]; exact j.val.isLt, j.2⟩
    invFun := fun j => ⟨⟨j.val, by rw [← hlen]; exact j.2.1⟩, j.2.2⟩
    left_inv := fun j => Subtype.ext rfl
    right_inv := fun j => Subtype.ext rfl }
  have hcard : Nat.card {j : ℕ // j < z.length ∧ BGW.IsForestCode ℓ (z.rotate j)} = ℓ := by
    change (Set.ncard {j : ℕ | j < z.length ∧ BGW.IsForestCode ℓ (z.rotate j)}) = ℓ
    exact h
  calc
    Nat.card {j : Fin n // BGW.IsForestCode ℓ (z.rotate j.val)}
        = Nat.card {j : ℕ // j < z.length ∧ BGW.IsForestCode ℓ (z.rotate j)} := Nat.card_congr e
    _ = ℓ := hcard

private lemma recordFree_rotations_card {n : ℕ} (y : Fin n → ℕ)
    (hℓ : 1 ≤ n - ∑ i, y i) (p : Equiv.Perm (Fin n)) :
    Nat.card {i : Fin n // recordRanks 0
      (List.ofFn fun j => y ((p * finCycle i) j)) = []} = n - ∑ i, y i := by
  let a := (List.ofFn p).map y
  let z := (stepList a).reverse
  let ℓ := n - ∑ i, y i
  have ha_sum : a.sum = ∑ i, y i := by
    dsimp [a]
    rw [List.map_ofFn, List.sum_ofFn]
    exact Equiv.sum_comp p y
  have ha_len : a.length = n := by simp [a]
  have hz_len : z.length = n := by simp [z, stepList_length, ha_len]
  have hz_sum : z.sum = -(ℓ : ℤ) := by
    dsimp [z, ℓ]
    rw [List.sum_reverse, stepList_sum, ha_sum]
    have hsum_le : ∑ i, y i ≤ n := by omega
    omega
  have hz_ge : ∀ b ∈ z, -1 ≤ b := by
    intro b hb
    exact stepList_entries (List.mem_reverse.mp hb)
  have hgood : ∀ i : Fin n,
      (recordRanks 0 (List.ofFn fun j => y ((p * finCycle i) j)) = []) ↔
        BGW.IsForestCode ℓ (z.rotate (circleIndex n i.val)) := by
    intro i
    have hlist : (List.ofFn fun j => y ((p * finCycle i) j)) =
        a.rotate i.val := by
      calc
        (List.ofFn fun j => y ((p * finCycle i) j))
            = (List.ofFn (p * finCycle i)).map y := by
                rw [List.map_ofFn]
                rfl
        _ = ((List.ofFn p).rotate i.val).map y := by rw [ofFn_comp_finCycle p i]
        _ = ((List.ofFn p).map y).rotate i.val := by rw [List.map_rotate]
        _ = a.rotate i.val := rfl
    have hrot_sum : (a.rotate i.val).length - (a.rotate i.val).sum = ℓ := by
      rw [List.length_rotate, (List.rotate_perm a i.val).sum_eq, ha_len, ha_sum]
    have hpos : 0 < (a.rotate i.val).length - (a.rotate i.val).sum := by omega
    rw [hlist, recordRanks_nil_iff_isForestCode_reverse hpos]
    rw [hrot_sum]
    have hsteps : stepList (a.rotate i.val) = (stepList a).rotate i.val := by
      simp [stepList]
    rw [hsteps]
    rw [reverse_rotate_eq_rotate_circleIndex (s := stepList a) (i := i.val)
      (by rw [stepList_length, ha_len]; exact i.isLt)]
    rw [stepList_length, ha_len]
  let e : {i : Fin n // recordRanks 0
        (List.ofFn fun j => y ((p * finCycle i) j)) = []} ≃
      {j : Fin n // BGW.IsForestCode ℓ (z.rotate j.val)} :=
  { toFun := fun i =>
      ⟨⟨circleIndex n i.val, circleIndex_lt i.val.isLt⟩, (hgood i).mp i.2⟩
    invFun := fun j =>
      let i : Fin n := ⟨circleIndex n j.val, circleIndex_lt j.val.isLt⟩
      ⟨i, (hgood i).mpr (by
        have hci : circleIndex n i.val = j.val := by
          dsimp [i]
          exact circleIndex_circleIndex j.val.isLt
        rw [hci]
        exact j.2)⟩
    left_inv := fun i => by
      apply Subtype.ext
      apply Fin.ext
      dsimp
      exact circleIndex_circleIndex i.val.isLt
    right_inv := fun j => by
      apply Subtype.ext
      apply Fin.ext
      dsimp
      exact circleIndex_circleIndex j.val.isLt }
  have hcard := forestCode_rotations_card (z := z) (ℓ := ℓ) (n := n) hz_len hz_ge hℓ hz_sum
  calc
    Nat.card {i : Fin n // recordRanks 0
        (List.ofFn fun j => y ((p * finCycle i) j)) = []}
        = Nat.card {j : Fin n // BGW.IsForestCode ℓ (z.rotate j.val)} := Nat.card_congr e
    _ = ℓ := hcard

private theorem card_recordFree_perm {n : ℕ} (y : Fin n → ℕ)
    (hℓ : 1 ≤ n - ∑ i, y i) :
    Nat.card {p : Equiv.Perm (Fin n) //
      recordRanks 0 (List.ofFn fun i => y (p i)) = []} =
      (n - ∑ i, y i) * Nat.factorial (n - 1) := by
  let ℓ := n - ∑ i, y i
  let R : Equiv.Perm (Fin n) → Prop := fun p =>
    recordRanks 0 (List.ofFn fun i => y (p i)) = []
  let X := {p : Equiv.Perm (Fin n) // R p}
  have hn : 0 < n := by omega
  have hgood : ∀ p : Equiv.Perm (Fin n), Nat.card {i : Fin n // R (p * finCycle i)} = ℓ := by
    intro p
    simpa [R, ℓ] using recordFree_rotations_card y hℓ p
  let S1 := Σ p : Equiv.Perm (Fin n), {i : Fin n // R (p * finCycle i)}
  let S2 := Σ i : Fin n, {p : Equiv.Perm (Fin n) // R (p * finCycle i)}
  have hS1 : Nat.card S1 = Nat.card (Equiv.Perm (Fin n)) * ℓ := by
    rw [Nat.card_sigma]
    simp only [hgood]
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]
  have hS2 : Nat.card S2 = n * Nat.card X := by
    rw [Nat.card_sigma]
    have hfib : ∀ i : Fin n, Nat.card {p : Equiv.Perm (Fin n) // R (p * finCycle i)} =
        Nat.card X := by
      intro i
      let e : {p : Equiv.Perm (Fin n) // R (p * finCycle i)} ≃ X :=
      { toFun := fun p => ⟨p.1 * finCycle i, p.2⟩
        invFun := fun q => ⟨q.1 * (finCycle i)⁻¹, by
          show R ((q.1 * (finCycle i)⁻¹) * finCycle i)
          simpa [R, mul_assoc] using q.2⟩
        left_inv := fun p => by
          apply Subtype.ext
          simp [mul_assoc]
        right_inv := fun q => by
          apply Subtype.ext
          simp [mul_assoc] }
      exact Nat.card_congr e
    simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hswap : Nat.card S1 = Nat.card S2 := by
    let e : S1 ≃ S2 :=
    { toFun := fun x => ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
      invFun := fun x => ⟨x.2.1, ⟨x.1, x.2.2⟩⟩
      left_inv := fun x => by rcases x with ⟨p, i, h⟩; rfl
      right_inv := fun x => by rcases x with ⟨i, p, h⟩; rfl }
    exact Nat.card_congr e
  have hdouble : n * Nat.card X = ℓ * Nat.card (Equiv.Perm (Fin n)) := by
    calc
      n * Nat.card X = Nat.card S2 := hS2.symm
      _ = Nat.card S1 := hswap.symm
      _ = Nat.card (Equiv.Perm (Fin n)) * ℓ := hS1
      _ = ℓ * Nat.card (Equiv.Perm (Fin n)) := mul_comm _ _
  have hperm : Nat.card (Equiv.Perm (Fin n)) = n * Nat.factorial (n - 1) := by
    calc
      Nat.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
        simpa using Nat.card_perm (α := Fin n)
      _ = n * Nat.factorial (n - 1) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
        subst n
        simp [Nat.factorial_succ]
  rw [hperm] at hdouble
  have hcancel : n * Nat.card X = n * (ℓ * Nat.factorial (n - 1)) := by
    calc
      n * Nat.card X = ℓ * (n * Nat.factorial (n - 1)) := hdouble
      _ = n * (ℓ * Nat.factorial (n - 1)) := by ac_rfl
  have hX := Nat.mul_left_cancel hn hcancel
  simpa [X, R, ℓ] using hX

private lemma sum_remaining_degree {m : ℕ} (x : Fin m → ℕ)
    {S : List (Fin m × ℕ)} {Y : List (Fin m)}
    (hSnd : (S.map Prod.fst).Nodup) (hYnd : Y.Nodup)
    (hdisj : ∀ v ∈ Y, v ∉ S.map Prod.fst)
    (hlenY : Y.length = m - S.length) (hSlen : S.length ≤ m) :
    (Y.map x).sum + (S.map fun q => x q.1).sum = ∑ i, x i := by
  have hdisj2 : ∀ a ∈ Y, ∀ b ∈ S.map Prod.fst, a ≠ b := by
    intro a ha b hb hab
    exact hdisj a ha (hab ▸ hb)
  have hnd_append : (Y ++ S.map Prod.fst).Nodup := by
    rw [List.nodup_append]
    exact ⟨hYnd, hSnd, hdisj2⟩
  have hlen_append : (Y ++ S.map Prod.fst).length = m := by
    rw [List.length_append, hlenY, List.length_map]
    exact Nat.sub_add_cancel hSlen
  have htotal : ((Y ++ S.map Prod.fst).map x).sum = ∑ i, x i :=
    sum_map_eq_sum_of_nodup_length x hnd_append hlen_append
  rw [List.map_append, List.sum_append] at htotal
  have hSmap : (S.map Prod.fst).map x = S.map fun q => x q.1 := by
    simp [List.map_map, Function.comp_def]
  rw [hSmap] at htotal
  exact htotal

private lemma mem_slotAssemble {m : ℕ} (x : Fin m → ℕ)
    (S : List (Fin m × ℕ)) (Y : List (Fin m)) (z : Fin m) :
    z ∈ slotAssemble x S Y ↔ z ∈ Y ∨ z ∈ S.map Prod.fst := by
  induction S generalizing Y with
  | nil => simp [slotAssemble]
  | cons q S ih =>
      rcases q with ⟨v, r⟩
      let D := x v - 1 - r
      let u := slotSplitLeft x D Y
      let w := slotSplitRight x D Y
      have hY : Y = u ++ w := by
        simp [u, w, slotSplitLeft, slotSplitRight, List.take_append_drop]
      change z ∈ (slotSplitLeft x (x v - 1 - r) Y ++ [v] ++
          slotAssemble x S (slotSplitRight x (x v - 1 - r) Y)) ↔
        z ∈ Y ∨ z ∈ (v :: S.map Prod.fst)
      rw [List.mem_append, List.mem_append, ih]
      have hYm : z ∈ Y ↔ z ∈ u ∨ z ∈ w := by rw [hY, List.mem_append]
      rw [hYm]
      simp only [List.mem_cons]
      tauto

private theorem slotAssemble_nodup_length {m : ℕ} (x : Fin m → ℕ)
    {S : List (Fin m × ℕ)} {Y : List (Fin m)}
    (hSnd : (S.map Prod.fst).Nodup) (hYnd : Y.Nodup)
    (hdisj : ∀ v ∈ Y, v ∉ S.map Prod.fst) :
    (slotAssemble x S Y).Nodup ∧ (slotAssemble x S Y).length = Y.length + S.length := by
  induction S generalizing Y with
  | nil => exact ⟨hYnd, by simp [slotAssemble]⟩
  | cons q S ih =>
      rcases q with ⟨v, r⟩
      rcases List.nodup_cons.mp hSnd with ⟨hvS, hSnd_tail⟩
      let D := x v - 1 - r
      let u := slotSplitLeft x D Y
      let w := slotSplitRight x D Y
      have hYuv : Y = u ++ w := by
        simp [u, w, slotSplitLeft, slotSplitRight, List.take_append_drop]
      have hu_nd : u.Nodup := by
        have := hYnd
        rw [hYuv] at this
        exact (List.nodup_append.mp this).1
      have hw_nd : w.Nodup := by
        have := hYnd
        rw [hYuv] at this
        exact (List.nodup_append.mp this).2.1
      have huw_disj : ∀ a ∈ u, ∀ b ∈ w, a ≠ b := by
        have := hYnd
        rw [hYuv] at this
        exact (List.nodup_append.mp this).2.2
      have huY : ∀ z ∈ u, z ∈ Y := by
        intro z hz; rw [hYuv]; exact List.mem_append_left _ hz
      have hwY : ∀ z ∈ w, z ∈ Y := by
        intro z hz; rw [hYuv]; exact List.mem_append_right _ hz
      have hvY : v ∉ Y := by
        intro hvYmem
        exact (hdisj v hvYmem) (by simp)
      have hu_disj_tail : ∀ z ∈ u, z ∉ S.map Prod.fst := by
        intro z hz hzS
        exact (hdisj z (huY z hz)) (List.mem_cons_of_mem _ hzS)
      have hw_disj_tail : ∀ z ∈ w, z ∉ S.map Prod.fst := by
        intro z hz hzS
        exact (hdisj z (hwY z hz)) (List.mem_cons_of_mem _ hzS)
      have ihw := ih hSnd_tail hw_nd hw_disj_tail
      have hv_not_tail : v ∉ slotAssemble x S w := by
        intro hvmem
        rcases (mem_slotAssemble x S w v).mp hvmem with hvw | hvS'
        · exact hvY (hwY v hvw)
        · exact hvS hvS'
      have hv_not_u : v ∉ u := fun hu => hvY (huY v hu)
      have htail_nd : ([v] ++ slotAssemble x S w).Nodup := by
        rw [List.nodup_append]
        refine ⟨List.nodup_singleton v, ihw.1, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at ha
        subst ha
        intro hvb
        exact hv_not_tail (hvb ▸ hb)
      have hnodup : (u ++ ([v] ++ slotAssemble x S w)).Nodup := by
        rw [List.nodup_append]
        refine ⟨hu_nd, htail_nd, ?_⟩
        intro a ha b hb
        rcases List.mem_append.mp hb with hbv | hbtail
        · simp only [List.mem_singleton] at hbv
          intro hab
          have hvU : v ∈ u := by
            rw [← hbv, ← hab]
            exact ha
          exact hv_not_u hvU
        · have hbw_or := (mem_slotAssemble x S w b).mp hbtail
          rcases hbw_or with hbw | hbS
          · exact huw_disj a ha b hbw
          · intro hab
            have haS : a ∈ S.map Prod.fst := by simpa [hab] using hbS
            exact (hu_disj_tail a ha) haS
      have hlen : (slotAssemble x ((v, r) :: S) Y).length =
          Y.length + (S.length + 1) := by
        change (u ++ [v] ++ slotAssemble x S w).length = Y.length + (S.length + 1)
        rw [List.length_append, List.length_append, List.length_singleton, ihw.2, hYuv,
          List.length_append]
        omega
      constructor
      · simpa [slotAssemble, List.append_assoc] using hnodup
      · simpa [List.append_assoc, Nat.add_assoc] using hlen

private theorem card_recordFree_lists {n : ℕ} (y : Fin n → ℕ)
    (hℓ : 1 ≤ n - ∑ i, y i) :
    Nat.card {l : List (Fin n) // l.Nodup ∧ l.length = n ∧ recordRanks 0 (l.map y) = []} =
      (n - ∑ i, y i) * Nat.factorial (n - 1) := by
  let T := {l : List (Fin n) // l.Nodup ∧ l.length = n ∧ recordRanks 0 (l.map y) = []}
  let P := {p : Equiv.Perm (Fin n) //
    recordRanks 0 (List.ofFn fun i => y (p i)) = []}
  let e : T ≃ P :=
  { toFun := fun l =>
      let p : Equiv.Perm (Fin n) := Classical.choose (exists_perm_ofFn_eq l.2.1 l.2.2.1)
      ⟨p, by
        have hp := Classical.choose_spec (exists_perm_ofFn_eq l.2.1 l.2.2.1)
        have hmap : (List.ofFn fun i => y (p i)) = (List.ofFn p).map y := by
          rw [List.map_ofFn]
          rfl
        rw [hmap, hp]
        exact l.2.2.2⟩
    invFun := fun p =>
      ⟨List.ofFn p.1, List.nodup_ofFn_ofInjective p.1.injective, by simp, by
        have hmap : (List.ofFn p.1).map y = List.ofFn fun i => y (p.1 i) := by
          rw [List.map_ofFn]
          rfl
        rw [hmap]
        exact p.2⟩
    left_inv := fun l => by
      apply Subtype.ext
      exact Classical.choose_spec (exists_perm_ofFn_eq l.2.1 l.2.2.1)
    right_inv := fun p => by
      apply Subtype.ext
      let q : Equiv.Perm (Fin n) := Classical.choose (exists_perm_ofFn_eq
          (l := List.ofFn p.1)
          (List.nodup_ofFn_ofInjective p.1.injective) (by simp))
      have hq : List.ofFn q = List.ofFn p.1 :=
        Classical.choose_spec (exists_perm_ofFn_eq
          (l := List.ofFn p.1)
          (List.nodup_ofFn_ofInjective p.1.injective) (by simp))
      change q = (p : Equiv.Perm (Fin n))
      exact Equiv.ext (congrFun (list_ofFn_injective hq)) }
  calc
    Nat.card T = Nat.card P := Nat.card_congr e
    _ = (n - ∑ i, y i) * Nat.factorial (n - 1) := card_recordFree_perm y hℓ

private theorem card_slotRecords_eq {m : ℕ} (x : Fin m → ℕ) (hm : (∑ i, x i) + 1 = m)
    {S : List (Fin m × ℕ)} (hvalid : ∀ q ∈ S, q.2 < x q.1)
    (hSnd : (S.map Prod.fst).Nodup) (hSlen : S.length ≤ ∑ i, x i) :
    Nat.card {p : Equiv.Perm (Fin m) // slotRecords x 0 (List.ofFn p) = S} =
      (1 + (S.map fun q => x q.1 - 1).sum) * Nat.factorial (m - S.length - 1) := by
  classical
  let n := m - S.length
  have hn : 0 < n := by dsimp [n]; omega
  have hSlen_m : S.length ≤ m := by omega
  let parentsList : List (Fin m) := S.map Prod.fst
  let parentsSet : Finset (Fin m) := parentsList.toFinset
  have hparentsCard : parentsSet.card = S.length := by
    simp [parentsSet, parentsList, List.toFinset_card_of_nodup hSnd]
  let R := {v : Fin m // v ∉ parentsSet}
  have hcardR : Fintype.card R = n := by
    rw [Fintype.card_subtype]
    have hfilter : (Finset.univ.filter (fun v : Fin m => v ∉ parentsSet)) =
        Finset.univ \ parentsSet := by
      ext v
      simp
    rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin, hparentsCard]
    rfl
  let e0 : Fin n ≃ R := (Fintype.equivFinOfCardEq hcardR).symm
  let y : Fin n → ℕ := fun i => x (e0 i).1
  let toIdx : Fin m → Fin n := fun v =>
    if hv : v ∈ parentsSet then ⟨0, hn⟩ else e0.symm ⟨v, hv⟩
  let e0val : Fin n → Fin m := fun i => (e0 i).1
  let Fiber := {p : Equiv.Perm (Fin m) // slotRecords x 0 (List.ofFn p) = S}
  let Target := {l : List (Fin n) // l.Nodup ∧ l.length = n ∧ recordRanks 0 (l.map y) = []}
  let fwdList : Fiber → List (Fin n) := fun pF =>
    (eraseSlots x 0 (List.ofFn pF.1)).map toIdx
  have fwd_all : ∀ pF : Fiber,
      (fwdList pF).Nodup ∧ (fwdList pF).length = n ∧
      recordRanks 0 ((fwdList pF).map y) = [] ∧
      (fwdList pF).map e0val = eraseSlots x 0 (List.ofFn pF.1) := by
    intro pF
    rcases pF with ⟨p, hpS⟩
    let Lp := List.ofFn p
    let Y := eraseSlots x 0 Lp
    let L := Y.map toIdx
    have hLpnd : Lp.Nodup := List.nodup_ofFn_ofInjective p.injective
    have hYnd : Y.Nodup := eraseSlots_nodup x 0 hLpnd
    have hSL : slotRecords x 0 Lp = S := by simpa [Lp] using hpS
    have hYlen : Y.length = n := by
      have h := eraseSlots_length_add_slotRecords_length x 0 Lp
      rw [hSL] at h
      have hLp_len : Lp.length = m := by simp [Lp]
      dsimp [Y, n]
      omega
    have hYnot : ∀ v ∈ Y, v ∉ parentsList := by
      intro v hv
      have hnot := eraseSlots_not_mem_slotRecords x 0 hLpnd hv
      rw [hSL] at hnot
      simpa [parentsList] using hnot
    have hYnotP : ∀ v ∈ Y, v ∉ parentsSet := by
      intro v hv hvP
      exact hYnot v hv (by simpa [parentsSet, List.mem_toFinset] using hvP)
    have hto_inj : ∀ a ∈ Y, ∀ b ∈ Y, toIdx a = toIdx b → a = b := by
      intro a ha b hb hab
      have haP := hYnotP a ha
      have hbP := hYnotP b hb
      have hsymm : e0.symm ⟨a, haP⟩ = e0.symm ⟨b, hbP⟩ := by
        simpa [toIdx, haP, hbP] using hab
      exact congrArg Subtype.val (e0.symm.injective hsymm)
    have hLnd : L.Nodup := List.Nodup.map_on hto_inj hYnd
    have hLlen : L.length = n := by simp [L, hYlen]
    have hLrec : recordRanks 0 (L.map y) = [] := by
      have heval : L.map y = Y.map x := by
        dsimp [L]
        rw [List.map_map]
        apply List.map_congr_left
        intro v hv
        have hvP := hYnotP v hv
        simp [y, toIdx, hvP]
      rw [heval]
      have hYfree : slotRecords x 0 Y = [] := eraseSlots_slotRecords_nil x 0 Lp
      exact (slotRecords_eq_nil_iff_recordRanks x).mp hYfree
    have hback : L.map e0val = Y := by
      dsimp [L]
      rw [List.map_map]
      trans Y.map id
      · apply List.map_congr_left
        intro v hv
        have hvP := hYnotP v hv
        dsimp [e0val, toIdx]
        rw [dite_eq_right hvP]
        exact congrArg Subtype.val (e0.apply_symm_apply ⟨v, hvP⟩)
      · simp
    exact ⟨hLnd, hLlen, hLrec, by simpa [fwdList, Lp, Y, L] using hback⟩
  let fwd : Fiber → Target := fun pF =>
    let h := fwd_all pF
    ⟨fwdList pF, h.1, h.2.1, h.2.2.1⟩
  have target_all : ∀ Lf : Target,
      let Ylist := Lf.1.map e0val
      Ylist.Nodup ∧
      (∀ v ∈ Ylist, v ∉ S.map Prod.fst) ∧
      slotRecords x 0 Ylist = [] ∧
      depthsSum (S.map fun q => (x q.1, q.2)) ≤ Ylist.length - (Ylist.map x).sum ∧
      Ylist.map toIdx = Lf.1 ∧
      Ylist.length = m - S.length := by
    intro Lf
    rcases Lf with ⟨L, hLnd, hLlen, hLrec⟩
    let Ylist := L.map e0val
    have hYnd : Ylist.Nodup := by
      apply List.Nodup.map
      · intro i j hij
        apply e0.injective
        exact Subtype.ext hij
      · exact hLnd
    have hYlen_rem : Ylist.length = m - S.length := by
      simp [Ylist, e0val, hLlen, n]
    have hYdisj : ∀ v ∈ Ylist, v ∉ S.map Prod.fst := by
      intro v hv hvS
      rcases List.mem_map.mp hv with ⟨i, -, rfl⟩
      have hvP : e0val i ∈ parentsSet := by
        simpa [e0val, parentsSet, parentsList, List.mem_toFinset] using hvS
      exact (e0 i).2 hvP
    have hback : Ylist.map toIdx = L := by
      dsimp [Ylist]
      rw [List.map_map]
      trans L.map id
      · apply List.map_congr_left
        intro i hi
        have hvP : e0val i ∉ parentsSet := (e0 i).2
        have hsub : (⟨e0val i, hvP⟩ : R) = e0 i := Subtype.ext rfl
        dsimp [toIdx]
        rw [dite_eq_right hvP]
        rw [hsub]
        simp
      · simp
    have hYrec : slotRecords x 0 Ylist = [] := by
      rw [slotRecords_eq_nil_iff_recordRanks]
      have hmap : Ylist.map x = L.map y := by
        simp [Ylist, e0val, y, List.map_map, Function.comp_def]
      rw [hmap]
      exact hLrec
    have hsumY := sum_remaining_degree x hSnd hYnd hYdisj hYlen_rem hSlen_m
    have hl : ∀ q ∈ S.map (fun q : Fin m × ℕ => (x q.1, q.2)), q.2 < q.1 := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
      exact hvalid q0 hq0
    have hSsum_step : (S.map fun q => x q.1).sum =
        stepSum (S.map fun q => (x q.1, q.2)) + S.length := by
      have h := sum_map_fst_eq_stepSum_add_length (S.map fun q => (x q.1, q.2)) hl
      simpa [Function.comp_def] using h
    have hdep : depthsSum (S.map fun q => (x q.1, q.2)) ≤
        Ylist.length - (Ylist.map x).sum := by
      have hds_le := depthsSum_le_stepSum (S.map fun q => (x q.1, q.2))
      have hYeq : (Ylist.map x).sum =
          (∑ i, x i) - (stepSum (S.map fun q => (x q.1, q.2)) + S.length) := by
        rw [← hSsum_step]
        omega
      have hdepth : Ylist.length - (Ylist.map x).sum =
          1 + stepSum (S.map fun q => (x q.1, q.2)) := by
        have hle : stepSum (S.map fun q => (x q.1, q.2)) + S.length ≤ ∑ i, x i := by
          rw [← hSsum_step]
          omega
        rw [hYlen_rem, hYeq]
        omega
      omega
    exact ⟨hYnd, hYdisj, hYrec, hdep, hback, hYlen_rem⟩
  have invExists : ∀ Lf : Target, ∃ p : Equiv.Perm (Fin m),
      List.ofFn p = slotAssemble x S (Lf.1.map e0val) := by
    intro Lf
    rcases target_all Lf with ⟨hYnd, hYdisj, hYrec, hYdep, hback, hYlen_rem⟩
    let Ylist := Lf.1.map e0val
    have hndlen := slotAssemble_nodup_length (x := x) (S := S) (Y := Ylist)
      hSnd hYnd hYdisj
    have hpList_len : (slotAssemble x S Ylist).length = m := by
      rw [hndlen.2, hYlen_rem]
      exact Nat.sub_add_cancel hSlen_m
    exact exists_perm_ofFn_eq hndlen.1 (by rw [hpList_len])
  let invPerm : Target → Equiv.Perm (Fin m) := fun Lf => Classical.choose (invExists Lf)
  have invPerm_ofFn : ∀ Lf : Target, List.ofFn (invPerm Lf) =
      slotAssemble x S (Lf.1.map e0val) := fun Lf => Classical.choose_spec (invExists Lf)
  let inv : Target → Fiber := fun Lf =>
    ⟨invPerm Lf, by
      rw [invPerm_ofFn Lf]
      rcases target_all Lf with ⟨hYnd, hYdisj, hYrec, hYdep, hback, hYlen_rem⟩
      exact slotAssemble_slotRecords x S (Lf.1.map e0val) hvalid hYrec hYdep⟩
  let e : Fiber ≃ Target :=
  { toFun := fwd
    invFun := inv
    left_inv := fun pF => by
      apply Subtype.ext
      have h1 : List.ofFn (invPerm (fwd pF)) = List.ofFn pF.1 := by
        rw [invPerm_ofFn]
        have hback := (fwd_all pF).2.2.2
        rw [show (fwd pF).1 = fwdList pF from rfl]
        rw [hback]
        exact slotAssemble_erase x S (List.ofFn pF.1) hvalid pF.2
      have hfun : (invPerm (fwd pF) : Fin m → Fin m) = (pF.1 : Fin m → Fin m) :=
        list_ofFn_injective h1
      exact Equiv.ext (congrFun hfun)
    right_inv := fun Lf => by
      apply Subtype.ext
      rcases target_all Lf with ⟨hYnd, hYdisj, hYrec, hYdep, hback, hYlen_rem⟩
      have h1 : List.ofFn (invPerm Lf) = slotAssemble x S (Lf.1.map e0val) := invPerm_ofFn Lf
      change (eraseSlots x 0 (List.ofFn (invPerm Lf))).map toIdx = Lf.1
      rw [h1, eraseSlots_slotAssemble x S (Lf.1.map e0val) hvalid hYrec hYdep]
      exact hback }
  have hY0nd : (List.ofFn e0val).Nodup :=
    List.nodup_ofFn_ofInjective (fun i j hij => e0.injective (Subtype.ext hij))
  have hY0len : (List.ofFn e0val).length = m - S.length := by simp [e0val, n]
  have hY0disj : ∀ v ∈ List.ofFn e0val, v ∉ S.map Prod.fst := by
    intro v hv hvS
    rcases List.mem_ofFn.mp hv with ⟨i, rfl⟩
    have hvP : e0val i ∈ parentsSet := by
      simpa [e0val, parentsSet, parentsList, List.mem_toFinset] using hvS
    exact (e0 i).2 hvP
  have hY0sum := sum_remaining_degree x hSnd hY0nd hY0disj hY0len hSlen_m
  have hsum_y : ∑ i, y i = ((List.ofFn e0val).map x).sum := by
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  have hl : ∀ q ∈ S.map (fun q : Fin m × ℕ => (x q.1, q.2)), q.2 < q.1 := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨q0, hq0, rfl⟩
    exact hvalid q0 hq0
  have hSsum_step : (S.map fun q => x q.1).sum =
      stepSum (S.map fun q => (x q.1, q.2)) + S.length := by
    have h := sum_map_fst_eq_stepSum_add_length (S.map fun q => (x q.1, q.2)) hl
    simpa [Function.comp_def] using h
  have hSstep_eq : stepSum (S.map fun q => (x q.1, q.2)) =
      (S.map fun q => x q.1 - 1).sum := by
    simp [stepSum, List.map_map, Function.comp_def]
  have hℓ_eq : n - ∑ i, y i = 1 + (S.map fun q => x q.1 - 1).sum := by
    rw [hsum_y]
    have hdiff : ((List.ofFn e0val).map x).sum =
        (∑ i, x i) - (S.map fun q => x q.1).sum := by
      omega
    rw [hdiff, hSsum_step, hSstep_eq]
    dsimp [n]
    omega
  have hℓ : 1 ≤ n - ∑ i, y i := by
    rw [hℓ_eq]
    omega
  calc
    Nat.card Fiber = Nat.card Target := Nat.card_congr e
    _ = (n - ∑ i, y i) * Nat.factorial (n - 1) := card_recordFree_lists y hℓ
    _ = (1 + (S.map fun q => x q.1 - 1).sum) * Nat.factorial (m - S.length - 1) := by
        rw [hℓ_eq]

private def slotPair {m : ℕ} {x : Fin m → ℕ} (s : Slot x) : Fin m × ℕ :=
  (s.1, (s.2 : ℕ))

private lemma slotPair_injective {m : ℕ} {x : Fin m → ℕ} :
    Function.Injective (@slotPair m x) := by
  intro s t h
  rcases s with ⟨i, r⟩
  rcases t with ⟨j, q⟩
  simp only [slotPair, Prod.mk.injEq] at h
  rcases h with ⟨rfl, hval⟩
  rw [Fin.ext hval]

private def pairList {m h : ℕ} {x : Fin m → ℕ} (f : Fin h → Slot x) :
    List (Fin m × ℕ) :=
  List.ofFn fun i => slotPair (f i)

private lemma pairList_injective {m h : ℕ} {x : Fin m → ℕ} :
    Function.Injective (@pairList m h x) := by
  intro f g h
  funext i
  exact slotPair_injective (congrFun (list_ofFn_injective h) i)

private lemma pairList_map_fst {m h : ℕ} {x : Fin m → ℕ} (f : Fin h → Slot x) :
    (pairList f).map Prod.fst = List.ofFn fun i => (f i).1 := by
  rw [pairList, List.map_ofFn]
  rfl

private lemma slotPrefix_eq_pairList_ofFn {m : ℕ} {x : Fin m → ℕ}
    (σ : SlotOrder x) {h : ℕ} (hh : h ≤ ∑ i, x i) :
    slotPrefix σ h = pairList (fun i : Fin h => σ ⟨i.val, lt_of_lt_of_le i.isLt hh⟩) := by
  have hcardSlot : Fintype.card (Slot x) = ∑ i, x i := by simp [Slot]
  apply List.ext_getElem
  · simp [slotPrefix, pairList, List.length_take, hh]
  · intro k hk1 hk2
    have hk : k < h := by simpa [pairList] using hk2
    simp only [slotPrefix, pairList, List.getElem_take, List.getElem_ofFn]
    rfl

private lemma slotPrefix_eq_pairList_iff {m h : ℕ} {x : Fin m → ℕ}
    (σ : SlotOrder x) (f : Fin h → Slot x) (hh : h ≤ ∑ i, x i) :
    slotPrefix σ h = pairList f ↔
      ∀ i : Fin h, σ ⟨i.val, lt_of_lt_of_le i.isLt hh⟩ = f i := by
  constructor
  · intro hEq i
    have h1 : pairList (fun j : Fin h => σ ⟨j.val, lt_of_lt_of_le j.isLt hh⟩) = pairList f :=
      (slotPrefix_eq_pairList_ofFn σ hh).symm.trans hEq
    have hf := pairList_injective h1
    exact congrFun hf i
  · intro H
    rw [slotPrefix_eq_pairList_ofFn σ hh]
    congr 1
    funext i
    exact H i

private lemma prefix_extension_card {m h : ℕ} {x : Fin m → ℕ}
    (f : Fin h → Slot x) (hh : h ≤ ∑ i, x i)
    (hf : Function.Injective (fun i : Fin h => (f i).1)) :
    Nat.card {σ : SlotOrder x // slotPrefix σ h = pairList f} =
      Nat.factorial ((∑ i, x i) - h) := by
  classical
  let total := ∑ i, x i
  let hcardSlot : Fintype.card (Slot x) = total := by simp [Slot, total]
  let used : List (Slot x) := List.ofFn f
  have hf_slot : Function.Injective f := by
    intro i j hij
    exact hf (by simp [hij])
  have hused_nd : used.Nodup := List.nodup_ofFn_ofInjective hf_slot
  let C := {s : Slot x // s ∉ used}
  have hCcard : Fintype.card C = total - h := by
    rw [Fintype.card_subtype]
    let usedSet : Finset (Slot x) := used.toFinset
    have husedCard : usedSet.card = h := by
      simp [usedSet, used, List.toFinset_card_of_nodup hused_nd]
    have hfilter : (Finset.univ.filter (fun s : Slot x => s ∉ used)) =
        Finset.univ \ usedSet := by
      ext s
      simp [usedSet, List.mem_toFinset]
    rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, hcardSlot, husedCard]
  let head : Fin h → Fin total := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hh⟩
  let tail : Fin (total - h) → Fin total := fun j => ⟨h + j.val, by omega⟩
  let E := {σ : SlotOrder x // slotPrefix σ h = pairList f}
  let toFun : E → (Fin (total - h) ≃ C) := fun σE => by
    let σ := σE.1
    have hpre := (slotPrefix_eq_pairList_iff σ f hh).mp σE.2
    let g : Fin (total - h) → C := fun j =>
      ⟨σ (tail j), by
        intro hmem
        rcases List.mem_ofFn.mp hmem with ⟨i, hi⟩
        have hEq : σ (tail j) = σ (head i) := by
          rw [← hi, hpre i]
        have hk := σ.injective hEq
        have hv : h + j.val = i.val := by simpa [tail, head] using congrArg Fin.val hk
        omega⟩
    have hg_inj : Function.Injective g := by
      intro j1 j2 heq
      have hv : σ (tail j1) = σ (tail j2) := congrArg Subtype.val heq
      have hk := σ.injective hv
      have hval : h + j1.val = h + j2.val := by
        simpa [tail] using congrArg Fin.val hk
      exact Fin.ext (by omega)
    have hg_surj : Function.Surjective g := by
      intro c
      obtain ⟨k, hk⟩ := σ.surjective c.1
      have hkge : h ≤ k.val := by
        by_contra hlt
        have hlt' : k.val < h := by omega
        let i : Fin h := ⟨k.val, hlt'⟩
        have hk_eq : head i = k := Fin.ext rfl
        have hEq : σ k = f i := by rw [← hk_eq, hpre i]
        have hmem : c.1 ∈ used := List.mem_ofFn.mpr ⟨i, by rw [← hEq, hk]⟩
        exact c.2 hmem
      let j : Fin (total - h) := ⟨k.val - h, by omega⟩
      refine ⟨j, ?_⟩
      apply Subtype.ext
      have hk_eq : tail j = k := Fin.ext (by dsimp [tail, j]; omega)
      simp [g, hk_eq, hk]
    exact Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
  let phiOf : (Fin (total - h) ≃ C) → Fin total → Slot x := fun g k =>
    if hk : k.val < h then f ⟨k.val, hk⟩
    else (g ⟨k.val - h, by omega⟩).1
  let invFun : (Fin (total - h) ≃ C) → E := fun g => by
    let φ : Fin total → Slot x := phiOf g
    have hφ_inj : Function.Injective φ := by
      intro k1 k2 heq
      change phiOf g k1 = phiOf g k2 at heq
      by_cases hk1 : k1.val < h <;> by_cases hk2 : k2.val < h
      · simp only [phiOf, dite_eq_left hk1, dite_eq_left hk2] at heq
        have hpar : (f ⟨k1.val, hk1⟩).1 = (f ⟨k2.val, hk2⟩).1 :=
          congrArg (fun s : Slot x => s.1) heq
        have hi := hf hpar
        exact Fin.ext (by simpa using congrArg Fin.val hi)
      · simp only [phiOf, dite_eq_left hk1, dite_eq_right hk2] at heq
        have hmem : (g ⟨k2.val - h, by omega⟩).1 ∈ used :=
          List.mem_ofFn.mpr ⟨⟨k1.val, hk1⟩, heq⟩
        exact absurd hmem (g ⟨k2.val - h, by omega⟩).2
      · simp only [phiOf, dite_eq_right hk1, dite_eq_left hk2] at heq
        have hmem : (g ⟨k1.val - h, by omega⟩).1 ∈ used :=
          List.mem_ofFn.mpr ⟨⟨k2.val, hk2⟩, heq.symm⟩
        exact absurd hmem (g ⟨k1.val - h, by omega⟩).2
      · simp only [phiOf, dite_eq_right hk1, dite_eq_right hk2] at heq
        have hsub : g ⟨k1.val - h, by omega⟩ = g ⟨k2.val - h, by omega⟩ :=
          Subtype.ext heq
        have hj := g.injective hsub
        have hv : k1.val - h = k2.val - h := congrArg Fin.val hj
        exact Fin.ext (by omega)
    have hφ_surj : Function.Surjective φ := by
      intro s
      by_cases hs : s ∈ used
      · rcases List.mem_ofFn.mp hs with ⟨i, hi⟩
        refine ⟨head i, ?_⟩
        change phiOf g (head i) = s
        have hki : (head i).val < h := i.isLt
        simp only [phiOf, dite_eq_left hki, head]
        exact hi
      · let c : C := ⟨s, hs⟩
        obtain ⟨j, hj⟩ := g.surjective c
        refine ⟨tail j, ?_⟩
        change phiOf g (tail j) = s
        have hnot : ¬ (tail j).val < h := by simp [tail]
        simp only [phiOf, dite_eq_right hnot]
        have hval : (g j).1 = s := congrArg Subtype.val hj
        have hsub : (⟨(tail j).val - h, by omega⟩ : Fin (total - h)) = j :=
          Fin.ext (by simp [tail])
        simpa [hsub] using hval
    let σ : SlotOrder x := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    refine ⟨σ, ?_⟩
    rw [slotPrefix_eq_pairList_iff σ f hh]
    intro i
    change (Equiv.ofBijective (phiOf g) ⟨hφ_inj, hφ_surj⟩) (head i) = f i
    change phiOf g (head i) = f i
    simp only [phiOf, head, dite_eq_left i.isLt]
  have hcardEquiv : Nat.card (Fin (total - h) ≃ C) = Nat.factorial (total - h) := by
    let eC : Fin (total - h) ≃ C := (Fintype.equivFinOfCardEq hCcard).symm
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv eC]
    simp [Fintype.card_fin]
  let e : E ≃ (Fin (total - h) ≃ C) :=
  { toFun := toFun
    invFun := invFun
    left_inv := fun σE => by
      apply Subtype.ext
      apply Equiv.ext
      intro k
      let σ := σE.1
      have hpre := (slotPrefix_eq_pairList_iff σ f hh).mp σE.2
      have h1 : (invFun (toFun σE)).1 k = phiOf (toFun σE) k := rfl
      rw [h1]
      by_cases hk : k.val < h
      · have hpre_i : σ (head ⟨k.val, hk⟩) = f ⟨k.val, hk⟩ := hpre ⟨k.val, hk⟩
        have hk_eq : head ⟨k.val, hk⟩ = k := Fin.ext rfl
        calc
          phiOf (toFun σE) k = f ⟨k.val, hk⟩ := by simp [phiOf, hk]
          _ = σ (head ⟨k.val, hk⟩) := hpre_i.symm
          _ = σ k := by rw [hk_eq]
      · let j : Fin (total - h) := ⟨k.val - h, by omega⟩
        have hk_eq : tail j = k := Fin.ext (by dsimp [tail, j]; omega)
        calc
          phiOf (toFun σE) k = ((toFun σE) j).1 := by simp [phiOf, hk, j]
          _ = σ (tail j) := rfl
          _ = σ k := by rw [hk_eq]
    right_inv := fun g => by
      apply Equiv.ext
      intro j
      apply Subtype.ext
      dsimp [toFun, invFun]
      change phiOf g (tail j) = (g j).1
      have hnot : ¬ (tail j).val < h := by simp [tail]
      have hsub : (⟨(tail j).val - h, by omega⟩ : Fin (total - h)) = j :=
        Fin.ext (by simp [tail])
      simp [phiOf, hnot, hsub] }
  have hcardE : Nat.card E = Nat.card (Fin (total - h) ≃ C) := Nat.card_congr e
  rw [hcardE, hcardEquiv]

private lemma slotRecords_rank_lt {m : ℕ} (x : Fin m → ℕ) (d : ℕ) (l : List (Fin m))
    {q : Fin m × ℕ} (hq : q ∈ slotRecords x d l) : q.2 < x q.1 := by
  have hmem : (x q.1, q.2) ∈ recordRanks d (l.map x) := by
    rw [← slotRecords_map_eq_recordRanks x d l]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  exact lt_of_mem_recordRanks hmem

private lemma pairList_rank_lt {m h : ℕ} {x : Fin m → ℕ} (f : Fin h → Slot x)
    {q : Fin m × ℕ} (hq : q ∈ pairList f) : q.2 < x q.1 := by
  rw [pairList] at hq
  rcases List.mem_ofFn.mp hq with ⟨i, rfl⟩
  exact (f i).2.isLt

private lemma pairList_length {m h : ℕ} {x : Fin m → ℕ} (f : Fin h → Slot x) :
    (pairList f).length = h := by
  simp [pairList]

private lemma card_slotOrder {m : ℕ} (x : Fin m → ℕ) :
    Nat.card (SlotOrder x) = Nat.factorial (∑ i, x i) := by
  let total := ∑ i, x i
  have hcard : Fintype.card (Slot x) = total := by simp [Slot, total]
  let e0 : Fin total ≃ Slot x := (Fintype.equivFinOfCardEq hcard).symm
  rw [SlotOrder, Nat.card_eq_fintype_card, Fintype.card_equiv e0]
  simp [Fintype.card_fin, total]

private lemma card_perm_fin (m : ℕ) :
    Nat.card (Equiv.Perm (Fin m)) = Nat.factorial m := by
  simpa using Nat.card_perm (α := Fin m)

private lemma uniformOn_univ_eq_nat_card {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] [DecidableEq Ω] (S : Set Ω) :
    uniformOn (univ : Set Ω) S =
      (Nat.card {x : Ω // x ∈ S} : ENNReal) / (Fintype.card Ω : ENNReal) := by
  classical
  have hcard : Nat.card {x : Ω // x ∈ S} =
      (Finset.univ.filter fun x => x ∈ S).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  have hcoe : ((Finset.univ.filter fun x => x ∈ S : Finset Ω) : Set Ω) = S := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hcoe, show (univ : Set Ω) = ((Finset.univ : Finset Ω) : Set Ω) from by simp]
  rw [uniformOn_apply_finset (s := (Finset.univ : Finset Ω))
    (t := Finset.univ.filter fun x => x ∈ S)]
  simp

private lemma uniformOn_real_eq_card {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] [DecidableEq Ω] (S : Set Ω) :
    (uniformOn (univ : Set Ω)).real S =
      (Nat.card {x : Ω // x ∈ S} : ℝ) / (Nat.card Ω : ℝ) := by
  rw [Measure.real, uniformOn_univ_eq_nat_card S]
  rw [ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  simp [Nat.card_eq_fintype_card]

private lemma pairList_weight_cast {m h : ℕ} {x : Fin m → ℕ} (f : Fin h → Slot x) :
    ((1 + ((pairList f).map fun q => x q.1 - 1).sum : ℕ) : ℝ) =
      1 + ((pairList f).map fun q => (x q.1 : ℝ) - 1).sum := by
  have h1 : ((pairList f).map fun q => x q.1 - 1).sum =
      ∑ i : Fin h, (x (f i).1 - 1) := by
    rw [pairList, List.map_ofFn, List.sum_ofFn]
    rfl
  have h2 : ((pairList f).map fun q => (x q.1 : ℝ) - 1).sum =
      ∑ i : Fin h, ((x (f i).1 : ℝ) - 1) := by
    rw [pairList, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [h1, h2]
  have hcast : ((∑ i : Fin h, (x (f i).1 - 1) : ℕ) : ℝ) =
      ∑ i : Fin h, ((x (f i).1 : ℝ) - 1) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hlt : (f i).2.val < x (f i).1 := (f i).2.isLt
    have hle : 1 ≤ x (f i).1 := by omega
    rw [Nat.cast_sub hle]
    norm_num
  rw [Nat.cast_add, Nat.cast_one, hcast]

private lemma pairList_nodup_fst_iff {m h : ℕ} {x : Fin m → ℕ} (f : Fin h → Slot x) :
    ((pairList f).map Prod.fst).Nodup ↔ Function.Injective (fun i : Fin h => (f i).1) := by
  rw [pairList_map_fst]
  exact List.nodup_ofFn

private def recordSlotFun {m : ℕ} (x : Fin m → ℕ) (h : ℕ) (p : Equiv.Perm (Fin m))
    (hlen : (slotRecords x 0 (List.ofFn p)).length = h) : Fin h → Slot x :=
  fun i =>
    let S := slotRecords x 0 (List.ofFn p)
    let q := S.get ⟨i.val, by rw [hlen]; exact i.isLt⟩
    ⟨q.1, ⟨q.2, slotRecords_rank_lt x 0 (List.ofFn p) (List.get_mem _ _)⟩⟩

private lemma pairList_recordSlotFun {m : ℕ} (x : Fin m → ℕ) (h : ℕ)
    (p : Equiv.Perm (Fin m)) (hlen : (slotRecords x 0 (List.ofFn p)).length = h) :
    pairList (recordSlotFun x h p hlen) = slotRecords x 0 (List.ofFn p) := by
  apply List.ext_getElem
  · simp [pairList, hlen]
  · intro k hk1 hk2
    have hk : k < h := by simpa [pairList] using hk1
    have hkS : k < (slotRecords x 0 (List.ofFn p)).length := by omega
    simp only [pairList, List.getElem_ofFn, recordSlotFun, slotPair]
    rfl

private lemma card_fiber_slotRecords {m h : ℕ} (x : Fin m → ℕ)
    (hx : (∑ i, x i) + 1 = m) (hh : h ≤ ∑ i, x i)
    (f : Fin h → Slot x) (hnd : ((pairList f).map Prod.fst).Nodup) :
    Nat.card {p : Equiv.Perm (Fin m) // slotRecords x 0 (List.ofFn p) = pairList f} =
      (1 + ((pairList f).map fun q => x q.1 - 1).sum) * Nat.factorial ((∑ i, x i) - h) := by
  have hval : ∀ q ∈ pairList f, q.2 < x q.1 := fun q hq => pairList_rank_lt f hq
  have hlenS : (pairList f).length = h := pairList_length f
  have hc := card_slotRecords_eq x hx hval hnd (by rw [pairList_length]; exact hh)
  rw [hlenS] at hc
  have hsub : m - h - 1 = (∑ i, x i) - h := by omega
  simpa [hsub] using hc

private lemma card_fiber_prefix {m h : ℕ} {x : Fin m → ℕ} (hh : h ≤ ∑ i, x i)
    (f : Fin h → Slot x) (hnd : ((pairList f).map Prod.fst).Nodup) :
    Nat.card {σ : SlotOrder x // slotPrefix σ h = pairList f} =
      Nat.factorial ((∑ i, x i) - h) := by
  apply prefix_extension_card f hh
  exact (List.nodup_ofFn).mp (by simpa [pairList_map_fst] using hnd)

private lemma finset_card_filter_eq_nat_card {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = Nat.card {x : α // P x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- For a uniform arrangement of a row of total one less than its length, the probability that the list of
records is a given list of `h` slots with distinct parents of degrees `k₁, …, k_h` is the probability that
it starts a uniform enumeration of the slots, times `(1 + ∑ (k_j - 1)) / m`. -/
theorem slotRecords_law {m : ℕ} (x : Fin m → ℕ) (hx : (∑ i, x i) + 1 = m) (h : ℕ)
    (hh : h ≤ ∑ i, x i) (A : Set (List (Fin m × ℕ))) :
    (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
        {p | slotRecords x 0 (List.ofFn p) ∈ A ∧ (slotRecords x 0 (List.ofFn p)).length = h} =
      (∑ σ : SlotOrder x,
        if ((slotPrefix σ h).map Prod.fst).Nodup ∧ slotPrefix σ h ∈ A then
          (1 + ((slotPrefix σ h).map fun q => (x q.1 : ℝ) - 1).sum) / m else 0) /
        Nat.card (SlotOrder x) := by
  classical
  let total := ∑ i, x i
  have hm : total + 1 = m := hx
  have hmpos : 0 < m := by omega
  have hh' : h ≤ total := hh
  let cond : (Fin h → Slot x) → Prop := fun f =>
    ((pairList f).map Prod.fst).Nodup ∧ pairList f ∈ A
  let WI : (Fin h → Slot x) → ℕ := fun f =>
    1 + ((pairList f).map fun q => x q.1 - 1).sum
  let W : (Fin h → Slot x) → ℝ := fun f =>
    1 + ((pairList f).map fun q => (x q.1 : ℝ) - 1).sum
  let firstSlots : SlotOrder x → Fin h → Slot x := fun σ i =>
    σ ⟨i.val, lt_of_lt_of_le i.isLt hh'⟩
  have hprefix_pair : ∀ σ : SlotOrder x, slotPrefix σ h = pairList (firstSlots σ) :=
    fun σ => slotPrefix_eq_pairList_ofFn σ hh'
  have hcond_first : ∀ σ : SlotOrder x,
      (((slotPrefix σ h).map Prod.fst).Nodup ∧ slotPrefix σ h ∈ A) ↔ cond (firstSlots σ) := by
    intro σ
    simp [cond, hprefix_pair σ]
  have hW_first : ∀ σ : SlotOrder x,
      (1 + ((slotPrefix σ h).map fun q => (x q.1 : ℝ) - 1).sum) =
        W (firstSlots σ) := by
    intro σ
    simp [W, hprefix_pair σ]
  let E : Set (Equiv.Perm (Fin m)) :=
    {p | slotRecords x 0 (List.ofFn p) ∈ A ∧ (slotRecords x 0 (List.ofFn p)).length = h}
  let ESub := {p : Equiv.Perm (Fin m) // p ∈ E}
  let recFun : ESub → Fin h → Slot x := fun pE =>
    recordSlotFun x h pE.1 pE.2.2
  have rec_pair : ∀ pE : ESub,
      pairList (recFun pE) = slotRecords x 0 (List.ofFn pE.1) := fun pE =>
    pairList_recordSlotFun x h pE.1 pE.2.2
  have rec_cond : ∀ pE : ESub, cond (recFun pE) := by
    intro pE
    dsimp [cond]
    rw [rec_pair pE]
    exact ⟨(length_slotRecords_le x pE.1).1, pE.2.1⟩
  -- fiber cardinal on the permutation side
  have hfiber_equiv : ∀ (f : Fin h → Slot x), cond f →
      {pE : ESub // recFun pE = f} ≃
        {p : Equiv.Perm (Fin m) // slotRecords x 0 (List.ofFn p) = pairList f} := by
    intro f hC
    let toFun : {pE : ESub // recFun pE = f} →
        {p : Equiv.Perm (Fin m) // slotRecords x 0 (List.ofFn p) = pairList f} :=
      fun pE => ⟨pE.1.1, by
        have hp : pairList (recFun pE.1) = pairList f := by rw [pE.2]
        rw [← rec_pair pE.1, hp]⟩
    let invFun : {p : Equiv.Perm (Fin m) // slotRecords x 0 (List.ofFn p) = pairList f} →
        {pE : ESub // recFun pE = f} := fun p => by
      have hp : slotRecords x 0 (List.ofFn p.1) = pairList f := p.2
      let pE : ESub := ⟨p.1, by
        refine ⟨?_, ?_⟩
        · rw [hp]; exact hC.2
        · rw [hp]; exact pairList_length f⟩
      refine ⟨pE, ?_⟩
      apply pairList_injective
      rw [rec_pair pE]
      exact hp
    exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun pE => by
        apply Subtype.ext
        rfl
      right_inv := fun p => by
        apply Subtype.ext
        rfl }
  have hfiber_card : ∀ f : Fin h → Slot x,
      (Finset.univ.filter (fun pE : ESub => recFun pE = f)).card =
        if cond f then WI f * Nat.factorial (total - h) else 0 := by
    intro f
    by_cases hC : cond f
    · rw [ite_eq_left hC]
      rw [finset_card_filter_eq_nat_card]
      rw [Nat.card_congr (hfiber_equiv f hC)]
      exact card_fiber_slotRecords x hx hh' f hC.1
    · rw [ite_eq_right hC]
      have hempty : (Finset.univ.filter (fun pE : ESub => recFun pE = f)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro pE hpE
        rw [Finset.mem_filter] at hpE
        have hcond := rec_cond pE
        rw [hpE.2] at hcond
        exact hC hcond
      rw [hempty]
      simp
  have hLHS_card : Nat.card ESub =
      ∑ f : Fin h → Slot x,
        if cond f then WI f * Nat.factorial (total - h) else 0 := by
    have hfib := Finset.sum_fiberwise
      (s := (Finset.univ : Finset ESub))
      (g := recFun) (f := fun _ : ESub => (1 : ℕ))
    have hcard : Nat.card ESub = Fintype.card ESub := Nat.card_eq_fintype_card
    have hones : Fintype.card ESub = ∑ _pE : ESub, (1 : ℕ) := by simp
    rw [hcard, hones, ← hfib]
    apply Finset.sum_congr rfl
    intro f _
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hfiber_card f
  have hLHS_real : (Nat.card ESub : ℝ) =
      ∑ f : Fin h → Slot x,
        if cond f then W f * (Nat.factorial (total - h) : ℝ) else 0 := by
    have hc := congrArg (fun n : ℕ => (n : ℝ)) hLHS_card
    rw [Nat.cast_sum] at hc
    calc
      (Nat.card ESub : ℝ)
          = ∑ f : Fin h → Slot x,
              ((if cond f then WI f * Nat.factorial (total - h) else 0 : ℕ) : ℝ) := hc
      _ = ∑ f : Fin h → Slot x,
              if cond f then W f * (Nat.factorial (total - h) : ℝ) else 0 := by
              apply Finset.sum_congr rfl
              intro f _
              by_cases hC : cond f
              · rw [ite_eq_left hC, ite_eq_left hC]
                push_cast
                rw [pairList_weight_cast f]
              · rw [ite_eq_right hC, ite_eq_right hC]
                simp
  -- sum over slot enumerations
  have hRHS_sum :
      (∑ σ : SlotOrder x, if cond (firstSlots σ) then W (firstSlots σ) else 0) =
        ∑ f : Fin h → Slot x,
          if cond f then W f * (Nat.factorial (total - h) : ℝ) else 0 := by
    have hfib := Finset.sum_fiberwise'
      (s := (Finset.univ : Finset (SlotOrder x)))
      (g := firstSlots)
      (f := fun f : Fin h → Slot x => if cond f then W f else 0)
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_const, nsmul_eq_mul]
    by_cases hC : cond f
    · simp only [hC, ite_true]
      have hfilter_eq : (Finset.univ.filter (fun σ : SlotOrder x => firstSlots σ = f)).card =
          Nat.card {σ : SlotOrder x // slotPrefix σ h = pairList f} := by
        rw [finset_card_filter_eq_nat_card]
        let e : {σ : SlotOrder x // firstSlots σ = f} ≃
            {σ : SlotOrder x // slotPrefix σ h = pairList f} :=
        { toFun := fun σh => ⟨σh.1, by rw [hprefix_pair σh.1, σh.2]⟩
          invFun := fun σh => ⟨σh.1, by
            funext i
            exact (slotPrefix_eq_pairList_iff σh.1 f hh').mp σh.2 i⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        exact Nat.card_congr e
      rw [hfilter_eq, card_fiber_prefix hh' f hC.1]
      ring
    · simp only [hC, ite_false]
      simp
  -- rewrite the displayed sum
  have hnum_rewrite :
      (∑ σ : SlotOrder x,
        if (((slotPrefix σ h).map Prod.fst).Nodup ∧ slotPrefix σ h ∈ A) then
          (1 + ((slotPrefix σ h).map fun q => (x q.1 : ℝ) - 1).sum) / m else 0) =
      ∑ σ : SlotOrder x,
        if cond (firstSlots σ) then W (firstSlots σ) / m else 0 := by
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hc : cond (firstSlots σ)
    · have hc' := (hcond_first σ).mpr hc
      rw [ite_eq_left hc', ite_eq_left hc, hW_first σ]
    · have hc' : ¬ (((slotPrefix σ h).map Prod.fst).Nodup ∧ slotPrefix σ h ∈ A) :=
        fun h => hc ((hcond_first σ).mp h)
      rw [ite_eq_right hc', ite_eq_right hc]
  have hdiv_sum :
      (∑ σ : SlotOrder x,
        if cond (firstSlots σ) then W (firstSlots σ) / m else 0) =
      (∑ σ : SlotOrder x,
        if cond (firstSlots σ) then W (firstSlots σ) else 0) / m := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hc : cond (firstSlots σ)
    · simp [hc]
    · simp [hc]
  have hS_eq : (∑ σ : SlotOrder x,
      if cond (firstSlots σ) then W (firstSlots σ) else 0) = (Nat.card ESub : ℝ) := by
    rw [hRHS_sum, ← hLHS_real]
  -- finish
  rw [uniformOn_real_eq_card]
  rw [hnum_rewrite, hdiv_sum, hS_eq, card_slotOrder x, card_perm_fin m]
  have hfac : Nat.factorial m = m * Nat.factorial total := by
    have hm_eq : m = total + 1 := by omega
    rw [hm_eq, Nat.factorial_succ]
  rw [hfac]
  push_cast
  rw [div_div]


end LevyMaps
