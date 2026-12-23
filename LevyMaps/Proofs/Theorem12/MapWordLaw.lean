module

public import LevyMaps.Proofs.Theorem12.LabelledWord
public import LevyMaps.Statements.MapDefinitions
public import LevyMaps.Proofs.Theorem12.CodingSteps
public import Mathlib.Data.List.GetD
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxBridgeLaw

/-!
# A random map as a random labelled word
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory BGW BGW.PlaneTree BGW.RandomMaps


open scoped BGW.RandomMaps.LabelBridge BGW.RandomMaps.OrientedRootedPointedBipartiteMap
open Measure BGW.Skorokhod
open scoped Classical ENNReal

private noncomputable instance pointedMapFinite (n : ℕ) : Finite (PointedMap n) :=
  BGW.RandomMaps.OrientedRootedPointedBipartiteMap.instFinite n

private noncomputable instance pointedMapFintype (n : ℕ) : Fintype (PointedMap n) :=
  Fintype.ofFinite _

/-! ### Auxiliary definitions and lemmas -/

/-- The row of degrees of a map: the coding steps shifted up by one, in the order of the multiset. -/
private noncomputable def codingRow {n : ℕ} (m : PointedMap n) : Fin (n + 1) → ℕ :=
  fun i => ((codingSteps m).toList.getD (i : ℕ) 0 + 1).toNat

private lemma codingSteps_toList_length {n : ℕ} (m : PointedMap n) :
    (codingSteps m).toList.length = n + 1 := by
  rw [Multiset.length_toList]
  exact (codingSteps_spec_aux m).1

private lemma codingSteps_toList_sum {n : ℕ} (m : PointedMap n) :
    (codingSteps m).toList.sum = -1 := by
  have h := (codingSteps_spec_aux m).2.1
  rw [← h]
  simp

private lemma codingSteps_toList_mem {n : ℕ} (m : PointedMap n) {z : ℤ}
    (hz : z ∈ (codingSteps m).toList) : -1 ≤ z :=
  (codingSteps_spec_aux m).2.2 z (Multiset.mem_toList.mp hz)

private lemma codingRow_getElem_eq {n : ℕ} (m : PointedMap n) (i : Fin (n + 1)) :
    (codingRow m i : ℤ) - 1 = (codingSteps m).toList[(i : ℕ)]'(by
      rw [codingSteps_toList_length]; exact i.isLt) := by
  have hi : (i : ℕ) < (codingSteps m).toList.length := by
    rw [codingSteps_toList_length]; exact i.isLt
  have hget : (codingSteps m).toList.getD (i : ℕ) 0 = (codingSteps m).toList[(i : ℕ)]'(by
      rw [codingSteps_toList_length]; exact i.isLt) := by
    rw [List.getD_eq_getElem (codingSteps m).toList 0 hi]
  have hmem : -1 ≤ (codingSteps m).toList[(i : ℕ)]'(by
      rw [codingSteps_toList_length]; exact i.isLt) :=
    codingSteps_toList_mem m (List.getElem_mem _)
  unfold codingRow
  rw [hget]
  have hnonneg : 0 ≤ (codingSteps m).toList[(i : ℕ)]'(by
      rw [codingSteps_toList_length]; exact i.isLt) + 1 := by omega
  have hcast : ((((codingSteps m).toList[(i : ℕ)]'(by
      rw [codingSteps_toList_length]; exact i.isLt) + 1).toNat : ℕ) : ℤ) =
      (codingSteps m).toList[(i : ℕ)]'(by
      rw [codingSteps_toList_length]; exact i.isLt) + 1 :=
    Int.toNat_of_nonneg hnonneg
  rw [hcast]
  ring

private lemma codingRow_sum {n : ℕ} (m : PointedMap n) :
    ∑ i : Fin (n + 1), codingRow m i = n := by
  have hlen := codingSteps_toList_length m
  have hsum := codingSteps_toList_sum m
  have hcast : ((∑ i : Fin (n + 1), codingRow m i : ℕ) : ℤ) = (n : ℤ) := by
    rw [Nat.cast_sum]
    calc
      ∑ i : Fin (n + 1), (codingRow m i : ℤ)
          = ∑ i : Fin (n + 1), ((codingSteps m).toList[(i : ℕ)]'(by
              rw [codingSteps_toList_length]; exact i.isLt) + 1) := by
            apply Finset.sum_congr rfl
            intro i _
            have h := codingRow_getElem_eq m i
            omega
      _ = (∑ i : Fin (n + 1), (codingSteps m).toList[(i : ℕ)]'(by
              rw [codingSteps_toList_length]; exact i.isLt)) + (n + 1 : ℤ) := by
            rw [Finset.sum_add_distrib]
            simp
      _ = (codingSteps m).toList.sum + (n + 1 : ℤ) := by
            congr 1
            let l := (codingSteps m).toList
            calc
              ∑ i : Fin (n + 1), l[(i : ℕ)]'(by rw [hlen]; exact i.isLt)
                  = ∑ i : Fin l.length, l[(i : ℕ)]'(i.isLt) := by
                    rw [← Equiv.sum_comp (finCongr hlen.symm) (fun j : Fin l.length => l[(j : ℕ)]'(j.isLt))]
                    apply Finset.sum_congr rfl
                    intro i _
                    simp [finCongr]
              _ = (List.ofFn fun j : Fin l.length => l[(j : ℕ)]'(j.isLt)).sum := by
                    rw [List.sum_ofFn]
              _ = l.sum := by
                    rw [List.ofFn_getElem]
      _ = -1 + (n + 1 : ℤ) := by rw [hsum]
      _ = (n : ℤ) := by ring
  exact_mod_cast hcast

private lemma arrangedSteps_eq_codingRow {n : ℕ} (m : PointedMap n)
    (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    arrangedSteps m p i = (arrangedWord (codingRow m) p i : ℤ) - 1 := by
  have hi : (i : ℕ) < n + 1 := i.isLt
  have hword : arrangedWord (codingRow m) p i = codingRow m (p i) := by
    simp [arrangedWord, hi]
  rw [hword]
  have h := codingRow_getElem_eq m (p i)
  have hget : (codingSteps m).toList.getD (p i : ℕ) 0 =
      (codingSteps m).toList[(p i : ℕ)]'(by
        rw [codingSteps_toList_length]; exact (p i).isLt) := by
    rw [List.getD_eq_getElem (codingSteps m).toList 0 (by rw [codingSteps_toList_length]; exact (p i).isLt)]
  rw [arrangedSteps, hget]
  omega

private lemma codingRow_multiset {n : ℕ} (m : PointedMap n) :
    (Finset.univ.val.map (codingRow m)) =
      (faceDegrees m).map (fun k => k / 2) +
        Multiset.replicate (n + 1 - (faceDegrees m).card) 0 := by
  have hlen : (codingSteps m).toList.length = n + 1 := codingSteps_toList_length m
  let l := (codingSteps m).toList
  have hl : ((l : List ℤ) : Multiset ℤ) = codingSteps m := Multiset.coe_toList _
  have hlist : List.ofFn (codingRow m) = l.map (fun z : ℤ => (z + 1).toNat) := by
    apply List.ext_getElem
    · simp [l, hlen]
    · intro i hi hi'
      have hi2 : i < l.length := by simpa [l, hlen] using hi'
      rw [List.getElem_ofFn]
      have hget : l.getD i 0 = l[i]'(by simpa [l, hlen] using hi2) :=
        List.getD_eq_getElem l 0 (by simpa [l, hlen] using hi2)
      have hrow : codingRow m ⟨i, by simpa [l, hlen] using hi2⟩ =
          ((l[i]'(by simpa [l, hlen] using hi2) + 1).toNat) := by
        change ((l.getD i 0 + 1).toNat) = ((l[i]'(by simpa [l, hlen] using hi2) + 1).toNat)
        rw [hget]
      rw [hrow]
      simp [List.getElem_map]
  have hmulti : (Finset.univ.val.map (codingRow m)) = List.ofFn (codingRow m) := by
    simp
  rw [hmulti, hlist]
  change ((l.map (fun z : ℤ => (z + 1).toNat) : List ℕ) : Multiset ℕ) = _
  calc
    ((l.map (fun z : ℤ => (z + 1).toNat) : List ℕ) : Multiset ℕ)
        = ((l : Multiset ℤ).map (fun z : ℤ => (z + 1).toNat)) := by
          simp [Multiset.map_coe]
    _ = ((codingSteps m).map (fun z : ℤ => (z + 1).toNat)) := by rw [hl]
    _ = (((faceDegrees m).map (fun k => ((k / 2 : ℕ) : ℤ) - 1) +
          Multiset.replicate (n + 1 - (faceDegrees m).card) (-1)).map
            (fun z : ℤ => (z + 1).toNat)) := rfl
    _ = ((faceDegrees m).map (fun k => k / 2) +
          Multiset.replicate (n + 1 - (faceDegrees m).card) 0) := by
          rw [Multiset.map_add, Multiset.map_map, Multiset.map_replicate]
          have hf : ((fun z : ℤ => (z + 1).toNat) ∘ fun k : ℕ => ((k / 2 : ℕ) : ℤ) - 1) =
              (fun k : ℕ => k / 2) := by
            funext k
            change ((((k / 2 : ℕ) : ℤ) - 1 + 1).toNat) = k / 2
            rw [sub_add_cancel, Int.toNat_natCast]
          rw [hf]
          norm_num

/-- The arrangement of the row `x` in the order `p`, as a function on `Fin N`. -/
private def arrFin {N : ℕ} (x : Fin N → ℕ) (p : Equiv.Perm (Fin N)) : Fin N → ℕ :=
  fun i => x (p i)

/-- The arrangement of the row `x` in the order `p`, read from the first minimum. -/
private noncomputable def rotFin {N : ℕ} (x : Fin N → ℕ) (p : Equiv.Perm (Fin N)) : Fin N → ℕ :=
  fun i => x (rotatePerm p (minIndex x p) i)

/-- The increments of a finite word of degrees. -/
private def stepsOfFin {N : ℕ} (w : Fin N → ℕ) : List ℤ :=
  List.ofFn fun i : Fin N => (w i : ℤ) - 1

/-- The word of a finite function, continued by zeros. -/
private def kOfFin {N : ℕ} (w : Fin N → ℕ) : ℕ → ℕ :=
  fun i => (List.ofFn w).getD i 0

private lemma kOfFin_apply_lt {N : ℕ} (w : Fin N → ℕ) {i : ℕ} (hi : i < N) :
    kOfFin w i = w ⟨i, hi⟩ := by
  unfold kOfFin
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp

private lemma kOfFin_apply_ge {N : ℕ} (w : Fin N → ℕ) {i : ℕ} (hi : N ≤ i) :
    kOfFin w i = 0 := by
  unfold kOfFin
  rw [List.getD_eq_default _ _ (by simp [hi])]

private lemma rotatedWord_eq_kOfFin {N : ℕ} (x : Fin N → ℕ) (p : Equiv.Perm (Fin N)) :
    rotatedWord minIndex (x, p) = kOfFin (rotFin x p) := by
  funext i
  by_cases hi : i < N
  · have hrot : rotatedWord minIndex (x, p) i = rotFin x p ⟨i, hi⟩ := by
      simp [rotatedWord, arrangedWord, hi, rotFin]
    rw [hrot, kOfFin_apply_lt _ hi]
  · have h0 : rotatedWord minIndex (x, p) i = 0 := by
      simp [rotatedWord, arrangedWord, hi]
    rw [h0, kOfFin_apply_ge _ (Nat.le_of_not_lt hi)]

private lemma stepsOfFin_mem_bridgeWords {N : ℕ} (x : Fin N → ℕ)
    (hx : ∑ i, x i + 1 = N) (p : Equiv.Perm (Fin N)) :
    stepsOfFin (arrFin x p) ∈ bridgeWords N := by
  refine ⟨?_, ?_, ?_⟩
  · simp [stepsOfFin]
  · intro a ha
    rw [stepsOfFin, List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    have : (0 : ℤ) ≤ (x (p i) : ℤ) := by positivity
    omega
  · rw [stepsOfFin, List.sum_ofFn]
    have hsum : ∑ i : Fin N, (x (p i) : ℤ) = ∑ i : Fin N, (x i : ℤ) := by
      rw [Equiv.sum_comp p (fun i => (x i : ℤ))]
    change (∑ i : Fin N, ((x (p i) : ℤ) - 1)) = -1
    rw [Finset.sum_sub_distrib, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hx' : (∑ i : Fin N, (x i : ℤ)) + 1 = (N : ℤ) := by
      exact_mod_cast hx
    omega

private lemma finRotate_val_word (n : ℕ) (i : Fin n) :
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

private lemma finRotate_pow_val_word (n m : ℕ) (i : Fin n) :
    ((((finRotate n ^ m) i : Fin n)) : ℕ) = ((i : ℕ) + m) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val_word, ih]
      rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma rotate_stepsOfFin {N : ℕ} (w : Fin N → ℕ) (m : ℕ) :
    (stepsOfFin w).rotate m =
      stepsOfFin fun i : Fin N => w ((finRotate N ^ m) i) := by
  apply List.ext_getElem
  · simp [stepsOfFin]
  · intro k hk hk'
    rw [List.getElem_rotate]
    simp only [stepsOfFin, List.length_ofFn, List.getElem_ofFn]
    have hkfin : k < N := by rw [stepsOfFin, List.length_ofFn] at hk'; exact hk'
    have hN : 0 < N := by omega
    have hfin : (((finRotate N ^ m) ⟨k, hkfin⟩ : Fin N)) =
        ⟨(k + m) % N, Nat.mod_lt _ hN⟩ := by
      apply Fin.ext
      simp [finRotate_pow_val_word]
    simp only [hfin]

private lemma isTreeExcursion_stepsOfFin_rotFin {N : ℕ} (x : Fin N → ℕ)
    (hx : ∑ i, x i + 1 = N) (p : Equiv.Perm (Fin N)) :
    IsTreeExcursion (stepsOfFin (rotFin x p)) := by
  have hbw := stepsOfFin_mem_bridgeWords x hx p
  have hrot := isTreeExcursion_rotate_vervaatIndex hbw
  have hrot' : (stepsOfFin (arrFin x p)).rotate
      (vervaatIndex (stepsOfFin (arrFin x p))) = stepsOfFin (rotFin x p) := by
    rw [rotate_stepsOfFin]
    rfl
  rw [hrot'] at hrot
  exact hrot

private noncomputable def treeOfWord {N : ℕ} (w : Fin N → ℕ) : PlaneTree := by
  classical
  exact if h : ∃ t : PlaneTree, t.increments = stepsOfFin w then h.choose else PlaneTree.leaf

private lemma treeOfWord_increments {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) :
    (treeOfWord w).increments = stepsOfFin w := by
  obtain ⟨t, ht, _⟩ := (isTreeExcursion_iff_existsUnique (stepsOfFin w)).mp hw
  have h : ∃ t : PlaneTree, t.increments = stepsOfFin w := ⟨t, ht⟩
  unfold treeOfWord
  rw [dite_eq_left h]
  exact h.choose_spec

private lemma treeOfWord_size {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) :
    (treeOfWord w).size = N := by
  have hinc := treeOfWord_increments hw
  have hlen := congrArg List.length hinc
  rw [PlaneTree.length_increments] at hlen
  simpa [stepsOfFin] using hlen

private lemma treeOfWord_degrees {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) :
    (treeOfWord w).degrees = List.ofFn w := by
  have hinc := treeOfWord_increments hw
  have hinj : Function.Injective (List.map (fun d : ℕ => (d : ℤ) - 1)) := by
    rw [List.map_injective_iff]
    intro a b h
    change (a : ℤ) - 1 = (b : ℤ) - 1 at h
    omega
  apply hinj
  rw [← PlaneTree.increments, hinc, stepsOfFin, List.map_ofFn]
  rfl

private lemma treeOfWord_treeWord {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) :
    treeWord (treeOfWord w) = kOfFin w := by
  have hdeg := treeOfWord_degrees hw
  funext i
  simp [treeWord, kOfFin, hdeg]

private lemma treeOfWord_treeWord_apply {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) (i : ℕ) :
    treeWord (treeOfWord w) i = kOfFin w i :=
  congrFun (treeOfWord_treeWord hw) i

private lemma treeWord_eq_outdegree {t : PlaneTree} (i : Fin t.size) :
    treeWord t i = outdegree (t.dfsEquiv i) := by
  let j : ℕ := i.1
  have hj : j < t.degrees.length := by
    rw [PlaneTree.length_degrees]; exact i.2
  have hv : t.vertices[j]? = some (t.dfsEquiv i).1 := by
    simpa [j] using PlaneTree.getElem?_vertices_dfsEquiv t i
  have hd : t.degrees[j]? = some (t.degrees[j]'hj) := by
    rw [List.getElem?_eq_getElem hj]
  have h := congrArg (fun l : List (Option ℕ) => l[j]?)
    (PlaneTree.map_fringe?_vertices_rootDegree t)
  simp only [List.getElem?_map] at h
  rw [hv, hd] at h
  simp only [Option.map_some] at h
  rw [fringe_subtree] at h
  simp only [Option.map_some, Option.some.injEq] at h
  unfold treeWord
  rw [List.getD_eq_getElem _ _ (by exact hj)]
  rw [outdegree_eq_rootDegree (t.dfsEquiv i)]
  exact h.symm

private lemma labelBridge_zero_subsingleton : Subsingleton (LabelBridge 0) :=
  ⟨fun b c => by
    have he : b.value = c.value := by
      funext i
      obtain rfl : i = 0 := Fin.ext (by have hi := i.2; omega)
      exact b.start.trans c.start.symm
    cases b; cases c; cases he; rfl⟩

private lemma card_labelBridge_zero_word : Nat.card (LabelBridge 0) = 1 := by
  rw [Nat.card_eq_fintype_card]
  have hpos : 0 < Fintype.card (LabelBridge 0) := Fintype.card_pos
  have hle : Fintype.card (LabelBridge 0) ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr labelBridge_zero_subsingleton
  omega

private lemma labelBridge_ext_word {k : ℕ} {b c : LabelBridge k} (h : b.value = c.value) :
    b = c := by
  cases b; cases c; cases h; rfl

private noncomputable def choiceIncrement_word {t : PlaneTree} (b : BridgeChoices t) (u : t.Vertex)
    (k i : ℕ) : ℤ := by
  classical
  exact if hu : t.IsVertex (u.1.take k) then
    let v : t.Vertex := ⟨u.1.take k, hu⟩
    if hi : i < outdegree v then
      (b ⟨v, by omega⟩).value
        ⟨i + 1, by change i + 1 < outdegree v + 1; omega⟩
    else 0
  else 0

private noncomputable def labelOfChoices_word {t : PlaneTree} (b : BridgeChoices t) (u : t.Vertex) : ℤ :=
  (u.1.mapIdx fun k i => choiceIncrement_word b u k i).sum

private lemma labelOfChoices_root_word {t : PlaneTree} (b : BridgeChoices t) :
    labelOfChoices_word b ⟨[], PlaneTree.isVertex_nil t⟩ = 0 := by
  simp [labelOfChoices_word]

private noncomputable def incrementAtPrefix_word {t : PlaneTree} (b : BridgeChoices t)
    (a : List ℕ) (i : ℕ) : ℤ := by
  classical
  exact if ha : t.IsVertex a then
    let v : t.Vertex := ⟨a, ha⟩
    if hi : i < outdegree v then
      (b ⟨v, by omega⟩).value ⟨i + 1, by change i + 1 < outdegree v + 1; omega⟩
    else 0
  else 0

private lemma choiceIncrement_eq_prefix_word {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (k i : ℕ) :
    choiceIncrement_word b u k i = incrementAtPrefix_word b (u.1.take k) i := rfl

private lemma labelOfChoices_child_word {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (i : Fin (outdegree u)) :
    labelOfChoices_word b (childVertex u i) =
      labelOfChoices_word b u + (b ⟨u, Nat.zero_lt_of_lt i.2⟩).value i.succ := by
  let v := childVertex u i
  change ((u.1 ++ [i.1]).mapIdx (fun k j => choiceIncrement_word b v k j)).sum = _
  rw [List.mapIdx_concat, List.sum_append, List.sum_singleton]
  have hmap : u.1.mapIdx (fun k j => choiceIncrement_word b v k j) =
      u.1.mapIdx (fun k j => choiceIncrement_word b u k j) := by
    apply List.ext_getElem (by simp)
    intro k hk _
    have hkle : k ≤ u.1.length := by simp only [List.length_mapIdx] at hk; omega
    simp only [List.getElem_mapIdx]
    have ht : v.1.take k = u.1.take k := List.take_append_of_le_length hkle
    rw [choiceIncrement_eq_prefix_word, choiceIncrement_eq_prefix_word, ht]
  rw [hmap]
  change labelOfChoices_word b u + choiceIncrement_word b v u.1.length i.1 = _
  congr 1
  have htake : v.1.take u.1.length = u.1 := List.take_left
  rw [choiceIncrement_eq_prefix_word, htake]
  unfold incrementAtPrefix_word
  rw [dite_eq_left u.2]
  exact dite_eq_left i.2

private lemma labelOfChoices_first_word {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (h : 0 < outdegree u) :
    labelOfChoices_word b (childVertex u ⟨0, h⟩) ≥ labelOfChoices_word b u - 1 := by
  rw [labelOfChoices_child_word]
  let i : Fin (outdegree u) := ⟨0, h⟩
  have hs := (b ⟨u, h⟩).step i
  rw [show i.castSucc = 0 from rfl, (b ⟨u, h⟩).start] at hs
  change _ ≤ labelOfChoices_word b u + (b ⟨u, h⟩).value i.succ
  omega

private lemma labelOfChoices_step_word {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (i : ℕ) (hi : i + 1 < outdegree u) :
    labelOfChoices_word b (childVertex u ⟨i + 1, hi⟩) ≥
      labelOfChoices_word b (childVertex u ⟨i, by omega⟩) - 1 := by
  rw [labelOfChoices_child_word, labelOfChoices_child_word]
  let j : Fin (outdegree u) := ⟨i + 1, hi⟩
  let k : Fin (outdegree u) := ⟨i, by omega⟩
  have hs := (b ⟨u, by omega⟩).step j
  change (b ⟨u, by omega⟩).value j.succ ≥ (b ⟨u, by omega⟩).value k.succ - 1 at hs
  change labelOfChoices_word b u + (b ⟨u, by omega⟩).value j.succ ≥
    labelOfChoices_word b u + (b ⟨u, by omega⟩).value k.succ - 1
  omega

private lemma labelOfChoices_last_word {t : PlaneTree} (b : BridgeChoices t)
    (u : t.Vertex) (h : 0 < outdegree u) :
    labelOfChoices_word b (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩) =
      labelOfChoices_word b u := by
  rw [labelOfChoices_child_word]
  let i : Fin (outdegree u) := ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩
  change labelOfChoices_word b u + (b ⟨u, h⟩).value i.succ = _
  have hi : i.succ = Fin.last (outdegree u) := Fin.ext (by
    change outdegree u - 1 + 1 = outdegree u
    omega)
  rw [hi, (b ⟨u, h⟩).finish, add_zero]

private noncomputable abbrev labelledOfBridges_word {t : PlaneTree} (b : BridgeChoices t) :
    WellLabelledPlaneTree :=
  { tree := t
    label := labelOfChoices_word b
    label_root := labelOfChoices_root_word b
    label_first := labelOfChoices_first_word b
    label_step := labelOfChoices_step_word b
    label_last := labelOfChoices_last_word b }

private lemma labelBridgeAt_labelledOfBridges_word {t : PlaneTree} (b : BridgeChoices t) :
    labelBridgeAt (labelledOfBridges_word b) = b := by
  funext u
  change InternalVertex t at u
  apply labelBridge_ext_word
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (labelBridgeAt_value (labelledOfBridges_word b) u).1.trans (b u).start.symm
  · rw [(labelBridgeAt_value (labelledOfBridges_word b) u).2 i]
    change labelOfChoices_word b (childVertex u.1 i) - labelOfChoices_word b u.1 = _
    exact sub_eq_iff_eq_add.mpr ((labelOfChoices_child_word (t := t) b u.1 i).trans (add_comm _ _))

private lemma labelOfChoices_labelBridgeAt_word (L : WellLabelledPlaneTree) (u : L.tree.Vertex) :
    labelOfChoices_word (labelBridgeAt L) u = L.label u := by
  obtain ⟨a, ha⟩ := u
  induction a using List.reverseRecOn with
  | nil => rw [labelOfChoices_root_word, L.label_root]
  | append_singleton a i ih =>
    let u : L.tree.Vertex := ⟨a, ha.prefix⟩
    let j : Fin (outdegree u) := ⟨i, (isVertex_append_singleton_iff (fringe_subtree u) i).mp ha⟩
    change labelOfChoices_word (labelBridgeAt L) (childVertex u j) = L.label (childVertex u j)
    let v : InternalVertex L.tree := ⟨u, j.pos⟩
    rw [labelOfChoices_child_word, ih u.2]
    have he := (labelBridgeAt_value L v).2 j
    change L.label u + (labelBridgeAt L v).value j.succ = L.label (childVertex u j)
    rw [he]
    change L.label u + (L.label (childVertex u j) - L.label u) = _
    omega

private lemma wellLabelled_ext_word {L M : WellLabelledPlaneTree}
    (ht : L.tree = M.tree) (hl : HEq L.label M.label) : L = M := by
  cases L with
  | mk t1 l1 r1 f1 s1 la1 =>
    cases M with
    | mk t2 l2 r2 f2 s2 la2 =>
      dsimp at ht hl
      subst ht
      have hl' : l1 = l2 := eq_of_heq hl
      subst hl'
      rfl

private lemma labelledOfBridges_labelBridgeAt_word (L : WellLabelledPlaneTree) :
    labelledOfBridges_word (labelBridgeAt L) = L := by
  have ht : (labelledOfBridges_word (labelBridgeAt L)).tree = L.tree := rfl
  apply wellLabelled_ext_word (L := labelledOfBridges_word (labelBridgeAt L)) (M := L) ht
  apply heq_of_eq
  funext u
  exact labelOfChoices_labelBridgeAt_word L u

private noncomputable def labelledOfBridgesEquiv (t : PlaneTree) :
    BridgeChoices t ≃ {L : WellLabelledPlaneTree // L.tree = t} where
  toFun b := ⟨labelledOfBridges_word b, rfl⟩
  invFun L := L.2 ▸ labelBridgeAt L.1
  left_inv b := by
    dsimp
    rw [labelBridgeAt_labelledOfBridges_word]
  right_inv L := by
    rcases L with ⟨L, hL⟩
    dsimp
    cases hL
    exact Subtype.ext (labelledOfBridges_labelBridgeAt_word L)

private lemma card_BridgeChoices_product_nat (t : PlaneTree) :
    Nat.card (BridgeChoices t) = ∏ u : t.Vertex, Nat.card (LabelBridge (outdegree u)) := by
  classical
  rw [Nat.card_pi]
  let a (u : t.Vertex) := Nat.card (LabelBridge (outdegree u))
  change (∏ u : InternalVertex t, a u.1) = ∏ u : t.Vertex, a u
  calc
    _ = ∏ u ∈ Finset.univ.filter ((0 < ·) ∘ outdegree), a u := by
      symm
      exact Finset.prod_subtype _ (fun _ => by simp) _
    _ = _ := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro u _
      by_cases h : 0 < outdegree u
      · simp [h]
      · have hz : outdegree u = 0 := by omega
        simp only [Function.comp_apply, a, hz, card_labelBridge_zero_word, ite_self]

private lemma treeOfWord_outdegree {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) (j : Fin N) :
    kOfFin w (j : ℕ) =
      outdegree ((treeOfWord w).dfsEquiv ((finCongr (treeOfWord_size hw).symm) j)) := by
  let t := treeOfWord w
  let hsize : t.size = N := treeOfWord_size hw
  let e : Fin N ≃ Fin t.size := finCongr hsize.symm
  have htw : treeWord t = kOfFin w := treeOfWord_treeWord hw
  have h := treeWord_eq_outdegree (e j)
  rw [htw] at h
  simpa [e, t] using h

private noncomputable def βFinOf {N : ℕ} (w : Fin N → ℕ)
    (β : ∀ i : ℕ, LabelBridge (kOfFin w i)) : ∀ i : Fin N, LabelBridge (w i) :=
  fun i => (kOfFin_apply_lt w i.isLt) ▸ β i.1

private noncomputable def bridgeChoicesOfWord {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    (β : ∀ i : ℕ, LabelBridge (kOfFin w i)) : BridgeChoices (treeOfWord w) :=
  fun u =>
    let t := treeOfWord w
    let hsize : t.size = N := treeOfWord_size hw
    let e : Fin N ≃ Fin t.size := finCongr hsize.symm
    let j : Fin N := e.symm (t.dfsEquiv.symm u.1)
    have hout : w j = outdegree u.1 := by
      have h := treeOfWord_outdegree hw j
      have harg : e j = t.dfsEquiv.symm u.1 := by simp [j]
      rw [harg] at h
      rw [← kOfFin_apply_lt w j.isLt]
      simpa [t] using h
    hout ▸ βFinOf w β j

private lemma cast_labelBridge_proof_irrel {a b : ℕ} (h1 h2 : a = b) (x : LabelBridge a) :
    (h1 ▸ x : LabelBridge b) = h2 ▸ x := by
  rw [Subsingleton.elim h1 h2]

private lemma value_cast_labelBridge {a b : ℕ} (h : a = b) (x : LabelBridge a) (r : Fin (b + 1)) :
    (h ▸ x).value r = x.value (Fin.cast (congrArg (· + 1) h.symm) r) := by
  cases h
  rfl

private lemma w_eq_outdegree {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) {i : ℕ} (hi : i < N) :
    w ⟨i, hi⟩ = outdegree ((treeOfWord w).dfsEquiv
      ((finCongr (treeOfWord_size hw).symm) ⟨i, hi⟩)) := by
  have h := treeOfWord_outdegree hw ⟨i, hi⟩
  exact (kOfFin_apply_lt w hi).symm.trans h

private lemma bridgeChoicesOfWord_apply_internal {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    (β : ∀ i : ℕ, LabelBridge (kOfFin w i)) {i : ℕ} (hi : i < N)
    (hpos : 0 < outdegree ((treeOfWord w).dfsEquiv
      ((finCongr (treeOfWord_size hw).symm) ⟨i, hi⟩))) :
    bridgeChoicesOfWord hw β ⟨(treeOfWord w).dfsEquiv
        ((finCongr (treeOfWord_size hw).symm) ⟨i, hi⟩), hpos⟩ =
      (w_eq_outdegree hw hi) ▸ βFinOf w β ⟨i, hi⟩ := by
  let t := treeOfWord w
  let hsize : t.size = N := treeOfWord_size hw
  let e : Fin N ≃ Fin t.size := finCongr hsize.symm
  let u : t.Vertex := t.dfsEquiv (e ⟨i, hi⟩)
  set j : Fin N := e.symm (t.dfsEquiv.symm u) with hjdef
  have hj : j = ⟨i, hi⟩ := by simp [hjdef, u]
  have hcast_j : w j = outdegree u := by
    have h := treeOfWord_outdegree hw j
    have harg : e j = t.dfsEquiv.symm u := by rw [hjdef]; exact Equiv.apply_symm_apply e _
    rw [harg] at h
    rw [← kOfFin_apply_lt w j.isLt]
    simpa [t] using h
  have hdef : bridgeChoicesOfWord hw β ⟨u, hpos⟩ = hcast_j ▸ βFinOf w β j := by
    unfold bridgeChoicesOfWord
    dsimp only
  rw [hdef]
  have hgoal : ∀ (j' : Fin N), j' = ⟨i, hi⟩ → ∀ (hc : w j' = outdegree u),
      (hc ▸ βFinOf w β j' : LabelBridge (outdegree u)) =
        (w_eq_outdegree hw hi) ▸ βFinOf w β ⟨i, hi⟩ := by
    intro j' h hc
    cases h
    exact cast_labelBridge_proof_irrel _ _ _
  exact hgoal j hj hcast_j

private lemma cast_labelBridge_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : LabelBridge a) :
    (h2 ▸ (h1 ▸ x) : LabelBridge c) = (h1.trans h2) ▸ x := by
  cases h1; cases h2; rfl

private lemma cast_labelBridge_self {a : ℕ} (h : a = a) (x : LabelBridge a) : h ▸ x = x := by
  rw [Subsingleton.elim h rfl]

private lemma cast_eq_of_eq_subtype {α : Type*} {f : α → ℕ} {β : (a : α) → LabelBridge (f a)}
    {x y : α} (hxy : x = y) {n : ℕ} (hx : f x = n) (hy : f y = n) :
    (hx ▸ β x : LabelBridge n) = hy ▸ β y := by
  cases hxy
  exact cast_labelBridge_proof_irrel hx hy _

private lemma treeBridge_labelledOfBridgesWord_cast_eq {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    (β : ∀ i : ℕ, LabelBridge (kOfFin w i)) {i : ℕ} (hi : i < N) :
    ((treeOfWord_treeWord_apply hw i) ▸
        treeBridge (labelledOfBridges_word (bridgeChoicesOfWord hw β)) i : LabelBridge (kOfFin w i)) =
      β i := by
  let t := treeOfWord w
  let hsize : t.size = N := treeOfWord_size hw
  let e : Fin N ≃ Fin t.size := finCongr hsize.symm
  let L := labelledOfBridges_word (bridgeChoicesOfWord hw β)
  let u : t.Vertex := t.dfsEquiv (e ⟨i, hi⟩)
  have hLtree : L.tree = t := rfl
  by_cases hpos : 0 < outdegree u
  · have hiL : i < L.tree.size := by
      change i < t.size
      rw [hsize]
      exact hi
    have huL : L.tree.dfsEquiv ⟨i, hiL⟩ = u := by
      dsimp only [L, labelledOfBridges_word] at hiL ⊢
      dsimp only [u]
      apply congrArg t.dfsEquiv
      apply Fin.ext
      simp [e, finCongr]
    have hout_t : outdegree u = treeWord L.tree i := by
      have h := treeWord_eq_outdegree (e ⟨i, hi⟩)
      have hval : (e ⟨i, hi⟩ : ℕ) = i := by simp [e, finCongr]
      rw [hval] at h
      dsimp only [L, labelledOfBridges_word]
      exact h.symm
    let uI : InternalVertex L.tree := ⟨u, hpos⟩
    have hex : ∃ u' : InternalVertex L.tree, ∃ hi' : i < L.tree.size,
        L.tree.dfsEquiv ⟨i, hi'⟩ = u'.1 ∧ outdegree u'.1 = treeWord L.tree i :=
      ⟨uI, hiL, huL, hout_t⟩
    have hchoose : hex.choose = uI := by
      apply Subtype.ext
      obtain ⟨hi', hdfs, _⟩ := hex.choose_spec
      have hidx : (⟨i, hi'⟩ : Fin L.tree.size) = ⟨i, hiL⟩ := by
        apply Fin.ext
        rfl
      rw [← hdfs, hidx]
      exact huL
    have htb : treeBridge L i = hout_t ▸ labelBridgeAt L uI := by
      unfold treeBridge
      rw [dite_eq_left hex]
      exact cast_eq_of_eq_subtype (f := fun v : InternalVertex L.tree => outdegree v.1)
        (β := fun v : InternalVertex L.tree => labelBridgeAt L v)
        hchoose hex.choose_spec.choose_spec.2 hout_t
    rw [htb]
    have hlb : labelBridgeAt L uI = bridgeChoicesOfWord hw β uI := by
      change labelBridgeAt (labelledOfBridges_word (bridgeChoicesOfWord hw β)) uI = _
      rw [labelBridgeAt_labelledOfBridges_word]
    rw [hlb]
    have hbc : bridgeChoicesOfWord hw β uI =
        (w_eq_outdegree hw hi) ▸ βFinOf w β ⟨i, hi⟩ :=
      bridgeChoicesOfWord_apply_internal hw β hi hpos
    dsimp only [L, labelledOfBridges_word] at hout_t ⊢
    rw [hbc]
    change (treeOfWord_treeWord_apply hw i) ▸ (hout_t ▸
      ((w_eq_outdegree hw hi) ▸ βFinOf w β ⟨i, hi⟩)) = β i
    change (treeOfWord_treeWord_apply hw i) ▸ (hout_t ▸
      ((w_eq_outdegree hw hi) ▸
        ((kOfFin_apply_lt w hi) ▸ β i))) = β i
    rw [cast_labelBridge_trans, cast_labelBridge_trans, cast_labelBridge_trans]
  · have hz : outdegree u = 0 := by omega
    have hk0 : kOfFin w i = 0 := by
      rw [kOfFin_apply_lt w hi, w_eq_outdegree hw hi, hz]
    have hno : ¬ ∃ u' : InternalVertex L.tree, ∃ hi' : i < L.tree.size,
        L.tree.dfsEquiv ⟨i, hi'⟩ = u'.1 ∧ outdegree u'.1 = treeWord L.tree i := by
      rintro ⟨u', hi', _, hout'⟩
      have htw := treeWord_eq_outdegree (e ⟨i, hi⟩)
      have hval : (e ⟨i, hi⟩ : ℕ) = i := by simp [e, finCongr]
      rw [hval] at htw
      have hzero : treeWord L.tree i = 0 := by
        change treeWord t i = 0
        rw [htw, hz]
      have := u'.2
      rw [hout', hzero] at this
      omega
    have htb : treeBridge L i = LabelBridge.zero (treeWord L.tree i) := by
      unfold treeBridge
      rw [dite_eq_right hno]
    have hsub : Subsingleton (LabelBridge (kOfFin w i)) := by
      rw [hk0]
      exact labelBridge_zero_subsingleton
    exact hsub.elim _ _

private lemma cast_labelBridge_inj {a b : ℕ} (h : a = b) {x y : LabelBridge a}
    (hxy : (h ▸ x : LabelBridge b) = h ▸ y) : x = y := by
  cases h
  exact hxy

private lemma bridgeChoicesOfWord_injective {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    {β1 β2 : ∀ i : ℕ, LabelBridge (kOfFin w i)}
    (h : bridgeChoicesOfWord hw β1 = bridgeChoicesOfWord hw β2) : β1 = β2 := by
  funext i
  by_cases hi : i < N
  · let t := treeOfWord w
    let hsize : t.size = N := treeOfWord_size hw
    let e : Fin N ≃ Fin t.size := finCongr hsize.symm
    let u : t.Vertex := t.dfsEquiv (e ⟨i, hi⟩)
    by_cases hpos : 0 < outdegree u
    · let uI : InternalVertex t := ⟨u, hpos⟩
      have hb := congrFun h uI
      have h1 := bridgeChoicesOfWord_apply_internal hw β1 hi hpos
      have h2 := bridgeChoicesOfWord_apply_internal hw β2 hi hpos
      -- h1, h2 have the vertex as t.dfsEquiv (e ⟨i,hi⟩), defeq uI
      have hb' : ((w_eq_outdegree hw hi) ▸ βFinOf w β1 ⟨i, hi⟩ : LabelBridge (outdegree u)) =
          (w_eq_outdegree hw hi) ▸ βFinOf w β2 ⟨i, hi⟩ := by
        rw [← h1, ← h2]
        exact hb
      have hcancel := cast_labelBridge_inj (w_eq_outdegree hw hi) hb'
      have hcancel' := cast_labelBridge_inj (kOfFin_apply_lt w hi)
        (show ((kOfFin_apply_lt w hi) ▸ β1 i : LabelBridge (w ⟨i, hi⟩)) =
            (kOfFin_apply_lt w hi) ▸ β2 i from hcancel)
      exact hcancel'
    · have hz : outdegree u = 0 := by omega
      have hk0 : kOfFin w i = 0 := by
        rw [kOfFin_apply_lt w hi, w_eq_outdegree hw hi, hz]
      have hsub : Subsingleton (LabelBridge (kOfFin w i)) := by
        rw [hk0]
        exact labelBridge_zero_subsingleton
      exact hsub.elim _ _
  · have hk0 : kOfFin w i = 0 := kOfFin_apply_ge w (Nat.le_of_not_lt hi)
    have hsub : Subsingleton (LabelBridge (kOfFin w i)) := by
      rw [hk0]
      exact labelBridge_zero_subsingleton
    exact hsub.elim _ _

private lemma wordWalk_eq_of_agree_lt {k1 k2 : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, k1 i = k2 i) {b : ℕ} (hb : b ≤ N) :
    wordWalk k1 b = wordWalk k2 b := by
  unfold wordWalk
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [h i (lt_of_lt_of_le hi hb)]

private lemma wordInf_eq_of_agree_lt {k1 k2 : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, k1 i = k2 i) {a b : ℕ} (hb : b ≤ N) :
    wordInf k1 a b = wordInf k2 a b := by
  apply le_antisymm
  · apply Finset.le_inf' (Finset.insert_nonempty _ _) (wordWalk k2)
    intro j hj
    have hjb : j ≤ b := by
      rcases Finset.mem_insert.mp hj with rfl | hjI
      · exact le_rfl
      · exact (Finset.mem_Icc.mp hjI).2
    calc
      wordInf k1 a b ≤ wordWalk k1 j := Finset.inf'_le (wordWalk k1) hj
      _ = wordWalk k2 j := wordWalk_eq_of_agree_lt h (le_trans hjb hb)
  · apply Finset.le_inf' (Finset.insert_nonempty _ _) (wordWalk k1)
    intro j hj
    have hjb : j ≤ b := by
      rcases Finset.mem_insert.mp hj with rfl | hjI
      · exact le_rfl
      · exact (Finset.mem_Icc.mp hjI).2
    calc
      wordInf k2 a b ≤ wordWalk k2 j := Finset.inf'_le (wordWalk k2) hj
      _ = wordWalk k1 j := (wordWalk_eq_of_agree_lt h (le_trans hjb hb)).symm

private lemma wordResidual_eq_of_agree_lt {k1 k2 : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, k1 i = k2 i) {i b : ℕ} (hb : b ≤ N) :
    wordResidual k1 i b = wordResidual k2 i b := by
  unfold wordResidual
  split_ifs with hib
  · have hinf := wordInf_eq_of_agree_lt h (a := i + 1) (b := b) hb
    have hwalk : wordWalk k1 i = wordWalk k2 i :=
      wordWalk_eq_of_agree_lt h (le_trans (Nat.le_of_lt hib) hb)
    rw [hinf, hwalk]
  · rfl

private lemma wordLabel_treeBridge_eq {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    (β : ∀ i : ℕ, LabelBridge (kOfFin w i)) (b : ℕ) (hb : b < N) :
    wordLabel (treeWord (treeOfWord w))
        (treeBridge (labelledOfBridges_word (bridgeChoicesOfWord hw β))) b =
      wordLabel (kOfFin w) β b := by
  unfold wordLabel
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hiN : i < N := lt_trans hi hb
  have hres : wordResidual (treeWord (treeOfWord w)) i b =
      wordResidual (kOfFin w) i b :=
    wordResidual_eq_of_agree_lt (fun j _ => treeOfWord_treeWord_apply hw j) (Nat.le_of_lt hb)
  have hcast := treeBridge_labelledOfBridgesWord_cast_eq hw β hiN
  let r2 : Fin (kOfFin w i + 1) :=
    ⟨kOfFin w i - wordResidual (kOfFin w) i b, by omega⟩
  have hval := congrArg (fun x : LabelBridge (kOfFin w i) => x.value r2) hcast
  rw [value_cast_labelBridge] at hval
  rw [← hval]
  congr 1
  apply Fin.ext
  simp [hres, r2, treeOfWord_treeWord_apply hw i]

private lemma label_labelledOfBridgesWord {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    (β : ∀ i : ℕ, LabelBridge (kOfFin w i)) (j : Fin N) :
    (labelledOfBridges_word (bridgeChoicesOfWord hw β)).label
      ((labelledOfBridges_word (bridgeChoicesOfWord hw β)).tree.dfsEquiv
        (finCongr (treeOfWord_size hw).symm j)) =
      wordLabel (kOfFin w) β j := by
  let L := labelledOfBridges_word (bridgeChoicesOfWord hw β)
  let b : Fin (treeOfWord w).size := finCongr (treeOfWord_size hw).symm j
  have hlab := label_eq_wordLabel L b
  have hbval : (b : ℕ) = (j : ℕ) := by simp [b]
  calc
    (labelledOfBridges_word (bridgeChoicesOfWord hw β)).label
        ((labelledOfBridges_word (bridgeChoicesOfWord hw β)).tree.dfsEquiv
          (finCongr (treeOfWord_size hw).symm j))
        = L.label (L.tree.dfsEquiv b) := rfl
    _ = wordLabel (treeWord L.tree) (treeBridge L) (b : ℕ) := hlab
    _ = wordLabel (kOfFin w) β (j : ℕ) := by
          rw [hbval]
          exact wordLabel_treeBridge_eq hw β j j.isLt

private lemma wordLabelN_injective {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) :
    Function.Injective fun β : ∀ i : ℕ, LabelBridge (kOfFin w i) =>
      fun j : Fin N => wordLabel (kOfFin w) β j := by
  intro β1 β2 h
  let L1 := labelledOfBridges_word (bridgeChoicesOfWord hw β1)
  let L2 := labelledOfBridges_word (bridgeChoicesOfWord hw β2)
  have hlab_eq : ∀ j : Fin N,
      L1.label ((treeOfWord w).dfsEquiv ((finCongr (treeOfWord_size hw).symm) j)) =
      L2.label ((treeOfWord w).dfsEquiv ((finCongr (treeOfWord_size hw).symm) j)) := by
    intro j
    have h1 := label_labelledOfBridgesWord hw β1 j
    have h2 := label_labelledOfBridgesWord hw β2 j
    have h1' : L1.label ((treeOfWord w).dfsEquiv ((finCongr (treeOfWord_size hw).symm) j)) =
        wordLabel (kOfFin w) β1 j := by
      simpa [L1, labelledOfBridges_word] using h1
    have h2' : L2.label ((treeOfWord w).dfsEquiv ((finCongr (treeOfWord_size hw).symm) j)) =
        wordLabel (kOfFin w) β2 j := by
      simpa [L2, labelledOfBridges_word] using h2
    rw [h1', h2']
    exact congrFun h j
  have hL_eq : L1 = L2 := by
    have ht : L1.tree = L2.tree := rfl
    apply wellLabelled_ext_word ht
    apply heq_of_eq
    funext u
    let s : Fin N := finCongr (treeOfWord_size hw) ((treeOfWord w).dfsEquiv.symm u)
    have hs : (finCongr (treeOfWord_size hw).symm) s = (treeOfWord w).dfsEquiv.symm u := by
      simp [s]
    have hu : (treeOfWord w).dfsEquiv ((finCongr (treeOfWord_size hw).symm) s) = u := by
      rw [hs]
      exact (treeOfWord w).dfsEquiv.apply_symm_apply u
    dsimp only [L1, L2, labelledOfBridges_word]
    rw [← hu]
    exact hlab_eq s
  have hb_eq : bridgeChoicesOfWord hw β1 = bridgeChoicesOfWord hw β2 := by
    have hlb1 : labelBridgeAt L1 = bridgeChoicesOfWord hw β1 := by
      change labelBridgeAt (labelledOfBridges_word (bridgeChoicesOfWord hw β1)) = _
      rw [labelBridgeAt_labelledOfBridges_word]
    have hlb2 : labelBridgeAt L2 = bridgeChoicesOfWord hw β2 := by
      change labelBridgeAt (labelledOfBridges_word (bridgeChoicesOfWord hw β2)) = _
      rw [labelBridgeAt_labelledOfBridges_word]
    have hheq : HEq (labelBridgeAt L1) (labelBridgeAt L2) := hL_eq ▸ HEq.rfl
    exact hlb1.symm.trans ((eq_of_heq hheq).trans hlb2)
  exact bridgeChoicesOfWord_injective hw hb_eq

private def wordLabelN {N : ℕ} (w : Fin N → ℕ)
    (β : ∀ i : ℕ, LabelBridge (kOfFin w i)) : Fin N → ℤ :=
  fun j => wordLabel (kOfFin w) β j

private noncomputable def labelLawN (N : ℕ) (k : ℕ → ℕ) : Measure (Fin N → ℤ) :=
  (labelLaw k).map fun ℓ : ℕ → ℤ => fun j : Fin N => ℓ j

private lemma measurable_resFin (N : ℕ) :
    Measurable fun ℓ : ℕ → ℤ => fun j : Fin N => ℓ j := by
  apply measurable_pi_iff.mpr
  intro j
  exact measurable_pi_apply (j : ℕ)

private lemma labelLawN_apply_singleton {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) (v : Fin N → ℤ) :
    labelLawN N (kOfFin w) {v} =
      if h : ∃ β : ∀ i : ℕ, LabelBridge (kOfFin w i), wordLabelN w β = v
      then (Measure.infinitePi fun i => (uniformOn univ : Measure (LabelBridge (kOfFin w i)))) {h.choose}
      else 0 := by
  let k := kOfFin w
  have hmeas1 : Measurable fun β : ∀ i : ℕ, LabelBridge (k i) => fun b : ℕ => wordLabel k β b :=
    measurable_wordLabel k
  have hpre : ∀ v : Fin N → ℤ,
      (fun ℓ : ℕ → ℤ => fun j : Fin N => ℓ j) ⁻¹' {v} =
        {ℓ : ℕ → ℤ | ∀ j : Fin N, ℓ j = v j} := by
    intro v; ext ℓ; simp [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
  unfold labelLawN
  rw [Measure.map_apply (measurable_resFin N) (measurableSet_singleton v), hpre]
  have hmeasSet : MeasurableSet {ℓ : ℕ → ℤ | ∀ j : Fin N, ℓ j = v j} := by
    have hmem : {ℓ : ℕ → ℤ | ∀ j : Fin N, ℓ j = v j} =
        ⋂ j : Fin N, (fun ℓ : ℕ → ℤ => ℓ (j : ℕ)) ⁻¹' {v j} := by
      ext ℓ
      simp
    rw [hmem]
    exact MeasurableSet.iInter (fun j =>
      (measurable_pi_apply (j : ℕ)) (measurableSet_singleton (v j)))
  unfold labelLaw
  rw [Measure.map_apply hmeas1 hmeasSet]
  have hset : (fun β : ∀ i : ℕ, LabelBridge (k i) => fun b : ℕ => wordLabel k β b) ⁻¹'
      {ℓ : ℕ → ℤ | ∀ j : Fin N, ℓ j = v j} =
      {β : ∀ i : ℕ, LabelBridge (k i) | wordLabelN w β = v} := by
    ext β
    simp [wordLabelN, k, funext_iff]
  rw [hset]
  by_cases h : ∃ β : ∀ i : ℕ, LabelBridge (k i), wordLabelN w β = v
  · rw [dite_eq_left h]
    have huniq : ∀ β, wordLabelN w β = v → β = h.choose := by
      intro β hβ
      exact wordLabelN_injective hw (hβ.trans h.choose_spec.symm)
    have hsing : {β : ∀ i : ℕ, LabelBridge (k i) | wordLabelN w β = v} = {h.choose} := by
      ext β
      change wordLabelN w β = v ↔ β = h.choose
      constructor
      · intro hβ; exact huniq β hβ
      · intro hβ; rw [hβ]; exact h.choose_spec
    rw [hsing]
  · rw [dite_eq_right h]
    have hempty : {β : ∀ i : ℕ, LabelBridge (k i) | wordLabelN w β = v} = ∅ := by
      ext β
      change wordLabelN w β = v ↔ False
      exact ⟨fun hβ => h ⟨β, hβ⟩, fun hf => hf.elim⟩
    rw [hempty, measure_empty]

private lemma labelLawN_apply_eq_infinitePi {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    {β : ∀ i : ℕ, LabelBridge (kOfFin w i)} {v : Fin N → ℤ}
    (hv : wordLabelN w β = v) :
    labelLawN N (kOfFin w) {v} =
      (Measure.infinitePi fun i => (uniformOn univ : Measure (LabelBridge (kOfFin w i)))) {β} := by
  rw [labelLawN_apply_singleton hw v]
  have h : ∃ β' : ∀ i : ℕ, LabelBridge (kOfFin w i), wordLabelN w β' = v := ⟨β, hv⟩
  rw [dite_eq_left h]
  have hβeq : h.choose = β := wordLabelN_injective hw (h.choose_spec.trans hv.symm)
  rw [hβeq]

private lemma labelLawN_apply_eq_zero {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    {v : Fin N → ℤ}
    (hv : ¬ ∃ β : ∀ i : ℕ, LabelBridge (kOfFin w i), wordLabelN w β = v) :
    labelLawN N (kOfFin w) {v} = 0 := by
  rw [labelLawN_apply_singleton hw v, dite_eq_right hv]

private lemma fintype_card_labelBridge_zero_word : Fintype.card (LabelBridge 0) = 1 := by
  rw [← Nat.card_eq_fintype_card]
  exact card_labelBridge_zero_word

private lemma uniformOn_univ_singleton {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (a : α) :
    (uniformOn (univ : Set α)) {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniformOn_univ, Measure.count_singleton]
  simp

private lemma infinitePi_labelBridge_singleton {N : ℕ} (w : Fin N → ℕ)
    (β : ∀ i : ℕ, LabelBridge (kOfFin w i)) :
    (Measure.infinitePi fun i => (uniformOn univ : Measure (LabelBridge (kOfFin w i)))) {β} =
      ∏ i : Fin N, (Fintype.card (LabelBridge (w i)) : ℝ≥0∞)⁻¹ := by
  rw [Measure.infinitePi_singleton]
  have hterm : ∀ i : ℕ, (uniformOn (univ : Set (LabelBridge (kOfFin w i)))) {β i} =
      (Fintype.card (LabelBridge (kOfFin w i)) : ℝ≥0∞)⁻¹ := fun i =>
    uniformOn_univ_singleton (β i)
  simp_rw [hterm]
  have htail : ∀ i ∉ (Finset.range N : Finset ℕ),
      (Fintype.card (LabelBridge (kOfFin w i)) : ℝ≥0∞)⁻¹ = 1 := by
    intro i hi
    have hiN : N ≤ i := by simpa [Finset.mem_range] using hi
    have hk : kOfFin w i = 0 := kOfFin_apply_ge w hiN
    rw [hk, fintype_card_labelBridge_zero_word, Nat.cast_one, inv_one]
  rw [tprod_eq_prod htail]
  let f : ℕ → ℝ≥0∞ := fun i => if h : i < N then
    (Fintype.card (LabelBridge (w ⟨i, h⟩)) : ℝ≥0∞)⁻¹ else 1
  have hR : (∏ i : Fin N, (Fintype.card (LabelBridge (w i)) : ℝ≥0∞)⁻¹) =
      ∏ i : Fin N, f i := by
    apply Finset.prod_congr rfl
    intro i _
    simp [f, i.isLt]
  rw [hR, Fin.prod_univ_eq_prod_range f N]
  apply Finset.prod_congr rfl
  intro i hi
  have hiN : i < N := Finset.mem_range.mp hi
  simp [f, hiN, kOfFin_apply_lt w hiN]

private lemma infinitePi_labelBridge_singleton_ne_zero {N : ℕ} (w : Fin N → ℕ)
    (β : ∀ i : ℕ, LabelBridge (kOfFin w i)) :
    (Measure.infinitePi fun i => (uniformOn univ : Measure (LabelBridge (kOfFin w i)))) {β} ≠ 0 := by
  rw [infinitePi_labelBridge_singleton]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hnetop : (Fintype.card (LabelBridge (w i)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact ENNReal.inv_ne_zero.mpr hnetop

private lemma prod_labelBridge_card_eq_of_multiset {N : ℕ} {w w' : Fin N → ℕ}
    (h : (Finset.univ.val.map w) = (Finset.univ.val.map w')) :
    (∏ i : Fin N, (Fintype.card (LabelBridge (w i)) : ℝ≥0∞)⁻¹) =
      ∏ i : Fin N, (Fintype.card (LabelBridge (w' i)) : ℝ≥0∞)⁻¹ := by
  let f : ℕ → ℝ≥0∞ := fun d => (Fintype.card (LabelBridge d) : ℝ≥0∞)⁻¹
  have h1 : (∏ i : Fin N, f (w i)) = ((Finset.univ.val.map w).map f).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have h2 : (∏ i : Fin N, f (w' i)) = ((Finset.univ.val.map w').map f).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  change (∏ i : Fin N, f (w i)) = ∏ i : Fin N, f (w' i)
  rw [h1, h2, h]

private lemma card_fiber_eq_count {α : Type*} [Fintype α] (a : α → ℕ) (k : ℕ) :
    Fintype.card {i : α // a i = k} = Multiset.count k (Finset.univ.val.map a) := by
  classical
  rw [Fintype.card_subtype]
  have hval : (Finset.univ.filter fun i : α => a i = k).val =
      (Finset.univ.val).filter (fun i : α => a i = k) :=
    Finset.filter_val (fun i : α => a i = k) Finset.univ
  rw [← Finset.card_val, hval, Multiset.count_map]
  congr 1
  apply Multiset.filter_congr
  intro i _
  exact eq_comm

private lemma multiset_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℕ) :
    (Finset.univ.val.map fun a : α => f (e a)) = (Finset.univ.val.map f) := by
  classical
  apply Multiset.ext.mpr
  intro k
  rw [← card_fiber_eq_count (fun a : α => f (e a)) k, ← card_fiber_eq_count f k]
  apply Fintype.card_congr
  exact
    { toFun := fun i => ⟨e i.1, i.2⟩
      invFun := fun j => ⟨e.symm j.1, by simpa using j.2⟩
      left_inv := fun _ => Subtype.ext (by simp)
      right_inv := fun _ => Subtype.ext (by simp) }

private lemma exists_arrFin_eq_of_multiset_eq {N : ℕ} {x u : Fin N → ℕ}
    (h : (Finset.univ.val.map x) = (Finset.univ.val.map u)) :
    ∃ p : Equiv.Perm (Fin N), arrFin x p = u := by
  classical
  have hcard (k : ℕ) :
      Fintype.card {i : Fin N // x i = k} = Fintype.card {i : Fin N // u i = k} := by
    rw [card_fiber_eq_count x k, card_fiber_eq_count u k, h]
  let e (k : ℕ) : {i : Fin N // x i = k} ≃ {i : Fin N // u i = k} :=
    Fintype.equivOfCardEq (hcard k)
  let eSigma : (Σ k : ℕ, {i : Fin N // x i = k}) ≃ (Σ k : ℕ, {i : Fin N // u i = k}) :=
    Equiv.sigmaCongrRight e
  let ex : (Σ k : ℕ, {i : Fin N // x i = k}) ≃ Fin N := Equiv.sigmaFiberEquiv x
  let eu : (Σ k : ℕ, {i : Fin N // u i = k}) ≃ Fin N := Equiv.sigmaFiberEquiv u
  let σ : Equiv.Perm (Fin N) := ex.symm.trans (eSigma.trans eu)
  have hσ : ∀ i : Fin N, u (σ i) = x i := by
    intro i
    have h := (e (x i) ⟨i, rfl⟩).2
    simpa [σ, eSigma, ex, eu, Equiv.sigmaFiberEquiv] using h
  refine ⟨σ.symm, ?_⟩
  funext i
  have h := hσ (σ.symm i)
  simpa [arrFin] using h.symm

private lemma arrFiber_card_eq_of_perm {N : ℕ} {x u v : Fin N → ℕ}
    (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, u (σ i) = v i) :
    Nat.card {p : Equiv.Perm (Fin N) | arrFin x p = u} =
      Nat.card {p : Equiv.Perm (Fin N) | arrFin x p = v} := by
  classical
  apply Nat.card_congr
  exact
    { toFun := fun p => ⟨p.1 * σ, by
        funext i
        have hp := congrFun p.2 (σ i)
        simp only [arrFin] at hp ⊢
        rw [Equiv.Perm.mul_apply, hp, hσ i]⟩
      invFun := fun p => ⟨p.1 * σ⁻¹, by
        funext i
        have hp := congrFun p.2 (σ⁻¹ i)
        have hback : v (σ⁻¹ i) = u i := by
          have := hσ (σ⁻¹ i)
          simpa using this.symm
        simp only [arrFin] at hp ⊢
        rw [Equiv.Perm.mul_apply, hp, hback]⟩
      left_inv := fun p => Subtype.ext (by simp [mul_assoc])
      right_inv := fun p => Subtype.ext (by simp [mul_assoc]) }

private lemma arrFiber_card_eq_of_multiset {N : ℕ} {x u v : Fin N → ℕ}
    (hu : (Finset.univ.val.map u) = (Finset.univ.val.map x))
    (hv : (Finset.univ.val.map v) = (Finset.univ.val.map x)) :
    Nat.card {p : Equiv.Perm (Fin N) | arrFin x p = u} =
      Nat.card {p : Equiv.Perm (Fin N) | arrFin x p = v} := by
  obtain ⟨p0, hp0⟩ := exists_arrFin_eq_of_multiset_eq hu.symm
  obtain ⟨p1, hp1⟩ := exists_arrFin_eq_of_multiset_eq hv.symm
  let σ : Equiv.Perm (Fin N) := p0.symm * p1
  apply arrFiber_card_eq_of_perm σ
  intro i
  have h0 := congrFun hp0 (p0.symm (p1 i))
  have h1 := congrFun hp1 i
  calc
    u (σ i) = x (p1 i) := by
      rw [show σ i = p0.symm (p1 i) from rfl]
      simpa [arrFin, Equiv.symm_apply_apply] using h0.symm
    _ = v i := h1

private lemma multiset_map_comp_equiv {N : ℕ} (w : Fin N → ℕ) (e : Equiv.Perm (Fin N)) :
    (Finset.univ.val.map fun i => w (e i)) = (Finset.univ.val.map w) :=
  multiset_map_equiv e w

private lemma rotate_mem_bridgeWords_word {N : ℕ} {xs : List ℤ} (hx : xs ∈ bridgeWords N)
    (i : ℕ) : xs.rotate i ∈ bridgeWords N := by
  obtain ⟨hlen, hge, hsum⟩ := hx
  exact ⟨by simp [hlen], fun a ha => hge a (List.mem_rotate.mp ha),
    by rw [(List.rotate_perm xs i).sum_eq]; exact hsum⟩

private lemma stepsOfFin_mem_bridgeWords_of_excursion {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) : stepsOfFin w ∈ bridgeWords N :=
  ⟨by simp [stepsOfFin], hw.1, hw.2.1⟩

private def rotW {N : ℕ} (w : Fin N → ℕ) (j : Fin N) : Fin N → ℕ :=
  fun i => w ((finRotate N ^ (j : ℕ)) i)

private lemma stepsOfFin_rotW {N : ℕ} (w : Fin N → ℕ) (j : Fin N) :
    stepsOfFin (rotW w j) = (stepsOfFin w).rotate (j : ℕ) := by
  rw [rotate_stepsOfFin]
  rfl

private lemma finRotate_pow_N_eq_one (N : ℕ) : finRotate N ^ N = 1 := by
  ext i
  simp only [Equiv.Perm.one_apply]
  rw [finRotate_pow_val_word]
  simp [Nat.mod_eq_of_lt i.isLt]

private lemma eq_of_mod_eq_of_le {a b N : ℕ} (_hN : 0 < N)
    (ha1 : 1 ≤ a) (ha2 : a ≤ N) (hb1 : 1 ≤ b) (hb2 : b ≤ N)
    (h : a % N = b % N) : a = b := by
  by_cases ha : a = N <;> by_cases hb : b = N
  · omega
  · have hblt : b < N := lt_of_le_of_ne hb2 hb
    rw [ha, Nat.mod_self, Nat.mod_eq_of_lt hblt] at h
    omega
  · have halt : a < N := lt_of_le_of_ne ha2 ha
    rw [hb, Nat.mod_self, Nat.mod_eq_of_lt halt] at h
    omega
  · have halt : a < N := lt_of_le_of_ne ha2 ha
    have hblt : b < N := lt_of_le_of_ne hb2 hb
    rw [Nat.mod_eq_of_lt halt, Nat.mod_eq_of_lt hblt] at h
    exact h

private lemma add_mod_sub_eq {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    m + (N - m) % N = N := by
  by_cases h : m = N
  · simp [h]
  · have hlt : m < N := lt_of_le_of_ne hmN h
    have hsub_lt : N - m < N := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    omega

private lemma vervaatIndex_spec_word (x : List ℤ) (hx : 0 < x.length) :
    1 ≤ vervaatIndex x ∧ vervaatIndex x ≤ x.length ∧
      ∀ j, 1 ≤ j → j ≤ x.length → (x.take (vervaatIndex x)).sum ≤ (x.take j).sum := by
  classical
  apply Nat.sInf_mem (s := {i | 1 ≤ i ∧ i ≤ x.length ∧
    ∀ j, 1 ≤ j → j ≤ x.length → (x.take i).sum ≤ (x.take j).sum})
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 x.length)
    (fun j => (x.take j).sum) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
  exact ⟨i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2,
    fun j hj hj' => hmin j (Finset.mem_Icc.mpr ⟨hj, hj'⟩)⟩

private lemma vervaatIndex_treeExcursion {N : ℕ} {xs : List ℤ}
    (hN : 0 < N) (hlen : xs.length = N) (hexc : IsTreeExcursion xs) :
    vervaatIndex xs = N := by
  have hlenpos : 0 < xs.length := by rw [hlen]; exact hN
  obtain ⟨h1, hleN, hmin⟩ := vervaatIndex_spec_word xs hlenpos
  have htakeN : (xs.take N).sum = -1 := by rw [← hlen, List.take_length, hexc.2.1]
  have hle : (xs.take (vervaatIndex xs)).sum ≤ -1 := by
    simpa [htakeN] using hmin N (by omega) (by omega)
  by_contra hne
  have hlt : vervaatIndex xs < N := lt_of_le_of_ne (by simpa [hlen] using hleN) hne
  have hnonneg : 0 ≤ (xs.take (vervaatIndex xs)).sum := hexc.2.2 _ (by omega)
  omega

private lemma vervaatIndex_rotW {N : ℕ} (hN : 0 < N) {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) (j : Fin N) :
    vervaatIndex (stepsOfFin (rotW w j)) = if (j : ℕ) = 0 then N else N - (j : ℕ) := by
  let xs := stepsOfFin (rotW w j)
  have hxs_len : xs.length = N := by simp [xs, stepsOfFin]
  have hxs_bw : xs ∈ bridgeWords N := by
    rw [show xs = (stepsOfFin w).rotate (j : ℕ) from stepsOfFin_rotW w j]
    exact rotate_mem_bridgeWords_word (stepsOfFin_mem_bridgeWords_of_excursion hw) _
  let m := if (j : ℕ) = 0 then N else N - (j : ℕ)
  have hm1 : 1 ≤ m := by
    dsimp [m]
    split_ifs with hj
    · omega
    · have hjlt : (j : ℕ) < N := j.isLt
      omega
  have hmN : m ≤ N := by
    dsimp [m]
    split_ifs with hj
    · omega
    · have hjlt : (j : ℕ) < N := j.isLt
      omega
  have hrot_m : xs.rotate m = stepsOfFin w := by
    rw [show xs = (stepsOfFin w).rotate (j : ℕ) from stepsOfFin_rotW w j]
    rw [List.rotate_rotate]
    have hsum : (j : ℕ) + m = N := by
      dsimp [m]
      split_ifs with hj
      · omega
      · have hjlt : (j : ℕ) < N := j.isLt
        omega
    rw [hsum]
    simpa [stepsOfFin] using List.rotate_length (stepsOfFin w)
  have hrot_m_exc : IsTreeExcursion (xs.rotate m) := by rw [hrot_m]; exact hw
  have hv_spec := vervaatIndex_spec_word xs (by rw [hxs_len]; exact hN)
  have hv1 : 1 ≤ vervaatIndex xs := hv_spec.1
  have hvN : vervaatIndex xs ≤ N := by simpa [hxs_len] using hv_spec.2.1
  have hv_exc : IsTreeExcursion (xs.rotate (vervaatIndex xs)) :=
    isTreeExcursion_rotate_vervaatIndex hxs_bw
  let r1 := vervaatIndex xs % N
  let r2 := m % N
  have hr1 : r1 < N := Nat.mod_lt _ hN
  have hr2 : r2 < N := Nat.mod_lt _ hN
  have hexc1 : IsTreeExcursion (xs.rotate r1) := by
    have h := hv_exc
    rw [← List.rotate_mod xs (vervaatIndex xs)] at h
    simpa [r1, hxs_len] using h
  have hexc2 : IsTreeExcursion (xs.rotate r2) := by
    rw [show r2 = m % xs.length by simp [r2, hxs_len], List.rotate_mod]
    exact hrot_m_exc
  have hrmod : r1 = r2 :=
    (exists_unique_rotate_isTreeExcursion hxs_bw).unique ⟨hr1, hexc1⟩ ⟨hr2, hexc2⟩
  have hvm : vervaatIndex xs = m :=
    eq_of_mod_eq_of_le hN hv1 hvN hm1 hmN hrmod
  simpa [m] using hvm

private lemma rotFin_eq_arrFin_mul {N : ℕ} (x : Fin N → ℕ) (p : Equiv.Perm (Fin N)) :
    rotFin x p = arrFin x (p * finRotate N ^ minIndex x p) := by
  funext i
  simp [rotFin, arrFin, rotatePerm, Equiv.Perm.mul_apply]

private noncomputable def rotFiberEquivSigma {N : ℕ} (hN : 0 < N) (x : Fin N → ℕ)
    {w : Fin N → ℕ} (hw : IsTreeExcursion (stepsOfFin w)) :
    {p : Equiv.Perm (Fin N) | rotFin x p = w} ≃
      Σ j : Fin N, {p : Equiv.Perm (Fin N) | arrFin x p = rotW w j} where
  toFun p :=
    let m := minIndex x p.1
    let j : Fin N := ⟨(N - m) % N, Nat.mod_lt _ hN⟩
    ⟨j, ⟨p.1, by
      have hlen : (stepsOfFin (arrFin x p.1)).length = N := by simp [stepsOfFin]
      have hspec := vervaatIndex_spec_word (stepsOfFin (arrFin x p.1)) (by rw [hlen]; exact hN)
      have hm_def : m = vervaatIndex (stepsOfFin (arrFin x p.1)) := by
        simp [m, minIndex, stepsOfFin, arrFin]
      have hm1 : 1 ≤ m := by rw [hm_def]; exact hspec.1
      have hmN : m ≤ N := by rw [hm_def]; simpa [hlen] using hspec.2.1
      have hmj : m + (j : ℕ) = N := add_mod_sub_eq hm1 hmN
      have hpw : arrFin x (p.1 * finRotate N ^ m) = w := by
        rw [← rotFin_eq_arrFin_mul]; exact p.2
      funext i
      have hwi := congrFun hpw ((finRotate N ^ (j : ℕ)) i)
      have hrot : (finRotate N ^ m) ((finRotate N ^ (j : ℕ)) i) = i := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, hmj, finRotate_pow_N_eq_one]
        rfl
      calc
        arrFin x p.1 i = w ((finRotate N ^ (j : ℕ)) i) := by
          rw [← hwi]
          simp only [arrFin, Equiv.Perm.mul_apply, hrot]
        _ = rotW w j i := rfl
    ⟩⟩
  invFun q :=
    let j := q.1
    let p := q.2.1
    ⟨p, by
      have hpw : arrFin x p = rotW w j := q.2.2
      have hm : minIndex x p = if (j : ℕ) = 0 then N else N - (j : ℕ) := by
        change vervaatIndex (stepsOfFin (arrFin x p)) = _
        rw [hpw]
        exact vervaatIndex_rotW hN hw j
      have hmj : (j : ℕ) + minIndex x p = N := by
        rw [hm]
        split_ifs with hj
        · omega
        · have hjlt : (j : ℕ) < N := j.isLt
          omega
      funext i
      rw [rotFin_eq_arrFin_mul]
      calc
        arrFin x (p * finRotate N ^ minIndex x p) i
            = arrFin x p ((finRotate N ^ minIndex x p) i) := rfl
        _ = rotW w j ((finRotate N ^ minIndex x p) i) := by rw [hpw]
        _ = w i := by
          have hrot' : (finRotate N ^ (j : ℕ)) ((finRotate N ^ minIndex x p) i) = i := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, hmj, finRotate_pow_N_eq_one]
            rfl
          simp [rotW, hrot']
    ⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv q := by
    rcases q with ⟨j, ⟨p, hp'⟩⟩
    dsimp only
    have hm : minIndex x p = if (j : ℕ) = 0 then N else N - (j : ℕ) := by
      change vervaatIndex (stepsOfFin (arrFin x p)) = _
      rw [hp']
      exact vervaatIndex_rotW hN hw j
    have hmj : (j : ℕ) + minIndex x p = N := by
      rw [hm]
      split_ifs with hj
      · omega
      · have hjlt : (j : ℕ) < N := j.isLt
        omega
    have hjval : (N - minIndex x p) % N = (j : ℕ) := by
      have hsub : N - minIndex x p = (j : ℕ) := by omega
      rw [hsub, Nat.mod_eq_of_lt j.isLt]
    have hj_eq : (⟨(N - minIndex x p) % N, Nat.mod_lt _ hN⟩ : Fin N) = j := by
      apply Fin.ext
      exact hjval
    apply Sigma.ext hj_eq
    exact (Subtype.heq_iff_coe_eq
      (p := fun q : Equiv.Perm (Fin N) =>
        arrFin x q = rotW w (⟨(N - minIndex x p) % N, Nat.mod_lt _ hN⟩ : Fin N))
      (q := fun q : Equiv.Perm (Fin N) => arrFin x q = rotW w j)
      (fun q => by rw [hj_eq])).mpr rfl

private lemma rotFin_fiber_card_eq {N : ℕ} (hN : 0 < N) {x w w' : Fin N → ℕ}
    (hxw : (Finset.univ.val.map w) = (Finset.univ.val.map x))
    (hxw' : (Finset.univ.val.map w') = (Finset.univ.val.map x))
    (hw : IsTreeExcursion (stepsOfFin w)) (hw' : IsTreeExcursion (stepsOfFin w')) :
    Nat.card {p : Equiv.Perm (Fin N) | rotFin x p = w} =
      Nat.card {p : Equiv.Perm (Fin N) | rotFin x p = w'} := by
  classical
  calc
    Nat.card {p : Equiv.Perm (Fin N) | rotFin x p = w}
        = Nat.card (Σ j : Fin N, {p : Equiv.Perm (Fin N) | arrFin x p = rotW w j}) :=
          Nat.card_congr (rotFiberEquivSigma hN x hw)
    _ = ∑ j : Fin N, Nat.card {p : Equiv.Perm (Fin N) | arrFin x p = rotW w j} := by
          rw [Nat.card_sigma]
    _ = ∑ j : Fin N, Nat.card {p : Equiv.Perm (Fin N) | arrFin x p = rotW w' j} := by
          apply Finset.sum_congr rfl
          intro j _
          apply arrFiber_card_eq_of_multiset
          · change (Finset.univ.val.map (fun i => w ((finRotate N ^ (j : ℕ)) i))) =
              (Finset.univ.val.map x)
            rw [multiset_map_comp_equiv w (finRotate N ^ (j : ℕ)), hxw]
          · change (Finset.univ.val.map (fun i => w' ((finRotate N ^ (j : ℕ)) i))) =
              (Finset.univ.val.map x)
            rw [multiset_map_comp_equiv w' (finRotate N ^ (j : ℕ)), hxw']
    _ = Nat.card (Σ j : Fin N, {p : Equiv.Perm (Fin N) | arrFin x p = rotW w' j}) := by
          rw [Nat.card_sigma]
    _ = Nat.card {p : Equiv.Perm (Fin N) | rotFin x p = w'} :=
          (Nat.card_congr (rotFiberEquivSigma hN x hw')).symm

private lemma cast_labelBridge_symm_cancel {a b : ℕ} (h : a = b) (x : LabelBridge a) :
    (h.symm ▸ (h ▸ x : LabelBridge b) : LabelBridge a) = x := by
  cases h; rfl

private lemma cast_labelBridge_cancel_symm {a b : ℕ} (h : a = b) (x : LabelBridge b) :
    (h ▸ (h.symm ▸ x : LabelBridge a) : LabelBridge b) = x := by
  cases h; rfl

private noncomputable def piLabelBridgeTo {N : ℕ} (w : Fin N → ℕ)
    (β : ∀ i : ℕ, LabelBridge (kOfFin w i)) : ∀ i : Fin N, LabelBridge (w i) :=
  fun i => (kOfFin_apply_lt w i.isLt) ▸ β i.1

private noncomputable def piLabelBridgeInv {N : ℕ} (w : Fin N → ℕ)
    (γ : ∀ i : Fin N, LabelBridge (w i)) : ∀ i : ℕ, LabelBridge (kOfFin w i) :=
  fun i => by
    classical
    exact if h : i < N then (kOfFin_apply_lt w h).symm ▸ γ ⟨i, h⟩
      else LabelBridge.zero (kOfFin w i)

private noncomputable def piLabelBridgeEquiv {N : ℕ} (w : Fin N → ℕ) :
    (∀ i : ℕ, LabelBridge (kOfFin w i)) ≃ (∀ i : Fin N, LabelBridge (w i)) where
  toFun := piLabelBridgeTo w
  invFun := piLabelBridgeInv w
  left_inv β := by
    funext i
    by_cases h : i < N
    · simp only [piLabelBridgeTo, piLabelBridgeInv, h, dite_true]
      exact cast_labelBridge_symm_cancel (kOfFin_apply_lt w h) (β i)
    · simp only [piLabelBridgeInv, h, dite_false]
      have hk0 : kOfFin w i = 0 := kOfFin_apply_ge w (Nat.le_of_not_lt h)
      have hsub : Subsingleton (LabelBridge (kOfFin w i)) := by
        rw [hk0]
        exact labelBridge_zero_subsingleton
      exact hsub.elim _ _
  right_inv γ := by
    funext i
    simp only [piLabelBridgeTo, piLabelBridgeInv, i.isLt, dite_true]
    have hcast := cast_labelBridge_cancel_symm (kOfFin_apply_lt w i.isLt) (γ i)
    simpa using hcast

private lemma natCard_piLabelBridge_eq {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) :
    Nat.card (∀ i : ℕ, LabelBridge (kOfFin w i)) =
      Nat.card (BridgeChoices (treeOfWord w)) := by
  let t := treeOfWord w
  let hsize : t.size = N := treeOfWord_size hw
  let e : Fin N ≃ Fin t.size := finCongr hsize.symm
  calc
    Nat.card (∀ i : ℕ, LabelBridge (kOfFin w i))
        = Nat.card (∀ i : Fin N, LabelBridge (w i)) :=
          Nat.card_congr (piLabelBridgeEquiv w)
    _ = ∏ i : Fin N, Nat.card (LabelBridge (w i)) := Nat.card_pi
    _ = ∏ u : t.Vertex, Nat.card (LabelBridge (outdegree u)) := by
          apply Fintype.prod_equiv (e.trans t.dfsEquiv)
          intro i
          have hout : w i = outdegree (t.dfsEquiv (e i)) := by
            have h := treeOfWord_outdegree hw i
            exact (kOfFin_apply_lt w i.isLt).symm.trans h
          change Nat.card (LabelBridge (w i)) = Nat.card (LabelBridge (outdegree (t.dfsEquiv (e i))))
          rw [hout]
    _ = Nat.card (BridgeChoices t) := (card_BridgeChoices_product_nat t).symm

private lemma bridgeChoicesOfWord_surjective {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) :
    Function.Surjective (bridgeChoicesOfWord hw) := by
  classical
  let _ : Fintype (∀ i : ℕ, LabelBridge (kOfFin w i)) :=
    Fintype.ofEquiv (∀ i : Fin N, LabelBridge (w i)) (piLabelBridgeEquiv w).symm
  have hcardNat := natCard_piLabelBridge_eq hw
  have hcard : Fintype.card (∀ i : ℕ, LabelBridge (kOfFin w i)) =
      Fintype.card (BridgeChoices (treeOfWord w)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardNat]
  have hinj : Function.Injective (bridgeChoicesOfWord hw) := by
    intro β1 β2 h
    exact bridgeChoicesOfWord_injective hw h
  by_contra hns
  have hlt := Fintype.card_lt_of_injective_not_surjective
    (bridgeChoicesOfWord hw) hinj hns
  omega

private def degreeMultiset {N : ℕ} (w : Fin N → ℕ) : Multiset ℕ :=
  ((Finset.univ.val.map w).filter (fun d => 0 < d)).map (fun d => 2 * d)

private def treeDegWord {N : ℕ} (t : PlaneTree) (_hsize : t.size = N) : Fin N → ℕ :=
  fun i => treeWord t i

private lemma kOfFin_treeDegWord {N : ℕ} {t : PlaneTree} (hsize : t.size = N) :
    kOfFin (treeDegWord t hsize) = treeWord t := by
  funext i
  by_cases hi : i < N
  · rw [kOfFin_apply_lt _ hi, treeDegWord]
  · have hge : t.degrees.length ≤ i := by
      rw [PlaneTree.length_degrees]
      have hN : N ≤ i := Nat.le_of_not_lt hi
      omega
    rw [kOfFin_apply_ge _ (Nat.le_of_not_lt hi), treeWord, List.getD_eq_default (l := t.degrees) (d := 0) hge]

private lemma multiset_map_positive {α : Type*} [Fintype α] (f : α → ℕ) :
    (Finset.univ.val.map (fun u : {a : α // 0 < f a} => f u.1)) =
      (Finset.univ.val.map f).filter (fun d => 0 < d) := by
  classical
  change (Finset.univ.val.map (Subtype.restrict (fun a : α => 0 < f a) f)) =
    (Finset.univ.val.map f).filter (fun d => 0 < d)
  rw [Finset.univ_val_map_subtype_restrict f (fun a => 0 < f a)]
  have hval : (Finset.univ.filter fun a : α => 0 < f a).val =
      Finset.univ.val.filter (fun a : α => 0 < f a) :=
    Finset.filter_val (fun a : α => 0 < f a) Finset.univ
  rw [hval, Multiset.filter_map]
  congr 1

private lemma multiset_treeWord_eq_outdegrees {N : ℕ} {t : PlaneTree} (hsize : t.size = N) :
    (Finset.univ.val.map (fun i : Fin N => treeWord t i)) =
      (Finset.univ.val.map (fun u : t.Vertex => outdegree u)) := by
  let e : Fin N ≃ t.Vertex := (finCongr hsize.symm).trans t.dfsEquiv
  have h := multiset_map_equiv e (fun u : t.Vertex => outdegree u)
  rw [← h]
  apply Multiset.map_congr rfl
  intro i _
  have := treeWord_eq_outdegree (finCongr hsize.symm i)
  simpa [e] using this

private lemma degreeMultiset_treeDegWord {N : ℕ} {t : PlaneTree} (hsize : t.size = N) :
    degreeMultiset (treeDegWord t hsize) =
      Finset.univ.val.map (fun u : InternalVertex t => 2 * outdegree u.1) := by
  calc
    degreeMultiset (treeDegWord t hsize)
        = ((Finset.univ.val.map (fun u : t.Vertex => outdegree u)).filter
            (fun d => 0 < d)).map (fun d => 2 * d) := by
          unfold degreeMultiset
          rw [show (Finset.univ.val.map (treeDegWord t hsize)) =
              (Finset.univ.val.map (fun i : Fin N => treeWord t i)) from rfl,
            multiset_treeWord_eq_outdegrees hsize]
    _ = (Finset.univ.val.map (fun u : InternalVertex t => outdegree u.1)).map
          (fun d => 2 * d) := by
          rw [← multiset_map_positive (fun u : t.Vertex => outdegree u)]
    _ = Finset.univ.val.map (fun u : InternalVertex t => 2 * outdegree u.1) := by
          rw [Multiset.map_map]
          rfl

private lemma orientedVertexCount_pos {n : ℕ} (m : PointedMap n) : 1 ≤ orientedVertexCount m := by
  classical
  obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective m
  rw [show m = OrientedRootedPointedBipartiteMap.ofRaw R from hR.symm, orientedVertexCount_ofRaw]
  exact Nat.card_pos_iff.mpr ⟨⟨R.point⟩, inferInstance⟩

private noncomputable def pointedCellOfMap {n : ℕ} (m : PointedMap n) :
    OrientedPointedMapCell (n + 1) (orientedVertexCount m - 1) :=
  ⟨m, by
    have hpos : 1 ≤ orientedVertexCount m := orientedVertexCount_pos m
    omega⟩

private lemma faceDegrees_even_pos {n : ℕ} (hn : 1 ≤ n) (m : PointedMap n) {k : ℕ}
    (hk : k ∈ faceDegrees m) : Even k ∧ 0 < k := by
  classical
  let hN : 2 ≤ n + 1 := Nat.succ_le_succ hn
  let M := pointedCellOfMap m
  let T := bdgjsTree hN M
  let ε := bdgjsSign hN M
  have hMT : bdgjsMap hN T ε = M := bdgjsMap_bdgjsTree hN M
  obtain ⟨R, hR0⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective m
  have hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hN T ε).1 := by
    rw [hR0]
    exact (congrArg Subtype.val hMT).symm
  obtain ⟨e, f, v, hsource, hdegree, rest⟩ := bdgjs_geometry hN T ε R hR
  have hfd : faceDegrees m = rawFaceDegrees R := by
    rw [← hR0]
    simp [faceDegrees]
  rw [hfd] at hk
  unfold rawFaceDegrees at hk
  rw [Multiset.mem_map] at hk
  obtain ⟨face, _, hface⟩ := hk
  obtain ⟨u, rfl⟩ := f.surjective face
  rw [← hface, hdegree u]
  exact ⟨even_two_mul _, by have := u.2; omega⟩

private lemma degreeMultiset_codingRow {n : ℕ} (hn : 1 ≤ n) (m : PointedMap n) :
    degreeMultiset (codingRow m) = faceDegrees m := by
  have hrow := codingRow_multiset m
  have hpos (k : ℕ) (hk : k ∈ faceDegrees m) : 0 < k := (faceDegrees_even_pos hn m hk).2
  have heven (k : ℕ) (hk : k ∈ faceDegrees m) : Even k := (faceDegrees_even_pos hn m hk).1
  unfold degreeMultiset
  have hrep : (Multiset.replicate (n + 1 - (faceDegrees m).card) (0 : ℕ)).filter (fun d => 0 < d) = 0 := by
    clear hrow hpos heven
    -- prove by induction
    have : ∀ c : ℕ, (Multiset.replicate c (0 : ℕ)).filter (fun d => 0 < d) = 0 := by
      intro c
      induction c with
      | zero => simp
      | succ c ih =>
          rw [Multiset.replicate_succ, Multiset.filter_cons]
          simp [ih]
    exact this _
  rw [hrow, Multiset.filter_add, hrep, Multiset.map_add]
  have hfilt : ((faceDegrees m).map (fun k => k / 2)).filter (fun d => 0 < d) =
      (faceDegrees m).map (fun k => k / 2) := by
    apply Multiset.filter_eq_self.mpr
    intro d hd
    rw [Multiset.mem_map] at hd
    obtain ⟨k, hk, rfl⟩ := hd
    obtain ⟨a, rfl⟩ := heven k hk
    have ha : 0 < a := by have := hpos (a + a) hk; omega
    have hdiv : (a + a) / 2 = a := by
      have h2 : a + a = 2 * a := by omega
      rw [h2, Nat.mul_div_cancel_left a (by norm_num)]
    rw [hdiv]
    exact ha
  rw [hfilt]
  simp only [Multiset.map_map, Function.comp_def, Multiset.map_zero, add_zero]
  rw [← Multiset.map_id (faceDegrees m), Multiset.map_map]
  apply Multiset.map_congr rfl
  intro k hk
  obtain ⟨a, rfl⟩ := heven k hk
  have hdiv : (a + a) / 2 = a := by
    have h2 : a + a = 2 * a := by omega
    rw [h2, Nat.mul_div_cancel_left a (by norm_num)]
  change 2 * ((a + a) / 2) = a + a
  rw [hdiv]
  omega

private lemma faceDegrees_bdgjsMap {N K : ℕ} (hN : 2 ≤ N)
    (T : LabelledMobileCell N K) (ε : Bool) :
    faceDegrees (bdgjsMap hN T ε).1 =
      degreeMultiset (treeDegWord T.1.tree T.2.1) := by
  classical
  let M := bdgjsMap hN T ε
  obtain ⟨R, hR0⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective M.1
  have hR : OrientedRootedPointedBipartiteMap.ofRaw R = M.1 := hR0
  obtain ⟨e, f, v, hsource, hdegree, rest⟩ := bdgjs_geometry hN T ε R hR
  have hfd : faceDegrees M.1 = rawFaceDegrees R := by
    rw [← hR0]
    simp [faceDegrees]
  have hraw : rawFaceDegrees R =
      Finset.univ.val.map (fun u : InternalVertex T.1.tree => 2 * outdegree u.1) := by
    have hreindex : rawFaceDegrees R =
        Finset.univ.val.map (fun u : InternalVertex T.1.tree => faceDegree (f u)) := by
      unfold rawFaceDegrees
      exact (multiset_map_equiv f (fun x : OrbitClass (facePerm R.rotation) => faceDegree x)).symm
    rw [hreindex]
    apply Multiset.map_congr rfl
    intro u _
    exact hdegree u
  have htree := degreeMultiset_treeDegWord T.2.1
  rw [hfd, hraw, ← htree]

private lemma orientedVertexCount_add_faceDegrees_card {n : ℕ} (m : PointedMap n) :
    orientedVertexCount m + (faceDegrees m).card = n + 2 := by
  classical
  obtain ⟨R, hR⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective m
  rw [show m = OrientedRootedPointedBipartiteMap.ofRaw R from hR.symm,
    orientedVertexCount_ofRaw]
  have hface : (faceDegrees (OrientedRootedPointedBipartiteMap.ofRaw R)).card =
      Nat.card (OrbitClass (facePerm R.rotation)) := by
    rw [show faceDegrees (OrientedRootedPointedBipartiteMap.ofRaw R) = rawFaceDegrees R from by
      simp [faceDegrees]]
    unfold rawFaceDegrees
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [hface]
  have hg := R.rotation.genus_zero
  simpa [facePerm] using hg

private abbrev WordState (N : ℕ) :=
  (((Fin N → ℕ) × Equiv.Perm (Fin N)) × (Fin N → ℤ)) × Bool

private abbrev FullState (N : ℕ) :=
  (((Fin N → ℕ) × Equiv.Perm (Fin N)) × (ℕ → ℤ)) × Bool

private def resState {N : ℕ} (w : FullState N) : WordState N :=
  ((w.1.1, fun j : Fin N => w.1.2 j), w.2)

private def IsWellLabelled (t : PlaneTree) (lab : t.Vertex → ℤ) : Prop :=
  lab ⟨[], isVertex_nil t⟩ = 0 ∧
  (∀ (u : t.Vertex) (h : 0 < outdegree u), lab (childVertex u ⟨0, h⟩) ≥ lab u - 1) ∧
  (∀ (u : t.Vertex) (i : ℕ) (hi : i + 1 < outdegree u),
      lab (childVertex u ⟨i + 1, hi⟩) ≥ lab (childVertex u ⟨i, by omega⟩) - 1) ∧
  (∀ (u : t.Vertex) (h : 0 < outdegree u),
      lab (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩) = lab u)

private def toWellLabelled (t : PlaneTree) (lab : t.Vertex → ℤ) (hl : IsWellLabelled t lab) :
    WellLabelledPlaneTree where
  tree := t
  label := lab
  label_root := hl.1
  label_first := hl.2.1
  label_step := hl.2.2.1
  label_last := hl.2.2.2

private noncomputable def starTree (N : ℕ) : PlaneTree :=
  PlaneTree.node (List.replicate (N - 1) PlaneTree.leaf)

private lemma starTree_size {N : ℕ} (hN : 2 ≤ N) : (starTree N).size = N := by
  unfold starTree
  rw [PlaneTree.size_node]
  have hmap : (List.replicate (N - 1) PlaneTree.leaf).map PlaneTree.size =
      List.replicate (N - 1) 1 := by
    rw [List.map_replicate]
    rfl
  rw [hmap, List.sum_replicate]
  simp
  omega

private lemma starTree_isWellLabelled (N : ℕ) :
    IsWellLabelled (starTree N) (fun _ => 0) := by
  unfold IsWellLabelled
  simp

private noncomputable def mapOfCell {N K : ℕ} (hN : 2 ≤ N) (T : LabelledMobileCell N K)
    (ε : Bool) : PointedMap (N - 1) :=
  (bdgjsMap hN T ε).1

private noncomputable def defaultMap {N : ℕ} (hN : 2 ≤ N) : PointedMap (N - 1) :=
  let L : WellLabelledPlaneTree :=
    toWellLabelled (starTree N) (fun _ => 0) (starTree_isWellLabelled N)
  have hsize : L.tree.size = N := starTree_size hN
  let T : LabelledMobileCell N (L.tree.degreeCount 0) := ⟨L, hsize, rfl⟩
  mapOfCell hN T true

private noncomputable def thetaCore {N : ℕ} (hN : 2 ≤ N) (state : WordState N) :
    PointedMap (N - 1) :=
  let x := state.1.1.1
  let p := state.1.1.2
  let v := state.1.2
  let ε := state.2
  let w := rotFin x p
  if hw : IsTreeExcursion (stepsOfFin w) then
    let t := treeOfWord w
    let hsize : t.size = N := treeOfWord_size hw
    let lab : t.Vertex → ℤ := fun u => v (finCongr hsize (t.dfsEquiv.symm u))
    if hl : IsWellLabelled t lab then
      let L : WellLabelledPlaneTree := toWellLabelled t lab hl
      let K := t.degreeCount 0
      let T : LabelledMobileCell N K := ⟨L, hsize, rfl⟩
      mapOfCell hN T ε
    else defaultMap hN
  else defaultMap hN

private lemma labFromWord_eq_label {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    (β : ∀ i : ℕ, LabelBridge (kOfFin w i)) (u : (treeOfWord w).Vertex) :
    wordLabelN w β (finCongr (treeOfWord_size hw) ((treeOfWord w).dfsEquiv.symm u)) =
      (labelledOfBridges_word (bridgeChoicesOfWord hw β)).label u := by
  let t := treeOfWord w
  let hsize : t.size = N := treeOfWord_size hw
  let j : Fin N := finCongr hsize (t.dfsEquiv.symm u)
  have h := label_labelledOfBridgesWord hw β j
  have hj : t.dfsEquiv ((finCongr hsize.symm) j) = u := by
    dsimp [j]
    rw [show (finCongr hsize.symm) (finCongr hsize (t.dfsEquiv.symm u)) = t.dfsEquiv.symm u from by
      simp]
    exact t.dfsEquiv.apply_symm_apply u
  have h' : (labelledOfBridges_word (bridgeChoicesOfWord hw β)).label u = wordLabelN w β j := by
    rw [← hj]
    simpa [t, labelledOfBridges_word, wordLabelN] using h
  change wordLabelN w β j = (labelledOfBridges_word (bridgeChoicesOfWord hw β)).label u
  exact h'.symm

private lemma measurableSet_resFin_singleton (N : ℕ) (v : Fin N → ℤ) :
    MeasurableSet {ℓ : ℕ → ℤ | ∀ j : Fin N, ℓ j = v j} := by
  have hmem : {ℓ : ℕ → ℤ | ∀ j : Fin N, ℓ j = v j} =
      ⋂ j : Fin N, (fun ℓ : ℕ → ℤ => ℓ (j : ℕ)) ⁻¹' {v j} := by
    ext ℓ
    simp
  rw [hmem]
  exact MeasurableSet.iInter (fun j =>
    (measurable_pi_apply (j : ℕ)) (measurableSet_singleton (v j)))

private lemma measurable_resState (N : ℕ) :
    Measurable (resState : FullState N → WordState N) := by
  apply Measurable.prodMk
  · apply Measurable.prodMk
    · exact measurable_fst.comp measurable_fst
    · exact (measurable_resFin N).comp (measurable_snd.comp measurable_fst)
  · exact measurable_snd

private lemma measurable_thetaCore {N : ℕ} (hN : 2 ≤ N) :
    Measurable (thetaCore hN : WordState N → PointedMap (N - 1)) :=
  Measurable.of_discrete

private lemma eta_singleton_formula {n : ℕ} (μ : Measure (PointedMap n))
    (x : Fin (n + 1) → ℕ) (p : Equiv.Perm (Fin (n + 1)))
    (v : Fin (n + 1) → ℤ) (ε : Bool) :
    (((labelledWordLaw (μ.map codingRow) minIndex).prod
        (uniformOn (univ : Set Bool))).map
      (resState : FullState (n + 1) → WordState (n + 1)))
      {(((x, p), v), ε)} =
      (μ.map codingRow) {x} *
        (uniformOn (univ : Set (Equiv.Perm (Fin (n + 1))))) {p} *
        (uniformOn (univ : Set Bool)) {ε} *
        labelLawN (n + 1) (kOfFin (rotFin x p)) {v} := by
  classical
  let N := n + 1
  let ν : Measure (Fin N → ℕ) := μ.map codingRow
  let P : Measure (Equiv.Perm (Fin N)) := uniformOn univ
  let B : Measure Bool := uniformOn univ
  let T_v : Set (ℕ → ℤ) := {ℓ | ∀ j : Fin N, ℓ j = v j}
  have hTv : MeasurableSet T_v := measurableSet_resFin_singleton N v
  have hstate : MeasurableSet ({(((x, p), v), ε)} : Set (WordState N)) :=
    measurableSet_singleton _
  rw [Measure.map_apply (measurable_resState N) hstate]
  have hpre : (resState : FullState N → WordState N) ⁻¹' {(((x, p), v), ε)} =
      (({((x, p))} : Set ((Fin N → ℕ) × Equiv.Perm (Fin N))) ×ˢ T_v) ×ˢ {ε} := by
    ext w
    rcases w with ⟨⟨⟨x', p'⟩, ℓ⟩, ε'⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, resState, T_v,
      Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, fun j => congrFun h.1.2 j⟩, h.2⟩
    · rintro ⟨⟨⟨hx, hp⟩, hv⟩, hε⟩
      exact ⟨⟨⟨hx, hp⟩, funext hv⟩, hε⟩
  rw [hpre]
  change ((labelledWordLaw ν minIndex).prod B)
      ((({((x, p))} : Set ((Fin N → ℕ) × Equiv.Perm (Fin N))) ×ˢ T_v) ×ˢ {ε}) = _
  rw [Measure.prod_prod]
  have hcomp : (labelledWordLaw ν minIndex) ({((x, p))} ×ˢ T_v) =
      labelKernel minIndex (x, p) T_v * (arrangedLaw ν) {((x, p))} := by
    unfold labelledWordLaw
    rw [Measure.compProd_apply_prod (measurableSet_singleton (x, p)) hTv]
    exact lintegral_singleton _ _
  rw [hcomp]
  have harr : (arrangedLaw ν) {((x, p))} = ν {x} * P {p} := by
    unfold arrangedLaw
    rw [show ({((x, p))} : Set ((Fin N → ℕ) × Equiv.Perm (Fin N))) = {x} ×ˢ {p} from by
      ext ⟨a, b⟩
      simp [Prod.mk.injEq]]
    rw [Measure.prod_prod]
  have hker : labelKernel minIndex (x, p) T_v =
      labelLawN N (kOfFin (rotFin x p)) {v} := by
    have hTvEq : T_v = (fun ℓ : ℕ → ℤ => fun j : Fin N => ℓ j) ⁻¹' {v} := by
      ext ℓ
      simp [T_v, funext_iff]
    have h1 : labelKernel minIndex (x, p) T_v =
        labelLaw (rotatedWord minIndex (x, p)) T_v := rfl
    rw [h1, hTvEq]
    unfold labelLawN
    rw [Measure.map_apply (measurable_resFin N) (measurableSet_singleton v),
      rotatedWord_eq_kOfFin]
  rw [harr, hker]
  ac_rfl

private lemma codingRow_eq_of_faceDegrees_eq {n : ℕ} {m m' : PointedMap n}
    (h : faceDegrees m = faceDegrees m') : codingRow m = codingRow m' := by
  have hcs : codingSteps m = codingSteps m' := by
    unfold codingSteps
    rw [h]
  unfold codingRow
  rw [hcs]

private lemma card_filter_positive_eq {N : ℕ} (u : Fin N → ℕ) :
    ((Finset.univ.val.map u).filter (fun d => 0 < d)).card =
      Fintype.card {i : Fin N // 0 < u i} := by
  rw [Multiset.filter_map (p := fun d => 0 < d) (f := u) (s := Finset.univ.val), Multiset.card_map]
  rw [Fintype.card_subtype]
  rfl

private lemma multiset_eq_of_degreeMultiset_eq {N : ℕ} {u v : Fin N → ℕ}
    (h : degreeMultiset u = degreeMultiset v) :
    (Finset.univ.val.map u) = (Finset.univ.val.map v) := by
  classical
  have hpos : (Finset.univ.val.map u).filter (fun d => 0 < d) =
      (Finset.univ.val.map v).filter (fun d => 0 < d) := by
    apply Multiset.map_injective (f := fun d : ℕ => 2 * d) (by intro a b hab; dsimp only at hab; omega)
    unfold degreeMultiset at h
    simpa [Multiset.map_map, Function.comp_def] using h
  apply Multiset.ext.mpr
  intro k
  by_cases hk : k = 0
  · subst hk
    have hzu : Multiset.count 0 (Finset.univ.val.map u) =
        N - ((Finset.univ.val.map u).filter (fun d => 0 < d)).card := by
      rw [← card_fiber_eq_count u 0, card_filter_positive_eq u]
      have hcompl := Fintype.card_subtype_compl (fun i : Fin N => 0 < u i)
      rw [Fintype.card_fin] at hcompl
      have heq : Fintype.card {i : Fin N // u i = 0} =
          Fintype.card {i : Fin N // ¬ 0 < u i} := by
        apply Fintype.card_congr
        exact Equiv.subtypeEquivRight (fun i => by omega)
      rw [heq, hcompl]
    have hzv : Multiset.count 0 (Finset.univ.val.map v) =
        N - ((Finset.univ.val.map v).filter (fun d => 0 < d)).card := by
      rw [← card_fiber_eq_count v 0, card_filter_positive_eq v]
      have hcompl := Fintype.card_subtype_compl (fun i : Fin N => 0 < v i)
      rw [Fintype.card_fin] at hcompl
      have heq : Fintype.card {i : Fin N // v i = 0} =
          Fintype.card {i : Fin N // ¬ 0 < v i} := by
        apply Fintype.card_congr
        exact Equiv.subtypeEquivRight (fun i => by omega)
      rw [heq, hcompl]
    rw [hzu, hzv, hpos]
  · have hposk : 0 < k := Nat.pos_of_ne_zero hk
    have hu : Multiset.count k (Finset.univ.val.map u) =
        Multiset.count k ((Finset.univ.val.map u).filter (fun d => 0 < d)) := by
      rw [Multiset.count_filter]
      simp [hposk]
    have hv : Multiset.count k (Finset.univ.val.map v) =
        Multiset.count k ((Finset.univ.val.map v).filter (fun d => 0 < d)) := by
      rw [Multiset.count_filter]
      simp [hposk]
    rw [hu, hv, hpos]

private lemma exists_rotFin_eq {N : ℕ} (hN : 0 < N) {X w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    (hmult : (Finset.univ.val.map w) = (Finset.univ.val.map X)) :
    ∃ p : Equiv.Perm (Fin N), rotFin X p = w := by
  obtain ⟨p, hp⟩ := exists_arrFin_eq_of_multiset_eq hmult.symm
  refine ⟨p, ?_⟩
  have hmin : minIndex X p = N := by
    have hsteps : stepsOfFin (arrFin X p) = stepsOfFin w := by rw [hp]
    change vervaatIndex (stepsOfFin (arrFin X p)) = N
    rw [hsteps]
    exact vervaatIndex_treeExcursion hN (by simp [stepsOfFin]) hw
  rw [rotFin_eq_arrFin_mul, hmin, finRotate_pow_N_eq_one, mul_one]
  exact hp

private lemma thetaCore_labelOfWord {N : ℕ} (hN : 2 ≤ N) {x : Fin N → ℕ}
    {p : Equiv.Perm (Fin N)} (hw : IsTreeExcursion (stepsOfFin (rotFin x p)))
    (β : ∀ i : ℕ, LabelBridge (kOfFin (rotFin x p) i)) (ε : Bool) :
    thetaCore hN ((((x, p), wordLabelN (rotFin x p) β), ε) : WordState N) =
      mapOfCell hN
        (⟨labelledOfBridges_word (bridgeChoicesOfWord hw β),
            treeOfWord_size hw, rfl⟩ :
          LabelledMobileCell N ((treeOfWord (rotFin x p)).degreeCount 0)) ε := by
  let w := rotFin x p
  let t := treeOfWord w
  let hsize : t.size = N := treeOfWord_size hw
  let v := wordLabelN w β
  let L := labelledOfBridges_word (bridgeChoicesOfWord hw β)
  let lab : t.Vertex → ℤ := fun u => v (finCongr hsize (t.dfsEquiv.symm u))
  have hlab_eq : lab = L.label := by
    funext u
    exact labFromWord_eq_label hw β u
  have hlβ : IsWellLabelled t L.label :=
    ⟨L.label_root, L.label_first, L.label_step, L.label_last⟩
  have hl : IsWellLabelled t lab := by
    rw [hlab_eq]
    exact hlβ
  have hL : toWellLabelled t lab hl = L := by
    apply wellLabelled_ext_word (L := toWellLabelled t lab hl) (M := L) (ht := rfl)
    apply heq_of_eq
    exact hlab_eq
  unfold thetaCore
  dsimp only [w, v, lab, t, L] at hl hL ⊢
  rw [dite_eq_left hw]
  rw [dite_eq_left hl]
  have hcell : (⟨toWellLabelled (treeOfWord (rotFin x p))
        (fun u => wordLabelN (rotFin x p) β ((finCongr hsize) ((treeOfWord (rotFin x p)).dfsEquiv.symm u))) hl,
      treeOfWord_size hw, rfl⟩ : LabelledMobileCell N ((treeOfWord (rotFin x p)).degreeCount 0)) =
      ⟨labelledOfBridges_word (bridgeChoicesOfWord hw β), treeOfWord_size hw, rfl⟩ := by
    apply Subtype.ext
    exact hL
  rw [hcell]

private noncomputable def Theta {N : ℕ} (hN : 2 ≤ N) (w : FullState N) : PointedMap (N - 1) :=
  thetaCore hN (resState w)

private lemma measurable_Theta {N : ℕ} (hN : 2 ≤ N) : Measurable (Theta hN) :=
  (measurable_thetaCore hN).comp (measurable_resState N)

private lemma ne_zero_of_mul_ne_zero_left {a b : ℝ≥0∞} (h : a * b ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, zero_mul])

private lemma ne_zero_of_mul_ne_zero_right {a b : ℝ≥0∞} (h : a * b ≠ 0) : b ≠ 0 :=
  fun h0 => h (by rw [h0, mul_zero])

private lemma ae_singleton_ne_zero {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (ρ : Measure α) :
    ∀ᵐ a ∂ρ, ρ {a} ≠ 0 := by
  rw [ae_iff]
  let S : Set α := {a | ρ {a} = 0}
  have hseteq : {a : α | ¬ρ {a} ≠ 0} = S := by
    ext a
    simp [S]
  rw [hseteq]
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  have hgoal : ρ S = 0 := by
    conv_lhs => rw [← Measure.sum_smul_dirac ρ]
    rw [Measure.sum_apply _ hS]
    apply ENNReal.tsum_eq_zero.mpr
    intro a
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    by_cases ha : a ∈ S
    · have hz : ρ {a} = 0 := ha
      simp [hz]
    · simp [ha]
  exact hgoal

private lemma measure_map_singleton_countable {α β : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    (ρ : Measure α) {f : α → β} (hf : Measurable f) (b : β) :
    (ρ.map f) {b} = ∑' a : α, if f a = b then ρ {a} else 0 := by
  rw [Measure.map_apply hf (measurableSet_singleton b)]
  have hS : MeasurableSet (f ⁻¹' {b}) := (measurableSet_singleton b).preimage hf
  calc
    ρ (f ⁻¹' {b}) = ∫⁻ a : α, (f ⁻¹' {b}).indicator (fun _ => (1 : ℝ≥0∞)) a ∂ρ := by
      rw [lintegral_indicator hS]
      simp
    _ = ∑' a : α, (f ⁻¹' {b}).indicator (fun _ => (1 : ℝ≥0∞)) a * ρ {a} :=
          lintegral_countable' _
    _ = ∑' a : α, if f a = b then ρ {a} else 0 := by
          apply tsum_congr
          intro a
          by_cases h : f a = b <;> simp [h]

private lemma measure_eq_sum_singleton_fintype {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ : Measure α) (S : Set α) :
    μ S = ∑ a : α, if a ∈ S then μ {a} else 0 := by
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  conv_lhs => rw [← Measure.sum_smul_dirac μ]
  rw [Measure.sum_apply _ hS, tsum_fintype]
  apply Finset.sum_congr rfl
  intro a _
  rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  by_cases ha : a ∈ S <;> simp [ha]

private lemma bdgjsTree_val_eq_of_val_eq {N K K' : ℕ} (hN : 2 ≤ N)
    (M : OrientedPointedMapCell N K) (M' : OrientedPointedMapCell N K')
    (hval : M.1 = M'.1) :
    (bdgjsTree hN M).1 = (bdgjsTree hN M').1 := by
  have hK : K = K' := by
    have h1 := M.2
    have h2 := M'.2
    have hv := congrArg orientedVertexCount hval
    omega
  cases hK
  have hM : M = M' := Subtype.ext hval
  rw [hM]

private lemma bdgjsSign_eq_of_val_eq {N K K' : ℕ} (hN : 2 ≤ N)
    (M : OrientedPointedMapCell N K) (M' : OrientedPointedMapCell N K')
    (hval : M.1 = M'.1) :
    bdgjsSign hN M = bdgjsSign hN M' := by
  have hK : K = K' := by
    have h1 := M.2
    have h2 := M'.2
    have hv := congrArg orientedVertexCount hval
    omega
  cases hK
  have hM : M = M' := Subtype.ext hval
  rw [hM]

private lemma stepsOfFin_treeDegWord {N : ℕ} {t : PlaneTree} (hsize : t.size = N) :
    stepsOfFin (treeDegWord t hsize) = t.increments := by
  have hdeg : t.degrees = List.ofFn (treeDegWord t hsize) := by
    apply List.ext_getElem
    · simp [hsize]
    · intro i hi hi'
      have hi2 : i < t.degrees.length := by simpa [hsize] using hi'
      rw [List.getElem_ofFn]
      dsimp only [treeDegWord]
      unfold treeWord
      rw [List.getD_eq_getElem t.degrees 0 hi2]
  unfold stepsOfFin PlaneTree.increments
  rw [hdeg, List.map_ofFn]
  rfl

private lemma isTreeExcursion_treeDegWord {N : ℕ} {t : PlaneTree} (hsize : t.size = N) :
    IsTreeExcursion (stepsOfFin (treeDegWord t hsize)) := by
  rw [stepsOfFin_treeDegWord hsize]
  exact PlaneTree.isTreeExcursion_increments t

private lemma treeOfWord_treeDegWord {N : ℕ} {t : PlaneTree} (hsize : t.size = N) :
    treeOfWord (treeDegWord t hsize) = t := by
  have hw := isTreeExcursion_treeDegWord hsize
  have hinc : (treeOfWord (treeDegWord t hsize)).increments = t.increments := by
    rw [treeOfWord_increments hw, stepsOfFin_treeDegWord hsize]
  have hz := ofIncrements?_increments (treeOfWord (treeDegWord t hsize))
  rw [hinc] at hz
  rw [show ofIncrements? t.increments = some t from PlaneTree.ofIncrements?_increments t] at hz
  exact (Option.some.inj hz).symm

private lemma treeDegWord_treeOfWord {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) :
    treeDegWord (treeOfWord w) (treeOfWord_size hw) = w := by
  funext i
  change treeWord (treeOfWord w) i = w i
  rw [treeOfWord_treeWord_apply hw i, kOfFin_apply_lt w i.isLt]

private lemma degreeMultiset_congr_multiset {N : ℕ} {u v : Fin N → ℕ}
    (h : (Finset.univ.val.map u) = (Finset.univ.val.map v)) :
    degreeMultiset u = degreeMultiset v := by
  unfold degreeMultiset
  rw [h]

private lemma multiset_rotFin {N : ℕ} (x : Fin N → ℕ) (p : Equiv.Perm (Fin N)) :
    (Finset.univ.val.map (rotFin x p)) = (Finset.univ.val.map x) := by
  change (Finset.univ.val.map (fun i : Fin N => x ((p * finRotate N ^ minIndex x p) i))) =
    (Finset.univ.val.map x)
  exact multiset_map_equiv (p * finRotate N ^ minIndex x p) x

private noncomputable def cellTree {n : ℕ} (hN : 2 ≤ n + 1) (M : PointedMap n) :
    LabelledMobileCell (n + 1) (orientedVertexCount M - 1) :=
  bdgjsTree hN (pointedCellOfMap M)

private noncomputable def cellSign {n : ℕ} (hN : 2 ≤ n + 1) (M : PointedMap n) : Bool :=
  bdgjsSign hN (pointedCellOfMap M)

private noncomputable def cellWord {n : ℕ} (hN : 2 ≤ n + 1) (M : PointedMap n) :
    Fin (n + 1) → ℕ :=
  treeDegWord (cellTree hN M).1.tree (cellTree hN M).2.1

private noncomputable def cellLabels {n : ℕ} (hN : 2 ≤ n + 1) (M : PointedMap n) :
    Fin (n + 1) → ℤ :=
  fun j => (cellTree hN M).1.label
    ((cellTree hN M).1.tree.dfsEquiv ((finCongr (cellTree hN M).2.1.symm) j))

private lemma cellMap_eq {n : ℕ} (hN : 2 ≤ n + 1) (M : PointedMap n) :
    mapOfCell hN (cellTree hN M) (cellSign hN M) = M := by
  change (bdgjsMap hN (bdgjsTree hN (pointedCellOfMap M))
    (bdgjsSign hN (pointedCellOfMap M))).1 = M
  rw [bdgjsMap_bdgjsTree]
  rfl

private lemma mapOfCell_eq_of_val_eq {N K K' : ℕ} (hN : 2 ≤ N)
    (T : LabelledMobileCell N K) (T' : LabelledMobileCell N K') (ε : Bool)
    (h : T.1 = T'.1) :
    mapOfCell hN T ε = mapOfCell hN T' ε := by
  have hK : K = K' := by
    have h1 := T.2.2
    have h2 := T'.2.2
    rw [h] at h1
    omega
  cases hK
  have hT : T = T' := Subtype.ext h
  rw [hT]

private lemma isTreeExcursion_cellWord {n : ℕ} (hN : 2 ≤ n + 1) (M : PointedMap n) :
    IsTreeExcursion (stepsOfFin (cellWord hN M)) :=
  isTreeExcursion_treeDegWord (cellTree hN M).2.1

private lemma multiset_cellWord {n : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ n + 1) (M : PointedMap n) :
    (Finset.univ.val.map (cellWord hN M)) = (Finset.univ.val.map (codingRow M)) := by
  apply multiset_eq_of_degreeMultiset_eq
  rw [degreeMultiset_codingRow hn M]
  have h := faceDegrees_bdgjsMap hN (cellTree hN M) (cellSign hN M)
  have hM : (bdgjsMap hN (cellTree hN M) (cellSign hN M)).1 = M := cellMap_eq hN M
  rw [hM] at h
  exact h.symm

private lemma exists_cellFiber {n : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ n + 1) (M : PointedMap n) :
    ∃ p : Equiv.Perm (Fin (n + 1)), rotFin (codingRow M) p = cellWord hN M :=
  exists_rotFin_eq (by omega) (isTreeExcursion_cellWord hN M) (multiset_cellWord hn hN M)

private lemma wordLabel_congr {k1 k2 : ℕ → ℕ} (hk : k1 = k2)
    {β1 : ∀ i, LabelBridge (k1 i)} {β2 : ∀ i, LabelBridge (k2 i)}
    (hβ : ∀ i, (hk ▸ β1 i : LabelBridge (k2 i)) = β2 i) (b : ℕ) :
    wordLabel k1 β1 b = wordLabel k2 β2 b := by
  cases hk
  have hβ' : β1 = β2 := by
    funext i
    simpa using hβ i
  rw [hβ']

private lemma wordLabel_cast_eq {k1 k2 : ℕ → ℕ} (hk : k1 = k2)
    (β : ∀ i, LabelBridge (k1 i)) (b : ℕ) :
    wordLabel k1 β b =
      wordLabel k2 (fun i => (congrFun hk.symm i) ▸ β i) b := by
  cases hk
  rfl

private lemma label_eq_of_wellLabelled_eq {L1 L2 : WellLabelledPlaneTree} (h : L1 = L2)
    {N : ℕ} (h1 : L1.tree.size = N) (h2 : L2.tree.size = N) (j : Fin N) :
    L1.label (L1.tree.dfsEquiv (finCongr h1.symm j)) =
      L2.label (L2.tree.dfsEquiv (finCongr h2.symm j)) := by
  cases h
  congr 1

private lemma wellLabelled_ext_address_word {L M : WellLabelledPlaneTree}
    (ht : L.tree = M.tree)
    (hlabel : ∀ a (ha : L.tree.IsVertex a) (hb : M.tree.IsVertex a),
      L.label ⟨a, ha⟩ = M.label ⟨a, hb⟩) : L = M := by
  cases L with
  | mk t l lr lf ls ll =>
    cases M with
    | mk s k kr kf ks kl =>
      cases ht
      have he : l = k := funext (fun u => hlabel u.1 u.2 u.2)
      cases he
      rfl

private lemma dfs_index_eq_word {t s : PlaneTree} (ht : t = s) (a : List ℕ)
    (ha : t.IsVertex a) (hb : s.IsVertex a) :
    (t.dfsEquiv.symm ⟨a, ha⟩).1 = (s.dfsEquiv.symm ⟨a, hb⟩).1 := by
  subst s
  rfl

private lemma wellLabelled_eq_of_tree_eq_of_fin_labels {N : ℕ}
    {L1 L2 : WellLabelledPlaneTree} (h1 : L1.tree.size = N) (h2 : L2.tree.size = N)
    (ht : L1.tree = L2.tree)
    (hl : ∀ j : Fin N,
      L1.label (L1.tree.dfsEquiv (finCongr h1.symm j)) =
      L2.label (L2.tree.dfsEquiv (finCongr h2.symm j))) :
    L1 = L2 := by
  apply wellLabelled_ext_address_word (ht := ht)
  intro a ha hb
  let j1 : Fin N := finCongr h1 (L1.tree.dfsEquiv.symm ⟨a, ha⟩)
  let j2 : Fin N := finCongr h2 (L2.tree.dfsEquiv.symm ⟨a, hb⟩)
  have hjval : j1.1 = j2.1 := by
    simpa [j1, j2] using dfs_index_eq_word ht a ha hb
  have e1 : L1.tree.dfsEquiv (finCongr h1.symm j1) = ⟨a, ha⟩ := by
    have hcast : finCongr h1.symm j1 = L1.tree.dfsEquiv.symm ⟨a, ha⟩ := by
      apply Fin.ext
      simp [j1]
    rw [hcast]
    exact L1.tree.dfsEquiv.apply_symm_apply _
  have e2 : L2.tree.dfsEquiv (finCongr h2.symm j1) = ⟨a, hb⟩ := by
    have hcast : finCongr h2.symm j1 = L2.tree.dfsEquiv.symm ⟨a, hb⟩ := by
      apply Fin.ext
      simpa [j2] using hjval
    rw [hcast]
    exact L2.tree.dfsEquiv.apply_symm_apply _
  have h := hl j1
  rw [e1, e2] at h
  exact h

private lemma exists_bridge_cellLabels {n : ℕ} (hN : 2 ≤ n + 1) (M : PointedMap n) :
    ∃ β : ∀ i : ℕ, LabelBridge (kOfFin (cellWord hN M) i),
      cellLabels hN M = wordLabelN (cellWord hN M) β := by
  let L := (cellTree hN M).1
  let htw : kOfFin (cellWord hN M) = treeWord L.tree := kOfFin_treeDegWord (cellTree hN M).2.1
  let β : ∀ i : ℕ, LabelBridge (kOfFin (cellWord hN M) i) :=
    fun i => (congrFun htw i) ▸ treeBridge L i
  refine ⟨β, ?_⟩
  funext j
  have hlab := label_eq_wordLabel L ((finCongr (cellTree hN M).2.1.symm) j)
  have hword : wordLabel (kOfFin (cellWord hN M)) β (j : ℕ) =
      wordLabel (treeWord L.tree) (treeBridge L) (j : ℕ) := by
    rw [wordLabel_cast_eq htw β (j : ℕ)]
    congr 1
    funext i
    exact cast_labelBridge_cancel_symm (congrFun htw i) (treeBridge L i)
  have hval : (((finCongr (cellTree hN M).2.1.symm) j : Fin L.tree.size) : ℕ) = (j : ℕ) := by
    simp
  rw [hval] at hlab
  calc
    cellLabels hN M j = L.label (L.tree.dfsEquiv ((finCongr (cellTree hN M).2.1.symm) j)) := rfl
    _ = wordLabel (treeWord L.tree) (treeBridge L) (j : ℕ) := hlab
    _ = wordLabel (kOfFin (cellWord hN M)) β (j : ℕ) := hword.symm

private lemma thetaCore_eq_cellMap_iff {n : ℕ} (hn : 1 ≤ n) (μ : Measure (PointedMap n))
    (hν_good : ∀ᵐ x ∂(μ.map codingRow), ∑ i, x i + 1 = n + 1)
    (hN : 2 ≤ n + 1) (M : PointedMap n)
    (x : Fin (n + 1) → ℕ) (p : Equiv.Perm (Fin (n + 1))) (v : Fin (n + 1) → ℤ) (ε : Bool)
    (hM : thetaCore hN ((((x, p), v), ε) : WordState (n + 1)) = M)
    (hne : (((labelledWordLaw (μ.map codingRow) minIndex).prod
        (uniformOn (univ : Set Bool))).map
      (resState : FullState (n + 1) → WordState (n + 1)))
      {(((x, p), v), ε)} ≠ 0) :
    x = codingRow M ∧ rotFin x p = cellWord hN M ∧ v = cellLabels hN M ∧ ε = cellSign hN M := by
  classical
  have hformula := eta_singleton_formula μ x p v ε
  rw [hformula] at hne
  have hνx' : (μ.map codingRow) {x} ≠ 0 := by
    intro h0
    apply hne
    rw [h0, zero_mul, zero_mul, zero_mul]
  have hlab_ne : labelLawN (n + 1) (kOfFin (rotFin x p)) {v} ≠ 0 := by
    intro h0
    apply hne
    rw [h0, mul_zero]
  have hx_range : ∃ m0, codingRow m0 = x := by
    by_contra hx
    have hz : (μ.map codingRow) {x} = 0 := by
      rw [Measure.map_apply (Measurable.of_discrete) (MeasurableSet.of_discrete)]
      have hempty : codingRow ⁻¹' {x} = ∅ := by
        ext m
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hm
        exact hx ⟨m, hm⟩
      rw [hempty, measure_empty]
    exact hνx' hz
  have hx_sum : ∑ i, x i + 1 = n + 1 := by
    by_contra hsum
    have hcomp : (μ.map codingRow) {z | ¬ (∑ i, z i + 1 = n + 1)} = 0 := by
      rw [ae_iff] at hν_good
      exact hν_good
    have hsub : ({x} : Set (Fin (n + 1) → ℕ)) ⊆ {z | ¬ (∑ i, z i + 1 = n + 1)} := by
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      exact hsum
    have hzero : (μ.map codingRow) {x} = 0 :=
      le_antisymm (le_trans (measure_mono hsub) (le_of_eq hcomp)) (by simp)
    exact hνx' hzero
  let w := rotFin x p
  have hw : IsTreeExcursion (stepsOfFin w) :=
    isTreeExcursion_stepsOfFin_rotFin x hx_sum p
  have hβ_exists : ∃ β : ∀ i : ℕ, LabelBridge (kOfFin w i), wordLabelN w β = v := by
    by_contra hno
    have hzero : labelLawN (n + 1) (kOfFin w) {v} = 0 :=
      labelLawN_apply_eq_zero hw hno
    exact hlab_ne hzero
  obtain ⟨β, hv⟩ := hβ_exists
  let Tβ : LabelledMobileCell (n + 1) ((treeOfWord w).degreeCount 0) :=
    ⟨labelledOfBridges_word (bridgeChoicesOfWord hw β), treeOfWord_size hw, rfl⟩
  have htheta : thetaCore hN ((((x, p), v), ε) : WordState (n + 1)) = mapOfCell hN Tβ ε := by
    rw [← hv]
    exact thetaCore_labelOfWord hN hw β ε
  have hMmap : mapOfCell hN Tβ ε = M := by
    rw [← htheta]
    exact hM
  let Mβ : OrientedPointedMapCell (n + 1) ((treeOfWord w).degreeCount 0) :=
    ⟨M, by
      have hcell := (bdgjsMap hN Tβ ε).2
      change orientedVertexCount (bdgjsMap hN Tβ ε).1 = _ at hcell
      rw [show (bdgjsMap hN Tβ ε).1 = M from hMmap] at hcell
      exact hcell⟩
  have hMβ : bdgjsMap hN Tβ ε = Mβ := Subtype.ext hMmap
  have hTβ_tree : bdgjsTree hN Mβ = Tβ := by
    rw [← hMβ, bdgjsTree_bdgjsMap]
  have hεβ : bdgjsSign hN Mβ = ε := by
    rw [← hMβ, bdgjsSign_bdgjsMap]
  let M0 := pointedCellOfMap M
  have hval : Mβ.1 = M0.1 := rfl
  have hL_eq : Tβ.1 = (cellTree hN M).1 := by
    rw [← hTβ_tree]
    exact bdgjsTree_val_eq_of_val_eq hN Mβ M0 hval
  have hε_eq : ε = cellSign hN M := by
    rw [← hεβ]
    exact bdgjsSign_eq_of_val_eq hN Mβ M0 hval
  have hw_eq : w = cellWord hN M := by
    funext i
    have htree : treeOfWord w = (cellTree hN M).1.tree := by rw [← hL_eq]
    have hk : kOfFin w = kOfFin (cellWord hN M) := by
      rw [← treeOfWord_treeWord hw, htree]
      exact (kOfFin_treeDegWord (cellTree hN M).2.1).symm
    simpa [kOfFin_apply_lt w i.isLt, kOfFin_apply_lt (cellWord hN M) i.isLt] using congrFun hk i
  have hv_eq : v = cellLabels hN M := by
    rw [← hv]
    funext j
    change wordLabel (kOfFin w) β (j : ℕ) = cellLabels hN M j
    have hl := label_labelledOfBridgesWord hw β j
    rw [← hl]
    change Tβ.1.label (Tβ.1.tree.dfsEquiv (finCongr (treeOfWord_size hw).symm j)) =
      (cellTree hN M).1.label ((cellTree hN M).1.tree.dfsEquiv
        (finCongr (cellTree hN M).2.1.symm j))
    exact label_eq_of_wellLabelled_eq hL_eq (treeOfWord_size hw) (cellTree hN M).2.1 j
  have hx_eq : x = codingRow M := by
    obtain ⟨m0, hm0⟩ := hx_range
    have hface_m0 : faceDegrees m0 = degreeMultiset x := by
      rw [← hm0]
      exact (degreeMultiset_codingRow hn m0).symm
    have hfd_Tβ : faceDegrees M = degreeMultiset (treeDegWord (treeOfWord w) (treeOfWord_size hw)) := by
      have h := faceDegrees_bdgjsMap hN Tβ ε
      have hm := show (bdgjsMap hN Tβ ε).1 = M from hMmap
      rw [hm] at h
      exact h
    have hdeg_w : degreeMultiset w = degreeMultiset x :=
      degreeMultiset_congr_multiset (multiset_rotFin x p)
    have hface_M : faceDegrees M = degreeMultiset x := by
      rw [hfd_Tβ, treeDegWord_treeOfWord hw, hdeg_w]
    rw [← hm0]
    exact codingRow_eq_of_faceDegrees_eq (hface_m0.trans hface_M.symm)
  exact ⟨hx_eq, hw_eq, hv_eq, hε_eq⟩

private lemma thetaCore_cellState {n : ℕ} (hN : 2 ≤ n + 1) (M : PointedMap n)
    {p : Equiv.Perm (Fin (n + 1))}
    (hp : rotFin (codingRow M) p = cellWord hN M) :
    thetaCore hN ((((codingRow M, p), cellLabels hN M), cellSign hN M) : WordState (n + 1)) = M := by
  classical
  let w := rotFin (codingRow M) p
  have hpw : w = cellWord hN M := hp
  have hw' : IsTreeExcursion (stepsOfFin w) := by
    rw [hpw]
    exact isTreeExcursion_cellWord hN M
  obtain ⟨β0, hβ0⟩ := exists_bridge_cellLabels hN M
  have hk : kOfFin w = kOfFin (cellWord hN M) := congrArg kOfFin hpw
  let β : ∀ i : ℕ, LabelBridge (kOfFin w i) :=
    fun i => (congrFun hk i) ▸ β0 i
  have hβword : wordLabelN w β = cellLabels hN M := by
    rw [hβ0]
    funext b
    change wordLabel (kOfFin w) β (b : ℕ) =
      wordLabelN (cellWord hN M) β0 b
    rw [wordLabel_cast_eq hk β b]
    congr 1
    funext i
    exact cast_labelBridge_cancel_symm (congrFun hk i) (β0 i)
  let Tβ : LabelledMobileCell (n + 1) ((treeOfWord w).degreeCount 0) :=
    ⟨labelledOfBridges_word (bridgeChoicesOfWord hw' β), treeOfWord_size hw', rfl⟩
  have htheta :
      thetaCore hN ((((codingRow M, p), cellLabels hN M), cellSign hN M) : WordState (n + 1)) =
        mapOfCell hN Tβ (cellSign hN M) := by
    rw [← hβword]
    exact thetaCore_labelOfWord hN hw' β (cellSign hN M)
  have htree : treeOfWord w = (cellTree hN M).1.tree := by
    rw [hpw]
    exact treeOfWord_treeDegWord (cellTree hN M).2.1
  have hlabel_fin : ∀ j : Fin (n + 1),
      Tβ.1.label (Tβ.1.tree.dfsEquiv (finCongr (treeOfWord_size hw').symm j)) =
        (cellTree hN M).1.label ((cellTree hN M).1.tree.dfsEquiv
          (finCongr (cellTree hN M).2.1.symm j)) := by
    intro j
    have h1 : Tβ.1.label (Tβ.1.tree.dfsEquiv (finCongr (treeOfWord_size hw').symm j)) =
        wordLabelN w β j := by
      change (labelledOfBridges_word (bridgeChoicesOfWord hw' β)).label
        ((labelledOfBridges_word (bridgeChoicesOfWord hw' β)).tree.dfsEquiv
          (finCongr (treeOfWord_size hw').symm j)) = wordLabelN w β j
      exact label_labelledOfBridgesWord hw' β j
    rw [h1]
    rw [show wordLabelN w β j = cellLabels hN M j from congrFun hβword j]
    rfl
  have hTval : Tβ.1 = (cellTree hN M).1 :=
    wellLabelled_eq_of_tree_eq_of_fin_labels (treeOfWord_size hw')
      (cellTree hN M).2.1 htree hlabel_fin
  rw [htheta, mapOfCell_eq_of_val_eq hN Tβ (cellTree hN M) (cellSign hN M) hTval]
  exact cellMap_eq hN M

private noncomputable def cellBeta {n : ℕ} (hN : 2 ≤ n + 1) (M : PointedMap n) :
    ∀ i : ℕ, LabelBridge (kOfFin (cellWord hN M) i) :=
  Classical.choose (exists_bridge_cellLabels hN M)

private lemma cellLabels_eq_wordLabel_cellBeta {n : ℕ} (hN : 2 ≤ n + 1) (M : PointedMap n) :
    cellLabels hN M = wordLabelN (cellWord hN M) (cellBeta hN M) :=
  Classical.choose_spec (exists_bridge_cellLabels hN M)

private noncomputable def cellMass {n : ℕ} (hN : 2 ≤ n + 1) (M : PointedMap n) : ℝ≥0∞ :=
  labelLawN (n + 1) (kOfFin (cellWord hN M)) {cellLabels hN M}

private lemma cellMass_eq_prod {n : ℕ} (hN : 2 ≤ n + 1) (M : PointedMap n) :
    cellMass hN M =
      ∏ i : Fin (n + 1), (Fintype.card (LabelBridge (cellWord hN M i)) : ℝ≥0∞)⁻¹ := by
  unfold cellMass
  have hw := isTreeExcursion_cellWord hN M
  have hβ := cellLabels_eq_wordLabel_cellBeta hN M
  exact (labelLawN_apply_eq_infinitePi hw hβ.symm).trans
    (infinitePi_labelBridge_singleton _ _)

private lemma cellMass_eq_of_multiset {n : ℕ} (hN : 2 ≤ n + 1) {M M' : PointedMap n}
    (h : (Finset.univ.val.map (cellWord hN M)) = (Finset.univ.val.map (cellWord hN M'))) :
    cellMass hN M = cellMass hN M' := by
  rw [cellMass_eq_prod hN M, cellMass_eq_prod hN M']
  exact prod_labelBridge_card_eq_of_multiset h

private lemma cellFiber_card_eq_of_faceDegrees {n : ℕ} (hn : 1 ≤ n) (hN : 2 ≤ n + 1)
    {M M' : PointedMap n} (hD : faceDegrees M = faceDegrees M') :
    Fintype.card {p : Equiv.Perm (Fin (n + 1)) // rotFin (codingRow M) p = cellWord hN M} =
      Fintype.card {p : Equiv.Perm (Fin (n + 1)) // rotFin (codingRow M') p = cellWord hN M'} := by
  classical
  have hx : codingRow M = codingRow M' := codingRow_eq_of_faceDegrees_eq hD
  have hcard := rotFin_fiber_card_eq (N := n + 1) (by omega) (x := codingRow M)
    (w := cellWord hN M) (w' := cellWord hN M')
    (multiset_cellWord hn hN M) (by rw [hx]; exact multiset_cellWord hn hN M')
    (isTreeExcursion_cellWord hN M) (isTreeExcursion_cellWord hN M')
  rw [← hx]
  simp only [Fintype.card_eq_nat_card]
  exact hcard

private lemma eta'_cellState_formula {n : ℕ} (_hn : 1 ≤ n) (μ : Measure (PointedMap n))
    (hN : 2 ≤ n + 1) (M : PointedMap n) {p : Equiv.Perm (Fin (n + 1))}
    (hp : rotFin (codingRow M) p = cellWord hN M) :
    (((labelledWordLaw (μ.map codingRow) minIndex).prod (uniformOn univ)).map
      (resState : FullState (n + 1) → WordState (n + 1)))
      {((((codingRow M, p), cellLabels hN M), cellSign hN M) : WordState (n + 1))} =
      (μ.map codingRow) {codingRow M} *
        (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ≥0∞)⁻¹ *
        (Fintype.card Bool : ℝ≥0∞)⁻¹ *
        cellMass hN M := by
  rw [eta_singleton_formula μ (codingRow M) p (cellLabels hN M) (cellSign hN M)]
  rw [uniformOn_univ_singleton, uniformOn_univ_singleton]
  rw [hp]
  rfl

private noncomputable def etaLaw {n : ℕ} (μ : Measure (PointedMap n)) : Measure (WordState (n + 1)) :=
  ((labelledWordLaw (μ.map codingRow) minIndex).prod (uniformOn (univ : Set Bool))).map
    (resState : FullState (n + 1) → WordState (n + 1))

private noncomputable def lambdaLaw {n : ℕ} (hN : 2 ≤ n + 1) (μ : Measure (PointedMap n)) :
    Measure (PointedMap n) :=
  (etaLaw μ).map (thetaCore hN)

private lemma eta_x_marginal {n : ℕ} (μ : Measure (PointedMap n))
    (A : Set (Fin (n + 1) → ℕ)) :
    etaLaw μ {y : WordState (n + 1) | y.1.1.1 ∈ A} = (μ.map codingRow) A := by
  classical
  let N := n + 1
  let ν : Measure (Fin N → ℕ) := μ.map codingRow
  let B : Measure (((Fin N → ℕ) × Equiv.Perm (Fin N)) × (ℕ → ℤ)) :=
    labelledWordLaw ν minIndex
  let U : Set ((Fin N → ℕ) × Equiv.Perm (Fin N)) := {z | z.1 ∈ A}
  let T : Set (((Fin N → ℕ) × Equiv.Perm (Fin N)) × (ℕ → ℤ)) := U ×ˢ Set.univ
  let S : Set (FullState N) := T ×ˢ Set.univ
  have hpre : (resState : FullState N → WordState N) ⁻¹'
      {y : WordState N | y.1.1.1 ∈ A} = S := by
    ext w
    simp [resState, S, T, U]
  have hUmeas : MeasurableSet U := MeasurableSet.of_discrete
  have hBT : B T = (arrangedLaw ν) U := by
    dsimp [B, T, labelledWordLaw]
    rw [Measure.compProd_apply_prod hUmeas MeasurableSet.univ]
    simp
  have harr : arrangedLaw ν U = ν A := by
    have hUeq : U = A ×ˢ Set.univ := by
      ext z
      simp [U]
    rw [hUeq]
    unfold arrangedLaw
    rw [Measure.prod_prod]
    have hperm : (uniformOn (univ : Set (Equiv.Perm (Fin N)))) Set.univ = 1 := measure_univ
    rw [hperm, mul_one]
  calc
    etaLaw μ {y : WordState N | y.1.1.1 ∈ A}
        = ((B.prod (uniformOn (univ : Set Bool))) S) := by
            unfold etaLaw
            dsimp [B, S, T, U, N, ν]
            rw [Measure.map_apply (measurable_resState N) MeasurableSet.of_discrete, hpre]
    _ = B T := by
            change (B.prod (uniformOn (univ : Set Bool))) (T ×ˢ Set.univ) = B T
            rw [Measure.prod_prod]
            have hbool : (uniformOn (univ : Set Bool)) Set.univ = 1 := measure_univ
            rw [hbool, mul_one]
    _ = ν A := by rw [hBT, harr]

private lemma lambda_atom_eq {n : ℕ} (hn : 1 ≤ n) (μ : Measure (PointedMap n))
    (hν_good : ∀ᵐ x ∂(μ.map codingRow), ∑ i, x i + 1 = n + 1)
    (hN : 2 ≤ n + 1) (M : PointedMap n) :
    lambdaLaw hN μ {M} =
      (Fintype.card {p : Equiv.Perm (Fin (n + 1)) //
          rotFin (codingRow M) p = cellWord hN M} : ℝ≥0∞) *
      ((μ.map codingRow) {codingRow M} *
        (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ≥0∞)⁻¹ *
        (Fintype.card Bool : ℝ≥0∞)⁻¹ *
        cellMass hN M) := by
  classical
  let ρ := etaLaw μ
  let P := {p : Equiv.Perm (Fin (n + 1)) // rotFin (codingRow M) p = cellWord hN M}
  let f : P → WordState (n + 1) := fun p =>
    ((((codingRow M, p.1), cellLabels hN M), cellSign hN M) : WordState (n + 1))
  have hf_inj : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun y : WordState (n + 1) => y.1.1.2) h
  have hmeasure : lambdaLaw hN μ {M} = ρ {y | thetaCore hN y = M} := by
    unfold lambdaLaw
    rw [Measure.map_apply (measurable_thetaCore hN) (measurableSet_singleton M)]
    rfl
  let C : ℝ≥0∞ := (μ.map codingRow) {codingRow M} *
        (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ≥0∞)⁻¹ *
        (Fintype.card Bool : ℝ≥0∞)⁻¹ *
        cellMass hN M
  have hsingle : ∀ p : P, ρ {f p} = C := by
    intro p
    exact eta'_cellState_formula hn μ hN M p.2
  have hrestrict : ρ.restrict {y | thetaCore hN y = M} =
      Measure.sum (fun p : P => ρ {f p} • dirac (f p)) := by
    apply Measure.ext_of_singleton
    intro y
    rw [Measure.restrict_apply (measurableSet_singleton y)]
    rw [Measure.sum_apply_of_countable]
    by_cases hy : thetaCore hN y = M
    · rw [show ({y} : Set (WordState (n + 1))) ∩ {z | thetaCore hN z = M} = {y} from
        Set.singleton_inter_of_mem hy]
      by_cases hz : ρ {y} = 0
      · -- show all summands zero
        have hzero : ∀ p : P, (ρ {f p} • dirac (f p)) {y} = 0 := by
          intro p
          by_cases hfy : f p = y
          · subst hfy
            simp [hz]
          · simp [Measure.smul_apply, hfy]
        rw [hz]
        exact (ENNReal.tsum_eq_zero.mpr hzero).symm
      · have hchar := thetaCore_eq_cellMap_iff hn μ hν_good hN M
          y.1.1.1 y.1.1.2 y.1.2 y.2 hy hz
        have hpP : rotFin (codingRow M) y.1.1.2 = cellWord hN M := by
          rw [← hchar.1]
          exact hchar.2.1
        have hy_eq : y = f ⟨y.1.1.2, hpP⟩ := by
          rcases y with ⟨⟨⟨x, p⟩, v⟩, ε⟩
          simp only at hchar hpP ⊢
          obtain ⟨hx, hrot, hv, hε⟩ := hchar
          subst hx; subst hv; subst hε
          rfl
        rw [hy_eq]
        rw [tsum_eq_single (⟨y.1.1.2, hpP⟩ : P)]
        · simp [Measure.smul_apply]
        · intro p hp
          have hne : f p ≠ f ⟨y.1.1.2, hpP⟩ := fun h => hp (hf_inj h)
          simp [Measure.smul_apply, hne]
    · rw [show ({y} : Set (WordState (n + 1))) ∩ {z | thetaCore hN z = M} = ∅ from
        Set.singleton_inter_of_notMem hy]
      rw [measure_empty]
      have hzero : ∀ p : P, (ρ {f p} • dirac (f p)) {y} = 0 := by
        intro p
        have hfy : f p ≠ y := by
          intro h
          subst h
          exact hy (thetaCore_cellState hN M p.2)
        simp [Measure.smul_apply, hfy]
      exact (ENNReal.tsum_eq_zero.mpr hzero).symm
  have hsum : ρ {y | thetaCore hN y = M} = ∑' p : P, C := by
    calc
      ρ {y | thetaCore hN y = M}
          = (ρ.restrict {y | thetaCore hN y = M}) Set.univ := by
              rw [Measure.restrict_apply_univ]
      _ = (Measure.sum (fun p : P => ρ {f p} • dirac (f p))) Set.univ := by rw [hrestrict]
      _ = ∑' p : P, (ρ {f p} • dirac (f p)) Set.univ :=
            Measure.sum_apply_of_countable _ _
      _ = ∑' p : P, C := by
            congr 1
            funext p
            simp [Measure.smul_apply, hsingle]
  rw [hmeasure, hsum]
  change ∑' p : P, C = (Fintype.card P : ℝ≥0∞) * C
  rw [tsum_fintype]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma lambda_atom_eq_of_faceDegrees {n : ℕ} (hn : 1 ≤ n) (μ : Measure (PointedMap n))
    (hν_good : ∀ᵐ x ∂(μ.map codingRow), ∑ i, x i + 1 = n + 1)
    (hN : 2 ≤ n + 1) {M M' : PointedMap n} (hD : faceDegrees M = faceDegrees M') :
    lambdaLaw hN μ {M} = lambdaLaw hN μ {M'} := by
  rw [lambda_atom_eq hn μ hν_good hN M, lambda_atom_eq hn μ hν_good hN M']
  have hx : codingRow M = codingRow M' := codingRow_eq_of_faceDegrees_eq hD
  have hcm : cellMass hN M = cellMass hN M' := by
    apply cellMass_eq_of_multiset
    rw [multiset_cellWord hn hN M, multiset_cellWord hn hN M', hx]
  have hcard := cellFiber_card_eq_of_faceDegrees hn hN hD
  rw [hcard, hcm, hx]

private lemma lambda_class_eq {n : ℕ} (hn : 1 ≤ n) (μ : Measure (PointedMap n))
    (hν_good : ∀ᵐ x ∂(μ.map codingRow), ∑ i, x i + 1 = n + 1)
    (hN : 2 ≤ n + 1) (D : Multiset ℕ) :
    lambdaLaw hN μ {M : PointedMap n | faceDegrees M = D} =
      (μ.map codingRow) {x : Fin (n + 1) → ℕ | degreeMultiset x = D} := by
  classical
  let ρ := etaLaw μ
  have hmap : lambdaLaw hN μ = ρ.map (thetaCore hN) := rfl
  rw [hmap, Measure.map_apply (measurable_thetaCore hN) MeasurableSet.of_discrete]
  have hae : thetaCore hN ⁻¹' {M : PointedMap n | faceDegrees M = D} =ᵐ[ρ]
      {y : WordState (n + 1) | degreeMultiset y.1.1.1 = D} := by
    filter_upwards [ae_singleton_ne_zero ρ] with y hne
    rcases y with ⟨⟨⟨x, p⟩, v⟩, ε⟩
    let X := thetaCore hN ((((x, p), v), ε))
    have hchar := thetaCore_eq_cellMap_iff hn μ hν_good hN X x p v ε rfl hne
    obtain ⟨hx, hrot, _, _⟩ := hchar
    have hfd : faceDegrees X = degreeMultiset x := by
      have h : faceDegrees X = degreeMultiset (cellWord hN X) := by
        have h0 := faceDegrees_bdgjsMap hN (cellTree hN X) (cellSign hN X)
        have hc : (bdgjsMap hN (cellTree hN X) (cellSign hN X)).1 = X := cellMap_eq hN X
        rw [hc] at h0
        simpa [cellWord] using h0
      rw [← hrot] at h
      exact h.trans (degreeMultiset_congr_multiset (multiset_rotFin x p))
    apply propext
    change faceDegrees X = D ↔ degreeMultiset x = D
    rw [hfd]
  rw [measure_congr hae]
  exact eta_x_marginal μ {x | degreeMultiset x = D}

private lemma lambdaLaw_eq_map_Theta {n : ℕ} (hN : 2 ≤ n + 1) (μ : Measure (PointedMap n)) :
    lambdaLaw hN μ =
      (((labelledWordLaw (μ.map codingRow) minIndex).prod (uniformOn univ)).map (Theta hN)) := by
  unfold lambdaLaw etaLaw Theta
  rw [Measure.map_map (measurable_thetaCore hN) (measurable_resState (n + 1))]
  rfl

private lemma codingRow_ae_sum {n : ℕ} (μ : Measure (PointedMap n)) :
    ∀ᵐ x ∂(μ.map codingRow), ∑ i, x i + 1 = n + 1 := by
  rw [ae_iff]
  have hpre : codingRow ⁻¹' {x : Fin (n + 1) → ℕ | ¬ (∑ i, x i + 1 = n + 1)} = ∅ := by
    ext m
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have hs := codingRow_sum m
    omega
  rw [Measure.map_apply (Measurable.of_discrete) MeasurableSet.of_discrete, hpre, measure_empty]

private lemma lambda_class_eq_mu {n : ℕ} (hn : 1 ≤ n) (μ : Measure (PointedMap n))
    (hν_good : ∀ᵐ x ∂(μ.map codingRow), ∑ i, x i + 1 = n + 1)
    (hN : 2 ≤ n + 1) (D : Multiset ℕ) :
    lambdaLaw hN μ {M : PointedMap n | faceDegrees M = D} =
      μ {M : PointedMap n | faceDegrees M = D} := by
  rw [lambda_class_eq hn μ hν_good hN D]
  have hpre : codingRow ⁻¹' {x : Fin (n + 1) → ℕ | degreeMultiset x = D} =
      {M : PointedMap n | faceDegrees M = D} := by
    ext m
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [degreeMultiset_codingRow hn m]
  rw [Measure.map_apply (Measurable.of_discrete) MeasurableSet.of_discrete, hpre]

private lemma measure_finset_coe {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure α) (s : Finset α) :
    ν (s : Set α) = ∑ x ∈ s, ν {x} := by
  classical
  have hset : (s : Set α) = ⋃ x ∈ s, ({x} : Set α) := by
    ext x
    simp
  rw [hset]
  exact measure_biUnion_finset
    (by
      intro x _ y _ hxy
      exact Set.disjoint_singleton.mpr hxy)
    (by intro x _; exact measurableSet_singleton x)

private lemma lambdaLaw_eq_mu {n : ℕ} (hn : 1 ≤ n) (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] (hμ : DependsOnFaceDegrees μ) (hN : 2 ≤ n + 1) :
    lambdaLaw hN μ = μ := by
  classical
  have hν_good : ∀ᵐ x ∂(μ.map codingRow), ∑ i, x i + 1 = n + 1 :=
    codingRow_ae_sum μ
  apply Measure.ext_of_singleton
  intro M
  let s : Finset (PointedMap n) :=
    Finset.univ.filter (fun M' => faceDegrees M' = faceDegrees M)
  have hs_coe : (s : Set (PointedMap n)) = {M' | faceDegrees M' = faceDegrees M} := by
    ext M'
    simp [s]
  have hM_mem : M ∈ s := by simp [s]
  have hcard_pos : 0 < s.card := Finset.card_pos.mpr ⟨M, hM_mem⟩
  have hlam_s : lambdaLaw hN μ (s : Set (PointedMap n)) =
      ∑ M' ∈ s, lambdaLaw hN μ {M'} := by
    rw [measure_finset_coe]
  have hμs : μ (s : Set (PointedMap n)) = ∑ M' ∈ s, μ {M'} := by
    rw [measure_finset_coe]
  have hclass : lambdaLaw hN μ (s : Set (PointedMap n)) = μ (s : Set (PointedMap n)) := by
    rw [hs_coe]
    exact lambda_class_eq_mu hn μ hν_good hN (faceDegrees M)
  have hsum_eq : (s.card : ℝ≥0∞) * lambdaLaw hN μ {M} =
      (s.card : ℝ≥0∞) * μ {M} := by
    calc
      (s.card : ℝ≥0∞) * lambdaLaw hN μ {M}
          = ∑ M' ∈ s, lambdaLaw hN μ {M} := by
              simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ M' ∈ s, lambdaLaw hN μ {M'} := by
              apply Finset.sum_congr rfl
              intro M' hM'
              have hD : faceDegrees M' = faceDegrees M := by simpa [s] using hM'
              exact (lambda_atom_eq_of_faceDegrees hn μ hν_good hN hD).symm
      _ = lambdaLaw hN μ (s : Set (PointedMap n)) := (hlam_s).symm
      _ = μ (s : Set (PointedMap n)) := hclass
      _ = ∑ M' ∈ s, μ {M'} := hμs
      _ = ∑ M' ∈ s, μ {M} := by
              apply Finset.sum_congr rfl
              intro M' hM'
              have hD : faceDegrees M' = faceDegrees M := by simpa [s] using hM'
              exact hμ M' M hD
      _ = (s.card : ℝ≥0∞) * μ {M} := by
              simp [Finset.sum_const, nsmul_eq_mul]
  have hcard0 : (s.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.pos_iff_ne_zero.mp hcard_pos)
  have hcardtop : (s.card : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  exact (ENNReal.mul_right_inj hcard0 hcardtop).mp hsum_eq

private lemma uniformOfFinset_univ_eq_uniformOn_univ {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] :
    (uniformOfFinset (Finset.univ : Finset α) : Measure α) = uniformOn (univ : Set α) := by
  apply Measure.ext_of_singleton
  intro a
  rw [uniformOfFinset_apply_singleton]
  simp [uniformOn_univ]

private lemma bridgePathLaw_eq_arrangedLaw_map {n : ℕ} (_hn : 1 ≤ n) (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] (r : ℝ) :
    (bridgePathLaw μ r : Measure (D 1 ℝ)) =
      (arrangedLaw (μ.map codingRow)).map
        (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
          bridgePath n r (fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)) := by
  classical
  let f : PointedMap n × Equiv.Perm (Fin (n + 1)) →
      (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) :=
    Prod.map codingRow id
  let G : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) → D 1 ℝ :=
    fun ω => bridgePath n r (fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)
  let F : PointedMap n × Equiv.Perm (Fin (n + 1)) → D 1 ℝ :=
    fun p => bridgePath n r (arrangedSteps p.1 p.2)
  have hf : Measurable f := Measurable.of_discrete
  have hG : Measurable G := Measurable.of_discrete
  have hF : Measurable F := Measurable.of_discrete
  have hcodingMeas : Measurable (codingRow : PointedMap n → Fin (n + 1) → ℕ) :=
    Measurable.of_discrete
  have hmap : F = G ∘ f := by
    funext p
    simp only [Function.comp_apply, F, G, f]
    congr 1
    funext i
    exact arrangedSteps_eq_codingRow p.1 p.2 i
  calc
    (bridgePathLaw μ r : Measure (D 1 ℝ))
        = (μ.prod (uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))))).map F := by
          simp [bridgePathLaw, F]
    _ = (μ.prod (uniformOn (univ : Set (Equiv.Perm (Fin (n + 1)))))).map F := by
          rw [uniformOfFinset_univ_eq_uniformOn_univ]
    _ = ((μ.prod (uniformOn (univ : Set (Equiv.Perm (Fin (n + 1)))))).map f).map G := by
          rw [Measure.map_map hG hf, ← hmap]
    _ = ((μ.map codingRow).prod (uniformOn (univ : Set (Equiv.Perm (Fin (n + 1)))))).map G := by
          congr 1
          simpa [f] using (Measure.map_prod_map μ
            (uniformOn (univ : Set (Equiv.Perm (Fin (n + 1))))) hcodingMeas measurable_id).symm
    _ = (arrangedLaw (μ.map codingRow)).map G := by rfl



/-- A random map whose law depends only on its face degrees is the map of the tree whose word is a random row
of degrees, arranged uniformly and read from its first minimum, with labels given by independent uniform
bridges and an independent fair sign. The arrangement has the law of the coding bridge. -/
theorem DependsOnFaceDegrees.exists_labelledWord {n : ℕ} (hn : 1 ≤ n) (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] (hμ : DependsOnFaceDegrees μ) :
    ∃ ν : Measure (Fin (n + 1) → ℕ), IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, ∑ i, x i + 1 = n + 1) ∧
      (∀ r : ℝ, (bridgePathLaw μ r : Measure _) =
        (arrangedLaw ν).map fun ω => bridgePath n r fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) ∧
      ∃ Θ : (((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) × (ℕ → ℤ)) × Bool → PointedMap n,
        Measurable Θ ∧ μ = ((labelledWordLaw ν minIndex).prod (uniformOn univ)).map Θ ∧
        ∀ᵐ w ∂(labelledWordLaw ν minIndex).prod (uniformOn (univ : Set Bool)),
          ∃ (K : ℕ) (T : LabelledMobileCell (n + 1) K),
            treeWord T.1.tree = rotatedWord minIndex w.1.1 ∧
            (∀ j : Fin T.1.tree.size, T.1.label (T.1.tree.dfsEquiv j) = w.1.2 j) ∧
            Θ w = (bdgjsMap (Nat.succ_le_succ hn) T w.2).1 := by
  classical
  let hN : 2 ≤ n + 1 := Nat.succ_le_succ hn
  let ν : Measure (Fin (n + 1) → ℕ) := μ.map codingRow
  have hν_good : ∀ᵐ x ∂ν, ∑ i, x i + 1 = n + 1 := by
    simpa [ν] using codingRow_ae_sum μ
  refine ⟨ν, inferInstance, hν_good, ?_, Theta hN, measurable_Theta hN, ?_, ?_⟩
  · intro r
    exact bridgePathLaw_eq_arrangedLaw_map hn μ r
  · rw [← lambdaLaw_eq_mu hn μ hμ hN]
    simpa [ν] using lambdaLaw_eq_map_Theta hN μ
  · let ρ : Measure (FullState (n + 1)) :=
      (labelledWordLaw ν minIndex).prod (uniformOn (univ : Set Bool))
    have hfull : ∀ᵐ w ∂ρ, (etaLaw μ) {resState w} ≠ 0 := by
      have hη : ∀ᵐ y ∂(ρ.map (resState : FullState (n + 1) → WordState (n + 1))),
          (ρ.map (resState : FullState (n + 1) → WordState (n + 1))) {y} ≠ 0 :=
        ae_singleton_ne_zero _
      have h := MeasureTheory.ae_of_ae_map (measurable_resState (n + 1)).aemeasurable hη
      simpa [ρ, etaLaw, ν] using h
    filter_upwards [hfull] with w hne
    rcases w with ⟨⟨⟨x, p⟩, ℓ⟩, ε⟩
    let v : Fin (n + 1) → ℤ := fun j => ℓ j
    let M : PointedMap n := thetaCore hN ((((x, p), v), ε) : WordState (n + 1))
    change (etaLaw μ) {(((x, p), v), ε)} ≠ 0 at hne
    have hchar := thetaCore_eq_cellMap_iff hn μ hν_good hN M x p v ε rfl hne
    obtain ⟨hx, hrot, hv, hε⟩ := hchar
    let T : LabelledMobileCell (n + 1) (orientedVertexCount M - 1) := cellTree hN M
    refine ⟨orientedVertexCount M - 1, T, ?_, ?_, ?_⟩
    · calc
        treeWord T.1.tree = kOfFin (cellWord hN M) := by
          exact (kOfFin_treeDegWord (cellTree hN M).2.1).symm
        _ = kOfFin (rotFin x p) := by rw [← hrot]
        _ = rotatedWord minIndex (x, p) := (rotatedWord_eq_kOfFin x p).symm
    · intro j
      let j' : Fin (n + 1) := finCongr T.2.1 j
      have hjcast : finCongr T.2.1.symm j' = j := by
        apply Fin.ext
        simp [j']
      have hcell : cellLabels hN M j' = T.1.label (T.1.tree.dfsEquiv j) := by
        change T.1.label (T.1.tree.dfsEquiv (finCongr T.2.1.symm j')) =
          T.1.label (T.1.tree.dfsEquiv j)
        rw [hjcast]
      rw [← hcell]
      have hv' : cellLabels hN M j' = v j' := (congrFun hv j').symm
      simpa [v, j', finCongr] using hv'
    · change M = mapOfCell hN T ε
      rw [hε]
      exact (cellMap_eq hN M).symm

end LevyMaps
