module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Proofs.Looptree.ContractedDistance
public import LevyMaps.Proofs.Theorem12.MapCorners
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxBridgeLaw
import all BGW.RandomMaps.LabelledMobileAuxWhite
import all BGW.RandomMaps.LabelledMobileAuxInverseContour
import all BGW.Looptrees.CodedDist

/-!
# Exchangeable rows and uniform good labellings
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.PlaneTree BGW.Looptrees BGW.Skorokhod
  BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical BGW.RandomMaps.LabelBridge

/-- Rearranging an exchangeable row by a uniform permutation does not change its law. -/
theorem map_arrangedLaw_of_exchangeable {m : ℕ} (ν : ProbabilityMeasure (Fin m → ℕ))
    (hν : ∀ p : Equiv.Perm (Fin m), (ν : Measure (Fin m → ℕ)).map
      (fun x => x ∘ p) = (ν : Measure (Fin m → ℕ))) :
    (arrangedLaw (ν : Measure (Fin m → ℕ))).map (fun p i => p.1 (p.2 i)) =
      (ν : Measure (Fin m → ℕ)) := by
  let μ : Measure (Fin m → ℕ) := (ν : Measure (Fin m → ℕ))
  let κ : Measure (Equiv.Perm (Fin m)) := uniformOn univ
  let g : (Fin m → ℕ) × Equiv.Perm (Fin m) → (Fin m → ℕ) :=
    fun q => fun i => q.1 (q.2 i)
  have hg : Measurable g := measurable_of_countable g
  refine Measure.ext_of_singleton ?_
  intro y
  have hs : MeasurableSet (g ⁻¹' {y}) := hg (measurableSet_singleton y)
  calc
    (arrangedLaw μ).map g {y} = (arrangedLaw μ) (g ⁻¹' {y}) := by
      rw [Measure.map_apply hg (measurableSet_singleton y)]
    _ = ∫⁻ p, μ ((fun x => (x, p)) ⁻¹' (g ⁻¹' {y})) ∂κ := by
      rw [arrangedLaw]
      exact Measure.prod_apply_symm hs
    _ = ∫⁻ p, μ {x : Fin m → ℕ | x ∘ p = y} ∂κ := by
      apply lintegral_congr
      intro p
      congr 1
    _ = ∫⁻ _p, μ {y} ∂κ := by
      apply lintegral_congr
      intro p
      have hmap : Measurable fun x : Fin m → ℕ => x ∘ p := measurable_of_countable _
      have happly := congrArg (fun η : Measure (Fin m → ℕ) => η {y}) (hν p)
      rw [Measure.map_apply hmap (measurableSet_singleton y)] at happly
      exact happly
    _ = μ {y} := by
      rw [lintegral_const, measure_univ, mul_one]

/-! ### Bridge choices and labels of finite tree words -/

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


/-! ### Word-label identities and zero-distance constraints -/

private lemma wordWalk_zero_word (k : ℕ → ℕ) : wordWalk k 0 = 0 := by
  simp [wordWalk]

private lemma wordWalk_succ_word (k : ℕ → ℕ) (i : ℕ) :
    wordWalk k (i + 1) = wordWalk k i + ((k i : ℤ) - 1) := by
  rw [wordWalk, wordWalk, Finset.sum_range_succ]

private lemma wordInf_le_of_mem_word {k : ℕ → ℕ} {a b j : ℕ} (haj : a ≤ j) (hjb : j ≤ b) :
    wordInf k a b ≤ wordWalk k j :=
  Finset.inf'_le (wordWalk k) (Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr ⟨haj, hjb⟩)))

private lemma wordResidual_le_word (k : ℕ → ℕ) (i b : ℕ) :
    wordResidual k i b ≤ k i - 1 := by
  unfold wordResidual
  by_cases hib : i < b
  · rw [ite_eq_left hib]
    have hle : wordInf k (i + 1) b ≤ wordWalk k (i + 1) :=
      wordInf_le_of_mem_word (le_refl (i + 1)) (Nat.succ_le_of_lt hib)
    rw [wordWalk_succ_word] at hle
    have hd : wordInf k (i + 1) b - wordWalk k i ≤ (k i : ℤ) - 1 := by omega
    by_cases hk : k i = 0
    · rw [hk] at hd ⊢
      have hneg : wordInf k (i + 1) b - wordWalk k i ≤ (0 : ℤ) := by omega
      rw [Int.toNat_of_nonpos hneg]
    · have hkpos : 1 ≤ k i := by omega
      have hid : ((k i : ℤ) - 1) = ((k i - 1 : ℕ) : ℤ) := by omega
      rw [hid] at hd
      exact Int.toNat_le.mpr hd
  · rw [ite_eq_right hib]
    exact Nat.zero_le _

private lemma stepsOfFin_length {N : ℕ} (w : Fin N → ℕ) : (stepsOfFin w).length = N := by
  simp [stepsOfFin]

private lemma wordWalk_kOfFin_eq_sum_take {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) (j : ℕ) (hj : j ≤ N) :
    wordWalk (kOfFin w) j = ((stepsOfFin w).take j).sum := by
  have htw := treeOfWord_treeWord hw
  have h1 := wordWalk_treeWord (treeOfWord w) (i := j) (by rw [treeOfWord_size hw]; exact hj)
  rw [htw] at h1
  rw [h1, PlaneTree.lukasiewicz, treeOfWord_increments hw]

private lemma wordLabel_zero_word (k : ℕ → ℕ) (β : ∀ i : ℕ, LabelBridge (k i)) :
    wordLabel k β 0 = 0 := by
  simp [wordLabel]

private lemma wordLabel_last_zero {N : ℕ} (hN : 0 < N) {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    (β : ∀ i : ℕ, LabelBridge (kOfFin w i)) :
    wordLabel (kOfFin w) β (N - 1) = 0 := by
  have hwalkN : wordWalk (kOfFin w) N = -1 := by
    have hlen : (stepsOfFin w).length ≤ N := by rw [stepsOfFin_length]
    have htake : (stepsOfFin w).take N = stepsOfFin w := List.take_of_length_le hlen
    rw [wordWalk_kOfFin_eq_sum_take hw N le_rfl, htake]
    exact hw.2.1
  have hwalk_last_zero : wordWalk (kOfFin w) (N - 1) = 0 := by
    have hsucc := wordWalk_succ_word (kOfFin w) (N - 1)
    have hNsub : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.succ_le_of_lt hN)
    rw [hNsub, hwalkN] at hsucc
    have hnonneg : 0 ≤ wordWalk (kOfFin w) (N - 1) := by
      rw [wordWalk_kOfFin_eq_sum_take hw (N - 1) (by omega)]
      exact hw.2.2 (N - 1) (by rw [stepsOfFin_length]; omega)
    have : wordWalk (kOfFin w) (N - 1) ≤ 0 := by omega
    omega
  have hres_zero : ∀ i < N - 1, wordResidual (kOfFin w) i (N - 1) = 0 := by
    intro i hi
    unfold wordResidual
    rw [ite_eq_left hi]
    apply Int.toNat_of_nonpos
    have hinf : wordInf (kOfFin w) (i + 1) (N - 1) ≤ wordWalk (kOfFin w) (N - 1) :=
      Finset.inf'_le (wordWalk (kOfFin w)) (Finset.mem_insert_self (N - 1) (Finset.Icc (i + 1) (N - 1)))
    have hwi : 0 ≤ wordWalk (kOfFin w) i := by
      rw [wordWalk_kOfFin_eq_sum_take hw i (by omega)]
      exact hw.2.2 i (by rw [stepsOfFin_length]; omega)
    rw [hwalk_last_zero] at hinf
    omega
  unfold wordLabel
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  have hri := hres_zero i hi
  have hval : (β i).value ⟨kOfFin w i - wordResidual (kOfFin w) i (N - 1), by omega⟩ = 0 := by
    have hindex : (⟨kOfFin w i - wordResidual (kOfFin w) i (N - 1), by omega⟩ : Fin (kOfFin w i + 1)) =
        Fin.last (kOfFin w i) := by
      apply Fin.ext
      simp [hri]
    rw [hindex]
    exact (β i).finish
  exact hval

private lemma wordLabel_eq_of_wordLoopDist_zero (k : ℕ → ℕ) (β : ∀ i : ℕ, LabelBridge (k i))
    {s t : ℕ} (hst : s ≤ t) (hzero : wordLoopDist k s t = 0) :
    wordLabel k β s = wordLabel k β t := by
  have hterm_nonneg : ∀ r ∈ Finset.range t,
      0 ≤ min (residualGap k s t r) ((k r : ℝ) - residualGap k s t r) := by
    intro r _
    have ha := wordResidual_le_word k r s
    have hb := wordResidual_le_word k r t
    have haR : (wordResidual k r s : ℝ) ≤ (k r : ℝ) := by exact_mod_cast ha.trans (Nat.sub_le _ _)
    have hbR : (wordResidual k r t : ℝ) ≤ (k r : ℝ) := by exact_mod_cast hb.trans (Nat.sub_le _ _)
    have ha0 : (0 : ℝ) ≤ (wordResidual k r s : ℝ) := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ (wordResidual k r t : ℝ) := Nat.cast_nonneg _
    have hle : residualGap k s t r ≤ (k r : ℝ) := by
      unfold residualGap
      rw [abs_le]
      constructor <;> linarith
    exact le_min (abs_nonneg _) (sub_nonneg.mpr hle)
  have hsum0 : ∑ r ∈ Finset.range t,
      min (residualGap k s t r) ((k r : ℝ) - residualGap k s t r) = 0 := by
    simpa [wordLoopDist] using hzero
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum0
  have hgap_zero : ∀ r < t, residualGap k s t r = 0 := by
    intro r hr
    have hmin := hterm_zero r (Finset.mem_range.mpr hr)
    have ha := wordResidual_le_word k r s
    have hb := wordResidual_le_word k r t
    by_cases hk : k r = 0
    · have ha0 : wordResidual k r s = 0 := by
        rw [hk] at ha
        omega
      have hb0 : wordResidual k r t = 0 := by
        rw [hk] at hb
        omega
      simp [residualGap, ha0, hb0]
    · have hkpos : 0 < k r := by omega
      have ha_lt : wordResidual k r s < k r := by omega
      have hb_lt : wordResidual k r t < k r := by omega
      have haR : (wordResidual k r s : ℝ) < (k r : ℝ) := by exact_mod_cast ha_lt
      have hbR : (wordResidual k r t : ℝ) < (k r : ℝ) := by exact_mod_cast hb_lt
      have ha0 : (0 : ℝ) ≤ (wordResidual k r s : ℝ) := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ (wordResidual k r t : ℝ) := Nat.cast_nonneg _
      have hgap_lt : residualGap k s t r < (k r : ℝ) := by
        unfold residualGap
        rw [abs_lt]
        constructor <;> linarith
      rcases le_total (residualGap k s t r) ((k r : ℝ) - residualGap k s t r) with hle | hle
      · rwa [min_eq_left hle] at hmin
      · rw [min_eq_right hle] at hmin
        have hgapk : residualGap k s t r = (k r : ℝ) := by linarith
        linarith
  have hres_eq : ∀ r < t, wordResidual k r s = wordResidual k r t := by
    intro r hr
    have hgz := hgap_zero r hr
    unfold residualGap at hgz
    have hreal : (wordResidual k r s : ℝ) = (wordResidual k r t : ℝ) := by
      have hsub0 := abs_eq_zero.mp hgz
      linarith
    exact_mod_cast hreal
  let fs : ℕ → ℤ := fun i => (β i).value ⟨k i - wordResidual k i s, by omega⟩
  let ft : ℕ → ℤ := fun i => (β i).value ⟨k i - wordResidual k i t, by omega⟩
  change ∑ i ∈ Finset.range s, fs i = ∑ i ∈ Finset.range t, ft i
  have hrange : ∑ i ∈ Finset.range s, fs i = ∑ i ∈ Finset.range s, ft i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hre := hres_eq i (lt_of_lt_of_le hi hst)
    apply congrArg (fun idx : Fin (k i + 1) => (β i).value idx)
    apply Fin.ext
    dsimp [fs, ft]
    simp [hre]
  have hIco : ∑ i ∈ Finset.Ico s t, ft i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hre := hres_eq i hi.2
    have hsi : wordResidual k i s = 0 := by
      unfold wordResidual
      rw [ite_eq_right (not_lt.mpr hi.1)]
    have hti : wordResidual k i t = 0 := by rw [← hre, hsi]
    have hval : ft i = 0 := by
      have hindex : (⟨k i - wordResidual k i t, by omega⟩ : Fin (k i + 1)) =
          Fin.last (k i) := by
        apply Fin.ext
        simp [hti]
      dsimp [ft]
      rw [hindex]
      exact (β i).finish
    exact hval
  rw [← Finset.sum_range_add_sum_Ico ft hst, hrange, hIco, add_zero]

private lemma wordLoopDist_eq_zero_of_walk {k : ℕ → ℕ} {s t : ℕ} (hst : s ≤ t)
    (hW : wordWalk k s = wordWalk k t)
    (hmin : ∀ r, s ≤ r → r ≤ t → wordWalk k s ≤ wordWalk k r) :
    wordLoopDist k s t = 0 := by
  unfold wordLoopDist
  apply Finset.sum_eq_zero
  intro r hr
  rw [Finset.mem_range] at hr
  have hgap : residualGap k s t r = 0 := by
    by_cases hrs : r < s
    · have hinf_eq : wordInf k (r + 1) s = wordInf k (r + 1) t := by
        apply le_antisymm
        · apply Finset.le_inf' (Finset.insert_nonempty t (Finset.Icc (r + 1) t)) (wordWalk k)
          intro j hj
          by_cases hjs : j ≤ s
          · have hjr : r + 1 ≤ j := by
              rcases Finset.mem_insert.mp hj with rfl | hjI
              · omega
              · exact (Finset.mem_Icc.mp hjI).1
            exact Finset.inf'_le (wordWalk k)
              (Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr ⟨hjr, hjs⟩)))
          · have hsj : s ≤ j := by omega
            have hjt : j ≤ t := by
              rcases Finset.mem_insert.mp hj with rfl | hjI
              · exact le_rfl
              · exact (Finset.mem_Icc.mp hjI).2
            have hle_s : wordInf k (r + 1) s ≤ wordWalk k s :=
              Finset.inf'_le (wordWalk k)
                (Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)))
            exact le_trans hle_s (hmin j hsj hjt)
        · apply Finset.le_inf' (Finset.insert_nonempty s (Finset.Icc (r + 1) s)) (wordWalk k)
          intro j hj
          have hjt : j ≤ t := by
            rcases Finset.mem_insert.mp hj with rfl | hjI
            · omega
            · exact le_trans (Finset.mem_Icc.mp hjI).2 hst
          have hjr : r + 1 ≤ j := by
            rcases Finset.mem_insert.mp hj with rfl | hjI
            · omega
            · exact (Finset.mem_Icc.mp hjI).1
          exact Finset.inf'_le (wordWalk k)
            (Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr ⟨hjr, hjt⟩)))
      have hres_eq : wordResidual k r s = wordResidual k r t := by
        have hrt : r < t := lt_of_lt_of_le hrs hst
        unfold wordResidual
        rw [ite_eq_left hrs, ite_eq_left hrt, hinf_eq]
      unfold residualGap
      rw [hres_eq]
      simp
    · have hsle : s ≤ r := le_of_not_gt hrs
      have hres_s : wordResidual k r s = 0 := by
        unfold wordResidual
        rw [ite_eq_right (not_lt.mpr hsle)]
      have hres_t : wordResidual k r t = 0 := by
        unfold wordResidual
        by_cases hrt : r < t
        · rw [ite_eq_left hrt]
          apply Int.toNat_of_nonpos
          have hle_t : wordInf k (r + 1) t ≤ wordWalk k t :=
            Finset.inf'_le (wordWalk k)
              (Finset.mem_insert_self t (Finset.Icc (r + 1) t))
          have hwr := hmin r hsle (Nat.le_of_lt hr)
          rw [← hW] at hle_t
          omega
        · rw [ite_eq_right hrt]
      unfold residualGap
      rw [hres_s, hres_t]
      simp
  rw [hgap]
  simp


/-! ### Tree positions, fringe blocks and order bounds -/

private lemma wordWalk_kOfFin_tree {N : ℕ} {w : Fin N → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w)) {j : ℕ} (hj : j ≤ N) :
    wordWalk (kOfFin w) j = (treeOfWord w).lukasiewicz j := by
  have htw := treeOfWord_treeWord hw
  rw [← htw]
  exact wordWalk_treeWord (treeOfWord w) (by rw [treeOfWord_size hw]; exact hj)

private lemma lukasiewicz_succ_tree (t : PlaneTree) {j : ℕ} (hj : j < t.size) :
    t.lukasiewicz (j + 1) = t.lukasiewicz j + (treeWord t j : ℤ) - 1 := by
  have h1 := wordWalk_treeWord t (i := j) (le_of_lt hj)
  have h2 := wordWalk_treeWord t (i := j + 1) (Nat.succ_le_of_lt hj)
  rw [← h1, ← h2, wordWalk_succ_word]
  ring

private lemma subtree_childVertex_eq {t : PlaneTree} (u : t.Vertex)
    {ts : List PlaneTree} (hs : subtree u = node ts) (i : Fin (outdegree u)) :
    subtree (childVertex u i) = ts[i.1]'(by
      have hd : outdegree u = ts.length := by simp [outdegree, hs]
      rw [← hd]
      exact i.2) := by
  have hd : outdegree u = ts.length := by simp [outdegree, hs]
  have hi : i.1 < ts.length := by rw [← hd]; exact i.2
  have hlook : t.fringe? (u.1 ++ [i.1]) = some ts[i.1] := by
    rw [fringe?_append, fringe_subtree u, hs, Option.bind_some, fringe?_node_cons,
      List.getElem?_eq_getElem hi]
    rfl
  have hfr : t.fringe? (childVertex u i).1 = some (subtree (childVertex u i)) :=
    fringe_subtree (childVertex u i)
  exact Option.some.inj (hfr.symm.trans hlook)

private lemma dfsEquiv_symm_childVertex_eq {t : PlaneTree} (u : t.Vertex)
    {ts : List PlaneTree} (hs : subtree u = node ts) (i : Fin (outdegree u)) :
    (t.dfsEquiv.symm (childVertex u i)).val =
      (t.dfsEquiv.symm u).val + childStart ts i.1 := by
  have hd : outdegree u = ts.length := by simp [outdegree, hs]
  have hi : i.1 < ts.length := by rw [← hd]; exact i.2
  let w := t.dfsEquiv.symm u
  have hfr : t.fringe? (t.dfsEquiv w).1 = some (node ts) := by
    simp only [w, Equiv.apply_symm_apply]
    rw [fringe_subtree u, hs]
  have hlook := getElem_vertices_at_child (τ := t) w (ts := ts) hfr hi
  have hlook' : t.vertices[w.1 + childStart ts i.1]? = some (u.1 ++ [i.1]) := by
    simpa [w] using hlook
  have hklt : w.1 + childStart ts i.1 < t.size := by
    have h := (List.getElem?_eq_some_iff.mp hlook').1
    simpa using h
  let kFin : Fin t.size := ⟨w.1 + childStart ts i.1, hklt⟩
  have hdfs : t.dfsEquiv kFin = childVertex u i := by
    apply Subtype.ext
    change (t.dfsEquiv kFin).1 = u.1 ++ [i.1]
    rw [dfsEquiv_apply_val]
    exact (List.getElem?_eq_some_iff.mp hlook').2
  have hsymm : t.dfsEquiv.symm (childVertex u i) = kFin := by
    rw [← hdfs, Equiv.symm_apply_apply]
  rw [hsymm]

private lemma dfs_fringe_size_le {t : PlaneTree} (u : t.Vertex) :
    (t.dfsEquiv.symm u).val + (subtree u).size ≤ t.size := by
  let j := (t.dfsEquiv.symm u).val
  have hjlookup : t.vertices[j]? = some u.1 := by
    simpa [j] using getElem?_vertices_dfsEquiv t (t.dfsEquiv.symm u)
  have hp := vertices_fringe_prefix (t := t) (s := subtree u) (u := u.1) (i := j)
    hjlookup (fringe_subtree u)
  have hlen := hp.length_le
  simp only [List.length_map, length_vertices, List.length_drop] at hlen
  omega

private lemma lukasiewicz_fringe_last_eq {t : PlaneTree} (u : t.Vertex)
    (hsize : 0 < (subtree u).size) :
    t.lukasiewicz ((t.dfsEquiv.symm u).val + (subtree u).size - 1) =
      t.lukasiewicz (t.dfsEquiv.symm u).val := by
  let j := (t.dfsEquiv.symm u).val
  let s := (subtree u).size
  let k := j + s - 1
  have hsle := dfs_fringe_size_le u
  have hklt : k < t.size := by omega
  have hjlookup : t.vertices[j]? = some u.1 := by
    simpa [j] using getElem?_vertices_dfsEquiv t (t.dfsEquiv.symm u)
  have hfr := fringe_subtree u
  have hge : t.lukasiewicz j ≤ t.lukasiewicz k :=
    lukasiewicz_ge_at_fringe (t := t) (s := subtree u) (u := u.1) (i := j) (k := k)
      hjlookup hfr (by omega) (by omega)
  have hend : t.lukasiewicz (j + s) = t.lukasiewicz j - 1 :=
    lukasiewicz_fringe_end (t := t) (s := subtree u) (u := u.1) (i := j) hjlookup hfr
  have hsucc := lukasiewicz_succ_tree t hklt
  have hksucc : k + 1 = j + s := by omega
  rw [hksucc, hend] at hsucc
  have hdeg : (0 : ℤ) ≤ (treeWord t k : ℤ) := by positivity
  have hle : t.lukasiewicz k ≤ t.lukasiewicz j := by omega
  exact le_antisymm hle hge

private lemma fringe_le_lukasiewicz {t : PlaneTree} (u : t.Vertex) {k : ℕ}
    (hjk : (t.dfsEquiv.symm u).val ≤ k)
    (hkm : k < (t.dfsEquiv.symm u).val + (subtree u).size) :
    t.lukasiewicz (t.dfsEquiv.symm u).val ≤ t.lukasiewicz k := by
  let j := (t.dfsEquiv.symm u).val
  have hjlookup : t.vertices[j]? = some u.1 := by
    simpa [j] using getElem?_vertices_dfsEquiv t (t.dfsEquiv.symm u)
  exact lukasiewicz_ge_at_fringe (t := t) (s := subtree u) (u := u.1) (i := j) (k := k)
    hjlookup (fringe_subtree u) (by simpa [j] using hjk) (by simpa [j] using hkm)

private lemma bounds_of_adjacent_zero {n : ℕ} {z : Fin (n + 1) → ℤ}
    (h0 : z 0 = 0) (hlast : z (Fin.last n) = 0)
    (hadj : ∀ i : Fin n, z i.castSucc - 1 ≤ z i.succ) :
    ∀ j : Fin (n + 1), -(n : ℤ) ≤ z j ∧ z j ≤ (n : ℤ) := by
  have hlow : ∀ j : Fin (n + 1), -(j.1 : ℤ) ≤ z j := by
    intro j
    induction j using Fin.induction with
    | zero => simp [h0]
    | succ i ih =>
      have h := hadj i
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  have hup : ∀ j : Fin (n + 1), z j ≤ (n : ℤ) - j.1 := by
    intro j
    induction j using Fin.reverseInduction with
    | last => simpa [Fin.last] using hlast.le
    | cast i ih =>
      have h := hadj i
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  intro j
  have hj0 : 0 ≤ (j.1 : ℤ) := Int.natCast_nonneg j.1
  have hjn : (j.1 : ℤ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.2
  have hl := hlow j
  have hu := hup j
  omega


private lemma wordLabel_treeWord_last_zero (t : PlaneTree) (hsize : 0 < t.size)
    (β : ∀ i : ℕ, LabelBridge (treeWord t i)) :
    wordLabel (treeWord t) β (t.size - 1) = 0 := by
  have hwalkN : wordWalk (treeWord t) t.size = -1 := by
    have h := wordWalk_treeWord t (i := t.size) le_rfl
    rw [h, PlaneTree.lukasiewicz]
    rw [List.take_of_length_le (by rw [PlaneTree.length_increments])]
    exact PlaneTree.sum_increments t
  have hwalk_last_zero : wordWalk (treeWord t) (t.size - 1) = 0 := by
    have hsucc := lukasiewicz_succ_tree t (j := t.size - 1) (by omega)
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hsize)] at hsucc
    have hsucc' : wordWalk (treeWord t) t.size =
        wordWalk (treeWord t) (t.size - 1) + (treeWord t (t.size - 1) : ℤ) - 1 := by
      have h1 := wordWalk_treeWord t (i := t.size - 1) (by omega)
      have h2 := wordWalk_treeWord t (i := t.size) le_rfl
      rw [h1, h2, hsucc]
    have hnonneg : 0 ≤ wordWalk (treeWord t) (t.size - 1) := by
      rw [wordWalk_treeWord t (i := t.size - 1) (by omega), PlaneTree.lukasiewicz]
      exact PlaneTree.sum_take_increments_nonneg t (i := t.size - 1) (by
        rw [PlaneTree.length_increments]; omega)
    have hdeg : (0 : ℤ) ≤ (treeWord t (t.size - 1) : ℤ) := by positivity
    rw [hwalkN] at hsucc'
    omega
  have hres_zero : ∀ i < t.size - 1, wordResidual (treeWord t) i (t.size - 1) = 0 := by
    intro i hi
    unfold wordResidual
    rw [ite_eq_left hi]
    apply Int.toNat_of_nonpos
    have hinf : wordInf (treeWord t) (i + 1) (t.size - 1) ≤
        wordWalk (treeWord t) (t.size - 1) :=
      Finset.inf'_le (wordWalk (treeWord t))
        (Finset.mem_insert_self (t.size - 1) (Finset.Icc (i + 1) (t.size - 1)))
    have hwi : 0 ≤ wordWalk (treeWord t) i := by
      rw [wordWalk_treeWord t (i := i) (by omega), PlaneTree.lukasiewicz]
      exact PlaneTree.sum_take_increments_nonneg t (i := i) (by
        rw [PlaneTree.length_increments]; omega)
    rw [hwalk_last_zero] at hinf
    omega
  unfold wordLabel
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  have hri := hres_zero i hi
  have hval : (β i).value ⟨treeWord t i - wordResidual (treeWord t) i (t.size - 1), by omega⟩ = 0 := by
    have hindex : (⟨treeWord t i - wordResidual (treeWord t) i (t.size - 1), by omega⟩ :
        Fin (treeWord t i + 1)) = Fin.last (treeWord t i) := by
      apply Fin.ext
      simp [hri]
    rw [hindex]
    exact (β i).finish
  exact hval

private lemma z_adjacent_pos {n : ℕ} {z : Fin (n + 1) → ℤ}
    (hzadj : ∀ i : Fin n, z i.castSucc - 1 ≤ z i.succ)
    {a b : Fin (n + 1)} (hab : a.val + 1 = b.val) :
    z a - 1 ≤ z b := by
  have ha : a.val < n := by omega
  let i : Fin n := ⟨a.val, ha⟩
  have h := hzadj i
  have hc : i.castSucc = a := by apply Fin.ext; rfl
  have hc' : i.succ = b := by
    apply Fin.ext
    simpa [Fin.succ, i] using hab
  simpa [hc, hc'] using h

private lemma mem_goodLabellings_of_wellLabelled {n : ℕ} {w : Fin (n + 1) → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    (L : WellLabelledPlaneTree) (hLtree : L.tree = treeOfWord w)
    (hLsize : L.tree.size = n + 1) :
    (fun j : Fin (n + 1) =>
        L.label (L.tree.dfsEquiv ((finCongr hLsize).symm j))) ∈
      goodLabellings n (kOfFin w) := by
  have htw : treeWord L.tree = kOfFin w := by
    rw [hLtree, treeOfWord_treeWord hw]
  let zgood : Fin (n + 1) → ℤ := fun j =>
    L.label (L.tree.dfsEquiv ((finCongr hLsize).symm j))
  change zgood ∈ goodLabellings n (kOfFin w)
  have htoWord (j : Fin (n + 1)) :
      zgood j = wordLabel (treeWord L.tree) (treeBridge L) j.val := by
    simpa [zgood] using label_eq_wordLabel L ((finCongr hLsize).symm j)
  have hroot : zgood 0 = 0 := by
    rw [htoWord 0]
    exact wordLabel_zero_word (treeWord L.tree) (treeBridge L)
  have hlast : zgood (Fin.last n) = 0 := by
    rw [htoWord (Fin.last n)]
    have hv : (Fin.last n : Fin (n + 1)).val = L.tree.size - 1 := by
      simp [Fin.last, hLsize]
    rw [hv]
    exact wordLabel_treeWord_last_zero L.tree (by omega) (treeBridge L)
  have hadj : ∀ i : Fin n, zgood i.castSucc - 1 ≤ zgood i.succ := by
    intro i
    have hbin : ((finCongr hLsize).symm i.succ).val =
        ((finCongr hLsize).symm i.castSucc).val + 1 := by
      simp [Fin.succ, Fin.castSucc]
    exact label_sub_one_le L hbin
  have heq : ∀ (i j : Fin (n + 1)), i ≤ j →
      wordLoopDist (kOfFin w) i j = 0 → zgood i = zgood j := by
    intro i j hij hdist
    rw [htoWord i, htoWord j]
    have hzero' : wordLoopDist (treeWord L.tree) i.val j.val = 0 := by
      rw [htw]
      exact hdist
    exact wordLabel_eq_of_wordLoopDist_zero (treeWord L.tree) (treeBridge L) hij hzero'
  have hbounds := bounds_of_adjacent_zero hroot hlast hadj
  rw [goodLabellings]
  refine Finset.mem_filter.mpr ⟨?_, hroot, heq, hadj⟩
  rw [Finset.mem_Icc]
  exact ⟨fun j => (hbounds j).1, fun j => (hbounds j).2⟩

private lemma exists_wordLabelN_of_mem_goodLabellings {n : ℕ} {w : Fin (n + 1) → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    {z : Fin (n + 1) → ℤ} (hz : z ∈ goodLabellings n (kOfFin w)) :
    ∃ β : ∀ i : ℕ, LabelBridge (kOfFin w i), wordLabelN w β = z := by
  rw [goodLabellings] at hz
  obtain ⟨_, hz0, hzeq, hzadj⟩ := Finset.mem_filter.mp hz
  let t := treeOfWord w
  let hsize : t.size = n + 1 := treeOfWord_size hw
  let pos : t.Vertex → Fin (n + 1) := fun u => finCongr hsize (t.dfsEquiv.symm u)
  let lab : t.Vertex → ℤ := fun u => z (pos u)
  have hroot : lab ⟨[], PlaneTree.isVertex_nil t⟩ = 0 := by
    have hroot_fin : t.dfsEquiv (⟨0, t.size_pos⟩ : Fin t.size) =
        ⟨[], PlaneTree.isVertex_nil t⟩ := by
      apply Subtype.ext
      simpa using PlaneTree.dfsEquiv_zero_val t
    have hsymm : t.dfsEquiv.symm ⟨[], PlaneTree.isVertex_nil t⟩ = ⟨0, t.size_pos⟩ := by
      rw [← hroot_fin]
      exact t.dfsEquiv.symm_apply_apply _
    dsimp [lab, pos]
    rw [hsymm]
    have hcast : finCongr hsize ⟨0, t.size_pos⟩ = (0 : Fin (n + 1)) := by
      apply Fin.ext
      rfl
    rw [hcast]
    exact hz0
  have hfirst : ∀ (u : t.Vertex) (h : 0 < outdegree u),
      lab (childVertex u ⟨0, h⟩) ≥ lab u - 1 := by
    intro u h
    cases hsub : subtree u with
    | node ts =>
      let i0 : Fin (outdegree u) := ⟨0, h⟩
      have hjpos : (pos (childVertex u i0)).val = (pos u).val + 1 := by
        dsimp [pos, finCongr]
        rw [dfsEquiv_symm_childVertex_eq u hsub i0]
        simp [childStart, PlaneForest.size, i0]
      have hju : (pos u).val < n := by
        have hlt := (pos (childVertex u i0)).isLt
        omega
      have h := z_adjacent_pos hzadj (a := pos u)
        (b := pos (childVertex u i0)) (by simpa using hjpos.symm)
      simpa [lab] using h
  have hstep : ∀ (u : t.Vertex) (i : ℕ) (hi : i + 1 < outdegree u),
      lab (childVertex u ⟨i + 1, hi⟩) ≥ lab (childVertex u ⟨i, by omega⟩) - 1 := by
    intro u i hi
    cases hsub : subtree u with
    | node ts =>
      have hd : outdegree u = ts.length := by simp [outdegree, hsub]
      have hi_ts : i + 1 < ts.length := by rw [← hd]; exact hi
      have hi0_ts : i < ts.length := by omega
      let c : t.Vertex := childVertex u ⟨i, by omega⟩
      let cnext : t.Vertex := childVertex u ⟨i + 1, hi⟩
      have hc0 : (t.dfsEquiv.symm c).val =
          (t.dfsEquiv.symm u).val + childStart ts i :=
        dfsEquiv_symm_childVertex_eq u hsub ⟨i, by omega⟩
      have hc1 : (t.dfsEquiv.symm cnext).val =
          (t.dfsEquiv.symm u).val + childStart ts (i + 1) :=
        dfsEquiv_symm_childVertex_eq u hsub ⟨i + 1, hi⟩
      have hcs : childStart ts (i + 1) = childStart ts i + ts[i].size :=
        childStart_succ ts i hi0_ts
      have hsubc : subtree c = ts[i] :=
        subtree_childVertex_eq u hsub ⟨i, by omega⟩
      have hposnext : (pos cnext).val = (pos c).val + (subtree c).size := by
        dsimp [pos, finCongr, c, cnext]
        rw [hc1, hc0, hcs, hsubc]
        omega
      let s := (subtree c).size
      have hs_pos : 0 < s := PlaneTree.size_pos (subtree c)
      let rNat := (pos c).val + s - 1
      have hr_lt : rNat < n + 1 := by
        have hlt := (pos cnext).isLt
        omega
      let rFin : Fin (n + 1) := ⟨rNat, hr_lt⟩
      have hst : pos c ≤ rFin := by
        change (pos c).val ≤ rNat
        omega
      have hW : wordWalk (kOfFin w) (pos c).val = wordWalk (kOfFin w) rFin.val := by
        have h1 := wordWalk_kOfFin_tree hw (j := (pos c).val) (by have := (pos c).isLt; omega)
        have h2 := wordWalk_kOfFin_tree hw (j := rFin.val) (by have := rFin.isLt; omega)
        rw [h1, h2]
        have hr : rFin.val = (t.dfsEquiv.symm c).val + (subtree c).size - 1 := by
          dsimp [rFin, rNat, s, pos, finCongr]
        have hpc : (pos c).val = (t.dfsEquiv.symm c).val := rfl
        rw [hpc, hr]
        exact (lukasiewicz_fringe_last_eq c hs_pos).symm
      have hmin : ∀ r : ℕ, (pos c).val ≤ r → r ≤ rFin.val →
          wordWalk (kOfFin w) (pos c).val ≤ wordWalk (kOfFin w) r := by
        intro r hr1 hr2
        rw [wordWalk_kOfFin_tree hw (by have := (pos c).isLt; omega),
            wordWalk_kOfFin_tree hw (by omega)]
        exact fringe_le_lukasiewicz c (by dsimp [pos, finCongr] at hr1; exact hr1)
          (by dsimp [pos, finCongr, finCongr, rFin, rNat, s] at hr2 ⊢; omega)
      have hdist : wordLoopDist (kOfFin w) (pos c) rFin = 0 :=
        wordLoopDist_eq_zero_of_walk hst hW hmin
      have hzeq_cr : z (pos c) = z rFin := hzeq (pos c) rFin hst hdist
      have hadj_r := z_adjacent_pos hzadj (a := rFin) (b := pos cnext) (by
        change rNat + 1 = (pos cnext).val
        omega)
      have hmain : z (pos c) - 1 ≤ z (pos cnext) := by
        rw [hzeq_cr]
        exact hadj_r
      simpa [lab, c, cnext] using hmain
  have hlast : ∀ (u : t.Vertex) (h : 0 < outdegree u),
      lab (childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩) = lab u := by
    intro u h
    let L0 : WellLabelledPlaneTree :=
      { tree := t
        label := fun _ => 0
        label_root := rfl
        label_first := fun _ _ => by omega
        label_step := fun _ _ _ => by omega
        label_last := fun _ _ => rfl }
    let c := childVertex u ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩
    cases hsub : subtree u with
    | node ts =>
      have hd : outdegree u = ts.length := by simp [outdegree, hsub]
      have hle_index : t.dfsEquiv.symm u ≤ t.dfsEquiv.symm c := by
        change (t.dfsEquiv.symm u).val ≤ (t.dfsEquiv.symm c).val
        dsimp [c]
        rw [dfsEquiv_symm_childVertex_eq u hsub ⟨outdegree u - 1, Nat.sub_lt h zero_lt_one⟩]
        have hcs : 1 ≤ childStart ts (outdegree u - 1) := by
          unfold childStart
          omega
        omega
      have hproj : rightmostLeafProjection L0 (t.dfsEquiv.symm c) =
          rightmostLeafProjection L0 (t.dfsEquiv.symm u) := by
        simpa [L0, c] using rightmostLeafProjection_last_child L0 u h
      have hpair := (rightmostLeafProjection_eq_iff L0 hle_index).mp hproj.symm
      have htw : treeWord L0.tree = kOfFin w := by
        dsimp [L0, t]
        exact treeOfWord_treeWord hw
      have hW : wordWalk (kOfFin w) (t.dfsEquiv.symm u).val =
          wordWalk (kOfFin w) (t.dfsEquiv.symm c).val := by
        simpa [htw] using hpair.1
      have hmin : ∀ r : ℕ, (t.dfsEquiv.symm u).val ≤ r →
          r ≤ (t.dfsEquiv.symm c).val →
          wordWalk (kOfFin w) (t.dfsEquiv.symm u).val ≤ wordWalk (kOfFin w) r := by
        intro r hr1 hr2
        simpa [htw] using hpair.2 r hr1 hr2
      have hdist0 : wordLoopDist (kOfFin w) (t.dfsEquiv.symm u).val
          (t.dfsEquiv.symm c).val = 0 :=
        wordLoopDist_eq_zero_of_walk (show (t.dfsEquiv.symm u).val ≤ (t.dfsEquiv.symm c).val
          from hle_index) hW hmin
      have hdist : wordLoopDist (kOfFin w) (pos u) (pos c) = 0 := by
        dsimp [pos, finCongr]
        exact hdist0
      have hst : pos u ≤ pos c := by
        change (pos u).val ≤ (pos c).val
        dsimp [pos, finCongr]
        exact hle_index
      have hzc : z (pos u) = z (pos c) := hzeq (pos u) (pos c) hst hdist
      simpa [lab, c] using hzc.symm
  let L : WellLabelledPlaneTree :=
    { tree := t
      label := lab
      label_root := hroot
      label_first := hfirst
      label_step := hstep
      label_last := hlast }
  have hval (j : Fin (n + 1)) :
      z j = L.label (L.tree.dfsEquiv (finCongr (treeOfWord_size hw).symm j)) := by
    dsimp only [L]
    change z j = z (finCongr hsize
      (t.dfsEquiv.symm (t.dfsEquiv (finCongr (treeOfWord_size hw).symm j))))
    rw [t.dfsEquiv.symm_apply_apply]
    congr 1
  obtain ⟨β, hβ⟩ := bridgeChoicesOfWord_surjective hw (labelBridgeAt L)
  refine ⟨β, ?_⟩
  funext j
  have h := label_labelledOfBridgesWord hw β j
  rw [hβ] at h
  have hlabel : labelOfChoices (labelBridgeAt L) = L.label := by
    funext u
    exact labelOfChoices_labelBridgeAt L u
  have h' : (labelledOfBridges_word (labelBridgeAt L)).label
        ((labelledOfBridges_word (labelBridgeAt L)).tree.dfsEquiv
          (finCongr (treeOfWord_size hw).symm j)) =
      L.label (L.tree.dfsEquiv (finCongr (treeOfWord_size hw).symm j)) := by
    exact congrFun hlabel _
  dsimp [wordLabelN]
  rw [hval j]
  exact h.symm.trans h'

private lemma mem_goodLabellings_of_wordLabelN {n : ℕ} {w : Fin (n + 1) → ℕ}
    (hw : IsTreeExcursion (stepsOfFin w))
    (β : ∀ i : ℕ, LabelBridge (kOfFin w i)) :
    wordLabelN w β ∈ goodLabellings n (kOfFin w) := by
  let L := labelledOfBridges_word (bridgeChoicesOfWord hw β)
  have h := mem_goodLabellings_of_wellLabelled (n := n) (w := w) hw L rfl (treeOfWord_size hw)
  have hv : (fun j : Fin (n + 1) =>
      L.label (L.tree.dfsEquiv ((finCongr (treeOfWord_size hw)).symm j))) =
      wordLabelN w β := by
    funext j
    simpa [L, wordLabelN] using label_labelledOfBridgesWord hw β j
  rwa [hv] at h

/-- The labels built from independent uniform bridges on the cycles are uniform among the good labellings. -/
theorem map_labelLaw_eq_uniform_goodLabellings {n : ℕ} (x : Fin (n + 1) → ℕ)
    (hx : ∑ i, x i = n) :
    (labelLaw (bridgeExcursionWord x)).map (fun (z : ℕ → ℤ) (i : Fin (n + 1)) => z i) =
      Measure.uniformOfFinset (goodLabellings n (bridgeExcursionWord x)) := by
  let w : Fin (n + 1) → ℕ := rotFin x 1
  have hx' : ∑ i, x i + 1 = n + 1 := by omega
  have hw : IsTreeExcursion (stepsOfFin w) :=
    isTreeExcursion_stepsOfFin_rotFin x hx' 1
  have hkw : bridgeExcursionWord x = kOfFin w := rotatedWord_eq_kOfFin x 1
  rw [hkw]
  let G := goodLabellings n (kOfFin w)
  have hrange : ∀ v : Fin (n + 1) → ℤ, v ∈ G ↔ ∃ β, wordLabelN w β = v := by
    intro v
    constructor
    · intro hv
      exact exists_wordLabelN_of_mem_goodLabellings hw hv
    · rintro ⟨β, rfl⟩
      exact mem_goodLabellings_of_wordLabelN hw β
  let e := piLabelBridgeEquiv w
  let labelFin : (∀ i : Fin (n + 1), LabelBridge (w i)) → (Fin (n + 1) → ℤ) :=
    fun γ j => wordLabel (kOfFin w) (e.symm γ) j
  have hlabelFin_inj : Function.Injective labelFin := by
    intro γ1 γ2 h
    have hβ : wordLabelN w (e.symm γ1) = wordLabelN w (e.symm γ2) := by
      funext j
      exact congrFun h j
    have hγ := congrArg e (wordLabelN_injective hw hβ)
    simpa [e] using hγ
  have himage : Finset.univ.image labelFin = G := by
    ext v
    rw [Finset.mem_image]
    constructor
    · rintro ⟨γ, _, rfl⟩
      exact (hrange (labelFin γ)).mpr ⟨e.symm γ, rfl⟩
    · intro hv
      obtain ⟨β, hβv⟩ := (hrange v).mp hv
      refine ⟨e β, Finset.mem_univ _, ?_⟩
      funext j
      have h := congrFun hβv j
      simpa [labelFin, e, wordLabelN] using h
  have hcard : G.card = ∏ i : Fin (n + 1), Fintype.card (LabelBridge (w i)) := by
    rw [← himage, Finset.card_image_of_injective _ hlabelFin_inj, Finset.card_univ,
      Fintype.card_pi]
  refine Measure.ext_of_singleton ?_
  intro v
  change labelLawN (n + 1) (kOfFin w) {v} = Measure.uniformOfFinset G {v}
  rw [labelLawN_apply_singleton hw v]
  by_cases hv : v ∈ G
  · have hex : ∃ β, wordLabelN w β = v := (hrange v).mp hv
    rw [dite_eq_left hex, Measure.uniformOfFinset_apply_singleton_of_mem hv]
    rw [infinitePi_labelBridge_singleton w hex.choose]
    have hprod : (∏ i : Fin (n + 1),
          (Fintype.card (LabelBridge (w i)) : ℝ≥0∞))⁻¹ =
        ∏ i : Fin (n + 1), (Fintype.card (LabelBridge (w i)) : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.prod_inv_distrib]
      refine Set.pairwise_of_forall _ _ (fun i j => ?_)
      exact Or.inl (by
        have hpos : 0 < Fintype.card (LabelBridge (w i)) := Fintype.card_pos
        exact_mod_cast (Nat.ne_of_gt hpos))
    have hcardE : (G.card : ℝ≥0∞) =
        ∏ i : Fin (n + 1), (Fintype.card (LabelBridge (w i)) : ℝ≥0∞) := by
      rw [hcard, Nat.cast_prod]
    rw [← hprod, hcardE]
  · have hno : ¬ ∃ β, wordLabelN w β = v := fun h => hv ((hrange v).mpr h)
    rw [dite_eq_right hno, Measure.uniformOfFinset_apply_singleton_of_notMem hv]

end LevyMaps
