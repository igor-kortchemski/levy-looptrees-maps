module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Proofs.Looptree.ContractedDistance
public import LevyMaps.Proofs.Theorem12.CodeSpace
public import LevyMaps.Proofs.Theorem12.MapCover
public import LevyMaps.Proofs.Theorem12.WordModulus
public import BGW.Skorokhod.VervaatStep
public import BGW.Tree.Excursion
public import BGW.Looptrees.Cactus

/-!
# The discrete looptree and the space coded by a continuous distance
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical


private def arrFin {N : ℕ} (x : Fin N → ℕ) (p : Equiv.Perm (Fin N)) : Fin N → ℕ :=
  fun i => x (p i)

private noncomputable def rotFin {N : ℕ} (x : Fin N → ℕ) (p : Equiv.Perm (Fin N)) : Fin N → ℕ :=
  fun i => x (rotatePerm p (minIndex x p) i)

private def stepsOfFin {N : ℕ} (w : Fin N → ℕ) : List ℤ :=
  List.ofFn fun i : Fin N => (w i : ℤ) - 1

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
    ((finRotate n ^ m) i : Fin n) = ((i : ℕ) + m) % n := by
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
  obtain ⟨t, ht, _⟩ := (BGW.PlaneTree.isTreeExcursion_iff_existsUnique (stepsOfFin w)).mp hw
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

private lemma treeWord_eq_outdegree (t : PlaneTree) (i : Fin t.size) :
    treeWord t i.1 = BGW.RandomMaps.outdegree (t.dfsEquiv i) := by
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
  rw [BGW.RandomMaps.fringe_subtree] at h
  simp only [Option.map_some, Option.some.injEq] at h
  unfold treeWord
  rw [List.getD_eq_getElem _ _ (by exact hj)]
  rw [BGW.RandomMaps.outdegree_eq_rootDegree (t.dfsEquiv i)]
  exact h.symm

private lemma outdegree_eq_zero_iff_isLeaf {t : PlaneTree} (u : t.Vertex) :
    BGW.RandomMaps.outdegree u = 0 ↔ t.IsLeaf u.1 := by
  constructor
  · intro hzero
    have hroot : (BGW.RandomMaps.subtree u).rootDegree = 0 := by
      rw [← BGW.RandomMaps.outdegree_eq_rootDegree u, hzero]
    have hch : (BGW.RandomMaps.subtree u).children = [] :=
      List.length_eq_zero_iff.mp (by simpa [PlaneTree.rootDegree] using hroot)
    have hsub : BGW.RandomMaps.subtree u = PlaneTree.leaf := by
      apply PlaneTree.ext
      simp [PlaneTree.leaf, hch]
    unfold PlaneTree.IsLeaf
    rw [BGW.RandomMaps.fringe_subtree u, hsub]
  · intro hleaf
    unfold PlaneTree.IsLeaf at hleaf
    have hsub : BGW.RandomMaps.subtree u = PlaneTree.leaf := by
      have h1 := BGW.RandomMaps.fringe_subtree u
      rw [hleaf] at h1
      exact (Option.some.inj h1).symm
    rw [BGW.RandomMaps.outdegree_eq_rootDegree, hsub]
    simp [PlaneTree.leaf]

private def loopVisits (n : ℕ) (w : ℕ → ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun i => w i == 0

private def loopVisitPos (n : ℕ) (w : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else (loopVisits n w).getD (i - 1) 0

private lemma loopVisits_length (n : ℕ) (w : ℕ → ℕ) :
    (loopVisits n w).length = zeroCount w (n + 1) := by
  have hnodup : (loopVisits n w).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hcard := List.toFinset_card_of_nodup hnodup
  have hset : (loopVisits n w).toFinset =
      (Finset.range (n + 1)).filter (fun i => w i = 0) := by
    ext i
    simp [loopVisits, List.mem_toFinset]
  rw [← hcard, hset]
  rfl

private lemma loopVisitPos_succ {n : ℕ} {w : ℕ → ℕ} {i : ℕ}
    (hi : i < (loopVisits n w).length) :
    loopVisitPos n w (i + 1) = (loopVisits n w)[i]'hi := by
  unfold loopVisitPos
  rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  exact List.getD_eq_getElem _ _ hi

private lemma wordLooptreeMatrix_eq_gridMatrix (n : ℕ) (r : ℝ) (w : ℕ → ℕ) :
    wordLooptreeMatrix n r w =
      gridMatrix (zeroCount w (n + 1)) fun i j =>
        wordLoopDist w (loopVisitPos n w (min i j))
          (loopVisitPos n w (max i j)) / r := by
  unfold wordLooptreeMatrix
  dsimp only
  rw [show (List.filter (fun i => w i == 0) (List.range (n + 1))).length =
      zeroCount w (n + 1) from loopVisits_length n w]
  rfl

private noncomputable def nodeUnitPos (n : ℕ) (hn : 0 < n) (i : ℕ) (hi : i ≤ n) : I :=
  ⟨(i : ℝ) / n, div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg n),
    (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hi)⟩

private lemma nodeUnitPos_coe {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    (nodeUnitPos n hn i hi : ℝ) = (i : ℝ) / n :=
  rfl

private noncomputable def nodeBin (Z : ℕ) (hZ : 0 < Z) (q : Fin Z) : Set I :=
  Ioc (nodeUnitPos Z hZ q.1 (Nat.le_of_lt q.2))
    (nodeUnitPos Z hZ (q.1 + 1) (Nat.succ_le_of_lt q.2))

private lemma gridMatrix_div {n : ℕ} (hn : 0 < n) (x : ℕ → ℕ → ℝ) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) :
    gridMatrix n x (nodeUnitPos n hn i hi, nodeUnitPos n hn j hj) = x i j := by
  have h1 : gridMatrix n x (nodeUnitPos n hn i hi, nodeUnitPos n hn j hj) =
      gridPath n (fun l => gridPath n (x l) (nodeUnitPos n hn j hj)) (nodeUnitPos n hn i hi) := by
    change ∑ l ∈ Finset.range (n + 1), ∑ l' ∈ Finset.range (n + 1),
        gridWeight n l (nodeUnitPos n hn i hi) * gridWeight n l' (nodeUnitPos n hn j hj) * x l l' =
      ∑ l ∈ Finset.range (n + 1),
        gridWeight n l (nodeUnitPos n hn i hi) *
          ∑ l' ∈ Finset.range (n + 1), gridWeight n l' (nodeUnitPos n hn j hj) * x l l'
    simp only [Finset.mul_sum, mul_assoc]
  rw [h1, gridPath_div hn _ _ rfl, gridPath_div hn _ _ rfl]

private lemma wordLooptreeMatrix_grid {n : ℕ} {r : ℝ} {w : ℕ → ℕ} {K : ℕ}
    (hK : 0 < K) (hK_eq : K = zeroCount w (n + 1)) {i j : ℕ} (hi : i ≤ K) (hj : j ≤ K) :
    wordLooptreeMatrix n r w
        (nodeUnitPos K hK i hi, nodeUnitPos K hK j hj) =
      wordLoopDist w (loopVisitPos n w (min i j))
        (loopVisitPos n w (max i j)) / r := by
  rw [wordLooptreeMatrix_eq_gridMatrix, ← hK_eq]
  exact gridMatrix_div hK _ hi hj

private lemma volume_nodeBin {Z : ℕ} (hZ : 0 < Z) (q : Fin Z) :
    volume (nodeBin Z hZ q) = (Z : ENNReal)⁻¹ := by
  unfold nodeBin
  rw [unitInterval.volume_Ioc]
  have hsub : ((nodeUnitPos Z hZ (q.1 + 1) (Nat.succ_le_of_lt q.2) : I) : ℝ) -
      ((nodeUnitPos Z hZ q.1 (Nat.le_of_lt q.2) : I) : ℝ) = 1 / (Z : ℝ) := by
    rw [nodeUnitPos_coe hZ (Nat.succ_le_of_lt q.2),
      nodeUnitPos_coe hZ (Nat.le_of_lt q.2), ← sub_div]
    congr 1
    push_cast
    ring
  rw [hsub, one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hZ)]
  simp

private lemma volume_node_biUnion_bins {Z : ℕ} (hZ : 0 < Z) (s : Finset (Fin Z)) :
    volume (⋃ q ∈ s, nodeBin Z hZ q) = (s.card : ENNReal) / (Z : ENNReal) := by
  have hdisj : PairwiseDisjoint (s : Set (Fin Z)) (nodeBin Z hZ) := by
    intro q _ r _ hqr
    rw [Function.onFun, Set.disjoint_left]
    intro u huq hur
    rcases lt_or_gt_of_ne hqr with hlt | hgt
    · have hle : q.1 + 1 ≤ r.1 := Nat.succ_le_of_lt hlt
      have h1 : (u : ℝ) ≤ (nodeUnitPos Z hZ (q.1 + 1) (Nat.succ_le_of_lt q.2) : ℝ) := by
        exact_mod_cast huq.2
      have h2 : (nodeUnitPos Z hZ r.1 (Nat.le_of_lt r.2) : ℝ) < (u : ℝ) := by
        exact_mod_cast hur.1
      have hle' : (nodeUnitPos Z hZ (q.1 + 1) (Nat.succ_le_of_lt q.2) : ℝ) ≤
          (nodeUnitPos Z hZ r.1 (Nat.le_of_lt r.2) : ℝ) := by
        rw [nodeUnitPos_coe hZ (Nat.succ_le_of_lt q.2),
          nodeUnitPos_coe hZ (Nat.le_of_lt r.2)]
        gcongr
      linarith
    · have hle : r.1 + 1 ≤ q.1 := Nat.succ_le_of_lt hgt
      have h1 : (u : ℝ) ≤ (nodeUnitPos Z hZ (r.1 + 1) (Nat.succ_le_of_lt r.2) : ℝ) := by
        exact_mod_cast hur.2
      have h2 : (nodeUnitPos Z hZ q.1 (Nat.le_of_lt q.2) : ℝ) < (u : ℝ) := by
        exact_mod_cast huq.1
      have hle' : (nodeUnitPos Z hZ (r.1 + 1) (Nat.succ_le_of_lt r.2) : ℝ) ≤
          (nodeUnitPos Z hZ q.1 (Nat.le_of_lt q.2) : ℝ) := by
        rw [nodeUnitPos_coe hZ (Nat.succ_le_of_lt r.2),
          nodeUnitPos_coe hZ (Nat.le_of_lt q.2)]
        gcongr
      linarith
  rw [measure_biUnion_finset hdisj (fun q _ => measurableSet_Ioc)]
  simp_rw [volume_nodeBin hZ]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private lemma nodeBin_dist {K : ℕ} (hK : 0 < K) (q : Fin K) {s : I}
    (hs : s ∈ nodeBin K hK q) :
    |(s : ℝ) - (nodeUnitPos K hK (q.1 + 1) (Nat.succ_le_of_lt q.2) : ℝ)| ≤ 1 / K := by
  have hlow : ((q.1 : ℕ) : ℝ) / K < (s : ℝ) := by
    have h := hs.1
    have h' : (nodeUnitPos K hK q.1 (Nat.le_of_lt q.2) : ℝ) < (s : ℝ) := by exact_mod_cast h
    rwa [nodeUnitPos_coe] at h'
  have hhigh : (s : ℝ) ≤ ((q.1 + 1 : ℕ) : ℝ) / K := by
    have h := hs.2
    have h' : (s : ℝ) ≤ (nodeUnitPos K hK (q.1 + 1) (Nat.succ_le_of_lt q.2) : ℝ) := by
      exact_mod_cast h
    rwa [nodeUnitPos_coe] at h'
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [nodeUnitPos_coe, abs_sub_comm]
  have hnonneg : 0 ≤ ((q.1 + 1 : ℕ) : ℝ) / K - (s : ℝ) := by linarith
  rw [abs_of_nonneg hnonneg]
  have hcast : ((q.1 + 1 : ℕ) : ℝ) = (q.1 : ℝ) + 1 := by push_cast; ring
  rw [hcast, add_div, one_div]
  linarith

private lemma nodeBin_of_pos {K : ℕ} (hK : 0 < K) {s : I} (hs : 0 < (s : ℝ)) :
    ∃ q : Fin K, s ∈ nodeBin K hK q := by
  let qNat : ℕ := ⌈(K : ℝ) * (s : ℝ)⌉₊
  have hq1 : 1 ≤ qNat := Nat.one_le_ceil_iff.mpr (mul_pos (by exact_mod_cast hK) hs)
  have hqK : qNat ≤ K := by
    rw [Nat.ceil_le]
    simpa using mul_le_mul_of_nonneg_left s.2.2 (show (0 : ℝ) ≤ K by positivity)
  let q0 : Fin K := ⟨qNat - 1, by omega⟩
  have hq0succ : q0.1 + 1 = qNat := by dsimp [q0]; omega
  have hlow_s : ((qNat - 1 : ℕ) : ℝ) / K < (s : ℝ) := by
    have hceil_lt : ((qNat - 1 : ℕ) : ℝ) < (K : ℝ) * (s : ℝ) :=
      Nat.add_one_le_ceil_iff.mp (by omega)
    rw [div_lt_iff₀ (show (0 : ℝ) < K by exact_mod_cast hK)]
    calc
      ((qNat - 1 : ℕ) : ℝ) < (K : ℝ) * (s : ℝ) := hceil_lt
      _ = (s : ℝ) * (K : ℝ) := by ring
  have hhigh_s : (s : ℝ) ≤ (qNat : ℝ) / K := by
    have hceil_le : (K : ℝ) * (s : ℝ) ≤ (qNat : ℝ) := Nat.le_ceil _
    rw [le_div_iff₀ (show (0 : ℝ) < K by exact_mod_cast hK)]
    calc
      (s : ℝ) * (K : ℝ) = (K : ℝ) * (s : ℝ) := by ring
      _ ≤ (qNat : ℝ) := hceil_le
  refine ⟨q0, ?_⟩
  rw [nodeBin]
  constructor
  · have h1 : (nodeUnitPos K hK q0.1 (Nat.le_of_lt q0.2) : ℝ) < (s : ℝ) := by
      rw [nodeUnitPos_coe]
      simpa [q0] using hlow_s
    exact_mod_cast h1
  · have h2 : (s : ℝ) ≤ (nodeUnitPos K hK (q0.1 + 1) (Nat.succ_le_of_lt q0.2) : ℝ) := by
      rw [nodeUnitPos_coe, hq0succ]
      exact hhigh_s
    exact_mod_cast h2

/-- The rescaled looptree of an excursion word is close to the space coded by a continuous
pseudo-distance that is close to its distance matrix. -/
theorem dist_rescaledWordLooptree_codeSpace_le {n : ℕ} (x : Fin (n + 1) → ℕ) (hx : ∑ i, x i = n)
    {r : ℝ} (hr : 0 < r) {d : C(I × I, ℝ)} (hd : d ∈ pseudometricCodes) {δ ε : ℝ}
    (hδ : ∀ z : I × I, |wordLooptreeMatrix n r (bridgeExcursionWord x) z - d z| ≤ δ)
    (hε : ∀ s t : I, |(s : ℝ) - t| ≤ 1 / zeroCount (bridgeExcursionWord x) (n + 1) → d (s, t) ≤ ε) :
    dist (rescaledWordLooptree n r hr (bridgeExcursionWord x)) (codeSpace d) ≤ 4 * (δ + ε) := by
  set w : ℕ → ℕ := bridgeExcursionWord x with hw_eq
  let N : ℕ := n + 1
  let wF : Fin N → ℕ := rotFin x 1
  let t : PlaneTree := treeOfWord wF
  have hx' : ∑ i, x i + 1 = N := by
    dsimp [N]; omega
  have hwF_exc : IsTreeExcursion (stepsOfFin wF) :=
    isTreeExcursion_stepsOfFin_rotFin x hx' 1
  have ht_inc : t.increments = stepsOfFin wF := treeOfWord_increments hwF_exc
  have ht_size : t.size = N := treeOfWord_size hwF_exc
  have ht_deg : t.degrees = List.ofFn wF := treeOfWord_degrees hwF_exc
  have htw_k : treeWord t = kOfFin wF := by
    dsimp [t]
    exact treeOfWord_treeWord hwF_exc
  have hk_eq : kOfFin wF = w := by
    rw [hw_eq]
    exact (rotatedWord_eq_kOfFin x 1).symm
  have htw : treeWord t = w := htw_k.trans hk_eq
  have hw_apply (i : Fin N) : w i.1 = wF i := by
    have hw_eq_k : w = kOfFin wF := hk_eq.symm
    rw [hw_eq_k]
    exact kOfFin_apply_lt wF i.isLt
  have hsteps : List.ofFn (fun i : Fin N => (w i.1 : ℤ) - 1) = t.increments := by
    rw [ht_inc]
    unfold stepsOfFin
    congr 1
    funext i
    rw [hw_apply i]
  have hres : rescaledWordLooptree n r hr w =
      MeasuredGHSpace.scale r⁻¹ (inv_pos.mpr hr) (discreteLooptree t) := by
    unfold rescaledWordLooptree
    dsimp only
    have hex : ∃ t0 : PlaneTree,
        t0.increments = List.ofFn (fun i : Fin (n + 1) => (w i.1 : ℤ) - 1) :=
      ⟨t, by simpa [N] using hsteps.symm⟩
    rw [dite_eq_left hex]
    have hchoice : hex.choose = t := by
      apply PlaneTree.increments_injective
      rw [hex.choose_spec]
      exact hsteps
    rw [hchoice]
  let K : ℕ := zeroCount w (n + 1)
  let visits := loopVisits n w
  have hvisits_len : visits.length = K := loopVisits_length n w
  have hvisits_nodup : visits.Nodup := List.Nodup.filter _ List.nodup_range
  have hvisits_pair : visits.Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  let vposIndex : Fin K → ℕ := fun q =>
    visits[q.1]'(by rw [hvisits_len]; exact q.2)
  have hvposIndex_mem (q : Fin K) : vposIndex q ∈ visits :=
    List.mem_iff_getElem.mpr ⟨q.1, by rw [hvisits_len]; exact q.2, rfl⟩
  let vpos : Fin K → Fin (n + 1) := fun q =>
    ⟨vposIndex q, by
      have hmem := hvposIndex_mem q
      have h1 : vposIndex q ∈ List.range (n + 1) := (List.mem_filter.mp hmem).1
      simpa using (List.mem_range.mp h1)⟩
  have hvpos_w (q : Fin K) : w (vpos q).1 = 0 := by
    change w (vposIndex q) = 0
    simpa using (List.mem_filter.mp (hvposIndex_mem q)).2
  have hvpos_mono {q q' : Fin K} (h : q ≤ q') : vpos q ≤ vpos q' := by
    have hle : q.1 ≤ q'.1 := Fin.le_def.mp h
    by_cases heq : q.1 = q'.1
    · have : q = q' := Fin.ext heq
      rw [this]
    · have hlt : q.1 < q'.1 := lt_of_le_of_ne hle heq
      have hlt_val : vposIndex q < vposIndex q' := by
        exact (List.pairwise_iff_getElem.mp hvisits_pair)
          q.1 q'.1 (by rw [hvisits_len]; exact q.2)
          (by rw [hvisits_len]; exact q'.2) hlt
      exact Fin.le_def.mpr (Nat.le_of_lt hlt_val)
  let vposT : Fin K → Fin t.size := fun q => Fin.cast ht_size.symm (vpos q)
  let eFun : Fin K → BGW.Looptrees.ContractedLoopPoint t := fun q =>
    BGW.Looptrees.toContracted t ⟨t.dfsEquiv (vposT q)⟩
  have hleaf_e (q : Fin K) : t.IsLeaf (t.dfsEquiv (vposT q)).1 := by
    rw [← outdegree_eq_zero_iff_isLeaf]
    rw [← treeWord_eq_outdegree t (vposT q), htw]
    exact hvpos_w q
  have heFun_inj : Function.Injective eFun := by
    intro q q' h
    dsimp [eFun] at h
    let Lq : BGW.Looptrees.LeafPoint t := ⟨t.dfsEquiv (vposT q), hleaf_e q⟩
    let Lq' : BGW.Looptrees.LeafPoint t := ⟨t.dfsEquiv (vposT q'), hleaf_e q'⟩
    have hleaf : Lq = Lq' := BGW.Looptrees.leafToContracted_injective t h
    have hdfs : t.dfsEquiv (vposT q) = t.dfsEquiv (vposT q') := congrArg Subtype.val hleaf
    have hvT : vposT q = vposT q' := t.dfsEquiv.injective hdfs
    have hv : vpos q = vpos q' := Fin.ext (by simpa [vposT] using congrArg Fin.val hvT)
    have hval : vposIndex q = vposIndex q' := congrArg Fin.val hv
    have hidx : q.1 = q'.1 :=
      (List.Nodup.getElem_inj_iff hvisits_nodup).mp hval
    exact Fin.ext hidx
  have heFun_surj : Function.Surjective eFun := by
    intro q
    let lf : BGW.Looptrees.LeafPoint t := BGW.Looptrees.contractedLoopPointEquivLeaf t q
    let iT : Fin t.size := t.dfsEquiv.symm lf.1
    have hiT_apply : t.dfsEquiv iT = lf.1 := t.dfsEquiv.apply_symm_apply lf.1
    let i : Fin (n + 1) := Fin.cast ht_size iT
    have hi_val : i.1 = iT.1 := rfl
    have hi_w : w i.1 = 0 := by
      have htree : treeWord t iT.1 = w iT.1 := congrFun htw iT.1
      have hout : treeWord t iT.1 = BGW.RandomMaps.outdegree (t.dfsEquiv iT) :=
        treeWord_eq_outdegree t iT
      have hleaf : t.IsLeaf (t.dfsEquiv iT).1 := by
        simpa [hiT_apply] using lf.2
      have hzero := (outdegree_eq_zero_iff_isLeaf (t.dfsEquiv iT)).mpr hleaf
      have : w iT.1 = 0 := by rw [← htree, hout]; exact hzero
      simpa [hi_val] using this
    have hi_mem : i.1 ∈ visits := by
      simp [visits, loopVisits, List.mem_range, i.isLt, hi_w]
    obtain ⟨q', hq'lt, hq'eq⟩ := List.mem_iff_getElem.mp hi_mem
    have hq'K : q' < K := by rw [← hvisits_len]; exact hq'lt
    let qf : Fin K := ⟨q', hq'K⟩
    refine ⟨qf, ?_⟩
    have hvpos_val : (vpos qf).1 = i.1 := by
      change vposIndex qf = i.1
      exact hq'eq
    have hvT_eq : vposT qf = iT := by
      apply Fin.ext
      change (vpos qf).1 = iT.1
      rw [hvpos_val, hi_val]
    have hdfs_eq : t.dfsEquiv (vposT qf) = lf.1 := by
      rw [hvT_eq, hiT_apply]
    dsimp [eFun]
    rw [hdfs_eq]
    change BGW.Looptrees.leafToContracted t lf = q
    exact BGW.Looptrees.leafToContracted_contractedLoopPointEquivLeaf t q
  let e : Fin K ≃ BGW.Looptrees.ContractedLoopPoint t :=
    Equiv.ofBijective eFun ⟨heFun_inj, heFun_surj⟩
  have hsum_deg : (List.ofFn wF).sum = n := by
    have h := PlaneTree.sum_degrees_add_one t
    rw [ht_deg, ht_size] at h
    dsimp [N] at h
    omega
  have hsum_w : ∑ i : Fin (n + 1), w i.1 = n := by
    have h1 : ∑ i : Fin (n + 1), w i.1 = ∑ i : Fin N, wF i := by
      apply Finset.sum_congr rfl
      intro i _
      exact hw_apply i
    have h2 : ∑ i : Fin N, wF i = (List.ofFn wF).sum := by
      rw [List.sum_ofFn]
    calc
      ∑ i : Fin (n + 1), w i.1 = ∑ i : Fin N, wF i := h1
      _ = (List.ofFn wF).sum := h2
      _ = n := hsum_deg
  have hK : 0 < K := by
    by_contra hnot
    have hnozero : ∀ i : Fin (n + 1), w i.1 ≠ 0 := by
      intro i hi
      apply hnot
      dsimp [K, zeroCount]
      exact Finset.card_pos.mpr ⟨i.1, by simp [i.isLt, hi]⟩
    have hge : ∀ i : Fin (n + 1), 1 ≤ w i.1 := fun i =>
      Nat.one_le_iff_ne_zero.mpr (hnozero i)
    have hle : (n + 1 : ℕ) ≤ ∑ i : Fin (n + 1), w i.1 := by
      calc
        (n + 1 : ℕ) = ∑ _i : Fin (n + 1), 1 := by simp
        _ ≤ ∑ i : Fin (n + 1), w i.1 := Finset.sum_le_sum fun i _ => hge i
    omega
  have hε_nonneg : 0 ≤ ε := by
    have h := hε 0 0 (by
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
      have h0 : |((0 : I) : ℝ) - ((0 : I) : ℝ)| = 0 := by simp
      rw [h0, show zeroCount w (n + 1) = K from rfl]
      exact div_nonneg zero_le_one hKpos.le)
    simpa [hd.1 0] using h
  have hmat0 : wordLooptreeMatrix n r w (0, 0) = 0 := by
    have h0pos : nodeUnitPos K hK 0 (Nat.zero_le K) = (0 : I) := by
      apply Subtype.ext
      rw [nodeUnitPos_coe]
      simp
    rw [← h0pos]
    have hK_eq : K = zeroCount w (n + 1) := rfl
    rw [wordLooptreeMatrix_grid hK hK_eq (Nat.zero_le K) (Nat.zero_le K)]
    simp [wordLoopDist_self]
  have hδ_nonneg : 0 ≤ δ := by
    have h := hδ (0, 0)
    rw [hmat0, hd.1 0] at h
    simpa using h
  let X0 := BGW.Looptrees.ContractedLoopPoint t
  let nodeFintypeX0 : Fintype X0 := Fintype.ofFinite X0
  let nodeMeasurableSpaceX0 : MeasurableSpace X0 := borel X0
  let nodeBorelSpaceX0 : BorelSpace X0 := ⟨rfl⟩
  let μ0 : Measure X0 := Measure.uniformOfFinset (Finset.univ : Finset X0)
  let nodeIsProbμ0 : IsProbabilityMeasure μ0 := isProbabilityMeasure_uniformOfFinset_univ
  let C0 : CompactMeasuredSpace.{0} :=
    CompactMeasuredSpace.of X0 ⟨μ0, isProbabilityMeasure_uniformOfFinset_univ⟩
  have hdisc : discreteLooptree t = toMeasuredGHSpace C0 := by
    unfold discreteLooptree C0
    rfl
  let sc : Set.Ioi (0 : ℝ) := ⟨r⁻¹, inv_pos.mpr hr⟩
  let X := ScaledMetric sc X0
  let μX : Measure X := μ0.map (ScaledMetric.toScaled sc)
  let nodeIsProbμX : IsProbabilityMeasure μX := by
    dsimp [μX]
    infer_instance
  let ddf : CodedMetricMeasure.ContinuousPseudometric I := codePseudometric d hd
  let Y := CodedMetricMeasure.Space ddf
  let π : I → Y := CodedMetricMeasure.project ddf
  let ν : Measure Y := CodedMetricMeasure.volumeMeasure ddf
  let nodeIsProbν : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  have hν_eq : ν = (volume : Measure I).map π := rfl
  have hπ_meas : Measurable π := CodedMetricMeasure.measurable_project ddf
  let gp : Fin K → Y := fun q =>
    π (nodeUnitPos K hK (q.1 + 1) (Nat.succ_le_of_lt q.2))
  let f : X → Y := fun x =>
    gp (e.symm (ScaledMetric.ofScaled sc x))
  have hf : Measurable f := by
    let nodeFiniteX : Finite X := Finite.of_equiv X0 (ScaledMetric.equiv sc X0)
    exact measurable_of_finite f
  have hpos_vpos (q : Fin K) : loopVisitPos n w (q.1 + 1) = (vpos q).1 := by
    rw [loopVisitPos_succ (by rw [hvisits_len]; exact q.2)]
  have hmatrix_dist (q q' : Fin K) :
      wordLooptreeMatrix n r w
          (nodeUnitPos K hK (q.1 + 1) (Nat.succ_le_of_lt q.2),
           nodeUnitPos K hK (q'.1 + 1) (Nat.succ_le_of_lt q'.2)) =
        dist (e q) (e q') / r := by
    have hK_eq : K = zeroCount w (n + 1) := rfl
    rw [wordLooptreeMatrix_grid hK hK_eq (Nat.succ_le_of_lt q.2) (Nat.succ_le_of_lt q'.2)]
    rcases le_total q.1 q'.1 with hle | hle
    · have hm : min (q.1 + 1) (q'.1 + 1) = q.1 + 1 := by omega
      have hM : max (q.1 + 1) (q'.1 + 1) = q'.1 + 1 := by omega
      rw [hm, hM, hpos_vpos, hpos_vpos]
      have hqle : q ≤ q' := Fin.le_def.mpr hle
      have hvle : vpos q ≤ vpos q' := hvpos_mono hqle
      have hvleT : vposT q ≤ vposT q' :=
        Fin.le_def.mpr (by simpa [vposT] using Fin.le_def.mp hvle)
      have hwdist := wordLoopDist_eq_contracted_dist t (vposT q) (vposT q') hvleT
      rw [htw] at hwdist
      change wordLoopDist w (vposT q).1 (vposT q').1 / r = dist (e q) (e q') / r
      rw [hwdist]
      rfl
    · have hm : min (q.1 + 1) (q'.1 + 1) = q'.1 + 1 := by omega
      have hM : max (q.1 + 1) (q'.1 + 1) = q.1 + 1 := by omega
      rw [hm, hM, hpos_vpos, hpos_vpos]
      have hqle : q' ≤ q := Fin.le_def.mpr hle
      have hvle : vpos q' ≤ vpos q := hvpos_mono hqle
      have hvleT : vposT q' ≤ vposT q :=
        Fin.le_def.mpr (by simpa [vposT] using Fin.le_def.mp hvle)
      have hwdist := wordLoopDist_eq_contracted_dist t (vposT q') (vposT q) hvleT
      rw [htw] at hwdist
      change wordLoopDist w (vposT q').1 (vposT q).1 / r = dist (e q) (e q') / r
      rw [hwdist]
      change dist (e q') (e q) / r = dist (e q) (e q') / r
      rw [dist_comm (e q') (e q)]
  have hgpdist (q q' : Fin K) :
      dist (gp q) (gp q') =
        d (nodeUnitPos K hK (q.1 + 1) (Nat.succ_le_of_lt q.2),
           nodeUnitPos K hK (q'.1 + 1) (Nat.succ_le_of_lt q'.2)) := by
    dsimp [gp]
    rfl
  have hδ_leaf (q q' : Fin K) :
      |dist (ScaledMetric.toScaled sc (e q)) (ScaledMetric.toScaled sc (e q')) -
        dist (gp q) (gp q')| ≤ δ := by
    have h := hδ (nodeUnitPos K hK (q.1 + 1) (Nat.succ_le_of_lt q.2),
      nodeUnitPos K hK (q'.1 + 1) (Nat.succ_le_of_lt q'.2))
    rw [hmatrix_dist q q'] at h
    have hscaled : dist (ScaledMetric.toScaled sc (e q)) (ScaledMetric.toScaled sc (e q')) =
        dist (e q) (e q') / r := by
      rw [ScaledMetric.dist_toScaled]
      change r⁻¹ * dist (e q) (e q') = dist (e q) (e q') / r
      rw [div_eq_inv_mul]
    rw [hscaled, hgpdist q q']
    exact h
  have hdense : ∀ y : Y, ∃ x : X, dist y (f x) ≤ ε := by
    intro y
    obtain ⟨s, rfl⟩ := CodedMetricMeasure.project_surjective ddf y
    by_cases hs0 : (s : ℝ) = 0
    · let q0 : Fin K := ⟨0, hK⟩
      refine ⟨ScaledMetric.toScaled sc (e q0), ?_⟩
      have hfx : f (ScaledMetric.toScaled sc (e q0)) = gp q0 := by simp [f]
      rw [hfx]
      dsimp [gp]
      rw [CodedMetricMeasure.dist_project]
      apply hε
      have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
      change |(s : ℝ) - (nodeUnitPos K hK (q0.1 + 1) (Nat.succ_le_of_lt q0.2) : ℝ)| ≤ 1 / (K : ℝ)
      rw [nodeUnitPos_coe]
      have hq0 : q0.1 + 1 = 1 := rfl
      rw [hq0, hs0]
      simp
    · have hspos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      obtain ⟨q, hq⟩ := nodeBin_of_pos hK hspos
      refine ⟨ScaledMetric.toScaled sc (e q), ?_⟩
      have hfx : f (ScaledMetric.toScaled sc (e q)) = gp q := by simp [f]
      rw [hfx]
      dsimp [gp]
      rw [CodedMetricMeasure.dist_project]
      apply hε
      exact nodeBin_dist hK q hq
  have hprob : levyProkhorovDist (μX.map f) ν ≤ ε := by
    apply levyProkhorovDist_le_of_forall_le _ _ hε_nonneg
    intro ε' B hε' hB
    have hμmap : μX.map f = μ0.map (fun x : X0 => f (ScaledMetric.toScaled sc x)) := by
      dsimp [μX]
      rw [Measure.map_map hf (ScaledMetric.measurable_toScaled sc)]
      rfl
    have hμB : (μX.map f) B =
        ((Finset.univ.filter (fun q : Fin K => gp q ∈ B)).card : ENNReal) / (K : ENNReal) := by
      rw [hμmap]
      rw [Measure.map_apply
        (show Measurable (fun x : X0 => f (ScaledMetric.toScaled sc x)) from
          hf.comp (ScaledMetric.measurable_toScaled sc)) hB]
      rw [Measure.uniformOfFinset_apply]
      have hcard : (Finset.univ.filter
            (fun x : X0 => f (ScaledMetric.toScaled sc x) ∈ B)).card =
          (Finset.univ.filter (fun q : Fin K => gp q ∈ B)).card := by
        refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          have hx' : gp (e.symm x) = f (ScaledMetric.toScaled sc x) := by simp [f]
          rwa [hx']
        · intro x1 _ x2 _ h
          exact e.symm.injective h
        · intro q hq
          refine ⟨e q, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          have hx' : f (ScaledMetric.toScaled sc (e q)) = gp q := by simp [f]
          simpa [hx'] using hq
      have hcard0 : (Finset.univ : Finset X0).card = K := by
        rw [Finset.card_univ]
        simpa using (Fintype.card_congr e).symm
      have hcard' : (Finset.univ.filter
            (fun x : X0 => x ∈ (fun x : X0 => f (ScaledMetric.toScaled sc x)) ⁻¹' B)).card =
          (Finset.univ.filter (fun q : Fin K => gp q ∈ B)).card := by
        simpa only [Set.mem_preimage] using hcard
      rw [hcard', hcard0]
    let Q : Finset (Fin K) := (Finset.univ : Finset (Fin K)).filter (fun q => gp q ∈ B)
    have hUnionsub : (⋃ q ∈ Q, nodeBin K hK q) ⊆ π ⁻¹' Metric.thickening ε' B := by
      intro s hs
      simp only [Set.mem_iUnion] at hs
      obtain ⟨q, hqQ, hsq⟩ := hs
      have hqB : gp q ∈ B := by simpa [Q] using hqQ
      have hdist_le : dist (π s) (gp q) ≤ ε := by
        dsimp [gp]
        rw [CodedMetricMeasure.dist_project]
        apply hε
        exact nodeBin_dist hK q hsq
      have hlt : dist (π s) (gp q) < ε' := lt_of_le_of_lt hdist_le hε'
      exact Metric.mem_thickening_iff.mpr ⟨gp q, hqB, hlt⟩
    have hvolunion : volume (⋃ q ∈ Q, nodeBin K hK q) = (Q.card : ENNReal) / (K : ENNReal) :=
      volume_node_biUnion_bins hK Q
    have hmono : volume (⋃ q ∈ Q, nodeBin K hK q) ≤ volume (π ⁻¹' Metric.thickening ε' B) :=
      measure_mono hUnionsub
    have hνthick : ν (Metric.thickening ε' B) = volume (π ⁻¹' Metric.thickening ε' B) := by
      rw [hν_eq]
      exact Measure.map_apply hπ_meas Metric.isOpen_thickening.measurableSet
    calc
      (μX.map f) B = (Q.card : ENNReal) / (K : ENNReal) := hμB
      _ = volume (⋃ q ∈ Q, nodeBin K hK q) := hvolunion.symm
      _ ≤ volume (π ⁻¹' Metric.thickening ε' B) := hmono
      _ = ν (Metric.thickening ε' B) := hνthick.symm
      _ ≤ ν (Metric.thickening ε' B) + ENNReal.ofReal ε' := le_add_right le_rfl
  rw [hres, hdisc, MeasuredGHSpace.scale_toMeasuredGHSpace, codeSpace, dite_eq_left hd,
    MeasuredGHSpace.dist_toMeasuredGHSpace]
  dsimp only [CompactMeasuredSpace.distance, quotientSpace, CompactMeasuredSpace.scale,
    CompactMeasuredSpace.of, CodedMetricMeasure.volumeMeasure, CodedMetricMeasure.codingMeasure,
    ProbabilityMeasure.toMeasure, C0, μ0]
  change ghpDistance μX ν ≤ 4 * (δ + ε)
  have : Nonempty X := inferInstance
  have : Nonempty Y := ⟨π 0⟩
  apply le_of_forall_pos_le_add
  intro τ hτ
  have hηpos : 0 < τ / 4 := by linarith
  have hδa_pos : 0 < δ + ε + τ / 4 := by
    linarith [hδ_nonneg, hε_nonneg, hηpos]
  have hdist_all : ∀ x x' : X,
      |dist x x' - dist (f x) (f x')| ≤ 2 * (δ + ε + τ / 4) := by
    intro x x'
    let q := e.symm (ScaledMetric.ofScaled sc x)
    let q' := e.symm (ScaledMetric.ofScaled sc x')
    have hx : x = ScaledMetric.toScaled sc (e q) := by
      dsimp [q]
      rw [Equiv.apply_symm_apply, ScaledMetric.toScaled_ofScaled]
    have hx' : x' = ScaledMetric.toScaled sc (e q') := by
      dsimp [q']
      rw [Equiv.apply_symm_apply, ScaledMetric.toScaled_ofScaled]
    have hfx : f x = gp q := by simp [f, q]
    have hfx' : f x' = gp q' := by simp [f, q']
    rw [hfx, hfx', hx, hx']
    exact le_trans (hδ_leaf q q') (by linarith [hδ_nonneg, hε_nonneg])
  have hghp : ghpDistance μX ν ≤ 2 * (δ + ε + τ / 4) + ε + ε := by
    exact BGW.MetricMeasure.ghpDistance_le_of_approx μX ν f hf hδa_pos hdist_all hdense hprob
  calc
    ghpDistance μX ν ≤ 2 * (δ + ε + τ / 4) + ε + ε := hghp
    _ = 2 * δ + 4 * ε + τ / 2 := by ring
    _ ≤ 4 * (δ + ε) + τ := by linarith [hδ_nonneg, hτ]

end LevyMaps
