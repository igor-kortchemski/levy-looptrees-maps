module

public import LevyMaps.Proofs.Theorem12.TreeCode
public import LevyMaps.Proofs.Theorem12.MapWordLaw
public import BGW.Skorokhod.VervaatStep
public import BGW.LocallyFinite.WalkLaw
public import BGW.Tree.CycleLemma

/-!
# Random maps as random labelled trees
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval

private lemma mapLimit_sum_take_ofFn_sub_one {M : ℕ} (k : ℕ → ℕ) {i : ℕ} (hi : i ≤ M) :
    ((List.ofFn fun j : Fin M => (k j : ℤ) - 1).take i).sum = wordWalk k i := by
  induction i with
  | zero => simp [wordWalk]
  | succ i ih =>
      have hiM : i < M := Nat.lt_of_succ_le hi
      have hprev := ih (Nat.le_of_succ_le hi)
      have hget : (List.ofFn fun j : Fin M => (k j : ℤ) - 1)[i]? =
          some ((k i : ℤ) - 1) := by
        rw [List.getElem?_eq_getElem (by simpa using hiM)]
        simp
      calc
        ((List.ofFn fun j : Fin M => (k j : ℤ) - 1).take (i + 1)).sum
            = ((List.ofFn fun j : Fin M => (k j : ℤ) - 1).take i).sum +
                ((k i : ℤ) - 1) := by
              rw [List.take_add_one, hget, Option.toList_some, List.sum_append,
                List.sum_singleton]
        _ = wordWalk k i + ((k i : ℤ) - 1) := by rw [hprev]
        _ = wordWalk k (i + 1) := by
              rw [wordWalk, wordWalk, Finset.sum_range_succ]

private lemma mapLimit_wordLabel_at_size_eq_zero {M : ℕ} {k : ℕ → ℕ}
    (hk : BGW.IsTreeExcursion (List.ofFn fun i : Fin M => (k i : ℤ) - 1))
    (β : ∀ i, LabelBridge (k i)) : wordLabel k β M = 0 := by
  have hwalkM : wordWalk k M = -1 := by
    rw [← mapLimit_sum_take_ofFn_sub_one (M := M) k (le_refl M)]
    have htake : (List.ofFn fun i : Fin M => (k i : ℤ) - 1).take M =
        List.ofFn fun i : Fin M => (k i : ℤ) - 1 := by
      apply List.take_of_length_le
      simp
    rw [htake]
    exact hk.2.1
  have hres : ∀ i < M, wordResidual k i M = 0 := by
    intro i hi
    apply wordResidual_eq_zero
    intro hcon
    have hinf : wordInf k (i + 1) M ≤ wordWalk k M := by
      rw [wordInf]
      exact Finset.inf'_le (wordWalk k) (Finset.mem_insert_self M (Finset.Icc (i + 1) M))
    have hnonneg : 0 ≤ wordWalk k i := by
      rw [← mapLimit_sum_take_ofFn_sub_one (M := M) k hi.le]
      exact hk.2.2 i (by simpa using hi)
    have hle := hcon.2
    omega
  unfold wordLabel
  apply Finset.sum_eq_zero
  intro i hi
  have hiM : i < M := Finset.mem_range.mp hi
  have hri := hres i hiM
  have hidx : (⟨k i - wordResidual k i M, by
      have := wordResidual_le k i M; omega⟩ : Fin (k i + 1)) = Fin.last (k i) := by
    ext
    simp [hri]
  change ((β i).value ⟨k i - wordResidual k i M, _⟩ : ℤ) = 0
  rw [hidx]
  exact (β i).finish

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

private lemma mapLimit_wordLabel_last_eq_zero {M : ℕ} (x : Fin M → ℕ)
    (p : Equiv.Perm (Fin M)) (hx : ∑ i, x i + 1 = M)
    (β : ∀ i, LabelBridge (arrangedWord x (rotatePerm p (minIndex x p)) i)) :
    wordLabel (arrangedWord x (rotatePerm p (minIndex x p))) β M = 0 := by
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
  have hk' : BGW.IsTreeExcursion
      (List.ofFn fun i : Fin M =>
        (arrangedWord x (rotatePerm p (minIndex x p)) i : ℤ) - 1) := by
    simpa only [minIndex, X, BGW.stepWord] using his'
  exact mapLimit_wordLabel_at_size_eq_zero hk' β

private lemma mapLimit_wellLabelled_unique {M : ℕ} {L L' : WellLabelledPlaneTree}
    (hL : L.tree.size = M) (hL' : L'.tree.size = M)
    (hword : ∀ i : Fin M, treeWord L.tree i = treeWord L'.tree i)
    (hlabels : ∀ i : Fin M,
      L.label (L.tree.dfsEquiv ⟨i.1, by omega⟩) =
        L'.label (L'.tree.dfsEquiv ⟨i.1, by omega⟩)) :
    L = L' := by
  have hdeg : L.tree.degrees = L'.tree.degrees := by
    apply List.ext_getElem
    · rw [L.tree.length_degrees, L'.tree.length_degrees, hL, hL']
    · intro k hk hk'
      have hkL : k < L.tree.size := by
        simpa only [L.tree.length_degrees] using hk
      have hkL' : k < L'.tree.size := by
        simpa only [L'.tree.length_degrees] using hk'
      have h1 : L.tree.degrees[k] = treeWord L.tree k := by
        rw [treeWord, List.getD_eq_getElem L.tree.degrees 0
          (by simpa only [L.tree.length_degrees] using hkL)]
      have h2 : L'.tree.degrees[k] = treeWord L'.tree k := by
        rw [treeWord, List.getD_eq_getElem L'.tree.degrees 0
          (by simpa only [L'.tree.length_degrees] using hkL')]
      rw [h1, h2]
      exact hword ⟨k, by omega⟩
  have htree : L.tree = L'.tree := BGW.PlaneTree.degrees_injective hdeg
  cases L with | mk t lab lr lf ls ll =>
  cases L' with | mk t' lab' lr' lf' ls' ll' =>
  dsimp only at htree hlabels hL hL' ⊢
  subst htree
  have hlab : lab = lab' := by
    funext u
    obtain ⟨i, hi⟩ := t.dfsEquiv.surjective u
    rw [← hi]
    exact hlabels ⟨i.1, by have := hL; omega⟩
  subst hlab
  rfl

private lemma mapLimit_pi_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] :
    (μ.prod ν).map Prod.fst = μ := by
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma mapLimit_labelledWord_fst {M : ℕ} (ν : Measure (Fin M → ℕ)) [IsProbabilityMeasure ν] :
    (labelledWordLaw ν minIndex).map Prod.fst = arrangedLaw ν := by
  change (((arrangedLaw ν) ⊗ₘ labelKernel minIndex)).map Prod.fst = arrangedLaw ν
  exact Measure.fst_compProd _ _

private lemma mapLimit_pi_map_first {M : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Measure (Fin M → ℕ)) [IsProbabilityMeasure ν]
    (F : (((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) → α) (hF : Measurable F) :
    ((((labelledWordLaw ν minIndex).prod (uniformOn (univ : Set Bool)))).map (fun w => F w.1)) =
      (labelledWordLaw ν minIndex).map F := by
  calc
    ((((labelledWordLaw ν minIndex).prod (uniformOn (univ : Set Bool)))).map (fun w => F w.1))
        = ((((labelledWordLaw ν minIndex).prod (uniformOn (univ : Set Bool)))).map Prod.fst).map F := by
          rw [Measure.map_map hF measurable_fst]
          rfl
    _ = (labelledWordLaw ν minIndex).map F := by
          rw [mapLimit_pi_fst]

private def defaultWellLabelledPlaneTree : WellLabelledPlaneTree where
  tree := BGW.PlaneTree.leaf
  label := fun _ => 0
  label_root := rfl
  label_first := by intro _ _; simp
  label_step := by intro _ _ _; simp
  label_last := by intro _ _; simp

private abbrev TreeCodeInput (M : ℕ) : Type :=
  ((Fin M → ℕ) × Equiv.Perm (Fin M)) × (Fin (M + 1) → ℤ)

private def treeCodeInputOf {M : ℕ}
    (x : ((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) : TreeCodeInput M :=
  (x.1, fun i : Fin (M + 1) => x.2 i)

private abbrev HasTreeForInput {M : ℕ} (u : TreeCodeInput M) : Prop :=
  ∃ (L : WellLabelledPlaneTree) (hL : L.tree.size = M),
    treeWord L.tree = rotatedWord minIndex u.1 ∧
      ∀ j : Fin M,
        L.label (L.tree.dfsEquiv ⟨j.1, by have := hL; omega⟩) =
          u.2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩

private noncomputable def treeCodeOfInput {M : ℕ} (u : TreeCodeInput M) (ε : Bool) : TreeCode := by
  classical
  exact if h : HasTreeForInput u then ⟨h.choose, ε⟩ else ⟨defaultWellLabelledPlaneTree, ε⟩

private lemma treeCodeOfInput_tree {M : ℕ} {u : TreeCodeInput M} (h : HasTreeForInput u)
    (ε : Bool) : (treeCodeOfInput u ε).tree = h.choose := by
  unfold treeCodeOfInput
  rw [dite_eq_left h]

private lemma treeCodeOfInput_size {M : ℕ} {u : TreeCodeInput M} (h : HasTreeForInput u)
    (ε : Bool) : (treeCodeOfInput u ε).size = M := by
  rw [TreeCode.size, treeCodeOfInput_tree h]
  exact h.choose_spec.choose

private lemma treeCodeOfInput_word {M : ℕ} {u : TreeCodeInput M} (h : HasTreeForInput u)
    (ε : Bool) : (treeCodeOfInput u ε).word = rotatedWord minIndex u.1 := by
  rw [TreeCode.word, treeCodeOfInput_tree h]
  exact h.choose_spec.choose_spec.1

private lemma treeCodeOfInput_label {M : ℕ} {u : TreeCodeInput M} (h : HasTreeForInput u)
    (ε : Bool) :
    (treeCodeOfInput u ε).label =
      fun i => if hi : i < M then u.2 ⟨i, Nat.lt_succ_of_lt hi⟩ else 0 := by
  have htc : treeCodeOfInput u ε = ⟨h.choose, ε⟩ := by
    unfold treeCodeOfInput
    rw [dite_eq_left h]
  have hsize : h.choose.tree.size = M := h.choose_spec.choose
  funext i
  by_cases hi : i < M
  · rw [htc]
    simp only [TreeCode.label]
    rw [dite_eq_left (by omega : i < h.choose.tree.size), dite_eq_left hi]
    exact h.choose_spec.choose_spec.2 ⟨i, hi⟩
  · rw [htc]
    simp only [TreeCode.label]
    rw [dite_eq_right (by omega : ¬ i < h.choose.tree.size), dite_eq_right hi]

private lemma treeCodeOfInput_data_eq {M : ℕ} {u : TreeCodeInput M} (h : HasTreeForInput u)
    (ε : Bool) :
    ((treeCodeOfInput u ε).word, (treeCodeOfInput u ε).label) =
      (rotatedWord minIndex u.1,
        fun i => if hi : i < M then u.2 ⟨i, Nat.lt_succ_of_lt hi⟩ else 0) := by
  rw [treeCodeOfInput_word h, treeCodeOfInput_label h]

private lemma treeCodeOfInput_data_sign_independent {M : ℕ} {u : TreeCodeInput M} (ε ε' : Bool) :
    ((treeCodeOfInput u ε).word, (treeCodeOfInput u ε).label) =
      ((treeCodeOfInput u ε').word, (treeCodeOfInput u ε').label) := by
  unfold treeCodeOfInput
  split_ifs <;> rfl

private lemma treeCodeOfInput_choose_eq {M : ℕ} {u : TreeCodeInput M} (h : HasTreeForInput u)
    (L' : WellLabelledPlaneTree) (hL' : L'.tree.size = M)
    (hword' : treeWord L'.tree = rotatedWord minIndex u.1)
    (hlab' : ∀ j : Fin M,
      L'.label (L'.tree.dfsEquiv ⟨j.1, by have := hL'; omega⟩) =
        u.2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩) :
    h.choose = L' := by
  have hc_size : h.choose.tree.size = M := h.choose_spec.choose
  have hc_word : treeWord h.choose.tree = rotatedWord minIndex u.1 :=
    h.choose_spec.choose_spec.1
  have hc_lab := h.choose_spec.choose_spec.2
  refine mapLimit_wellLabelled_unique (M := M) hc_size hL' ?_ ?_
  · intro i
    rw [hc_word, hword']
  · intro i
    rw [hc_lab i, hlab' i]

private lemma measurable_treeCodeInputOf {M : ℕ} :
    Measurable (treeCodeInputOf (M := M)) := by
  unfold treeCodeInputOf
  exact measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (i : ℕ)).comp measurable_snd)

private noncomputable def treeCodeMapOf {M : ℕ}
    (w : (((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) × Bool) : TreeCode :=
  treeCodeOfInput (treeCodeInputOf w.1) w.2

private def treeCodeInputPairOf {M : ℕ}
    (w : (((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) × Bool) :
    TreeCodeInput M × Bool :=
  (treeCodeInputOf w.1, w.2)

private lemma measurable_treeCodeInputPairOf {M : ℕ} :
    Measurable (treeCodeInputPairOf (M := M)) :=
  ((measurable_treeCodeInputOf (M := M)).comp measurable_fst).prodMk measurable_snd

private lemma measurable_treeCodeOfInputPair {M : ℕ} :
    Measurable (fun u : TreeCodeInput M × Bool => treeCodeOfInput u.1 u.2) :=
  measurable_of_countable _

private lemma measurable_treeCodeMapOf {M : ℕ} :
    Measurable (treeCodeMapOf (M := M)) :=
  (measurable_treeCodeOfInputPair (M := M)).comp measurable_treeCodeInputPairOf

private noncomputable def treeCodeDataOf {M : ℕ}
    (x : ((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) : (ℕ → ℕ) × (ℕ → ℤ) :=
  let t := treeCodeOfInput (treeCodeInputOf x) false
  (t.word, t.label)

private lemma measurable_treeCodeDataOfInput {M : ℕ} :
    Measurable (fun u : TreeCodeInput M =>
      let t := treeCodeOfInput u false
      (t.word, t.label)) :=
  measurable_of_countable _

private lemma measurable_treeCodeDataOf {M : ℕ} :
    Measurable (treeCodeDataOf (M := M)) := by
  unfold treeCodeDataOf
  exact (measurable_treeCodeDataOfInput (M := M)).comp measurable_treeCodeInputOf

private noncomputable def treeCodeTargetDataOfInput {M : ℕ} (u : TreeCodeInput M) :
    (ℕ → ℕ) × (ℕ → ℤ) :=
  (rotatedWord minIndex u.1,
    fun i => if hi : i < M then u.2 ⟨i, Nat.lt_succ_of_lt hi⟩ else 0)

private lemma measurable_treeCodeTargetDataOfInput {M : ℕ} :
    Measurable (treeCodeTargetDataOfInput (M := M)) :=
  measurable_of_countable _

private lemma measurable_treeCodeTargetDataOf {M : ℕ} :
    Measurable (fun x : ((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ) =>
      treeCodeTargetDataOfInput (treeCodeInputOf x)) :=
  (measurable_treeCodeTargetDataOfInput (M := M)).comp measurable_treeCodeInputOf

private lemma treeCodeTargetDataOfInput_apply {M : ℕ}
    (x : ((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) :
    treeCodeTargetDataOfInput (treeCodeInputOf x) =
      (rotatedWord minIndex x.1, fun i => if i < M then x.2 i else 0) := by
  apply Prod.ext
  · rfl
  · funext i
    simp [treeCodeTargetDataOfInput, treeCodeInputOf]

private lemma treeCodeMapOf_data_eq_treeCodeDataOf {M : ℕ}
    (w : (((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) × Bool) :
    ((treeCodeMapOf w).word, (treeCodeMapOf w).label) = treeCodeDataOf w.1 := by
  unfold treeCodeMapOf treeCodeDataOf
  exact treeCodeOfInput_data_sign_independent w.2 false

private lemma hasTreeForInput_of_cell {M K : ℕ}
    (w : ((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ))
    (T : LabelledMobileCell M K)
    (hword : treeWord T.1.tree = rotatedWord minIndex w.1)
    (hlab : ∀ j : Fin T.1.tree.size,
      T.1.label (T.1.tree.dfsEquiv j) = w.2 j) :
    HasTreeForInput (treeCodeInputOf (M := M) w) := by
  refine ⟨T.1, T.2.1, ?_, ?_⟩
  · simpa [treeCodeInputOf] using hword
  · intro j
    have hsize := T.2.1
    have := hlab ⟨j.1, by omega⟩
    simpa [treeCodeInputOf] using this

private noncomputable def treeCodeRescaledMapSpace {n : ℕ} (r : ℝ) (hr : 0 < r) (m : PointedMap n) :
    MeasuredGHSpace.{0} :=
  MeasuredGHSpace.scale (√(2 * r))⁻¹
    (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos hr))) (mapSpace m)

private lemma treeCode_space_eq_rescaled {m K : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r)
    (T : LabelledMobileCell m K) (ε : Bool) :
    TreeCode.space r ⟨T.1, ε⟩ = treeCodeRescaledMapSpace r hr (bdgjsMap hm T ε).1 := by
  obtain ⟨L, hsize, hK⟩ := T
  subst m
  subst K
  have hcond : 2 ≤ (⟨L, ε⟩ : TreeCode).tree.tree.size ∧ 0 < r := ⟨hm, hr⟩
  simp only [TreeCode.space, treeCodeRescaledMapSpace, dite_eq_left hcond]

private lemma mapLimit_ae_labelLaw_last_eq_zero {M : ℕ} (x : Fin M → ℕ)
    (p : Equiv.Perm (Fin M)) (hx : ∑ i, x i + 1 = M) :
    ∀ᵐ y ∂labelLaw (rotatedWord minIndex (x, p)), y M = 0 := by
  unfold labelLaw
  rw [ae_map_iff (measurable_wordLabel _).aemeasurable
    (by
      change MeasurableSet ((fun y : ℕ → ℤ => y M) ⁻¹' ({0} : Set ℤ))
      exact (measurableSet_singleton (0 : ℤ)).preimage (measurable_pi_apply M))]
  exact Filter.Eventually.of_forall fun β => mapLimit_wordLabel_last_eq_zero x p hx β

/-- A random map whose law depends only on its face degrees is coded by a random labelled tree, whose word is a
random row of degrees, arranged uniformly and read from its first minimum, with labels given by independent uniform
bridges. -/
theorem DependsOnFaceDegrees.exists_treeCodeLaw {n : ℕ} (hn : 1 ≤ n) (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] (hμ : DependsOnFaceDegrees μ) :
    ∃ (ν : Measure (Fin (n + 1) → ℕ)) (ρ : Measure TreeCode), IsProbabilityMeasure ν ∧ IsProbabilityMeasure ρ ∧
      (∀ᵐ x ∂ν, ∑ i, x i + 1 = n + 1) ∧
      (∀ r : ℝ, (bridgePathLaw μ r : Measure _) =
        (arrangedLaw ν).map fun ω => bridgePath n r fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) ∧
      (∀ᵐ t ∂ρ, t.size = n + 1) ∧
      (∀ (r : ℝ) (hr : 0 < r), (rescaledMapLaw μ r hr : Measure _) = ρ.map (TreeCode.space r)) ∧
      (ρ.map fun t => (t.word, t.label)) = (labelledWordLaw ν minIndex).map
        (fun w => (rotatedWord minIndex w.1, fun i => if i < n + 1 then w.2 i else 0)) ∧
      ∀ᵐ w ∂labelledWordLaw ν minIndex, w.2 (n + 1) = 0 := by
  obtain ⟨ν, hνprob, hνsum, hbridge, Θ, hΘmeas, hμeq, hae⟩ :=
    DependsOnFaceDegrees.exists_labelledWord hn μ hμ
  let π : Measure ((((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) × (ℕ → ℤ)) × Bool) :=
    (labelledWordLaw ν minIndex).prod (uniformOn (univ : Set Bool))
  let ρ : Measure TreeCode := π.map (treeCodeMapOf (M := n + 1))
  have hGmeas : Measurable (treeCodeMapOf (M := n + 1)) := measurable_treeCodeMapOf
  refine ⟨ν, ρ, hνprob, ?_, hνsum, hbridge, ?_, ?_, ?_, ?_⟩
  · have harr : IsProbabilityMeasure (arrangedLaw ν) := by
      unfold arrangedLaw
      let _ : Nonempty (Equiv.Perm (Fin (n + 1))) := ⟨Equiv.refl _⟩
      infer_instance
    have hlw : IsProbabilityMeasure (labelledWordLaw ν minIndex) := by
      unfold labelledWordLaw
      have := harr
      infer_instance
    have hpi : IsProbabilityMeasure π := by
      dsimp only [π]
      have := hlw
      infer_instance
    dsimp only [ρ]
    have := hpi
    infer_instance
  · have hsize_pi : ∀ᵐ w ∂π, (treeCodeMapOf (M := n + 1) w).size = n + 1 := by
      filter_upwards [hae] with w hw
      obtain ⟨K, T, hwordT, hlabT, -⟩ := hw
      have hH : HasTreeForInput (treeCodeInputOf (M := n + 1) w.1) :=
        hasTreeForInput_of_cell w.1 T hwordT hlabT
      unfold treeCodeMapOf
      rw [treeCodeOfInput_size hH w.2]
    exact (ae_map_iff hGmeas.aemeasurable
      (MeasurableSet.of_discrete : MeasurableSet {t : TreeCode | t.size = n + 1})).mpr hsize_pi
  · intro r hr
    have hleft : (rescaledMapLaw μ r hr : Measure MeasuredGHSpace.{0}) =
        μ.map (treeCodeRescaledMapSpace (n := n) r hr) := rfl
    have hSmeas : Measurable (treeCodeRescaledMapSpace (n := n) r hr) := fun _ _ => trivial
    have hL : (rescaledMapLaw μ r hr : Measure MeasuredGHSpace.{0}) =
        π.map (fun w => treeCodeRescaledMapSpace (n := n) r hr (Θ w)) := by
      rw [hleft, hμeq]
      exact Measure.map_map hSmeas hΘmeas
    have hR : ρ.map (TreeCode.space r) =
        π.map (fun w => TreeCode.space r (treeCodeMapOf (M := n + 1) w)) := by
      dsimp only [ρ]
      exact Measure.map_map (fun _ _ => trivial) hGmeas
    have hfun : ∀ᵐ w ∂π,
        treeCodeRescaledMapSpace (n := n) r hr (Θ w) =
          TreeCode.space r (treeCodeMapOf (M := n + 1) w) := by
      filter_upwards [hae] with w hw
      obtain ⟨K, T, hwordT, hlabT, hTheta⟩ := hw
      have hH : HasTreeForInput (treeCodeInputOf (M := n + 1) w.1) :=
        hasTreeForInput_of_cell w.1 T hwordT hlabT
      have hlab' : ∀ j : Fin (n + 1),
          T.1.label (T.1.tree.dfsEquiv ⟨j.1, by have := T.2.1; omega⟩) =
            (treeCodeInputOf (M := n + 1) w.1).2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
        intro j
        have := hlabT ⟨j.1, by have := T.2.1; omega⟩
        simpa [treeCodeInputOf] using this
      have hchoose : hH.choose = T.1 :=
        treeCodeOfInput_choose_eq hH T.1 T.2.1 (by simpa [treeCodeInputOf] using hwordT) hlab'
      have hG : treeCodeMapOf (M := n + 1) w = ⟨T.1, w.2⟩ := by
        unfold treeCodeMapOf treeCodeOfInput
        rw [dite_eq_left hH, hchoose]
      rw [hTheta, hG]
      exact (treeCode_space_eq_rescaled (Nat.succ_le_succ hn) hr T w.2).symm
    calc
      (rescaledMapLaw μ r hr : Measure MeasuredGHSpace.{0})
          = π.map (fun w => treeCodeRescaledMapSpace (n := n) r hr (Θ w)) := hL
      _ = π.map (fun w => TreeCode.space r (treeCodeMapOf (M := n + 1) w)) :=
            Measure.map_congr hfun
      _ = ρ.map (TreeCode.space r) := hR.symm
  · have htargetMeas : Measurable (fun x : ((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) ×
        (ℕ → ℤ) =>
        (rotatedWord minIndex x.1, fun i => if i < n + 1 then x.2 i else 0)) := by
      simpa only [treeCodeTargetDataOfInput_apply] using
        (measurable_treeCodeTargetDataOf (M := n + 1))
    have hPmeas : MeasurableSet {x : ((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) ×
        (ℕ → ℤ) |
        treeCodeDataOf (M := n + 1) x =
          (rotatedWord minIndex x.1, fun i => if i < n + 1 then x.2 i else 0)} :=
      measurableSet_eq_fun measurable_treeCodeDataOf htargetMeas
    have hdata_pi : ∀ᵐ w ∂π,
        treeCodeDataOf (M := n + 1) w.1 =
          (rotatedWord minIndex w.1.1, fun i => if i < n + 1 then w.1.2 i else 0) := by
      filter_upwards [hae] with w hw
      obtain ⟨K, T, hwordT, hlabT, -⟩ := hw
      have hH : HasTreeForInput (treeCodeInputOf (M := n + 1) w.1) :=
        hasTreeForInput_of_cell w.1 T hwordT hlabT
      calc
        treeCodeDataOf (M := n + 1) w.1
            = treeCodeTargetDataOfInput (treeCodeInputOf (M := n + 1) w.1) := by
                unfold treeCodeDataOf treeCodeTargetDataOfInput
                exact treeCodeOfInput_data_eq hH false
        _ = (rotatedWord minIndex w.1.1, fun i => if i < n + 1 then w.1.2 i else 0) :=
              treeCodeTargetDataOfInput_apply w.1
    have hmapfst : π.map Prod.fst = labelledWordLaw ν minIndex :=
      mapLimit_pi_fst _ _
    have hdata_law : ∀ᵐ x ∂labelledWordLaw ν minIndex,
        treeCodeDataOf (M := n + 1) x =
          (rotatedWord minIndex x.1, fun i => if i < n + 1 then x.2 i else 0) := by
      rw [← hmapfst]
      exact (ae_map_iff measurable_fst.aemeasurable hPmeas).mpr hdata_pi
    have hpairLaw : (ρ.map fun t : TreeCode => (t.word, t.label)) =
        (labelledWordLaw ν minIndex).map
          (fun w => (rotatedWord minIndex w.1, fun i => if i < n + 1 then w.2 i else 0)) := by
      have hφmeas : Measurable (fun t : TreeCode => (t.word, t.label)) := fun _ _ => trivial
      calc
        ρ.map (fun t : TreeCode => (t.word, t.label))
            = π.map (fun w => ((treeCodeMapOf (M := n + 1) w).word,
                (treeCodeMapOf (M := n + 1) w).label)) := by
                dsimp only [ρ]
                exact Measure.map_map hφmeas hGmeas
        _ = π.map (fun w => treeCodeDataOf (M := n + 1) w.1) := by
                apply Measure.map_congr
                filter_upwards with w
                exact treeCodeMapOf_data_eq_treeCodeDataOf w
        _ = (labelledWordLaw ν minIndex).map (treeCodeDataOf (M := n + 1)) :=
              mapLimit_pi_map_first ν (treeCodeDataOf (M := n + 1)) measurable_treeCodeDataOf
        _ = (labelledWordLaw ν minIndex).map
              (fun w => (rotatedWord minIndex w.1, fun i => if i < n + 1 then w.2 i else 0)) :=
                Measure.map_congr hdata_law
    exact hpairLaw
  · have hsum_arr : ∀ᵐ a ∂arrangedLaw ν, ∑ i, a.1 i + 1 = n + 1 := by
      change ∀ᵐ a ∂(ν.prod (uniformOn (univ : Set (Equiv.Perm (Fin (n + 1)))))),
        ∑ i, a.1 i + 1 = n + 1
      refine (Measure.ae_prod_iff_ae_ae (MeasurableSet.of_discrete :
        MeasurableSet {z : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) |
          ∑ i, z.1 i + 1 = n + 1})).mpr ?_
      filter_upwards [hνsum] with x hx
      exact Filter.Eventually.of_forall fun _ => hx
    have hlast_arr : ∀ᵐ a ∂arrangedLaw ν,
        ∀ᵐ y ∂labelKernel minIndex a, y (n + 1) = 0 := by
      filter_upwards [hsum_arr] with a ha
      change ∀ᵐ y ∂labelLaw (rotatedWord minIndex a), y (n + 1) = 0
      exact mapLimit_ae_labelLaw_last_eq_zero a.1 a.2 ha
    have hlast : ∀ᵐ w ∂labelledWordLaw ν minIndex, w.2 (n + 1) = 0 := by
      change ∀ᵐ w ∂(arrangedLaw ν ⊗ₘ labelKernel minIndex), w.2 (n + 1) = 0
      refine Measure.ae_compProd_of_ae_ae ?_ hlast_arr
      have hmeasY : MeasurableSet {y : ℕ → ℤ | y (n + 1) = 0} :=
        (measurableSet_singleton (0 : ℤ)).preimage (measurable_pi_apply (n + 1))
      exact hmeasY.preimage measurable_snd
    exact hlast

end LevyMaps
