module

public import LevyMaps.Statements.MapCode
public import LevyMaps.Proofs.Theorem12.TreeCodeLaw

/-!
# The law of the tree of a random map
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure BGW.RandomMaps
open scoped NNReal ENNReal unitInterval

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

private lemma mapLimit_pi_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] :
    (μ.prod ν).map Prod.fst = μ := by
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma mapLimit_pi_map_first {M : ℕ} {α : Type*} [MeasurableSpace α]
    (ν : Measure (Fin (M + 1) → ℕ)) [IsProbabilityMeasure ν]
    (F : (((Fin (M + 1) → ℕ) × Equiv.Perm (Fin (M + 1))) × (ℕ → ℤ)) → α) (hF : Measurable F) :
    ((((labelledWordLaw ν minIndex).prod (uniformOn (univ : Set Bool)))).map (fun w => F w.1)) =
      (labelledWordLaw ν minIndex).map F := by
  calc
    ((((labelledWordLaw ν minIndex).prod (uniformOn (univ : Set Bool)))).map (fun w => F w.1))
        = ((((labelledWordLaw ν minIndex).prod (uniformOn (univ : Set Bool)))).map Prod.fst).map F := by
          rw [Measure.map_map hF measurable_fst]
          rfl
    _ = (labelledWordLaw ν minIndex).map F := by
          rw [mapLimit_pi_fst]

private lemma mapLimit_ae_labelLaw_last_eq_zero {M : ℕ} (x : Fin M → ℕ)
    (p : Equiv.Perm (Fin M)) (hx : ∑ i, x i + 1 = M) :
    ∀ᵐ y ∂labelLaw (rotatedWord minIndex (x, p)), y M = 0 := by
  unfold labelLaw
  rw [ae_map_iff (measurable_wordLabel _).aemeasurable
    (by
      change MeasurableSet ((fun y : ℕ → ℤ => y M) ⁻¹' ({0} : Set ℤ))
      exact (measurableSet_singleton (0 : ℤ)).preimage (measurable_pi_apply M))]
  exact Filter.Eventually.of_forall fun β => mapLimit_wordLabel_last_eq_zero x p hx β

private noncomputable def treeCodeDataMap {M : ℕ}
    (x : ((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) : (ℕ → ℕ) × (ℕ → ℤ) :=
  (rotatedWord minIndex x.1, fun i => if i < M then x.2 i else 0)

private lemma measurable_treeCodeDataMap {M : ℕ} :
    Measurable (treeCodeDataMap (M := M)) := by
  unfold treeCodeDataMap
  apply Measurable.prodMk
  · exact (Measurable.of_discrete (f := fun y : (Fin M → ℕ) × Equiv.Perm (Fin M) =>
      rotatedWord minIndex y)).comp measurable_fst
  · apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i < M
    · simp only [hi]
      exact (measurable_pi_apply i).comp measurable_snd
    · simp only [hi]
      exact measurable_const

private lemma bdgjsTree_val_of_val_eq {N K K' : ℕ} (hN : 2 ≤ N)
    (M : OrientedPointedMapCell N K) (M' : OrientedPointedMapCell N K')
    (h : M.1 = M'.1) :
    (bdgjsTree hN M).1 = (bdgjsTree hN M').1 := by
  have hK : K = K' := by
    have h1 := M.2
    have h2 := M'.2
    rw [h] at h1
    omega
  cases hK
  have hM : M = M' := Subtype.ext h
  rw [hM]

private lemma bdgjsSign_val_of_val_eq {N K K' : ℕ} (hN : 2 ≤ N)
    (M : OrientedPointedMapCell N K) (M' : OrientedPointedMapCell N K')
    (h : M.1 = M'.1) :
    bdgjsSign hN M = bdgjsSign hN M' := by
  have hK : K = K' := by
    have h1 := M.2
    have h2 := M'.2
    rw [h] at h1
    omega
  cases hK
  have hM : M = M' := Subtype.ext h
  rw [hM]

private lemma treeCode_of_bdgjsMap {n K : ℕ} (hN : 2 ≤ n + 1)
    (T : LabelledMobileCell (n + 1) K) (ε : Bool) :
    (show PointedMap n from (bdgjsMap hN T ε).1).treeCode = ⟨T.1, ε⟩ := by
  let M : PointedMap n := (bdgjsMap hN T ε).1
  have hNdef : hN = Nat.succ_le_succ M.one_le_edges := rfl
  have htree1 : (bdgjsTree hN M.cell).1 = (bdgjsTree hN (bdgjsMap hN T ε)).1 :=
    bdgjsTree_val_of_val_eq hN M.cell (bdgjsMap hN T ε) rfl
  have htree2 : (bdgjsTree hN (bdgjsMap hN T ε)).1 = T.1 :=
    congrArg Subtype.val (bdgjsTree_bdgjsMap hN T ε)
  have hsign1 : bdgjsSign hN M.cell = bdgjsSign hN (bdgjsMap hN T ε) :=
    bdgjsSign_val_of_val_eq hN M.cell (bdgjsMap hN T ε) rfl
  have hsign2 : bdgjsSign hN (bdgjsMap hN T ε) = ε :=
    bdgjsSign_bdgjsMap hN T ε
  rw [hNdef] at htree1 hsign1
  change M.treeCode = ⟨T.1, ε⟩
  unfold PointedMap.treeCode
  rw [htree1, htree2, hsign1, hsign2]

private lemma treeCode_of_bdgjsMap_data {n : ℕ} (hn : 1 ≤ n) {K : ℕ}
    (T : LabelledMobileCell (n + 1) K) (ε : Bool)
    (x : ((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) × (ℕ → ℤ))
    (hword : treeWord T.1.tree = rotatedWord minIndex x.1)
    (hlab : ∀ j : Fin T.1.tree.size, T.1.label (T.1.tree.dfsEquiv j) = x.2 j) :
    ((show PointedMap n from (bdgjsMap (Nat.succ_le_succ hn) T ε).1).treeCode.word,
        (show PointedMap n from (bdgjsMap (Nat.succ_le_succ hn) T ε).1).treeCode.label) =
      (rotatedWord minIndex x.1, fun i => if i < n + 1 then x.2 i else 0) := by
  let M : PointedMap n := (bdgjsMap (Nat.succ_le_succ hn) T ε).1
  change (M.treeCode.word, M.treeCode.label) = _
  rw [treeCode_of_bdgjsMap (Nat.succ_le_succ hn) T ε]
  refine Prod.ext hword ?_
  funext i
  change (TreeCode.label (⟨T.1, ε⟩ : TreeCode)) i = (if i < n + 1 then x.2 i else 0)
  have hsize : T.1.tree.size = n + 1 := T.2.1
  by_cases hi : i < n + 1
  · have hiT : i < T.1.tree.size := by omega
    have hlhs : (TreeCode.label (⟨T.1, ε⟩ : TreeCode)) i =
        T.1.label (T.1.tree.dfsEquiv ⟨i, hiT⟩) := by
      simp [TreeCode.label, hiT]
    rw [hlhs, ite_eq_left hi]
    exact hlab ⟨i, hiT⟩
  · have hiT : ¬ i < T.1.tree.size := by omega
    simp [TreeCode.label, hi, hiT]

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

private lemma treeCode_space_treeCode {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (m : PointedMap n) :
    TreeCode.space r m.treeCode = treeCodeRescaledMapSpace r hr m := by
  let hN : 2 ≤ n + 1 := Nat.succ_le_succ hn
  let M := m.cell
  let T := bdgjsTree hN M
  let ε := bdgjsSign hN M
  have hcode : m.treeCode = ⟨T.1, ε⟩ := rfl
  have hMT : bdgjsMap hN T ε = M := bdgjsMap_bdgjsTree hN M
  rw [hcode, treeCode_space_eq_rescaled hN hr T ε, hMT]
  rfl

/-- The tree of a random map whose law depends only on the face degrees: its word is a random row of degrees, arranged
uniformly and read from its first minimum, with labels given by independent uniform bridges. -/
theorem DependsOnFaceDegrees.exists_law_treeCode {n : ℕ} (hn : 1 ≤ n) (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] (hμ : DependsOnFaceDegrees μ) :
    ∃ ν : Measure (Fin (n + 1) → ℕ), IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂ν, ∑ i, x i + 1 = n + 1) ∧
      (∀ r : ℝ, (bridgePathLaw μ r : Measure _) =
        (arrangedLaw ν).map fun ω => bridgePath n r fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) ∧
      (∀ (r : ℝ) (hr : 0 < r), (rescaledMapLaw μ r hr : Measure _) = μ.map fun m => TreeCode.space r m.treeCode) ∧
      (μ.map fun m => (m.treeCode.word, m.treeCode.label)) = (labelledWordLaw ν minIndex).map
        (fun w => (rotatedWord minIndex w.1, fun i => if i < n + 1 then w.2 i else 0)) ∧
      ∀ᵐ w ∂labelledWordLaw ν minIndex, w.2 (n + 1) = 0 := by
  classical
  obtain ⟨ν, hνprob, hνsum, hbridge, Θ, hΘmeas, hμeq, hae⟩ :=
    DependsOnFaceDegrees.exists_labelledWord hn μ hμ
  refine ⟨ν, hνprob, hνsum, hbridge, ?_, ?_, ?_⟩
  · intro r hr
    have hleft : (rescaledMapLaw μ r hr : Measure MeasuredGHSpace.{0}) =
        μ.map (treeCodeRescaledMapSpace (n := n) r hr) := rfl
    have hfun : ∀ m : PointedMap n,
        treeCodeRescaledMapSpace (n := n) r hr m = TreeCode.space r m.treeCode :=
      fun m => (treeCode_space_treeCode hn hr m).symm
    calc
      (rescaledMapLaw μ r hr : Measure MeasuredGHSpace.{0})
          = μ.map (treeCodeRescaledMapSpace (n := n) r hr) := hleft
      _ = μ.map (fun m => TreeCode.space r m.treeCode) :=
            Measure.map_congr (Filter.Eventually.of_forall hfun)
  · let π : Measure ((((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) × (ℕ → ℤ)) × Bool) :=
      (labelledWordLaw ν minIndex).prod (uniformOn (univ : Set Bool))
    have hFmeas : Measurable (fun m : PointedMap n => (m.treeCode.word, m.treeCode.label)) :=
      Measurable.of_discrete
    have hdata_ae : ∀ᵐ w ∂π,
        ((fun m : PointedMap n => (m.treeCode.word, m.treeCode.label)) (Θ w)) =
          treeCodeDataMap (M := n + 1) w.1 := by
      filter_upwards [hae] with w hw
      obtain ⟨K, T, hwordT, hlabT, hTheta⟩ := hw
      rw [hTheta]
      exact treeCode_of_bdgjsMap_data hn T w.2 w.1 hwordT hlabT
    calc
      (μ.map fun m => (m.treeCode.word, m.treeCode.label))
          = π.map (fun w => (((Θ w).treeCode.word), ((Θ w).treeCode.label))) := by
              rw [hμeq]
              exact Measure.map_map hFmeas hΘmeas
      _ = π.map (fun w => treeCodeDataMap (M := n + 1) w.1) := by
              exact Measure.map_congr hdata_ae
      _ = (labelledWordLaw ν minIndex).map (treeCodeDataMap (M := n + 1)) :=
              mapLimit_pi_map_first ν (treeCodeDataMap (M := n + 1)) measurable_treeCodeDataMap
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
