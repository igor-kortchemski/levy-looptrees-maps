module

public import LevyMaps.Statements.MapLimitDefinitions

/-!
# Distances to the distinguished vertex
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

private noncomputable def radialGridPoint (N i : ℕ) (hN : 0 < N) (hi : i ≤ N) : I :=
  ⟨(i : ℝ) / (N : ℝ),
    div_nonneg (Nat.cast_nonneg i) (Nat.cast_pos.mpr hN).le,
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast hi)⟩

private lemma radialGridPoint_val (N i : ℕ) (hN : 0 < N) (hi : i ≤ N) :
    (radialGridPoint N i hN hi : ℝ) = (i : ℝ) / (N : ℝ) := rfl

private lemma radial_le_gridPath_of_forall (N : ℕ) (hN : 0 < N) (x : ℕ → ℝ) {m : ℝ}
    (h : ∀ i ≤ N, m ≤ x i) (t : I) : m ≤ gridPath N x t := by
  have hsum := sum_gridWeight hN t
  have hm : m = ∑ i ∈ Finset.range (N + 1), gridWeight N i t * m := by
    rw [← Finset.sum_mul, hsum, one_mul]
  change m ≤ ∑ i ∈ Finset.range (N + 1), gridWeight N i t * x i
  rw [hm]
  refine Finset.sum_le_sum fun i hi => ?_
  exact mul_le_mul_of_nonneg_left
    (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (gridWeight_nonneg N i t)

private lemma radial_gridPath_sInf_eq_min (N : ℕ) (hN : 0 < N) (x : ℕ → ℝ) {m : ℝ}
    (hle : ∀ i ≤ N, m ≤ x i) (hatt : ∃ i ≤ N, x i = m) :
    sInf (Set.range (gridPath N x)) = m := by
  have hlower : ∀ t : I, m ≤ gridPath N x t :=
    fun t => radial_le_gridPath_of_forall N hN x hle t
  have hbdd : BddBelow (Set.range (gridPath N x)) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hlower t
  apply le_antisymm
  · obtain ⟨i, hi, hxi⟩ := hatt
    let t := radialGridPoint N i hN hi
    have hval : gridPath N x t = m := by
      rw [gridPath_div hN x t (radialGridPoint_val N i hN hi)]
      exact hxi
    have hmem : gridPath N x t ∈ Set.range (gridPath N x) := ⟨t, rfl⟩
    rw [← hval]
    exact csInf_le hbdd hmem
  · refine le_csInf ⟨gridPath N x 0, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨t, rfl⟩
    exact hlower t

private lemma radial_label_rightmostLeafProjection (L : WellLabelledPlaneTree)
    (i : Fin L.tree.size) :
    L.label (rightmostLeafProjection L i).1 = L.label (L.tree.dfsEquiv i) := by
  have h := bdgjs_whiteContour_label L i
  rwa [bdgjs_whiteContour_projection] at h

private lemma PointedMap.radial_minLabel_facts {n : ℕ} (m : PointedMap n) :
    (∀ u : m.treeCode.tree.tree.Vertex,
      minLabel m.treeCode.tree ≤ m.treeCode.tree.label u) ∧
    (∃ u : m.treeCode.tree.tree.Vertex,
      m.treeCode.tree.label u = minLabel m.treeCode.tree) := by
  classical
  have hn1 : 1 ≤ n := m.one_le_edges
  have hn2 : 2 ≤ n + 1 := Nat.succ_le_succ hn1
  let K : ℕ := orientedVertexCount m - 1
  let T : LabelledMobileCell (n + 1) K := bdgjsTree hn2 m.cell
  let ε : Bool := bdgjsSign hn2 m.cell
  let tc : TreeCode := ⟨T.1, ε⟩
  have htc : m.treeCode = tc := rfl
  have hcell : bdgjsMap hn2 T ε = m.cell := bdgjsMap_bdgjsTree hn2 m.cell
  have hR : OrientedRootedPointedBipartiteMap.ofRaw m.raw = (bdgjsMap hn2 T ε).1 := by
    rw [hcell]
    exact Classical.choose_spec (OrientedRootedPointedBipartiteMap.ofRaw_surjective m)
  obtain ⟨c, _heq, hc_ne, hc_surj, hc_dist, _hdiff, _hupper, _hlower⟩ :=
    exists_corners hn2 T ε m.raw hR
  have hlower : ∀ u : T.1.tree.Vertex, minLabel T.1 ≤ T.1.label u := by
    intro u
    let k := T.1.tree.dfsEquiv.symm u
    have hd := hc_dist k
    have hdist_ne : (mapSimpleGraph m.raw.rotation).dist (c k) m.raw.point ≠ 0 := by
      intro hzero
      have heq :=
        ((connected_mapSimpleGraph m.raw).preconnected (c k) m.raw.point).dist_eq_zero_iff.mp hzero
      exact hc_ne k heq
    have hpos : (1 : ℤ) ≤
        ((mapSimpleGraph m.raw.rotation).dist (c k) m.raw.point : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero hdist_ne
    have hle : minLabel T.1 ≤ T.1.label (T.1.tree.dfsEquiv k) := by omega
    have hku : T.1.tree.dfsEquiv k = u := by
      dsimp only [k]
      exact Equiv.apply_symm_apply _ _
    rwa [hku] at hle
  have hmin_attained : ∃ u : T.1.tree.Vertex, T.1.label u = minLabel T.1 := by
    let G := mapSimpleGraph m.raw.rotation
    let u0 : OrbitClass m.raw.rotation.vertex := c ⟨0, T.1.tree.size_pos⟩
    have hu0 : u0 ≠ m.raw.point := hc_ne ⟨0, T.1.tree.size_pos⟩
    have hwalk : G.Reachable m.raw.point u0 := (connected_mapSimpleGraph m.raw) m.raw.point u0
    obtain ⟨p, _hp⟩ := hwalk.exists_walk_length_eq_dist
    obtain ⟨w, hadj, _p', _hp'⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hu0.symm p
    have hw : w ≠ m.raw.point := hadj.ne'
    obtain ⟨i, _hki, hci⟩ := hc_surj w hw
    have hdist1 : G.dist (c i) m.raw.point = 1 := by
      have hdistw : G.dist w m.raw.point = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      calc
        G.dist (c i) m.raw.point = G.dist w m.raw.point := by rw [hci]
        _ = 1 := hdistw
    have hd := hc_dist i
    have hlabel : T.1.label (T.1.tree.dfsEquiv i) = minLabel T.1 := by
      rw [hdist1] at hd
      omega
    exact ⟨T.1.tree.dfsEquiv i, hlabel⟩
  change (∀ u : T.1.tree.Vertex, minLabel T.1 ≤ T.1.label u) ∧
    (∃ u : T.1.tree.Vertex, T.1.label u = minLabel T.1)
  exact ⟨hlower, hmin_attained⟩

private lemma radial_treeCode_label_of_lt (t : TreeCode) {i : ℕ}
    (hi : i < t.tree.tree.size) :
    t.label i = t.tree.label (t.tree.tree.dfsEquiv ⟨i, hi⟩) := by
  unfold TreeCode.label
  rw [dite_eq_left hi]

private lemma radial_treeCode_label_zero (t : TreeCode) {i : ℕ}
    (hi : t.tree.tree.size ≤ i) : t.label i = 0 := by
  unfold TreeCode.label
  rw [dite_eq_right (not_lt.mpr hi)]

private lemma PointedMap.radial_cornerVertex_of_lt {n : ℕ} (m : PointedMap n) {i : ℕ}
    (hi : i < n) :
    m.cornerVertex i = orbit m.raw.rotation.vertex (bdgjsSourceDart m.raw ⟨i, hi⟩) := by
  unfold PointedMap.cornerVertex
  split_ifs
  · rfl

private lemma PointedMap.radial_cornerVertex_ge {n : ℕ} (m : PointedMap n) {i : ℕ}
    (hi : n ≤ i) :
    m.cornerVertex i = orbit m.raw.rotation.vertex
      (bdgjsSourceDart m.raw ⟨0, by have := m.one_le_edges; omega⟩) := by
  unfold PointedMap.cornerVertex
  split_ifs with h
  · omega
  · rfl

private lemma PointedMap.radial_pointDist_eq_label {n : ℕ} (m : PointedMap n) {i : ℕ}
    (hi : i ≤ n + 1) :
    ((mapSimpleGraph m.raw.rotation).dist (m.cornerVertex i) m.raw.point : ℤ) =
      m.treeCode.label i - minLabel m.treeCode.tree + 1 := by
  classical
  have hn1 : 1 ≤ n := m.one_le_edges
  have hn2 : 2 ≤ n + 1 := Nat.succ_le_succ hn1
  let K : ℕ := orientedVertexCount m - 1
  let T : LabelledMobileCell (n + 1) K := bdgjsTree hn2 m.cell
  let ε : Bool := bdgjsSign hn2 m.cell
  let tc : TreeCode := ⟨T.1, ε⟩
  have htc : m.treeCode = tc := rfl
  have hsize : T.1.tree.size = n + 1 := T.2.1
  have hcell : bdgjsMap hn2 T ε = m.cell := bdgjsMap_bdgjsTree hn2 m.cell
  have hR : OrientedRootedPointedBipartiteMap.ofRaw m.raw = (bdgjsMap hn2 T ε).1 := by
    rw [hcell]
    exact Classical.choose_spec (OrientedRootedPointedBipartiteMap.ofRaw_surjective m)
  obtain ⟨e, f, v, _hfaceSrc, _hdegree, hdist, hedge, _hfaceCorner, _hroot⟩ :=
    bdgjs_geometry hn2 T ε m.raw hR
  let c : Fin T.1.tree.size → OrbitClass m.raw.rotation.vertex :=
    fun k => (v (rightmostLeafProjection T.1 k)).1
  have hc_dist : ∀ k : Fin T.1.tree.size,
      ((mapSimpleGraph m.raw.rotation).dist (c k) m.raw.point : ℤ) =
        T.1.label (T.1.tree.dfsEquiv k) - minLabel T.1 + 1 := by
    intro k
    have hd := hdist (rightmostLeafProjection T.1 k)
    rw [shiftedLabel_eq, radial_label_rightmostLeafProjection] at hd
    change ((mapSimpleGraph m.raw.rotation).dist (c k) m.raw.point : ℤ) =
      T.1.label (T.1.tree.dfsEquiv k) - minLabel T.1 + 1
    rw [← hd]
    ring
  have hcorner_lt : ∀ {j : ℕ} (hj : j < n), m.cornerVertex j = c ⟨j, by omega⟩ := by
    intro j hj
    have hsrc := (hedge ⟨j, hj⟩).2.1
    have hsrc' : orbit m.raw.rotation.vertex (bdgjsSourceDart m.raw ⟨j, hj⟩) =
        c ⟨j, by omega⟩ := by
      simpa [c] using hsrc
    exact (PointedMap.radial_cornerVertex_of_lt m hj).trans hsrc'
  have hcorner_last : m.cornerVertex n = c ⟨n, by omega⟩ := by
    have h0 : m.cornerVertex n = m.cornerVertex 0 := by
      rw [PointedMap.radial_cornerVertex_ge m le_rfl]
      exact (PointedMap.radial_cornerVertex_of_lt m hn1).symm
    have hk_last : (⟨n, by omega⟩ : Fin T.1.tree.size) =
        ⟨T.1.tree.size - 1, by have := T.1.tree.size_pos; omega⟩ := by
      apply Fin.ext
      dsimp only
      omega
    have hc_eq : c ⟨n, by omega⟩ = c ⟨0, T.1.tree.size_pos⟩ := by
      dsimp [c]
      rw [hk_last, rightmostLeafProjection_terminal T.1]
    exact h0.trans ((hcorner_lt hn1).trans hc_eq.symm)
  by_cases hilt : i < n + 1
  · have hiltT : i < T.1.tree.size := by omega
    let k : Fin T.1.tree.size := ⟨i, hiltT⟩
    have hcorner : m.cornerVertex i = c k := by
      by_cases hin : i < n
      · exact hcorner_lt hin
      · have hieq : i = n := by omega
        subst hieq
        exact hcorner_last
    have hlabel : m.treeCode.label i = T.1.label (T.1.tree.dfsEquiv k) := by
      rw [htc]
      exact radial_treeCode_label_of_lt tc (by simpa [tc, k] using hiltT)
    rw [hcorner, hlabel]
    change ((mapSimpleGraph m.raw.rotation).dist (c k) m.raw.point : ℤ) =
      T.1.label (T.1.tree.dfsEquiv k) - minLabel T.1 + 1
    exact hc_dist k
  · have hieq : i = n + 1 := le_antisymm hi (le_of_not_gt hilt)
    subst hieq
    have hc0 : m.cornerVertex (n + 1) = c ⟨0, T.1.tree.size_pos⟩ :=
      (PointedMap.radial_cornerVertex_ge m (Nat.le_succ n)).trans
        ((PointedMap.radial_cornerVertex_of_lt m hn1).symm.trans (hcorner_lt hn1))
    have hlabel0 : m.treeCode.label (n + 1) = 0 := by
      have hzero := radial_treeCode_label_zero tc (i := n + 1) (by
        change T.1.tree.size ≤ n + 1
        omega)
      simpa [htc] using hzero
    have hroot : T.1.label (T.1.tree.dfsEquiv ⟨0, T.1.tree.size_pos⟩) = 0 := by
      have hdfs0 : T.1.tree.dfsEquiv ⟨0, T.1.tree.size_pos⟩ =
          ⟨[], BGW.PlaneTree.isVertex_nil T.1.tree⟩ :=
            Subtype.ext (BGW.PlaneTree.dfsEquiv_zero_val T.1.tree)
      rw [hdfs0, T.1.label_root]
    have hzero_dist := hc_dist ⟨0, T.1.tree.size_pos⟩
    rw [hroot] at hzero_dist
    rw [hc0, hlabel0]
    change ((mapSimpleGraph m.raw.rotation).dist
      (c ⟨0, T.1.tree.size_pos⟩) m.raw.point : ℤ) =
        (0 : ℤ) - minLabel T.1 + 1
    simpa using hzero_dist

/-- The distances to the distinguished vertex are the labels minus their minimum, plus one step. -/
theorem PointedMap.pointDistCode_eq {n : ℕ} (m : PointedMap n) {r : ℝ} (hr : 0 < r) :
    m.pointDistCode r = labelsAboveMin (m.code r).1.2 +
      ContinuousMap.const I (1 / √(2 * r)) := by
  classical
  let N : ℕ := n + 1
  have hN : 0 < N := by omega
  let s : ℝ := √(2 * r)
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos two_pos hr)
  let T := m.treeCode.tree
  let minR : ℝ := (minLabel T : ℝ) / s
  apply ContinuousMap.ext
  intro t
  let x : ℕ → ℝ := fun i => (m.treeCode.label i : ℝ) / s
  let y : ℕ → ℝ := fun i =>
    (((mapSimpleGraph m.raw.rotation).dist (m.cornerVertex i) m.raw.point : ℕ) : ℝ) / s
  change (gridPath N y) t =
    (gridPath N x) t - sInf (Set.range (gridPath N x)) + 1 / s
  obtain ⟨hmin_le, hmin_attained⟩ := m.radial_minLabel_facts
  have hsize : m.treeCode.tree.tree.size = n + 1 := by
    simpa [TreeCode.size] using PointedMap.size_treeCode m
  have hmin : sInf (Set.range (gridPath N x)) = minR := by
    refine radial_gridPath_sInf_eq_min N hN x ?_ ?_
    · intro i hi
      have hle : minLabel T ≤ m.treeCode.label i := by
        by_cases hlt : i < n + 1
        · let k : Fin m.treeCode.tree.tree.size := ⟨i, by omega⟩
          have hlabel : m.treeCode.label i =
              m.treeCode.tree.label (m.treeCode.tree.tree.dfsEquiv k) :=
            radial_treeCode_label_of_lt m.treeCode k.2
          rw [hlabel]
          exact hmin_le _
        · have hieq : i = n + 1 := by omega
          subst hieq
          have hzero := radial_treeCode_label_zero m.treeCode (i := n + 1) (by omega)
          have hroot : minLabel T ≤ 0 := by
            have h := hmin_le (⟨[], BGW.PlaneTree.isVertex_nil m.treeCode.tree.tree⟩ :
              m.treeCode.tree.tree.Vertex)
            simpa [T, WellLabelledPlaneTree.label_root] using h
          rw [hzero]
          exact hroot
      have hle' : (minLabel T : ℝ) ≤ (m.treeCode.label i : ℝ) := by exact_mod_cast hle
      exact div_le_div_of_nonneg_right hle' hs.le
    · obtain ⟨u, hu⟩ := hmin_attained
      let k := m.treeCode.tree.tree.dfsEquiv.symm u
      refine ⟨k.1, by have := k.2; omega, ?_⟩
      have hlabel : m.treeCode.label k.1 = minLabel T := by
        have h := radial_treeCode_label_of_lt m.treeCode k.2
        have hdfs : m.treeCode.tree.tree.dfsEquiv k = u := by
          dsimp only [k]
          exact Equiv.apply_symm_apply _ _
        rw [h, hdfs, hu]
      dsimp [x, minR]
      rw [hlabel]
  rw [hmin]
  have hsumw := sum_gridWeight hN t
  have hy : ∀ i ∈ Finset.range (N + 1), y i = x i - minR + 1 / s := by
    intro i hi_mem
    have hi : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
    have hpoint := m.radial_pointDist_eq_label hi
    have hreal : (((mapSimpleGraph m.raw.rotation).dist (m.cornerVertex i) m.raw.point : ℕ) : ℝ) =
        (m.treeCode.label i : ℝ) - (minLabel T : ℝ) + 1 := by
      have hc := congrArg (fun z : ℤ => (z : ℝ)) hpoint
      simpa [T] using hc
    dsimp [x, y, minR]
    rw [hreal]
    ring
  change (∑ i ∈ Finset.range (N + 1), gridWeight N i t * y i) =
    (∑ i ∈ Finset.range (N + 1), gridWeight N i t * x i) - minR + 1 / s
  calc
    ∑ i ∈ Finset.range (N + 1), gridWeight N i t * y i
      = ∑ i ∈ Finset.range (N + 1),
          (gridWeight N i t * x i - gridWeight N i t * minR +
            gridWeight N i t * (1 / s)) := by
        refine Finset.sum_congr rfl fun i hi_mem => ?_
        rw [hy i hi_mem]
        ring
    _ = (∑ i ∈ Finset.range (N + 1), gridWeight N i t * x i) -
          (∑ i ∈ Finset.range (N + 1), gridWeight N i t) * minR +
          (∑ i ∈ Finset.range (N + 1), gridWeight N i t) * (1 / s) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    _ = (∑ i ∈ Finset.range (N + 1), gridWeight N i t * x i) - minR + 1 / s := by
        rw [hsumw]
        ring

end LevyMaps
