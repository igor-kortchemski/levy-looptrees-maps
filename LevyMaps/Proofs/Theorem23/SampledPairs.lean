module

public import LevyMaps.Statements.JointLimit
public import LevyMaps.Proofs.Theorem23.RadialCode
public import LevyMaps.Proofs.Theorem23.FiniteMapLaws
public import LevyMaps.Proofs.Theorem12.LeafClock

/-!
# Limits at uniform vertices
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical BoundedContinuousFunction

section DiscreteMaps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
  {N : ℕ → ℕ} {μ : ∀ k, Measure (PointedMap (N k))} [∀ k, IsProbabilityMeasure (μ k)]
  {r : ℕ → ℝ}

/-! ### Auxiliary facts -/

private noncomputable instance sampledPairsPointedMapFinite (n : ℕ) :
    Finite (PointedMap n) :=
  BGW.RandomMaps.OrientedRootedPointedBipartiteMap.instFinite n

private noncomputable instance sampledPairsPointedMapFintype (n : ℕ) :
    Fintype (PointedMap n) :=
  Fintype.ofFinite _

private noncomputable def sampledPairsGridPoint (M i : ℕ) (hM : 0 < M) (hi : i ≤ M) : I :=
  ⟨(i : ℝ) / (M : ℝ),
    div_nonneg (Nat.cast_nonneg i) (Nat.cast_pos.mpr hM).le,
    (div_le_one (Nat.cast_pos.mpr hM)).mpr (by exact_mod_cast hi)⟩

private lemma sampledPairsGridPoint_val (M i : ℕ) (hM : 0 < M) (hi : i ≤ M) :
    (sampledPairsGridPoint M i hM hi : ℝ) = (i : ℝ) / (M : ℝ) := rfl

private lemma sampledPairs_one_le_pointedMap {n : ℕ} (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] : 1 ≤ n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  have hempty : (Set.univ : Set (PointedMap 0)) = ∅ := by
    ext m
    exact ⟨fun _ => by have := m.one_le_edges; omega, fun h => h.elim⟩
  have h1 : μ (Set.univ : Set (PointedMap 0)) = 1 := measure_univ
  rw [hempty, measure_empty] at h1
  exact zero_ne_one h1

private lemma sampledPairs_card_zeroPos {M : ℕ} (k : ℕ → ℕ) :
    Fintype.card {i : Fin M // k i.1 = 0} = zeroCount k M := by
  classical
  have h1 : Fintype.card {i : Fin M // k i.1 = 0} =
      ((Finset.univ : Finset (Fin M)).filter (fun i => k i.1 = 0)).card := by
    rw [Fintype.card_subtype]
  rw [h1]
  unfold zeroCount
  refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, hi⟩
  · intro i _ j _ h
    exact Fin.ext h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩

private lemma sampledPairs_card_filter_fin_eq_countP {n : ℕ} (f : Fin n → ℕ) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => f i = 0)).card =
      (List.ofFn f).countP (fun k => decide (k = 0)) := by
  classical
  have h1 : ((Finset.univ : Finset (Fin n)).filter (fun i => f i = 0)).card =
      (List.finRange n).countP (fun i => decide (f i = 0)) := by
    rw [show (Finset.univ : Finset (Fin n)) = (List.finRange n).toFinset by simp]
    exact (List.nodup_finRange n).card_eq_countP
  rw [h1, List.ofFn_eq_map, List.countP_map]
  rfl

private lemma sampledPairs_zeroCount_treeWord (t : PlaneTree) :
    zeroCount (treeWord t) t.size = t.degreeCount 0 := by
  classical
  have hcard : zeroCount (treeWord t) t.size =
      ((Finset.univ : Finset (Fin t.size)).filter fun i => treeWord t i.1 = 0).card := by
    rw [← sampledPairs_card_zeroPos]
    rw [Fintype.card_subtype]
  rw [hcard]
  let f : Fin t.size → ℕ := fun i => t.degrees[i.1]'(by
    simpa only [PlaneTree.length_degrees] using i.2)
  have hf : ∀ i : Fin t.size, treeWord t i.1 = f i := by
    intro i
    unfold treeWord
    rw [List.getD_eq_getElem]
  have hcongr : ((Finset.univ : Finset (Fin t.size)).filter
        (fun i => treeWord t i.1 = 0)).card =
      ((Finset.univ : Finset (Fin t.size)).filter (fun i => f i = 0)).card := by
    congr 1
    ext i
    simp [hf i]
  rw [hcongr, sampledPairs_card_filter_fin_eq_countP f]
  have hofn : List.ofFn f = t.degrees := by
    rw [List.ofFn_eq_map]
    apply List.ext_getElem
    · simp [PlaneTree.length_degrees]
    · intro n hn hn'
      simp [f, List.getElem_finRange]
  rw [hofn]
  unfold PlaneTree.degreeCount
  rw [List.countP_eq_length_filter]
  simp only [List.count, List.countP_eq_length_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro x _
  by_cases h : x = 0
  · simp [h]
  · have h' : ¬ (x == 0) := by simpa using h
    simp [h, h']

private lemma sampledPairs_isLeaf_iff_degreeAt {t : PlaneTree} {u : List ℕ}
    (hu : t.IsVertex u) : t.IsLeaf u ↔ t.degreeAt u = 0 := by
  obtain ⟨s, hs⟩ := hu
  rw [BGW.PlaneTree.degreeAt_of_fringe hs]
  constructor
  · intro h
    rw [show s = PlaneTree.leaf by exact Option.some.inj (hs.symm.trans h)]
    rfl
  · intro h
    have hz : s = PlaneTree.leaf := by
      cases s with
      | node ts =>
        apply PlaneTree.ext
        simpa [BGW.PlaneTree.rootDegree, BGW.PlaneTree.leaf] using h
    rw [hz] at hs
    exact hs

private lemma sampledPairs_card_isLeaf (t : PlaneTree) :
    Fintype.card {v : t.Vertex // t.IsLeaf v.1} = t.degreeCount 0 := by
  classical
  let e : {v : t.Vertex // t.IsLeaf v.1} ≃
      {u // u ∈ t.vertices.toFinset.filter (fun u => t.IsLeaf u)} :=
    { toFun := fun v => ⟨v.1.1, Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((PlaneTree.mem_vertices_iff t v.1.1).mpr v.1.2), v.2⟩⟩
      invFun := fun u =>
        have hu := Finset.mem_filter.mp u.2
        ⟨⟨u.1, (PlaneTree.mem_vertices_iff t u.1).mp (List.mem_toFinset.mp hu.1)⟩, hu.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    Fintype.card {v : t.Vertex // t.IsLeaf v.1} = Fintype.card
        {u // u ∈ t.vertices.toFinset.filter (fun u => t.IsLeaf u)} := Fintype.card_congr e
    _ = (t.vertices.toFinset.filter (fun u => t.IsLeaf u)).card := Fintype.card_coe _
    _ = List.countP (fun u => decide (t.IsLeaf u)) t.vertices :=
      (PlaneTree.nodup_vertices t).card_eq_countP
    _ = t.degreeCount 0 := by
      rw [BGW.PlaneTree.degreeCount, ← PlaneTree.map_degreeAt_vertices, List.count, List.countP_map]
      apply List.countP_congr
      intro u hu
      have hvertex : t.IsVertex u := (PlaneTree.mem_vertices_iff t u).mp hu
      simp [sampledPairs_isLeaf_iff_degreeAt hvertex]

private lemma sampledPairs_cornerVertex_of_lt {n : ℕ} (m : PointedMap n) {i : ℕ}
    (hi : i < n) :
    m.cornerVertex i = orbit m.raw.rotation.vertex (bdgjsSourceDart m.raw ⟨i, hi⟩) := by
  unfold PointedMap.cornerVertex
  split_ifs
  · rfl

private lemma sampledPairs_wordWalk_succ_of_zero (k : ℕ → ℕ) {i : ℕ} (hk : k i = 0) :
    wordWalk k (i + 1) = wordWalk k i - 1 := by
  rw [wordWalk, wordWalk, Finset.sum_range_succ]
  have hstep : ((k i : ℤ) - 1) = (-1 : ℤ) := by simp [hk]
  rw [hstep]
  ring

private lemma sampledPairs_cornerFacts {n : ℕ} (m : PointedMap n) :
    ∃ (c : Fin (n + 1) → OrbitClass m.raw.rotation.vertex),
      (∀ i : Fin (n + 1), m.cornerVertex i.1 = c i) ∧
      (∀ i : Fin (n + 1), c i ≠ m.raw.point) ∧
      (∀ i j : Fin (n + 1), m.treeCode.word i.1 = 0 → m.treeCode.word j.1 = 0 →
        c i = c j → i = j) ∧
      Fintype.card {w : OrbitClass m.raw.rotation.vertex // w ≠ m.raw.point} =
        zeroCount m.treeCode.word (n + 1) ∧
      (∀ i : Fin (n + 1), ((mapSimpleGraph m.raw.rotation).dist (c i) m.raw.point : ℤ) =
        m.treeCode.label i.1 - minLabel m.treeCode.tree + 1) := by
  classical
  have hn1 : 1 ≤ n := m.one_le_edges
  have hn2 : 2 ≤ n + 1 := Nat.succ_le_succ hn1
  let K : ℕ := orientedVertexCount m - 1
  let T : LabelledMobileCell (n + 1) K := bdgjsTree hn2 m.cell
  let ε : Bool := bdgjsSign hn2 m.cell
  let M : ℕ := n + 1
  have hsize : T.1.tree.size = M := T.2.1
  let tc : TreeCode := ⟨T.1, ε⟩
  have htc : m.treeCode = tc := rfl
  have hcell : bdgjsMap hn2 T ε = m.cell := bdgjsMap_bdgjsTree hn2 m.cell
  have hR : OrientedRootedPointedBipartiteMap.ofRaw m.raw = (bdgjsMap hn2 T ε).1 := by
    rw [hcell]
    exact Classical.choose_spec (OrientedRootedPointedBipartiteMap.ofRaw_surjective m)
  obtain ⟨e, f, v, _hfaceSrc, _hdegree, hdist, hedge, _hfaceCorner, _hroot⟩ :=
    bdgjs_geometry hn2 T ε m.raw hR
  let toT : Fin M → Fin T.1.tree.size := fun i => ⟨i.1, by omega⟩
  let c : Fin M → OrbitClass m.raw.rotation.vertex :=
    fun i => (v (rightmostLeafProjection T.1 (toT i))).1
  have hproj_label : ∀ (L : WellLabelledPlaneTree) (i : Fin L.tree.size),
      L.label (rightmostLeafProjection L i).1 = L.label (L.tree.dfsEquiv i) := by
    intro L i
    have h := bdgjs_whiteContour_label L i
    rwa [bdgjs_whiteContour_projection] at h
  have hc_eq_proj : ∀ i j : Fin M, c i = c j ↔
      rightmostLeafProjection T.1 (toT i) = rightmostLeafProjection T.1 (toT j) := by
    intro i j
    constructor
    · intro h
      apply v.injective
      exact Subtype.ext h
    · intro h
      exact congrArg (fun x => (v x).1) h
  have hcorner_lt : ∀ {j : ℕ} (hj : j < n), m.cornerVertex j = c ⟨j, by omega⟩ := by
    intro j hj
    have hsrc := (hedge ⟨j, hj⟩).2.1
    rw [sampledPairs_cornerVertex_of_lt m hj]
    have hsrc' : orbit m.raw.rotation.vertex (bdgjsSourceDart m.raw ⟨j, hj⟩) =
        c ⟨j, by omega⟩ := by
      simpa [c, toT] using hsrc
    exact hsrc'
  have hcorner_last : m.cornerVertex n = c ⟨n, by omega⟩ := by
    have h0 : m.cornerVertex n = m.cornerVertex 0 := by
      unfold PointedMap.cornerVertex
      congr 1
      apply Fin.ext
      simp
    have hk_last : toT ⟨n, by omega⟩ =
        (⟨T.1.tree.size - 1, by have := T.1.tree.size_pos; omega⟩ : Fin T.1.tree.size) := by
      apply Fin.ext
      dsimp only [toT]
      have hpos := T.1.tree.size_pos
      omega
    have hc_eq : c ⟨n, by omega⟩ = c ⟨0, by omega⟩ := by
      dsimp only [c]
      rw [hk_last]
      have hterm := rightmostLeafProjection_terminal T.1
      have h0T : toT ⟨0, by omega⟩ = ⟨0, T.1.tree.size_pos⟩ := Fin.ext rfl
      rw [h0T]
      exact congrArg (fun x : LeafVertex T.1.tree => (v x).1) hterm
    rw [h0, hcorner_lt (by omega : 0 < n), hc_eq]
  have hcorner : ∀ i : Fin M, m.cornerVertex i.1 = c i := by
    intro i
    by_cases hin : i.1 < n
    · exact hcorner_lt hin
    · have hieq : i.1 = n := by omega
      have hi : i = ⟨n, by omega⟩ := Fin.ext hieq
      rw [hi]
      exact hcorner_last
  have hne : ∀ i : Fin M, c i ≠ m.raw.point := by
    intro i
    exact (v (rightmostLeafProjection T.1 (toT i))).2
  have hpoint : ∀ i : Fin M,
      ((mapSimpleGraph m.raw.rotation).dist (c i) m.raw.point : ℤ) =
        m.treeCode.label i.1 - minLabel m.treeCode.tree + 1 := by
    intro i
    have hd := hdist (rightmostLeafProjection T.1 (toT i))
    rw [shiftedLabel_eq, hproj_label T.1 (toT i)] at hd
    have hml : minLabel m.treeCode.tree = minLabel T.1 := rfl
    have hlab : m.treeCode.label i.1 = T.1.label (T.1.tree.dfsEquiv (toT i)) := by
      unfold TreeCode.label
      have hi : i.1 < m.treeCode.tree.tree.size := by
        change i.1 < T.1.tree.size
        omega
      rw [dite_eq_left hi]
      rfl
    change ((mapSimpleGraph m.raw.rotation).dist (c i) m.raw.point : ℤ) =
      m.treeCode.label i.1 - minLabel T.1 + 1
    rw [hlab]
    rw [← hd]
    ring
  have hinj : ∀ i j : Fin M, m.treeCode.word i.1 = 0 → m.treeCode.word j.1 = 0 →
      c i = c j → i = j := by
    intro i j hki hkj hcij
    have hproj : rightmostLeafProjection T.1 (toT i) = rightmostLeafProjection T.1 (toT j) :=
      (hc_eq_proj i j).mp hcij
    have hki' : treeWord T.1.tree i.1 = 0 := by
      simpa [TreeCode.word, tc, htc] using hki
    have hkj' : treeWord T.1.tree j.1 = 0 := by
      simpa [TreeCode.word, tc, htc] using hkj
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exfalso
      have hij : toT i ≤ toT j := Fin.le_def.mpr hlt.le
      have hp := (rightmostLeafProjection_eq_iff T.1 hij).mp hproj
      simp only [toT] at hp
      have hstep := sampledPairs_wordWalk_succ_of_zero (treeWord T.1.tree) hki'
      have hlow := hp.2 (i.1 + 1) (by omega) (by omega)
      omega
    · exact Fin.ext heq
    · exfalso
      have hji : toT j ≤ toT i := Fin.le_def.mpr hgt.le
      have hp := (rightmostLeafProjection_eq_iff T.1 hji).mp hproj.symm
      simp only [toT] at hp
      have hstep := sampledPairs_wordWalk_succ_of_zero (treeWord T.1.tree) hkj'
      have hlow := hp.2 (j.1 + 1) (by omega) (by omega)
      omega
  have hcard : Fintype.card {w : OrbitClass m.raw.rotation.vertex // w ≠ m.raw.point} =
      zeroCount m.treeCode.word (n + 1) := by
    have h1 : Fintype.card {w : OrbitClass m.raw.rotation.vertex // w ≠ m.raw.point} =
        Fintype.card (LeafVertex T.1.tree) :=
      (Fintype.card_congr v).symm
    rw [h1, sampledPairs_card_isLeaf]
    rw [show T.1.tree.degreeCount 0 = zeroCount (treeWord T.1.tree) T.1.tree.size from
      (sampledPairs_zeroCount_treeWord T.1.tree).symm]
    rw [hsize]
    rfl
  exact ⟨c, hcorner, hne, hinj, hcard, hpoint⟩

private lemma sampledPairs_integral_fintype_eq_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) :
    ∫ x, f x ∂μ = ∑ x, μ.real {x} * f x := by
  have hint : Integrable f μ := Integrable.of_finite
  rw [integral_fintype hint]
  simp [smul_eq_mul]

private lemma sampledPairs_integral_bind_fintype {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (K : α → Measure β)
    (_hK : ∀ a, IsProbabilityMeasure (K a)) (G : β → ℝ) (hInt : Integrable G (μ.bind K)) :
    ∫ y, G y ∂(μ.bind K) = ∑ a, μ.real {a} * ∫ y, G y ∂(K a) := by
  classical
  have hmeasK : Measurable K := Measurable.of_discrete
  have haeK : AEMeasurable K μ := hmeasK.aemeasurable
  have hdist : μ.bind K = Measure.sum (fun a : α => μ {a} • K a) := by
    have hmu : μ = Measure.sum (fun a : α => μ {a} • Measure.dirac a) :=
      (Measure.sum_smul_dirac μ).symm
    conv_lhs => rw [hmu]
    rw [Measure.bind_sum]
    · congr 1
      funext a
      rw [Measure.bind_smul _ _ (Measurable.of_discrete.aemeasurable),
        Measure.dirac_bind hmeasK]
    · exact AEMeasurable.of_discrete
  rw [hdist] at hInt ⊢
  rw [integral_sum_measure hInt]
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_smul_measure, smul_eq_mul]
  rfl

private lemma sampledPairs_integral_uniform {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∫ x, f x ∂(Measure.uniformOfFinset (Finset.univ : Finset α)) =
      (Fintype.card α : ℝ)⁻¹ * ∑ x, f x := by
  classical
  have hprob : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) :=
    isProbabilityMeasure_uniformOfFinset_univ
  let : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset α)) := hprob
  rw [sampledPairs_integral_fintype_eq_sum]
  have hsing : ∀ x : α, (Measure.uniformOfFinset (Finset.univ : Finset α)).real {x} =
      (Fintype.card α : ℝ)⁻¹ := by
    intro x
    rw [Measure.real_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x)]
    simp
  simp_rw [hsing]
  rw [← Finset.mul_sum]

private noncomputable def sampledPairsBlockPt (Q a : ℕ) (hQ : 0 < Q) (ha : a ≤ Q) : I :=
  ⟨(a : ℝ) / (Q : ℝ),
    div_nonneg (Nat.cast_nonneg a) (Nat.cast_pos.mpr hQ).le,
    (div_le_one (Nat.cast_pos.mpr hQ)).mpr (by exact_mod_cast ha)⟩

private lemma sampledPairsBlockPt_val (Q a : ℕ) (hQ : 0 < Q) (ha : a ≤ Q) :
    (sampledPairsBlockPt Q a hQ ha : ℝ) = (a : ℝ) / (Q : ℝ) := rfl

private noncomputable def sampledPairsBin (Q : ℕ) (hQ : 0 < Q) (q : Fin Q) : Set I :=
  Ioc (sampledPairsBlockPt Q q.1 hQ (Nat.le_of_lt q.2))
    (sampledPairsBlockPt Q (q.1 + 1) hQ (Nat.succ_le_of_lt q.2))

private lemma sampledPairs_volume_bin {Q : ℕ} (hQ : 0 < Q) (q : Fin Q) :
    volume (sampledPairsBin Q hQ q) = (Q : ENNReal)⁻¹ := by
  unfold sampledPairsBin
  rw [unitInterval.volume_Ioc]
  have hsub : ((sampledPairsBlockPt Q (q.1 + 1) hQ (Nat.succ_le_of_lt q.2) : I) : ℝ) -
      ((sampledPairsBlockPt Q q.1 hQ (Nat.le_of_lt q.2) : I) : ℝ) = 1 / (Q : ℝ) := by
    rw [sampledPairsBlockPt_val, sampledPairsBlockPt_val, ← sub_div]
    congr 1
    push_cast
    ring
  rw [hsub, one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hQ)]
  simp

private lemma sampledPairs_bin_pairwiseDisjoint {Q : ℕ} (hQ : 0 < Q) :
    Pairwise (Function.onFun Disjoint (sampledPairsBin Q hQ)) := by
  intro q r hqr
  rw [Function.onFun, Set.disjoint_left]
  intro u huq hur
  rcases lt_or_gt_of_ne hqr with hlt | hgt
  · have hle : q.1 + 1 ≤ r.1 := Nat.succ_le_of_lt hlt
    have h1 : (u : ℝ) ≤ ((q.1 + 1 : ℕ) : ℝ) / (Q : ℝ) := by
      have h := huq.2
      change (u : ℝ) ≤ (sampledPairsBlockPt Q (q.1 + 1) hQ (Nat.succ_le_of_lt q.2) : ℝ) at h
      rwa [sampledPairsBlockPt_val] at h
    have h2 : (r.1 : ℝ) / (Q : ℝ) < (u : ℝ) := by
      have h := hur.1
      change (sampledPairsBlockPt Q r.1 hQ (Nat.le_of_lt r.2) : ℝ) < (u : ℝ) at h
      rwa [sampledPairsBlockPt_val] at h
    have hle' : ((q.1 + 1 : ℕ) : ℝ) / (Q : ℝ) ≤ (r.1 : ℝ) / (Q : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg Q)
    linarith
  · have hle : r.1 + 1 ≤ q.1 := Nat.succ_le_of_lt hgt
    have h1 : (u : ℝ) ≤ ((r.1 + 1 : ℕ) : ℝ) / (Q : ℝ) := by
      have h := hur.2
      change (u : ℝ) ≤ (sampledPairsBlockPt Q (r.1 + 1) hQ (Nat.succ_le_of_lt r.2) : ℝ) at h
      rwa [sampledPairsBlockPt_val] at h
    have h2 : (q.1 : ℝ) / (Q : ℝ) < (u : ℝ) := by
      have h := huq.1
      change (sampledPairsBlockPt Q q.1 hQ (Nat.le_of_lt q.2) : ℝ) < (u : ℝ) at h
      rwa [sampledPairsBlockPt_val] at h
    have hle' : ((r.1 + 1 : ℕ) : ℝ) / (Q : ℝ) ≤ (q.1 : ℝ) / (Q : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg Q)
    linarith

private lemma sampledPairs_iUnion_bin {Q : ℕ} (hQ : 0 < Q) :
    (⋃ q : Fin Q, sampledPairsBin Q hQ q) = Ioc (0 : I) 1 := by
  ext t
  constructor
  · intro hq
    rw [Set.mem_iUnion] at hq
    rcases hq with ⟨q, hq⟩
    constructor
    · have h := hq.1
      change (sampledPairsBlockPt Q q.1 hQ (Nat.le_of_lt q.2) : ℝ) < (t : ℝ) at h
      rw [sampledPairsBlockPt_val] at h
      have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_nonneg _
      have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
      have hdiv : (0 : ℝ) ≤ (q.1 : ℝ) / (Q : ℝ) := div_nonneg hq0 hQpos.le
      change (0 : ℝ) < (t : ℝ)
      exact lt_of_le_of_lt hdiv h
    · have h := hq.2
      change (t : ℝ) ≤ (sampledPairsBlockPt Q (q.1 + 1) hQ (Nat.succ_le_of_lt q.2) : ℝ) at h
      rw [sampledPairsBlockPt_val] at h
      have hle : ((q.1 + 1 : ℕ) : ℝ) / (Q : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hQ)]
        exact_mod_cast Nat.succ_le_of_lt q.2
      change (t : ℝ) ≤ 1
      exact le_trans h hle
  · intro ht
    have htpos : 0 < (t : ℝ) := ht.1
    have htle : (t : ℝ) ≤ 1 := t.2.2
    let X : ℝ := (Q : ℝ) * (t : ℝ)
    have hXpos : 0 < X := mul_pos (Nat.cast_pos.mpr hQ) htpos
    have hXle : X ≤ (Q : ℝ) := by simpa [X] using mul_le_of_le_one_right (Nat.cast_nonneg Q) htle
    have hceilpos : 1 ≤ Nat.ceil X := by
      rw [Nat.one_le_ceil_iff]
      exact hXpos
    have hceil_le : Nat.ceil X ≤ Q := by
      exact Nat.ceil_le.mpr hXle
    let q : ℕ := Nat.ceil X - 1
    have hq_lt_Q : q < Q := by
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
    have hX_le_q1 : X ≤ (q : ℝ) + 1 := by
      have hq1 : (q : ℝ) + 1 = (Nat.ceil X : ℝ) := by
        dsimp [q]
        rw [Nat.cast_sub hceilpos]
        norm_num
      rw [hq1]
      exact Nat.le_ceil X
    refine Set.mem_iUnion.mpr ⟨⟨q, hq_lt_Q⟩, ?_⟩
    constructor
    · change (sampledPairsBlockPt Q q hQ (Nat.le_of_lt hq_lt_Q) : ℝ) < (t : ℝ)
      rw [sampledPairsBlockPt_val]
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hQ)]
      linarith [hq_lt_X]
    · change (t : ℝ) ≤ (sampledPairsBlockPt Q (q + 1) hQ (Nat.succ_le_of_lt hq_lt_Q) : ℝ)
      rw [sampledPairsBlockPt_val]
      rw [le_div_iff₀ (Nat.cast_pos.mpr hQ)]
      have hXQ : (t : ℝ) * (Q : ℝ) ≤ (q : ℝ) + 1 := by
        dsimp [X] at hX_le_q1
        linarith [hX_le_q1]
      simpa [Nat.cast_add, Nat.cast_one] using hXQ

private lemma sampledPairs_integral_bins {Q : ℕ} (hQ : 0 < Q) {g : I → ℝ}
    (hg : Continuous g) {B : ℝ} (hgB : ∀ t, |g t| ≤ B) :
    ∫ t : I, g t = ∑ q : Fin Q, ∫ t in sampledPairsBin Q hQ q, g t := by
  have hint : Integrable g (volume : Measure I) :=
    Integrable.of_bound hg.measurable.aestronglyMeasurable B
      (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using hgB t)
  have hae : ∀ᵐ t ∂(volume : Measure I), t ∈ Ioc (0 : I) 1 := by
    rw [ae_iff]
    change volume {t : I | t ∉ Ioc (0 : I) 1} = 0
    have hcompl : {t : I | t ∉ Ioc (0 : I) 1} = {0} := by
      ext t
      constructor
      · intro h
        have hle : (t : ℝ) ≤ 0 := by
          by_contra hgt
          exact h ⟨lt_of_not_ge hgt, t.2.2⟩
        exact Subtype.ext (le_antisymm hle t.2.1)
      · intro h
        rw [h]
        simp
    rw [hcompl]
    simp
  rw [integral_eq_setIntegral hae g]
  rw [← sampledPairs_iUnion_bin hQ]
  have hsplit : ∫ x in (⋃ q : Fin Q, sampledPairsBin Q hQ q), g x =
      ∑ q : Fin Q, ∫ x in sampledPairsBin Q hQ q, g x :=
    integral_iUnion_fintype (s := sampledPairsBin Q hQ)
      (fun q => measurableSet_Ioc)
      (fun q r hqr => sampledPairs_bin_pairwiseDisjoint hQ hqr)
      (fun q => hint.integrableOn)
  exact hsplit

private noncomputable def sampledPairsIdxBound (M Q a : ℕ) : ℕ :=
  Nat.ceil ((a : ℝ) * (M : ℝ) / (Q : ℝ))

private lemma sampledPairsIdxBound_zero (M Q : ℕ) : sampledPairsIdxBound M Q 0 = 0 := by
  simp [sampledPairsIdxBound]

private lemma sampledPairsIdxBound_top {M Q : ℕ} (hQ : 0 < Q) :
    sampledPairsIdxBound M Q Q = M := by
  have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h : (Q : ℝ) * (M : ℝ) / (Q : ℝ) = (M : ℝ) := by field_simp [hQne]
  simp [sampledPairsIdxBound, h]

private lemma sampledPairsIdxBound_mono (M Q : ℕ) {a c : ℕ} (hac : a ≤ c) :
    sampledPairsIdxBound M Q a ≤ sampledPairsIdxBound M Q c := by
  unfold sampledPairsIdxBound
  apply Nat.ceil_le_ceil
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hQ : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hac) hM) hQ

private lemma sampledPairsIdxBound_le_iff {M Q a i : ℕ} (hQ : 0 < Q) :
    sampledPairsIdxBound M Q a ≤ i ↔ a * M ≤ i * Q := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  unfold sampledPairsIdxBound
  rw [Nat.ceil_le]
  rw [div_le_iff₀ hQpos]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

private lemma sampledPairsIdxBound_lt_iff {M Q a i : ℕ} (hQ : 0 < Q) :
    i < sampledPairsIdxBound M Q a ↔ i * Q < a * M := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  unfold sampledPairsIdxBound
  rw [Nat.lt_ceil]
  rw [lt_div_iff₀ hQpos]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

private lemma sampledPairsIdxBound_div_close {M Q a : ℕ} (hM : 0 < M) (hQ : 0 < Q) :
    |(sampledPairsIdxBound M Q a : ℝ) / (M : ℝ) - (a : ℝ) / (Q : ℝ)| ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hx0 : (0 : ℝ) ≤ (a : ℝ) * (M : ℝ) / (Q : ℝ) := by positivity
  have hle : (a : ℝ) * (M : ℝ) / (Q : ℝ) ≤ (sampledPairsIdxBound M Q a : ℝ) :=
    Nat.le_ceil _
  have hlt : (sampledPairsIdxBound M Q a : ℝ) < (a : ℝ) * (M : ℝ) / (Q : ℝ) + 1 :=
    Nat.ceil_lt_add_one hx0
  have hdiff : (sampledPairsIdxBound M Q a : ℝ) / (M : ℝ) - (a : ℝ) / (Q : ℝ) =
      ((sampledPairsIdxBound M Q a : ℝ) - (a : ℝ) * (M : ℝ) / (Q : ℝ)) / (M : ℝ) := by
    field_simp [hMpos.ne', hQpos.ne']
  rw [hdiff, abs_of_nonneg (div_nonneg (by linarith) hMpos.le)]
  rw [div_le_div_iff₀ hMpos hMpos]
  nlinarith

private lemma sampledPairs_blockOf_eq_iff {M Q i a : ℕ} (hM : 0 < M) (hQ : 0 < Q) :
    (i * Q) / M = a ↔
      sampledPairsIdxBound M Q a ≤ i ∧ i < sampledPairsIdxBound M Q (a + 1) := by
  have h1 : a ≤ (i * Q) / M ↔ a * M ≤ i * Q := by
    rw [Nat.le_div_iff_mul_le hM]
  have h2 : (i * Q) / M < a + 1 ↔ i * Q < (a + 1) * M := by
    rw [Nat.div_lt_iff_lt_mul hM]
  constructor
  · intro h
    constructor
    · rw [sampledPairsIdxBound_le_iff hQ]
      exact h1.mp h.ge
    · rw [sampledPairsIdxBound_lt_iff hQ]
      have : (i * Q) / M < a + 1 := by omega
      exact h2.mp this
  · rintro ⟨hlo, hup⟩
    have hlo' : a * M ≤ i * Q := (sampledPairsIdxBound_le_iff hQ).mp hlo
    have hup' : i * Q < (a + 1) * M := (sampledPairsIdxBound_lt_iff hQ).mp hup
    have : a ≤ (i * Q) / M := h1.mpr hlo'
    have : (i * Q) / M < a + 1 := h2.mpr hup'
    omega

private lemma sampledPairs_time_in_block {M Q i a : ℕ} (hM : 0 < M) (hQ : 0 < Q)
    (hlo : sampledPairsIdxBound M Q a ≤ i) (hup : i < sampledPairsIdxBound M Q (a + 1)) :
    (a : ℝ) / (Q : ℝ) ≤ (i : ℝ) / (M : ℝ) ∧
      (i : ℝ) / (M : ℝ) < ((a + 1 : ℕ) : ℝ) / (Q : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hlo' : a * M ≤ i * Q := (sampledPairsIdxBound_le_iff hQ).mp hlo
  have hup' : i * Q < (a + 1) * M := (sampledPairsIdxBound_lt_iff hQ).mp hup
  constructor
  · rw [div_le_div_iff₀ hQpos hMpos]
    have : (a : ℝ) * (M : ℝ) ≤ (i : ℝ) * (Q : ℝ) := by exact_mod_cast hlo'
    linarith
  · rw [div_lt_div_iff₀ hMpos hQpos]
    have hthis : (i : ℝ) * (Q : ℝ) < ((a : ℝ) + 1) * (M : ℝ) := by
      have : (i : ℝ) * (Q : ℝ) < ((a + 1 : ℕ) : ℝ) * (M : ℝ) := by exact_mod_cast hup'
      simpa [Nat.cast_add, Nat.cast_one] using this
    push_cast
    nlinarith [hthis]

private lemma sampledPairs_bin_dist_le {Q : ℕ} (hQ : 0 < Q) (q : Fin Q) {t : I}
    (ht : t ∈ sampledPairsBin Q hQ q) :
    dist t (sampledPairsBlockPt Q q.1 hQ (Nat.le_of_lt q.2)) ≤ (1 : ℝ) / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hlo : (q.1 : ℝ) / (Q : ℝ) < (t : ℝ) := by
    have h := ht.1
    change (sampledPairsBlockPt Q q.1 hQ (Nat.le_of_lt q.2) : ℝ) < (t : ℝ) at h
    rwa [sampledPairsBlockPt_val] at h
  have hup : (t : ℝ) ≤ ((q.1 + 1 : ℕ) : ℝ) / (Q : ℝ) := by
    have h := ht.2
    change (t : ℝ) ≤ (sampledPairsBlockPt Q (q.1 + 1) hQ (Nat.succ_le_of_lt q.2) : ℝ) at h
    rwa [sampledPairsBlockPt_val] at h
  rw [Subtype.dist_eq, Real.dist_eq]
  rw [sampledPairsBlockPt_val]
  have hsub : ((q.1 + 1 : ℕ) : ℝ) / (Q : ℝ) - (q.1 : ℝ) / (Q : ℝ) = 1 / (Q : ℝ) := by
    rw [← sub_div]
    congr 1
    push_cast
    ring
  rw [abs_of_pos (sub_pos.mpr hlo)]
  linarith

private lemma sampledPairs_bin_real {Q : ℕ} (hQ : 0 < Q) (q : Fin Q) :
    volume.real (sampledPairsBin Q hQ q) = 1 / (Q : ℝ) := by
  rw [Measure.real_def, sampledPairs_volume_bin hQ q]
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [one_div]

private lemma sampledPairs_bin_integral_approx {Q : ℕ} (hQ : 0 < Q) (q : Fin Q)
    {g : I → ℝ} {ε : ℝ}
    (hIntg : IntegrableOn g (sampledPairsBin Q hQ q) (volume : Measure I))
    (hmod : ∀ t ∈ sampledPairsBin Q hQ q,
      |g t - g (sampledPairsBlockPt Q q.1 hQ (Nat.le_of_lt q.2))| ≤ ε) :
    |(1 / (Q : ℝ)) * g (sampledPairsBlockPt Q q.1 hQ (Nat.le_of_lt q.2)) -
        ∫ t in sampledPairsBin Q hQ q, g t| ≤ ε / (Q : ℝ) := by
  set c := g (sampledPairsBlockPt Q q.1 hQ (Nat.le_of_lt q.2))
  have hvol := sampledPairs_bin_real hQ q
  have hIntc : IntegrableOn (fun _ : I => c) (sampledPairsBin Q hQ q) (volume : Measure I) :=
    integrable_const c
  have hsub : ∫ t in sampledPairsBin Q hQ q, (g t - c) ∂volume =
      (∫ t in sampledPairsBin Q hQ q, g t) - c * (1 / (Q : ℝ)) := by
    have h := integral_sub (μ := (volume : Measure I).restrict (sampledPairsBin Q hQ q)) hIntg hIntc
    rw [setIntegral_const, smul_eq_mul, hvol] at h
    simpa [mul_comm] using h
  have hint_abs : IntegrableOn (fun t : I => |g t - c|) (sampledPairsBin Q hQ q) (volume : Measure I) :=
    (hIntg.sub hIntc).norm
  have hint_eps : IntegrableOn (fun _ : I => ε) (sampledPairsBin Q hQ q) (volume : Measure I) :=
    integrable_const ε
  have habs : ∫ t in sampledPairsBin Q hQ q, |g t - c| ∂volume ≤
      ∫ t in sampledPairsBin Q hQ q, ε ∂volume := by
    refine setIntegral_mono_on hint_abs hint_eps measurableSet_Ioc ?_
    intro t ht
    exact hmod t ht
  have hbound : |∫ t in sampledPairsBin Q hQ q, (g t - c) ∂volume| ≤ ε * (1 / (Q : ℝ)) := by
    calc
      |∫ t in sampledPairsBin Q hQ q, (g t - c) ∂volume|
        ≤ ∫ t in sampledPairsBin Q hQ q, |g t - c| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ t in sampledPairsBin Q hQ q, ε ∂volume := habs
      _ = ε * (1 / (Q : ℝ)) := by
        rw [setIntegral_const, smul_eq_mul, hvol]
        ring
  calc
    |(1 / (Q : ℝ)) * g (sampledPairsBlockPt Q q.1 hQ (Nat.le_of_lt q.2)) -
        ∫ t in sampledPairsBin Q hQ q, g t|
      = |∫ t in sampledPairsBin Q hQ q, (g t - c) ∂volume| := by
        rw [hsub]
        rw [show (1 / (Q : ℝ)) * g (sampledPairsBlockPt Q q.1 hQ (Nat.le_of_lt q.2)) =
            c * (1 / (Q : ℝ)) by simp [c, mul_comm]]
        exact abs_sub_comm _ _
    _ ≤ ε * (1 / (Q : ℝ)) := hbound
    _ = ε / (Q : ℝ) := by ring

private lemma sampledPairs_leaf_avg_one_bound {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q)
    (k : ℕ → ℕ) {κ ε B : ℝ} (hκ : 0 ≤ κ) (_hε : 0 ≤ ε)
    (hclock : ∀ b ≤ M, |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)| ≤ κ)
    (hZpos : 0 < zeroCount k M) {g : I → ℝ} (hg : Continuous g)
    (hgB : ∀ t, |g t| ≤ B)
    (hmod : ∀ x y : I, dist x y ≤ (1 : ℝ) / (Q : ℝ) → |g x - g y| ≤ ε) :
    |(zeroCount k M : ℝ)⁻¹ *
        (∑ i : {i : Fin M // k i.1 = 0},
          g (sampledPairsGridPoint M i.1 hM (Nat.le_of_lt i.1.2))) - ∫ t : I, g t| ≤
      2 * ε + B * (Q : ℝ) * (2 * κ + 2 / (M : ℝ)) := by
  classical
  let Z : ℕ := zeroCount k M
  have hZR : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZpos
  let Zsub := {i : Fin M // k i.1 = 0}
  let blockOf : Zsub → Fin Q := fun x =>
    ⟨(x.1.1 * Q) / M, by
      have hx : x.1.1 < M := x.1.2
      have hlt : x.1.1 * Q < M * Q := by
        nlinarith [Nat.mul_lt_mul_of_pos_left hx hQ]
      have h1 : x.1.1 * Q < M * Q := by
        simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right hx hQ
      exact Nat.div_lt_of_lt_mul h1⟩
  let b (a : ℕ) : ℕ := sampledPairsIdxBound M Q a
  have hb0 : b 0 = 0 := sampledPairsIdxBound_zero M Q
  have hbQ : b Q = M := sampledPairsIdxBound_top hQ
  have hbmono : Monotone b := fun a c hac => sampledPairsIdxBound_mono M Q hac
  have hmem : ∀ (x : Zsub) (a : Fin Q), blockOf x = a ↔ b a.1 ≤ x.1.1 ∧ x.1.1 < b (a.1 + 1) := by
    intro x a
    have hval : blockOf x = a ↔ (x.1.1 * Q) / M = a.1 := by
      constructor
      · intro h; exact congrArg Fin.val h
      · intro h; exact Fin.ext h
    rw [hval]
    exact sampledPairs_blockOf_eq_iff hM hQ
  let fiber : Fin Q → Finset Zsub := fun a => (Finset.univ : Finset Zsub).filter (fun x => blockOf x = a)
  have hfiber_card : ∀ a : Fin Q, (fiber a).card =
      zeroCount k (b (a.1 + 1)) - zeroCount k (b a.1) := by
    intro a
    have hle : b a.1 ≤ b (a.1 + 1) := hbmono (Nat.le_succ _)
    have hbij : (fiber a).card =
        ((Finset.Ico (b a.1) (b (a.1 + 1))).filter (fun i => k i = 0)).card := by
      refine Finset.card_bij (fun x _ => x.1.1) ?_ ?_ ?_
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        have hb := (hmem x a).mp hx'
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb.1, hb.2⟩, x.2⟩
      · intro x _ y _ hxy
        apply Subtype.ext
        apply Fin.ext
        exact hxy
      · intro i hi
        have hi' := Finset.mem_filter.mp hi
        have hI := Finset.mem_Ico.mp hi'.1
        have htop : b (a.1 + 1) ≤ M := by
          have : a.1 + 1 ≤ Q := Nat.succ_le_of_lt a.2
          simpa [hbQ] using hbmono this
        have hiM : i < M := lt_of_lt_of_le hI.2 htop
        let x : Zsub := ⟨⟨i, hiM⟩, hi'.2⟩
        refine ⟨x, ?_, rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        apply (hmem x a).mpr
        exact ⟨hI.1, hI.2⟩
    have hcardIco : ((Finset.Ico (b a.1) (b (a.1 + 1))).filter (fun i => k i = 0)).card =
        zeroCount k (b (a.1 + 1)) - zeroCount k (b a.1) := by
      have htop : b (a.1 + 1) ≤ M := by
        have : a.1 + 1 ≤ Q := Nat.succ_le_of_lt a.2
        simpa [hbQ] using hbmono this
      have hunion : (Finset.range (b (a.1 + 1))).filter (fun i => k i = 0) =
          (Finset.range (b a.1)).filter (fun i => k i = 0) ∪
            (Finset.Ico (b a.1) (b (a.1 + 1))).filter (fun i => k i = 0) := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico, ← Finset.filter_union,
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) hle]
      have hdisj : Disjoint ((Finset.range (b a.1)).filter (fun i => k i = 0))
          ((Finset.Ico (b a.1) (b (a.1 + 1))).filter (fun i => k i = 0)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := Finset.mem_filter.mp hi1
        have h2 := Finset.mem_filter.mp hi2
        have h1' := Finset.mem_range.mp h1.1
        have h2' := Finset.mem_Ico.mp h2.1
        exact (not_lt_of_ge h2'.1) h1'
      have hcard := Finset.card_union_of_disjoint hdisj
      unfold zeroCount
      rw [hunion, hcard]
      omega
    rw [hbij, hcardIco]
  -- split the sum into blocks
  have hsum_split : (∑ x : Zsub, g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))) =
      ∑ a : Fin Q, (∑ x ∈ fiber a, g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))) := by
    exact (Finset.sum_fiberwise (Finset.univ : Finset Zsub) blockOf
      (fun x : Zsub => g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2)))).symm
  have hterm : ∀ a : Fin Q,
      |(∑ x ∈ fiber a, g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))) -
        ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))| ≤
      ((fiber a).card : ℝ) * ε := by
    intro a
    have hdist_a : ∀ x ∈ fiber a,
        dist (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))
          (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2)) ≤ (1 : ℝ) / (Q : ℝ) := by
      intro x hx
      have hxb := (hmem x a).mp (Finset.mem_filter.mp hx).2
      have htime := sampledPairs_time_in_block hM hQ hxb.1 hxb.2
      rw [Subtype.dist_eq, Real.dist_eq]
      have hlow : (a.1 : ℝ) / (Q : ℝ) ≤ (x.1.1 : ℝ) / (M : ℝ) := htime.1
      have hup : (x.1.1 : ℝ) / (M : ℝ) < ((a.1 + 1 : ℕ) : ℝ) / (Q : ℝ) := htime.2
      have hstep : ((a.1 + 1 : ℕ) : ℝ) / (Q : ℝ) - (a.1 : ℝ) / (Q : ℝ) = 1 / (Q : ℝ) := by
        rw [← sub_div]; congr 1; push_cast; ring
      rw [sampledPairsGridPoint_val, sampledPairsBlockPt_val, abs_of_nonneg (sub_nonneg.mpr hlow)]
      linarith
    have hsumsub : (∑ x ∈ fiber a, g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))) -
        ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2)) =
        ∑ x ∈ fiber a, (g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2)) -
          g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsumsub]
    calc
      |∑ x ∈ fiber a, (g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2)) -
          g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2)))| ≤
        ∑ x ∈ fiber a, |g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2)) -
          g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ fiber a, ε := by
        apply Finset.sum_le_sum
        intro x hx
        exact hmod _ _ (hdist_a x hx)
      _ = ((fiber a).card : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul]
  have hS_bound : |(∑ x : Zsub, g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))) -
      ∑ a : Fin Q, ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))| ≤
      (Z : ℝ) * ε := by
    rw [hsum_split]
    calc
      |(∑ a : Fin Q, ∑ x ∈ fiber a, g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))) -
          ∑ a : Fin Q, ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))|
        = |∑ a : Fin Q, ((∑ x ∈ fiber a, g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))) -
            ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2)))| := by
          rw [← Finset.sum_sub_distrib]
      _ ≤ ∑ a : Fin Q, |(∑ x ∈ fiber a, g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))) -
            ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin Q, ((fiber a).card : ℝ) * ε := Finset.sum_le_sum fun a _ => hterm a
      _ = (∑ a : Fin Q, ((fiber a).card : ℝ)) * ε := by rw [Finset.sum_mul]
      _ = (Z : ℝ) * ε := by
        congr 1
        have hsumcard' : ∑ a : Fin Q, (fiber a).card = (Finset.univ : Finset Zsub).card := by
          have h := Finset.card_eq_sum_card_fiberwise (f := blockOf)
            (s := (Finset.univ : Finset Zsub)) (t := (Finset.univ : Finset (Fin Q)))
            (fun x _ => Finset.mem_univ (blockOf x))
          simpa [fiber] using h.symm
        have hsumcard : ∑ a : Fin Q, ((fiber a).card : ℝ) = (Finset.univ : Finset Zsub).card := by
          exact_mod_cast hsumcard'
        rw [hsumcard]
        simp [Z, Zsub, sampledPairs_card_zeroPos]
  have hclock_a : ∀ a : Fin Q,
      |((fiber a).card : ℝ) / (Z : ℝ) - 1 / (Q : ℝ)| ≤ 2 * κ + 2 / (M : ℝ) := by
    intro a
    have hle21 : b a.1 ≤ M := by
      simpa [hbQ] using hbmono (Nat.le_of_lt a.2)
    have hle22 : b (a.1 + 1) ≤ M := by
      simpa [hbQ] using hbmono (Nat.succ_le_of_lt a.2)
    have hcz : zeroCount k (b a.1) ≤ zeroCount k (b (a.1 + 1)) := by
      unfold zeroCount
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨lt_of_lt_of_le hi.1 (hbmono (Nat.le_succ _)), hi.2⟩
    have hclock0 := hclock (b a.1) hle21
    have hclock1 := hclock (b (a.1 + 1)) hle22
    have hround0 := sampledPairsIdxBound_div_close hM hQ (a := a.1)
    have hround1 := sampledPairsIdxBound_div_close hM hQ (a := a.1 + 1)
    have hZne : (Z : ℝ) ≠ 0 := hZR.ne'
    have hMne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
    have hrew : ((fiber a).card : ℝ) / (Z : ℝ) - 1 / (Q : ℝ) =
        ((zeroCount k (b (a.1 + 1)) : ℝ) / (Z : ℝ) - (b (a.1 + 1) : ℝ) / (M : ℝ)) -
        ((zeroCount k (b a.1) : ℝ) / (Z : ℝ) - (b a.1 : ℝ) / (M : ℝ)) +
        (((b (a.1 + 1) : ℝ) / (M : ℝ) - (b a.1 : ℝ) / (M : ℝ)) - 1 / (Q : ℝ)) := by
      rw [hfiber_card a, Nat.cast_sub hcz]
      field_simp [hZne, hMne]
      ring
    have hround : |((b (a.1 + 1) : ℝ) / (M : ℝ) - (b a.1 : ℝ) / (M : ℝ)) - 1 / (Q : ℝ)| ≤
        2 / (M : ℝ) := by
      have heq : ((b (a.1 + 1) : ℝ) / (M : ℝ) - (b a.1 : ℝ) / (M : ℝ)) - 1 / (Q : ℝ) =
          ((b (a.1 + 1) : ℝ) / (M : ℝ) - ((a.1 + 1 : ℕ) : ℝ) / (Q : ℝ)) -
          ((b a.1 : ℝ) / (M : ℝ) - (a.1 : ℝ) / (Q : ℝ)) := by
        rw [← sub_div]
        push_cast
        ring
      rw [heq]
      calc
        |((b (a.1 + 1) : ℝ) / (M : ℝ) - ((a.1 + 1 : ℕ) : ℝ) / (Q : ℝ)) -
            ((b a.1 : ℝ) / (M : ℝ) - (a.1 : ℝ) / (Q : ℝ))|
          ≤ |(b (a.1 + 1) : ℝ) / (M : ℝ) - ((a.1 + 1 : ℕ) : ℝ) / (Q : ℝ)| +
            |(b a.1 : ℝ) / (M : ℝ) - (a.1 : ℝ) / (Q : ℝ)| := abs_sub _ _
        _ ≤ 1 / (M : ℝ) + 1 / (M : ℝ) := add_le_add hround1 hround0
        _ = 2 / (M : ℝ) := by ring
    rw [hrew]
    let A : ℝ := (zeroCount k (b (a.1 + 1)) : ℝ) / (Z : ℝ) - (b (a.1 + 1) : ℝ) / (M : ℝ)
    let B : ℝ := (zeroCount k (b a.1) : ℝ) / (Z : ℝ) - (b a.1 : ℝ) / (M : ℝ)
    let C : ℝ := ((b (a.1 + 1) : ℝ) / (M : ℝ) - (b a.1 : ℝ) / (M : ℝ)) - 1 / (Q : ℝ)
    have hA : |A| ≤ κ := hclock1
    have hB : |B| ≤ κ := hclock0
    have hC : |C| ≤ 2 / (M : ℝ) := hround
    have htri : |A - B + C| ≤ |A| + |B| + |C| := by
      calc
        |A - B + C| ≤ |A - B| + |C| := abs_add_le _ _
        _ ≤ (|A| + |B|) + |C| := by
          gcongr
          exact abs_sub _ _
        _ = |A| + |B| + |C| := by ring
    linarith [htri, hA, hB, hC]
  have hinner : |(Z : ℝ)⁻¹ *
      (∑ a : Fin Q, ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))) -
      ∑ a : Fin Q, (1 / (Q : ℝ)) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))| ≤
      B * (Q : ℝ) * (2 * κ + 2 / (M : ℝ)) := by
    have hEq : (Z : ℝ)⁻¹ *
        (∑ a : Fin Q, ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))) -
        ∑ a : Fin Q, (1 / (Q : ℝ)) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2)) =
        ∑ a : Fin Q, (((fiber a).card : ℝ) / (Z : ℝ) - 1 / (Q : ℝ)) *
          g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      field_simp [hZR.ne']
    rw [hEq]
    calc
      |∑ a : Fin Q, (((fiber a).card : ℝ) / (Z : ℝ) - 1 / (Q : ℝ)) *
          g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))|
        ≤ ∑ a : Fin Q, |(((fiber a).card : ℝ) / (Z : ℝ) - 1 / (Q : ℝ)) *
            g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin Q, (2 * κ + 2 / (M : ℝ)) * B := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        have hgabs : |g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))| ≤ B := hgB _
        have hBpos : 0 ≤ B := le_trans (abs_nonneg _) hgabs
        have hrho_nonneg : 0 ≤ 2 * κ + 2 / (M : ℝ) := by
          have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
          have h1 : 0 ≤ 2 / (M : ℝ) := div_nonneg (by norm_num) hMpos.le
          nlinarith
        exact mul_le_mul (hclock_a a) hgabs (abs_nonneg _) hrho_nonneg
      _ = B * (Q : ℝ) * (2 * κ + 2 / (M : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hI_bound : |(∑ a : Fin Q, (1 / (Q : ℝ)) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))) -
      ∫ t : I, g t| ≤ ε := by
    have hint : Integrable g (volume : Measure I) :=
      Integrable.of_bound hg.measurable.aestronglyMeasurable B
        (ae_of_all _ fun t => by simpa [Real.norm_eq_abs] using hgB t)
    rw [sampledPairs_integral_bins hQ hg hgB]
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ a : Fin Q, ((1 / (Q : ℝ)) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2)) -
          ∫ t in sampledPairsBin Q hQ a, g t)|
        ≤ ∑ a : Fin Q, |(1 / (Q : ℝ)) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2)) -
            ∫ t in sampledPairsBin Q hQ a, g t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin Q, ε / (Q : ℝ) := by
        apply Finset.sum_le_sum
        intro a _
        apply sampledPairs_bin_integral_approx hQ a hint.integrableOn
        intro t ht
        exact hmod _ _ (sampledPairs_bin_dist_le hQ a ht)
      _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [(Nat.cast_pos.mpr hQ).ne']
  have hdiffS : |(Z : ℝ)⁻¹ *
        (∑ x : Zsub, g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))) -
      (Z : ℝ)⁻¹ *
        (∑ a : Fin Q, ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2)))| ≤ ε := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hZR)]
    rw [inv_mul_le_iff₀ hZR]
    simpa using hS_bound
  calc
    |(Z : ℝ)⁻¹ * (∑ x : Zsub, g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))) - ∫ t : I, g t|
      = |((Z : ℝ)⁻¹ * (∑ x : Zsub, g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))) -
          (Z : ℝ)⁻¹ * (∑ a : Fin Q, ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2)))) +
          ((Z : ℝ)⁻¹ * (∑ a : Fin Q, ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))) -
          ∑ a : Fin Q, (1 / (Q : ℝ)) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))) +
          ((∑ a : Fin Q, (1 / (Q : ℝ)) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))) -
          ∫ t : I, g t)| := by ring_nf
    _ ≤ |(Z : ℝ)⁻¹ * (∑ x : Zsub, g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))) -
          (Z : ℝ)⁻¹ * (∑ a : Fin Q, ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2)))| +
        |(Z : ℝ)⁻¹ * (∑ a : Fin Q, ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))) -
          ∑ a : Fin Q, (1 / (Q : ℝ)) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))| +
        |(∑ a : Fin Q, (1 / (Q : ℝ)) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))) -
          ∫ t : I, g t| := by
      let X : ℝ := (Z : ℝ)⁻¹ * (∑ x : Zsub, g (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))) -
          (Z : ℝ)⁻¹ * (∑ a : Fin Q, ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2)))
      let Y : ℝ := (Z : ℝ)⁻¹ * (∑ a : Fin Q, ((fiber a).card : ℝ) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))) -
          ∑ a : Fin Q, (1 / (Q : ℝ)) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))
      let W : ℝ := (∑ a : Fin Q, (1 / (Q : ℝ)) * g (sampledPairsBlockPt Q a.1 hQ (Nat.le_of_lt a.2))) -
          ∫ t : I, g t
      have htri' : |X + Y + W| ≤ |X| + |Y| + |W| := by
        calc
          |X + Y + W| ≤ |X + Y| + |W| := abs_add_le _ _
          _ ≤ (|X| + |Y|) + |W| := by gcongr; exact abs_add_le _ _
          _ = |X| + |Y| + |W| := by ring
      exact htri' 
    _ ≤ ε + B * (Q : ℝ) * (2 * κ + 2 / (M : ℝ)) + ε := by
      linarith [hdiffS, hinner, hI_bound]
    _ = 2 * ε + B * (Q : ℝ) * (2 * κ + 2 / (M : ℝ)) := by ring


private lemma sampledPairs_integrable_of_continuous_bound {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.measurable.aestronglyMeasurable B
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hB x)

private lemma sampledPairs_leaf_avg_two_bound {M Q : ℕ} (hM : 0 < M) (hQ : 0 < Q)
    (k : ℕ → ℕ) {κ ε B : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (hclock : ∀ b ≤ M, |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)| ≤ κ)
    (hZpos : 0 < zeroCount k M) {h : I → I → ℝ} (hh : Continuous (Function.uncurry h))
    (hhB : ∀ u v, |h u v| ≤ B)
    (hmod : ∀ u u' v v', dist u u' ≤ (1 : ℝ) / (Q : ℝ) →
      dist v v' ≤ (1 : ℝ) / (Q : ℝ) → |h u v - h u' v'| ≤ ε) :
    |(zeroCount k M : ℝ)⁻¹ * ((zeroCount k M : ℝ)⁻¹ *
        (∑ x : {i : Fin M // k i.1 = 0}, ∑ y : {i : Fin M // k i.1 = 0},
          h (sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2))
            (sampledPairsGridPoint M y.1.1 hM (Nat.le_of_lt y.1.2)))) -
      ∫ u : I, ∫ v : I, h u v ∂(volume : Measure I) ∂(volume : Measure I)| ≤
      4 * ε + 2 * B * (Q : ℝ) * (2 * κ + 2 / (M : ℝ)) := by
  classical
  let Z : ℕ := zeroCount k M
  have hZR : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast hZpos
  let Zsub := {i : Fin M // k i.1 = 0}
  let gp : Zsub → I := fun x => sampledPairsGridPoint M x.1.1 hM (Nat.le_of_lt x.1.2)
  let E : ℝ := 2 * ε + B * (Q : ℝ) * (2 * κ + 2 / (M : ℝ))
  have hrow : ∀ x : Zsub,
      |(Z : ℝ)⁻¹ * (∑ y : Zsub, h (gp x) (gp y)) -
        ∫ v : I, h (gp x) v ∂(volume : Measure I)| ≤ E := by
    intro x
    have hgx_cont : Continuous (fun v : I => h (gp x) v) :=
      hh.comp (continuous_const.prodMk continuous_id)
    have hgx_B : ∀ v : I, |h (gp x) v| ≤ B := fun v => hhB _ _
    have hgx_mod : ∀ v v' : I, dist v v' ≤ (1 : ℝ) / (Q : ℝ) →
        |h (gp x) v - h (gp x) v'| ≤ ε := by
      intro v v' hvv
      exact hmod _ _ _ _ (by simp) hvv
    simpa [E, Z, Zsub, gp] using
      sampledPairs_leaf_avg_one_bound hM hQ k hκ hε hclock hZpos hgx_cont hgx_B hgx_mod
  have hsum_rows : |(Z : ℝ)⁻¹ * ((Z : ℝ)⁻¹ *
        (∑ x : Zsub, ∑ y : Zsub, h (gp x) (gp y))) -
      (Z : ℝ)⁻¹ * (∑ x : Zsub, ∫ v : I, h (gp x) v ∂(volume : Measure I))| ≤ E := by
    have h1 : (Z : ℝ)⁻¹ * ((Z : ℝ)⁻¹ * (∑ x : Zsub, ∑ y : Zsub, h (gp x) (gp y))) -
        (Z : ℝ)⁻¹ * (∑ x : Zsub, ∫ v : I, h (gp x) v ∂(volume : Measure I)) =
        (Z : ℝ)⁻¹ * ∑ x : Zsub,
          ((Z : ℝ)⁻¹ * (∑ y : Zsub, h (gp x) (gp y)) -
            ∫ v : I, h (gp x) v ∂(volume : Measure I)) := by
      have h1 : (Z : ℝ)⁻¹ * ((Z : ℝ)⁻¹ * (∑ x : Zsub, ∑ y : Zsub, h (gp x) (gp y))) =
          ∑ x : Zsub, (Z : ℝ)⁻¹ * ((Z : ℝ)⁻¹ * (∑ y : Zsub, h (gp x) (gp y))) := by
        rw [show (Z : ℝ)⁻¹ * (∑ x : Zsub, ∑ y : Zsub, h (gp x) (gp y)) =
            ∑ x : Zsub, (Z : ℝ)⁻¹ * (∑ y : Zsub, h (gp x) (gp y)) by rw [Finset.mul_sum]]
        rw [Finset.mul_sum]
      have h2 : (Z : ℝ)⁻¹ * (∑ x : Zsub, ∫ v : I, h (gp x) v ∂(volume : Measure I)) =
          ∑ x : Zsub, (Z : ℝ)⁻¹ * (∫ v : I, h (gp x) v ∂(volume : Measure I)) := by
        rw [Finset.mul_sum]
      rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [h1, abs_mul, abs_of_pos (inv_pos.mpr hZR)]
    calc
      (Z : ℝ)⁻¹ * |∑ x : Zsub, ((Z : ℝ)⁻¹ * (∑ y : Zsub, h (gp x) (gp y)) -
          ∫ v : I, h (gp x) v ∂(volume : Measure I))|
        ≤ (Z : ℝ)⁻¹ * ∑ x : Zsub, |(Z : ℝ)⁻¹ * (∑ y : Zsub, h (gp x) (gp y)) -
            ∫ v : I, h (gp x) v ∂(volume : Measure I)| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (Z : ℝ)⁻¹ * ∑ _x : Zsub, E := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (inv_pos.mpr hZR))
          exact Finset.sum_le_sum fun x _ => hrow x
      _ = E := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : (Fintype.card Zsub : ℝ) = (Z : ℝ) := by
            have := sampledPairs_card_zeroPos (M := M) k
            exact_mod_cast this
          rw [hcard]
          field_simp [hZR.ne']
  let g : I → ℝ := fun u => ∫ v : I, h u v ∂(volume : Measure I)
  have hg_cont : Continuous g := by
    have hcont : Continuous (Function.uncurry h) := hh
    simpa [g] using
      (continuous_parametric_integral_of_continuous (μ := (volume : Measure I))
        (f := h) (s := (Set.univ : Set I)) hcont isCompact_univ)
  have hint_u : ∀ u : I, Integrable (fun v : I => h u v) (volume : Measure I) := by
    intro u
    apply sampledPairs_integrable_of_continuous_bound
      (hh.comp (continuous_const.prodMk continuous_id))
    intro v
    exact hhB u v
  have hg_B : ∀ u : I, |g u| ≤ B := by
    intro u
    calc
      |g u| = |∫ v : I, h u v ∂(volume : Measure I)| := rfl
      _ ≤ ∫ v : I, |h u v| ∂(volume : Measure I) := abs_integral_le_integral_abs
      _ ≤ ∫ _v : I, B ∂(volume : Measure I) := by
        apply integral_mono_ae (hint_u u).abs (integrable_const B)
        filter_upwards with v
        exact hhB u v
      _ = B := by
        rw [integral_const, smul_eq_mul]
        simp [Measure.real]
  have hg_mod : ∀ u u' : I, dist u u' ≤ (1 : ℝ) / (Q : ℝ) → |g u - g u'| ≤ ε := by
    intro u u' hdu
    have hgy : ∀ w : I, |h u w - h u' w| ≤ ε := fun w =>
      hmod u u' w w hdu (by simp)
    have hsub : g u - g u' = ∫ v : I, (h u v - h u' v) ∂(volume : Measure I) := by
      rw [show g u - g u' = (∫ v : I, h u v ∂volume) - ∫ v : I, h u' v ∂volume from rfl]
      exact (integral_sub (hint_u u) (hint_u u')).symm
    rw [hsub]
    calc
      |∫ v : I, (h u v - h u' v) ∂(volume : Measure I)|
        ≤ ∫ v : I, |h u v - h u' v| ∂(volume : Measure I) := abs_integral_le_integral_abs
      _ ≤ ∫ _v : I, ε ∂(volume : Measure I) := by
        apply integral_mono_ae
        · exact (hint_u u |>.sub (hint_u u')).abs
        · exact integrable_const ε
        · filter_upwards with w
          exact hgy w
      _ = ε := by
        rw [integral_const, smul_eq_mul]
        simp [Measure.real]
  have hcol : |(Z : ℝ)⁻¹ * (∑ x : Zsub, g (gp x)) -
      ∫ u : I, g u ∂(volume : Measure I)| ≤ E := by
    simpa [E, Z, Zsub, gp, g] using
      sampledPairs_leaf_avg_one_bound hM hQ k hκ hε hclock hZpos hg_cont hg_B hg_mod
  have hB1 : (Z : ℝ)⁻¹ * (∑ x : Zsub, ∫ v : I, h (gp x) v ∂(volume : Measure I)) =
      (Z : ℝ)⁻¹ * (∑ x : Zsub, g (gp x)) := rfl
  rw [← hB1] at hcol
  calc
    |(Z : ℝ)⁻¹ * ((Z : ℝ)⁻¹ *
        (∑ x : Zsub, ∑ y : Zsub, h (gp x) (gp y))) -
      ∫ u : I, ∫ v : I, h u v ∂(volume : Measure I) ∂(volume : Measure I)|
      = |((Z : ℝ)⁻¹ * ((Z : ℝ)⁻¹ * (∑ x : Zsub, ∑ y : Zsub, h (gp x) (gp y))) -
          (Z : ℝ)⁻¹ * (∑ x : Zsub, ∫ v : I, h (gp x) v ∂(volume : Measure I))) +
          ((Z : ℝ)⁻¹ * (∑ x : Zsub, ∫ v : I, h (gp x) v ∂(volume : Measure I)) -
          ∫ u : I, g u ∂(volume : Measure I))| := by
        congr 1
        simp [g]
    _ ≤ E + E := by
      calc
        |((Z : ℝ)⁻¹ * ((Z : ℝ)⁻¹ * (∑ x : Zsub, ∑ y : Zsub, h (gp x) (gp y))) -
            (Z : ℝ)⁻¹ * (∑ x : Zsub, ∫ v : I, h (gp x) v ∂(volume : Measure I))) +
            ((Z : ℝ)⁻¹ * (∑ x : Zsub, ∫ v : I, h (gp x) v ∂(volume : Measure I)) -
            ∫ u : I, g u ∂(volume : Measure I))|
          ≤ |(Z : ℝ)⁻¹ * ((Z : ℝ)⁻¹ * (∑ x : Zsub, ∑ y : Zsub, h (gp x) (gp y))) -
              (Z : ℝ)⁻¹ * (∑ x : Zsub, ∫ v : I, h (gp x) v ∂(volume : Measure I))| +
            |(Z : ℝ)⁻¹ * (∑ x : Zsub, ∫ v : I, h (gp x) v ∂(volume : Measure I)) -
              ∫ u : I, g u ∂(volume : Measure I)| := abs_add_le _ _
        _ ≤ E + E := add_le_add hsum_rows hcol
    _ = 4 * ε + 2 * B * (Q : ℝ) * (2 * κ + 2 / (M : ℝ)) := by
      dsimp [E]; ring

private lemma sampledPairs_gridMatrix_div {n : ℕ} (hn : 0 < n) (x : ℕ → ℕ → ℝ)
    {i l : ℕ} (hi : i ≤ n) (hl : l ≤ n) :
    gridMatrix n x (sampledPairsGridPoint n i hn hi, sampledPairsGridPoint n l hn hl) = x i l := by
  have hmat : gridMatrix n x (sampledPairsGridPoint n i hn hi, sampledPairsGridPoint n l hn hl) =
      gridPath n (fun k => gridPath n (x k) (sampledPairsGridPoint n l hn hl))
        (sampledPairsGridPoint n i hn hi) := by
    change (∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        gridWeight n k (sampledPairsGridPoint n i hn hi) *
          gridWeight n r (sampledPairsGridPoint n l hn hl) * x k r) =
      ∑ k ∈ Finset.range (n + 1), gridWeight n k (sampledPairsGridPoint n i hn hi) *
        ∑ r ∈ Finset.range (n + 1),
          gridWeight n r (sampledPairsGridPoint n l hn hl) * x k r
    simp only [Finset.mul_sum, mul_assoc]
  rw [hmat, gridPath_div hn]
  · rw [gridPath_div hn]
    exact sampledPairsGridPoint_val n l hn hl
  · exact sampledPairsGridPoint_val n i hn hi

private noncomputable def sampledPairs_nonpointOrbitEquiv {n : ℕ} (m : PointedMap n) :
    {w : MapVertex m.raw // w ≠ ⟨m.raw.point⟩} ≃
      {q : OrbitClass m.raw.rotation.vertex // q ≠ m.raw.point} where
  toFun w := ⟨w.1.orbit, fun h => w.2 (congrArg MapVertex.mk h)⟩
  invFun q := ⟨⟨q.1⟩, fun h => q.2 (congrArg MapVertex.orbit h)⟩
  left_inv w := by cases w with | mk w hw => rfl
  right_inv q := by cases q with | mk q hq => rfl

private noncomputable def sampledPairs_zeroVertexEquiv {n : ℕ} (m : PointedMap n)
    (c : Fin (n + 1) → OrbitClass m.raw.rotation.vertex)
    (hne : ∀ i : Fin (n + 1), c i ≠ m.raw.point)
    (hinj : ∀ i j : Fin (n + 1), m.treeCode.word i.1 = 0 → m.treeCode.word j.1 = 0 →
      c i = c j → i = j)
    (hcard : Fintype.card {q : OrbitClass m.raw.rotation.vertex // q ≠ m.raw.point} =
      zeroCount m.treeCode.word (n + 1)) :
    {i : Fin (n + 1) // m.treeCode.word i.1 = 0} ≃
      {w : MapVertex m.raw // w ≠ ⟨m.raw.point⟩} := by
  classical
  let f : {i : Fin (n + 1) // m.treeCode.word i.1 = 0} →
      {w : MapVertex m.raw // w ≠ ⟨m.raw.point⟩} :=
    fun i => ⟨⟨c i.1⟩, fun h => hne i.1 (congrArg MapVertex.orbit h)⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply hinj i.1 j.1 i.2 j.2
    exact congrArg (fun w : MapVertex m.raw => w.orbit) (congrArg Subtype.val hij)
  have hf_card : Fintype.card {i : Fin (n + 1) // m.treeCode.word i.1 = 0} =
      Fintype.card {w : MapVertex m.raw // w ≠ ⟨m.raw.point⟩} := by
    rw [sampledPairs_card_zeroPos m.treeCode.word]
    rw [Fintype.card_congr (sampledPairs_nonpointOrbitEquiv m)]
    exact hcard.symm
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hf_card⟩
  exact Equiv.ofBijective f hbij

private lemma sampledPairs_uniform_exclude_one {α : Type*} [Fintype α] [DecidableEq α]
    (p : α) (f : α → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B) (h2 : 2 ≤ Fintype.card α) :
    |(Fintype.card α : ℝ)⁻¹ * ∑ x, f x -
      (Fintype.card {x : α // x ≠ p} : ℝ)⁻¹ * ∑ x : {x : α // x ≠ p}, f x.1| ≤
      2 * B / (Fintype.card α : ℝ) := by
  classical
  let K : ℕ := Fintype.card {x : α // x ≠ p}
  have hcard1 : Fintype.card α = K + 1 := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe p)
    rw [Fintype.card_option] at h
    exact h.symm
  have hKpos : 0 < K := by omega
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hcardpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have hBnonneg : 0 ≤ B := le_trans (abs_nonneg _) (hf p)
  have hsum : ∑ x : α, f x = f p + ∑ x : {x : α // x ≠ p}, f x.1 := by
    have h1 := Equiv.sum_comp (Equiv.optionSubtypeNe p) f
    rw [Fintype.sum_option] at h1
    simpa [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some] using h1.symm
  have hSabs : |∑ x : {x : α // x ≠ p}, f x.1| ≤ (K : ℝ) * B := by
    calc
      |∑ x : {x : α // x ≠ p}, f x.1|
        ≤ ∑ x : {x : α // x ≠ p}, |f x.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : {x : α // x ≠ p}, B := Finset.sum_le_sum fun x _ => hf x.1
      _ = (K : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdiff : (Fintype.card α : ℝ)⁻¹ * (∑ x : α, f x) -
      (K : ℝ)⁻¹ * (∑ x : {x : α // x ≠ p}, f x.1) =
      ((K : ℝ) * f p - (∑ x : {x : α // x ≠ p}, f x.1)) /
        ((K : ℝ) * ((K : ℝ) + 1)) := by
    rw [hsum, hcard1]
    have hKne : (K : ℝ) ≠ 0 := hKposR.ne'
    have hK1 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    have hK1ne : (K : ℝ) + 1 ≠ 0 := by positivity
    rw [hK1]
    field_simp [hKne, hK1ne]
    ring
  rw [show Fintype.card {x : α // x ≠ p} = K from rfl, hdiff, abs_div,
    abs_of_pos (by positivity : 0 < (K : ℝ) * ((K : ℝ) + 1))]
  have hKabs : |(K : ℝ) * f p - (∑ x : {x : α // x ≠ p}, f x.1)| ≤ 2 * (K : ℝ) * B := by
    calc
      |(K : ℝ) * f p - (∑ x : {x : α // x ≠ p}, f x.1)|
        ≤ |(K : ℝ) * f p| + |∑ x : {x : α // x ≠ p}, f x.1| := abs_sub _ _
      _ ≤ (K : ℝ) * B + (K : ℝ) * B := by
        have h1 : |(K : ℝ) * f p| ≤ (K : ℝ) * B := by
          rw [abs_mul, abs_of_pos hKposR]
          exact mul_le_mul_of_nonneg_left (hf p) hKposR.le
        linarith [h1, hSabs]
      _ = 2 * (K : ℝ) * B := by ring
  have hmain : |((K : ℝ) * f p - (∑ x : {x : α // x ≠ p}, f x.1))| /
        ((K : ℝ) * ((K : ℝ) + 1)) ≤ 2 * B / (Fintype.card α : ℝ) := by
    calc
      |((K : ℝ) * f p - (∑ x : {x : α // x ≠ p}, f x.1))| /
          ((K : ℝ) * ((K : ℝ) + 1))
        ≤ (2 * (K : ℝ) * B) / ((K : ℝ) * ((K : ℝ) + 1)) := by gcongr
      _ = 2 * B / (Fintype.card α : ℝ) := by
        rw [hcard1]; push_cast
        have hK1ne : (K : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hKposR.ne', hK1ne]
  exact hmain

private lemma sampledPairs_uniform_exclude_two {α : Type*} [Fintype α] [DecidableEq α]
    (p : α) (f : α → α → ℝ) {B : ℝ} (hf : ∀ x y, |f x y| ≤ B)
    (h2 : 2 ≤ Fintype.card α) :
    |(Fintype.card α : ℝ)⁻¹ * ((Fintype.card α : ℝ)⁻¹ * ∑ x, ∑ y, f x y) -
      (Fintype.card {x : α // x ≠ p} : ℝ)⁻¹ *
        ((Fintype.card {x : α // x ≠ p} : ℝ)⁻¹ *
          ∑ x : {x : α // x ≠ p}, ∑ y : {x : α // x ≠ p}, f x.1 y.1)| ≤
      4 * B / (Fintype.card α : ℝ) := by
  classical
  let S := {x : α // x ≠ p}
  let K : ℕ := Fintype.card S
  have hcard1 : Fintype.card α = K + 1 := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe p)
    rw [Fintype.card_option] at h
    exact h.symm
  have hKpos : 0 < K := by omega
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hBnonneg : 0 ≤ B := le_trans (abs_nonneg _) (hf p p)
  have hsum_inner : ∀ x : α, ∑ y : α, f x y = f x p + ∑ y : S, f x y.1 := by
    intro x
    have h1 := Equiv.sum_comp (Equiv.optionSubtypeNe p) (fun y : α => f x y)
    rw [Fintype.sum_option] at h1
    simpa [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some] using h1.symm
  have hsum_outer : ∀ (g : α → ℝ),
      ∑ x : α, g x = g p + ∑ x : S, g x.1 := by
    intro g
    have h1 := Equiv.sum_comp (Equiv.optionSubtypeNe p) g
    rw [Fintype.sum_option] at h1
    simpa [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some] using h1.symm
  have htotal : ∑ x : α, ∑ y : α, f x y =
      f p p + (∑ x : S, f x.1 p) + (∑ y : S, f p y.1) +
        (∑ x : S, ∑ y : S, f x.1 y.1) := by
    calc
      ∑ x : α, ∑ y : α, f x y
        = ∑ x : α, (f x p + ∑ y : S, f x y.1) := by
          apply Finset.sum_congr rfl; intro x _; exact hsum_inner x
      _ = (∑ x : α, f x p) + ∑ x : α, ∑ y : S, f x y.1 :=
          Finset.sum_add_distrib
      _ = (f p p + ∑ x : S, f x.1 p) + ∑ y : S, (f p y.1 + ∑ x : S, f x.1 y.1) := by
          rw [hsum_outer (fun x => f x p)]
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          exact hsum_outer (fun x => f x y.1)
      _ = f p p + (∑ x : S, f x.1 p) + (∑ y : S, f p y.1) +
          (∑ x : S, ∑ y : S, f x.1 y.1) := by
          rw [Finset.sum_add_distrib]
          rw [show (∑ y : S, ∑ x : S, f x.1 y.1) =
              ∑ x : S, ∑ y : S, f x.1 y.1 by rw [Finset.sum_comm]]
          ring
  let S2 : ℝ := ∑ x : S, ∑ y : S, f x.1 y.1
  let R : ℝ := f p p + (∑ x : S, f x.1 p) + (∑ y : S, f p y.1)
  have htotal' : ∑ x : α, ∑ y : α, f x y = R + S2 := by
    rw [htotal]
  have hS2abs : |S2| ≤ (K : ℝ) ^ 2 * B := by
    calc
      |S2| = |∑ x : S, ∑ y : S, f x.1 y.1| := rfl
      _ ≤ ∑ x : S, |∑ y : S, f x.1 y.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : S, (K : ℝ) * B := by
        apply Finset.sum_le_sum
        intro x _
        calc
          |∑ y : S, f x.1 y.1| ≤ ∑ y : S, |f x.1 y.1| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y : S, B := Finset.sum_le_sum fun y _ => hf x.1 y.1
          _ = (K : ℝ) * B := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (K : ℝ) ^ 2 * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hRabs : |R| ≤ (2 * (K : ℝ) + 1) * B := by
    have h1 : |∑ x : S, f x.1 p| ≤ (K : ℝ) * B := by
      calc
        |∑ x : S, f x.1 p| ≤ ∑ x : S, |f x.1 p| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : S, B := Finset.sum_le_sum fun x _ => hf x.1 p
        _ = (K : ℝ) * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 : |∑ y : S, f p y.1| ≤ (K : ℝ) * B := by
      calc
        |∑ y : S, f p y.1| ≤ ∑ y : S, |f p y.1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y : S, B := Finset.sum_le_sum fun y _ => hf p y.1
        _ = (K : ℝ) * B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      |R| ≤ |f p p| + |∑ x : S, f x.1 p| + |∑ y : S, f p y.1| := by
        dsimp [R]
        calc
          |f p p + (∑ x : S, f x.1 p) + ∑ y : S, f p y.1|
            ≤ |f p p + (∑ x : S, f x.1 p)| + |∑ y : S, f p y.1| := abs_add_le _ _
          _ ≤ (|f p p| + |∑ x : S, f x.1 p|) + |∑ y : S, f p y.1| := by
            gcongr; exact abs_add_le _ _
          _ = |f p p| + |∑ x : S, f x.1 p| + |∑ y : S, f p y.1| := by ring
      _ ≤ B + (K : ℝ) * B + (K : ℝ) * B := by
        gcongr
        exact hf p p
      _ = (2 * (K : ℝ) + 1) * B := by ring
  -- algebra
  have hKne : (K : ℝ) ≠ 0 := hKposR.ne'
  have hmain : (Fintype.card α : ℝ)⁻¹ * ((Fintype.card α : ℝ)⁻¹ * (R + S2)) -
      (K : ℝ)⁻¹ * ((K : ℝ)⁻¹ * S2) =
      (((K : ℝ) ^ 2) * R - (2 * (K : ℝ) + 1) * S2) /
        ((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2) := by
    rw [hcard1]
    push_cast
    have hK1ne : (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hKne, hK1ne]
    ring
  rw [htotal' , hmain, abs_div]
  have hdenpos : 0 < (K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 := by positivity
  have hnum : |((K : ℝ) ^ 2) * R - (2 * (K : ℝ) + 1) * S2| ≤
      2 * (K : ℝ) ^ 2 * (2 * (K : ℝ) + 1) * B := by
    calc
      |((K : ℝ) ^ 2) * R - (2 * (K : ℝ) + 1) * S2|
        ≤ |((K : ℝ) ^ 2) * R| + |(2 * (K : ℝ) + 1) * S2| := abs_sub _ _
      _ ≤ (K : ℝ) ^ 2 * ((2 * (K : ℝ) + 1) * B) +
          (2 * (K : ℝ) + 1) * ((K : ℝ) ^ 2 * B) := by
        gcongr
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hRabs (by positivity)
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hS2abs (by positivity)
      _ = 2 * (K : ℝ) ^ 2 * (2 * (K : ℝ) + 1) * B := by ring
  rw [abs_of_pos hdenpos]
  have hstep : |((K : ℝ) ^ 2) * R - (2 * (K : ℝ) + 1) * S2| /
        ((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2) ≤ 4 * B / (Fintype.card α : ℝ) := by
    rw [hcard1]; push_cast
    have hden1 : (0 : ℝ) < (K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 := by positivity
    have hden2 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hden_card : ((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2) * (4 * B) =
        4 * (K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 * B := by ring
    have hnum' : |((K : ℝ) ^ 2) * R - (2 * (K : ℝ) + 1) * S2| * ((K : ℝ) + 1) ≤
        2 * (K : ℝ) ^ 2 * (2 * (K : ℝ) + 1) * B * ((K : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    have hpoly : 2 * (2 * (K : ℝ) + 1) * ((K : ℝ) + 1) ≤ 4 * ((K : ℝ) + 1) ^ 2 := by
      nlinarith [hKposR]
    have hKB : 0 ≤ B * (K : ℝ) ^ 2 := by positivity
    have hbound : 2 * (K : ℝ) ^ 2 * (2 * (K : ℝ) + 1) * B * ((K : ℝ) + 1) ≤
        4 * B * ((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2) := by
      calc
        2 * (K : ℝ) ^ 2 * (2 * (K : ℝ) + 1) * B * ((K : ℝ) + 1)
          = (B * (K : ℝ) ^ 2) * (2 * (2 * (K : ℝ) + 1) * ((K : ℝ) + 1)) := by ring
        _ ≤ (B * (K : ℝ) ^ 2) * (4 * ((K : ℝ) + 1) ^ 2) := by gcongr
        _ = 4 * B * ((K : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2) := by ring
    exact hnum'.trans hbound
  exact hstep

private lemma sampledPairs_tree_degreeCount_zero_pos (t : PlaneTree) (_hsize : 0 < t.size) :
    0 < t.degreeCount 0 := by
  classical
  unfold PlaneTree.degreeCount
  by_contra h
  have hzero : t.degrees.count 0 = 0 := Nat.eq_zero_of_not_pos h
  have hno : ∀ x ∈ t.degrees, x ≠ 0 := by
    intro x hx hx0
    have hpos : 0 < t.degrees.count 0 := List.count_pos_iff.mpr (by simpa [hx0] using hx)
    omega
  have hones : ∀ x ∈ t.degrees, 1 ≤ x := fun x hx => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hno x hx))
  have hlenle : t.degrees.length ≤ t.degrees.sum := List.length_le_sum_of_one_le t.degrees hones
  have hsum := PlaneTree.sum_degrees_add_one t
  have hlen := PlaneTree.length_degrees t
  omega

private lemma sampledPairs_zeroCount_pos {n : ℕ} (m : PointedMap n) (hn : 1 ≤ n) :
    0 < zeroCount m.treeCode.word (n + 1) := by
  have hsize : 0 < m.treeCode.tree.tree.size := by
    have := PointedMap.size_treeCode m
    change m.treeCode.tree.tree.size = n + 1 at this
    omega
  have h := sampledPairs_zeroCount_treeWord m.treeCode.tree.tree
  have hsz : m.treeCode.tree.tree.size = n + 1 := by
    simpa [TreeCode.size] using PointedMap.size_treeCode m
  rw [show m.treeCode.word = treeWord m.treeCode.tree.tree from rfl, ← hsz, h]
  exact sampledPairs_tree_degreeCount_zero_pos m.treeCode.tree.tree hsize

private lemma sampledPairs_pointRaw_bound {n : ℕ} (m : PointedMap n) (r : ℝ) (_hr : 0 < r)
    (F : ℝ →ᵇ ℝ) (hn : 1 ≤ n) :
    let M := n + 1
    let Z := zeroCount m.treeCode.word M
    |∫ u : MapVertex m.raw, F (dist u (⟨m.raw.point⟩ : MapVertex m.raw) / √(2 * r))
        ∂(uniformMapVertices m) -
      (Z : ℝ)⁻¹ * ∑ i : {i : Fin M // m.treeCode.word i.1 = 0},
        F (m.pointDistCode r (sampledPairsGridPoint M i.1 (by omega) (Nat.le_of_lt i.1.2)))| ≤
      2 * ‖F‖ / (Z + 1 : ℝ) := by
  classical
  let M : ℕ := n + 1
  let Z : ℕ := zeroCount m.treeCode.word M
  let s : ℝ := √(2 * r)
  let B : ℝ := ‖F‖
  have hMpos : 0 < M := by omega
  have hZpos : 0 < Z := sampledPairs_zeroCount_pos m hn
  obtain ⟨c, hcorner, hne, hinj, hcard, hpoint⟩ := sampledPairs_cornerFacts m
  have : IsProbabilityMeasure (uniformMapVertices m) := isProbabilityMeasure_uniformOfFinset_univ
  let α := MapVertex m.raw
  let p0 : α := ⟨m.raw.point⟩
  let f : α → ℝ := fun u => F (dist u p0 / s)
  have hfB : ∀ u : α, |f u| ≤ B := by
    intro u
    simpa [f, B, Real.norm_eq_abs] using F.norm_coe_le_norm (dist u p0 / s)
  have hcard_non : Fintype.card {w : MapVertex m.raw // w ≠ p0} = Z := by
    rw [Fintype.card_congr (sampledPairs_nonpointOrbitEquiv m)]
    exact hcard
  have hcardα : Fintype.card α = Z + 1 := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe p0)
    rw [Fintype.card_option] at h
    have h' : Fintype.card {w : MapVertex m.raw // w ≠ p0} + 1 = Fintype.card α := h
    rw [hcard_non] at h'
    omega
  have h2 : 2 ≤ Fintype.card α := by omega
  have hcardR : (Fintype.card α : ℝ) = (Z : ℝ) + 1 := by exact_mod_cast hcardα
  have hI : ∫ u : α, f u ∂(uniformMapVertices m) =
      (Fintype.card α : ℝ)⁻¹ * ∑ u : α, f u :=
    sampledPairs_integral_uniform f
  have hex := sampledPairs_uniform_exclude_one p0 f hfB h2
  let hzero_equiv := sampledPairs_zeroVertexEquiv m c hne hinj hcard
  have hsum_non : ∑ w : {w : α // w ≠ p0}, f w.1 =
      ∑ i : {i : Fin M // m.treeCode.word i.1 = 0},
        F (m.pointDistCode r (sampledPairsGridPoint M i.1 hMpos (Nat.le_of_lt i.1.2))) := by
    rw [← Equiv.sum_comp hzero_equiv (fun w : {w : α // w ≠ p0} => f w.1)]
    apply Finset.sum_congr rfl
    intro i _
    have hcoe : (hzero_equiv i).1.orbit = c i.1 := by
      dsimp only [hzero_equiv, sampledPairs_zeroVertexEquiv]
      rw [Equiv.ofBijective_apply]
    have hpt : m.pointDistCode r (sampledPairsGridPoint M i.1 hMpos (Nat.le_of_lt i.1.2)) =
        ((mapSimpleGraph m.raw.rotation).dist (m.cornerVertex i.1) m.raw.point : ℝ) / s := by
      unfold PointedMap.pointDistCode
      exact gridPath_div hMpos _ _ (sampledPairsGridPoint_val M i.1 hMpos (Nat.le_of_lt i.1.2))
    rw [hpt, hcorner i.1]
    change F (((mapSimpleGraph m.raw.rotation).dist (hzero_equiv i).1.orbit m.raw.point : ℝ) / s) =
      F (((mapSimpleGraph m.raw.rotation).dist (c i.1) m.raw.point : ℝ) / s)
    rw [hcoe]
  calc
    |∫ u : MapVertex m.raw, F (dist u (⟨m.raw.point⟩ : MapVertex m.raw) / √(2 * r))
        ∂(uniformMapVertices m) -
      (Z : ℝ)⁻¹ * ∑ i : {i : Fin M // m.treeCode.word i.1 = 0},
        F (m.pointDistCode r (sampledPairsGridPoint M i.1 hMpos (Nat.le_of_lt i.1.2)))|
      = |(Fintype.card α : ℝ)⁻¹ * ∑ u : α, f u -
          (Z : ℝ)⁻¹ * ∑ w : {w : α // w ≠ p0}, f w.1| := by
        rw [hI]
        congr 1
        rw [hsum_non]
      _ = |(Fintype.card α : ℝ)⁻¹ * ∑ u : α, f u -
          (Fintype.card {w : α // w ≠ p0} : ℝ)⁻¹ *
            ∑ w : {w : α // w ≠ p0}, f w.1| := by rw [show (Fintype.card {w : α // w ≠ p0}) = Z from hcard_non]
      _ ≤ 2 * B / (Fintype.card α : ℝ) := hex
      _ = 2 * ‖F‖ / (Z + 1 : ℝ) := by simp [B, hcardR]


private lemma sampledPairs_zeroVertexEquiv_orbit {n : ℕ} (m : PointedMap n)
    (c : Fin (n + 1) → OrbitClass m.raw.rotation.vertex)
    (hne : ∀ i : Fin (n + 1), c i ≠ m.raw.point)
    (hinj : ∀ i j : Fin (n + 1), m.treeCode.word i.1 = 0 → m.treeCode.word j.1 = 0 →
      c i = c j → i = j)
    (hcard : Fintype.card {q : OrbitClass m.raw.rotation.vertex // q ≠ m.raw.point} =
      zeroCount m.treeCode.word (n + 1))
    (i : {i : Fin (n + 1) // m.treeCode.word i.1 = 0}) :
    (sampledPairs_zeroVertexEquiv m c hne hinj hcard i).1.orbit = c i.1 := by
  dsimp only [sampledPairs_zeroVertexEquiv]
  rw [Equiv.ofBijective_apply]

private lemma sampledPairs_pairRaw_bound {n : ℕ} (m : PointedMap n) (r : ℝ) (_hr : 0 < r)
    (F : ℝ →ᵇ ℝ) (hn : 1 ≤ n) :
    let M := n + 1
    let Z := zeroCount m.treeCode.word M
    |∫ u : MapVertex m.raw, ∫ v : MapVertex m.raw,
        F (dist u v / √(2 * r)) ∂(uniformMapVertices m) ∂(uniformMapVertices m) -
      (Z : ℝ)⁻¹ * ((Z : ℝ)⁻¹ * ∑ i : {i : Fin M // m.treeCode.word i.1 = 0},
        ∑ j : {i : Fin M // m.treeCode.word i.1 = 0},
          F (((m.code r).2) (sampledPairsGridPoint M i.1 (by omega) (Nat.le_of_lt i.1.2),
            sampledPairsGridPoint M j.1 (by omega) (Nat.le_of_lt j.1.2))))| ≤
      4 * ‖F‖ / (Z + 1 : ℝ) := by
  classical
  let M : ℕ := n + 1
  let Z : ℕ := zeroCount m.treeCode.word M
  let s : ℝ := √(2 * r)
  let B : ℝ := ‖F‖
  have hMpos : 0 < M := by omega
  have hZpos : 0 < Z := sampledPairs_zeroCount_pos m hn
  obtain ⟨c, hcorner, hne, hinj, hcard, hpoint⟩ := sampledPairs_cornerFacts m
  have : IsProbabilityMeasure (uniformMapVertices m) := isProbabilityMeasure_uniformOfFinset_univ
  let α := MapVertex m.raw
  let p0 : α := ⟨m.raw.point⟩
  let f : α → α → ℝ := fun u v => F (dist u v / s)
  have hfB : ∀ u v : α, |f u v| ≤ B := by
    intro u v
    simpa [f, B, Real.norm_eq_abs] using F.norm_coe_le_norm (dist u v / s)
  have hcard_non : Fintype.card {w : MapVertex m.raw // w ≠ p0} = Z := by
    rw [Fintype.card_congr (sampledPairs_nonpointOrbitEquiv m)]
    exact hcard
  have hcardα : Fintype.card α = Z + 1 := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe p0)
    rw [Fintype.card_option] at h
    have h' : Fintype.card {w : MapVertex m.raw // w ≠ p0} + 1 = Fintype.card α := h
    rw [hcard_non] at h'
    omega
  have h2 : 2 ≤ Fintype.card α := by omega
  have hcardR : (Fintype.card α : ℝ) = (Z : ℝ) + 1 := by exact_mod_cast hcardα
  have hinner : ∀ u : α, ∫ v : α, f u v ∂(uniformMapVertices m) =
      (Fintype.card α : ℝ)⁻¹ * ∑ v : α, f u v := fun u =>
    sampledPairs_integral_uniform (fun v : α => f u v)
  have hdoub : ∫ u : α, ∫ v : α, f u v ∂(uniformMapVertices m) ∂(uniformMapVertices m) =
      (Fintype.card α : ℝ)⁻¹ * ((Fintype.card α : ℝ)⁻¹ * ∑ u : α, ∑ v : α, f u v) := by
    calc
      ∫ u : α, ∫ v : α, f u v ∂(uniformMapVertices m) ∂(uniformMapVertices m)
        = ∫ u : α, ((Fintype.card α : ℝ)⁻¹ * ∑ v : α, f u v) ∂(uniformMapVertices m) := by
          simp_rw [hinner]
      _ = (Fintype.card α : ℝ)⁻¹ * ∑ u : α, ((Fintype.card α : ℝ)⁻¹ * ∑ v : α, f u v) :=
          sampledPairs_integral_uniform (fun u : α => (Fintype.card α : ℝ)⁻¹ * ∑ v : α, f u v)
      _ = (Fintype.card α : ℝ)⁻¹ * ((Fintype.card α : ℝ)⁻¹ * ∑ u : α, ∑ v : α, f u v) := by
          congr 1
          rw [Finset.mul_sum]
  have hex := sampledPairs_uniform_exclude_two p0 f hfB h2
  let hzero_equiv := sampledPairs_zeroVertexEquiv m c hne hinj hcard
  have horb : ∀ i : {i : Fin M // m.treeCode.word i.1 = 0},
      (hzero_equiv i).1.orbit = c i.1 := fun i =>
    sampledPairs_zeroVertexEquiv_orbit m c hne hinj hcard i
  have hsum_non : ∑ u : {w : α // w ≠ p0}, ∑ v : {w : α // w ≠ p0}, f u.1 v.1 =
      ∑ i : {i : Fin M // m.treeCode.word i.1 = 0},
        ∑ j : {i : Fin M // m.treeCode.word i.1 = 0},
          F (((m.code r).2) (sampledPairsGridPoint M i.1 hMpos (Nat.le_of_lt i.1.2),
            sampledPairsGridPoint M j.1 hMpos (Nat.le_of_lt j.1.2))) := by
    rw [← Equiv.sum_comp hzero_equiv
      (fun u : {w : α // w ≠ p0} => ∑ v : {w : α // w ≠ p0}, f u.1 v.1)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Equiv.sum_comp hzero_equiv
      (fun v : {w : α // w ≠ p0} => f (hzero_equiv i).1 v.1)]
    apply Finset.sum_congr rfl
    intro j _
    have hdist : dist (hzero_equiv i).1 (hzero_equiv j).1 =
        ((mapSimpleGraph m.raw.rotation).dist (c i.1) (c j.1) : ℝ) := by
      change ((mapSimpleGraph m.raw.rotation).dist (hzero_equiv i).1.orbit
        (hzero_equiv j).1.orbit : ℝ) = _
      rw [horb i, horb j]
    have hcodeval : ((m.code r).2)
        (sampledPairsGridPoint M i.1 hMpos (Nat.le_of_lt i.1.2),
          sampledPairsGridPoint M j.1 hMpos (Nat.le_of_lt j.1.2)) =
        ((mapSimpleGraph m.raw.rotation).dist (c i.1) (c j.1) : ℝ) / s := by
      unfold PointedMap.code
      rw [sampledPairs_gridMatrix_div hMpos _ (Nat.le_of_lt i.1.2) (Nat.le_of_lt j.1.2)]
      have hcd : m.cornerDist i.1 j.1 =
          (mapSimpleGraph m.raw.rotation).dist (c i.1) (c j.1) := by
        unfold PointedMap.cornerDist
        rw [hcorner i.1, hcorner j.1]
      change (m.cornerDist i.1 j.1 : ℝ) / s = _
      rw [hcd]
    change F (dist (hzero_equiv i).1 (hzero_equiv j).1 / s) = _
    rw [hdist, hcodeval]
  calc
    |∫ u : MapVertex m.raw, ∫ v : MapVertex m.raw,
        F (dist u v / √(2 * r)) ∂(uniformMapVertices m) ∂(uniformMapVertices m) -
      (Z : ℝ)⁻¹ * ((Z : ℝ)⁻¹ * ∑ i : {i : Fin M // m.treeCode.word i.1 = 0},
        ∑ j : {i : Fin M // m.treeCode.word i.1 = 0},
          F (((m.code r).2) (sampledPairsGridPoint M i.1 hMpos (Nat.le_of_lt i.1.2),
            sampledPairsGridPoint M j.1 hMpos (Nat.le_of_lt j.1.2))))|
      = |(Fintype.card α : ℝ)⁻¹ * ((Fintype.card α : ℝ)⁻¹ * ∑ u : α, ∑ v : α, f u v) -
          (Z : ℝ)⁻¹ * ((Z : ℝ)⁻¹ * ∑ u : {w : α // w ≠ p0},
            ∑ v : {w : α // w ≠ p0}, f u.1 v.1)| := by
        rw [hdoub]
        congr 1
        rw [hsum_non]
      _ = |(Fintype.card α : ℝ)⁻¹ * ((Fintype.card α : ℝ)⁻¹ * ∑ u : α, ∑ v : α, f u v) -
          (Fintype.card {w : α // w ≠ p0} : ℝ)⁻¹ *
            ((Fintype.card {w : α // w ≠ p0} : ℝ)⁻¹ *
              ∑ u : {w : α // w ≠ p0}, ∑ v : {w : α // w ≠ p0}, f u.1 v.1)| := by
        rw [hcard_non]
      _ ≤ 4 * B / (Fintype.card α : ℝ) := hex
      _ = 4 * ‖F‖ / (Z + 1 : ℝ) := by simp [B, hcardR]


private lemma sampledPairs_isTightMeasureSet_mapCodeLaw {N : ℕ → ℕ}
    (μ : ∀ k, Measure (PointedMap (N k))) [∀ k, IsProbabilityMeasure (μ k)] {r : ℕ → ℝ}
    {φ : ℕ → ℕ} {Λ : ProbabilityMeasure MapCode} (hcode :
      Tendsto (fun j => mapCodeLaw (μ (φ j)) (r (φ j))) atTop (𝓝 Λ)) :
    IsTightMeasureSet (Set.range fun j => (mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode)) := by
  classical
  let : MetricSpace (D 1 ℝ) := TopologicalSpace.completelyMetrizableMetric _
  let : CompleteSpace (D 1 ℝ) := TopologicalSpace.complete_completelyMetrizableMetric _
  let : PolishSpace MapCode :=
    let : TopologicalSpace.SeparableSpace MapCode := inferInstance
    let : TopologicalSpace.IsCompletelyMetrizableSpace MapCode := inferInstance
    inferInstance
  have hset : {((ν : ProbabilityMeasure MapCode) : Measure MapCode) | ν ∈ Set.range
      (fun j => mapCodeLaw (μ (φ j)) (r (φ j)))} =
      Set.range fun j => (mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode) := by
    ext x
    constructor
    · rintro ⟨ν, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨mapCodeLaw (μ (φ j)) (r (φ j)), ⟨j, rfl⟩, rfl⟩
  rw [← hset]
  have hcomp : IsCompact (insert Λ (Set.range
      (fun j => mapCodeLaw (μ (φ j)) (r (φ j))))) := hcode.isCompact_insert_range
  have hsub : closure (Set.range fun j => mapCodeLaw (μ (φ j)) (r (φ j))) ⊆
      insert Λ (Set.range fun j => mapCodeLaw (μ (φ j)) (r (φ j))) :=
    closure_minimal (Set.subset_insert _ _) hcomp.isClosed
  have hcl : IsCompact (closure (Set.range fun j => mapCodeLaw (μ (φ j)) (r (φ j)))) :=
    hcomp.of_isClosed_subset isClosed_closure hsub
  exact isTightMeasureSet_of_isCompact_closure hcl

private lemma sampledPairs_exists_modulus_of_compact_CM
    {X : Type*} [MetricSpace X] [CompactSpace X] {K : Set C(X, ℝ)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f ∈ K, ∀ x y : X, dist x y ≤ δ → |f x - f y| ≤ ε := by
  have hKc : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous fun p : K × X => p.1.1 p.2 :=
    (ContinuousEval.continuous_eval (F := C(X, ℝ)) (X := X) (Y := ℝ)).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hunif : UniformContinuous fun p : K × X => p.1.1 p.2 :=
    CompactSpace.uniformContinuous_of_continuous hcont
  rw [Metric.uniformContinuous_iff_le] at hunif
  obtain ⟨δ, hδ, hmod⟩ := hunif ε hε
  refine ⟨δ, hδ, fun f hf x y hxy => ?_⟩
  have h : dist ((⟨f, hf⟩ : K), x) ((⟨f, hf⟩ : K), y) ≤ δ := by
    rw [Prod.dist_eq]; simpa using hxy
  simpa [Real.dist_eq] using hmod h

private lemma sampledPairs_exists_compact_mapCodeLaw {N : ℕ → ℕ}
    (μ : ∀ k, Measure (PointedMap (N k))) [∀ k, IsProbabilityMeasure (μ k)] {r : ℕ → ℝ}
    {φ : ℕ → ℕ} {Λ : ProbabilityMeasure MapCode}
    (hcode : Tendsto (fun j => mapCodeLaw (μ (φ j)) (r (φ j))) atTop (𝓝 Λ))
    {η : ℝ} (hη : 0 < η) :
    ∃ K : Set MapCode, IsCompact K ∧ ∀ j,
      (mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode) Kᶜ ≤ ENNReal.ofReal η := by
  have htight := sampledPairs_isTightMeasureSet_mapCodeLaw μ hcode
  obtain ⟨K, hK, hKm⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight (ENNReal.ofReal η)
      (ENNReal.ofReal_pos.mpr hη)
  exact ⟨K, hK, fun j => hKm (mapCodeLaw (μ (φ j)) (r (φ j))) ⟨j, rfl⟩⟩

private lemma sampledPairs_F_uniform_on_Icc (F : ℝ →ᵇ ℝ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : ℝ, x ∈ Set.Icc (-R) R → y ∈ Set.Icc (-R) R →
      |x - y| ≤ δ → |F x - F y| ≤ ε := by
  have hcomp : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  let K : Set ℝ := Set.Icc (-R) R
  have hKc : CompactSpace K := isCompact_iff_compactSpace.mp hcomp
  have hcont : Continuous fun y : K => F y.1 := F.continuous.comp continuous_subtype_val
  have hunif : UniformContinuous fun y : K => F y.1 :=
    CompactSpace.uniformContinuous_of_continuous hcont
  rw [Metric.uniformContinuous_iff_le] at hunif
  obtain ⟨δ, hδ, hmod⟩ := hunif ε hε
  refine ⟨δ, hδ, fun x y hx hy hxy => ?_⟩
  have hdist : dist (⟨x, hx⟩ : K) ⟨y, hy⟩ ≤ δ := by
    rw [Subtype.dist_eq, Real.dist_eq]; exact hxy
  simpa [Real.dist_eq] using hmod hdist

private lemma sampledPairs_continuous_integral_F {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasureSpace X] [OpensMeasurableSpace X]
    [IsProbabilityMeasure (volume : Measure X)] (F : ℝ →ᵇ ℝ) :
    Continuous fun z : C(X, ℝ) => ∫ x : X, F (z x) ∂(volume : Measure X) := by
  rw [Metric.continuous_iff]
  intro z0 ε hε
  let R : ℝ := ‖z0‖ + 1
  obtain ⟨δ, hδ, hδF⟩ := sampledPairs_F_uniform_on_Icc F R (half_pos hε)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro z hz
  have hzδ : dist z z0 ≤ δ := le_of_lt (lt_of_lt_of_le hz (min_le_left _ _))
  have hz1 : dist z z0 ≤ 1 := le_of_lt (lt_of_lt_of_le hz (min_le_right _ _))
  have hdist_le : ∀ x : X, |z x - z0 x| ≤ dist z z0 := by
    intro x
    have h := ContinuousMap.dist_apply_le_dist (f := z) (g := z0) x
    simpa [Real.dist_eq, Subtype.dist_eq] using h
  have hbound : ∀ x : X, |F (z x) - F (z0 x)| ≤ ε / 2 := by
    intro x
    have hxdiff : |z x - z0 x| ≤ δ := (hdist_le x).trans hzδ
    have hx : z x ∈ Set.Icc (-R) R := by
      have hz0 : |z0 x| ≤ ‖z0‖ := by
        simpa [Real.norm_eq_abs] using z0.norm_coe_le_norm x
      have hzabs : |z x| ≤ R := by
        calc
          |z x| = |(z x - z0 x) + z0 x| := by ring_nf
          _ ≤ |z x - z0 x| + |z0 x| := abs_add_le _ _
          _ ≤ dist z z0 + ‖z0‖ := add_le_add (hdist_le x) hz0
          _ ≤ 1 + ‖z0‖ := by linarith [hz1]
          _ = R := by dsimp [R]; ring
      exact abs_le.mp hzabs
    have hy : z0 x ∈ Set.Icc (-R) R := by
      constructor
      · have := abs_le.mp (show |z0 x| ≤ ‖z0‖ from by
          simpa [Real.norm_eq_abs] using z0.norm_coe_le_norm x)
        dsimp [R]; linarith [this.1]
      · have := abs_le.mp (show |z0 x| ≤ ‖z0‖ from by
          simpa [Real.norm_eq_abs] using z0.norm_coe_le_norm x)
        dsimp [R]; linarith [this.2]
    exact hδF _ _ hx hy hxdiff
  have hint1 : Integrable (fun x : X => F (z x)) (volume : Measure X) :=
    sampledPairs_integrable_of_continuous_bound (F.continuous.comp z.continuous)
      (fun x => by simpa [Real.norm_eq_abs] using F.norm_coe_le_norm (z x))
  have hint2 : Integrable (fun x : X => F (z0 x)) (volume : Measure X) :=
    sampledPairs_integrable_of_continuous_bound (F.continuous.comp z0.continuous)
      (fun x => by simpa [Real.norm_eq_abs] using F.norm_coe_le_norm (z0 x))
  have hdiff : ∫ x : X, F (z x) ∂(volume : Measure X) - ∫ x : X, F (z0 x) ∂(volume : Measure X) =
      ∫ x : X, (F (z x) - F (z0 x)) ∂(volume : Measure X) := by
    rw [integral_sub hint1 hint2]
  rw [Real.dist_eq, hdiff]
  calc
    |∫ x : X, (F (z x) - F (z0 x)) ∂(volume : Measure X)|
      ≤ ∫ x : X, |F (z x) - F (z0 x)| ∂(volume : Measure X) := abs_integral_le_integral_abs
    _ ≤ ∫ _x : X, (ε / 2) ∂(volume : Measure X) := by
      apply integral_mono_ae
      · exact (hint1.sub hint2).abs
      · exact integrable_const _
      · filter_upwards with x
        exact hbound x
    _ = ε / 2 := by
      rw [integral_const, smul_eq_mul]
      simp [Measure.real]
    _ < ε := by linarith


private lemma sampledPairs_sInf_range_dist_le (z w : C(I, ℝ)) :
    |sInf (Set.range z) - sInf (Set.range w)| ≤ dist z w := by
  have hzcomp : IsCompact (Set.range z) := by
    simpa [Set.image_univ] using isCompact_univ.image z.continuous
  have hwcomp : IsCompact (Set.range w) := by
    simpa [Set.image_univ] using isCompact_univ.image w.continuous
  have hzbd : BddBelow (Set.range z) := by
    simpa [Set.image_univ] using isCompact_univ.bddBelow_image z.continuous.continuousOn
  have hwbd : BddBelow (Set.range w) := by
    simpa [Set.image_univ] using isCompact_univ.bddBelow_image w.continuous.continuousOn
  have hzmem : sInf (Set.range z) ∈ Set.range z := hzcomp.sInf_mem (Set.range_nonempty z)
  have hwmem : sInf (Set.range w) ∈ Set.range w := hwcomp.sInf_mem (Set.range_nonempty w)
  rw [Set.mem_range] at hzmem hwmem
  obtain ⟨x, hx⟩ := hzmem
  obtain ⟨y, hy⟩ := hwmem
  have hdistx : |z x - w x| ≤ dist z w := by
    have h := ContinuousMap.dist_apply_le_dist (f := z) (g := w) x
    simpa [Real.dist_eq, Subtype.dist_eq] using h
  have hdisty : |z y - w y| ≤ dist z w := by
    have h := ContinuousMap.dist_apply_le_dist (f := z) (g := w) y
    simpa [Real.dist_eq, Subtype.dist_eq] using h
  have h1 : sInf (Set.range z) ≤ sInf (Set.range w) + dist z w := by
    have hle : z y ≤ w y + dist z w := by
      have : z y - w y ≤ dist z w := (le_abs_self _).trans hdisty
      linarith
    have hminz : sInf (Set.range z) ≤ z y :=
      csInf_le hzbd (show z y ∈ Set.range z from ⟨y, rfl⟩)
    have hwy : w y = sInf (Set.range w) := hy
    linarith
  have h2 : sInf (Set.range w) ≤ sInf (Set.range z) + dist z w := by
    have hle : w x ≤ z x + dist z w := by
      have : w x - z x ≤ dist z w := by
        rw [abs_sub_comm] at hdistx
        exact (le_abs_self _).trans hdistx
      linarith
    have hminw : sInf (Set.range w) ≤ w x :=
      csInf_le hwbd (show w x ∈ Set.range w from ⟨x, rfl⟩)
    have hzx : z x = sInf (Set.range z) := hx
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma sampledPairs_continuous_labelsAboveMin :
    Continuous fun z : C(I, ℝ) => labelsAboveMin z := by
  let φ : C(I, ℝ) → ℝ := fun z => sInf (Set.range z)
  have hφ : Continuous φ := by
    rw [Metric.continuous_iff]
    intro z ε hε
    refine ⟨ε, hε, fun w hw => ?_⟩
    rw [Real.dist_eq]
    rw [abs_sub_comm]
    have hw' : dist z w < ε := by rwa [dist_comm] at hw
    exact lt_of_le_of_lt (sampledPairs_sInf_range_dist_le z w) hw'
  have hconst : Continuous fun z : C(I, ℝ) => ContinuousMap.const I (φ z) := by
    have h1 : (fun z : C(I, ℝ) => ContinuousMap.const I (φ z)) =
        fun z : C(I, ℝ) => φ z • (ContinuousMap.const I (1 : ℝ)) := by
      funext z
      ext t
      simp [ContinuousMap.const, smul_eq_mul]
    rw [h1]
    exact hφ.smul continuous_const
  have hEq : labelsAboveMin = fun z : C(I, ℝ) => z - ContinuousMap.const I (φ z) := rfl
  rw [hEq]
  exact continuous_id.sub hconst

private lemma sampledPairs_abs_labelsAboveMin_le (z : C(I, ℝ)) {R : ℝ}
    (hnorm : ∀ t : I, |z t| ≤ R) : ∀ t : I, |labelsAboveMin z t| ≤ 2 * R := by
  have hzcomp : IsCompact (Set.range z) := by
    simpa [Set.image_univ] using isCompact_univ.image z.continuous
  have hmem : sInf (Set.range z) ∈ Set.range z :=
    hzcomp.sInf_mem (Set.range_nonempty z)
  rw [Set.mem_range] at hmem
  obtain ⟨t0, ht0⟩ := hmem
  have hsInf : |sInf (Set.range z)| ≤ R := by rw [← ht0]; exact hnorm t0
  intro t
  have hz : |z t| ≤ R := hnorm t
  change |z t - sInf (Set.range z)| ≤ 2 * R
  calc
    |z t - sInf (Set.range z)|
      ≤ |z t| + |sInf (Set.range z)| := abs_sub _ _
    _ ≤ R + R := add_le_add hz hsInf
    _ = 2 * R := by ring

private lemma sampledPairs_good_modulus_point {N : ℕ → ℕ}
    (μ : ∀ k, Measure (PointedMap (N k))) [∀ k, IsProbabilityMeasure (μ k)] {r : ℕ → ℝ}
    {φ : ℕ → ℕ} {Λ : ProbabilityMeasure MapCode}
    (hcode : Tendsto (fun j => mapCodeLaw (μ (φ j)) (r (φ j))) atTop (𝓝 Λ))
    (hr_top : Tendsto (fun j => r (φ j)) atTop atTop)
    (F : ℝ →ᵇ ℝ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ j in atTop,
      (mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode)
        {p : MapCode | ∃ u v : I, dist u v < δ ∧
          ε < |F (labelsAboveMin p.1.2 u + (√(2 * r (φ j)))⁻¹) -
               F (labelsAboveMin p.1.2 v + (√(2 * r (φ j)))⁻¹)|} ≤ ENNReal.ofReal η := by
  classical
  obtain ⟨K, hK, hKm⟩ := sampledPairs_exists_compact_mapCodeLaw μ hcode (half_pos hη)
  let S : Set C(I, ℝ) := (fun p : MapCode => p.1.2) '' K
  have hS : IsCompact S := hK.image (continuous_snd.comp continuous_fst)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : C(I, ℝ))).mp hS.isBounded
  have hnormS : ∀ z ∈ S, ∀ t : I, |z t| ≤ max R 0 := by
    intro z hz t
    have hd : dist z 0 ≤ R := by simpa [Metric.mem_closedBall] using hR hz
    have hz' : |z t| ≤ dist z 0 := by
      simpa [Real.norm_eq_abs, dist_eq_norm] using z.norm_coe_le_norm t
    exact (hz'.trans hd).trans (le_max_left _ _)
  let Rbig : ℝ := 2 * max R 0 + 2
  obtain ⟨δF, hδF, hFmod⟩ := sampledPairs_F_uniform_on_Icc F Rbig (half_pos hε)
  obtain ⟨δ, hδ, hmod⟩ := sampledPairs_exists_modulus_of_compact_CM hS hδF
  have hr2 : Tendsto (fun j => 2 * r (φ j)) atTop atTop :=
    hr_top.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hsqrt : Tendsto (fun j => √(2 * r (φ j))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hr2
  have hcinv : Tendsto (fun j => (√(2 * r (φ j)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hcinv 1 zero_lt_one
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop J] with j hj
  have hKj := hKm j
  let Bad : Set MapCode := {p : MapCode | ∃ u v : I, dist u v < δ ∧
      ε < |F (labelsAboveMin p.1.2 u + (√(2 * r (φ j)))⁻¹) -
           F (labelsAboveMin p.1.2 v + (√(2 * r (φ j)))⁻¹)|}
  have hsub : Bad ⊆ Kᶜ := by
    intro p hp hpK
    obtain ⟨u, v, huv, hosc⟩ := hp
    have hzS : p.1.2 ∈ S := ⟨p, hpK, rfl⟩
    have hz_norm : ∀ t : I, |p.1.2 t| ≤ max R 0 := hnormS _ hzS
    have hlab : ∀ t : I, |labelsAboveMin p.1.2 t| ≤ 2 * max R 0 :=
      sampledPairs_abs_labelsAboveMin_le _ hz_norm
    have hcj : |(√(2 * r (φ j)))⁻¹| < 1 := by
      have h := hJ j hj
      rwa [Real.dist_eq, sub_zero] at h
    have hargbound : ∀ t : I,
        labelsAboveMin p.1.2 t + (√(2 * r (φ j)))⁻¹ ∈ Set.Icc (-Rbig) Rbig := by
      intro t
      have h1 := abs_le.mp (hlab t)
      have h2 := abs_lt.mp hcj
      constructor <;> dsimp [Rbig] <;> linarith
    have hdiff : |(labelsAboveMin p.1.2 u + (√(2 * r (φ j)))⁻¹) -
        (labelsAboveMin p.1.2 v + (√(2 * r (φ j)))⁻¹)| ≤ δF := by
      have hcancel : (labelsAboveMin p.1.2 u + (√(2 * r (φ j)))⁻¹) -
          (labelsAboveMin p.1.2 v + (√(2 * r (φ j)))⁻¹) =
          p.1.2 u - p.1.2 v := by
        simp [labelsAboveMin]
      rw [hcancel]
      exact hmod p.1.2 hzS u v (le_of_lt huv)
    have hle := hFmod _ _ (hargbound u) (hargbound v) hdiff
    linarith
  calc
    (mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode) Bad
      ≤ (mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode) Kᶜ := measure_mono hsub
    _ ≤ ENNReal.ofReal (η / 2) := hKj
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by linarith)

private lemma sampledPairs_good_modulus_pair {N : ℕ → ℕ}
    (μ : ∀ k, Measure (PointedMap (N k))) [∀ k, IsProbabilityMeasure (μ k)] {r : ℕ → ℝ}
    {φ : ℕ → ℕ} {Λ : ProbabilityMeasure MapCode}
    (hcode : Tendsto (fun j => mapCodeLaw (μ (φ j)) (r (φ j))) atTop (𝓝 Λ))
    (F : ℝ →ᵇ ℝ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ j in atTop,
      (mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode)
        {p : MapCode | ∃ u v : I × I, dist u v < δ ∧
          ε < |F (p.2 u) - F (p.2 v)|} ≤ ENNReal.ofReal η := by
  classical
  obtain ⟨K, hK, hKm⟩ := sampledPairs_exists_compact_mapCodeLaw μ hcode (half_pos hη)
  let S : Set C(I × I, ℝ) := (fun p : MapCode => p.2) '' K
  have hS : IsCompact S := hK.image continuous_snd
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : C(I × I, ℝ))).mp hS.isBounded
  have hnormS : ∀ z ∈ S, ∀ t : I × I, |z t| ≤ max R 0 := by
    intro z hz t
    have hd : dist z 0 ≤ R := by simpa [Metric.mem_closedBall] using hR hz
    have hz' : |z t| ≤ dist z 0 := by
      simpa [Real.norm_eq_abs, dist_eq_norm] using z.norm_coe_le_norm t
    exact (hz'.trans hd).trans (le_max_left _ _)
  let Rbig : ℝ := max R 0 + 1
  obtain ⟨δF, hδF, hFmod⟩ := sampledPairs_F_uniform_on_Icc F Rbig hε
  obtain ⟨δ, hδ, hmod⟩ := sampledPairs_exists_modulus_of_compact_CM hS hδF
  refine ⟨δ, hδ, ?_⟩
  filter_upwards with j
  have hKj := hKm j
  let Bad : Set MapCode := {p : MapCode | ∃ u v : I × I, dist u v < δ ∧
      ε < |F (p.2 u) - F (p.2 v)|}
  have hsub : Bad ⊆ Kᶜ := by
    intro p hp hpK
    obtain ⟨u, v, huv, hosc⟩ := hp
    have hzS : p.2 ∈ S := ⟨p, hpK, rfl⟩
    have hz_norm : ∀ t : I × I, |p.2 t| ≤ max R 0 := hnormS _ hzS
    have harg : ∀ t : I × I, p.2 t ∈ Set.Icc (-Rbig) Rbig := by
      intro t
      have h1 := hz_norm t
      have h1' := abs_le.mp h1
      constructor <;> dsimp [Rbig] <;> linarith
    have hdiff : |p.2 u - p.2 v| ≤ δF := hmod p.2 hzS u v (le_of_lt huv)
    have hle := hFmod _ _ (harg u) (harg v) hdiff
    linarith
  calc
    (mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode) Bad
      ≤ (mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode) Kᶜ := measure_mono hsub
    _ ≤ ENNReal.ofReal (η / 2) := hKj
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by linarith)


private lemma sampledPairs_measurable_zeroCount (b : ℕ) :
    Measurable (fun k : ℕ → ℕ => zeroCount k b) := by
  have hsum : (fun k : ℕ → ℕ => zeroCount k b) =
      fun k => ∑ i ∈ Finset.range b, if k i = 0 then (1 : ℕ) else 0 := by
    funext k
    unfold zeroCount
    rw [Finset.card_filter]
  rw [hsum]
  apply Finset.measurable_fun_sum
  intro i _
  exact (Measurable.of_discrete (f := fun z : ℕ => if z = 0 then (1 : ℕ) else 0)).comp
    (measurable_pi_apply i)

private lemma sampledPairs_measurable_badWord (M K : ℕ) (ε : ℝ) :
    MeasurableSet {k : ℕ → ℕ | zeroCount k M ≤ K ∨ ∃ b ≤ M,
      ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
  have hzM : Measurable (fun k : ℕ → ℕ => (zeroCount k M : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp (sampledPairs_measurable_zeroCount M)
  have h1 : MeasurableSet {k : ℕ → ℕ | zeroCount k M ≤ K} := by
    change MeasurableSet ((fun k : ℕ → ℕ => zeroCount k M) ⁻¹' {n : ℕ | n ≤ K})
    exact (sampledPairs_measurable_zeroCount M) MeasurableSet.of_discrete
  have h2 : MeasurableSet {k : ℕ → ℕ | ∃ b ≤ M,
      ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
    have hfin : ∀ b : ℕ, MeasurableSet {k : ℕ → ℕ |
        ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
      intro b
      have hb : Measurable (fun k : ℕ → ℕ => (zeroCount k b : ℝ)) :=
        (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp (sampledPairs_measurable_zeroCount b)
      have hfun : Measurable (fun k : ℕ → ℕ =>
          (zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)) :=
        (hb.div hzM).sub measurable_const
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp hfun)
    have hset : {k : ℕ → ℕ | ∃ b ≤ M,
        ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} =
        ⋃ b ∈ Finset.range (M + 1), {k : ℕ → ℕ |
          ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨b, hb, h⟩
        exact ⟨b, Finset.mem_range.mpr (Nat.lt_succ_of_le hb), h⟩
      · rintro ⟨b, hb, h⟩
        exact ⟨b, Nat.le_of_lt_succ (Finset.mem_range.mp hb), h⟩
    rw [hset]
    exact Finset.measurableSet_biUnion _ (fun b _ => hfin b)
  have hset : {k : ℕ → ℕ | zeroCount k M ≤ K ∨ ∃ b ≤ M,
      ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} =
      {k : ℕ → ℕ | zeroCount k M ≤ K} ∪ {k : ℕ → ℕ | ∃ b ≤ M,
        ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
    ext k; simp
  rw [hset]
  exact h1.union h2

private lemma sampledPairs_measurable_rotatedWord (M : ℕ) :
    Measurable (fun q : (Fin M → ℕ) × Equiv.Perm (Fin M) => rotatedWord minIndex q) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_of_countable (fun q : (Fin M → ℕ) × Equiv.Perm (Fin M) =>
    rotatedWord minIndex q i)

private lemma sampledPairs_labelledWord_fst {M : ℕ} (ν : Measure (Fin M → ℕ))
    [IsProbabilityMeasure ν] :
    (labelledWordLaw ν minIndex).map Prod.fst = arrangedLaw ν := by
  change (((arrangedLaw ν) ⊗ₘ labelKernel minIndex)).map Prod.fst = arrangedLaw ν
  exact Measure.fst_compProd _ _

private lemma sampledPairs_clock_bad_measure
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {φ : ℕ → ℕ} {Λ : ProbabilityMeasure MapCode} (hΛ : IsJointMapLimit μ r φ Λ)
    {K : ℕ} {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ j in atTop,
      μ (φ j) {m : PointedMap (N (φ j)) |
        zeroCount m.treeCode.word (N (φ j) + 1) ≤ K ∨ ∃ b ≤ N (φ j) + 1,
          ε < |(zeroCount m.treeCode.word b : ℝ) /
              (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ) -
            (b : ℝ) / ((N (φ j) + 1 : ℕ) : ℝ)|} ≤ ENNReal.ofReal η := by
  classical
  let Mj : ℕ → ℕ := fun j => N (φ j) + 1
  let rj : ℕ → ℝ := fun j => r (φ j)
  have hφ : StrictMono φ := hΛ.1
  have hNtop : Tendsto (fun j => N (φ j)) atTop atTop := hN.tendsto_atTop.comp hφ.tendsto_atTop
  have hMtop : Tendsto Mj atTop atTop := tendsto_atTop_mono (fun j => Nat.le_succ _) hNtop
  have hr_top : Tendsto rj atTop atTop := hr'.comp hφ.tendsto_atTop
  have hNge1 : ∀ j, 1 ≤ N (φ j) := fun j => sampledPairs_one_le_pointedMap (μ (φ j))
  have htree : ∀ j, ∃ ν : Measure (Fin (Mj j) → ℕ), IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂ν, ∑ i, x i + 1 = Mj j) ∧
      (∀ rr : ℝ, (bridgePathLaw (μ (φ j)) rr : Measure _) =
        (arrangedLaw ν).map fun ω => bridgePath (N (φ j)) rr
          fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) ∧
      ((μ (φ j)).map (fun m => (m.treeCode.word, m.treeCode.label)) =
        (labelledWordLaw ν minIndex).map
          (fun w => (rotatedWord minIndex w.1, fun i => if i < Mj j then w.2 i else 0))) := by
    intro j
    obtain ⟨ν, h1, h2, h3, h4, h5, h6⟩ :=
      DependsOnFaceDegrees.exists_law_treeCode (hNge1 j) (μ (φ j)) (hμ (φ j))
    exact ⟨ν, h1, h2, h3, h5⟩
  choose ν hνprob hsum hbridge hjoint using htree
  have hdist_bridge : TendstoInDistribution
      (fun j (ω : (Fin (Mj j) → ℕ) × Equiv.Perm (Fin (Mj j))) =>
        bridgePath (N (φ j)) (rj j) (fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1))
      atTop (fun f : D 1 ℝ => f) (fun j => arrangedLaw (ν j)) (Q : Measure (D 1 ℝ)) := by
    refine ⟨fun j => (measurable_of_countable _).aemeasurable, measurable_id.aemeasurable, ?_⟩
    have hcongr : (fun j => bridgePathLaw (μ (φ j)) (rj j)) = fun j =>
        (⟨(arrangedLaw (ν j)).map (fun ω => bridgePath (N (φ j)) (rj j)
          (fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)), inferInstance⟩ :
          ProbabilityMeasure (D 1 ℝ)) := by
      funext j
      apply ProbabilityMeasure.toMeasure_injective
      simpa only [ProbabilityMeasure.coe_mk] using hbridge j (rj j)
    have hBφ : Tendsto (fun j => bridgePathLaw (μ (φ j)) (rj j)) atTop (𝓝 Q) := by
      simpa [Function.comp_def, rj] using hB.comp hφ.tendsto_atTop
    rw [hcongr] at hBφ
    have hQmap : (⟨(Q : Measure (D 1 ℝ)).map (fun f : D 1 ℝ => f), inferInstance⟩ :
        ProbabilityMeasure (D 1 ℝ)) = Q := by
      apply ProbabilityMeasure.toMeasure_injective
      simp
    rw [hQmap]
    exact hBφ
  obtain ⟨h_arr, h_bdd, h_rot⟩ :=
    IsBridgeLaw.tendstoInDistribution_rotatedPaths hT hX hint hQ hNtop
      (fun j => hr (φ j)) hr_top hsum hdist_bridge
  have hQne : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ∃ t : I, f t ≠ 0 := by
    filter_upwards [IsBridgeLaw.ae_unique_minimum hT hX hint hQ] with f hf
    obtain ⟨huniq, ⟨hpos, -⟩, -⟩ := hf
    by_contra h
    have hz : ∀ t : I, f t = 0 := fun t => not_not.mp (not_exists.mp h t)
    have hinf : (⨅ s : I, f s) = 0 := by
      have hzero' : (fun s : I => f s) = fun _ => (0 : ℝ) := funext hz
      rw [hzero']; simp
    let t0 : I := ⟨0, le_rfl, zero_le_one⟩
    have hleft0 : Function.leftLim f t0 = f t0 := by
      apply leftLim_eq_of_isBot
      intro u
      change (t0 : ℝ) ≤ (u : ℝ)
      exact u.2.1
    have hmin0 : min (Function.leftLim f t0) (f t0) = ⨅ s, f s := by
      rw [hleft0, hinf]; simp [hz t0]
    have ht0 := huniq t0 hmin0
    have hval : (vervaatTime f : ℝ) = 0 := by
      have := congrArg (fun x : I => (x : ℝ)) ht0
      simpa [t0] using this.symm
    linarith
  have hbad := eventually_measure_zeroCount_le (N := Mj) (r := rj) (ν := ν)
    hr_top hsum hQne h_arr (fun j => @minIndex (Mj j)) K hε hη
  filter_upwards [hbad] with j hj
  have hmeas : MeasurableSet {k : ℕ → ℕ | zeroCount k (Mj j) ≤ K ∨ ∃ b ≤ Mj j,
      ε < |(zeroCount k b : ℝ) / (zeroCount k (Mj j) : ℝ) - (b : ℝ) / (Mj j : ℝ)|} :=
    sampledPairs_measurable_badWord (Mj j) K ε
  have hwordlaw : (μ (φ j)).map (fun m : PointedMap (N (φ j)) => m.treeCode.word) =
      (arrangedLaw (ν j)).map (fun ω => rotatedWord minIndex ω) := by
    have h1 : (μ (φ j)).map (fun m : PointedMap (N (φ j)) => m.treeCode.word) =
        ((μ (φ j)).map (fun m => (m.treeCode.word, m.treeCode.label))).map Prod.fst := by
      rw [Measure.map_map measurable_fst Measurable.of_discrete]
      rfl
    have h2 : ((labelledWordLaw (ν j) minIndex).map
        (fun w : (((Fin (Mj j) → ℕ) × Equiv.Perm (Fin (Mj j))) × (ℕ → ℤ)) =>
          (rotatedWord minIndex w.1, fun i => if i < Mj j then w.2 i else 0))).map Prod.fst =
        (arrangedLaw (ν j)).map (fun ω => rotatedWord minIndex ω) := by
      have hpi : Measurable (fun w : (((Fin (Mj j) → ℕ) × Equiv.Perm (Fin (Mj j))) × (ℕ → ℤ)) =>
          (rotatedWord minIndex w.1, fun i => if i < Mj j then w.2 i else 0)) := by
        apply Measurable.prodMk
        · exact (sampledPairs_measurable_rotatedWord (Mj j)).comp measurable_fst
        · apply measurable_pi_iff.mpr; intro i
          by_cases hi : i < Mj j
          · simp only [hi, ite_true]; exact (measurable_pi_apply i).comp measurable_snd
          · simp only [hi, ite_false]; exact measurable_const
      rw [Measure.map_map measurable_fst hpi]
      have hcomp := Measure.map_map (μ := labelledWordLaw (ν j) minIndex)
        (sampledPairs_measurable_rotatedWord (Mj j)) measurable_fst
      rw [sampledPairs_labelledWord_fst] at hcomp
      exact hcomp.symm
    calc
      (μ (φ j)).map (fun m : PointedMap (N (φ j)) => m.treeCode.word)
        = ((μ (φ j)).map (fun m => (m.treeCode.word, m.treeCode.label))).map Prod.fst := h1
      _ = ((labelledWordLaw (ν j) minIndex).map
            (fun w : (((Fin (Mj j) → ℕ) × Equiv.Perm (Fin (Mj j))) × (ℕ → ℤ)) =>
              (rotatedWord minIndex w.1, fun i => if i < Mj j then w.2 i else 0))).map Prod.fst := by
            rw [hjoint j]
      _ = (arrangedLaw (ν j)).map (fun ω => rotatedWord minIndex ω) := h2
  have hpre1 : (μ (φ j)) ((fun m : PointedMap (N (φ j)) => m.treeCode.word) ⁻¹'
      {k : ℕ → ℕ | zeroCount k (Mj j) ≤ K ∨ ∃ b ≤ Mj j,
        ε < |(zeroCount k b : ℝ) / (zeroCount k (Mj j) : ℝ) - (b : ℝ) / (Mj j : ℝ)|}) =
      ((μ (φ j)).map (fun m : PointedMap (N (φ j)) => m.treeCode.word))
        {k : ℕ → ℕ | zeroCount k (Mj j) ≤ K ∨ ∃ b ≤ Mj j,
          ε < |(zeroCount k b : ℝ) / (zeroCount k (Mj j) : ℝ) - (b : ℝ) / (Mj j : ℝ)|} :=
    (Measure.map_apply Measurable.of_discrete hmeas).symm
  have hpre2 : (arrangedLaw (ν j))
      ((fun ω : (Fin (Mj j) → ℕ) × Equiv.Perm (Fin (Mj j)) =>
        rotatedWord minIndex ω) ⁻¹'
        {k : ℕ → ℕ | zeroCount k (Mj j) ≤ K ∨ ∃ b ≤ Mj j,
          ε < |(zeroCount k b : ℝ) / (zeroCount k (Mj j) : ℝ) - (b : ℝ) / (Mj j : ℝ)|}) =
      ((arrangedLaw (ν j)).map (fun ω => rotatedWord minIndex ω))
        {k : ℕ → ℕ | zeroCount k (Mj j) ≤ K ∨ ∃ b ≤ Mj j,
          ε < |(zeroCount k b : ℝ) / (zeroCount k (Mj j) : ℝ) - (b : ℝ) / (Mj j : ℝ)|} :=
    (Measure.map_apply (sampledPairs_measurable_rotatedWord (Mj j)) hmeas).symm
  calc
    (μ (φ j)) {m : PointedMap (N (φ j)) |
        zeroCount m.treeCode.word (N (φ j) + 1) ≤ K ∨ ∃ b ≤ N (φ j) + 1,
          ε < |(zeroCount m.treeCode.word b : ℝ) /
              (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ) -
            (b : ℝ) / ((N (φ j) + 1 : ℕ) : ℝ)|}
      = (μ (φ j)) ((fun m : PointedMap (N (φ j)) => m.treeCode.word) ⁻¹'
          {k : ℕ → ℕ | zeroCount k (Mj j) ≤ K ∨ ∃ b ≤ Mj j,
            ε < |(zeroCount k b : ℝ) / (zeroCount k (Mj j) : ℝ) - (b : ℝ) / (Mj j : ℝ)|}) := rfl
    _ = ((μ (φ j)).map (fun m : PointedMap (N (φ j)) => m.treeCode.word))
          {k : ℕ → ℕ | zeroCount k (Mj j) ≤ K ∨ ∃ b ≤ Mj j,
            ε < |(zeroCount k b : ℝ) / (zeroCount k (Mj j) : ℝ) - (b : ℝ) / (Mj j : ℝ)|} := hpre1
    _ = ((arrangedLaw (ν j)).map (fun ω => rotatedWord minIndex ω))
          {k : ℕ → ℕ | zeroCount k (Mj j) ≤ K ∨ ∃ b ≤ Mj j,
            ε < |(zeroCount k b : ℝ) / (zeroCount k (Mj j) : ℝ) - (b : ℝ) / (Mj j : ℝ)|} := by
          rw [hwordlaw]
    _ = (arrangedLaw (ν j))
          ((fun ω : (Fin (Mj j) → ℕ) × Equiv.Perm (Fin (Mj j)) =>
            rotatedWord minIndex ω) ⁻¹'
            {k : ℕ → ℕ | zeroCount k (Mj j) ≤ K ∨ ∃ b ≤ Mj j,
              ε < |(zeroCount k b : ℝ) / (zeroCount k (Mj j) : ℝ) - (b : ℝ) / (Mj j : ℝ)|}) := hpre2.symm
    _ ≤ ENNReal.ofReal η := hj


private lemma sampledPairs_tendsto_of_eventually_abs_sub_lt {u : ℕ → ℝ} {a : ℝ}
    (h : ∀ ε > 0, ∀ᶠ j in atTop, |u j - a| < ε) :
    Tendsto u atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h ε hε)
  exact ⟨N, fun j hj => by simpa [Real.dist_eq] using hN j hj⟩

private lemma sampledPairs_pointLaw_eq_sum {n : ℕ} (μ : Measure (PointedMap n)) [IsProbabilityMeasure μ]
    (r : ℝ) (F : ℝ →ᵇ ℝ) :
    ∫ x, F x ∂finiteMapPointLaw μ r =
      ∑ m : PointedMap n, μ.real {m} *
        ∫ u : MapVertex m.raw, F (dist u (⟨m.raw.point⟩ : MapVertex m.raw) / √(2 * r))
          ∂(uniformMapVertices m) := by
  let K : PointedMap n → Measure ℝ := fun m =>
    (uniformMapVertices m).map (fun u : MapVertex m.raw => dist u (⟨m.raw.point⟩ : MapVertex m.raw) / √(2 * r))
  have hK : ∀ m, IsProbabilityMeasure (K m) := by
    intro m
    have : IsProbabilityMeasure (uniformMapVertices m) := isProbabilityMeasure_uniformOfFinset_univ
    infer_instance
  have : IsProbabilityMeasure (μ.bind K) :=
    isProbabilityMeasure_bind AEMeasurable.of_discrete (Eventually.of_forall fun a => hK a)
  have hInt : Integrable F (μ.bind K) := by
    refine Integrable.of_bound F.continuous.measurable.aestronglyMeasurable ‖F‖ (ae_of_all _ fun x => ?_)
    simpa [Real.norm_eq_abs] using F.norm_coe_le_norm x
  have h1 := sampledPairs_integral_bind_fintype μ K hK F hInt
  change (∫ y, F y ∂finiteMapPointLaw μ r) = _ at h1
  rw [h1]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  have hmeas : Measurable (fun u : MapVertex m.raw =>
      dist u (⟨m.raw.point⟩ : MapVertex m.raw) / √(2 * r)) := by fun_prop
  exact integral_map hmeas.aemeasurable (F.continuous.measurable.aestronglyMeasurable)

private lemma sampledPairs_pairLaw_eq_sum {n : ℕ} (μ : Measure (PointedMap n)) [IsProbabilityMeasure μ]
    (r : ℝ) (F : ℝ →ᵇ ℝ) :
    ∫ x, F x ∂finiteMapPairLaw μ r =
      ∑ m : PointedMap n, μ.real {m} *
        ∫ u : MapVertex m.raw, ∫ v : MapVertex m.raw,
          F (dist u v / √(2 * r)) ∂(uniformMapVertices m) ∂(uniformMapVertices m) := by
  let K : PointedMap n → Measure ℝ := fun m =>
    ((uniformMapVertices m).prod (uniformMapVertices m)).map
      (fun p : MapVertex m.raw × MapVertex m.raw => dist p.1 p.2 / √(2 * r))
  have hK : ∀ m, IsProbabilityMeasure (K m) := by
    intro m
    have : IsProbabilityMeasure (uniformMapVertices m) := isProbabilityMeasure_uniformOfFinset_univ
    infer_instance
  have : IsProbabilityMeasure (μ.bind K) :=
    isProbabilityMeasure_bind AEMeasurable.of_discrete (Eventually.of_forall fun a => hK a)
  have hInt : Integrable F (μ.bind K) := by
    refine Integrable.of_bound F.continuous.measurable.aestronglyMeasurable ‖F‖ (ae_of_all _ fun x => ?_)
    simpa [Real.norm_eq_abs] using F.norm_coe_le_norm x
  have h1 := sampledPairs_integral_bind_fintype μ K hK F hInt
  change (∫ y, F y ∂finiteMapPairLaw μ r) = _ at h1
  rw [h1]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  have hmeas : Measurable (fun p : MapVertex m.raw × MapVertex m.raw => dist p.1 p.2 / √(2 * r)) := by
    fun_prop
  rw [integral_map hmeas.aemeasurable (F.continuous.measurable.aestronglyMeasurable)]
  have : IsProbabilityMeasure (uniformMapVertices m) := isProbabilityMeasure_uniformOfFinset_univ
  have hint : Integrable (fun p : MapVertex m.raw × MapVertex m.raw => F (dist p.1 p.2 / √(2 * r)))
      ((uniformMapVertices m).prod (uniformMapVertices m)) := by
    refine Integrable.of_bound ?_ ‖F‖ (ae_of_all _ fun p => ?_)
    · exact (F.continuous.comp (by fun_prop : Continuous fun p : MapVertex m.raw × MapVertex m.raw =>
        dist p.1 p.2 / √(2 * r))).measurable.aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using F.norm_coe_le_norm (dist p.1 p.2 / √(2 * r))
  exact integral_prod (fun p : MapVertex m.raw × MapVertex m.raw => F (dist p.1 p.2 / √(2 * r))) hint




/-! ### Assembly lemmas for the limits at uniform vertices -/

private lemma sampledPairs_exists_one_div_nat_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℕ, 0 < Q ∧ (1 : ℝ) / (Q : ℝ) < δ := by
  have hpos : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / δ)
  have hQpos : 0 < Q := Nat.pos_of_ne_zero fun hQ0 => by
    rw [hQ0] at hQ
    norm_num at hQ
    linarith
  have hQposR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQpos
  refine ⟨Q, hQpos, ?_⟩
  rw [div_lt_iff₀ hQposR]
  have hQ' : (1 : ℝ) < δ * (Q : ℝ) := by
    have := (div_lt_iff₀ hδ).mp hQ
    linarith [mul_comm δ (Q : ℝ)]
  exact hQ'

private lemma sampledPairs_fintype_abs_sum_sub_le {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : Measure α) [IsProbabilityMeasure μ]
    {B : Set α} {a b : α → ℝ} {M ε η : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hB : μ B ≤ ENNReal.ofReal η)
    (ha : ∀ m, |a m| ≤ M) (hb : ∀ m, |b m| ≤ M)
    (hclose : ∀ m ∈ Bᶜ, |a m - b m| ≤ ε) :
    |(∑ m : α, μ.real {m} * a m) - (∑ m : α, μ.real {m} * b m)| ≤ ε + 2 * M * η := by
  classical
  let f : α → ℝ := fun m => μ.real {m} * |a m - b m|
  let Bf : Finset α := Finset.univ.filter (fun m => m ∈ B)
  let Bcf : Finset α := Finset.univ.filter (fun m => m ∉ B)
  have hBreal : μ.real B ≤ η := by
    rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal hη hB
  have hcompl : μ.real Bᶜ ≤ 1 := by
    calc
      μ.real Bᶜ ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp [Measure.real_def]
  have hBf_eq : Bf = B.toFinset := by
    ext m
    simp [Bf]
  have hBsum_eq : ∑ m ∈ Bf, μ.real {m} = μ.real B := by
    have h := sum_measureReal_singleton (μ := μ) Bf
    rw [h]
    have hset : (Bf : Set α) = B := by
      rw [hBf_eq]
      exact Set.coe_toFinset B
    rw [hset]
  have hBcsum_eq : ∑ m ∈ Bcf, μ.real {m} = μ.real Bᶜ := by
    have h := sum_measureReal_singleton (μ := μ) Bcf
    rw [h]
    have hset : (Bcf : Set α) = Bᶜ := by
      ext m
      simp [Bcf]
    rw [hset]
  have hsplit : (∑ m ∈ Bf, f m) + (∑ m ∈ Bcf, f m) = ∑ m : α, f m := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α)
      (fun m => m ∈ B) (f := f)
    simpa [Bf, Bcf] using h
  have hdiff : (∑ m : α, μ.real {m} * a m) - (∑ m : α, μ.real {m} * b m) =
      ∑ m : α, μ.real {m} * (a m - b m) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hsumabs : |∑ m : α, μ.real {m} * (a m - b m)| ≤ ∑ m : α, f m := by
    calc
      |∑ m : α, μ.real {m} * (a m - b m)|
        ≤ ∑ m : α, |μ.real {m} * (a m - b m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : α, f m := by
        apply Finset.sum_congr rfl
        intro m _
        rw [abs_mul, abs_of_nonneg (measureReal_nonneg)]
  have hBbound : ∑ m ∈ Bf, f m ≤ 2 * M * η := by
    calc
      ∑ m ∈ Bf, f m ≤ ∑ m ∈ Bf, μ.real {m} * (2 * M) := by
        apply Finset.sum_le_sum
        intro m hm
        have hmB : m ∈ B := (Finset.mem_filter.mp hm).2
        have h4 : |a m - b m| ≤ 2 * M := by
          have h1 : |a m - b m| ≤ |a m| + |b m| := abs_sub _ _
          linarith [ha m, hb m]
        exact mul_le_mul_of_nonneg_left h4 (measureReal_nonneg)
      _ = (∑ m ∈ Bf, μ.real {m}) * (2 * M) := by rw [Finset.sum_mul]
      _ = μ.real B * (2 * M) := by rw [hBsum_eq]
      _ ≤ η * (2 * M) := by
        exact mul_le_mul_of_nonneg_right hBreal (by linarith)
      _ = 2 * M * η := by ring
  have hBcbound : ∑ m ∈ Bcf, f m ≤ ε := by
    calc
      ∑ m ∈ Bcf, f m ≤ ∑ m ∈ Bcf, μ.real {m} * ε := by
        apply Finset.sum_le_sum
        intro m hm
        have hmc : m ∈ Bᶜ := (Finset.mem_filter.mp hm).2
        exact mul_le_mul_of_nonneg_left (hclose m hmc) (measureReal_nonneg)
      _ = (∑ m ∈ Bcf, μ.real {m}) * ε := by rw [Finset.sum_mul]
      _ = μ.real Bᶜ * ε := by rw [hBcsum_eq]
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hcompl hε
      _ = ε := by ring
  have htotal : ∑ m : α, f m ≤ ε + 2 * M * η := by
    rw [← hsplit]
    linarith
  calc
    |(∑ m : α, μ.real {m} * a m) - (∑ m : α, μ.real {m} * b m)|
      = |∑ m : α, μ.real {m} * (a m - b m)| := by rw [hdiff]
    _ ≤ ∑ m : α, f m := hsumabs
    _ ≤ ε + 2 * M * η := htotal

private noncomputable def sampledPairsPhiPair (F : ℝ →ᵇ ℝ) (p : MapCode) : ℝ :=
  ∫ q : I × I, F (p.2 q) ∂((volume : Measure I).prod (volume : Measure I))

private noncomputable def sampledPairsPhiPoint (F : ℝ →ᵇ ℝ) (p : MapCode) : ℝ :=
  ∫ t : I, F (labelsAboveMin p.1.2 t) ∂(volume : Measure I)

private lemma sampledPairs_PhiPair_eq_iterated (F : ℝ →ᵇ ℝ) (p : MapCode) :
    sampledPairsPhiPair F p =
      ∫ u : I, ∫ v : I, F (p.2 (u, v)) ∂(volume : Measure I) ∂(volume : Measure I) := by
  have hint : Integrable (fun q : I × I => F (p.2 q))
      ((volume : Measure I).prod (volume : Measure I)) := by
    refine Integrable.of_bound (F.continuous.comp p.2.continuous).measurable.aestronglyMeasurable
      ‖F‖ (ae_of_all _ fun q => ?_)
    simpa [Real.norm_eq_abs] using F.norm_coe_le_norm (p.2 q)
  exact MeasureTheory.integral_prod (fun q : I × I => F (p.2 q)) hint

private lemma sampledPairs_PhiPair_norm_le (F : ℝ →ᵇ ℝ) (p : MapCode) :
    ‖sampledPairsPhiPair F p‖ ≤ ‖F‖ := by
  have h : ∀ᵐ q ∂((volume : Measure I).prod (volume : Measure I)),
      ‖F (p.2 q)‖ ≤ ‖F‖ :=
    Eventually.of_forall fun q => F.norm_coe_le_norm (p.2 q)
  have hbound := norm_integral_le_of_norm_le_const
    (μ := ((volume : Measure I).prod (volume : Measure I)))
    (f := fun q : I × I => F (p.2 q)) (C := ‖F‖) h
  simpa [sampledPairsPhiPair, Measure.real_def] using hbound

private lemma sampledPairs_PhiPoint_norm_le (F : ℝ →ᵇ ℝ) (p : MapCode) :
    ‖sampledPairsPhiPoint F p‖ ≤ ‖F‖ := by
  have h : ∀ᵐ t ∂(volume : Measure I), ‖F (labelsAboveMin p.1.2 t)‖ ≤ ‖F‖ :=
    Eventually.of_forall fun t => F.norm_coe_le_norm (labelsAboveMin p.1.2 t)
  have hbound := norm_integral_le_of_norm_le_const (μ := (volume : Measure I))
    (f := fun t : I => F (labelsAboveMin p.1.2 t)) (C := ‖F‖) h
  simpa [sampledPairsPhiPoint, Measure.real_def] using hbound

private lemma sampledPairs_PhiPair_continuous (F : ℝ →ᵇ ℝ) :
    Continuous (sampledPairsPhiPair F) := by
  have hEq : sampledPairsPhiPair F = fun p : MapCode =>
      ∫ q : I × I, F (p.2 q) ∂(volume : Measure (I × I)) := by
    funext p
    rw [sampledPairsPhiPair, ← Measure.volume_eq_prod I I]
  rw [hEq]
  exact (sampledPairs_continuous_integral_F (X := I × I) F).comp continuous_snd

private lemma sampledPairs_PhiPoint_continuous (F : ℝ →ᵇ ℝ) :
    Continuous (sampledPairsPhiPoint F) := by
  have hz : Continuous fun p : MapCode => labelsAboveMin p.1.2 :=
    sampledPairs_continuous_labelsAboveMin.comp (continuous_snd.comp continuous_fst)
  exact (sampledPairs_continuous_integral_F (X := I) F).comp hz

private noncomputable def sampledPairsPhiPairBCF (F : ℝ →ᵇ ℝ) : MapCode →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (sampledPairsPhiPair F)
    (sampledPairs_PhiPair_continuous F) ‖F‖ (fun p => sampledPairs_PhiPair_norm_le F p)

private noncomputable def sampledPairsPhiPointBCF (F : ℝ →ᵇ ℝ) : MapCode →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (sampledPairsPhiPoint F)
    (sampledPairs_PhiPoint_continuous F) ‖F‖ (fun p => sampledPairs_PhiPoint_norm_le F p)

private lemma sampledPairs_integral_mapCodeLaw_eq_sum {n : ℕ} (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] (r : ℝ) (G : MapCode →ᵇ ℝ) :
    ∫ p, G p ∂(mapCodeLaw μ r : Measure MapCode) =
      ∑ m : PointedMap n, μ.real {m} * G (m.code r) := by
  let code : PointedMap n → MapCode := fun m => m.code r
  have hmap : (mapCodeLaw μ r : Measure MapCode) = μ.map code := rfl
  rw [hmap]
  have hmeas : Measurable code := Measurable.of_discrete
  have hfm : AEStronglyMeasurable (fun p : MapCode => G p) (Measure.map code μ) :=
    G.continuous.measurable.aestronglyMeasurable
  rw [MeasureTheory.integral_map hmeas.aemeasurable hfm]
  simpa [code, Function.comp_def] using
    (sampledPairs_integral_fintype_eq_sum μ (fun m : PointedMap n => G (m.code r)))

private lemma sampledPairs_measure_preimage_code {n : ℕ} (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] (r : ℝ) {S : Set MapCode} (hS : MeasurableSet S) :
    μ ((fun m : PointedMap n => m.code r) ⁻¹' S) =
      (mapCodeLaw μ r : Measure MapCode) S := by
  let code : PointedMap n → MapCode := fun m => m.code r
  change μ (code ⁻¹' S) = (μ.map code) S
  exact (Measure.map_apply Measurable.of_discrete hS).symm

private lemma sampledPairs_integral_prod_target_pair (Λ : ProbabilityMeasure MapCode)
    (F : ℝ →ᵇ ℝ) :
    ∫ p : MapCode, sampledPairsPhiPair F p ∂(Λ : Measure MapCode) =
      ∫ p : MapCode × (I × I), F (p.1.2 p.2)
        ∂((Λ : Measure MapCode).prod ((volume : Measure I).prod (volume : Measure I))) := by
  let f : MapCode × (I × I) → ℝ := fun p => F (p.1.2 p.2)
  have hcont : Continuous f := by
    have h1 : Continuous fun p : MapCode × (I × I) => p.1.2 :=
      continuous_snd.comp continuous_fst
    have h2 : Continuous fun p : MapCode × (I × I) => p.1.2 p.2 :=
      (ContinuousEval.continuous_eval (F := C(I × I, ℝ)) (X := I × I) (Y := ℝ)).comp
        (h1.prodMk continuous_snd)
    exact F.continuous.comp h2
  have hint : Integrable f
      ((Λ : Measure MapCode).prod ((volume : Measure I).prod (volume : Measure I))) := by
    refine Integrable.of_bound hcont.measurable.aestronglyMeasurable ‖F‖
      (ae_of_all _ fun p => ?_)
    simpa [f, Real.norm_eq_abs] using F.norm_coe_le_norm (p.1.2 p.2)
  rw [MeasureTheory.integral_prod f hint]
  rfl

private lemma sampledPairs_integral_prod_target_point (Λ : ProbabilityMeasure MapCode)
    (F : ℝ →ᵇ ℝ) :
    ∫ p : MapCode, sampledPairsPhiPoint F p ∂(Λ : Measure MapCode) =
      ∫ p : MapCode × I, F (labelsAboveMin p.1.1.2 p.2)
        ∂((Λ : Measure MapCode).prod (volume : Measure I)) := by
  let f : MapCode × I → ℝ := fun p => F (labelsAboveMin p.1.1.2 p.2)
  have hcont : Continuous f := by
    have hz : Continuous fun p : MapCode × I => labelsAboveMin p.1.1.2 :=
      sampledPairs_continuous_labelsAboveMin.comp
        (continuous_snd.comp (continuous_fst.comp continuous_fst))
    have h2 : Continuous fun p : MapCode × I => labelsAboveMin p.1.1.2 p.2 :=
      (ContinuousEval.continuous_eval (F := C(I, ℝ)) (X := I) (Y := ℝ)).comp
        (hz.prodMk continuous_snd)
    exact F.continuous.comp h2
  have hint : Integrable f ((Λ : Measure MapCode).prod (volume : Measure I)) := by
    refine Integrable.of_bound hcont.measurable.aestronglyMeasurable ‖F‖
      (ae_of_all _ fun p => ?_)
    simpa [f, Real.norm_eq_abs] using F.norm_coe_le_norm (labelsAboveMin p.1.1.2 p.2)
  rw [MeasureTheory.integral_prod f hint]
  rfl

private lemma sampledPairs_measurable_badModPair (F : ℝ →ᵇ ℝ) {δ ε : ℝ} :
    MeasurableSet {p : MapCode | ∃ u v : I × I, dist u v < δ ∧
      ε < |F (p.2 u) - F (p.2 v)|} := by
  have hEq : {p : MapCode | ∃ u v : I × I, dist u v < δ ∧
      ε < |F (p.2 u) - F (p.2 v)|} =
      ⋃ u : I × I, ⋃ v : I × I, {p : MapCode | dist u v < δ ∧
        ε < |F (p.2 u) - F (p.2 v)|} := by
    ext p
    constructor
    · rintro ⟨u, v, h⟩
      exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v, h⟩⟩
    · intro h
      rw [Set.mem_iUnion] at h
      obtain ⟨u, h⟩ := h
      rw [Set.mem_iUnion] at h
      obtain ⟨v, h⟩ := h
      exact ⟨u, v, h⟩
  have hOpen : IsOpen {p : MapCode | ∃ u v : I × I, dist u v < δ ∧
      ε < |F (p.2 u) - F (p.2 v)|} := by
    rw [hEq]
    apply isOpen_iUnion
    intro u
    apply isOpen_iUnion
    intro v
    by_cases huv : dist u v < δ
    · have hcu : Continuous fun p : MapCode => F (p.2 u) := by
        have heval : Continuous fun p : MapCode => p.2 u :=
          (ContinuousEval.continuous_eval (F := C(I × I, ℝ)) (X := I × I) (Y := ℝ)).comp
            (continuous_snd.prodMk continuous_const)
        exact F.continuous.comp heval
      have hcv : Continuous fun p : MapCode => F (p.2 v) := by
        have heval : Continuous fun p : MapCode => p.2 v :=
          (ContinuousEval.continuous_eval (F := C(I × I, ℝ)) (X := I × I) (Y := ℝ)).comp
            (continuous_snd.prodMk continuous_const)
        exact F.continuous.comp heval
      have hset : {p : MapCode | dist u v < δ ∧ ε < |F (p.2 u) - F (p.2 v)|} =
          {p : MapCode | ε < |F (p.2 u) - F (p.2 v)|} := by
        ext p; simp [huv]
      rw [hset]
      exact isOpen_lt continuous_const (continuous_abs.comp (hcu.sub hcv))
    · have hset : {p : MapCode | dist u v < δ ∧ ε < |F (p.2 u) - F (p.2 v)|} = ∅ := by
        ext p; simp [huv]
      rw [hset]
      exact isOpen_empty
  exact hOpen.measurableSet

private lemma sampledPairs_measurable_badModPoint (F : ℝ →ᵇ ℝ) (s δ ε : ℝ) :
    MeasurableSet {p : MapCode | ∃ u v : I, dist u v < δ ∧
      ε < |F (labelsAboveMin p.1.2 u + s) - F (labelsAboveMin p.1.2 v + s)|} := by
  have hEq : {p : MapCode | ∃ u v : I, dist u v < δ ∧
      ε < |F (labelsAboveMin p.1.2 u + s) - F (labelsAboveMin p.1.2 v + s)|} =
      ⋃ u : I, ⋃ v : I, {p : MapCode | dist u v < δ ∧
        ε < |F (labelsAboveMin p.1.2 u + s) - F (labelsAboveMin p.1.2 v + s)|} := by
    ext p
    constructor
    · rintro ⟨u, v, h⟩
      exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v, h⟩⟩
    · intro h
      rw [Set.mem_iUnion] at h
      obtain ⟨u, h⟩ := h
      rw [Set.mem_iUnion] at h
      obtain ⟨v, h⟩ := h
      exact ⟨u, v, h⟩
  have hOpen : IsOpen {p : MapCode | ∃ u v : I, dist u v < δ ∧
      ε < |F (labelsAboveMin p.1.2 u + s) - F (labelsAboveMin p.1.2 v + s)|} := by
    rw [hEq]
    apply isOpen_iUnion
    intro u
    apply isOpen_iUnion
    intro v
    by_cases huv : dist u v < δ
    · have hz : Continuous fun p : MapCode => labelsAboveMin p.1.2 :=
        sampledPairs_continuous_labelsAboveMin.comp (continuous_snd.comp continuous_fst)
      have hcu : Continuous fun p : MapCode => F (labelsAboveMin p.1.2 u + s) := by
        have heval : Continuous fun p : MapCode => labelsAboveMin p.1.2 u :=
          (ContinuousEval.continuous_eval (F := C(I, ℝ)) (X := I) (Y := ℝ)).comp
            (hz.prodMk continuous_const)
        exact F.continuous.comp (heval.add continuous_const)
      have hcv : Continuous fun p : MapCode => F (labelsAboveMin p.1.2 v + s) := by
        have heval : Continuous fun p : MapCode => labelsAboveMin p.1.2 v :=
          (ContinuousEval.continuous_eval (F := C(I, ℝ)) (X := I) (Y := ℝ)).comp
            (hz.prodMk continuous_const)
        exact F.continuous.comp (heval.add continuous_const)
      have hset : {p : MapCode | dist u v < δ ∧
          ε < |F (labelsAboveMin p.1.2 u + s) - F (labelsAboveMin p.1.2 v + s)|} =
          {p : MapCode |
            ε < |F (labelsAboveMin p.1.2 u + s) - F (labelsAboveMin p.1.2 v + s)|} := by
        ext p; simp [huv]
      rw [hset]
      exact isOpen_lt continuous_const (continuous_abs.comp (hcu.sub hcv))
    · have hset : {p : MapCode | dist u v < δ ∧
          ε < |F (labelsAboveMin p.1.2 u + s) - F (labelsAboveMin p.1.2 v + s)|} = ∅ := by
        ext p; simp [huv]
      rw [hset]
      exact isOpen_empty
  exact hOpen.measurableSet


private lemma sampledPairs_clock_good_of_not_bad {n : ℕ} (m : PointedMap n) {K0 : ℕ} {κ : ℝ}
    (h : m ∉ {m : PointedMap n | zeroCount m.treeCode.word (n + 1) ≤ K0 ∨
      ∃ b ≤ n + 1, κ < |(zeroCount m.treeCode.word b : ℝ) /
        (zeroCount m.treeCode.word (n + 1) : ℝ) - (b : ℝ) / ((n + 1 : ℕ) : ℝ)|}) :
    K0 < zeroCount m.treeCode.word (n + 1) ∧
      ∀ b ≤ n + 1, |(zeroCount m.treeCode.word b : ℝ) /
        (zeroCount m.treeCode.word (n + 1) : ℝ) - (b : ℝ) / ((n + 1 : ℕ) : ℝ)| ≤ κ := by
  constructor
  · by_contra hle
    apply h
    left
    exact le_of_not_gt hle
  · intro b hb
    by_contra hgt
    apply h
    right
    exact ⟨b, hb, lt_of_not_ge hgt⟩

private lemma sampledPairs_mod_pair_of_not_bad (F : ℝ →ᵇ ℝ) {δ ε : ℝ} {p : MapCode}
    (h : p ∉ {p : MapCode | ∃ u v : I × I, dist u v < δ ∧
      ε < |F (p.2 u) - F (p.2 v)|})
    {u v : I × I} (huv : dist u v < δ) :
    |F (p.2 u) - F (p.2 v)| ≤ ε := by
  by_contra hgt
  exact h ⟨u, v, huv, lt_of_not_ge hgt⟩

private lemma sampledPairs_mod_point_of_not_bad (F : ℝ →ᵇ ℝ) {s δ ε : ℝ} {p : MapCode}
    (h : p ∉ {p : MapCode | ∃ u v : I, dist u v < δ ∧
      ε < |F (labelsAboveMin p.1.2 u + s) - F (labelsAboveMin p.1.2 v + s)|})
    {u v : I} (huv : dist u v < δ) :
    |F (labelsAboveMin p.1.2 u + s) - F (labelsAboveMin p.1.2 v + s)| ≤ ε := by
  by_contra hgt
  exact h ⟨u, v, huv, lt_of_not_ge hgt⟩

private lemma sampledPairs_abs_integral_sub_le {X : Type*} [TopologicalSpace X]
    [MeasureSpace X] [OpensMeasurableSpace X]
    [IsProbabilityMeasure (volume : Measure X)]
    {f g : X → ℝ} {B ε : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfb : ∀ x, |f x| ≤ B) (hgb : ∀ x, |g x| ≤ B)
    (h : ∀ x, |f x - g x| ≤ ε) :
    |(∫ x, f x ∂(volume : Measure X)) - (∫ x, g x ∂(volume : Measure X))| ≤ ε := by
  classical
  have hfi : Integrable f (volume : Measure X) :=
    sampledPairs_integrable_of_continuous_bound hf hfb
  have hgi : Integrable g (volume : Measure X) :=
    sampledPairs_integrable_of_continuous_bound hg hgb
  have hdiff : (∫ x, f x ∂(volume : Measure X)) - (∫ x, g x ∂(volume : Measure X)) =
      ∫ x, (f x - g x) ∂(volume : Measure X) := by
    rw [integral_sub hfi hgi]
  rw [hdiff]
  calc
    |∫ x, (f x - g x) ∂(volume : Measure X)|
      ≤ ∫ x, |f x - g x| ∂(volume : Measure X) := abs_integral_le_integral_abs
    _ ≤ ∫ _x : X, ε ∂(volume : Measure X) := by
      apply integral_mono_ae
      · exact (hfi.sub hgi).abs
      · exact integrable_const _
      · filter_upwards with x
        exact h x
    _ = ε := by
      rw [integral_const, smul_eq_mul]
      simp [Measure.real]

private lemma sampledPairs_compact_labelsAboveMin_bound {K : Set MapCode} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ K, ∀ t : I, |labelsAboveMin p.1.2 t| ≤ R := by
  let S : Set C(I, ℝ) := (fun p : MapCode => p.1.2) '' K
  have hS : IsCompact S := hK.image (continuous_snd.comp continuous_fst)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : C(I, ℝ))).mp hS.isBounded
  refine ⟨2 * max R 0, by nlinarith [le_max_right R 0], fun p hp t => ?_⟩
  have hzS : p.1.2 ∈ S := ⟨p, hp, rfl⟩
  have hd : dist p.1.2 0 ≤ R := by simpa [Metric.mem_closedBall] using hR hzS
  have hnorm : ∀ u : I, |p.1.2 u| ≤ max R 0 := by
    intro u
    have hle : |p.1.2 u| ≤ dist p.1.2 0 := by
      simpa [Real.norm_eq_abs, dist_eq_norm] using p.1.2.norm_coe_le_norm u
    exact hle.trans (hd.trans (le_max_left _ _))
  exact sampledPairs_abs_labelsAboveMin_le _ hnorm t

private lemma sampledPairs_eventually_two_div_le {N : ℕ → ℕ} {φ : ℕ → ℕ} (hN : StrictMono N)
    (hφ : StrictMono φ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ j in atTop, (2 : ℝ) / ((N (φ j) + 1 : ℕ) : ℝ) ≤ κ := by
  have hNtop : Tendsto (fun j => N (φ j)) atTop atTop :=
    hN.tendsto_atTop.comp hφ.tendsto_atTop
  have hMtop : Tendsto (fun j => ((N (φ j) + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => Nat.le_succ _) hNtop)
  have hev : ∀ᶠ j in atTop, (2 / κ : ℝ) < ((N (φ j) + 1 : ℕ) : ℝ) :=
    hMtop.eventually (eventually_gt_atTop (2 / κ))
  filter_upwards [hev] with j hj
  have hMpos : (0 : ℝ) < ((N (φ j) + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hMpos]
  have h2 : (2 : ℝ) < κ * ((N (φ j) + 1 : ℕ) : ℝ) := by
    have := (div_lt_iff₀ hκ).mp hj
    linarith
  linarith

private lemma sampledPairs_tendsto_of_tendsto_and_eventually_abs_sub_lt {u v : ℕ → ℝ} {a : ℝ}
    (hv : Tendsto v atTop (𝓝 a))
    (h : ∀ ε > 0, ∀ᶠ j in atTop, |u j - v j| < ε) :
    Tendsto u atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop] at hv ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := hv (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (h (ε / 2) (half_pos hε))
  refine ⟨max N1 N2, fun j hj => ?_⟩
  have h1 := hN1 j (le_of_max_le_left hj)
  have h2 := hN2 j (le_of_max_le_right hj)
  rw [Real.dist_eq] at h1 ⊢
  have htri : |u j - a| ≤ |u j - v j| + |v j - a| := by
    calc
      |u j - a| = |(u j - v j) + (v j - a)| := by ring_nf
      _ ≤ |u j - v j| + |v j - a| := abs_add_le _ _
  exact lt_of_le_of_lt htri (by linarith)

private lemma sampledPairs_pair_code_bound {n : ℕ} (m : PointedMap n) (r : ℝ) (hr : 0 < r)
    (hn : 1 ≤ n) (F : ℝ →ᵇ ℝ) {Qn : ℕ} (hQn : 0 < Qn) {κ ε₁ : ℝ}
    (hκ : 0 ≤ κ) (hε₁ : 0 ≤ ε₁)
    (hclock : ∀ b ≤ n + 1,
      |(zeroCount m.treeCode.word b : ℝ) / (zeroCount m.treeCode.word (n + 1) : ℝ) -
        (b : ℝ) / ((n + 1 : ℕ) : ℝ)| ≤ κ)
    (hmod : ∀ u u' v v' : I, dist u u' ≤ (1 : ℝ) / (Qn : ℝ) →
      dist v v' ≤ (1 : ℝ) / (Qn : ℝ) →
      |F ((m.code r).2 (u, v)) - F ((m.code r).2 (u', v'))| ≤ ε₁) :
    |(∫ u : MapVertex m.raw, ∫ v : MapVertex m.raw,
        F (dist u v / √(2 * r)) ∂(uniformMapVertices m) ∂(uniformMapVertices m)) -
      sampledPairsPhiPair F (m.code r)| ≤
      4 * ‖F‖ / (zeroCount m.treeCode.word (n + 1) + 1 : ℝ) +
        4 * ε₁ + 2 * ‖F‖ * (Qn : ℝ) *
          (2 * κ + 2 / ((n + 1 : ℕ) : ℝ)) := by
  classical
  let M : ℕ := n + 1
  let Z : ℕ := zeroCount m.treeCode.word M
  have hMpos : 0 < M := by omega
  have hZpos : 0 < Z := by
    dsimp [Z]
    exact sampledPairs_zeroCount_pos m hn
  let h : I → I → ℝ := fun u v => F ((m.code r).2 (u, v))
  let sumTerm : ℝ := (Z : ℝ)⁻¹ * ((Z : ℝ)⁻¹ *
    ∑ i : {i : Fin M // m.treeCode.word i.1 = 0},
      ∑ j : {i : Fin M // m.treeCode.word i.1 = 0},
        h (sampledPairsGridPoint M i.1.1 hMpos (Nat.le_of_lt i.1.2))
          (sampledPairsGridPoint M j.1.1 hMpos (Nat.le_of_lt j.1.2)))
  let intTerm : ℝ := ∫ u : I, ∫ v : I, h u v ∂(volume : Measure I) ∂(volume : Measure I)
  let pairInt : ℝ := ∫ u : MapVertex m.raw, ∫ v : MapVertex m.raw,
        F (dist u v / √(2 * r)) ∂(uniformMapVertices m) ∂(uniformMapVertices m)
  have hraw := sampledPairs_pairRaw_bound m r hr F hn
  have hraw' : |pairInt - sumTerm| ≤ 4 * ‖F‖ / ((Z : ℝ) + 1) := by
    simpa [M, Z, pairInt, sumTerm, h] using hraw
  have hcont : Continuous (Function.uncurry h) := by
    convert (F.continuous.comp (m.code r).2.continuous) using 1
    ext q
    rfl
  have hhB : ∀ u v : I, |h u v| ≤ ‖F‖ := fun u v => by
    simpa [h, Real.norm_eq_abs] using F.norm_coe_le_norm ((m.code r).2 (u, v))
  have hleaf : |sumTerm - intTerm| ≤
      4 * ε₁ + 2 * ‖F‖ * (Qn : ℝ) * (2 * κ + 2 / (M : ℝ)) := by
    have hleaf0 := sampledPairs_leaf_avg_two_bound hMpos hQn m.treeCode.word hκ hε₁
      (by simpa [M] using hclock) hZpos hcont hhB (by simpa [M] using hmod)
    simpa [sumTerm, intTerm, M, Z, h] using hleaf0
  have hPhi : sampledPairsPhiPair F (m.code r) = intTerm := by
    simpa [intTerm, h] using sampledPairs_PhiPair_eq_iterated F (m.code r)
  have hcombine : |pairInt - sampledPairsPhiPair F (m.code r)| ≤
      4 * ‖F‖ / ((Z : ℝ) + 1) + 4 * ε₁ +
        2 * ‖F‖ * (Qn : ℝ) * (2 * κ + 2 / (M : ℝ)) := by
    rw [hPhi]
    have htri : |pairInt - intTerm| ≤ |pairInt - sumTerm| + |sumTerm - intTerm| := by
      calc
        |pairInt - intTerm| = |(pairInt - sumTerm) + (sumTerm - intTerm)| := by ring_nf
        _ ≤ |pairInt - sumTerm| + |sumTerm - intTerm| := abs_add_le _ _
    linarith
  simpa [pairInt, M, Z] using hcombine

private lemma sampledPairs_point_code_bound {n : ℕ} (m : PointedMap n) (r : ℝ) (hr : 0 < r)
    (hn : 1 ≤ n) (F : ℝ →ᵇ ℝ) {Qn : ℕ} (hQn : 0 < Qn) {κ ε₁ εshift : ℝ}
    (hκ : 0 ≤ κ) (hε₁ : 0 ≤ ε₁) (_hεshift : 0 ≤ εshift)
    (hclock : ∀ b ≤ n + 1,
      |(zeroCount m.treeCode.word b : ℝ) / (zeroCount m.treeCode.word (n + 1) : ℝ) -
        (b : ℝ) / ((n + 1 : ℕ) : ℝ)| ≤ κ)
    (hmod : ∀ u v : I, dist u v ≤ (1 : ℝ) / (Qn : ℝ) →
      |F (labelsAboveMin (m.code r).1.2 u + (√(2 * r))⁻¹) -
       F (labelsAboveMin (m.code r).1.2 v + (√(2 * r))⁻¹)| ≤ ε₁)
    (hshift : ∀ t : I,
      |F (labelsAboveMin (m.code r).1.2 t + (√(2 * r))⁻¹) -
       F (labelsAboveMin (m.code r).1.2 t)| ≤ εshift) :
    |(∫ u : MapVertex m.raw,
        F (dist u (⟨m.raw.point⟩ : MapVertex m.raw) / √(2 * r)) ∂(uniformMapVertices m)) -
      sampledPairsPhiPoint F (m.code r)| ≤
      2 * ‖F‖ / (zeroCount m.treeCode.word (n + 1) + 1 : ℝ) +
        2 * ε₁ + ‖F‖ * (Qn : ℝ) * (2 * κ + 2 / ((n + 1 : ℕ) : ℝ)) + εshift := by
  classical
  let M : ℕ := n + 1
  let Z : ℕ := zeroCount m.treeCode.word M
  let s : ℝ := (√(2 * r))⁻¹
  let z : C(I, ℝ) := labelsAboveMin (m.code r).1.2
  have hMpos : 0 < M := by omega
  have hZpos : 0 < Z := by
    dsimp [Z]
    exact sampledPairs_zeroCount_pos m hn
  let g : I → ℝ := fun t => F (z t + s)
  let g0 : I → ℝ := fun t => F (z t)
  let sumRaw : ℝ := (Z : ℝ)⁻¹ * ∑ i : {i : Fin M // m.treeCode.word i.1 = 0},
        F (m.pointDistCode r (sampledPairsGridPoint M i.1.1 hMpos (Nat.le_of_lt i.1.2)))
  let sumG : ℝ := (Z : ℝ)⁻¹ * ∑ i : {i : Fin M // m.treeCode.word i.1 = 0},
        g (sampledPairsGridPoint M i.1.1 hMpos (Nat.le_of_lt i.1.2))
  let intG : ℝ := ∫ t : I, g t ∂(volume : Measure I)
  let intG0 : ℝ := ∫ t : I, g0 t ∂(volume : Measure I)
  let pointInt : ℝ := ∫ u : MapVertex m.raw,
        F (dist u (⟨m.raw.point⟩ : MapVertex m.raw) / √(2 * r)) ∂(uniformMapVertices m)
  have hraw := sampledPairs_pointRaw_bound m r hr F hn
  have hraw' : |pointInt - sumRaw| ≤ 2 * ‖F‖ / ((Z : ℝ) + 1) := by
    simpa [M, Z, pointInt, sumRaw] using hraw
  have hsum_eq : sumRaw = sumG := by
    dsimp [sumRaw, sumG]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hp := congrArg (fun c : C(I, ℝ) =>
      c (sampledPairsGridPoint M i.1.1 hMpos (Nat.le_of_lt i.1.2)))
      (PointedMap.pointDistCode_eq m hr)
    change F (m.pointDistCode r (sampledPairsGridPoint M i.1.1 hMpos (Nat.le_of_lt i.1.2))) =
      F (z (sampledPairsGridPoint M i.1.1 hMpos (Nat.le_of_lt i.1.2)) + s)
    rw [hp]
    simp [z, s, one_div]
  have hgcont : Continuous g :=
    F.continuous.comp (z.continuous.add continuous_const)
  have hgB : ∀ t : I, |g t| ≤ ‖F‖ := fun t => by
    simpa [g, Real.norm_eq_abs] using F.norm_coe_le_norm (z t + s)
  have hmod_g : ∀ u v : I, dist u v ≤ (1 : ℝ) / (Qn : ℝ) → |g u - g v| ≤ ε₁ :=
    fun u v huv => by simpa [g, z, s] using hmod u v huv
  have hleaf : |sumG - intG| ≤
      2 * ε₁ + ‖F‖ * (Qn : ℝ) * (2 * κ + 2 / (M : ℝ)) := by
    have hleaf0 := sampledPairs_leaf_avg_one_bound hMpos hQn m.treeCode.word hκ hε₁
      (by simpa [M] using hclock) hZpos hgcont hgB (by simpa [M] using hmod_g)
    simpa [sumG, intG, M, Z] using hleaf0
  have hg0cont : Continuous g0 := F.continuous.comp z.continuous
  have hg0B : ∀ t : I, |g0 t| ≤ ‖F‖ := fun t => by
    simpa [g0, Real.norm_eq_abs] using F.norm_coe_le_norm (z t)
  have hshift_mod : ∀ t : I, |g t - g0 t| ≤ εshift := fun t => by
    simpa [g, g0, z, s] using hshift t
  have hshift_int : |intG - intG0| ≤ εshift :=
    sampledPairs_abs_integral_sub_le hgcont hg0cont hgB hg0B hshift_mod
  have hPhi : sampledPairsPhiPoint F (m.code r) = intG0 := by
    simp [sampledPairsPhiPoint, intG0, g0, z]
  have hcombine : |pointInt - sampledPairsPhiPoint F (m.code r)| ≤
      2 * ‖F‖ / ((Z : ℝ) + 1) + 2 * ε₁ +
        ‖F‖ * (Qn : ℝ) * (2 * κ + 2 / (M : ℝ)) + εshift := by
    rw [hsum_eq] at hraw'
    rw [hPhi]
    have htri1 : |pointInt - intG| ≤ |pointInt - sumG| + |sumG - intG| := by
      calc
        |pointInt - intG| = |(pointInt - sumG) + (sumG - intG)| := by ring_nf
        _ ≤ |pointInt - sumG| + |sumG - intG| := abs_add_le _ _
    have htri2 : |pointInt - intG0| ≤ |pointInt - intG| + |intG - intG0| := by
      calc
        |pointInt - intG0| = |(pointInt - intG) + (intG - intG0)| := by ring_nf
        _ ≤ |pointInt - intG| + |intG - intG0| := abs_add_le _ _
    linarith
  simpa [pointInt, M, Z] using hcombine


private lemma sampledPairs_pairIntegral_abs_le {n : ℕ} (m : PointedMap n) (r : ℝ)
    (F : ℝ →ᵇ ℝ) :
    |(∫ u : MapVertex m.raw, ∫ v : MapVertex m.raw,
        F (dist u v / √(2 * r)) ∂(uniformMapVertices m) ∂(uniformMapVertices m))| ≤ ‖F‖ := by
  classical
  have sampledPairsUnif : IsProbabilityMeasure (uniformMapVertices m) :=
    isProbabilityMeasure_uniformOfFinset_univ
  have hinner : ∀ u : MapVertex m.raw,
      |∫ v : MapVertex m.raw, F (dist u v / √(2 * r)) ∂(uniformMapVertices m)| ≤ ‖F‖ := by
    intro u
    have hb : ∀ᵐ v ∂(uniformMapVertices m),
        ‖F (dist u v / √(2 * r))‖ ≤ ‖F‖ :=
      Eventually.of_forall fun v => F.norm_coe_le_norm (dist u v / √(2 * r))
    have h := norm_integral_le_of_norm_le_const (μ := uniformMapVertices m) hb
    simpa [Measure.real_def, Real.norm_eq_abs] using h
  have hb : ∀ᵐ u ∂(uniformMapVertices m),
      ‖∫ v : MapVertex m.raw, F (dist u v / √(2 * r)) ∂(uniformMapVertices m)‖ ≤ ‖F‖ :=
    Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hinner u
  have h := norm_integral_le_of_norm_le_const (μ := uniformMapVertices m) hb
  simpa [Measure.real_def, Real.norm_eq_abs] using h

private lemma sampledPairs_pointIntegral_abs_le {n : ℕ} (m : PointedMap n) (r : ℝ)
    (F : ℝ →ᵇ ℝ) :
    |(∫ u : MapVertex m.raw,
        F (dist u (⟨m.raw.point⟩ : MapVertex m.raw) / √(2 * r)) ∂(uniformMapVertices m))| ≤
      ‖F‖ := by
  classical
  have sampledPairsUnif : IsProbabilityMeasure (uniformMapVertices m) :=
    isProbabilityMeasure_uniformOfFinset_univ
  have hb : ∀ᵐ u ∂(uniformMapVertices m),
      ‖F (dist u (⟨m.raw.point⟩ : MapVertex m.raw) / √(2 * r))‖ ≤ ‖F‖ :=
    Eventually.of_forall fun u =>
      F.norm_coe_le_norm (dist u (⟨m.raw.point⟩ : MapVertex m.raw) / √(2 * r))
  have h := norm_integral_le_of_norm_le_const (μ := uniformMapVertices m) hb
  simpa [Measure.real_def, Real.norm_eq_abs] using h

private lemma sampledPairs_pair_limit (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {φ : ℕ → ℕ} {Λ : ProbabilityMeasure MapCode} (hΛ : IsJointMapLimit μ r φ Λ)
    (F : ℝ →ᵇ ℝ) :
    Tendsto (fun j => ∫ x, F x ∂finiteMapPairLaw (μ (φ j)) (r (φ j))) atTop
      (𝓝 (∫ p : MapCode × (I × I), F (p.1.2 p.2)
        ∂((Λ : Measure MapCode).prod ((volume : Measure I).prod (volume : Measure I))))) := by
  classical
  let Φ : MapCode →ᵇ ℝ := sampledPairsPhiPairBCF F
  have hΦ_coe : ∀ p : MapCode, Φ p = sampledPairsPhiPair F p := fun p => rfl
  have hcode : Tendsto (fun j => mapCodeLaw (μ (φ j)) (r (φ j))) atTop (𝓝 Λ) := hΛ.2
  have hweak : Tendsto (fun j => ∫ p, Φ p ∂(mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode))
      atTop (𝓝 (∫ p, Φ p ∂(Λ : Measure MapCode))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hcode) Φ
  have hlimit : (∫ p, Φ p ∂(Λ : Measure MapCode)) =
      ∫ p : MapCode × (I × I), F (p.1.2 p.2)
        ∂((Λ : Measure MapCode).prod ((volume : Measure I).prod (volume : Measure I))) := by
    simpa only [hΦ_coe] using sampledPairs_integral_prod_target_pair Λ F
  have hclose : ∀ ε > 0, ∀ᶠ j in atTop,
      |(∫ x, F x ∂finiteMapPairLaw (μ (φ j)) (r (φ j))) -
        (∫ p, Φ p ∂(mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode))| < ε := by
    intro ε hε
    let εF : ℝ := ε / 64
    let ηB : ℝ := ε / (256 * (‖F‖ + 1))
    have hεF : 0 < εF := by
      dsimp [εF]
      positivity
    have hηB : 0 < ηB := by
      dsimp [ηB]
      have hden : (0 : ℝ) < 256 * (‖F‖ + 1) := by positivity
      exact div_pos hε hden
    obtain ⟨δ, hδ, hδevent⟩ := sampledPairs_good_modulus_pair μ hcode F hεF hηB
    obtain ⟨Qn, hQnpos, hQinv⟩ := sampledPairs_exists_one_div_nat_lt hδ
    let κ : ℝ := ε / (128 * (‖F‖ + 1) * ((Qn : ℝ) + 1))
    have hκpos : 0 < κ := by
      dsimp [κ]
      have hden : (0 : ℝ) < 128 * (‖F‖ + 1) * ((Qn : ℝ) + 1) := by positivity
      exact div_pos hε hden
    have hκnonneg : 0 ≤ κ := le_of_lt hκpos
    obtain ⟨K0, hK0⟩ := exists_nat_gt (64 * ‖F‖ / ε)
    have hclock_event := sampledPairs_clock_bad_measure hT hX hint hQ hN hμ hr hr' hB hΛ
      (K := K0) hκpos hηB
    have hMbig := sampledPairs_eventually_two_div_le hN hΛ.1 hκpos
    have hη_real : 2 * ‖F‖ * (2 * ηB) ≤ ε / 16 := by
      have hBnonneg : 0 ≤ ‖F‖ := norm_nonneg F
      have hdenpos : (0 : ℝ) < 256 * (‖F‖ + 1) := by positivity
      have hη_eq : ηB * (256 * (‖F‖ + 1)) = ε := by
        dsimp [ηB]
        field_simp [ne_of_gt hdenpos]
      have h1 : 64 * ‖F‖ * ηB ≤ ε := by
        have hle : 64 * ‖F‖ * ηB ≤ 256 * (‖F‖ + 1) * ηB := by
          nlinarith [hBnonneg, hηB]
        have heq : 256 * (‖F‖ + 1) * ηB = ε := by
          rw [mul_comm (256 * (‖F‖ + 1)) ηB]
          exact hη_eq
        linarith
      have h2 : 4 * ‖F‖ * ηB ≤ ε / 16 := by nlinarith [h1]
      have hring : 2 * ‖F‖ * (2 * ηB) = 4 * ‖F‖ * ηB := by ring
      linarith
    have hη_union : ENNReal.ofReal ηB + ENNReal.ofReal ηB = ENNReal.ofReal (2 * ηB) := by
      rw [← ENNReal.ofReal_add (le_of_lt hηB) (le_of_lt hηB)]
      congr 1
      ring
    filter_upwards [hδevent, hclock_event, hMbig] with j hmodj hclkj hMbigj
    let a : PointedMap (N (φ j)) → ℝ := fun m =>
      ∫ u : MapVertex m.raw, ∫ v : MapVertex m.raw,
        F (dist u v / √(2 * r (φ j))) ∂(uniformMapVertices m) ∂(uniformMapVertices m)
    let b : PointedMap (N (φ j)) → ℝ := fun m => sampledPairsPhiPair F (m.code (r (φ j)))
    let ClockBad : Set (PointedMap (N (φ j))) :=
      {m : PointedMap (N (φ j)) |
        zeroCount m.treeCode.word (N (φ j) + 1) ≤ K0 ∨
          ∃ b ≤ N (φ j) + 1, κ < |(zeroCount m.treeCode.word b : ℝ) /
            (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ) -
              (b : ℝ) / ((N (φ j) + 1 : ℕ) : ℝ)|}
    let ModBad : Set MapCode := {p : MapCode | ∃ u v : I × I, dist u v < δ ∧
      εF < |F (p.2 u) - F (p.2 v)|}
    let Bad : Set (PointedMap (N (φ j))) := ClockBad ∪
      (fun m : PointedMap (N (φ j)) => m.code (r (φ j))) ⁻¹' ModBad
    have hclkj' : (μ (φ j)) ClockBad ≤ ENNReal.ofReal ηB := hclkj
    have hmodj' : (mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode) ModBad ≤
        ENNReal.ofReal ηB := hmodj
    have hModMeas : MeasurableSet ModBad := by
      dsimp [ModBad]
      exact sampledPairs_measurable_badModPair F
    have hpre : (μ (φ j)) ((fun m : PointedMap (N (φ j)) => m.code (r (φ j))) ⁻¹' ModBad) =
        (mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode) ModBad :=
      sampledPairs_measure_preimage_code (μ (φ j)) (r (φ j)) hModMeas
    have hBad : (μ (φ j)) Bad ≤ ENNReal.ofReal (2 * ηB) := by
      have hModMap : (μ (φ j))
          ((fun m : PointedMap (N (φ j)) => m.code (r (φ j))) ⁻¹' ModBad) ≤
          ENNReal.ofReal ηB := by
        rw [hpre]
        exact hmodj'
      calc
        (μ (φ j)) Bad ≤ (μ (φ j)) ClockBad +
            (μ (φ j)) ((fun m : PointedMap (N (φ j)) => m.code (r (φ j))) ⁻¹' ModBad) :=
          measure_union_le _ _
        _ ≤ ENNReal.ofReal ηB + ENNReal.ofReal ηB := add_le_add hclkj' hModMap
        _ = ENNReal.ofReal (2 * ηB) := hη_union
    have ha : ∀ m : PointedMap (N (φ j)), |a m| ≤ ‖F‖ := fun m =>
      sampledPairs_pairIntegral_abs_le m (r (φ j)) F
    have hb : ∀ m : PointedMap (N (φ j)), |b m| ≤ ‖F‖ := fun m => by
      dsimp [b]
      simpa [Real.norm_eq_abs] using sampledPairs_PhiPair_norm_le F (m.code (r (φ j)))
    have hclose_good : ∀ m ∈ Badᶜ, |a m - b m| ≤ ε / 4 := by
      intro m hm
      have hmClock : m ∉ ClockBad := fun h => hm (Or.inl h)
      have hmMod : (fun m : PointedMap (N (φ j)) => m.code (r (φ j))) m ∉ ModBad :=
        fun h => hm (Or.inr h)
      have hgoodclock := sampledPairs_clock_good_of_not_bad m hmClock
      have hmod_pair : ∀ u u' v v' : I, dist u u' ≤ (1 : ℝ) / (Qn : ℝ) →
          dist v v' ≤ (1 : ℝ) / (Qn : ℝ) →
          |F ((m.code (r (φ j))).2 (u, v)) - F ((m.code (r (φ j))).2 (u', v'))| ≤ εF := by
        intro u u' v v' huu hvv
        have hdist : dist ((u, v) : I × I) ((u', v') : I × I) < δ := by
          rw [Prod.dist_eq]
          exact lt_of_le_of_lt (max_le huu hvv) hQinv
        simpa using sampledPairs_mod_pair_of_not_bad F (p := m.code (r (φ j))) hmMod hdist
      have hbound := sampledPairs_pair_code_bound m (r (φ j)) (hr (φ j))
        (sampledPairs_one_le_pointedMap (μ (φ j))) F hQnpos hκnonneg (le_of_lt hεF)
        hgoodclock.2 hmod_pair
      have hZbound : 4 * ‖F‖ / (zeroCount m.treeCode.word (N (φ j) + 1) + 1 : ℝ) ≤ ε / 16 := by
        have hZK : (K0 : ℝ) < (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ) := by
          exact_mod_cast hgoodclock.1
        have hZgt : (64 * ‖F‖ / ε) < (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ) :=
          lt_trans hK0 hZK
        have hZposR : (0 : ℝ) < (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ) + 1 := by
          have hnonneg : (0 : ℝ) ≤ 64 * ‖F‖ / ε := by positivity
          nlinarith
        rw [div_le_iff₀ hZposR]
        have hmul : 64 * ‖F‖ < ε * (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ) := by
          have := (div_lt_iff₀ hε).mp hZgt
          linarith [mul_comm ε (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ)]
        nlinarith
      have hκbound : 2 * ‖F‖ * (Qn : ℝ) *
          (2 * κ + 2 / ((N (φ j) + 1 : ℕ) : ℝ)) ≤ ε / 16 := by
        have hclock_extra : 2 * κ + 2 / ((N (φ j) + 1 : ℕ) : ℝ) ≤ 3 * κ := by
          linarith
        have hprod_nonneg : 0 ≤ 2 * ‖F‖ * (Qn : ℝ) := by positivity
        calc
          2 * ‖F‖ * (Qn : ℝ) * (2 * κ + 2 / ((N (φ j) + 1 : ℕ) : ℝ))
              ≤ 2 * ‖F‖ * (Qn : ℝ) * (3 * κ) :=
                mul_le_mul_of_nonneg_left hclock_extra hprod_nonneg
          _ = 6 * ‖F‖ * (Qn : ℝ) * κ := by ring
          _ ≤ ε / 16 := by
            have hdenpos : (0 : ℝ) < 128 * (‖F‖ + 1) * ((Qn : ℝ) + 1) := by positivity
            have hκ_eq : κ * (128 * (‖F‖ + 1) * ((Qn : ℝ) + 1)) = ε := by
              dsimp [κ]
              field_simp [ne_of_gt hdenpos]
            have hBnonneg : 0 ≤ ‖F‖ := norm_nonneg F
            have hQnonneg : (0 : ℝ) ≤ (Qn : ℝ) := Nat.cast_nonneg Qn
            have hcmp : 96 * ‖F‖ * (Qn : ℝ) ≤
                128 * (‖F‖ + 1) * ((Qn : ℝ) + 1) := by nlinarith
            have hle : 96 * ‖F‖ * (Qn : ℝ) * κ ≤
                (128 * (‖F‖ + 1) * ((Qn : ℝ) + 1)) * κ :=
              mul_le_mul_of_nonneg_right hcmp (le_of_lt hκpos)
            have heq : (128 * (‖F‖ + 1) * ((Qn : ℝ) + 1)) * κ = ε := by
              rw [mul_comm]
              exact hκ_eq
            have h96 : 96 * ‖F‖ * (Qn : ℝ) * κ ≤ ε := by linarith
            nlinarith
      dsimp [a, b]
      have h4eps : 4 * εF = ε / 16 := by dsimp [εF]; ring
      linarith
    have hfinite := sampledPairs_fintype_abs_sum_sub_le (μ (φ j))
      (B := Bad) (a := a) (b := b) (M := ‖F‖) (ε := ε / 4) (η := 2 * ηB)
      (norm_nonneg F) (by linarith) (by linarith)
      hBad ha hb hclose_good
    have hA : (∫ x, F x ∂finiteMapPairLaw (μ (φ j)) (r (φ j))) =
        ∑ m : PointedMap (N (φ j)), (μ (φ j)).real {m} * a m := by
      simpa [a] using sampledPairs_pairLaw_eq_sum (μ (φ j)) (r (φ j)) F
    have hB : (∫ p, Φ p ∂(mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode)) =
        ∑ m : PointedMap (N (φ j)), (μ (φ j)).real {m} * b m := by
      simpa only [hΦ_coe, b] using
        sampledPairs_integral_mapCodeLaw_eq_sum (μ (φ j)) (r (φ j)) Φ
    rw [hA, hB]
    linarith
  have hA_tendsto : Tendsto (fun j => ∫ x, F x ∂finiteMapPairLaw (μ (φ j)) (r (φ j)))
      atTop (𝓝 (∫ p, Φ p ∂(Λ : Measure MapCode))) :=
    sampledPairs_tendsto_of_tendsto_and_eventually_abs_sub_lt hweak hclose
  simpa [hlimit] using hA_tendsto


private lemma sampledPairs_point_limit (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {φ : ℕ → ℕ} {Λ : ProbabilityMeasure MapCode} (hΛ : IsJointMapLimit μ r φ Λ)
    (F : ℝ →ᵇ ℝ) :
    Tendsto (fun j => ∫ x, F x ∂finiteMapPointLaw (μ (φ j)) (r (φ j))) atTop
      (𝓝 (∫ p : MapCode × I, F (labelsAboveMin p.1.1.2 p.2)
        ∂((Λ : Measure MapCode).prod (volume : Measure I)))) := by
  classical
  let Φ : MapCode →ᵇ ℝ := sampledPairsPhiPointBCF F
  have hΦ_coe : ∀ p : MapCode, Φ p = sampledPairsPhiPoint F p := fun p => rfl
  have hcode : Tendsto (fun j => mapCodeLaw (μ (φ j)) (r (φ j))) atTop (𝓝 Λ) := hΛ.2
  have hweak : Tendsto (fun j => ∫ p, Φ p ∂(mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode))
      atTop (𝓝 (∫ p, Φ p ∂(Λ : Measure MapCode))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hcode) Φ
  have hlimit : (∫ p, Φ p ∂(Λ : Measure MapCode)) =
      ∫ p : MapCode × I, F (labelsAboveMin p.1.1.2 p.2)
        ∂((Λ : Measure MapCode).prod (volume : Measure I)) := by
    simpa only [hΦ_coe] using sampledPairs_integral_prod_target_point Λ F
  have hclose : ∀ ε > 0, ∀ᶠ j in atTop,
      |(∫ x, F x ∂finiteMapPointLaw (μ (φ j)) (r (φ j))) -
        (∫ p, Φ p ∂(mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode))| < ε := by
    intro ε hε
    let εF : ℝ := ε / 64
    let εshift : ℝ := ε / 32
    let ηB : ℝ := ε / (256 * (‖F‖ + 1))
    have hεF : 0 < εF := by dsimp [εF]; positivity
    have hεshift : 0 < εshift := by dsimp [εshift]; positivity
    have hηB : 0 < ηB := by
      dsimp [ηB]
      have hden : (0 : ℝ) < 256 * (‖F‖ + 1) := by positivity
      exact div_pos hε hden
    have hr_top : Tendsto (fun j => r (φ j)) atTop atTop :=
      hr'.comp hΛ.1.tendsto_atTop
    obtain ⟨δ, hδ, hδevent⟩ :=
      sampledPairs_good_modulus_point μ hcode hr_top F hεF hηB
    obtain ⟨Qn, hQnpos, hQinv⟩ := sampledPairs_exists_one_div_nat_lt hδ
    let κ : ℝ := ε / (128 * (‖F‖ + 1) * ((Qn : ℝ) + 1))
    have hκpos : 0 < κ := by
      dsimp [κ]
      have hden : (0 : ℝ) < 128 * (‖F‖ + 1) * ((Qn : ℝ) + 1) := by positivity
      exact div_pos hε hden
    have hκnonneg : 0 ≤ κ := le_of_lt hκpos
    obtain ⟨K0, hK0⟩ := exists_nat_gt (64 * ‖F‖ / ε)
    have hclock_event := sampledPairs_clock_bad_measure hT hX hint hQ hN hμ hr hr' hB hΛ
      (K := K0) hκpos hηB
    have hMbig := sampledPairs_eventually_two_div_le hN hΛ.1 hκpos
    obtain ⟨K, hK, hKm⟩ := sampledPairs_exists_compact_mapCodeLaw μ hcode hηB
    obtain ⟨Rlab, hRlab_nonneg, hRlab⟩ := sampledPairs_compact_labelsAboveMin_bound hK
    let Rbig : ℝ := Rlab + 1
    obtain ⟨δS, hδS, hFmodS⟩ := sampledPairs_F_uniform_on_Icc F Rbig hεshift
    have hr2 : Tendsto (fun j => 2 * r (φ j)) atTop atTop :=
      hr_top.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    have hsqrt : Tendsto (fun j => √(2 * r (φ j))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hr2
    have hcinv : Tendsto (fun j => (√(2 * r (φ j)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    obtain ⟨Js, hJs⟩ := Metric.tendsto_atTop.mp hcinv (min 1 δS) (lt_min zero_lt_one hδS)
    have hη_real : 2 * ‖F‖ * (3 * ηB) ≤ ε / 16 := by
      have hBnonneg : 0 ≤ ‖F‖ := norm_nonneg F
      have hdenpos : (0 : ℝ) < 256 * (‖F‖ + 1) := by positivity
      have hη_eq : ηB * (256 * (‖F‖ + 1)) = ε := by
        dsimp [ηB]
        field_simp [ne_of_gt hdenpos]
      have h1 : 256 * ‖F‖ * ηB ≤ ε := by
        have hle : 256 * ‖F‖ * ηB ≤ 256 * (‖F‖ + 1) * ηB := by
          nlinarith [hBnonneg, hηB]
        have heq : 256 * (‖F‖ + 1) * ηB = ε := by
          rw [mul_comm (256 * (‖F‖ + 1)) ηB]
          exact hη_eq
        linarith
      have hring : 2 * ‖F‖ * (3 * ηB) = 6 * ‖F‖ * ηB := by ring
      have h2 : 6 * ‖F‖ * ηB ≤ ε / 16 := by nlinarith [h1]
      linarith
    have hη_union : ENNReal.ofReal ηB +
        (ENNReal.ofReal ηB + ENNReal.ofReal ηB) = ENNReal.ofReal (3 * ηB) := by
      have h2 : ENNReal.ofReal ηB + ENNReal.ofReal ηB = ENNReal.ofReal (2 * ηB) := by
        rw [← ENNReal.ofReal_add (le_of_lt hηB) (le_of_lt hηB)]
        congr 1
        ring
      rw [show ENNReal.ofReal ηB + (ENNReal.ofReal ηB + ENNReal.ofReal ηB) =
        ENNReal.ofReal ηB + ENNReal.ofReal (2 * ηB) by rw [h2]]
      rw [← ENNReal.ofReal_add (le_of_lt hηB) (by positivity)]
      congr 1
      ring
    filter_upwards [hδevent, hclock_event, hMbig, eventually_ge_atTop Js] with j hmodj hclkj hMbigj hJsj
    let s : ℝ := (√(2 * r (φ j)))⁻¹
    let a : PointedMap (N (φ j)) → ℝ := fun m =>
      ∫ u : MapVertex m.raw,
        F (dist u (⟨m.raw.point⟩ : MapVertex m.raw) / √(2 * r (φ j))) ∂(uniformMapVertices m)
    let b : PointedMap (N (φ j)) → ℝ := fun m => sampledPairsPhiPoint F (m.code (r (φ j)))
    let ClockBad : Set (PointedMap (N (φ j))) :=
      {m : PointedMap (N (φ j)) |
        zeroCount m.treeCode.word (N (φ j) + 1) ≤ K0 ∨
          ∃ b ≤ N (φ j) + 1, κ < |(zeroCount m.treeCode.word b : ℝ) /
            (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ) -
              (b : ℝ) / ((N (φ j) + 1 : ℕ) : ℝ)|}
    let ModBad : Set MapCode := {p : MapCode | ∃ u v : I, dist u v < δ ∧
      εF < |F (labelsAboveMin p.1.2 u + s) - F (labelsAboveMin p.1.2 v + s)|}
    let Bad : Set (PointedMap (N (φ j))) := ClockBad ∪
      ((fun m : PointedMap (N (φ j)) => m.code (r (φ j))) ⁻¹' ModBad ∪
        (fun m : PointedMap (N (φ j)) => m.code (r (φ j))) ⁻¹' Kᶜ)
    have hclkj' : (μ (φ j)) ClockBad ≤ ENNReal.ofReal ηB := hclkj
    have hmodj' : (mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode) ModBad ≤
        ENNReal.ofReal ηB := hmodj
    have hModMeas : MeasurableSet ModBad := by
      dsimp [ModBad, s]
      exact sampledPairs_measurable_badModPoint F _ δ εF
    have hKcMeas : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
    have hModMap : (μ (φ j))
        ((fun m : PointedMap (N (φ j)) => m.code (r (φ j))) ⁻¹' ModBad) ≤
        ENNReal.ofReal ηB := by
      rw [sampledPairs_measure_preimage_code (μ (φ j)) (r (φ j)) hModMeas]
      exact hmodj'
    have hKcMap : (μ (φ j))
        ((fun m : PointedMap (N (φ j)) => m.code (r (φ j))) ⁻¹' Kᶜ) ≤
        ENNReal.ofReal ηB := by
      rw [sampledPairs_measure_preimage_code (μ (φ j)) (r (φ j)) hKcMeas]
      exact hKm j
    have hBad : (μ (φ j)) Bad ≤ ENNReal.ofReal (3 * ηB) := by
      have hInner : (μ (φ j))
          ((fun m : PointedMap (N (φ j)) => m.code (r (φ j))) ⁻¹' ModBad ∪
            (fun m : PointedMap (N (φ j)) => m.code (r (φ j))) ⁻¹' Kᶜ) ≤
          ENNReal.ofReal ηB + ENNReal.ofReal ηB :=
        (measure_union_le _ _).trans (add_le_add hModMap hKcMap)
      calc
        (μ (φ j)) Bad ≤ (μ (φ j)) ClockBad +
            (μ (φ j)) ((fun m : PointedMap (N (φ j)) => m.code (r (φ j))) ⁻¹' ModBad ∪
              (fun m : PointedMap (N (φ j)) => m.code (r (φ j))) ⁻¹' Kᶜ) :=
          measure_union_le _ _
        _ ≤ ENNReal.ofReal ηB + (ENNReal.ofReal ηB + ENNReal.ofReal ηB) :=
          add_le_add hclkj' hInner
        _ = ENNReal.ofReal (3 * ηB) := hη_union
    have ha : ∀ m : PointedMap (N (φ j)), |a m| ≤ ‖F‖ := fun m =>
      sampledPairs_pointIntegral_abs_le m (r (φ j)) F
    have hb : ∀ m : PointedMap (N (φ j)), |b m| ≤ ‖F‖ := fun m => by
      dsimp [b]
      simpa [Real.norm_eq_abs] using sampledPairs_PhiPoint_norm_le F (m.code (r (φ j)))
    have hclose_good : ∀ m ∈ Badᶜ, |a m - b m| ≤ ε / 4 := by
      intro m hm
      have hmClock : m ∉ ClockBad := fun h => hm (Or.inl h)
      have hmMod : m.code (r (φ j)) ∉ ModBad := fun h => hm (Or.inr (Or.inl h))
      have hmK : m.code (r (φ j)) ∈ K := by
        by_contra hKc
        exact hm (Or.inr (Or.inr hKc))
      have hgoodclock := sampledPairs_clock_good_of_not_bad m hmClock
      have hmod_point : ∀ u v : I, dist u v ≤ (1 : ℝ) / (Qn : ℝ) →
          |F (labelsAboveMin (m.code (r (φ j))).1.2 u + (√(2 * r (φ j)))⁻¹) -
            F (labelsAboveMin (m.code (r (φ j))).1.2 v + (√(2 * r (φ j)))⁻¹)| ≤ εF := by
        intro u v huv
        exact sampledPairs_mod_point_of_not_bad F (s := (√(2 * r (φ j)))⁻¹) hmMod
          (lt_of_le_of_lt huv hQinv)
      have hshift : ∀ t : I,
          |F (labelsAboveMin (m.code (r (φ j))).1.2 t + (√(2 * r (φ j)))⁻¹) -
            F (labelsAboveMin (m.code (r (φ j))).1.2 t)| ≤ εshift := by
        intro t
        have hs_dist : dist s 0 < min 1 δS := hJs j hJsj
        have hs1 : |s| < 1 := by
          have hlt := lt_of_lt_of_le hs_dist (min_le_left 1 δS)
          simpa [Real.dist_eq, s] using hlt
        have hsδ : |s| ≤ δS := by
          have hlt := lt_of_lt_of_le hs_dist (min_le_right 1 δS)
          exact le_of_lt (by simpa [Real.dist_eq, s] using hlt)
        have hlab := hRlab (m.code (r (φ j))) hmK t
        have harg1 : labelsAboveMin (m.code (r (φ j))).1.2 t + s ∈ Set.Icc (-Rbig) Rbig := by
          have h1 := abs_le.mp hlab
          have h2 := abs_lt.mp hs1
          constructor <;> dsimp [Rbig, s] at * <;> linarith
        have harg0 : labelsAboveMin (m.code (r (φ j))).1.2 t ∈ Set.Icc (-Rbig) Rbig := by
          have h1 := abs_le.mp hlab
          constructor <;> dsimp [Rbig] <;> linarith
        have hdiff : |(labelsAboveMin (m.code (r (φ j))).1.2 t + s) -
            labelsAboveMin (m.code (r (φ j))).1.2 t| ≤ δS := by
          have hsub : (labelsAboveMin (m.code (r (φ j))).1.2 t + s) -
              labelsAboveMin (m.code (r (φ j))).1.2 t = s := by ring
          rw [hsub]
          exact hsδ
        simpa [s] using hFmodS _ _ harg1 harg0 hdiff
      have hbound := sampledPairs_point_code_bound m (r (φ j)) (hr (φ j))
        (sampledPairs_one_le_pointedMap (μ (φ j))) F hQnpos hκnonneg (le_of_lt hεF)
        (le_of_lt hεshift) hgoodclock.2 hmod_point hshift
      have hZbound : 2 * ‖F‖ / (zeroCount m.treeCode.word (N (φ j) + 1) + 1 : ℝ) ≤ ε / 32 := by
        have hZK : (K0 : ℝ) < (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ) := by
          exact_mod_cast hgoodclock.1
        have hZgt : (64 * ‖F‖ / ε) < (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ) :=
          lt_trans hK0 hZK
        have hZposR : (0 : ℝ) < (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ) + 1 := by
          have hnonneg : (0 : ℝ) ≤ 64 * ‖F‖ / ε := by positivity
          nlinarith
        rw [div_le_iff₀ hZposR]
        have hmul : 64 * ‖F‖ < ε * (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ) := by
          have := (div_lt_iff₀ hε).mp hZgt
          linarith [mul_comm ε (zeroCount m.treeCode.word (N (φ j) + 1) : ℝ)]
        nlinarith
      have hκbound : ‖F‖ * (Qn : ℝ) *
          (2 * κ + 2 / ((N (φ j) + 1 : ℕ) : ℝ)) ≤ ε / 16 := by
        have hclock_extra : 2 * κ + 2 / ((N (φ j) + 1 : ℕ) : ℝ) ≤ 3 * κ := by
          linarith
        have hprod_nonneg : 0 ≤ ‖F‖ * (Qn : ℝ) := by positivity
        calc
          ‖F‖ * (Qn : ℝ) * (2 * κ + 2 / ((N (φ j) + 1 : ℕ) : ℝ))
              ≤ ‖F‖ * (Qn : ℝ) * (3 * κ) :=
                mul_le_mul_of_nonneg_left hclock_extra hprod_nonneg
          _ = 3 * ‖F‖ * (Qn : ℝ) * κ := by ring
          _ ≤ ε / 16 := by
            have hdenpos : (0 : ℝ) < 128 * (‖F‖ + 1) * ((Qn : ℝ) + 1) := by positivity
            have hκ_eq : κ * (128 * (‖F‖ + 1) * ((Qn : ℝ) + 1)) = ε := by
              dsimp [κ]
              field_simp [ne_of_gt hdenpos]
            have hBnonneg : 0 ≤ ‖F‖ := norm_nonneg F
            have hQnonneg : (0 : ℝ) ≤ (Qn : ℝ) := Nat.cast_nonneg Qn
            have hcmp : 48 * ‖F‖ * (Qn : ℝ) ≤
                128 * (‖F‖ + 1) * ((Qn : ℝ) + 1) := by nlinarith
            have hle : 48 * ‖F‖ * (Qn : ℝ) * κ ≤
                (128 * (‖F‖ + 1) * ((Qn : ℝ) + 1)) * κ :=
              mul_le_mul_of_nonneg_right hcmp (le_of_lt hκpos)
            have heq : (128 * (‖F‖ + 1) * ((Qn : ℝ) + 1)) * κ = ε := by
              rw [mul_comm]
              exact hκ_eq
            have h48 : 48 * ‖F‖ * (Qn : ℝ) * κ ≤ ε := by linarith
            nlinarith
      have h2eps : 2 * εF = ε / 32 := by dsimp [εF]; ring
      have hshift_eq : εshift = ε / 32 := rfl
      dsimp [a, b]
      linarith
    have hfinite := sampledPairs_fintype_abs_sum_sub_le (μ (φ j))
      (B := Bad) (a := a) (b := b) (M := ‖F‖) (ε := ε / 4) (η := 3 * ηB)
      (norm_nonneg F) (by linarith) (by linarith)
      hBad ha hb hclose_good
    have hA : (∫ x, F x ∂finiteMapPointLaw (μ (φ j)) (r (φ j))) =
        ∑ m : PointedMap (N (φ j)), (μ (φ j)).real {m} * a m := by
      simpa [a] using sampledPairs_pointLaw_eq_sum (μ (φ j)) (r (φ j)) F
    have hB : (∫ p, Φ p ∂(mapCodeLaw (μ (φ j)) (r (φ j)) : Measure MapCode)) =
        ∑ m : PointedMap (N (φ j)), (μ (φ j)).real {m} * b m := by
      simpa only [hΦ_coe, b] using
        sampledPairs_integral_mapCodeLaw_eq_sum (μ (φ j)) (r (φ j)) Φ
    rw [hA, hB]
    linarith
  have hA_tendsto : Tendsto (fun j => ∫ x, F x ∂finiteMapPointLaw (μ (φ j)) (r (φ j)))
      atTop (𝓝 (∫ p, Φ p ∂(Λ : Measure MapCode))) :=
    sampledPairs_tendsto_of_tendsto_and_eventually_abs_sub_lt hweak hclose
  simpa [hlimit] using hA_tendsto

/-- Along a joint limit, the two finite laws converge to the laws of the limiting distance at two
independent uniform times and of the limiting radial distance at a uniform time. -/
theorem finiteMapLaws_tendsto (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {φ : ℕ → ℕ} {Λ : ProbabilityMeasure MapCode} (hΛ : IsJointMapLimit μ r φ Λ) :
    (∀ F : ℝ →ᵇ ℝ,
      Tendsto (fun j => ∫ x, F x ∂finiteMapPairLaw (μ (φ j)) (r (φ j))) atTop
        (𝓝 (∫ p : MapCode × (I × I), F (p.1.2 p.2)
          ∂((Λ : Measure MapCode).prod ((volume : Measure I).prod volume))))) ∧
    (∀ F : ℝ →ᵇ ℝ,
      Tendsto (fun j => ∫ x, F x ∂finiteMapPointLaw (μ (φ j)) (r (φ j))) atTop
        (𝓝 (∫ p : MapCode × I, F (labelsAboveMin p.1.1.2 p.2)
          ∂((Λ : Measure MapCode).prod (volume : Measure I))))) := by
  constructor
  · intro F
    exact sampledPairs_pair_limit hT hX hint hQ hN hμ hr hr' hB hΛ F
  · intro F
    exact sampledPairs_point_limit hT hX hint hQ hN hμ hr hr' hB hΛ F

end DiscreteMaps

end LevyMaps
