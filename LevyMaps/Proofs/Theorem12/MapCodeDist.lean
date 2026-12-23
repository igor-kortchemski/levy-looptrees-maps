module

public import LevyMaps.Statements.MapCode
public import LevyMaps.Proofs.Theorem12.CornerDist
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxReconstruction
import all BGW.RandomMaps.LabelledMobileAuxGeometry
import all BGW.RandomMaps.LabelledMobile
import all LevyMaps.Statements.MapDefinitions
import all LevyMaps.Proofs.Theorem12.MapCorners
import all LevyMaps.Proofs.Theorem12.CornerDist

/-!
# The distances of a map between the vertices listed by its tree
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.PlaneTree BGW.Skorokhod BGW.MetricMeasure BGW.RandomMaps
open scoped NNReal ENNReal unitInterval Classical


private lemma PointedMap.ofRaw_raw {n : ℕ} (m : PointedMap n) :
    OrientedRootedPointedBipartiteMap.ofRaw m.raw = m :=
  Classical.choose_spec (OrientedRootedPointedBipartiteMap.ofRaw_surjective m)

private lemma rawIso_sourceDart {m : ℕ} {R S : RawOrientedPointedMap m}
    (p : Equiv.Perm (Fin (2 * m)))
    (hα : ∀ d, p (R.rotation.edge d) = S.rotation.edge (p d))
    (hσ : ∀ d, p (R.rotation.vertex d) = S.rotation.vertex (p d))
    (hr : p R.rootDart = S.rootDart)
    (hp : orbitMap p hσ R.point = S.point)
    (i : Fin m) : p (bdgjsSourceDart R i) = bdgjsSourceDart S i := by
  have he : (rawMobileData R).contourDarts.map p = (rawMobileData S).contourDarts := by
    have hc := (rawMobileDataAux_iso p hα hσ hp m true true (rawRootSource R)).2
    rw [rawRootSource_iso p hα hσ hr hp] at hc
    exact hc
  have h := congrArg (fun ds : List (Fin (2 * m)) => ds[2 * i.1]?) he
  rw [List.getElem?_map, List.getElem?_eq_getElem (rawContourDart_bound R i),
    List.getElem?_eq_getElem (rawContourDart_bound S i)] at h
  exact Option.some.inj h

/-- The distances do not depend on the representative of the map. For every
representative `R` of a map with `n` edges and all `i, j < n`, the number `cornerDist i j` is the graph distance in `R` between
the origins of the edges that the bijection draws from the corners `i` and `j` of `R`. -/
theorem PointedMap.cornerDist_ofRaw_eq {n : ℕ} (R : RawOrientedPointedMap n) (i j : Fin n) :
    PointedMap.cornerDist (n := n) (OrientedRootedPointedBipartiteMap.ofRaw R) i j =
      (mapSimpleGraph R.rotation).dist (orbit R.rotation.vertex (bdgjsSourceDart R i))
        (orbit R.rotation.vertex (bdgjsSourceDart R j)) := by
  let m : PointedMap n := OrientedRootedPointedBipartiteMap.ofRaw R
  obtain ⟨p, hα, hσ, hr, hp⟩ :=
    OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mp (PointedMap.ofRaw_raw m)
  let E : OrbitClass m.raw.rotation.vertex ≃ OrbitClass R.rotation.vertex :=
    orbitEquivOfCommute p hσ
  have hE_apply (d : Fin (2 * n)) :
      E (orbit m.raw.rotation.vertex d) = orbit R.rotation.vertex (p d) :=
    orbitEquivOfCommute_apply p hσ d
  have hadj : ∀ v w, (mapSimpleGraph R.rotation).Adj (E v) (E w) ↔
      (mapSimpleGraph m.raw.rotation).Adj v w := by
    intro v w
    exact (mapSimpleGraph_adj R.rotation (E v) (E w)).trans
      ((mapAdj_iff R.rotation (E v) (E w)).symm.trans
        ((mapAdj_orbitEquiv_iff p hα hσ v w).trans
          ((mapAdj_iff m.raw.rotation v w).trans
            (mapSimpleGraph_adj m.raw.rotation v w).symm)))
  let giso : mapSimpleGraph m.raw.rotation ≃g mapSimpleGraph R.rotation :=
    { toEquiv := E
      map_rel_iff' := by
        intro v w
        exact hadj v w }
  have hdistE : ∀ v w : OrbitClass m.raw.rotation.vertex,
      (mapSimpleGraph R.rotation).dist (E v) (E w) =
        (mapSimpleGraph m.raw.rotation).dist v w :=
    fun v w => simpleGraph_dist_eq_of_iso (connected_mapSimpleGraph m.raw)
      (connected_mapSimpleGraph R) giso v w
  have hsrc (i : Fin n) :
      E (orbit m.raw.rotation.vertex (bdgjsSourceDart m.raw i)) =
        orbit R.rotation.vertex (bdgjsSourceDart R i) := by
    rw [hE_apply, rawIso_sourceDart p hα hσ hr hp i]
  have hci : m.cornerVertex i.1 =
      orbit m.raw.rotation.vertex (bdgjsSourceDart m.raw i) := by
    unfold PointedMap.cornerVertex
    split_ifs with hi
    · rfl
    · exact absurd i.2 hi
  have hcj : m.cornerVertex j.1 =
      orbit m.raw.rotation.vertex (bdgjsSourceDart m.raw j) := by
    unfold PointedMap.cornerVertex
    split_ifs with hj
    · rfl
    · exact absurd j.2 hj
  unfold PointedMap.cornerDist
  rw [hci, hcj]
  rw [← hdistE (orbit m.raw.rotation.vertex (bdgjsSourceDart m.raw i))
    (orbit m.raw.rotation.vertex (bdgjsSourceDart m.raw j)), hsrc i, hsrc j]

/-- The tree of a map with `n` edges has `n + 1` vertices. -/
theorem PointedMap.size_treeCode {n : ℕ} (m : PointedMap n) : m.treeCode.size = n + 1 := by
  let T : LabelledMobileCell (n + 1) (orientedVertexCount m - 1) :=
    bdgjsTree (Nat.succ_le_succ m.one_le_edges) m.cell
  exact T.2.1

private theorem exists_corners_source {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K)
    (ε : Bool) (R : RawOrientedPointedMap (n - 1))
    (hR : OrientedRootedPointedBipartiteMap.ofRaw R = (bdgjsMap hn T ε).1) :
    ∃ c : Fin T.1.tree.size → OrbitClass R.rotation.vertex,
      (∀ i j, c i = c j ↔ rightmostLeafProjection T.1 i = rightmostLeafProjection T.1 j) ∧
      (∀ i, c i ≠ R.point) ∧
      (∀ w, w ≠ R.point → ∃ i : Fin T.1.tree.size, treeWord T.1.tree i = 0 ∧ c i = w) ∧
      (∀ i, ((mapSimpleGraph R.rotation).dist (c i) R.point : ℤ) =
        T.1.label (T.1.tree.dfsEquiv i) - minLabel T.1 + 1) ∧
      (∀ i j, |T.1.label (T.1.tree.dfsEquiv i) - T.1.label (T.1.tree.dfsEquiv j)| ≤
        ((mapSimpleGraph R.rotation).dist (c i) (c j) : ℤ)) ∧
      (∀ i j, i ≤ j → ∀ m : ℤ, ((∀ k, i ≤ k → k ≤ j → m ≤ T.1.label (T.1.tree.dfsEquiv k)) ∨
          ∀ k, k ≤ i ∨ j ≤ k → m ≤ T.1.label (T.1.tree.dfsEquiv k)) →
        ((mapSimpleGraph R.rotation).dist (c i) (c j) : ℤ) ≤
          T.1.label (T.1.tree.dfsEquiv i) + T.1.label (T.1.tree.dfsEquiv j) - 2 * m + 2) ∧
      (∀ p q, p ≤ q →
        (∀ i j, p ≤ i → i ≤ q → (j < p ∨ q < j) → c i = c j → c i = c p ∨ c i = c q) →
        ∀ i j, p ≤ i → i ≤ q → (j < p ∨ q < j) →
          T.1.label (T.1.tree.dfsEquiv i) -
              max (T.1.label (T.1.tree.dfsEquiv p)) (T.1.label (T.1.tree.dfsEquiv q)) ≤
            ((mapSimpleGraph R.rotation).dist (c i) (c j) : ℤ)) ∧
      (∀ i : Fin (n - 1),
        c ⟨i.1, by have := i.2; have := T.2.1; omega⟩ =
          orbit R.rotation.vertex (bdgjsSourceDart R i)) := by
  let L := T.1
  have hsize : L.tree.size = n := T.2.1
  have hLtwo : 2 ≤ L.tree.size := by omega
  obtain ⟨e, f, v, hsource, hdegree, hdist, hedge, hface, hroot⟩ :=
    bdgjs_geometry hn T ε R hR
  let c : Fin L.tree.size → OrbitClass R.rotation.vertex :=
    fun i => (v (rightmostLeafProjection L i)).1
  let cF : Fin (L.tree.size - 1) → OrbitClass R.rotation.vertex :=
    fun a => c (posFin L a)
  have hAdjSucc : ∀ a b : Fin (L.tree.size - 1), bdgjsSuccessor L a = some b →
      (mapSimpleGraph R.rotation).Adj (cF a) (cF b) := by
    intro a b hsucc
    let i : Fin (n - 1) := ⟨a.1, by have := a.2; omega⟩
    obtain ⟨-, hsource, htarget⟩ := hedge i
    have hsource' : orbit R.rotation.vertex (bdgjsSourceDart R i) = cF a := by
      simpa only [cF, c, posFin, i] using hsource
    have ha' : (⟨i.1, by simpa only [hsize] using i.2⟩ : Fin (L.tree.size - 1)) = a :=
      Fin.ext rfl
    have hsucc' : bdgjsSuccessor (↑T) a = some b := hsucc
    have htarget' : orbit R.rotation.vertex (R.rotation.edge (bdgjsSourceDart R i)) = cF b := by
      simpa only [cF, c, posFin, ha', hsucc'] using htarget
    exact (mapSimpleGraph_adj R.rotation (cF a) (cF b)).mpr
      ⟨bdgjsSourceDart R i, hsource', htarget'⟩
  have hc_label : ∀ a b : Fin L.tree.size, c a = c b →
      L.label (L.tree.dfsEquiv a) = L.label (L.tree.dfsEquiv b) := by
    intro a b h
    have hv : v (rightmostLeafProjection L a) = v (rightmostLeafProjection L b) :=
      Subtype.ext h
    have hp : rightmostLeafProjection L a = rightmostLeafProjection L b := v.injective hv
    have hlab := congrArg (fun x : LeafVertex L.tree => L.label x.1) hp
    rwa [label_rightmostLeafProjection, label_rightmostLeafProjection] at hlab
  let tgt : Fin (L.tree.size - 1) → OrbitClass R.rotation.vertex :=
    fun a => match bdgjsSuccessor L a with
      | some b => cF b
      | none => R.point
  have hAdjCases : ∀ u w, (mapSimpleGraph R.rotation).Adj u w →
      (∃ a : Fin (L.tree.size - 1), u = cF a ∧ w = tgt a) ∨
      (∃ a : Fin (L.tree.size - 1), w = cF a ∧ u = tgt a) := by
    intro u w hadj
    obtain ⟨d, hd_u, hd_w⟩ := (mapSimpleGraph_adj R.rotation u w).mp hadj
    let i : Fin (n - 1) := e.symm (orbit R.rotation.edge d)
    have hei : e i = orbit R.rotation.edge d := e.apply_symm_apply _
    obtain ⟨he, hsource, htarget⟩ := hedge i
    have horb : orbit R.rotation.edge d =
        orbit R.rotation.edge (bdgjsSourceDart R i) := by
      rw [← hei, he]
    have hcases := (orbit_edge_eq_iff R).mp horb
    let a : Fin (L.tree.size - 1) := ⟨i.1, by have := i.2; omega⟩
    have ha' : (⟨i.1, by simpa only [hsize] using i.2⟩ : Fin (L.tree.size - 1)) = a :=
      Fin.ext rfl
    have hsource' : orbit R.rotation.vertex (bdgjsSourceDart R i) = cF a := by
      simpa only [cF, c, posFin, a] using hsource
    have htarget' : orbit R.rotation.vertex (R.rotation.edge (bdgjsSourceDart R i)) = tgt a := by
      cases hs : bdgjsSuccessor L a with
      | none =>
        have hs' : bdgjsSuccessor (↑T) a = none := hs
        simpa only [ha', tgt, hs, hs', cF, c, posFin] using htarget
      | some b =>
        have hs' : bdgjsSuccessor (↑T) a = some b := hs
        simpa only [ha', tgt, hs, hs', cF, c, posFin] using htarget
    rcases hcases with hd | hd
    · left
      refine ⟨a, ?_, ?_⟩
      · rw [← hd_u, hd, hsource']
      · rw [← hd_w, hd, htarget']
    · right
      refine ⟨a, ?_, ?_⟩
      · rw [← hd_w, hd, R.rotation.edge_involutive, hsource']
      · rw [← hd_u, hd, htarget']
  have hdistPoint : ∀ k : Fin L.tree.size,
      ((mapSimpleGraph R.rotation).dist (c k) R.point : ℤ) =
        L.label (L.tree.dfsEquiv k) - minLabel L + 1 := by
    intro k
    have hd := hdist (rightmostLeafProjection L k)
    rw [shiftedLabel_eq, label_rightmostLeafProjection] at hd
    change ((mapSimpleGraph R.rotation).dist (v (rightmostLeafProjection L k)).1 R.point : ℤ) =
      L.label (L.tree.dfsEquiv k) - minLabel L + 1
    rw [← hd]
    ring
  have hdiff : ∀ a b : Fin L.tree.size,
      |L.label (L.tree.dfsEquiv a) - L.label (L.tree.dfsEquiv b)| ≤
        ((mapSimpleGraph R.rotation).dist (c a) (c b) : ℤ) := by
    intro a b
    have hconn := connected_mapSimpleGraph R
    have htri1 : (mapSimpleGraph R.rotation).dist (c a) R.point ≤
        (mapSimpleGraph R.rotation).dist (c a) (c b) +
          (mapSimpleGraph R.rotation).dist (c b) R.point := hconn.dist_triangle
    have htri2 := hconn.dist_triangle (u := c b) (v := c a) (w := R.point)
    have hsymm : (mapSimpleGraph R.rotation).dist (c b) (c a) =
        (mapSimpleGraph R.rotation).dist (c a) (c b) := SimpleGraph.dist_comm
    rw [hsymm] at htri2
    have h1 : ((mapSimpleGraph R.rotation).dist (c a) R.point : ℤ) ≤
        ((mapSimpleGraph R.rotation).dist (c a) (c b) : ℤ) +
          ((mapSimpleGraph R.rotation).dist (c b) R.point : ℤ) := by
      exact_mod_cast htri1
    have h2 : ((mapSimpleGraph R.rotation).dist (c b) R.point : ℤ) ≤
        ((mapSimpleGraph R.rotation).dist (c a) (c b) : ℤ) +
          ((mapSimpleGraph R.rotation).dist (c a) R.point : ℤ) := by
      exact_mod_cast htri2
    have hda := hdistPoint a
    have hdb := hdistPoint b
    apply abs_le.mpr
    constructor <;> omega
  have hNpos : 0 < L.tree.size - 1 := by omega
  let lastPos : Fin L.tree.size := ⟨L.tree.size - 1, by omega⟩
  let zeroPos : Fin L.tree.size := ⟨0, L.tree.size_pos⟩
  have hclast : c lastPos = c zeroPos := by
    dsimp [c, lastPos, zeroPos]
    rw [rightmostLeafProjection_terminal]
  have hzlast : L.label (L.tree.dfsEquiv lastPos) =
      L.label (L.tree.dfsEquiv zeroPos) := label_dfs_last_eq_zero L
  have hz_zero_last : zPos L (⟨0, hNpos⟩ : Fin (L.tree.size - 1)) =
      L.label (L.tree.dfsEquiv lastPos) := by
    have hpos : posFin L ⟨0, hNpos⟩ = zeroPos := Fin.ext rfl
    rw [zPos, hpos, hzlast]
  have hcF_posFin : ∀ (k : Fin L.tree.size) (hk : k.1 < L.tree.size - 1),
      cF ⟨k.1, hk⟩ = c k := by
    intro k hk
    dsimp [cF, posFin, c]
  have hzPos_posFin : ∀ (k : Fin L.tree.size) (hk : k.1 < L.tree.size - 1),
      zPos L ⟨k.1, hk⟩ = L.label (L.tree.dfsEquiv k) := by
    intro k hk
    exact zPos_eq_of_lt hk
  have hsize2 : 2 ≤ L.tree.size := by omega
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    constructor
    · intro h
      exact v.injective (Subtype.ext h)
    · intro h
      simpa only [c, L] using congrArg (fun x => (v x).1) h
  · intro i
    exact (v (rightmostLeafProjection L i)).2
  · intro w hw
    obtain ⟨u, hu⟩ := v.surjective ⟨w, hw⟩
    refine ⟨L.tree.dfsEquiv.symm u.1, ?_, ?_⟩
    · rw [treeWord_eq_outdegree]
      have hleaf : subtree u.1 = PlaneTree.leaf :=
        Option.some.inj ((fringe_subtree u.1).symm.trans u.2)
      have htre : L.tree.dfsEquiv (L.tree.dfsEquiv.symm u.1) = u.1 :=
        Equiv.apply_symm_apply _ _
      rw [htre]
      change (subtree u.1).rootDegree = 0
      rw [hleaf]
      simp [PlaneTree.leaf]
    · have hleaf : subtree u.1 = PlaneTree.leaf :=
        Option.some.inj ((fringe_subtree u.1).symm.trans u.2)
      have hproj : rightmostLeafProjection L (L.tree.dfsEquiv.symm u.1) = u := by
        apply Subtype.ext
        apply Subtype.ext
        rw [rightmostLeafProjection_val]
        simp only [Equiv.apply_symm_apply, hleaf, rlLeaf_leaf, List.append_nil]
      have hc : c (L.tree.dfsEquiv.symm u.1) = (v u).1 := by
        simp [c, hproj]
      rw [hc, hu]
  · intro i
    have hd := hdist (rightmostLeafProjection L i)
    rw [shiftedLabel_eq, label_rightmostLeafProjection] at hd
    change ((mapSimpleGraph R.rotation).dist (v (rightmostLeafProjection L i)).1 R.point : ℤ) =
      L.label (L.tree.dfsEquiv i) - minLabel L + 1
    rw [← hd]
    ring
  · intro i j
    have hdi := hdist (rightmostLeafProjection L i)
    have hdj := hdist (rightmostLeafProjection L j)
    rw [shiftedLabel_eq, label_rightmostLeafProjection] at hdi hdj
    have hdi' : L.label (L.tree.dfsEquiv i) - minLabel L + 1 =
        ((mapSimpleGraph R.rotation).dist (c i) R.point : ℤ) := by
      rw [← hdi]
      ring
    have hdj' : L.label (L.tree.dfsEquiv j) - minLabel L + 1 =
        ((mapSimpleGraph R.rotation).dist (c j) R.point : ℤ) := by
      rw [← hdj]
      ring
    have hconn := connected_mapSimpleGraph R
    have htri1 : (mapSimpleGraph R.rotation).dist (c i) R.point ≤
        (mapSimpleGraph R.rotation).dist (c i) (c j) +
          (mapSimpleGraph R.rotation).dist (c j) R.point :=
      hconn.dist_triangle
    have htri2 := hconn.dist_triangle (u := c j) (v := c i) (w := R.point)
    have hsymm : (mapSimpleGraph R.rotation).dist (c j) (c i) =
        (mapSimpleGraph R.rotation).dist (c i) (c j) := SimpleGraph.dist_comm
    rw [hsymm] at htri2
    have h1 : ((mapSimpleGraph R.rotation).dist (c i) R.point : ℤ) ≤
        ((mapSimpleGraph R.rotation).dist (c i) (c j) : ℤ) +
          ((mapSimpleGraph R.rotation).dist (c j) R.point : ℤ) := by
      exact_mod_cast htri1
    have h2 : ((mapSimpleGraph R.rotation).dist (c j) R.point : ℤ) ≤
        ((mapSimpleGraph R.rotation).dist (c i) (c j) : ℤ) +
          ((mapSimpleGraph R.rotation).dist (c i) R.point : ℤ) := by
      exact_mod_cast htri2
    dsimp only [c] at hdi' hdj' h1 h2 ⊢
    apply abs_le.mpr
    constructor <;> omega
  · intro i j hij bnd hbnd
    change ((mapSimpleGraph R.rotation).dist (c i) (c j) : ℤ) ≤
      L.label (L.tree.dfsEquiv i) + L.label (L.tree.dfsEquiv j) - 2 * bnd + 2
    have hbndL : ((∀ k, i ≤ k → k ≤ j → bnd ≤ L.label (L.tree.dfsEquiv k)) ∨
        ∀ k, k ≤ i ∨ j ≤ k → bnd ≤ L.label (L.tree.dfsEquiv k)) := hbnd
    have hbnd_i : bnd ≤ L.label (L.tree.dfsEquiv i) := by
      rcases hbndL with hA | hB
      · exact hA i le_rfl hij
      · exact hB i (Or.inl le_rfl)
    have hbnd_j : bnd ≤ L.label (L.tree.dfsEquiv j) := by
      rcases hbndL with hA | hB
      · exact hA j hij le_rfl
      · exact hB j (Or.inr le_rfl)
    rcases hbndL with hA | hB
    · have hbnd_i' := hA i le_rfl hij
      have hbnd_j' := hA j hij le_rfl
      by_cases hcij : c i = c j
      · rw [hcij, SimpleGraph.dist_self]
        simp only [Int.ofNat_zero]
        omega
      have hij_lt : i.1 < j.1 := by
        have hij' : i.1 ≤ j.1 := hij
        by_contra hnot
        have hji : j.1 ≤ i.1 := le_of_not_gt hnot
        have heq : i = j := Fin.ext (le_antisymm hij' hji)
        exact hcij (by rw [heq])
      by_cases hlow : bnd ≤ minLabel L
      · -- path through the point
        have htri : (mapSimpleGraph R.rotation).dist (c i) (c j) ≤
            (mapSimpleGraph R.rotation).dist (c i) R.point +
              (mapSimpleGraph R.rotation).dist (c j) R.point := by
          have h := (connected_mapSimpleGraph R).dist_triangle (u := c i) (v := R.point) (w := c j)
          rwa [SimpleGraph.dist_comm (u := R.point) (v := c j)] at h
        have htri' : ((mapSimpleGraph R.rotation).dist (c i) (c j) : ℤ) ≤
            ((mapSimpleGraph R.rotation).dist (c i) R.point : ℤ) +
              ((mapSimpleGraph R.rotation).dist (c j) R.point : ℤ) := by exact_mod_cast htri
        have hdi := hdistPoint i
        have hdj := hdistPoint j
        omega
      · have hminLabel : minLabel L < bnd := lt_of_not_ge hlow
        by_cases hjlast : j.1 = L.tree.size - 1
        · -- terminal position
          let i' : Fin (L.tree.size - 1) := ⟨i.1, by omega⟩
          let zN : Fin (L.tree.size - 1) := ⟨0, hNpos⟩
          have hi'_pos : 0 < i'.1 := by
            by_contra h0
            have h0' : i'.1 = 0 := by omega
            have hi0 : i = zeroPos := Fin.ext (by dsimp [i', zeroPos]; omega)
            have hj_eq : j = lastPos := Fin.ext hjlast
            have : c i = c j := by rw [hi0, hj_eq, hclast]
            exact hcij this
          have hci : c i = cF i' := (hcF_posFin i (by omega)).symm
          have hcj : c j = cF zN := by
            have hj_eq : j = lastPos := Fin.ext hjlast
            rw [hj_eq, hclast]
            exact (hcF_posFin zeroPos (by dsimp [zeroPos]; omega)).symm
          have hzi : L.label (L.tree.dfsEquiv i) = zPos L i' :=
            (hzPos_posFin i (by omega)).symm
          have hzj : L.label (L.tree.dfsEquiv j) = zPos L zN := by
            have hj_eq : j = lastPos := Fin.ext hjlast
            rw [hj_eq, hzlast]
            exact (hzPos_posFin zeroPos (by dsimp [zeroPos]; omega)).symm
          have hP : ∀ k : Fin (L.tree.size - 1),
              k.1 ≤ zN.1 ∨ i'.1 ≤ k.1 → bnd ≤ zPos L k := by
            intro k hk
            rcases hk with hk0 | hkge
            · have hk0' : k.1 = 0 := by dsimp [zN] at hk0; omega
              have hk_eq : k = zN := Fin.ext (by dsimp [zN]; omega)
              rw [hk_eq, hz_zero_last]
              have hj_eq : j = lastPos := Fin.ext hjlast
              have h1 := hA lastPos (by simpa [hj_eq] using hij) (by rw [hj_eq])
              simpa only [lastPos] using h1
            · have hik : i ≤ posFin L k := by
                simp only [Fin.le_def, posFin]; exact hkge
              have hkj : posFin L k ≤ j := by
                simp only [Fin.le_def, posFin]
                omega
              have := hA (posFin L k) hik hkj
              simpa only [zPos] using this
          obtain ⟨pre, post, hdec, hpre⟩ :=
            cyclicWhiteContour_decomp_complement L i' zN hi'_pos bnd hP
          have hbound := cyclic_upper_bound L R cF hAdjSucc hsize2 i' zN bnd hminLabel
            pre post hdec hpre (by rw [← hzi]; exact hbnd_i') (by rw [← hzj]; exact hbnd_j')
          rw [hci, hcj, hzi, hzj]
          exact hbound
        · let i' : Fin (L.tree.size - 1) := ⟨i.1, by omega⟩
          let j' : Fin (L.tree.size - 1) := ⟨j.1, by omega⟩
          have hij' : i'.1 < j'.1 := hij_lt
          have hci : c i = cF i' := (hcF_posFin i (by omega)).symm
          have hcj : c j = cF j' := (hcF_posFin j (by omega)).symm
          have hzi : L.label (L.tree.dfsEquiv i) = zPos L i' :=
            (hzPos_posFin i (by omega)).symm
          have hzj : L.label (L.tree.dfsEquiv j) = zPos L j' :=
            (hzPos_posFin j (by omega)).symm
          have hP : ∀ k : Fin (L.tree.size - 1),
              i'.1 ≤ k.1 → k.1 ≤ j'.1 → bnd ≤ zPos L k := by
            intro k hik hkj
            have h1 : i ≤ posFin L k := by simp only [Fin.le_def, posFin]; exact hik
            have h2 : posFin L k ≤ j := by simp only [Fin.le_def, posFin]; exact hkj
            have := hA (posFin L k) h1 h2
            simpa only [zPos] using this
          obtain ⟨pre, post, hdec, hpre⟩ :=
            cyclicWhiteContour_decomp_between L i' j' hij' bnd hP
          have hbound := cyclic_upper_bound L R cF hAdjSucc hsize2 i' j' bnd hminLabel
            pre post hdec hpre (by rw [← hzi]; exact hbnd_i') (by rw [← hzj]; exact hbnd_j')
          rw [hci, hcj, hzi, hzj]
          exact hbound
    · -- complement alternative
      have hbnd_i' := hB i (Or.inl le_rfl)
      have hbnd_j' := hB j (Or.inr le_rfl)
      by_cases hcij : c i = c j
      · rw [hcij, SimpleGraph.dist_self]
        simp only [Int.ofNat_zero]
        omega
      have hij_lt : i.1 < j.1 := by
        have hij' : i.1 ≤ j.1 := hij
        by_contra hnot
        have hji : j.1 ≤ i.1 := le_of_not_gt hnot
        have heq : i = j := Fin.ext (le_antisymm hij' hji)
        exact hcij (by rw [heq])
      by_cases hlow : bnd ≤ minLabel L
      · have htri : (mapSimpleGraph R.rotation).dist (c i) (c j) ≤
            (mapSimpleGraph R.rotation).dist (c i) R.point +
              (mapSimpleGraph R.rotation).dist (c j) R.point := by
          have h := (connected_mapSimpleGraph R).dist_triangle (u := c i) (v := R.point) (w := c j)
          rwa [SimpleGraph.dist_comm (u := R.point) (v := c j)] at h
        have htri' : ((mapSimpleGraph R.rotation).dist (c i) (c j) : ℤ) ≤
            ((mapSimpleGraph R.rotation).dist (c i) R.point : ℤ) +
              ((mapSimpleGraph R.rotation).dist (c j) R.point : ℤ) := by exact_mod_cast htri
        have hdi := hdistPoint i
        have hdj := hdistPoint j
        omega
      · have hminLabel : minLabel L < bnd := lt_of_not_ge hlow
        by_cases hjlast : j.1 = L.tree.size - 1
        · let i' : Fin (L.tree.size - 1) := ⟨i.1, by omega⟩
          let zN : Fin (L.tree.size - 1) := ⟨0, hNpos⟩
          have hi'_pos : 0 < i'.1 := by
            by_contra h0
            have h0' : i'.1 = 0 := by omega
            have hi0 : i = zeroPos := Fin.ext (by dsimp [i', zeroPos]; omega)
            have hj_eq : j = lastPos := Fin.ext hjlast
            have : c i = c j := by rw [hi0, hj_eq, hclast]
            exact hcij this
          have hci : c i = cF i' := (hcF_posFin i (by omega)).symm
          have hcj : c j = cF zN := by
            have hj_eq : j = lastPos := Fin.ext hjlast
            rw [hj_eq, hclast]
            exact (hcF_posFin zeroPos (by dsimp [zeroPos]; omega)).symm
          have hzi : L.label (L.tree.dfsEquiv i) = zPos L i' :=
            (hzPos_posFin i (by omega)).symm
          have hzj : L.label (L.tree.dfsEquiv j) = zPos L zN := by
            have hj_eq : j = lastPos := Fin.ext hjlast
            rw [hj_eq, hzlast]
            exact (hzPos_posFin zeroPos (by dsimp [zeroPos]; omega)).symm
          have hP : ∀ k : Fin (L.tree.size - 1),
              zN.1 ≤ k.1 → k.1 ≤ i'.1 → bnd ≤ zPos L k := by
            intro k _ hki
            have hk_le_i : posFin L k ≤ i := by
              simp only [Fin.le_def, posFin]; exact hki
            have := hB (posFin L k) (Or.inl hk_le_i)
            simpa only [zPos] using this
          obtain ⟨pre, post, hdec, hpre⟩ :=
            cyclicWhiteContour_decomp_between L zN i' hi'_pos bnd hP
          have hbound := cyclic_upper_bound L R cF hAdjSucc hsize2 zN i' bnd hminLabel
            pre post hdec hpre (by rw [← hzj]; exact hbnd_j') (by rw [← hzi]; exact hbnd_i')
          rw [hci, hcj, hzi, hzj, SimpleGraph.dist_comm (u := cF i') (v := cF zN)]
          omega
        · let i' : Fin (L.tree.size - 1) := ⟨i.1, by omega⟩
          let j' : Fin (L.tree.size - 1) := ⟨j.1, by omega⟩
          have hij' : i'.1 < j'.1 := hij_lt
          have hci : c i = cF i' := (hcF_posFin i (by omega)).symm
          have hcj : c j = cF j' := (hcF_posFin j (by omega)).symm
          have hzi : L.label (L.tree.dfsEquiv i) = zPos L i' :=
            (hzPos_posFin i (by omega)).symm
          have hzj : L.label (L.tree.dfsEquiv j) = zPos L j' :=
            (hzPos_posFin j (by omega)).symm
          have hP : ∀ k : Fin (L.tree.size - 1),
              k.1 ≤ i'.1 ∨ j'.1 ≤ k.1 → bnd ≤ zPos L k := by
            intro k hk
            have hk' : (posFin L k).1 ≤ i.1 ∨ j.1 ≤ (posFin L k).1 := by
              dsimp [posFin, i', j']
              rcases hk with hk | hk
              · left; exact hk
              · right; exact hk
            have := hB (posFin L k) hk'
            simpa only [zPos] using this
          obtain ⟨pre, post, hdec, hpre⟩ :=
            cyclicWhiteContour_decomp_complement L j' i' hij' bnd hP
          have hbound := cyclic_upper_bound L R cF hAdjSucc hsize2 j' i' bnd hminLabel
            pre post hdec hpre (by rw [← hzj]; exact hbnd_j') (by rw [← hzi]; exact hbnd_i')
          rw [hci, hcj, hzi, hzj, SimpleGraph.dist_comm (u := cF i') (v := cF j')]
          omega
  · intro p q hpq hsep i j hpi hiq hj
    classical
    change L.label (L.tree.dfsEquiv i) -
      max (L.label (L.tree.dfsEquiv p)) (L.label (L.tree.dfsEquiv q)) ≤
        ((mapSimpleGraph R.rotation).dist (c i) (c j) : ℤ)
    let M : ℤ := max (L.label (L.tree.dfsEquiv p)) (L.label (L.tree.dfsEquiv q))
    change L.label (L.tree.dfsEquiv i) - M ≤
      ((mapSimpleGraph R.rotation).dist (c i) (c j) : ℤ)
    let InV : OrbitClass R.rotation.vertex → Prop := fun w =>
      ∃ k : Fin L.tree.size, p ≤ k ∧ k ≤ q ∧ c k = w
    let Good : OrbitClass R.rotation.vertex → Prop := fun w =>
      w = R.point ∨ ∃ k : Fin L.tree.size, c k = w ∧ L.label (L.tree.dfsEquiv k) ≤ M
    have hMp : L.label (L.tree.dfsEquiv p) ≤ M := le_max_left _ _
    have hMq : L.label (L.tree.dfsEquiv q) ≤ M := le_max_right _ _
    have hminM : minLabel L ≤ M :=
      (minLabel_le_label L (L.tree.dfsEquiv p)).trans hMp
    have hci_in : InV (c i) := ⟨i, hpi, hiq, rfl⟩
    by_cases hcj_in : InV (c j)
    · obtain ⟨k, hpk, hkq, hckj⟩ := hcj_in
      have hsep' := hsep k j hpk hkq hj hckj
      have hzj_le : L.label (L.tree.dfsEquiv j) ≤ M := by
        rcases hsep' with hkp | hkq'
        · have h1 := hc_label k j hckj
          have h2 := hc_label k p hkp
          rw [← h1, h2]
          exact hMp
        · have h1 := hc_label k j hckj
          have h2 := hc_label k q hkq'
          rw [← h1, h2]
          exact hMq
      have hle_abs : L.label (L.tree.dfsEquiv i) - L.label (L.tree.dfsEquiv j) ≤
          ((mapSimpleGraph R.rotation).dist (c i) (c j) : ℤ) :=
        (le_abs_self _).trans (hdiff i j)
      omega
    · obtain ⟨walk, hwalk⟩ :=
        (connected_mapSimpleGraph R).exists_walk_length_eq_dist (c i) (c j)
      let l := walk.support
      have hchain : l.IsChain (mapSimpleGraph R.rotation).Adj :=
        SimpleGraph.Walk.isChain_adj_support walk
      have hex_not : ∃ t : ℕ, ∃ w, l[t]? = some w ∧ ¬ InV w := by
        have hmem : c j ∈ l := SimpleGraph.Walk.end_mem_support walk
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨t, ht, hteq⟩ := hmem
        refine ⟨t, c j, ?_, ?_⟩
        · rw [List.getElem?_eq_getElem (h := ht)]
          exact congrArg some hteq
        · exact hcj_in
      set t := Nat.find hex_not with htdef
      obtain ⟨w0, hw0s, hw0not⟩ := Nat.find_spec hex_not
      have ht_lt : t < l.length := (List.getElem?_eq_some_iff.mp hw0s).1
      have htw0 : l[t]'ht_lt = w0 := getElem_eq_of_getElem? hw0s ht_lt
      have ht_not : ¬ InV (l[t]'ht_lt) := by
        rw [htw0]
        exact hw0not
      have ht_min : ∀ s (hs : s < l.length), s < t → InV (l[s]'hs) := by
        intro s hs hst
        have hnot : ¬ ∃ w, l[s]? = some w ∧ ¬ InV w :=
          Nat.find_min hex_not (by rw [← htdef]; exact hst)
        have hsome : l[s]? = some (l[s]'hs) := List.getElem?_eq_getElem (h := hs)
        by_contra hns
        exact hnot ⟨l[s]'hs, hsome, hns⟩
      have ht_pos : 0 < t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        have hlenpos : 0 < l.length := by omega
        have hl0 : l[0]'hlenpos = c i := by
          have h := SimpleGraph.Walk.head_support walk
          have hne : l ≠ [] := by intro hnil; simp [hnil] at hlenpos
          rw [List.head_eq_getElem hne] at h
          exact h
        have hsome0 : l[0]? = some (c i) := by
          rw [List.getElem?_eq_getElem (h := hlenpos)]
          exact congrArg some hl0
        have hfind0 : Nat.find hex_not = 0 := by rw [← htdef]; exact ht0
        rw [hfind0] at hw0s
        have hw_eq : w0 = c i := Option.some.inj (hw0s.symm.trans hsome0)
        exact hw0not (by rw [hw_eq]; exact hci_in)
      let x := l[t - 1]'(by omega)
      let y := l[t]'ht_lt
      have hx_in : InV x := ht_min (t - 1) (by omega) (by omega)
      have hy_not : ¬ InV y := by
        dsimp [y]
        exact ht_not
      have hx_mem : x ∈ l := List.getElem_mem _
      have hy_mem : y ∈ l := List.getElem_mem _
      have hadj_xy : (mapSimpleGraph R.rotation).Adj x y := by
        have h := List.isChain_iff_getElem.mp hchain (t - 1) (by omega)
        have hidx : t - 1 + 1 = t := by omega
        have heq : l[t - 1 + 1]'(by omega) = l[t]'ht_lt := getElem_congr_idx (c := l) hidx
        rw [heq] at h
        exact h
      have out_to_good : ∀ (w : OrbitClass R.rotation.vertex)
          (kin kout : Fin L.tree.size),
          p ≤ kin → kin ≤ q → (kout < p ∨ q < kout) → c kin = w → c kout = w →
          Good w := by
        intro w kin kout hpk hkq hout h1 h2
        have hsep' := hsep kin kout hpk hkq hout (h1.trans h2.symm)
        rcases hsep' with hkp | hkq'
        · exact Or.inr ⟨p, hkp.symm.trans h1, hMp⟩
        · exact Or.inr ⟨q, hkq'.symm.trans h1, hMq⟩
      have succ_inside_good : ∀ a b : Fin (L.tree.size - 1),
          bdgjsSuccessor L a = some b →
          p ≤ posFin L a → posFin L a ≤ q →
          (posFin L b < p ∨ q < posFin L b) →
          ¬ InV (cF b) → Good (cF a) := by
        intro a b hsucc hap haq hbout hnotb
        obtain ⟨r, hrN, hbr, hzb, hbefore⟩ := bdgjsSuccessor_some_data L a b hsucc
        let aF := posFin L a
        let bF := posFin L b
        have hcf_a : cF a = c aF := rfl
        have hz_a : zPos L a = L.label (L.tree.dfsEquiv aF) := rfl
        have haF_val : aF.1 = a.1 := by dsimp [aF, posFin]
        have hbF_val : bF.1 = b.1 := by dsimp [bF, posFin]
        have good_le : zPos L a ≤ M → Good (cF a) := by
          intro hle
          exact Or.inr ⟨aF, hcf_a.symm, by rw [← hz_a]; exact hle⟩
        by_cases hlt : aF.1 < bF.1
        · have hq_lt_b : q.1 < bF.1 := by
            rcases hbout with hb | hb
            · have := hap; omega
            · exact hb
          have hqN : q.1 < L.tree.size - 1 := by omega
          let qN : Fin (L.tree.size - 1) := ⟨q.1, hqN⟩
          by_cases hqa : q.1 = aF.1
          · exact Or.inr ⟨q, (congrArg c (Fin.ext hqa)).trans hcf_a.symm, hMq⟩
          · have haq_lt : aF.1 < q.1 := by have := haq; omega
            have hidx : q.1 - aF.1 - 1 < r := by
              have h1 := index_eq_of_cycAt_lt hrN hlt hbr
              omega
            have hcyc : cycAt L a (q.1 - aF.1 - 1) = qN := by
              have h := cycAt_eq_of_lt (L := L) (a := a) (b := qN)
                (by dsimp [qN, aF, posFin]; omega)
              simpa only [qN, aF, posFin] using h
            have hle := hbefore (q.1 - aF.1 - 1) hidx
            rw [hcyc] at hle
            have hzqN : zPos L qN = L.label (L.tree.dfsEquiv q) := by
              simpa [qN] using hzPos_posFin q hqN
            apply good_le
            rw [hzqN] at hle
            exact hle.trans hMq
        · have hbp : bF.1 < p.1 := by
            rcases hbout with hb | hb
            · exact hb
            · exfalso; have := haq; omega
          have hba : bF.1 < aF.1 := by have := hap; omega
          by_cases hpa : p.1 = aF.1
          · exact Or.inr ⟨p, (congrArg c (Fin.ext hpa)).trans hcf_a.symm, hMp⟩
          · by_cases hqa : q.1 = aF.1
            · exact Or.inr ⟨q, (congrArg c (Fin.ext hqa)).trans hcf_a.symm, hMq⟩
            · have haq_lt : aF.1 < q.1 := by have := haq; omega
              have hq_pos : q.1 < L.tree.size := q.2
              by_cases hqterm : q.1 = L.tree.size - 1
              · have hb0 : 0 < bF.1 := by
                  by_contra hbzero
                  have hbf0 : bF.1 = 0 := by omega
                  have hcbf : cF b = c q := by
                    have h1 : c bF = c (⟨0, L.tree.size_pos⟩ : Fin L.tree.size) :=
                      congrArg c (Fin.ext hbf0)
                    have h2 : c (⟨0, L.tree.size_pos⟩ : Fin L.tree.size) = c q := by
                      have hlast : lastPos = q := Fin.ext hqterm.symm
                      have hcl := hclast
                      rw [hlast] at hcl
                      exact hcl.symm
                    exact (show cF b = c bF from rfl).trans (h1.trans h2)
                  exact hnotb ⟨q, hpq, le_rfl, hcbf.symm⟩
                let zN : Fin (L.tree.size - 1) := ⟨0, hNpos⟩
                have hidx0 : (L.tree.size - 1) - aF.1 - 1 < r := by
                  have h1 := index_eq_of_cycAt_gt hrN hba hbr
                  omega
                have hcyc0 : cycAt L a ((L.tree.size - 1) - aF.1 - 1) = zN := by
                  apply Fin.ext
                  dsimp [cycAt, zN]
                  have hsum : a.1 + 1 + ((L.tree.size - 1) - aF.1 - 1) = L.tree.size - 1 := by
                    dsimp [aF]; omega
                  rw [hsum, Nat.mod_self]
                have hle := hbefore ((L.tree.size - 1) - aF.1 - 1) hidx0
                rw [hcyc0] at hle
                have hzq_eq_z0 : zPos L zN = L.label (L.tree.dfsEquiv q) := by
                  have hlast : lastPos = q := Fin.ext hqterm.symm
                  have hzlastq : L.label (L.tree.dfsEquiv lastPos) =
                      L.label (L.tree.dfsEquiv q) := by rw [hlast]
                  exact hz_zero_last.trans hzlastq
                apply good_le
                rw [hzq_eq_z0] at hle
                exact hle.trans hMq
              · have hq_lt_N : q.1 < L.tree.size - 1 := by omega
                let qN : Fin (L.tree.size - 1) := ⟨q.1, hq_lt_N⟩
                have hqidx : q.1 - aF.1 - 1 < r := by
                  have h1 := index_eq_of_cycAt_gt hrN hba hbr
                  omega
                have hcycq : cycAt L a (q.1 - aF.1 - 1) = qN := by
                  have h := cycAt_eq_of_lt (L := L) (a := a) (b := qN)
                    (by dsimp [qN, aF, posFin]; omega)
                  simpa only [qN, aF, posFin] using h
                have hle := hbefore (q.1 - aF.1 - 1) hqidx
                rw [hcycq] at hle
                have hzqN : zPos L qN = L.label (L.tree.dfsEquiv q) := by
                  simpa [qN] using hzPos_posFin q hq_lt_N
                apply good_le
                rw [hzqN] at hle
                exact hle.trans hMq
      have succ_outside_inside_good : ∀ a b : Fin (L.tree.size - 1),
          bdgjsSuccessor L a = some b →
          (posFin L a < p ∨ q < posFin L a) →
          p ≤ posFin L b → posFin L b ≤ q →
          Good (cF a) ∨ Good (cF b) := by
        intro a b hsucc haout hbp_in hbq_in
        obtain ⟨r, hrN, hbr, hzb, hbefore⟩ := bdgjsSuccessor_some_data L a b hsucc
        let aF := posFin L a
        let bF := posFin L b
        have hcf_a : cF a = c aF := rfl
        have hcf_b : cF b = c bF := rfl
        have hz_a : zPos L a = L.label (L.tree.dfsEquiv aF) := rfl
        have haF_val : aF.1 = a.1 := by dsimp [aF, posFin]
        have hbF_val : bF.1 = b.1 := by dsimp [bF, posFin]
        by_cases hab : aF.1 < bF.1
        · have hap_lt : aF.1 < p.1 := by
            rcases haout with ha | ha
            · exact ha
            · exfalso; have := hbq_in; omega
          by_cases hpb : p.1 = bF.1
          · right
            exact Or.inr ⟨p, (congrArg c (Fin.ext hpb)).trans hcf_b.symm, hMp⟩
          · have hp_lt_b : p.1 < bF.1 := by have := hbp_in; omega
            have hpN : p.1 < L.tree.size - 1 := by omega
            let pN : Fin (L.tree.size - 1) := ⟨p.1, hpN⟩
            have hidx : p.1 - aF.1 - 1 < r := by
              have h1 := index_eq_of_cycAt_lt hrN hab hbr
              omega
            have hcyc : cycAt L a (p.1 - aF.1 - 1) = pN := by
              have h := cycAt_eq_of_lt (L := L) (a := a) (b := pN)
                (by dsimp [pN, aF, posFin]; omega)
              simpa only [pN, aF, posFin] using h
            have hle := hbefore (p.1 - aF.1 - 1) hidx
            rw [hcyc] at hle
            have hzpN : zPos L pN = L.label (L.tree.dfsEquiv p) := by
              simpa [pN] using hzPos_posFin p hpN
            rw [hzpN] at hle
            left
            exact Or.inr ⟨aF, hcf_a.symm, by rw [← hz_a]; exact hle.trans hMp⟩
        · have hqa : q.1 < aF.1 := by
            rcases haout with ha | ha
            · exfalso; have := hbp_in; omega
            · exact ha
          have hba : bF.1 < aF.1 := by
            have hne : bF.1 ≠ aF.1 := by
              intro heq
              rcases haout with ha | ha
              · have := hbp_in; omega
              · have := hbq_in; omega
            omega
          by_cases hpb : p.1 = bF.1
          · right
            exact Or.inr ⟨p, (congrArg c (Fin.ext hpb)).trans hcf_b.symm, hMp⟩
          · have hp_lt_b : p.1 < bF.1 := by have := hbp_in; omega
            have hp_pos : p.1 < L.tree.size := p.2
            let pN : Fin (L.tree.size - 1) := ⟨p.1, by have := hp_lt_b; have := bF.2; omega⟩
            have hidx : p.1 + (L.tree.size - 1) - aF.1 - 1 < r := by
              have h1 := index_eq_of_cycAt_gt hrN hba hbr
              omega
            have hcyc : cycAt L a (p.1 + (L.tree.size - 1) - aF.1 - 1) = pN := by
              apply Fin.ext
              dsimp [cycAt, pN]
              have hsum : a.1 + 1 + (p.1 + (L.tree.size - 1) - aF.1 - 1) =
                  p.1 + (L.tree.size - 1) := by dsimp [aF]; omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := hp_lt_b; have := bF.2; omega)]
            have hle := hbefore (p.1 + (L.tree.size - 1) - aF.1 - 1) hidx
            rw [hcyc] at hle
            have hzpN : zPos L pN = L.label (L.tree.dfsEquiv p) := by
              simpa [pN] using hzPos_posFin p (by have := hp_lt_b; have := bF.2; omega)
            rw [hzpN] at hle
            left
            exact Or.inr ⟨aF, hcf_a.symm, by rw [← hz_a]; exact hle.trans hMp⟩
      have hgood_xy : Good x ∨ Good y := by
        rcases hAdjCases x y hadj_xy with ⟨a, hxa, hya⟩ | ⟨a, hya, hxa⟩
        · -- x = cF a, y = tgt a
          rw [hxa, hya]
          cases hs : bdgjsSuccessor L a with
          | none =>
            right
            left
            simp [tgt, hs]
          | some b =>
            rw [show tgt a = cF b by simp [tgt, hs]]
            have hy_cfb : y = cF b := by
              rw [hya]
              simp [tgt, hs]
            by_cases hin_a : p ≤ posFin L a ∧ posFin L a ≤ q
            · have hbout : posFin L b < p ∨ q < posFin L b := by
                by_cases hsin : p ≤ posFin L b ∧ posFin L b ≤ q
                · exfalso
                  apply hy_not
                  rw [hy_cfb]
                  exact ⟨posFin L b, hsin.1, hsin.2, rfl⟩
                · by_cases h1 : posFin L b < p
                  · exact Or.inl h1
                  · right
                    have hle1 : p ≤ posFin L b := le_of_not_gt h1
                    by_contra h2
                    exact hsin ⟨hle1, le_of_not_gt h2⟩
              have hnot_b : ¬ InV (cF b) := by
                intro hmem
                apply hy_not
                rw [hy_cfb]
                exact hmem
              exact Or.inl (succ_inside_good a b hs hin_a.1 hin_a.2 hbout hnot_b)
            · have hout_a : posFin L a < p ∨ q < posFin L a := by
                by_cases h1 : posFin L a < p
                · exact Or.inl h1
                · right
                  have hle1 : p ≤ posFin L a := le_of_not_gt h1
                  by_contra h2
                  exact hin_a ⟨hle1, le_of_not_gt h2⟩
              rcases hx_in with ⟨kin, hkip, hkiq, hckin⟩
              apply Or.inl
              apply out_to_good (cF a) kin (posFin L a) hkip hkiq hout_a
              · exact hckin.trans hxa
              · rfl
        · -- y = cF a, x = tgt a
          rw [hya, hxa]
          cases hs : bdgjsSuccessor L a with
          | none =>
            left
            left
            simp [tgt, hs]
          | some b =>
            rw [show tgt a = cF b by simp [tgt, hs]]
            have hx_cfb : x = cF b := by
              rw [hxa]
              simp [tgt, hs]
            have hnot_y_a : ¬ InV (cF a) := by
              intro hmem
              apply hy_not
              rw [hya]
              exact hmem
            have ha_out : posFin L a < p ∨ q < posFin L a := by
              by_cases h1 : posFin L a < p
              · exact Or.inl h1
              · right
                have hle1 : p ≤ posFin L a := le_of_not_gt h1
                by_contra h2
                exact hnot_y_a ⟨posFin L a, hle1, le_of_not_gt h2, rfl⟩
            by_cases hbin : p ≤ posFin L b ∧ posFin L b ≤ q
            · rcases succ_outside_inside_good a b hs ha_out hbin.1 hbin.2 with hg | hg
              · exact Or.inr hg
              · exact Or.inl hg
            · have hbout : posFin L b < p ∨ q < posFin L b := by
                by_cases h1 : posFin L b < p
                · exact Or.inl h1
                · right
                  have hle1 : p ≤ posFin L b := le_of_not_gt h1
                  by_contra h2
                  exact hbin ⟨hle1, le_of_not_gt h2⟩
              rcases hx_in with ⟨kin, hkip, hkiq, hckin⟩
              apply Or.inl
              apply out_to_good (cF b) kin (posFin L b) hkip hkiq hbout
              · exact hckin.trans hx_cfb
              · rfl
      rcases hgood_xy with hgx | hgy
      · -- use x
        have hdist_x := dist_le_length_of_mem_support walk hx_mem
        have hdist_x' : ((mapSimpleGraph R.rotation).dist (c i) x : ℤ) ≤
            ((walk.length : ℕ) : ℤ) := by exact_mod_cast hdist_x
        rcases hgx with hxp | ⟨kx, hckx, hzkmax⟩
        · -- x = point
          have hdi := hdistPoint i
          have hxdist : (mapSimpleGraph R.rotation).dist (c i) x =
              (mapSimpleGraph R.rotation).dist (c i) R.point := by rw [hxp]
          rw [hxdist, hdi] at hdist_x'
          rw [hwalk] at hdist_x'
          omega
        · have hdiffx := (le_abs_self (L.label (L.tree.dfsEquiv i) -
              L.label (L.tree.dfsEquiv kx))).trans (hdiff i kx)
          have hdist_xk : (mapSimpleGraph R.rotation).dist (c i) x =
              (mapSimpleGraph R.rotation).dist (c i) (c kx) := by rw [← hckx]
          rw [hdist_xk] at hdist_x'
          rw [hwalk] at hdist_x'
          omega
      · have hdist_y := dist_le_length_of_mem_support walk hy_mem
        have hdist_y' : ((mapSimpleGraph R.rotation).dist (c i) y : ℤ) ≤
            ((walk.length : ℕ) : ℤ) := by exact_mod_cast hdist_y
        rcases hgy with hyp | ⟨ky, hcky, hzkmax⟩
        · have hdi := hdistPoint i
          have hydist : (mapSimpleGraph R.rotation).dist (c i) y =
              (mapSimpleGraph R.rotation).dist (c i) R.point := by rw [hyp]
          rw [hydist, hdi] at hdist_y'
          rw [hwalk] at hdist_y'
          omega
        · have hdiffy := (le_abs_self (L.label (L.tree.dfsEquiv i) -
              L.label (L.tree.dfsEquiv ky))).trans (hdiff i ky)
          have hdist_yk : (mapSimpleGraph R.rotation).dist (c i) y =
              (mapSimpleGraph R.rotation).dist (c i) (c ky) := by rw [← hcky]
          rw [hdist_yk] at hdist_y'
          rw [hwalk] at hdist_y'
          omega
  · intro i
    obtain ⟨-, hi, -⟩ := hedge i
    have hc : c ⟨i.1, by have := i.2; have := T.2.1; omega⟩ =
        (v (rightmostLeafProjection L ⟨i.1, by have := i.2; have := hsize; omega⟩)).1 := rfl
    rw [hc]
    exact hi.symm


private lemma corner_eq_iff_sameLeaf (L : WellLabelledPlaneTree) {α : Type*}
    (c : Fin L.tree.size → α)
    (hc : ∀ i j, c i = c j ↔ rightmostLeafProjection L i = rightmostLeafProjection L j)
    (a b : Fin L.tree.size) :
    c a = c b ↔ SameLeaf (wordWalk (treeWord L.tree)) a.1 b.1 := by
  rw [hc a b]
  rcases le_total a.1 b.1 with hab | hba
  · have h := rightmostLeafProjection_eq_iff L (Fin.le_def.mpr hab)
    constructor
    · intro hp
      have hh := h.mp hp
      rw [SameLeaf]
      refine ⟨hh.1, ?_⟩
      intro l hl1 hl2
      exact hh.2 l (by simpa [min_eq_left hab] using hl1)
        (by simpa [max_eq_right hab] using hl2)
    · intro hs
      rw [SameLeaf] at hs
      apply h.mpr
      refine ⟨hs.1, ?_⟩
      intro l hl1 hl2
      exact hs.2 l (by simpa [min_eq_left hab] using hl1)
        (by simpa [max_eq_right hab] using hl2)
  · have h := rightmostLeafProjection_eq_iff L (Fin.le_def.mpr hba)
    constructor
    · intro hp
      apply sameLeaf_comm
      have hh := h.mp hp.symm
      rw [SameLeaf]
      refine ⟨hh.1, ?_⟩
      intro l hl1 hl2
      exact hh.2 l (by simpa [min_eq_left hba] using hl1)
        (by simpa [max_eq_right hba] using hl2)
    · intro hs
      have hs' := sameLeaf_comm hs
      rw [SameLeaf] at hs'
      apply (h.mpr ?_).symm
      refine ⟨hs'.1, ?_⟩
      intro l hl1 hl2
      exact hs'.2 l (by simpa [min_eq_left hba] using hl1)
        (by simpa [max_eq_right hba] using hl2)


private lemma PointedMap.cornerVertex_of_lt {n : ℕ} (m : PointedMap n) {i : ℕ} (hi : i < n) :
    m.cornerVertex i = orbit m.raw.rotation.vertex (bdgjsSourceDart m.raw ⟨i, hi⟩) := by
  unfold PointedMap.cornerVertex
  split_ifs
  · rfl

private lemma PointedMap.cornerVertex_ge {n : ℕ} (m : PointedMap n) {i : ℕ} (hi : n ≤ i) :
    m.cornerVertex i = orbit m.raw.rotation.vertex
      (bdgjsSourceDart m.raw ⟨0, by have := m.one_le_edges; omega⟩) := by
  unfold PointedMap.cornerVertex
  split_ifs with h
  · omega
  · rfl

private lemma mapSpace_bdgjsMap_eq_of_val {n₁ n₂ K₁ K₂ : ℕ}
    (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂)
    (T₁ : LabelledMobileCell n₁ K₁) (T₂ : LabelledMobileCell n₂ K₂)
    (hsz : n₁ = n₂) (hK : K₁ = K₂) (hval : T₁.1 = T₂.1) (ε : Bool) :
    mapSpace (bdgjsMap h1 T₁ ε).1 = mapSpace (bdgjsMap h2 T₂ ε).1 := by
  rcases T₁ with ⟨L₁, h1sz, h1deg⟩
  rcases T₂ with ⟨L₂, h2sz, h2deg⟩
  dsimp only at hval hsz hK
  subst hval
  subst hsz
  subst hK
  rfl

/-- The distances of the map have the usual properties with respect to the labels of its tree. -/
theorem PointedMap.isCornerDist {n : ℕ} (m : PointedMap n) : m.treeCode.IsCornerDist m.cornerDist := by
  classical
  have hn1 : 1 ≤ n := m.one_le_edges
  have hn2 : 2 ≤ n + 1 := Nat.succ_le_succ hn1
  let K : ℕ := orientedVertexCount m - 1
  let T : LabelledMobileCell (n + 1) K := bdgjsTree hn2 m.cell
  let ε : Bool := bdgjsSign hn2 m.cell
  let tc : TreeCode := ⟨T.1, ε⟩
  change tc.IsCornerDist m.cornerDist
  have htc_size : tc.size = n + 1 := T.2.1
  have hcell : bdgjsMap hn2 T ε = m.cell := bdgjsMap_bdgjsTree hn2 m.cell
  have hR : OrientedRootedPointedBipartiteMap.ofRaw m.raw = (bdgjsMap hn2 T ε).1 := by
    rw [hcell]
    exact PointedMap.ofRaw_raw m
  obtain ⟨v, hv_eq, hv_ne, hv_surj, hv_point, hv_diff, hv_bound, hv_sep, hv_source⟩ :=
    exists_corners_source hn2 T ε m.raw hR
  have tc_label_of_lt : ∀ {i : ℕ} (hi : i < tc.size),
      tc.label i = T.1.label (T.1.tree.dfsEquiv ⟨i, hi⟩) := by
    intro i hi
    have h := treeCode_label_eq_of_lt tc hi
    simpa [tc] using h
  have tc_label_zero : ∀ {i : ℕ}, tc.size ≤ i → tc.label i = 0 :=
    fun hi => treeCode_label_eq_zero tc hi
  have hcorner : ∀ k : Fin tc.size, m.cornerVertex k.1 = v k := by
    intro k
    have hk_le : k.1 ≤ n := by
      have := k.2
      have := htc_size
      omega
    by_cases hkn : k.1 < n
    · rw [PointedMap.cornerVertex_of_lt m hkn]
      exact (hv_source ⟨k.1, hkn⟩).symm
    · have hkn' : k.1 = n := by omega
      have hk_term : k = (⟨T.1.tree.size - 1, by have := T.1.tree.size_pos; omega⟩ : Fin T.1.tree.size) := by
        apply Fin.ext
        have hTsize : T.1.tree.size = n + 1 := T.2.1
        simp only [hTsize, hkn']
        omega
      have hk0 : m.cornerVertex k.1 = m.cornerVertex 0 := by
        rw [hkn', PointedMap.cornerVertex_ge m (le_refl n)]
        exact (PointedMap.cornerVertex_of_lt m hn1).symm
      rw [hk0]
      have hc0_eq : v k = v ⟨0, T.1.tree.size_pos⟩ := by
        apply (hv_eq k ⟨0, T.1.tree.size_pos⟩).mpr
        rw [hk_term]
        exact rightmostLeafProjection_terminal T.1
      rw [PointedMap.cornerVertex_of_lt m hn1]
      exact (hc0_eq.trans (hv_source ⟨0, hn1⟩)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold PointedMap.cornerDist
    exact SimpleGraph.dist_self
  · intro i j
    unfold PointedMap.cornerDist
    exact SimpleGraph.dist_comm
  · intro i j l
    unfold PointedMap.cornerDist
    exact (connected_mapSimpleGraph m.raw).dist_triangle
  · intro i j hij hjle l₀ h
    by_cases hjlt : j < tc.size
    · have hilt : i < tc.size := lt_of_le_of_lt hij hjlt
      let iF : Fin tc.size := ⟨i, hilt⟩
      let jF : Fin tc.size := ⟨j, hjlt⟩
      have hijF : iF ≤ jF := Fin.le_def.mpr hij
      have hbound : ∀ k : Fin T.1.tree.size, iF ≤ k → k ≤ jF →
          l₀ ≤ T.1.label (T.1.tree.dfsEquiv k) := by
        intro k hik hkj
        have hk1 : i ≤ k.1 := Fin.le_def.mp hik
        have hk2 : k.1 ≤ j := Fin.le_def.mp hkj
        have hkt : k.1 < tc.size := lt_of_le_of_lt hk2 hjlt
        have hl : l₀ ≤ tc.label k.1 := h k.1 hk1 hk2
        simpa [tc_label_of_lt hkt] using hl
      have hli : tc.label i = T.1.label (T.1.tree.dfsEquiv iF) := tc_label_of_lt hilt
      have hlj : tc.label j = T.1.label (T.1.tree.dfsEquiv jF) := tc_label_of_lt hjlt
      have hci : m.cornerVertex i = v iF := hcorner iF
      have hcj : m.cornerVertex j = v jF := hcorner jF
      have hb := hv_bound iF jF hijF l₀ (Or.inl hbound)
      unfold PointedMap.cornerDist
      rw [hci, hcj, hli, hlj]
      exact hb
    · have hj_eq_size : j = tc.size := le_antisymm hjle (le_of_not_gt hjlt)
      have hjn1 : j = n + 1 := by rw [hj_eq_size, htc_size]
      have hjlabel : tc.label j = 0 := tc_label_zero (by rw [hj_eq_size])
      have hl0 : l₀ ≤ 0 := by
        have hh := h j hij le_rfl
        simpa [hjlabel] using hh
      by_cases hisz : i = tc.size
      · have hin1 : i = n + 1 := by rw [hisz, htc_size]
        have hij_eq : i = j := hisz.trans hj_eq_size.symm
        have hd0 : m.cornerDist i j = 0 := by
          rw [hij_eq]
          unfold PointedMap.cornerDist
          exact SimpleGraph.dist_self
        have hilabel : tc.label i = 0 := tc_label_zero (by rw [hisz])
        rw [hd0, hilabel, hjlabel]
        simp only [Int.ofNat_zero]
        omega
      · have hilt : i < tc.size := lt_of_le_of_ne (le_trans hij hjle) hisz
        let iF : Fin tc.size := ⟨i, hilt⟩
        let lastF : Fin T.1.tree.size :=
          ⟨T.1.tree.size - 1, by have := T.1.tree.size_pos; omega⟩
        have hlast_val : lastF.1 = n := by
          dsimp [lastF]
          have hTsize : T.1.tree.size = n + 1 := T.2.1
          omega
        have hijF : iF ≤ lastF := by
          apply Fin.le_def.mpr
          have hi_le_n : i ≤ n := by
            have := hilt
            have := htc_size
            omega
          rw [hlast_val]
          exact hi_le_n
        have hbound_last : ∀ k : Fin T.1.tree.size, iF ≤ k → k ≤ lastF →
            l₀ ≤ T.1.label (T.1.tree.dfsEquiv k) := by
          intro k hik hkj
          have hk1 : i ≤ k.1 := Fin.le_def.mp hik
          have hk2 : k.1 ≤ T.1.tree.size - 1 := Fin.le_def.mp hkj
          have hTsize : T.1.tree.size = n + 1 := T.2.1
          have hkt : k.1 < tc.size := by
            have := htc_size
            omega
          have hkl : l₀ ≤ tc.label k.1 := h k.1 hk1 (by omega)
          simpa [tc_label_of_lt hkt] using hkl
        have hli : tc.label i = T.1.label (T.1.tree.dfsEquiv iF) := tc_label_of_lt hilt
        have hlast_zero : T.1.label (T.1.tree.dfsEquiv lastF) = 0 :=
          mapLimit_label_terminal T.1 false (by
            have hTsize : T.1.tree.size = n + 1 := T.2.1
            omega)
        have hlast_label : tc.label j = T.1.label (T.1.tree.dfsEquiv lastF) := by
          rw [hjlabel, hlast_zero]
        have hci : m.cornerVertex i = v iF := hcorner iF
        have hcj : m.cornerVertex j = v lastF := by
          have hcorn_last : m.cornerVertex n = v lastF := by
            have h := hcorner lastF
            simpa [hlast_val] using h
          have hcorner_inf : m.cornerVertex (n + 1) = m.cornerVertex n := by
            rw [PointedMap.cornerVertex_ge m (Nat.le_succ n),
              PointedMap.cornerVertex_ge m (le_refl n)]
          rw [hjn1, hcorner_inf]
          exact hcorn_last
        have hb := hv_bound iF lastF hijF l₀ (Or.inl hbound_last)
        unfold PointedMap.cornerDist
        rw [hci, hcj, hli, hlast_label]
        exact hb
  · intro p q hpq hqlt hclosed i l hpi hiq hllt hlout
    have hplt : p < tc.size := lt_of_le_of_lt hpq hqlt
    have hilt : i < tc.size := lt_of_le_of_lt hiq hqlt
    let pF : Fin T.1.tree.size := ⟨p, by have := htc_size; omega⟩
    let qF : Fin T.1.tree.size := ⟨q, by have := htc_size; omega⟩
    let iF : Fin T.1.tree.size := ⟨i, by have := htc_size; omega⟩
    let lF : Fin T.1.tree.size := ⟨l, by have := htc_size; omega⟩
    have hpqF : pF ≤ qF := Fin.le_def.mpr hpq
    have hpiF : pF ≤ iF := Fin.le_def.mpr hpi
    have hiqF : iF ≤ qF := Fin.le_def.mpr hiq
    have hloutF : lF < pF ∨ qF < lF := by
      rcases hlout with hl | hl
      · exact Or.inl (Fin.lt_def.mpr hl)
      · exact Or.inr (Fin.lt_def.mpr hl)
    have hclosedF : ∀ a b : Fin T.1.tree.size, pF ≤ a → a ≤ qF →
        (b < pF ∨ qF < b) → v a = v b → v a = v pF ∨ v a = v qF := by
      intro a b hpa haq hbout hceq
      have hna1 : p ≤ a.1 := Fin.le_def.mp hpa
      have hna2 : a.1 ≤ q := Fin.le_def.mp haq
      have hnb : b.1 < p ∨ q < b.1 := by
        rcases hbout with hb | hb
        · exact Or.inl (Fin.lt_def.mp hb)
        · exact Or.inr (Fin.lt_def.mp hb)
      have hsame : SameLeaf (wordWalk tc.word) a.1 b.1 :=
        (corner_eq_iff_sameLeaf T.1 v hv_eq a b).mp hceq
      have hclose : SameLeaf (wordWalk tc.word) a.1 p ∨
          SameLeaf (wordWalk tc.word) a.1 q :=
        hclosed a.1 b.1 hna1 hna2 b.2 hnb hsame
      rcases hclose with hs | hs
      · exact Or.inl ((corner_eq_iff_sameLeaf T.1 v hv_eq a pF).mpr hs)
      · exact Or.inr ((corner_eq_iff_sameLeaf T.1 v hv_eq a qF).mpr hs)
    have hb := hv_sep pF qF hpqF hclosedF iF lF hpiF hiqF hloutF
    have hli : tc.label i = T.1.label (T.1.tree.dfsEquiv iF) := tc_label_of_lt hilt
    have hlp : tc.label p = T.1.label (T.1.tree.dfsEquiv pF) := tc_label_of_lt hplt
    have hlq : tc.label q = T.1.label (T.1.tree.dfsEquiv qF) := tc_label_of_lt hqlt
    have hci : m.cornerVertex i = v iF := by
      have h := hcorner iF
      simpa [iF] using h
    have hcl : m.cornerVertex l = v lF := by
      have h := hcorner lF
      simpa [lF] using h
    unfold PointedMap.cornerDist
    rw [hci, hcl, hli, hlp, hlq]
    exact hb
  · intro r hr δ κ hκ hclock c hc hmod hdist
    have hMpos : 0 < tc.size := by
      rw [htc_size]
      omega
    let a : ℝ := (√(2 * r))⁻¹
    have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos hr))
    have hspace : tc.space r =
        MeasuredGHSpace.scale a ha (toMeasuredGHSpace (rawMapSpace m.raw)) := by
      unfold TreeCode.space
      have hcond : 2 ≤ tc.tree.tree.size ∧ 0 < r :=
        ⟨by simpa [tc, TreeCode.size] using (show 2 ≤ tc.size from by rw [htc_size]; omega), hr⟩
      rw [dite_eq_left hcond]
      have hmap : mapSpace (bdgjsMap hcond.1 ⟨tc.tree, rfl, rfl⟩ tc.sign).1 =
          toMeasuredGHSpace (rawMapSpace m.raw) := by
        change mapSpace (bdgjsMap hcond.1 ⟨T.1, rfl, rfl⟩ ε).1 = _
        have hsym : mapSpace (bdgjsMap hcond.1 ⟨T.1, rfl, rfl⟩ ε).1 =
            mapSpace (bdgjsMap hn2 T ε).1 :=
          (mapSpace_bdgjsMap_eq_of_val hn2 hcond.1 T ⟨T.1, rfl, rfl⟩
            htc_size.symm T.2.2.symm rfl ε).symm
        rw [hsym, hcell]
        change mapSpace m = toMeasuredGHSpace (rawMapSpace m.raw)
        conv_lhs => rw [← PointedMap.ofRaw_raw m]
        unfold mapSpace
        exact OrientedRootedPointedBipartiteMap.elim_ofRaw _ _ m.raw
      rw [hmap]
    have hpoint : ∀ i < tc.size, m.cornerVertex i ≠ m.raw.point := by
      intro i hi
      have h := hcorner ⟨i, hi⟩
      rw [h]
      exact hv_ne _
    have hinj : ∀ i < tc.size, ∀ i' < tc.size,
        tc.word i = 0 → tc.word i' = 0 →
        m.cornerVertex i = m.cornerVertex i' → i = i' := by
      intro i hi i' hi' hki hki' hvi
      let iF : Fin T.1.tree.size := ⟨i, by exact hi⟩
      let i'F : Fin T.1.tree.size := ⟨i', by exact hi'⟩
      have hkiw : treeWord T.1.tree i = 0 := hki
      have hki'w : treeWord T.1.tree i' = 0 := hki'
      have hvi' : v iF = v i'F := by
        have h1 : m.cornerVertex i = v iF := hcorner ⟨i, hi⟩
        have h2 : m.cornerVertex i' = v i'F := hcorner ⟨i', hi'⟩
        exact h1.symm.trans (hvi.trans h2)
      have hsame := (corner_eq_iff_sameLeaf T.1 v hv_eq iF i'F).mp hvi'
      rw [SameLeaf] at hsame
      rcases lt_trichotomy i i' with hlt | heq | hgt
      · exfalso
        have hstep : wordWalk (treeWord T.1.tree) (i + 1) =
            wordWalk (treeWord T.1.tree) i - 1 :=
          wordWalk_succ_of_zero (treeWord T.1.tree) hkiw
        have hle : wordWalk (treeWord T.1.tree) i ≤ wordWalk (treeWord T.1.tree) (i + 1) := by
          apply hsame.2
          · rw [min_eq_left (le_of_lt hlt)]
            omega
          · rw [max_eq_right (le_of_lt hlt)]
            omega
        omega
      · exact heq
      · exfalso
        have hsame' := sameLeaf_comm hsame
        rw [SameLeaf] at hsame'
        have hstep : wordWalk (treeWord T.1.tree) (i' + 1) =
            wordWalk (treeWord T.1.tree) i' - 1 :=
          wordWalk_succ_of_zero (treeWord T.1.tree) hki'w
        have hle : wordWalk (treeWord T.1.tree) i' ≤ wordWalk (treeWord T.1.tree) (i' + 1) := by
          apply hsame'.2
          · rw [min_eq_left (le_of_lt hgt)]
            omega
          · rw [max_eq_right (le_of_lt hgt)]
            omega
        omega
    have hsurj : ∀ w, w ≠ m.raw.point → ∃ i < tc.size,
        tc.word i = 0 ∧ m.cornerVertex i = w := by
      intro w hw
      obtain ⟨iF, hki, hvi⟩ := hv_surj w hw
      refine ⟨iF.1, ?_, ?_, ?_⟩
      · have h := iF.2
        have := htc_size
        omega
      · simpa [tc, TreeCode.word] using hki
      · exact (hcorner iF).trans hvi
    have hnbr : ∃ i < tc.size,
        (mapSimpleGraph m.raw.rotation).dist (m.cornerVertex i) m.raw.point = 1 := by
      let G := mapSimpleGraph m.raw.rotation
      let u : OrbitClass m.raw.rotation.vertex := m.cornerVertex 0
      have hu : u ≠ m.raw.point := hpoint 0 hMpos
      have hwalk : G.Reachable m.raw.point u :=
        (connected_mapSimpleGraph m.raw) m.raw.point u
      obtain ⟨p, _hp⟩ := hwalk.exists_walk_length_eq_dist
      obtain ⟨w, hadj, _p', _hp'⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hu.symm p
      have hw : w ≠ m.raw.point := hadj.ne'
      obtain ⟨i, hi, _hki, hvi⟩ := hsurj w hw
      refine ⟨i, hi, ?_⟩
      have hdist : G.dist w m.raw.point = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
      calc
        G.dist (m.cornerVertex i) m.raw.point = G.dist w m.raw.point := by rw [hvi]
        _ = 1 := hdist
    have hdist' : ∀ i < tc.size, ∀ l < tc.size, ∀ s u : I,
        (s : ℝ) = i / tc.size → (u : ℝ) = l / tc.size →
        |a * ((mapSimpleGraph m.raw.rotation).dist (m.cornerVertex i) (m.cornerVertex l) : ℕ) -
          c (s, u)| ≤ δ := by
      intro i hi l hl s u hs hu
      have h := hdist i hi l hl s u hs hu
      simpa [a, PointedMap.cornerDist, div_eq_mul_inv, mul_comm] using h
    have hmain := dist_scale_mapSpace_codeSpace_le (l := n) (n := tc.size)
      hMpos m.raw tc.word m.cornerVertex hpoint hinj hsurj hnbr ha hκ hclock c hc hmod hdist'
    rw [hspace]
    exact hmain

private lemma bdgjsMap_val_eq_of_val {n K₁ K₂ : ℕ}
    (h1 : 2 ≤ n) (T₁ : LabelledMobileCell n K₁) (T₂ : LabelledMobileCell n K₂)
    (hval : T₁.1 = T₂.1) (ε₁ ε₂ : Bool) (hε : ε₁ = ε₂) :
    (bdgjsMap h1 T₁ ε₁).1 = (bdgjsMap h1 T₂ ε₂).1 := by
  rcases T₁ with ⟨L₁, h1sz, h1deg⟩
  rcases T₂ with ⟨L₂, h2sz, h2deg⟩
  dsimp only at hval
  subst hval
  subst hε
  have hK : K₁ = K₂ := h1deg.symm.trans h2deg
  subst hK
  rfl

/-- The upper bound of the distances by the labels on the outer arc. -/
theorem PointedMap.cornerDist_le_outer {n : ℕ} (m : PointedMap n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n + 1) {l₀ : ℤ}
    (h : ∀ l, l ≤ n + 1 → (l ≤ i ∨ j ≤ l) → l₀ ≤ m.treeCode.label l) :
    (m.cornerDist i j : ℤ) ≤ m.treeCode.label i + m.treeCode.label j - 2 * l₀ + 2 := by
  classical
  have hn1 : 1 ≤ n := m.one_le_edges
  have hn2 : 2 ≤ n + 1 := Nat.succ_le_succ hn1
  let K : ℕ := orientedVertexCount m - 1
  let T : LabelledMobileCell (n + 1) K := bdgjsTree hn2 m.cell
  let ε : Bool := bdgjsSign hn2 m.cell
  let tc : TreeCode := ⟨T.1, ε⟩
  change (m.cornerDist i j : ℤ) ≤ tc.label i + tc.label j - 2 * l₀ + 2
  have htc_eq : m.treeCode = tc := rfl
  have htc_size : tc.size = n + 1 := T.2.1
  have hcell : bdgjsMap hn2 T ε = m.cell := bdgjsMap_bdgjsTree hn2 m.cell
  have hR : OrientedRootedPointedBipartiteMap.ofRaw m.raw = (bdgjsMap hn2 T ε).1 := by
    rw [hcell]
    exact PointedMap.ofRaw_raw m
  obtain ⟨v, hv_eq, hv_ne, hv_surj, hv_point, hv_diff, hv_bound, hv_sep, hv_source⟩ :=
    exists_corners_source hn2 T ε m.raw hR
  have tc_label_of_lt : ∀ {k : ℕ} (hk : k < tc.size),
      tc.label k = T.1.label (T.1.tree.dfsEquiv ⟨k, hk⟩) := by
    intro k hk
    have h := treeCode_label_eq_of_lt tc hk
    simpa [tc] using h
  have hcorner : ∀ k : Fin tc.size, m.cornerVertex k.1 = v k := by
    intro k
    have hk_le : k.1 ≤ n := by
      have := k.2
      have := htc_size
      omega
    by_cases hkn : k.1 < n
    · rw [PointedMap.cornerVertex_of_lt m hkn]
      exact (hv_source ⟨k.1, hkn⟩).symm
    · have hkn' : k.1 = n := by omega
      have hk_term : k = (⟨T.1.tree.size - 1, by have := T.1.tree.size_pos; omega⟩ : Fin T.1.tree.size) := by
        apply Fin.ext
        have hTsize : T.1.tree.size = n + 1 := T.2.1
        simp only [hTsize, hkn']
        omega
      have hk0 : m.cornerVertex k.1 = m.cornerVertex 0 := by
        rw [hkn', PointedMap.cornerVertex_ge m (le_refl n)]
        exact (PointedMap.cornerVertex_of_lt m hn1).symm
      rw [hk0]
      have hc0_eq : v k = v ⟨0, T.1.tree.size_pos⟩ := by
        apply (hv_eq k ⟨0, T.1.tree.size_pos⟩).mpr
        rw [hk_term]
        exact rightmostLeafProjection_terminal T.1
      rw [PointedMap.cornerVertex_of_lt m hn1]
      exact (hc0_eq.trans (hv_source ⟨0, hn1⟩)).symm
  have hzero : l₀ ≤ 0 := by
    have hh := h (n + 1) le_rfl (Or.inr hj)
    have hz : tc.label (n + 1) = 0 := treeCode_label_eq_zero tc (by rw [htc_size])
    simpa [htc_eq, hz] using hh
  by_cases hjlt : j < tc.size
  · have hilt : i < tc.size := lt_of_le_of_lt hij hjlt
    let iF : Fin tc.size := ⟨i, hilt⟩
    let jF : Fin tc.size := ⟨j, hjlt⟩
    have hijF : iF ≤ jF := Fin.le_def.mpr hij
    have hbound : ∀ k : Fin T.1.tree.size, jF ≤ k ∨ k ≤ iF →
        l₀ ≤ T.1.label (T.1.tree.dfsEquiv k) := by
      intro k hk
      have hk_le_n : k.1 ≤ n := by
        have hklt := k.2
        have hTsize : T.1.tree.size = n + 1 := T.2.1
        omega
      have hk_pred : k.1 ≤ i ∨ j ≤ k.1 := by
        rcases hk with hk | hk
        · right; exact Fin.le_def.mp hk
        · left; exact Fin.le_def.mp hk
      have hh := h k.1 (by omega) hk_pred
      have hh' : l₀ ≤ tc.label k.1 := by simpa [htc_eq] using hh
      have hkt : k.1 < tc.size := by
        have := htc_size
        omega
      rwa [tc_label_of_lt hkt] at hh' 
    have hbound' : ∀ k : Fin T.1.tree.size, k ≤ iF ∨ jF ≤ k →
        l₀ ≤ T.1.label (T.1.tree.dfsEquiv k) := by
      intro k hk
      exact hbound k (by rcases hk with hk | hk; exact Or.inr hk; exact Or.inl hk)
    have hli : tc.label i = T.1.label (T.1.tree.dfsEquiv iF) := tc_label_of_lt hilt
    have hlj : tc.label j = T.1.label (T.1.tree.dfsEquiv jF) := tc_label_of_lt hjlt
    have hci : m.cornerVertex i = v iF := hcorner iF
    have hcj : m.cornerVertex j = v jF := hcorner jF
    have hb := hv_bound iF jF hijF l₀ (Or.inr hbound')
    unfold PointedMap.cornerDist
    rw [hci, hcj, hli, hlj]
    exact hb
  · have hj_eq_size : j = tc.size := le_antisymm (by rwa [htc_size]) (le_of_not_gt hjlt)
    have hjn1 : j = n + 1 := by rw [hj_eq_size, htc_size]
    have hjlabel : tc.label j = 0 := treeCode_label_eq_zero tc (by rw [hj_eq_size])
    by_cases hisz : i = tc.size
    · have hij_eq : i = j := hisz.trans hj_eq_size.symm
      have hd0 : m.cornerDist i j = 0 := by
        rw [hij_eq]
        unfold PointedMap.cornerDist
        exact SimpleGraph.dist_self
      have hilabel : tc.label i = 0 := treeCode_label_eq_zero tc (by rw [hisz])
      rw [hd0, hilabel, hjlabel]
      simp only [Int.ofNat_zero]
      omega
    · have hile : i ≤ tc.size := by omega
      have hisz' : i ≠ tc.size := hisz
      have hilt : i < tc.size := lt_of_le_of_ne hile hisz' 
      let iF : Fin tc.size := ⟨i, hilt⟩
      let lastF : Fin T.1.tree.size :=
        ⟨T.1.tree.size - 1, by have := T.1.tree.size_pos; omega⟩
      have hlast_val : lastF.1 = n := by
        dsimp [lastF]
        have hTsize : T.1.tree.size = n + 1 := T.2.1
        omega
      have hijF : iF ≤ lastF := by
        apply Fin.le_def.mpr
        have hi_le_n : i ≤ n := by
          have := hilt
          have := htc_size
          omega
        rw [hlast_val]
        exact hi_le_n
      have hlast_zero : T.1.label (T.1.tree.dfsEquiv lastF) = 0 :=
        mapLimit_label_terminal T.1 false (by
          have hTsize : T.1.tree.size = n + 1 := T.2.1
          omega)
      have hbound' : ∀ k : Fin T.1.tree.size, k ≤ iF ∨ lastF ≤ k →
          l₀ ≤ T.1.label (T.1.tree.dfsEquiv k) := by
        intro k hk
        rcases hk with hk | hk
        · have hk1 : k.1 ≤ i := Fin.le_def.mp hk
          have hh := h k.1 (by have := k.2; have := T.2.1; omega) (Or.inl hk1)
          have hh' : l₀ ≤ tc.label k.1 := by simpa [htc_eq] using hh
          have hkt : k.1 < tc.size := by have := k.2; have := htc_size; omega
          rwa [tc_label_of_lt hkt] at hh' 
        · have hk_eq : k = lastF := by
            apply Fin.ext
            dsimp [lastF]
            have := k.2
            have := Fin.le_def.mp hk
            have := hlast_val
            have hTsize : T.1.tree.size = n + 1 := T.2.1
            omega
          rw [hk_eq]
          exact hlast_zero ▸ hzero
      have hli : tc.label i = T.1.label (T.1.tree.dfsEquiv iF) := tc_label_of_lt hilt
      have hlast_label : tc.label j = T.1.label (T.1.tree.dfsEquiv lastF) := by
        rw [hjlabel, hlast_zero]
      have hci : m.cornerVertex i = v iF := hcorner iF
      have hcj : m.cornerVertex j = v lastF := by
        have hcorn_last : m.cornerVertex n = v lastF := by
          have h := hcorner lastF
          simpa [hlast_val] using h
        have hcorner_inf : m.cornerVertex (n + 1) = m.cornerVertex n := by
          rw [PointedMap.cornerVertex_ge m (Nat.le_succ n),
            PointedMap.cornerVertex_ge m (le_refl n)]
        rw [hjn1, hcorner_inf]
        exact hcorn_last
      have hb := hv_bound iF lastF hijF l₀ (Or.inr hbound')
      unfold PointedMap.cornerDist
      rw [hci, hcj, hli, hlast_label]
      exact hb

/-- The distances depend on the map only through its tree and its sign, and extend to all labelled trees with the same
properties. -/
private lemma treeCode_cornerDist_eq {n₁ n₂ : ℕ} (m₁ : PointedMap n₁) (m₂ : PointedMap n₂)
    (h : m₁.treeCode = m₂.treeCode) : m₁.cornerDist = m₂.cornerDist := by
  have hs1 := PointedMap.size_treeCode m₁
  have hs2 := PointedMap.size_treeCode m₂
  rw [h] at hs1
  have hn : n₁ = n₂ := by omega
  subst hn
  have hH : 2 ≤ n₁ + 1 := Nat.succ_le_succ m₁.one_le_edges
  let T₁ : LabelledMobileCell (n₁ + 1) (orientedVertexCount m₁ - 1) := bdgjsTree hH m₁.cell
  let T₂ : LabelledMobileCell (n₁ + 1) (orientedVertexCount m₂ - 1) := bdgjsTree hH m₂.cell
  have htree : T₁.1 = T₂.1 := congrArg TreeCode.tree h
  have hsign : bdgjsSign hH m₁.cell = bdgjsSign hH m₂.cell := congrArg TreeCode.sign h
  have hm : m₁ = m₂ := by
    have hm1 : (bdgjsMap hH T₁ (bdgjsSign hH m₁.cell)).1 = m₁ := by
      rw [bdgjsMap_bdgjsTree hH m₁.cell]
      rfl
    have hm2 : (bdgjsMap hH T₂ (bdgjsSign hH m₂.cell)).1 = m₂ := by
      rw [bdgjsMap_bdgjsTree hH m₂.cell]
      rfl
    rw [← hm1, ← hm2]
    exact bdgjsMap_val_eq_of_val hH T₁ T₂ htree _ _ hsign
  rw [hm]

private noncomputable def treeCodeCornerDist (t : TreeCode) : ℕ → ℕ → ℕ :=
  if h : ∃ p : Σ n, PointedMap n, p.2.treeCode = t then
    h.choose.2.cornerDist
  else if ht : 2 ≤ t.size then
    Classical.choose (TreeCode.exists_isCornerDist t ht)
  else fun _ _ => 0

theorem exists_cornerDist_treeCode : ∃ d : TreeCode → ℕ → ℕ → ℕ, (∀ t : TreeCode, 2 ≤ t.size → t.IsCornerDist (d t)) ∧
    ∀ (n : ℕ) (m : PointedMap n), d m.treeCode = m.cornerDist := by
  refine ⟨treeCodeCornerDist, ?_, ?_⟩
  · intro t ht
    unfold treeCodeCornerDist
    by_cases h : ∃ p : Σ n, PointedMap n, p.2.treeCode = t
    · rw [dite_eq_left h]
      have hspec : h.choose.2.treeCode = t := h.choose_spec
      have hh := PointedMap.isCornerDist h.choose.2
      rw [hspec] at hh
      exact hh
    · rw [dite_eq_right h, dite_eq_left ht]
      exact Classical.choose_spec (TreeCode.exists_isCornerDist t ht)
  · intro n m
    unfold treeCodeCornerDist
    have h : ∃ p : Σ k, PointedMap k, p.2.treeCode = m.treeCode := ⟨⟨n, m⟩, rfl⟩
    rw [dite_eq_left h]
    exact treeCode_cornerDist_eq h.choose.2 m h.choose_spec

end LevyMaps
