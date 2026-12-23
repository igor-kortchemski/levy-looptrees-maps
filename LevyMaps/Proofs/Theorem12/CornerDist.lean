module

public import LevyMaps.Proofs.Theorem12.TreeCode

/-!
# The distances between the vertices of a map listed by its tree
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval

private lemma treeCode_list_ofFn_get {n : ℕ} {f g : Fin n → ℤ}
    (h : List.ofFn f = List.ofFn g) (i : Fin n) : f i = g i := by
  have hget := congrArg (fun l : List ℤ => l[i.1]?) h
  have hf : (List.ofFn f)[i.1]? = some (f i) := by
    rw [List.getElem?_eq_getElem (by simp [i.2]), List.getElem_ofFn]
  have hg : (List.ofFn g)[i.1]? = some (g i) := by
    rw [List.getElem?_eq_getElem (by simp [i.2]), List.getElem_ofFn]
  rw [hf, hg] at hget
  exact Option.some.inj hget

private noncomputable def treeCodeCode (t : TreeCode) : (ℕ × List ℤ) × Bool :=
  ((Encodable.encode t.tree.tree,
    List.ofFn fun i : Fin t.tree.tree.size =>
      t.tree.label (t.tree.tree.dfsEquiv i)), t.sign)

private lemma treeCodeCode_injective : Function.Injective treeCodeCode := by
  intro a b h
  cases a with | mk A sa =>
  cases b with | mk B sb =>
  simp only [treeCodeCode, Prod.mk.injEq] at h
  rcases h with ⟨⟨hcode, hlab⟩, hsign⟩
  have htree : A.tree = B.tree := Encodable.encode_injective hcode
  cases A with | mk ta la la0 la1 la2 la3 =>
  cases B with | mk tb lb lb0 lb1 lb2 lb3 =>
  dsimp only at htree hlab
  subst htree
  have hlabels : la = lb := by
    funext u
    obtain ⟨i, hi⟩ := ta.dfsEquiv.surjective u
    rw [← hi]
    exact treeCode_list_ofFn_get hlab i
  subst hlabels
  subst hsign
  rfl

private lemma treeCode_label_eq_of_lt (t : TreeCode) {i : ℕ} (hi : i < t.size) :
    t.label i = t.tree.label (t.tree.tree.dfsEquiv ⟨i, by simpa [TreeCode.size] using hi⟩) := by
  simp only [TreeCode.label, TreeCode.size] at hi ⊢
  rw [dite_eq_left hi]

private lemma treeCode_label_eq_zero (t : TreeCode) {i : ℕ} (hi : t.size ≤ i) :
    t.label i = 0 := by
  have hnot : ¬ i < t.tree.tree.size := by
    simpa [TreeCode.size] using not_lt.mpr hi
  simp [TreeCode.label, hnot]

private noncomputable def mapLimitRawMap (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) : RawOrientedPointedMap (L.tree.size - 1) :=
  Classical.choose (OrientedRootedPointedBipartiteMap.ofRaw_surjective
    (m := L.tree.size - 1) (bdgjsMap h2 ⟨L, rfl, rfl⟩ ε).1)

private lemma mapLimitRawMap_ofRaw (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) :
    OrientedRootedPointedBipartiteMap.ofRaw (mapLimitRawMap L ε h2) =
      (bdgjsMap h2 ⟨L, rfl, rfl⟩ ε).1 := by
  exact Classical.choose_spec (OrientedRootedPointedBipartiteMap.ofRaw_surjective
    (m := L.tree.size - 1) (bdgjsMap h2 ⟨L, rfl, rfl⟩ ε).1)

private noncomputable def mapLimitCorners (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) :
    Fin L.tree.size → OrbitClass (mapLimitRawMap L ε h2).rotation.vertex :=
  (exists_corners h2 ⟨L, rfl, rfl⟩ ε (mapLimitRawMap L ε h2)
    (mapLimitRawMap_ofRaw L ε h2)).choose

private noncomputable def mapLimitCornerAt (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (i : ℕ) :
    OrbitClass (mapLimitRawMap L ε h2).rotation.vertex :=
  if hi : i < L.tree.size then mapLimitCorners L ε h2 ⟨i, hi⟩
  else mapLimitCorners L ε h2 ⟨0, L.tree.size_pos⟩

private noncomputable def mapLimitDn (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (i l : ℕ) : ℕ :=
  (mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
    (mapLimitCornerAt L ε h2 i) (mapLimitCornerAt L ε h2 l)

private lemma mapLimit_corners_eq_iff (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (i j : Fin L.tree.size) :
    mapLimitCorners L ε h2 i = mapLimitCorners L ε h2 j ↔
      rightmostLeafProjection L i = rightmostLeafProjection L j :=
  (exists_corners h2 ⟨L, rfl, rfl⟩ ε (mapLimitRawMap L ε h2)
    (mapLimitRawMap_ofRaw L ε h2)).choose_spec.1 i j

private lemma mapLimit_corners_ne_point (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (i : Fin L.tree.size) :
    mapLimitCorners L ε h2 i ≠ (mapLimitRawMap L ε h2).point :=
  (exists_corners h2 ⟨L, rfl, rfl⟩ ε (mapLimitRawMap L ε h2)
    (mapLimitRawMap_ofRaw L ε h2)).choose_spec.2.1 i

private lemma mapLimit_corners_surj (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (w : OrbitClass (mapLimitRawMap L ε h2).rotation.vertex)
    (hw : w ≠ (mapLimitRawMap L ε h2).point) :
    ∃ i : Fin L.tree.size, treeWord L.tree i = 0 ∧ mapLimitCorners L ε h2 i = w :=
  (exists_corners h2 ⟨L, rfl, rfl⟩ ε (mapLimitRawMap L ε h2)
    (mapLimitRawMap_ofRaw L ε h2)).choose_spec.2.2.1 w hw

private lemma mapLimit_corners_point_dist (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (i : Fin L.tree.size) :
    ((mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
        (mapLimitCorners L ε h2 i) (mapLimitRawMap L ε h2).point : ℤ) =
      L.label (L.tree.dfsEquiv i) - minLabel L + 1 :=
  (exists_corners h2 ⟨L, rfl, rfl⟩ ε (mapLimitRawMap L ε h2)
    (mapLimitRawMap_ofRaw L ε h2)).choose_spec.2.2.2.1 i

private lemma mapLimit_corners_label_dist (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (i j : Fin L.tree.size) :
    |L.label (L.tree.dfsEquiv i) - L.label (L.tree.dfsEquiv j)| ≤
      ((mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
        (mapLimitCorners L ε h2 i) (mapLimitCorners L ε h2 j) : ℤ) :=
  (exists_corners h2 ⟨L, rfl, rfl⟩ ε (mapLimitRawMap L ε h2)
    (mapLimitRawMap_ofRaw L ε h2)).choose_spec.2.2.2.2.1 i j

private lemma mapLimit_corners_bound_int (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (i j : Fin L.tree.size) (hij : i ≤ j) (m : ℤ)
    (hm : (∀ k, i ≤ k → k ≤ j → m ≤ L.label (L.tree.dfsEquiv k)) ∨
      ∀ k, k ≤ i ∨ j ≤ k → m ≤ L.label (L.tree.dfsEquiv k)) :
    ((mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
        (mapLimitCorners L ε h2 i) (mapLimitCorners L ε h2 j) : ℤ) ≤
      L.label (L.tree.dfsEquiv i) + L.label (L.tree.dfsEquiv j) - 2 * m + 2 :=
  (exists_corners h2 ⟨L, rfl, rfl⟩ ε (mapLimitRawMap L ε h2)
    (mapLimitRawMap_ofRaw L ε h2)).choose_spec.2.2.2.2.2.1 i j hij m hm

private lemma mapLimit_corners_sep (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (p q : Fin L.tree.size) (hpq : p ≤ q)
    (hclosed : ∀ i j : Fin L.tree.size, p ≤ i → i ≤ q → (j < p ∨ q < j) →
      mapLimitCorners L ε h2 i = mapLimitCorners L ε h2 j →
      mapLimitCorners L ε h2 i = mapLimitCorners L ε h2 p ∨
        mapLimitCorners L ε h2 i = mapLimitCorners L ε h2 q)
    (i j : Fin L.tree.size) (hpi : p ≤ i) (hiq : i ≤ q) (hjout : j < p ∨ q < j) :
    L.label (L.tree.dfsEquiv i) -
        max (L.label (L.tree.dfsEquiv p)) (L.label (L.tree.dfsEquiv q)) ≤
      ((mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
        (mapLimitCorners L ε h2 i) (mapLimitCorners L ε h2 j) : ℤ) := by
  have hsep := (exists_corners h2 ⟨L, rfl, rfl⟩ ε (mapLimitRawMap L ε h2)
    (mapLimitRawMap_ofRaw L ε h2)).choose_spec.2.2.2.2.2.2 p q hpq
  exact hsep (fun i j hpi hiq hjout hceq => hclosed i j hpi hiq hjout hceq)
    i j hpi hiq hjout

private lemma mapLimit_corners_terminal (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) :
    mapLimitCorners L ε h2 ⟨L.tree.size - 1, by have := L.tree.size_pos; omega⟩ =
      mapLimitCorners L ε h2 ⟨0, L.tree.size_pos⟩ := by
  apply (mapLimit_corners_eq_iff L ε h2 _ _).mpr
  exact rightmostLeafProjection_terminal L

private lemma mapLimit_cornerAt_eq_last_of_ge (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (i : ℕ) (hi : L.tree.size ≤ i) :
    mapLimitCornerAt L ε h2 i =
      mapLimitCornerAt L ε h2 (L.tree.size - 1) := by
  have hi0 : mapLimitCornerAt L ε h2 i = mapLimitCorners L ε h2 ⟨0, L.tree.size_pos⟩ := by
    simp only [mapLimitCornerAt, not_lt.mpr hi, dite_false]
  have hlast' : L.tree.size - 1 < L.tree.size := by have := L.tree.size_pos; omega
  have hiLast : mapLimitCornerAt L ε h2 (L.tree.size - 1) =
      mapLimitCorners L ε h2 ⟨L.tree.size - 1, hlast'⟩ := by
    simp only [mapLimitCornerAt, hlast', dite_true]
  rw [hi0, hiLast]
  exact (mapLimit_corners_terminal L ε h2).symm

private lemma mapLimit_dn_self (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (i : ℕ) : mapLimitDn L ε h2 i i = 0 := by
  simp [mapLimitDn]

private lemma mapLimit_dn_comm (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (i j : ℕ) :
    mapLimitDn L ε h2 i j = mapLimitDn L ε h2 j i := by
  unfold mapLimitDn
  exact SimpleGraph.dist_comm

private lemma mapLimit_dn_triangle (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (i j k : ℕ) :
    mapLimitDn L ε h2 i k ≤ mapLimitDn L ε h2 i j + mapLimitDn L ε h2 j k := by
  unfold mapLimitDn
  exact (connected_mapSimpleGraph (mapLimitRawMap L ε h2)).dist_triangle

private lemma mapLimit_dn_eq_corners_of_lt {L : WellLabelledPlaneTree} {ε : Bool}
    {h2 : 2 ≤ L.tree.size} {i l : ℕ} (hi : i < L.tree.size) (hl : l < L.tree.size) :
    mapLimitDn L ε h2 i l =
      (mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
        (mapLimitCorners L ε h2 ⟨i, hi⟩) (mapLimitCorners L ε h2 ⟨l, hl⟩) := by
  simp [mapLimitDn, mapLimitCornerAt, hi, hl]

private lemma mapLimit_dn_eq_terminal_right {L : WellLabelledPlaneTree} {ε : Bool}
    {h2 : 2 ≤ L.tree.size} {i l : ℕ} (hl : L.tree.size ≤ l) :
    mapLimitDn L ε h2 i l = mapLimitDn L ε h2 i (L.tree.size - 1) := by
  unfold mapLimitDn
  rw [mapLimit_cornerAt_eq_last_of_ge L ε h2 l hl]

private lemma mapLimit_label_terminal (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) :
    L.label (L.tree.dfsEquiv ⟨L.tree.size - 1, by have := L.tree.size_pos; omega⟩) = 0 := by
  let last : Fin L.tree.size := ⟨L.tree.size - 1, by have := L.tree.size_pos; omega⟩
  let zero : Fin L.tree.size := ⟨0, L.tree.size_pos⟩
  have hc : mapLimitCorners L ε h2 last = mapLimitCorners L ε h2 zero :=
    mapLimit_corners_terminal L ε h2
  have hdist : ((mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
      (mapLimitCorners L ε h2 last) (mapLimitCorners L ε h2 zero) : ℤ) = 0 := by
    rw [hc]
    simp
  have habs := mapLimit_corners_label_dist L ε h2 last zero
  rw [hdist] at habs
  have hzeroabs : |L.label (L.tree.dfsEquiv last) -
      L.label (L.tree.dfsEquiv zero)| = 0 :=
    le_antisymm habs (abs_nonneg _)
  have heq : L.label (L.tree.dfsEquiv last) = L.label (L.tree.dfsEquiv zero) :=
    sub_eq_zero.mp (abs_eq_zero.mp hzeroabs)
  have hrootVal : (L.tree.dfsEquiv zero).1 = [] :=
    BGW.PlaneTree.dfsEquiv_zero_val L.tree
  have hrootEq : L.tree.dfsEquiv zero =
      ⟨[], BGW.PlaneTree.isVertex_nil L.tree⟩ := Subtype.ext hrootVal
  have hroot : L.label (L.tree.dfsEquiv zero) = 0 := by
    rw [hrootEq]
    exact L.label_root
  exact heq.trans hroot

private lemma sameLeaf_comm {w : ℕ → ℤ} {i j : ℕ} (h : SameLeaf w i j) :
    SameLeaf w j i := by
  refine ⟨h.1.symm, ?_⟩
  intro l hl1 hl2
  have h1 : min i j ≤ l := by simpa [min_comm] using hl1
  have h2 : l ≤ max i j := by simpa [max_comm] using hl2
  have hle := h.2 l h1 h2
  simpa [h.1] using hle

private lemma mapLimit_corners_eq_iff_sameLeaf (L : WellLabelledPlaneTree) (ε : Bool)
    (h2 : 2 ≤ L.tree.size) (a b : Fin L.tree.size) :
    mapLimitCorners L ε h2 a = mapLimitCorners L ε h2 b ↔
      SameLeaf (wordWalk (treeWord L.tree)) a.1 b.1 := by
  rw [mapLimit_corners_eq_iff L ε h2 a b]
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

private lemma wordWalk_succ_of_zero (k : ℕ → ℕ) {i : ℕ} (hk : k i = 0) :
    wordWalk k (i + 1) = wordWalk k i - 1 := by
  unfold wordWalk
  rw [Finset.sum_range_succ, hk]
  simp
  ring

private lemma mapLimitDn_div_sqrt {L : WellLabelledPlaneTree} {ε : Bool}
    {h2 : 2 ≤ L.tree.size} (r : ℝ) (i l : ℕ) :
    (mapLimitDn L ε h2 i l : ℝ) / √(2 * r) =
      (√(2 * r))⁻¹ *
        (((mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
          (mapLimitCornerAt L ε h2 i) (mapLimitCornerAt L ε h2 l) : ℕ) : ℝ) := by
  calc
    (mapLimitDn L ε h2 i l : ℝ) / √(2 * r)
        = (mapLimitDn L ε h2 i l : ℝ) * (√(2 * r))⁻¹ := rfl
    _ = (√(2 * r))⁻¹ * (mapLimitDn L ε h2 i l : ℝ) := mul_comm _ _
    _ = (√(2 * r))⁻¹ *
        (((mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
          (mapLimitCornerAt L ε h2 i) (mapLimitCornerAt L ε h2 l) : ℕ) : ℝ) := rfl

/-- The labelled trees form a countable set. -/
instance TreeCode.countable : Countable TreeCode := by
  exact treeCodeCode_injective.countable

/-- The vertices of the map of a labelled tree, listed by the positions of the tree, have distances with the
properties above. -/
theorem TreeCode.exists_isCornerDist (t : TreeCode) (ht : 2 ≤ t.size) : ∃ d, t.IsCornerDist d := by
  let L := t.tree
  let ε := t.sign
  have h2 : 2 ≤ L.tree.size := by simpa [L, TreeCode.size] using ht
  have hsizeL : L.tree.size = t.size := by simp [L, TreeCode.size]
  let R := mapLimitRawMap L ε h2
  let v : ℕ → OrbitClass R.rotation.vertex := mapLimitCornerAt L ε h2
  have hpoint : ∀ i < t.size, v i ≠ R.point := by
    intro i hi
    have hiL : i < L.tree.size := by simpa [L, TreeCode.size] using hi
    have hv : v i = mapLimitCorners L ε h2 ⟨i, hiL⟩ := by
      simp [v, mapLimitCornerAt, hiL]
    rw [hv]
    simpa [R] using mapLimit_corners_ne_point L ε h2 ⟨i, hiL⟩
  have hinj : ∀ i < t.size, ∀ i' < t.size, t.word i = 0 → t.word i' = 0 →
      v i = v i' → i = i' := by
    intro i hi i' hi' hki hki' hvi
    have hiL : i < L.tree.size := by simpa [L, TreeCode.size] using hi
    have hi'L : i' < L.tree.size := by simpa [L, TreeCode.size] using hi'
    have hkiw : treeWord L.tree i = 0 := by simpa [L, TreeCode.word] using hki
    have hki'w : treeWord L.tree i' = 0 := by simpa [L, TreeCode.word] using hki'
    have hci : v i = mapLimitCorners L ε h2 ⟨i, hiL⟩ := by
      simp [v, mapLimitCornerAt, hiL]
    have hci' : v i' = mapLimitCorners L ε h2 ⟨i', hi'L⟩ := by
      simp [v, mapLimitCornerAt, hi'L]
    have hcorn : mapLimitCorners L ε h2 ⟨i, hiL⟩ =
        mapLimitCorners L ε h2 ⟨i', hi'L⟩ := by
      calc
        mapLimitCorners L ε h2 ⟨i, hiL⟩ = v i := hci.symm
        _ = v i' := hvi
        _ = mapLimitCorners L ε h2 ⟨i', hi'L⟩ := hci'
    have hsame := (mapLimit_corners_eq_iff_sameLeaf L ε h2 ⟨i, hiL⟩ ⟨i', hi'L⟩).mp hcorn
    rw [SameLeaf] at hsame
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · exfalso
      have hstep : wordWalk (treeWord L.tree) (i + 1) =
          wordWalk (treeWord L.tree) i - 1 :=
        wordWalk_succ_of_zero (treeWord L.tree) hkiw
      have hle : wordWalk (treeWord L.tree) i ≤ wordWalk (treeWord L.tree) (i + 1) := by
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
      have hstep : wordWalk (treeWord L.tree) (i' + 1) =
          wordWalk (treeWord L.tree) i' - 1 :=
        wordWalk_succ_of_zero (treeWord L.tree) hki'w
      have hle : wordWalk (treeWord L.tree) i' ≤ wordWalk (treeWord L.tree) (i' + 1) := by
        apply hsame'.2
        · rw [min_eq_left (le_of_lt hgt)]
          omega
        · rw [max_eq_right (le_of_lt hgt)]
          omega
      omega
  have hsurj : ∀ w, w ≠ R.point → ∃ i < t.size, t.word i = 0 ∧ v i = w := by
    intro w hw
    have hw' : w ≠ (mapLimitRawMap L ε h2).point := by simpa [R] using hw
    obtain ⟨i, hki, hci⟩ := mapLimit_corners_surj L ε h2 w hw'
    refine ⟨i.1, ?_, ?_, ?_⟩
    · simp [L, TreeCode.size]
    · simpa [L, TreeCode.word] using hki
    · have hv : v i.1 = mapLimitCorners L ε h2 i := by
        simp [v, mapLimitCornerAt, i.2]
      rw [hv]
      exact hci
  have hnbr : ∃ i < t.size, (mapSimpleGraph R.rotation).dist (v i) R.point = 1 := by
    let G := mapSimpleGraph R.rotation
    let u : OrbitClass R.rotation.vertex := mapLimitCorners L ε h2 ⟨0, L.tree.size_pos⟩
    have hu : u ≠ R.point := by
      simpa [u, R] using mapLimit_corners_ne_point L ε h2 ⟨0, L.tree.size_pos⟩
    have hwalk : G.Reachable R.point u := (connected_mapSimpleGraph R) R.point u
    obtain ⟨p, _hp⟩ := hwalk.exists_walk_length_eq_dist
    obtain ⟨w, hadj, _p', _hp'⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hu.symm p
    have hw : w ≠ R.point := hadj.ne'
    obtain ⟨i, hi, _hki, hvi⟩ := hsurj w hw
    refine ⟨i, hi, ?_⟩
    have hdist : G.dist w R.point = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
    calc
      G.dist (v i) R.point = G.dist w R.point := by rw [hvi]
      _ = 1 := hdist

  refine ⟨mapLimitDn L ε h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact mapLimit_dn_self L ε h2 i
  · intro i j
    exact mapLimit_dn_comm L ε h2 i j
  · intro i j l
    exact mapLimit_dn_triangle L ε h2 i j l
  · intro i j hij hjle m hm
    by_cases hjlt : j < t.size
    · have hilt : i < t.size := lt_of_le_of_lt hij hjlt
      let iF : Fin L.tree.size := ⟨i, by simpa [L, TreeCode.size] using hilt⟩
      let jF : Fin L.tree.size := ⟨j, by simpa [L, TreeCode.size] using hjlt⟩
      have hijF : iF ≤ jF := Fin.le_def.mpr hij
      have hmF : ∀ k : Fin L.tree.size, iF ≤ k → k ≤ jF →
          m ≤ L.label (L.tree.dfsEquiv k) := by
        intro k hik hkj
        have hk1 : i ≤ k.1 := Fin.le_def.mp hik
        have hk2 : k.1 ≤ j := Fin.le_def.mp hkj
        have hkt : k.1 < t.size := lt_of_le_of_lt hk2 hjlt
        have h := hm k.1 hk1 hk2
        rwa [treeCode_label_eq_of_lt t hkt] at h
      have hb := mapLimit_corners_bound_int L ε h2 iF jF hijF m (Or.inl hmF)
      have hd : mapLimitDn L ε h2 i j =
          (mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
            (mapLimitCorners L ε h2 iF) (mapLimitCorners L ε h2 jF) :=
        mapLimit_dn_eq_corners_of_lt (L := L) (ε := ε) (h2 := h2)
          (i := i) (l := j) (by simpa [iF, L, TreeCode.size] using hilt)
          (by simpa [jF, L, TreeCode.size] using hjlt)
      calc
        (mapLimitDn L ε h2 i j : ℤ)
            = ((mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
                (mapLimitCorners L ε h2 iF) (mapLimitCorners L ε h2 jF) : ℤ) := by
              rw [hd]
        _ ≤ L.label (L.tree.dfsEquiv iF) + L.label (L.tree.dfsEquiv jF) - 2 * m + 2 := hb
        _ = t.label i + t.label j - 2 * m + 2 := by
              rw [treeCode_label_eq_of_lt t hilt, treeCode_label_eq_of_lt t hjlt]
    · have hjeq : j = t.size := by omega
      subst j
      by_cases his : i = t.size
      · subst i
        have hself : mapLimitDn L ε h2 t.size t.size = 0 :=
          mapLimit_dn_self L ε h2 t.size
        have hzero : t.label t.size = 0 := treeCode_label_eq_zero t le_rfl
        have hm0 : m ≤ 0 := by
          have h := hm t.size le_rfl le_rfl
          rwa [hzero] at h
        rw [hself, hzero]
        simp only [Int.ofNat_zero]
        omega
      · have hilt : i < t.size := lt_of_le_of_ne hij his
        have hleLast : i ≤ t.size - 1 := by omega
        let iF : Fin L.tree.size := ⟨i, by simpa [L, TreeCode.size] using hilt⟩
        let lastF : Fin L.tree.size :=
          ⟨t.size - 1, by omega⟩
        have hmLast : ∀ k : Fin L.tree.size, iF ≤ k → k ≤ lastF →
            m ≤ L.label (L.tree.dfsEquiv k) := by
          intro k hik hkj
          have hk1 : i ≤ k.1 := Fin.le_def.mp hik
          have hk2 : k.1 ≤ t.size - 1 := Fin.le_def.mp hkj
          have hkt : k.1 < t.size := by omega
          have h := hm k.1 hk1 (by omega)
          rwa [treeCode_label_eq_of_lt t hkt] at h
        have hb := mapLimit_corners_bound_int L ε h2 iF lastF
          (Fin.le_def.mpr hleLast) m (Or.inl hmLast)
        have hdterm : mapLimitDn L ε h2 i t.size =
            mapLimitDn L ε h2 i (t.size - 1) :=
          mapLimit_dn_eq_terminal_right (L := L) (ε := ε) (h2 := h2) (i := i) le_rfl
        have hd : mapLimitDn L ε h2 i (t.size - 1) =
            (mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
              (mapLimitCorners L ε h2 iF) (mapLimitCorners L ε h2 lastF) :=
          mapLimit_dn_eq_corners_of_lt (L := L) (ε := ε) (h2 := h2)
            (i := i) (l := t.size - 1)
            (by simpa [iF, L, TreeCode.size] using hilt)
            (by simpa [lastF, L, TreeCode.size] using (show t.size - 1 < t.size by omega))
        have hlastEq : lastF =
            ⟨L.tree.size - 1, by have := L.tree.size_pos; omega⟩ := by
          apply Fin.ext
          simp [lastF, hsizeL]
        have hlastLab : L.label (L.tree.dfsEquiv lastF) = 0 := by
          rw [hlastEq]
          exact mapLimit_label_terminal L ε h2
        have hjLabel : t.label t.size = 0 := treeCode_label_eq_zero t le_rfl
        calc
          (mapLimitDn L ε h2 i t.size : ℤ)
              = (mapLimitDn L ε h2 i (t.size - 1) : ℤ) := by rw [hdterm]
          _ = ((mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
                (mapLimitCorners L ε h2 iF) (mapLimitCorners L ε h2 lastF) : ℤ) := by
                rw [hd]
          _ ≤ L.label (L.tree.dfsEquiv iF) + L.label (L.tree.dfsEquiv lastF) - 2 * m + 2 := hb
          _ = t.label i + t.label t.size - 2 * m + 2 := by
                rw [treeCode_label_eq_of_lt t hilt, hlastLab, hjLabel]
  · intro p q hpq hqlt hclosed i l hpi hiq hllt hlout
    have hplt : p < t.size := lt_of_le_of_lt hpq hqlt
    have hilt : i < t.size := lt_of_le_of_lt hiq hqlt
    let pF : Fin L.tree.size := ⟨p, by simpa [L, TreeCode.size] using hplt⟩
    let qF : Fin L.tree.size := ⟨q, by simpa [L, TreeCode.size] using hqlt⟩
    let iF : Fin L.tree.size := ⟨i, by simpa [L, TreeCode.size] using hilt⟩
    let lF : Fin L.tree.size := ⟨l, by simpa [L, TreeCode.size] using hllt⟩
    have hpqF : pF ≤ qF := Fin.le_def.mpr hpq
    have hpiF : pF ≤ iF := Fin.le_def.mpr hpi
    have hiqF : iF ≤ qF := Fin.le_def.mpr hiq
    have hloutF : lF < pF ∨ qF < lF := by
      rcases hlout with hl | hl
      · exact Or.inl (Fin.lt_def.mpr hl)
      · exact Or.inr (Fin.lt_def.mpr hl)
    have hclosedF : ∀ a b : Fin L.tree.size, pF ≤ a → a ≤ qF →
        (b < pF ∨ qF < b) →
        mapLimitCorners L ε h2 a = mapLimitCorners L ε h2 b →
        mapLimitCorners L ε h2 a = mapLimitCorners L ε h2 pF ∨
          mapLimitCorners L ε h2 a = mapLimitCorners L ε h2 qF := by
      intro a b hpa haq hbout hceq
      have hna1 : p ≤ a.1 := Fin.le_def.mp hpa
      have hna2 : a.1 ≤ q := Fin.le_def.mp haq
      have hnb : b.1 < p ∨ q < b.1 := by
        rcases hbout with hb | hb
        · exact Or.inl (Fin.lt_def.mp hb)
        · exact Or.inr (Fin.lt_def.mp hb)
      have hsame : SameLeaf (wordWalk (treeWord L.tree)) a.1 b.1 :=
        (mapLimit_corners_eq_iff_sameLeaf L ε h2 a b).mp hceq
      have hclose : SameLeaf (wordWalk (treeWord L.tree)) a.1 p ∨
          SameLeaf (wordWalk (treeWord L.tree)) a.1 q :=
        hclosed a.1 b.1 hna1 hna2 b.2 hnb hsame
      rcases hclose with hs | hs
      · exact Or.inl ((mapLimit_corners_eq_iff_sameLeaf L ε h2 a pF).mpr hs)
      · exact Or.inr ((mapLimit_corners_eq_iff_sameLeaf L ε h2 a qF).mpr hs)
    have hb := mapLimit_corners_sep L ε h2 pF qF hpqF hclosedF iF lF hpiF hiqF hloutF
    have hd : mapLimitDn L ε h2 i l =
        (mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
          (mapLimitCorners L ε h2 iF) (mapLimitCorners L ε h2 lF) :=
      mapLimit_dn_eq_corners_of_lt (L := L) (ε := ε) (h2 := h2)
        (i := i) (l := l)
        (by simpa [iF, L, TreeCode.size] using hilt)
        (by simpa [lF, L, TreeCode.size] using hllt)
    calc
      t.label i - max (t.label p) (t.label q)
          = L.label (L.tree.dfsEquiv iF) -
              max (L.label (L.tree.dfsEquiv pF)) (L.label (L.tree.dfsEquiv qF)) := by
            rw [treeCode_label_eq_of_lt t hilt, treeCode_label_eq_of_lt t hplt,
              treeCode_label_eq_of_lt t hqlt]
      _ ≤ ((mapSimpleGraph (mapLimitRawMap L ε h2).rotation).dist
            (mapLimitCorners L ε h2 iF) (mapLimitCorners L ε h2 lF) : ℤ) := hb
      _ = (mapLimitDn L ε h2 i l : ℤ) := by rw [hd]
  · intro r hr δ κ hκ hclock c hc hmod hdist
    have hMpos : 0 < t.size := by omega
    let a : ℝ := (√(2 * r))⁻¹
    have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos hr))
    have hspace : t.space r =
        MeasuredGHSpace.scale a ha (toMeasuredGHSpace (rawMapSpace R)) := by
      unfold TreeCode.space
      have hcond : 2 ≤ t.tree.tree.size ∧ 0 < r :=
        ⟨by simpa [TreeCode.size] using ht, hr⟩
      rw [dite_eq_left hcond]
      have hmap : mapSpace (bdgjsMap hcond.1 ⟨t.tree, rfl, rfl⟩ t.sign).1 =
          toMeasuredGHSpace (rawMapSpace R) := by
        have hraw : (bdgjsMap hcond.1 ⟨t.tree, rfl, rfl⟩ t.sign).1 =
            OrientedRootedPointedBipartiteMap.ofRaw R := by
          simpa [L, ε, R] using (mapLimitRawMap_ofRaw L ε h2).symm
        rw [hraw]
        unfold mapSpace
        exact OrientedRootedPointedBipartiteMap.elim_ofRaw _ _ R
      rw [hmap]
    have hdist' : ∀ i < t.size, ∀ l < t.size, ∀ s u : I,
        (s : ℝ) = i / t.size → (u : ℝ) = l / t.size →
        |a * ((mapSimpleGraph R.rotation).dist (v i) (v l) : ℕ) - c (s, u)| ≤ δ := by
      intro i hi l hl s u hs hu
      have h := hdist i hi l hl s u hs hu
      have hdiv := mapLimitDn_div_sqrt (L := L) (ε := ε) (h2 := h2) r i l
      rw [hdiv] at h
      simpa [R, v, a] using h
    have hmain := dist_scale_mapSpace_codeSpace_le (l := t.size - 1) (n := t.size)
      hMpos R t.word v hpoint hinj hsurj hnbr ha hκ hclock c hc hmod hdist'
    rw [hspace]
    change dist (MeasuredGHSpace.scale a ha (toMeasuredGHSpace (rawMapSpace R))) (codeSpace c) ≤
      10 * (δ + a + 1 / zeroCount t.word t.size)
    exact hmain

end LevyMaps
