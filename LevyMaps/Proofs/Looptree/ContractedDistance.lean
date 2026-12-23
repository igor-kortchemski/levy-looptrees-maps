module

public import LevyMaps.Statements.DiscreteLooptree
public import LevyMaps.Statements.MapCode
public import LevyMaps.Proofs.Theorem12.TreeWord
public import LevyMaps.Proofs.Theorem12.WordCodes
public import LevyMaps.Proofs.Theorem12.CutoffCodes
public import BGW.Looptrees.DiscreteDist

/-!
# The distance of a word and the contracted discrete looptree
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

private lemma prefix_append_singleton_iff {w x : List ℕ} {a : ℕ} :
    w <+: x ++ [a] ↔ w <+: x ∨ w = x ++ [a] := by
  constructor
  · intro h
    have hlen := h.length_le
    simp only [List.length_append, List.length_singleton] at hlen
    by_cases hle : w.length ≤ x.length
    · left
      rw [List.prefix_iff_eq_take] at h ⊢
      rw [List.take_append_of_le_length hle] at h
      exact h
    · right
      have hlen' : w.length = (x ++ [a]).length := by
        simp only [List.length_append, List.length_singleton] at hlen ⊢
        omega
      exact h.eq_of_length hlen'
  · rintro (h | rfl)
    · exact h.trans (List.prefix_append x [a])
    · exact List.prefix_rfl

private lemma cyclePosition_nil_cons (a : ℕ) (u : List ℕ) :
    Looptrees.cyclePosition [] (a :: u) = a + 1 := by
  simp [Looptrees.cyclePosition]

private lemma cyclePosition_cons_nil (a : ℕ) (w : List ℕ) :
    Looptrees.cyclePosition (a :: w) [] = 0 := by
  simp [Looptrees.cyclePosition]

private lemma cyclePosition_cons_cons (a b : ℕ) (w u : List ℕ) :
    Looptrees.cyclePosition (a :: w) (b :: u) =
      if a = b then Looptrees.cyclePosition w u else 0 := by
  by_cases h : a = b
  · subst b
    simp [Looptrees.cyclePosition, List.cons_prefix_cons]
  · simp [Looptrees.cyclePosition, List.cons_prefix_cons, h]

private lemma cyclePosition_self (w : List ℕ) :
    Looptrees.cyclePosition w w = 0 := by
  induction w with
  | nil => simp [Looptrees.cyclePosition]
  | cons a w ih => simp [cyclePosition_cons_cons, ih]

private lemma cyclePosition_append_singleton (w : List ℕ) (a : ℕ) :
    Looptrees.cyclePosition w (w ++ [a]) = a + 1 := by
  induction w with
  | nil => simpa using cyclePosition_nil_cons a []
  | cons b w ih =>
      rw [List.cons_append, cyclePosition_cons_cons, ite_eq_left rfl]
      exact ih

private lemma cyclePosition_append_singleton_of_ne {w x : List ℕ} {a : ℕ} (hne : w ≠ x) :
    Looptrees.cyclePosition w (x ++ [a]) = Looptrees.cyclePosition w x := by
  induction x generalizing w with
  | nil =>
      cases w with
      | nil => exact (hne rfl).elim
      | cons b w => simp [Looptrees.cyclePosition]
  | cons b x ih =>
      cases w with
      | nil => rw [List.cons_append, cyclePosition_nil_cons, cyclePosition_nil_cons]
      | cons c w =>
          rw [List.cons_append, cyclePosition_cons_cons, cyclePosition_cons_cons]
          by_cases hcb : c = b
          · subst c
            simp only [↓reduceIte]
            exact ih (by intro h; exact hne (congrArg (List.cons b) h))
          · simp [hcb]

private def coord (t : PlaneTree) (w v : t.Vertex) : ℕ :=
  if w.1 <+: v.1 ∧ w.1 ≠ v.1 then
    Looptrees.cyclePosition w.1 v.1 - 1
  else
    Looptrees.childCount t w.1 - 1

private lemma coord_append_singleton_of_ne (t : PlaneTree) {w : t.Vertex}
    {x : List ℕ} {a : ℕ} (hne : w.1 ≠ x)
    (hx : t.IsVertex x) (hxa : t.IsVertex (x ++ [a])) :
    coord t w ⟨x, hx⟩ = coord t w ⟨x ++ [a], hxa⟩ := by
  unfold coord
  have hpx : (w.1 <+: x ++ [a]) ↔ (w.1 <+: x ∨ w.1 = x ++ [a]) :=
    prefix_append_singleton_iff
  by_cases hwx : w.1 <+: x
  · have hwxa : w.1 <+: x ++ [a] := hwx.trans (List.prefix_append x [a])
    have hne2 : w.1 ≠ x ++ [a] := by
      intro h
      have hl : w.1.length = (x ++ [a]).length := congrArg List.length h
      have hl2 := hwx.length_le
      simp only [List.length_append, List.length_singleton] at hl
      omega
    have hpos := cyclePosition_append_singleton_of_ne (w := w.1) (x := x) (a := a) hne
    have h1 : w.1 <+: x ∧ w.1 ≠ x := ⟨hwx, hne⟩
    have h2 : w.1 <+: x ++ [a] ∧ w.1 ≠ x ++ [a] := ⟨hwxa, hne2⟩
    rw [ite_eq_left h1, ite_eq_left h2, hpos]
  · by_cases hwx' : w.1 = x ++ [a]
    · have hnot1 : ¬ (w.1 <+: x ∧ w.1 ≠ x) := fun h => hwx h.1
      have hnot2 : ¬ (w.1 <+: x ++ [a] ∧ w.1 ≠ x ++ [a]) := by
        intro h; exact h.2 hwx'
      rw [ite_eq_right hnot1, ite_eq_right hnot2]
    · have hwxa : ¬ (w.1 <+: x ++ [a]) := by
        intro h
        exact hwx' ((hpx.mp h).resolve_left hwx)
      have hnot1 : ¬ (w.1 <+: x ∧ w.1 ≠ x) := fun h => hwx h.1
      have hnot2 : ¬ (w.1 <+: x ++ [a] ∧ w.1 ≠ x ++ [a]) := fun h => hwxa h.1
      rw [ite_eq_right hnot1, ite_eq_right hnot2]

private lemma coord_of_lastChildRel (t : PlaneTree) (x y : t.Vertex)
    (h : Looptrees.lastChildRel t ⟨x⟩ ⟨y⟩) :
    ∀ w : t.Vertex, coord t w x = coord t w y := by
  intro w
  rcases h with ⟨hk, hy⟩
  have hk' : 0 < Looptrees.childCount t x.1 := by simpa using hk
  have hy' : y.1 = x.1 ++ [Looptrees.childCount t x.1 - 1] := hy
  have hya : t.IsVertex (x.1 ++ [Looptrees.childCount t x.1 - 1]) := by
    rw [← hy']; exact y.2
  by_cases hwx : w = x
  · subst w
    have hpre : x.1 <+: x.1 ++ [Looptrees.childCount t x.1 - 1] :=
      List.prefix_append x.1 _
    have hne2 : x.1 ≠ x.1 ++ [Looptrees.childCount t x.1 - 1] := by
      intro heq
      have hl := congrArg List.length heq
      simp at hl
    have hpos : Looptrees.cyclePosition x.1
        (x.1 ++ [Looptrees.childCount t x.1 - 1]) = Looptrees.childCount t x.1 := by
      rw [cyclePosition_append_singleton]
      omega
    unfold coord
    rw [hy']
    simp [hpre, hne2, hpos]
  · have hxy : w.1 ≠ x.1 := by
      intro hval
      exact hwx (Subtype.ext hval)
    have h := coord_append_singleton_of_ne t hxy x.2 hya
    have hyv : (⟨x.1 ++ [Looptrees.childCount t x.1 - 1], hya⟩ : t.Vertex) = y :=
      Subtype.ext hy'.symm
    rw [hyv] at h
    exact h

private lemma coord_eqvGen (t : PlaneTree) {x y : BGW.Looptrees.LoopPrimePoint t}
    (h : Relation.EqvGen (Looptrees.lastChildRel t) x y) :
    ∀ w : t.Vertex, coord t w x.val = coord t w y.val := by
  induction h with
  | refl => intro w; rfl
  | rel a b hab => exact coord_of_lastChildRel t a.val b.val hab
  | symm a b hab ih => intro w; exact (ih w).symm
  | trans a b c hab hbc ih1 ih2 => intro w; exact (ih1 w).trans (ih2 w)

private noncomputable def coordC (t : PlaneTree) (w : t.Vertex)
    (A : BGW.Looptrees.ContractedLoopPoint t) : ℕ :=
  Quotient.lift (fun x : BGW.Looptrees.LoopPrimePoint t => coord t w x.val)
    (fun _x _y h => coord_eqvGen t h w) A

private lemma coordC_toContracted (t : PlaneTree) (w : t.Vertex)
    (x : BGW.Looptrees.LoopPrimePoint t) :
    coordC t w (BGW.Looptrees.toContracted t x) = coord t w x.val := by
  simp [coordC, BGW.Looptrees.toContracted]

private noncomputable def contractedPotential (t : PlaneTree)
    (A B : BGW.Looptrees.ContractedLoopPoint t) : ℕ :=
  ∑ w : t.Vertex, BGW.Looptrees.cycleDist (Looptrees.childCount t w.1)
    (coordC t w A) (coordC t w B)

private lemma contractedPotential_toContracted (t : PlaneTree)
    (x y : BGW.Looptrees.LoopPrimePoint t) :
    contractedPotential t (BGW.Looptrees.toContracted t x) (BGW.Looptrees.toContracted t y) =
      ∑ w : t.Vertex, BGW.Looptrees.cycleDist (Looptrees.childCount t w.1)
        (coord t w x.val) (coord t w y.val) := by
  unfold contractedPotential
  apply Finset.sum_congr rfl
  intro w _
  rw [coordC_toContracted, coordC_toContracted]

private lemma treeWord_dfsEquiv' (t : PlaneTree) (i : Fin t.size) :
    treeWord t i.1 = Looptrees.childCount t (t.dfsEquiv i).1 := by
  unfold treeWord
  rw [List.getD_eq_getElem t.degrees 0 (by simpa only [PlaneTree.length_degrees] using i.2)]
  rw [← Looptrees.childCount_dfsEquiv t i]

private lemma wordResidual_eq_childCount_sub_one_sub_coord (t : PlaneTree)
    (i b : Fin t.size) :
    wordResidual (treeWord t) i.1 b.1 =
      Looptrees.childCount t (t.dfsEquiv i).1 - 1 -
        coord t (t.dfsEquiv i) (t.dfsEquiv b) := by
  rw [wordResidual_treeWord t i b]
  unfold coord
  by_cases hpre : (t.dfsEquiv i).1 <+: (t.dfsEquiv b).1 ∧
      (t.dfsEquiv i).1 ≠ (t.dfsEquiv b).1
  · have hmem := Looptrees.ancestorCoord_mem_Icc t (t.dfsEquiv b).2 hpre.1 hpre.2
    simp only [Set.mem_Icc] at hmem
    have hanc : Looptrees.ancestorCoord t (t.dfsEquiv i).1 (t.dfsEquiv b).1 =
        Looptrees.childCount t (t.dfsEquiv i).1 + 1 -
          Looptrees.cyclePosition (t.dfsEquiv i).1 (t.dfsEquiv b).1 := by
      simp [Looptrees.ancestorCoord, hpre]
    rw [hanc] at hmem
    rw [hanc]
    rw [ite_eq_left hpre]
    omega
  · have hanc0 : Looptrees.ancestorCoord t (t.dfsEquiv i).1 (t.dfsEquiv b).1 = 0 := by
      simp [Looptrees.ancestorCoord, hpre]
    rw [hanc0, ite_eq_right hpre]
    simp

private lemma coord_le_childCount_sub_one (t : PlaneTree) (w v : t.Vertex) :
    coord t w v ≤ Looptrees.childCount t w.1 - 1 := by
  unfold coord
  by_cases hpre : w.1 <+: v.1 ∧ w.1 ≠ v.1
  · have hmem := Looptrees.ancestorCoord_mem_Icc t v.2 hpre.1 hpre.2
    simp only [Set.mem_Icc] at hmem
    have hanc : Looptrees.ancestorCoord t w.1 v.1 =
        Looptrees.childCount t w.1 + 1 - Looptrees.cyclePosition w.1 v.1 := by
      simp [Looptrees.ancestorCoord, hpre]
    rw [hanc] at hmem
    rw [ite_eq_left hpre]
    omega
  · rw [ite_eq_right hpre]

private lemma min_residualGap_eq_cycleDist (k a b : ℕ) (ha : a ≤ k - 1) (hb : b ≤ k - 1) :
    min (|((k - 1 - a : ℕ) : ℝ) - ((k - 1 - b : ℕ) : ℝ)|)
        ((k : ℝ) - |((k - 1 - a : ℕ) : ℝ) - ((k - 1 - b : ℕ) : ℝ)|) =
      (BGW.Looptrees.cycleDist k a b : ℝ) := by
  by_cases hk : k = 0
  · subst k
    simp at ha hb
    subst a; subst b
    simp [BGW.Looptrees.cycleDist]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hdist_le : Nat.dist a b ≤ k := by
      simp only [Nat.dist]
      omega
    have hd : |((k - 1 - a : ℕ) : ℝ) - ((k - 1 - b : ℕ) : ℝ)| = (Nat.dist a b : ℝ) := by
      rcases le_total a b with hab | hba
      · have hsub : (k - 1 - a) - (k - 1 - b) = b - a := by omega
        have hdist : Nat.dist a b = b - a := by simp [Nat.dist, hab]
        have hle : (k - 1 - b : ℕ) ≤ k - 1 - a := by omega
        rw [← Nat.cast_sub hle, hsub, ← hdist]
        exact abs_of_nonneg (Nat.cast_nonneg _)
      · have hsub : (k - 1 - b) - (k - 1 - a) = a - b := by omega
        have hdist : Nat.dist a b = a - b := by simp [Nat.dist, hba]
        have hle : (k - 1 - a : ℕ) ≤ k - 1 - b := by omega
        rw [abs_sub_comm]
        rw [← Nat.cast_sub hle, hsub, ← hdist]
        exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [hd, ← Nat.cast_sub hdist_le, ← Nat.cast_min]
    rfl

private lemma loopTerm_eq_cycleDist (t : PlaneTree) (i a b : Fin t.size) :
    min (residualGap (treeWord t) a.1 b.1 i.1)
        ((treeWord t i.1 : ℝ) - residualGap (treeWord t) a.1 b.1 i.1) =
      (BGW.Looptrees.cycleDist (Looptrees.childCount t (t.dfsEquiv i).1)
        (coord t (t.dfsEquiv i) (t.dfsEquiv a))
        (coord t (t.dfsEquiv i) (t.dfsEquiv b)) : ℝ) := by
  unfold residualGap
  rw [wordResidual_eq_childCount_sub_one_sub_coord t i a,
    wordResidual_eq_childCount_sub_one_sub_coord t i b, treeWord_dfsEquiv' t i]
  exact min_residualGap_eq_cycleDist _ _ _
    (coord_le_childCount_sub_one t (t.dfsEquiv i) (t.dfsEquiv a))
    (coord_le_childCount_sub_one t (t.dfsEquiv i) (t.dfsEquiv b))

private lemma not_strict_prefix_of_le {t : PlaneTree} {i c : Fin t.size} (hci : c.1 ≤ i.1) :
    ¬ ((t.dfsEquiv i).1 <+: (t.dfsEquiv c).1 ∧ (t.dfsEquiv i).1 ≠ (t.dfsEquiv c).1) := by
  rintro ⟨hpre, hne⟩
  obtain ⟨s, hs⟩ := (t.dfsEquiv i).2
  have hle : i.1 ≤ c.1 :=
    ((BGW.PlaneTree.isPrefix_iff_dfs_in_fringe
      (BGW.PlaneTree.getElem?_vertices_dfsEquiv t i)
      (BGW.PlaneTree.getElem?_vertices_dfsEquiv t c) hs).mp hpre).1
  have hic : i = c := Fin.ext (le_antisymm hle hci)
  exact hne (by rw [hic])

private lemma coord_eq_sub_one_of_le {t : PlaneTree} {i c : Fin t.size} (hci : c.1 ≤ i.1) :
    coord t (t.dfsEquiv i) (t.dfsEquiv c) = Looptrees.childCount t (t.dfsEquiv i).1 - 1 := by
  unfold coord
  rw [ite_eq_right (not_strict_prefix_of_le hci)]

private lemma wordLoopDist_eq_sum_fin (t : PlaneTree) (a b : Fin t.size) (hab : a.1 ≤ b.1) :
    wordLoopDist (treeWord t) a.1 b.1 =
      ∑ i : Fin t.size, (BGW.Looptrees.cycleDist
        (Looptrees.childCount t (t.dfsEquiv i).1)
        (coord t (t.dfsEquiv i) (t.dfsEquiv a))
        (coord t (t.dfsEquiv i) (t.dfsEquiv b)) : ℝ) := by
  let F : Fin t.size → ℝ := fun i =>
    (BGW.Looptrees.cycleDist (Looptrees.childCount t (t.dfsEquiv i).1)
      (coord t (t.dfsEquiv i) (t.dfsEquiv a))
      (coord t (t.dfsEquiv i) (t.dfsEquiv b)) : ℝ)
  change wordLoopDist (treeWord t) a.1 b.1 = ∑ i : Fin t.size, F i
  rw [wordLoopDist]
  let term : ℕ → ℝ := fun r =>
    min (residualGap (treeWord t) a.1 b.1 r)
      ((treeWord t r : ℝ) - residualGap (treeWord t) a.1 b.1 r)
  change (∑ r ∈ Finset.range b.1, term r) = ∑ i : Fin t.size, F i
  have hsubset : Finset.range b.1 ⊆ Finset.range t.size := by
    intro r hr
    rw [Finset.mem_range] at hr ⊢
    have := b.isLt
    omega
  have hrange : (∑ r ∈ Finset.range b.1, term r) =
      ∑ r ∈ Finset.range t.size, (if r < b.1 then term r else 0) := by
    trans ∑ r ∈ Finset.range b.1, (if r < b.1 then term r else 0)
    · apply Finset.sum_congr rfl
      intro r hr
      rw [ite_eq_left (Finset.mem_range.mp hr)]
    · apply Finset.sum_subset hsubset
      intro r _ hnot
      have hge : ¬ r < b.1 := by
        intro hlt
        exact hnot (Finset.mem_range.mpr hlt)
      rw [ite_eq_right hge]
  rw [hrange, ← Fin.sum_univ_eq_sum_range (fun r => if r < b.1 then term r else 0)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hib : i.1 < b.1
  · rw [ite_eq_left hib]
    exact loopTerm_eq_cycleDist t i a b
  · rw [ite_eq_right hib]
    have hca : coord t (t.dfsEquiv i) (t.dfsEquiv a) =
        Looptrees.childCount t (t.dfsEquiv i).1 - 1 :=
      coord_eq_sub_one_of_le (le_trans hab (le_of_not_gt hib))
    have hcb : coord t (t.dfsEquiv i) (t.dfsEquiv b) =
        Looptrees.childCount t (t.dfsEquiv i).1 - 1 :=
      coord_eq_sub_one_of_le (le_of_not_gt hib)
    dsimp [F]
    rw [hca, hcb, BGW.Looptrees.cycleDist_self]
    simp

private lemma cycle_adj_cases {k : ℕ} (a b : Fin (k + 1))
    (h : (SimpleGraph.cycleGraph (k + 1)).Adj a b) :
    a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 ∨
      (a.1 = 0 ∧ b.1 = k) ∨ (b.1 = 0 ∧ a.1 = k) := by
  have hd := SimpleGraph.dist_eq_one_iff_adj.mpr h
  rw [BGW.Looptrees.cycleGraph_dist_eq_cycleDist] at hd
  have ha := a.isLt
  have hb := b.isLt
  simp only [BGW.Looptrees.cycleDist, Nat.dist] at hd
  omega

private lemma cycleCoord_cycleDist_le_one {k : ℕ} (a b : Fin (k + 1))
    (h : (SimpleGraph.cycleGraph (k + 1)).Adj a b) :
    BGW.Looptrees.cycleDist k (if a.1 = 0 then k - 1 else a.1 - 1)
      (if b.1 = 0 then k - 1 else b.1 - 1) ≤ 1 := by
  have ha := a.isLt
  have hb := b.isLt
  rcases cycle_adj_cases a b h with h1 | h2 | ⟨ha0, hbk⟩ | ⟨hb0, hak⟩
  · rcases Nat.eq_zero_or_pos a.1 with ha0 | hapos
    · rw [ite_eq_left ha0, ite_eq_right (by omega)]
      rw [BGW.Looptrees.cycleDist_comm]
      simp only [BGW.Looptrees.cycleDist, Nat.dist]
      omega
    · have hb0 : b.1 ≠ 0 := by omega
      rw [ite_eq_right (by omega), ite_eq_right hb0]
      simp only [BGW.Looptrees.cycleDist, Nat.dist]
      omega
  · rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
    · rw [ite_eq_left hb0, ite_eq_right (by omega)]
      simp only [BGW.Looptrees.cycleDist, Nat.dist]
      omega
    · have ha0 : a.1 ≠ 0 := by omega
      rw [ite_eq_right ha0, ite_eq_right (by omega)]
      simp only [BGW.Looptrees.cycleDist, Nat.dist]
      omega
  · rw [ite_eq_left ha0]
    by_cases hk0 : k = 0
    · subst k
      simp [BGW.Looptrees.cycleDist]
    · rw [ite_eq_right (by omega), hbk, BGW.Looptrees.cycleDist_self]
      exact Nat.zero_le 1
  · rw [ite_eq_left hb0]
    by_cases hk0 : k = 0
    · subst k
      simp [BGW.Looptrees.cycleDist]
    · rw [ite_eq_right (by omega), hak, BGW.Looptrees.cycleDist_self]
      exact Nat.zero_le 1

private lemma coord_of_cycleVertex (t : PlaneTree) (w x : t.Vertex)
    (a : Fin (Looptrees.childCount t w.1 + 1)) (hx : x.1 = Looptrees.cycleVertex w.1 a) :
    coord t w x =
      if a.1 = 0 then Looptrees.childCount t w.1 - 1 else a.1 - 1 := by
  by_cases ha : a.1 = 0
  · rw [ite_eq_left ha]
    have hxa : x.1 = w.1 := by
      rw [hx]
      simp [Looptrees.cycleVertex, ha]
    have hxw : x = w := Subtype.ext hxa
    rw [hxw]
    unfold coord
    rw [ite_eq_right (by simp)]
  · rw [ite_eq_right ha]
    have hxa : x.1 = w.1 ++ [a.1 - 1] := by
      rw [hx]
      simp [Looptrees.cycleVertex, ha]
    have hpre : w.1 <+: x.1 := by
      rw [hxa]
      exact List.prefix_append w.1 [a.1 - 1]
    have hne : w.1 ≠ x.1 := by
      rw [hxa]
      intro heq
      have hl := congrArg List.length heq
      simp at hl
    unfold coord
    rw [ite_eq_left ⟨hpre, hne⟩]
    rw [hxa, cyclePosition_append_singleton]
    omega

private lemma coord_cycleVertex_of_ne (t : PlaneTree) (w w' x : t.Vertex)
    (a : Fin (Looptrees.childCount t w.1 + 1)) (hx : x.1 = Looptrees.cycleVertex w.1 a)
    (hne : w'.1 ≠ w.1) :
    coord t w' x = coord t w' w := by
  by_cases ha : a.1 = 0
  · have hxa : x.1 = w.1 := by
      rw [hx]
      simp [Looptrees.cycleVertex, ha]
    rw [Subtype.ext hxa]
  · have hxa : x.1 = w.1 ++ [a.1 - 1] := by
      rw [hx]
      simp [Looptrees.cycleVertex, ha]
    have hv : t.IsVertex (w.1 ++ [a.1 - 1]) := by
      rw [← hxa]; exact x.2
    have hxsub : x = ⟨w.1 ++ [a.1 - 1], hv⟩ := Subtype.ext hxa
    rw [hxsub]
    exact (coord_append_singleton_of_ne t hne w.2 hv).symm

private lemma coordC_le_childCount_sub_one (t : PlaneTree) (w : t.Vertex)
    (A : BGW.Looptrees.ContractedLoopPoint t) :
    coordC t w A ≤ Looptrees.childCount t w.1 - 1 := by
  obtain ⟨x, rfl⟩ := BGW.Looptrees.toContracted_surjective t A
  rw [coordC_toContracted]
  exact coord_le_childCount_sub_one t w x.val

private lemma contracted_edge_locality (t : PlaneTree)
    {A B : BGW.Looptrees.ContractedLoopPoint t}
    (h : (BGW.Looptrees.contractedGraph t).Adj A B) :
    ∃ w : t.Vertex,
      (∀ w' : t.Vertex, w' ≠ w → coordC t w' A = coordC t w' B) ∧
      BGW.Looptrees.cycleDist (Looptrees.childCount t w.1)
        (coordC t w A) (coordC t w B) ≤ 1 := by
  rw [BGW.Looptrees.contractedGraph_adj_iff] at h
  rcases h with ⟨_, x, y, hxy, hxA, hyB⟩
  rw [BGW.Looptrees.loopPrimeGraph_adj_iff] at hxy
  rcases hxy with ⟨w, a, b, hab, hx, hy⟩
  refine ⟨w, ?_, ?_⟩
  · intro w' hne'
    have hwne : w'.1 ≠ w.1 := by
      intro heq
      exact hne' (Subtype.ext heq)
    rw [← hxA, ← hyB, coordC_toContracted, coordC_toContracted]
    rw [coord_cycleVertex_of_ne t w w' x.val a hx hwne,
      coord_cycleVertex_of_ne t w w' y.val b hy hwne]
  · rw [← hxA, ← hyB, coordC_toContracted, coordC_toContracted]
    rw [coord_of_cycleVertex t w x.val a hx, coord_of_cycleVertex t w y.val b hy]
    exact cycleCoord_cycleDist_le_one a b hab

private lemma cycleDist_triangle_nat {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    BGW.Looptrees.cycleDist m a c ≤
      BGW.Looptrees.cycleDist m a b + BGW.Looptrees.cycleDist m b c := by
  simp only [BGW.Looptrees.cycleDist, Nat.dist]
  omega

private lemma contractedPotential_self (t : PlaneTree)
    (U : BGW.Looptrees.ContractedLoopPoint t) :
    contractedPotential t U U = 0 := by
  unfold contractedPotential
  apply Finset.sum_eq_zero
  intro w _
  exact BGW.Looptrees.cycleDist_self _ _

private lemma contractedPotential_edge_abs (t : PlaneTree)
    (U A B : BGW.Looptrees.ContractedLoopPoint t)
    (h : (BGW.Looptrees.contractedGraph t).Adj A B) :
    |(contractedPotential t U A : ℝ) - (contractedPotential t U B : ℝ)| ≤ 1 := by
  obtain ⟨p, hp, hd⟩ := contracted_edge_locality t h
  let f := fun (Z : BGW.Looptrees.ContractedLoopPoint t) (w : t.Vertex) =>
    BGW.Looptrees.cycleDist (Looptrees.childCount t w.1) (coordC t w U) (coordC t w Z)
  have he : ∑ w ∈ Finset.univ.erase p, f A w = ∑ w ∈ Finset.univ.erase p, f B w := by
    apply Finset.sum_congr rfl
    intro w hw
    have hw' : w ≠ p := (Finset.mem_erase.mp hw).1
    simp only [f, hp w hw']
  have hAB : contractedPotential t U A ≤ contractedPotential t U B + 1 := by
    have ht : f A p ≤ f B p + 1 := by
      by_cases hk : Looptrees.childCount t p.1 = 0
      · have hU : coordC t p U = 0 := by
          have := coordC_le_childCount_sub_one t p U
          simp [hk] at this
          exact this
        have hA : coordC t p A = 0 := by
          have := coordC_le_childCount_sub_one t p A
          simp [hk] at this
          exact this
        have hB : coordC t p B = 0 := by
          have := coordC_le_childCount_sub_one t p B
          simp [hk] at this
          exact this
        simp [f, hU, hA, hB, BGW.Looptrees.cycleDist]
      · have hkpos : 0 < Looptrees.childCount t p.1 := Nat.pos_of_ne_zero hk
        have hlt (Z) : coordC t p Z < Looptrees.childCount t p.1 := by
          have := coordC_le_childCount_sub_one t p Z
          omega
        have tri := cycleDist_triangle_nat (m := Looptrees.childCount t p.1)
          (a := coordC t p U) (b := coordC t p B) (c := coordC t p A)
          (hlt U) (hlt B) (hlt A)
        rw [BGW.Looptrees.cycleDist_comm (Looptrees.childCount t p.1)
          (coordC t p B) (coordC t p A)] at tri
        exact le_trans tri (Nat.add_le_add_left hd _)
    have hx := Finset.sum_erase_add Finset.univ (f A) (Finset.mem_univ p)
    have hy := Finset.sum_erase_add Finset.univ (f B) (Finset.mem_univ p)
    change (∑ w : t.Vertex, f A w) ≤ (∑ w : t.Vertex, f B w) + 1
    omega
  have hBA : contractedPotential t U B ≤ contractedPotential t U A + 1 := by
    have hcomm : (BGW.Looptrees.contractedGraph t).Adj B A := h.symm
    -- apply symmetry of edge estimate with same argument
    have htr : contractedPotential t U B ≤ contractedPotential t U A + 1 := by
      obtain ⟨p, hp, hd⟩ := contracted_edge_locality t hcomm
      let f := fun (Z : BGW.Looptrees.ContractedLoopPoint t) (w : t.Vertex) =>
        BGW.Looptrees.cycleDist (Looptrees.childCount t w.1) (coordC t w U) (coordC t w Z)
      have he : ∑ w ∈ Finset.univ.erase p, f B w = ∑ w ∈ Finset.univ.erase p, f A w := by
        apply Finset.sum_congr rfl
        intro w hw
        have hw' : w ≠ p := (Finset.mem_erase.mp hw).1
        simp only [f, hp w hw']
      have ht : f B p ≤ f A p + 1 := by
        by_cases hk : Looptrees.childCount t p.1 = 0
        · have hU : coordC t p U = 0 := by
            have := coordC_le_childCount_sub_one t p U
            simp [hk] at this; exact this
          have hA : coordC t p A = 0 := by
            have := coordC_le_childCount_sub_one t p A
            simp [hk] at this; exact this
          have hB : coordC t p B = 0 := by
            have := coordC_le_childCount_sub_one t p B
            simp [hk] at this; exact this
          simp [f, hU, hA, hB, BGW.Looptrees.cycleDist]
        · have hkpos : 0 < Looptrees.childCount t p.1 := Nat.pos_of_ne_zero hk
          have hlt (Z) : coordC t p Z < Looptrees.childCount t p.1 := by
            have := coordC_le_childCount_sub_one t p Z
            omega
          have tri := cycleDist_triangle_nat (m := Looptrees.childCount t p.1)
            (a := coordC t p U) (b := coordC t p A) (c := coordC t p B)
            (hlt U) (hlt A) (hlt B)
          rw [BGW.Looptrees.cycleDist_comm (Looptrees.childCount t p.1)
            (coordC t p A) (coordC t p B)] at tri
          exact le_trans tri (Nat.add_le_add_left hd _)
      have hx := Finset.sum_erase_add Finset.univ (f B) (Finset.mem_univ p)
      have hy := Finset.sum_erase_add Finset.univ (f A) (Finset.mem_univ p)
      change (∑ w : t.Vertex, f B w) ≤ (∑ w : t.Vertex, f A w) + 1
      omega
    exact htr
  have hABr : (contractedPotential t U A : ℝ) ≤ (contractedPotential t U B : ℝ) + 1 := by
    exact_mod_cast hAB
  have hBAr : (contractedPotential t U B : ℝ) ≤ (contractedPotential t U A : ℝ) + 1 := by
    exact_mod_cast hBA
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma contractedPotential_le_dist (t : PlaneTree)
    (U V : BGW.Looptrees.ContractedLoopPoint t) :
    contractedPotential t U V ≤ (BGW.Looptrees.contractedGraph t).dist U V := by
  have h := SimpleGraph.Reachable.abs_sub_le_dist
    (f := fun X => (contractedPotential t U X : ℝ))
    (contractedPotential_edge_abs t U)
    ((BGW.Looptrees.contractedGraph_connected t).preconnected U V)
  have hnonneg : (0 : ℝ) ≤ (contractedPotential t U V : ℝ) := Nat.cast_nonneg _
  rw [contractedPotential_self, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg hnonneg] at h
  exact_mod_cast h

private lemma cyclePosition_append_cons (w s : List ℕ) (a : ℕ) :
    Looptrees.cyclePosition w (w ++ a :: s) = a + 1 := by
  induction w with
  | nil => simp [Looptrees.cyclePosition]
  | cons b w ih =>
      rw [List.cons_append, cyclePosition_cons_cons, ite_eq_left rfl]
      exact ih

private theorem lastChildRel_right_unique' (t : PlaneTree) :
    Relator.RightUnique (BGW.Looptrees.lastChildRel t) := by
  intro x y z hxy hxz
  apply BGW.Looptrees.LoopPrimePoint.ext
  apply Subtype.ext
  exact hxy.2.trans hxz.2.symm

private theorem lastChildRel_left_unique' (t : PlaneTree) :
    Relator.LeftUnique (BGW.Looptrees.lastChildRel t) := by
  intro x y z hxz hyz
  apply BGW.Looptrees.LoopPrimePoint.ext
  apply Subtype.ext
  have heq := hxz.2.symm.trans hyz.2
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_singleton] at hlen
  exact List.append_inj_left heq (by omega)

private theorem common_ancestor_of_reflTransGen' {t : PlaneTree}
    {x y z : BGW.Looptrees.LoopPrimePoint t}
    (hxz : Relation.ReflTransGen (BGW.Looptrees.lastChildRel t) x z)
    (hyz : Relation.ReflTransGen (BGW.Looptrees.lastChildRel t) y z) :
    Relation.ReflTransGen (BGW.Looptrees.lastChildRel t) x y ∨
      Relation.ReflTransGen (BGW.Looptrees.lastChildRel t) y x := by
  induction hxz generalizing y with
  | refl => exact Or.inr hyz
  | @tail w z hxw hwz ih =>
    rcases hyz.cases_tail with rfl | ⟨v, hyv, hvz⟩
    · exact Or.inl (hxw.tail hwz)
    · have hwv : w = v := lastChildRel_left_unique' t hwz hvz
      subst v
      exact ih hyv

private theorem exists_common_ancestor_of_eqvGen' {t : PlaneTree}
    {x y : BGW.Looptrees.LoopPrimePoint t}
    (h : Relation.EqvGen (BGW.Looptrees.lastChildRel t) x y) :
    ∃ z : BGW.Looptrees.LoopPrimePoint t,
      Relation.ReflTransGen (BGW.Looptrees.lastChildRel t) z x ∧
      Relation.ReflTransGen (BGW.Looptrees.lastChildRel t) z y := by
  induction h with
  | rel x y h => exact ⟨x, .refl, .single h⟩
  | refl x => exact ⟨x, .refl, .refl⟩
  | symm x y h ih =>
    obtain ⟨z, hzx, hzy⟩ := ih
    exact ⟨z, hzy, hzx⟩
  | trans x y z hxy hyz ihx ihy =>
    obtain ⟨a, hax, hay⟩ := ihx
    obtain ⟨b, hby, hbz⟩ := ihy
    rcases common_ancestor_of_reflTransGen' hay hby with hab | hba
    · exact ⟨a, hax, hab.trans hbz⟩
    · exact ⟨b, hba.trans hax, hbz⟩

private theorem prefix_of_reflTransGen' {t : PlaneTree}
    {x y : BGW.Looptrees.LoopPrimePoint t}
    (h : Relation.ReflTransGen (BGW.Looptrees.lastChildRel t) x y) :
    x.val.1 <+: y.val.1 := by
  induction h with
  | refl => exact List.prefix_rfl
  | @tail y z hxy hyz ih =>
    exact ih.trans (hyz.2 ▸ List.prefix_append _ _)

private lemma prefix_of_toContracted_eq {t : PlaneTree}
    {x y : BGW.Looptrees.LoopPrimePoint t}
    (h : BGW.Looptrees.toContracted t x = BGW.Looptrees.toContracted t y) :
    x.val.1 <+: y.val.1 ∨ y.val.1 <+: x.val.1 := by
  obtain ⟨z, hzx, hzy⟩ :=
    exists_common_ancestor_of_eqvGen' ((BGW.Looptrees.toContracted_eq_iff t x y).mp h)
  rcases Relation.ReflTransGen.total_of_right_unique (lastChildRel_right_unique' t) hzx hzy with
    hxy | hyx
  · exact Or.inl (prefix_of_reflTransGen' hxy)
  · exact Or.inr (prefix_of_reflTransGen' hyx)

private theorem child_present (t : PlaneTree) (w : t.Vertex) {a : ℕ}
    (ha : a < Looptrees.childCount t w.1) : t.IsVertex (w.1 ++ [a]) := by
  obtain ⟨s, hs⟩ := w.2
  apply (BGW.PlaneTree.isVertex_append_singleton_iff hs a).mpr
  simpa [Looptrees.childCount, hs] using ha

private noncomputable def cyclePoint (t : PlaneTree) (w : t.Vertex)
    (j : Fin (Looptrees.childCount t w.1)) : BGW.Looptrees.ContractedLoopPoint t :=
  BGW.Looptrees.toContracted t
    ⟨⟨w.1 ++ [j.1], child_present t w j.2⟩⟩

private lemma cyclePoint_injective (t : PlaneTree) (w : t.Vertex)
    {j j' : Fin (Looptrees.childCount t w.1)}
    (h : cyclePoint t w j = cyclePoint t w j') : j = j' := by
  have hcomp := prefix_of_toContracted_eq h
  have hlen : (w.1 ++ [j.1]).length = (w.1 ++ [j'.1]).length := by simp
  rcases hcomp with hp | hp
  · have heq := hp.eq_of_length hlen
    have hj : j.1 = j'.1 := by
      have := congrArg (fun l : List ℕ => l.drop w.1.length) heq
      simpa using this
    exact Fin.ext hj
  · have heq := hp.eq_of_length hlen.symm
    have hj : j.1 = j'.1 := by
      have := congrArg (fun l : List ℕ => l.drop w.1.length) heq
      simpa using this.symm
    exact Fin.ext hj

private lemma cyclePoint_last_eq (t : PlaneTree) (w : t.Vertex)
    (hk : 0 < Looptrees.childCount t w.1) :
    cyclePoint t w ⟨Looptrees.childCount t w.1 - 1, by omega⟩ =
      BGW.Looptrees.toContracted t ⟨w⟩ := by
  unfold cyclePoint
  apply (BGW.Looptrees.toContracted_eq_iff t _ _).mpr
  refine Relation.EqvGen.symm _ _ ?_
  refine Relation.EqvGen.rel _ _ ⟨hk, ?_⟩
  rfl

private lemma loopPrimeGraph_adj_child_of_sibling (t : PlaneTree) (w : t.Vertex)
    {a b : Fin (Looptrees.childCount t w.1)} (hab : a.1 + 1 = b.1) :
    (BGW.Looptrees.loopPrimeGraph t).Adj
      ⟨⟨w.1 ++ [a.1], child_present t w a.2⟩⟩
      ⟨⟨w.1 ++ [b.1], child_present t w b.2⟩⟩ := by
  rw [BGW.Looptrees.loopPrimeGraph, SimpleGraph.fromRel_adj]
  have hne : (⟨⟨w.1 ++ [a.1], child_present t w a.2⟩⟩ :
      BGW.Looptrees.LoopPrimePoint t) ≠
      ⟨⟨w.1 ++ [b.1], child_present t w b.2⟩⟩ := by
    intro h
    have hval := congrArg (fun x : BGW.Looptrees.LoopPrimePoint t => x.val.1) h
    simp only at hval
    have hdrop := congrArg (fun l : List ℕ => l.drop w.1.length) hval
    simp at hdrop
    have : a.1 = b.1 := by simpa using hdrop
    omega
  refine ⟨hne, Or.inl (Or.inl ?_)⟩
  refine ⟨w.1, a.1, rfl, ?_⟩
  simp only [hab]

private lemma loopPrimeGraph_adj_parent_firstChild (t : PlaneTree) (w : t.Vertex)
    (hk : 0 < Looptrees.childCount t w.1) :
    (BGW.Looptrees.loopPrimeGraph t).Adj
      ⟨w⟩ ⟨⟨w.1 ++ [0], child_present t w hk⟩⟩ := by
  rw [BGW.Looptrees.loopPrimeGraph, SimpleGraph.fromRel_adj]
  have hne : (⟨w⟩ : BGW.Looptrees.LoopPrimePoint t) ≠
      ⟨⟨w.1 ++ [0], child_present t w hk⟩⟩ := by
    intro h
    have hval := congrArg (fun x : BGW.Looptrees.LoopPrimePoint t => x.val.1) h
    simp only at hval
    have hlen := congrArg List.length hval
    simp at hlen
  refine ⟨hne, Or.inl (Or.inr (Or.inl ?_))⟩
  rfl

private lemma cyclePoint_adj_of_adj (t : PlaneTree) (w : t.Vertex)
    {j j' : Fin (Looptrees.childCount t w.1)}
    (h : (SimpleGraph.cycleGraph (Looptrees.childCount t w.1)).Adj j j') :
    (BGW.Looptrees.contractedGraph t).Adj (cyclePoint t w j) (cyclePoint t w j') := by
  have hne : j ≠ j' := h.ne
  have hneC : cyclePoint t w j ≠ cyclePoint t w j' := fun hh => hne (cyclePoint_injective t w hh)
  rw [BGW.Looptrees.contractedGraph_adj_iff]
  refine ⟨hneC, ?_⟩
  have hd : BGW.Looptrees.cycleDist (Looptrees.childCount t w.1) j.1 j'.1 = 1 := by
    rw [← BGW.Looptrees.cycleGraph_dist_eq_cycleDist j j']
    exact SimpleGraph.dist_eq_one_iff_adj.mpr h
  have hj := j.2
  have hj' := j'.2
  have hneval : j.1 ≠ j'.1 := fun hh => hne (Fin.ext hh)
  simp only [BGW.Looptrees.cycleDist, Nat.dist] at hd
  have hcases : j.1 + 1 = j'.1 ∨ j'.1 + 1 = j.1 ∨
      (j.1 = 0 ∧ j'.1 = Looptrees.childCount t w.1 - 1) ∨
      (j'.1 = 0 ∧ j.1 = Looptrees.childCount t w.1 - 1) := by omega
  rcases hcases with h1 | h2 | ⟨hj0, hj'last⟩ | ⟨hj'0, hjlast⟩
  · refine ⟨⟨⟨w.1 ++ [j.1], child_present t w j.2⟩⟩,
      ⟨⟨w.1 ++ [j'.1], child_present t w j'.2⟩⟩, ?_, rfl, rfl⟩
    exact loopPrimeGraph_adj_child_of_sibling t w h1
  · refine ⟨⟨⟨w.1 ++ [j.1], child_present t w j.2⟩⟩,
      ⟨⟨w.1 ++ [j'.1], child_present t w j'.2⟩⟩, ?_, rfl, rfl⟩
    exact (loopPrimeGraph_adj_child_of_sibling t w h2).symm
  · have hk : 0 < Looptrees.childCount t w.1 := by omega
    have hlast := cyclePoint_last_eq t w hk
    have hj'eq : cyclePoint t w j' = BGW.Looptrees.toContracted t ⟨w⟩ := by
      have : j' = ⟨Looptrees.childCount t w.1 - 1, by omega⟩ := Fin.ext hj'last
      rw [this]
      exact hlast
    have hxeq : (⟨w.1 ++ [j.1], child_present t w j.2⟩ : t.Vertex) =
        ⟨w.1 ++ [0], child_present t w hk⟩ := by
      apply Subtype.ext
      simp [hj0]
    refine ⟨⟨⟨w.1 ++ [j.1], child_present t w j.2⟩⟩, ⟨w⟩, ?_, ?_, ?_⟩
    · rw [hxeq]
      exact (loopPrimeGraph_adj_parent_firstChild t w hk).symm
    · rfl
    · exact hj'eq.symm
  · have hk : 0 < Looptrees.childCount t w.1 := by omega
    have hlast := cyclePoint_last_eq t w hk
    have hjeq : cyclePoint t w j = BGW.Looptrees.toContracted t ⟨w⟩ := by
      have : j = ⟨Looptrees.childCount t w.1 - 1, by omega⟩ := Fin.ext hjlast
      rw [this]
      exact hlast
    have hyeq : (⟨w.1 ++ [j'.1], child_present t w j'.2⟩ : t.Vertex) =
        ⟨w.1 ++ [0], child_present t w hk⟩ := by
      apply Subtype.ext
      simp [hj'0]
    refine ⟨⟨w⟩, ⟨⟨w.1 ++ [j'.1], child_present t w j'.2⟩⟩, ?_, ?_, ?_⟩
    · rw [hyeq]
      exact loopPrimeGraph_adj_parent_firstChild t w hk
    · exact hjeq.symm
    · rfl

private noncomputable def cycleHom (t : PlaneTree) (w : t.Vertex) :
    SimpleGraph.cycleGraph (Looptrees.childCount t w.1) →g
      BGW.Looptrees.contractedGraph t where
  toFun := cyclePoint t w
  map_rel' := by
    intro a b hab
    exact cyclePoint_adj_of_adj t w hab

private theorem dist_cyclePoint_le (t : PlaneTree) (w : t.Vertex)
    (a b : Fin (Looptrees.childCount t w.1)) :
    (BGW.Looptrees.contractedGraph t).dist (cyclePoint t w a) (cyclePoint t w b) ≤
      BGW.Looptrees.cycleDist (Looptrees.childCount t w.1) a b := by
  obtain ⟨p, hp⟩ := (SimpleGraph.preconnected_cycleGraph a b).exists_walk_length_eq_dist
  calc
    (BGW.Looptrees.contractedGraph t).dist (cyclePoint t w a) (cyclePoint t w b) ≤
        (p.map (cycleHom t w)).length := SimpleGraph.dist_le _
    _ = p.length := SimpleGraph.Walk.length_map _ _
    _ = BGW.Looptrees.cycleDist (Looptrees.childCount t w.1) a b :=
      hp.trans (BGW.Looptrees.cycleGraph_dist_eq_cycleDist a b)

private theorem child_lt (t : PlaneTree) {p : List ℕ} {a : ℕ}
    (h : t.IsVertex (p ++ [a])) : a < Looptrees.childCount t p := by
  obtain ⟨u, hu⟩ := h.prefix
  have ha := (BGW.PlaneTree.isVertex_append_singleton_iff hu a).mp h
  simpa [Looptrees.childCount, hu] using ha

private lemma cycleVertex_cyclePosition_prefix {a x : List ℕ} (h : a <+: x) :
    Looptrees.cycleVertex a (Looptrees.cyclePosition a x) <+: x := by
  obtain ⟨s, rfl⟩ := h
  cases s with
  | nil =>
      rw [List.append_nil, cyclePosition_self]
      simp [Looptrees.cycleVertex]
  | cons b s =>
      rw [cyclePosition_append_cons]
      simp only [Looptrees.cycleVertex, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel]
      exact ⟨s, by simp⟩

private noncomputable def attachV (t : PlaneTree) (a x : t.Vertex) : t.Vertex :=
  ⟨Looptrees.cycleVertex a.1 (Looptrees.cyclePosition a.1 x.1),
    BGW.Looptrees.isVertex_cycleVertex a
      ⟨Looptrees.cyclePosition a.1 x.1,
        BGW.Looptrees.cyclePosition_lt_childCount_add_one (τ := t) a.1 x.2⟩⟩

private lemma attachV_prefix (t : PlaneTree) (a x : t.Vertex) (h : a.1 <+: x.1) :
    (attachV t a x).1 <+: x.1 :=
  cycleVertex_cyclePosition_prefix h

private lemma coord_strict_prefix (t : PlaneTree) {p x : t.Vertex}
    (h : p.1 <+: x.1) (hne : p.1 ≠ x.1) :
    coord t p x = Looptrees.cyclePosition p.1 x.1 - 1 := by
  unfold coord
  rw [ite_eq_left ⟨h, hne⟩]

private lemma coord_not_prefix (t : PlaneTree) {p x : t.Vertex}
    (h : ¬ p.1 <+: x.1) :
    coord t p x = Looptrees.childCount t p.1 - 1 := by
  unfold coord
  rw [ite_eq_right (fun hc => h hc.1)]

private lemma coord_append_cons (t : PlaneTree) (c : t.Vertex) (a : ℕ) (s : List ℕ)
    (hx : t.IsVertex (c.1 ++ a :: s)) :
    coord t c ⟨c.1 ++ a :: s, hx⟩ = a := by
  have hne : c.1 ≠ c.1 ++ a :: s := by
    intro h
    have hl := congrArg List.length h
    simp at hl
  have hcp : coord t c ⟨c.1 ++ a :: s, hx⟩ =
      Looptrees.cyclePosition c.1 (c.1 ++ a :: s) - 1 :=
    coord_strict_prefix (t := t) (p := c) (x := ⟨c.1 ++ a :: s, hx⟩)
      (List.prefix_append c.1 (a :: s)) hne
  rw [hcp, cyclePosition_append_cons]
  omega

private noncomputable def armCostC (t : PlaneTree) (c x : t.Vertex) : ℕ :=
  ∑ w : t.Vertex, if c.1 <+: w.1 then
    BGW.Looptrees.cycleDist (Looptrees.childCount t w.1)
      (coord t w x) (Looptrees.childCount t w.1 - 1)
  else 0

private lemma armCostC_step (t : PlaneTree) (c c' x : t.Vertex) (a : ℕ)
    (hc' : c'.1 = c.1 ++ [a]) (hpre : c'.1 <+: x.1) :
    armCostC t c x =
      BGW.Looptrees.cycleDist (Looptrees.childCount t c.1) (coord t c x)
        (Looptrees.childCount t c.1 - 1) + armCostC t c' x := by
  unfold armCostC
  let f : t.Vertex → ℕ := fun p =>
    BGW.Looptrees.cycleDist (Looptrees.childCount t p.1) (coord t p x)
      (Looptrees.childCount t p.1 - 1)
  have hcw : ¬ c'.1 <+: c.1 := by
    intro hsub
    have hl := hsub.length_le
    rw [hc'] at hl
    simp at hl
  have hterm : ∀ p : t.Vertex,
      (if c.1 <+: p.1 then f p else 0) =
        (if p = c then f c else 0) + (if c'.1 <+: p.1 then f p else 0) := by
    intro p
    by_cases hp : p = c
    · subst p
      rw [ite_eq_left List.prefix_rfl, ite_eq_left rfl, ite_eq_right (by simp [hcw])]
      simp
    · by_cases hcp : c'.1 <+: p.1
      · have hcp0 : c.1 <+: p.1 := by
          rw [hc'] at hcp
          exact (List.prefix_append c.1 [a]).trans hcp
        rw [ite_eq_left hcp0, ite_eq_right hp, ite_eq_left hcp]
        simp
      · by_cases hcp0 : c.1 <+: p.1
        · have hpx : ¬ p.1 <+: x.1 := by
            intro hpxt
            have hlen : c.1.length < p.1.length := by
              have hle := hcp0.length_le
              by_contra hn
              have heq := hcp0.eq_of_length (by omega)
              exact hp (Subtype.ext heq.symm)
            apply hcp
            have hlen' : c'.1.length ≤ p.1.length := by
              rw [hc']
              simp
              omega
            exact List.prefix_of_prefix_length_le hpre hpxt hlen'
          have hf : f p = 0 := by
            simp only [f]
            rw [coord_not_prefix t hpx, BGW.Looptrees.cycleDist_self]
          rw [ite_eq_left hcp0, ite_eq_right hp, ite_eq_right hcp, hf]
        · rw [ite_eq_right hcp0, ite_eq_right hp, ite_eq_right hcp]
  change (∑ p : t.Vertex, if c.1 <+: p.1 then f p else 0) =
    BGW.Looptrees.cycleDist (Looptrees.childCount t c.1) (coord t c x)
      (Looptrees.childCount t c.1 - 1) +
      ∑ p : t.Vertex, if c'.1 <+: p.1 then f p else 0
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp [f]

private lemma dist_parent_child_le (t : PlaneTree) (c : t.Vertex) (a : ℕ)
    (ha : a < Looptrees.childCount t c.1) :
    (BGW.Looptrees.contractedGraph t).dist (BGW.Looptrees.toContracted t ⟨c⟩)
        (BGW.Looptrees.toContracted t ⟨⟨c.1 ++ [a], child_present t c ha⟩⟩) ≤
      BGW.Looptrees.cycleDist (Looptrees.childCount t c.1) a
        (Looptrees.childCount t c.1 - 1) := by
  have hk : 0 < Looptrees.childCount t c.1 := by omega
  have h := dist_cyclePoint_le t c ⟨Looptrees.childCount t c.1 - 1, by omega⟩ ⟨a, ha⟩
  rw [cyclePoint_last_eq t c hk] at h
  change (BGW.Looptrees.contractedGraph t).dist (BGW.Looptrees.toContracted t ⟨c⟩)
      (BGW.Looptrees.toContracted t ⟨⟨c.1 ++ [a], child_present t c ha⟩⟩) ≤
      BGW.Looptrees.cycleDist (Looptrees.childCount t c.1)
        (Looptrees.childCount t c.1 - 1) a at h
  rw [BGW.Looptrees.cycleDist_comm] at h
  exact h

private theorem arm_boundC_aux (t : PlaneTree) (s : List ℕ) (c : t.Vertex)
    (hx : t.IsVertex (c.1 ++ s)) :
    (BGW.Looptrees.contractedGraph t).dist (BGW.Looptrees.toContracted t ⟨c⟩)
        (BGW.Looptrees.toContracted t ⟨⟨c.1 ++ s, hx⟩⟩) ≤
      armCostC t c ⟨c.1 ++ s, hx⟩ := by
  induction s generalizing c with
  | nil =>
      have he : (⟨c.1 ++ [], hx⟩ : t.Vertex) = c := by
        apply Subtype.ext
        simp
      rw [he, SimpleGraph.dist_self]
      exact Nat.zero_le _
  | cons a s ih =>
      have hx' : t.IsVertex ((c.1 ++ [a]) ++ s) := by
        simpa only [List.append_assoc, List.singleton_append] using hx
      have hcvalid : t.IsVertex (c.1 ++ [a]) := hx'.prefix
      let c' : t.Vertex := ⟨c.1 ++ [a], hcvalid⟩
      let x' : t.Vertex := ⟨c.1 ++ a :: s, hx⟩
      let x'' : t.Vertex := ⟨c'.1 ++ s, by simpa [c', List.append_assoc] using hx'⟩
      have ha : a < Looptrees.childCount t c.1 := child_lt t hcvalid
      have hd := dist_parent_child_le t c a ha
      have ht := (BGW.Looptrees.contractedGraph_connected t).dist_triangle
        (u := BGW.Looptrees.toContracted t ⟨c⟩)
        (v := BGW.Looptrees.toContracted t ⟨c'⟩)
        (w := BGW.Looptrees.toContracted t ⟨x'⟩)
      have hi : (BGW.Looptrees.contractedGraph t).dist
          (BGW.Looptrees.toContracted t ⟨c'⟩) (BGW.Looptrees.toContracted t ⟨x''⟩) ≤
          armCostC t c' x'' := ih c' x''.2
      have hpoint : x'' = x' := by
        apply Subtype.ext
        simp [x'', x', c']
      rw [hpoint] at hi
      have hcoord : coord t c x' = a := coord_append_cons t c a s hx
      have hc'eq : c'.1 = c.1 ++ [a] := rfl
      have hpre : c'.1 <+: x'.1 := ⟨s, by simp [c', x']⟩
      have hstep := armCostC_step t c c' x' a hc'eq hpre
      rw [hstep]
      have hd' : (BGW.Looptrees.contractedGraph t).dist
          (BGW.Looptrees.toContracted t ⟨c⟩)
          (BGW.Looptrees.toContracted t ⟨c'⟩) ≤
          BGW.Looptrees.cycleDist (Looptrees.childCount t c.1) (coord t c x')
            (Looptrees.childCount t c.1 - 1) := by
        rw [hcoord]
        simpa [c'] using hd
      exact le_trans ht (add_le_add hd' hi)

private lemma arm_boundC (t : PlaneTree) (c x : t.Vertex) (h : c.1 <+: x.1) :
    (BGW.Looptrees.contractedGraph t).dist (BGW.Looptrees.toContracted t ⟨c⟩)
        (BGW.Looptrees.toContracted t ⟨x⟩) ≤ armCostC t c x := by
  obtain ⟨s, hs⟩ := h
  have hx : t.IsVertex (c.1 ++ s) := by
    rw [hs]
    exact x.2
  have hb := arm_boundC_aux t s c hx
  have hxeq : (⟨c.1 ++ s, hx⟩ : t.Vertex) = x := Subtype.ext hs
  rwa [hxeq] at hb

private lemma attachV_eq_self (t : PlaneTree) (a : t.Vertex) : attachV t a a = a := by
  apply Subtype.ext
  simp [attachV, cyclePosition_self, Looptrees.cycleVertex]

private lemma attachV_length_of_strict (t : PlaneTree) {a x : t.Vertex}
    (h : a.1 <+: x.1) (hne : a.1 ≠ x.1) :
    (attachV t a x).1.length = a.1.length + 1 := by
  obtain ⟨s, hs⟩ := h
  cases s with
  | nil => exact (hne (by simpa using hs)).elim
  | cons b s =>
      unfold attachV
      simp only
      rw [show Looptrees.cyclePosition a.1 x.1 = b + 1 by
        rw [← hs]; exact cyclePosition_append_cons a.1 s b]
      simp [Looptrees.cycleVertex]

private lemma attachV_length_ge (t : PlaneTree) {a x : t.Vertex} (h : a.1 <+: x.1) :
    a.1.length ≤ (attachV t a x).1.length := by
  by_cases hxa : a.1 = x.1
  · have hxeq : x = a := Subtype.ext hxa.symm
    subst x
    rw [attachV_eq_self]
  · have := attachV_length_of_strict t h hxa
    omega

private lemma position_strict_prefix' {p a x : List ℕ}
    (hpa : p <+: a) (hne : p ≠ a) (hax : a <+: x) :
    Looptrees.cyclePosition p x = Looptrees.cyclePosition p a := by
  obtain ⟨s, rfl⟩ := hax
  induction a generalizing p with
  | nil =>
      have := List.prefix_nil.mp hpa
      exact (hne this).elim
  | cons b a ih =>
      cases p with
      | nil => simp [Looptrees.cyclePosition]
      | cons c p =>
          obtain ⟨rfl, hp⟩ := List.cons_prefix_cons.mp hpa
          simp only [List.cons_append, cyclePosition_cons_cons, ↓reduceIte]
          exact ih hp (by intro h; exact hne (congrArg (List.cons c) h))

private noncomputable def commonAncestorV (t : PlaneTree) (x y : t.Vertex) : t.Vertex :=
  ⟨BGW.PlaneTree.lca x.1 y.1, BGW.PlaneTree.isVertex_lca x.2 y.2⟩

private lemma attachV_toContracted_eq_cyclePoint (t : PlaneTree) (a x : t.Vertex)
    (hax : a.1 <+: x.1) (hk : 0 < Looptrees.childCount t a.1) :
    BGW.Looptrees.toContracted t ⟨attachV t a x⟩ =
      cyclePoint t a ⟨coord t a x, by
        have := coord_le_childCount_sub_one t a x
        omega⟩ := by
  by_cases hxa : x = a
  · subst x
    have hc : attachV t a a = a := attachV_eq_self t a
    have hcoord : coord t a a = Looptrees.childCount t a.1 - 1 := by
      unfold coord
      rw [ite_eq_right (by simp)]
    have hidx : (⟨coord t a a, by
        have := coord_le_childCount_sub_one t a a
        omega⟩ : Fin (Looptrees.childCount t a.1)) =
        ⟨Looptrees.childCount t a.1 - 1, by omega⟩ := Fin.ext hcoord
    rw [hc, hidx]
    exact (cyclePoint_last_eq t a hk).symm
  · have hne : a.1 ≠ x.1 := fun h => hxa (Subtype.ext h.symm)
    obtain ⟨s, hs⟩ := hax
    cases s with
    | nil => exact (hne (by simpa using hs)).elim
    | cons b s =>
        have hpos : Looptrees.cyclePosition a.1 x.1 = b + 1 := by
          rw [← hs]
          exact cyclePosition_append_cons a.1 s b
        have hpre : a.1 <+: x.1 := by
          rw [← hs]
          exact ⟨b :: s, rfl⟩
        have hcoord : coord t a x = b := by
          rw [coord_strict_prefix (t := t) (p := a) (x := x) hpre hne, hpos]
          omega
        have hv : t.IsVertex (a.1 ++ [b]) := by
          have hs' : t.IsVertex ((a.1 ++ [b]) ++ s) := by
            have : t.IsVertex (a.1 ++ b :: s) := by rw [hs]; exact x.2
            simpa [List.append_assoc] using this
          exact hs'.prefix
        have hb : b < Looptrees.childCount t a.1 := child_lt t hv
        have hidx : (⟨coord t a x, by
            have := coord_le_childCount_sub_one t a x
            omega⟩ : Fin (Looptrees.childCount t a.1)) = ⟨b, hb⟩ := Fin.ext hcoord
        rw [hidx]
        unfold cyclePoint
        apply congrArg (BGW.Looptrees.toContracted t)
        apply BGW.Looptrees.LoopPrimePoint.ext
        apply Subtype.ext
        unfold attachV
        simp only
        rw [hpos]
        simp [Looptrees.cycleVertex]

private lemma attachV_arm_term (t : PlaneTree) (a x p : t.Vertex)
    (hax : a.1 <+: x.1) :
    (if (attachV t a x).1 <+: p.1 then
      BGW.Looptrees.cycleDist (Looptrees.childCount t p.1) (coord t p x)
        (Looptrees.childCount t p.1 - 1) else 0) =
    if a.1 <+: p.1 ∧ a.1 ≠ p.1 then
      BGW.Looptrees.cycleDist (Looptrees.childCount t p.1) (coord t p x)
        (Looptrees.childCount t p.1 - 1) else 0 := by
  let c := attachV t a x
  have hcpref : c.1 <+: x.1 := attachV_prefix t a x hax
  by_cases hpx : p.1 <+: x.1
  · by_cases hpa : p = a
    · subst p
      by_cases hxeq : x = a
      · subst x
        have hc : c = a := attachV_eq_self t a
        have hcoord : coord t a a = Looptrees.childCount t a.1 - 1 := by
          unfold coord
          rw [ite_eq_right (by simp)]
        have hf0 : BGW.Looptrees.cycleDist (Looptrees.childCount t a.1)
            (coord t a a) (Looptrees.childCount t a.1 - 1) = 0 := by
          rw [hcoord, BGW.Looptrees.cycleDist_self]
        simp [c, hc, hf0]
      · have hne : a.1 ≠ x.1 := fun h => hxeq (Subtype.ext h.symm)
        have hlen : c.1.length = a.1.length + 1 := by
          simpa [c] using attachV_length_of_strict t hax hne
        have hnotcp : ¬ c.1 <+: a.1 := by
          intro hsub
          have := hsub.length_le
          omega
        have hnotR : ¬ (a.1 <+: a.1 ∧ a.1 ≠ a.1) := by simp
        rw [ite_eq_right hnotcp, ite_eq_right hnotR]
    · rcases List.prefix_or_prefix_of_prefix hpx hax with hpa' | hap'
      · have hpa_ne : p.1 ≠ a.1 := fun h => hpa (Subtype.ext h)
        have hplt : p.1.length < a.1.length := by
          have hle := hpa'.length_le
          by_contra hn
          have heqLen : p.1.length = a.1.length := by omega
          exact hpa_ne (hpa'.eq_of_length heqLen)
        have hnotcp : ¬ c.1 <+: p.1 := by
          intro hsub
          have h1 := hsub.length_le
          have h2 : a.1.length ≤ c.1.length := by
            simpa [c] using attachV_length_ge t hax
          omega
        have hnotR : ¬ (a.1 <+: p.1 ∧ a.1 ≠ p.1) := by
          rintro ⟨hap, _⟩
          have hlenEq : p.1.length = a.1.length := by
            have := hap.length_le
            have := hpa'.length_le
            omega
          exact hpa (Subtype.ext (hpa'.eq_of_length hlenEq))
        rw [ite_eq_right hnotcp, ite_eq_right hnotR]
      · have hneap : a.1 ≠ p.1 := fun h => hpa (Subtype.ext h.symm)
        have hne : a.1 ≠ x.1 := by
          intro h
          have hpxa : p.1 <+: a.1 := by
            have hcopy := hpx
            rw [← h] at hcopy
            exact hcopy
          have hlenEq : a.1.length = p.1.length := by
            have := hap'.length_le
            have := hpxa.length_le
            omega
          exact hneap (hap'.eq_of_length hlenEq)
        have hlen : c.1.length = a.1.length + 1 := by
          simpa [c] using attachV_length_of_strict t hax hne
        have hstrict : a.1.length + 1 ≤ p.1.length := by
          have hle := hap'.length_le
          have hneq : a.1.length ≠ p.1.length := by
            intro heqLen
            exact hneap (hap'.eq_of_length heqLen)
          omega
        have hcp : c.1 <+: p.1 :=
          List.prefix_of_prefix_length_le hcpref hpx (by omega)
        have hnotR : a.1 <+: p.1 ∧ a.1 ≠ p.1 := ⟨hap', hneap⟩
        rw [ite_eq_left hcp, ite_eq_left hnotR]
  · have hf0 : BGW.Looptrees.cycleDist (Looptrees.childCount t p.1)
        (coord t p x) (Looptrees.childCount t p.1 - 1) = 0 := by
      rw [coord_not_prefix t hpx, BGW.Looptrees.cycleDist_self]
    rw [hf0]
    simp

private lemma lca_term_coord (t : PlaneTree) (x y p : t.Vertex) :
    let a := commonAncestorV t x y
    BGW.Looptrees.cycleDist (Looptrees.childCount t p.1) (coord t p x) (coord t p y) =
      (if a.1 <+: p.1 ∧ a.1 ≠ p.1 then
        BGW.Looptrees.cycleDist (Looptrees.childCount t p.1) (coord t p x)
          (Looptrees.childCount t p.1 - 1) else 0) +
      (if p = a then BGW.Looptrees.cycleDist (Looptrees.childCount t a.1)
        (coord t a x) (coord t a y) else 0) +
      (if a.1 <+: p.1 ∧ a.1 ≠ p.1 then
        BGW.Looptrees.cycleDist (Looptrees.childCount t p.1) (coord t p y)
          (Looptrees.childCount t p.1 - 1) else 0) := by
  intro a
  have hax : a.1 <+: x.1 := BGW.PlaneTree.lca_prefix_left x.1 y.1
  have hay : a.1 <+: y.1 := BGW.PlaneTree.lca_prefix_right x.1 y.1
  by_cases hpa : p = a
  · subst p
    simp
  have hne_a : p.1 ≠ a.1 := fun h => hpa (Subtype.ext h)
  by_cases hpre : p.1 <+: a.1
  · have hpne : p.1 ≠ a.1 := hne_a
    have hpx : p.1 <+: x.1 := hpre.trans hax
    have hpy : p.1 <+: y.1 := hpre.trans hay
    have hlt : p.1.length < a.1.length := by
      by_contra hn
      have heqLen : p.1.length = a.1.length := by
        have := hpre.length_le
        omega
      exact hpne (hpre.eq_of_length heqLen)
    have hpxne : p.1 ≠ x.1 := by
      intro h
      have hl2 := hax.length_le
      have := congrArg List.length h
      omega
    have hpyne : p.1 ≠ y.1 := by
      intro h
      have hl2 := hay.length_le
      have := congrArg List.length h
      omega
    have hc : coord t p x = coord t p y := by
      rw [coord_strict_prefix (t := t) (p := p) (x := x) hpx hpxne,
        coord_strict_prefix (t := t) (p := p) (x := y) hpy hpyne]
      rw [position_strict_prefix' hpre hpne hax, position_strict_prefix' hpre hpne hay]
    have hnot1 : ¬ (a.1 <+: p.1 ∧ a.1 ≠ p.1) := by
      rintro ⟨hap, hne⟩
      have heqLen : a.1.length = p.1.length := by
        have := hap.length_le
        have := hpre.length_le
        omega
      exact hne_a (hpre.eq_of_length heqLen.symm)
    simp [hpa, hnot1, hc, BGW.Looptrees.cycleDist_self]
  · by_cases hap : a.1 <+: p.1
    · have hnot1 : a.1 <+: p.1 ∧ a.1 ≠ p.1 := ⟨hap, fun h => hne_a h.symm⟩
      by_cases hpx : p.1 <+: x.1
      · have hpy : ¬ p.1 <+: y.1 := by
          intro hpy
          have hpal : p.1 <+: a.1 := (BGW.PlaneTree.prefix_lca_iff p.1 x.1 y.1).mpr ⟨hpx, hpy⟩
          have hlenEq : a.1.length = p.1.length := by
            have := hap.length_le
            have := hpal.length_le
            omega
          exact hne_a (hap.eq_of_length hlenEq).symm
        have hcy : coord t p y = Looptrees.childCount t p.1 - 1 := coord_not_prefix t hpy
        simp [hpa, hnot1, hcy, BGW.Looptrees.cycleDist_self]
      · by_cases hpy : p.1 <+: y.1
        · have hcx : coord t p x = Looptrees.childCount t p.1 - 1 := coord_not_prefix t hpx
          rw [hcx]
          conv_lhs => rw [BGW.Looptrees.cycleDist_comm]
          simp [hpa, hnot1, BGW.Looptrees.cycleDist_self]
        · have hcx : coord t p x = Looptrees.childCount t p.1 - 1 := coord_not_prefix t hpx
          have hcy : coord t p y = Looptrees.childCount t p.1 - 1 := coord_not_prefix t hpy
          rw [hcx, hcy, BGW.Looptrees.cycleDist_self]
          simp [hpa, hnot1]
    · have hpx : ¬ p.1 <+: x.1 := by
        intro h
        rcases List.prefix_or_prefix_of_prefix h hax with hpa' | hap'
        · exact hpre hpa'
        · exact hap hap'
      have hpy : ¬ p.1 <+: y.1 := by
        intro h
        rcases List.prefix_or_prefix_of_prefix h hay with hpa' | hap'
        · exact hpre hpa'
        · exact hap hap'
      have hcx : coord t p x = Looptrees.childCount t p.1 - 1 := coord_not_prefix t hpx
      have hcy : coord t p y = Looptrees.childCount t p.1 - 1 := coord_not_prefix t hpy
      have hnot1 : ¬ (a.1 <+: p.1 ∧ a.1 ≠ p.1) := fun h => hap h.1
      simp [hpa, hnot1, hcx, hcy, BGW.Looptrees.cycleDist_self]

private lemma lca_split_coord (t : PlaneTree) (x y : t.Vertex) :
    contractedPotential t (BGW.Looptrees.toContracted t ⟨x⟩)
        (BGW.Looptrees.toContracted t ⟨y⟩) =
      armCostC t (attachV t (commonAncestorV t x y) x) x +
      BGW.Looptrees.cycleDist (Looptrees.childCount t (commonAncestorV t x y).1)
        (coord t (commonAncestorV t x y) x) (coord t (commonAncestorV t x y) y) +
      armCostC t (attachV t (commonAncestorV t x y) y) y := by
  let a := commonAncestorV t x y
  rw [contractedPotential_toContracted]
  have hax : a.1 <+: x.1 := BGW.PlaneTree.lca_prefix_left x.1 y.1
  have hay : a.1 <+: y.1 := BGW.PlaneTree.lca_prefix_right x.1 y.1
  have hxterm : ∀ p : t.Vertex,
      (if (attachV t a x).1 <+: p.1 then
        BGW.Looptrees.cycleDist (Looptrees.childCount t p.1) (coord t p x)
          (Looptrees.childCount t p.1 - 1) else 0) =
      if a.1 <+: p.1 ∧ a.1 ≠ p.1 then
        BGW.Looptrees.cycleDist (Looptrees.childCount t p.1) (coord t p x)
          (Looptrees.childCount t p.1 - 1) else 0 :=
    fun p => attachV_arm_term t a x p hax
  have hyterm : ∀ p : t.Vertex,
      (if (attachV t a y).1 <+: p.1 then
        BGW.Looptrees.cycleDist (Looptrees.childCount t p.1) (coord t p y)
          (Looptrees.childCount t p.1 - 1) else 0) =
      if a.1 <+: p.1 ∧ a.1 ≠ p.1 then
        BGW.Looptrees.cycleDist (Looptrees.childCount t p.1) (coord t p y)
          (Looptrees.childCount t p.1 - 1) else 0 :=
    fun p => attachV_arm_term t a y p hay
  unfold armCostC
  have hxsum : (∑ w : t.Vertex, if (attachV t a x).1 <+: w.1 then
      BGW.Looptrees.cycleDist (Looptrees.childCount t w.1) (coord t w x)
        (Looptrees.childCount t w.1 - 1) else 0) =
    ∑ w : t.Vertex, if (a.1 <+: w.1 ∧ a.1 ≠ w.1) then
      BGW.Looptrees.cycleDist (Looptrees.childCount t w.1) (coord t w x)
        (Looptrees.childCount t w.1 - 1) else 0 :=
    Finset.sum_congr rfl fun w _ => attachV_arm_term t a x w hax
  have hysum : (∑ w : t.Vertex, if (attachV t a y).1 <+: w.1 then
      BGW.Looptrees.cycleDist (Looptrees.childCount t w.1) (coord t w y)
        (Looptrees.childCount t w.1 - 1) else 0) =
    ∑ w : t.Vertex, if (a.1 <+: w.1 ∧ a.1 ≠ w.1) then
      BGW.Looptrees.cycleDist (Looptrees.childCount t w.1) (coord t w y)
        (Looptrees.childCount t w.1 - 1) else 0 :=
    Finset.sum_congr rfl fun w _ => attachV_arm_term t a y w hay
  rw [hxsum, hysum]
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset t.Vertex)) rfl
    (fun p _ => lca_term_coord t x y p)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    using h

private theorem dist_le_contractedPotential (t : PlaneTree) (x y : t.Vertex) :
    (BGW.Looptrees.contractedGraph t).dist
        (BGW.Looptrees.toContracted t ⟨x⟩)
        (BGW.Looptrees.toContracted t ⟨y⟩) ≤
      contractedPotential t (BGW.Looptrees.toContracted t ⟨x⟩)
        (BGW.Looptrees.toContracted t ⟨y⟩) := by
  let a := commonAncestorV t x y
  have hax : a.1 <+: x.1 := BGW.PlaneTree.lca_prefix_left x.1 y.1
  have hay : a.1 <+: y.1 := BGW.PlaneTree.lca_prefix_right x.1 y.1
  by_cases hk : Looptrees.childCount t a.1 = 0
  · have hxeq : x = a := by
      obtain ⟨s, hs⟩ := hax
      cases s with
      | nil => exact Subtype.ext (by simpa using hs.symm)
      | cons b s =>
          have hv : t.IsVertex (a.1 ++ [b]) := by
            have hs' : t.IsVertex ((a.1 ++ [b]) ++ s) := by
              have : t.IsVertex (a.1 ++ b :: s) := by rw [hs]; exact x.2
              simpa [List.append_assoc] using this
            exact hs'.prefix
          have := child_lt t hv
          omega
    have hyeq : y = a := by
      obtain ⟨s, hs⟩ := hay
      cases s with
      | nil => exact Subtype.ext (by simpa using hs.symm)
      | cons b s =>
          have hv : t.IsVertex (a.1 ++ [b]) := by
            have hs' : t.IsVertex ((a.1 ++ [b]) ++ s) := by
              have : t.IsVertex (a.1 ++ b :: s) := by rw [hs]; exact y.2
              simpa [List.append_assoc] using this
            exact hs'.prefix
          have := child_lt t hv
          omega
    rw [hxeq, hyeq, SimpleGraph.dist_self, contractedPotential_self]
  · have hkpos : 0 < Looptrees.childCount t a.1 := Nat.pos_of_ne_zero hk
    let c := attachV t a x
    let d := attachV t a y
    have hcxpref : c.1 <+: x.1 := attachV_prefix t a x hax
    have hdypref : d.1 <+: y.1 := attachV_prefix t a y hay
    have hcxlt : coord t a x < Looptrees.childCount t a.1 := by
      have := coord_le_childCount_sub_one t a x; omega
    have hcylt : coord t a y < Looptrees.childCount t a.1 := by
      have := coord_le_childCount_sub_one t a y; omega
    have hceq : BGW.Looptrees.toContracted t ⟨c⟩ =
        cyclePoint t a ⟨coord t a x, by
          have := coord_le_childCount_sub_one t a x; omega⟩ :=
      attachV_toContracted_eq_cyclePoint t a x hax hkpos
    have hdeq : BGW.Looptrees.toContracted t ⟨d⟩ =
        cyclePoint t a ⟨coord t a y, by
          have := coord_le_childCount_sub_one t a y; omega⟩ :=
      attachV_toContracted_eq_cyclePoint t a y hay hkpos
    have hcent := dist_cyclePoint_le t a
      ⟨coord t a x, hcxlt⟩ ⟨coord t a y, hcylt⟩
    rw [← hceq, ← hdeq] at hcent
    have hxarm := arm_boundC t c x hcxpref
    have hyarm := arm_boundC t d y hdypref
    have hxc : (BGW.Looptrees.contractedGraph t).dist
        (BGW.Looptrees.toContracted t ⟨x⟩) (BGW.Looptrees.toContracted t ⟨c⟩) ≤
        armCostC t c x := by
      rw [SimpleGraph.dist_comm]
      exact hxarm
    have hdy : (BGW.Looptrees.contractedGraph t).dist
        (BGW.Looptrees.toContracted t ⟨d⟩) (BGW.Looptrees.toContracted t ⟨y⟩) ≤
        armCostC t d y := hyarm
    have htr1 := (BGW.Looptrees.contractedGraph_connected t).dist_triangle
      (u := BGW.Looptrees.toContracted t ⟨x⟩)
      (v := BGW.Looptrees.toContracted t ⟨c⟩)
      (w := BGW.Looptrees.toContracted t ⟨y⟩)
    have htr2 := (BGW.Looptrees.contractedGraph_connected t).dist_triangle
      (u := BGW.Looptrees.toContracted t ⟨c⟩)
      (v := BGW.Looptrees.toContracted t ⟨d⟩)
      (w := BGW.Looptrees.toContracted t ⟨y⟩)
    have hsplit := lca_split_coord t x y
    calc
      (BGW.Looptrees.contractedGraph t).dist
          (BGW.Looptrees.toContracted t ⟨x⟩)
          (BGW.Looptrees.toContracted t ⟨y⟩) ≤
          (BGW.Looptrees.contractedGraph t).dist
            (BGW.Looptrees.toContracted t ⟨x⟩)
            (BGW.Looptrees.toContracted t ⟨c⟩) +
          (BGW.Looptrees.contractedGraph t).dist
            (BGW.Looptrees.toContracted t ⟨c⟩)
            (BGW.Looptrees.toContracted t ⟨y⟩) := htr1
      _ ≤ (BGW.Looptrees.contractedGraph t).dist
            (BGW.Looptrees.toContracted t ⟨x⟩)
            (BGW.Looptrees.toContracted t ⟨c⟩) +
          ((BGW.Looptrees.contractedGraph t).dist
            (BGW.Looptrees.toContracted t ⟨c⟩)
            (BGW.Looptrees.toContracted t ⟨d⟩) +
          (BGW.Looptrees.contractedGraph t).dist
            (BGW.Looptrees.toContracted t ⟨d⟩)
            (BGW.Looptrees.toContracted t ⟨y⟩)) := by
        exact add_le_add_right htr2 _
      _ ≤ armCostC t c x +
          (BGW.Looptrees.cycleDist (Looptrees.childCount t a.1)
            (coord t a x) (coord t a y) + armCostC t d y) := by
        apply add_le_add hxc
        exact add_le_add hcent hdy
      _ = armCostC t c x +
          BGW.Looptrees.cycleDist (Looptrees.childCount t a.1)
            (coord t a x) (coord t a y) + armCostC t d y := (Nat.add_assoc _ _ _).symm
      _ = contractedPotential t (BGW.Looptrees.toContracted t ⟨x⟩)
            (BGW.Looptrees.toContracted t ⟨y⟩) := hsplit.symm

private lemma dist_eq_contractedPotential (t : PlaneTree)
    (A B : BGW.Looptrees.ContractedLoopPoint t) :
    (BGW.Looptrees.contractedGraph t).dist A B = contractedPotential t A B := by
  obtain ⟨x, rfl⟩ := BGW.Looptrees.toContracted_surjective t A
  obtain ⟨y, rfl⟩ := BGW.Looptrees.toContracted_surjective t B
  refine le_antisymm ?_ (contractedPotential_le_dist t _ _)
  have h := dist_le_contractedPotential t x.val y.val
  -- x.val : t.Vertex, and x = ⟨x.val⟩ definitionally
  change (BGW.Looptrees.contractedGraph t).dist
      (BGW.Looptrees.toContracted t x) (BGW.Looptrees.toContracted t y) ≤
      contractedPotential t (BGW.Looptrees.toContracted t x)
        (BGW.Looptrees.toContracted t y)
  exact h

private lemma wordLoopDist_eq_contractedPotential_cast (t : PlaneTree)
    (i j : Fin t.size) (hij : i.1 ≤ j.1) :
    wordLoopDist (treeWord t) i.1 j.1 =
      (contractedPotential t
        (BGW.Looptrees.toContracted t ⟨t.dfsEquiv i⟩)
        (BGW.Looptrees.toContracted t ⟨t.dfsEquiv j⟩) : ℝ) := by
  rw [wordLoopDist_eq_sum_fin t i j hij, contractedPotential_toContracted, Nat.cast_sum]
  have hre : (∑ r : Fin t.size, (BGW.Looptrees.cycleDist
        (Looptrees.childCount t (t.dfsEquiv r).1)
        (coord t (t.dfsEquiv r) (t.dfsEquiv i))
        (coord t (t.dfsEquiv r) (t.dfsEquiv j)) : ℝ)) =
      ∑ w : t.Vertex, (BGW.Looptrees.cycleDist (Looptrees.childCount t w.1)
        (coord t w (t.dfsEquiv i)) (coord t w (t.dfsEquiv j)) : ℝ) := by
    exact Equiv.sum_comp t.dfsEquiv (fun w : t.Vertex =>
      (BGW.Looptrees.cycleDist (Looptrees.childCount t w.1)
        (coord t w (t.dfsEquiv i)) (coord t w (t.dfsEquiv j)) : ℝ))
  exact hre

/-- The word distance between two depth-first positions is the graph distance between their classes in the contracted looptree. -/
theorem wordLoopDist_eq_contracted_dist (t : PlaneTree) (i j : Fin t.size) (hij : i ≤ j) :
    wordLoopDist (treeWord t) i j =
      dist (Looptrees.toContracted t ⟨t.dfsEquiv i⟩)
        (Looptrees.toContracted t ⟨t.dfsEquiv j⟩) := by
  have hval : i.1 ≤ j.1 := hij
  rw [wordLoopDist_eq_contractedPotential_cast t i j hval, BGW.Looptrees.dist_contracted_eq,
    dist_eq_contractedPotential]

end LevyMaps
