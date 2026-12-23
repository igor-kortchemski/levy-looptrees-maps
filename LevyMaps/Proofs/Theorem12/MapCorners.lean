module

public import LevyMaps.Proofs.Theorem12.TreeWord
public import LevyMaps.Statements.MapDefinitions
public import BGW.Tree.BranchingOff
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour

/-!
# The corners of a map in the depth-first order of its tree
-/

@[expose] public section

namespace LevyMaps

open BGW BGW.PlaneTree BGW.RandomMaps

/-! ### Auxiliary facts about rightmost leaves, labels and the degree walk -/

/-- The address of the rightmost leaf of a plane tree. -/
private def rlLeaf : PlaneTree → List ℕ :=
  PlaneTree.fold fun cs => match cs.reverse with
    | [] => []
    | c :: _ => (cs.length - 1) :: c

private theorem rlLeaf_node (ts : List PlaneTree) (s : PlaneTree) :
    rlLeaf (PlaneTree.node (ts ++ [s])) = ts.length :: rlLeaf s := by
  simp [rlLeaf, PlaneTree.fold_node, List.reverse_append]

private theorem rlLeaf_leaf : rlLeaf PlaneTree.leaf = [] := by
  simp [rlLeaf, PlaneTree.leaf]

private theorem fringe_rlLeaf (t : PlaneTree) :
    t.fringe? (rlLeaf t) = some PlaneTree.leaf := by
  induction t with
  | node ts ih =>
    cases ts using List.reverseRecOn with
    | nil => simp [rlLeaf, PlaneTree.leaf]
    | append_singleton ts s =>
      rw [rlLeaf_node, fringe?_node_cons]
      simpa using ih s (by simp)

private theorem rightmostLeafProjection_val (L : WellLabelledPlaneTree) (j : Fin L.tree.size) :
    (rightmostLeafProjection L j).1.1 =
      (L.tree.dfsEquiv j).1 ++ rlLeaf (subtree (L.tree.dfsEquiv j)) := by
  rfl

private theorem isVertex_rlLeaf {t : PlaneTree} (u : t.Vertex) :
    t.IsVertex (u.1 ++ rlLeaf (subtree u)) := by
  refine ⟨PlaneTree.leaf, ?_⟩
  rw [fringe?_append, fringe_subtree, Option.bind_some, fringe_rlLeaf]

private theorem isLeaf_rlLeaf {t : PlaneTree} (u : t.Vertex) :
    t.IsLeaf (u.1 ++ rlLeaf (subtree u)) := by
  change t.fringe? (u.1 ++ rlLeaf (subtree u)) = some PlaneTree.leaf
  rw [fringe?_append, fringe_subtree, Option.bind_some, fringe_rlLeaf]

private theorem label_rlLeaf_aux (L : WellLabelledPlaneTree) (t : PlaneTree) :
    ∀ (u : L.tree.Vertex), subtree u = t →
      L.label ⟨u.1 ++ rlLeaf (subtree u), isVertex_rlLeaf u⟩ = L.label u := by
  induction t with
  | node ts ih =>
    intro u hu
    cases ts using List.reverseRecOn with
    | nil =>
      have hac : rlLeaf (subtree u) = [] := by rw [hu]; exact rlLeaf_leaf
      exact congrArg L.label (Subtype.ext (by simp [hac]))
    | append_singleton ts t =>
      have hd : outdegree u = ts.length + 1 := by simp [outdegree, hu]
      let v := childVertex u ⟨ts.length, by omega⟩
      have hfr : L.tree.fringe? v.1 = some t := by
        change L.tree.fringe? (u.1 ++ [ts.length]) = _
        rw [fringe?_append, fringe_subtree, hu, Option.bind_some, fringe?_node_cons]
        simp
      have hv : subtree v = t := by
        rw [fringe_subtree] at hfr
        exact Option.some.inj hfr
      have hlast : L.label v = L.label u := by
        have hp : 0 < outdegree u := by omega
        have he : (⟨ts.length, by omega⟩ : Fin (outdegree u)) =
            ⟨outdegree u - 1, Nat.sub_lt hp zero_lt_one⟩ := Fin.ext (by dsimp; omega)
        dsimp only [v]
        rw [he]
        exact L.label_last u hp
      refine Eq.trans (congrArg L.label (Subtype.ext ?_))
        ((ih t (by simp) v hv).trans hlast)
      change u.1 ++ rlLeaf (subtree u) =
        (u.1 ++ [ts.length]) ++ rlLeaf (subtree v)
      rw [hu, hv, rlLeaf_node, List.append_assoc]
      rfl

private theorem label_rlLeaf (L : WellLabelledPlaneTree) (u : L.tree.Vertex) :
    L.label ⟨u.1 ++ rlLeaf (subtree u), isVertex_rlLeaf u⟩ = L.label u :=
  label_rlLeaf_aux L (subtree u) u rfl

private theorem vertices_last_rlLeaf (t : PlaneTree) :
    t.vertices.getLast? = some (rlLeaf t) := by
  induction t with
  | node ts ih =>
    cases ts using List.reverseRecOn with
    | nil => rfl
    | append_singleton ts t =>
      rw [vertices_node, List.mapIdx_concat, List.flatten_append, List.flatten_singleton,
        ← List.cons_append, List.getLast?_append, List.getLast?_map, ih t (by simp),
        rlLeaf_node]
      rfl

private theorem list_sum_nonneg {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 0 ≤ a := h a (by simp)
    have ht : 0 ≤ t.sum := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons]
    omega

private theorem list_sum_eq_zero_iff_of_nonneg {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) :
    l.sum = 0 ↔ ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 0 ≤ a := h a (by simp)
    have ht : ∀ x ∈ t, 0 ≤ x := fun x hx => h x (by simp [hx])
    have htsum : 0 ≤ t.sum := list_sum_nonneg ht
    rw [List.sum_cons]
    constructor
    · intro hsum
      have ha0 : a = 0 := by omega
      have ht0 : t.sum = 0 := by omega
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha0
      · exact (ih ht).mp ht0 x hx'
    · intro hx
      have ha0 := hx a (by simp)
      have ht0 : ∀ x ∈ t, x = 0 := fun x hx' => hx x (by simp [hx'])
      simp [ha0, (ih ht).mpr ht0]

private theorem getD_lt_degreeAt_of_isVertex {s : PlaneTree} {w : List ℕ}
    (hw : s.IsVertex w) {l : ℕ} (hl : l < w.length) :
    w.getD l 0 < degreeAt s (w.take l) := by
  have hget : w.getD l 0 = w[l] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    rfl
  have hpre : s.IsVertex (w.take l) := by
    have h := hw
    rw [← List.take_append_drop l w] at h
    exact IsVertex.prefix h
  obtain ⟨sl, hsl⟩ := hpre
  have hsucc : s.IsVertex (w.take l ++ [w.getD l 0]) := by
    rw [hget, ← List.take_succ_eq_append_getElem hl]
    have h := hw
    rw [← List.take_append_drop (l + 1) w] at h
    exact IsVertex.prefix h
  have hlt : w.getD l 0 < sl.rootDegree :=
    (isVertex_append_singleton_iff hsl (w.getD l 0)).mp hsucc
  rw [degreeAt_of_fringe hsl]
  exact hlt

private theorem rightBranchingOff_nonneg {s : PlaneTree} {w : List ℕ} (hw : s.IsVertex w) :
    0 ≤ rightBranchingOff s w := by
  unfold rightBranchingOff
  apply list_sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨l, hl, rfl⟩ := hx
  rw [List.mem_range] at hl
  have h := getD_lt_degreeAt_of_isVertex hw hl
  have h' : (w.getD l 0 : ℤ) + 1 ≤ (degreeAt s (w.take l) : ℤ) := by exact_mod_cast h
  omega

private theorem rightBranchingOff_eq_zero_iff {s : PlaneTree} {w : List ℕ} (hw : s.IsVertex w) :
    rightBranchingOff s w = 0 ↔
      ∀ l < w.length, w.getD l 0 = degreeAt s (w.take l) - 1 := by
  unfold rightBranchingOff
  have hnonneg : ∀ x ∈ (List.range w.length).map
      (fun l => (degreeAt s (w.take l) : ℤ) - 1 - (w.getD l 0 : ℤ)), 0 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rw [List.mem_range] at hl
    have h := getD_lt_degreeAt_of_isVertex hw hl
    have h' : (w.getD l 0 : ℤ) + 1 ≤ (degreeAt s (w.take l) : ℤ) := by exact_mod_cast h
    omega
  rw [list_sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro h l hl
    have hx := h ((degreeAt s (w.take l) : ℤ) - 1 - (w.getD l 0 : ℤ))
      (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)
    have hlt := getD_lt_degreeAt_of_isVertex hw hl
    have hz : (w.getD l 0 : ℤ) + 1 = (degreeAt s (w.take l) : ℤ) := by omega
    have hnat : w.getD l 0 + 1 = degreeAt s (w.take l) := by exact_mod_cast hz
    omega
  · intro h x hx
    rw [List.mem_map] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rw [List.mem_range] at hl
    have hx' := h l hl
    have hlt := getD_lt_degreeAt_of_isVertex hw hl
    have hnat : w.getD l 0 + 1 = degreeAt s (w.take l) := by omega
    have hz : (w.getD l 0 : ℤ) + 1 = (degreeAt s (w.take l) : ℤ) := by exact_mod_cast hnat
    omega

private theorem rightBranchingOff_append {t s : PlaneTree} {u w : List ℕ}
    (hu : t.fringe? u = some s) :
    rightBranchingOff t (u ++ w) = rightBranchingOff t u + rightBranchingOff s w := by
  unfold rightBranchingOff
  have hsplit : List.range (u ++ w).length =
      List.range u.length ++ (List.range w.length).map (u.length + ·) := by
    simp only [List.length_append, List.range_eq_range', ← List.range'_append]
    simp [List.map_add_range']
  rw [hsplit, List.map_append, List.sum_append]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro l hl
    rw [List.mem_range] at hl
    rw [List.take_append_of_le_length (l₁ := u) (l₂ := w) (i := l) (le_of_lt hl)]
    have hget : (u ++ w).getD l 0 = u.getD l 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hl]
    rw [hget]
  · rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_def]
    rw [List.mem_range] at hj
    have htake : (u ++ w).take (u.length + j) = u ++ w.take j := by
      rw [List.take_add]
      simp
    rw [htake]
    have hget : (u ++ w).getD (u.length + j) 0 = w.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right _ _)]
      simp
    rw [hget]
    unfold degreeAt
    rw [fringe?_append, hu]
    rfl

private theorem lukasiewicz_eq_rightBranching_dfs (t : PlaneTree) (i : Fin t.size) :
    t.lukasiewicz i = rightBranchingOff t (t.dfsEquiv i).1 := by
  simpa only [dfsEquiv_apply_val] using lukasiewicz_eq_rightBranching t i

private theorem rlLeaf_eq_iff_lastChildPath {s : PlaneTree} {w : List ℕ} {s_w : PlaneTree}
    (hw : s.fringe? w = some s_w) :
    w ++ rlLeaf s_w = rlLeaf s ↔
      ∀ l < w.length, w.getD l 0 = degreeAt s (w.take l) - 1 := by
  induction w generalizing s s_w with
  | nil =>
    simp only [List.nil_append, List.length_nil, List.getD_nil]
    simp only [fringe?_nil, Option.some.injEq] at hw
    subst s_w
    simp
  | cons a w ih =>
    cases s with
    | node ts =>
      rw [fringe?_cons] at hw
      simp only [PlaneTree.children_node] at hw
      cases hlook : ts[a]? with
      | none => simp [hlook] at hw
      | some sa =>
        rw [hlook] at hw
        simp only [Option.bind_some] at hw
        have ha : a < ts.length := (List.getElem?_eq_some_iff.mp hlook).1
        cases ts using List.reverseRecOn with
        | nil => simp at ha
        | append_singleton ts last =>
          have hlook' : (ts ++ [last])[a]? = some sa := hlook
          have hlen : a < ts.length + 1 := by simpa using ha
          have hdeg0 : degreeAt (PlaneTree.node (ts ++ [last])) [] = ts.length + 1 := by
            rw [degreeAt_of_fringe (fringe?_nil _)]
            simp [PlaneTree.rootDegree]
          have hrl : rlLeaf (PlaneTree.node (ts ++ [last])) = ts.length :: rlLeaf last :=
            rlLeaf_node ts last
          by_cases hlt : a < ts.length
          · have hL : ¬ ((a :: w) ++ rlLeaf s_w = rlLeaf (PlaneTree.node (ts ++ [last]))) := by
              intro h
              rw [hrl] at h
              simp only [List.cons_append, List.cons.injEq] at h
              have : a = ts.length := h.1
              omega
            have hR : ¬ (∀ l < (a :: w).length,
                (a :: w).getD l 0 =
                  degreeAt (PlaneTree.node (ts ++ [last])) ((a :: w).take l) - 1) := by
              intro h
              have h0 := h 0 (by simp)
              simp only [List.getD_cons_zero, List.take_zero, hdeg0] at h0
              omega
            exact iff_of_false hL hR
          · have haeq : a = ts.length := by omega
            have hgetlast : (ts ++ [last])[ts.length]? = some last := by
              rw [List.getElem?_append_right (le_refl _)]
              simp
            have hgetlast' : (ts ++ [last])[a]? = some last := by
              rw [haeq]
              exact hgetlast
            have hsaeq : sa = last := Option.some.inj (hlook'.symm.trans hgetlast')
            rw [hsaeq] at hw
            rw [hrl]
            have hdeg_cons : ∀ j : ℕ,
                degreeAt (PlaneTree.node (ts ++ [last])) (ts.length :: w.take j) =
                  degreeAt last (w.take j) := by
              intro j
              unfold degreeAt
              rw [fringe?_cons]
              have hch : (PlaneTree.node (ts ++ [last])).children = ts ++ [last] := by simp
              rw [hch, hgetlast]
              simp
            have hL : ((a :: w) ++ rlLeaf s_w = ts.length :: rlLeaf last) ↔
                (w ++ rlLeaf s_w = rlLeaf last) := by
              rw [haeq, List.cons_append, List.cons.injEq]
              simp
            rw [hL]
            have hR : (∀ l < (a :: w).length,
                (a :: w).getD l 0 =
                  degreeAt (PlaneTree.node (ts ++ [last])) ((a :: w).take l) - 1) ↔
                (∀ j < w.length, w.getD j 0 = degreeAt last (w.take j) - 1) := by
              rw [haeq]
              constructor
              · intro h j hj
                have h' := h (j + 1) (by simp; omega)
                simp only [List.getD_cons_succ, List.take_succ_cons] at h'
                rw [hdeg_cons j] at h'
                exact h'
              · intro h l hl
                cases l with
                | zero =>
                  simp only [List.getD_cons_zero, List.take_zero, hdeg0]
                  simp
                | succ j =>
                  have hj : j < w.length := by simpa using hl
                  have h' := h j hj
                  simp only [List.getD_cons_succ, List.take_succ_cons]
                  rw [hdeg_cons j]
                  exact h'
            rw [hR]
            exact ih hw

private theorem lukasiewicz_eq_iff_rlLeaf_eq
    (L : WellLabelledPlaneTree) {i j : Fin L.tree.size}
    (hprefix : (L.tree.dfsEquiv i).1 <+: (L.tree.dfsEquiv j).1) :
    L.tree.lukasiewicz i = L.tree.lukasiewicz j ↔
      (L.tree.dfsEquiv i).1 ++ rlLeaf (subtree (L.tree.dfsEquiv i)) =
        (L.tree.dfsEquiv j).1 ++ rlLeaf (subtree (L.tree.dfsEquiv j)) := by
  obtain ⟨w, hwv⟩ := hprefix
  have hfr_u : L.tree.fringe? (L.tree.dfsEquiv i).1 =
      some (subtree (L.tree.dfsEquiv i)) := fringe_subtree (L.tree.dfsEquiv i)
  have hfr_v : L.tree.fringe? (L.tree.dfsEquiv j).1 =
      some (subtree (L.tree.dfsEquiv j)) := fringe_subtree (L.tree.dfsEquiv j)
  have hsw : (subtree (L.tree.dfsEquiv i)).fringe? w =
      some (subtree (L.tree.dfsEquiv j)) := by
    have h1 : L.tree.fringe? ((L.tree.dfsEquiv i).1 ++ w) =
        some (subtree (L.tree.dfsEquiv j)) := by
      rw [hwv]
      exact hfr_v
    rw [fringe?_append, hfr_u] at h1
    simpa using h1
  have hvalid : (subtree (L.tree.dfsEquiv i)).IsVertex w :=
    ⟨subtree (L.tree.dfsEquiv j), hsw⟩
  have hRBapp := rightBranchingOff_append (t := L.tree)
    (s := subtree (L.tree.dfsEquiv i)) (u := (L.tree.dfsEquiv i).1) (w := w) hfr_u
  have hRB : rightBranchingOff L.tree (L.tree.dfsEquiv j).1 =
      rightBranchingOff L.tree (L.tree.dfsEquiv i).1 +
        rightBranchingOff (subtree (L.tree.dfsEquiv i)) w := by
    calc
      rightBranchingOff L.tree (L.tree.dfsEquiv j).1
          = rightBranchingOff L.tree ((L.tree.dfsEquiv i).1 ++ w) :=
            congrArg (rightBranchingOff L.tree) hwv.symm
      _ = _ := hRBapp
  have hL : L.tree.lukasiewicz j = rightBranchingOff L.tree (L.tree.dfsEquiv j).1 :=
    lukasiewicz_eq_rightBranching_dfs L.tree j
  have hL' : L.tree.lukasiewicz i = rightBranchingOff L.tree (L.tree.dfsEquiv i).1 :=
    lukasiewicz_eq_rightBranching_dfs L.tree i
  have hrl : w ++ rlLeaf (subtree (L.tree.dfsEquiv j)) =
      rlLeaf (subtree (L.tree.dfsEquiv i)) ↔
      rightBranchingOff (subtree (L.tree.dfsEquiv i)) w = 0 := by
    rw [rlLeaf_eq_iff_lastChildPath hsw, rightBranchingOff_eq_zero_iff hvalid]
  have hcancel : (L.tree.dfsEquiv i).1 ++ rlLeaf (subtree (L.tree.dfsEquiv i)) =
      (L.tree.dfsEquiv j).1 ++ rlLeaf (subtree (L.tree.dfsEquiv j)) ↔
      w ++ rlLeaf (subtree (L.tree.dfsEquiv j)) = rlLeaf (subtree (L.tree.dfsEquiv i)) := by
    constructor
    · intro h
      have h' : (L.tree.dfsEquiv i).1 ++ rlLeaf (subtree (L.tree.dfsEquiv i)) =
          (L.tree.dfsEquiv i).1 ++ (w ++ rlLeaf (subtree (L.tree.dfsEquiv j))) := by
        calc
          (L.tree.dfsEquiv i).1 ++ rlLeaf (subtree (L.tree.dfsEquiv i))
              = (L.tree.dfsEquiv j).1 ++ rlLeaf (subtree (L.tree.dfsEquiv j)) := h
          _ = ((L.tree.dfsEquiv i).1 ++ w) ++ rlLeaf (subtree (L.tree.dfsEquiv j)) :=
              congrArg (fun x => x ++ rlLeaf (subtree (L.tree.dfsEquiv j))) hwv.symm
          _ = (L.tree.dfsEquiv i).1 ++ (w ++ rlLeaf (subtree (L.tree.dfsEquiv j))) :=
              List.append_assoc _ _ _
      exact ((List.append_cancel_left_eq _ _ _).mp h').symm
    · intro h
      calc
        (L.tree.dfsEquiv i).1 ++ rlLeaf (subtree (L.tree.dfsEquiv i))
            = (L.tree.dfsEquiv i).1 ++ (w ++ rlLeaf (subtree (L.tree.dfsEquiv j))) :=
              congrArg (fun x => (L.tree.dfsEquiv i).1 ++ x) h.symm
        _ = ((L.tree.dfsEquiv i).1 ++ w) ++ rlLeaf (subtree (L.tree.dfsEquiv j)) :=
              (List.append_assoc _ _ _).symm
        _ = (L.tree.dfsEquiv j).1 ++ rlLeaf (subtree (L.tree.dfsEquiv j)) :=
              congrArg (fun x => x ++ rlLeaf (subtree (L.tree.dfsEquiv j))) hwv
  calc
    L.tree.lukasiewicz i = L.tree.lukasiewicz j ↔
        rightBranchingOff L.tree (L.tree.dfsEquiv i).1 =
          rightBranchingOff L.tree (L.tree.dfsEquiv j).1 := by rw [hL, hL']
    _ ↔ rightBranchingOff (subtree (L.tree.dfsEquiv i)) w = 0 := by
      rw [hRB]
      constructor <;> intro h <;> omega
    _ ↔ w ++ rlLeaf (subtree (L.tree.dfsEquiv j)) =
        rlLeaf (subtree (L.tree.dfsEquiv i)) := hrl.symm
    _ ↔ (L.tree.dfsEquiv i).1 ++ rlLeaf (subtree (L.tree.dfsEquiv i)) =
        (L.tree.dfsEquiv j).1 ++ rlLeaf (subtree (L.tree.dfsEquiv j)) := hcancel.symm

private theorem prefix_of_rightmostLeafProjection_eq
    (L : WellLabelledPlaneTree) {i j : Fin L.tree.size} (hij : i ≤ j)
    (hproj : rightmostLeafProjection L i = rightmostLeafProjection L j) :
    (L.tree.dfsEquiv i).1 <+: (L.tree.dfsEquiv j).1 := by
  have haddr : (L.tree.dfsEquiv i).1 ++ rlLeaf (subtree (L.tree.dfsEquiv i)) =
      (L.tree.dfsEquiv j).1 ++ rlLeaf (subtree (L.tree.dfsEquiv j)) := by
    have h := congrArg (fun x : LeafVertex L.tree => x.1.1) hproj
    simpa only [rightmostLeafProjection_val] using h
  have hpre1 : (L.tree.dfsEquiv i).1 <+:
      (L.tree.dfsEquiv i).1 ++ rlLeaf (subtree (L.tree.dfsEquiv i)) := List.prefix_append _ _
  have hpre2 : (L.tree.dfsEquiv j).1 <+:
      (L.tree.dfsEquiv j).1 ++ rlLeaf (subtree (L.tree.dfsEquiv j)) := List.prefix_append _ _
  rw [haddr] at hpre1
  rcases List.prefix_or_prefix_of_prefix hpre1 hpre2 with huv | hvu
  · exact huv
  · have hji : j.1 ≤ i.1 := by
      have hs : L.tree.fringe? (L.tree.dfsEquiv j).1 = some (subtree (L.tree.dfsEquiv j)) :=
        fringe_subtree (L.tree.dfsEquiv j)
      have := (isPrefix_iff_dfs_in_fringe (t := L.tree) (s := subtree (L.tree.dfsEquiv j))
        (u := (L.tree.dfsEquiv j).1) (v := (L.tree.dfsEquiv i).1) (j := j.1) (i := i.1)
        (getElem?_vertices_dfsEquiv L.tree j) (getElem?_vertices_dfsEquiv L.tree i) hs).mp hvu
      exact this.1
    have hieq : i.1 = j.1 := by
      have hij' : i.1 ≤ j.1 := hij
      omega
    have huv_eq : (L.tree.dfsEquiv i) = (L.tree.dfsEquiv j) :=
      congrArg L.tree.dfsEquiv (Fin.ext hieq)
    rw [huv_eq]

private noncomputable def addressLabel (L : WellLabelledPlaneTree) (a : List ℕ) : ℤ := by
  classical
  exact if h : L.tree.IsVertex a then L.label ⟨a, h⟩ else 0

private theorem addressLabel_of_vertex (L : WellLabelledPlaneTree) (u : L.tree.Vertex) :
    addressLabel L u.1 = L.label u := dite_eq_left u.2

private theorem dfs_addresses_label_chain (L : WellLabelledPlaneTree) (t : PlaneTree) :
    ∀ a, L.tree.fringe? a = some t →
      (t.vertices.map (a ++ ·)).IsChain (fun u v => addressLabel L v ≥ addressLabel L u - 1) := by
  induction t with
  | node ts ih =>
    intro a ha
    let u : L.tree.Vertex := ⟨a, ⟨node ts, ha⟩⟩
    have hsub : subtree u = node ts := Option.some.inj ((fringe_subtree u).symm.trans ha)
    have hdegree : outdegree u = ts.length := by simp [outdegree, hsub]
    let block (i : ℕ) (s : PlaneTree) := s.vertices.map ((a ++ [i]) ++ ·)
    let blocks := [a] :: ts.mapIdx block
    have hflatten : ((node ts).vertices.map (a ++ ·)) = blocks.flatten := by
      simp only [vertices_node, blocks, List.map_cons, List.append_nil, List.map_flatten,
        List.flatten_cons, List.singleton_append]
      congr 1
      apply congrArg List.flatten
      apply List.ext_getElem (by simp)
      intro i _ _
      simp only [List.getElem_map, List.getElem_mapIdx, List.map_map, block,
        Function.comp_def, List.append_assoc, List.singleton_append]
    have hhead (i : ℕ) (hi : i < ts.length) :
        (block i ts[i]).head? = some (a ++ [i]) := by
      have h (s : PlaneTree) : s.vertices.head? = some [] := by cases s; simp
      simp [block, List.head?_map, h]
    have hlast (i : ℕ) (hi : i < ts.length) :
        (block i ts[i]).getLast? = some ((a ++ [i]) ++ rlLeaf ts[i]) := by
      simp [block, List.getLast?_map, vertices_last_rlLeaf]
    have hchild (i : ℕ) (hi : i < ts.length) :
        L.tree.fringe? (a ++ [i]) = some ts[i] := by
      rw [fringe?_append, ha, Option.bind_some, fringe?_node_cons,
        List.getElem?_eq_getElem hi]
      rfl
    have hchildLabel (i : ℕ) (hi : i < ts.length) :
        addressLabel L (a ++ [i]) = L.label (childVertex u ⟨i, by omega⟩) :=
      addressLabel_of_vertex L (childVertex u ⟨i, by omega⟩)
    have hlastLabel (i : ℕ) (hi : i < ts.length) :
        addressLabel L ((a ++ [i]) ++ rlLeaf ts[i]) =
          L.label (childVertex u ⟨i, by omega⟩) := by
      let v := childVertex u ⟨i, by omega⟩
      have hv : subtree v = ts[i] :=
        Option.some.inj ((fringe_subtree v).symm.trans (hchild i hi))
      rw [← hv]
      change addressLabel L (v.1 ++ rlLeaf (subtree v)) = L.label v
      exact (addressLabel_of_vertex L
        ⟨v.1 ++ rlLeaf (subtree v), isVertex_rlLeaf v⟩).trans
          (label_rlLeaf L v)
    have hne : [] ∉ blocks := by
      intro hb
      rcases List.mem_cons.mp hb with he | he
      · simp at he
      · obtain ⟨i, hi, heq⟩ := List.mem_mapIdx.mp he
        have hh := hhead i hi
        rw [heq] at hh
        simp at hh
    rw [hflatten]
    apply (List.isChain_flatten hne).mpr
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.IsChain.singleton a
      · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hb
        exact ih ts[i] (List.getElem_mem hi) _ (hchild i hi)
    · apply List.isChain_iff_getElem.mpr
      intro i hi x hx y hy
      have hi' : i < ts.length := by simpa [blocks] using hi
      have hy' : y = a ++ [i] := by
        rw [show blocks[i + 1] = block i ts[i] from by
          simp only [blocks, List.getElem_cons_succ, List.getElem_mapIdx], hhead i hi'] at hy
        simpa [eq_comm] using hy
      subst y
      cases i with
      | zero =>
        change x ∈ (some a : Option (List ℕ)) at hx
        have hx' : x = a := by simpa [eq_comm] using hx
        subst x
        rw [hchildLabel 0 hi', addressLabel_of_vertex L u]
        exact L.label_first u (by omega)
      | succ i =>
        have hi₀ : i < ts.length := by omega
        rw [show blocks[i + 1] = block i ts[i] from by
          simp only [blocks, List.getElem_cons_succ, List.getElem_mapIdx], hlast i hi₀] at hx
        have hx' : x = (a ++ [i]) ++ rlLeaf ts[i] := by simpa [eq_comm] using hx
        subst x
        rw [hchildLabel (i + 1) hi', hlastLabel i hi₀]
        exact L.label_step u i (by omega)



private theorem treeWord_eq_outdegree (t : PlaneTree) (i : Fin t.size) :
    treeWord t i.1 = outdegree (t.dfsEquiv i) := by
  have hmap := map_fringe?_vertices_rootDegree t
  have h := congrArg (fun l : List (Option ℕ) => l[i.1]?) hmap
  simp only [List.getElem?_map, getElem?_vertices_dfsEquiv] at h
  have hdeg : t.degrees[i.1]? = some (treeWord t i.1) := by
    rw [treeWord, List.getElem?_eq_getElem]
    · simp
    · rw [length_degrees]; exact i.2
  rw [hdeg] at h
  simp only [Option.map_some] at h
  rw [fringe_subtree (t.dfsEquiv i)] at h
  simp only [Option.map_some] at h
  simpa only [outdegree] using (Option.some.inj (Option.some.inj h)).symm

private theorem label_rightmostLeafProjection (L : WellLabelledPlaneTree) (i : Fin L.tree.size) :
    L.label (rightmostLeafProjection L i).1 = L.label (L.tree.dfsEquiv i) := by
  have h := bdgjs_whiteContour_label L i
  rwa [bdgjs_whiteContour_projection] at h

/-- Two positions of a tree have the same rightmost leaf if and only if the walk has the same value at both and
does not go below it in between. -/
theorem rightmostLeafProjection_eq_iff (L : WellLabelledPlaneTree) {i j : Fin L.tree.size} (hij : i ≤ j) :
    rightmostLeafProjection L i = rightmostLeafProjection L j ↔
      wordWalk (treeWord L.tree) i = wordWalk (treeWord L.tree) j ∧
        ∀ k : ℕ, (i : ℕ) ≤ k → k ≤ j → wordWalk (treeWord L.tree) i ≤ wordWalk (treeWord L.tree) k := by
  have hW : ∀ k, k ≤ L.tree.size → wordWalk (treeWord L.tree) k = L.tree.lukasiewicz k :=
    fun k hk => wordWalk_treeWord L.tree hk
  let u := L.tree.dfsEquiv i
  let v := L.tree.dfsEquiv j
  have hij' : i.1 ≤ j.1 := hij
  have hpref_iff : u.1 <+: v.1 ↔
      ∀ k : ℕ, i.1 ≤ k → k ≤ j.1 → L.tree.lukasiewicz i.1 ≤ L.tree.lukasiewicz k := by
    have h := isPrefix_iff_lukasiewicz_recordMin (t := L.tree) (v := u.1) (u := v.1)
      (j := i.1) (i := j.1) (getElem?_vertices_dfsEquiv L.tree i)
      (getElem?_vertices_dfsEquiv L.tree j) hij'
    simpa [u, v] using h
  have hproj_iff : rightmostLeafProjection L i = rightmostLeafProjection L j ↔
      L.tree.lukasiewicz i = L.tree.lukasiewicz j ∧ u.1 <+: v.1 := by
    constructor
    · intro hproj
      have hpre := prefix_of_rightmostLeafProjection_eq L hij hproj
      have haddr : u.1 ++ rlLeaf (subtree u) = v.1 ++ rlLeaf (subtree v) := by
        have h := congrArg (fun x : LeafVertex L.tree => x.1.1) hproj
        simpa only [rightmostLeafProjection_val] using h
      exact ⟨(lukasiewicz_eq_iff_rlLeaf_eq L hpre).mpr haddr, hpre⟩
    · rintro ⟨hw, hpre⟩
      have haddr := (lukasiewicz_eq_iff_rlLeaf_eq L hpre).mp hw
      apply Subtype.ext
      apply Subtype.ext
      simpa only [rightmostLeafProjection_val] using haddr
  rw [hproj_iff]
  constructor
  · rintro ⟨hw, hpre⟩
    refine ⟨?_, ?_⟩
    · rw [hW i.1 (le_of_lt i.2), hW j.1 (le_of_lt j.2)]
      exact hw
    · intro k hik hkj
      have hk : k ≤ L.tree.size := by omega
      rw [hW i.1 (le_of_lt i.2), hW k hk]
      exact hpref_iff.mp hpre k hik hkj
  · rintro ⟨hWij, hP⟩
    refine ⟨?_, hpref_iff.mpr ?_⟩
    · rw [hW i.1 (le_of_lt i.2), hW j.1 (le_of_lt j.2)] at hWij
      exact hWij
    · intro k hik hkj
      have hk : k ≤ L.tree.size := by omega
      have h1 := hP k hik hkj
      rw [hW i.1 (le_of_lt i.2), hW k hk] at h1
      exact h1

/-- The labels decrease by at most one along the depth-first order. -/
theorem label_sub_one_le (L : WellLabelledPlaneTree) {i j : Fin L.tree.size} (hij : (j : ℕ) = i + 1) :
    L.label (L.tree.dfsEquiv i) - 1 ≤ L.label (L.tree.dfsEquiv j) := by
  have hc : L.tree.vertices.IsChain (fun u v => addressLabel L v ≥ addressLabel L u - 1) := by
    simpa using dfs_addresses_label_chain L L.tree [] rfl
  have hi : i.1 < L.tree.vertices.length := by
    rw [length_vertices]
    exact i.2
  have hnext : i.1 + 1 < L.tree.vertices.length := by
    rw [length_vertices]
    have hj := j.2
    omega
  have h := List.isChain_iff_getElem.mp hc i.1 hnext
  have ha : L.tree.vertices[i.1]'(by rw [length_vertices]; exact i.2) = (L.tree.dfsEquiv i).1 :=
    (dfsEquiv_apply_val L.tree i).symm
  have hb : L.tree.vertices[i.1 + 1]'(by rw [length_vertices]; omega) = (L.tree.dfsEquiv j).1 := by
    let j' : Fin L.tree.size := ⟨i.1 + 1, by omega⟩
    have hj' : j' = j := Fin.ext (by dsimp [j']; omega)
    have hgt : L.tree.vertices[i.1 + 1]'(by rw [length_vertices]; omega) =
        L.tree.vertices[j'.1]'(by rw [length_vertices]; exact j'.2) := rfl
    rw [hgt, ← hj']
    exact (dfsEquiv_apply_val L.tree j').symm
  rw [ha, hb, addressLabel_of_vertex, addressLabel_of_vertex] at h
  exact h

/-! ### Cyclic structure of the corner labels and successor paths -/

private def posFin (L : WellLabelledPlaneTree) (a : Fin (L.tree.size - 1)) : Fin L.tree.size :=
  ⟨a.1, by have h := a.2; have hs := L.tree.size_pos; omega⟩

private noncomputable def zPos (L : WellLabelledPlaneTree) (a : Fin (L.tree.size - 1)) : ℤ :=
  L.label (L.tree.dfsEquiv (posFin L a))

private theorem whiteContourLabel_eq_zPos (L : WellLabelledPlaneTree) :
    whiteContourLabel L = zPos L := by
  funext a
  unfold whiteContourLabel whiteContourLeaf
  rw [bdgjs_whiteContour_label]
  rfl

private theorem zPos_eq_of_lt {L : WellLabelledPlaneTree} {k : Fin L.tree.size}
    (hk : k.1 < L.tree.size - 1) :
    zPos L ⟨k.1, hk⟩ = L.label (L.tree.dfsEquiv k) := by
  unfold zPos posFin
  congr 2

private theorem label_dfs_last_eq_zero (L : WellLabelledPlaneTree) :
    L.label (L.tree.dfsEquiv ⟨L.tree.size - 1, by have := L.tree.size_pos; omega⟩) =
      L.label (L.tree.dfsEquiv ⟨0, L.tree.size_pos⟩) := by
  have hproj := rightmostLeafProjection_terminal L
  have h := congrArg (fun x : LeafVertex L.tree => L.label x.1) hproj
  rwa [label_rightmostLeafProjection, label_rightmostLeafProjection] at h

private theorem minLabel_le_label (L : WellLabelledPlaneTree) (u : L.tree.Vertex) :
    minLabel L ≤ L.label u := by
  unfold minLabel labelRange
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)

private theorem exists_min_pos (L : WellLabelledPlaneTree) (hsize : 1 < L.tree.size) :
    ∃ a : Fin (L.tree.size - 1), zPos L a = minLabel L := by
  have hmem := Finset.min'_mem (labelRange L) (labelRange_nonempty L)
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
  let j := L.tree.dfsEquiv.symm u
  have hj : L.label (L.tree.dfsEquiv j) = minLabel L := by
    rw [Equiv.apply_symm_apply]
    exact hu
  by_cases hlt : j.1 < L.tree.size - 1
  · refine ⟨⟨j.1, hlt⟩, ?_⟩
    rw [zPos_eq_of_lt hlt]
    simpa only [j] using hj
  · have hjlast : j = ⟨L.tree.size - 1, by have := j.2; omega⟩ := Fin.ext (by
      change j.1 = L.tree.size - 1
      have := j.2
      omega)
    refine ⟨⟨0, by have := L.tree.size_pos; omega⟩, ?_⟩
    change L.label (L.tree.dfsEquiv ⟨0, L.tree.size_pos⟩) = minLabel L
    rw [← label_dfs_last_eq_zero L, ← hjlast]
    exact hj

private def cycAt (L : WellLabelledPlaneTree) (a : Fin (L.tree.size - 1)) (s : ℕ) :
    Fin (L.tree.size - 1) :=
  ⟨(a.1 + 1 + s) % (L.tree.size - 1),
    Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) a.2)⟩

private theorem cycAt_zero (L : WellLabelledPlaneTree) (a : Fin (L.tree.size - 1)) :
    cycAt L a 0 = ⟨(a.1 + 1) % (L.tree.size - 1),
      Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) a.2)⟩ := by
  apply Fin.ext
  simp [cycAt]

private theorem cycAt_succ (L : WellLabelledPlaneTree) (a : Fin (L.tree.size - 1)) (s : ℕ) :
    cycAt L a (s + 1) = ⟨((cycAt L a s).1 + 1) % (L.tree.size - 1),
      Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) a.2)⟩ := by
  apply Fin.ext
  dsimp [cycAt]
  rw [Nat.mod_add_mod]
  congr 1

private theorem cycAt_rel (L : WellLabelledPlaneTree) (a : Fin (L.tree.size - 1)) (r t : ℕ) :
    cycAt L (cycAt L a r) t = cycAt L a (r + 1 + t) := by
  apply Fin.ext
  dsimp [cycAt]
  rw [Nat.add_assoc, Nat.mod_add_mod]
  congr 1
  omega

private theorem cycAt_step_label (L : WellLabelledPlaneTree) (a : Fin (L.tree.size - 1)) (s : ℕ) :
    zPos L (cycAt L a s) - 1 ≤ zPos L (cycAt L a (s + 1)) := by
  have h := whiteContourLabel_cyclic_step L (cycAt L a s)
  have h' : whiteContourLabel L (cycAt L a (s + 1)) ≥
      whiteContourLabel L (cycAt L a s) - 1 := by
    simpa only [cycAt_succ, whiteContourLabel_eq_zPos] using h
  simpa only [whiteContourLabel_eq_zPos] using h'

private theorem cycAt_zero_step (L : WellLabelledPlaneTree) (a : Fin (L.tree.size - 1)) :
    zPos L a - 1 ≤ zPos L (cycAt L a 0) := by
  have h := whiteContourLabel_cyclic_step L a
  have h' : whiteContourLabel L (cycAt L a 0) ≥ whiteContourLabel L a - 1 := by
    simpa only [cycAt_zero, whiteContourLabel_eq_zPos] using h
  simpa only [whiteContourLabel_eq_zPos] using h'

private theorem cyclicWhiteContour_eq_map_range (L : WellLabelledPlaneTree)
    (a : Fin (L.tree.size - 1)) :
    cyclicWhiteContour L a = (List.range (L.tree.size - 1)).map (cycAt L a) := by
  apply List.ext_getElem
  · simp [cyclicWhiteContour]
  · intro i hi _
    simp [cyclicWhiteContour, cycAt]

private theorem cyclicWhiteContour_length (L : WellLabelledPlaneTree)
    (a : Fin (L.tree.size - 1)) :
    (cyclicWhiteContour L a).length = L.tree.size - 1 := by
  rw [cyclicWhiteContour_eq_map_range]
  simp

private theorem cyclicWhiteContour_getElem (L : WellLabelledPlaneTree)
    (a : Fin (L.tree.size - 1)) {i : ℕ} (hi : i < L.tree.size - 1) :
    (cyclicWhiteContour L a)[i]'(by rw [cyclicWhiteContour_length]; exact hi) = cycAt L a i := by
  have h1 : (cyclicWhiteContour L a)[i]? =
      some ((cyclicWhiteContour L a)[i]'(by rw [cyclicWhiteContour_length]; exact hi)) := by
    rw [List.getElem?_eq_getElem]
  have h2 : (cyclicWhiteContour L a)[i]? = some (cycAt L a i) := by
    rw [cyclicWhiteContour_eq_map_range]
    simp [hi]
  exact Option.some.inj (h1.symm.trans h2)

private theorem cyc_first_below (L : WellLabelledPlaneTree) (a : Fin (L.tree.size - 1))
    (T : ℤ) (ha : T ≤ zPos L a)
    (hex : ∃ i, i < L.tree.size - 1 ∧ zPos L (cycAt L a i) < T) :
    ∃ i, i < L.tree.size - 1 ∧ zPos L (cycAt L a i) = T - 1 ∧
      ∀ j < i, T ≤ zPos L (cycAt L a j) := by
  classical
  have hex' : ∃ i, zPos L (cycAt L a i) < T := by
    obtain ⟨i, _, hi⟩ := hex
    exact ⟨i, hi⟩
  set i0 := Nat.find hex' with hi0def
  have hi0P : zPos L (cycAt L a i0) < T := by
    rw [hi0def]
    exact Nat.find_spec hex'
  have hi0N : i0 < L.tree.size - 1 := by
    obtain ⟨i, hiN, hiP⟩ := hex
    have hle : i0 ≤ i := by
      rw [hi0def]
      exact Nat.find_min' hex' hiP
    omega
  have hbefore : ∀ j < i0, T ≤ zPos L (cycAt L a j) := by
    intro j hj
    have hnot : ¬ zPos L (cycAt L a j) < T := by
      rw [hi0def] at hj
      exact Nat.find_min hex' hj
    omega
  refine ⟨i0, hi0N, ?_, hbefore⟩
  have hlow : T - 1 ≤ zPos L (cycAt L a i0) := by
    by_cases hzero : i0 = 0
    · rw [hzero]
      have h0 := cycAt_zero_step L a
      omega
    · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      rw [hi]
      change T - 1 ≤ zPos L (cycAt L a (i + 1))
      have hprev : T ≤ zPos L (cycAt L a i) := hbefore i (by omega)
      have hstep := cycAt_step_label L a i
      omega
  omega

private theorem bdgjsSuccessor_eq_of_first_drop (L : WellLabelledPlaneTree)
    (a s : Fin (L.tree.size - 1)) (i : ℕ) (hi : i < L.tree.size - 1)
    (hs : s = cycAt L a i) (T : ℤ) (hT : T = zPos L a) (hmin : T ≠ minLabel L)
    (hzs : zPos L s = T - 1) (hbefore : ∀ j < i, T ≤ zPos L (cycAt L a j)) :
    bdgjsSuccessor L a = some s := by
  have hza : zPos L a ≠ minLabel L := by
    rw [← hT]
    exact hmin
  rw [bdgjsSuccessor]
  simp only [whiteContourLabel_eq_zPos]
  rw [ite_eq_right hza]
  apply (List.find?_eq_some_iff_getElem (xs := cyclicWhiteContour L a)
    (p := fun j => decide (zPos L j = zPos L a - 1)) (b := s)).mpr
  constructor
  · rw [decide_eq_true_eq, hzs, hT]
  · refine ⟨i, ?_, ?_, ?_⟩
    · rw [cyclicWhiteContour_length]
      exact hi
    · rw [cyclicWhiteContour_getElem L a hi]
      exact hs.symm
    · intro j hj
      have hjN : j < L.tree.size - 1 := by omega
      rw [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      rw [cyclicWhiteContour_getElem L a hjN]
      have hge := hbefore j hj
      omega

private theorem succ_walk_first_below
    {M : ℕ} (L : WellLabelledPlaneTree) (R : RawOrientedPointedMap M)
    (cF : Fin (L.tree.size - 1) → OrbitClass R.rotation.vertex)
    (hAdjSucc : ∀ a b, bdgjsSuccessor L a = some b →
      (mapSimpleGraph R.rotation).Adj (cF a) (cF b))
    (bnd : ℤ) (hmin : minLabel L < bnd)
    (a r : Fin (L.tree.size - 1)) (i_r : ℕ) (hir : i_r < L.tree.size - 1)
    (hr : r = cycAt L a i_r) (hzr : zPos L r = bnd - 1)
    (hbefore : ∀ j < i_r, bnd ≤ zPos L (cycAt L a j))
    (hza : bnd ≤ zPos L a) :
    ∃ path : (mapSimpleGraph R.rotation).Walk (cF a) (cF r),
      path.length = (zPos L a - bnd).toNat + 1 := by
  have H : ∀ k : ℕ, ∀ (a r : Fin (L.tree.size - 1)) (i_r : ℕ)
      (hir : i_r < L.tree.size - 1)
      (hr : r = cycAt L a i_r) (hzr : zPos L r = bnd - 1)
      (hbefore : ∀ j < i_r, bnd ≤ zPos L (cycAt L a j))
      (hza : bnd ≤ zPos L a)
      (hk : (zPos L a - bnd).toNat = k),
      ∃ path : (mapSimpleGraph R.rotation).Walk (cF a) (cF r), path.length = k + 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a r i_r hir hr hzr hbefore hza hk
      by_cases hk0 : k = 0
      · subst hk0
        have hle : zPos L a ≤ bnd := (Int.toNat_sub_eq_zero_iff _ _).mp hk
        have hzeq : zPos L a = bnd := le_antisymm hle hza
        have hTmin : zPos L a ≠ minLabel L := by omega
        have hbefore' : ∀ j < i_r, zPos L a ≤ zPos L (cycAt L a j) := by
          intro j hj
          have h := hbefore j hj
          omega
        have hsucc : bdgjsSuccessor L a = some r :=
          bdgjsSuccessor_eq_of_first_drop L a r i_r hir hr (zPos L a) rfl hTmin
            (by omega) hbefore'
        let path : (mapSimpleGraph R.rotation).Walk (cF a) (cF r) :=
          SimpleGraph.Walk.cons (hAdjSucc a r hsucc) SimpleGraph.Walk.nil
        refine ⟨path, ?_⟩
        simp [path]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hza_gt : bnd < zPos L a := by
          by_contra hle
          have hle' : zPos L a ≤ bnd := le_of_not_gt hle
          have hzero : (zPos L a - bnd).toNat = 0 :=
            (Int.toNat_sub_eq_zero_iff _ _).mpr hle'
          omega
        have hex : ∃ i, i < L.tree.size - 1 ∧ zPos L (cycAt L a i) < zPos L a := by
          refine ⟨i_r, hir, ?_⟩
          rw [← hr, hzr]
          omega
        obtain ⟨i0, hi0N, hzi0, hbefore0⟩ :=
          cyc_first_below L a (zPos L a) le_rfl hex
        have hi0_ir : i0 < i_r := by
          by_contra hnot
          have hle : i_r ≤ i0 := le_of_not_gt hnot
          by_cases heq : i_r = i0
          · have h1 : zPos L (cycAt L a i_r) = zPos L a - 1 := by
              rw [heq]
              exact hzi0
            have h2 : zPos L (cycAt L a i_r) = bnd - 1 := by
              rw [← hr]
              exact hzr
            omega
          · have hlt : i_r < i0 := lt_of_le_of_ne hle heq
            have hge := hbefore0 i_r hlt
            rw [← hr, hzr] at hge
            omega
        let s := cycAt L a i0
        have hsucc : bdgjsSuccessor L a = some s :=
          bdgjsSuccessor_eq_of_first_drop L a s i0 hi0N rfl (zPos L a) rfl
            (by omega) hzi0 hbefore0
        have hzs : zPos L s = zPos L a - 1 := hzi0
        have hzs_ge : bnd ≤ zPos L s := by omega
        have hzs_toNat : (zPos L s - bnd).toNat = k - 1 := by
          have hkcast : ((zPos L a - bnd).toNat : ℤ) = zPos L a - bnd :=
            Int.toNat_sub_of_le hza
          have hkz : zPos L a - bnd = (k : ℤ) := by
            rw [← hkcast, hk]
          have hsz : zPos L s - bnd = ((k - 1 : ℕ) : ℤ) := by
            have h1 : zPos L s - bnd = (zPos L a - bnd) - 1 := by
              rw [hzs]
              ring
            rw [h1, hkz]
            have hk1 : 1 ≤ k := hkpos
            omega
          rw [hsz, Int.toNat_natCast]
        have hir' : i_r - (i0 + 1) < L.tree.size - 1 := by omega
        have hrel : r = cycAt L s (i_r - (i0 + 1)) := by
          rw [hr]
          dsimp [s]
          rw [cycAt_rel]
          congr 1
          omega
        have hbefore' : ∀ j < i_r - (i0 + 1), bnd ≤ zPos L (cycAt L s j) := by
          intro j hj
          dsimp [s]
          rw [cycAt_rel]
          exact hbefore (i0 + 1 + j) (by omega)
        obtain ⟨path_s, hpath_s⟩ :=
          ih (k - 1) (by omega) s r (i_r - (i0 + 1)) hir' hrel hzr hbefore' hzs_ge hzs_toNat
        let path : (mapSimpleGraph R.rotation).Walk (cF a) (cF r) :=
          SimpleGraph.Walk.cons (hAdjSucc a s hsucc) path_s
        refine ⟨path, ?_⟩
        simp only [path, SimpleGraph.Walk.length_cons, hpath_s]
        omega
  exact H ((zPos L a - bnd).toNat) a r i_r hir hr hzr hbefore hza rfl

private theorem getElem_eq_of_getElem? {α : Type*} {l : List α} {i : ℕ} {x : α}
    (h : l[i]? = some x) (hi : i < l.length) : l[i]'hi = x := by
  have h' : some (l[i]'hi) = some x :=
    (List.getElem?_eq_getElem (l := l) (i := i) (h := hi)).symm.trans h
  exact Option.some.inj h'

private theorem add_modulus_modEq (N a : ℕ) : a + N ≡ a [MOD N] := by
  rw [Nat.ModEq, Nat.add_mod_right]

private theorem cycAt_eq_of_modEq {L : WellLabelledPlaneTree}
    {a b : Fin (L.tree.size - 1)} {s t : ℕ}
    (h : a.1 + 1 + s ≡ b.1 + 1 + t [MOD (L.tree.size - 1)]) :
    cycAt L a s = cycAt L b t := by
  apply Fin.ext
  exact h

private theorem exists_cycAt_eq (L : WellLabelledPlaneTree)
    (a k : Fin (L.tree.size - 1)) :
    ∃ s < L.tree.size - 1, cycAt L a s = k := by
  have hN : 0 < L.tree.size - 1 := lt_of_le_of_lt (Nat.zero_le _) a.2
  by_cases hlt : a.1 < k.1
  · refine ⟨k.1 - a.1 - 1, by have := a.2; omega, ?_⟩
    apply Fin.ext
    dsimp [cycAt]
    rw [show a.1 + 1 + (k.1 - a.1 - 1) = k.1 by omega, Nat.mod_eq_of_lt k.2]
  · refine ⟨k.1 + (L.tree.size - 1) - a.1 - 1, by have := a.2; have := k.2; omega, ?_⟩
    apply Fin.ext
    dsimp [cycAt]
    have hsum : a.1 + 1 + (k.1 + (L.tree.size - 1) - a.1 - 1) =
        k.1 + (L.tree.size - 1) := by
      have := a.2
      omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]

private theorem cyclicWhiteContour_rotate (L : WellLabelledPlaneTree)
    (a s : Fin (L.tree.size - 1)) {pre post : List (Fin (L.tree.size - 1))}
    (h : cyclicWhiteContour L a = pre ++ s :: post) :
    cyclicWhiteContour L s = post ++ pre ++ [s] := by
  have hN : 0 < L.tree.size - 1 := lt_of_le_of_lt (Nat.zero_le _) a.2
  have hlen : pre.length + 1 + post.length = L.tree.size - 1 := by
    have := congrArg List.length h
    rw [cyclicWhiteContour_length] at this
    simp only [List.length_append, List.length_cons] at this
    omega
  have hrN : pre.length < L.tree.size - 1 := by omega
  have hs : s = cycAt L a pre.length := by
    have hlook : (cyclicWhiteContour L a)[pre.length]? = some s := by
      rw [h]
      simp
    have hi : pre.length < (cyclicWhiteContour L a).length := by
      rw [cyclicWhiteContour_length]
      exact hrN
    have hleft := getElem_eq_of_getElem? hlook hi
    rw [← hleft, cyclicWhiteContour_getElem L a hrN]
  have hsmod : s.1 ≡ a.1 + 1 + pre.length [MOD (L.tree.size - 1)] := by
    rw [hs]
    exact Nat.mod_mod _ _
  have hlen_rhs : (post ++ pre ++ [s]).length = L.tree.size - 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  apply List.ext_getElem
  · rw [cyclicWhiteContour_length, hlen_rhs]
  · intro i hi _
    have hiN : i < L.tree.size - 1 := by
      rw [cyclicWhiteContour_length] at hi
      exact hi
    rw [cyclicWhiteContour_getElem L s hiN]
    have hi_rhs : i < (post ++ pre ++ [s]).length := by
      rw [hlen_rhs]
      exact hiN
    by_cases hip : i < post.length
    · have hlook : (post ++ pre ++ [s])[i]? = some (post[i]'(hip)) := by
        rw [List.append_assoc, List.getElem?_append_left hip, List.getElem?_eq_getElem]
      have hrhs : (post ++ pre ++ [s])[i]'hi_rhs = post[i]'(hip) :=
        getElem_eq_of_getElem? hlook hi_rhs
      rw [hrhs]
      have hpost : post[i]'(hip) = cycAt L a (pre.length + 1 + i) := by
        have hlook2 : (cyclicWhiteContour L a)[pre.length + 1 + i]? = some (post[i]'(hip)) := by
          rw [h]
          rw [List.getElem?_append_right (by omega)]
          have hidx : pre.length + 1 + i - pre.length = 1 + i := by omega
          rw [hidx, show 1 + i = i + 1 by omega, List.getElem?_cons_succ, List.getElem?_eq_getElem]
        have hi2 : pre.length + 1 + i < (cyclicWhiteContour L a).length := by
          rw [cyclicWhiteContour_length]
          omega
        rw [← cyclicWhiteContour_getElem L a (i := pre.length + 1 + i) (by omega)]
        exact (getElem_eq_of_getElem? hlook2 hi2).symm
      rw [hpost, hs, cycAt_rel]
    · have hpostlen : post.length ≤ i := le_of_not_gt hip
      let j := i - post.length
      have hjle : j ≤ pre.length := by omega
      by_cases hjr : j < pre.length
      · have hlook : (post ++ pre ++ [s])[i]? = some (pre[j]'(hjr)) := by
          rw [List.append_assoc, List.getElem?_append_right hpostlen]
          have hidx : i - post.length = j := rfl
          rw [hidx, List.getElem?_append_left hjr, List.getElem?_eq_getElem]
        have hrhs : (post ++ pre ++ [s])[i]'hi_rhs = pre[j]'(hjr) :=
          getElem_eq_of_getElem? hlook hi_rhs
        rw [hrhs]
        have hprej : pre[j]'(hjr) = cycAt L a j := by
          have hlook2 : (cyclicWhiteContour L a)[j]? = some (pre[j]'(hjr)) := by
            rw [h]
            rw [List.getElem?_append_left hjr, List.getElem?_eq_getElem]
          have hjlen : j < (cyclicWhiteContour L a).length := by
            rw [cyclicWhiteContour_length]
            omega
          rw [← cyclicWhiteContour_getElem L a (i := j) (by omega)]
          exact (getElem_eq_of_getElem? hlook2 hjlen).symm
        rw [hprej]
        apply cycAt_eq_of_modEq
        have h1 : s.1 + 1 + i ≡ (a.1 + 1 + pre.length) + 1 + i [MOD (L.tree.size - 1)] := by
          have hh := hsmod.add (Nat.ModEq.refl (1 + i))
          simpa only [Nat.add_assoc] using hh
        refine h1.trans ?_
        have heq : (a.1 + 1 + pre.length) + 1 + i =
            (a.1 + 1 + j) + (L.tree.size - 1) := by
          dsimp [j]
          omega
        rw [heq]
        exact add_modulus_modEq _ _
      · have hjeq : j = pre.length := by omega
        have hieq : i = (post ++ pre).length := by simp; omega
        have hlook : (post ++ pre ++ [s])[i]? = some s := by
          rw [List.getElem?_append_right (by omega)]
          have hidx : i - (post ++ pre).length = 0 := by omega
          rw [hidx]
          simp
        have hrhs : (post ++ pre ++ [s])[i]'hi_rhs = s :=
          getElem_eq_of_getElem? hlook hi_rhs
        rw [hrhs]
        apply Fin.ext
        dsimp [cycAt]
        have hsum : s.1 + 1 + i = s.1 + (L.tree.size - 1) := by
          have := s.2
          dsimp [j] at hjeq
          omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt s.2]

private theorem mod_eq_sub_of_ge_lt {x N : ℕ} (hge : N ≤ x) (hlt : x < 2 * N) :
    x % N = x - N := by
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]

private theorem cyclicWhiteContour_decomp_between (L : WellLabelledPlaneTree)
    (a b : Fin (L.tree.size - 1)) (hab : a.1 < b.1) (bnd : ℤ)
    (hP : ∀ k : Fin (L.tree.size - 1), a.1 ≤ k.1 → k.1 ≤ b.1 → bnd ≤ zPos L k) :
    ∃ pre post : List (Fin (L.tree.size - 1)),
      cyclicWhiteContour L a = pre ++ b :: post ∧ ∀ k ∈ pre, bnd ≤ zPos L k := by
  let s := b.1 - a.1 - 1
  have hsN : s < L.tree.size - 1 := by
    have := a.2
    have := b.2
    omega
  have hb_eq : cycAt L a s = b := by
    apply Fin.ext
    dsimp [cycAt]
    rw [show a.1 + 1 + (b.1 - a.1 - 1) = b.1 by omega, Nat.mod_eq_of_lt b.2]
  let pre := (cyclicWhiteContour L a).take s
  let post := (cyclicWhiteContour L a).drop (s + 1)
  refine ⟨pre, post, ?_, ?_⟩
  · have htake : (cyclicWhiteContour L a).take (s + 1) = pre ++ [b] := by
      rw [List.take_succ_eq_append_getElem (by rw [cyclicWhiteContour_length]; exact hsN)]
      dsimp [pre]
      rw [cyclicWhiteContour_getElem L a hsN, hb_eq]
    have hdecomp : cyclicWhiteContour L a = (pre ++ [b]) ++ post := by
      rw [← List.take_append_drop (s + 1) (cyclicWhiteContour L a), htake]
    rw [hdecomp, List.append_assoc]
    rfl
  · intro k hk
    rw [List.mem_take_iff_getElem] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    have hjs : j < s := (Nat.lt_min.mp hj).1
    have hjlen : j < (cyclicWhiteContour L a).length := (Nat.lt_min.mp hj).2
    have hjN : j < L.tree.size - 1 := by rw [cyclicWhiteContour_length] at hjlen; exact hjlen
    rw [cyclicWhiteContour_getElem L a hjN]
    apply hP
    · dsimp [cycAt]
      have hlt : a.1 + 1 + j < L.tree.size - 1 := by
        have := a.2
        have := b.2
        omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · dsimp [cycAt]
      have hlt : a.1 + 1 + j < L.tree.size - 1 := by
        have := a.2
        have := b.2
        omega
      rw [Nat.mod_eq_of_lt hlt]
      omega

private theorem cyclicWhiteContour_decomp_complement (L : WellLabelledPlaneTree)
    (a b : Fin (L.tree.size - 1)) (hba : b.1 < a.1) (bnd : ℤ)
    (hP : ∀ k : Fin (L.tree.size - 1), k.1 ≤ b.1 ∨ a.1 ≤ k.1 → bnd ≤ zPos L k) :
    ∃ pre post : List (Fin (L.tree.size - 1)),
      cyclicWhiteContour L a = pre ++ b :: post ∧ ∀ k ∈ pre, bnd ≤ zPos L k := by
  have hN : 0 < L.tree.size - 1 := lt_of_le_of_lt (Nat.zero_le _) a.2
  let s := b.1 + (L.tree.size - 1) - a.1 - 1
  have hsN : s < L.tree.size - 1 := by
    have := a.2
    have := b.2
    omega
  have hb_eq : cycAt L a s = b := by
    apply Fin.ext
    dsimp [cycAt]
    have hsum : a.1 + 1 + (b.1 + (L.tree.size - 1) - a.1 - 1) =
        b.1 + (L.tree.size - 1) := by
      have := a.2
      omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
  let pre := (cyclicWhiteContour L a).take s
  let post := (cyclicWhiteContour L a).drop (s + 1)
  refine ⟨pre, post, ?_, ?_⟩
  · have htake : (cyclicWhiteContour L a).take (s + 1) = pre ++ [b] := by
      rw [List.take_succ_eq_append_getElem (by rw [cyclicWhiteContour_length]; exact hsN)]
      dsimp [pre]
      rw [cyclicWhiteContour_getElem L a hsN, hb_eq]
    have hdecomp : cyclicWhiteContour L a = (pre ++ [b]) ++ post := by
      rw [← List.take_append_drop (s + 1) (cyclicWhiteContour L a), htake]
    rw [hdecomp, List.append_assoc]
    rfl
  · intro k hk
    rw [List.mem_take_iff_getElem] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    have hjs : j < s := (Nat.lt_min.mp hj).1
    have hjlen : j < (cyclicWhiteContour L a).length := (Nat.lt_min.mp hj).2
    have hjN : j < L.tree.size - 1 := by rw [cyclicWhiteContour_length] at hjlen; exact hjlen
    rw [cyclicWhiteContour_getElem L a hjN]
    apply hP
    dsimp [cycAt]
    by_cases hlt : a.1 + 1 + j < L.tree.size - 1
    · right
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · left
      have hge : L.tree.size - 1 ≤ a.1 + 1 + j := by omega
      have hlt2 : a.1 + 1 + j < 2 * (L.tree.size - 1) := by
        have := a.2
        omega
      rw [mod_eq_sub_of_ge_lt hge hlt2]
      have := a.2
      have := b.2
      omega

private theorem cyclic_upper_bound
    {M : ℕ} (L : WellLabelledPlaneTree) (R : RawOrientedPointedMap M)
    (cF : Fin (L.tree.size - 1) → OrbitClass R.rotation.vertex)
    (hAdjSucc : ∀ a b, bdgjsSuccessor L a = some b →
      (mapSimpleGraph R.rotation).Adj (cF a) (cF b))
    (hmin : 2 ≤ L.tree.size)
    (a b : Fin (L.tree.size - 1)) (bnd : ℤ)
    (hminLabel : minLabel L < bnd)
    (pre post : List (Fin (L.tree.size - 1)))
    (hdecomp : cyclicWhiteContour L a = pre ++ b :: post)
    (hpre : ∀ k ∈ pre, bnd ≤ zPos L k)
    (hza : bnd ≤ zPos L a) (hzb : bnd ≤ zPos L b) :
    ((mapSimpleGraph R.rotation).dist (cF a) (cF b) : ℤ) ≤
      zPos L a + zPos L b - 2 * bnd + 2 := by
  by_cases hab : a = b
  · subst hab
    rw [SimpleGraph.dist_self]
    simp only [Int.ofNat_zero]
    omega
  · have hN : 0 < L.tree.size - 1 := by omega
    have hlen : pre.length + 1 + post.length = L.tree.size - 1 := by
      have := congrArg List.length hdecomp
      rw [cyclicWhiteContour_length] at this
      simp only [List.length_append, List.length_cons] at this
      omega
    have hbs : b = cycAt L a pre.length := by
      have hlook : (cyclicWhiteContour L a)[pre.length]? = some b := by
        rw [hdecomp]
        simp
      have hi : pre.length < (cyclicWhiteContour L a).length := by
        rw [cyclicWhiteContour_length]
        omega
      have hleft := getElem_eq_of_getElem? hlook hi
      rw [← hleft, cyclicWhiteContour_getElem L a (by omega)]
    obtain ⟨pm, hpm⟩ := exists_min_pos L (by omega)
    have hzpm : zPos L pm = minLabel L := hpm
    have hpm_ne : pm ≠ a := by
      intro heq
      rw [heq] at hzpm
      omega
    obtain ⟨im, himN, him⟩ := exists_cycAt_eq L a pm
    have hex : ∃ i, i < L.tree.size - 1 ∧ zPos L (cycAt L a i) < bnd := by
      refine ⟨im, himN, ?_⟩
      rw [him, hzpm]
      exact hminLabel
    obtain ⟨i0, hi0N, hzi0, hbefore0⟩ := cyc_first_below L a bnd hza hex
    let r := cycAt L a i0
    have hzr : zPos L r = bnd - 1 := hzi0
    have hi0_gt : pre.length < i0 := by
      by_contra hnot
      have hle : i0 ≤ pre.length := le_of_not_gt hnot
      by_cases heq : i0 = pre.length
      · have h1 : zPos L (cycAt L a i0) = zPos L b := by
          rw [heq, ← hbs]
        omega
      · have hlt : i0 < pre.length := lt_of_le_of_ne hle heq
        have hpre_eq : pre = (cyclicWhiteContour L a).take pre.length := by
          rw [hdecomp, List.take_left]
        have hmem : cycAt L a i0 ∈ pre := by
          rw [hpre_eq, List.mem_take_iff_getElem]
          refine ⟨i0, ?_, ?_⟩
          · rw [cyclicWhiteContour_length]
            exact Nat.lt_min.mpr ⟨hlt, hi0N⟩
          · rw [cyclicWhiteContour_getElem L a hi0N]
        have hge := hpre _ hmem
        omega
    obtain ⟨path_a, hpath_a⟩ :=
      succ_walk_first_below L R cF hAdjSucc bnd hminLabel a r i0 hi0N rfl hzr hbefore0 hza
    let irb := i0 - (pre.length + 1)
    have hirbN : irb < L.tree.size - 1 := by omega
    have hrb : r = cycAt L b irb := by
      dsimp [r, irb]
      rw [hbs, cycAt_rel]
      congr 1
      omega
    have hbefore_b : ∀ j < irb, bnd ≤ zPos L (cycAt L b j) := by
      intro j hj
      rw [hbs, cycAt_rel]
      exact hbefore0 (pre.length + 1 + j) (by dsimp [irb] at hj; omega)
    obtain ⟨path_b, hpath_b⟩ :=
      succ_walk_first_below L R cF hAdjSucc bnd hminLabel b r irb hirbN hrb hzr hbefore_b hzb
    let walk := path_a.append path_b.reverse
    have hdist_le : (mapSimpleGraph R.rotation).dist (cF a) (cF b) ≤ walk.length :=
      SimpleGraph.dist_le walk
    have hlen_walk : walk.length = path_a.length + path_b.length := by
      simp [walk, SimpleGraph.Walk.length_append]
    have hcast_a : ((path_a.length : ℕ) : ℤ) = zPos L a - bnd + 1 := by
      rw [hpath_a, Nat.cast_add, Nat.cast_one, Int.toNat_sub_of_le hza]
    have hcast_b : ((path_b.length : ℕ) : ℤ) = zPos L b - bnd + 1 := by
      rw [hpath_b, Nat.cast_add, Nat.cast_one, Int.toNat_sub_of_le hzb]
    have hcast_W : ((walk.length : ℕ) : ℤ) = zPos L a + zPos L b - 2 * bnd + 2 := by
      rw [hlen_walk, Nat.cast_add, hcast_a, hcast_b]
      ring
    have hdist_le' : ((mapSimpleGraph R.rotation).dist (cF a) (cF b) : ℤ) ≤
        ((walk.length : ℕ) : ℤ) := by exact_mod_cast hdist_le
    omega

private theorem cycAt_eq_of_lt {L : WellLabelledPlaneTree} {a b : Fin (L.tree.size - 1)}
    (hab : a.1 < b.1) :
    cycAt L a (b.1 - a.1 - 1) = b := by
  apply Fin.ext
  dsimp [cycAt]
  rw [show a.1 + 1 + (b.1 - a.1 - 1) = b.1 by omega, Nat.mod_eq_of_lt b.2]

private theorem index_eq_of_cycAt_lt {L : WellLabelledPlaneTree} {a b : Fin (L.tree.size - 1)}
    {r : ℕ} (hr : r < L.tree.size - 1) (hab : a.1 < b.1) (h : cycAt L a r = b) :
    r = b.1 - a.1 - 1 := by
  have hval : (a.1 + 1 + r) % (L.tree.size - 1) = b.1 := congrArg Fin.val h
  by_cases hlt : a.1 + 1 + r < L.tree.size - 1
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have hge : L.tree.size - 1 ≤ a.1 + 1 + r := le_of_not_gt hlt
    have hlt2 : a.1 + 1 + r < 2 * (L.tree.size - 1) := by
      have := a.2
      omega
    rw [mod_eq_sub_of_ge_lt hge hlt2] at hval
    have := a.2
    omega

private theorem index_eq_of_cycAt_gt {L : WellLabelledPlaneTree} {a b : Fin (L.tree.size - 1)}
    {r : ℕ} (hr : r < L.tree.size - 1) (hba : b.1 < a.1) (h : cycAt L a r = b) :
    r = b.1 + (L.tree.size - 1) - a.1 - 1 := by
  have hval : (a.1 + 1 + r) % (L.tree.size - 1) = b.1 := congrArg Fin.val h
  have hge : L.tree.size - 1 ≤ a.1 + 1 + r := by
    by_contra hlt
    rw [Nat.mod_eq_of_lt (lt_of_not_ge hlt)] at hval
    omega
  have hlt2 : a.1 + 1 + r < 2 * (L.tree.size - 1) := by
    have := a.2
    omega
  rw [mod_eq_sub_of_ge_lt hge hlt2] at hval
  omega

private theorem cyc_ge_before (L : WellLabelledPlaneTree) (a : Fin (L.tree.size - 1))
    (T : ℤ) (hT : T = zPos L a) (r : ℕ)
    (hne : ∀ j < r, zPos L (cycAt L a j) ≠ T - 1) :
    ∀ j < r, T ≤ zPos L (cycAt L a j) := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      have h0 := cycAt_zero_step L a
      have hne0 := hne 0 hj
      omega
    | succ i =>
      have hi_lt : i < r := by omega
      have hprev : T ≤ zPos L (cycAt L a i) := ih i (by omega) hi_lt
      have hstep := cycAt_step_label L a i
      have hnei : zPos L (cycAt L a (i + 1)) ≠ T - 1 := by
        have h := hne (i + 1) hj
        simpa [Nat.succ_eq_add_one] using h
      omega

private theorem bdgjsSuccessor_none_iff' (L : WellLabelledPlaneTree)
    (a : Fin (L.tree.size - 1)) :
    bdgjsSuccessor L a = none ↔ zPos L a = minLabel L := by
  have hw : whiteContourLabel L a =
      L.label (bdgjsWhiteContourLeaf L
        ⟨a.1, by have := a.2; have := L.tree.size_pos; omega⟩).1 := rfl
  rw [bdgjsSuccessor_none_iff, ← hw, whiteContourLabel_eq_zPos]

private theorem bdgjsSuccessor_some_data (L : WellLabelledPlaneTree)
    (a b : Fin (L.tree.size - 1)) (hsucc : bdgjsSuccessor L a = some b) :
    ∃ r < L.tree.size - 1, cycAt L a r = b ∧ zPos L b = zPos L a - 1 ∧
      ∀ i < r, zPos L a ≤ zPos L (cycAt L a i) := by
  have hne_min : zPos L a ≠ minLabel L := by
    intro h
    have hn := (bdgjsSuccessor_none_iff' L a).mpr h
    rw [hn] at hsucc
    simp at hsucc
  rw [bdgjsSuccessor] at hsucc
  simp only [whiteContourLabel_eq_zPos] at hsucc
  rw [ite_eq_right hne_min] at hsucc
  have hfind := (List.find?_eq_some_iff_getElem (xs := cyclicWhiteContour L a)
    (p := fun j => decide (zPos L j = zPos L a - 1)) (b := b)).mp hsucc
  obtain ⟨hpb, r, hrlen, hrelem, hbefore⟩ := hfind
  have hrN : r < L.tree.size - 1 := by
    rw [cyclicWhiteContour_length] at hrlen
    exact hrlen
  have hbcyc : cycAt L a r = b := by
    have hget := cyclicWhiteContour_getElem L a hrN
    exact hget.symm.trans hrelem
  have hzb : zPos L b = zPos L a - 1 := of_decide_eq_true hpb
  refine ⟨r, hrN, hbcyc, hzb, ?_⟩
  apply cyc_ge_before L a (zPos L a) rfl r
  intro j hj
  have hjN : j < L.tree.size - 1 := by omega
  have hb := hbefore j hj
  have hb' : decide (zPos L ((cyclicWhiteContour L a)[j]'(by rw [cyclicWhiteContour_length]; exact hjN))
      = zPos L a - 1) = false := by
    simpa using hb
  rw [cyclicWhiteContour_getElem L a hjN] at hb'
  exact of_decide_eq_false hb'

private theorem dist_le_length_of_mem_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {w : V} (hw : w ∈ p.support) : G.dist a w ≤ p.length := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    subst hw
    simp
  | @cons u v z hadj q ih =>
    rcases List.mem_cons.mp hw with rfl | hw'
    · simp
    · have hdist_vw := ih hw'
      have htri := hadj.reachable.dist_triangle_left w
      have hdist_uv : G.dist u v ≤ 1 := by
        have h := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
        simpa using h
      simp only [SimpleGraph.Walk.length_cons]
      omega

private theorem zpow_edge_eq {M : ℕ} (R : RawOrientedPointedMap M) (k : ℤ)
    (x : Fin (2 * M)) :
    (R.rotation.edge ^ k) x = x ∨ (R.rotation.edge ^ k) x = R.rotation.edge x := by
  induction k using Int.induction_on generalizing x with
  | zero => left; simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply]
    rcases ih (R.rotation.edge x) with h | h
    · right; exact h
    · left; rw [h, R.rotation.edge_involutive]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply]
    have hsymm : R.rotation.edge⁻¹ x = R.rotation.edge x := by
      change R.rotation.edge.symm x = R.rotation.edge x
      apply R.rotation.edge.injective
      change R.rotation.edge (R.rotation.edge.symm x) = R.rotation.edge (R.rotation.edge x)
      rw [Equiv.apply_symm_apply, R.rotation.edge_involutive]
    rw [hsymm]
    rcases ih (R.rotation.edge x) with h | h
    · right; exact h
    · left; rw [h, R.rotation.edge_involutive]

private theorem orbit_edge_eq_iff {M : ℕ} (R : RawOrientedPointedMap M)
    {d d' : Fin (2 * M)} :
    orbit R.rotation.edge d = orbit R.rotation.edge d' ↔
      d = d' ∨ d = R.rotation.edge d' := by
  constructor
  · intro horb
    have hsc := Quotient.exact horb
    obtain ⟨k, hk⟩ := hsc
    rcases zpow_edge_eq R k d with h | h
    · left
      rw [← hk, h]
    · right
      have hd' : d' = R.rotation.edge d := hk.symm.trans h
      rw [hd', R.rotation.edge_involutive]
  · rintro (rfl | rfl)
    · rfl
    · exact Quotient.sound ⟨1, by simpa using R.rotation.edge_involutive d'⟩


/-- The vertices of the map of a labelled tree, other than the distinguished one, listed by the positions of
the tree in depth-first order. Two positions give the same vertex when they have the same rightmost leaf. The
label is the distance to the distinguished vertex, up to a constant. Distances satisfy the usual lower and
upper bounds, on both arcs between two positions. If no vertex other than those of `p` and `q` occurs both inside
and outside `[p,q]`, then a vertex inside is at distance at least `label - max (label p) (label q)` from a vertex
outside. -/
theorem exists_corners {n K : ℕ} (hn : 2 ≤ n) (T : LabelledMobileCell n K) (ε : Bool)
    (R : RawOrientedPointedMap (n - 1))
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
      ∀ p q, p ≤ q →
        (∀ i j, p ≤ i → i ≤ q → (j < p ∨ q < j) → c i = c j → c i = c p ∨ c i = c q) →
        ∀ i j, p ≤ i → i ≤ q → (j < p ∨ q < j) →
          T.1.label (T.1.tree.dfsEquiv i) -
              max (T.1.label (T.1.tree.dfsEquiv p)) (T.1.label (T.1.tree.dfsEquiv q)) ≤
            ((mapSimpleGraph R.rotation).dist (c i) (c j) : ℤ) := by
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
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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


end LevyMaps
