module

public import LevyMaps.Proofs.Theorem12.WordCodes
public import BGW.Looptrees.DiscreteCoding
public import BGW.RandomMaps.LabelledMobile
public import Mathlib.Data.List.GetD
import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# Labelled trees as words of degrees with bridges
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open BGW BGW.PlaneTree BGW.RandomMaps

/-- The numbers of children of a tree in depth-first order, continued by `0`. -/
def treeWord (t : PlaneTree) (i : ℕ) : ℕ := t.degrees.getD i 0

private theorem treeWord_dfsEquiv (t : PlaneTree) (i : Fin t.size) :
    treeWord t i.1 = Looptrees.childCount t (t.dfsEquiv i).1 := by
  rw [Looptrees.childCount_dfsEquiv]
  unfold treeWord
  rw [List.getD_eq_getElem t.degrees 0 (by simpa only [length_degrees] using i.2)]

/-- The walk of the word of a tree is its Łukasiewicz path. -/
theorem wordWalk_treeWord (t : PlaneTree) {i : ℕ} (hi : i ≤ t.size) :
    wordWalk (treeWord t) i = t.lukasiewicz i := by
  induction i with
  | zero => simp [wordWalk, lukasiewicz]
  | succ i ih =>
    have hi_lt : i < t.size := by omega
    have hlen : i < t.increments.length := by simpa only [PlaneTree.length_increments] using hi_lt
    have hdeg : treeWord t i = t.degrees[i]'(by simpa only [length_degrees] using hi_lt) := by
      unfold treeWord
      rw [List.getD_eq_getElem t.degrees 0 (by simpa only [length_degrees] using hi_lt)]
    have hword : wordWalk (treeWord t) (i + 1) =
        wordWalk (treeWord t) i + ((treeWord t i : ℤ) - 1) := by
      simp [wordWalk, Finset.sum_range_succ]
      ring
    have hinc : t.increments[i]'(by simpa only [PlaneTree.length_increments] using hi_lt) =
        (treeWord t i : ℤ) - 1 := by
      simp only [PlaneTree.increments, List.getElem_map]
      rw [hdeg]
    rw [hword, ih (by omega)]
    unfold lukasiewicz
    rw [List.sum_take_succ t.increments i hlen, hinc]

private theorem wordInf_treeWord_eq_ioc (t : PlaneTree) (i b : Fin t.size) (hib : i.1 < b.1) :
    wordInf (treeWord t) (i.1 + 1) b.1 =
      (Finset.Ioc i.1 b.1).inf' (Finset.nonempty_Ioc.2 hib) t.lukasiewicz := by
  have hset : insert b.1 (Finset.Icc (i.1 + 1) b.1) = Finset.Ioc i.1 b.1 := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hib, le_rfl⟩
      · omega
    · rintro ⟨h1, h2⟩
      by_cases hxb : x = b.1
      · exact Or.inl hxb
      · exact Or.inr ⟨by omega, h2⟩
  simp only [wordInf, hset]
  apply le_antisymm
  · refine Finset.le_inf' (Finset.nonempty_Ioc.2 hib) t.lukasiewicz ?_
    intro j hj
    have hle := Finset.inf'_le (wordWalk (treeWord t)) hj
    have hwalk : wordWalk (treeWord t) j = t.lukasiewicz j :=
      wordWalk_treeWord t (by have := (Finset.mem_Ioc.mp hj).2; omega)
    rw [hwalk] at hle
    exact hle
  · refine Finset.le_inf' (Finset.nonempty_Ioc.2 hib) (wordWalk (treeWord t)) ?_
    intro j hj
    have hle := Finset.inf'_le t.lukasiewicz hj
    have hwalk : wordWalk (treeWord t) j = t.lukasiewicz j :=
      wordWalk_treeWord t (by have := (Finset.mem_Ioc.mp hj).2; omega)
    rw [← hwalk] at hle
    exact hle

private theorem wordInf_sub_wordWalk_treeWord (t : PlaneTree) (i b : Fin t.size)
    (hib : i.1 < b.1) :
    wordInf (treeWord t) (i.1 + 1) b.1 - wordWalk (treeWord t) i.1 =
      Looptrees.lukasiewiczCoord t i b - 1 := by
  rw [wordInf_treeWord_eq_ioc t i b hib]
  have hwalk := wordWalk_treeWord t (i := i.1) (le_of_lt i.2)
  rw [hwalk, Looptrees.lukasiewiczCoord]
  simp only [hib, dite_true]
  omega

/-- The residual of a vertex at another one is the number of its children to the right of the path between
them if it is a strict ancestor, and `0` otherwise. -/
theorem wordResidual_treeWord (t : PlaneTree) (i b : Fin t.size) :
    wordResidual (treeWord t) i b = Looptrees.ancestorCoord t (t.dfsEquiv i).1 (t.dfsEquiv b).1 - 1 := by
  by_cases hib : i.1 < b.1
  · have hdiff := wordInf_sub_wordWalk_treeWord t i b hib
    have hibne : i ≠ b := by
      intro h
      subst h
      exact lt_irrefl _ hib
    by_cases hpref : (t.dfsEquiv i).1 <+: (t.dfsEquiv b).1
    · have haddrne : (t.dfsEquiv i).1 ≠ (t.dfsEquiv b).1 := by
        intro h
        apply hibne
        exact t.dfsEquiv.injective (Subtype.ext h)
      have hcoord := Looptrees.lukasiewiczCoord_eq_ancestorCoord t i b hpref hibne
      have hancpos : 1 ≤ Looptrees.ancestorCoord t (t.dfsEquiv i).1 (t.dfsEquiv b).1 :=
        (Looptrees.ancestorCoord_mem_Icc t (t.dfsEquiv b).2 hpref haddrne).1
      rw [wordResidual, ite_eq_left hib, hdiff, hcoord]
      apply Nat.cast_injective (R := ℤ)
      rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤
        (Looptrees.ancestorCoord t (t.dfsEquiv i).1 (t.dfsEquiv b).1 : ℤ) - 1)]
      rw [Nat.cast_sub hancpos]
      simp
    · have hanc0 : Looptrees.ancestorCoord t (t.dfsEquiv i).1 (t.dfsEquiv b).1 = 0 := by
        rw [Looptrees.ancestorCoord]
        simp [hpref]
      rw [wordResidual, ite_eq_left hib, hanc0]
      simp only [Nat.zero_sub]
      apply Int.toNat_of_nonpos
      obtain ⟨s, hs⟩ := (t.dfsEquiv i).2
      have hnotin : ¬ b.1 < i.1 + s.size := by
        intro hb
        exact hpref ((isPrefix_iff_dfs_in_fringe
          (getElem?_vertices_dfsEquiv t i) (getElem?_vertices_dfsEquiv t b) hs).mpr
            ⟨le_of_lt hib, hb⟩)
      have hend_le : i.1 + s.size ≤ b.1 := by omega
      have hs_pos : 0 < s.size := PlaneTree.size_pos s
      have hmem : i.1 + s.size ∈ Finset.Ioc i.1 b.1 :=
        Finset.mem_Ioc.mpr ⟨by omega, hend_le⟩
      rw [wordInf_treeWord_eq_ioc t i b hib]
      have hle := Finset.inf'_le t.lukasiewicz hmem
      have hwalk_i : wordWalk (treeWord t) i.1 = t.lukasiewicz i.1 :=
        wordWalk_treeWord t (le_of_lt i.2)
      have hend := lukasiewicz_fringe_end (t := t) (s := s) (u := (t.dfsEquiv i).1) (i := i.1)
        (getElem?_vertices_dfsEquiv t i) hs
      rw [hend, ← hwalk_i] at hle
      omega
  · have hres0 : wordResidual (treeWord t) i b = 0 := by
      simp [wordResidual, hib]
    have hanc0 : Looptrees.ancestorCoord t (t.dfsEquiv i).1 (t.dfsEquiv b).1 = 0 := by
      rw [Looptrees.ancestorCoord]
      have hnot : ¬ ((t.dfsEquiv i).1 <+: (t.dfsEquiv b).1 ∧
          (t.dfsEquiv i).1 ≠ (t.dfsEquiv b).1) := by
        intro hp
        obtain ⟨s, hs⟩ := (t.dfsEquiv i).2
        have hle : i.1 ≤ b.1 :=
          ((isPrefix_iff_dfs_in_fringe (getElem?_vertices_dfsEquiv t i)
            (getElem?_vertices_dfsEquiv t b) hs).mp hp.1).1
        have hfin : i = b := Fin.ext (by omega)
        exact hp.2 (by rw [hfin])
      simp [hnot]
    rw [hres0, hanc0]

/-- The label at the position `b` of a word `k` decorated by the bridges `β`: the sum over the previous
letters `i` of the value of the bridge of `i` at the child through which `b` descends from `i`. -/
def wordLabel (k : ℕ → ℕ) (β : ∀ i : ℕ, LabelBridge (k i)) (b : ℕ) : ℤ :=
  ∑ i ∈ Finset.range b, (β i).value ⟨k i - wordResidual k i b, by omega⟩

open scoped Classical in
/-- The bridge of the letter `i` of the word of a labelled tree: the labels of the children relative to
that of their parent. -/
def treeBridge (L : WellLabelledPlaneTree) (i : ℕ) : LabelBridge (treeWord L.tree i) :=
  if h : ∃ u : InternalVertex L.tree, ∃ hi : i < L.tree.size, L.tree.dfsEquiv ⟨i, hi⟩ = u.1 ∧
      outdegree u.1 = treeWord L.tree i then
    h.choose_spec.choose_spec.2 ▸ labelBridgeAt L h.choose
  else LabelBridge.zero _

private theorem outdegree_eq_childCount {t : PlaneTree} (u : t.Vertex) :
    BGW.RandomMaps.outdegree u = Looptrees.childCount t u.1 := by
  rw [BGW.RandomMaps.outdegree, Looptrees.childCount, fringe_subtree u]
  simp

private theorem labelBridge_cast_value {a b : ℕ} (h : a = b) (B : LabelBridge a)
    (j : Fin (b + 1)) :
    (h ▸ B).value j = B.value (Fin.cast (congrArg (· + 1) h.symm) j) := by
  cases h
  rfl

private theorem cast_labelBridgeAt_eq (L : WellLabelledPlaneTree)
    {u' u : InternalVertex L.tree} (hu : u' = u)
    {k : ℕ} (h' : outdegree u'.1 = k) (h : outdegree u.1 = k) :
    h' ▸ labelBridgeAt L u' = h ▸ labelBridgeAt L u := by
  subst u'
  rfl

private theorem treeBridge_eq_cast (L : WellLabelledPlaneTree) (i : Fin L.tree.size)
    (u : InternalVertex L.tree) (hdfs : L.tree.dfsEquiv i = u.1)
    (hout : outdegree u.1 = treeWord L.tree i.1) :
    treeBridge L i.1 = hout ▸ labelBridgeAt L u := by
  unfold treeBridge
  let hP : ∃ u' : InternalVertex L.tree, ∃ hi' : i.1 < L.tree.size,
      L.tree.dfsEquiv ⟨i.1, hi'⟩ = u'.1 ∧ outdegree u'.1 = treeWord L.tree i.1 :=
    ⟨u, i.2, hdfs, hout⟩
  rw [dite_eq_left hP]
  let u' : InternalVertex L.tree := hP.choose
  have hout' : outdegree u'.1 = treeWord L.tree i.1 := hP.choose_spec.choose_spec.2
  change hout' ▸ labelBridgeAt L u' = hout ▸ labelBridgeAt L u
  have hu' : u' = u := by
    apply Subtype.ext
    apply Subtype.ext
    have hdfs' : L.tree.dfsEquiv ⟨i.1, hP.choose_spec.choose⟩ = u'.1 :=
      hP.choose_spec.choose_spec.1
    calc u'.1.1 = (L.tree.dfsEquiv ⟨i.1, hP.choose_spec.choose⟩).1 :=
          congrArg Subtype.val hdfs'.symm
      _ = (L.tree.dfsEquiv i).1 := by
          rw [show (⟨i.1, hP.choose_spec.choose⟩ : Fin L.tree.size) = i from Fin.ext rfl]
      _ = u.1.1 := congrArg Subtype.val hdfs
  exact cast_labelBridgeAt_eq L hu' hout' hout

private theorem treeBridge_value_of_internal (L : WellLabelledPlaneTree)
    (i : Fin L.tree.size) (u : InternalVertex L.tree)
    (hdfs : L.tree.dfsEquiv i = u.1)
    (hout : outdegree u.1 = treeWord L.tree i.1)
    (j : Fin (treeWord L.tree i.1 + 1)) :
    (treeBridge L i.1).value j =
      (labelBridgeAt L u).value (Fin.cast (congrArg (· + 1) hout.symm) j) := by
  rw [treeBridge_eq_cast L i u hdfs hout]
  exact labelBridge_cast_value hout (labelBridgeAt L u) j

private theorem ancestorCoord_append_singleton_of_prefix {τ : PlaneTree} {u w : List ℕ} {a : ℕ}
    (hw : τ.IsVertex w) (hwv : τ.IsVertex (w ++ [a]))
    (hpref : u <+: w) (hne : u ≠ w) :
    Looptrees.ancestorCoord τ u (w ++ [a]) = Looptrees.ancestorCoord τ u w := by
  obtain ⟨s, rfl⟩ := hpref
  cases s with
  | nil => exact (hne (by simp)).elim
  | cons c tail =>
    have hwv' : τ.IsVertex (u ++ c :: (tail ++ [a])) := by
      simpa only [List.append_assoc, List.cons_append] using hwv
    obtain ⟨_, h1⟩ := Looptrees.ancestorCoord_append_cons τ u tail c hw
    obtain ⟨_, h2⟩ := Looptrees.ancestorCoord_append_cons τ u (tail ++ [a]) c hwv'
    have hcoord : Looptrees.ancestorCoord τ u (u ++ c :: tail) =
        Looptrees.ancestorCoord τ u (u ++ c :: (tail ++ [a])) := by
      rw [h1, h2]
    simpa only [List.append_assoc, List.cons_append] using hcoord.symm

private theorem ancestorCoord_append_singleton_of_ne (τ : PlaneTree) {w : List ℕ} {a : ℕ}
    (hw : τ.IsVertex w) (hwv : τ.IsVertex (w ++ [a])) {u : List ℕ}
    (huw : u ≠ w) (huv : u ≠ w ++ [a]) :
    Looptrees.ancestorCoord τ u (w ++ [a]) = Looptrees.ancestorCoord τ u w := by
  by_cases hpref : u <+: w
  · exact ancestorCoord_append_singleton_of_prefix hw hwv hpref huw
  · have hnotprefv : ¬ u <+: w ++ [a] := by
      intro hp
      have htake : u = (w ++ [a]).take u.length := List.prefix_iff_eq_take.mp hp
      by_cases hle : u.length ≤ w.length
      · apply hpref
        rw [htake, List.take_append_of_le_length hle]
        exact List.take_prefix u.length w
      · have hlen : u.length = (w ++ [a]).length := by
          have hle' := hp.length_le
          simp only [List.length_append, List.length_singleton] at hle' ⊢
          omega
        exact huv (hp.eq_of_length hlen)
    rw [Looptrees.ancestorCoord, Looptrees.ancestorCoord]
    simp [hpref, hnotprefv]

private theorem label_eq_wordLabel_aux (L : WellLabelledPlaneTree) :
    ∀ (n : ℕ) (hn : n < L.tree.size),
      L.label (L.tree.dfsEquiv ⟨n, hn⟩) =
        wordLabel (treeWord L.tree) (treeBridge L) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases n with _ | m
    · have hroot : L.tree.dfsEquiv ⟨0, hn⟩ = ⟨[], isVertex_nil L.tree⟩ := by
        apply Subtype.ext
        simpa only using PlaneTree.dfsEquiv_zero_val L.tree
      rw [hroot, L.label_root]
      simp [wordLabel]
    · let b : Fin L.tree.size := ⟨m + 1, hn⟩
      let v : List ℕ := (L.tree.dfsEquiv b).1
      have hvne : v ≠ [] := by
        intro hv0
        have hb0 : b = ⟨0, L.tree.size_pos⟩ := by
          apply L.tree.dfsEquiv.injective
          apply Subtype.ext
          rw [PlaneTree.dfsEquiv_zero_val L.tree]
          exact hv0
        have := congrArg Fin.val hb0
        simp [b] at this
      let w : List ℕ := v.dropLast
      let a : ℕ := v.getLast hvne
      have hv : w ++ [a] = v := List.dropLast_append_getLast hvne
      have hvvertex : L.tree.IsVertex v := (L.tree.dfsEquiv b).2
      have hwvvertex : L.tree.IsVertex (w ++ [a]) := by
        rw [hv]
        exact hvvertex
      have hwvertex : L.tree.IsVertex w := IsVertex.prefix hwvvertex
      let p : Fin L.tree.size := L.tree.dfsEquiv.symm (⟨w, hwvertex⟩ : L.tree.Vertex)
      have hpval : (L.tree.dfsEquiv p).1 = w := by
        exact congrArg Subtype.val
          (L.tree.dfsEquiv.apply_symm_apply (⟨w, hwvertex⟩ : L.tree.Vertex))
      have hwp : w <+: v := by
        rw [← hv]
        exact List.prefix_append w [a]
      have hp_lt_b : p.1 < b.1 := by
        obtain ⟨s, hs⟩ := hwvertex
        have hsp : L.tree.fringe? (L.tree.dfsEquiv p).1 = some s := by
          simpa only [hpval] using hs
        have hwp' : (L.tree.dfsEquiv p).1 <+: (L.tree.dfsEquiv b).1 := by
          simpa only [hpval] using hwp
        have hle := ((isPrefix_iff_dfs_in_fringe (getElem?_vertices_dfsEquiv L.tree p)
          (getElem?_vertices_dfsEquiv L.tree b) hsp).mp hwp').1
        have hne : p.1 ≠ b.1 := by
          intro heq
          have hpb : p = b := Fin.ext heq
          have hwv_eq : w = v := by
            rw [← hpval, hpb]
          have h1 : (w ++ [a]).length = w.length + 1 := by simp
          have h2 : (w ++ [a]).length = w.length := by
            calc (w ++ [a]).length = v.length := congrArg List.length hv
              _ = w.length := congrArg List.length hwv_eq.symm
          omega
        omega
      have hcc_pos : 0 < Looptrees.childCount L.tree w := by
        obtain ⟨sw, hsw⟩ := hwvertex
        have ha : a < sw.rootDegree := (isVertex_append_singleton_iff hsw a).mp hwvvertex
        have hcc : Looptrees.childCount L.tree w = sw.rootDegree := by
          simp [Looptrees.childCount, hsw]
        omega
      let upv : L.tree.Vertex := ⟨w, hwvertex⟩
      have houtv : 0 < outdegree upv := by
        rw [outdegree_eq_childCount]
        exact hcc_pos
      let up : InternalVertex L.tree := ⟨upv, houtv⟩
      have hdfsp : L.tree.dfsEquiv p = up.1 := Subtype.ext hpval
      have houtp : outdegree up.1 = treeWord L.tree p.1 := by
        rw [outdegree_eq_childCount, treeWord_dfsEquiv L.tree p, hpval]
      let term : ℕ → ℤ := fun i =>
        (treeBridge L i).value
          ⟨treeWord L.tree i - wordResidual (treeWord L.tree) i b.1, by omega⟩
      change L.label (L.tree.dfsEquiv b) = ∑ i ∈ Finset.range b.1, term i
      have hpre : ∑ i ∈ Finset.range p.1, term i =
          wordLabel (treeWord L.tree) (treeBridge L) p.1 := by
        rw [wordLabel]
        apply Finset.sum_congr rfl
        intro i hi
        have hip : i < p.1 := Finset.mem_range.mp hi
        have hi_size : i < L.tree.size := lt_trans hip p.2
        let ii : Fin L.tree.size := ⟨i, hi_size⟩
        have hs_i_ne_p : (L.tree.dfsEquiv ii).1 ≠ w := by
          intro heq
          have hsame : L.tree.dfsEquiv ii = L.tree.dfsEquiv p := by
            apply Subtype.ext
            rw [hpval]
            exact heq
          have hfin : ii = p := L.tree.dfsEquiv.injective hsame
          have : i = p.1 := congrArg Fin.val hfin
          omega
        have hs_i_ne_b : (L.tree.dfsEquiv ii).1 ≠ v := by
          intro heq
          have hsame : L.tree.dfsEquiv ii = L.tree.dfsEquiv b := by
            apply Subtype.ext
            exact heq
          have hfin : ii = b := L.tree.dfsEquiv.injective hsame
          have : i = b.1 := congrArg Fin.val hfin
          omega
        have hs_i_ne_b' : (L.tree.dfsEquiv ii).1 ≠ w ++ [a] := by
          simpa only [hv] using hs_i_ne_b
        have hanc : Looptrees.ancestorCoord L.tree (L.tree.dfsEquiv ii).1 v =
            Looptrees.ancestorCoord L.tree (L.tree.dfsEquiv ii).1 w := by
          rw [← hv]
          exact ancestorCoord_append_singleton_of_ne L.tree hwvertex hwvvertex hs_i_ne_p hs_i_ne_b'
        have hres : wordResidual (treeWord L.tree) i b.1 =
            wordResidual (treeWord L.tree) i p.1 := by
          rw [wordResidual_treeWord L.tree ii b, wordResidual_treeWord L.tree ii p, hanc,
            hpval]
        change (treeBridge L i).value
            ⟨treeWord L.tree i - wordResidual (treeWord L.tree) i b.1, by omega⟩ =
          (treeBridge L i).value
            ⟨treeWord L.tree i - wordResidual (treeWord L.tree) i p.1, by omega⟩
        apply congrArg (treeBridge L i).value
        apply Fin.ext
        simp [hres]
      have hterm_zero : ∀ i ∈ Finset.Ico p.1 b.1, i ≠ p.1 → term i = 0 := by
        intro i hi hne
        have hiIco := Finset.mem_Ico.mp hi
        have hpi : p.1 < i := by
          have := hiIco.1
          omega
        have hi_lt_b : i < b.1 := hiIco.2
        have hi_size : i < L.tree.size := lt_trans hi_lt_b b.2
        let ii : Fin L.tree.size := ⟨i, hi_size⟩
        have hnotpref : ¬ (L.tree.dfsEquiv ii).1 <+: v := by
          intro hpv
          have hpv' : (L.tree.dfsEquiv ii).1 <+: w ++ [a] := by rwa [hv]
          have htake := List.prefix_iff_eq_take.mp hpv'
          by_cases hle : (L.tree.dfsEquiv ii).1.length ≤ w.length
          · have hpw : (L.tree.dfsEquiv ii).1 <+: w := by
              rw [htake, List.take_append_of_le_length hle]
              exact List.take_prefix _ w
            have hpw' : (L.tree.dfsEquiv ii).1 <+: (L.tree.dfsEquiv p).1 := by
              simpa only [hpval] using hpw
            obtain ⟨s, hs⟩ := (L.tree.dfsEquiv ii).2
            have hle_ip : i ≤ p.1 :=
              ((isPrefix_iff_dfs_in_fringe (getElem?_vertices_dfsEquiv L.tree ii)
                (getElem?_vertices_dfsEquiv L.tree p) hs).mp hpw').1
            omega
          · have hlen : (L.tree.dfsEquiv ii).1.length = (w ++ [a]).length := by
              have hle' := hpv'.length_le
              simp only [List.length_append, List.length_singleton] at hle' ⊢
              omega
            have heq := hpv'.eq_of_length hlen
            have hsame : L.tree.dfsEquiv ii = L.tree.dfsEquiv b :=
              Subtype.ext (heq.trans hv)
            have hfin : ii = b := L.tree.dfsEquiv.injective hsame
            have : i = b.1 := congrArg Fin.val hfin
            omega
        have hanc0 : Looptrees.ancestorCoord L.tree (L.tree.dfsEquiv ii).1 v = 0 := by
          rw [Looptrees.ancestorCoord]
          simp [hnotpref]
        have hres0 : wordResidual (treeWord L.tree) i b.1 = 0 := by
          rw [wordResidual_treeWord L.tree ii b, hanc0]
        change (treeBridge L i).value
          ⟨treeWord L.tree i - wordResidual (treeWord L.tree) i b.1, by omega⟩ = 0
        have hj : (⟨treeWord L.tree i - wordResidual (treeWord L.tree) i b.1, by omega⟩ :
            Fin (treeWord L.tree i + 1)) = Fin.last (treeWord L.tree i) := by
          apply Fin.ext
          simp [hres0]
        rw [hj]
        exact (treeBridge L i).finish
      have hterm_p : term p.1 = L.label (L.tree.dfsEquiv b) - L.label (L.tree.dfsEquiv p) := by
        obtain ⟨sw, hsw⟩ := hwvertex
        have ha_cc : a < Looptrees.childCount L.tree w := by
          have ha : a < sw.rootDegree := (isVertex_append_singleton_iff hsw a).mp hwvvertex
          simpa [Looptrees.childCount, hsw] using ha
        have ha_out : a < outdegree up.1 := by
          rw [outdegree_eq_childCount]
          exact ha_cc
        let ai : Fin (outdegree up.1) := ⟨a, ha_out⟩
        let jp : Fin (treeWord L.tree p.1 + 1) :=
          ⟨treeWord L.tree p.1 - wordResidual (treeWord L.tree) p.1 b.1, by omega⟩
        have hcoord : Looptrees.ancestorCoord L.tree w v =
            Looptrees.childCount L.tree w - a := by
          rw [← hv]
          exact (Looptrees.ancestorCoord_append_cons L.tree w [] a hwvvertex).2
        have hjpval : jp.1 = a + 1 := by
          dsimp [jp]
          rw [wordResidual_treeWord L.tree p b, hpval]
          change treeWord L.tree p.1 -
            (Looptrees.ancestorCoord L.tree w v - 1) = a + 1
          rw [hcoord, treeWord_dfsEquiv L.tree p, hpval]
          omega
        have hcast : Fin.cast (congrArg (· + 1) houtp.symm) jp = ai.succ := by
          apply Fin.ext
          simp [hjpval, ai]
        have hstep := treeBridge_value_of_internal L p up hdfsp houtp jp
        change (treeBridge L p.1).value jp =
          L.label (L.tree.dfsEquiv b) - L.label (L.tree.dfsEquiv p)
        rw [hstep, hcast, (labelBridgeAt_value L up).2 ai]
        have hchild : childVertex up.1 ai = L.tree.dfsEquiv b := by
          apply Subtype.ext
          exact hv
        rw [hchild, ← hdfsp]
      have hIco : ∑ i ∈ Finset.Ico p.1 b.1, term i =
          L.label (L.tree.dfsEquiv b) - L.label (L.tree.dfsEquiv p) := by
        rw [Finset.sum_eq_single p.1]
        · exact hterm_p
        · intro i hi hne
          exact hterm_zero i hi hne
        · intro hnot
          exact (hnot (Finset.mem_Ico.mpr ⟨le_rfl, hp_lt_b⟩)).elim
      rw [← Finset.sum_range_add_sum_Ico term (Nat.le_of_lt hp_lt_b), hpre, hIco]
      have hih := ih p.1 hp_lt_b p.2
      change L.label (L.tree.dfsEquiv p) =
        wordLabel (treeWord L.tree) (treeBridge L) p.1 at hih
      rw [← hih]
      omega

/-- The labels of a tree are those of its word. -/
theorem label_eq_wordLabel (L : WellLabelledPlaneTree) (b : Fin L.tree.size) :
    L.label (L.tree.dfsEquiv b) = wordLabel (treeWord L.tree) (treeBridge L) b := by
  exact label_eq_wordLabel_aux L b.1 b.2

end LevyMaps
