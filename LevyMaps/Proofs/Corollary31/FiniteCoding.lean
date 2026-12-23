module

public import LevyMaps.Proofs.Corollary31.WordDefinitions
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Perm.Basic
public import BGW.Tree.CycleLemma
public import BGW.Tree.DegreeCount
public import BGW.RandomMaps.MapComputation

/-!
# The finite coding of the biconditioned maps
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical
open scoped BGW.RandomMaps.LabelBridge BGW.RandomMaps.MobileShapeCell
  BGW.RandomMaps.BridgeChoices BGW.RandomMaps.ShapeBridgeSignCell
  BGW.RandomMaps.LabelledMobileCell BGW.RandomMaps.OrientedPointedMapCell
  BGW.RandomMaps.OrientedRootedMapCell

namespace Cor31

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open BGW.Probability.BridgeConvergence (prefixLaw endValue)

/-- The finite coding for Corollary 3.1. Atom weights depend only on face degrees.
A uniform permutation of the coding steps has the iid bridge law with the two
counts, and the coding tree has the law of its cyclical shift at the first minimum. -/

private noncomputable instance cor31FiniteCodingPointedMapFinite (n : ℕ) : Finite (PointedMap n) :=
  BGW.RandomMaps.OrientedRootedPointedBipartiteMap.instFinite n

private noncomputable instance cor31FiniteCodingPointedMapFintype (n : ℕ) : Fintype (PointedMap n) :=
  Fintype.ofFinite _

private instance (priority := high) cor31FiniteCodingCellMeasurableSpace (n K : ℕ) :
    MeasurableSpace (BGW.RandomMaps.OrientedPointedMapCell n K) := ⊤

private instance (priority := high) cor31FiniteCodingLabelledCellMeasurableSpace (n K : ℕ) :
    MeasurableSpace (BGW.RandomMaps.OrientedLabelledMobileCell n K) := ⊤

private instance (priority := high) cor31FiniteCodingShapeMeasurableSpace (n K : ℕ) :
    MeasurableSpace (BGW.RandomMaps.MobileShapeCell n K) := ⊤

private instance cor31FiniteCodingListIntMeasurableSpace : MeasurableSpace (List ℤ) := ⊤

private lemma BDGJS_toPlanar_edge {m : ℕ} (R : BGW.RandomMaps.BDGJSRotationSystem m) :
    R.toPlanar.edge = R.edge := by
  let e := BGW.RandomMaps.bipartitePlanarRotationEquiv m
  have h := congrArg (fun S : BGW.RandomMaps.BDGJSRotationSystem m => S.edge)
    (e.apply_symm_apply R)
  simpa only [e, BGW.RandomMaps.bipartitePlanarRotationEquiv_apply_edge,
    BGW.RandomMaps.bipartitePlanarRotationEquiv_symm_apply_val] using h

private lemma BDGJS_toPlanar_vertex {m : ℕ} (R : BGW.RandomMaps.BDGJSRotationSystem m) :
    R.toPlanar.vertex = R.vertex := by
  let e := BGW.RandomMaps.bipartitePlanarRotationEquiv m
  have h := congrArg (fun S : BGW.RandomMaps.BDGJSRotationSystem m => S.vertex)
    (e.apply_symm_apply R)
  simpa only [e, BGW.RandomMaps.bipartitePlanarRotationEquiv_apply_vertex,
    BGW.RandomMaps.bipartitePlanarRotationEquiv_symm_apply_val] using h

private lemma facePerm_eq_edge_trans_vertex {m : ℕ} (R : BGW.RandomMaps.BDGJSRotationSystem m) :
    BGW.RandomMaps.facePerm R = R.edge.trans R.vertex := by
  ext d
  rw [← BGW.RandomMaps.BDGJSRotationSystem.toPlanar_facePerm R]
  simp only [BGW.RandomMaps.PlanarRotationSystem.facePerm, Equiv.trans_apply,
    BDGJS_toPlanar_edge, BDGJS_toPlanar_vertex]

private lemma exists_perm_getD_eq_of_perm {l l' : List ℤ} (h : l.Perm l') :
    ∃ sp : Equiv.Perm (Fin l.length),
      ∀ i : Fin l.length, l'.getD (sp i).1 0 = l.getD i.1 0 := by
  classical
  let e : Fin l.length ≃ Fin l'.length :=
    Equiv.ofBijective h.idxBij
      (show Function.Bijective h.idxBij from ⟨h.idxBij_injective, h.idxBij_surjective⟩)
  have hlen : l'.length = l.length := h.length_eq.symm
  let c : Fin l'.length ≃ Fin l.length := finCongr hlen
  let sp : Equiv.Perm (Fin l.length) := e.trans c
  refine ⟨sp, ?_⟩
  intro i
  have hval : (sp i).1 = (h.idxBij i).1 := by
    dsimp [sp, c, e]
  have hget : l'[(sp i).1]'(by simp [hlen]) = l[i.1] := by
    have hi := h.getElem_idxBij_eq_getElem i
    simpa only [hval] using hi
  rw [List.getD_eq_getElem _ _ (by simp [hlen]),
    List.getD_eq_getElem l 0 i.2]
  exact hget

private noncomputable def uniformPermMeasure (N : ℕ) : Measure (Equiv.Perm (Fin N)) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin N)))

private lemma uniformPermMeasure_map_trans {N : ℕ} (g : Equiv.Perm (Fin N)) :
    (uniformPermMeasure N).map (fun p : Equiv.Perm (Fin N) => g.trans p) =
      uniformPermMeasure N := by
  classical
  apply Measure.ext_of_singleton
  intro q
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete)]
  have hpre : (fun p : Equiv.Perm (Fin N) => g.trans p) ⁻¹' {q} = {g.symm.trans q} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      apply Equiv.ext
      intro i
      have hi := congrArg (fun e : Equiv.Perm (Fin N) => e (g.symm i)) h
      simpa [Equiv.trans_apply] using hi
    · intro h
      subst h
      apply Equiv.ext
      intro i
      simp [Equiv.trans_apply]
  rw [hpre]
  simp [uniformPermMeasure, Measure.uniformOfFinset_apply_singleton]

private lemma uniformPermMeasure_map_trans_left {N : ℕ} (g : Equiv.Perm (Fin N)) :
    (uniformPermMeasure N).map (fun p : Equiv.Perm (Fin N) => p.trans g) =
      uniformPermMeasure N := by
  classical
  apply Measure.ext_of_singleton
  intro q
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete)]
  have hpre : (fun p : Equiv.Perm (Fin N) => p.trans g) ⁻¹' {q} = {q.trans g.symm} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      apply Equiv.ext
      intro i
      have hi := congrArg (fun e : Equiv.Perm (Fin N) => g.symm (e i)) h
      simpa [Equiv.trans_apply] using hi
    · intro h
      subst h
      apply Equiv.ext
      intro i
      simp [Equiv.trans_apply]
  rw [hpre]
  simp [uniformPermMeasure, Measure.uniformOfFinset_apply_singleton]

private def arrangedListWord {N : ℕ} (l : List ℤ) (p : Equiv.Perm (Fin N)) : Fin N → ℤ :=
  fun i => l.getD (p i).1 0

private lemma permWordLaw_eq_of_perm {N : ℕ} {l l' : List ℤ} (hl : l.length = N)
    (_hl' : l'.length = N) (h : l.Perm l') :
    (uniformPermMeasure N).map (arrangedListWord (N := N) l') =
      (uniformPermMeasure N).map (arrangedListWord (N := N) l) := by
  classical
  obtain ⟨τ, hτ⟩ := exists_perm_getD_eq_of_perm h
  let c : Fin l.length ≃ Fin N := finCongr hl
  let τN : Equiv.Perm (Fin N) := c.symm.trans (τ.trans c)
  have hw : ∀ k : Fin N, l'.getD k.1 0 = l.getD (τN.symm k).1 0 := by
    intro k
    let i : Fin l.length := c.symm (τN.symm k)
    have h1 := hτ i
    have hc : c i = τN.symm k := by simp [i]
    have hk : τN (c i) = k := by rw [hc]; exact Equiv.apply_symm_apply τN k
    have hsame : τN (c i) = c (τ i) := by
      dsimp [τN]
      simp
    have hc_eq : c (τ i) = k := by rw [← hsame]; exact hk
    have hcval : (τ i).1 = k.1 := by
      have := congrArg Fin.val hc_eq
      simpa [c, finCongr] using this
    have hival : i.1 = (τN.symm k).1 := by simp [i, c, finCongr]
    rw [← hcval, h1, hival]
  have hfun : arrangedListWord (N := N) l' =
      fun p => arrangedListWord (N := N) l (p.trans τN.symm) := by
    funext p i
    simpa [arrangedListWord, Equiv.trans_apply] using hw (p i)
  rw [hfun]
  calc
    (uniformPermMeasure N).map
        (fun p : Equiv.Perm (Fin N) => arrangedListWord (N := N) l (p.trans τN.symm))
        = ((uniformPermMeasure N).map (fun p : Equiv.Perm (Fin N) => p.trans τN.symm)).map
            (arrangedListWord (N := N) l) := by
              rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
              rfl
    _ = (uniformPermMeasure N).map (arrangedListWord (N := N) l) := by
              rw [uniformPermMeasure_map_trans_left]

private lemma orientedVertexCount_add_faceDegrees_card {n : ℕ} (m : PointedMap n) :
    orientedVertexCount m + (faceDegrees m).card = n + 2 := by
  classical
  obtain ⟨R, hR⟩ := BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw_surjective m
  rw [show m = BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw R from hR.symm,
    BGW.RandomMaps.orientedVertexCount_ofRaw]
  have hface : (faceDegrees (BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw R)).card =
      Nat.card (BGW.RandomMaps.OrbitClass (BGW.RandomMaps.facePerm R.rotation)) := by
    rw [show faceDegrees (BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw R) =
        rawFaceDegrees R from by simp [faceDegrees]]
    unfold rawFaceDegrees
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [hface]
  have hg := R.rotation.genus_zero
  rw [facePerm_eq_edge_trans_vertex]
  simpa using hg

private lemma pointedMapWeight_eq_prod_faceDegrees {n K : ℕ} (q : ℕ → ℝ≥0)
    (M : BGW.RandomMaps.OrientedPointedMapCell n K) :
    BGW.RandomMaps.pointedMapWeight q M =
      ((faceDegrees M.val).map (fun d => q (d / 2))).prod := by
  classical
  obtain ⟨R, hR⟩ := BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw_surjective M.val
  rw [BGW.RandomMaps.pointedMapWeight_eq_forgetPoint]
  have hforget : forgetPoint M.val =
      BGW.RandomMaps.OrientedRootedBipartiteMap.ofRaw R.forgetPoint := by
    rw [← hR]
    exact BGW.RandomMaps.forgetPoint_ofRaw R
  rw [hforget, BGW.RandomMaps.orientedRootedMapWeight_ofRaw,
    BGW.RandomMaps.RawOrientedPointedMap.forgetPoint_rotation]
  have hface : faceDegrees M.val = rawFaceDegrees R := by
    rw [← hR]
    simp [faceDegrees]
  rw [hface]
  unfold rawFaceDegrees
  rw [Multiset.map_map, ← Finset.prod_eq_multiset_prod]
  simp only [Function.comp_apply]

private lemma bicondBoltzmannWeight_eq_pointedMapWeight {n K : ℕ} {q : ℕ → ℝ≥0}
    (M : PointedMap n) (hK : orientedVertexCount M = K) (hKpos : 1 ≤ K) :
    bicondBoltzmannWeight q K M =
      BGW.RandomMaps.pointedMapWeight q
        (⟨M, by show orientedVertexCount M = (K - 1) + 1; omega⟩ :
          BGW.RandomMaps.OrientedPointedMapCell (n + 1) (K - 1)) := by
  unfold bicondBoltzmannWeight
  rw [ite_eq_left hK]
  exact (pointedMapWeight_eq_prod_faceDegrees q
    (⟨M, by show orientedVertexCount M = (K - 1) + 1; omega⟩ :
      BGW.RandomMaps.OrientedPointedMapCell (n + 1) (K - 1))).symm

private lemma exists_bicondBoltzmannWeight_ne_zero (R : Cor31Regime) (k : ℕ) :
    ∃ M : PointedMap (R.N k), bicondBoltzmannWeight R.q (R.K k) M ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply R.map_pos k
  unfold bicondBoltzmannMass
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro M _
  rw [Measure.smul_apply, Measure.dirac_apply' M MeasurableSet.univ]
  simp [h M]

private lemma labelledMobileWeight_sum_pos (R : Cor31Regime) (k : ℕ) :
    0 < ∑ x : BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1),
      BGW.RandomMaps.labelledMobileWeight R.q x.1 := by
  classical
  obtain ⟨M, hM⟩ := exists_bicondBoltzmannWeight_ne_zero R k
  have hK : orientedVertexCount M = R.K k := by
    by_contra hne
    exact hM (by simp [bicondBoltzmannWeight, hne])
  have hKpos : 1 ≤ R.K k := by
    calc
      1 ≤ orientedVertexCount M := PointedMap.one_le_vertexCount M
      _ = R.K k := hK
  have hN2 : 2 ≤ R.N k + 1 := by have := R.edges_pos k; omega
  let Mc : BGW.RandomMaps.OrientedPointedMapCell (R.N k + 1) (R.K k - 1) :=
    ⟨M, by show orientedVertexCount M = (R.K k - 1) + 1; omega⟩
  let e := BGW.RandomMaps.bdgjs_orientedEquiv (n := R.N k + 1) (K := R.K k - 1) hN2
  obtain ⟨x, hx⟩ := e.surjective Mc
  rcases x with ⟨T, ε⟩
  have hw : BGW.RandomMaps.labelledMobileWeight R.q T =
      BGW.RandomMaps.pointedMapWeight R.q Mc := by
    have hb := BGW.RandomMaps.bdgjs_weight hN2 R.q T ε
    have hbx : BGW.RandomMaps.bdgjsMap hN2 T ε = Mc := by
      rw [← BGW.RandomMaps.bdgjs_orientedEquiv_apply hN2 (T, ε)]
      exact hx
    simpa [hbx] using hb.symm
  have hMc : BGW.RandomMaps.pointedMapWeight R.q Mc =
      bicondBoltzmannWeight R.q (R.K k) M :=
    (bicondBoltzmannWeight_eq_pointedMapWeight (q := R.q) M hK hKpos).symm
  have hpos : 0 < BGW.RandomMaps.labelledMobileWeight R.q T := by
    rw [hw, hMc]
    exact pos_iff_ne_zero.mpr hM
  have hle := Finset.single_le_sum (f := fun x :
      BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1) =>
        BGW.RandomMaps.labelledMobileWeight R.q x.1)
    (fun _ _ => zero_le)
    (Finset.mem_univ (⟨T, ε⟩ :
      BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1)))
  exact lt_of_lt_of_le hpos hle

private lemma bicondBoltzmannWeight_eq_of_faceDegrees_eq {n K : ℕ} {q : ℕ → ℝ≥0}
    {m m' : PointedMap n} (h : faceDegrees m = faceDegrees m') :
    bicondBoltzmannWeight q K m = bicondBoltzmannWeight q K m' := by
  unfold bicondBoltzmannWeight
  have hcard : (faceDegrees m).card = (faceDegrees m').card := congrArg Multiset.card h
  have hv : orientedVertexCount m = orientedVertexCount m' := by
    have hm := orientedVertexCount_add_faceDegrees_card m
    have hm' := orientedVertexCount_add_faceDegrees_card m'
    omega
  by_cases hK : orientedVertexCount m = K
  · have hK' : orientedVertexCount m' = K := hv ▸ hK
    rw [ite_eq_left hK, ite_eq_left hK', h]
  · have hK' : orientedVertexCount m' ≠ K := by
      intro h'; exact hK (hv.trans h')
    rw [ite_eq_right hK, ite_eq_right hK']

private lemma bicondBoltzmannMass_singleton {n K : ℕ} (q : ℕ → ℝ≥0) (M : PointedMap n) :
    bicondBoltzmannMass q n K {M} = bicondBoltzmannWeight q K M := by
  classical
  unfold bicondBoltzmannMass
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single M]
  · rw [Measure.dirac_apply' M (MeasurableSet.of_discrete : MeasurableSet ({M} : Set (PointedMap n)))]
    simp
  · intro M' _ hM'
    rw [Measure.dirac_apply' M' (MeasurableSet.of_discrete : MeasurableSet ({M} : Set (PointedMap n)))]
    simp [hM'.symm]
  · intro hM
    exact (hM (Finset.mem_univ _)).elim

private lemma mapLaw_toMeasure_singleton (R : Cor31Regime) (k : ℕ)
    (M : PointedMap (R.N k)) :
    (R.mapLaw k).toMeasure {M} =
      (bicondBoltzmannMass R.q (R.N k) (R.K k) Set.univ)⁻¹ *
        bicondBoltzmannWeight R.q (R.K k) M := by
  change ProbabilityTheory.cond (bicondBoltzmannMass R.q (R.N k) (R.K k)) Set.univ {M} = _
  rw [ProbabilityTheory.cond_apply MeasurableSet.univ]
  have hmeas : MeasurableSet ({M} : Set (PointedMap (R.N k))) := MeasurableSet.of_discrete
  rw [Set.univ_inter, bicondBoltzmannMass_singleton]

private lemma bicondBoltzmannMass_univ_eq_sum {n K : ℕ} (q : ℕ → ℝ≥0) :
    bicondBoltzmannMass q n K Set.univ =
      ∑ M : PointedMap n, (bicondBoltzmannWeight q K M : ℝ≥0∞) := by
  classical
  unfold bicondBoltzmannMass
  rw [Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro M _
  rw [Measure.smul_apply, Measure.dirac_apply' M MeasurableSet.univ]
  simp

private def cor31FiniteCodingCellPred (n K : ℕ) (M : PointedMap n) : Prop :=
  orientedVertexCount M = K

private def cor31FiniteCodingFaceWeight (q : ℕ → ℝ≥0) {n : ℕ} (M : PointedMap n) : ℝ≥0∞ :=
  (((faceDegrees M).map (fun d => q (d / 2))).prod : ℝ≥0∞)

private lemma sum_bicondBoltzmannWeight_eq_cell {n K : ℕ} (q : ℕ → ℝ≥0) (hK : 1 ≤ K) :
    ∑ M : PointedMap n, (bicondBoltzmannWeight q K M : ℝ≥0∞) =
      ∑ Mc : BGW.RandomMaps.OrientedPointedMapCell (n + 1) (K - 1),
        (BGW.RandomMaps.pointedMapWeight q Mc : ℝ≥0∞) := by
  classical
  let s : Finset (PointedMap n) :=
    (Finset.univ : Finset (PointedMap n)).filter (cor31FiniteCodingCellPred n K)
  have hL : (∑ M : PointedMap n, (bicondBoltzmannWeight q K M : ℝ≥0∞)) =
      ∑ M ∈ s, cor31FiniteCodingFaceWeight q M := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro M _
    by_cases h : orientedVertexCount M = K
    · have hp : cor31FiniteCodingCellPred n K M := h
      simp only [bicondBoltzmannWeight]
      rw [ite_eq_left h, ite_eq_left hp]
      simp [cor31FiniteCodingFaceWeight]
    · have hp : ¬ cor31FiniteCodingCellPred n K M := h
      simp only [bicondBoltzmannWeight]
      rw [ite_eq_right h, ite_eq_right hp]
      simp
  rw [hL]
  rw [Finset.sum_subtype (s := s) (p := cor31FiniteCodingCellPred n K)
    (f := cor31FiniteCodingFaceWeight q) (by intro M; simp [s])]
  let e : {M : PointedMap n // cor31FiniteCodingCellPred n K M} ≃
      BGW.RandomMaps.OrientedPointedMapCell (n + 1) (K - 1) :=
    Equiv.subtypeEquivRight (fun M => by
      change orientedVertexCount M = K ↔ orientedVertexCount M = (K - 1) + 1
      constructor <;> intro h <;> omega)
  refine Fintype.sum_equiv e (fun M => cor31FiniteCodingFaceWeight q M.1)
    (fun Mc => (BGW.RandomMaps.pointedMapWeight q Mc : ℝ≥0∞)) ?_
  intro M
  have hw := pointedMapWeight_eq_prod_faceDegrees q (e M)
  exact (congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞)) hw).symm

private lemma weightedFinitePMFNNReal_apply_eq {X : Type*} [Fintype X] (W : X → ℝ≥0)
    (h : 0 < ∑ x, W x) (x : X) :
    (BGW.Probability.weightedFinitePMFNNReal W h x : ℝ≥0∞) =
      (W x : ℝ≥0∞) / ∑ y : X, (W y : ℝ≥0∞) := by
  rw [BGW.Probability.weightedFinitePMFNNReal, BGW.Probability.weightedFinitePMF_apply]

private lemma cellPointedWeight_sum_pos (R : Cor31Regime) (k : ℕ) :
    0 < ∑ Mc : BGW.RandomMaps.OrientedPointedMapCell (R.N k + 1) (R.K k - 1),
      BGW.RandomMaps.pointedMapWeight R.q Mc := by
  classical
  have hN2 : 2 ≤ R.N k + 1 := by have := R.edges_pos k; omega
  rw [BGW.RandomMaps.bdgjs_sum_weight hN2 R.q]
  exact labelledMobileWeight_sum_pos R k

private noncomputable def cellPointedLaw (R : Cor31Regime) (k : ℕ) :
    PMF (BGW.RandomMaps.OrientedPointedMapCell (R.N k + 1) (R.K k - 1)) :=
  BGW.Probability.weightedFinitePMFNNReal
    (fun Mc => BGW.RandomMaps.pointedMapWeight R.q Mc) (cellPointedWeight_sum_pos R k)

private lemma mapLaw_toMeasure_eq_cellPointedLaw (R : Cor31Regime) (k : ℕ) :
    (R.mapLaw k).toMeasure =
      (cellPointedLaw R k).toMeasure.map
        (fun Mc : BGW.RandomMaps.OrientedPointedMapCell (R.N k + 1) (R.K k - 1) =>
          (show PointedMap (R.N k) from Mc.1)) := by
  classical
  have hKpos : 1 ≤ R.K k := by
    obtain ⟨M, hM⟩ := exists_bicondBoltzmannWeight_ne_zero R k
    have hKM : orientedVertexCount M = R.K k := by
      by_contra hne
      have hzero : bicondBoltzmannWeight R.q (R.K k) M = 0 := by
        rw [bicondBoltzmannWeight]
        exact ite_eq_right hne
      exact hM hzero
    calc
      1 ≤ orientedVertexCount M := PointedMap.one_le_vertexCount M
      _ = R.K k := hKM
  have hmass : bicondBoltzmannMass R.q (R.N k) (R.K k) Set.univ =
      ∑ Mc : BGW.RandomMaps.OrientedPointedMapCell (R.N k + 1) (R.K k - 1),
        (BGW.RandomMaps.pointedMapWeight R.q Mc : ℝ≥0∞) := by
    rw [bicondBoltzmannMass_univ_eq_sum]
    exact sum_bicondBoltzmannWeight_eq_cell R.q hKpos
  apply Measure.ext_of_singleton
  intro M
  rw [mapLaw_toMeasure_singleton]
  rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete)]
  by_cases hK : orientedVertexCount M = R.K k
  · have hKpos : 1 ≤ R.K k := by
      calc
        1 ≤ orientedVertexCount M := PointedMap.one_le_vertexCount M
        _ = R.K k := hK
    let Mc : BGW.RandomMaps.OrientedPointedMapCell (R.N k + 1) (R.K k - 1) :=
      ⟨M, by show orientedVertexCount M = (R.K k - 1) + 1; omega⟩
    have hpre : (fun Mc : BGW.RandomMaps.OrientedPointedMapCell (R.N k + 1) (R.K k - 1) =>
        (show PointedMap (R.N k) from Mc.1)) ⁻¹' {M} = {Mc} := by
      ext Mc'
      constructor
      · intro h
        exact Subtype.ext h
      · intro h
        rw [Set.mem_singleton_iff] at h
        subst h
        rfl
    rw [hpre, PMF.toMeasure_apply_singleton _ Mc (MeasurableSet.of_discrete)]
    unfold cellPointedLaw
    rw [weightedFinitePMFNNReal_apply_eq]
    have hw : (BGW.RandomMaps.pointedMapWeight R.q Mc : ℝ≥0∞) =
        (bicondBoltzmannWeight R.q (R.K k) M : ℝ≥0∞) := by
      exact congrArg (fun z : ℝ≥0 => (z : ℝ≥0∞))
        (bicondBoltzmannWeight_eq_pointedMapWeight (q := R.q) M hK hKpos).symm
    rw [hw, ← hmass]
    rw [ENNReal.div_eq_inv_mul]
  · have hpre : (fun Mc : BGW.RandomMaps.OrientedPointedMapCell (R.N k + 1) (R.K k - 1) =>
        (show PointedMap (R.N k) from Mc.1)) ⁻¹' {M} = ∅ := by
      ext Mc
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      constructor
      · intro h
        have hK' : orientedVertexCount (show PointedMap (R.N k) from Mc.1) = R.K k := by
          have hc := Mc.2
          change orientedVertexCount (show PointedMap (R.N k) from Mc.1) = (R.K k - 1) + 1 at hc
          omega
        exact hK (h ▸ hK')
      · intro h
        exact h.elim
    rw [hpre, measure_empty, bicondBoltzmannWeight]
    rw [ite_eq_right hK]
    simp

private lemma shapeWeight_sum_pos (R : Cor31Regime) (k : ℕ) :
    0 < ∑ s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1),
      (s.1.weight (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞))).toNNReal := by
  classical
  have hT := labelledMobileWeight_sum_pos R k
  rw [BGW.RandomMaps.bdgjs_sum_labelledMobileWeight (n := R.N k + 1) (K := R.K k - 1) R.q] at hT
  exact pos_of_mul_pos_right hT (by norm_num)

private noncomputable def labelledMobileLaw (R : Cor31Regime) (k : ℕ) :
    PMF (BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1)) :=
  BGW.Probability.weightedFinitePMFNNReal
    (fun x => BGW.RandomMaps.labelledMobileWeight R.q x.1)
    (labelledMobileWeight_sum_pos R k)

private noncomputable def shapeLaw (R : Cor31Regime) (k : ℕ) :
    PMF (BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1)) :=
  BGW.Probability.weightedFinitePMFNNReal
    (fun s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) =>
      (s.1.weight (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞))).toNNReal)
    (shapeWeight_sum_pos R k)

private lemma cellPointedLaw_eq_labelledMobileLaw_map (R : Cor31Regime) (k : ℕ) :
    cellPointedLaw R k =
      (labelledMobileLaw R k).map
        (BGW.RandomMaps.bdgjs_orientedEquiv
          (n := R.N k + 1) (K := R.K k - 1)
          (by have := R.edges_pos k; omega)) := by
  classical
  have hN2 : 2 ≤ R.N k + 1 := by have := R.edges_pos k; omega
  have h := BGW.RandomMaps.bdgjs_law hN2 R.q (labelledMobileWeight_sum_pos R k)
  dsimp [cellPointedLaw, labelledMobileLaw]
  exact h.symm

private lemma shapeBridgeSignLaw_eq_labelledMobileLaw (R : Cor31Regime) (k : ℕ) :
    BGW.RandomMaps.shapeBridgeSignLaw R.q (shapeWeight_sum_pos R k) =
      labelledMobileLaw R k := by
  classical
  dsimp [labelledMobileLaw]
  exact (BGW.RandomMaps.bdgjs_shapeBridgeSign_law R.q (shapeWeight_sum_pos R k)).2

private lemma bdgjsTree_val_of_val_eq {N K K' : ℕ} (hN : 2 ≤ N)
    (M : BGW.RandomMaps.OrientedPointedMapCell N K)
    (M' : BGW.RandomMaps.OrientedPointedMapCell N K') (h : M.1 = M'.1) :
    (BGW.RandomMaps.bdgjsTree hN M).1 = (BGW.RandomMaps.bdgjsTree hN M').1 := by
  have hK : K = K' := by
    have h1 := M.2
    have h2 := M'.2
    rw [h] at h1
    omega
  cases hK
  have hM : M = M' := Subtype.ext h
  rw [hM]

private lemma bdgjsSign_val_of_val_eq {N K K' : ℕ} (hN : 2 ≤ N)
    (M : BGW.RandomMaps.OrientedPointedMapCell N K)
    (M' : BGW.RandomMaps.OrientedPointedMapCell N K') (h : M.1 = M'.1) :
    BGW.RandomMaps.bdgjsSign hN M = BGW.RandomMaps.bdgjsSign hN M' := by
  have hK : K = K' := by
    have h1 := M.2
    have h2 := M'.2
    rw [h] at h1
    omega
  cases hK
  have hM : M = M' := Subtype.ext h
  rw [hM]

private lemma treeCode_of_bdgjsMap {n K : ℕ} (hN : 2 ≤ n + 1)
    (T : BGW.RandomMaps.LabelledMobileCell (n + 1) K) (ε : Bool) :
    (show PointedMap n from (BGW.RandomMaps.bdgjsMap hN T ε).1).treeCode = ⟨T.1, ε⟩ := by
  let M : PointedMap n := (show PointedMap n from (BGW.RandomMaps.bdgjsMap hN T ε).1)
  have hNdef : hN = Nat.succ_le_succ M.one_le_edges := rfl
  have htree1 : (BGW.RandomMaps.bdgjsTree hN M.cell).1 =
      (BGW.RandomMaps.bdgjsTree hN (BGW.RandomMaps.bdgjsMap hN T ε)).1 :=
    bdgjsTree_val_of_val_eq hN M.cell (BGW.RandomMaps.bdgjsMap hN T ε) rfl
  have htree2 : (BGW.RandomMaps.bdgjsTree hN (BGW.RandomMaps.bdgjsMap hN T ε)).1 = T.1 :=
    congrArg Subtype.val (BGW.RandomMaps.bdgjsTree_bdgjsMap hN T ε)
  have hsign1 : BGW.RandomMaps.bdgjsSign hN M.cell =
      BGW.RandomMaps.bdgjsSign hN (BGW.RandomMaps.bdgjsMap hN T ε) :=
    bdgjsSign_val_of_val_eq hN M.cell (BGW.RandomMaps.bdgjsMap hN T ε) rfl
  have hsign2 : BGW.RandomMaps.bdgjsSign hN (BGW.RandomMaps.bdgjsMap hN T ε) = ε :=
    BGW.RandomMaps.bdgjsSign_bdgjsMap hN T ε
  rw [hNdef] at htree1 hsign1
  change M.treeCode = ⟨T.1, ε⟩
  unfold PointedMap.treeCode
  rw [htree1, htree2, hsign1, hsign2]

private lemma treeCode_bdgjsMap_increments (R : Cor31Regime) (k : ℕ)
    (x : BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1)) :
    (show PointedMap (R.N k) from
      (BGW.RandomMaps.bdgjsMap (by have := R.edges_pos k; omega) x.1 x.2).1).treeCode.tree.tree.increments =
      x.1.val.tree.increments := by
  classical
  have hN2 : 2 ≤ R.N k + 1 := by have := R.edges_pos k; omega
  have htc := treeCode_of_bdgjsMap hN2 x.1 x.2
  rw [htc]

private lemma mapLaw_increments_eq_shapeLaw (R : Cor31Regime) (k : ℕ) :
    (R.mapLaw k).toMeasure.map (fun M : PointedMap (R.N k) =>
      M.treeCode.tree.tree.increments) =
    (shapeLaw R k).toMeasure.map
      (fun s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) =>
        s.1.increments) := by
  classical
  have hN2 : 2 ≤ R.N k + 1 := by have := R.edges_pos k; omega
  let e := BGW.RandomMaps.bdgjs_orientedEquiv (n := R.N k + 1) (K := R.K k - 1) hN2
  have he_meas : Measurable e := Measurable.of_discrete
  have hcell_meas : (cellPointedLaw R k).toMeasure =
      (labelledMobileLaw R k).toMeasure.map e := by
    rw [cellPointedLaw_eq_labelledMobileLaw_map R k]
    exact (PMF.toMeasure_map (p := labelledMobileLaw R k)
      (f := BGW.RandomMaps.bdgjs_orientedEquiv hN2) Measurable.of_discrete).symm
  have hstep1 : (shapeBridgeSignLaw R.q (shapeWeight_sum_pos R k)).map
      (fun x : BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1) =>
        x.1.val.tree) =
      (shapeLaw R k).map Subtype.val := by
    dsimp [shapeLaw]
    exact BGW.RandomMaps.shapeBridgeSignLaw_map_tree R.q (shapeWeight_sum_pos R k)
  have hstep2 : (shapeBridgeSignLaw R.q (shapeWeight_sum_pos R k)).map
      (fun x : BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1) =>
        x.1.val.tree.increments) =
      (shapeLaw R k).map
        (fun s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) =>
          s.1.increments) := by
    calc
      (shapeBridgeSignLaw R.q (shapeWeight_sum_pos R k)).map
          (fun x => x.1.val.tree.increments)
          = ((shapeBridgeSignLaw R.q (shapeWeight_sum_pos R k)).map
              (fun x => x.1.val.tree)).map (fun t : BGW.PlaneTree => t.increments) := by
                rw [PMF.map_comp]
                rfl
      _ = ((shapeLaw R k).map Subtype.val).map (fun t : BGW.PlaneTree => t.increments) := by
                rw [hstep1]
      _ = (shapeLaw R k).map
            (fun s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) =>
              s.1.increments) := by
                rw [PMF.map_comp]
                rfl
  calc
    (R.mapLaw k).toMeasure.map (fun M : PointedMap (R.N k) =>
        M.treeCode.tree.tree.increments)
        = ((cellPointedLaw R k).toMeasure.map
            (fun Mc : BGW.RandomMaps.OrientedPointedMapCell (R.N k + 1) (R.K k - 1) =>
              (show PointedMap (R.N k) from Mc.1))).map
            (fun M : PointedMap (R.N k) => M.treeCode.tree.tree.increments) := by
              rw [mapLaw_toMeasure_eq_cellPointedLaw R k]
    _ = (cellPointedLaw R k).toMeasure.map
          (fun Mc : BGW.RandomMaps.OrientedPointedMapCell (R.N k + 1) (R.K k - 1) =>
            (show PointedMap (R.N k) from Mc.1).treeCode.tree.tree.increments) := by
              rw [Measure.map_map (f := fun Mc : BGW.RandomMaps.OrientedPointedMapCell (R.N k + 1) (R.K k - 1) =>
                    (show PointedMap (R.N k) from Mc.1))
                  (g := fun M : PointedMap (R.N k) => M.treeCode.tree.tree.increments)
                  Measurable.of_discrete Measurable.of_discrete]
              rfl
    _ = (labelledMobileLaw R k).toMeasure.map
          (fun x : BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1) =>
            ((show PointedMap (R.N k) from (e x).1).treeCode.tree.tree.increments)) := by
              rw [hcell_meas]
              rw [Measure.map_map (f := e)
                    (g := fun Mc : BGW.RandomMaps.OrientedPointedMapCell (R.N k + 1) (R.K k - 1) =>
                      (show PointedMap (R.N k) from Mc.1).treeCode.tree.tree.increments)
                    Measurable.of_discrete Measurable.of_discrete]
              rfl
    _ = (labelledMobileLaw R k).toMeasure.map
          (fun x : BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1) =>
            x.1.val.tree.increments) := by
              congr 1
              funext x
              have hxe : e x = BGW.RandomMaps.bdgjsMap hN2 x.1 x.2 :=
                BGW.RandomMaps.bdgjs_orientedEquiv_apply hN2 x
              rw [hxe]
              exact treeCode_bdgjsMap_increments R k x
    _ = (BGW.RandomMaps.shapeBridgeSignLaw R.q (shapeWeight_sum_pos R k)).toMeasure.map
          (fun x : BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1) =>
            x.1.val.tree.increments) := by
              rw [shapeBridgeSignLaw_eq_labelledMobileLaw R k]
    _ = (shapeLaw R k).toMeasure.map
          (fun s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) =>
            s.1.increments) := by
              have h1 : (BGW.RandomMaps.shapeBridgeSignLaw R.q (shapeWeight_sum_pos R k)).map
                  (fun x : BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1) =>
                    x.1.val.tree.increments) =
                  (shapeLaw R k).map
                    (fun s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) =>
                      s.1.increments) := hstep2
              calc
                (BGW.RandomMaps.shapeBridgeSignLaw R.q (shapeWeight_sum_pos R k)).toMeasure.map
                    (fun x : BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1) =>
                      x.1.val.tree.increments)
                    = ((BGW.RandomMaps.shapeBridgeSignLaw R.q (shapeWeight_sum_pos R k)).map
                        (fun x : BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1) =>
                          x.1.val.tree.increments)).toMeasure :=
                      PMF.toMeasure_map
                        (p := BGW.RandomMaps.shapeBridgeSignLaw R.q (shapeWeight_sum_pos R k))
                        (f := fun x : BGW.RandomMaps.OrientedLabelledMobileCell (R.N k + 1) (R.K k - 1) =>
                          x.1.val.tree.increments) Measurable.of_discrete
                _ = ((shapeLaw R k).map
                      (fun s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) =>
                        s.1.increments)).toMeasure := by rw [h1]
                _ = (shapeLaw R k).toMeasure.map
                      (fun s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) =>
                        s.1.increments) :=
                      (PMF.toMeasure_map
                        (p := shapeLaw R k)
                        (f := fun s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) =>
                          s.1.increments) Measurable.of_discrete).symm

private lemma mapLaw_dependsOnFaceDegrees (R : Cor31Regime) (k : ℕ) :
    DependsOnFaceDegrees (R.mapLaw k).toMeasure := by
  intro m m' h
  rw [mapLaw_toMeasure_singleton, mapLaw_toMeasure_singleton,
    bicondBoltzmannWeight_eq_of_faceDegrees_eq h]


private lemma K_pos (R : Cor31Regime) (k : ℕ) : 1 ≤ R.K k := by
  obtain ⟨M, hM⟩ := exists_bicondBoltzmannWeight_ne_zero R k
  have hKM : orientedVertexCount M = R.K k := by
    by_contra hne
    have hzero : bicondBoltzmannWeight R.q (R.K k) M = 0 := by
      rw [bicondBoltzmannWeight]
      exact ite_eq_right hne
    exact hM hzero
  calc
    1 ≤ orientedVertexCount M := PointedMap.one_le_vertexCount M
    _ = R.K k := hKM

private lemma Z_pos (R : Cor31Regime) : 0 < R.Z :=
  zero_lt_one.trans R.Z_gt_one

private lemma Z_ne_zero (R : Cor31Regime) : R.Z ≠ 0 := (Z_pos R).ne'

private noncomputable def stepDegreeWeight (R : Cor31Regime) (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (R.Z ^ ((d : ℤ) - 1)) *
    (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)

private lemma ofReal_list_prod {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) :
    ENNReal.ofReal l.prod = (l.map ENNReal.ofReal).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ha : 0 ≤ a := h a (by simp)
      have hl : ∀ x ∈ l, 0 ≤ x := fun x hx => h x (by simp [hx])
      rw [List.prod_cons, List.map_cons, List.prod_cons, ENNReal.ofReal_mul ha, ih hl]

private lemma list_prod_zpow {z : ℝ} (hz : z ≠ 0) (l : List ℤ) :
    (l.map (fun a => z ^ a)).prod = z ^ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.prod_cons, List.sum_cons, ih, zpow_add₀ hz]

private lemma nu_apply_eq_stepDegreeWeight (R : Cor31Regime) (d : ℕ) :
    (R.ν ((d : ℤ) - 1) : ℝ≥0∞) = stepDegreeWeight R d := by
  cases d with
  | zero =>
      have hval : (R.ν (-1) : ℝ≥0∞) = ENNReal.ofReal (R.Z⁻¹) := by
        rw [← R.mass_neg_one]
        exact (ENNReal.ofReal_toReal (R.ν.apply_ne_top (-1))).symm
      simpa [stepDegreeWeight, BGW.RandomMaps.mobileTheta_zero] using hval
  | succ k =>
      have hchoose : Nat.choose (2 * (k + 1) - 1) k =
          Nat.choose (2 * k + 1) (k + 1) := by
        have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [h1]
        exact (Nat.choose_symm_half k).symm
      have hval : (R.ν (k : ℤ) : ℝ≥0∞) =
          ENNReal.ofReal (R.Z ^ k * (Nat.choose (2 * k + 1) (k + 1) : ℝ) *
            (R.q (k + 1) : ℝ)) := by
        calc
          (R.ν (k : ℤ) : ℝ≥0∞) =
              ENNReal.ofReal (R.ν (k : ℤ)).toReal :=
            (ENNReal.ofReal_toReal (R.ν.apply_ne_top (k : ℤ))).symm
          _ = _ := by rw [R.mass_nonneg k]
      have harg : ((↑(k + 1) : ℤ) - 1) = (k : ℤ) := by omega
      have hmob : (BGW.RandomMaps.mobileTheta R.q (k + 1) : ℝ) =
          (Nat.choose (2 * k + 1) (k + 1) : ℝ) * (R.q (k + 1) : ℝ) := by
        rw [BGW.RandomMaps.mobileTheta_succ, hchoose]
        push_cast
        ring
      rw [harg, hval]
      unfold stepDegreeWeight
      rw [harg, zpow_natCast]
      rw [show (BGW.RandomMaps.mobileTheta R.q (k + 1) : ℝ≥0∞) =
          ENNReal.ofReal (BGW.RandomMaps.mobileTheta R.q (k + 1) : ℝ) by simp]
      rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt (Z_pos R)) k)]
      congr 1
      rw [hmob]
      ring

private lemma weight_stepDegreeWeight_eq (R : Cor31Regime) (T : BGW.PlaneTree) :
    BGW.PlaneTree.weight (fun d => stepDegreeWeight R d) T =
      ENNReal.ofReal R.Z⁻¹ *
        BGW.PlaneTree.weight
          (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)) T := by
  unfold BGW.PlaneTree.weight
  have hsplit : (T.degrees.map (fun d => stepDegreeWeight R d)).prod =
      (T.degrees.map (fun d : ℕ => ENNReal.ofReal (R.Z ^ ((d : ℤ) - 1)))).prod *
        (T.degrees.map (fun d : ℕ =>
          (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞))).prod := by
    have hmap : T.degrees.map (fun d => stepDegreeWeight R d) =
        T.degrees.map (fun d : ℕ => ENNReal.ofReal (R.Z ^ ((d : ℤ) - 1)) *
          (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)) := rfl
    rw [hmap, List.prod_map_mul]
  rw [hsplit]
  congr 1
  have hnonneg : ∀ x ∈ T.degrees.map (fun d : ℕ => R.Z ^ ((d : ℤ) - 1)), 0 ≤ x := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨d, _, rfl⟩ := hx
    exact le_of_lt (zpow_pos (Z_pos R) ((d : ℤ) - 1))
  have h1' : (T.degrees.map (fun d : ℕ => R.Z ^ ((d : ℤ) - 1))).map ENNReal.ofReal =
      T.degrees.map (fun d : ℕ => ENNReal.ofReal (R.Z ^ ((d : ℤ) - 1))) := by
    rw [List.map_map]
    rfl
  rw [← h1', ← ofReal_list_prod hnonneg]
  congr 1
  have h1 : (T.degrees.map (fun d : ℕ => R.Z ^ ((d : ℤ) - 1))).prod =
      ((T.degrees.map (fun d : ℕ => ((d : ℤ) - 1))).map (fun a : ℤ => R.Z ^ a)).prod := by
    rw [List.map_map]
    rfl
  rw [h1, list_prod_zpow (Z_ne_zero R)]
  have hsum : (T.degrees.map (fun d : ℕ => ((d : ℤ) - 1))).sum = -1 := by
    simpa [BGW.PlaneTree.increments] using BGW.PlaneTree.sum_increments T
  rw [hsum]
  simp

private lemma walkWeight_stepDegreeWeight_eq (R : Cor31Regime) (x : List ℤ)
    (hx : ∀ a ∈ x, -1 ≤ a) :
    BGW.walkWeight (fun d => stepDegreeWeight R d) x =
      ENNReal.ofReal (R.Z ^ x.sum) *
        BGW.walkWeight (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)) x := by
  unfold BGW.walkWeight
  have hterm : ∀ a ∈ x,
      stepDegreeWeight R ((a + 1).toNat) =
        ENNReal.ofReal (R.Z ^ a) *
          (BGW.RandomMaps.mobileTheta R.q ((a + 1).toNat) : ℝ≥0∞) := by
    intro a ha
    have ha' : -1 ≤ a := hx a ha
    have hto : ((a + 1).toNat : ℤ) - 1 = a := by
      have h0 : 0 ≤ a + 1 := by omega
      rw [Int.toNat_of_nonneg h0]
      omega
    unfold stepDegreeWeight
    rw [hto]
  have hmap : x.map (fun a => stepDegreeWeight R ((a + 1).toNat)) =
      x.map (fun a => ENNReal.ofReal (R.Z ^ a) *
        (BGW.RandomMaps.mobileTheta R.q ((a + 1).toNat) : ℝ≥0∞)) := by
    apply List.map_congr_left
    intro a ha
    exact hterm a ha
  rw [hmap, List.prod_map_mul]
  congr 1
  have hnonneg : ∀ y ∈ x.map (fun a : ℤ => R.Z ^ a), 0 ≤ y := by
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨a, _, rfl⟩ := hy
    exact le_of_lt (zpow_pos (Z_pos R) a)
  have h1 : (x.map (fun a : ℤ => R.Z ^ a)).map ENNReal.ofReal =
      x.map (fun a : ℤ => ENNReal.ofReal (R.Z ^ a)) := by
    rw [List.map_map]
    rfl
  rw [← h1, ← ofReal_list_prod hnonneg]
  congr 1
  rw [list_prod_zpow (Z_ne_zero R)]

private def stepsOfFinStep {N : ℕ} (w : Fin N → ℕ) : List ℤ :=
  List.ofFn fun i : Fin N => (w i : ℤ) - 1

private def treeDegWordStep {N : ℕ} (t : BGW.PlaneTree) (_hsize : t.size = N) : Fin N → ℕ :=
  fun i => treeWord t i

private lemma multiset_map_equiv_step {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℕ) :
    (Finset.univ.val.map (fun a => f (e a))) = Finset.univ.val.map f := by
  calc
    Finset.univ.val.map (fun a => f (e a)) =
        (Finset.univ.map e.toEmbedding).val.map f := by
      rw [Finset.map_val, Multiset.map_map]
      rfl
    _ = Finset.univ.val.map f := by rw [Finset.univ_map_equiv_to_embedding]

private lemma treeWord_eq_outdegree_step {t : BGW.PlaneTree} (i : Fin t.size) :
    treeWord t i = outdegree (t.dfsEquiv i) := by
  let j : ℕ := i.1
  have hj : j < t.degrees.length := by
    rw [BGW.PlaneTree.length_degrees]; exact i.2
  have hv : t.vertices[j]? = some (t.dfsEquiv i).1 := by
    simpa [j] using BGW.PlaneTree.getElem?_vertices_dfsEquiv t i
  have hd : t.degrees[j]? = some (t.degrees[j]'hj) := by
    rw [List.getElem?_eq_getElem hj]
  have h := congrArg (fun l : List (Option ℕ) => l[j]?)
    (BGW.PlaneTree.map_fringe?_vertices_rootDegree t)
  simp only [List.getElem?_map] at h
  rw [hv, hd] at h
  simp only [Option.map_some] at h
  rw [fringe_subtree] at h
  simp only [Option.map_some, Option.some.injEq] at h
  unfold treeWord
  rw [List.getD_eq_getElem _ _ (by exact hj)]
  rw [outdegree_eq_rootDegree (t.dfsEquiv i)]
  exact h.symm

private lemma multiset_treeWord_eq_outdegrees_step {N : ℕ} {t : BGW.PlaneTree}
    (hsize : t.size = N) :
    (Finset.univ.val.map (fun i : Fin N => treeWord t i)) =
      (Finset.univ.val.map (fun u : t.Vertex => outdegree u)) := by
  let e : Fin N ≃ t.Vertex := (finCongr hsize.symm).trans t.dfsEquiv
  rw [← multiset_map_equiv_step e (fun u : t.Vertex => outdegree u)]
  apply Multiset.map_congr rfl
  intro i _
  exact treeWord_eq_outdegree_step (finCongr hsize.symm i)

private lemma stepsOfFin_treeDegWord_step {N : ℕ} {t : BGW.PlaneTree} (hsize : t.size = N) :
    stepsOfFinStep (treeDegWordStep t hsize) = t.increments := by
  have hdeg : t.degrees = List.ofFn (treeDegWordStep t hsize) := by
    apply List.ext_getElem
    · simp [hsize]
    · intro i hi hi'
      have hi2 : i < t.degrees.length := by simpa [hsize] using hi'
      rw [List.getElem_ofFn]
      dsimp only [treeDegWordStep]
      unfold treeWord
      rw [List.getD_eq_getElem t.degrees 0 hi2]
  unfold stepsOfFinStep BGW.PlaneTree.increments
  rw [hdeg, List.map_ofFn]
  rfl

private lemma multiset_map_positive_step {α : Type*} [Fintype α] (f : α → ℕ) :
    (Finset.univ.val.map (fun u : {a : α // 0 < f a} => f u.1)) =
      (Finset.univ.val.map f).filter (fun d => 0 < d) := by
  classical
  change (Finset.univ.val.map (Subtype.restrict (fun a : α => 0 < f a) f)) =
    (Finset.univ.val.map f).filter (fun d => 0 < d)
  rw [Finset.univ_val_map_subtype_restrict f (fun a => 0 < f a)]
  have hval : (Finset.univ.filter fun a : α => 0 < f a).val =
      Finset.univ.val.filter (fun a : α => 0 < f a) :=
    Finset.filter_val (fun a : α => 0 < f a) Finset.univ
  rw [hval, Multiset.filter_map]
  congr 1

private def degreeMultisetStep {N : ℕ} (w : Fin N → ℕ) : Multiset ℕ :=
  ((Finset.univ.val.map w).filter (fun d => 0 < d)).map (fun d => 2 * d)

private lemma degreeMultiset_treeDegWord_step {N : ℕ} {t : BGW.PlaneTree}
    (hsize : t.size = N) :
    degreeMultisetStep (treeDegWordStep t hsize) =
      Finset.univ.val.map (fun u : BGW.RandomMaps.InternalVertex t => 2 * outdegree u.1) := by
  calc
    degreeMultisetStep (treeDegWordStep t hsize)
        = ((Finset.univ.val.map (fun u : t.Vertex => outdegree u)).filter
            (fun d => 0 < d)).map (fun d => 2 * d) := by
          unfold degreeMultisetStep
          rw [show (Finset.univ.val.map (treeDegWordStep t hsize)) =
              (Finset.univ.val.map (fun i : Fin N => treeWord t i)) from rfl,
            multiset_treeWord_eq_outdegrees_step hsize]
    _ = (Finset.univ.val.map (fun u : BGW.RandomMaps.InternalVertex t => outdegree u.1)).map
          (fun d => 2 * d) := by
          rw [← multiset_map_positive_step (fun u : t.Vertex => outdegree u)]
    _ = Finset.univ.val.map (fun u : BGW.RandomMaps.InternalVertex t => 2 * outdegree u.1) := by
          rw [Multiset.map_map]
          rfl

private lemma faceDegrees_bdgjsMap_step {N K : ℕ} (hN : 2 ≤ N)
    (T : BGW.RandomMaps.LabelledMobileCell N K) (ε : Bool) :
    faceDegrees (BGW.RandomMaps.bdgjsMap hN T ε).1 =
      degreeMultisetStep (treeDegWordStep T.1.tree T.2.1) := by
  classical
  let M := BGW.RandomMaps.bdgjsMap hN T ε
  obtain ⟨R, hR0⟩ := BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw_surjective M.1
  have hR : BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw R = M.1 := hR0
  obtain ⟨e, f, v, hsource, hdegree, rest⟩ :=
    BGW.RandomMaps.bdgjs_geometry hN T ε R hR
  have hfd : faceDegrees M.1 = rawFaceDegrees R := by
    rw [← hR0]
    simp [faceDegrees]
  have hraw : rawFaceDegrees R =
      Finset.univ.val.map (fun u : BGW.RandomMaps.InternalVertex T.1.tree => 2 * outdegree u.1) := by
    have hreindex : rawFaceDegrees R =
        Finset.univ.val.map (fun u : BGW.RandomMaps.InternalVertex T.1.tree => faceDegree (f u)) := by
      unfold rawFaceDegrees
      exact (multiset_map_equiv_step f
        (fun x : BGW.RandomMaps.OrbitClass (BGW.RandomMaps.facePerm R.rotation) =>
          BGW.RandomMaps.faceDegree x)).symm
    rw [hreindex]
    apply Multiset.map_congr rfl
    intro u _
    exact hdegree u
  have htree := degreeMultiset_treeDegWord_step T.2.1
  rw [hfd, hraw, ← htree]

private lemma faceDegrees_even_pos_step {n : ℕ} (hn : 1 ≤ n) (m : PointedMap n) {k : ℕ}
    (hk : k ∈ faceDegrees m) : Even k ∧ 0 < k := by
  classical
  let hN : 2 ≤ n + 1 := Nat.succ_le_succ hn
  let M := m.cell
  let T := BGW.RandomMaps.bdgjsTree hN M
  let ε := BGW.RandomMaps.bdgjsSign hN M
  have hMT : BGW.RandomMaps.bdgjsMap hN T ε = M :=
    BGW.RandomMaps.bdgjsMap_bdgjsTree hN M
  obtain ⟨R, hR0⟩ := BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw_surjective m
  have hR : BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw R =
      (BGW.RandomMaps.bdgjsMap hN T ε).1 := by
    rw [hR0]
    exact (congrArg Subtype.val hMT).symm
  obtain ⟨e, f, v, hsource, hdegree, rest⟩ :=
    BGW.RandomMaps.bdgjs_geometry hN T ε R hR
  have hfd : faceDegrees m = rawFaceDegrees R := by
    rw [← hR0]
    simp [faceDegrees]
  rw [hfd] at hk
  unfold rawFaceDegrees at hk
  rw [Multiset.mem_map] at hk
  obtain ⟨face, _, hface⟩ := hk
  obtain ⟨u, rfl⟩ := f.surjective face
  rw [← hface, hdegree u]
  exact ⟨even_two_mul _, by have := u.2; omega⟩

private def codingRowStep {n : ℕ} (m : PointedMap n) : Fin (n + 1) → ℕ :=
  fun i => ((codingSteps m).toList.getD (i : ℕ) 0 + 1).toNat

private lemma codingSteps_toList_length_step {n : ℕ} (m : PointedMap n) :
    (codingSteps m).toList.length = n + 1 := by
  rw [Multiset.length_toList]
  exact (codingSteps_spec_aux m).1

private lemma codingRow_multiset_step {n : ℕ} (m : PointedMap n) :
    (Finset.univ.val.map (codingRowStep m)) =
      (faceDegrees m).map (fun k => k / 2) +
        Multiset.replicate (n + 1 - (faceDegrees m).card) 0 := by
  have hlen : (codingSteps m).toList.length = n + 1 := codingSteps_toList_length_step m
  let l := (codingSteps m).toList
  have hl : ((l : List ℤ) : Multiset ℤ) = codingSteps m := Multiset.coe_toList _
  have hlist : List.ofFn (codingRowStep m) = l.map (fun z : ℤ => (z + 1).toNat) := by
    apply List.ext_getElem
    · simp [l, hlen]
    · intro i hi hi'
      have hi2 : i < l.length := by simpa [l, hlen] using hi'
      rw [List.getElem_ofFn]
      have hget : l.getD i 0 = l[i]'(by simpa [l, hlen] using hi2) :=
        List.getD_eq_getElem l 0 (by simpa [l, hlen] using hi2)
      have hrow : codingRowStep m ⟨i, by simpa [l, hlen] using hi2⟩ =
          ((l[i]'(by simpa [l, hlen] using hi2) + 1).toNat) := by
        change ((l.getD i 0 + 1).toNat) = ((l[i]'(by simpa [l, hlen] using hi2) + 1).toNat)
        rw [hget]
      rw [hrow]
      simp [List.getElem_map]
  have hmulti : (Finset.univ.val.map (codingRowStep m)) = List.ofFn (codingRowStep m) := by
    simp
  rw [hmulti, hlist]
  change ((l.map (fun z : ℤ => (z + 1).toNat) : List ℕ) : Multiset ℕ) = _
  calc
    ((l.map (fun z : ℤ => (z + 1).toNat) : List ℕ) : Multiset ℕ)
        = ((l : Multiset ℤ).map (fun z : ℤ => (z + 1).toNat)) := by
          simp [Multiset.map_coe]
    _ = ((codingSteps m).map (fun z : ℤ => (z + 1).toNat)) := by rw [hl]
    _ = (((faceDegrees m).map (fun k => ((k / 2 : ℕ) : ℤ) - 1) +
          Multiset.replicate (n + 1 - (faceDegrees m).card) (-1)).map
            (fun z : ℤ => (z + 1).toNat)) := rfl
    _ = ((faceDegrees m).map (fun k => k / 2) +
          Multiset.replicate (n + 1 - (faceDegrees m).card) 0) := by
          rw [Multiset.map_add, Multiset.map_map, Multiset.map_replicate]
          have hf : ((fun z : ℤ => (z + 1).toNat) ∘ fun k : ℕ => ((k / 2 : ℕ) : ℤ) - 1) =
              (fun k : ℕ => k / 2) := by
            funext k
            change ((((k / 2 : ℕ) : ℤ) - 1 + 1).toNat) = k / 2
            rw [sub_add_cancel, Int.toNat_natCast]
          rw [hf]
          norm_num

private lemma degreeMultiset_codingRow_step {n : ℕ} (hn : 1 ≤ n) (m : PointedMap n) :
    degreeMultisetStep (codingRowStep m) = faceDegrees m := by
  have hrow := codingRow_multiset_step m
  have hpos (k : ℕ) (hk : k ∈ faceDegrees m) : 0 < k := (faceDegrees_even_pos_step hn m hk).2
  have heven (k : ℕ) (hk : k ∈ faceDegrees m) : Even k := (faceDegrees_even_pos_step hn m hk).1
  unfold degreeMultisetStep
  have hrep : (Multiset.replicate (n + 1 - (faceDegrees m).card) (0 : ℕ)).filter
      (fun d => 0 < d) = 0 := by
    have : ∀ c : ℕ, (Multiset.replicate c (0 : ℕ)).filter (fun d => 0 < d) = 0 := by
      intro c
      induction c with
      | zero => simp
      | succ c ih =>
          rw [Multiset.replicate_succ, Multiset.filter_cons]
          simp [ih]
    exact this _
  rw [hrow, Multiset.filter_add, hrep, Multiset.map_add]
  have hfilt : ((faceDegrees m).map (fun k => k / 2)).filter (fun d => 0 < d) =
      (faceDegrees m).map (fun k => k / 2) := by
    apply Multiset.filter_eq_self.mpr
    intro d hd
    rw [Multiset.mem_map] at hd
    obtain ⟨k, hk, rfl⟩ := hd
    obtain ⟨a, rfl⟩ := heven k hk
    have ha : 0 < a := by have := hpos (a + a) hk; omega
    have hdiv : (a + a) / 2 = a := by
      have h2 : a + a = 2 * a := by omega
      rw [h2, Nat.mul_div_cancel_left a (by norm_num)]
    rw [hdiv]
    exact ha
  rw [hfilt]
  simp only [Multiset.map_map, Function.comp_def, Multiset.map_zero, add_zero]
  rw [← Multiset.map_id (faceDegrees m), Multiset.map_map]
  apply Multiset.map_congr rfl
  intro k hk
  obtain ⟨a, rfl⟩ := heven k hk
  have hdiv : (a + a) / 2 = a := by
    have h2 : a + a = 2 * a := by omega
    rw [h2, Nat.mul_div_cancel_left a (by norm_num)]
  change 2 * ((a + a) / 2) = a + a
  rw [hdiv]
  omega

private lemma card_fiber_eq_count_step {α : Type*} [Fintype α] (a : α → ℕ) (k : ℕ) :
    Fintype.card {i : α // a i = k} = Multiset.count k (Finset.univ.val.map a) := by
  classical
  rw [Fintype.card_subtype]
  have hval : (Finset.univ.filter fun i : α => a i = k).val =
      (Finset.univ.val).filter (fun i : α => a i = k) :=
    Finset.filter_val (fun i : α => a i = k) Finset.univ
  rw [← Finset.card_val, hval, Multiset.count_map]
  congr 1
  apply Multiset.filter_congr
  intro i _
  exact eq_comm

private lemma card_filter_positive_eq_step {N : ℕ} (u : Fin N → ℕ) :
    ((Finset.univ.val.map u).filter (fun d => 0 < d)).card =
      Fintype.card {i : Fin N // 0 < u i} := by
  rw [Multiset.filter_map (p := fun d => 0 < d) (f := u) (s := Finset.univ.val), Multiset.card_map]
  rw [Fintype.card_subtype]
  rfl

private lemma multiset_codingRow_eq_codingSteps_map {n : ℕ} (m : PointedMap n) :
    (Finset.univ.val.map (codingRowStep m)) =
      (codingSteps m).map (fun z : ℤ => (z + 1).toNat) := by
  rw [codingRow_multiset_step m]
  change _ = (((faceDegrees m).map (fun k => ((k / 2 : ℕ) : ℤ) - 1) +
          Multiset.replicate (n + 1 - (faceDegrees m).card) (-1)).map
            (fun z : ℤ => (z + 1).toNat))
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_replicate]
  congr 1
  · congr 1
    funext k
    change k / 2 = ((((k / 2 : ℕ) : ℤ) - 1 + 1).toNat)
    rw [sub_add_cancel, Int.toNat_natCast]

private lemma multiset_eq_of_degreeMultiset_eq_step {N : ℕ} {u v : Fin N → ℕ}
    (h : degreeMultisetStep u = degreeMultisetStep v) :
    (Finset.univ.val.map u) = (Finset.univ.val.map v) := by
  classical
  have hpos : (Finset.univ.val.map u).filter (fun d => 0 < d) =
      (Finset.univ.val.map v).filter (fun d => 0 < d) := by
    apply Multiset.map_injective (f := fun d : ℕ => 2 * d)
      (by intro a b hab; dsimp only at hab; omega)
    unfold degreeMultisetStep at h
    simpa [Multiset.map_map, Function.comp_def] using h
  apply Multiset.ext.mpr
  intro k
  by_cases hk : k = 0
  · subst hk
    have hzu : Multiset.count 0 (Finset.univ.val.map u) =
        N - ((Finset.univ.val.map u).filter (fun d => 0 < d)).card := by
      rw [← card_fiber_eq_count_step u 0, card_filter_positive_eq_step u]
      have hcompl := Fintype.card_subtype_compl (fun i : Fin N => 0 < u i)
      rw [Fintype.card_fin] at hcompl
      have heq : Fintype.card {i : Fin N // u i = 0} =
          Fintype.card {i : Fin N // ¬ 0 < u i} := by
        apply Fintype.card_congr
        exact Equiv.subtypeEquivRight (fun i => by omega)
      rw [heq, hcompl]
    have hzv : Multiset.count 0 (Finset.univ.val.map v) =
        N - ((Finset.univ.val.map v).filter (fun d => 0 < d)).card := by
      rw [← card_fiber_eq_count_step v 0, card_filter_positive_eq_step v]
      have hcompl := Fintype.card_subtype_compl (fun i : Fin N => 0 < v i)
      rw [Fintype.card_fin] at hcompl
      have heq : Fintype.card {i : Fin N // v i = 0} =
          Fintype.card {i : Fin N // ¬ 0 < v i} := by
        apply Fintype.card_congr
        exact Equiv.subtypeEquivRight (fun i => by omega)
      rw [heq, hcompl]
    rw [hzu, hzv, hpos]
  · have hposk : 0 < k := Nat.pos_of_ne_zero hk
    have hu : Multiset.count k (Finset.univ.val.map u) =
        Multiset.count k ((Finset.univ.val.map u).filter (fun d => 0 < d)) := by
      rw [Multiset.count_filter]
      simp [hposk]
    have hv : Multiset.count k (Finset.univ.val.map v) =
        Multiset.count k ((Finset.univ.val.map v).filter (fun d => 0 < d)) := by
      rw [Multiset.count_filter]
      simp [hposk]
    rw [hu, hv, hpos]



private lemma bridgeWords_of_perm {N : ℕ} {L l : List ℤ} (hL : L ∈ BGW.bridgeWords N)
    (h : l.Perm L) : l ∈ BGW.bridgeWords N := by
  refine ⟨h.length_eq.trans hL.1, ?_, h.sum_eq.trans hL.2.2⟩
  intro a ha
  exact hL.2.1 a (h.mem_iff.mp ha)

private lemma rotate_rotate_complement_word {α : Type*} (l : List α) {i : ℕ}
    (hi : i < l.length) :
    (l.rotate i).rotate ((l.length - i) % l.length) = l := by
  rw [List.rotate_rotate]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · rw [Nat.mod_eq_of_lt (by omega), show i + (l.length - i) = l.length by omega,
      List.rotate_length]

private lemma vervaatIndex_spec_word (x : List ℤ) (hx : 0 < x.length) :
    1 ≤ vervaatIndex x ∧ vervaatIndex x ≤ x.length ∧
      ∀ j, 1 ≤ j → j ≤ x.length → (x.take (vervaatIndex x)).sum ≤ (x.take j).sum := by
  classical
  apply Nat.sInf_mem (s := {i | 1 ≤ i ∧ i ≤ x.length ∧
    ∀ j, 1 ≤ j → j ≤ x.length → (x.take i).sum ≤ (x.take j).sum})
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 x.length)
    (fun j => (x.take j).sum) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hx⟩⟩
  exact ⟨i, (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2,
    fun j hj hj' => hmin j (Finset.mem_Icc.mpr ⟨hj, hj'⟩)⟩

private lemma vervaatIndex_treeExcursion_word {N : ℕ} {xs : List ℤ}
    (hN : 0 < N) (hlen : xs.length = N) (hexc : BGW.IsTreeExcursion xs) :
    vervaatIndex xs = N := by
  have hlenpos : 0 < xs.length := by rw [hlen]; exact hN
  obtain ⟨h1, hleN, hmin⟩ := vervaatIndex_spec_word xs hlenpos
  have htakeN : (xs.take N).sum = -1 := by
    rw [← hlen, List.take_length, hexc.2.1]
  have hle : (xs.take (vervaatIndex xs)).sum ≤ -1 := by
    simpa [htakeN] using hmin N (by omega) (by omega)
  by_contra hne
  have hlt : vervaatIndex xs < N := lt_of_le_of_ne (by simpa [hlen] using hleN) hne
  have hnonneg : 0 ≤ (xs.take (vervaatIndex xs)).sum := hexc.2.2 _ (by omega)
  omega

private lemma rotate_vervaat_eq_of_rotated_excursion {N : ℕ} (hN : 0 < N)
    {y : List ℤ} (hy : BGW.IsTreeExcursion y) (hy_len : y.length = N) (j : ℕ) :
    (y.rotate j).rotate (vervaatIndex (y.rotate j)) = y := by
  let x := y.rotate j
  have hx_bw : x ∈ BGW.bridgeWords N := by
    refine ⟨by simp [x, hy_len], ?_, ?_⟩
    · intro a ha
      exact hy.1 a (List.mem_rotate.mp ha)
    · rw [(List.rotate_perm y j).sum_eq]
      exact hy.2.1
  have hexc1 : BGW.IsTreeExcursion (x.rotate (vervaatIndex x)) :=
    BGW.Skorokhod.isTreeExcursion_rotate_vervaatIndex hx_bw
  let r := j % N
  have hr : r < N := Nat.mod_lt _ hN
  have hxr : x = y.rotate r := by
    dsimp only [x, r]
    rw [← List.rotate_mod y j, hy_len]
  let i := (N - r) % N
  have hi : i < N := Nat.mod_lt _ hN
  have hrot_i : x.rotate i = y := by
    rw [hxr]
    have hrlen : r < y.length := by rw [hy_len]; exact hr
    have hcompl := rotate_rotate_complement_word y hrlen
    rwa [hy_len] at hcompl
  have hexc2 : BGW.IsTreeExcursion (x.rotate i) := by rw [hrot_i]; exact hy
  have hrot_mod : x.rotate (vervaatIndex x % N) = x.rotate (vervaatIndex x) := by
    simpa [show x.length = N from by simp [x, hy_len]] using
      List.rotate_mod x (vervaatIndex x)
  have hmod : vervaatIndex x % N = i :=
    (BGW.exists_unique_rotate_isTreeExcursion hx_bw).unique
      ⟨Nat.mod_lt _ hN, by rw [hrot_mod]; exact hexc1⟩
      ⟨hi, hexc2⟩
  rw [← hrot_mod, hmod, hrot_i]

private noncomputable def treeOfExcursion {e : List ℤ} (he : BGW.IsTreeExcursion e) : BGW.PlaneTree :=
  ((BGW.PlaneTree.isTreeExcursion_iff_existsUnique e).mp he).choose

private lemma treeOfExcursion_increments {e : List ℤ} (he : BGW.IsTreeExcursion e) :
    (treeOfExcursion he).increments = e :=
  ((BGW.PlaneTree.isTreeExcursion_iff_existsUnique e).mp he).choose_spec.1

private lemma treeOfExcursion_size {e : List ℤ} (he : BGW.IsTreeExcursion e) {N : ℕ}
    (hlen : e.length = N) : (treeOfExcursion he).size = N := by
  rw [← BGW.PlaneTree.length_increments, treeOfExcursion_increments, hlen]

private noncomputable def excEquivTrees {N : ℕ} {L : List ℤ} (hLlen : L.length = N) :
    {e : List ℤ // e.Perm L ∧ BGW.IsTreeExcursion e} ≃
      {t : {t : BGW.PlaneTree // t.size = N} // t.1.increments.Perm L} where
  toFun e :=
    ⟨⟨treeOfExcursion e.2.2, treeOfExcursion_size e.2.2 (e.2.1.length_eq.trans hLlen)⟩,
      by rw [treeOfExcursion_increments]; exact e.2.1⟩
  invFun t := ⟨t.1.1.increments, t.2, BGW.PlaneTree.isTreeExcursion_increments t.1.1⟩
  left_inv e := by
    apply Subtype.ext
    exact treeOfExcursion_increments e.2.2
  right_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    apply BGW.PlaneTree.increments_injective
    exact treeOfExcursion_increments (BGW.PlaneTree.isTreeExcursion_increments t.1.1)

private lemma card_excursions_mul_N_eq_card_orbit {N : ℕ} (_hN : 0 < N)
    {L : List ℤ} (hL : L ∈ BGW.bridgeWords N) :
    Nat.card {e : List ℤ // e.Perm L ∧ BGW.IsTreeExcursion e} * N =
      Nat.card {l : List ℤ // l.Perm L} := by
  classical
  let Exc := {e : List ℤ // e.Perm L ∧ BGW.IsTreeExcursion e}
  let All := {l : List ℤ // l.Perm L}
  let Trees := {t : {t : BGW.PlaneTree // t.size = N} // t.1.increments.Perm L}
  let A := {q : {t : BGW.PlaneTree // t.size = N} × Fin N //
    q.1.1.increments.Perm L}
  let sh := BGW.PlaneTree.shiftEquiv N
  let e1 : A ≃ {b : BGW.bridgeWords N // b.1.Perm L} :=
    Equiv.subtypeEquiv sh (fun q => by
      constructor
      · intro h
        exact (List.rotate_perm q.1.1.increments q.2).trans h
      · intro h
        exact (List.rotate_perm q.1.1.increments q.2).symm.trans h)
  let e2 : {b : BGW.bridgeWords N // b.1.Perm L} ≃ All :=
    { toFun := fun b => ⟨b.1.1, b.2⟩
      invFun := fun l => ⟨⟨l.1, bridgeWords_of_perm hL l.2⟩, l.2⟩
      left_inv := fun b => by apply Subtype.ext; rfl
      right_inv := fun l => by apply Subtype.ext; rfl }
  have hA_all : Nat.card A = Nat.card All := Nat.card_congr (e1.trans e2)
  have hA_trees : Nat.card A = Nat.card (Trees × Fin N) :=
    Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun t : {t : BGW.PlaneTree // t.size = N} => t.1.increments.Perm L))
  have hTrees_exc : Nat.card Trees = Nat.card Exc :=
    Nat.card_congr (excEquivTrees (N := N) (L := L) hL.1).symm
  have hprod_eq : Nat.card (Exc × Fin N) = Nat.card (Trees × Fin N) := by
    rw [Nat.card_prod, Nat.card_prod, hTrees_exc]
  calc
    Nat.card Exc * N = Nat.card Exc * Nat.card (Fin N) := by simp
    _ = Nat.card (Exc × Fin N) := (Nat.card_prod Exc (Fin N)).symm
    _ = Nat.card (Trees × Fin N) := hprod_eq
    _ = Nat.card A := hA_trees.symm
    _ = Nat.card All := hA_all

private lemma list_prod_ne_top_step {l : List ℝ≥0∞} (h : ∀ a ∈ l, a ≠ ⊤) : l.prod ≠ ⊤ := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.prod_cons]
      exact ENNReal.mul_ne_top (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private lemma weight_theta_ne_top_step (R : Cor31Regime) (T : BGW.PlaneTree) :
    BGW.PlaneTree.weight
      (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)) T ≠ ⊤ := by
  unfold BGW.PlaneTree.weight
  apply list_prod_ne_top_step
  intro a ha
  rw [List.mem_map] at ha
  obtain ⟨d, _, rfl⟩ := ha
  exact ENNReal.coe_ne_top

private noncomputable def shapeTotalNN (R : Cor31Regime) (k : ℕ) : ℝ≥0 :=
  ∑ s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1),
    (s.1.weight (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞))).toNNReal

private lemma shapeTotalNN_pos (R : Cor31Regime) (k : ℕ) : 0 < shapeTotalNN R k :=
  shapeWeight_sum_pos R k

private lemma shapeLaw_apply_step (R : Cor31Regime) (k : ℕ)
    (s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1)) :
    (shapeLaw R k s : ℝ≥0∞) =
      ((s.1.weight (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞))).toNNReal :
          ℝ≥0∞) / (shapeTotalNN R k : ℝ≥0∞) := by
  rw [shapeLaw, weightedFinitePMFNNReal_apply_eq]
  congr 1
  unfold shapeTotalNN
  push_cast
  rfl

private lemma count_ofFn_eq_card_filter_step {N : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin N → α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter fun i => f i = a).card := by
  classical
  have hms : (List.ofFn f : Multiset α) = Finset.univ.val.map f := by simp
  rw [← Multiset.coe_count a (List.ofFn f), hms, Multiset.count_map]
  rw [← Finset.card_val, Finset.filter_val]
  congr 1
  apply Multiset.filter_congr
  intro i _
  exact eq_comm

private lemma finset_prod_zpow_sum_step {ι : Type*} (s : Finset ι) {z : ℝ} (hz : z ≠ 0)
    (e : ι → ℤ) :
    (∏ i ∈ s, z ^ e i) = z ^ ∑ i ∈ s, e i := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hz]

private lemma prod_stepDegreeWeight_eq (R : Cor31Regime) {N : ℕ} (ω : Fin N → ℕ) :
    (∏ i, stepDegreeWeight R (ω i)) =
      ENNReal.ofReal (R.Z ^ (∑ i, ((ω i : ℤ) - 1))) *
        (∏ i, (BGW.RandomMaps.mobileTheta R.q (ω i) : ℝ≥0∞)) := by
  unfold stepDegreeWeight
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← ENNReal.ofReal_prod_of_nonneg
    (f := fun i : Fin N => R.Z ^ ((ω i : ℤ) - 1))
    (fun i _ => le_of_lt (zpow_pos (Z_pos R) ((ω i : ℤ) - 1)))]
  congr 1
  exact finset_prod_zpow_sum_step Finset.univ (Z_ne_zero R) (fun i => (ω i : ℤ) - 1)

private def stepFunWord {N : ℕ} (ω : Fin N → ℕ) : Fin N → ℤ :=
  fun i => (ω i : ℤ) - 1

private lemma stepFunWord_injective {N : ℕ} : Function.Injective (stepFunWord (N := N)) := by
  intro ω ω' h
  funext i
  have hi := congrFun h i
  dsimp [stepFunWord] at hi
  omega

private lemma stepFunWord_mem_bicondBridgeEvent_iff {n K : ℕ} (ω : Fin (n + 1) → ℕ) :
    stepFunWord (N := n + 1) ω ∈ bicondBridgeEvent n K ↔
      (∑ i, ω i + 1 = n + 1) ∧ (List.ofFn ω).count 0 = K - 1 := by
  classical
  constructor
  · intro h
    rcases h with ⟨hsum, hcard⟩
    constructor
    · have hZ : (∑ i, (ω i : ℤ)) - ((n + 1 : ℕ) : ℤ) = -1 := by
        simpa [stepFunWord, Finset.sum_sub_distrib] using hsum
      have hZ' : ((∑ i, ω i : ℕ) : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sum]
        omega
      exact_mod_cast hZ'
    · have hcardE : (Finset.univ.filter fun i => (ω i : ℤ) - 1 = -1).card = K - 1 := by
        simpa [stepFunWord] using hcard
      have hswap : (Finset.univ.filter fun i => (ω i : ℤ) - 1 = -1) =
          (Finset.univ.filter fun i => ω i = 0) := by
        apply Finset.filter_congr
        intro i _
        constructor
        · intro h
          have h' : (ω i : ℤ) = 0 := by omega
          exact_mod_cast h'
        · intro h
          rw [h]
          norm_num
      rw [hswap] at hcardE
      rw [count_ofFn_eq_card_filter_step]
      exact hcardE
  · intro h
    rcases h with ⟨hsum, hcard⟩
    constructor
    · have hcast : ((∑ i, ω i : ℕ) : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hsum
      have hZ : (∑ i, (ω i : ℤ)) + 1 = ((n + 1 : ℕ) : ℤ) := by
        simpa [Nat.cast_sum] using hcast
      have hsub : (∑ i, ((ω i : ℤ) - 1)) = -1 := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        omega
      simpa [stepFunWord] using hsub
    · have hcard0 : (Finset.univ.filter fun i => ω i = 0).card = K - 1 := by
        rw [← count_ofFn_eq_card_filter_step ω 0]
        exact hcard
      have hswap : (Finset.univ.filter fun i => stepFunWord ω i = -1) =
          (Finset.univ.filter fun i => ω i = 0) := by
        apply Finset.filter_congr
        intro i _
        simp only [stepFunWord]
        constructor
        · intro h
          have h' : (ω i : ℤ) = 0 := by omega
          exact_mod_cast h'
        · intro h
          rw [h]
          norm_num
      rw [hswap]
      exact hcard0

private lemma sum_stepFunWord_of_mem_countBridges {N : ℕ} {ω : Fin N → ℕ}
    (hω : ω ∈ BGW.countBridges N) :
    (∑ i, ((ω i : ℤ) - 1)) = -1 := by
  unfold BGW.countBridges at hω
  have hcast : ((∑ i, ω i : ℕ) : ℤ) + 1 = (N : ℤ) := by exact_mod_cast hω
  have hZ : (∑ i, (ω i : ℤ)) + 1 = (N : ℤ) := by
    simpa [Nat.cast_sum] using hcast
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  omega

private lemma tsum_bicondBridge_eq_degree (R : Cor31Regime) (k : ℕ) :
    intIncrementLaw R.ν.toMeasure (R.N k + 1) (bicondBridgeEvent (R.N k) (R.K k)) =
      ∑' ω : Fin (R.N k + 1) → ℕ,
        Set.indicator (BGW.countBridges (R.N k + 1) ∩
          {ω | (List.ofFn ω).count 0 = R.K k - 1})
          (fun ω => ∏ i, stepDegreeWeight R (ω i)) ω := by
  classical
  let n := R.N k
  let K := R.K k
  let E := bicondBridgeEvent n K
  change intIncrementLaw R.ν.toMeasure (n + 1) E =
    ∑' ω : Fin (n + 1) → ℕ,
      Set.indicator (BGW.countBridges (n + 1) ∩
        {ω | (List.ofFn ω).count 0 = K - 1})
        (fun ω => ∏ i, stepDegreeWeight R (ω i)) ω
  have hmeas : MeasurableSet E := (Set.to_countable _).measurableSet
  have hsing : ∀ x : Fin (n + 1) → ℤ, intIncrementLaw R.ν.toMeasure (n + 1) {x} =
      ∏ i, R.ν (x i) := by
    intro x
    unfold intIncrementLaw
    rw [Measure.pi_singleton]
    apply Finset.prod_congr rfl
    intro i _
    exact PMF.toMeasure_apply_singleton (R.ν) (x i) (measurableSet_singleton _)
  rw [← Measure.tsum_indicator_apply_singleton
    (intIncrementLaw R.ν.toMeasure (n + 1)) E hmeas]
  have hsum_sing : (∑' x : Fin (n + 1) → ℤ, Set.indicator E
      (fun x => intIncrementLaw R.ν.toMeasure (n + 1) {x}) x) =
      ∑' x : Fin (n + 1) → ℤ, Set.indicator E (fun x => ∏ i, R.ν (x i)) x := by
    apply tsum_congr
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hsing x]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  rw [hsum_sing]
  let stepFun : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℤ) := stepFunWord
  have hsupp : Function.support
      (Set.indicator E (fun x : Fin (n + 1) → ℤ => ∏ i, R.ν (x i))) ⊆ Set.range stepFun := by
    intro x hx
    have hxE : x ∈ E := by
      by_contra hnot
      apply hx
      exact Set.indicator_of_notMem hnot _
    have hprod : ∏ i, R.ν (x i) ≠ 0 := by
      intro hp
      apply hx
      rw [Set.indicator_of_mem hxE, hp]
    have hge : ∀ i, -1 ≤ x i := by
      intro i
      by_contra hi
      have hlt : x i < -1 := by omega
      have hzero : R.ν (x i) = 0 := R.skipFree (x i) hlt
      have : ∏ j, R.ν (x j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hzero
      exact hprod this
    refine ⟨fun i => (x i + 1).toNat, ?_⟩
    funext i
    dsimp [stepFun, stepFunWord]
    have h0 : 0 ≤ x i + 1 := by have := hge i; omega
    rw [Int.toNat_of_nonneg h0]
    omega
  rw [← stepFunWord_injective.tsum_eq hsupp]
  apply tsum_congr
  intro ω
  by_cases hω : ω ∈ BGW.countBridges (n + 1) ∩ {ω | (List.ofFn ω).count 0 = K - 1}
  · have hmem := hω
    rcases hω with ⟨hcb, hcnt⟩
    have hE : stepFun ω ∈ E :=
      (stepFunWord_mem_bicondBridgeEvent_iff (n := n) (K := K) ω).mpr
        ⟨by unfold BGW.countBridges at hcb; exact hcb, hcnt⟩
    rw [Set.indicator_of_mem hE, Set.indicator_of_mem hmem]
    apply Finset.prod_congr rfl
    intro i _
    simpa [stepFun, stepFunWord] using nu_apply_eq_stepDegreeWeight R (ω i)
  · have hnotE : stepFun ω ∉ E := by
      intro hE
      obtain ⟨hsum, hcnt⟩ :=
        (stepFunWord_mem_bicondBridgeEvent_iff (n := n) (K := K) ω).mp hE
      exact hω ⟨show ω ∈ BGW.countBridges (n + 1) from hsum, hcnt⟩
    rw [Set.indicator_of_notMem hnotE, Set.indicator_of_notMem hω]

private lemma tsum_tree_weight_eq_shapeTotal (R : Cor31Regime) (k : ℕ) :
    (∑' t : {t : BGW.PlaneTree // t.size = R.N k + 1},
      BGW.PlaneTree.weight
        (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)) t.1 *
        (if t.1.degreeCount 0 = R.K k - 1 then 1 else 0))
      = (shapeTotalNN R k : ℝ≥0∞) := by
  classical
  let N := R.N k + 1
  let K1 := R.K k - 1
  let theta : ℕ → ℝ≥0∞ := fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)
  let S := {t : {t : BGW.PlaneTree // t.size = N} // t.1.degreeCount 0 = K1}
  let e : S ≃ BGW.RandomMaps.MobileShapeCell N K1 :=
    { toFun := fun t => ⟨t.1.1, t.1.2, t.2⟩
      invFun := fun s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩
      left_inv := fun t => by rcases t with ⟨⟨t, ht⟩, hK⟩; rfl
      right_inv := fun s => by rcases s with ⟨s, hs, hK⟩; rfl }
  have hind : (∑' t : {t : BGW.PlaneTree // t.size = N},
      BGW.PlaneTree.weight theta t.1 *
        (if t.1.degreeCount 0 = K1 then 1 else 0)) =
      ∑' t : S, BGW.PlaneTree.weight theta t.1.1 := by
    have hL : (∑' t : {t : BGW.PlaneTree // t.size = N},
        BGW.PlaneTree.weight theta t.1 *
          (if t.1.degreeCount 0 = K1 then 1 else 0)) =
        ∑' t : {t : BGW.PlaneTree // t.size = N},
          Set.indicator {t : {t : BGW.PlaneTree // t.size = N} | t.1.degreeCount 0 = K1}
            (fun t : {t : BGW.PlaneTree // t.size = N} => BGW.PlaneTree.weight theta t.1) t := by
      apply tsum_congr
      intro t
      by_cases ht : t.1.degreeCount 0 = K1 <;> simp [ht, Set.indicator, Set.mem_ofPred_eq]
    rw [hL]
    exact (tsum_subtype {t : {t : BGW.PlaneTree // t.size = N} | t.1.degreeCount 0 = K1}
      (fun t : {t : BGW.PlaneTree // t.size = N} => BGW.PlaneTree.weight theta t.1)).symm
  calc
    (∑' t : {t : BGW.PlaneTree // t.size = N},
        BGW.PlaneTree.weight theta t.1 *
          (if t.1.degreeCount 0 = K1 then 1 else 0))
        = ∑' t : S, BGW.PlaneTree.weight theta t.1.1 := hind
    _ = ∑' s : BGW.RandomMaps.MobileShapeCell N K1,
          BGW.PlaneTree.weight theta s.1 :=
          e.tsum_eq (fun s : BGW.RandomMaps.MobileShapeCell N K1 =>
            BGW.PlaneTree.weight theta s.1)
    _ = ∑ s : BGW.RandomMaps.MobileShapeCell N K1,
          BGW.PlaneTree.weight theta s.1 := by rw [tsum_fintype]
    _ = (shapeTotalNN R k : ℝ≥0∞) := by
          unfold shapeTotalNN
          rw [ENNReal.ofNNReal_finsetSum]
          apply Finset.sum_congr rfl
          intro s _
          exact (ENNReal.coe_toNNReal (weight_theta_ne_top_step R s.1)).symm

private lemma intIncrementLaw_bicond_eq (R : Cor31Regime) (k : ℕ) :
    intIncrementLaw R.ν.toMeasure (R.N k + 1) (bicondBridgeEvent (R.N k) (R.K k)) =
      (R.N k + 1 : ℝ≥0∞) * ENNReal.ofReal R.Z⁻¹ * (shapeTotalNN R k : ℝ≥0∞) := by
  classical
  let n := R.N k
  let N := n + 1
  let K1 := R.K k - 1
  let theta : ℕ → ℝ≥0∞ := fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)
  let event : Set (Fin N → ℕ) := BGW.countBridges N ∩ {ω | (List.ofFn ω).count 0 = K1}
  have h1 : intIncrementLaw R.ν.toMeasure N (bicondBridgeEvent n (R.K k)) =
      ∑' ω : Fin N → ℕ, Set.indicator event
        (fun ω => ∏ i, stepDegreeWeight R (ω i)) ω := by
    simpa [n, N, K1, event] using tsum_bicondBridge_eq_degree R k
  have hprod_on : ∀ ω : Fin N → ℕ, Set.indicator event
      (fun ω => ∏ i, stepDegreeWeight R (ω i)) ω =
      ENNReal.ofReal R.Z⁻¹ *
        Set.indicator event (fun ω => ∏ i, theta (ω i)) ω := by
    intro ω
    by_cases hω : ω ∈ event
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
      rw [prod_stepDegreeWeight_eq R ω]
      have hsum : (∑ i, ((ω i : ℤ) - 1)) = -1 :=
        sum_stepFunWord_of_mem_countBridges hω.1
      rw [hsum]
      simp [theta]
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
  have hKem := BGW.PlaneTree.natCast_mul_tsum_weight_degreeCounts theta N 1
    (fun _ => 0) (fun _ => K1)
  simp only [Fin.forall_fin_one] at hKem
  calc
    intIncrementLaw R.ν.toMeasure N (bicondBridgeEvent n (R.K k))
        = ∑' ω : Fin N → ℕ, Set.indicator event
            (fun ω => ∏ i, stepDegreeWeight R (ω i)) ω := h1
    _ = ∑' ω : Fin N → ℕ, ENNReal.ofReal R.Z⁻¹ *
          Set.indicator event (fun ω => ∏ i, theta (ω i)) ω := by
          apply tsum_congr; exact hprod_on
    _ = ENNReal.ofReal R.Z⁻¹ *
          ∑' ω : Fin N → ℕ, Set.indicator event (fun ω => ∏ i, theta (ω i)) ω := by
          rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal R.Z⁻¹ *
          ((N : ℝ≥0∞) * (∑' t : {t : BGW.PlaneTree // t.size = N},
            BGW.PlaneTree.weight theta t.1 *
              (if t.1.degreeCount 0 = K1 then 1 else 0))) := by
          rw [hKem]
    _ = ENNReal.ofReal R.Z⁻¹ *
          ((N : ℝ≥0∞) * (shapeTotalNN R k : ℝ≥0∞)) := by
          rw [tsum_tree_weight_eq_shapeTotal R k]
    _ = (R.N k + 1 : ℝ≥0∞) * ENNReal.ofReal R.Z⁻¹ * (shapeTotalNN R k : ℝ≥0∞) := by
          simp [n, N]
          rw [← mul_assoc, mul_comm (ENNReal.ofReal R.Z⁻¹)]

private lemma ofFn_getD_word {N : ℕ} (l : List ℤ) (hl : l.length = N) :
    List.ofFn (fun i : Fin N => l.getD i.1 0) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hi'
    simp only [List.getElem_ofFn]
    rw [List.getD_eq_getElem l 0 hi']

private lemma getD_ofFn_word {N : ℕ} (x : Fin N → ℤ) (i : Fin N) :
    (List.ofFn x).getD i.1 0 = x i := by
  have hi : i.1 < (List.ofFn x).length := by simp [i.2]
  rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]

private noncomputable instance cor31FintypePermList (L : List ℤ) :
    Fintype {l : List ℤ // l.Perm L} :=
  Fintype.ofEquiv {x : List ℤ // x ∈ L.permutations'} (Equiv.subtypeEquiv (Equiv.refl (List ℤ))
    (fun x => by simp [List.mem_permutations']))

private noncomputable def orbitSubtypeEquiv {N : ℕ} {L : List ℤ} (hL : L.length = N) :
    {x : Fin N → ℤ // (List.ofFn x).Perm L} ≃ {l : List ℤ // l.Perm L} where
  toFun x := ⟨List.ofFn x.1, x.2⟩
  invFun l := ⟨fun i : Fin N => l.1.getD i.1 0, by
    have hlen : l.1.length = N := l.2.length_eq.trans hL
    rw [ofFn_getD_word l.1 hlen]
    exact l.2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact getD_ofFn_word x.1 i
  right_inv l := by
    apply Subtype.ext
    exact ofFn_getD_word l.1 (l.2.length_eq.trans hL)

private lemma uniformPermMeasure_arrangedListWord_apply {N : ℕ} (_hN : 0 < N)
    {L : List ℤ} (hL : L.length = N) (x : Fin N → ℤ) :
    ((uniformPermMeasure N).map (arrangedListWord (N := N) L)) {x} =
      if (List.ofFn x).Perm L then
        (1 : ℝ≥0∞) / (Nat.card {l : List ℤ // l.Perm L} : ℝ≥0∞)
      else 0 := by
  classical
  have hProb : IsProbabilityMeasure (uniformPermMeasure N) := by
    unfold uniformPermMeasure
    exact isProbabilityMeasure_uniformOfFinset_univ
  let μ : Measure (Fin N → ℤ) := (uniformPermMeasure N).map (arrangedListWord (N := N) L)
  have hmeasfun : Measurable (arrangedListWord (N := N) L) := measurable_of_countable _
  let l0 : Fin N → ℤ := fun i => L.getD i.1 0
  have hl0 : List.ofFn l0 = L := ofFn_getD_word L hL
  have hsupp : ∀ p : Equiv.Perm (Fin N),
      (List.ofFn (arrangedListWord (N := N) L p)).Perm L := by
    intro p
    have hcomp : arrangedListWord (N := N) L p = fun i => l0 (p i) := by
      funext i
      rfl
    rw [hcomp]
    have hperm := Equiv.Perm.ofFn_comp_perm p l0
    simpa [Function.comp_def, hl0] using hperm
  have hnot_supp : ∀ y : Fin N → ℤ, ¬ (List.ofFn y).Perm L → μ {y} = 0 := by
    intro y hy
    dsimp only [μ]
    rw [Measure.map_apply hmeasfun (measurableSet_singleton y)]
    have hempty : (arrangedListWord (N := N) L) ⁻¹' {y} = ∅ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hy
      rw [← h]
      exact hsupp p
    rw [hempty, measure_empty]
  have hinv : ∀ g : Equiv.Perm (Fin N),
      μ.map (fun y : Fin N → ℤ => fun i => y (g i)) = μ := by
    intro g
    dsimp only [μ]
    rw [Measure.map_map (measurable_of_countable _) hmeasfun]
    have hcomp : (fun y : Fin N → ℤ => fun i => y (g i)) ∘ arrangedListWord (N := N) L =
        fun p : Equiv.Perm (Fin N) => arrangedListWord (N := N) L (g.trans p) := by
      funext p i
      rfl
    rw [hcomp]
    calc
      (uniformPermMeasure N).map (fun p => arrangedListWord (N := N) L (g.trans p))
          = ((uniformPermMeasure N).map (fun p : Equiv.Perm (Fin N) => g.trans p)).map
              (arrangedListWord (N := N) L) := by
            rw [Measure.map_map hmeasfun (measurable_of_countable _)]
            rfl
      _ = (uniformPermMeasure N).map (arrangedListWord (N := N) L) := by
            rw [uniformPermMeasure_map_trans g]
  have hmass_precomp : ∀ (y : Fin N → ℤ) (g : Equiv.Perm (Fin N)),
      μ {y} = μ {fun i => y (g.symm i)} := by
    intro y g
    have hpre : (fun z : Fin N → ℤ => fun i => z (g i)) ⁻¹' {y} =
        {fun i => y (g.symm i)} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
      constructor
      · intro h j
        simpa using h (g.symm j)
      · intro h i
        simpa using h (g i)
    have h := congrArg (fun ν : Measure (Fin N → ℤ) => ν {y}) (hinv g)
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y), hpre] at h
    exact h.symm
  have hexists_g : ∀ y : Fin N → ℤ, (List.ofFn y).Perm L →
      ∃ g : Equiv.Perm (Fin N), y = fun i => l0 (g i) := by
    intro y hy
    obtain ⟨sp, hsp⟩ := exists_perm_getD_eq_of_perm (l := List.ofFn y) (l' := L) hy
    let cv : Fin (List.ofFn y).length ≃ Fin N := finCongr (by simp)
    refine ⟨cv.symm.trans (sp.trans cv), ?_⟩
    funext j
    have hj : (cv.symm j).1 = j.1 := rfl
    have hspj := hsp (cv.symm j)
    have hleft : (cv (sp (cv.symm j))).1 = (sp (cv.symm j)).1 := rfl
    calc
      y j = (List.ofFn y).getD j.1 0 := (getD_ofFn_word y j).symm
      _ = (List.ofFn y).getD (cv.symm j).1 0 := by rw [hj]
      _ = L.getD (sp (cv.symm j)).1 0 := hspj.symm
      _ = l0 (cv (sp (cv.symm j))) := by
            dsimp [l0]
            rw [hleft]
  have hconst : ∀ y : Fin N → ℤ, (List.ofFn y).Perm L → μ {y} = μ {l0} := by
    intro y hy
    obtain ⟨g, hg⟩ := hexists_g y hy
    have h1 := hmass_precomp y g
    have hcomp : (fun i => y (g.symm i)) = l0 := by
      funext i
      have := congrFun hg (g.symm i)
      simpa using this
    rw [hcomp] at h1
    exact h1
  let flist : {l : List ℤ // l.Perm L} → (Fin N → ℤ) := fun l i => l.1.getD i.1 0
  have hflist_inj : Function.Injective flist := by
    intro a b hab
    apply Subtype.ext
    have ha : List.ofFn (flist a) = a.1 := ofFn_getD_word a.1 (a.2.length_eq.trans hL)
    have hb : List.ofFn (flist b) = b.1 := ofFn_getD_word b.1 (b.2.length_eq.trans hL)
    rw [← ha, ← hb, hab]
  let O : Finset (Fin N → ℤ) := Finset.univ.image flist
  have hmeasO : MeasurableSet (O : Set (Fin N → ℤ)) :=
    (Set.to_countable (O : Set (Fin N → ℤ))).measurableSet
  have hO : μ (O : Set (Fin N → ℤ)) = 1 := by
    dsimp only [μ]
    rw [Measure.map_apply hmeasfun hmeasO]
    have hpre : (arrangedListWord (N := N) L) ⁻¹' (O : Set (Fin N → ℤ)) = Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      apply Finset.mem_image.mpr
      refine ⟨⟨List.ofFn (arrangedListWord (N := N) L p), hsupp p⟩, Finset.mem_univ _, ?_⟩
      funext i
      exact getD_ofFn_word (arrangedListWord (N := N) L p) i
    rw [hpre, measure_univ]
  have hsum : ∑ y ∈ O, μ {y} = 1 := by
    rw [sum_measure_singleton, hO]
  have hsum_const : ∑ y ∈ O, μ {y} = (O.card : ℝ≥0∞) * μ {l0} := by
    have hcongr : ∑ y ∈ O, μ {y} = ∑ y ∈ O, μ {l0} := by
      apply Finset.sum_congr rfl
      intro y hy
      obtain ⟨l, _, hly⟩ := Finset.mem_image.mp hy
      subst hly
      have hperm : (List.ofFn (flist l)).Perm L := by
        rw [ofFn_getD_word l.1 (l.2.length_eq.trans hL)]
        exact l.2
      exact hconst (flist l) hperm
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcardO : O.card = Nat.card {l : List ℤ // l.Perm L} := by
    dsimp only [O]
    rw [Finset.card_image_of_injective _ hflist_inj, Finset.card_univ]
    rw [← Nat.card_eq_fintype_card]
  have hmul : (Nat.card {l : List ℤ // l.Perm L} : ℝ≥0∞) * μ {l0} = 1 := by
    rw [← hcardO]
    simpa [hsum_const] using hsum
  have hcard_ne0 : (Nat.card {l : List ℤ // l.Perm L} : ℝ≥0∞) ≠ 0 := by
    have hNonempty : Nonempty {l : List ℤ // l.Perm L} := ⟨⟨L, List.Perm.refl L⟩⟩
    have hpos : 0 < Nat.card {l : List ℤ // l.Perm L} := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    exact_mod_cast hpos.ne'
  have hcard_ne_top : (Nat.card {l : List ℤ // l.Perm L} : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have hl0_mass : μ {l0} = (1 : ℝ≥0∞) / (Nat.card {l : List ℤ // l.Perm L} : ℝ≥0∞) := by
    calc
      μ {l0} = 1 * μ {l0} := (one_mul _).symm
      _ = ((Nat.card {l : List ℤ // l.Perm L} : ℝ≥0∞)⁻¹ *
            (Nat.card {l : List ℤ // l.Perm L} : ℝ≥0∞)) * μ {l0} := by
            rw [ENNReal.inv_mul_cancel hcard_ne0 hcard_ne_top]
      _ = (Nat.card {l : List ℤ // l.Perm L} : ℝ≥0∞)⁻¹ *
            ((Nat.card {l : List ℤ // l.Perm L} : ℝ≥0∞) * μ {l0}) := by
            rw [mul_assoc]
      _ = (Nat.card {l : List ℤ // l.Perm L} : ℝ≥0∞)⁻¹ * 1 := by rw [hmul]
      _ = (1 : ℝ≥0∞) / (Nat.card {l : List ℤ // l.Perm L} : ℝ≥0∞) := by
            rw [ENNReal.div_eq_inv_mul]
  by_cases hx : (List.ofFn x).Perm L
  · rw [ite_eq_left hx, hconst x hx, hl0_mass]
  · rw [ite_eq_right hx]
    exact hnot_supp x hx

private lemma degreeMultisetStep_finCongr {N : ℕ} (hN : 2 ≤ N)
    {u : Fin (N - 1 + 1) → ℕ} :
    degreeMultisetStep (fun i : Fin N => u ((finCongr (by omega : N - 1 + 1 = N)).symm i)) =
      degreeMultisetStep u := by
  unfold degreeMultisetStep
  have hm := multiset_map_equiv_step (finCongr (by omega : N - 1 + 1 = N)).symm u
  rw [hm]

private lemma codingSteps_eq_increments_multiset {N K : ℕ} (hN : 2 ≤ N)
    (M : BGW.RandomMaps.OrientedPointedMapCell N K) :
    codingSteps (show PointedMap (N - 1) from M.1) =
      ((BGW.RandomMaps.bdgjsTree hN M).1.tree.increments : Multiset ℤ) := by
  classical
  let m : PointedMap (N - 1) := show PointedMap (N - 1) from M.1
  let T := BGW.RandomMaps.bdgjsTree hN M
  let ε := BGW.RandomMaps.bdgjsSign hN M
  have hmap : BGW.RandomMaps.bdgjsMap hN T ε = M :=
    BGW.RandomMaps.bdgjsMap_bdgjsTree hN M
  let w := treeDegWordStep T.1.tree T.2.1
  have hfd_eq : faceDegrees m = degreeMultisetStep w := by
    have h := faceDegrees_bdgjsMap_step hN T ε
    rwa [hmap] at h
  let w' : Fin N → ℕ := fun i => codingRowStep m ((finCongr (by omega : N - 1 + 1 = N)).symm i)
  have hw'_deg : degreeMultisetStep w' = degreeMultisetStep (codingRowStep m) :=
    degreeMultisetStep_finCongr hN (u := codingRowStep m)
  have hdeg_eq : degreeMultisetStep w = degreeMultisetStep w' := by
    rw [hw'_deg, ← hfd_eq]
    exact (degreeMultiset_codingRow_step (by omega : 1 ≤ N - 1) m).symm
  have hmult := multiset_eq_of_degreeMultiset_eq_step hdeg_eq
  have hw'_map : (Finset.univ.val.map w') = (Finset.univ.val.map (codingRowStep m)) := by
    dsimp only [w']
    exact multiset_map_equiv_step (finCongr (by omega : N - 1 + 1 = N)).symm (codingRowStep m)
  have hmult2 : (Finset.univ.val.map w) = (Finset.univ.val.map (codingRowStep m)) := by
    rw [hmult, hw'_map]
  have hmap2 := congrArg (Multiset.map (fun d : ℕ => (d : ℤ) - 1)) hmult2
  have hL : (Finset.univ.val.map w).map (fun d : ℕ => (d : ℤ) - 1) =
      (T.1.tree.increments : Multiset ℤ) := by
    calc
      (Finset.univ.val.map w).map (fun d : ℕ => (d : ℤ) - 1)
          = ((List.ofFn w).map (fun d : ℕ => (d : ℤ) - 1) : Multiset ℤ) := by simp
      _ = (List.ofFn (fun i : Fin N => (w i : ℤ) - 1) : Multiset ℤ) := by
            rw [List.map_ofFn]
            rfl
      _ = ((stepsOfFinStep w : List ℤ) : Multiset ℤ) := rfl
      _ = (T.1.tree.increments : Multiset ℤ) := by rw [stepsOfFin_treeDegWord_step T.2.1]
  have hR : (Finset.univ.val.map (codingRowStep m)).map (fun d : ℕ => (d : ℤ) - 1) =
      codingSteps m := by
    rw [multiset_codingRow_eq_codingSteps_map m]
    have h1 : ((codingSteps m).map (fun z : ℤ => (z + 1).toNat)).map
          (fun d : ℕ => (d : ℤ) - 1) = (codingSteps m).map (fun z : ℤ => z) := by
      rw [Multiset.map_map]
      apply Multiset.map_congr rfl
      intro z hz
      have hz' : -1 ≤ z := (codingSteps_spec_aux m).2.2 z hz
      have h0 : (0 : ℤ) ≤ z + 1 := by omega
      change ((((z + 1).toNat : ℤ) - 1)) = z
      rw [Int.toNat_of_nonneg h0]
      omega
    simpa using h1
  rw [hL, hR] at hmap2
  exact hmap2.symm


private lemma codingSteps_eq_treeCode_increments {n : ℕ} (hn : 1 ≤ n) (M : PointedMap n) :
    codingSteps M = (M.treeCode.tree.tree.increments : Multiset ℤ) := by
  classical
  let hN : 2 ≤ n + 1 := Nat.succ_le_succ hn
  have h := codingSteps_eq_increments_multiset hN M.cell
  change codingSteps M = ((BGW.RandomMaps.bdgjsTree hN M.cell).1.tree.increments : Multiset ℤ)
  exact h

private lemma measure_eq_sum_singleton_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) :
    μ = Measure.sum (fun a : α => μ {a} • Measure.dirac a) := by
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.sum_apply _ MeasurableSet.of_discrete]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [tsum_fintype, Finset.sum_eq_single x]
  · rw [Measure.dirac_apply' x MeasurableSet.of_discrete]
    simp
  · intro a _ ha
    rw [Measure.dirac_apply' a MeasurableSet.of_discrete]
    simp [ha.symm]
  · intro hx
    exact (hx (Finset.mem_univ _)).elim

private lemma pmf_toMeasure_eq_sum_dirac {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) :
    p.toMeasure = Measure.sum (fun a : α => p a • Measure.dirac a) := by
  apply Measure.ext_of_singleton
  intro x
  rw [PMF.toMeasure_apply_singleton p x MeasurableSet.of_discrete,
    Measure.sum_apply _ MeasurableSet.of_discrete]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [tsum_fintype, Finset.sum_eq_single x]
  · rw [Measure.dirac_apply' x MeasurableSet.of_discrete]
    simp
  · intro a _ ha
    rw [Measure.dirac_apply' a MeasurableSet.of_discrete]
    simp [ha.symm]
  · intro hx
    exact (hx (Finset.mem_univ _)).elim

private lemma measure_prod_map_sum {α β γ : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [SFinite ν] (F : α × β → γ) (hF : Measurable F) :
    (μ.prod ν).map F = Measure.sum (fun a : α => μ {a} • ν.map (fun b => F (a, b))) := by
  classical
  calc
    (μ.prod ν).map F
        = ((Measure.sum (fun a : α => μ {a} • Measure.dirac a)).prod ν).map F := by
            conv_lhs => rw [measure_eq_sum_singleton_fintype μ]
    _ = (Measure.sum (fun a : α => (μ {a} • Measure.dirac a).prod ν)).map F := by
            rw [Measure.prod_sum_left]
    _ = Measure.sum (fun a : α => ((μ {a} • Measure.dirac a).prod ν).map F) := by
            rw [Measure.map_sum hF.aemeasurable]
    _ = Measure.sum (fun a : α => μ {a} • ν.map (fun b => F (a, b))) := by
            apply congrArg Measure.sum
            funext a
            rw [Measure.prod_smul_left, Measure.dirac_prod]
            rw [Measure.map_smul _ hF.aemeasurable]
            congr 1
            rw [Measure.map_map hF (measurable_prodMk_left (x := a))]
            rfl

private lemma intIncrementLaw_bicond_ne_zero (R : Cor31Regime) (k : ℕ) :
    intIncrementLaw R.ν.toMeasure (R.N k + 1) (bicondBridgeEvent (R.N k) (R.K k)) ≠ 0 := by
  rw [intIncrementLaw_bicond_eq]
  have hN : (R.N k + 1 : ℝ≥0∞) ≠ 0 := by
    have : R.N k + 1 ≠ 0 := by omega
    exact_mod_cast this
  have hZ : ENNReal.ofReal R.Z⁻¹ ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    exact inv_pos.mpr (Z_pos R)
  have hS : (shapeTotalNN R k : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (shapeTotalNN_pos R k).ne'
  exact mul_ne_zero (mul_ne_zero hN hZ) hS

private lemma bicondBridgeWordLaw_apply (R : Cor31Regime) (k : ℕ)
    (x : Fin (R.N k + 1) → ℤ) :
    bicondBridgeWordLaw R.ν (R.N k) (R.K k) {x} =
      if x ∈ bicondBridgeEvent (R.N k) (R.K k) then
        (∏ i, R.ν (x i)) /
          ((R.N k + 1 : ℝ≥0∞) * ENNReal.ofReal R.Z⁻¹ * (shapeTotalNN R k : ℝ≥0∞))
      else 0 := by
  classical
  let E := bicondBridgeEvent (R.N k) (R.K k)
  have hmeas : MeasurableSet E := (Set.to_countable _).measurableSet
  have hsing : intIncrementLaw R.ν.toMeasure (R.N k + 1) {x} = ∏ i, R.ν (x i) := by
    unfold intIncrementLaw
    rw [Measure.pi_singleton]
    apply Finset.prod_congr rfl
    intro i _
    exact PMF.toMeasure_apply_singleton (R.ν) (x i) (measurableSet_singleton _)
  unfold bicondBridgeWordLaw
  change ProbabilityTheory.cond (intIncrementLaw R.ν.toMeasure (R.N k + 1)) E {x} = _
  rw [ProbabilityTheory.cond_apply hmeas]
  change ((intIncrementLaw R.ν.toMeasure (R.N k + 1)) E)⁻¹ *
      (intIncrementLaw R.ν.toMeasure (R.N k + 1)) (E ∩ {x}) =
    if x ∈ E then
      (∏ i, R.ν (x i)) /
        ((R.N k + 1 : ℝ≥0∞) * ENNReal.ofReal R.Z⁻¹ * (shapeTotalNN R k : ℝ≥0∞))
    else 0
  by_cases hx : x ∈ E
  · have hinter : E ∩ ({x} : Set (Fin (R.N k + 1) → ℤ)) = {x} := by
      ext y
      simp [hx]
    rw [hinter, hsing, intIncrementLaw_bicond_eq, ite_eq_left hx]
    rw [ENNReal.div_eq_inv_mul]
  · have hinter : E ∩ ({x} : Set (Fin (R.N k + 1) → ℤ)) = ∅ := by
      ext y
      simp [hx]
    rw [hinter, measure_empty, ite_eq_right hx]
    simp

private lemma mapBridgeWordLaw_eq_prod_perm {n : ℕ} (hn : 1 ≤ n) (μ : Measure (PointedMap n)) :
    mapBridgeWordLaw (n := n) μ =
      ((μ.map (fun M : PointedMap n => M.treeCode.tree.tree.increments)).prod
        (uniformPermMeasure (n + 1))).map
        (fun wp : List ℤ × Equiv.Perm (Fin (n + 1)) =>
          arrangedListWord (N := n + 1) wp.1 wp.2) := by
  classical
  let N := n + 1
  let P := uniformPermMeasure N
  have hP : IsProbabilityMeasure P := by
    unfold P uniformPermMeasure
    exact isProbabilityMeasure_uniformOfFinset_univ
  let inc : PointedMap n → List ℤ := fun M => M.treeCode.tree.tree.increments
  let F : PointedMap n × Equiv.Perm (Fin N) → (Fin N → ℤ) := fun q => arrangedSteps q.1 q.2
  let G : PointedMap n × Equiv.Perm (Fin N) → (Fin N → ℤ) :=
    fun q => arrangedListWord (N := N) (inc q.1) q.2
  let H : List ℤ × Equiv.Perm (Fin N) → (Fin N → ℤ) :=
    fun wp => arrangedListWord (N := N) wp.1 wp.2
  have hFmeas : Measurable F := measurable_of_countable _
  have hGmeas : Measurable G := measurable_of_countable _
  have hHmeas : Measurable H := measurable_of_countable _
  have hL : mapBridgeWordLaw (n := n) μ = (μ.prod P).map F := rfl
  have hR : ((μ.map inc).prod P).map H = (μ.prod P).map G := by
    have hInc : Measurable inc := Measurable.of_discrete
    have hProdMap : Prod.map inc id =
        (fun q : PointedMap n × Equiv.Perm (Fin N) => (inc q.1, q.2)) := by
      funext q
      rfl
    have hprod : (μ.map inc).prod P =
        (μ.prod P).map
          (fun q : PointedMap n × Equiv.Perm (Fin N) => (inc q.1, q.2)) := by
      have h := Measure.map_prod_map μ P hInc measurable_id
      simpa [Measure.map_id, hProdMap] using h
    rw [hprod, Measure.map_map hHmeas (measurable_of_countable _)]
    rfl
  rw [hL]
  change (μ.prod P).map F = ((μ.map inc).prod P).map H
  rw [hR]
  rw [measure_prod_map_sum μ P F hFmeas, measure_prod_map_sum μ P G hGmeas]
  apply congrArg Measure.sum
  funext M
  congr 1
  let hN2 : 2 ≤ n + 1 := Nat.succ_le_succ hn
  have hlen : (M.treeCode.tree.tree.increments).length = N := by
    rw [BGW.PlaneTree.length_increments]
    change ((BGW.RandomMaps.bdgjsTree hN2 M.cell).1.tree).size = n + 1
    exact (BGW.RandomMaps.bdgjsTree hN2 M.cell).2.1
  have hlen' : ((codingSteps M).toList).length = N := by
    rw [codingSteps_toList_length_step M]
  have hperm : (M.treeCode.tree.tree.increments).Perm (codingSteps M).toList := by
    apply Multiset.coe_eq_coe.mp
    rw [Multiset.coe_toList]
    exact (codingSteps_eq_treeCode_increments hn M).symm
  have hlaw := permWordLaw_eq_of_perm (N := N)
    (l := M.treeCode.tree.tree.increments) (l' := (codingSteps M).toList) hlen hlen' hperm
  have heqFun : (fun b : Equiv.Perm (Fin N) => arrangedSteps M b) =
      arrangedListWord (N := N) (codingSteps M).toList := by
    funext b i
    rfl
  rw [heqFun]
  simpa [G, inc, P] using hlaw

private lemma mapBridgeWordLaw_eq_shape_perm (R : Cor31Regime) (k : ℕ) :
    mapBridgeWordLaw (n := R.N k) (R.mapLaw k).toMeasure =
      ((shapeLaw R k).toMeasure.prod (uniformPermMeasure (R.N k + 1))).map
        (fun sp : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) ×
            Equiv.Perm (Fin (R.N k + 1)) =>
          arrangedListWord (N := R.N k + 1) sp.1.1.increments sp.2) := by
  classical
  have hn : 1 ≤ R.N k := by have := R.edges_pos k; omega
  let P := uniformPermMeasure (R.N k + 1)
  have hP : IsProbabilityMeasure P := by
    unfold P uniformPermMeasure
    exact isProbabilityMeasure_uniformOfFinset_univ
  calc
    mapBridgeWordLaw (n := R.N k) (R.mapLaw k).toMeasure
        = (((R.mapLaw k).toMeasure.map (fun M : PointedMap (R.N k) =>
              M.treeCode.tree.tree.increments)).prod P).map
            (fun wp : List ℤ × Equiv.Perm (Fin (R.N k + 1)) =>
              arrangedListWord (N := R.N k + 1) wp.1 wp.2) :=
          mapBridgeWordLaw_eq_prod_perm hn (R.mapLaw k).toMeasure
    _ = ((((shapeLaw R k).toMeasure.map (fun s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) =>
              s.1.increments)).prod P).map
            (fun wp : List ℤ × Equiv.Perm (Fin (R.N k + 1)) =>
              arrangedListWord (N := R.N k + 1) wp.1 wp.2)) := by
          rw [mapLaw_increments_eq_shapeLaw R k]
    _ = ((shapeLaw R k).toMeasure.prod P).map
          (fun sp : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) ×
              Equiv.Perm (Fin (R.N k + 1)) =>
            arrangedListWord (N := R.N k + 1) sp.1.1.increments sp.2) := by
          let g : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) → List ℤ :=
            fun s => s.1.increments
          have hg : Measurable g := Measurable.of_discrete
          have hProdMap : Prod.map g id =
              (fun sp : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) ×
                  Equiv.Perm (Fin (R.N k + 1)) =>
                (sp.1.1.increments, sp.2)) := by
            funext sp
            rfl
          have h1 : (((shapeLaw R k).toMeasure.map g).prod P) =
              ((shapeLaw R k).toMeasure.prod P).map
                (fun sp : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) ×
                    Equiv.Perm (Fin (R.N k + 1)) =>
                  (sp.1.1.increments, sp.2)) := by
            have h := Measure.map_prod_map ((shapeLaw R k).toMeasure) P hg measurable_id
            simpa [Measure.map_id, g, hProdMap] using h
          rw [h1, Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete)]
          rfl

private lemma mapBridgeWordLaw_apply (R : Cor31Regime) (k : ℕ)
    (x : Fin (R.N k + 1) → ℤ) :
    mapBridgeWordLaw (n := R.N k) (R.mapLaw k).toMeasure {x} =
      ∑ s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1),
        (shapeLaw R k s : ℝ≥0∞) *
          ((uniformPermMeasure (R.N k + 1)).map
            (arrangedListWord (N := R.N k + 1) s.1.increments)) {x} := by
  classical
  let P := uniformPermMeasure (R.N k + 1)
  have hP : IsProbabilityMeasure P := by
    unfold P uniformPermMeasure
    exact isProbabilityMeasure_uniformOfFinset_univ
  let H : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) ×
      Equiv.Perm (Fin (R.N k + 1)) → (Fin (R.N k + 1) → ℤ) :=
    fun sp => arrangedListWord (N := R.N k + 1) sp.1.1.increments sp.2
  have hHmeas : Measurable H := measurable_of_countable _
  rw [mapBridgeWordLaw_eq_shape_perm R k]
  change (((shapeLaw R k).toMeasure.prod P).map H) {x} = _
  rw [measure_prod_map_sum ((shapeLaw R k).toMeasure) P H hHmeas]
  rw [Measure.sum_apply _ (measurableSet_singleton x), tsum_fintype]
  apply Finset.sum_congr rfl
  intro s _
  rw [PMF.toMeasure_apply_singleton (shapeLaw R k) s MeasurableSet.of_discrete]
  simp [H, P, smul_eq_mul]

private lemma shapeLaw_increments_apply_of_shape (R : Cor31Regime) (k : ℕ)
    (T : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1)) :
    (((shapeLaw R k).toMeasure.map (fun s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) =>
        s.1.increments)) {T.1.increments}) =
      ((T.1.weight (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞))).toNNReal : ℝ≥0∞) /
        (shapeTotalNN R k : ℝ≥0∞) := by
  classical
  let f : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) → List ℤ :=
    fun s => s.1.increments
  have hmap : ((shapeLaw R k).toMeasure.map f) = ((shapeLaw R k).map f).toMeasure :=
    PMF.toMeasure_map (shapeLaw R k) (f := f) Measurable.of_discrete
  rw [hmap, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
    PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single T]
  · simpa [f] using shapeLaw_apply_step R k T
  · intro T' _ hT'
    have hne : f T' ≠ f T := by
      intro h
      apply hT'
      apply Subtype.ext
      apply BGW.PlaneTree.increments_injective
      exact h
    simp [f, Ne.symm hne]
  · intro hT
    exact (hT (Finset.mem_univ _)).elim

private lemma shapeLaw_increments_apply_of_not_mem (R : Cor31Regime) (k : ℕ) {l : List ℤ}
    (hl : ¬ ∃ T : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1),
      T.1.increments = l) :
    (((shapeLaw R k).toMeasure.map (fun s : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) =>
        s.1.increments)) {l}) = 0 := by
  classical
  let f : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) → List ℤ :=
    fun s => s.1.increments
  have hmap : ((shapeLaw R k).toMeasure.map f) = ((shapeLaw R k).map f).toMeasure :=
    PMF.toMeasure_map (shapeLaw R k) (f := f) Measurable.of_discrete
  rw [hmap, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
    PMF.map_apply, tsum_fintype]
  apply Finset.sum_eq_zero
  intro T _
  have hne : f T ≠ l := by
    intro h
    exact hl ⟨T, h⟩
  simp [f, Ne.symm hne]


private noncomputable def rotFun {N : ℕ} (x : Fin N → ℤ) : List ℤ :=
  let w := List.ofFn x
  w.rotate (vervaatIndex w)

private lemma mod_sub_eq_mod_sub_iff {N a b : ℕ} (ha : a < N) (hb : b < N)
    (h : (N - a) % N = (N - b) % N) : a = b := by
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · omega
  · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

private noncomputable def wordProd (R : Cor31Regime) (l : List ℤ) : ℝ≥0∞ :=
  (l.map R.ν).prod

private lemma prod_nu_ofFn_eq_wordProd (R : Cor31Regime) {N : ℕ} (x : Fin N → ℤ) :
    (∏ i, R.ν (x i)) = wordProd R (List.ofFn x) := by
  unfold wordProd
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

private lemma wordProd_eq_of_tree_excursion (R : Cor31Regime) {y : List ℤ}
    (hy : BGW.IsTreeExcursion y) :
    wordProd R y =
      ENNReal.ofReal R.Z⁻¹ *
        BGW.PlaneTree.weight
          (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)) (treeOfExcursion hy) := by
  unfold wordProd
  have hwalk : (y.map R.ν).prod =
      BGW.walkWeight (fun d => stepDegreeWeight R d) y := by
    unfold BGW.walkWeight
    have hmap : y.map R.ν =
        y.map (fun a : ℤ => stepDegreeWeight R ((a + 1).toNat)) := by
      apply List.map_congr_left
      intro a ha
      have ha' : -1 ≤ a := hy.1 a ha
      have hto : ((a + 1).toNat : ℤ) - 1 = a := by
        have h0 : 0 ≤ a + 1 := by omega
        rw [Int.toNat_of_nonneg h0]
        omega
      have h1 : R.ν a = R.ν (((a + 1).toNat : ℤ) - 1) := by rw [hto]
      rw [h1]
      exact nu_apply_eq_stepDegreeWeight R ((a + 1).toNat)
    rw [hmap]
  rw [hwalk, walkWeight_stepDegreeWeight_eq R y hy.1, hy.2.1]
  have hz : R.Z ^ (-1 : ℤ) = R.Z⁻¹ := by simp
  rw [hz]
  congr 1
  rw [← BGW.PlaneTree.walkWeight_increments
    (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)) (treeOfExcursion hy)]
  rw [treeOfExcursion_increments hy]

private lemma treeOfExcursion_degreeCount_zero {y : List ℤ} (hy : BGW.IsTreeExcursion y)
    {K1 : ℕ} (hcnt : y.count (-1) = K1) :
    (treeOfExcursion hy).degreeCount 0 = K1 := by
  rw [← BGW.PlaneTree.wordDegreeCount_increments (treeOfExcursion hy) 0]
  change (treeOfExcursion hy).increments.count (-1) = K1
  rw [treeOfExcursion_increments hy]
  exact hcnt

private lemma weight_treeOfExcursion_eq_of_perm (R : Cor31Regime) {e1 e2 : List ℤ}
    (he1 : BGW.IsTreeExcursion e1) (he2 : BGW.IsTreeExcursion e2) (hperm : e1.Perm e2) :
    BGW.PlaneTree.weight (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞))
      (treeOfExcursion he1) =
    BGW.PlaneTree.weight (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞))
      (treeOfExcursion he2) := by
  rw [← BGW.PlaneTree.walkWeight_increments _ (treeOfExcursion he1),
    ← BGW.PlaneTree.walkWeight_increments _ (treeOfExcursion he2),
    treeOfExcursion_increments he1, treeOfExcursion_increments he2]
  unfold BGW.walkWeight
  exact (hperm.map _).prod_eq

private noncomputable def rotPreimage {N : ℕ} (y : List ℤ) (j : Fin N) : Fin N → ℤ :=
  fun i => (y.rotate j.1).getD i.1 0

private lemma ofFn_rotPreimage {N : ℕ} {y : List ℤ} (hy_len : y.length = N) (j : Fin N) :
    List.ofFn (rotPreimage (N := N) y j) = y.rotate j.1 := by
  apply ofFn_getD_word
  simp [hy_len]

private lemma rotPreimage_spec {N : ℕ} (hN : 0 < N) {y : List ℤ}
    (hy : BGW.IsTreeExcursion y) (hy_len : y.length = N) (j : Fin N) :
    rotFun (rotPreimage (N := N) y j) = y := by
  unfold rotFun
  rw [ofFn_rotPreimage hy_len j]
  exact rotate_vervaat_eq_of_rotated_excursion hN hy hy_len j.1

private lemma rotPreimage_injective {N : ℕ} (hN : 0 < N) {y : List ℤ}
    (hy : BGW.IsTreeExcursion y) (hy_len : y.length = N) :
    Function.Injective (rotPreimage (N := N) y) := by
  intro j j' h
  have hrot_eq : y.rotate j.1 = y.rotate j'.1 := by
    have := congrArg List.ofFn h
    rw [ofFn_rotPreimage hy_len j, ofFn_rotPreimage hy_len j'] at this
    exact this
  let z := y.rotate j.1
  have hz_bw : z ∈ BGW.bridgeWords N := by
    refine ⟨by simp [z, hy_len], ?_, ?_⟩
    · intro a ha
      exact hy.1 a (List.mem_rotate.mp ha)
    · rw [(List.rotate_perm y j.1).sum_eq]
      exact hy.2.1
  have hj_lt : j.1 < y.length := by rw [hy_len]; exact j.isLt
  have hj'_lt : j'.1 < y.length := by rw [hy_len]; exact j'.isLt
  have hzj : z.rotate ((N - j.1) % N) = y := by
    dsimp [z]
    have h := rotate_rotate_complement_word y hj_lt
    rwa [hy_len] at h
  have hzj' : z.rotate ((N - j'.1) % N) = y := by
    dsimp [z]
    rw [hrot_eq]
    have h := rotate_rotate_complement_word y hj'_lt
    rwa [hy_len] at h
  have huniq := (BGW.exists_unique_rotate_isTreeExcursion hz_bw).unique
    ⟨Nat.mod_lt _ hN, by rw [hzj]; exact hy⟩
    ⟨Nat.mod_lt _ hN, by rw [hzj']; exact hy⟩
  apply Fin.ext
  exact mod_sub_eq_mod_sub_iff j.isLt j'.isLt huniq

private lemma rotPreimage_surjective {N : ℕ} (hN : 0 < N) {y : List ℤ}
    (_hy_len : y.length = N) {x : Fin N → ℤ} (hF : rotFun x = y) :
    ∃ j : Fin N, x = rotPreimage (N := N) y j := by
  let w := List.ofFn x
  have hwlen : w.length = N := by simp [w]
  let r := vervaatIndex w
  have hrot_mod : w.rotate (r % N) = w.rotate r := by
    simpa [hwlen] using List.rotate_mod w r
  have hyrot : w.rotate (r % N) = y := by
    rw [hrot_mod]
    exact hF
  let r0 := r % N
  have hr0 : r0 < N := Nat.mod_lt _ hN
  let j := (N - r0) % N
  have hj : j < N := Nat.mod_lt _ hN
  have hrot_compl := rotate_rotate_complement_word w (by rw [hwlen]; exact hr0)
  rw [hwlen] at hrot_compl
  have hyj : y.rotate j = w := by
    dsimp only [j]
    calc
      y.rotate ((N - r0) % N) = (w.rotate r0).rotate ((N - r0) % N) := by rw [hyrot]
      _ = w := hrot_compl
  refine ⟨⟨j, hj⟩, ?_⟩
  funext i
  calc
    x i = w.getD i.1 0 := (getD_ofFn_word x i).symm
    _ = (y.rotate j).getD i.1 0 := by rw [hyj]
    _ = rotPreimage (N := N) y ⟨j, hj⟩ i := rfl

private lemma rotPreimage_mem_bicondBridgeEvent {n K : ℕ} {y : List ℤ}
    (hy : BGW.IsTreeExcursion y) (hy_len : y.length = n + 1)
    (hy_cnt : y.count (-1) = K - 1) (j : Fin (n + 1)) :
    rotPreimage (N := n + 1) y j ∈ bicondBridgeEvent n K := by
  classical
  let x := rotPreimage (N := n + 1) y j
  have hxlen : List.ofFn x = y.rotate j.1 := ofFn_rotPreimage hy_len j
  constructor
  · have hsum_list : (List.ofFn x).sum = -1 := by
      rw [hxlen, (List.rotate_perm y j.1).sum_eq]
      exact hy.2.1
    rw [← List.sum_ofFn]
    exact hsum_list
  · have hcnt_list : (List.ofFn x).count (-1) = K - 1 := by
      rw [hxlen, (List.rotate_perm y j.1).count_eq (-1)]
      exact hy_cnt
    rw [← count_ofFn_eq_card_filter_step x (-1)]
    exact hcnt_list

private noncomputable def preimageEquiv {N : ℕ} (hN : 0 < N) {y : List ℤ}
    (hy : BGW.IsTreeExcursion y) (hy_len : y.length = N) :
    Fin N ≃ {x : Fin N → ℤ // rotFun x = y} := by
  classical
  have hinj : Function.Injective (rotPreimage (N := N) y) :=
    rotPreimage_injective hN hy hy_len
  have hsurj : ∀ x : Fin N → ℤ, rotFun x = y → ∃ j : Fin N, x = rotPreimage (N := N) y j :=
    fun x hx => rotPreimage_surjective hN hy_len hx
  refine
    { toFun := fun j => ⟨rotPreimage (N := N) y j, rotPreimage_spec hN hy hy_len j⟩
      invFun := fun x => Classical.choose (hsurj x.1 x.2)
      left_inv := fun j => ?_
      right_inv := fun x => ?_ }
  · exact hinj (Classical.choose_spec (hsurj (rotPreimage (N := N) y j)
      (rotPreimage_spec hN hy hy_len j))).symm
  · apply Subtype.ext
    exact (Classical.choose_spec (hsurj x.1 x.2)).symm

private lemma totalL_ne_zero (R : Cor31Regime) (k : ℕ) :
    ((R.N k + 1 : ℝ≥0∞) * ENNReal.ofReal R.Z⁻¹ * (shapeTotalNN R k : ℝ≥0∞)) ≠ 0 := by
  intro h
  apply intIncrementLaw_bicond_ne_zero R k
  rw [intIncrementLaw_bicond_eq, h]

private lemma totalL_ne_top (R : Cor31Regime) (k : ℕ) :
    ((R.N k + 1 : ℝ≥0∞) * ENNReal.ofReal R.Z⁻¹ * (shapeTotalNN R k : ℝ≥0∞)) ≠ ⊤ := by
  apply ENNReal.mul_ne_top
  · apply ENNReal.mul_ne_top
    · exact show ((R.N k : ℝ≥0∞) + 1) ≠ ⊤ from by
        simp
    · exact ENNReal.ofReal_ne_top
  · exact ENNReal.coe_ne_top

private lemma rot_count_mul_div_eq (R : Cor31Regime) (k : ℕ) {W : ℝ≥0∞} (_hWtop : W ≠ ⊤) :
    (R.N k + 1 : ℝ≥0∞) *
      ((ENNReal.ofReal R.Z⁻¹ * W) /
        ((R.N k + 1 : ℝ≥0∞) * ENNReal.ofReal R.Z⁻¹ * (shapeTotalNN R k : ℝ≥0∞))) =
      W / (shapeTotalNN R k : ℝ≥0∞) := by
  have hN0 : (R.N k + 1 : ℝ≥0∞) ≠ 0 := by
    have : R.N k + 1 ≠ 0 := by omega
    exact_mod_cast this
  have hNtop : (R.N k + 1 : ℝ≥0∞) ≠ ⊤ := by
    simp
  have hc0 : ENNReal.ofReal R.Z⁻¹ ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    exact inv_pos.mpr (Z_pos R)
  have hctop : ENNReal.ofReal R.Z⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hden : ((R.N k + 1 : ℝ≥0∞) * ENNReal.ofReal R.Z⁻¹ * (shapeTotalNN R k : ℝ≥0∞)) =
      ((R.N k + 1 : ℝ≥0∞) * ENNReal.ofReal R.Z⁻¹) * (shapeTotalNN R k : ℝ≥0∞) := rfl
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, hden]
  rw [ENNReal.mul_inv (Or.inl (mul_ne_zero hN0 hc0))
    (Or.inl (ENNReal.mul_ne_top hNtop hctop))]
  rw [ENNReal.mul_inv (Or.inl hN0) (Or.inl hNtop)]
  rw [show (R.N k + 1 : ℝ≥0∞) *
        ((R.N k + 1 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal R.Z⁻¹)⁻¹ *
          (shapeTotalNN R k : ℝ≥0∞)⁻¹ * (ENNReal.ofReal R.Z⁻¹ * W)) =
      ((R.N k + 1 : ℝ≥0∞) * (R.N k + 1 : ℝ≥0∞)⁻¹) *
        (ENNReal.ofReal R.Z⁻¹ * (ENNReal.ofReal R.Z⁻¹)⁻¹) *
        (W * (shapeTotalNN R k : ℝ≥0∞)⁻¹) by ac_rfl]
  rw [ENNReal.mul_inv_cancel hN0 hNtop, ENNReal.mul_inv_cancel hc0 hctop]
  simp
  rw [mul_comm]

private lemma rotMeasure_apply (R : Cor31Regime) (k : ℕ) (y : List ℤ) :
    ((bicondBridgeWordLaw R.ν (R.N k) (R.K k)).map (rotFun (N := R.N k + 1))) {y} =
      if h : BGW.IsTreeExcursion y ∧ y.length = R.N k + 1 ∧ y.count (-1) = R.K k - 1 then
        ((treeOfExcursion h.1).weight
          (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞))).toNNReal /
          (shapeTotalNN R k : ℝ≥0∞)
      else 0 := by
  classical
  let N := R.N k + 1
  let K1 := R.K k - 1
  let E := bicondBridgeEvent (R.N k) (R.K k)
  let totalL : ℝ≥0∞ := (R.N k + 1 : ℝ≥0∞) * ENNReal.ofReal R.Z⁻¹ * (shapeTotalNN R k : ℝ≥0∞)
  have hNpos : 0 < N := by have := R.edges_pos k; omega
  have hFmeas : Measurable (rotFun (N := N)) := measurable_of_countable _
  have hmap : ((bicondBridgeWordLaw R.ν (R.N k) (R.K k)).map (rotFun (N := N))) {y} =
      ∑' x : Fin N → ℤ, Set.indicator (rotFun (N := N) ⁻¹' {y})
        (fun x => bicondBridgeWordLaw R.ν (R.N k) (R.K k) {x}) x := by
    rw [Measure.map_apply hFmeas MeasurableSet.of_discrete]
    exact (Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete).symm
  change ((bicondBridgeWordLaw R.ν (R.N k) (R.K k)).map (rotFun (N := N))) {y} = _
  rw [hmap]
  by_cases h : BGW.IsTreeExcursion y ∧ y.length = N ∧ y.count (-1) = K1
  · rw [dite_eq_left h]
    have hterm : ∀ x : Fin N → ℤ,
        Set.indicator (rotFun (N := N) ⁻¹' {y})
          (fun x => bicondBridgeWordLaw R.ν (R.N k) (R.K k) {x}) x =
          if rotFun (N := N) x = y then wordProd R y / totalL else 0 := by
      intro x
      by_cases hFx : rotFun (N := N) x = y
      · rw [Set.indicator_of_mem (by simp [Set.mem_preimage, hFx]), ite_eq_left hFx]
        obtain ⟨j, rfl⟩ := rotPreimage_surjective hNpos h.2.1 hFx
        have hxmem : rotPreimage (N := N) y j ∈ E :=
          rotPreimage_mem_bicondBridgeEvent (n := R.N k) (K := R.K k) h.1 h.2.1 h.2.2 j
        rw [bicondBridgeWordLaw_apply R k (rotPreimage (N := N) y j), ite_eq_left hxmem]
        congr 1
        rw [prod_nu_ofFn_eq_wordProd]
        unfold wordProd
        have hof : List.ofFn (rotPreimage (N := N) y j) = y.rotate j.1 :=
          ofFn_rotPreimage h.2.1 j
        rw [hof]
        exact (List.rotate_perm y j.1).map R.ν |>.prod_eq
      · rw [Set.indicator_of_notMem (by simp [Set.mem_preimage, hFx]), ite_eq_right hFx]
    have hsum1 : (∑' x : Fin N → ℤ, Set.indicator (rotFun (N := N) ⁻¹' {y})
        (fun x => bicondBridgeWordLaw R.ν (R.N k) (R.K k) {x}) x) =
        ∑' x : Fin N → ℤ, if rotFun (N := N) x = y then wordProd R y / totalL else 0 := by
      apply tsum_congr
      exact hterm
    rw [hsum1]
    have hsum2 : (∑' x : Fin N → ℤ, if rotFun (N := N) x = y then
        wordProd R y / totalL else 0) =
        ∑' x : {x : Fin N → ℤ // rotFun (N := N) x = y}, wordProd R y / totalL := by
      have hif : (∑' x : Fin N → ℤ, if rotFun (N := N) x = y then
          wordProd R y / totalL else 0) =
          ∑' x : Fin N → ℤ, Set.indicator {x : Fin N → ℤ | rotFun (N := N) x = y}
            (fun _ => wordProd R y / totalL) x := by
        apply tsum_congr
        intro x
        by_cases hx : rotFun (N := N) x = y <;> simp [Set.indicator, hx]
      rw [hif, ← tsum_subtype {x : Fin N → ℤ | rotFun (N := N) x = y}
        (fun _ => wordProd R y / totalL)]
      rfl
    rw [hsum2]
    let e := preimageEquiv hNpos h.1 h.2.1
    have hsum3 : (∑' x : {x : Fin N → ℤ // rotFun (N := N) x = y},
        wordProd R y / totalL) = (R.N k + 1 : ℝ≥0∞) * (wordProd R y / totalL) := by
      rw [← e.tsum_eq (fun _ => wordProd R y / totalL), tsum_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp [N]
    rw [hsum3]
    let W := BGW.PlaneTree.weight
      (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)) (treeOfExcursion h.1)
    have hWtop : W ≠ ⊤ := weight_theta_ne_top_step R (treeOfExcursion h.1)
    calc
      (R.N k + 1 : ℝ≥0∞) * (wordProd R y / totalL)
          = (R.N k + 1 : ℝ≥0∞) * ((ENNReal.ofReal R.Z⁻¹ * W) / totalL) := by
              rw [wordProd_eq_of_tree_excursion R h.1]
      _ = W / (shapeTotalNN R k : ℝ≥0∞) := rot_count_mul_div_eq R k hWtop
      _ = (W.toNNReal : ℝ≥0∞) / (shapeTotalNN R k : ℝ≥0∞) := by
              rw [ENNReal.coe_toNNReal hWtop]
  · rw [dite_eq_right h]
    rw [ENNReal.tsum_eq_zero]
    intro x
    by_cases hFx : rotFun (N := N) x = y
    · rw [Set.indicator_of_mem (by simp [Set.mem_preimage, hFx])]
      have hzero : bicondBridgeWordLaw R.ν (R.N k) (R.K k) {x} = 0 := by
        rw [bicondBridgeWordLaw_apply R k x]
        by_cases hxE : x ∈ E
        · rw [ite_eq_left hxE]
          by_cases hge : ∀ i, -1 ≤ x i
          · exfalso
            apply h
            have hw_len : (List.ofFn x).length = N := by simp [N]
            have hw_entries : ∀ a ∈ List.ofFn x, -1 ≤ a := by
              intro a ha
              rw [List.mem_ofFn] at ha
              obtain ⟨i, rfl⟩ := ha
              exact hge i
            have hw_sum : (List.ofFn x).sum = -1 := by
              rw [List.sum_ofFn]
              exact hxE.1
            have hw_count : (List.ofFn x).count (-1) = K1 := by
              rw [count_ofFn_eq_card_filter_step x (-1)]
              exact hxE.2
            have hbw : List.ofFn x ∈ BGW.bridgeWords N := ⟨hw_len, hw_entries, hw_sum⟩
            have hexc := BGW.Skorokhod.isTreeExcursion_rotate_vervaatIndex hbw
            have hexc_y : BGW.IsTreeExcursion y := by
              rw [← hFx]
              exact hexc
            refine ⟨hexc_y, ?_, ?_⟩
            · rw [← hFx]
              change ((List.ofFn x).rotate (vervaatIndex (List.ofFn x))).length = N
              rw [List.length_rotate]
              exact hw_len
            · rw [← hFx]
              change ((List.ofFn x).rotate (vervaatIndex (List.ofFn x))).count (-1) = K1
              rw [(List.rotate_perm (List.ofFn x) _).count_eq (-1)]
              exact hw_count
          · push Not at hge
            obtain ⟨i, hi⟩ := hge
            have hlt : x i < -1 := by omega
            have hzero_i : R.ν (x i) = 0 := R.skipFree (x i) hlt
            have hprod0 : (∏ j, R.ν (x j)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) hzero_i
            rw [hprod0]
            simp
        · rw [ite_eq_right hxE]
      exact hzero
    · rw [Set.indicator_of_notMem (by simp [Set.mem_preimage, hFx])]

private lemma mapLaw_increments_eq_rotMeasure (R : Cor31Regime) (k : ℕ) :
    (R.mapLaw k).toMeasure.map (fun M : PointedMap (R.N k) =>
      M.treeCode.tree.tree.increments) =
      (bicondBridgeWordLaw R.ν (R.N k) (R.K k)).map
        (fun x => let w := List.ofFn x; w.rotate (vervaatIndex w)) := by
  classical
  rw [mapLaw_increments_eq_shapeLaw R k]
  apply Measure.ext_of_singleton
  intro y
  let shapeInc : Measure (List ℤ) :=
    (shapeLaw R k).toMeasure.map (fun s :
      BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) => s.1.increments)
  have hshape : shapeInc {y} =
      if h : BGW.IsTreeExcursion y ∧ y.length = R.N k + 1 ∧ y.count (-1) = R.K k - 1 then
        ((treeOfExcursion h.1).weight
          (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞))).toNNReal /
          (shapeTotalNN R k : ℝ≥0∞)
      else 0 := by
    by_cases h : BGW.IsTreeExcursion y ∧ y.length = R.N k + 1 ∧ y.count (-1) = R.K k - 1
    · rw [dite_eq_left h]
      let T := treeOfExcursion h.1
      have hTsize : T.size = R.N k + 1 := treeOfExcursion_size h.1 h.2.1
      have hTdeg : T.degreeCount 0 = R.K k - 1 :=
        treeOfExcursion_degreeCount_zero h.1 h.2.2
      let Tc : BGW.RandomMaps.MobileShapeCell (R.N k + 1) (R.K k - 1) := ⟨T, hTsize, hTdeg⟩
      have hinc : Tc.1.increments = y := treeOfExcursion_increments h.1
      have h1 := shapeLaw_increments_apply_of_shape R k Tc
      rw [hinc] at h1
      exact h1
    · rw [dite_eq_right h]
      apply shapeLaw_increments_apply_of_not_mem R k
      rintro ⟨T, hTin⟩
      apply h
      refine ⟨?_, ?_, ?_⟩
      · rw [← hTin]
        exact BGW.PlaneTree.isTreeExcursion_increments T.1
      · rw [← hTin, BGW.PlaneTree.length_increments]
        exact T.2.1
      · rw [← hTin]
        change BGW.wordDegreeCount T.1.increments 0 = R.K k - 1
        rw [BGW.PlaneTree.wordDegreeCount_increments]
        exact T.2.2
  change shapeInc {y} = ((bicondBridgeWordLaw R.ν (R.N k) (R.K k)).map
    (rotFun (N := R.N k + 1))) {y}
  rw [hshape, rotMeasure_apply R k y]


private lemma bicond_mass_eq (R : Cor31Regime) (k : ℕ) {W : ℝ≥0∞} :
    (ENNReal.ofReal R.Z⁻¹ * W) /
      ((R.N k + 1 : ℝ≥0∞) * ENNReal.ofReal R.Z⁻¹ * (shapeTotalNN R k : ℝ≥0∞)) =
      W / ((R.N k + 1 : ℝ≥0∞) * (shapeTotalNN R k : ℝ≥0∞)) := by
  have hc0 : ENNReal.ofReal R.Z⁻¹ ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    exact inv_pos.mpr (Z_pos R)
  have hctop : ENNReal.ofReal R.Z⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [show (R.N k + 1 : ℝ≥0∞) * ENNReal.ofReal R.Z⁻¹ * (shapeTotalNN R k : ℝ≥0∞) =
      ENNReal.ofReal R.Z⁻¹ * ((R.N k + 1 : ℝ≥0∞) * (shapeTotalNN R k : ℝ≥0∞)) by ac_rfl]
  exact ENNReal.mul_div_mul_left W ((R.N k + 1 : ℝ≥0∞) * (shapeTotalNN R k : ℝ≥0∞)) hc0 hctop

private lemma weight_eq_of_increments_perm (R : Cor31Regime) {T : BGW.PlaneTree} {y : List ℤ}
    (hy : BGW.IsTreeExcursion y) (hperm : T.increments.Perm y) :
    T.weight (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)) =
    (treeOfExcursion hy).weight (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)) := by
  let he1 := BGW.PlaneTree.isTreeExcursion_increments T
  have hTeq : treeOfExcursion he1 = T :=
    BGW.PlaneTree.increments_injective (treeOfExcursion_increments he1)
  rw [← hTeq]
  exact weight_treeOfExcursion_eq_of_perm R he1 hy hperm

private noncomputable def permShapesEquivExc {N K1 : ℕ} {y : List ℤ}
    (_hy : BGW.IsTreeExcursion y) (hy_len : y.length = N) (hy_cnt : y.count (-1) = K1) :
    {s : BGW.RandomMaps.MobileShapeCell N K1 // s.1.increments.Perm y} ≃
      {e : List ℤ // e.Perm y ∧ BGW.IsTreeExcursion e} where
  toFun s := ⟨s.1.1.increments, s.2, BGW.PlaneTree.isTreeExcursion_increments s.1.1⟩
  invFun e :=
    let T := treeOfExcursion e.2.2
    have hTsize : T.size = N := treeOfExcursion_size e.2.2 (e.2.1.length_eq.trans hy_len)
    have hcnt : e.1.count (-1) = K1 := (e.2.1.count_eq (-1)).trans hy_cnt
    have hTdeg : T.degreeCount 0 = K1 := treeOfExcursion_degreeCount_zero e.2.2 hcnt
    ⟨⟨T, hTsize, hTdeg⟩, by
      change T.increments.Perm y
      rw [treeOfExcursion_increments e.2.2]
      exact e.2.1⟩
  left_inv s := by
    apply Subtype.ext
    apply Subtype.ext
    apply BGW.PlaneTree.increments_injective
    exact treeOfExcursion_increments (BGW.PlaneTree.isTreeExcursion_increments s.1.1)
  right_inv e := by
    apply Subtype.ext
    exact treeOfExcursion_increments e.2.2

private lemma div_mul_one_div_eq' {a S N : ℝ≥0∞} (hN0 : N ≠ 0) (hNtop : N ≠ ⊤) :
    (a / S) * (1 / N) = a / (N * S) := by
  simp only [ENNReal.div_eq_inv_mul, mul_one]
  rw [ENNReal.mul_inv (Or.inl hN0) (Or.inl hNtop)]
  ac_rfl

private lemma card_exc_mul_one_div_eq {N : ℕ} (hN : 0 < N) {y : List ℤ}
    (hy_len : y.length = N) (hy : BGW.IsTreeExcursion y) :
    (Nat.card {e : List ℤ // e.Perm y ∧ BGW.IsTreeExcursion e} : ℝ≥0∞) *
      (1 / (Nat.card {l : List ℤ // l.Perm y} : ℝ≥0∞)) = 1 / (N : ℝ≥0∞) := by
  classical
  let Exc := {e : List ℤ // e.Perm y ∧ BGW.IsTreeExcursion e}
  let All := {l : List ℤ // l.Perm y}
  have hy_bw : y ∈ BGW.bridgeWords N := ⟨hy_len, hy.1, hy.2.1⟩
  have hcard := card_excursions_mul_N_eq_card_orbit hN hy_bw
  have hFinAll : Finite All := Fintype.finite (cor31FintypePermList y)
  have hFinExc : Finite Exc := Finite.of_injective (fun e : Exc => (⟨e.1, e.2.1⟩ : All))
    (fun a b h => Subtype.ext (congrArg (fun z : All => z.1) h))
  have hEpos : 0 < Nat.card Exc :=
    Nat.card_pos_iff.mpr ⟨⟨y, List.Perm.refl y, hy⟩, inferInstance⟩
  let Ecard : ℝ≥0∞ := (Nat.card Exc : ℝ≥0∞)
  have hE0 : Ecard ≠ 0 := by
    change (Nat.card Exc : ℝ≥0∞) ≠ 0
    exact_mod_cast hEpos.ne'
  have hEtop : Ecard ≠ ⊤ := ENNReal.natCast_ne_top _
  have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hOeq : (Nat.card All : ℝ≥0∞) = Ecard * (N : ℝ≥0∞) := by
    rw [← hcard]
    push_cast
    rfl
  change Ecard * (1 / (Nat.card All : ℝ≥0∞)) = 1 / (N : ℝ≥0∞)
  rw [hOeq]
  simp only [ENNReal.div_eq_inv_mul, mul_one]
  rw [ENNReal.mul_inv (Or.inl hE0) (Or.inl hEtop)]
  rw [← mul_assoc, ENNReal.mul_inv_cancel hE0 hEtop, one_mul]

private lemma mapBridgeWordLaw_eq_bicond (R : Cor31Regime) (k : ℕ) :
    mapBridgeWordLaw (n := R.N k) (R.mapLaw k).toMeasure =
      bicondBridgeWordLaw R.ν (R.N k) (R.K k) := by
  classical
  let n := R.N k
  let N := n + 1
  let K1 := R.K k - 1
  let E := bicondBridgeEvent n (R.K k)
  let P := uniformPermMeasure N
  have hP : IsProbabilityMeasure P := by
    unfold P uniformPermMeasure
    exact isProbabilityMeasure_uniformOfFinset_univ
  have hNpos : 0 < N := by have := R.edges_pos k; omega
  apply Measure.ext_of_singleton
  intro x
  by_cases hx : x ∈ E ∧ ∀ i, -1 ≤ x i
  · rcases hx with ⟨hxE, hge⟩
    let L := List.ofFn x
    let y := rotFun (N := N) x
    have hLlen : L.length = N := by simp [L, N, n]
    have hLsum : L.sum = -1 := by
      rw [List.sum_ofFn]
      exact hxE.1
    have hLentries : ∀ a ∈ L, -1 ≤ a := by
      intro a ha
      rw [List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      exact hge i
    have hLcount : L.count (-1) = K1 := by
      dsimp only [L]
      rw [count_ofFn_eq_card_filter_step x (-1)]
      exact hxE.2
    have hLbw : L ∈ BGW.bridgeWords N := ⟨hLlen, hLentries, hLsum⟩
    have hy_exc : BGW.IsTreeExcursion y := by
      change BGW.IsTreeExcursion (L.rotate (vervaatIndex L))
      exact BGW.Skorokhod.isTreeExcursion_rotate_vervaatIndex hLbw
    have hy_len : y.length = N := by
      change (L.rotate (vervaatIndex L)).length = N
      rw [List.length_rotate]
      exact hLlen
    have hy_cnt : y.count (-1) = K1 := by
      change (L.rotate (vervaatIndex L)).count (-1) = K1
      rw [(List.rotate_perm L (vervaatIndex L)).count_eq (-1)]
      exact hLcount
    have hLperm_y : L.Perm y := by
      change L.Perm (L.rotate (vervaatIndex L))
      exact (List.rotate_perm L (vervaatIndex L)).symm
    let T := treeOfExcursion hy_exc
    let W : ℝ≥0∞ := T.weight (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞))
    have hbic2 : bicondBridgeWordLaw R.ν n (R.K k) {x} =
        W / ((R.N k + 1 : ℝ≥0∞) * (shapeTotalNN R k : ℝ≥0∞)) := by
      change bicondBridgeWordLaw R.ν (R.N k) (R.K k) {x} = _
      rw [bicondBridgeWordLaw_apply R k x, ite_eq_left hxE]
      have hprod_eq : (∏ i, R.ν (x i)) = wordProd R y := by
        rw [prod_nu_ofFn_eq_wordProd]
        change wordProd R L = wordProd R y
        exact (hLperm_y.map R.ν).prod_eq
      rw [hprod_eq, wordProd_eq_of_tree_excursion R hy_exc]
      exact bicond_mass_eq R k
    rw [mapBridgeWordLaw_apply R k x, hbic2]
    let Exc := {e : List ℤ // e.Perm y ∧ BGW.IsTreeExcursion e}
    let Osize := Nat.card {l : List ℤ // l.Perm y}
    let Esize := Nat.card Exc
    let cW : ℝ≥0∞ := W.toNNReal / (shapeTotalNN R k : ℝ≥0∞)
    have hshapeO : ∀ s : BGW.RandomMaps.MobileShapeCell N K1,
        ((uniformPermMeasure N).map (arrangedListWord (N := N) s.1.increments)) {x} =
          if s.1.increments.Perm y then (1 : ℝ≥0∞) / (Osize : ℝ≥0∞) else 0 := by
      intro s
      have hslen : s.1.increments.length = N := by
        rw [BGW.PlaneTree.length_increments]
        exact s.2.1
      rw [uniformPermMeasure_arrangedListWord_apply hNpos hslen x]
      have hiff : L.Perm s.1.increments ↔ s.1.increments.Perm y := by
        constructor
        · intro h
          exact h.symm.trans hLperm_y
        · intro h
          exact (h.trans hLperm_y.symm).symm
      by_cases hs : s.1.increments.Perm y
      · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs]
        congr 1
        have hEqFun : (fun l : List ℤ => l.Perm s.1.increments) = (fun l => l.Perm y) := by
          funext l
          apply propext
          constructor
          · intro h; exact h.trans hs
          · intro h; exact h.trans hs.symm
        have hcardEq : Nat.card {l : List ℤ // l.Perm s.1.increments} = Osize := by
          dsimp only [Osize]
          exact congrArg (fun Q : List ℤ → Prop => Nat.card {l : List ℤ // Q l}) hEqFun
        exact congrArg (fun n : ℕ => (n : ℝ≥0∞)) hcardEq
      · rw [ite_eq_right (mt hiff.mp hs), ite_eq_right hs]
    have hsummand : ∀ s : BGW.RandomMaps.MobileShapeCell N K1,
        (shapeLaw R k s : ℝ≥0∞) *
          ((uniformPermMeasure N).map (arrangedListWord (N := N) s.1.increments)) {x} =
          if s.1.increments.Perm y then cW * ((1 : ℝ≥0∞) / (Osize : ℝ≥0∞)) else 0 := by
      intro s
      rw [hshapeO s]
      by_cases hs : s.1.increments.Perm y
      · rw [ite_eq_left hs, ite_eq_left hs]
        congr 1
        have hW_eq : s.1.weight (fun d => (BGW.RandomMaps.mobileTheta R.q d : ℝ≥0∞)) = W := by
          dsimp only [W, T]
          exact weight_eq_of_increments_perm R hy_exc hs
        rw [shapeLaw_apply_step R k s, hW_eq]
      · rw [ite_eq_right hs, ite_eq_right hs, mul_zero]
    calc
      ∑ s : BGW.RandomMaps.MobileShapeCell N K1,
          (shapeLaw R k s : ℝ≥0∞) *
            ((uniformPermMeasure N).map (arrangedListWord (N := N) s.1.increments)) {x}
          = ∑ s : BGW.RandomMaps.MobileShapeCell N K1,
              if s.1.increments.Perm y then cW * ((1 : ℝ≥0∞) / (Osize : ℝ≥0∞)) else 0 := by
              apply Finset.sum_congr rfl
              intro s _
              exact hsummand s
      _ = ∑ s ∈ Finset.univ.filter (fun s : BGW.RandomMaps.MobileShapeCell N K1 =>
              s.1.increments.Perm y), (cW * ((1 : ℝ≥0∞) / (Osize : ℝ≥0∞))) := by
              rw [Finset.sum_filter]
      _ = (Esize : ℝ≥0∞) * (cW * ((1 : ℝ≥0∞) / (Osize : ℝ≥0∞))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              congr 1
              have hcard_filter : (Finset.univ.filter (fun s :
                    BGW.RandomMaps.MobileShapeCell N K1 => s.1.increments.Perm y)).card =
                  Nat.card {s : BGW.RandomMaps.MobileShapeCell N K1 //
                    s.1.increments.Perm y} := by
                rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              rw [hcard_filter]
              exact congrArg (fun n : ℕ => (n : ℝ≥0∞))
                (Nat.card_congr (permShapesEquivExc hy_exc hy_len hy_cnt))
      _ = (W.toNNReal / (shapeTotalNN R k : ℝ≥0∞)) *
              ((Esize : ℝ≥0∞) * ((1 : ℝ≥0∞) / (Osize : ℝ≥0∞))) := by
              dsimp only [cW]
              ac_rfl
      _ = (W.toNNReal / (shapeTotalNN R k : ℝ≥0∞)) * (1 / (N : ℝ≥0∞)) := by
              rw [card_exc_mul_one_div_eq hNpos hy_len hy_exc]
      _ = W / ((R.N k + 1 : ℝ≥0∞) * (shapeTotalNN R k : ℝ≥0∞)) := by
              have hN0 : (R.N k + 1 : ℝ≥0∞) ≠ 0 := by
                have : R.N k + 1 ≠ 0 := by omega
                exact_mod_cast this
              have hNtop : (R.N k + 1 : ℝ≥0∞) ≠ ⊤ := by simp
              rw [show (N : ℝ≥0∞) = (R.N k + 1 : ℝ≥0∞) by simp [N, n]]
              have hWtop : W ≠ ⊤ := weight_theta_ne_top_step R T
              rw [← ENNReal.coe_toNNReal hWtop]
              exact div_mul_one_div_eq' hN0 hNtop
  · -- negative case
    rw [bicondBridgeWordLaw_apply R k x]
    have hmap0 : mapBridgeWordLaw (n := R.N k) (R.mapLaw k).toMeasure {x} = 0 := by
      rw [mapBridgeWordLaw_apply R k x]
      apply Finset.sum_eq_zero
      intro s _
      have hslen : s.1.increments.length = N := by
        rw [BGW.PlaneTree.length_increments]
        exact s.2.1
      dsimp only [P] at *
      by_cases hperm : (List.ofFn x).Perm s.1.increments
      · exfalso
        apply hx
        refine ⟨?_, ?_⟩
        · constructor
          · have hsumL : (List.ofFn x).sum = -1 := by
              have h1 : (∑ i, x i) = s.1.increments.sum := by
                simpa only [List.sum_ofFn] using hperm.sum_eq
              rw [List.sum_ofFn, h1, BGW.PlaneTree.sum_increments s.1]
            rw [← List.sum_ofFn]
            exact hsumL
          · have hcntL : (List.ofFn x).count (-1) = K1 := by
              have h1 := hperm.count_eq (-1)
              rw [h1]
              change BGW.wordDegreeCount s.1.increments 0 = K1
              rw [BGW.PlaneTree.wordDegreeCount_increments]
              exact s.2.2
            rw [← count_ofFn_eq_card_filter_step x (-1)]
            exact hcntL
        · intro i
          have hi : x i ∈ List.ofFn x := List.mem_ofFn.mpr ⟨i, rfl⟩
          have hmem : x i ∈ s.1.increments := hperm.mem_iff.mp hi
          exact BGW.PlaneTree.neg_one_le_increment s.1 hmem
      · rw [uniformPermMeasure_arrangedListWord_apply hNpos hslen x, ite_eq_right hperm]
        simp
    rw [hmap0]
    by_cases hxE : x ∈ bicondBridgeEvent (R.N k) (R.K k)
    · have hnotge : ¬ ∀ i, -1 ≤ x i := fun hge => hx ⟨hxE, hge⟩
      push Not at hnotge
      obtain ⟨i, hi⟩ := hnotge
      have hlt : x i < -1 := by omega
      have hzero_i : R.ν (x i) = 0 := R.skipFree (x i) hlt
      have hprod0 : (∏ j, R.ν (x j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hzero_i
      rw [ite_eq_left hxE, hprod0]
      simp
    · rw [ite_eq_right hxE]

theorem finiteCodingLaw (R : Cor31Regime) (k : ℕ) :
    letI _cor31ListMeasurableSpace : MeasurableSpace (List ℤ) := ⊤
    DependsOnFaceDegrees (R.mapLaw k).toMeasure ∧
    intIncrementLaw R.ν.toMeasure (R.N k + 1) (bicondBridgeEvent (R.N k) (R.K k)) ≠ 0 ∧
    mapBridgeWordLaw (n := R.N k) (R.mapLaw k).toMeasure =
      bicondBridgeWordLaw R.ν (R.N k) (R.K k) ∧
    (R.mapLaw k).toMeasure.map (fun M => M.treeCode.tree.tree.increments) =
      (bicondBridgeWordLaw R.ν (R.N k) (R.K k)).map
        (fun x => let w := List.ofFn x; w.rotate (vervaatIndex w)) := by
  refine ⟨mapLaw_dependsOnFaceDegrees R k, intIncrementLaw_bicond_ne_zero R k, ?_, ?_⟩
  · exact mapBridgeWordLaw_eq_bicond R k
  · exact mapLaw_increments_eq_rotMeasure R k

end Cor31

end LevyMaps
