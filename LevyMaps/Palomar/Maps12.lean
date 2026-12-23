module

public import LevyMaps.Palomar.MeasuredSpace12

/-!
# Maps with numbered oriented edges and the maps of the library
-/

@[expose] public section

noncomputable section

namespace LevyMaps.Challenge12

open Set MeasureTheory BGW.MetricMeasure
open scoped Classical

private theorem foldl_replicate_perm {D : Type*} (σ : Equiv.Perm D) (k : ℕ) (d : D) :
    (List.replicate k σ).foldl (fun x g => g x) d = (σ ^ k) d := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, List.foldl_cons, ih]
      simp [pow_succ, Equiv.Perm.mul_apply]

private theorem vertexGraph_step {D : Type*} [Finite D] (edge vertex : Equiv.Perm D)
    (hedge : ∀ d, edge (edge d) = d)
    {u v : Cycles vertex} (hadj : (vertexGraph edge vertex).Adj u v) (d : D)
    (hd : cycleOf vertex d = u) :
    ∃ y : D, cycleOf vertex y = v ∧
      ∃ gs : List (Equiv.Perm D),
        (∀ g ∈ gs, g = edge ∨ g = edge.symm ∨ g = vertex ∨ g = vertex.symm) ∧
          gs.foldl (fun x g => g x) d = y := by
  rw [vertexGraph, SimpleGraph.fromRel_adj] at hadj
  obtain ⟨-, hrel | hrel⟩ := hadj
  · obtain ⟨a, ha, hae⟩ := hrel
    have hsc : vertex.SameCycle d a := Quotient.exact (hd.trans ha.symm)
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    refine ⟨edge a, hae, List.replicate k vertex ++ [edge], ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hg
      rcases hg with ⟨-, rfl⟩ | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · rw [List.foldl_append, foldl_replicate_perm, hk]
      simp
  · obtain ⟨a, hav, haeu⟩ := hrel
    have hsc : vertex.SameCycle d (edge a) := Quotient.exact (hd.trans haeu.symm)
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    have hfold : (List.replicate k vertex ++ [edge]).foldl (fun x g => g x) d = edge (edge a) := by
      rw [List.foldl_append, foldl_replicate_perm, hk]
      simp
    refine ⟨a, hav, List.replicate k vertex ++ [edge], ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hg
      rcases hg with ⟨-, rfl⟩ | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · rw [hfold, hedge a]

private theorem walk_rotReach {D : Type*} [Finite D] (edge vertex : Equiv.Perm D)
    (hedge : ∀ d, edge (edge d) = d)
    {u v : Cycles vertex} (p : (vertexGraph edge vertex).Walk u v) (d : D)
    (hd : cycleOf vertex d = u) :
    ∃ y : D, cycleOf vertex y = v ∧
      ∃ gs : List (Equiv.Perm D),
        (∀ g ∈ gs, g = edge ∨ g = edge.symm ∨ g = vertex ∨ g = vertex.symm) ∧
          gs.foldl (fun x g => g x) d = y := by
  induction p generalizing d with
  | nil => exact ⟨d, hd, [], by simp, rfl⟩
  | cons hadj p ih =>
      obtain ⟨y, hy, gs₁, hgs₁, hfold₁⟩ := vertexGraph_step edge vertex hedge hadj d hd
      obtain ⟨z, hz, gs₂, hgs₂, hfold₂⟩ := ih y hy
      refine ⟨z, hz, gs₁ ++ gs₂, ?_, ?_⟩
      · intro g hg
        rw [List.mem_append] at hg
        rcases hg with hg | hg
        · exact hgs₁ g hg
        · exact hgs₂ g hg
      · rw [List.foldl_append, hfold₁, hfold₂]

private theorem rotationConnected_of_connected {D : Type*} [Finite D]
    (edge vertex : Equiv.Perm D) (hedge : ∀ d, edge (edge d) = d)
    (hconn : (vertexGraph edge vertex).Connected) :
    BGW.RandomMaps.RotationConnected edge vertex := by
  intro d e
  obtain ⟨p⟩ := hconn (cycleOf vertex d) (cycleOf vertex e)
  obtain ⟨y, hy, gs, hgs, hfold⟩ := walk_rotReach edge vertex hedge p d rfl
  obtain ⟨k, hk⟩ := (Quotient.exact hy).exists_nat_pow_eq
  refine ⟨gs ++ List.replicate k vertex, ?_, ?_⟩
  · intro g hg
    rw [List.mem_append] at hg
    rcases hg with hg | hg
    · exact hgs g hg
    · simp only [List.mem_replicate] at hg
      obtain ⟨-, rfl⟩ := hg
      exact Or.inr (Or.inr (Or.inl rfl))
  · rw [List.foldl_append, hfold, foldl_replicate_perm, hk]

private theorem color_zpow_eq {D : Type*} {f : Equiv.Perm D} {c : D → Bool}
    (hc : ∀ d, c (f d) = c d) (i : ℤ) (d : D) :
    c ((f ^ i) d) = c d := by
  induction i using Int.induction_on generalizing d with
  | zero => rfl
  | succ j ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih (f d), hc d]
  | pred j ih =>
      have hci : c (f⁻¹ d) = c d := by
        have h := hc (f⁻¹ d)
        simpa using h.symm
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih (f⁻¹ d), hci]

private theorem color_sameCycle_eq {D : Type*} {f : Equiv.Perm D} {c : D → Bool}
    (hc : ∀ d, c (f d) = c d) {d e : D} (h : f.SameCycle d e) : c d = c e := by
  obtain ⟨i, hi⟩ := h
  calc
    c d = c ((f ^ i) d) := (color_zpow_eq hc i d).symm
    _ = c e := by rw [hi]

private def toRaw {n : ℕ} (m : PointedMap n) :
    BGW.RandomMaps.RawOrientedPointedMap n :=
  { rotation :=
      { edge := m.edge
        vertex := m.vertex
        edge_involutive := m.edge_edge
        edge_fixedPointFree := m.edge_ne
        bipartite := by
          let c := Classical.choose m.bipartite
          have hc := Classical.choose_spec m.bipartite
          refine ⟨fun d => c (cycleOf m.vertex d), ?_, ?_⟩
          · intro d
            have h : c (cycleOf m.vertex (m.edge d)) ≠ c (cycleOf m.vertex d) := hc d
            cases h1 : c (cycleOf m.vertex (m.edge d)) <;>
              cases h2 : c (cycleOf m.vertex d)
            · exact (h (by rw [h1, h2])).elim
            · simp only [h1, h2]; rfl
            · simp only [h1, h2]; rfl
            · exact (h (by rw [h1, h2])).elim
          · intro d
            apply congrArg c
            apply Quotient.sound
            exact (show m.vertex.SameCycle d (m.vertex d) from ⟨1, by rw [zpow_one]⟩).symm
        connected := rotationConnected_of_connected m.edge m.vertex m.edge_edge m.connected
        genus_zero := m.euler }
    rootDart := m.root
    point := m.point }

private noncomputable def rawColor {n : ℕ} (R : BGW.RandomMaps.RawOrientedPointedMap n) :
    Cycles R.rotation.vertex → Bool :=
  let c := Classical.choose R.rotation.bipartite
  have hc := (Classical.choose_spec R.rotation.bipartite).2
  Quotient.lift c (fun _ _ h => color_sameCycle_eq hc h)

private theorem rawColor_edge {n : ℕ} (R : BGW.RandomMaps.RawOrientedPointedMap n)
    (d : Fin (2 * n)) :
    rawColor R (cycleOf R.rotation.vertex (R.rotation.edge d)) =
      !rawColor R (cycleOf R.rotation.vertex d) := by
  simp only [rawColor]
  exact (Classical.choose_spec R.rotation.bipartite).1 d

private theorem vertexGraph_adj_iff_mapSimpleGraph {n : ℕ}
    (R : BGW.RandomMaps.RawOrientedPointedMap n) (u v : Cycles R.rotation.vertex) :
    (vertexGraph R.rotation.edge R.rotation.vertex).Adj u v ↔
      (BGW.RandomMaps.mapSimpleGraph R.rotation).Adj u v := by
  constructor
  · intro h
    rw [vertexGraph, SimpleGraph.fromRel_adj] at h
    obtain ⟨-, hrel | hrel⟩ := h
    · obtain ⟨d, hdu, hdv⟩ := hrel
      refine (BGW.RandomMaps.mapSimpleGraph_adj _ _ _).mpr ⟨d, ?_, ?_⟩
      · simpa only [BGW.RandomMaps.orbit, cycleOf] using hdu
      · simpa only [BGW.RandomMaps.orbit, cycleOf] using hdv
    · obtain ⟨d, hdv, hdeu⟩ := hrel
      refine (BGW.RandomMaps.mapSimpleGraph_adj _ _ _).mpr ⟨R.rotation.edge d, ?_, ?_⟩
      · simpa only [BGW.RandomMaps.orbit, cycleOf] using hdeu
      · have hvd : cycleOf R.rotation.vertex (R.rotation.edge (R.rotation.edge d)) = v := by
          rw [R.rotation.edge_involutive d]
          exact hdv
        simpa only [BGW.RandomMaps.orbit, cycleOf] using hvd
  · intro h
    obtain ⟨d, hdu, hdv⟩ := (BGW.RandomMaps.mapSimpleGraph_adj _ _ _).mp h
    refine (SimpleGraph.fromRel_adj _ u v).mpr ⟨?_, Or.inl ⟨d, ?_, ?_⟩⟩
    · intro huv
      have hdu' : cycleOf R.rotation.vertex d = u := by
        simpa only [BGW.RandomMaps.orbit, cycleOf] using hdu
      have hdv' : cycleOf R.rotation.vertex (R.rotation.edge d) = v := by
        simpa only [BGW.RandomMaps.orbit, cycleOf] using hdv
      have hcol : rawColor R (cycleOf R.rotation.vertex (R.rotation.edge d)) =
          rawColor R (cycleOf R.rotation.vertex d) := by
        rw [hdv', hdu', huv]
      rw [rawColor_edge R d] at hcol
      cases rawColor R (cycleOf R.rotation.vertex d) <;> simp at hcol
    · simpa only [BGW.RandomMaps.orbit, cycleOf] using hdu
    · simpa only [BGW.RandomMaps.orbit, cycleOf] using hdv

private theorem vertexGraph_connected_of_raw {n : ℕ}
    (R : BGW.RandomMaps.RawOrientedPointedMap n) :
    (vertexGraph R.rotation.edge R.rotation.vertex).Connected := by
  let e : BGW.RandomMaps.mapSimpleGraph R.rotation ≃g
      vertexGraph R.rotation.edge R.rotation.vertex :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro u v
        exact vertexGraph_adj_iff_mapSimpleGraph R u v }
  exact e.connected_iff.mp (LevyMaps.connected_mapSimpleGraph R)

private noncomputable def rawToMap {n : ℕ} (R : BGW.RandomMaps.RawOrientedPointedMap n) :
    PointedMap n where
  edge := R.rotation.edge
  vertex := R.rotation.vertex
  edge_edge := R.rotation.edge_involutive
  edge_ne := R.rotation.edge_fixedPointFree
  bipartite := by
    refine ⟨rawColor R, ?_⟩
    intro d
    rw [rawColor_edge R d]
    cases rawColor R (cycleOf R.rotation.vertex d) <;> simp
  connected := vertexGraph_connected_of_raw R
  euler := R.rotation.genus_zero
  root := R.rootDart
  point := R.point

private theorem rawOrientedMapIso_toRaw_rawToMap {n : ℕ}
    (R : BGW.RandomMaps.RawOrientedPointedMap n) :
    BGW.RandomMaps.RawOrientedMapIso (toRaw (rawToMap R)) R := by
  rw [BGW.RandomMaps.OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff]
  refine ⟨Equiv.refl _, ?_, ?_, ?_, ?_⟩
  · intro d; rfl
  · intro d; rfl
  · rfl
  · intro d hd
    simpa [toRaw, rawToMap] using hd

private noncomputable def mapClass (n : ℕ) :
    PointedMap n → LevyMaps.PointedMap n :=
  fun m => BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw (toRaw m)

private theorem mapClass_surjective (n : ℕ) : Function.Surjective (mapClass n) := by
  intro M
  obtain ⟨R, rfl⟩ :=
    BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw_surjective (m := n) M
  refine ⟨rawToMap R, ?_⟩
  exact BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr
    (rawOrientedMapIso_toRaw_rawToMap R)

private theorem mapClass_eq_iff {n : ℕ} (m m' : PointedMap n) :
    mapClass n m = mapClass n m' ↔ SameMap m m' := by
  change BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw (toRaw m) =
      BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw (toRaw m') ↔ SameMap m m'
  rw [BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw_eq_iff,
    BGW.RandomMaps.OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff]
  constructor
  · rintro ⟨e, hα, hσ, hr, hp⟩
    exact ⟨e, hα, hσ, hr, hp⟩
  · rintro ⟨e, hα, hσ, hr, hp⟩
    exact ⟨e, hα, hσ, hr, hp⟩

private theorem toPlanar_edge {m : ℕ} (R : BGW.RandomMaps.BDGJSRotationSystem m) :
    R.toPlanar.edge = R.edge := by
  let e := BGW.RandomMaps.bipartitePlanarRotationEquiv m
  have h := congrArg (fun S : BGW.RandomMaps.BDGJSRotationSystem m => S.edge) (e.apply_symm_apply R)
  simpa only [e, BGW.RandomMaps.bipartitePlanarRotationEquiv_apply_edge,
    BGW.RandomMaps.bipartitePlanarRotationEquiv_symm_apply_val] using h

private theorem toPlanar_vertex {m : ℕ} (R : BGW.RandomMaps.BDGJSRotationSystem m) :
    R.toPlanar.vertex = R.vertex := by
  let e := BGW.RandomMaps.bipartitePlanarRotationEquiv m
  have h := congrArg (fun S : BGW.RandomMaps.BDGJSRotationSystem m => S.vertex) (e.apply_symm_apply R)
  simpa only [e, BGW.RandomMaps.bipartitePlanarRotationEquiv_apply_vertex,
    BGW.RandomMaps.bipartitePlanarRotationEquiv_symm_apply_val] using h

private theorem facePerm_eq_trans {m : ℕ} (R : BGW.RandomMaps.BDGJSRotationSystem m) :
    BGW.RandomMaps.facePerm R = R.edge.trans R.vertex := by
  ext d : 1
  rw [← BGW.RandomMaps.BDGJSRotationSystem.toPlanar_facePerm R]
  simp only [BGW.RandomMaps.PlanarRotationSystem.facePerm, Equiv.trans_apply,
    toPlanar_edge, toPlanar_vertex]

private theorem map_card_orbit_eq {N : ℕ} {p q : Equiv.Perm (Fin N)} (h : p = q)
    [instP : Fintype (BGW.RandomMaps.OrbitClass p)] [instQ : Fintype (Cycles q)] :
    ((Finset.univ : Finset (BGW.RandomMaps.OrbitClass p)).val.map fun F =>
        Nat.card {d // BGW.RandomMaps.orbit p d = F}) =
      (Finset.univ : Finset (Cycles q)).val.map fun F => Nat.card {d // cycleOf q d = F} := by
  subst h
  have hinst : instP = instQ := Subsingleton.elim _ _
  subst hinst
  rfl

private theorem faceDegrees_mapClass {n : ℕ} (m : PointedMap n) :
    LevyMaps.faceDegrees (mapClass n m) = faceDegrees m := by
  unfold mapClass LevyMaps.faceDegrees
  rw [BGW.RandomMaps.OrientedRootedPointedBipartiteMap.elim_ofRaw]
  unfold LevyMaps.rawFaceDegrees faceDegrees
  exact (Multiset.map_congr rfl fun F _ =>
    BGW.RandomMaps.faceDegree_eq_natCard_orbit F).trans
      (map_card_orbit_eq (facePerm_eq_trans (toRaw m).rotation))

private theorem mapSpace_ofRaw {n : ℕ} (R : BGW.RandomMaps.RawOrientedPointedMap n) :
    LevyMaps.mapSpace (BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw R) =
      toMeasuredGHSpace (LevyMaps.rawMapSpace R) := by
  unfold LevyMaps.mapSpace
  rw [BGW.RandomMaps.OrientedRootedPointedBipartiteMap.elim_ofRaw]

private theorem simpleGraph_dist_eq_of_iso_aux {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected) (f : G ≃g H)
    (u v : V) : H.dist (f u) (f v) = G.dist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := hH.exists_walk_length_eq_dist (f u) (f v)
  apply le_antisymm
  · have h : H.dist (f u) (f v) ≤ (p.map f.toHom).length :=
      H.dist_le (p.map f.toHom)
    simpa only [SimpleGraph.Walk.length_map, hp] using h
  · have h : G.dist (f.symm (f u)) (f.symm (f v)) ≤ (q.map f.symm.toHom).length :=
      G.dist_le (q.map f.symm.toHom)
    simpa only [RelIso.symm_apply_apply, SimpleGraph.Walk.length_map, hq] using h

private noncomputable def vertexGraphIsoMapSimpleGraph {n : ℕ} (m : PointedMap n) :
    vertexGraph m.edge m.vertex ≃g
      BGW.RandomMaps.mapSimpleGraph (toRaw m).rotation :=
  { toEquiv := Equiv.refl _
    map_rel_iff' := by
      intro u v
      exact (vertexGraph_adj_iff_mapSimpleGraph (toRaw m) u v).symm }

private theorem mapSimpleGraph_dist_eq_vertexGraph {n : ℕ} (m : PointedMap n)
    (u v : Cycles m.vertex) :
    (BGW.RandomMaps.mapSimpleGraph (toRaw m).rotation).dist u v =
      (vertexGraph m.edge m.vertex).dist u v := by
  have h := simpleGraph_dist_eq_of_iso_aux m.connected
    (LevyMaps.connected_mapSimpleGraph (toRaw m)) (vertexGraphIsoMapSimpleGraph m) u v
  have hfu : (vertexGraphIsoMapSimpleGraph m) u = u := rfl
  have hfv : (vertexGraphIsoMapSimpleGraph m) v = v := rfl
  rwa [hfu, hfv] at h

private theorem rescaledMap_law_eq_uniformOn {n : ℕ} (r : ℝ) (hr : 0 < r)
    (m : PointedMap n) :
    (rescaledMap r hr m).law =
      @ProbabilityTheory.uniformOn (Cycles m.vertex)
        (@borel (Cycles m.vertex)
          (rescaledMetric r hr m).toUniformSpace.toTopologicalSpace) Set.univ := by
  rfl

private theorem rescaledMap_law_singleton {n : ℕ} (r : ℝ) (hr : 0 < r)
    (m : PointedMap n) (u : Cycles m.vertex) :
    (rescaledMap r hr m).law {u} =
      (Fintype.card (Cycles m.vertex) : ENNReal)⁻¹ := by
  have h1 := congrArg (fun μ => μ {u}) (rescaledMap_law_eq_uniformOn r hr m)
  have h2 : (@ProbabilityTheory.uniformOn (Cycles m.vertex)
        (@borel (Cycles m.vertex)
          (rescaledMetric r hr m).toUniformSpace.toTopologicalSpace) Set.univ) {u} =
      (Fintype.card (Cycles m.vertex) : ENNReal)⁻¹ := by
    let maps12Topology : TopologicalSpace (Cycles m.vertex) :=
      (rescaledMetric r hr m).toUniformSpace.toTopologicalSpace
    let maps12Measurable : MeasurableSpace (Cycles m.vertex) := @borel _ maps12Topology
    have maps12Borel : @BorelSpace _ maps12Topology maps12Measurable :=
      @BorelSpace.mk _ maps12Topology maps12Measurable rfl
    have maps12T1 : @T1Space _ maps12Topology := by infer_instance
    have maps12Singleton : MeasurableSingletonClass (Cycles m.vertex) :=
      ⟨fun x => (@isClosed_singleton _ maps12Topology maps12T1 x).measurableSet⟩
    change @ProbabilityTheory.uniformOn (Cycles m.vertex) maps12Measurable Set.univ {u} = _
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
      ENNReal.div_eq_inv_mul, mul_one]
  exact h1.trans h2

private theorem uniformScaled_law_singleton {n : ℕ} (ci : Set.Ioi (0 : ℝ))
    (R : BGW.RandomMaps.RawOrientedPointedMap n)
    (y : BGW.MetricMeasure.ScaledMetric ci (LevyMaps.MapVertex R)) :
    (Measure.uniformOfFinset (Finset.univ : Finset (LevyMaps.MapVertex R))).map
        (BGW.MetricMeasure.ScaledMetric.toScaled ci) {y} =
      (Fintype.card (LevyMaps.MapVertex R) : ENNReal)⁻¹ := by
  rw [Measure.map_apply (BGW.MetricMeasure.ScaledMetric.measurable_toScaled ci)
    (MeasurableSet.singleton y)]
  have hpre : (BGW.MetricMeasure.ScaledMetric.toScaled ci :
      LevyMaps.MapVertex R → BGW.MetricMeasure.ScaledMetric ci (LevyMaps.MapVertex R)) ⁻¹' {y} =
      {BGW.MetricMeasure.ScaledMetric.ofScaled ci y} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rfl
  rw [hpre, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.card_univ]

private noncomputable def cyclesEquivMapVertex {n : ℕ} (m : PointedMap n) :
    Cycles m.vertex ≃ LevyMaps.MapVertex (toRaw m) :=
  { toFun := fun u => ⟨u⟩
    invFun := fun v => v.orbit
    left_inv := fun _ => rfl
    right_inv := fun v => by cases v; rfl }

private theorem rescaledMap_measuredIsometry {n : ℕ} (r : ℝ) (hr : 0 < r)
    (m : PointedMap n) :
    BGW.MetricMeasure.CompactMeasuredSpace.MeasuredIsometry
      (rescaledMap r hr m).toLib
      (BGW.MetricMeasure.CompactMeasuredSpace.scale (√(2 * r))⁻¹ (by positivity)
        (LevyMaps.rawMapSpace (toRaw m))) := by
  let R := toRaw m
  let c : ℝ := (√(2 * r))⁻¹
  have hc : 0 < c := by positivity
  let ci : Set.Ioi (0 : ℝ) := ⟨c, by simpa using hc⟩
  let X := (rescaledMap r hr m).toLib
  let Y := BGW.MetricMeasure.CompactMeasuredSpace.scale c hc (LevyMaps.rawMapSpace R)
  let e : X ≃ᵢ Y :=
    { toEquiv :=
        { toFun := fun u =>
            BGW.MetricMeasure.ScaledMetric.toScaled ci
              (⟨u⟩ : LevyMaps.MapVertex R)
          invFun := fun y =>
            (BGW.MetricMeasure.ScaledMetric.ofScaled ci y).orbit
          left_inv := fun _ => rfl
          right_inv := fun y => by cases y; rfl }
      isometry_toFun := by
        apply Isometry.of_dist_eq
        intro u v
        change dist
            (BGW.MetricMeasure.ScaledMetric.toScaled ci (⟨u⟩ : LevyMaps.MapVertex R))
            (BGW.MetricMeasure.ScaledMetric.toScaled ci (⟨v⟩ : LevyMaps.MapVertex R)) =
          (rescaledMetric r hr m).dist u v
        rw [BGW.MetricMeasure.ScaledMetric.dist_toScaled]
        change c * (BGW.RandomMaps.mapSimpleGraph R.rotation).dist u v =
          c * (vertexGraph m.edge m.vertex).dist u v
        rw [mapSimpleGraph_dist_eq_vertexGraph m u v] }
  refine ⟨e, ?_⟩
  change (X.law : Measure X).map e = (Y.law : Measure Y)
  let maps12YCountable : Countable Y :=
    Countable.of_equiv (Cycles m.vertex) e.symm.toEquiv.symm
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply e.continuous.measurable (MeasurableSet.singleton y)]
  have hpre : e ⁻¹' {y} = {e.symm y} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact (e.symm_apply_apply u).symm.trans (by rw [h])
    · intro h
      rw [h]
      exact e.apply_symm_apply y
  rw [hpre]
  have hX : (X.law : Measure X) {e.symm y} =
      (Fintype.card (Cycles m.vertex) : ENNReal)⁻¹ := by
    have hlaw : (X.law : Measure X) = (rescaledMap r hr m).law := rfl
    rw [hlaw]
    exact rescaledMap_law_singleton r hr m (e.symm y)
  have hcard : Fintype.card (LevyMaps.MapVertex R) = Fintype.card (Cycles m.vertex) :=
    (Fintype.card_congr (cyclesEquivMapVertex m)).symm
  have hY : (Y.law : Measure Y) {y} =
      (Fintype.card (Cycles m.vertex) : ENNReal)⁻¹ := by
    let y' : BGW.MetricMeasure.ScaledMetric ci (LevyMaps.MapVertex R) := y
    have hlaw : (Y.law : Measure Y) =
        ((Measure.uniformOfFinset (Finset.univ : Finset (LevyMaps.MapVertex R))).map
          (BGW.MetricMeasure.ScaledMetric.toScaled ci) :
            Measure (BGW.MetricMeasure.ScaledMetric ci (LevyMaps.MapVertex R))) := rfl
    have h1 : (Y.law : Measure Y) {y} = (Y.law : Measure Y) {y'} := rfl
    have h2 : (Y.law : Measure Y) {y'} =
        ((Measure.uniformOfFinset (Finset.univ : Finset (LevyMaps.MapVertex R))).map
          (BGW.MetricMeasure.ScaledMetric.toScaled ci) :
            Measure (BGW.MetricMeasure.ScaledMetric ci (LevyMaps.MapVertex R))) {y'} :=
      congrArg (fun μ => μ {y'}) hlaw
    rw [h1, h2, uniformScaled_law_singleton ci R y', hcard]
  rw [hX, hY]

/-- The maps of the library are the maps with numbered oriented edges up to renumbering, with the same face
degrees and the same rescaled measured spaces. -/
theorem exists_toLib (n : ℕ) : ∃ π : PointedMap n → LevyMaps.PointedMap n, Function.Surjective π ∧
    (∀ m m', π m = π m' ↔ SameMap m m') ∧ (∀ m, LevyMaps.faceDegrees (π m) = faceDegrees m) ∧
    ∀ (r : ℝ) (hr : 0 < r) (m : PointedMap n), (rescaledMap r hr m).toClass =
      MeasuredGHSpace.scale (√(2 * r))⁻¹ (by positivity) (LevyMaps.mapSpace (π m)) := by
  refine ⟨mapClass n, mapClass_surjective n, ?_, ?_, ?_⟩
  · intro m m'
    exact mapClass_eq_iff m m'
  · intro m
    exact faceDegrees_mapClass m
  · intro r hr m
    change toMeasuredGHSpace (rescaledMap r hr m).toLib =
      MeasuredGHSpace.scale (√(2 * r))⁻¹ (by positivity)
        (LevyMaps.mapSpace (BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw (toRaw m)))
    rw [mapSpace_ofRaw (toRaw m),
      BGW.MetricMeasure.MeasuredGHSpace.scale_toMeasuredGHSpace]
    exact (BGW.MetricMeasure.MeasuredGHSpace.toMeasuredGHSpace_eq_iff _ _).mpr
      (rescaledMap_measuredIsometry r hr m)

end LevyMaps.Challenge12
