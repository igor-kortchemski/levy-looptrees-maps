module

public import LevyMaps.Statements.MapLimitDefinitions

/-!
# Distances between uniform vertices of a finite map
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

private noncomputable instance finiteMapLawsPointedMapFinite (n : ℕ) :
    Finite (PointedMap n) :=
  BGW.RandomMaps.OrientedRootedPointedBipartiteMap.instFinite n

private noncomputable instance finiteMapLawsPointedMapFintype (n : ℕ) :
    Fintype (PointedMap n) :=
  Fintype.ofFinite _

private noncomputable instance finiteMapLawsRootedMapFinite (n : ℕ) :
    Finite (OrientedRootedBipartiteMap n) :=
  BGW.RandomMaps.OrientedRootedBipartiteMap.instFinite n

private noncomputable instance finiteMapLawsRootedMapFintype (n : ℕ) :
    Fintype (OrientedRootedBipartiteMap n) :=
  Fintype.ofFinite _

private theorem finiteMapLawsSameCycleMapAux {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (he : ∀ d, e (f d) = g (e d)) {a b : D}
    (hab : f.SameCycle a b) : g.SameCycle (e a) (e b) := by
  obtain ⟨i, hi⟩ := hab
  refine ⟨i, ?_⟩
  have hepow (j : ℤ) (d : D) : e ((f ^ j) d) = (g ^ j) (e d) := by
    induction j using Int.induction_on generalizing d with
    | zero => rfl
    | succ j ih =>
      simpa only [zpow_add_one, Equiv.Perm.mul_apply, he d] using ih (f d)
    | pred j ih =>
      have hsymm : e (f⁻¹ d) = g⁻¹ (e d) := by
        apply g.injective
        rw [← he]
        simp
      simpa only [zpow_sub_one, Equiv.Perm.mul_apply, hsymm] using ih (f⁻¹ d)
  rw [← hepow]
  exact congrArg e hi

private def finiteMapLawsOrbitMapAux {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (he : ∀ d, e (f d) = g (e d)) : OrbitClass f → OrbitClass g :=
  Quotient.map (fun d => e d) (fun _ _ hab => finiteMapLawsSameCycleMapAux e he hab)

private theorem finiteMapLawsOrbitMapAux_trans {D E F : Type*}
    {f : Equiv.Perm D} {g : Equiv.Perm E} {h : Equiv.Perm F}
    (e : D ≃ E) (he : ∀ d, e (f d) = g (e d))
    (e' : E ≃ F) (he' : ∀ d, e' (g d) = h (e' d)) (x : OrbitClass f) :
    finiteMapLawsOrbitMapAux e' he' (finiteMapLawsOrbitMapAux e he x) =
      finiteMapLawsOrbitMapAux (e.trans e') (fun d => by
        simp only [Equiv.trans_apply]
        rw [← he', ← he]) x := by
  induction x using Quotient.inductionOn with
  | _ d => rfl

private theorem finiteMapLawsOrbitMapAux_symm {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (he : ∀ d, e (f d) = g (e d))
    (he' : ∀ d, e.symm (g d) = f (e.symm d)) (x : OrbitClass f) :
    finiteMapLawsOrbitMapAux e.symm he' (finiteMapLawsOrbitMapAux e he x) = x := by
  rw [finiteMapLawsOrbitMapAux_trans]
  induction x using Quotient.inductionOn with
  | _ d => apply Quotient.sound; simp

private def finiteMapLawsOrbitEquivOfCommute {D : Type*} {f g : Equiv.Perm D} (e : D ≃ D)
    (he : ∀ d, e (f d) = g (e d)) : OrbitClass f ≃ OrbitClass g :=
  let hs : ∀ d, e.symm (g d) = f (e.symm d) := by
    intro d
    apply e.injective
    simp [he]
  { toFun := finiteMapLawsOrbitMapAux e he
    invFun := finiteMapLawsOrbitMapAux e.symm hs
    left_inv := finiteMapLawsOrbitMapAux_symm e he hs
    right_inv := finiteMapLawsOrbitMapAux_symm e.symm hs he }

private lemma finiteMapLawsOrbitEquivOfCommute_apply {D : Type*} {f g : Equiv.Perm D}
    (e : D ≃ D) (he : ∀ d, e (f d) = g (e d)) (d : D) :
    finiteMapLawsOrbitEquivOfCommute e he (orbit f d) = orbit g (e d) :=
  rfl

private theorem finiteMapLawsMapAdj_orbitEquiv_iff {m : ℕ} {R S : BDGJSRotationSystem m}
    (e : Fin (2 * m) ≃ Fin (2 * m))
    (hα : ∀ d, e (R.edge d) = S.edge (e d))
    (hσ : ∀ d, e (R.vertex d) = S.vertex (e d)) (v w : OrbitClass R.vertex) :
    mapAdj S (finiteMapLawsOrbitEquivOfCommute e hσ v)
        (finiteMapLawsOrbitEquivOfCommute e hσ w) ↔ mapAdj R v w := by
  let E := finiteMapLawsOrbitEquivOfCommute e hσ
  rw [mapAdj_iff, mapAdj_iff]
  induction v using Quotient.inductionOn with
  | _ d =>
    induction w using Quotient.inductionOn with
    | _ f =>
      constructor
      · rintro ⟨x, hx, hxe⟩
        refine ⟨e.symm x, ?_, ?_⟩
        · apply E.injective
          rw [finiteMapLawsOrbitEquivOfCommute_apply e hσ (e.symm x),
            Equiv.apply_symm_apply]
          exact hx
        · apply E.injective
          rw [finiteMapLawsOrbitEquivOfCommute_apply e hσ (R.edge (e.symm x)), hα,
            Equiv.apply_symm_apply]
          exact hxe
      · rintro ⟨x, hx, hxe⟩
        refine ⟨e x, ?_, ?_⟩
        · have hxE := congrArg E hx
          simpa only [E, finiteMapLawsOrbitEquivOfCommute_apply e hσ x] using hxE
        · rw [show S.edge (e x) = e (R.edge x) from (hα x).symm]
          have hxeE := congrArg E hxe
          simpa only [E, finiteMapLawsOrbitEquivOfCommute_apply e hσ (R.edge x)] using hxeE

private theorem finiteMapLawsSimpleGraph_dist_eq_of_iso {V W : Type*} {G : SimpleGraph V}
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

private noncomputable def finiteMapLawsIsoDartEquiv {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) : Fin (2 * m) ≃ Fin (2 * m) :=
  Classical.choose ((OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff).mp h)

private theorem finiteMapLawsIso_edge {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) (d : Fin (2 * m)) :
    finiteMapLawsIsoDartEquiv h (R.rotation.edge d) =
      S.rotation.edge (finiteMapLawsIsoDartEquiv h d) :=
  (Classical.choose_spec ((OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff).mp h)).1 d

private theorem finiteMapLawsIso_vertex {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) (d : Fin (2 * m)) :
    finiteMapLawsIsoDartEquiv h (R.rotation.vertex d) =
      S.rotation.vertex (finiteMapLawsIsoDartEquiv h d) :=
  (Classical.choose_spec ((OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff).mp h)).2.1 d

private theorem finiteMapLawsIso_point {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) {d : Fin (2 * m)}
    (hd : orbit R.rotation.vertex d = R.point) :
    orbit S.rotation.vertex (finiteMapLawsIsoDartEquiv h d) = S.point :=
  (Classical.choose_spec ((OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff).mp h)).2.2.2 hd

private noncomputable def finiteMapLawsOrbitEquiv {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) :
    OrbitClass R.rotation.vertex ≃ OrbitClass S.rotation.vertex :=
  finiteMapLawsOrbitEquivOfCommute (finiteMapLawsIsoDartEquiv h) (finiteMapLawsIso_vertex h)

private lemma finiteMapLawsOrbitEquiv_point {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) :
    finiteMapLawsOrbitEquiv h R.point = S.point := by
  obtain ⟨d, hd⟩ := Quotient.exists_rep R.point
  rw [← hd]
  change finiteMapLawsOrbitEquivOfCommute (finiteMapLawsIsoDartEquiv h)
    (finiteMapLawsIso_vertex h) (orbit R.rotation.vertex d) = S.point
  rw [finiteMapLawsOrbitEquivOfCommute_apply]
  exact finiteMapLawsIso_point h hd

private lemma finiteMapLawsOrbitEquiv_dist {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) (u v : OrbitClass R.rotation.vertex) :
    (mapSimpleGraph S.rotation).dist (finiteMapLawsOrbitEquiv h u)
        (finiteMapLawsOrbitEquiv h v) =
      (mapSimpleGraph R.rotation).dist u v := by
  let e := finiteMapLawsIsoDartEquiv h
  have hα := finiteMapLawsIso_edge h
  have hσ := finiteMapLawsIso_vertex h
  let E := finiteMapLawsOrbitEquivOfCommute e hσ
  have hE : E = finiteMapLawsOrbitEquiv h := rfl
  have hadj : ∀ v w, (mapSimpleGraph S.rotation).Adj (E v) (E w) ↔
      (mapSimpleGraph R.rotation).Adj v w := by
    intro v w
    exact (mapSimpleGraph_adj S.rotation (E v) (E w)).trans
      ((mapAdj_iff S.rotation (E v) (E w)).symm.trans
        ((finiteMapLawsMapAdj_orbitEquiv_iff e hα hσ v w).trans
          ((mapAdj_iff R.rotation v w).trans
            (mapSimpleGraph_adj R.rotation v w).symm)))
  let giso : mapSimpleGraph R.rotation ≃g mapSimpleGraph S.rotation :=
    { toEquiv := E
      map_rel_iff' := by
        intro v w
        exact hadj v w }
  have hdist := finiteMapLawsSimpleGraph_dist_eq_of_iso (connected_mapSimpleGraph R)
    (connected_mapSimpleGraph S) giso u v
  change (mapSimpleGraph S.rotation).dist (finiteMapLawsOrbitEquiv h u)
      (finiteMapLawsOrbitEquiv h v) =
    (mapSimpleGraph R.rotation).dist u v at hdist
  exact hdist

private lemma finiteMapLawsMapVertex_dist_eq {m : ℕ} (R : RawOrientedPointedMap m)
    (u v : MapVertex R) :
    dist u v = ((mapSimpleGraph R.rotation).dist u.orbit v.orbit : ℝ) :=
  rfl

private noncomputable def finiteMapLawsVertexIsometry {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) : MapVertex R ≃ᵢ MapVertex S :=
  { toEquiv :=
      { toFun := fun u => ⟨finiteMapLawsOrbitEquiv h u.orbit⟩
        invFun := fun v => ⟨(finiteMapLawsOrbitEquiv h).symm v.orbit⟩
        left_inv := fun u => by cases u; simp
        right_inv := fun v => by cases v; simp }
    isometry_toFun := by
      apply Isometry.of_dist_eq
      intro u v
      rw [finiteMapLawsMapVertex_dist_eq S, finiteMapLawsMapVertex_dist_eq R]
      exact_mod_cast finiteMapLawsOrbitEquiv_dist h u.orbit v.orbit }

private lemma finiteMapLawsVertexIsometry_point {m : ℕ} {R S : RawOrientedPointedMap m}
    (h : RawOrientedMapIso R S) :
    finiteMapLawsVertexIsometry h (⟨R.point⟩ : MapVertex R) =
      (⟨S.point⟩ : MapVertex S) := by
  apply congrArg MapVertex.mk
  exact finiteMapLawsOrbitEquiv_point h

private theorem finiteMapLawsUniformOfFinsetMap {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Fintype α] [Fintype β]
    (e : α ≃ β) (he : Measurable e) :
    (Measure.uniformOfFinset (Finset.univ : Finset α)).map e =
      Measure.uniformOfFinset (Finset.univ : Finset β) := by
  have hcard : (Finset.univ : Finset α).card = (Finset.univ : Finset β).card := by
    simp [Fintype.card_congr e]
  have hmap : (Measure.uniformOfFinset (Finset.univ : Finset α)).map e =
      ∑ a ∈ (Finset.univ : Finset α),
        ((Finset.univ : Finset α).card : ℝ≥0∞)⁻¹ • Measure.dirac (e a) := by
    rw [Measure.uniformOfFinset, Measure.map_finset_sum he.aemeasurable]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Measure.map_smul _ he.aemeasurable, Measure.map_dirac' he]
  rw [hmap, Measure.uniformOfFinset]
  refine Finset.sum_nbij (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset β)) (fun a => e a) ?_ ?_ ?_ ?_
  · intro a _
    simp
  · intro a _ b _ h
    exact e.injective h
  · intro b _
    exact ⟨e.symm b, by simp, by simp⟩
  · intro a _
    rw [hcard]

private noncomputable def finiteMapLawsRawPairLaw {n : ℕ} (r : ℝ)
    (R : RawOrientedPointedMap n) : Measure ℝ :=
  ((Measure.uniformOfFinset (Finset.univ : Finset (MapVertex R))).prod
    (Measure.uniformOfFinset (Finset.univ : Finset (MapVertex R)))).map
      (fun p : MapVertex R × MapVertex R => dist p.1 p.2 / √(2 * r))

private noncomputable def finiteMapLawsRawPointLaw {n : ℕ} (r : ℝ)
    (R : RawOrientedPointedMap n) : Measure ℝ :=
  (Measure.uniformOfFinset (Finset.univ : Finset (MapVertex R))).map
    (fun u : MapVertex R => dist u (⟨R.point⟩ : MapVertex R) / √(2 * r))

private lemma finiteMapLawsRawPairLaw_congr {n : ℕ} {R S : RawOrientedPointedMap n}
    (r : ℝ) (h : RawOrientedMapIso R S) :
    finiteMapLawsRawPairLaw r R = finiteMapLawsRawPairLaw r S := by
  let e := finiteMapLawsVertexIsometry h
  let UR := Measure.uniformOfFinset (Finset.univ : Finset (MapVertex R))
  let US := Measure.uniformOfFinset (Finset.univ : Finset (MapVertex S))
  have heMeas : Measurable e := e.continuous.measurable
  have hU : UR.map e = US := finiteMapLawsUniformOfFinsetMap e.toEquiv heMeas
  let fR : MapVertex R × MapVertex R → ℝ := fun p => dist p.1 p.2 / √(2 * r)
  let fS : MapVertex S × MapVertex S → ℝ := fun p => dist p.1 p.2 / √(2 * r)
  have hfS : Measurable fS := by fun_prop
  have hpm : Measurable (Prod.map e e) := e.continuous.measurable.prodMap e.continuous.measurable
  have hcomp : fR = fS ∘ Prod.map e e := by
    funext p
    rcases p with ⟨u, v⟩
    change dist u v / √(2 * r) = dist (e u) (e v) / √(2 * r)
    rw [e.dist_eq u v]
  have hprod : (UR.prod UR).map (Prod.map e e) = US.prod US := by
    rw [← Measure.map_prod_map UR UR heMeas heMeas, hU]
  change (UR.prod UR).map fR = (US.prod US).map fS
  rw [hcomp, ← Measure.map_map hfS hpm, hprod]

private lemma finiteMapLawsRawPointLaw_congr {n : ℕ} {R S : RawOrientedPointedMap n}
    (r : ℝ) (h : RawOrientedMapIso R S) :
    finiteMapLawsRawPointLaw r R = finiteMapLawsRawPointLaw r S := by
  let e := finiteMapLawsVertexIsometry h
  let UR := Measure.uniformOfFinset (Finset.univ : Finset (MapVertex R))
  let US := Measure.uniformOfFinset (Finset.univ : Finset (MapVertex S))
  have heMeas : Measurable e := e.continuous.measurable
  have hU : UR.map e = US := finiteMapLawsUniformOfFinsetMap e.toEquiv heMeas
  let fR : MapVertex R → ℝ := fun u => dist u (⟨R.point⟩ : MapVertex R) / √(2 * r)
  let fS : MapVertex S → ℝ := fun u => dist u (⟨S.point⟩ : MapVertex S) / √(2 * r)
  have hfS : Measurable fS := by fun_prop
  have hpoint : e (⟨R.point⟩ : MapVertex R) = (⟨S.point⟩ : MapVertex S) :=
    finiteMapLawsVertexIsometry_point h
  have hcomp : fR = fS ∘ e := by
    funext u
    simp only [fR, fS, Function.comp_apply]
    rw [← hpoint, e.dist_eq u (⟨R.point⟩ : MapVertex R)]
  change UR.map fR = US.map fS
  rw [hcomp, ← Measure.map_map hfS heMeas, hU]

private lemma finiteMapLawsUniformOfFinset_apply_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (s : Set α) :
    Measure.uniformOfFinset (Finset.univ : Finset α) s =
      ∑ x : α, if x ∈ s then (Fintype.card α : ENNReal)⁻¹ else 0 := by
  classical
  rw [Measure.uniformOfFinset]
  rw [Measure.finsetSum_apply]
  simp [Measure.dirac_apply, Set.indicator, mul_ite]

private lemma finiteMapLawsRawPairLaw_apply {n : ℕ} (r : ℝ)
    (R : RawOrientedPointedMap n) {A : Set ℝ} (hA : MeasurableSet A) :
    finiteMapLawsRawPairLaw r R A =
      ∑ u : MapVertex R, ∑ v : MapVertex R,
        if dist u v / √(2 * r) ∈ A then
          (Fintype.card (MapVertex R) : ENNReal)⁻¹ *
            (Fintype.card (MapVertex R) : ENNReal)⁻¹
        else 0 := by
  let U := Measure.uniformOfFinset (Finset.univ : Finset (MapVertex R))
  let f : MapVertex R × MapVertex R → ℝ := fun p => dist p.1 p.2 / √(2 * r)
  have hf : Measurable f := by fun_prop
  have hpre : MeasurableSet (f ⁻¹' A) := hf hA
  change ((U.prod U).map f) A = _
  rw [Measure.map_apply hf hA]
  rw [Measure.prod_apply hpre]
  rw [lintegral_fintype]
  dsimp only [U]
  simp_rw [finiteMapLawsUniformOfFinset_apply_sum]
  simp [f, Finset.sum_mul]

private lemma finiteMapLawsRawPointLaw_apply {n : ℕ} (r : ℝ)
    (R : RawOrientedPointedMap n) {A : Set ℝ} (hA : MeasurableSet A) :
    finiteMapLawsRawPointLaw r R A =
      ∑ u : MapVertex R,
        if dist u (⟨R.point⟩ : MapVertex R) / √(2 * r) ∈ A then
          (Fintype.card (MapVertex R) : ENNReal)⁻¹
        else 0 := by
  let U := Measure.uniformOfFinset (Finset.univ : Finset (MapVertex R))
  let f : MapVertex R → ℝ := fun u => dist u (⟨R.point⟩ : MapVertex R) / √(2 * r)
  have hf : Measurable f := by fun_prop
  change (U.map f) A = _
  rw [Measure.map_apply hf hA]
  exact finiteMapLawsUniformOfFinset_apply_sum (f ⁻¹' A)

private def finiteMapLawsRawPoint {n : ℕ} (R : RawOrientedPointedMap n)
    (p : OrbitClass R.rotation.vertex) : RawOrientedPointedMap n :=
  { rotation := R.rotation, rootDart := R.rootDart, point := p }

private def finiteMapLawsRawPointVertexEquiv {n : ℕ} (R : RawOrientedPointedMap n)
    (p : OrbitClass R.rotation.vertex) :
    MapVertex R ≃ MapVertex (finiteMapLawsRawPoint R p) :=
  { toFun := fun u => ⟨u.orbit⟩
    invFun := fun u => ⟨u.orbit⟩
    left_inv := fun u => by cases u; rfl
    right_inv := fun u => by cases u; rfl }

private lemma finiteMapLawsRawPointVertexEquiv_dist {n : ℕ} (R : RawOrientedPointedMap n)
    (p : OrbitClass R.rotation.vertex) (u v : MapVertex R) :
    dist (finiteMapLawsRawPointVertexEquiv R p u)
        (finiteMapLawsRawPointVertexEquiv R p v) = dist u v :=
  rfl

private noncomputable def finiteMapLawsRawPointVertexIsometry {n : ℕ}
    (R : RawOrientedPointedMap n) (p : OrbitClass R.rotation.vertex) :
    MapVertex R ≃ᵢ MapVertex (finiteMapLawsRawPoint R p) :=
  { toEquiv := finiteMapLawsRawPointVertexEquiv R p
    isometry_toFun := Isometry.of_dist_eq
      (finiteMapLawsRawPointVertexEquiv_dist R p) }

private lemma finiteMapLawsRawPairLaw_rawPoint {n : ℕ} (r : ℝ)
    (R : RawOrientedPointedMap n) (p : OrbitClass R.rotation.vertex) :
    finiteMapLawsRawPairLaw r (finiteMapLawsRawPoint R p) =
      finiteMapLawsRawPairLaw r R := by
  let e := (finiteMapLawsRawPointVertexIsometry R p).symm
  let US := Measure.uniformOfFinset (Finset.univ :
    Finset (MapVertex (finiteMapLawsRawPoint R p)))
  let UR := Measure.uniformOfFinset (Finset.univ : Finset (MapVertex R))
  have heMeas : Measurable e := e.continuous.measurable
  have hU : US.map e = UR := finiteMapLawsUniformOfFinsetMap e.toEquiv heMeas
  let fS : MapVertex (finiteMapLawsRawPoint R p) ×
      MapVertex (finiteMapLawsRawPoint R p) → ℝ :=
    fun q => dist q.1 q.2 / √(2 * r)
  let fR : MapVertex R × MapVertex R → ℝ := fun q => dist q.1 q.2 / √(2 * r)
  have hfR : Measurable fR := by fun_prop
  have hpm : Measurable (Prod.map e e) :=
    e.continuous.measurable.prodMap e.continuous.measurable
  have hcomp : fS = fR ∘ Prod.map e e := by
    funext q
    rcases q with ⟨u, v⟩
    change dist u v / √(2 * r) = dist (e u) (e v) / √(2 * r)
    rw [e.dist_eq u v]
  have hprod : (US.prod US).map (Prod.map e e) = UR.prod UR := by
    rw [← Measure.map_prod_map US US heMeas heMeas, hU]
  change (US.prod US).map fS = (UR.prod UR).map fR
  rw [hcomp, ← Measure.map_map hfR hpm, hprod]

private lemma finiteMapLawsRawPointLaw_rawPoint_apply {n : ℕ} (r : ℝ)
    (R : RawOrientedPointedMap n) (p : OrbitClass R.rotation.vertex)
    {A : Set ℝ} (hA : MeasurableSet A) :
    finiteMapLawsRawPointLaw r (finiteMapLawsRawPoint R p) A =
      ∑ u : MapVertex R,
        if dist u (⟨p⟩ : MapVertex R) / √(2 * r) ∈ A then
          (Fintype.card (MapVertex R) : ENNReal)⁻¹
        else 0 := by
  let e := finiteMapLawsRawPointVertexEquiv R p
  have hcard : Fintype.card (MapVertex (finiteMapLawsRawPoint R p)) =
      Fintype.card (MapVertex R) := (Fintype.card_congr e).symm
  rw [finiteMapLawsRawPointLaw_apply r (finiteMapLawsRawPoint R p) hA]
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl ?_
  intro u _
  have hpt : e (⟨p⟩ : MapVertex R) =
      (⟨(finiteMapLawsRawPoint R p).point⟩ :
        MapVertex (finiteMapLawsRawPoint R p)) := rfl
  have hdist : dist (e u)
        (⟨(finiteMapLawsRawPoint R p).point⟩ :
          MapVertex (finiteMapLawsRawPoint R p)) =
      dist u (⟨p⟩ : MapVertex R) := by
    rw [← hpt]
    exact finiteMapLawsRawPointVertexEquiv_dist R p u (⟨p⟩ : MapVertex R)
  rw [hdist, hcard]

private theorem finiteMapLawsRootedDartIso_unique {m : ℕ} {R S : RawOrientedRootedMap m}
    {e f : Equiv.Perm (Fin (2 * m))}
    (he : (∀ d, e (R.rotation.edge d) = S.rotation.edge (e d)) ∧
      (∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d)) ∧ e R.rootDart = S.rootDart)
    (hf : (∀ d, f (R.rotation.edge d) = S.rotation.edge (f d)) ∧
      (∀ d, f (R.rotation.vertex d) = S.rotation.vertex (f d)) ∧ f R.rootDart = S.rootDart) :
    e = f := by
  apply Equiv.ext
  intro d
  obtain ⟨gs, hgs, hd⟩ := R.rotation.connected R.rootDart d
  have hstep (g : Equiv.Perm (Fin (2 * m))) (hg : g ∈ gs)
      (x : Fin (2 * m)) (hx : e x = f x) : e (g x) = f (g x) := by
    rcases hgs g hg with rfl | rfl | rfl | rfl
    · rw [he.1, hf.1, hx]
    · apply S.rotation.edge.injective
      rw [← he.1, ← hf.1]
      simp only [Equiv.apply_symm_apply, hx]
    · rw [he.2.1, hf.2.1, hx]
    · apply S.rotation.vertex.injective
      rw [← he.2.1, ← hf.2.1]
      simp only [Equiv.apply_symm_apply, hx]
  have hfold : ∀ (l : List (Equiv.Perm (Fin (2 * m)))) (x : Fin (2 * m)),
      l ⊆ gs → e x = f x →
        e (l.foldl (fun x g => g x) x) = f (l.foldl (fun x g => g x) x) := by
    intro l
    induction l with
    | nil => intro x _ hx; simpa using hx
    | cons g l ih =>
      intro x hl hx
      simp only [List.foldl_cons]
      apply ih
      · exact fun a ha => hl (List.mem_cons_of_mem g ha)
      · exact hstep g (hl List.mem_cons_self) x hx
  rw [← hd]
  exact hfold gs R.rootDart (fun _ h => h) (he.2.2.trans hf.2.2.symm)

private def finiteMapLawsChooseRawPoint {m : ℕ} (R : RawOrientedRootedMap m)
    (p : OrbitClass R.rotation.vertex) : RawOrientedPointedMap m :=
  { rotation := R.rotation, rootDart := R.rootDart, point := p }

private theorem finiteMapLawsChooseRawPoint_injective {m : ℕ} (R : RawOrientedRootedMap m) :
    Function.Injective
      (fun p => OrientedRootedPointedBipartiteMap.ofRaw
        (finiteMapLawsChooseRawPoint R p)) := by
  intro p q h
  obtain ⟨e, hα, hσ, hr, hp⟩ :=
    (OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff).mp
      ((OrientedRootedPointedBipartiteMap.ofRaw_eq_iff).mp h)
  have he : e = Equiv.refl _ := finiteMapLawsRootedDartIso_unique
    (R := R) (S := R) ⟨hα, hσ, hr⟩ ⟨fun _ => rfl, fun _ => rfl, rfl⟩
  subst e
  obtain ⟨d, hd⟩ := Quotient.exists_rep p
  exact hd.symm.trans (hp hd)

private lemma finiteMapLawsForgetPoint_chooseRawPoint {m : ℕ}
    (R : RawOrientedRootedMap m) (p : OrbitClass R.rotation.vertex) :
    forgetPoint (OrientedRootedPointedBipartiteMap.ofRaw
      (finiteMapLawsChooseRawPoint R p)) = OrientedRootedBipartiteMap.ofRaw R := by
  rw [forgetPoint_ofRaw]
  refine OrientedRootedBipartiteMap.ofRaw_eq_iff.mpr ?_
  exact (OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff).mpr
    ⟨Equiv.refl _, by simp [finiteMapLawsChooseRawPoint],
      by simp [finiteMapLawsChooseRawPoint], by simp [finiteMapLawsChooseRawPoint]⟩

private noncomputable def finiteMapLawsForgetPointRawFibreEquiv {m : ℕ}
    (R : RawOrientedRootedMap m) :
    OrbitClass R.rotation.vertex ≃
      {P : PointedMap m // forgetPoint P = OrientedRootedBipartiteMap.ofRaw R} := by
  let f (p : OrbitClass R.rotation.vertex) :
      {P : PointedMap m // forgetPoint P = OrientedRootedBipartiteMap.ofRaw R} :=
    ⟨OrientedRootedPointedBipartiteMap.ofRaw (finiteMapLawsChooseRawPoint R p),
      finiteMapLawsForgetPoint_chooseRawPoint R p⟩
  refine Equiv.ofBijective f
    ⟨fun _ _ h => finiteMapLawsChooseRawPoint_injective R (congrArg Subtype.val h), ?_⟩
  rintro ⟨P, h⟩
  obtain ⟨S, rfl⟩ := OrientedRootedPointedBipartiteMap.ofRaw_surjective P
  simp only [forgetPoint_ofRaw] at h
  obtain ⟨e, hα, hσ, hr⟩ :=
    (OrientedRootedBipartiteMap.rawOrientedRootedMapIso_iff).mp
      (OrientedRootedBipartiteMap.ofRaw_eq_iff.mp h)
  have hα' : ∀ d, e (S.rotation.edge d) = R.rotation.edge (e d) := by
    simpa only [RawOrientedPointedMap.forgetPoint_rotation] using hα
  have hσ' : ∀ d, e (S.rotation.vertex d) = R.rotation.vertex (e d) := by
    simpa only [RawOrientedPointedMap.forgetPoint_rotation] using hσ
  have hr' : e S.rootDart = R.rootDart := by
    simpa only [RawOrientedPointedMap.forgetPoint_rootDart] using hr
  let E := finiteMapLawsOrbitEquivOfCommute e hσ'
  let p : OrbitClass R.rotation.vertex := E S.point
  refine ⟨p, Subtype.ext ?_⟩
  have hp : ∀ ⦃d⦄, orbit S.rotation.vertex d = S.point →
      orbit R.rotation.vertex (e d) = p := by
    intro d hd
    have hE := finiteMapLawsOrbitEquivOfCommute_apply e hσ' d
    rw [hd] at hE
    exact hE.symm
  have hiso : RawOrientedMapIso S (finiteMapLawsChooseRawPoint R p) :=
    (OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff).mpr
      ⟨e, hα', hσ', hr', hp⟩
  exact (OrientedRootedPointedBipartiteMap.ofRaw_eq_iff.mpr hiso).symm

private def finiteMapLawsRootedBase {m : ℕ} (R : RawOrientedRootedMap m) :
    RawOrientedPointedMap m :=
  finiteMapLawsChooseRawPoint R (orbit R.rotation.vertex R.rootDart)

private noncomputable def finiteMapLawsFibreEquiv {m : ℕ} (R : RawOrientedRootedMap m) :
    MapVertex (finiteMapLawsRootedBase R) ≃
      {P : PointedMap m // forgetPoint P = OrientedRootedBipartiteMap.ofRaw R} :=
  let e := finiteMapLawsForgetPointRawFibreEquiv R
  { toFun := fun u => e u.orbit
    invFun := fun P => ⟨e.symm P⟩
    left_inv := fun u => by
      cases u
      exact congrArg MapVertex.mk (e.symm_apply_apply _)
    right_inv := fun P => e.apply_symm_apply P }

private lemma finiteMapLawsOfRaw_raw {n : ℕ} (m : PointedMap n) :
    OrientedRootedPointedBipartiteMap.ofRaw m.raw = m := by
  simpa [PointedMap.raw] using
    Classical.choose_spec (OrientedRootedPointedBipartiteMap.ofRaw_surjective m)

private lemma finiteMapLawsRawPairLaw_ofRaw {n : ℕ} (r : ℝ)
    (m : PointedMap n) (R : RawOrientedPointedMap n)
    (h : OrientedRootedPointedBipartiteMap.ofRaw R = m) :
    finiteMapLawsRawPairLaw r m.raw = finiteMapLawsRawPairLaw r R := by
  have hraw : OrientedRootedPointedBipartiteMap.ofRaw m.raw =
      OrientedRootedPointedBipartiteMap.ofRaw R := by
    rw [finiteMapLawsOfRaw_raw m, h]
  exact finiteMapLawsRawPairLaw_congr r
    ((OrientedRootedPointedBipartiteMap.ofRaw_eq_iff).mp hraw)

private lemma finiteMapLawsRawPointLaw_ofRaw {n : ℕ} (r : ℝ)
    (m : PointedMap n) (R : RawOrientedPointedMap n)
    (h : OrientedRootedPointedBipartiteMap.ofRaw R = m) :
    finiteMapLawsRawPointLaw r m.raw = finiteMapLawsRawPointLaw r R := by
  have hraw : OrientedRootedPointedBipartiteMap.ofRaw m.raw =
      OrientedRootedPointedBipartiteMap.ofRaw R := by
    rw [finiteMapLawsOfRaw_raw m, h]
  exact finiteMapLawsRawPointLaw_congr r
    ((OrientedRootedPointedBipartiteMap.ofRaw_eq_iff).mp hraw)

private lemma finiteMapLawsFibreSum_eq {n : ℕ} (r : ℝ)
    (R : RawOrientedRootedMap n) {A : Set ℝ} (hA : MeasurableSet A) :
    ∑ P : {P : PointedMap n // forgetPoint P = OrientedRootedBipartiteMap.ofRaw R},
        finiteMapLawsRawPairLaw r P.1.raw A =
      ∑ P : {P : PointedMap n // forgetPoint P = OrientedRootedBipartiteMap.ofRaw R},
        finiteMapLawsRawPointLaw r P.1.raw A := by
  let B := finiteMapLawsRootedBase R
  let e := finiteMapLawsFibreEquiv R
  let c : ENNReal := (Fintype.card (MapVertex B) : ENNReal)
  have hc0 : c ≠ 0 := by
    dsimp only [c]
    simp [Fintype.card_ne_zero]
  have hctop : c ≠ ⊤ := by
    dsimp only [c]
    exact ENNReal.natCast_ne_top _
  have hcinv : c * c⁻¹ = 1 := ENNReal.mul_inv_cancel hc0 hctop
  have hpair (P : {P : PointedMap n //
      forgetPoint P = OrientedRootedBipartiteMap.ofRaw R}) :
      finiteMapLawsRawPairLaw r P.1.raw A =
        finiteMapLawsRawPairLaw r
          (finiteMapLawsRawPoint B (e.symm P).orbit) A := by
    have hP : OrientedRootedPointedBipartiteMap.ofRaw
        (finiteMapLawsRawPoint B (e.symm P).orbit) = P.1 :=
      congrArg Subtype.val (e.apply_symm_apply P)
    exact congrArg (fun ν : Measure ℝ => ν A)
      (finiteMapLawsRawPairLaw_ofRaw r P.1
        (finiteMapLawsRawPoint B (e.symm P).orbit) hP)
  have hpoint (P : {P : PointedMap n //
      forgetPoint P = OrientedRootedBipartiteMap.ofRaw R}) :
      finiteMapLawsRawPointLaw r P.1.raw A =
        finiteMapLawsRawPointLaw r
          (finiteMapLawsRawPoint B (e.symm P).orbit) A := by
    have hP : OrientedRootedPointedBipartiteMap.ofRaw
        (finiteMapLawsRawPoint B (e.symm P).orbit) = P.1 :=
      congrArg Subtype.val (e.apply_symm_apply P)
    exact congrArg (fun ν : Measure ℝ => ν A)
      (finiteMapLawsRawPointLaw_ofRaw r P.1
        (finiteMapLawsRawPoint B (e.symm P).orbit) hP)
  have hsumPair :
      (∑ P : {P : PointedMap n //
        forgetPoint P = OrientedRootedBipartiteMap.ofRaw R},
          finiteMapLawsRawPairLaw r P.1.raw A) =
        ∑ u : MapVertex B, finiteMapLawsRawPairLaw r B A := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [hpair (e u)]
    simp only [Equiv.symm_apply_apply]
    rw [finiteMapLawsRawPairLaw_rawPoint]
  have hsumPoint :
      (∑ P : {P : PointedMap n //
        forgetPoint P = OrientedRootedBipartiteMap.ofRaw R},
          finiteMapLawsRawPointLaw r P.1.raw A) =
        ∑ u : MapVertex B, ∑ v : MapVertex B,
          if dist v u / √(2 * r) ∈ A then c⁻¹ else 0 := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [hpoint (e u)]
    simp only [Equiv.symm_apply_apply]
    rw [finiteMapLawsRawPointLaw_rawPoint_apply r B u.orbit hA]
  rw [hsumPair, hsumPoint]
  have hconst : (∑ u : MapVertex B, finiteMapLawsRawPairLaw r B A) =
      c * finiteMapLawsRawPairLaw r B A := by
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hconst, finiteMapLawsRawPairLaw_apply r B hA]
  calc
    c * ∑ v : MapVertex B, ∑ w : MapVertex B,
        (if dist v w / √(2 * r) ∈ A then c⁻¹ * c⁻¹ else 0)
      = ∑ v : MapVertex B, ∑ w : MapVertex B,
          c * (if dist v w / √(2 * r) ∈ A then c⁻¹ * c⁻¹ else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro v _
        rw [Finset.mul_sum]
    _ = ∑ v : MapVertex B, ∑ w : MapVertex B,
          if dist v w / √(2 * r) ∈ A then c⁻¹ else 0 := by
        refine Finset.sum_congr rfl ?_
        intro v _
        refine Finset.sum_congr rfl ?_
        intro w _
        by_cases h : dist v w / √(2 * r) ∈ A
        · rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, hcinv, one_mul]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    _ = ∑ u : MapVertex B, ∑ v : MapVertex B,
          if dist v u / √(2 * r) ∈ A then c⁻¹ else 0 := by
        rw [Finset.sum_comm]

/-- The uniform measure on the vertices of a map. -/
def uniformMapVertices {n : ℕ} (m : PointedMap n) : Measure (MapVertex m.raw) :=
  Measure.uniformOfFinset Finset.univ

/-- The law of the rescaled distance between two independent uniform vertices. -/
def finiteMapPairLaw {n : ℕ} (μ : Measure (PointedMap n)) (r : ℝ) : Measure ℝ :=
  μ.bind fun m => ((uniformMapVertices m).prod (uniformMapVertices m)).map
    (fun p => dist p.1 p.2 / √(2 * r))

/-- The law of the rescaled distance between a uniform vertex and the distinguished vertex. -/
def finiteMapPointLaw {n : ℕ} (μ : Measure (PointedMap n)) (r : ℝ) : Measure ℝ :=
  μ.bind fun m => (uniformMapVertices m).map
    (fun u => dist u (⟨m.raw.point⟩ : MapVertex m.raw) / √(2 * r))

private lemma finiteMapLawsPairLaw_apply_eq_sum {n : ℕ} (μ : Measure (PointedMap n))
    (r : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    finiteMapPairLaw μ r A =
      ∑ m : PointedMap n, finiteMapLawsRawPairLaw r m.raw A * μ {m} := by
  change (μ.bind (fun m => finiteMapLawsRawPairLaw r m.raw)) A = _
  rw [Measure.bind_apply hA AEMeasurable.of_discrete]
  rw [lintegral_fintype]

private lemma finiteMapLawsPointLaw_apply_eq_sum {n : ℕ} (μ : Measure (PointedMap n))
    (r : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    finiteMapPointLaw μ r A =
      ∑ m : PointedMap n, finiteMapLawsRawPointLaw r m.raw A * μ {m} := by
  change (μ.bind (fun m => finiteMapLawsRawPointLaw r m.raw)) A = _
  rw [Measure.bind_apply hA AEMeasurable.of_discrete]
  rw [lintegral_fintype]

private lemma finiteMapLawsFaceDegrees_rawPoint {n : ℕ} (R : RawOrientedPointedMap n)
    (p : OrbitClass R.rotation.vertex) :
    faceDegrees (OrientedRootedPointedBipartiteMap.ofRaw (finiteMapLawsRawPoint R p)) =
      faceDegrees (OrientedRootedPointedBipartiteMap.ofRaw R) := by
  dsimp only [faceDegrees]
  rw [OrientedRootedPointedBipartiteMap.elim_ofRaw,
    OrientedRootedPointedBipartiteMap.elim_ofRaw]
  rfl

private lemma finiteMapLawsMeasure_fibre_const {n : ℕ} (μ : Measure (PointedMap n))
    (hμ : DependsOnFaceDegrees μ) (R : RawOrientedRootedMap n)
    {m : PointedMap n}
    (hm : forgetPoint m = OrientedRootedBipartiteMap.ofRaw R) :
    μ {m} =
      μ {OrientedRootedPointedBipartiteMap.ofRaw (finiteMapLawsRootedBase R)} := by
  let B := finiteMapLawsRootedBase R
  let e := finiteMapLawsFibreEquiv R
  let P : {P : PointedMap n //
      forgetPoint P = OrientedRootedBipartiteMap.ofRaw R} := ⟨m, hm⟩
  let u : MapVertex B := e.symm P
  have hm_eq : m = OrientedRootedPointedBipartiteMap.ofRaw
      (finiteMapLawsRawPoint B u.orbit) := by
    exact (congrArg Subtype.val (e.apply_symm_apply P)).symm
  have hface : faceDegrees m = faceDegrees
      (OrientedRootedPointedBipartiteMap.ofRaw B) := by
    rw [hm_eq]
    exact finiteMapLawsFaceDegrees_rawPoint B u.orbit
  exact hμ m (OrientedRootedPointedBipartiteMap.ofRaw B) hface

/-- The distinguished vertex is a uniform vertex, independent of another one. -/
theorem finiteMapPairLaw_eq_pointLaw {n : ℕ} (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] (hμ : DependsOnFaceDegrees μ) (r : ℝ) :
    finiteMapPairLaw μ r = finiteMapPointLaw μ r := by
  classical
  ext A hA
  rw [finiteMapLawsPairLaw_apply_eq_sum μ r hA,
    finiteMapLawsPointLaw_apply_eq_sum μ r hA]
  let f : PointedMap n → OrientedRootedBipartiteMap n := fun m => forgetPoint m
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv f)
    (fun m => finiteMapLawsRawPairLaw r m.raw A * μ {m})]
  rw [Fintype.sum_sigma]
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv f)
    (fun m => finiteMapLawsRawPointLaw r m.raw A * μ {m})]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro U _
  obtain ⟨R, rfl⟩ := OrientedRootedBipartiteMap.ofRaw_surjective U
  simp only [Equiv.sigmaFiberEquiv_apply]
  let B := finiteMapLawsRootedBase R
  let b : ENNReal := μ {OrientedRootedPointedBipartiteMap.ofRaw B}
  have hweight : ∀ P : {P : PointedMap n //
      forgetPoint P = OrientedRootedBipartiteMap.ofRaw R}, μ {P.1} = b := by
    intro P
    exact finiteMapLawsMeasure_fibre_const μ hμ R P.2
  have hleft :
      (∑ P : {P : PointedMap n //
        forgetPoint P = OrientedRootedBipartiteMap.ofRaw R},
          finiteMapLawsRawPairLaw r P.1.raw A * μ {P.1}) =
        (∑ P : {P : PointedMap n //
          forgetPoint P = OrientedRootedBipartiteMap.ofRaw R},
            finiteMapLawsRawPairLaw r P.1.raw A) * b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro P _
    rw [hweight P]
  have hright :
      (∑ P : {P : PointedMap n //
        forgetPoint P = OrientedRootedBipartiteMap.ofRaw R},
          finiteMapLawsRawPointLaw r P.1.raw A * μ {P.1}) =
        (∑ P : {P : PointedMap n //
          forgetPoint P = OrientedRootedBipartiteMap.ofRaw R},
            finiteMapLawsRawPointLaw r P.1.raw A) * b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro P _
    rw [hweight P]
  rw [hleft, hright, finiteMapLawsFibreSum_eq r R hA]

end LevyMaps
