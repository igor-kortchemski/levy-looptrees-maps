module

public import LevyMaps.Statements.Definitions
public import BGW.MetricMeasure.MeasuredScaling
public import BGW.RandomMaps.LabelledMobile
public import BGW.RandomMaps.MapComputation
public import BGW.RandomMaps.PlanarRotationComparison
public import BGW.Skorokhod.VervaatStep
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Definitions for Theorem 1.2

Random rooted pointed bipartite plane maps whose law depends only on the face degrees, their coding
bridge, and their rescaled metric measure spaces, as in Sections 2.1 and 2.3 of the paper.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open MeasureTheory Measure BGW.Skorokhod BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval Classical

/-- Rooted pointed bipartite plane maps with `n` edges: connected bipartite maps on the sphere, with
an oriented root edge and a distinguished vertex, up to orientation-preserving isomorphism. -/
def PointedMap (n : ℕ) : Type := OrientedRootedPointedBipartiteMap n

/-- Every set of maps is measurable. -/
instance PointedMap.instMeasurableSpace (n : ℕ) : MeasurableSpace (PointedMap n) := ⊤

/-- Every set of permutations is measurable. -/
instance instMeasurableSpacePermFin (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- The degrees of the faces, with multiplicity. -/
def rawFaceDegrees {n : ℕ} (R : RawOrientedPointedMap n) : Multiset ℕ :=
  (Finset.univ : Finset (OrbitClass (facePerm R.rotation))).val.map faceDegree

private theorem sameCycle_map_aux {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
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

private def orbitMapAux {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (he : ∀ d, e (f d) = g (e d)) : OrbitClass f → OrbitClass g :=
  Quotient.map (fun d => e d) (fun _ _ hab => sameCycle_map_aux e he hab)

private theorem orbitMapAux_trans {D E F : Type*}
    {f : Equiv.Perm D} {g : Equiv.Perm E} {h : Equiv.Perm F}
    (e : D ≃ E) (he : ∀ d, e (f d) = g (e d))
    (e' : E ≃ F) (he' : ∀ d, e' (g d) = h (e' d)) (x : OrbitClass f) :
    orbitMapAux e' he' (orbitMapAux e he x) =
      orbitMapAux (e.trans e') (fun d => by
        simp only [Equiv.trans_apply]
        rw [← he', ← he]) x := by
  induction x using Quotient.inductionOn with
  | _ d => rfl

private theorem orbitMapAux_symm {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (he : ∀ d, e (f d) = g (e d))
    (he' : ∀ d, e.symm (g d) = f (e.symm d)) (x : OrbitClass f) :
    orbitMapAux e.symm he' (orbitMapAux e he x) = x := by
  rw [orbitMapAux_trans]
  induction x using Quotient.inductionOn with
  | _ d => apply Quotient.sound; simp

private def orbitEquivOfCommute {D : Type*} {f g : Equiv.Perm D} (e : D ≃ D)
    (he : ∀ d, e (f d) = g (e d)) : OrbitClass f ≃ OrbitClass g :=
  let hs : ∀ d, e.symm (g d) = f (e.symm d) := by
    intro d
    apply e.injective
    simp [he]
  { toFun := orbitMapAux e he
    invFun := orbitMapAux e.symm hs
    left_inv := orbitMapAux_symm e he hs
    right_inv := orbitMapAux_symm e.symm hs he }

private lemma orbitMapAux_apply {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}
    (e : D ≃ E) (he : ∀ d, e (f d) = g (e d)) (d : D) :
    orbitMapAux e he (orbit f d) = orbit g (e d) := by
  simp only [orbitMapAux, orbit, Quotient.map_mk]

private lemma orbitEquivOfCommute_apply {D : Type*} {f g : Equiv.Perm D} (e : D ≃ D)
    (he : ∀ d, e (f d) = g (e d)) (d : D) :
    orbitEquivOfCommute e he (orbit f d) = orbit g (e d) :=
  orbitMapAux_apply e he d

private lemma orbit_fiber_card_eq {D : Type*} {f g : Equiv.Perm D} (e : D ≃ D)
    (he : ∀ d, e (f d) = g (e d)) (F : OrbitClass f) :
    Nat.card {d : D // orbit f d = F} =
      Nat.card {d : D // orbit g d = orbitEquivOfCommute e he F} := by
  let E := orbitEquivOfCommute e he
  induction F using Quotient.inductionOn with
  | _ d0 =>
    apply Nat.card_congr
    refine e.subtypeEquiv ?_
    intro d
    change (orbit f d = orbit f d0) ↔
      (orbit g (e d) = E (orbit f d0))
    have hEd : E (orbit f d) = orbit g (e d) := orbitEquivOfCommute_apply e he d
    rw [← hEd]
    exact E.injective.eq_iff.symm

private lemma BDGJS_toPlanar_edge {m : ℕ} (R : BDGJSRotationSystem m) :
    R.toPlanar.edge = R.edge := by
  let e := bipartitePlanarRotationEquiv m
  have h := congrArg (fun S : BDGJSRotationSystem m => S.edge) (e.apply_symm_apply R)
  simpa only [e, bipartitePlanarRotationEquiv_apply_edge,
    bipartitePlanarRotationEquiv_symm_apply_val] using h

private lemma BDGJS_toPlanar_vertex {m : ℕ} (R : BDGJSRotationSystem m) :
    R.toPlanar.vertex = R.vertex := by
  let e := bipartitePlanarRotationEquiv m
  have h := congrArg (fun S : BDGJSRotationSystem m => S.vertex) (e.apply_symm_apply R)
  simpa only [e, bipartitePlanarRotationEquiv_apply_vertex,
    bipartitePlanarRotationEquiv_symm_apply_val] using h

theorem rawFaceDegrees_congr {n : ℕ} (R S : RawOrientedPointedMap n) (h : RawOrientedMapIso R S) :
    rawFaceDegrees R = rawFaceDegrees S := by
  obtain ⟨e, hα, hσ, _, _⟩ :=
    (OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff).mp h
  have hφ : ∀ d, e (facePerm R.rotation d) = facePerm S.rotation (e d) := by
    intro d
    rw [← BDGJSRotationSystem.toPlanar_facePerm R.rotation,
      ← BDGJSRotationSystem.toPlanar_facePerm S.rotation]
    simp only [PlanarRotationSystem.facePerm, Equiv.trans_apply,
      BDGJS_toPlanar_edge, BDGJS_toPlanar_vertex, hα, hσ]
  let E := orbitEquivOfCommute e hφ
  have hdeg : ∀ F : OrbitClass (facePerm R.rotation),
      faceDegree F = faceDegree (E F) := by
    intro F
    rw [faceDegree_eq_natCard_orbit, faceDegree_eq_natCard_orbit]
    exact orbit_fiber_card_eq e hφ F
  unfold rawFaceDegrees
  calc
    (Finset.univ : Finset (OrbitClass (facePerm R.rotation))).val.map faceDegree
        = (Finset.univ : Finset (OrbitClass (facePerm R.rotation))).val.map
            (fun F => faceDegree (E F)) := by
          refine Multiset.map_congr rfl ?_
          intro F _
          exact hdeg F
    _ = ((Finset.univ : Finset (OrbitClass (facePerm R.rotation))).map E.toEmbedding).val.map
          faceDegree := by
          rw [Finset.map_val, Multiset.map_map]
          rfl
    _ = (Finset.univ : Finset (OrbitClass (facePerm S.rotation))).val.map faceDegree := by
          rw [Finset.univ_map_equiv_to_embedding E]

/-- The degrees of the faces of a map, with multiplicity. -/
def faceDegrees {n : ℕ} (m : PointedMap n) : Multiset ℕ :=
  OrientedRootedPointedBipartiteMap.elim rawFaceDegrees rawFaceDegrees_congr m

/-- Property (2.10): two maps with the same number of faces of each degree have the same probability. -/
def DependsOnFaceDegrees {n : ℕ} (μ : Measure (PointedMap n)) : Prop :=
  ∀ m m' : PointedMap n, faceDegrees m = faceDegrees m' → μ {m} = μ {m'}

/-- The increments of the coding path of a map with `n` edges, with multiplicity: `k - 1` for each face
of degree `2 k`, and `-1` for the others, `n + 1` in total. -/
def codingSteps {n : ℕ} (m : PointedMap n) : Multiset ℤ :=
  (faceDegrees m).map (fun k => ((k / 2 : ℕ) : ℤ) - 1) +
    Multiset.replicate (n + 1 - (faceDegrees m).card) (-1)

/-- The increments of the coding path of `m`, arranged in the order given by `p`. -/
def arrangedSteps {n : ℕ} (m : PointedMap n) (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℤ :=
  (codingSteps m).toList.getD (p i) 0

/-- The uniform measure on a finite nonempty set is a probability measure. -/
theorem isProbabilityMeasure_uniformOfFinset_univ {α : Type*} [MeasurableSpace α] [Fintype α]
    [Nonempty α] : IsProbabilityMeasure (uniformOfFinset (Finset.univ : Finset α)) := by
  refine ⟨?_⟩
  classical
  rw [Measure.uniformOfFinset, Measure.finsetSum_apply]
  have hdirac (a : α) : (dirac a) (Set.univ : Set α) = 1 := by
    rw [Measure.dirac_apply' a MeasurableSet.univ]
    simp
  simp only [Measure.smul_apply, smul_eq_mul, hdirac, mul_one]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

private theorem isCadlag_floor_step_aux (k : ℕ) (v : ℕ → ℝ) :
    IsCadlag (fun t : I => v ⌊(k : ℝ) * t⌋₊) := by
  by_cases hk : k = 0
  · subst k
    simp
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let a : I → ℝ := fun t => k * t
  have ha : Continuous a := continuous_const.mul continuous_subtype_val
  have hmono : StrictMono a := fun s t h => mul_lt_mul_of_pos_left h hkpos
  constructor
  · intro t
    have ht : Filter.Tendsto a (nhdsWithin t (Set.Ioi t))
        (nhdsWithin (a t) (Set.Ici (a t))) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs using (hmono hs).le⟩
    have hfloor := (tendsto_floor_right_pure_floor (a t)).comp ht
    simpa only [ContinuousWithinAt, Function.comp_def, Int.floor_toNat, a] using
      (tendsto_pure_nhds (fun j : ℤ => v j.toNat) ⌊a t⌋).comp hfloor
  · intro t
    have ht : Filter.Tendsto a (nhdsWithin t (Set.Iio t))
        (nhdsWithin (a t) (Set.Iio (a t))) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs using hmono hs⟩
    have hfloor := (tendsto_floor_left_pure_ceil_sub_one (a t)).comp ht
    refine ⟨v (⌈a t⌉ - 1).toNat, ?_⟩
    simpa only [Function.comp_def, Int.floor_toNat] using
      (tendsto_pure_nhds (fun j : ℤ => v j.toNat) (⌈a t⌉ - 1)).comp hfloor

theorem isCadlag_bridgePath (n : ℕ) (r : ℝ) (x : Fin (n + 1) → ℤ) : IsCadlag fun t : I =>
    ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < ⌊(n : ℝ) * t⌋₊), x i : ℤ) : ℝ) / r := by
  let v : ℕ → ℝ := fun j =>
    ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < j), x i : ℤ) : ℝ) / r
  exact isCadlag_floor_step_aux n v

/-- The path `t ↦ B_{⌊n t⌋} / r` on `[0,1]`, where `B_j` is the sum of the first `j` increments. As in the
paper, the last of the `n + 1` increments is not used. -/
def bridgePath (n : ℕ) (r : ℝ) (x : Fin (n + 1) → ℤ) : D 1 ℝ where
  toFun t := ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < ⌊(n : ℝ) * t⌋₊), x i : ℤ) : ℝ) / r
  isCadlag' := isCadlag_bridgePath n r x

/-- The law of the rescaled coding bridge `(B^n_{⌊n t⌋} / r)_{t ∈ [0,1]}`: given the map, the increments
of `B^n` are those of its coding path in uniform random order. -/
def bridgePathLaw {n : ℕ} (μ : Measure (PointedMap n)) [IsProbabilityMeasure μ] (r : ℝ) :
    ProbabilityMeasure (D 1 ℝ) :=
  ⟨(μ.prod (uniformOfFinset Finset.univ)).map fun p : PointedMap n × Equiv.Perm (Fin (n + 1)) =>
    bridgePath n r (arrangedSteps p.1 p.2), haveI := isProbabilityMeasure_uniformOfFinset_univ (α := Equiv.Perm (Fin (n + 1)))
    inferInstance⟩

theorem connected_mapSimpleGraph {n : ℕ} (R : RawOrientedPointedMap n) :
    (mapSimpleGraph R.rotation).Connected := by
  cases n with
  | zero =>
    have hv : IsEmpty (OrbitClass R.rotation.vertex) :=
      ⟨fun q => Quotient.inductionOn q (fun d => Fin.elim0 d)⟩
    have hf : IsEmpty (OrbitClass (R.rotation.edge.trans R.rotation.vertex)) :=
      ⟨fun q => Quotient.inductionOn q (fun d => Fin.elim0 d)⟩
    have h := R.rotation.genus_zero
    have hvc : Nat.card (OrbitClass R.rotation.vertex) = 0 := @Nat.card_of_isEmpty _ hv
    have hfc : Nat.card (OrbitClass (R.rotation.edge.trans R.rotation.vertex)) = 0 :=
      @Nat.card_of_isEmpty _ hf
    rw [hvc, hfc] at h
    omega
  | succ m =>
    let root : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    refine { nonempty := ⟨orbit R.rotation.vertex root⟩, preconnected := ?_ }
    intro v w
    induction v using Quotient.inductionOn with
    | _ d =>
      induction w using Quotient.inductionOn with
      | _ e =>
        obtain ⟨gs, hgs, hd⟩ := R.rotation.connected d e
        have hstep (g : Equiv.Perm (Fin (2 * (m + 1)))) (hg : g ∈ gs)
            (x : Fin (2 * (m + 1))) :
            (mapSimpleGraph R.rotation).Reachable (orbit R.rotation.vertex x)
              (orbit R.rotation.vertex (g x)) := by
          rcases hgs g hg with rfl | rfl | rfl | rfl
          · exact ((mapSimpleGraph_adj R.rotation _ _).mpr ⟨x, rfl, rfl⟩).reachable
          · have ha : (mapSimpleGraph R.rotation).Adj (orbit R.rotation.vertex (R.rotation.edge.symm x))
                (orbit R.rotation.vertex x) :=
              (mapSimpleGraph_adj R.rotation _ _).mpr
                ⟨R.rotation.edge.symm x, rfl, by rw [R.rotation.edge.apply_symm_apply]⟩
            exact ha.reachable.symm
          · have he : orbit R.rotation.vertex (R.rotation.vertex x) =
                orbit R.rotation.vertex x :=
              Quotient.sound (show R.rotation.vertex.SameCycle (R.rotation.vertex x) x from ⟨-1, by
              change R.rotation.vertex.symm (R.rotation.vertex x) = x
              exact R.rotation.vertex.symm_apply_apply x⟩)
            rw [he]
          · have he : orbit R.rotation.vertex (R.rotation.vertex.symm x) =
                orbit R.rotation.vertex x :=
              Quotient.sound (show R.rotation.vertex.SameCycle (R.rotation.vertex.symm x) x from ⟨1, by
              change R.rotation.vertex (R.rotation.vertex.symm x) = x
              exact R.rotation.vertex.apply_symm_apply x⟩)
            rw [he]
        have hreach : ∀ (l : List (Equiv.Perm (Fin (2 * (m + 1))))), l ⊆ gs →
            ∀ x : Fin (2 * (m + 1)), (mapSimpleGraph R.rotation).Reachable
              (orbit R.rotation.vertex x)
              (orbit R.rotation.vertex (l.foldl (fun x g => g x) x)) := by
          intro l
          induction l with
          | nil => intro hl x; exact .rfl
          | cons g l ih =>
            intro hl x
            exact (hstep g (hl (List.mem_cons_self)) x).trans
              (ih (fun a ha => hl (List.mem_cons_of_mem g ha)) (g x))
        rw [← hd]
        exact hreach gs (fun _ h => h) d

/-- The vertices of a map. -/
structure MapVertex {n : ℕ} (R : RawOrientedPointedMap n) where
  /-- The vertex, as a cycle of the vertex permutation. -/
  orbit : OrbitClass R.rotation.vertex

/-- The graph distance on the vertices of a map. -/
instance MapVertex.instMetricSpace {n : ℕ} (R : RawOrientedPointedMap n) :
    MetricSpace (MapVertex R) where
  dist u v := (mapSimpleGraph R.rotation).dist u.orbit v.orbit
  dist_self u := by simp
  dist_comm u v := by rw [SimpleGraph.dist_comm]
  dist_triangle u v w := by exact_mod_cast (connected_mapSimpleGraph R).dist_triangle
  eq_of_dist_eq_zero {u v} h := by
    have h' := ((connected_mapSimpleGraph R).preconnected u.orbit v.orbit).dist_eq_zero_iff.mp
      (by exact_mod_cast h)
    cases u; cases v; exact congrArg _ h'

instance MapVertex.instMeasurableSpace {n : ℕ} (R : RawOrientedPointedMap n) :
    MeasurableSpace (MapVertex R) := borel _

instance MapVertex.instBorelSpace {n : ℕ} (R : RawOrientedPointedMap n) :
    BorelSpace (MapVertex R) := ⟨rfl⟩

instance MapVertex.instNonempty {n : ℕ} (R : RawOrientedPointedMap n) :
    Nonempty (MapVertex R) := ⟨⟨R.point⟩⟩

instance MapVertex.instFintype {n : ℕ} (R : RawOrientedPointedMap n) : Fintype (MapVertex R) :=
  Fintype.ofInjective MapVertex.orbit fun u v h => by cases u; cases v; exact congrArg _ h

/-- The vertices of a map, with the graph distance and the uniform probability measure. -/
def rawMapSpace {n : ℕ} (R : RawOrientedPointedMap n) : CompactMeasuredSpace.{0} :=
  CompactMeasuredSpace.of (MapVertex R)
    ⟨uniformOfFinset Finset.univ, isProbabilityMeasure_uniformOfFinset_univ⟩

private theorem mapAdj_orbitEquiv_iff {m : ℕ} {R S : BDGJSRotationSystem m}
    (e : Fin (2 * m) ≃ Fin (2 * m))
    (hα : ∀ d, e (R.edge d) = S.edge (e d))
    (hσ : ∀ d, e (R.vertex d) = S.vertex (e d))
    (v w : OrbitClass R.vertex) :
    mapAdj S (orbitEquivOfCommute e hσ v) (orbitEquivOfCommute e hσ w) ↔
      mapAdj R v w := by
  let E := orbitEquivOfCommute e hσ
  rw [mapAdj_iff, mapAdj_iff]
  induction v using Quotient.inductionOn with
  | _ d =>
    induction w using Quotient.inductionOn with
    | _ f =>
      constructor
      · rintro ⟨x, hx, hxe⟩
        refine ⟨e.symm x, ?_, ?_⟩
        · apply E.injective
          rw [orbitEquivOfCommute_apply e hσ (e.symm x), Equiv.apply_symm_apply]
          exact hx
        · apply E.injective
          rw [orbitEquivOfCommute_apply e hσ (R.edge (e.symm x)), hα,
            Equiv.apply_symm_apply]
          exact hxe
      · rintro ⟨x, hx, hxe⟩
        refine ⟨e x, ?_, ?_⟩
        · have hxE := congrArg E hx
          simpa only [E, orbitEquivOfCommute_apply e hσ x] using hxE
        · rw [show S.edge (e x) = e (R.edge x) from (hα x).symm]
          have hxeE := congrArg E hxe
          simpa only [E, orbitEquivOfCommute_apply e hσ (R.edge x)] using hxeE

private theorem simpleGraph_dist_eq_of_iso {V W : Type*} {G : SimpleGraph V}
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

private theorem map_uniformOfFinset_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype α] [Fintype β] (e : α ≃ β) (he : Measurable e) :
    (uniformOfFinset (Finset.univ : Finset α)).map e =
      uniformOfFinset (Finset.univ : Finset β) := by
  have hcard : (Finset.univ : Finset α).card = (Finset.univ : Finset β).card := by
    simp [Fintype.card_congr e]
  have hmap : (uniformOfFinset (Finset.univ : Finset α)).map e =
      ∑ a ∈ (Finset.univ : Finset α),
        ((Finset.univ : Finset α).card : ENNReal)⁻¹ • dirac (e a) := by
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

private lemma MapVertex.dist_eq {n : ℕ} (R : RawOrientedPointedMap n) (u v : MapVertex R) :
    dist u v = (mapSimpleGraph R.rotation).dist u.orbit v.orbit := by
  rfl

theorem rawMapSpace_congr {n : ℕ} (R S : RawOrientedPointedMap n) (h : RawOrientedMapIso R S) :
    toMeasuredGHSpace (rawMapSpace R) = toMeasuredGHSpace (rawMapSpace S) := by
  obtain ⟨e, hα, hσ, _, _⟩ :=
    (OrientedRootedPointedBipartiteMap.rawOrientedMapIso_iff).mp h
  let E := orbitEquivOfCommute e hσ
  have hadj : ∀ v w, (mapSimpleGraph S.rotation).Adj (E v) (E w) ↔
      (mapSimpleGraph R.rotation).Adj v w := by
    intro v w
    exact (mapSimpleGraph_adj S.rotation (E v) (E w)).trans
      ((mapAdj_iff S.rotation (E v) (E w)).symm.trans
        ((mapAdj_orbitEquiv_iff e hα hσ v w).trans
          ((mapAdj_iff R.rotation v w).trans
            (mapSimpleGraph_adj R.rotation v w).symm)))
  let giso : mapSimpleGraph R.rotation ≃g mapSimpleGraph S.rotation :=
    { toEquiv := E
      map_rel_iff' := by
        intro v w
        exact hadj v w }
  have hdistE : ∀ v w : OrbitClass R.rotation.vertex,
      (mapSimpleGraph S.rotation).dist (E v) (E w) =
        (mapSimpleGraph R.rotation).dist v w := by
    intro v w
    exact simpleGraph_dist_eq_of_iso (connected_mapSimpleGraph R)
      (connected_mapSimpleGraph S) giso v w
  let iso : MapVertex R ≃ᵢ MapVertex S :=
    { toEquiv :=
        { toFun := fun u => ⟨E u.orbit⟩
          invFun := fun v => ⟨E.symm v.orbit⟩
          left_inv := fun u => by cases u; simp
          right_inv := fun v => by cases v; simp }
      isometry_toFun := by
        apply Isometry.of_dist_eq
        intro u v
        rw [MapVertex.dist_eq S, MapVertex.dist_eq R]
        simpa using hdistE u.orbit v.orbit }
  rw [MeasuredGHSpace.toMeasuredGHSpace_eq_iff]
  refine ⟨iso, ?_⟩
  change (uniformOfFinset (Finset.univ : Finset (MapVertex R))).map iso =
    uniformOfFinset (Finset.univ : Finset (MapVertex S))
  exact map_uniformOfFinset_univ iso.toEquiv iso.continuous.measurable

/-- The metric measure space of a map: its vertices, the graph distance and the uniform probability
measure, up to isometry preserving the measure. The root and the distinguished vertex are forgotten. -/
def mapSpace {n : ℕ} (m : PointedMap n) : MeasuredGHSpace.{0} :=
  OrientedRootedPointedBipartiteMap.elim (fun R => toMeasuredGHSpace (rawMapSpace R))
    rawMapSpace_congr m

/-- The law of the map with distances multiplied by `(2 r)^{-1/2}`. -/
def rescaledMapLaw {n : ℕ} (μ : Measure (PointedMap n)) [IsProbabilityMeasure μ] (r : ℝ) (hr : 0 < r) :
    ProbabilityMeasure MeasuredGHSpace.{0} :=
  ⟨μ.map fun m => MeasuredGHSpace.scale (√(2 * r))⁻¹ (by positivity) (mapSpace m),
    inferInstance⟩

end LevyMaps
