module

public import LevyMaps.Statements.MapDefinitions
public import Mathlib.Algebra.Group.Nat.Even

/-!
# The increments of the coding path
-/

@[expose] public section

namespace LevyMaps

private lemma BDGJS_toPlanar_edge {m : ℕ} (R : BGW.RandomMaps.BDGJSRotationSystem m) :
    R.toPlanar.edge = R.edge := by
  let e := BGW.RandomMaps.bipartitePlanarRotationEquiv m
  have h := congrArg (fun S : BGW.RandomMaps.BDGJSRotationSystem m => S.edge) (e.apply_symm_apply R)
  simpa only [e, BGW.RandomMaps.bipartitePlanarRotationEquiv_apply_edge,
    BGW.RandomMaps.bipartitePlanarRotationEquiv_symm_apply_val] using h

private lemma BDGJS_toPlanar_vertex {m : ℕ} (R : BGW.RandomMaps.BDGJSRotationSystem m) :
    R.toPlanar.vertex = R.vertex := by
  let e := BGW.RandomMaps.bipartitePlanarRotationEquiv m
  have h := congrArg (fun S : BGW.RandomMaps.BDGJSRotationSystem m => S.vertex) (e.apply_symm_apply R)
  simpa only [e, BGW.RandomMaps.bipartitePlanarRotationEquiv_apply_vertex,
    BGW.RandomMaps.bipartitePlanarRotationEquiv_symm_apply_val] using h

private lemma facePerm_apply_eq_vertex_edge {m : ℕ} (R : BGW.RandomMaps.BDGJSRotationSystem m)
    (d : Fin (2 * m)) : BGW.RandomMaps.facePerm R d = R.vertex (R.edge d) := by
  rw [← BGW.RandomMaps.BDGJSRotationSystem.toPlanar_facePerm R]
  simp only [BGW.RandomMaps.PlanarRotationSystem.facePerm, Equiv.trans_apply,
    BDGJS_toPlanar_edge, BDGJS_toPlanar_vertex]

private lemma faceDegree_eq_two_mul {n : ℕ} (R : BGW.RandomMaps.BDGJSRotationSystem n)
    (f : BGW.RandomMaps.OrbitClass (BGW.RandomMaps.facePerm R)) :
    ∃ a : ℕ, BGW.RandomMaps.faceDegree f = 2 * a ∧ 0 < a := by
  classical
  let q := BGW.RandomMaps.facePerm R
  obtain ⟨c, hc_edge, hc_vertex⟩ := R.bipartite
  have hc_face : ∀ d, c (q d) = !c d := by
    intro d
    change c (BGW.RandomMaps.facePerm R d) = !c d
    rw [facePerm_apply_eq_vertex_edge R d, hc_vertex, hc_edge]
  have hc_face_symm : ∀ d, c (q.symm d) = !c d := by
    intro d
    have h := hc_face (q.symm d)
    rw [q.apply_symm_apply] at h
    have h' := congrArg Bool.not h
    simpa using h'.symm
  let F := {d : Fin (2 * n) // BGW.RandomMaps.orbit q d = f}
  have horb_q (d : Fin (2 * n)) : BGW.RandomMaps.orbit q (q d) = BGW.RandomMaps.orbit q d := by
    apply Quotient.sound
    exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl q d)
  have horb_qs (d : Fin (2 * n)) : BGW.RandomMaps.orbit q (q.symm d) = BGW.RandomMaps.orbit q d := by
    apply Quotient.sound
    exact Equiv.Perm.sameCycle_symm_apply_left.mpr (Equiv.Perm.SameCycle.refl q d)
  let qF : F → F := fun x => ⟨q x.1, (horb_q x.1).trans x.2⟩
  let qFs : F → F := fun x => ⟨q.symm x.1, (horb_qs x.1).trans x.2⟩
  let P : F → Prop := fun x => c x.1 = true
  let A := {x : F // P x}
  let B := {x : F // ¬ P x}
  have hqF_notP : ∀ x : F, P x → ¬ P (qF x) := by
    intro x hx
    change ¬ (c (q x.1) = true)
    rw [hc_face x.1]
    have hx' : c x.1 = true := hx
    simp [hx']
  have hqFs_P : ∀ x : F, ¬ P x → P (qFs x) := by
    intro x hx
    change c (q.symm x.1) = true
    rw [hc_face_symm x.1]
    have hx' : c x.1 = false := by
      cases h : c x.1 <;> simp_all [P]
    simp [hx']
  let eAB : A ≃ B :=
    { toFun := fun x => ⟨qF x.1, hqF_notP x.1 x.2⟩
      invFun := fun y => ⟨qFs y.1, hqFs_P y.1 y.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        simp [qF, qFs]
      right_inv := by
        intro y
        apply Subtype.ext
        apply Subtype.ext
        simp [qF, qFs] }
  have hAB : Nat.card A = Nat.card B := Nat.card_congr eAB
  have hsplit : Nat.card F = Nat.card A + Nat.card B := by
    have h := Nat.card_congr (Equiv.sumCompl P)
    rw [Nat.card_sum] at h
    exact h.symm
  have hEq : Nat.card F = 2 * Nat.card A := by
    rw [hsplit, hAB, two_mul]
  have hposF : 0 < Nat.card F := by
    obtain ⟨d, hd⟩ := Quotient.exists_rep f
    have : Nonempty F := ⟨⟨d, hd⟩⟩
    exact Nat.card_pos
  have hposA : 0 < Nat.card A := by
    by_contra h
    have hzero : Nat.card A = 0 := Nat.eq_zero_of_not_pos h
    rw [hzero, mul_zero] at hEq
    omega
  refine ⟨Nat.card A, ?_, hposA⟩
  rw [BGW.RandomMaps.faceDegree_eq_natCard_orbit]
  exact hEq

private lemma sum_faceDegree_eq {n : ℕ} (R : BGW.RandomMaps.BDGJSRotationSystem n)
    [Fintype (BGW.RandomMaps.OrbitClass (BGW.RandomMaps.facePerm R))] :
    (∑ f : BGW.RandomMaps.OrbitClass (BGW.RandomMaps.facePerm R), BGW.RandomMaps.faceDegree f) = 2 * n := by
  classical
  let q := BGW.RandomMaps.facePerm R
  let E : (Σ f : BGW.RandomMaps.OrbitClass q, {d : Fin (2 * n) // BGW.RandomMaps.orbit q d = f}) ≃ Fin (2 * n) :=
    Equiv.sigmaFiberEquiv (fun d : Fin (2 * n) => BGW.RandomMaps.orbit q d)
  have h := Fintype.card_congr E
  rw [Fintype.card_sigma, Fintype.card_fin] at h
  have hdeg : ∀ f : BGW.RandomMaps.OrbitClass q,
      Fintype.card {d : Fin (2 * n) // BGW.RandomMaps.orbit q d = f} = BGW.RandomMaps.faceDegree f := by
    intro f
    rw [BGW.RandomMaps.faceDegree_eq_natCard_orbit]
    exact Nat.card_eq_fintype_card.symm
  calc
    (∑ f : BGW.RandomMaps.OrbitClass q, BGW.RandomMaps.faceDegree f)
        = ∑ f : BGW.RandomMaps.OrbitClass q,
            Fintype.card {d : Fin (2 * n) // BGW.RandomMaps.orbit q d = f} := by
          refine Finset.sum_congr rfl ?_
          intro f _
          exact (hdeg f).symm
    _ = 2 * n := h

private lemma rawFaceDegrees_sum {n : ℕ} (R : BGW.RandomMaps.RawOrientedPointedMap n) :
    (rawFaceDegrees R).sum = 2 * n := by
  classical
  unfold rawFaceDegrees
  rw [Finset.sum_map_val]
  exact sum_faceDegree_eq R.rotation

private lemma rawFaceDegrees_exists_half {n : ℕ} (R : BGW.RandomMaps.RawOrientedPointedMap n) :
    ∀ k ∈ rawFaceDegrees R, ∃ a : ℕ, k = 2 * a ∧ 0 < a := by
  classical
  intro k hk
  unfold rawFaceDegrees at hk
  rw [Multiset.mem_map] at hk
  obtain ⟨f, _, hfk⟩ := hk
  rw [← hfk]
  exact faceDegree_eq_two_mul R.rotation f

private lemma multiset_two_mul_card_le_sum (M : Multiset ℕ)
    (h : ∀ k ∈ M, 2 ≤ k) : 2 * M.card ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 2 ≤ a := h a (Multiset.mem_cons_self a s)
    have hs : ∀ k ∈ s, 2 ≤ k := fun k hk => h k (Multiset.mem_cons_of_mem hk)
    have ih' := ih hs
    rw [Multiset.card_cons, Multiset.sum_cons]
    omega

private lemma rawFaceDegrees_card_le {n : ℕ} (R : BGW.RandomMaps.RawOrientedPointedMap n) :
    (rawFaceDegrees R).card ≤ n := by
  have hle : 2 * (rawFaceDegrees R).card ≤ (rawFaceDegrees R).sum := by
    apply multiset_two_mul_card_le_sum
    intro k hk
    obtain ⟨a, hk2, ha⟩ := rawFaceDegrees_exists_half R k hk
    omega
  rw [rawFaceDegrees_sum R] at hle
  omega

private lemma multiset_sum_eq_two_mul_sum_half (M : Multiset ℕ)
    (h : ∀ k ∈ M, Even k) : M.sum = 2 * (M.map (fun k => k / 2)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : Even a := h a (Multiset.mem_cons_self a s)
    have hs : ∀ k ∈ s, Even k := fun k hk => h k (Multiset.mem_cons_of_mem hk)
    have ih' := ih hs
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    rw [Nat.mul_add, Nat.two_mul_div_two_of_even ha, ← ih']

private lemma rawFaceDegrees_half_sum {n : ℕ} (R : BGW.RandomMaps.RawOrientedPointedMap n) :
    ((rawFaceDegrees R).map (fun k => k / 2)).sum = n := by
  have hEven : ∀ k ∈ rawFaceDegrees R, Even k := by
    intro k hk
    obtain ⟨a, hk2, _⟩ := rawFaceDegrees_exists_half R k hk
    rw [hk2]
    exact even_two_mul a
  have hmul := multiset_sum_eq_two_mul_sum_half (rawFaceDegrees R) hEven
  have hsum := rawFaceDegrees_sum R
  have htwo : 2 * ((rawFaceDegrees R).map (fun k => k / 2)).sum = 2 * n := by
    rw [← hmul, hsum]
  exact Nat.mul_left_cancel zero_lt_two htwo

private lemma multiset_sum_map_half_sub_one (M : Multiset ℕ) :
    (M.map (fun k : ℕ => ((k / 2 : ℕ) : ℤ) - 1)).sum
      = (((M.map (fun k : ℕ => k / 2)).sum : ℕ) : ℤ) - (M.card : ℤ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.card_cons, ih]
    push_cast
    ring

/-- The coding path has `n + 1` increments, all at least `-1`, with sum `-1`. -/
theorem codingSteps_spec_aux {n : ℕ} (m : PointedMap n) :
    (codingSteps m).card = n + 1 ∧ (codingSteps m).sum = -1 ∧ ∀ x ∈ codingSteps m, -1 ≤ x := by
  classical
  obtain ⟨R, rfl⟩ := BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw_surjective m
  unfold codingSteps
  have hfd : faceDegrees (BGW.RandomMaps.OrientedRootedPointedBipartiteMap.ofRaw R) = rawFaceDegrees R := by
    simp [faceDegrees]
  rw [hfd]
  let M := rawFaceDegrees R
  change ((M.map (fun k => ((k / 2 : ℕ) : ℤ) - 1) +
      Multiset.replicate (n + 1 - M.card) (-1)).card = n + 1 ∧
    (M.map (fun k => ((k / 2 : ℕ) : ℤ) - 1) +
      Multiset.replicate (n + 1 - M.card) (-1)).sum = -1 ∧
    ∀ x ∈ M.map (fun k => ((k / 2 : ℕ) : ℤ) - 1) +
      Multiset.replicate (n + 1 - M.card) (-1), -1 ≤ x)
  have hcard_le : M.card ≤ n := rawFaceDegrees_card_le R
  have hhalf_sum : (M.map (fun k => k / 2)).sum = n := rawFaceDegrees_half_sum R
  refine ⟨?_, ?_, ?_⟩
  · rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
    omega
  · rw [Multiset.sum_add, multiset_sum_map_half_sub_one M, Multiset.sum_replicate,
      nsmul_eq_mul, hhalf_sum]
    have hsub : M.card ≤ n + 1 := by omega
    rw [Nat.cast_sub hsub]
    push_cast
    ring
  · intro x hx
    rw [Multiset.mem_add] at hx
    rcases hx with hxA | hxB
    · rw [Multiset.mem_map] at hxA
      obtain ⟨k, hk, rfl⟩ := hxA
      have hk0 : (0 : ℤ) ≤ ((k / 2 : ℕ) : ℤ) := by positivity
      omega
    · rw [Multiset.mem_replicate] at hxB
      rcases hxB with ⟨_, hxb⟩
      rw [hxb]

end LevyMaps
