module

public import LevyMaps.Proofs.Brownian.ContinuousExcursion
public import LevyMaps.Proofs.Theorem23.ChainDistance
public import BrownianMap.Geometry.ChainMeasurable

/-!
# The chain distance of a continuous excursion
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.ContinuumTrees
open scoped unitInterval NNReal ENNReal Classical

/-- The two-arc bound on the labels is the cyclic label cost. -/
theorem mapDistCirc_eq_cyclicCost (z : C(I, ℝ)) (s t : I) :
    mapDistCirc z s t = BrownianMap.cyclicCost z s t := by
  let A : Set ℝ := z '' Set.uIcc (0 : I) (min s t)
  let B : Set ℝ := z '' Set.uIcc (max s t) (1 : I)
  have hIic : Set.uIcc (0 : I) (min s t) = Set.Iic (min s t) := by
    rw [Set.uIcc_of_le (unitInterval.nonneg' : (0 : I) ≤ min s t)]
    ext x
    constructor
    · exact fun hx => hx.2
    · exact fun hx => ⟨unitInterval.nonneg', hx⟩
  have hIci : Set.uIcc (max s t) (1 : I) = Set.Ici (max s t) := by
    rw [Set.uIcc_of_le (unitInterval.le_one' : max s t ≤ (1 : I))]
    ext x
    constructor
    · exact fun hx => hx.1
    · exact fun hx => ⟨hx, unitInterval.le_one'⟩
  have hUnion : z '' (Set.Iic (min s t) ∪ Set.Ici (max s t)) = A ∪ B := by
    rw [← hIic, ← hIci, Set.image_union]
  have hbddAll : BddBelow (z '' (Set.univ : Set I)) :=
    isCompact_univ.bddBelow_image z.continuous.continuousOn
  have hbddUnion : BddBelow (A ∪ B) :=
    hbddAll.mono (by
      rintro x ((⟨a, -, rfl⟩) | (⟨a, -, rfl⟩))
      · exact ⟨a, trivial, rfl⟩
      · exact ⟨a, trivial, rfl⟩)
  have hbddA : BddBelow A := hbddUnion.mono Set.subset_union_left
  have hbddB : BddBelow B := hbddUnion.mono Set.subset_union_right
  have hneA : A.Nonempty :=
    ⟨z 0, 0, Set.left_mem_uIcc, rfl⟩
  have hneB : B.Nonempty :=
    ⟨z 1, 1, Set.right_mem_uIcc, rfl⟩
  have hneUnion : (A ∪ B).Nonempty := hneA.mono Set.subset_union_left
  have hsInfUnion : sInf (A ∪ B) = min (sInf A) (sInf B) := by
    apply le_antisymm
    · apply le_min
      · apply le_csInf hneA
        intro x hx
        exact csInf_le hbddUnion (Or.inl hx)
      · apply le_csInf hneB
        intro x hx
        exact csInf_le hbddUnion (Or.inr hx)
    · apply le_csInf hneUnion
      rintro x (hx | hx)
      · exact (min_le_left _ _).trans (csInf_le hbddA hx)
      · exact (min_le_right _ _).trans (csInf_le hbddB hx)
  have hUnionInf : sInf (z '' (Set.Iic (min s t) ∪ Set.Ici (max s t))) =
      min (Coding.intervalMin z 0 (min s t)) (Coding.intervalMin z (max s t) 1) := by
    rw [hUnion]
    simpa [A, B, Coding.intervalMin] using hsInfUnion
  unfold mapDistCirc BrownianMap.cyclicCost BrownianMap.cyclicMin
  rw [hUnionInf]
  simp only [Coding.intervalMin]

private lemma mapDistCirc_nonneg (z : C(I, ℝ)) (s t : I) : 0 ≤ mapDistCirc z s t := by
  rw [mapDistCirc_eq_cyclicCost]
  exact BrownianMap.cyclicCost_nonneg z s t

private lemma mapDistCirc_self (z : C(I, ℝ)) (s : I) : mapDistCirc z s s = 0 := by
  rw [mapDistCirc_eq_cyclicCost]
  exact BrownianMap.cyclicCost_self z s

private lemma mapDistStar_append {f : D 1 ℝ} {z : C(I, ℝ)} {s a c d : I}
    (hfree : looptreeDist 1 f a c = 0) :
    mapDistStar f z s d ≤ mapDistStar f z s a + mapDistCirc z c d := by
  let S : Set ℝ := {x : ℝ | ∃ (n : ℕ) (u v : Fin (n + 1) → I),
    u 0 = s ∧ v (Fin.last n) = a ∧
    (∀ i : Fin n, looptreeDist 1 f (v i.castSucc) (u i.succ) = 0) ∧
    x = ∑ i, mapDistCirc z (u i) (v i)}
  let S' : Set ℝ := {x : ℝ | ∃ (n : ℕ) (u v : Fin (n + 1) → I),
    u 0 = s ∧ v (Fin.last n) = d ∧
    (∀ i : Fin n, looptreeDist 1 f (v i.castSucc) (u i.succ) = 0) ∧
    x = ∑ i, mapDistCirc z (u i) (v i)}
  change sInf S' ≤ sInf S + mapDistCirc z c d
  have hneS : S.Nonempty := by
    refine ⟨mapDistCirc z s a, 0, fun _ => s, fun _ => a, rfl, rfl, ?_, by simp⟩
    intro i
    exact Fin.elim0 i
  have hbddS' : BddBelow S' := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, u, v, -, -, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => mapDistCirc_nonneg z (u i) (v i)
  have hbound : sInf S' - mapDistCirc z c d ≤ sInf S := by
    apply le_csInf hneS
    rintro _ ⟨n, u, v, hu, hv, hfreeUV, rfl⟩
    let u' : Fin (n + 2) → I := Fin.snoc u c
    let v' : Fin (n + 2) → I := Fin.snoc v d
    have hu' : u' 0 = s := by
      simp only [u', show (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) from rfl,
        Fin.snoc_castSucc, hu]
    have hv' : v' (Fin.last (n + 1)) = d := by
      simp only [v', Fin.snoc_last]
    have hfree' : ∀ i : Fin (n + 1),
        looptreeDist 1 f (v' i.castSucc) (u' i.succ) = 0 := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · have hvlast : v' (Fin.castSucc (Fin.last n)) = a := by
          simp only [v', Fin.snoc_castSucc]
          exact hv
        have hulast : u' (Fin.last n).succ = c := by
          simp only [u', show (Fin.last n).succ = Fin.last (n + 1) from Fin.succ_last n,
            Fin.snoc_last]
        rw [hvlast, hulast]
        exact hfree
      · intro j
        simpa only [v', u', Fin.snoc_castSucc, Fin.succ_castSucc] using hfreeUV j
    have hsum : (∑ i : Fin (n + 2), mapDistCirc z (u' i) (v' i)) =
        (∑ i : Fin (n + 1), mapDistCirc z (u i) (v i)) + mapDistCirc z c d := by
      rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 2) =>
        mapDistCirc z (u' i) (v' i))]
      simp only [u', v', Fin.snoc_castSucc, Fin.snoc_last]
    have hmem : (∑ i : Fin (n + 1), mapDistCirc z (u i) (v i)) + mapDistCirc z c d ∈ S' := by
      refine ⟨n + 1, u', v', hu', hv', hfree', ?_⟩
      exact hsum.symm
    have hle := csInf_le hbddS' hmem
    linarith
  linarith

private lemma mapDistStar_le_add_of_chain {f : D 1 ℝ} {z : C(I, ℝ)}
    (hdiag : ∀ x : I, looptreeDist 1 f x x = 0) (s t u : I) (n : ℕ)
    (u' v' : Fin (n + 1) → I) (hu : u' 0 = t) (hv : v' (Fin.last n) = u)
    (hfree : ∀ i : Fin n, looptreeDist 1 f (v' i.castSucc) (u' i.succ) = 0) :
    mapDistStar f z s u ≤
      mapDistStar f z s t + ∑ i : Fin (n + 1), mapDistCirc z (u' i) (v' i) := by
  induction n generalizing t u with
  | zero =>
      have h := mapDistStar_append (f := f) (z := z) (s := s) (a := t) (c := t) (d := u)
        (hdiag t)
      rw [Fin.sum_univ_one]
      have hv0 : v' 0 = u := by simpa using hv
      simpa only [hu, hv0] using h
  | succ n ih =>
      let w : I := v' (Fin.castSucc (Fin.last n))
      let u1 : Fin (n + 1) → I := fun i => u' i.castSucc
      let v1 : Fin (n + 1) → I := fun i => v' i.castSucc
      have hu1 : u1 0 = t := by
        simpa only [u1, Fin.castSucc_zero] using hu
      have hv1 : v1 (Fin.last n) = w := rfl
      have hfree1 : ∀ i : Fin n,
          looptreeDist 1 f (v1 i.castSucc) (u1 i.succ) = 0 := by
        intro i
        simpa only [v1, u1, Fin.succ_castSucc] using hfree (i.castSucc : Fin (n + 1))
      have hIH := ih (t := t) (u := w) (u' := u1) (v' := v1) hu1 hv1 hfree1
      have hfreeLast : looptreeDist 1 f w (u' (Fin.last (n + 1))) = 0 := by
        simpa only [w, Fin.succ_last] using hfree (Fin.last n)
      have hlast := mapDistStar_append (f := f) (z := z) (s := s) (a := w)
        (c := u' (Fin.last (n + 1))) (d := v' (Fin.last (n + 1))) hfreeLast
      have hsum : (∑ i : Fin (n + 2), mapDistCirc z (u' i) (v' i)) =
          (∑ i : Fin (n + 1), mapDistCirc z (u1 i) (v1 i)) +
            mapDistCirc z (u' (Fin.last (n + 1))) (v' (Fin.last (n + 1))) := by
        rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 2) =>
          mapDistCirc z (u' i) (v' i))]
      rw [hsum, ← hv]
      calc
        mapDistStar f z s (v' (Fin.last (n + 1)))
            ≤ mapDistStar f z s w +
                mapDistCirc z (u' (Fin.last (n + 1))) (v' (Fin.last (n + 1))) := hlast
        _ ≤ (mapDistStar f z s t + ∑ i : Fin (n + 1), mapDistCirc z (u1 i) (v1 i)) +
              mapDistCirc z (u' (Fin.last (n + 1))) (v' (Fin.last (n + 1))) := by
              gcongr
        _ = mapDistStar f z s t +
              ((∑ i : Fin (n + 1), mapDistCirc z (u1 i) (v1 i)) +
                mapDistCirc z (u' (Fin.last (n + 1))) (v' (Fin.last (n + 1)))) := by
              ring

private lemma mapDistStar_triangle {f : D 1 ℝ} {z : C(I, ℝ)}
    (hdiag : ∀ x : I, looptreeDist 1 f x x = 0) (s t u : I) :
    mapDistStar f z s u ≤ mapDistStar f z s t + mapDistStar f z t u := by
  let S : Set ℝ := {x : ℝ | ∃ (n : ℕ) (u' v' : Fin (n + 1) → I),
    u' 0 = t ∧ v' (Fin.last n) = u ∧
    (∀ i : Fin n, looptreeDist 1 f (v' i.castSucc) (u' i.succ) = 0) ∧
    x = ∑ i, mapDistCirc z (u' i) (v' i)}
  have hle : mapDistStar f z s u - mapDistStar f z s t ≤ sInf S := by
    apply le_csInf
    · refine ⟨mapDistCirc z t u, 0, fun _ => t, fun _ => u, rfl, rfl, ?_, by simp⟩
      intro i
      exact Fin.elim0 i
    · rintro x ⟨n, u', v', hu, hv, hfree, rfl⟩
      have h := mapDistStar_le_add_of_chain (f := f) (z := z) hdiag s t u n u' v' hu hv hfree
      linarith
  have hEq : sInf S = mapDistStar f z t u := rfl
  rw [hEq] at hle
  linarith

private lemma mapDistStar_le_of_mem {f : D 1 ℝ} {z : C(I, ℝ)} {s t : I} {x : ℝ}
    (hx : ∃ (n : ℕ) (u v : Fin (n + 1) → I),
      u 0 = s ∧ v (Fin.last n) = t ∧
      (∀ i : Fin n, looptreeDist 1 f (v i.castSucc) (u i.succ) = 0) ∧
      x = ∑ i, mapDistCirc z (u i) (v i)) :
    mapDistStar f z s t ≤ x := by
  unfold mapDistStar
  refine csInf_le ?_ hx
  refine ⟨0, ?_⟩
  rintro y ⟨n, u, v, -, -, -, rfl⟩
  exact Finset.sum_nonneg fun i _ => mapDistCirc_nonneg z (u i) (v i)

/-- For a continuous nonnegative path started at `0`, the chain distance through the looptree is
the chain distance of the library `BrownianMap`. -/
theorem mapDistStar_eq_dStar {e : C(I, ℝ)} (h0 : e 0 = 0) (hnonneg : ∀ t, 0 ≤ e t)
    (z : C(I, ℝ)) (s t : I) :
    mapDistStar (ofContinuous (T := 1) e) z s t = BrownianMap.dStar e z s t := by
  have hdiag : ∀ x : I, looptreeDist 1 (ofContinuous (T := 1) e) x x = 0 := by
    intro x
    rw [looptreeDist_ofContinuous h0 hnonneg 1 x x]
    simp
  have hge : BrownianMap.dStar e z s t ≤
      mapDistStar (ofContinuous (T := 1) e) z s t := by
    have hD : (BrownianMap.dStarCode e z).1 ∈ pseudometricCodes :=
      ⟨(BrownianMap.dStarCode e z).2.self, (BrownianMap.dStarCode e z).2.comm,
        (BrownianMap.dStarCode e z).2.triangle⟩
    have hbound : ∀ s t : I,
        (BrownianMap.dStarCode e z).1 (s, t) ≤ mapDistCirc z s t := by
      intro s t
      rw [BrownianMap.dStarCode_apply, mapDistCirc_eq_cyclicCost]
      exact BrownianMap.dStar_le_cyclicCost e z s t
    have hzero : ∀ s t : I,
        looptreeDist 1 (ofContinuous (T := 1) e) s t = 0 →
          (BrownianMap.dStarCode e z).1 (s, t) = 0 := by
      intro s t hst
      rw [BrownianMap.dStarCode_apply]
      have hcd : Coding.codingDist e s t = 0 := by
        have h := looptreeDist_ofContinuous h0 hnonneg 1 s t
        rw [h] at hst
        simpa using hst
      exact BrownianMap.dStar_eq_zero_of_codingDist hcd z
    have h := chainCode_maximal (f := ofContinuous (T := 1) e) (z := z)
      (D := (BrownianMap.dStarCode e z).1) hD hbound hzero s t
    simpa only [BrownianMap.dStarCode_apply] using h
  have hle : mapDistStar (ofContinuous (T := 1) e) z s t ≤ BrownianMap.dStar e z s t := by
    refine BrownianMap.le_dStar (e := e) (z := z)
      (ρ := fun s t => mapDistStar (ofContinuous (T := 1) e) z s t) ?_ ?_ ?_ s t
    · exact mapDistStar_triangle hdiag
    · intro s t
      rw [← mapDistCirc_eq_cyclicCost]
      refine mapDistStar_le_of_mem ?_
      refine ⟨0, fun _ => s, fun _ => t, rfl, rfl, ?_, by simp⟩
      intro i
      exact Fin.elim0 i
    · intro s t hcd
      have hloop : looptreeDist 1 (ofContinuous (T := 1) e) s t = 0 := by
        rw [looptreeDist_ofContinuous h0 hnonneg 1 s t]
        simp [hcd]
      let w : Fin 2 → I := Fin.cons s (fun _ : Fin 1 => t)
      have hmem : (0 : ℝ) ∈ {x : ℝ | ∃ (n : ℕ) (u v : Fin (n + 1) → I),
          u 0 = s ∧ v (Fin.last n) = t ∧
          (∀ i : Fin n,
            looptreeDist 1 (ofContinuous (T := 1) e) (v i.castSucc) (u i.succ) = 0) ∧
          x = ∑ i, mapDistCirc z (u i) (v i)} := by
        refine ⟨1, w, w, ?_, ?_, ?_, ?_⟩
        · simp [w]
        · simp [w]
        · intro i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          simpa [w] using hloop
        · rw [Fin.sum_univ_two]
          simp [w, mapDistCirc_self]
      have h : mapDistStar (ofContinuous (T := 1) e) z s t ≤ 0 :=
        mapDistStar_le_of_mem hmem
      simpa using h
  exact le_antisymm hle hge

end LevyMaps
