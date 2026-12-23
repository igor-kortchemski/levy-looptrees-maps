module

public import LevyMaps.Proofs.Corollary31.WordDefinitions

/-!
# The negative steps and the retained walk
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

namespace Cor31

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open BGW.Probability.BridgeConvergence (prefixLaw endValue)

private lemma exists_singleton_ne_zero_of_measure_ne_zero {α : Type*} [Countable α]
    [MeasurableSpace α] {μ : Measure α} {s : Set α} (h : μ s ≠ 0) :
    ∃ x ∈ s, μ {x} ≠ 0 := by
  by_contra hx
  push Not at hx
  have hzero : μ s = 0 := by
    rw [← Set.biUnion_of_singleton s, measure_biUnion_null_iff s.to_countable]
    intro x hxmem
    exact hx x hxmem
  exact h hzero

private def retainedSet {N : ℕ} (J : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ \ J

private lemma retainedSet_card {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l) :
    (retainedSet J).card = N - l := by
  rw [retainedSet, Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ,
    Fintype.card_fin, hJ]

private def retainedEmb {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l) :
    Fin (N - l) ↪o Fin N :=
  (retainedSet J).orderEmbOfFin (retainedSet_card J hJ)

private lemma card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] [DecidableEq α]
    (S : Finset α) {n : ℕ} (hS : S.card = n) (k : Fin n) :
    (S.filter fun i => i < S.orderEmbOfFin hS k).card = k := by
  let e := S.orderEmbOfFin hS
  let A : Finset (Fin n) := Finset.univ.filter fun a => a < k
  have hA : A.card = k := by
    have hAeq : A = (Finset.univ : Finset (Fin k.val)).image (Fin.castLE (le_of_lt k.2)) := by
      ext a
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ha
        exact ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
      · rintro ⟨b, rfl⟩
        exact b.2
    rw [hAeq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
      Fintype.card_fin]
  have himg : A.image e = S.filter fun i => i < e k := by
    ext i
    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S hS a, e.strictMono ha⟩
    · rintro ⟨hiS, hlt⟩
      have hi_range : i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hiS
      rcases hi_range with ⟨a, rfl⟩
      exact ⟨a, (e.lt_iff_lt).mp hlt, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ e.injective, hA]

private lemma retainedCount_retainedEmb {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    (k : Fin (N - l)) :
    retainedCount J (retainedEmb J hJ k : ℕ) = k := by
  let S := retainedSet J
  have hS : S.card = N - l := retainedSet_card J hJ
  have hEq : Finset.univ.filter (fun i : Fin N =>
      (i : ℕ) < (retainedEmb J hJ k : ℕ) ∧ i ∉ J) =
      S.filter (fun i : Fin N => i < retainedEmb J hJ k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, retainedSet, Finset.mem_sdiff,
      Fin.lt_def, and_comm]
  unfold retainedCount
  rw [hEq]
  have h := card_filter_lt_orderEmbOfFin S hS k
  simpa [S, retainedEmb, retainedSet] using h

private lemma retainedCount_lt {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    {i : Fin N} (hi : i ∉ J) :
    retainedCount J i < N - l := by
  let S := retainedSet J
  have hS : S.card = N - l := retainedSet_card J hJ
  have hiS : i ∈ S := by simp [S, retainedSet, hi]
  have hrange : Set.range (retainedEmb J hJ) = (S : Set (Fin N)) := by
    simp [retainedEmb, S]
  have hi_range : i ∈ Set.range (retainedEmb J hJ) := by
    rw [hrange]
    exact hiS
  obtain ⟨k, hk⟩ := Set.mem_range.mp hi_range
  rw [← hk, retainedCount_retainedEmb J hJ k]
  exact k.2

private def retainedWord {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    (x : Fin N → ℤ) : Fin (N - l) → ℤ :=
  fun k => x (retainedEmb J hJ k)

private lemma retainedEmb_retainedCount {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    {i : Fin N} (hi : i ∉ J) :
    retainedEmb J hJ ⟨retainedCount J i, retainedCount_lt J hJ hi⟩ = i := by
  let S := retainedSet J
  have hiS : i ∈ S := by simp [S, retainedSet, hi]
  have hrange : Set.range (retainedEmb J hJ) = (S : Set (Fin N)) := by
    simp [retainedEmb, S]
  have hi_range : i ∈ Set.range (retainedEmb J hJ) := by
    rw [hrange]
    exact hiS
  obtain ⟨k, hk⟩ := Set.mem_range.mp hi_range
  subst i
  congr 1
  ext
  exact retainedCount_retainedEmb J hJ k

private def negativeIndexSet {N : ℕ} (x : Fin N → ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun i => x i = -1

private lemma insertNegative_retainedWord {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    (x : Fin N → ℤ) (hxJ : ∀ i ∈ J, x i = -1) :
    insertNegative (l := l) J (retainedWord J hJ x) = x := by
  funext i
  unfold insertNegative
  by_cases hi : i ∈ J
  · simp [hi, hxJ i hi]
  · have hlt : retainedCount J i < N - l := retainedCount_lt J hJ hi
    simp [hi, hlt]
    change retainedWord J hJ x ⟨retainedCount J i, hlt⟩ = x i
    simp only [retainedWord]
    rw [retainedEmb_retainedCount J hJ hi]

private lemma eq_retainedWord_of_insertNegative_eq {N l : ℕ} (J : Finset (Fin N))
    (hJ : J.card = l) {x : Fin N → ℤ} {y : Fin (N - l) → ℤ}
    (hy : insertNegative (l := l) J y = x) :
    y = retainedWord J hJ x := by
  funext k
  have hmemS : retainedEmb J hJ k ∈ retainedSet J :=
    Finset.orderEmbOfFin_mem (retainedSet J) (retainedSet_card J hJ) k
  have hmem : retainedEmb J hJ k ∉ J := by
    simpa [retainedSet] using hmemS
  have hlt := retainedCount_lt J hJ hmem
  have hval := congrFun hy (retainedEmb J hJ k)
  simp [insertNegative, hmem, hlt] at hval
  have hk : (⟨retainedCount J (retainedEmb J hJ k : ℕ), hlt⟩ : Fin (N - l)) = k := by
    ext
    exact retainedCount_retainedEmb J hJ k
  rw [hk] at hval
  simpa [retainedWord] using hval

private lemma nonnegativeLaw_singleton (ν : Measure ℤ) (z : ℤ) :
    nonnegativeLaw ν {z} =
      if 0 ≤ z then (ν (Ici (0 : ℤ)))⁻¹ * ν {z} else 0 := by
  unfold nonnegativeLaw
  rw [cond_apply (MeasurableSet.of_discrete)]
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz]
    have hInter : Ici (0 : ℤ) ∩ {z} = {z} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl⟩
        trivial
      · intro hw
        exact ⟨hw ▸ hz, hw⟩
    rw [hInter]
  · rw [ite_eq_right hz]
    have hInter : Ici (0 : ℤ) ∩ {z} = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨h0, rfl⟩
        exact hz h0
      · intro h
        exact h.elim
    rw [hInter, measure_empty, mul_zero]

private lemma endpointLaw_singleton
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {m : ℕ} {b : ℤ} (y : Fin m → ℤ) :
    endpointLaw ν m b {y} =
      if y ∈ endpointEvent m b then
        (intIncrementLaw ν m (endpointEvent m b))⁻¹ *
          ∏ k : Fin m, ν {y k}
      else 0 := by
  unfold endpointLaw
  rw [cond_apply (MeasurableSet.of_discrete)]
  by_cases hy : y ∈ endpointEvent m b
  · rw [ite_eq_left hy]
    have hInter : endpointEvent m b ∩ {y} = {y} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl⟩; trivial
      · intro hz; exact ⟨hz ▸ hy, hz⟩
    rw [hInter]
    have hp : intIncrementLaw ν m {y} = ∏ k : Fin m, ν {y k} := by
      rw [intIncrementLaw, Measure.pi_singleton]
    rw [hp]
  · rw [ite_eq_right hy]
    have hInter : endpointEvent m b ∩ {y} = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hz, rfl⟩; exact hy hz
      · intro h; exact h.elim
    rw [hInter, measure_empty, mul_zero]

private lemma endpointLaw_insertNegative_preimage
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {N l : ℕ} {b : ℤ}
    (J : Finset (Fin N)) (hJ : J.card = l) (x : Fin N → ℤ) :
    endpointLaw ν (N - l) b {y | insertNegative (l := l) J y = x} =
      if (∀ i ∈ J, x i = -1) then
        (if (∑ k : Fin (N - l), retainedWord J hJ x k) = b then
          (intIncrementLaw ν (N - l) (endpointEvent (N - l) b))⁻¹ *
            ∏ k : Fin (N - l), ν {retainedWord J hJ x k}
        else 0)
      else 0 := by
  let y0 := retainedWord J hJ x
  have hset : {y : Fin (N - l) → ℤ | insertNegative (l := l) J y = x} =
      if h : (∀ i ∈ J, x i = -1) then {y0} else ∅ := by
    by_cases hc : ∀ i ∈ J, x i = -1
    · rw [dite_eq_left hc]
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hy
        exact eq_retainedWord_of_insertNegative_eq J hJ hy
      · intro hy
        subst y
        exact insertNegative_retainedWord J hJ x hc
    · rw [dite_eq_right hc]
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hy
      apply hc
      intro i hi
      have := congrFun hy i
      simpa [insertNegative, hi] using this.symm
  rw [hset]
  by_cases hc : ∀ i ∈ J, x i = -1
  · rw [dite_eq_left hc, ite_eq_left hc, endpointLaw_singleton ν y0]
    by_cases hsum : (∑ k : Fin (N - l), y0 k) = b
    · have hy : y0 ∈ endpointEvent (N - l) b := hsum
      rw [ite_eq_left hy, ite_eq_left hsum]
    · have hy : y0 ∉ endpointEvent (N - l) b := hsum
      rw [ite_eq_right hy, ite_eq_right hsum]
  · have hempty : (if h : (∀ i ∈ J, x i = -1) then {y0} else ∅) = (∅ : Set (Fin (N - l) → ℤ)) :=
      dite_eq_right hc
    rw [hempty, measure_empty, ite_eq_right hc]

private lemma negativePositionsLaw_singleton {N l : ℕ} (J : Finset (Fin N)) :
    negativePositionsLaw N l {J} =
      if J.card = l then
        ((Finset.univ.filter fun J' : Finset (Fin N) => J'.card = l).card : ℝ≥0∞)⁻¹
      else 0 := by
  let s : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun J' : Finset (Fin N) => J'.card = l
  have hset : ({J' : Finset (Fin N) | J'.card = l} : Set (Finset (Fin N))) = (s : Set _) := by
    ext J'
    simp [s]
  unfold negativePositionsLaw
  rw [hset]
  let t : Finset (Finset (Fin N)) := {J}
  have ht : ({J} : Set (Finset (Fin N))) = (t : Set (Finset (Fin N))) := by simp [t]
  rw [ht]
  change uniformOn (s : Set (Finset (Fin N))) (t : Set (Finset (Fin N))) =
    if J.card = l then ((s.card : ℕ) : ℝ≥0∞)⁻¹ else 0
  rw [ProbabilityTheory.uniformOn_apply_finset]
  by_cases hJ : J.card = l
  · have hmem : J ∈ s := by simp [s, hJ]
    have hInter : s ∩ t = t := by
      change s ∩ {J} = ({J} : Finset (Finset (Fin N)))
      exact Finset.inter_singleton_of_mem hmem
    rw [ite_eq_left hJ, hInter]
    simp [s, t]
  · have hnot : J ∉ s := by simp [s, hJ]
    have hInter : s ∩ t = ∅ := by
      change s ∩ {J} = (∅ : Finset (Finset (Fin N)))
      ext J'
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro hJ' heq
      subst heq
      exact hnot hJ' 
    rw [ite_eq_right hJ, hInter]
    simp

private lemma sum_insertNegative {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    (y : Fin (N - l) → ℤ) :
    (∑ i : Fin N, insertNegative (l := l) J y i) =
      -(l : ℤ) + ∑ k : Fin (N - l), y k := by
  let f : Fin N → ℤ := fun i => insertNegative (l := l) J y i
  have hsplit : (∑ i : Fin N, f i) =
      (∑ i ∈ retainedSet J, f i) + (∑ i ∈ J, f i) := by
    simp [retainedSet]
  have hJsum : (∑ i ∈ J, f i) = -(l : ℤ) := by
    calc
      ∑ i ∈ J, f i = ∑ _i ∈ J, (-1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [f, insertNegative, hi]
      _ = -(l : ℤ) := by simp [hJ]
  have hSsum : (∑ i ∈ retainedSet J, f i) = ∑ k : Fin (N - l), y k := by
    have himg : Finset.image (retainedEmb J hJ) Finset.univ = retainedSet J := by
      simp [retainedEmb]
    rw [← himg, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro k _
      have hmemS : retainedEmb J hJ k ∈ retainedSet J :=
        Finset.orderEmbOfFin_mem (retainedSet J) (retainedSet_card J hJ) k
      have hmem : retainedEmb J hJ k ∉ J := by
        simpa [retainedSet] using hmemS
      have hlt := retainedCount_lt J hJ hmem
      simp [f, insertNegative, hmem, hlt]
      rw [show (⟨retainedCount J (retainedEmb J hJ k : ℕ), hlt⟩ : Fin (N - l)) = k from by
        ext
        exact retainedCount_retainedEmb J hJ k]
    · intro a _ b _ hab
      exact (retainedEmb J hJ).injective hab
  rw [hsplit, hJsum, hSsum, add_comm]

private lemma negativeIndexSet_insertNegative {N l : ℕ} (J : Finset (Fin N))
    (hJ : J.card = l) (y : Fin (N - l) → ℤ) (hy : ∀ k, 0 ≤ y k) :
    negativeIndexSet (insertNegative (l := l) J y) = J := by
  ext i
  simp only [negativeIndexSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ J
  · simp [insertNegative, hi]
  · have hlt := retainedCount_lt J hJ hi
    have hval : 0 ≤ y ⟨retainedCount J i, hlt⟩ := hy _
    constructor
    · intro heq
      simp [insertNegative, hi, hlt] at heq
      omega
    · intro h
      exact (hi h).elim

private lemma insertNegative_mem_wordEvent {N l : ℕ} (J : Finset (Fin N))
    (hJ : J.card = l) (y : Fin (N - l) → ℤ) (hy : ∀ k, 0 ≤ y k)
    (hsum : (∑ k : Fin (N - l), y k) = (l : ℤ) - 1) :
    insertNegative (l := l) J y ∈
      {x : Fin N → ℤ | (∑ i, x i) = -1 ∧
        (Finset.univ.filter fun i => x i = -1).card = l} := by
  refine ⟨?_, ?_⟩
  · rw [sum_insertNegative J hJ y, hsum]
    ring
  · have hneg := negativeIndexSet_insertNegative J hJ y hy
    change (negativeIndexSet (insertNegative (l := l) J y)).card = l
    rw [hneg, hJ]

private lemma measure_singleton_eq_Ici_mul_nonnegative
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hskip : ∀ j < (-1 : ℤ), ν {j} = 0)
    (hν0 : ν (Ici (0 : ℤ)) ≠ 0) {z : ℤ} (hz1 : z ≠ -1) :
    ν {z} = ν (Ici (0 : ℤ)) * nonnegativeLaw ν {z} := by
  by_cases hz : 0 ≤ z
  · rw [nonnegativeLaw_singleton, ite_eq_left hz, ← mul_assoc,
      ENNReal.mul_inv_cancel hν0 (measure_ne_top _ _), one_mul]
  · have hlt : z < -1 := by omega
    have hz0 : ¬ 0 ≤ z := hz
    rw [nonnegativeLaw_singleton, ite_eq_right hz0, mul_zero]
    exact hskip z hlt

private lemma map_insertNegative_singleton
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν0 : ν (Ici (0 : ℤ)) ≠ 0)
    {N l : ℕ} {b : ℤ}
    (hE : intIncrementLaw (nonnegativeLaw ν) (N - l) (endpointEvent (N - l) b) ≠ 0)
    (x : Fin N → ℤ) :
    Measure.map (fun p : Finset (Fin N) × (Fin (N - l) → ℤ) =>
        insertNegative (N := N) (l := l) p.1 p.2)
      ((negativePositionsLaw N l).prod
        (endpointLaw (nonnegativeLaw ν) (N - l) b)) {x} =
      ∑ J : Finset (Fin N),
        endpointLaw (nonnegativeLaw ν) (N - l) b
          {y | insertNegative (N := N) (l := l) J y = x} * negativePositionsLaw N l {J} := by
  have : IsProbabilityMeasure (nonnegativeLaw ν) := by
    unfold nonnegativeLaw
    exact cond_isProbabilityMeasure hν0
  have : IsProbabilityMeasure (endpointLaw (nonnegativeLaw ν) (N - l) b) := by
    unfold endpointLaw
    exact cond_isProbabilityMeasure hE
  let F : Finset (Fin N) × (Fin (N - l) → ℤ) → Fin N → ℤ :=
    fun p => insertNegative (N := N) (l := l) p.1 p.2
  have hmeas : Measurable F := Measurable.of_discrete
  change Measure.map F ((negativePositionsLaw N l).prod
      (endpointLaw (nonnegativeLaw ν) (N - l) b)) {x} = _
  rw [Measure.map_apply hmeas (MeasurableSet.of_discrete)]
  rw [Measure.prod_apply (MeasurableSet.of_discrete)]
  rw [lintegral_fintype]
  apply Finset.sum_congr rfl
  intro J _
  congr 1

private lemma prod_singletons_eq_neg_mul_retained
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hskip : ∀ j < (-1 : ℤ), ν {j} = 0)
    (hν0 : ν (Ici (0 : ℤ)) ≠ 0)
    {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    (x : Fin N → ℤ) (hJx : J = negativeIndexSet x) :
    (∏ i : Fin N, ν {x i}) =
      (ν {-1}) ^ l * (ν (Ici (0 : ℤ))) ^ (N - l) *
        ∏ k : Fin (N - l), nonnegativeLaw ν {retainedWord J hJ x k} := by
  let y := retainedWord J hJ x
  have hsplit : (∏ i : Fin N, ν {x i}) =
      (∏ i ∈ retainedSet J, ν {x i}) * (∏ i ∈ J, ν {x i}) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ J)]
    rfl
  have hJprod : (∏ i ∈ J, ν {x i}) = (ν {-1}) ^ l := by
    have hx : ∀ i ∈ J, x i = -1 := by
      intro i hi
      have : i ∈ negativeIndexSet x := by
        simpa [hJx] using hi
      simpa [negativeIndexSet] using this
    calc
      ∏ i ∈ J, ν {x i} = ∏ _i ∈ J, ν {-1} := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [hx i hi]
      _ = (ν {-1}) ^ l := by simp [hJ]
  have hSprod : (∏ i ∈ retainedSet J, ν {x i}) =
      (ν (Ici (0 : ℤ))) ^ (N - l) *
        ∏ k : Fin (N - l), nonnegativeLaw ν {y k} := by
    have himg : Finset.image (retainedEmb J hJ) Finset.univ = retainedSet J := by
      simp [retainedEmb]
    rw [← himg, Finset.prod_image]
    · trans (∏ k : Fin (N - l), ν (Ici (0 : ℤ)) * nonnegativeLaw ν {y k})
      · apply Finset.prod_congr rfl
        intro k _
        have hmemS : retainedEmb J hJ k ∈ retainedSet J :=
          Finset.orderEmbOfFin_mem (retainedSet J) (retainedSet_card J hJ) k
        have hmem : retainedEmb J hJ k ∉ J := by
          simpa [retainedSet] using hmemS
        have hz1 : y k ≠ -1 := by
          have : retainedEmb J hJ k ∉ negativeIndexSet x := by
            simpa [hJx] using hmem
          simpa [negativeIndexSet, y, retainedWord] using this
        exact measure_singleton_eq_Ici_mul_nonnegative ν hskip hν0 hz1
      · rw [Finset.prod_mul_distrib]
        simp [y, retainedWord]
    · intro a _ b _ hab
      exact (retainedEmb J hJ).injective hab
  rw [hsplit, hSprod, hJprod]
  ac_rfl

private def wordEvent (N l : ℕ) : Set (Fin N → ℤ) :=
  {x | (∑ i, x i) = -1 ∧ (Finset.univ.filter fun i => x i = -1).card = l}

private lemma nonnegativeLaw_of_neg (ν : Measure ℤ) {z : ℤ} (hz : z < 0) :
    nonnegativeLaw ν {z} = 0 := by
  rw [nonnegativeLaw_singleton, ite_eq_right (by omega : ¬ 0 ≤ z)]

private lemma map_insertNegative_singleton_of_mem_wordEvent
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν0 : ν (Ici (0 : ℤ)) ≠ 0)
    {N l : ℕ} {b : ℤ} (hb : b = (l : ℤ) - 1)
    (hE : intIncrementLaw (nonnegativeLaw ν) (N - l) (endpointEvent (N - l) b) ≠ 0)
    {x : Fin N → ℤ} (J : Finset (Fin N)) (hJ : J.card = l)
    (hJx : J = negativeIndexSet x) (hx : x ∈ wordEvent N l) :
    Measure.map (fun p : Finset (Fin N) × (Fin (N - l) → ℤ) =>
        insertNegative (N := N) (l := l) p.1 p.2)
      ((negativePositionsLaw N l).prod
        (endpointLaw (nonnegativeLaw ν) (N - l) b)) {x} =
      ((Finset.univ.filter fun J' : Finset (Fin N) => J'.card = l).card : ℝ≥0∞)⁻¹ *
        (intIncrementLaw (nonnegativeLaw ν) (N - l)
          (endpointEvent (N - l) b))⁻¹ *
          ∏ k : Fin (N - l), nonnegativeLaw ν {retainedWord J hJ x k} := by
  have : IsProbabilityMeasure (nonnegativeLaw ν) := by
    unfold nonnegativeLaw
    exact cond_isProbabilityMeasure hν0
  let y := retainedWord J hJ x
  have hJx' : ∀ i ∈ J, x i = -1 := by
    intro i hi
    have : i ∈ negativeIndexSet x := by
      simpa [hJx] using hi
    simpa [negativeIndexSet] using this
  have hrec : insertNegative (N := N) (l := l) J y = x :=
    insertNegative_retainedWord J hJ x hJx'
  have hsum : (∑ k : Fin (N - l), y k) = b := by
    have hsum0 : (∑ i, x i) = -(l : ℤ) + ∑ k : Fin (N - l), y k := by
      rw [← hrec]
      exact sum_insertNegative J hJ y
    have h1 : -(l : ℤ) + ∑ k : Fin (N - l), y k = -1 := by
      rw [← hsum0, hx.1]
    omega
  rw [map_insertNegative_singleton ν hν0 hE x]
  rw [Finset.sum_eq_single_of_mem J (Finset.mem_univ J)]
  · have hc : ∀ i ∈ J, x i = -1 := hJx'
    have hpre : endpointLaw (nonnegativeLaw ν) (N - l) b
        {y' | insertNegative (N := N) (l := l) J y' = x} =
        (intIncrementLaw (nonnegativeLaw ν) (N - l)
          (endpointEvent (N - l) b))⁻¹ * ∏ k : Fin (N - l), nonnegativeLaw ν {y k} := by
      rw [endpointLaw_insertNegative_preimage (nonnegativeLaw ν) J hJ x,
        ite_eq_left hc, ite_eq_left hsum]
    have hneg : negativePositionsLaw N l {J} =
        ((Finset.univ.filter fun J' : Finset (Fin N) => J'.card = l).card : ℝ≥0∞)⁻¹ := by
      rw [negativePositionsLaw_singleton J, ite_eq_left hJ]
    rw [hpre, hneg]
    ac_rfl
  · intro J' _ hne
    by_cases hJ' : J'.card = l
    · have hpre0 : endpointLaw (nonnegativeLaw ν) (N - l) b
          {y' | insertNegative (N := N) (l := l) J' y' = x} = 0 := by
        rw [endpointLaw_insertNegative_preimage (nonnegativeLaw ν) J' hJ' x]
        have hnotc : ¬ (∀ i ∈ J', x i = -1) := by
          intro hc
          apply hne
          have hsub : J' ⊆ J := by
            intro i hi
            rw [hJx]
            simp [negativeIndexSet, hc i hi]
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hJ', hJ])
        rw [ite_eq_right hnotc]
      rw [hpre0, zero_mul]
    · have hneg0 : negativePositionsLaw N l {J'} = 0 := by
        rw [negativePositionsLaw_singleton J', ite_eq_right hJ']
      simp [hneg0]

private lemma map_insertNegative_singleton_of_not_mem_wordEvent
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (hν0 : ν (Ici (0 : ℤ)) ≠ 0)
    {N l : ℕ} {b : ℤ} (hb : b = (l : ℤ) - 1)
    (hE : intIncrementLaw (nonnegativeLaw ν) (N - l) (endpointEvent (N - l) b) ≠ 0)
    {x : Fin N → ℤ} (hx : x ∉ wordEvent N l) :
    Measure.map (fun p : Finset (Fin N) × (Fin (N - l) → ℤ) =>
        insertNegative (N := N) (l := l) p.1 p.2)
      ((negativePositionsLaw N l).prod
        (endpointLaw (nonnegativeLaw ν) (N - l) b)) {x} = 0 := by
  have : IsProbabilityMeasure (nonnegativeLaw ν) := by
    unfold nonnegativeLaw
    exact cond_isProbabilityMeasure hν0
  rw [map_insertNegative_singleton ν hν0 hE x]
  apply Finset.sum_eq_zero
  intro J _
  by_cases hJ : J.card = l
  · rw [endpointLaw_insertNegative_preimage (nonnegativeLaw ν) J hJ x]
    by_cases hc : ∀ i ∈ J, x i = -1
    · rw [ite_eq_left hc]
      by_cases hsum : (∑ k : Fin (N - l), retainedWord J hJ x k) = b
      · rw [ite_eq_left hsum]
        have hnotnonneg : ¬ ∀ k : Fin (N - l), 0 ≤ retainedWord J hJ x k := by
          intro hy
          apply hx
          have hrec := insertNegative_retainedWord J hJ x hc
          have hmem := insertNegative_mem_wordEvent J hJ (retainedWord J hJ x) hy
            (by rw [← hb]; exact hsum)
          simpa [wordEvent, hrec] using hmem
        push Not at hnotnonneg
        obtain ⟨k, hk⟩ := hnotnonneg
        have hzero : nonnegativeLaw ν {retainedWord J hJ x k} = 0 :=
          nonnegativeLaw_of_neg ν (by omega : retainedWord J hJ x k < 0)
        have hprod0 : (∏ k : Fin (N - l), nonnegativeLaw ν {retainedWord J hJ x k}) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) hzero
        simp [hprod0]
      · rw [ite_eq_right hsum]
        simp
    · rw [ite_eq_right hc]
      simp
  · have hneg0 : negativePositionsLaw N l {J} = 0 := by
      rw [negativePositionsLaw_singleton J, ite_eq_right hJ]
    simp [hneg0]

private lemma tsum_measure_singleton_eq_one {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑' x, μ {x} = 1 := by
  have h := lintegral_countable' (μ := μ) (fun _ : α => (1 : ℝ≥0∞))
  rw [lintegral_one, measure_univ] at h
  simpa using h.symm

/-- At fixed counts the negative positions are uniform and independent of the retained
word. The latter is the nonnegative walk conditioned on its uncentered endpoint. -/
theorem bicondBridge_factorization (ν : PMF ℤ) {n K : ℕ} (hn : 1 ≤ n)
    (hskip : ∀ j < (-1 : ℤ), ν j = 0)
    (hpos : intIncrementLaw ν.toMeasure (n + 1) (bicondBridgeEvent n K) ≠ 0) :
    let l := K - 1
    let m := n + 1 - l
    let nuPlus := nonnegativeLaw ν.toMeasure
    let b := (K : ℤ) - 2
    2 ≤ K ∧ K ≤ n + 1 ∧ 0 < (ν (-1)).toReal ∧ (ν (-1)).toReal < 1 ∧
    intIncrementLaw nuPlus m (endpointEvent m b) ≠ 0 ∧
    bicondBridgeWordLaw ν n K =
      ((negativePositionsLaw (n + 1) l).prod (endpointLaw nuPlus m b)).map
        (fun p => insertNegative (l := l) p.1 p.2) := by
  dsimp only
  set N : ℕ := n + 1 with hN
  set l : ℕ := K - 1 with hl
  set m : ℕ := N - l with hm
  set b : ℤ := (K : ℤ) - 2 with hb
  set νp : Measure ℤ := nonnegativeLaw ν.toMeasure with hνp
  have hskip_meas : ∀ j < (-1 : ℤ), ν.toMeasure {j} = 0 := by
    intro j hj
    rw [PMF.toMeasure_apply_singleton ν j (MeasurableSet.of_discrete)]
    simp [hskip j hj]
  obtain ⟨x0, hx0mem, hx0pos⟩ :=
    exists_singleton_ne_zero_of_measure_ne_zero hpos
  have hx0word : x0 ∈ wordEvent N l := by
    change (∑ i : Fin N, x0 i) = -1 ∧
      (Finset.univ.filter fun i => x0 i = -1).card = l
    refine ⟨?_, ?_⟩
    · simpa [bicondBridgeEvent, hN] using hx0mem.1
    · simpa [bicondBridgeEvent, hN, hl] using hx0mem.2
  have hprod0 : (∏ i : Fin N, ν.toMeasure {x0 i}) ≠ 0 := by
    rw [intIncrementLaw, Measure.pi_singleton] at hx0pos
    exact hx0pos
  have hfac : ∀ i : Fin N, ν.toMeasure {x0 i} ≠ 0 := by
    intro i
    exact Finset.prod_ne_zero_iff.mp hprod0 i (Finset.mem_univ i)
  have hge : ∀ i : Fin N, (-1 : ℤ) ≤ x0 i := by
    intro i
    by_contra hlt
    push Not at hlt
    exact hfac i (hskip_meas (x0 i) hlt)
  let J0 : Finset (Fin N) := negativeIndexSet x0
  have hJ0cardK : J0.card = K - 1 := by
    simpa [J0, negativeIndexSet, bicondBridgeEvent] using hx0mem.2
  have hJ0card : J0.card = l := by
    rw [hJ0cardK, hl]
  have hKge2 : 2 ≤ K := by
    by_contra hK
    have hK01 : K = 0 ∨ K = 1 := by omega
    have hl0 : l = 0 := by
      rcases hK01 with rfl | rfl <;> simp [hl]
    have hJempty : J0 = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [hJ0card, hl0]
    have hnonneg : ∀ i : Fin N, 0 ≤ x0 i := by
      intro i
      have h1 := hge i
      have hne : x0 i ≠ -1 := by
        intro heq
        have : i ∈ J0 := by simp [J0, negativeIndexSet, heq]
        rw [hJempty] at this
        simp at this
      omega
    have hsum_nonneg : 0 ≤ ∑ i : Fin N, x0 i :=
      Finset.sum_nonneg (fun i _ => hnonneg i)
    have hsum := hx0word.1
    omega
  have hKle : K ≤ n + 1 := by
    have hcard_le : J0.card ≤ n + 1 := by
      have := Finset.card_le_univ J0
      simpa [hN] using this
    have hlt : J0.card < n + 1 := by
      rcases lt_or_eq_of_le hcard_le with h | h
      · exact h
      · exfalso
        have hJuniv : J0 = Finset.univ :=
          Finset.eq_univ_of_card J0 (by simpa [hN] using h)
        have hsum : (∑ i : Fin N, x0 i) = -((N : ℕ) : ℤ) := by
          have hxall : ∀ i : Fin N, x0 i = -1 := by
            intro i
            have : i ∈ J0 := by rw [hJuniv]; exact Finset.mem_univ i
            simpa [J0, negativeIndexSet] using this
          simp [hxall]
        have hsum' : (∑ i : Fin (n + 1), x0 i) = -((n + 1 : ℕ) : ℤ) := by
          simpa [hN] using hsum
        have hneg1' : (∑ i : Fin (n + 1), x0 i) = -1 := by
          simpa [hN] using hx0word.1
        omega
    omega
  have hνneg_ne : ν (-1) ≠ 0 := by
    have hlpos : 0 < l := by omega
    have hne : J0.Nonempty := Finset.card_pos.mp (by rw [hJ0card]; exact hlpos)
    obtain ⟨i, hi⟩ := hne
    have hxi : x0 i = -1 := by
      simpa [J0, negativeIndexSet] using hi
    have hfac0 := hfac i
    rw [hxi] at hfac0
    rw [PMF.toMeasure_apply_singleton ν (-1) (MeasurableSet.of_discrete)] at hfac0
    intro hzero
    apply hfac0
    simp [hzero]
  have hνneg_pos : 0 < (ν (-1)).toReal :=
    ENNReal.toReal_pos hνneg_ne (ν.apply_ne_top (-1))
  have hl_lt_N : l < N := by
    rw [hl, hN]
    omega
  have hJ0ne : J0 ≠ Finset.univ := by
    intro h
    have hcard := congrArg Finset.card h
    rw [hJ0card, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨i0, hi0⟩ : ∃ i : Fin N, i ∉ J0 := by
    by_contra h
    push Not at h
    exact hJ0ne (by ext i; simp [h i])
  have hxi0_ne_neg1 : x0 i0 ≠ -1 := by
    intro heq
    apply hi0
    simp [J0, negativeIndexSet, heq]
  have hxi0_nonneg : 0 ≤ x0 i0 := by
    have := hge i0
    omega
  have hIci0_ne : ν.toMeasure (Ici (0 : ℤ)) ≠ 0 := by
    intro hzero
    exact hfac i0 (measure_mono_null (Set.singleton_subset_iff.mpr hxi0_nonneg) hzero)
  have hνp_prob : IsProbabilityMeasure νp := by
    rw [hνp]
    unfold nonnegativeLaw
    exact cond_isProbabilityMeasure hIci0_ne
  have : IsProbabilityMeasure νp := hνp_prob
  have hνneg_lt_one : (ν (-1)).toReal < 1 := by
    have hdisj : Disjoint ({(-1 : ℤ)} : Set ℤ) (Ici (0 : ℤ)) :=
      Set.disjoint_singleton_left.mpr (by norm_num)
    have hle_sum : ν.toMeasure {(-1 : ℤ)} + ν.toMeasure (Ici (0 : ℤ)) ≤ 1 := by
      calc
        ν.toMeasure {(-1 : ℤ)} + ν.toMeasure (Ici (0 : ℤ)) =
            ν.toMeasure ({(-1 : ℤ)} ∪ Ici (0 : ℤ)) := by
          rw [measure_union hdisj MeasurableSet.of_discrete]
        _ ≤ ν.toMeasure Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hle_real : (ν.toMeasure {(-1 : ℤ)}).toReal +
        (ν.toMeasure (Ici (0 : ℤ))).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hle_sum
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_one] at this
      exact this
    have hbpos : 0 < (ν.toMeasure (Ici (0 : ℤ))).toReal :=
      ENNReal.toReal_pos hIci0_ne (measure_ne_top _ _)
    have ha_lt : (ν.toMeasure {(-1 : ℤ)}).toReal < 1 := by linarith
    rw [PMF.toMeasure_apply_singleton ν (-1) (MeasurableSet.of_discrete)] at ha_lt
    simpa using ha_lt
  let y0 := retainedWord J0 hJ0card x0
  have hx0J : ∀ i ∈ J0, x0 i = -1 := by
    intro i hi
    simpa [J0, negativeIndexSet] using hi
  have hrec0 : insertNegative (l := l) J0 y0 = x0 :=
    insertNegative_retainedWord J0 hJ0card x0 hx0J
  have hb_eq : b = (l : ℤ) - 1 := by
    rw [hb, hl]
    have hKge2' : (2 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hKge2
    omega
  have hsum_y0 : (∑ k : Fin m, y0 k) = b := by
    have hsum0 : (∑ i, x0 i) = -(l : ℤ) + ∑ k : Fin m, y0 k := by
      rw [← hrec0]
      exact sum_insertNegative J0 hJ0card y0
    have h1 : -(l : ℤ) + ∑ k : Fin m, y0 k = -1 := by
      rw [← hsum0]
      exact hx0word.1
    have h2 : (∑ k : Fin m, y0 k) = (l : ℤ) - 1 := by
      calc
        ∑ k : Fin m, y0 k = 0 + ∑ k : Fin m, y0 k := by rw [zero_add]
        _ = ((l : ℤ) + -(l : ℤ)) + ∑ k : Fin m, y0 k := by rw [add_neg_cancel]
        _ = (l : ℤ) + (-(l : ℤ) + ∑ k : Fin m, y0 k) := by rw [add_assoc]
        _ = (l : ℤ) + (-1) := by rw [h1]
        _ = (l : ℤ) - 1 := by ring
    rw [hb_eq]
    exact h2
  have hy0_nonneg : ∀ k : Fin m, 0 ≤ y0 k := by
    intro k
    have hmemS : retainedEmb J0 hJ0card k ∈ retainedSet J0 :=
      Finset.orderEmbOfFin_mem (retainedSet J0) (retainedSet_card J0 hJ0card) k
    have hmem : retainedEmb J0 hJ0card k ∉ J0 := by
      simpa [retainedSet] using hmemS
    have hgek := hge (retainedEmb J0 hJ0card k)
    have hnek : x0 (retainedEmb J0 hJ0card k) ≠ -1 := by
      intro heq
      apply hmem
      change retainedEmb J0 hJ0card k ∈ negativeIndexSet x0
      simp [negativeIndexSet, heq]
    change 0 ≤ x0 (retainedEmb J0 hJ0card k)
    omega
  have hprod_y0_ne : (∏ k : Fin m, νp {y0 k}) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    have hmemS : retainedEmb J0 hJ0card k ∈ retainedSet J0 :=
      Finset.orderEmbOfFin_mem (retainedSet J0) (retainedSet_card J0 hJ0card) k
    have hmem : retainedEmb J0 hJ0card k ∉ J0 := by
      simpa [retainedSet] using hmemS
    have hgek := hge (retainedEmb J0 hJ0card k)
    have hnek : x0 (retainedEmb J0 hJ0card k) ≠ -1 := by
      intro heq
      apply hmem
      change retainedEmb J0 hJ0card k ∈ negativeIndexSet x0
      simp [negativeIndexSet, heq]
    have hnonnegk : 0 ≤ x0 (retainedEmb J0 hJ0card k) := by omega
    have hfac_e := hfac (retainedEmb J0 hJ0card k)
    have hny0 : 0 ≤ y0 k := by simpa [y0, retainedWord] using hnonnegk
    have hfac_y : ν.toMeasure {y0 k} ≠ 0 := by simpa [y0, retainedWord] using hfac_e
    change νp {y0 k} ≠ 0
    rw [hνp, nonnegativeLaw_singleton, ite_eq_left hny0]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hfac_y
  have hsingle_y0 : intIncrementLaw νp m {y0} ≠ 0 := by
    rw [intIncrementLaw, Measure.pi_singleton]
    exact hprod_y0_ne
  have hE : intIncrementLaw νp m (endpointEvent m b) ≠ 0 := by
    intro hzero
    have hy0 : y0 ∈ endpointEvent m b := hsum_y0
    exact hsingle_y0 (measure_mono_null (Set.singleton_subset_iff.mpr hy0) hzero)
  refine ⟨hKge2, hKle, hνneg_pos, hνneg_lt_one, hE, ?_⟩
  let C : ℕ := (Finset.univ.filter fun J' : Finset (Fin N) => J'.card = l).card
  let E : ℝ≥0∞ := intIncrementLaw νp m (endpointEvent m b)
  let M : ℝ≥0∞ := intIncrementLaw ν.toMeasure N (wordEvent N l)
  let α : ℝ≥0∞ := M⁻¹ * (ν.toMeasure {-1}) ^ l * (ν.toMeasure (Ici (0 : ℤ))) ^ m
  let β : ℝ≥0∞ := ((C : ℕ) : ℝ≥0∞)⁻¹ * E⁻¹
  let W : (Fin N → ℤ) → ℝ≥0∞ := fun x =>
    if hx : x ∈ wordEvent N l then
      let hJ : (negativeIndexSet x).card = l := by simpa [negativeIndexSet] using hx.2
      ∏ k : Fin m, νp {retainedWord (negativeIndexSet x) hJ x k}
    else 0
  have hwordEvent_eq : wordEvent N l = bicondBridgeEvent n K := by
    ext x
    change ((∑ i : Fin N, x i) = -1 ∧
        (Finset.univ.filter fun i => x i = -1).card = l) ↔
      ((∑ i : Fin (n + 1), x i) = -1 ∧
        (Finset.univ.filter fun i => x i = -1).card = K - 1)
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨by simpa [hN] using h1, by simpa [hN, hl] using h2⟩
    · exact ⟨by simpa [hN] using h1, by simpa [hN, hl] using h2⟩
  have hM : M ≠ 0 := by
    simpa [M, hwordEvent_eq, hN] using hpos
  have hLHS : ∀ x : Fin N → ℤ,
      ProbabilityTheory.cond (intIncrementLaw ν.toMeasure N) (wordEvent N l) {x} =
        α * W x := by
    intro x
    by_cases hx : x ∈ wordEvent N l
    · rw [ProbabilityTheory.cond_apply (MeasurableSet.of_discrete)]
      have hInter : wordEvent N l ∩ {x} = {x} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, rfl⟩; trivial
        · intro hz; exact ⟨hz ▸ hx, hz⟩
      rw [hInter]
      have hsingle : intIncrementLaw ν.toMeasure N {x} =
          ∏ i : Fin N, ν.toMeasure {x i} := by
        rw [intIncrementLaw, Measure.pi_singleton]
      rw [hsingle]
      have hJcard : (negativeIndexSet x).card = l := by
        simpa [negativeIndexSet] using hx.2
      have hprod := prod_singletons_eq_neg_mul_retained ν.toMeasure hskip_meas hIci0_ne
        (negativeIndexSet x) hJcard x rfl
      rw [← hνp] at hprod
      have hWx : W x = ∏ k : Fin m, νp {retainedWord (negativeIndexSet x) hJcard x k} := by
        simp [W, hx]
      rw [hWx, hprod]
      simp only [α, M]
      ac_rfl
    · have hInter : wordEvent N l ∩ {x} = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
        constructor
        · rintro ⟨hz, rfl⟩; exact hx hz
        · intro h; exact h.elim
      rw [ProbabilityTheory.cond_apply (MeasurableSet.of_discrete), hInter, measure_empty, mul_zero]
      simp [W, hx]
  have hRHS : ∀ x : Fin N → ℤ,
      Measure.map (fun p : Finset (Fin N) × (Fin m → ℤ) =>
        insertNegative (l := l) p.1 p.2)
        ((negativePositionsLaw N l).prod (endpointLaw νp m b)) {x} = β * W x := by
    intro x
    by_cases hx : x ∈ wordEvent N l
    · have hJcard : (negativeIndexSet x).card = l := by
        simpa [negativeIndexSet] using hx.2
      have h := map_insertNegative_singleton_of_mem_wordEvent ν.toMeasure hIci0_ne hb_eq
        (by simpa [E, hνp] using hE) (x := x) (negativeIndexSet x) hJcard rfl hx
      simpa [W, β, C, E, hx, ← hνp] using h
    · have h := map_insertNegative_singleton_of_not_mem_wordEvent ν.toMeasure hIci0_ne hb_eq
        (by simpa [E, hνp] using hE) hx
      simpa [W, hx, ← hνp] using h
  have hWx0 : W x0 ≠ 0 := by
    simpa [W, y0, hx0word] using hprod_y0_ne
  have hS_ne : (∑' x : Fin N → ℤ, W x) ≠ 0 := by
    intro hzero
    have hle : W x0 ≤ ∑' x : Fin N → ℤ, W x := ENNReal.le_tsum x0
    rw [hzero] at hle
    exact hWx0 (nonpos_iff_eq_zero.mp hle)
  have hnegProb : IsProbabilityMeasure (negativePositionsLaw N l) := by
    unfold negativePositionsLaw
    exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _)
      ⟨J0, by simpa [negativeIndexSet] using hJ0card⟩
  have hendProb : IsProbabilityMeasure (endpointLaw νp m b) := by
    unfold endpointLaw
    exact ProbabilityTheory.cond_isProbabilityMeasure hE
  have hcondProb : IsProbabilityMeasure
      (ProbabilityTheory.cond (intIncrementLaw ν.toMeasure N) (wordEvent N l)) :=
    ProbabilityTheory.cond_isProbabilityMeasure hM
  have hsumL : ∑' x : Fin N → ℤ,
      ProbabilityTheory.cond (intIncrementLaw ν.toMeasure N) (wordEvent N l) {x} = 1 :=
    tsum_measure_singleton_eq_one _
  have hsumR : ∑' x : Fin N → ℤ,
      Measure.map (fun p : Finset (Fin N) × (Fin m → ℤ) =>
        insertNegative (l := l) p.1 p.2)
        ((negativePositionsLaw N l).prod (endpointLaw νp m b)) {x} = 1 :=
    tsum_measure_singleton_eq_one _
  have hsumLα : α * (∑' x : Fin N → ℤ, W x) = 1 := by
    rw [← ENNReal.tsum_mul_left]
    rw [← hsumL]
    exact tsum_congr fun x => (hLHS x).symm
  have hsumRβ : β * (∑' x : Fin N → ℤ, W x) = 1 := by
    rw [← ENNReal.tsum_mul_left]
    rw [← hsumR]
    exact tsum_congr fun x => (hRHS x).symm
  have hαβ : α = β := by
    rw [ENNReal.eq_inv_of_mul_eq_one_left hsumLα,
      ENNReal.eq_inv_of_mul_eq_one_left hsumRβ]
  apply Measure.ext_of_singleton
  intro x
  have hLHSword : bicondBridgeWordLaw ν n K {x} =
      ProbabilityTheory.cond (intIncrementLaw ν.toMeasure N) (wordEvent N l) {x} := by
    unfold bicondBridgeWordLaw
    rw [hwordEvent_eq]
  rw [hLHSword, hLHS x, hαβ, hRHS x]

end Cor31

end LevyMaps
