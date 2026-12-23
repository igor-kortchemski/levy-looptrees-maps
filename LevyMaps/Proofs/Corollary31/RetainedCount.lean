module

public import LevyMaps.Proofs.Corollary31.WordDefinitions
public import BGW.Skorokhod.ExchangeableBlockBridgeAuxMaximal
public import Mathlib.Probability.UniformOn

/-!
# Fluctuations of the retained positions
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

namespace Cor31

private lemma card_fin_filter_lt {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter (fun i : Fin N => (i : ℕ) < k)).card = k := by
  by_cases hkN : k = N
  · subst k
    simp
  · have hlt : k < N := lt_of_le_of_ne hk hkN
    rw [show Finset.univ.filter (fun i : Fin N => (i : ℕ) < k) = Finset.Iio (⟨k, hlt⟩ : Fin N) by
      ext i
      simp [Finset.mem_Iio, Fin.lt_def]]
    exact Fin.card_Iio _

/-- The centred row of retained indicators: `1 - (N - l)/N` at the first `N - l`
values and `-(N - l)/N` at the others. -/
private def retainedStepRow (N l : ℕ) : Fin N → ℝ :=
  fun i => (if (i : ℕ) < N - l then (1 : ℝ) else 0) - ((N - l : ℕ) : ℝ) / (N : ℝ)

private lemma retainedStepRow_sum (N l : ℕ) :
    (∑ i : Fin N, retainedStepRow N l i) = 0 := by
  classical
  unfold retainedStepRow
  rw [Finset.sum_sub_distrib]
  have hcard : (Finset.univ.filter (fun i : Fin N => (i : ℕ) < N - l)).card = N - l :=
    card_fin_filter_lt (Nat.sub_le N l)
  have hsum : (∑ i : Fin N, (if (i : ℕ) < N - l then (1 : ℝ) else 0)) = ((N - l : ℕ) : ℝ) := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, hcard]
    simp
  rw [hsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hN : N = 0
  · subst N
    simp
  · have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    field_simp [hNpos]
    ring


open BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open BGW.Probability.BridgeConvergence (prefixLaw endValue)


private lemma retainedStepRow_sq_le_one {N l : ℕ} (i : Fin N) :
    (retainedStepRow N l i) ^ 2 ≤ 1 := by
  rw [sq_le_one_iff_abs_le_one, abs_le]
  have hN : 0 < N := i.pos
  have hm_le : (N - l : ℕ) ≤ N := Nat.sub_le N l
  have hp0 : 0 ≤ ((N - l : ℕ) : ℝ) / (N : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp1 : ((N - l : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact_mod_cast hm_le
  unfold retainedStepRow
  split_ifs <;> constructor <;> linarith

private lemma sum_sq_retainedStepRow_le {N l : ℕ} :
    (∑ i : Fin N, (retainedStepRow N l i) ^ 2) ≤ (N : ℝ) := by
  calc
    (∑ i : Fin N, (retainedStepRow N l i) ^ 2)
        ≤ ∑ _i : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => retainedStepRow_sq_le_one (N := N) (l := l) i
    _ = (N : ℝ) := by simp

private def negPosOfPerm (N l : ℕ) (π : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => N - l ≤ (π i : ℕ)

private lemma card_negPosOfPerm {N l : ℕ} (hl : l ≤ N) (π : Equiv.Perm (Fin N)) :
    (negPosOfPerm N l π).card = l := by
  by_cases hl0 : l = 0
  · subst l
    have hempty : negPosOfPerm N 0 π = ∅ := by
      ext i
      simp only [negPosOfPerm, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      have hlt : (π i : ℕ) < N := (π i).isLt
      omega
    rw [hempty]
    simp
  · by_cases hlN : l = N
    · subst l
      simp [negPosOfPerm]
    · have hlt : l < N := lt_of_le_of_ne hl hlN
      let m := N - l
      have hm : m < N := Nat.sub_lt (by omega) (by omega)
      have hbij : (negPosOfPerm N l π).card = (Finset.Ici (⟨m, hm⟩ : Fin N)).card := by
        refine Finset.card_bij (fun a _ => π a) ?_ ?_ ?_
        · intro a ha
          simp only [negPosOfPerm, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          rw [Finset.mem_Ici, Fin.le_iff_val_le_val]
          exact ha
        · intro a₁ _ a₂ _ h
          exact π.injective h
        · intro b hb
          rw [Finset.mem_Ici, Fin.le_iff_val_le_val] at hb
          refine ⟨π.symm b, ?_, by simp⟩
          simp only [negPosOfPerm, Finset.mem_filter, Finset.mem_univ, true_and]
          have hπ : π (π.symm b) = b := by simp
          rw [hπ]
          exact hb
      rw [hbij, Fin.card_Ici]
      simpa [m] using Nat.sub_sub_self hl


private def lSubsets (N l : ℕ) : Finset (Finset (Fin N)) :=
  Finset.univ.filter fun J : Finset (Fin N) => J.card = l

private def lSubsetsBase (N l : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => (i : ℕ) < l

private def permFiber (N l : ℕ) (J : Finset (Fin N)) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun π : Equiv.Perm (Fin N) => negPosOfPerm N l π = J

private lemma exists_perm_preimage {N : ℕ} {J₁ J₂ : Finset (Fin N)}
    (h : J₁.card = J₂.card) :
    ∃ e : Equiv.Perm (Fin N), ∀ i : Fin N, e i ∈ J₁ ↔ i ∈ J₂ := by
  classical
  let eIn : {i : Fin N // i ∈ J₂} ≃ {i : Fin N // i ∈ J₁} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      simpa using h.symm)
  have hIn : Fintype.card {i : Fin N // i ∈ J₂} = Fintype.card {i : Fin N // i ∈ J₁} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa using h.symm
  let eOut : {i : Fin N // i ∉ J₂} ≃ {i : Fin N // i ∉ J₁} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hIn])
  let e : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (fun i : Fin N => i ∈ J₂)).symm.trans
      ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (fun i : Fin N => i ∈ J₁)))
  refine ⟨e, fun i => ?_⟩
  by_cases hi : i ∈ J₂
  · have he : e i = eIn ⟨i, hi⟩ := by
      simp [e, Equiv.sumCompl_symm_apply_of_pos, hi]
    rw [he]
    exact ⟨fun _ => hi, fun _ => (eIn ⟨i, hi⟩).2⟩
  · have he : e i = eOut ⟨i, hi⟩ := by
      simp [e, Equiv.sumCompl_symm_apply_of_neg, hi]
    rw [he]
    exact ⟨fun h' => absurd h' (eOut ⟨i, hi⟩).2, fun h' => absurd h' hi⟩

private lemma permFiber_card_eq {N l : ℕ} {J₁ J₂ : Finset (Fin N)}
    (h : J₁.card = J₂.card) :
    (permFiber N l J₁).card = (permFiber N l J₂).card := by
  classical
  obtain ⟨e, he⟩ := exists_perm_preimage h
  have hmap : ∀ π : Equiv.Perm (Fin N), negPosOfPerm N l π = J₁ →
      negPosOfPerm N l (e.trans π) = J₂ := by
    intro π hπ
    ext i
    simp only [negPosOfPerm, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Equiv.trans_apply]
    have h1 : N - l ≤ (π (e i)).val ↔ e i ∈ J₁ := by
      rw [← hπ]
      simp [negPosOfPerm]
    exact h1.trans (he i)
  refine Finset.card_bij (fun π _ => e.trans π) ?_ ?_ ?_
  · intro π hπ
    simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact hmap π hπ
  · intro π₁ _ π₂ _ h
    calc
      π₁ = e.symm.trans (e.trans π₁) := by
        ext i
        simp [Equiv.trans_apply]
      _ = e.symm.trans (e.trans π₂) := by rw [h]
      _ = π₂ := by
        ext i
        simp [Equiv.trans_apply]
  · intro ρ hρ
    simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    refine ⟨e.symm.trans ρ, ?_, ?_⟩
    · simp only [permFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      ext i
      simp only [negPosOfPerm, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Equiv.trans_apply]
      have h1 : N - l ≤ (ρ (e.symm i)).val ↔ e.symm i ∈ J₂ := by
        rw [← hρ]
        simp [negPosOfPerm]
      exact h1.trans (by simpa using (he (e.symm i)).symm)
    · ext i
      simp [Equiv.trans_apply]


private lemma shuffledPrefix_retainedStepRow {N l j : ℕ} (hj : j ≤ N)
    (π : Equiv.Perm (Fin N)) :
    BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix (retainedStepRow N l) π j =
      (retainedCount (negPosOfPerm N l π) j : ℝ) - ((N - l : ℕ) : ℝ) * (j : ℝ) / (N : ℝ) := by
  classical
  let s : Finset (Fin N) := Finset.univ.filter fun i : Fin N => (i : ℕ) < j
  have hs : s.card = j := card_fin_filter_lt hj
  have hfilter : (s.filter fun i : Fin N => (π i : ℕ) < N - l) =
      Finset.univ.filter (fun i : Fin N => (i : ℕ) < j ∧ (π i : ℕ) < N - l) := by
    ext i
    simp [s]
  have hind : (∑ i ∈ s, (if (π i : ℕ) < N - l then (1 : ℝ) else 0)) =
      (retainedCount (negPosOfPerm N l π) j : ℝ) := by
    rw [← Finset.sum_filter]
    have huniv : (s.filter fun i : Fin N => (π i : ℕ) < N - l) =
        (Finset.univ.filter fun i : Fin N => (i : ℕ) < j ∧ i ∉ negPosOfPerm N l π) := by
      rw [hfilter]
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, negPosOfPerm, not_le]
    rw [huniv]
    simp [retainedCount]
  have hconst : (∑ i ∈ s, ((N - l : ℕ) : ℝ) / (N : ℝ)) =
      ((N - l : ℕ) : ℝ) * (j : ℝ) / (N : ℝ) := by
    rw [Finset.sum_const, hs, nsmul_eq_mul]
    ring
  have hsum : (∑ i ∈ s, retainedStepRow N l (π i)) =
      (∑ i ∈ s, (if (π i : ℕ) < N - l then (1 : ℝ) else 0)) -
        (∑ i ∈ s, ((N - l : ℕ) : ℝ) / (N : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [retainedStepRow]
  change (∑ i ∈ s, retainedStepRow N l (π i)) = _
  rw [hsum, hind, hconst]

private def badSubsets (N l : ℕ) (x : ℝ) : Finset (Finset (Fin N)) :=
  (lSubsets N l).filter fun J =>
    ∃ j ≤ N, x ≤ |(retainedCount J j : ℝ) - ((N - l : ℕ) : ℝ) * (j : ℝ) / (N : ℝ)|

private lemma card_perm_eq_lSubsets_mul_fiber {N l : ℕ} (hl : l ≤ N) :
    Fintype.card (Equiv.Perm (Fin N)) =
      (lSubsets N l).card * (permFiber N l (lSubsetsBase N l)).card := by
  classical
  let S := lSubsets N l
  let J₀ := lSubsetsBase N l
  let F := (permFiber N l J₀).card
  have hJ₀ : J₀.card = l := card_fin_filter_lt hl
  have hmap : ((Finset.univ : Finset (Equiv.Perm (Fin N))) : Set _).MapsTo
      (fun π => negPosOfPerm N l π) S := by
    intro π _
    simpa [S, lSubsets] using card_negPosOfPerm hl π
  have hc := Finset.card_eq_sum_card_fiberwise hmap
  have hsum :
      (∑ J ∈ S, (Finset.univ.filter fun π : Equiv.Perm (Fin N) =>
        negPosOfPerm N l π = J).card) = S.card * F := by
    have hfiber : ∀ J ∈ S,
        (Finset.univ.filter fun π : Equiv.Perm (Fin N) => negPosOfPerm N l π = J).card = F := by
      intro J hJ
      simp only [S, lSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      have hcard := permFiber_card_eq (N := N) (l := l) (J₁ := J₀) (J₂ := J)
        (hJ₀.trans hJ.symm)
      simpa [permFiber, F] using hcard.symm
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Nat.nsmul_eq_mul]
  have hc' : Fintype.card (Equiv.Perm (Fin N)) = S.card * F := by
    simpa [S, F] using hc.trans hsum
  simpa [S, F] using hc'

private lemma card_badPrefixes_eq_badSubsets_mul_fiber {N l : ℕ} (hl : l ≤ N) (x : ℝ) :
    (BGW.Skorokhod.ExchangeableBlockBridge.badPrefixes (retainedStepRow N l) x N).card =
      (badSubsets N l x).card * (permFiber N l (lSubsetsBase N l)).card := by
  classical
  let S := lSubsets N l
  let J₀ := lSubsetsBase N l
  let Bad := badSubsets N l x
  let B := BGW.Skorokhod.ExchangeableBlockBridge.badPrefixes (retainedStepRow N l) x N
  let F := (permFiber N l J₀).card
  have hJ₀ : J₀.card = l := card_fin_filter_lt hl
  have hB : B = Finset.univ.filter (fun π : Equiv.Perm (Fin N) => negPosOfPerm N l π ∈ Bad) := by
    ext π
    simp only [B, Bad, badSubsets, lSubsets,
      BGW.Skorokhod.ExchangeableBlockBridge.badPrefixes, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨j, hj, hxj⟩
      refine ⟨card_negPosOfPerm hl π, j.val, hj, ?_⟩
      rwa [shuffledPrefix_retainedStepRow hj π] at hxj
    · rintro ⟨_, j, hj, hxj⟩
      refine ⟨⟨j, Nat.lt_succ_of_le hj⟩, hj, ?_⟩
      rwa [shuffledPrefix_retainedStepRow hj π]
  have hmap : ((B : Finset (Equiv.Perm (Fin N))) : Set _).MapsTo
      (fun π => negPosOfPerm N l π) Bad := by
    intro π hπ
    rw [hB] at hπ
    simpa using hπ
  have hc := Finset.card_eq_sum_card_fiberwise hmap
  have hfiber : ∀ J ∈ Bad,
      (B.filter fun π : Equiv.Perm (Fin N) => negPosOfPerm N l π = J) = permFiber N l J := by
    intro J hJ
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, permFiber]
    constructor
    · rintro ⟨_, h⟩
      exact h
    · intro h
      refine ⟨?_, h⟩
      rw [hB]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [h] using hJ
  have hsum :
      (∑ J ∈ Bad, (B.filter fun π : Equiv.Perm (Fin N) => negPosOfPerm N l π = J).card) =
        Bad.card * F := by
    have hfibercard : ∀ J ∈ Bad,
        (B.filter fun π : Equiv.Perm (Fin N) => negPosOfPerm N l π = J).card = F := by
      intro J hJ
      rw [hfiber J hJ]
      have hJmem : J ∈ S := by
        have h' : J ∈ lSubsets N l ∧ ∃ j ≤ N,
            x ≤ |(retainedCount J j : ℝ) - ((N - l : ℕ) : ℝ) * (j : ℝ) / (N : ℝ)| := by
          simpa [Bad, badSubsets] using hJ
        exact h'.1
      simp only [S, lSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hJmem
      have hcard := permFiber_card_eq (N := N) (l := l) (J₁ := J₀) (J₂ := J)
        (hJ₀.trans hJmem.symm)
      simpa [permFiber, F] using hcard.symm
    rw [Finset.sum_congr rfl hfibercard, Finset.sum_const, Nat.nsmul_eq_mul]
  have hc' : B.card = ∑ J ∈ Bad,
      (B.filter fun π : Equiv.Perm (Fin N) => negPosOfPerm N l π = J).card := by
    simpa using hc
  have hres : B.card = Bad.card * F := hc'.trans hsum
  simpa [B, Bad, F] using hres


private lemma uniformOn_finset_real_eq {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s t : Finset α) :
    (ProbabilityTheory.uniformOn (s : Set α)).real (t : Set α) =
      ((s ∩ t).card : ℝ) / (s.card : ℝ) := by
  rw [measureReal_def, ProbabilityTheory.uniformOn_apply_finset, ENNReal.toReal_div]
  simp

private lemma negativePositionsLaw_eq_uniformOn_lSubsets (N l : ℕ) :
    negativePositionsLaw N l = ProbabilityTheory.uniformOn (lSubsets N l : Set _) := by
  unfold negativePositionsLaw lSubsets
  congr 1
  ext J
  simp

private lemma badPrefixes_card_bound {N l : ℕ} {x : ℝ} (hx : 0 < x) :
    x ^ 2 * ((BGW.Skorokhod.ExchangeableBlockBridge.badPrefixes
      (retainedStepRow N l) x N).card : ℝ) ≤
      4 * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (N : ℝ) := by
  classical
  let H := BGW.Skorokhod.ExchangeableBlockBridge.badPrefixes
    (retainedStepRow N l) x (N / 2)
  let B := BGW.Skorokhod.ExchangeableBlockBridge.badPrefixes
    (retainedStepRow N l) x N
  have hhalf := BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix_firstHalf_bound
    (retainedStepRow N l) (retainedStepRow_sum N l) hx
  have hfull := BGW.Skorokhod.ExchangeableBlockBridge.badPrefixes_card_le_twice_half
    (retainedStepRow N l) (retainedStepRow_sum N l) x
  have hsq := sum_sq_retainedStepRow_le (N := N) (l := l)
  have hcard : (B.card : ℝ) ≤ 2 * (H.card : ℝ) := by exact_mod_cast hfull
  have h1 : x ^ 2 * (B.card : ℝ) ≤ 2 * (x ^ 2 * (H.card : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hcard (sq_nonneg x)
    nlinarith [h]
  have h2 : 2 * (x ^ 2 * (H.card : ℝ)) ≤
      4 * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
        (∑ i : Fin N, (retainedStepRow N l i) ^ 2) := by
    nlinarith [hhalf]
  have h3 : 4 * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
        (∑ i : Fin N, (retainedStepRow N l i) ^ 2) ≤
      4 * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (N : ℝ) := by
    gcongr
  exact h1.trans (h2.trans h3)

/-- The maximal fluctuation of the number of retained positions sampled without
replacement has a quadratic tail bound, uniformly in the subset size. -/
theorem retainedCount_max_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N l : ℕ), l ≤ N → ∀ x : ℝ, 0 < x →
      (negativePositionsLaw N l).real
        {J | ∃ j ≤ N, x < |(retainedCount J j : ℝ) - (N - l : ℕ) * (j : ℝ) / N|} ≤
          C * N / x ^ 2 := by
  refine ⟨4, by norm_num, ?_⟩
  intro N l hl x hx
  classical
  let s := lSubsets N l
  let Bad := badSubsets N l x
  let B := BGW.Skorokhod.ExchangeableBlockBridge.badPrefixes (retainedStepRow N l) x N
  let F := (permFiber N l (lSubsetsBase N l)).card
  let E : Set (Finset (Fin N)) :=
    {J | ∃ j ≤ N, x < |(retainedCount J j : ℝ) - (N - l : ℕ) * (j : ℝ) / N|}
  let t : Finset (Finset (Fin N)) := Finset.univ.filter fun J => J ∈ E
  change (negativePositionsLaw N l).real E ≤ 4 * (N : ℝ) / x ^ 2
  have hEeq : (t : Set (Finset (Fin N))) = E := by
    ext J
    simp [t]
  have hreal : (negativePositionsLaw N l).real E =
      ((s ∩ t).card : ℝ) / (s.card : ℝ) := by
    rw [negativePositionsLaw_eq_uniformOn_lSubsets]
    rw [← hEeq]
    exact uniformOn_finset_real_eq s t
  have hsub : (s ∩ t) ⊆ Bad := by
    intro J hJ
    simp only [Finset.mem_inter, t, Finset.mem_filter, Finset.mem_univ, true_and,
      E, Set.mem_ofPred_eq] at hJ
    simp only [Bad, badSubsets, Finset.mem_filter]
    rcases hJ with ⟨hJs, j, hj, hxj⟩
    exact ⟨hJs, j, hj, le_of_lt hxj⟩
  have hcard_le : ((s ∩ t).card : ℝ) ≤ (Bad.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hpermcard := card_perm_eq_lSubsets_mul_fiber (N := N) (l := l) hl
  have hbadcard := card_badPrefixes_eq_badSubsets_mul_fiber (N := N) (l := l) hl x
  have hpermcard' : Fintype.card (Equiv.Perm (Fin N)) = s.card * F := by
    simpa [s, F] using hpermcard
  have hbadcard' : B.card = Bad.card * F := by
    simpa [B, Bad, F] using hbadcard
  have hPermpos : 0 < Fintype.card (Equiv.Perm (Fin N)) :=
    Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin N)⟩
  have hFpos : 0 < F := by
    by_contra hF
    have hF0 : F = 0 := Nat.eq_zero_of_not_pos hF
    rw [hF0, mul_zero] at hpermcard'
    omega
  have hratio : (B.card : ℝ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) =
      (Bad.card : ℝ) / (s.card : ℝ) := by
    rw [hbadcard', hpermcard']
    push_cast
    have hFne : (F : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hFpos)
    exact mul_div_mul_right _ _ hFne
  have hbound := badPrefixes_card_bound (N := N) (l := l) hx
  have hPermposR : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast hPermpos
  have hx2pos : 0 < x ^ 2 := sq_pos_of_pos hx
  have hprob_le : (B.card : ℝ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≤
      4 * (N : ℝ) / x ^ 2 := by
    rw [div_le_div_iff₀ hPermposR hx2pos]
    nlinarith [hbound]
  calc
    (negativePositionsLaw N l).real E
        ≤ (Bad.card : ℝ) / (s.card : ℝ) := by
          rw [hreal]
          exact div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg s.card)
    _ = (B.card : ℝ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := hratio.symm
    _ ≤ 4 * (N : ℝ) / x ^ 2 := hprob_le

end Cor31

end LevyMaps
