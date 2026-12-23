module

public import LevyMaps.Proofs.Corollary31.WordDefinitions
public import BGW.Skorokhod.CompleteMetricInterpolation
public import BGW.Probability.RealWalk

/-!
# Insertion of the negative steps
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

namespace Cor31

open BGW.Probability.RandomWalk BGW.Probability.RealWalk BGW.StableTrees.Attraction
open BGW.Probability.BridgeConvergence (prefixLaw endValue)

private lemma exists_timeChange_of_matched_knots
    {H d : ℝ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (x y : ι → Icc (0 : ℝ) H) (i₀ iH : ι)
    (hx₀ : (x i₀ : ℝ) = 0) (hxH : (x iH : ℝ) = H)
    (hy₀ : (y i₀ : ℝ) = 0) (hyH : (y iH : ℝ) = H)
    (horder : ∀ i j, x i < x j ↔ y i < y j)
    (hd : 0 ≤ d) (hclose : ∀ i, |(y i : ℝ) - x i| ≤ d) :
    ∃ (s : TimeChange H), (∀ i, s (x i) = y i) ∧ ∀ t, |(s t : ℝ) - t| ≤ d := by
  classical
  let slope (ij : ι × ι) : ℝ :=
    if x ij.1 < x ij.2 then ((y ij.2 : ℝ) - y ij.1) / ((x ij.2 : ℝ) - x ij.1) else 1
  let B : Finset (ι × ι) := Finset.univ
  have hB : B.Nonempty := Finset.univ_nonempty
  let c := B.inf' hB slope
  let C := B.sup' hB slope
  have hpos (ij : ι × ι) : 0 < slope ij := by
    unfold slope
    split_ifs with h
    · exact div_pos (sub_pos.mpr ((horder _ _).mp h)) (sub_pos.mpr h)
    · exact one_pos
  have hc : 0 < c := by
    obtain ⟨ij, _, hij⟩ := Finset.exists_mem_eq_inf' hB slope
    change 0 < B.inf' hB slope
    rw [hij]
    exact hpos ij
  have hlow (ij : ι × ι) : c ≤ slope ij :=
    Finset.inf'_le slope (Finset.mem_univ _)
  have hupp (ij : ι × ι) : slope ij ≤ C :=
    Finset.le_sup' slope (Finset.mem_univ _)
  have hcC := (hlow (i₀, i₀)).trans (hupp (i₀, i₀))
  obtain ⟨τ, hτ, _⟩ := exists_timeChange_of_finite_secant_bounds
    x y i₀ iH hx₀ hxH hy₀ hyH
    hc hcC (fun i j hij => by
      rcases hij.lt_or_eq with h | h
      · have hL := hlow (i, j)
        have hU := hupp (i, j)
        simp only [slope, ite_eq_left h] at hL hU
        have hp : 0 < (x j : ℝ) - x i := sub_pos.mpr (show (x i : ℝ) < x j from h)
        exact ⟨(le_div_iff₀ hp).mp hL, (div_le_iff₀ hp).mp hU⟩
      · have hy : y i = y j := le_antisymm
          (le_of_not_gt fun hh => (ne_of_lt ((horder j i).mpr hh)) h.symm)
          (le_of_not_gt fun hh => (ne_of_lt ((horder i j).mpr hh)) h)
        simp [h, hy])
  let F (t : Icc (0 : ℝ) H) := min (max (τ t : ℝ) (t.1 - d)) (t.1 + d)
  have hF (t : Icc (0 : ℝ) H) : F t ∈ Icc 0 H :=
    ⟨le_min ((τ t).2.1.trans (le_max_left _ _)) (add_nonneg t.2.1 hd),
      min_le_left _ _ |>.trans (max_le (τ t).2.2 ((sub_le_self _ hd).trans t.2.2))⟩
  let G (t : Icc (0 : ℝ) H) := (⟨F t, hF t⟩ : Icc (0 : ℝ) H)
  have hnode (i : ι) : G (x i) = y i := by
    apply Subtype.ext
    change min (max (τ (x i) : ℝ) ((x i : ℝ) - d)) ((x i : ℝ) + d) = y i
    rw [hτ i, max_eq_left (by linarith [(abs_le.mp (hclose i)).1]),
      min_eq_left (by linarith [(abs_le.mp (hclose i)).2])]
  have hg : StrictMono G := by
    intro s t h
    change F s < F t
    have hs : (s : ℝ) < t := h
    have hτ' : (τ s : ℝ) < τ t := τ.strictMono h
    exact lt_min
      ((min_le_left _ _).trans_lt (max_lt
        (hτ'.trans_le (le_max_left _ _)) ((sub_lt_sub_right hs _).trans_le (le_max_right _ _))))
      ((min_le_right _ _).trans_lt (add_lt_add_left hs _))
  have hcF : Continuous F :=
    (((continuous_subtype_val.comp τ.continuous).max
      (continuous_subtype_val.sub continuous_const)).min
      (continuous_subtype_val.add continuous_const))
  let instInsertionPreconnected : PreconnectedSpace (Icc (0 : ℝ) H) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hsurj : Function.Surjective G := by
    intro t
    have hz : F (x i₀) = 0 := (congrArg Subtype.val (hnode i₀)).trans hy₀
    have hT : F (x iH) = H := (congrArg Subtype.val (hnode iH)).trans hyH
    have ht : t.1 ∈ Icc (F (x i₀)) (F (x iH)) := by rw [hz, hT]; exact t.2
    obtain ⟨r, hr⟩ := intermediate_value_univ (x i₀) (x iH) hcF ht
    exact ⟨r, Subtype.ext hr⟩
  refine ⟨StrictMono.orderIsoOfSurjective G hg hsurj, hnode, fun t => ?_⟩
  change |F t - t.1| ≤ d
  apply abs_le.mpr
  constructor
  · have h := le_min (le_max_right (τ t : ℝ) (t.1 - d))
      (show t.1 - d ≤ t.1 + d by linarith)
    change t.1 - d ≤ F t at h
    linarith
  · have h : F t ≤ t.1 + d := min_le_right _ _
    linarith

private def insRetainedSet {N : ℕ} (J : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ \ J

private lemma insRetainedSet_card {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l) :
    (insRetainedSet J).card = N - l := by
  rw [insRetainedSet, Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ,
    Fintype.card_fin, hJ]

private def insRetainedEmb {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l) :
    Fin (N - l) ↪o Fin N :=
  (insRetainedSet J).orderEmbOfFin (insRetainedSet_card J hJ)

private lemma ins_card_filter_fin_lt {m : ℕ} (k : Fin m) :
    (Finset.univ.filter fun a : Fin m => a < k).card = (k : ℕ) := by
  let A : Finset (Fin m) := Finset.univ.filter fun a => a < k
  have hA : A.card = (k : ℕ) := by
    have hAeq : A = (Finset.univ : Finset (Fin (k : ℕ))).image (Fin.castLE (le_of_lt k.2)) := by
      ext a
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ha
        exact ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
      · rintro ⟨b, rfl⟩
        exact b.2
    rw [hAeq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
      Fintype.card_fin]
  exact hA

private lemma ins_card_filter_fin_le {m : ℕ} (k : Fin m) :
    (Finset.univ.filter fun a : Fin m => a ≤ k).card = (k : ℕ) + 1 := by
  let A : Finset (Fin m) := Finset.univ.filter fun a => a ≤ k
  have hA : A.card = (k : ℕ) + 1 := by
    have hAeq : A = (Finset.univ : Finset (Fin ((k : ℕ) + 1))).image (Fin.castLE (Nat.succ_le_of_lt k.2)) := by
      ext a
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ha
        exact ⟨⟨a.val, Nat.lt_succ_iff.mpr ha⟩, Fin.ext rfl⟩
      · rintro ⟨b, rfl⟩
        exact Nat.lt_succ_iff.mp b.2
    rw [hAeq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
      Fintype.card_fin]
  exact hA

private lemma ins_retainedCount_retainedEmb {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    (k : Fin (N - l)) :
    retainedCount J (insRetainedEmb J hJ k : ℕ) = (k : ℕ) := by
  let S := insRetainedSet J
  have hS : S.card = N - l := insRetainedSet_card J hJ
  have hEq : Finset.univ.filter (fun i : Fin N =>
      (i : ℕ) < (insRetainedEmb J hJ k : ℕ) ∧ i ∉ J) =
      S.filter (fun i : Fin N => i < insRetainedEmb J hJ k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, insRetainedSet, Finset.mem_sdiff,
      Fin.lt_def, and_comm]
  unfold retainedCount
  rw [hEq]
  let A : Finset (Fin (N - l)) := Finset.univ.filter fun a => a < k
  have himg : A.image (insRetainedEmb J hJ) =
      S.filter (fun i : Fin N => i < insRetainedEmb J hJ k) := by
    ext i
    constructor
    · intro hi
      rcases Finset.mem_image.mp hi with ⟨a, ha, rfl⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact Finset.orderEmbOfFin_mem S hS a
      · exact (insRetainedEmb J hJ).strictMono (Finset.mem_filter.mp ha).2
    · intro hi
      have hpair := Finset.mem_filter.mp hi
      have hiS : i ∈ S := hpair.1
      have hlt : i < insRetainedEmb J hJ k := hpair.2
      have hrange : Set.range (insRetainedEmb J hJ) = (S : Set (Fin N)) := by
        simp [insRetainedEmb, S]
      have hi_range : i ∈ Set.range (insRetainedEmb J hJ) := by
        rw [hrange]
        exact hiS
      rcases hi_range with ⟨a, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, (insRetainedEmb J hJ).lt_iff_lt.mp hlt⟩
  rw [← himg, Finset.card_image_of_injective _ (insRetainedEmb J hJ).injective,
    ins_card_filter_fin_lt k]

private lemma ins_retainedCount_lt {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    {i : Fin N} (hi : i ∉ J) :
    retainedCount J i < N - l := by
  let S := insRetainedSet J
  have hS : S.card = N - l := insRetainedSet_card J hJ
  have hiS : i ∈ S := by simp [S, insRetainedSet, hi]
  have hrange : Set.range (insRetainedEmb J hJ) = (S : Set (Fin N)) := by
    simp [insRetainedEmb, S]
  have hi_range : i ∈ Set.range (insRetainedEmb J hJ) := by
    rw [hrange]
    exact hiS
  obtain ⟨k, hk⟩ := Set.mem_range.mp hi_range
  rw [← hk, ins_retainedCount_retainedEmb J hJ k]
  exact k.2

private lemma ins_retainedEmb_retainedCount {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    {i : Fin N} (hi : i ∉ J) :
    insRetainedEmb J hJ ⟨retainedCount J i, ins_retainedCount_lt J hJ hi⟩ = i := by
  let S := insRetainedSet J
  have hiS : i ∈ S := by simp [S, insRetainedSet, hi]
  have hrange : Set.range (insRetainedEmb J hJ) = (S : Set (Fin N)) := by
    simp [insRetainedEmb, S]
  have hi_range : i ∈ Set.range (insRetainedEmb J hJ) := by
    rw [hrange]
    exact hiS
  obtain ⟨k, hk⟩ := Set.mem_range.mp hi_range
  subst i
  congr 1
  ext
  exact ins_retainedCount_retainedEmb J hJ k

private lemma ins_retainedEmb_range {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l) :
    Set.range (insRetainedEmb J hJ) = (insRetainedSet J : Set (Fin N)) := by
  simp [insRetainedEmb, insRetainedSet]

private lemma ins_retainedCount_eq_card {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    (j : ℕ) :
    retainedCount J j =
      (Finset.univ.filter fun r : Fin (N - l) =>
        ((insRetainedEmb J hJ r : Fin N) : ℕ) < j).card := by
  let S1 : Finset (Fin N) := Finset.univ.filter fun i : Fin N => (i : ℕ) < j ∧ i ∉ J
  let S2 : Finset (Fin (N - l)) :=
    Finset.univ.filter fun r : Fin (N - l) => ((insRetainedEmb J hJ r : Fin N) : ℕ) < j
  have hS12 : S1 = S2.image (insRetainedEmb J hJ) := by
    ext i
    constructor
    · intro hi
      have hpair := Finset.mem_filter.mp hi
      have hi_not : i ∉ J := hpair.2.2
      have hiS : i ∈ insRetainedSet J := by simp [insRetainedSet, hi_not]
      have hi_range : i ∈ Set.range (insRetainedEmb J hJ) := by
        rw [ins_retainedEmb_range J hJ]
        exact hiS
      rcases hi_range with ⟨r, rfl⟩
      refine Finset.mem_image.mpr ⟨r, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpair.2.1⟩
    · intro hi
      rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
      have hrlt := (Finset.mem_filter.mp hr).2
      have hmemS : insRetainedEmb J hJ r ∈ insRetainedSet J :=
        Finset.orderEmbOfFin_mem (insRetainedSet J) (insRetainedSet_card J hJ) r
      have hnot : insRetainedEmb J hJ r ∉ J := by
        simpa [insRetainedSet] using hmemS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrlt, hnot⟩
  unfold retainedCount
  change S1.card = S2.card
  rw [hS12, Finset.card_image_of_injective _ (insRetainedEmb J hJ).injective]

private lemma ins_fin_lt_card_filter_of_strictMono {m : ℕ} {α : Type*} [LinearOrder α]
    {p : Fin m → α} (hp : StrictMono p) (j : α) (k : Fin m) :
    (k : ℕ) < (Finset.univ.filter fun r : Fin m => p r < j).card ↔ p k < j := by
  set S : Finset (Fin m) := Finset.univ.filter fun r : Fin m => p r < j
  constructor
  · intro hk
    by_contra hnot
    have hjle : j ≤ p k := le_of_not_gt hnot
    have hsub : S ⊆ Finset.univ.filter (fun r : Fin m => r < k) := by
      intro r hr
      have hrlt : p r < j := (Finset.mem_filter.mp hr).2
      have hprk : p r < p k := lt_of_lt_of_le hrlt hjle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, (hp.lt_iff_lt).mp hprk⟩
    have hcardle : S.card ≤ (Finset.univ.filter (fun r : Fin m => r < k)).card :=
      Finset.card_le_card hsub
    rw [ins_card_filter_fin_lt k] at hcardle
    omega
  · intro hpk
    have hsub : Finset.univ.filter (fun r : Fin m => r ≤ k) ⊆ S := by
      intro r hr
      have hrle : r ≤ k := (Finset.mem_filter.mp hr).2
      have hpr : p r ≤ p k := hp.monotone hrle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, lt_of_le_of_lt hpr hpk⟩
    have hcardle : (Finset.univ.filter (fun r : Fin m => r ≤ k)).card ≤ S.card :=
      Finset.card_le_card hsub
    rw [ins_card_filter_fin_le k] at hcardle
    omega

private lemma ins_lt_retainedCount_iff {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    (j : ℕ) (k : Fin (N - l)) :
    (k : ℕ) < retainedCount J j ↔
      ((insRetainedEmb J hJ k : Fin N) : ℕ) < j := by
  rw [ins_retainedCount_eq_card J hJ j]
  let q : Fin (N - l) → ℕ := fun r => ((insRetainedEmb J hJ r : Fin N) : ℕ)
  have hq : StrictMono q := fun a b h => (insRetainedEmb J hJ).strictMono h
  exact ins_fin_lt_card_filter_of_strictMono hq j k

private lemma ins_retainedCount_le {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l) (j : ℕ) :
    retainedCount J j ≤ N - l := by
  rw [ins_retainedCount_eq_card J hJ j]
  calc
    (Finset.univ.filter fun r : Fin (N - l) =>
        ((insRetainedEmb J hJ r : Fin N) : ℕ) < j).card ≤
        (Finset.univ : Finset (Fin (N - l))).card := Finset.card_le_univ _
    _ = N - l := by simp

private lemma ins_retainedCount_succ {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    (k : Fin (N - l)) :
    retainedCount J (((insRetainedEmb J hJ k : Fin N) : ℕ) + 1) = (k : ℕ) + 1 := by
  rw [ins_retainedCount_eq_card J hJ]
  have hfilter :
      (Finset.univ.filter fun r : Fin (N - l) =>
        ((insRetainedEmb J hJ r : Fin N) : ℕ) <
          (((insRetainedEmb J hJ k : Fin N) : ℕ) + 1)) =
      (Finset.univ.filter fun r : Fin (N - l) => r ≤ k) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Nat.lt_succ_iff]
    constructor
    · intro h
      by_cases heq : insRetainedEmb J hJ r = insRetainedEmb J hJ k
      · exact le_of_eq ((insRetainedEmb J hJ).injective heq)
      · have hlt : insRetainedEmb J hJ r < insRetainedEmb J hJ k :=
          lt_of_le_of_ne h heq
        exact le_of_lt ((insRetainedEmb J hJ).lt_iff_lt.mp hlt)
    · intro hrle
      exact (insRetainedEmb J hJ).monotone hrle
  rw [hfilter, ins_card_filter_fin_le k]

private lemma ins_card_filter_fin_val_lt {N j : ℕ} (hj : j ≤ N) :
    (Finset.univ.filter fun i : Fin N => (i : ℕ) < j).card = j := by
  let A : Finset (Fin N) := Finset.univ.filter fun i : Fin N => (i : ℕ) < j
  have hA : A.card = j := by
    have hAeq : A = (Finset.univ : Finset (Fin j)).image (Fin.castLE hj) := by
      ext i
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨b, rfl⟩
        exact b.2
    rw [hAeq, Finset.card_image_of_injective _ (Fin.castLE_injective hj), Finset.card_univ,
      Fintype.card_fin]
  exact hA

private lemma ins_sum_filter_lt_eq_partialSum {m : ℕ} (y : Fin m → ℤ) (μ : ℝ) {A : ℕ}
    (hA : A ≤ m) :
    (∑ r ∈ Finset.univ.filter (fun r : Fin m => (r : ℕ) < A), (y r : ℝ)) =
      partialSum (centeredIncrements μ y) A + μ * (A : ℝ) := by
  let yAt : ℕ → ℝ := fun i => if hi : i < m then (y ⟨i, hi⟩ : ℝ) else 0
  let S : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => (r : ℕ) < A)
  have hSsum : (∑ r ∈ S, (y r : ℝ)) = ∑ i ∈ Finset.range A, yAt i := by
    refine Finset.sum_bij (fun (r : Fin m) (_ : r ∈ S) => (r : ℕ)) ?_ ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    · intro r₁ _ r₂ _ h
      exact Fin.ext h
    · intro i hi
      have hiA : i < A := Finset.mem_range.mp hi
      refine ⟨⟨i, lt_of_lt_of_le hiA hA⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA⟩
    · intro r hr
      have hrm : (r : ℕ) < m := r.2
      simp [yAt, hrm]
  have hpart : partialSum (centeredIncrements μ y) A =
      (∑ i ∈ Finset.range A, yAt i) - μ * (A : ℝ) := by
    unfold partialSum
    have hterm : ∀ i ∈ Finset.range A, centeredIncrements μ y i = yAt i - μ := by
      intro i hi
      have hiA : i < A := Finset.mem_range.mp hi
      have him : i < m := lt_of_lt_of_le hiA hA
      simp [centeredIncrements, yAt, him]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  change (∑ r ∈ S, (y r : ℝ)) = _
  rw [hSsum, hpart]
  ring

private lemma ins_prefix_sum {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    (y : Fin (N - l) → ℤ) (μ : ℝ) {j : ℕ} (hj : j ≤ N) :
    ((∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j),
        insertNegative (l := l) J y i : ℤ) : ℝ) =
      partialSum (centeredIncrements μ y) (retainedCount J j) +
        (1 + μ) * (retainedCount J j : ℝ) - (j : ℝ) := by
  classical
  let T : Finset (Fin N) := Finset.univ.filter fun i : Fin N => (i : ℕ) < j
  let Sret : Finset (Fin N) := T.filter fun i : Fin N => i ∉ J
  let Sneg : Finset (Fin N) := T.filter fun i : Fin N => i ∈ J
  have hTcard : T.card = j := ins_card_filter_fin_val_lt hj
  have hSretcard : Sret.card = retainedCount J j := by
    unfold retainedCount
    congr 1
    ext i
    simp [Sret, T]
  have hdisj : Disjoint Sret Sneg := by
    rw [Finset.disjoint_left]
    intro i hi hk
    exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hk).2
  have hunion : Sret ∪ Sneg = T := by
    ext i
    by_cases hi : i ∈ J <;> simp [Sret, Sneg, hi]
  have hsum_card : Sneg.card + retainedCount J j = j := by
    have hsum := Finset.card_filter_add_card_filter_not (s := T) (p := fun i : Fin N => i ∈ J)
    have hnot : T.filter (fun i : Fin N => ¬ i ∈ J) = Sret := by
      ext i; simp [Sret]
    simpa [Sneg, hnot, hSretcard, hTcard] using hsum
  have hSnegcard : Sneg.card = j - retainedCount J j := by
    omega
  -- Reindex the retained part.
  let S2 : Finset (Fin (N - l)) :=
    Finset.univ.filter fun r : Fin (N - l) =>
      ((insRetainedEmb J hJ r : Fin N) : ℕ) < j
  have hSret_eq : Sret = S2.image (insRetainedEmb J hJ) := by
    ext i
    constructor
    · intro hi
      have hpair := Finset.mem_filter.mp hi
      have hiT : (i : ℕ) < j := (Finset.mem_filter.mp hpair.1).2
      have hnotJ : i ∉ J := hpair.2
      have hiS : i ∈ insRetainedSet J := by simp [insRetainedSet, hnotJ]
      have hi_range : i ∈ Set.range (insRetainedEmb J hJ) := by
        rw [ins_retainedEmb_range J hJ]
        exact hiS
      rcases hi_range with ⟨r, rfl⟩
      refine Finset.mem_image.mpr ⟨r, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hiT⟩
    · intro hi
      rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
      have hrlt : ((insRetainedEmb J hJ r : Fin N) : ℕ) < j :=
        (Finset.mem_filter.mp hr).2
      have hmemS : insRetainedEmb J hJ r ∈ insRetainedSet J :=
        Finset.orderEmbOfFin_mem (insRetainedSet J) (insRetainedSet_card J hJ) r
      have hnotJ : insRetainedEmb J hJ r ∉ J := by
        simpa [insRetainedSet] using hmemS
      refine Finset.mem_filter.mpr ⟨?_, hnotJ⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrlt⟩
  have hret_sum : (∑ i ∈ Sret, (insertNegative (l := l) J y i : ℝ)) =
      ∑ r ∈ S2, (y r : ℝ) := by
    rw [hSret_eq, Finset.sum_image (fun r _ s _ h => (insRetainedEmb J hJ).injective h)]
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hrlt : ((insRetainedEmb J hJ r : Fin N) : ℕ) < j := (Finset.mem_filter.mp hr).2
    have hmemS : insRetainedEmb J hJ r ∈ insRetainedSet J :=
      Finset.orderEmbOfFin_mem (insRetainedSet J) (insRetainedSet_card J hJ) r
    have hnotJ : insRetainedEmb J hJ r ∉ J := by
      simpa [insRetainedSet] using hmemS
    simp [insertNegative, hnotJ, ins_retainedCount_retainedEmb J hJ r]
  have hS2_eq : S2 =
      Finset.univ.filter (fun r : Fin (N - l) => (r : ℕ) < retainedCount J j) := by
    ext r
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ins_lt_retainedCount_iff J hJ j r).symm
  have hcast : ((∑ i ∈ T, insertNegative (l := l) J y i : ℤ) : ℝ) =
      ∑ i ∈ T, (insertNegative (l := l) J y i : ℝ) := by
    simp [Int.cast_sum]
  change ((∑ i ∈ T, insertNegative (l := l) J y i : ℤ) : ℝ) = _
  rw [hcast]
  have hTsum : ∑ i ∈ T, (insertNegative (l := l) J y i : ℝ) =
      (∑ i ∈ Sret, (insertNegative (l := l) J y i : ℝ)) +
        ∑ i ∈ Sneg, (insertNegative (l := l) J y i : ℝ) := by
    rw [← hunion, Finset.sum_union hdisj]
  rw [hTsum, hret_sum]
  have hneg_sum : ∑ i ∈ Sneg, (insertNegative (l := l) J y i : ℝ) = -(Sneg.card : ℝ) := by
    have hterm : ∀ i ∈ Sneg, (insertNegative (l := l) J y i : ℝ) = (-1 : ℝ) := by
      intro i hi
      have hiJ : i ∈ J := (Finset.mem_filter.mp hi).2
      simp [insertNegative, hiJ]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hneg_sum, hSnegcard, hS2_eq]
  have hAle : retainedCount J j ≤ N - l := ins_retainedCount_le J hJ j
  have hsum_part := ins_sum_filter_lt_eq_partialSum y μ hAle
  rw [hsum_part]
  have hAlej : retainedCount J j ≤ j := by omega
  have hsub : ((j - retainedCount J j : ℕ) : ℝ) =
      (j : ℝ) - (retainedCount J j : ℝ) := by
    exact Nat.cast_sub hAlej
  rw [hsub]
  ring


private lemma ins_partialSum_diff_bound {m : ℕ} (hm : 3 ≤ m) (y : Fin m → ℤ) (μ : ℝ)
    {A q : ℕ} (hA : A ≤ m) (hq : q ≤ m)
    (hequiv : ∀ k : Fin (m - 2), (k : ℕ) < A ↔ (k : ℕ) < q)
    {ηlast : ℝ} (hlast : ∀ i : Fin m, (i : ℕ) + 2 ≥ m →
      |(y i : ℝ) - μ| ≤ ηlast) :
    |partialSum (centeredIncrements μ y) A - partialSum (centeredIncrements μ y) q| ≤
      2 * ηlast := by
  let c : ℕ → ℝ := centeredIncrements μ y
  have hsum_ind : ∀ X : ℕ, X ≤ m →
      partialSum c X = ∑ i ∈ Finset.range m, (if (i : ℕ) < X then c i else 0) := by
    intro X hX
    unfold partialSum
    have hsplit := Finset.sum_range_add
      (fun i : ℕ => if i < X then c i else 0) X (m - X)
    have hXeq : X + (m - X) = m := Nat.add_sub_of_le hX
    rw [hXeq] at hsplit
    rw [hsplit]
    have h1 : ∑ i ∈ Finset.range X, (if i < X then c i else 0) =
        ∑ i ∈ Finset.range X, c i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp [Finset.mem_range.mp hi]
    have h2 : ∑ i ∈ Finset.range (m - X),
        (if X + i < X then c (X + i) else 0) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i _
      have hnot : ¬ X + i < X := Nat.not_lt.mpr (Nat.le_add_right X i)
      simp [hnot]
    rw [h1, h2, add_zero]
  let g : ℕ → ℝ := fun i =>
    (if (i : ℕ) < A then c i else 0) - (if (i : ℕ) < q then c i else 0)
  rw [hsum_ind A hA, hsum_ind q hq, ← Finset.sum_sub_distrib]
  change |∑ i ∈ Finset.range m, g i| ≤ 2 * ηlast
  have hzero : ∑ i ∈ Finset.range (m - 2), g i = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hi2 : i < m - 2 := Finset.mem_range.mp hi
    have hk := hequiv ⟨i, hi2⟩
    simp [g, hk]
  have hsplit2 : ∑ i ∈ Finset.range m, g i =
      (∑ i ∈ Finset.range (m - 2), g i) + g (m - 2) + g (m - 1) := by
    have h2 : (m - 2) + 1 + 1 = m := by omega
    have hL : ∑ i ∈ Finset.range m, g i =
        ∑ i ∈ Finset.range ((m - 2) + 1 + 1), g i := by
      rw [h2]
    rw [hL, Finset.sum_range_succ, Finset.sum_range_succ]
    have hm1 : m - 2 + 1 = m - 1 := by omega
    rw [hm1]
  rw [hsplit2, hzero, zero_add]
  have hηlast_nonneg : 0 ≤ ηlast := by
    have h := hlast ⟨m - 1, by omega⟩ (by show m - 1 + 2 ≥ m; omega)
    exact le_trans (abs_nonneg _) h
  have hc_bound : ∀ i : ℕ, (hi : i < m) → (i : ℕ) + 2 ≥ m → |c i| ≤ ηlast := by
    intro i hi hge
    have hc : c i = (y ⟨i, hi⟩ : ℝ) - μ := by
      simp [c, centeredIncrements, hi]
    rw [hc]
    exact hlast ⟨i, hi⟩ hge
  have hg_bound : ∀ i : ℕ, (hi : i < m) → (i : ℕ) + 2 ≥ m → |g i| ≤ ηlast := by
    intro i hi hge
    unfold g
    split_ifs <;> simp [hc_bound i hi hge, hηlast_nonneg]
  have hm2lt : m - 2 < m := by omega
  have hm1lt : m - 1 < m := by omega
  have h1 := hg_bound (m - 2) hm2lt (by omega)
  have h2 := hg_bound (m - 1) hm1lt (by omega)
  calc
    |g (m - 2) + g (m - 1)| ≤ |g (m - 2)| + |g (m - 1)| := abs_add_le _ _
    _ ≤ ηlast + ηlast := add_le_add h1 h2
    _ = 2 * ηlast := by ring

private lemma ins_retainedEmb_interior_le {N l : ℕ} (J : Finset (Fin N)) (hJ : J.card = l)
    (k : Fin (N - l - 2)) :
    (((insRetainedEmb J hJ ⟨(k : ℕ), by omega⟩ : Fin N) : ℕ) + 1) ≤ N - 2 := by
  let m := N - l
  let p := insRetainedEmb J hJ
  have hk2 : (k : ℕ) + 2 < m := by omega
  let k1 : Fin m := ⟨(k : ℕ) + 1, by omega⟩
  let k2 : Fin m := ⟨(k : ℕ) + 2, by omega⟩
  let k0 : Fin m := ⟨(k : ℕ), by omega⟩
  have h01 : (p k0 : Fin N) < p k1 := p.strictMono (by simp [k0, k1, Fin.lt_def])
  have h12 : (p k1 : Fin N) < p k2 := p.strictMono (by simp [k1, k2, Fin.lt_def])
  have hval : ((p k2 : Fin N) : ℕ) < N := (p k2).2
  have h0 : ((p k0 : Fin N) : ℕ) + 2 ≤ ((p k2 : Fin N) : ℕ) := by
    have a := (p k0).2
    have b := (p k1).2
    have h01v : ((p k0 : Fin N) : ℕ) < ((p k1 : Fin N) : ℕ) := h01
    have h12v : ((p k1 : Fin N) : ℕ) < ((p k2 : Fin N) : ℕ) := h12
    omega
  have hk0eq : (⟨(k : ℕ), by omega⟩ : Fin m) = k0 := rfl
  change (((p k0 : Fin N) : ℕ) + 1) ≤ N - 2
  omega

private lemma ins_knot_close_of_clock {n l : ℕ} (hl : l ≤ n + 1)
    (J : Finset (Fin (n + 1))) (hJ : J.card = l) (k : Fin (n + 1 - l - 2))
    {ηclock : ℝ}
    (hclockj : |(((k : ℕ) + 1 : ℕ) : ℝ) -
      ((n + 1 - l : ℕ) : ℝ) *
        ((((insRetainedEmb J hJ ⟨(k : ℕ), by omega⟩ : Fin (n + 1)) : ℕ) + 1 : ℕ) : ℝ) /
        ((n : ℝ) + 1)| ≤ ηclock) :
    |(((((insRetainedEmb J hJ ⟨(k : ℕ), by omega⟩ : Fin (n + 1)) : ℕ) + 1 : ℕ) : ℝ) /
        (n : ℝ)) - ((((k : ℕ) + 1 : ℕ) : ℝ) / ((n + 1 - l : ℕ) : ℝ))| ≤
        1 / (n : ℝ) + ηclock / ((n + 1 - l : ℕ) : ℝ) := by
  let m : ℕ := n + 1 - l
  let N : ℕ := n + 1
  let A : ℝ := ((((insRetainedEmb J hJ ⟨(k : ℕ), by omega⟩ : Fin (n + 1)) : ℕ) + 1 : ℕ) : ℝ)
  let i : ℝ := ((k : ℕ) + 1 : ℕ)
  have hm3 : 3 ≤ m := by
    have hk := k.2
    omega
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := by omega
    exact_mod_cast (by omega : 0 < n)
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 2 ≤ n := by omega
    have : 0 < N := by omega
    exact_mod_cast this
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hA_le_N : A ≤ (N : ℝ) := by
    dsimp [A, N]
    have hlt := (insRetainedEmb J hJ ⟨(k : ℕ), by omega⟩).2
    have hnat : (((insRetainedEmb J hJ ⟨(k : ℕ), by omega⟩ : Fin (n + 1)) : ℕ) + 1) ≤ n + 1 := by
      omega
    exact_mod_cast hnat
  have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
  have hfirst : |A / (n : ℝ) - A / (N : ℝ)| ≤ 1 / (n : ℝ) := by
    have hNeq : (N : ℝ) = (n : ℝ) + 1 := by dsimp [N]; norm_num
    have hdiff : A / (n : ℝ) - A / (N : ℝ) = A / ((n : ℝ) * (N : ℝ)) := by
      rw [hNeq]
      field_simp [hnpos.ne', hNpos.ne']
      ring
    rw [hdiff, abs_of_nonneg (div_nonneg hA_nonneg (mul_nonneg hnpos.le hNpos.le))]
    calc
      A / ((n : ℝ) * (N : ℝ)) ≤ (N : ℝ) / ((n : ℝ) * (N : ℝ)) := by
        gcongr
      _ = 1 / (n : ℝ) := by
        field_simp [hnpos.ne', hNpos.ne']
  have hsecond : |A / (N : ℝ) - i / (m : ℝ)| ≤ ηclock / (m : ℝ) := by
    have hrewrite : A / (N : ℝ) - i / (m : ℝ) =
        (A * (m : ℝ) / (N : ℝ) - i) / (m : ℝ) := by
      field_simp [hNpos.ne', hmpos.ne']
    rw [hrewrite, abs_div, abs_of_pos hmpos]
    apply div_le_div_of_nonneg_right _ hmpos.le
    have hclock' : |i - (m : ℝ) * A / (N : ℝ)| ≤ ηclock := by
      simpa [i, A, m, N] using hclockj
    have heq : A * (m : ℝ) / (N : ℝ) - i =
        -(i - (m : ℝ) * A / (N : ℝ)) := by ring
    rw [heq, abs_neg]
    exact hclock'
  have htriangle := abs_sub_le (A / (n : ℝ)) (A / (N : ℝ)) (i / (m : ℝ))
  change |A / (n : ℝ) - i / (m : ℝ)| ≤ 1 / (n : ℝ) + ηclock / (m : ℝ)
  calc
    |A / (n : ℝ) - i / (m : ℝ)| ≤ |A / (n : ℝ) - A / (N : ℝ)| +
        |A / (N : ℝ) - i / (m : ℝ)| := htriangle
    _ ≤ 1 / (n : ℝ) + ηclock / (m : ℝ) := add_le_add hfirst hsecond


private lemma ins_jv_bound {n : ℕ} (hn : 0 < n) {t s d : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hst : |s - t| ≤ d) :
    |((⌊(n : ℝ) * t⌋₊ : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - s| ≤
      2 / (n : ℝ) + d := by
  let j : ℕ := ⌊(n : ℝ) * t⌋₊
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hNR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hnt_nonneg : 0 ≤ (n : ℝ) * t := mul_nonneg hnR.le ht0
  have hj_le_fl : (j : ℝ) ≤ (n : ℝ) * t := by
    have := (Nat.le_floor_iff hnt_nonneg).mp (le_refl j)
    simpa [j] using this
  have hnt_lt : (n : ℝ) * t < (j : ℝ) + 1 := by
    have := Nat.lt_floor_add_one ((n : ℝ) * t)
    simpa [j] using this
  have hjn_le : (j : ℝ) / (n : ℝ) ≤ t := by
    exact (div_le_iff₀ hnR).mpr (by simpa [mul_comm] using hj_le_fl)
  have ht_lt : t < (j : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
    have h : (n : ℝ) * t < (j : ℝ) + 1 := hnt_lt
    rw [← add_div]
    exact (lt_div_iff₀ hnR).mpr (by nlinarith)
  have hfloor_abs : |(j : ℝ) / (n : ℝ) - t| ≤ 1 / (n : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hjle_n : j ≤ n := by
    have hle : (n : ℝ) * t ≤ (n : ℝ) := by nlinarith
    have hmono := Nat.floor_mono hle
    simpa [j] using hmono
  have hdiff_abs : |(j : ℝ) / ((n + 1 : ℕ) : ℝ) - (j : ℝ) / (n : ℝ)| ≤ 1 / (n : ℝ) := by
    have hNeq : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hdiff : (j : ℝ) / ((n + 1 : ℕ) : ℝ) - (j : ℝ) / (n : ℝ) =
        -((j : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
      rw [hNeq]
      field_simp [hnR.ne', hNR.ne']
      ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg j)
      (mul_nonneg hnR.le hNR.le))]
    calc
      (j : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
          (n : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        gcongr
      _ = 1 / ((n + 1 : ℕ) : ℝ) := by
        field_simp [hnR.ne', hNR.ne']
      _ ≤ 1 / (n : ℝ) := by
        apply one_div_le_one_div_of_le hnR
        rw [hNeq]; linarith
  have hclose_floor : |(j : ℝ) / ((n + 1 : ℕ) : ℝ) - t| ≤ 2 / (n : ℝ) := by
    calc
      |(j : ℝ) / ((n + 1 : ℕ) : ℝ) - t| ≤
          |(j : ℝ) / ((n + 1 : ℕ) : ℝ) - (j : ℝ) / (n : ℝ)| +
            |(j : ℝ) / (n : ℝ) - t| := abs_sub_le _ _ _
      _ ≤ 1 / (n : ℝ) + 1 / (n : ℝ) := add_le_add hdiff_abs hfloor_abs
      _ = 2 / (n : ℝ) := by ring
  calc
    |(j : ℝ) / ((n + 1 : ℕ) : ℝ) - s| ≤
        |(j : ℝ) / ((n + 1 : ℕ) : ℝ) - t| + |t - s| := abs_sub_le _ _ _
    _ ≤ 2 / (n : ℝ) + d := by
      have hts : |t - s| ≤ d := by rwa [abs_sub_comm]
      linarith


private lemma ins_vertical_algebra {n l : ℕ} {r μ z : ℝ} (hr : 0 < r)
    {A j : ℕ} (hj : j ≤ n + 1) {s : ℝ}
    {ηclock ηdrift d : ℝ}
    (hclock : |(A : ℝ) - ((n + 1 - l : ℕ) : ℝ) * (j : ℝ) / ((n : ℝ) + 1)| ≤ ηclock)
    (hdrift : |((1 + μ) * ((n + 1 - l : ℕ) : ℝ) - ((n : ℝ) + 1)) / r + z| ≤ ηdrift)
    (hjs : |(j : ℝ) / ((n + 1 : ℕ) : ℝ) - s| ≤ 2 / (n : ℝ) + d) :
    |(((1 + μ) * (A : ℝ) - (j : ℝ)) / r) + z * s| ≤
      (1 + |μ|) * ηclock / r + ηdrift + |z| * (2 / (n : ℝ) + d) := by
  let m : ℕ := n + 1 - l
  let N : ℕ := n + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hNr : (N : ℝ) = (n : ℝ) + 1 := by dsimp [N]; push_cast; ring
  let alpha : ℝ := (A : ℝ) - (m : ℝ) * (j : ℝ) / (N : ℝ)
  let beta : ℝ := (j : ℝ) / (N : ℝ) - s
  let D : ℝ := ((1 + μ) * (m : ℝ) - (N : ℝ)) / r
  have hE : (((1 + μ) * (A : ℝ) - (j : ℝ)) / r) + z * s =
      ((j : ℝ) / (N : ℝ)) * (D + z) + (1 + μ) * alpha / r - z * beta := by
    dsimp [alpha, beta, D, m, N]
    field_simp [hr.ne', hNpos.ne']
    ring
  have hmag_j : |(j : ℝ) / (N : ℝ)| ≤ 1 := by
    have hjnonneg : 0 ≤ (j : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg j) hNpos.le
    rw [abs_of_nonneg hjnonneg, div_le_one hNpos]
    have hle : j ≤ N := by omega
    exact_mod_cast hle
  have halpha : |alpha| ≤ ηclock := by
    dsimp [alpha, m, N]
    simpa [hNr] using hclock
  have hbeta : |beta| ≤ 2 / (n : ℝ) + d := by
    dsimp [beta, N]
    simpa using hjs
  have hD : |D + z| ≤ ηdrift := by
    dsimp [D, m, N]
    simpa [hNr] using hdrift
  have hmu : |1 + μ| ≤ 1 + |μ| := by
    simpa [abs_one] using abs_add_le (1 : ℝ) μ
  rw [hE]
  have hterm1 : |((j : ℝ) / (N : ℝ)) * (D + z)| ≤ ηdrift := by
    rw [abs_mul]
    calc
      |(j : ℝ) / (N : ℝ)| * |D + z| ≤ 1 * ηdrift :=
        mul_le_mul hmag_j hD (abs_nonneg _) zero_le_one
      _ = ηdrift := one_mul _
  have hterm2 : |(1 + μ) * alpha / r| ≤ (1 + |μ|) * ηclock / r := by
    rw [abs_div, abs_of_pos hr, abs_mul]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hmu halpha (abs_nonneg _) (by positivity : 0 ≤ 1 + |μ|)) hr.le
  have hterm3 : |-z * beta| ≤ |z| * (2 / (n : ℝ) + d) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hbeta (abs_nonneg z)
  have htri1 : |((j : ℝ) / (N : ℝ)) * (D + z) + (1 + μ) * alpha / r - z * beta| ≤
      |((j : ℝ) / (N : ℝ)) * (D + z)| + |(1 + μ) * alpha / r| + |-z * beta| := by
    have h2 := abs_add_le (((j : ℝ) / (N : ℝ)) * (D + z)) ((1 + μ) * alpha / r)
    have h1' : |((j : ℝ) / (N : ℝ)) * (D + z) + (1 + μ) * alpha / r - z * beta| ≤
        |((j : ℝ) / (N : ℝ)) * (D + z) + (1 + μ) * alpha / r| + |-z * beta| := by
      have h := abs_add_le
        (((j : ℝ) / (N : ℝ)) * (D + z) + (1 + μ) * alpha / r) (-(z * beta))
      have heq : ((j : ℝ) / (N : ℝ)) * (D + z) + (1 + μ) * alpha / r - z * beta =
          ((j : ℝ) / (N : ℝ)) * (D + z) + (1 + μ) * alpha / r + (-(z * beta)) := by ring
      rw [heq]
      simpa [abs_neg] using h
    linarith
  linarith [hterm1, hterm2, hterm3, htri1]


private lemma ins_distance_bound
    {n l : ℕ} (hl : l ≤ n + 1) (hm : 3 ≤ n + 1 - l)
    (J : Finset (Fin (n + 1))) (hJ : J.card = l)
    (y : Fin (n + 1 - l) → ℤ) {r μ z d ηlast ηclock ηdrift : ℝ}
    (hr : 0 < r) (hd : 0 ≤ d)
    (hclock : ∀ j ≤ n + 1,
      |(retainedCount J j : ℝ) - ((n + 1 - l : ℕ) : ℝ) * (j : ℝ) /
        ((n : ℝ) + 1)| ≤ ηclock)
    (hlast : ∀ i : Fin (n + 1 - l), (i : ℕ) + 2 ≥ n + 1 - l →
      |(y i : ℝ) - μ| ≤ ηlast)
    (hdrift : |((1 + μ) * ((n + 1 - l : ℕ) : ℝ) - ((n : ℝ) + 1)) / r + z| ≤ ηdrift)
    (hknot : ∀ k : Fin (n + 1 - l - 2),
      |(((((insRetainedEmb J hJ ⟨(k : ℕ), by omega⟩ : Fin (n + 1)) : ℕ) + 1 : ℕ) : ℝ) /
          (n : ℝ)) - ((((k : ℕ) + 1 : ℕ) : ℝ) / ((n + 1 - l : ℕ) : ℝ))| ≤ d) :
    dist (bridgePath n r (insertNegative (l := l) J y))
        (addLinear (-z) (centeredPath μ r y)) ≤
      max d (2 * ηlast / r + (1 + |μ|) * ηclock / r + ηdrift +
        |z| * (2 / (n : ℝ) + d)) := by
  classical
  let m : ℕ := n + 1 - l
  let p := insRetainedEmb J hJ
  have hn : 0 < n := by omega
  have hmpos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Interior numerator bound.
  have hp_interior_lt : ∀ (i : Fin m), (i : ℕ) ≠ 0 → (i : ℕ) + 1 ≠ m →
      (((((p ⟨(i : ℕ) - 1, by omega⟩ : Fin (n + 1)) : ℕ) + 1 : ℕ) : ℝ)) < (n : ℝ) := by
    intro i h0 hlasti
    have hklt : (i : ℕ) - 1 < m - 2 := by omega
    let k : Fin (m - 2) := ⟨(i : ℕ) - 1, hklt⟩
    have hbound := ins_retainedEmb_interior_le (l := l) (N := n + 1) J hJ k
    have hidx : (⟨(i : ℕ) - 1, by omega⟩ : Fin m) = ⟨(k : ℕ), by omega⟩ := by
      simp [k]
    have hnat : (((((p ⟨(i : ℕ) - 1, by omega⟩ : Fin (n + 1)) : ℕ) + 1 : ℕ)) < n) := by
      dsimp [p]
      rw [hidx]
      have hb : ((((insRetainedEmb J hJ ⟨(k : ℕ), by omega⟩ : Fin (n + 1)) : ℕ) + 1)) ≤ n - 1 := by
        have := hbound
        have hm_eq : m - 2 = (n + 1) - l - 2 := rfl
        -- hbound is stated with N - 2
        simpa [m] using this
      omega
    exact_mod_cast hnat
  -- Knot value functions.
  let xval : Fin m → ℝ := fun i =>
    if (i : ℕ) = 0 then 0
    else if (i : ℕ) + 1 = m then 1
    else (((((p ⟨(i : ℕ) - 1, by omega⟩ : Fin (n + 1)) : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ))
  let yval : Fin m → ℝ := fun i =>
    if (i : ℕ) = 0 then 0
    else if (i : ℕ) + 1 = m then 1
    else (i : ℝ) / (m : ℝ)
  have hxval_zero : ∀ i : Fin m, (i : ℕ) = 0 → xval i = 0 := by
    intro i hi
    simp [xval, hi]
  have hxval_last : ∀ i : Fin m, (i : ℕ) ≠ 0 → (i : ℕ) + 1 = m → xval i = 1 := by
    intro i hi0 hilast
    simp [xval, hi0, hilast]
  have hxval_interior : ∀ i : Fin m, (i : ℕ) ≠ 0 → (i : ℕ) + 1 ≠ m →
      xval i = (((((p ⟨(i : ℕ) - 1, by omega⟩ : Fin (n + 1)) : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    intro i hi0 hilast
    simp [xval, hi0, hilast]
  have hyval_zero : ∀ i : Fin m, (i : ℕ) = 0 → yval i = 0 := by
    intro i hi
    simp [yval, hi]
  have hyval_last : ∀ i : Fin m, (i : ℕ) ≠ 0 → (i : ℕ) + 1 = m → yval i = 1 := by
    intro i hi0 hilast
    simp [yval, hi0, hilast]
  have hyval_interior : ∀ i : Fin m, (i : ℕ) ≠ 0 → (i : ℕ) + 1 ≠ m →
      yval i = (i : ℝ) / (m : ℝ) := by
    intro i hi0 hilast
    simp [yval, hi0, hilast]
  have hxmem : ∀ i : Fin m, xval i ∈ Icc (0 : ℝ) 1 := by
    intro i
    by_cases h0 : (i : ℕ) = 0
    · rw [hxval_zero i h0]; exact ⟨le_rfl, zero_le_one⟩
    · by_cases hlasti : (i : ℕ) + 1 = m
      · rw [hxval_last i h0 hlasti]; exact ⟨zero_le_one, le_rfl⟩
      · rw [hxval_interior i h0 hlasti]
        have hp := hp_interior_lt i h0 hlasti
        constructor
        · positivity
        · rw [div_le_one hnR]
          linarith
  have hymem : ∀ i : Fin m, yval i ∈ Icc (0 : ℝ) 1 := by
    intro i
    by_cases h0 : (i : ℕ) = 0
    · rw [hyval_zero i h0]; exact ⟨le_rfl, zero_le_one⟩
    · by_cases hlasti : (i : ℕ) + 1 = m
      · rw [hyval_last i h0 hlasti]; exact ⟨zero_le_one, le_rfl⟩
      · rw [hyval_interior i h0 hlasti]
        constructor
        · positivity
        · rw [div_le_one hmR]
          exact_mod_cast le_of_lt i.2
  let X : Fin m → Icc (0 : ℝ) 1 := fun i => ⟨xval i, hxmem i⟩
  let Y : Fin m → Icc (0 : ℝ) 1 := fun i => ⟨yval i, hymem i⟩
  have hxmono : StrictMono xval := by
    intro i j hij
    have hijv : (i : ℕ) < (j : ℕ) := hij
    by_cases hi0 : (i : ℕ) = 0
    · have hj0 : (j : ℕ) ≠ 0 := by omega
      rw [hxval_zero i hi0]
      by_cases hjlast : (j : ℕ) + 1 = m
      · rw [hxval_last j hj0 hjlast]; norm_num
      · rw [hxval_interior j hj0 hjlast]; positivity
    · have hlasti : (i : ℕ) + 1 ≠ m := by
        have := i.2; omega
      rw [hxval_interior i hi0 hlasti]
      by_cases hjlast : (j : ℕ) + 1 = m
      · have hj0 : (j : ℕ) ≠ 0 := by omega
        rw [hxval_last j hj0 hjlast]
        have hp := hp_interior_lt i hi0 hlasti
        rw [div_lt_one hnR]
        linarith
      · have hj0 : (j : ℕ) ≠ 0 := by omega
        rw [hxval_interior j hj0 hjlast]
        apply div_lt_div_of_pos_right _ hnR
        have hpi : (⟨(i : ℕ) - 1, by omega⟩ : Fin m) <
            ⟨(j : ℕ) - 1, by omega⟩ := by
          simp only [Fin.lt_def]
          omega
        have hpij := p.strictMono hpi
        have hnat : ((((p ⟨(i : ℕ) - 1, by omega⟩ : Fin (n + 1)) : ℕ) + 1 : ℕ)) <
            ((((p ⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1)) : ℕ) + 1 : ℕ)) := by
          have hv : (((p ⟨(i : ℕ) - 1, by omega⟩ : Fin (n + 1)) : ℕ)) <
              (((p ⟨(j : ℕ) - 1, by omega⟩ : Fin (n + 1)) : ℕ)) := hpij
          omega
        exact_mod_cast hnat
  have hymono : StrictMono yval := by
    intro i j hij
    have hijv : (i : ℕ) < (j : ℕ) := hij
    by_cases hi0 : (i : ℕ) = 0
    · have hj0 : (j : ℕ) ≠ 0 := by omega
      rw [hyval_zero i hi0]
      by_cases hjlast : (j : ℕ) + 1 = m
      · rw [hyval_last j hj0 hjlast]; norm_num
      · rw [hyval_interior j hj0 hjlast]; positivity
    · have hlasti : (i : ℕ) + 1 ≠ m := by
        have := i.2; omega
      rw [hyval_interior i hi0 hlasti]
      by_cases hjlast : (j : ℕ) + 1 = m
      · have hj0 : (j : ℕ) ≠ 0 := by omega
        rw [hyval_last j hj0 hjlast]
        rw [div_lt_one hmR]
        exact_mod_cast i.2
      · have hj0 : (j : ℕ) ≠ 0 := by omega
        rw [hyval_interior j hj0 hjlast]
        apply div_lt_div_of_pos_right _ hmR
        exact_mod_cast hijv
  let i₀ : Fin m := ⟨0, hmpos⟩
  let iH : Fin m := ⟨m - 1, by omega⟩
  have hX0 : (X i₀ : ℝ) = 0 := by
    dsimp [X]; exact hxval_zero i₀ rfl
  have hY0 : (Y i₀ : ℝ) = 0 := by
    dsimp [Y]; exact hyval_zero i₀ rfl
  have hXH : (X iH : ℝ) = 1 := by
    dsimp [X]
    apply hxval_last iH
    · simp [iH]; omega
    · simp [iH]; omega
  have hYH : (Y iH : ℝ) = 1 := by
    dsimp [Y]
    apply hyval_last iH
    · simp [iH]; omega
    · simp [iH]; omega
  have horder : ∀ i j : Fin m, X i < X j ↔ Y i < Y j := by
    intro i j
    have h1 : X i < X j ↔ i < j := hxmono.lt_iff_lt
    have h2 : Y i < Y j ↔ i < j := hymono.lt_iff_lt
    rw [h1, h2]
  have hclose : ∀ i : Fin m, |(Y i : ℝ) - (X i : ℝ)| ≤ d := by
    intro i
    dsimp [X, Y]
    by_cases hi0 : (i : ℕ) = 0
    · rw [hxval_zero i hi0, hyval_zero i hi0]
      simpa using hd
    · by_cases hilast : (i : ℕ) + 1 = m
      · rw [hxval_last i hi0 hilast, hyval_last i hi0 hilast]
        simpa using hd
      · have hklt : (i : ℕ) - 1 < m - 2 := by omega
        let k : Fin (m - 2) := ⟨(i : ℕ) - 1, hklt⟩
        have hknot' := hknot k
        have hxieq : xval i =
            (((((insRetainedEmb J hJ ⟨(k : ℕ), by omega⟩ : Fin (n + 1)) : ℕ) + 1 : ℕ) : ℝ) /
              (n : ℝ)) := by
          simpa [p] using hxval_interior i hi0 hilast
        have hki : (k : ℕ) + 1 = (i : ℕ) := by simp [k]; omega
        have hyieq : yval i = ((((k : ℕ) + 1 : ℕ) : ℝ) / ((n + 1 - l : ℕ) : ℝ)) := by
          rw [hyval_interior i hi0 hilast]
          simp [m, hki]
        rw [hyieq, hxieq, abs_sub_comm]
        exact hknot'
  let instInsertionFinNonempty : Nonempty (Fin m) := ⟨i₀⟩
  obtain ⟨sig, hsig, hmove⟩ := exists_timeChange_of_matched_knots X Y i₀ iH
    hX0 hXH hY0 hYH horder hd hclose
  -- Vertical comparison.
  let V : ℝ := 2 * ηlast / r + (1 + |μ|) * ηclock / r + ηdrift +
    |z| * (2 / (n : ℝ) + d)
  have hvert : ∀ t : Icc (0 : ℝ) 1,
      dist (bridgePath n r (insertNegative (l := l) J y) t)
        (addLinear (-z) (centeredPath μ r y) (sig t)) ≤ V := by
    intro t
    let s : Icc (0 : ℝ) 1 := sig t
    let j : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
    let q : ℕ := ⌊(m : ℝ) * (s : ℝ)⌋₊
    let A : ℕ := retainedCount J j
    have hj_le_n : j ≤ n := by
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hle : (n : ℝ) * (t : ℝ) ≤ (n : ℝ) := by nlinarith [hnR.le, ht1]
      have hmono := Nat.floor_mono hle
      simpa [j] using hmono
    have hj_le_N : j ≤ n + 1 := by omega
    have hq_le_m : q ≤ m := by
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      have hle : (m : ℝ) * (s : ℝ) ≤ (m : ℝ) := by nlinarith [hmR.le, hs1]
      have hmono := Nat.floor_mono hle
      simpa [q] using hmono
    have hA_le_m : A ≤ m := by
      have := ins_retainedCount_le J hJ j
      simpa [A, m] using this
    have hF : bridgePath n r (insertNegative (l := l) J y) t =
        (partialSum (centeredIncrements μ y) A + (1 + μ) * (A : ℝ) - (j : ℝ)) / r := by
      dsimp [bridgePath, A, j]
      rw [ins_prefix_sum J hJ y μ hj_le_N]
    have hG : addLinear (-z) (centeredPath μ r y) s =
        partialSum (centeredIncrements μ y) q / r - z * (s : ℝ) := by
      dsimp [addLinear, centeredPath, realStepPath, q]
      ring
    have hequiv : ∀ k : Fin (m - 2), (k : ℕ) < A ↔ (k : ℕ) < q := by
      intro k
      let i : Fin m := ⟨(k : ℕ) + 1, by omega⟩
      have hi0 : (i : ℕ) ≠ 0 := by simp [i]
      have hilast : (i : ℕ) + 1 ≠ m := by simp [i]; omega
      have hXval : (X i : ℝ) =
          (((((p ⟨(k : ℕ), by omega⟩ : Fin (n + 1)) : ℕ) + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        dsimp [X]
        have h := hxval_interior i hi0 hilast
        simpa [i] using h
      have hYval : (Y i : ℝ) = ((((k : ℕ) + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        dsimp [Y]
        have h := hyval_interior i hi0 hilast
        simpa [i] using h
      have hAiff : (k : ℕ) < A ↔ (X i : ℝ) ≤ (t : ℝ) := by
        have hlt := ins_lt_retainedCount_iff J hJ j ⟨(k : ℕ), by omega⟩
        have hlt' : (k : ℕ) < A ↔
            (((((p ⟨(k : ℕ), by omega⟩ : Fin (n + 1)) : ℕ) + 1 : ℕ)) ≤
              ⌊(n : ℝ) * (t : ℝ)⌋₊) := by
          dsimp [A]
          rw [hlt]
          have hpj : (((p ⟨(k : ℕ), by omega⟩ : Fin (n + 1)) : ℕ)) < j ↔
              (((p ⟨(k : ℕ), by omega⟩ : Fin (n + 1)) : ℕ) + 1) ≤ j :=
            Nat.lt_iff_add_one_le
          exact hpj
        rw [hlt', hXval]
        have hfloor_nonneg : 0 ≤ (n : ℝ) * (t : ℝ) := mul_nonneg hnR.le t.2.1
        rw [Nat.le_floor_iff hfloor_nonneg]
        rw [div_le_iff₀ hnR]
        constructor
        · intro hle
          simpa [mul_comm] using hle
        · intro hle
          simpa [mul_comm] using hle
      have hQiff : (k : ℕ) < q ↔ (Y i : ℝ) ≤ (s : ℝ) := by
        dsimp [q]
        rw [Nat.lt_iff_add_one_le, hYval]
        have hs_nonneg : 0 ≤ (m : ℝ) * (s : ℝ) := mul_nonneg hmR.le s.2.1
        rw [Nat.le_floor_iff hs_nonneg]
        rw [div_le_iff₀ hmR]
        constructor
        · intro hle
          simpa [mul_comm] using hle
        · intro hle
          simpa [mul_comm] using hle
      have hXord : (X i : ℝ) ≤ (t : ℝ) ↔ (Y i : ℝ) ≤ (s : ℝ) := by
        have hsigi : sig (X i) = Y i := hsig i
        have hle := (sig.le_iff_le (x := X i) (y := t))
        rw [hsigi] at hle
        exact hle.symm
      exact hAiff.trans (hXord.trans hQiff.symm)
    have hps : |partialSum (centeredIncrements μ y) A -
        partialSum (centeredIncrements μ y) q| ≤ 2 * ηlast :=
      ins_partialSum_diff_bound hm y μ hA_le_m hq_le_m hequiv hlast
    have hjv := ins_jv_bound hn t.2.1 t.2.2 (s := (s : ℝ)) (d := d) (by
      simpa using hmove t)
    have hclockj : |(A : ℝ) - ((n + 1 - l : ℕ) : ℝ) * (j : ℝ) /
        ((n : ℝ) + 1)| ≤ ηclock := by
      have := hclock j hj_le_N
      simpa [A, j, m] using this
    have hdriftj := ins_vertical_algebra (n := n) (l := l) (r := r) (μ := μ) (z := z) hr
      (A := A) (j := j) hj_le_N (s := (s : ℝ)) hclockj hdrift hjv
    have hps_div : |(partialSum (centeredIncrements μ y) A -
        partialSum (centeredIncrements μ y) q) / r| ≤ 2 * ηlast / r := by
      rw [abs_div, abs_of_pos hr]
      exact div_le_div_of_nonneg_right hps hr.le
    have hFG : bridgePath n r (insertNegative (l := l) J y) t -
        addLinear (-z) (centeredPath μ r y) (sig t) =
        (partialSum (centeredIncrements μ y) A - partialSum (centeredIncrements μ y) q) / r +
          (((1 + μ) * (A : ℝ) - (j : ℝ)) / r + z * (s : ℝ)) := by
      rw [hF, hG]
      dsimp [s]
      ring
    rw [Real.dist_eq, hFG]
    have htri := abs_add_le
      ((partialSum (centeredIncrements μ y) A - partialSum (centeredIncrements μ y) q) / r)
      (((1 + μ) * (A : ℝ) - (j : ℝ)) / r + z * (s : ℝ))
    have hV : 2 * ηlast / r +
        ((1 + |μ|) * ηclock / r + ηdrift + |z| * (2 / (n : ℝ) + d)) = V := by
      dsimp [V]; ring
    linarith
  rw [dist_eq_j1Dist]
  refine (j1Dist_le_timeChange_cost zero_le_one _ _ sig).trans ?_
  have hsup1 : (⨆ t : Icc (0 : ℝ) 1, |((sig t : Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|) ≤ d := by
    refine ciSup_le fun t => hmove t
  have hsup2 : (⨆ t : Icc (0 : ℝ) 1,
      dist (bridgePath n r (insertNegative (l := l) J y) t)
        (addLinear (-z) (centeredPath μ r y) (sig t))) ≤ V := by
    refine ciSup_le fun t => hvert t
  exact (max_le_max hsup1 hsup2)


private lemma ins_tendsto_one_div_atTop {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => (1 : ℝ) / (N j : ℝ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hinv : Tendsto (fun j => ((N j : ℝ))⁻¹) atTop (𝓝 0) :=
    (hnat.comp hN).inv_tendsto_atTop
  simpa [one_div] using hinv

/-- (J_1) insertion estimate using the paper's `n` clock for the larger word.
The last two retained steps cover every possible unmatched terminal jump.
Both paths use the same scale, and `dist` is Billingsley's distance on `D 1 ℝ`, which
bounds the displacement of the times but not the slopes. The mean part of the insertion produces a drift. -/
theorem insertNegative_distance_tendsto
    {n l : ℕ → ℕ} {r : ℕ → ℝ} {μ z : ℝ}
    (hn : Tendsto n atTop atTop) (hr : ∀ k, 0 < r k)
    (hrtop : Tendsto r atTop atTop)
    (hl : ∀ k, l k ≤ n k + 1)
    (J : ∀ k, Finset (Fin (n k + 1))) (hJ : ∀ k, (J k).card = l k)
    (y : ∀ k, Fin (n k + 1 - l k) → ℤ)
    (hm : Tendsto (fun k => n k + 1 - l k) atTop atTop)
    (hscale : Tendsto (fun k => r k / (n k + 1 - l k : ℕ)) atTop (𝓝 0))
    (hclock : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ j ≤ n k + 1,
      |(retainedCount (J k) j : ℝ) - (n k + 1 - l k : ℕ) * (j : ℝ) / (n k + 1)| ≤ ε * r k)
    (hlast : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ i : Fin (n k + 1 - l k), (i : ℕ) + 2 ≥ n k + 1 - l k →
        |(y k i : ℝ) - μ| ≤ ε * r k)
    (hdrift : Tendsto (fun k => ((1 + μ) * (n k + 1 - l k : ℕ) - (n k + 1)) / r k)
      atTop (𝓝 (-z))) :
    Tendsto (fun k =>
      dist (bridgePath (n k) (r k) (insertNegative (l := l k) (J k) (y k)))
        (addLinear (-z) (centeredPath μ (r k) (y k)))) atTop (𝓝 0) := by
  have _hr : Tendsto r atTop atTop := hrtop
  rw [Metric.tendsto_nhds]
  intro ε hε
  let εl : ℝ := ε / 16
  let εc : ℝ := ε / (16 * (1 + |μ|))
  let εd : ℝ := ε / 8
  let d : ℝ := ε / (8 * (|z| + 1))
  have hεl : 0 < εl := by dsimp [εl]; positivity
  have hεc : 0 < εc := by dsimp [εc]; positivity
  have hεd : 0 < εd := by dsimp [εd]; positivity
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hd_nonneg : 0 ≤ d := hd_pos.le
  have hclock_ev : ∀ᶠ k in atTop, ∀ j ≤ n k + 1,
      |(retainedCount (J k) j : ℝ) - (n k + 1 - l k : ℕ) * (j : ℝ) /
        (n k + 1)| ≤ εc * r k := hclock εc hεc
  have hlast_ev : ∀ᶠ k in atTop, ∀ i : Fin (n k + 1 - l k),
      (i : ℕ) + 2 ≥ n k + 1 - l k → |(y k i : ℝ) - μ| ≤ εl * r k :=
    hlast εl hεl
  have hm3_ev : ∀ᶠ k in atTop, 3 ≤ n k + 1 - l k := hm.eventually_ge_atTop 3
  have hdrift_ev : ∀ᶠ k in atTop,
      |((1 + μ) * (n k + 1 - l k : ℕ) - (n k + 1)) / r k + z| ≤ εd := by
    have h := Metric.tendsto_nhds.mp hdrift εd hεd
    filter_upwards [h] with k hk
    rw [Real.dist_eq] at hk
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hk.le
  have hscale_ev : ∀ᶠ k in atTop,
      εc * (r k / ((n k + 1 - l k : ℕ) : ℝ)) ≤ d / 2 := by
    have hsc : Tendsto (fun k => εc * (r k / ((n k + 1 - l k : ℕ) : ℝ))) atTop (𝓝 0) := by
      have := hscale.const_mul εc
      simpa using this
    have h := Metric.tendsto_nhds.mp hsc (d / 2) (by positivity)
    filter_upwards [h] with k hk
    rw [Real.dist_eq] at hk
    simp only [sub_zero] at hk
    exact (le_abs_self _).trans hk.le
  have hinv_ev : ∀ᶠ k in atTop, (1 : ℝ) / (n k : ℝ) ≤ d / 2 := by
    have hinv := ins_tendsto_one_div_atTop hn
    have h := Metric.tendsto_nhds.mp hinv (d / 2) (by positivity)
    filter_upwards [h] with k hk
    rw [Real.dist_eq] at hk
    simp only [sub_zero] at hk
    exact (le_abs_self _).trans hk.le
  have hterm_ev : ∀ᶠ k in atTop, |z| * (2 / (n k : ℝ)) ≤ ε / 16 := by
    have hinv := ins_tendsto_one_div_atTop hn
    have hconst2 : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have htwo0 : Tendsto (fun k => (2 : ℝ) * (1 / (n k : ℝ))) atTop (𝓝 0) := by
      simpa using hconst2.mul hinv
    have htwo : Tendsto (fun k => (2 : ℝ) / (n k : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, one_div] using htwo0
    have hconstz : Tendsto (fun _ : ℕ => |z|) atTop (𝓝 |z|) := tendsto_const_nhds
    have hzterm0 := hconstz.mul htwo
    have hzterm : Tendsto (fun k => |z| * (2 / (n k : ℝ))) atTop (𝓝 0) := by
      simpa using hzterm0
    have h := Metric.tendsto_nhds.mp hzterm (ε / 16) (by positivity)
    filter_upwards [h] with k hk
    rw [Real.dist_eq] at hk
    simp only [sub_zero] at hk
    exact (le_abs_self _).trans hk.le
  filter_upwards [hclock_ev, hlast_ev, hdrift_ev, hm3_ev, hscale_ev, hinv_ev, hterm_ev]
    with k hclockk hlastk hdriftk hm3k hscalek hinvk htermk
  have hknot : ∀ kk : Fin (n k + 1 - l k - 2),
      |(((((insRetainedEmb (J k) (hJ k) ⟨(kk : ℕ), by omega⟩ : Fin (n k + 1)) : ℕ) + 1 : ℕ) : ℝ) /
          (n k : ℝ)) - ((((kk : ℕ) + 1 : ℕ) : ℝ) / ((n k + 1 - l k : ℕ) : ℝ))| ≤ d := by
    intro kk
    have hp_lt := (insRetainedEmb (J k) (hJ k) ⟨(kk : ℕ), by omega⟩).2
    have hj0_le : (((insRetainedEmb (J k) (hJ k) ⟨(kk : ℕ), by omega⟩ : Fin (n k + 1)) : ℕ) + 1) ≤
        n k + 1 := by omega
    have hclockj := hclockk
      (((insRetainedEmb (J k) (hJ k) ⟨(kk : ℕ), by omega⟩ : Fin (n k + 1)) : ℕ) + 1) hj0_le
    have hcnt := ins_retainedCount_succ (J k) (hJ k) ⟨(kk : ℕ), by omega⟩
    rw [hcnt] at hclockj
    have hclose := ins_knot_close_of_clock (hl k) (J k) (hJ k) kk hclockj
    have hmul : εc * r k / ((n k + 1 - l k : ℕ) : ℝ) =
        εc * (r k / ((n k + 1 - l k : ℕ) : ℝ)) := by
      rw [mul_div_assoc]
    rw [hmul] at hclose
    linarith
  have hbound := ins_distance_bound (hl k) hm3k (J k) (hJ k) (y k)
    (r := r k) (μ := μ) (z := z) (d := d)
    (ηlast := εl * r k) (ηclock := εc * r k) (ηdrift := εd)
    (hr k) hd_nonneg hclockk hlastk hdriftk hknot
  have hrk : r k ≠ 0 := (hr k).ne'
  have h1 : 2 * (εl * r k) / r k = 2 * εl := by field_simp [hrk]
  have h2 : (1 + |μ|) * (εc * r k) / r k = (1 + |μ|) * εc := by field_simp [hrk]
  have hεl_val : 2 * εl = ε / 8 := by dsimp [εl]; ring
  have hεc_val : (1 + |μ|) * εc = ε / 16 := by
    dsimp [εc]
    field_simp
  have hz_d : |z| * d ≤ ε / 8 := by
    have hden : 0 < |z| + 1 := by positivity
    have hfrac : |z| / (|z| + 1) ≤ 1 := by
      rw [div_le_one hden]
      linarith [abs_nonneg z]
    have heq : |z| * d = (ε / 8) * (|z| / (|z| + 1)) := by
      dsimp [d]
      field_simp [hden.ne']
    rw [heq]
    calc
      (ε / 8) * (|z| / (|z| + 1)) ≤ (ε / 8) * 1 :=
        mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = ε / 8 := by ring
  have hd_le : d ≤ ε / 8 := by
    have hden : 1 ≤ |z| + 1 := by linarith [abs_nonneg z]
    have hpos : 0 < 8 * (|z| + 1) := by positivity
    have : (8 : ℝ) ≤ 8 * (|z| + 1) := by nlinarith
    dsimp [d]
    exact div_le_div_of_nonneg_left hε.le (by norm_num) this
  have hVle : 2 * (εl * r k) / r k + (1 + |μ|) * (εc * r k) / r k + εd +
      |z| * (2 / (n k : ℝ) + d) ≤ ε / 2 := by
    rw [h1, h2]
    have hzdist : |z| * (2 / (n k : ℝ) + d) = |z| * (2 / (n k : ℝ)) + |z| * d := by ring
    rw [hzdist]
    have hεd_val : εd = ε / 8 := rfl
    rw [hεl_val, hεc_val, hεd_val]
    linarith
  have hmax_le : max d (2 * (εl * r k) / r k + (1 + |μ|) * (εc * r k) / r k + εd +
      |z| * (2 / (n k : ℝ) + d)) ≤ ε / 2 := by
    exact max_le (hd_le.trans (by linarith)) hVle
  have hdist_le : dist (bridgePath (n k) (r k) (insertNegative (l := l k) (J k) (y k)))
      (addLinear (-z) (centeredPath μ (r k) (y k))) ≤ ε / 2 :=
    hbound.trans hmax_le
  have hdist_lt : dist (bridgePath (n k) (r k) (insertNegative (l := l k) (J k) (y k)))
      (addLinear (-z) (centeredPath μ (r k) (y k))) < ε := by linarith
  simpa [Real.dist_eq, abs_of_nonneg (dist_nonneg :
    0 ≤ dist (bridgePath (n k) (r k) (insertNegative (l := l k) (J k) (y k)))
      (addLinear (-z) (centeredPath μ (r k) (y k))))] using hdist_lt

end Cor31

end LevyMaps
