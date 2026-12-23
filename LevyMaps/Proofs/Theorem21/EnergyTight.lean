module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Proofs.Levy.PermutedPath
public import BGW.Skorokhod.PolishTightness
public import Mathlib.Probability.UniformOn
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Measure.Map

/-!
# Tightness of the energy of a bridge
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod
open scoped unitInterval NNReal ENNReal Classical

private lemma sum_filter_fin_eq_range (m k : ℕ) (hk : k ≤ m) (g : ℕ → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), g i.1) =
      ∑ j ∈ Finset.range k, g j := by
  classical
  rw [Finset.sum_filter, Finset.sum_fin_eq_sum_range]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hk)]
  · apply Finset.sum_congr rfl
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hjm : j < m := lt_of_lt_of_le hjk hk
    simp [hjk, hjm]
  · intro j hj hjnot
    have hjk : ¬ j < k := by
      intro h
      exact hjnot (Finset.mem_range.mpr h)
    simp [hjk]

/-- The step path with `n` steps is the permuted path of its rescaled steps. -/
theorem bridgePath_eq_permutedPath (n : ℕ) (r : ℝ) (z : Fin (n + 1) → ℤ) :
    bridgePath n r z = permutedPath (fun i : Fin n => ((z i.castSucc : ℤ) : ℝ) / r) 1 := by
  classical
  apply BGW.Skorokhod.ext
  intro t
  unfold bridgePath permutedPath
  simp only [Int.cast_sum]
  change ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
      (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊), ((z i : ℤ) : ℝ)) / r) =
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊),
      ((z i.castSucc : ℤ) : ℝ) / r
  let k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hk : k ≤ n := BGW.Skorokhod.ExchangeableBlockBridge.floor_le_grid n t
  let g : ℕ → ℝ := fun j => if hj : j < n + 1 then ((z ⟨j, hj⟩ : ℤ) : ℝ) else 0
  have hL : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
      (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊), ((z i : ℤ) : ℝ)) =
      ∑ j ∈ Finset.range k, g j := by
    have han : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
      (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊), ((z i : ℤ) : ℝ)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < k), g i.1 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hg : g i.1 = ((z i : ℤ) : ℝ) := by
        dsimp [g]
        simp [i.isLt]
      simp [hg]
    rw [han]
    exact sum_filter_fin_eq_range (n + 1) k (by omega) g
  have hR : (∑ i ∈ Finset.univ.filter (fun i : Fin n =>
      (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊), ((z i.castSucc : ℤ) : ℝ) / r) =
      (∑ j ∈ Finset.range k, g j) / r := by
    have han : (∑ i ∈ Finset.univ.filter (fun i : Fin n =>
      (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊), ((z i.castSucc : ℤ) : ℝ) / r) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), g i.1 / r := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin : (i : ℕ) < n + 1 := lt_trans i.isLt (Nat.lt_succ_self n)
      have hg : g i.1 = ((z i.castSucc : ℤ) : ℝ) := by
        dsimp [g]
        have hfin : (⟨i.1, hin⟩ : Fin (n + 1)) = i.castSucc := Fin.ext rfl
        simp only [hin, dite_true, hfin]
      simp [hg]
    rw [han, ← Finset.sum_div]
    exact congrArg (· / r) (sum_filter_fin_eq_range n k hk g)
  rw [hL, hR]


private def fixLastPerm {n : ℕ} (q : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr q (Equiv.refl (Fin 1))).trans finSumFinEquiv)

@[simp] private lemma fixLastPerm_castSucc {n : ℕ} (q : Equiv.Perm (Fin n)) (i : Fin n) :
    fixLastPerm q i.castSucc = (q i).castSucc := by
  simp [fixLastPerm]
  apply Fin.ext
  rfl

@[simp] private lemma fixLastPerm_last {n : ℕ} (q : Equiv.Perm (Fin n)) :
    fixLastPerm q (Fin.last n) = Fin.last n := by
  simp [fixLastPerm]
  apply Fin.ext
  simp

private lemma permutedPath_one {m : ℕ} (v : Fin m → ℝ) (p : Equiv.Perm (Fin m)) :
    permutedPath v p 1 = ∑ i, v i := by
  change (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) <
      ⌊(m : ℝ) * ((1 : I) : ℝ)⌋₊), v (p i)) = ∑ i, v i
  have hfloor : ⌊(m : ℝ) * ((1 : I) : ℝ)⌋₊ = m := by
    rw [show ((1 : I) : ℝ) = 1 from rfl, mul_one, Nat.floor_natCast]
  rw [hfloor]
  have hfilter : Finset.univ.filter (fun i : Fin m => (i : ℕ) < m) = Finset.univ := by
    ext i
    simp
  rw [hfilter, Equiv.sum_comp p v]

private lemma permutedPath_comp {m : ℕ} (v : Fin m → ℝ) (q : Equiv.Perm (Fin m)) :
    permutedPath (v ∘ q) 1 = permutedPath v q := by
  apply BGW.Skorokhod.ext
  intro t
  rfl

private lemma permutedPath_abs_gt_of_energy {n : ℕ} (v : Fin n → ℝ) (q : Equiv.Perm (Fin n))
    {a : ℝ} (ha : 0 < a) (hE : 8 * (2 * a) ^ 2 < ∑ i, v i ^ 2)
    (ht : ∃ t : I, √((∑ i, v i ^ 2) / 8) ≤
      |permutedPath v q t - (∑ i, v i) / 2|) :
    ∃ t : I, a < |permutedPath v q t| := by
  by_contra h
  push Not at h
  obtain ⟨t, ht⟩ := ht
  have hS : |∑ i, v i| ≤ a := by
    have h1 : permutedPath v q 1 = ∑ i, v i := permutedPath_one v q
    rw [← h1]
    exact h 1
  have htri : |permutedPath v q t - (∑ i, v i) / 2| ≤ 3 * a / 2 := by
    calc
      |permutedPath v q t - (∑ i, v i) / 2|
          ≤ |permutedPath v q t| + |(∑ i, v i) / 2| := abs_sub _ _
      _ = |permutedPath v q t| + |∑ i, v i| / 2 := by
        rw [abs_div]
        norm_num
      _ ≤ a + a / 2 := by
        exact add_le_add (h t) (by linarith)
      _ = 3 * a / 2 := by ring
  have hsqrt : 2 * a < √((∑ i, v i ^ 2) / 8) := by
    have hlt : (2 * a) ^ 2 < (∑ i, v i ^ 2) / 8 := by linarith
    have h2a : 0 ≤ 2 * a := by linarith
    have hnon : 0 ≤ (2 * a) ^ 2 := sq_nonneg _
    have h := Real.sqrt_lt_sqrt hnon hlt
    rwa [Real.sqrt_sq h2a] at h
  linarith

private lemma uniformOn_perm_apply_toFinset {m : ℕ}
    (s : Finset (Equiv.Perm (Fin m))) :
    (uniformOn (univ : Set (Equiv.Perm (Fin m)))) (s : Set (Equiv.Perm (Fin m))) =
      (s.card : ENNReal) / (Fintype.card (Equiv.Perm (Fin m)) : ENNReal) := by
  rw [uniformOn_univ, Measure.count_apply_finset' (s := s) (by trivial)]

private lemma card_lower_of_uniformOn_ge {n : ℕ} {c : ℝ}
    (s : Finset (Equiv.Perm (Fin n)))
    (h : ENNReal.ofReal c ≤
      uniformOn (univ : Set (Equiv.Perm (Fin n))) (s : Set (Equiv.Perm (Fin n)))) :
    ENNReal.ofReal c * (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) ≤ (s.card : ENNReal) := by
  rw [uniformOn_perm_apply_toFinset] at h
  have hMpos : 0 < Fintype.card (Equiv.Perm (Fin n)) :=
    Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin n)⟩
  have hMne0 : (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp hMpos
  have hMnetop : (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) ≠ ∞ := by simp
  exact (ENNReal.le_div_iff_mul_le (Or.inl hMne0) (Or.inl hMnetop)).mp h

private lemma card_eq_sum_ite_perm {n : ℕ} (s : Finset (Equiv.Perm (Fin n))) :
    (s.card : ENNReal) =
      ∑ q : Equiv.Perm (Fin n), (if q ∈ s then (1 : ENNReal) else 0) := by
  calc
    (s.card : ENNReal) = ∑ q ∈ s, (1 : ENNReal) := by simp
    _ = ∑ q ∈ (Finset.univ.filter fun q => q ∈ s), (1 : ENNReal) := by
      congr 1
      ext q
      simp
    _ = ∑ q : Equiv.Perm (Fin n), (if q ∈ s then (1 : ENNReal) else 0) := by
      rw [Finset.sum_filter]

private lemma exchangeable_measure_le {n : ℕ}
    {μ : Measure (Fin (n + 1) → ℕ)} [IsProbabilityMeasure μ]
    {c : ℝ}
    {A B : Set (Fin (n + 1) → ℕ)}
    (hexch : ∀ p : Equiv.Perm (Fin (n + 1)), μ.map (fun x => x ∘ p) = μ)
    (hpoint : ∀ x ∈ A,
      ENNReal.ofReal c * (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) ≤
        ∑ q : Equiv.Perm (Fin n),
          (if x ∘ fixLastPerm q ∈ B then (1 : ENNReal) else 0)) :
    ENNReal.ofReal c * μ A ≤ μ B := by
  classical
  let M : ℕ := Fintype.card (Equiv.Perm (Fin n))
  have hMpos : 0 < M := Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin n)⟩
  have hMne0 : (M : ENNReal) ≠ 0 := by
    exact_mod_cast Nat.pos_iff_ne_zero.mp hMpos
  have hMnetop : (M : ENNReal) ≠ ∞ := by simp
  let F : (Fin (n + 1) → ℕ) → ENNReal := fun x =>
    if x ∈ A then ENNReal.ofReal c * (M : ENNReal) else 0
  let G : (Fin (n + 1) → ℕ) → ENNReal := fun x =>
    ∑ q : Equiv.Perm (Fin n),
      if x ∘ fixLastPerm q ∈ B then (1 : ENNReal) else 0
  have hFG : F ≤ G := by
    intro x
    by_cases hx : x ∈ A
    · simp only [F, G, hx, ite_true]
      exact hpoint x hx
    · simp [F, G, hx]
  have hInt := lintegral_mono (μ := μ) hFG
  let oneFn : (Fin (n + 1) → ℕ) → ENNReal := 1
  have hFint : ∫⁻ x, F x ∂μ = (ENNReal.ofReal c * (M : ENNReal)) * μ A := by
    have hF_eq : F = A.indicator (fun _ => ENNReal.ofReal c * (M : ENNReal)) := by
      funext x
      by_cases hx : x ∈ A <;> simp [F, hx]
    rw [hF_eq]
    have hAmeas : MeasurableSet A := MeasurableSet.of_discrete
    rw [lintegral_indicator_const hAmeas]
  have hGint : ∫⁻ x, G x ∂μ = (M : ENNReal) * μ B := by
    have hG_eq : G = fun x => ∑ q : Equiv.Perm (Fin n),
        ((fun y : Fin (n + 1) → ℕ => y ∘ fixLastPerm q) ⁻¹' B).indicator oneFn x := by
      funext x
      dsimp [G]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : x ∘ fixLastPerm q ∈ B <;> simp [oneFn, hq]
    rw [hG_eq, lintegral_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun _ _ => Measurable.of_discrete)]
    have hsum : ∀ q : Equiv.Perm (Fin n),
        ∫⁻ x, ((fun y : Fin (n + 1) → ℕ => y ∘ fixLastPerm q) ⁻¹' B).indicator
          oneFn x ∂μ = μ B := by
      intro q
      have hmeas : MeasurableSet ((fun y : Fin (n + 1) → ℕ => y ∘ fixLastPerm q) ⁻¹' B) :=
        MeasurableSet.of_discrete
      rw [lintegral_indicator_one hmeas]
      have hBmeas : MeasurableSet B := MeasurableSet.of_discrete
      have hg : Measurable (fun y : Fin (n + 1) → ℕ => y ∘ fixLastPerm q) :=
        measurable_of_countable _
      calc
        μ ((fun y : Fin (n + 1) → ℕ => y ∘ fixLastPerm q) ⁻¹' B)
            = (μ.map (fun y : Fin (n + 1) → ℕ => y ∘ fixLastPerm q)) B := by
              rw [Measure.map_apply hg hBmeas]
        _ = μ B := by rw [hexch (fixLastPerm q)]
    simp_rw [hsum]
    simp [M, Finset.sum_const, nsmul_eq_mul]
  have h' : (M : ENNReal) * (ENNReal.ofReal c * μ A) ≤ (M : ENNReal) * μ B := by
    rw [hFint, hGint] at hInt
    simpa [mul_assoc, mul_comm, mul_left_comm] using hInt
  exact (ENNReal.mul_le_mul_iff_right hMne0 hMnetop).mp h'

private lemma bridgePath_one_eq_sum_first (n : ℕ) (r : ℝ) (z : Fin (n + 1) → ℤ) :
    bridgePath n r z 1 = ∑ i : Fin n, ((z i.castSucc : ℤ) : ℝ) / r := by
  rw [bridgePath_eq_permutedPath, permutedPath_one]

private lemma last_step_eq {n : ℕ} {r : ℝ}
    (x : Fin (n + 1) → ℕ) (hx : ∑ i, x i = n) :
    (((x (Fin.last n) : ℝ) - 1) / r) =
      -1 / r - bridgePath n r (fun i => (x i : ℤ) - 1) 1 := by
  rw [bridgePath_one_eq_sum_first]
  have hbridge : (∑ i : Fin n,
        ((((fun i : Fin (n + 1) => (x i : ℤ) - 1) i.castSucc : ℤ) : ℝ) / r)) =
      (∑ i : Fin n, (((x i.castSucc : ℝ) - 1) / r)) := by
    apply Finset.sum_congr rfl
    intro i _
    simp
  rw [hbridge]
  have hsum_all : (∑ i : Fin (n + 1), (((x i : ℝ) - 1) / r)) = -1 / r := by
    rw [← Finset.sum_div]
    have hnum : (∑ i : Fin (n + 1), ((x i : ℝ) - 1)) = -1 := by
      rw [Finset.sum_sub_distrib]
      have hxR : (∑ i : Fin (n + 1), (x i : ℝ)) = (n : ℝ) := by
        exact_mod_cast hx
      have hconst : (∑ i : Fin (n + 1), (1 : ℝ)) = (n : ℝ) + 1 := by
        simp [Finset.card_univ]
      rw [hxR, hconst]
      ring
    rw [hnum, neg_div]
  rw [Fin.sum_univ_castSucc] at hsum_all
  linarith

private lemma sum_energy_succ {n : ℕ} (r : ℝ) (x : Fin (n + 1) → ℕ) :
    (∑ i : Fin (n + 1), (((x i : ℝ) - 1) / r) ^ 2) =
      (∑ i : Fin n, (((x i.castSucc : ℝ) - 1) / r) ^ 2) +
        (((x (Fin.last n) : ℝ) - 1) / r) ^ 2 := by
  rw [Fin.sum_univ_castSucc]

private lemma first_energy_measure_le {n : ℕ} {r : ℝ}
    {μ : Measure (Fin (n + 1) → ℕ)} [IsProbabilityMeasure μ]
    (hexch : ∀ p : Equiv.Perm (Fin (n + 1)), μ.map (fun x => x ∘ p) = μ)
    {c : ℝ}
    (hc_bound : ∀ {m : ℕ} (v : Fin m → ℝ),
      ENNReal.ofReal c ≤ uniformOn (univ : Set (Equiv.Perm (Fin m)))
        {p | ∃ t : I, √((∑ i, v i ^ 2) / 8) ≤ |permutedPath v p t - (∑ i, v i) / 2|})
    {a R : ℝ} (ha : 0 < a) (hRa : R ≤ a) :
    ENNReal.ofReal c * μ
        {x | 8 * (2 * a) ^ 2 < ∑ i : Fin n, (((x i.castSucc : ℝ) - 1) / r) ^ 2} ≤
      μ {x | ∃ t : I, R < |bridgePath n r (fun i => (x i : ℤ) - 1) t|} := by
  classical
  let A : Set (Fin (n + 1) → ℕ) :=
    {x | 8 * (2 * a) ^ 2 < ∑ i : Fin n, (((x i.castSucc : ℝ) - 1) / r) ^ 2}
  let B : Set (Fin (n + 1) → ℕ) :=
    {x | ∃ t : I, R < |bridgePath n r (fun i => (x i : ℤ) - 1) t|}
  change ENNReal.ofReal c * μ A ≤ μ B
  apply exchangeable_measure_le hexch
  intro x hx
  let v : Fin n → ℝ := fun i => (((x i.castSucc : ℝ) - 1) / r)
  let Eev : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun q =>
    ∃ t : I, √((∑ i, v i ^ 2) / 8) ≤ |permutedPath v q t - (∑ i, v i) / 2|
  let Fev : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun q =>
    x ∘ fixLastPerm q ∈ B
  have hEev : ENNReal.ofReal c ≤
      uniformOn (univ : Set (Equiv.Perm (Fin n))) (Eev : Set (Equiv.Perm (Fin n))) := by
    have h := hc_bound v
    have hset : {p : Equiv.Perm (Fin n) | ∃ t : I, √((∑ i, v i ^ 2) / 8) ≤
        |permutedPath v p t - (∑ i, v i) / 2|} = (Eev : Set (Equiv.Perm (Fin n))) := by
      ext q
      simp [Eev]
    rwa [hset] at h
  have hcardE := card_lower_of_uniformOn_ge Eev hEev
  have hsub : Eev ⊆ Fev := by
    intro q hq
    simp only [Eev, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hE : 8 * (2 * a) ^ 2 < ∑ i, v i ^ 2 := by
      simpa [A, v] using hx
    obtain ⟨t, ht⟩ := permutedPath_abs_gt_of_energy v q ha hE hq
    have hpath : permutedPath v q =
        bridgePath n r (fun i => ((x ∘ fixLastPerm q) i : ℤ) - 1) := by
      rw [bridgePath_eq_permutedPath]
      have hcomp : (fun i : Fin n =>
          (((((x ∘ fixLastPerm q) i.castSucc : ℕ) : ℤ) - 1 : ℤ) : ℝ) / r) = v ∘ q := by
        funext i
        simp [v]
      rw [hcomp, permutedPath_comp]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have haR : R < |permutedPath v q t| := lt_of_le_of_lt hRa ht
    rw [hpath] at haR
    exact ⟨t, haR⟩
  have hcardle : (Eev.card : ENNReal) ≤ (Fev.card : ENNReal) := by
    exact_mod_cast Finset.card_le_card hsub
  have hsum : (Fev.card : ENNReal) =
      ∑ q : Equiv.Perm (Fin n),
        (if x ∘ fixLastPerm q ∈ B then (1 : ENNReal) else 0) := by
    rw [card_eq_sum_ite_perm Fev]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : x ∘ fixLastPerm q ∈ B <;> simp [Fev, hq]
  have hbound : ENNReal.ofReal c * (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) ≤
      ∑ q : Equiv.Perm (Fin n),
        (if x ∘ fixLastPerm q ∈ B then (1 : ENNReal) else 0) := by
    calc
      ENNReal.ofReal c * (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)
          ≤ (Eev.card : ENNReal) := hcardE
      _ ≤ (Fev.card : ENNReal) := hcardle
      _ = ∑ q : Equiv.Perm (Fin n),
          (if x ∘ fixLastPerm q ∈ B then (1 : ENNReal) else 0) := hsum
  exact hbound

private lemma last_energy_measure_le {n : ℕ} {r : ℝ} (hr : 0 < r)
    {μ : Measure (Fin (n + 1) → ℕ)} [IsProbabilityMeasure μ]
    (hsum : ∀ᵐ x ∂μ, ∑ i, x i = n)
    {R B : ℝ} (hR : 0 < R) (hB : R + 1 ≤ B) (hrsmall : 1 / r ≤ 1) :
    μ {x | B ^ 2 < (((x (Fin.last n) : ℝ) - 1) / r) ^ 2} ≤
      μ {x | ∃ t : I, R < |bridgePath n r (fun i => (x i : ℤ) - 1) t|} := by
  let Good : Set (Fin (n + 1) → ℕ) :=
    {x | ∑ i, x i = n ∧ B ^ 2 < (((x (Fin.last n) : ℝ) - 1) / r) ^ 2}
  have hae : {x | B ^ 2 < (((x (Fin.last n) : ℝ) - 1) / r) ^ 2} ≤ᵐ[μ] Good := by
    filter_upwards [hsum] with x hx hE
    exact ⟨hx, hE⟩
  refine (measure_mono_ae hae).trans ?_
  apply measure_mono
  intro x hx
  rcases hx with ⟨hsumx, hlastsq⟩
  have hBpos : 0 < B := by linarith
  have habs : B < |(((x (Fin.last n) : ℝ) - 1) / r)| := by
    have hsq : B ^ 2 < |(((x (Fin.last n) : ℝ) - 1) / r)| ^ 2 := by
      simpa [sq_abs] using hlastsq
    exact (sq_lt_sq₀ hBpos.le (abs_nonneg _)).mp hsq
  have hrel := last_step_eq (r := r) x hsumx
  have hpath : |bridgePath n r (fun i => (x i : ℤ) - 1) 1| > R := by
    have h1 : |(((x (Fin.last n) : ℝ) - 1) / r)| - 1 / r ≤
        |bridgePath n r (fun i => (x i : ℤ) - 1) 1| := by
      have htri := abs_sub_abs_le_abs_sub (((x (Fin.last n) : ℝ) - 1) / r) (-1 / r)
      have hdivabs : |-1 / r| = 1 / r := by
        rw [show (-1 : ℝ) / r = -(1 / r) by ring, abs_neg, abs_of_pos (one_div_pos.mpr hr)]
      have hsub : (((x (Fin.last n) : ℝ) - 1) / r) - (-1 / r) =
          -bridgePath n r (fun i => (x i : ℤ) - 1) 1 := by
        linarith
      rw [hdivabs, hsub, abs_neg] at htri
      exact htri
    linarith
  exact ⟨1, hpath⟩

private lemma isTightMeasureSet_range_of_tendsto_prob_energy {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] [CompleteSpace E] [BorelSpace E]
    {ν : ℕ → ProbabilityMeasure E} {νlim : ProbabilityMeasure E}
    (h : Tendsto ν atTop (𝓝 νlim)) :
    IsTightMeasureSet (Set.range fun n => (ν n : Measure E)) := by
  have hcomp : IsCompact (insert νlim (Set.range ν)) := h.isCompact_insert_range
  have hsub : closure (Set.range ν) ⊆ insert νlim (Set.range ν) :=
    closure_minimal (Set.subset_insert _ _) hcomp.isClosed
  have hcl : IsCompact (closure (Set.range ν)) :=
    hcomp.of_isClosed_subset isClosed_closure hsub
  have htight := isTightMeasureSet_of_isCompact_closure (S := Set.range ν) hcl
  have hset : {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ Set.range ν} =
      Set.range fun n => (ν n : Measure E) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨μ, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨ν n, ⟨n, rfl⟩, rfl⟩
  rwa [hset] at htight

private lemma isTightMeasureSet_range_of_tendsto_prob_D {T : ℝ}
    {ν : ℕ → ProbabilityMeasure (D T ℝ)} {νlim : ProbabilityMeasure (D T ℝ)}
    (h : Tendsto ν atTop (𝓝 νlim)) :
    IsTightMeasureSet (Set.range fun n => (ν n : Measure (D T ℝ))) := by
  let instMetric : MetricSpace (D T ℝ) := TopologicalSpace.completelyMetrizableMetric _
  let instComplete : CompleteSpace (D T ℝ) := TopologicalSpace.complete_completelyMetrizableMetric _
  exact isTightMeasureSet_range_of_tendsto_prob_energy h

/-- The energy of an exchangeable row whose rescaled bridge converges in law is tight. -/
theorem exists_measure_energy_gt_le {Q : ProbabilityMeasure (D 1 ℝ)} {N : ℕ → ℕ}
    {ν : ∀ j : ℕ, ProbabilityMeasure (Fin (N j + 1) → ℕ)} {r : ℕ → ℝ}
    (hN : Tendsto N atTop atTop)
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) = (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hsum : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)), ∑ i, x i = N j)
    (hr : ∀ j, 0 < r j) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _))
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, (ν j : Measure (Fin (N j + 1) → ℕ))
      {x | C < ∑ i, (((x i : ℝ) - 1) / r j) ^ 2} ≤ ENNReal.ofReal κ := by
  classical
  have _hN : Tendsto N atTop atTop := hN
  obtain ⟨c, hcpos, hc_bound⟩ := exists_le_measure_permutedPath_energy
  let P : ℕ → ProbabilityMeasure (D 1 ℝ) := fun j =>
    ⟨(ν j : Measure (Fin (N j + 1) → ℕ)).map
      (fun x => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1), inferInstance⟩
  have hP : Tendsto P atTop (𝓝 ⟨((Q : Measure (D 1 ℝ)).map id), inferInstance⟩) := by
    simpa [P] using hB.tendsto
  have htight : IsTightMeasureSet (Set.range fun j => (P j : Measure (D 1 ℝ))) :=
    isTightMeasureSet_range_of_tendsto_prob_D hP
  let η : ℝ := κ * min c 1 / 4
  have hηpos : 0 < η := by
    dsimp [η]
    have hmin : 0 < min c 1 := lt_min hcpos zero_lt_one
    positivity
  obtain ⟨K, hKbdd, hKlim⟩ :=
    ((isTightMeasureSet_range_iff_limsup (T := 1) zero_lt_one P).mp htight).1 η hηpos
  obtain ⟨C0, hKC0⟩ := hKbdd.subset_closedBall (0 : ℝ)
  let R : ℝ := max C0 0 + 1
  have hRpos : 0 < R := by
    dsimp [R]
    positivity
  have hKR : ∀ y ∈ K, |y| ≤ R := by
    intro y hy
    have hd : y ∈ Metric.closedBall (0 : ℝ) C0 := hKC0 hy
    have hyC : |y| ≤ C0 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hd
    have hle : C0 ≤ max C0 0 := le_max_left _ _
    linarith
  have hlim_lt : limsup (fun j => (P j : Measure (D 1 ℝ))
        {f | ∃ t : I, f t ∉ K}) atTop < ENNReal.ofReal (2 * η) := by
    refine lt_of_le_of_lt hKlim ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hev : ∀ᶠ j in atTop, (P j : Measure (D 1 ℝ))
      {f | ∃ t : I, f t ∉ K} < ENNReal.ofReal (2 * η) :=
    eventually_lt_of_limsup_lt hlim_lt
  have hr_eventually : ∀ᶠ j in atTop, 1 / r j ≤ 1 := by
    filter_upwards [hr'.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    rw [div_le_iff₀ (hr j)]
    simpa using hj
  let C : ℝ := 8 * (2 * (R + 1)) ^ 2 + (R + 2) ^ 2
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [hev, hr_eventually] with j hKj hrj
  let μ : Measure (Fin (N j + 1) → ℕ) := (ν j : Measure _)
  let n : ℕ := N j
  let rj : ℝ := r j
  have hμprob : IsProbabilityMeasure μ := inferInstance
  let B : Set (Fin (N j + 1) → ℕ) :=
    {x | ∃ t : I, R < |bridgePath (N j) (r j) (fun i => (x i : ℤ) - 1) t|}
  have hB_bound : μ B ≤ ENNReal.ofReal (2 * η) := by
    have hpre : μ B ≤ (P j : Measure (D 1 ℝ))
        {f | ∃ t : I, f t ∉ K} := by
      have hmap : μ B = μ ((fun x : Fin (N j + 1) → ℕ =>
          bridgePath (N j) (r j) fun i => (x i : ℤ) - 1) ⁻¹'
            {f : D 1 ℝ | ∃ t : I, R < |f t|}) := rfl
      rw [hmap]
      have hle_map := Measure.le_map_apply (μ := μ)
        (f := fun x : Fin (N j + 1) → ℕ =>
          bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
        (AEMeasurable.of_discrete)
        {f : D 1 ℝ | ∃ t : I, R < |f t|}
      refine hle_map.trans (measure_mono ?_)
      intro f hf
      rcases hf with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      intro hmemK
      have hleR := hKR (f t) hmemK
      linarith
    exact hpre.trans hKj.le
  have hA2 : μ {x | 8 * (2 * (R + 1)) ^ 2 <
      ∑ i : Fin n, (((x i.castSucc : ℝ) - 1) / rj) ^ 2} ≤ ENNReal.ofReal (κ / 2) := by
    have hfirst := first_energy_measure_le (n := n) (r := rj) (hexch j) hc_bound
      (a := R + 1) (R := R) (by linarith) (by linarith)
    have hfirst' : ENNReal.ofReal c * μ {x | 8 * (2 * (R + 1)) ^ 2 <
        ∑ i : Fin n, (((x i.castSucc : ℝ) - 1) / rj) ^ 2} ≤ ENNReal.ofReal (c * κ / 2) := by
      refine hfirst.trans (hB_bound.trans ?_)
      refine (ENNReal.ofReal_le_ofReal ?_)
      have hmin := min_le_left c 1
      dsimp [η]
      nlinarith
    have hmul : ENNReal.ofReal (c * κ / 2) =
        ENNReal.ofReal c * ENNReal.ofReal (κ / 2) := by
      rw [← ENNReal.ofReal_mul hcpos.le]
      congr 1
      ring
    rw [hmul] at hfirst'
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hcpos).ne'
      ENNReal.ofReal_ne_top).mp hfirst'
  have hA3 : μ {x | (R + 2) ^ 2 <
      (((x (Fin.last n) : ℝ) - 1) / rj) ^ 2} ≤ ENNReal.ofReal (κ / 2) := by
    have hlast := last_energy_measure_le (n := n) (r := rj) (hr j) (hsum j)
      (R := R) (B := R + 2) hRpos (by linarith) hrj
    refine hlast.trans (hB_bound.trans ?_)
    refine (ENNReal.ofReal_le_ofReal ?_)
    have hmin := min_le_right c 1
    dsimp [η]
    nlinarith
  have hsub : {x : Fin (N j + 1) → ℕ | C < ∑ i, (((x i : ℝ) - 1) / r j) ^ 2} ⊆
      {x | 8 * (2 * (R + 1)) ^ 2 < ∑ i : Fin n, (((x i.castSucc : ℝ) - 1) / rj) ^ 2} ∪
      {x | (R + 2) ^ 2 < (((x (Fin.last n) : ℝ) - 1) / rj) ^ 2} := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hsplit' : (∑ i : Fin (N j + 1), (((x i : ℝ) - 1) / r j) ^ 2) =
        (∑ i : Fin n, (((x i.castSucc : ℝ) - 1) / rj) ^ 2) +
          (((x (Fin.last n) : ℝ) - 1) / rj) ^ 2 := by
      dsimp [n, rj]
      exact sum_energy_succ (r := r j) x
    have hle : (∑ i : Fin (N j + 1), (((x i : ℝ) - 1) / r j) ^ 2) ≤ C := by
      rw [hsplit']
      dsimp [C]
      linarith
    exact not_lt_of_ge hle hx
  calc
    μ {x : Fin (N j + 1) → ℕ | C < ∑ i, (((x i : ℝ) - 1) / r j) ^ 2}
        ≤ μ ({x | 8 * (2 * (R + 1)) ^ 2 <
              ∑ i : Fin n, (((x i.castSucc : ℝ) - 1) / rj) ^ 2} ∪
            {x | (R + 2) ^ 2 < (((x (Fin.last n) : ℝ) - 1) / rj) ^ 2}) :=
          measure_mono hsub
    _ ≤ μ {x | 8 * (2 * (R + 1)) ^ 2 <
            ∑ i : Fin n, (((x i.castSucc : ℝ) - 1) / rj) ^ 2} +
          μ {x | (R + 2) ^ 2 < (((x (Fin.last n) : ℝ) - 1) / rj) ^ 2} :=
          measure_union_le _ _
    _ ≤ ENNReal.ofReal (κ / 2) + ENNReal.ofReal (κ / 2) := add_le_add hA2 hA3
    _ = ENNReal.ofReal κ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end LevyMaps
