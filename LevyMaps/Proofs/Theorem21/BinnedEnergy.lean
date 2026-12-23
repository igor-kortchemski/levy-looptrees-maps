module

public import LevyMaps.Proofs.Levy.PermutedPath
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# The energy of a permuted row in bins
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod
open scoped unitInterval NNReal ENNReal Classical

private lemma uniformOn_perm_le_ofReal' {m : ℕ} (P : Equiv.Perm (Fin m) → Prop) [DecidablePred P]
    {B : ℝ}
    (h : (∑ p, if P p then (1 : ℝ) else 0) ≤ (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * B) :
    (uniformOn (univ : Set (Equiv.Perm (Fin m)))) {p | P p} ≤ ENNReal.ofReal B := by
  classical
  let s : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter P
  have hset : {p | P p} = (s : Set (Equiv.Perm (Fin m))) := by
    ext p
    simp [s]
  have hcardreal : (s.card : ℝ) = ∑ p, if P p then (1 : ℝ) else 0 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    simp
  rw [hset, uniformOn_univ, Measure.count_apply_finset' (s := s) (by trivial)]
  have hNpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin m)) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin m)⟩
  have hrat : (s.card : ℝ) / (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≤ B := by
    rw [div_le_iff₀ hNpos]
    simpa [hcardreal, mul_comm] using h
  calc
    (s.card : ENNReal) / (Fintype.card (Equiv.Perm (Fin m)) : ENNReal) =
        ENNReal.ofReal ((s.card : ℝ) / (Fintype.card (Equiv.Perm (Fin m)) : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hrat

private lemma sum_indicator_lt_le {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) {t : ℝ} (ht : 0 < t) :
    (∑ a, if t < f a then (1 : ℝ) else 0) ≤ (∑ a, f a) / t := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum (fun a _ => ?_)
  by_cases h : t < f a
  · have h1 : (1 : ℝ) ≤ f a / t := (one_le_div ht).2 h.le
    simpa [h, div_eq_mul_inv] using h1
  · have h0 : 0 ≤ f a * t⁻¹ := mul_nonneg (hf a) (inv_nonneg.mpr ht.le)
    simpa [h] using h0

private def binLo (n b : ℕ) (j : Fin b) : ℕ :=
  ⌊(n : ℝ) * ((j : ℝ) / b)⌋₊

private def binHi (n b : ℕ) (j : Fin b) : ℕ :=
  ⌊(n : ℝ) * (((j : ℝ) + 1) / b)⌋₊

private def binSet (n b : ℕ) (j : Fin b) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i : Fin (n + 1) =>
    binLo n b j ≤ (i : ℕ) ∧ (i : ℕ) < binHi n b j)

private lemma binLo_le_binHi {n b : ℕ} (hb : 0 < b) (j : Fin b) : binLo n b j ≤ binHi n b j := by
  apply Nat.floor_mono
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ b)
  have : (0 : ℝ) ≤ (j : ℝ) := by positivity
  linarith

private lemma binHi_le_n {n b : ℕ} (hb : 0 < b) (j : Fin b) : binHi n b j ≤ n := by
  have hble : (0 : ℝ) < b := by exact_mod_cast hb
  have hj : (j : ℝ) + 1 ≤ b := by
    have : (j : ℕ) + 1 ≤ b := j.isLt
    exact_mod_cast this
  have hdiv : ((j : ℝ) + 1) / b ≤ 1 := (div_le_one hble).mpr hj
  have hmul : (n : ℝ) * (((j : ℝ) + 1) / b) ≤ n := by
    simpa using mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg n)
  have hfloor : ⌊(n : ℝ) * (((j : ℝ) + 1) / b)⌋₊ ≤ n :=
    Nat.floor_le_of_le hmul
  simpa [binHi] using hfloor

private lemma binHi_eq_binLo_succ {n b : ℕ} (j : Fin b) (hj : (j : ℕ) + 1 < b) :
    binHi n b j = binLo n b ⟨(j : ℕ) + 1, hj⟩ := by
  simp [binHi, binLo]

private lemma binHi_last {n b : ℕ} (hb : 0 < b) :
    binHi n b ⟨b - 1, by omega⟩ = n := by
  have hbne : b ≠ 0 := by omega
  have hval : ((⟨b - 1, by omega⟩ : Fin b) : ℝ) + 1 = (b : ℝ) := by
    have hb1 : 1 ≤ b := hb
    have : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by
      rw [Nat.cast_sub hb1]
      norm_num
    exact this
  simp [binHi, hval, hbne]

private lemma mem_binSet_iff {n b : ℕ} (j : Fin b) (i : Fin (n + 1)) :
    i ∈ binSet n b j ↔ binLo n b j ≤ (i : ℕ) ∧ (i : ℕ) < binHi n b j := by
  simp [binSet]

private lemma binSet_disjoint {n b : ℕ} {j k : Fin b} (hjk : j ≠ k) :
    Disjoint (binSet n b j) (binSet n b k) := by
  classical
  rw [Finset.disjoint_left]
  intro i hij hik
  rw [mem_binSet_iff] at hij hik
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · have hle : binHi n b j ≤ binLo n b k := by
      have hkj : (j : ℕ) + 1 ≤ (k : ℕ) := hlt
      have hfrac : (((j : ℝ) + 1) / b) ≤ ((k : ℝ) / b) := by
        apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ b)
        have : (j : ℕ) + 1 ≤ (k : ℕ) := hkj
        exact_mod_cast this
      have hfloor := Nat.floor_mono (mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg n))
      simpa [binHi, binLo] using hfloor
    omega
  · have hle : binHi n b k ≤ binLo n b j := by
      have hkj : (k : ℕ) + 1 ≤ (j : ℕ) := hgt
      have hfrac : (((k : ℝ) + 1) / b) ≤ ((j : ℝ) / b) := by
        apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ b)
        exact_mod_cast hkj
      have hfloor := Nat.floor_mono (mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg n))
      simpa [binHi, binLo] using hfloor
    omega

private lemma exists_binSet_of_lt {n b : ℕ} (hb : 0 < b) (i : Fin (n + 1)) (hi : (i : ℕ) < n) :
    ∃ j : Fin b, i ∈ binSet n b j := by
  classical
  let S : Finset (Fin b) := Finset.univ.filter (fun j => (i : ℕ) < binHi n b j)
  have hlast : (⟨b - 1, by omega⟩ : Fin b) ∈ S := by
    simp [S, binHi_last hb, hi]
  have hne : S.Nonempty := ⟨_, hlast⟩
  let j : Fin b := S.min' hne
  have hjS : (i : ℕ) < binHi n b j := by
    have := Finset.min'_mem S hne
    simpa [S] using this
  have hL : binLo n b j ≤ (i : ℕ) := by
    by_cases hj0 : (j : ℕ) = 0
    · have : binLo n b j = 0 := by simp [binLo, hj0]
      omega
    · let j' : Fin b := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
      have hnotS : ¬ ((i : ℕ) < binHi n b j') := by
        intro hlt
        have hj'S : j' ∈ S := by simp [S, hlt]
        have hle : j ≤ j' := Finset.min'_le S j' hj'S
        have hv : (j : ℕ) ≤ (j' : ℕ) := hle
        simp [j'] at hv
        omega
      have hhi : binHi n b j' ≤ (i : ℕ) := by omega
      have hidx : (⟨(j' : ℕ) + 1, by have := j.isLt; simp [j']; omega⟩ : Fin b) = j := by
        apply Fin.ext
        simp [j']
        omega
      have hEq := binHi_eq_binLo_succ (n := n) (b := b) j' (by have := j.isLt; simp [j']; omega)
      rw [hidx] at hEq
      omega
  exact ⟨j, (mem_binSet_iff j i).mpr ⟨hL, hjS⟩⟩

private lemma exists_unique_binSet_of_lt {n b : ℕ} (hb : 0 < b) (i : Fin (n + 1))
    (hi : (i : ℕ) < n) : ∃! j : Fin b, i ∈ binSet n b j := by
  obtain ⟨j, hj⟩ := exists_binSet_of_lt hb i hi
  refine ⟨j, hj, ?_⟩
  intro k hk
  by_contra hne
  have hdisj := binSet_disjoint (n := n) (b := b) hne
  rw [Finset.disjoint_left] at hdisj
  exact hdisj hk hj

private lemma sum_binSet_eq_sum_filter {n b : ℕ} (hb : 0 < b) (f : Fin (n + 1) → ℝ) :
    (∑ j : Fin b, ∑ i ∈ binSet n b j, f i) =
      ∑ i : Fin (n + 1), if (i : ℕ) < n then f i else 0 := by
  classical
  calc
    (∑ j : Fin b, ∑ i ∈ binSet n b j, f i) =
        ∑ j : Fin b, ∑ i : Fin (n + 1), if i ∈ binSet n b j then f i else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter (s := Finset.univ) (p := fun i => i ∈ binSet n b j)]
      congr 1
      ext i
      simp
    _ = ∑ i : Fin (n + 1), ∑ j : Fin b, if i ∈ binSet n b j then f i else 0 :=
      Finset.sum_comm
    _ = ∑ i : Fin (n + 1), if (i : ℕ) < n then f i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : (i : ℕ) < n
      · simp only [hi, ↓reduceIte]
        obtain ⟨j0, hj0, huniq⟩ := exists_unique_binSet_of_lt hb i hi
        rw [Finset.sum_eq_single j0]
        · simp [hj0]
        · intro j _ hjne
          have hji : i ∉ binSet n b j := by
            intro hmem
            exact hjne (huniq j hmem)
          simp [hji]
        · intro hjnot
          exact False.elim (hjnot (Finset.mem_univ j0))
      · simp only [hi, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro j _
        have hji : i ∉ binSet n b j := by
          intro hmem
          rw [mem_binSet_iff] at hmem
          have hlt := binHi_le_n (n := n) hb j
          omega
        simp [hji]

private lemma sum_binSet_card {n b : ℕ} (hb : 0 < b) :
    (∑ j : Fin b, (binSet n b j).card) = n := by
  classical
  let f : Fin (n + 1) → ℝ := fun _ => 1
  have h := sum_binSet_eq_sum_filter (n := n) (b := b) hb f
  have hleft : (∑ j : Fin b, ∑ i ∈ binSet n b j, f i) =
      ((∑ j : Fin b, (binSet n b j).card : ℕ) : ℝ) := by
    simp only [f, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  have hright : (∑ i : Fin (n + 1), if (i : ℕ) < n then f i else 0) = (n : ℝ) := by
    rw [← Finset.sum_filter (s := Finset.univ) (p := fun i : Fin (n + 1) => (i : ℕ) < n)]
    simp only [f, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilter : (Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < n)) =
        Finset.Iio (⟨n, by omega⟩ : Fin (n + 1)) := by
      ext i
      simp [Fin.lt_def]
    rw [hfilter, Fin.card_Iio]
  rw [hleft, hright] at h
  exact_mod_cast h

private lemma card_binSet {n b : ℕ} (hb : 0 < b) (j : Fin b) :
    (binSet n b j).card = binHi n b j - binLo n b j := by
  classical
  have hU := binHi_le_n (n := n) hb j
  have hL := binLo_le_binHi (n := n) hb j
  have hbij : (binSet n b j).card = (Finset.Ico (binLo n b j) (binHi n b j)).card := by
    refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
    · intro i hi
      rw [mem_binSet_iff] at hi
      exact Finset.mem_Ico.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      rw [mem_binSet_iff]
      exact hk
  rw [hbij, Nat.card_Ico]

private lemma card_binSet_le {n b : ℕ} (hb : 0 < b) (j : Fin b) :
    ((binSet n b j).card : ℝ) ≤ (n : ℝ) / b + 1 := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  rw [card_binSet hb]
  have hL := binLo_le_binHi (n := n) hb j
  have hU : (binHi n b j : ℝ) ≤ (n : ℝ) * (((j : ℝ) + 1) / b) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (by positivity))
  have hLlt : (n : ℝ) * ((j : ℝ) / b) < (binLo n b j : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiff : ((binHi n b j - binLo n b j : ℕ) : ℝ) =
      (binHi n b j : ℝ) - (binLo n b j : ℝ) := by
    rw [Nat.cast_sub hL]
  rw [hdiff]
  have hx : (n : ℝ) * (((j : ℝ) + 1) / b) = (n : ℝ) * ((j : ℝ) / b) + (n : ℝ) / b := by
    ring
  linarith

private lemma card_binSet_le_two_mul {n b : ℕ} (hb : 0 < b) (hbn : b ≤ n) (j : Fin b) :
    ((binSet n b j).card : ℝ) ≤ 2 * (n : ℝ) / b := by
  have h1 := card_binSet_le (n := n) (b := b) hb j
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hge : (1 : ℝ) ≤ (n : ℝ) / b := by
    rw [one_le_div hbpos]
    exact_mod_cast hbn
  have hsum : (n : ℝ) / b + 1 ≤ 2 * ((n : ℝ) / b) := by linarith
  calc
    ((binSet n b j).card : ℝ) ≤ (n : ℝ) / b + 1 := h1
    _ ≤ 2 * ((n : ℝ) / b) := hsum
    _ = 2 * (n : ℝ) / b := by ring

private lemma sum_binSet_card_sq_le {n b : ℕ} (hb : 0 < b) (hbn : b ≤ n) :
    (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2) ≤ 2 * (n : ℝ) ^ 2 / b := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  calc
    (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2) ≤
        ∑ j : Fin b, (2 * (n : ℝ) / b) * ((binSet n b j).card : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have hcard := card_binSet_le_two_mul (n := n) (b := b) hb hbn j
      have hnon : (0 : ℝ) ≤ ((binSet n b j).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    _ = (2 * (n : ℝ) / b) * (∑ j : Fin b, ((binSet n b j).card : ℝ)) := by
      rw [Finset.mul_sum]
    _ = (2 * (n : ℝ) / b) * (n : ℝ) := by
      congr 1
      exact_mod_cast sum_binSet_card (n := n) (b := b) hb
    _ = 2 * (n : ℝ) ^ 2 / b := by ring

private lemma sum_binSet_card_cube_le {n b : ℕ} (hb : 0 < b) (hbn : b ≤ n) :
    (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 3) ≤ 4 * (n : ℝ) ^ 3 / b ^ 2 := by
  calc
    (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 3) ≤
        ∑ j : Fin b, (2 * (n : ℝ) / b) * ((binSet n b j).card : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have hcard := card_binSet_le_two_mul (n := n) (b := b) hb hbn j
      have hnon : (0 : ℝ) ≤ ((binSet n b j).card : ℝ) := Nat.cast_nonneg _
      have hsq : (0 : ℝ) ≤ ((binSet n b j).card : ℝ) ^ 2 := sq_nonneg _
      calc
        ((binSet n b j).card : ℝ) ^ 3 =
            ((binSet n b j).card : ℝ) * ((binSet n b j).card : ℝ) ^ 2 := by ring
        _ ≤ (2 * (n : ℝ) / b) * ((binSet n b j).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard hsq
    _ = (2 * (n : ℝ) / b) * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
    _ ≤ (2 * (n : ℝ) / b) * (2 * (n : ℝ) ^ 2 / b) := by
      apply mul_le_mul_of_nonneg_left (sum_binSet_card_sq_le hb hbn) (by positivity)
    _ = 4 * (n : ℝ) ^ 3 / b ^ 2 := by ring

private lemma sum_binSet_card_fourth_le {n b : ℕ} (hb : 0 < b) (hbn : b ≤ n) :
    (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 4) ≤ 8 * (n : ℝ) ^ 4 / b ^ 3 := by
  calc
    (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 4) ≤
        ∑ j : Fin b, (2 * (n : ℝ) / b) ^ 2 * ((binSet n b j).card : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have hcard := card_binSet_le_two_mul (n := n) (b := b) hb hbn j
      have hnon : (0 : ℝ) ≤ ((binSet n b j).card : ℝ) := Nat.cast_nonneg _
      have hsq : (0 : ℝ) ≤ ((binSet n b j).card : ℝ) ^ 2 := sq_nonneg _
      have hsqle : ((binSet n b j).card : ℝ) ^ 2 ≤ (2 * (n : ℝ) / b) ^ 2 := by
        nlinarith [hnon, hcard]
      calc
        ((binSet n b j).card : ℝ) ^ 4 =
            ((binSet n b j).card : ℝ) ^ 2 * ((binSet n b j).card : ℝ) ^ 2 := by ring
        _ ≤ (2 * (n : ℝ) / b) ^ 2 * ((binSet n b j).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hsqle hsq
    _ = (2 * (n : ℝ) / b) ^ 2 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
    _ ≤ (2 * (n : ℝ) / b) ^ 2 * (2 * (n : ℝ) ^ 2 / b) := by
      apply mul_le_mul_of_nonneg_left (sum_binSet_card_sq_le hb hbn) (by positivity)
    _ = 8 * (n : ℝ) ^ 4 / b ^ 3 := by ring

private def precompEquiv {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Equiv.Perm (Fin m)) where
  toFun p := τ.trans p
  invFun p := τ.symm.trans p
  left_inv p := by
    apply Equiv.ext
    intro x
    simp [Equiv.trans_apply]
  right_inv p := by
    apply Equiv.ext
    intro x
    simp [Equiv.trans_apply]

private def postcompEquiv {m r : ℕ} (p : Equiv.Perm (Fin m)) :
    (Fin r → Fin m) ≃ (Fin r → Fin m) where
  toFun f := fun t => p (f t)
  invFun f := fun t => p.symm (f t)
  left_inv f := by
    funext t
    simp
  right_inv f := by
    funext t
    simp

private def injTuples (m r : ℕ) : Finset (Fin r → Fin m) :=
  Finset.univ.filter (fun f : Fin r → Fin m => Function.Injective f)

private lemma sum_perm_inj_const {m r : ℕ} (g : (Fin r → Fin m) → ℝ)
    {a b : Fin r → Fin m} (ha : Function.Injective a) (hb : Function.Injective b) :
    (∑ p : Equiv.Perm (Fin m), g (fun t => p (a t))) =
      ∑ p : Equiv.Perm (Fin m), g (fun t => p (b t)) := by
  obtain ⟨sigma, hsigma⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  apply Fintype.sum_equiv (precompEquiv sigma.symm)
  intro p
  have hs : ∀ t, sigma.symm (b t) = a t := by
    intro t
    rw [← hsigma t, Equiv.symm_apply_apply]
  change g (fun t => p (a t)) = g (fun t => p (sigma.symm (b t)))
  simp only [hs]

private lemma sum_perm_inj_eq {m r : ℕ} (g : (Fin r → Fin m) → ℝ)
    (a : Fin r → Fin m) (ha : Function.Injective a)
    (hcard : 0 < (injTuples m r).card) :
    (∑ p : Equiv.Perm (Fin m), g (fun t => p (a t))) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        (∑ f : Fin r → Fin m, if Function.Injective f then g f else 0) /
          ((injTuples m r).card : ℝ) := by
  classical
  let J := injTuples m r
  let C : ℝ := ∑ p : Equiv.Perm (Fin m), g (fun t => p (a t))
  have h1 : (∑ b ∈ J, ∑ p : Equiv.Perm (Fin m), g (fun t => p (b t))) =
      (J.card : ℝ) * C := by
    calc
      (∑ b ∈ J, ∑ p : Equiv.Perm (Fin m), g (fun t => p (b t))) =
          ∑ _b ∈ J, C := by
        apply Finset.sum_congr rfl
        intro b hb
        have hbinj : Function.Injective b := (Finset.mem_filter.mp hb).2
        exact (sum_perm_inj_const (a := a) (b := b) g ha hbinj).symm
      _ = (J.card : ℝ) * C := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have h2 : (∑ b ∈ J, ∑ p : Equiv.Perm (Fin m), g (fun t => p (b t))) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        (∑ f : Fin r → Fin m, if Function.Injective f then g f else 0) := by
    rw [Finset.sum_comm]
    calc
      (∑ p : Equiv.Perm (Fin m), ∑ b ∈ J, g (fun t => p (b t))) =
          ∑ p : Equiv.Perm (Fin m), ∑ b : Fin r → Fin m,
            if Function.Injective b then g (fun t => p (b t)) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.sum_filter]
        rfl
      _ = ∑ p : Equiv.Perm (Fin m), ∑ f : Fin r → Fin m,
            if Function.Injective f then g f else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        apply Fintype.sum_equiv (postcompEquiv p)
        intro b
        have hcomp : Function.Injective (fun t => p (b t)) ↔ Function.Injective b :=
          Function.Injective.of_comp_iff p.injective b
        simp [postcompEquiv, hcomp]
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
          (∑ f : Fin r → Fin m, if Function.Injective f then g f else 0) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hcardpos : (0 : ℝ) < (J.card : ℝ) := by exact_mod_cast hcard
  have hEq : (J.card : ℝ) * C =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        (∑ f : Fin r → Fin m, if Function.Injective f then g f else 0) := by
    rw [← h1, h2]
  have hfinal : C = ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
      (∑ f : Fin r → Fin m, if Function.Injective f then g f else 0)) / (J.card : ℝ) := by
    rw [eq_div_iff hcardpos.ne']
    simpa [mul_comm] using hEq
  simpa [C, J] using hfinal

private lemma card_injTuples {m r : ℕ} :
    (injTuples m r).card = m.descFactorial r := by
  classical
  let e : {f : Fin r → Fin m // Function.Injective f} ≃ (Fin r ↪ Fin m) :=
    { toFun := fun f => ⟨f.1, f.2⟩
      invFun := fun f => ⟨f, f.injective⟩
      left_inv := fun f => rfl
      right_inv := fun f => rfl }
  have h1 : Fintype.card {f : Fin r → Fin m // Function.Injective f} = (injTuples m r).card := by
    simpa [injTuples] using
      (Fintype.card_subtype (fun f : Fin r → Fin m => Function.Injective f))
  rw [← h1, Fintype.card_congr e, Fintype.card_embedding_eq]
  simp

private lemma card_injTuples_two {m : ℕ} : (injTuples m 2).card = m * (m - 1) := by
  rw [card_injTuples]
  norm_num [Nat.descFactorial_succ]
  ac_rfl

private lemma card_injTuples_three {m : ℕ} :
    (injTuples m 3).card = m * (m - 1) * (m - 2) := by
  rw [card_injTuples]
  norm_num [Nat.descFactorial_succ]
  ac_rfl

private lemma card_injTuples_four {m : ℕ} :
    (injTuples m 4).card = m * (m - 1) * (m - 2) * (m - 3) := by
  rw [card_injTuples]
  norm_num [Nat.descFactorial_succ]
  ac_rfl

private lemma sum_fun_fin_succ {m k : ℕ} (F : (Fin (k + 1) → Fin m) → ℝ) :
    (∑ f : Fin (k + 1) → Fin m, F f) =
      ∑ a : Fin m, ∑ tail : Fin k → Fin m, F (Fin.cons a tail) := by
  let e := Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)
  calc
    (∑ f : Fin (k + 1) → Fin m, F f) =
        ∑ x : Fin m × (Fin k → Fin m), F (e x) :=
      (Equiv.sum_comp e F).symm
    _ = ∑ a : Fin m, ∑ tail : Fin k → Fin m, F (e (a, tail)) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ a : Fin m, ∑ tail : Fin k → Fin m, F (Fin.cons a tail) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro tail _
      congr 1

private lemma sum_fun_fin_two {m : ℕ} (F : (Fin 2 → Fin m) → ℝ) :
    (∑ f : Fin 2 → Fin m, F f) = ∑ a : Fin m, ∑ b : Fin m, F ![a, b] := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin m)).symm F, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1

private lemma sum_fun_fin_three {m : ℕ} (F : (Fin 3 → Fin m) → ℝ) :
    (∑ f : Fin 3 → Fin m, F f) = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, F ![a, b, c] := by
  rw [sum_fun_fin_succ]
  apply Finset.sum_congr rfl
  intro a _
  have h := sum_fun_fin_two (m := m) (fun tail : Fin 2 → Fin m => F (Fin.cons a tail))
  rw [h]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  congr 1

private lemma sum_fun_fin_four {m : ℕ} (F : (Fin 4 → Fin m) → ℝ) :
    (∑ f : Fin 4 → Fin m, F f) =
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, F ![a, b, c, d] := by
  rw [sum_fun_fin_succ]
  apply Finset.sum_congr rfl
  intro a _
  have h := sum_fun_fin_three (m := m) (fun tail : Fin 3 → Fin m => F (Fin.cons a tail))
  rw [h]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  congr 1

private lemma injective_fin_two_iff {m : ℕ} (f : Fin 2 → Fin m) :
    Function.Injective f ↔ f 0 ≠ f 1 := by
  constructor
  · intro h h01
    have := h h01
    simp at this
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> simp_all

private lemma injective_fin_three_iff {m : ℕ} (f : Fin 3 → Fin m) :
    Function.Injective f ↔ f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro h01; have := h h01; simp at this
    · intro h02; have := h h02; simp at this
    · intro h12; have := h h12; simp at this
  · rintro ⟨h01, h02, h12⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all

private lemma injective_fin_four_iff {m : ℕ} (f : Fin 4 → Fin m) :
    Function.Injective f ↔ f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧
      f 1 ≠ f 2 ∧ f 1 ≠ f 3 ∧ f 2 ≠ f 3 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h01; have := h h01; simp at this
    · intro h02; have := h h02; simp at this
    · intro h03; have := h h03; simp at this
    · intro h12; have := h h12; simp at this
    · intro h13; have := h h13; simp at this
    · intro h23; have := h h23; simp at this
  · rintro ⟨h01, h02, h03, h12, h13, h23⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all

private lemma sum_ite_ne_one {m : ℕ} (x : Fin m → ℝ) (a : Fin m) :
    (∑ c : Fin m, if c ≠ a then x c else 0) = (∑ c, x c) - x a := by
  calc
    (∑ c : Fin m, if c ≠ a then x c else 0) =
        ∑ c : Fin m, (x c - if c = a then x c else 0) := by
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : c = a <;> simp [h]
    _ = (∑ c, x c) - ∑ c : Fin m, if c = a then x c else 0 := by
      rw [Finset.sum_sub_distrib]
    _ = (∑ c, x c) - x a := by simp

private lemma sum_ite_ne_two {m : ℕ} (x : Fin m → ℝ) {a b : Fin m} (hab : a ≠ b) :
    (∑ c : Fin m, if c ≠ a ∧ c ≠ b then x c else 0) =
      (∑ c, x c) - x a - x b := by
  let z : Fin m → ℝ := fun c => if c ≠ b then x c else 0
  have h1 : (∑ c : Fin m, if c ≠ a ∧ c ≠ b then x c else 0) =
      ∑ c : Fin m, if c ≠ a then z c else 0 := by
    apply Finset.sum_congr rfl
    intro c _
    by_cases hca : c = a <;> by_cases hcb : c = b <;> simp [z, hca, hcb]
  rw [h1, sum_ite_ne_one z a, sum_ite_ne_one x b]
  have hza : z a = x a := by simp [z, hab]
  rw [hza]
  ring

private lemma sum_ite_ne_swap {m : ℕ} (F : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then F a b else 0) =
      ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then F b a else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a = b <;> simp [h, eq_comm]

private lemma sum_ite_ne_formula {m : ℕ} (F : Fin m → Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then F a b else 0) =
      (∑ a : Fin m, ∑ b : Fin m, F a b) - ∑ a : Fin m, F a a := by
  calc
    (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then F a b else 0) =
        ∑ a : Fin m, ((∑ b : Fin m, F a b) - F a a) := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        (∑ b : Fin m, if a ≠ b then F a b else 0) =
            ∑ b : Fin m, (F a b - if a = b then F a b else 0) := by
          apply Finset.sum_congr rfl
          intro b _
          by_cases h : a = b <;> simp [h]
        _ = (∑ b : Fin m, F a b) - ∑ b : Fin m, if a = b then F a b else 0 := by
          rw [Finset.sum_sub_distrib]
        _ = (∑ b : Fin m, F a b) - F a a := by simp
    _ = (∑ a : Fin m, ∑ b : Fin m, F a b) - ∑ a : Fin m, F a a := by
      rw [Finset.sum_sub_distrib]

private lemma double_sum_mul {m : ℕ} (f g : Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, f a * g b) = (∑ a, f a) * (∑ b, g b) := by
  calc
    (∑ a : Fin m, ∑ b : Fin m, f a * g b) =
        ∑ a : Fin m, f a * (∑ b : Fin m, g b) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
    _ = (∑ a, f a) * (∑ b, g b) := by rw [Finset.sum_mul]

private lemma pairDistinct_formula {m : ℕ} (x : Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a * x b else 0) =
      (∑ a, x a) ^ 2 - ∑ a, x a ^ 2 := by
  rw [sum_ite_ne_formula (fun a b => x a * x b), double_sum_mul]
  simp [pow_two]

private lemma pair_sq_mul {m : ℕ} (x : Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b else 0) =
      (∑ a, x a ^ 2) * (∑ b, x b) - ∑ a, x a ^ 3 := by
  rw [sum_ite_ne_formula (fun a b => x a ^ 2 * x b), double_sum_mul]
  simp [pow_succ]

private lemma pair_cube_mul {m : ℕ} (x : Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 3 * x b else 0) =
      (∑ a, x a ^ 3) * (∑ b, x b) - ∑ a, x a ^ 4 := by
  rw [sum_ite_ne_formula (fun a b => x a ^ 3 * x b), double_sum_mul]
  simp [pow_succ]

private lemma pair_sq_sq {m : ℕ} (x : Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b ^ 2 else 0) =
      (∑ a, x a ^ 2) ^ 2 - ∑ a, x a ^ 4 := by
  rw [sum_ite_ne_formula (fun a b => x a ^ 2 * x b ^ 2), double_sum_mul]
  have hdiag : (∑ a : Fin m, x a ^ 2 * x a ^ 2) = ∑ a : Fin m, x a ^ 4 := by
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hdiag, pow_two]

private lemma inj_sum_prod_two {m : ℕ} (x : Fin m → ℝ) :
    (∑ f : Fin 2 → Fin m, if Function.Injective f then x (f 0) * x (f 1) else 0) =
      (∑ a, x a) ^ 2 - ∑ a, x a ^ 2 := by
  calc
    (∑ f : Fin 2 → Fin m, if Function.Injective f then x (f 0) * x (f 1) else 0) =
        ∑ a : Fin m, ∑ b : Fin m,
          if Function.Injective ![a, b] then x (![a, b] 0) * x (![a, b] 1) else 0 := by
      rw [sum_fun_fin_two]
    _ = ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a * x b else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp
    _ = (∑ a, x a) ^ 2 - ∑ a, x a ^ 2 := pairDistinct_formula x

private lemma inj_sum_sq_pair {m : ℕ} (x : Fin m → ℝ) :
    (∑ f : Fin 2 → Fin m, if Function.Injective f then x (f 0) ^ 2 * x (f 1) ^ 2 else 0) =
      (∑ a, x a ^ 2) ^ 2 - ∑ a, x a ^ 4 := by
  calc
    (∑ f : Fin 2 → Fin m,
        if Function.Injective f then x (f 0) ^ 2 * x (f 1) ^ 2 else 0) =
        ∑ a : Fin m, ∑ b : Fin m,
          if Function.Injective ![a, b] then x (![a, b] 0) ^ 2 * x (![a, b] 1) ^ 2 else 0 := by
      rw [sum_fun_fin_two]
    _ = ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp
    _ = (∑ a, x a ^ 2) ^ 2 - ∑ a, x a ^ 4 := pair_sq_sq x

private lemma inj_sum_cube_pair {m : ℕ} (x : Fin m → ℝ) :
    (∑ f : Fin 2 → Fin m, if Function.Injective f then x (f 0) ^ 3 * x (f 1) else 0) =
      (∑ a, x a ^ 3) * (∑ a, x a) - ∑ a, x a ^ 4 := by
  calc
    (∑ f : Fin 2 → Fin m,
        if Function.Injective f then x (f 0) ^ 3 * x (f 1) else 0) =
        ∑ a : Fin m, ∑ b : Fin m,
          if Function.Injective ![a, b] then x (![a, b] 0) ^ 3 * x (![a, b] 1) else 0 := by
      rw [sum_fun_fin_two]
    _ = ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 3 * x b else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp
    _ = (∑ a, x a ^ 3) * (∑ a, x a) - ∑ a, x a ^ 4 := pair_cube_mul x

private lemma nested_sq_triple_formula {m : ℕ} (x : Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then x a ^ 2 * x b * x c else 0) =
      (∑ a, x a) ^ 2 * (∑ a, x a ^ 2) - 2 * (∑ a, x a) * (∑ a, x a ^ 3) +
        2 * (∑ a, x a ^ 4) - (∑ a, x a ^ 2) ^ 2 := by
  classical
  let s := ∑ a : Fin m, x a
  have hinner : ∀ a b : Fin m,
      (∑ c : Fin m, if a ≠ b ∧ a ≠ c ∧ b ≠ c then x a ^ 2 * x b * x c else 0) =
        if a ≠ b then x a ^ 2 * x b * (s - x a - x b) else 0 := by
    intro a b
    by_cases hab : a = b
    · simp [hab]
    · rw [ite_eq_left hab]
      have hsum := sum_ite_ne_two (x := x) (a := a) (b := b) hab
      calc
        (∑ c : Fin m, if a ≠ b ∧ a ≠ c ∧ b ≠ c then x a ^ 2 * x b * x c else 0) =
            ∑ c : Fin m, x a ^ 2 * x b * (if c ≠ a ∧ c ≠ b then x c else 0) := by
          apply Finset.sum_congr rfl
          intro c _
          by_cases hca : c = a
          · subst c
            simp [hab]
          · by_cases hcb : c = b
            · subst c
              simp [hab, Ne.symm hab]
            · have hac : a ≠ c := Ne.symm hca
              have hbc : b ≠ c := Ne.symm hcb
              have hcond1 : a ≠ b ∧ a ≠ c ∧ b ≠ c := ⟨hab, hac, hbc⟩
              have hcond2 : c ≠ a ∧ c ≠ b := ⟨hca, hcb⟩
              rw [ite_eq_left hcond1, ite_eq_left hcond2]
        _ = x a ^ 2 * x b * (∑ c : Fin m, if c ≠ a ∧ c ≠ b then x c else 0) := by
          rw [Finset.mul_sum]
        _ = x a ^ 2 * x b * (s - x a - x b) := by rw [hsum]
  calc
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then x a ^ 2 * x b * x c else 0) =
        ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b * (s - x a - x b) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact hinner a b
    _ = s * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b else 0) -
          (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 3 * x b else 0) -
          (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b ^ 2 else 0) := by
      calc
        (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b * (s - x a - x b) else 0) =
            ∑ a : Fin m, ∑ b : Fin m,
              (s * (if a ≠ b then x a ^ 2 * x b else 0) -
                (if a ≠ b then x a ^ 3 * x b else 0) -
                (if a ≠ b then x a ^ 2 * x b ^ 2 else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          by_cases hab : a = b <;> simp [hab] <;> ring
        _ = s * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b else 0) -
              (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 3 * x b else 0) -
              (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b ^ 2 else 0) := by
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = s ^ 2 * (∑ a, x a ^ 2) - 2 * s * (∑ a, x a ^ 3) +
          2 * (∑ a, x a ^ 4) - (∑ a, x a ^ 2) ^ 2 := by
      rw [pair_sq_mul x, pair_cube_mul x, pair_sq_sq x]
      simp only [s]
      ring

private lemma inj_sum_sq_triple {m : ℕ} (x : Fin m → ℝ) :
    (∑ f : Fin 3 → Fin m,
        if Function.Injective f then x (f 0) ^ 2 * x (f 1) * x (f 2) else 0) =
      (∑ a, x a) ^ 2 * (∑ a, x a ^ 2) - 2 * (∑ a, x a) * (∑ a, x a ^ 3) +
        2 * (∑ a, x a ^ 4) - (∑ a, x a ^ 2) ^ 2 := by
  calc
    (∑ f : Fin 3 → Fin m,
        if Function.Injective f then x (f 0) ^ 2 * x (f 1) * x (f 2) else 0) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
          if Function.Injective ![a, b, c] then
            x (![a, b, c] 0) ^ 2 * x (![a, b, c] 1) * x (![a, b, c] 2) else 0 := by
      rw [sum_fun_fin_three]
    _ = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
          if a ≠ b ∧ a ≠ c ∧ b ≠ c then x a ^ 2 * x b * x c else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      simp [injective_fin_three_iff]
    _ = _ := nested_sq_triple_formula x

private lemma nested_prod_four_formula {m : ℕ} (x : Fin m → ℝ) :
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
          x a * x b * x c * x d else 0) =
      ((∑ a, x a) ^ 2 - (∑ a, x a ^ 2)) ^ 2 +
        4 * ((∑ a, x a ^ 3) * (∑ a, x a) - ∑ a, x a ^ 4) +
        2 * ((∑ a, x a ^ 2) ^ 2 - ∑ a, x a ^ 4) -
        4 * (∑ a, x a) * ((∑ a, x a ^ 2) * (∑ a, x a) - ∑ a, x a ^ 3) := by
  classical
  let s := ∑ a : Fin m, x a
  let Q := ∑ a : Fin m, x a ^ 2
  have hinner : ∀ a b : Fin m,
      (∑ c : Fin m, ∑ d : Fin m,
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
          x a * x b * x c * x d else 0) =
      if a ≠ b then x a * x b * ((s - x a - x b) ^ 2 - (Q - x a ^ 2 - x b ^ 2)) else 0 := by
    intro a b
    by_cases hab : a = b
    · simp [hab]
    · rw [ite_eq_left hab]
      let z : Fin m → ℝ := fun c => if c ≠ a ∧ c ≠ b then x c else 0
      have hzsum : (∑ c : Fin m, z c) = s - x a - x b := by
        simpa [z, s] using sum_ite_ne_two (x := x) (a := a) (b := b) hab
      have hzsq : (∑ c : Fin m, z c ^ 2) = Q - x a ^ 2 - x b ^ 2 := by
        have hxx : (∑ c : Fin m, if c ≠ a ∧ c ≠ b then x c ^ 2 else 0) =
            (∑ c, x c ^ 2) - x a ^ 2 - x b ^ 2 :=
          sum_ite_ne_two (x := fun c => x c ^ 2) (a := a) (b := b) hab
        calc
          (∑ c : Fin m, z c ^ 2) =
              ∑ c : Fin m, if c ≠ a ∧ c ≠ b then x c ^ 2 else 0 := by
            apply Finset.sum_congr rfl
            intro c _
            by_cases h : c ≠ a ∧ c ≠ b <;> simp [z, h]
          _ = Q - x a ^ 2 - x b ^ 2 := by simpa [Q] using hxx
      have hpoint : ∀ c d : Fin m,
          (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
            x a * x b * x c * x d else 0) =
            x a * x b * (if c ≠ d then z c * z d else 0) := by
        intro c d
        by_cases hc : c ≠ a ∧ c ≠ b
        · by_cases hd : d ≠ a ∧ d ≠ b
          · by_cases hcd : c = d
            · subst d
              simp [hc]
            · have hca : a ≠ c := Ne.symm hc.1
              have hcb : b ≠ c := Ne.symm hc.2
              have hda : a ≠ d := Ne.symm hd.1
              have hdb : b ≠ d := Ne.symm hd.2
              have hcond : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d :=
                ⟨hab, hca, hda, hcb, hdb, hcd⟩
              have hcdne : c ≠ d := hcd
              rw [ite_eq_left hcond, ite_eq_left hcdne]
              simp [z, hc, hd]
              ring
          · have hcond : ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
              intro h
              exact hd ⟨Ne.symm h.2.2.1, Ne.symm h.2.2.2.2.1⟩
            rw [ite_eq_right hcond]
            simp [z, hd]
        · have hcond : ¬ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
            intro h
            exact hc ⟨Ne.symm h.2.1, Ne.symm h.2.2.2.1⟩
          rw [ite_eq_right hcond]
          simp [z, hc]
      calc
        (∑ c : Fin m, ∑ d : Fin m,
            if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
              x a * x b * x c * x d else 0) =
            ∑ c : Fin m, ∑ d : Fin m, x a * x b * (if c ≠ d then z c * z d else 0) := by
          apply Finset.sum_congr rfl
          intro c _
          apply Finset.sum_congr rfl
          intro d _
          exact hpoint c d
        _ = x a * x b * (∑ c : Fin m, ∑ d : Fin m, if c ≠ d then z c * z d else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          rw [Finset.mul_sum]
        _ = x a * x b * ((s - x a - x b) ^ 2 - (Q - x a ^ 2 - x b ^ 2)) := by
          rw [pairDistinct_formula z, hzsum, hzsq]
  calc
    (∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
          x a * x b * x c * x d else 0) =
        ∑ a : Fin m, ∑ b : Fin m,
          if a ≠ b then x a * x b * ((s - x a - x b) ^ 2 - (Q - x a ^ 2 - x b ^ 2)) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      exact hinner a b
    _ = (s ^ 2 - Q) * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a * x b else 0) +
          4 * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 3 * x b else 0) +
          2 * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b ^ 2 else 0) -
          4 * s * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b else 0) := by
      have hterm : ∀ a b : Fin m,
          (if a ≠ b then x a * x b * ((s - x a - x b) ^ 2 - (Q - x a ^ 2 - x b ^ 2)) else 0) =
            (s ^ 2 - Q) * (if a ≠ b then x a * x b else 0) +
              2 * (if a ≠ b then x a ^ 3 * x b else 0) +
              2 * (if a ≠ b then x a * x b ^ 3 else 0) +
              2 * (if a ≠ b then x a ^ 2 * x b ^ 2 else 0) -
              2 * s * (if a ≠ b then x a ^ 2 * x b else 0) -
              2 * s * (if a ≠ b then x a * x b ^ 2 else 0) := by
        intro a b
        by_cases hab : a = b
        · simp [hab]
        · rw [ite_eq_left hab]
          simp only [ite_eq_left hab, one_mul, if_true]
          ring
      calc
        (∑ a : Fin m, ∑ b : Fin m,
            if a ≠ b then x a * x b * ((s - x a - x b) ^ 2 - (Q - x a ^ 2 - x b ^ 2)) else 0) =
            ∑ a : Fin m, ∑ b : Fin m,
              ((s ^ 2 - Q) * (if a ≠ b then x a * x b else 0) +
                2 * (if a ≠ b then x a ^ 3 * x b else 0) +
                2 * (if a ≠ b then x a * x b ^ 3 else 0) +
                2 * (if a ≠ b then x a ^ 2 * x b ^ 2 else 0) -
                2 * s * (if a ≠ b then x a ^ 2 * x b else 0) -
                2 * s * (if a ≠ b then x a * x b ^ 2 else 0)) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          exact hterm a b
        _ = (s ^ 2 - Q) * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a * x b else 0) +
              2 * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 3 * x b else 0) +
              2 * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a * x b ^ 3 else 0) +
              2 * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b ^ 2 else 0) -
              2 * s * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b else 0) -
              2 * s * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a * x b ^ 2 else 0) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (s ^ 2 - Q) * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a * x b else 0) +
              4 * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 3 * x b else 0) +
              2 * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b ^ 2 else 0) -
              4 * s * (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b else 0) := by
          have hcube : (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a * x b ^ 3 else 0) =
              ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 3 * x b else 0 := by
            rw [sum_ite_ne_swap (F := fun a b => x a ^ 3 * x b)]
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            by_cases h : a = b <;> simp [h, mul_comm]
          have hsq : (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a * x b ^ 2 else 0) =
              ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then x a ^ 2 * x b else 0 := by
            rw [sum_ite_ne_swap (F := fun a b => x a ^ 2 * x b)]
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            by_cases h : a = b <;> simp [h, mul_comm]
          rw [hcube, hsq]
          ring
    _ = _ := by
      rw [pairDistinct_formula x, pair_cube_mul x, pair_sq_sq x, pair_sq_mul x]
      simp only [s, Q]
      ring

private lemma inj_sum_prod_four {m : ℕ} (x : Fin m → ℝ) :
    (∑ f : Fin 4 → Fin m,
        if Function.Injective f then x (f 0) * x (f 1) * x (f 2) * x (f 3) else 0) =
      ((∑ a, x a) ^ 2 - (∑ a, x a ^ 2)) ^ 2 +
        4 * ((∑ a, x a ^ 3) * (∑ a, x a) - ∑ a, x a ^ 4) +
        2 * ((∑ a, x a ^ 2) ^ 2 - ∑ a, x a ^ 4) -
        4 * (∑ a, x a) * ((∑ a, x a ^ 2) * (∑ a, x a) - ∑ a, x a ^ 3) := by
  calc
    (∑ f : Fin 4 → Fin m,
        if Function.Injective f then x (f 0) * x (f 1) * x (f 2) * x (f 3) else 0) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
          if Function.Injective ![a, b, c, d] then
            x (![a, b, c, d] 0) * x (![a, b, c, d] 1) *
              x (![a, b, c, d] 2) * x (![a, b, c, d] 3) else 0 := by
      rw [sum_fun_fin_four]
    _ = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
          if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then
            x a * x b * x c * x d else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      simp [injective_fin_four_iff]
    _ = _ := nested_prod_four_formula x

private def momentR (A C : ℝ) : ℝ := A + Real.sqrt C + 1

private def momentBound (A C : ℝ) : ℝ := 24 * (momentR A C) ^ 4

private lemma moment_basic {m : ℕ} {A C : ℝ} (x : Fin m → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) :
    1 ≤ momentR A C ∧ |∑ i, x i| ≤ momentR A C ∧
      (∑ i, x i ^ 2) ≤ (momentR A C) ^ 2 ∧
      |∑ i, x i ^ 3| ≤ (momentR A C) ^ 3 ∧
      (∑ i, x i ^ 4) ≤ (momentR A C) ^ 4 := by
  classical
  let R := momentR A C
  have hQ0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hC0 : 0 ≤ C := hQ0.trans hQ
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hs
  have hsc0 : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
  have hR1 : 1 ≤ R := by dsimp [R, momentR]; linarith
  have hR0 : 0 < R := by linarith
  have hCle : C ≤ R ^ 2 := by
    have hscle : Real.sqrt C ≤ R := by dsimp [R, momentR]; linarith
    have hsq : C = (Real.sqrt C) ^ 2 := (Real.sq_sqrt hC0).symm
    rw [hsq]
    exact pow_le_pow_left₀ hsc0 hscle 2
  have hQle : (∑ i, x i ^ 2) ≤ R ^ 2 := hQ.trans hCle
  have hsR : |∑ i, x i| ≤ R := hs.trans (by dsimp [R, momentR]; linarith)
  have hxi : ∀ i, |x i| ≤ R := by
    intro i
    have hsingle : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hxiQ : |x i| ≤ Real.sqrt (∑ j, x j ^ 2) := Real.abs_le_sqrt hsingle
    have hQroot : Real.sqrt (∑ j, x j ^ 2) ≤ Real.sqrt C := Real.sqrt_le_sqrt hQ
    have hCroot : Real.sqrt C ≤ R := by dsimp [R, momentR]; linarith
    linarith
  have h3 : |∑ i, x i ^ 3| ≤ R ^ 3 := by
    calc
      |∑ i, x i ^ 3| ≤ ∑ i, |x i ^ 3| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |x i| ^ 3 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_pow]
      _ ≤ ∑ i, R * x i ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hx2 : 0 ≤ x i ^ 2 := sq_nonneg _
        calc
          |x i| ^ 3 = |x i| * |x i| ^ 2 := by ring
          _ = |x i| * x i ^ 2 := by rw [sq_abs]
          _ ≤ R * x i ^ 2 := mul_le_mul_of_nonneg_right (hxi i) hx2
      _ = R * (∑ i, x i ^ 2) := by rw [Finset.mul_sum]
      _ ≤ R * R ^ 2 := mul_le_mul_of_nonneg_left hQle hR0.le
      _ = R ^ 3 := by ring
  have h4 : (∑ i, x i ^ 4) ≤ R ^ 4 := by
    calc
      (∑ i, x i ^ 4) = ∑ i, x i ^ 2 * x i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i, R ^ 2 * x i ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hsingle : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
        have hx2le : x i ^ 2 ≤ R ^ 2 := hsingle.trans hQle
        exact mul_le_mul_of_nonneg_right hx2le (sq_nonneg _)
      _ = R ^ 2 * (∑ i, x i ^ 2) := by rw [Finset.mul_sum]
      _ ≤ R ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hQle (sq_nonneg R)
      _ = R ^ 4 := by ring
  exact ⟨hR1, hsR, hQle, h3, h4⟩

private lemma abs_inj_sum_prod_two_le {m : ℕ} {A C : ℝ} (x : Fin m → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) :
    |(∑ f : Fin 2 → Fin m,
        if Function.Injective f then x (f 0) * x (f 1) else 0)| ≤ momentBound A C := by
  obtain ⟨hR1, hsR, hQle, -, -⟩ := moment_basic x hQ hs
  rw [inj_sum_prod_two]
  let s := ∑ a : Fin m, x a
  let Q := ∑ a : Fin m, x a ^ 2
  have htri : |s ^ 2 - Q| ≤ |s ^ 2| + |Q| := abs_sub _ _
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hs2 : |s ^ 2| = |s| ^ 2 := by rw [abs_pow]
  have hslow : |s| ≤ momentR A C := hsR
  have hQlow : Q ≤ (momentR A C) ^ 2 := hQle
  have hbound : |s ^ 2 - Q| ≤ 4 * (momentR A C) ^ 4 := by
    have h1 : |s ^ 2| ≤ (momentR A C) ^ 2 := by
      rw [hs2]
      exact pow_le_pow_left₀ (abs_nonneg _) hslow 2
    have hRpow : (momentR A C) ^ 2 ≤ (momentR A C) ^ 4 :=
      pow_le_pow_right₀ hR1 (by norm_num)
    have hQabs : |Q| = Q := abs_of_nonneg hQ0
    rw [hQabs] at htri
    nlinarith [htri, h1, hQlow, hRpow]
  calc
    |s ^ 2 - Q| ≤ 4 * (momentR A C) ^ 4 := hbound
    _ ≤ momentBound A C := by
      dsimp [momentBound]
      nlinarith [pow_nonneg (show 0 ≤ momentR A C by linarith) 4]

private lemma abs_four_terms (a b c d : ℝ) :
    |a + b + c - d| ≤ |a| + |b| + |c| + |d| := by
  have h1 := abs_add_le (a + b + c) (-d)
  have h1' : |a + b + c - d| ≤ |a + b + c| + |d| := by
    simpa [sub_eq_add_neg, abs_neg] using h1
  have h2 := abs_add_le (a + b) c
  have h3 := abs_add_le a b
  linarith

private lemma abs_sq_sub_le {s Q R : ℝ} (hs : |s| ≤ R) (hQ0 : 0 ≤ Q) (hQ : Q ≤ R ^ 2) :
    |s ^ 2 - Q| ≤ 2 * R ^ 2 := by
  have h1 : |s ^ 2| ≤ R ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have htri : |s ^ 2 - Q| ≤ |s ^ 2| + |Q| := abs_sub _ _
  rw [abs_of_nonneg hQ0] at htri
  linarith

private lemma abs_inj_sum_sq_pair_le {m : ℕ} {A C : ℝ} (x : Fin m → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) :
    |(∑ f : Fin 2 → Fin m,
        if Function.Injective f then x (f 0) ^ 2 * x (f 1) ^ 2 else 0)| ≤ momentBound A C := by
  obtain ⟨hR1, -, hQle, -, h4⟩ := moment_basic x hQ hs
  rw [inj_sum_sq_pair]
  let Q := ∑ a : Fin m, x a ^ 2
  let F := ∑ a : Fin m, x a ^ 4
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hF0 : 0 ≤ F := Finset.sum_nonneg (fun i _ => by positivity)
  have hQ2 : Q ^ 2 ≤ (momentR A C) ^ 4 := by
    calc Q ^ 2 ≤ ((momentR A C) ^ 2) ^ 2 := pow_le_pow_left₀ hQ0 hQle 2
      _ = (momentR A C) ^ 4 := by ring
  have htri : |Q ^ 2 - F| ≤ |Q ^ 2| + |F| := abs_sub _ _
  rw [abs_of_nonneg (sq_nonneg Q), abs_of_nonneg hF0] at htri
  have hb : |Q ^ 2 - F| ≤ 8 * (momentR A C) ^ 4 := by
    have hFle : F ≤ (momentR A C) ^ 4 := h4
    have hR0 : 0 ≤ (momentR A C) ^ 4 := pow_nonneg (by linarith) 4
    nlinarith [htri, hQ2, hFle, hR0]
  have hfinal : 8 * (momentR A C) ^ 4 ≤ momentBound A C := by
    dsimp [momentBound]
    have hR0 : 0 ≤ (momentR A C) ^ 4 := pow_nonneg (by linarith) 4
    nlinarith
  exact hb.trans hfinal

private lemma abs_inj_sum_cube_pair_le {m : ℕ} {A C : ℝ} (x : Fin m → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) :
    |(∑ f : Fin 2 → Fin m,
        if Function.Injective f then x (f 0) ^ 3 * x (f 1) else 0)| ≤ momentBound A C := by
  obtain ⟨hR1, hsR, hQle, h3, h4⟩ := moment_basic x hQ hs
  rw [inj_sum_cube_pair]
  let s := ∑ a : Fin m, x a
  let R3 := ∑ a : Fin m, x a ^ 3
  let F := ∑ a : Fin m, x a ^ 4
  have hF0 : 0 ≤ F := Finset.sum_nonneg (fun i _ => by positivity)
  have htri : |R3 * s - F| ≤ |R3| * |s| + |F| := by
    have := abs_sub (R3 * s) F
    simpa [abs_mul] using this
  rw [abs_of_nonneg hF0] at htri
  have hR0 : 0 ≤ momentR A C := by linarith [hR1]
  have hprod : |R3| * |s| ≤ (momentR A C) ^ 3 * momentR A C :=
    mul_le_mul h3 hsR (abs_nonneg s) (pow_nonneg hR0 3)
  have hb : |R3 * s - F| ≤ 8 * (momentR A C) ^ 4 := by
    have hR0 : 0 ≤ (momentR A C) ^ 4 := pow_nonneg (by linarith) 4
    nlinarith [htri, hprod, h4, hR0]
  have hfinal : 8 * (momentR A C) ^ 4 ≤ momentBound A C := by
    dsimp [momentBound]
    have hR0 : 0 ≤ (momentR A C) ^ 4 := pow_nonneg (by linarith) 4
    nlinarith
  calc
    |R3 * s - F| ≤ 8 * (momentR A C) ^ 4 := hb
    _ ≤ momentBound A C := hfinal

private lemma abs_inj_sum_sq_triple_le {m : ℕ} {A C : ℝ} (x : Fin m → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) :
    |(∑ f : Fin 3 → Fin m,
        if Function.Injective f then x (f 0) ^ 2 * x (f 1) * x (f 2) else 0)| ≤ momentBound A C := by
  obtain ⟨hR1, hsR, hQle, h3, h4⟩ := moment_basic x hQ hs
  rw [inj_sum_sq_triple]
  let s := ∑ a : Fin m, x a
  let Q := ∑ a : Fin m, x a ^ 2
  let R3 := ∑ a : Fin m, x a ^ 3
  let F := ∑ a : Fin m, x a ^ 4
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hF0 : 0 ≤ F := Finset.sum_nonneg (fun i _ => by positivity)
  have ht := abs_four_terms (s ^ 2 * Q) (-(2 * s * R3)) (2 * F) (Q ^ 2)
  have hR0 : 0 ≤ momentR A C := by linarith
  have hsqR : |s| ^ 2 ≤ (momentR A C) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hsR 2
  have h1 : |s ^ 2 * Q| ≤ (momentR A C) ^ 4 := by
    rw [abs_mul, abs_pow, abs_of_nonneg hQ0]
    calc |s| ^ 2 * Q ≤ (momentR A C) ^ 2 * (momentR A C) ^ 2 :=
      mul_le_mul hsqR hQle hQ0 (sq_nonneg (momentR A C))
    _ = (momentR A C) ^ 4 := by ring
  have h2 : |-(2 * s * R3)| ≤ 2 * (momentR A C) ^ 4 := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have htwo : (0 : ℝ) ≤ 2 := by norm_num
    have hleft : 2 * |s| ≤ 2 * momentR A C := mul_le_mul_of_nonneg_left hsR htwo
    have hm := mul_le_mul hleft h3 (abs_nonneg R3) (mul_nonneg htwo hR0)
    calc 2 * |s| * |R3| ≤ (2 * momentR A C) * (momentR A C) ^ 3 := hm
      _ = 2 * (momentR A C) ^ 4 := by ring
  have h3' : |2 * F| ≤ 2 * (momentR A C) ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hF0]
    exact mul_le_mul_of_nonneg_left h4 (by norm_num)
  have h4' : |Q ^ 2| ≤ (momentR A C) ^ 4 := by
    rw [abs_of_nonneg (sq_nonneg Q)]
    calc Q ^ 2 ≤ ((momentR A C) ^ 2) ^ 2 := pow_le_pow_left₀ hQ0 hQle 2
      _ = (momentR A C) ^ 4 := by ring
  have hb : |s ^ 2 * Q + -(2 * s * R3) + 2 * F - Q ^ 2| ≤ 8 * (momentR A C) ^ 4 := by
    have hR0 : 0 ≤ (momentR A C) ^ 4 := pow_nonneg (by linarith) 4
    nlinarith [ht, h1, h2, h3', h4', hR0]
  have hfinal : 8 * (momentR A C) ^ 4 ≤ momentBound A C := by
    dsimp [momentBound]
    have hR0 : 0 ≤ (momentR A C) ^ 4 := pow_nonneg (by linarith) 4
    nlinarith
  calc
    |s ^ 2 * Q - 2 * s * R3 + 2 * F - Q ^ 2| ≤ 8 * (momentR A C) ^ 4 := by
      have hb' : |s ^ 2 * Q + -(2 * s * R3) + 2 * F - Q ^ 2| ≤
          8 * (momentR A C) ^ 4 := hb
      simpa [sub_eq_add_neg, add_assoc] using hb' 
    _ ≤ momentBound A C := hfinal

private lemma abs_inj_sum_prod_four_le {m : ℕ} {A C : ℝ} (x : Fin m → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) :
    |(∑ f : Fin 4 → Fin m,
        if Function.Injective f then x (f 0) * x (f 1) * x (f 2) * x (f 3) else 0)| ≤
      momentBound A C := by
  obtain ⟨hR1, hsR, hQle, h3, h4⟩ := moment_basic x hQ hs
  rw [inj_sum_prod_four]
  let s := ∑ a : Fin m, x a
  let Q := ∑ a : Fin m, x a ^ 2
  let R3 := ∑ a : Fin m, x a ^ 3
  let F := ∑ a : Fin m, x a ^ 4
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hF0 : 0 ≤ F := Finset.sum_nonneg (fun i _ => by positivity)
  have hR0 : 0 ≤ momentR A C := by linarith
  have hR4 : 0 ≤ (momentR A C) ^ 4 := pow_nonneg hR0 4
  have hA1 : |(s ^ 2 - Q) ^ 2| ≤ 4 * (momentR A C) ^ 4 := by
    rw [abs_pow]
    have hsub := abs_sq_sub_le (s := s) (Q := Q) (R := momentR A C) hsR hQ0 hQle
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hsub 2
    calc |s ^ 2 - Q| ^ 2 ≤ (2 * momentR A C ^ 2) ^ 2 := hpow
      _ = 4 * (momentR A C) ^ 4 := by ring
  have hB : |R3 * s - F| ≤ 2 * (momentR A C) ^ 4 := by
    have htri := abs_sub (R3 * s) F
    have hmul : |R3 * s| ≤ (momentR A C) ^ 4 := by
      rw [abs_mul]
      calc |R3| * |s| ≤ (momentR A C) ^ 3 * momentR A C :=
        mul_le_mul h3 hsR (abs_nonneg _) (pow_nonneg hR0 3)
        _ = (momentR A C) ^ 4 := by ring
    have hFle : F ≤ (momentR A C) ^ 4 := h4
    rw [abs_of_nonneg hF0] at htri
    nlinarith [htri, hmul, hFle]
  have hC2 : |Q ^ 2 - F| ≤ 2 * (momentR A C) ^ 4 := by
    have htri := abs_sub (Q ^ 2) F
    have hQ2 : Q ^ 2 ≤ (momentR A C) ^ 4 := by
      calc Q ^ 2 ≤ ((momentR A C) ^ 2) ^ 2 := pow_le_pow_left₀ hQ0 hQle 2
        _ = (momentR A C) ^ 4 := by ring
    have hFle : F ≤ (momentR A C) ^ 4 := h4
    rw [abs_of_nonneg (sq_nonneg Q), abs_of_nonneg hF0] at htri
    nlinarith [htri, hQ2, hFle]
  have hD : |Q * s - R3| ≤ 2 * (momentR A C) ^ 3 := by
    have htri := abs_sub (Q * s) R3
    have hmul : |Q * s| ≤ (momentR A C) ^ 3 := by
      rw [abs_mul, abs_of_nonneg hQ0]
      calc Q * |s| ≤ (momentR A C) ^ 2 * momentR A C :=
        mul_le_mul hQle hsR (abs_nonneg _) (sq_nonneg _)
        _ = (momentR A C) ^ 3 := by ring
    have hR3le : |R3| ≤ (momentR A C) ^ 3 := h3
    nlinarith [htri, hmul, hR3le]
  have hB4 : |4 * (R3 * s - F)| ≤ 8 * (momentR A C) ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    nlinarith [hB]
  have hC4 : |2 * (Q ^ 2 - F)| ≤ 4 * (momentR A C) ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [hC2]
  have hD4 : |4 * (s * (Q * s - R3))| ≤ 8 * (momentR A C) ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : 4 * |s| ≤ 4 * momentR A C :=
      mul_le_mul_of_nonneg_left hsR (by norm_num)
    have hprod : (4 * |s|) * |Q * s - R3| ≤
        (4 * momentR A C) * (2 * (momentR A C) ^ 3) :=
      mul_le_mul h4 hD (abs_nonneg (Q * s - R3)) (mul_nonneg (by norm_num) hR0)
    calc 4 * (|s| * |Q * s - R3|) = (4 * |s|) * |Q * s - R3| := by ring
      _ ≤ (4 * momentR A C) * (2 * (momentR A C) ^ 3) := hprod
      _ = 8 * (momentR A C) ^ 4 := by ring
  have ht := abs_four_terms ((s ^ 2 - Q) ^ 2) (4 * (R3 * s - F)) (2 * (Q ^ 2 - F))
    (4 * (s * (Q * s - R3)))
  have hb : |(s ^ 2 - Q) ^ 2 + 4 * (R3 * s - F) + 2 * (Q ^ 2 - F) -
      4 * (s * (Q * s - R3))| ≤ 24 * (momentR A C) ^ 4 := by
    nlinarith [ht, hA1, hB4, hC4, hD4, hR4]
  have hb' : |(s ^ 2 - Q) ^ 2 + 4 * (R3 * s - F) + 2 * (Q ^ 2 - F) -
      4 * s * (Q * s - R3)| ≤ 24 * (momentR A C) ^ 4 := by
    have heq : (s ^ 2 - Q) ^ 2 + 4 * (R3 * s - F) + 2 * (Q ^ 2 - F) -
        4 * s * (Q * s - R3) =
        (s ^ 2 - Q) ^ 2 + 4 * (R3 * s - F) + 2 * (Q ^ 2 - F) -
          4 * (s * (Q * s - R3)) := by ring
    rw [heq]
    exact hb
  simpa [momentBound, s, Q, R3, F] using hb' 

private lemma card_perm_real_pos (m : ℕ) : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin m)) := by
  exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin m)⟩

private lemma injCard_two_ge {m : ℕ} (hm : 8 ≤ m) :
    ((m : ℝ) ^ 2) / (2 : ℝ) ^ 2 ≤ ((injTuples m 2).card : ℝ) := by
  rw [card_injTuples_two]
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : 1 ≤ m := by omega
  rw [Nat.cast_mul, Nat.cast_sub hm1]
  norm_num
  nlinarith

private lemma injCard_three_ge {m : ℕ} (hm : 8 ≤ m) :
    ((m : ℝ) ^ 3) / (2 : ℝ) ^ 3 ≤ ((injTuples m 3).card : ℝ) := by
  rw [card_injTuples_three]
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hsub1 : 1 ≤ m := by omega
  have hsub2 : 2 ≤ m := by omega
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub2, Nat.cast_sub hsub1]
  norm_num
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have h1 : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
  have h2 : (m : ℝ) / 2 ≤ (m : ℝ) - 2 := by linarith
  calc
    (m : ℝ) ^ 3 / 8 ≤ (m : ℝ) * ((m : ℝ) / 2) * ((m : ℝ) / 2) := by
      nlinarith [sq_nonneg (m : ℝ)]
    _ ≤ (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
      have hleft : (m : ℝ) * ((m : ℝ) / 2) ≤ (m : ℝ) * ((m : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left h1 hm0
      exact mul_le_mul hleft h2 (by positivity) (mul_nonneg hm0 (by linarith))

private lemma injCard_four_ge {m : ℕ} (hm : 8 ≤ m) :
    ((m : ℝ) ^ 4) / (2 : ℝ) ^ 4 ≤ ((injTuples m 4).card : ℝ) := by
  rw [card_injTuples_four]
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hsub1 : 1 ≤ m := by omega
  have hsub2 : 2 ≤ m := by omega
  have hsub3 : 3 ≤ m := by omega
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hsub3, Nat.cast_sub hsub2, Nat.cast_sub hsub1]
  norm_num
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have h1 : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
  have h2 : (m : ℝ) / 2 ≤ (m : ℝ) - 2 := by linarith
  have h3 : (m : ℝ) / 2 ≤ (m : ℝ) - 3 := by linarith
  have hhalf0 : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  calc
    (m : ℝ) ^ 4 / 16 ≤ (m : ℝ) * ((m : ℝ) / 2) * ((m : ℝ) / 2) * ((m : ℝ) / 2) := by
      nlinarith [sq_nonneg (m : ℝ), pow_nonneg hm0 4]
    _ ≤ (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) := by
      have hleft : (m : ℝ) * ((m : ℝ) / 2) ≤ (m : ℝ) * ((m : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left h1 hm0
      have hleft2 : (m : ℝ) * ((m : ℝ) / 2) * ((m : ℝ) / 2) ≤
          (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) :=
        mul_le_mul hleft h2 hhalf0 (mul_nonneg hm0 (by linarith))
      exact mul_le_mul hleft2 h3 hhalf0 (mul_nonneg (mul_nonneg hm0 (by linarith)) (by linarith))

private lemma perm_average_bound {m r : ℕ} (g : (Fin r → Fin m) → ℝ)
    (a : Fin r → Fin m) (ha : Function.Injective a) (hm : 0 < m)
    {M : ℝ} (hM : 0 ≤ M)
    (hsum : |(∑ f : Fin r → Fin m, if Function.Injective f then g f else 0)| ≤ M)
    (hden : ((m : ℝ) ^ r) / (2 : ℝ) ^ r ≤ ((injTuples m r).card : ℝ)) :
    |(∑ p : Equiv.Perm (Fin m), g (fun t => p (a t)))| ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * M * ((2 : ℝ) ^ r / (m : ℝ) ^ r) := by
  classical
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdenpos : (0 : ℝ) < ((m : ℝ) ^ r) / (2 : ℝ) ^ r := by positivity
  have hinjpos : (0 : ℝ) < ((injTuples m r).card : ℝ) := hdenpos.trans_le hden
  have hcard : 0 < (injTuples m r).card := by exact_mod_cast hinjpos
  have hcardperm0 : (0 : ℝ) ≤ Fintype.card (Equiv.Perm (Fin m)) := Nat.cast_nonneg _
  have hsum' : |(∑ f : Fin r → Fin m, if Function.Injective f then g f else 0)| ≤ M := hsum
  calc
    |(∑ p : Equiv.Perm (Fin m), g (fun t => p (a t)))| =
        |(Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
          (∑ f : Fin r → Fin m, if Function.Injective f then g f else 0) /
          ((injTuples m r).card : ℝ)| := by
      rw [sum_perm_inj_eq g a ha hcard]
    _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
          |(∑ f : Fin r → Fin m, if Function.Injective f then g f else 0)| /
          ((injTuples m r).card : ℝ) := by
      rw [abs_div, abs_mul, abs_of_nonneg hcardperm0, abs_of_nonneg hinjpos.le]
    _ ≤ (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * M /
          ((injTuples m r).card : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum' hcardperm0)
        (inv_nonneg.mpr hinjpos.le)
    _ ≤ (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * M *
          ((2 : ℝ) ^ r / (m : ℝ) ^ r) := by
      rw [div_eq_mul_inv, mul_assoc]
      have hfrac0 : (0 : ℝ) ≤ (2 : ℝ) ^ r / (m : ℝ) ^ r := by positivity
      have hinvle : ((injTuples m r).card : ℝ)⁻¹ ≤ (2 : ℝ) ^ r / (m : ℝ) ^ r := by
        rw [inv_le_iff_one_le_mul₀' hinjpos]
        have hmul := mul_le_mul_of_nonneg_right hden hfrac0
        have hone : ((m : ℝ) ^ r / (2 : ℝ) ^ r) * ((2 : ℝ) ^ r / (m : ℝ) ^ r) = 1 := by
          field_simp [pow_ne_zero r hmpos.ne', pow_ne_zero r (by norm_num : (2 : ℝ) ≠ 0)]
        rw [hone] at hmul
        exact hmul
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hinvle (mul_nonneg hcardperm0 hM)

private lemma sum_perm_prod_four_le {m : ℕ} {A C : ℝ} (x : Fin m → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) (hm : 8 ≤ m)
    {i l r t : Fin m} (hil : i ≠ l) (hir : i ≠ r) (hit : i ≠ t)
    (hlr : l ≠ r) (hlt : l ≠ t) (hrt : r ≠ t) :
    |(∑ p : Equiv.Perm (Fin m), x (p i) * x (p l) * x (p r) * x (p t))| ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * momentBound A C * (16 / (m : ℝ) ^ 4) := by
  let a : Fin 4 → Fin m := ![i, l, r, t]
  have ha : Function.Injective a := by
    rw [injective_fin_four_iff]
    simp [a, hil, hir, hit, hlr, hlt, hrt]
  have hm0 : 0 < m := by omega
  have hM : 0 ≤ momentBound A C := by
    have hRb := moment_basic x hQ hs
    dsimp [momentBound]
    have hR0 : 0 ≤ momentR A C := by linarith [hRb.1]
    positivity
  have hsum := abs_inj_sum_prod_four_le x hQ hs
  have hden := injCard_four_ge (m := m) hm
  have h := perm_average_bound (fun f : Fin 4 → Fin m => x (f 0) * x (f 1) * x (f 2) * x (f 3))
    a ha hm0 hM hsum hden
  norm_num at h
  simpa [a, div_eq_mul_inv] using h

private lemma sum_perm_sq_triple_le {m : ℕ} {A C : ℝ} (x : Fin m → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) (hm : 8 ≤ m)
    {i l t : Fin m} (hil : i ≠ l) (hit : i ≠ t) (hlt : l ≠ t) :
    |(∑ p : Equiv.Perm (Fin m), x (p i) ^ 2 * x (p l) * x (p t))| ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * momentBound A C * (8 / (m : ℝ) ^ 3) := by
  let a : Fin 3 → Fin m := ![i, l, t]
  have ha : Function.Injective a := by
    rw [injective_fin_three_iff]
    simp [a, hil, hit, hlt]
  have hm0 : 0 < m := by omega
  have hM : 0 ≤ momentBound A C := by
    have hRb := moment_basic x hQ hs
    dsimp [momentBound]
    have hR0 : 0 ≤ momentR A C := by linarith [hRb.1]
    positivity
  have hsum := abs_inj_sum_sq_triple_le x hQ hs
  have hden := injCard_three_ge (m := m) hm
  have h := perm_average_bound (fun f : Fin 3 → Fin m => x (f 0) ^ 2 * x (f 1) * x (f 2))
    a ha hm0 hM hsum hden
  norm_num at h
  simpa [a, div_eq_mul_inv] using h

private lemma sum_perm_sq_pair_le {m : ℕ} {A C : ℝ} (x : Fin m → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) (hm : 8 ≤ m)
    {i l : Fin m} (hil : i ≠ l) :
    |(∑ p : Equiv.Perm (Fin m), x (p i) ^ 2 * x (p l) ^ 2)| ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * momentBound A C * (4 / (m : ℝ) ^ 2) := by
  let a : Fin 2 → Fin m := ![i, l]
  have ha : Function.Injective a := by
    rw [injective_fin_two_iff]
    simp [a, hil]
  have hm0 : 0 < m := by omega
  have hM : 0 ≤ momentBound A C := by
    have hRb := moment_basic x hQ hs
    dsimp [momentBound]
    have hR0 : 0 ≤ momentR A C := by linarith [hRb.1]
    positivity
  have hsum := abs_inj_sum_sq_pair_le x hQ hs
  have hden := injCard_two_ge (m := m) hm
  have h := perm_average_bound (fun f : Fin 2 → Fin m => x (f 0) ^ 2 * x (f 1) ^ 2)
    a ha hm0 hM hsum hden
  norm_num at h
  simpa [a, div_eq_mul_inv] using h

private def offDiagFun {m : ℕ} (f : Fin m → ℝ) (B : Finset (Fin m)) : ℝ :=
  ∑ i ∈ B, ∑ l ∈ B, if i ≠ l then f i * f l else 0

private lemma sq_sum_eq_diag_add_offDiag {m : ℕ} (f : Fin m → ℝ) (B : Finset (Fin m)) :
    (∑ i ∈ B, f i) ^ 2 = (∑ i ∈ B, f i ^ 2) + offDiagFun f B := by
  classical
  calc
    (∑ i ∈ B, f i) ^ 2 =
        ∑ i ∈ B, ∑ l ∈ B, f i * f l := by
      rw [sq, Finset.sum_mul_sum]
    _ = ∑ i ∈ B, ∑ l ∈ B,
          ((if l = i then f i ^ 2 else 0) + (if i ≠ l then f i * f l else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : i = l
      · subst l
        simp
        ring
      · simp [h, Ne.symm h]
    _ = (∑ i ∈ B, ∑ l ∈ B, if l = i then f i ^ 2 else 0) +
          offDiagFun f B := by
      calc
        (∑ i ∈ B, ∑ l ∈ B,
            ((if l = i then f i ^ 2 else 0) + (if i ≠ l then f i * f l else 0))) =
            ∑ i ∈ B, ((∑ l ∈ B, if l = i then f i ^ 2 else 0) +
              (∑ l ∈ B, if i ≠ l then f i * f l else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_add_distrib]
        _ = (∑ i ∈ B, ∑ l ∈ B, if l = i then f i ^ 2 else 0) +
            offDiagFun f B := by
          rw [Finset.sum_add_distrib]
          rfl
    _ = (∑ i ∈ B, f i ^ 2) + offDiagFun f B := by
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli
        simp [hli]
      · intro hnot
        exact False.elim (hnot hi)

private lemma offDiagFun_sq_expand {m : ℕ} (f : Fin m → ℝ) (B : Finset (Fin m)) :
    (offDiagFun f B) ^ 2 =
      ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B, ∑ t ∈ B,
        if i ≠ l ∧ r ≠ t then f i * f l * f r * f t else 0 := by
  classical
  let g : Fin m → Fin m → ℝ := fun i l => if i ≠ l then f i * f l else 0
  have hg : offDiagFun f B = ∑ i ∈ B, ∑ l ∈ B, g i l := rfl
  calc
    (offDiagFun f B) ^ 2 =
        (∑ i ∈ B, ∑ l ∈ B, g i l) * (∑ r ∈ B, ∑ t ∈ B, g r t) := by
      rw [hg, sq]
    _ = ∑ i ∈ B, ∑ r ∈ B,
          (∑ l ∈ B, g i l) * (∑ t ∈ B, g r t) := by
      rw [Finset.sum_mul_sum]
    _ = ∑ i ∈ B, ∑ r ∈ B, ∑ l ∈ B, ∑ t ∈ B, g i l * g r t := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_mul_sum]
    _ = ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B, ∑ t ∈ B, g i l * g r t := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B, ∑ t ∈ B,
          if i ≠ l ∧ r ≠ t then f i * f l * f r * f t else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro t _
      by_cases h1 : i = l <;> by_cases h2 : r = t <;> simp [g, h1, h2] <;> ring

private def eqIndicator {m : ℕ} (a b : Fin m) : ℝ := if a = b then 1 else 0

private lemma eqIndicator_nonneg {m : ℕ} (a b : Fin m) : 0 ≤ eqIndicator a b := by
  by_cases h : a = b <;> simp [eqIndicator, h]

private lemma sum_perm_offDiag_product_bound {m : ℕ} {A C : ℝ} (x : Fin m → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) (hm : 8 ≤ m)
    {i l r t : Fin m} (hil : i ≠ l) (hrt : r ≠ t) :
    |(∑ p : Equiv.Perm (Fin m), x (p i) * x (p l) * x (p r) * x (p t))| ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * momentBound A C *
          (16 / (m : ℝ) ^ 4) +
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * momentBound A C * (8 / (m : ℝ) ^ 3) *
          (eqIndicator r i + eqIndicator r l + eqIndicator t i + eqIndicator t l) +
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * momentBound A C * (4 / (m : ℝ) ^ 2) *
          (eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i) := by
  classical
  let K : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * momentBound A C
  have hK0 : 0 ≤ K := by
    have hRb := moment_basic x hQ hs
    have hR0 : 0 ≤ momentR A C := by linarith [hRb.1]
    dsimp [K, momentBound]
    positivity
  have hC4 : (0 : ℝ) ≤ K * (16 / (m : ℝ) ^ 4) := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    exact mul_nonneg hK0 (by positivity)
  have hC3 : (0 : ℝ) ≤ K * (8 / (m : ℝ) ^ 3) := by
    exact mul_nonneg hK0 (by positivity)
  have hC2 : (0 : ℝ) ≤ K * (4 / (m : ℝ) ^ 2) := by
    exact mul_nonneg hK0 (by positivity)
  have hsh_nonneg : 0 ≤ eqIndicator r i + eqIndicator r l + eqIndicator t i + eqIndicator t l := by
    have h1 := eqIndicator_nonneg r i
    have h2 := eqIndicator_nonneg r l
    have h3 := eqIndicator_nonneg t i
    have h4 := eqIndicator_nonneg t l
    linarith
  have hsame_nonneg : 0 ≤ eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i := by
    exact add_nonneg
      (mul_nonneg (eqIndicator_nonneg r i) (eqIndicator_nonneg t l))
      (mul_nonneg (eqIndicator_nonneg r l) (eqIndicator_nonneg t i))
  have hmain : K * (16 / (m : ℝ) ^ 4) +
        K * (8 / (m : ℝ) ^ 3) * (eqIndicator r i + eqIndicator r l + eqIndicator t i +
          eqIndicator t l) +
        K * (4 / (m : ℝ) ^ 2) *
          (eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i) =
      K * (16 / (m : ℝ) ^ 4) + K * (8 / (m : ℝ) ^ 3) *
          (eqIndicator r i + eqIndicator r l + eqIndicator t i + eqIndicator t l) +
        K * (4 / (m : ℝ) ^ 2) *
          (eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i) := by ring
  rw [← hmain]
  by_cases hall : i ≠ r ∧ i ≠ t ∧ l ≠ r ∧ l ≠ t
  · have h4 := sum_perm_prod_four_le x hQ hs hm hil hall.1 hall.2.1
      hall.2.2.1 hall.2.2.2 hrt
    have hzero : eqIndicator r i + eqIndicator r l + eqIndicator t i + eqIndicator t l = 0 := by
      have h1 : eqIndicator r i = 0 := by simp [eqIndicator, Ne.symm hall.1]
      have h2 : eqIndicator r l = 0 := by simp [eqIndicator, Ne.symm hall.2.2.1]
      have h3 : eqIndicator t i = 0 := by simp [eqIndicator, Ne.symm hall.2.1]
      have h4' : eqIndicator t l = 0 := by simp [eqIndicator, Ne.symm hall.2.2.2]
      linarith
    have hzero2 : eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i = 0 := by
      have h1 : eqIndicator r i = 0 := by simp [eqIndicator, Ne.symm hall.1]
      have h2 : eqIndicator r l = 0 := by simp [eqIndicator, Ne.symm hall.2.2.1]
      rw [h1, h2]; ring
    rw [hzero, hzero2]
    simpa [K, mul_zero, add_zero, mul_assoc] using h4
  · by_cases hsame : (r = i ∧ t = l) ∨ (r = l ∧ t = i)
    · have hpair : |(∑ p : Equiv.Perm (Fin m),
          x (p i) * x (p l) * x (p r) * x (p t))| ≤ K * (4 / (m : ℝ) ^ 2) := by
        rcases hsame with ⟨hri, htl⟩ | ⟨hrl, hti⟩
        · subst r; subst t
          have h := sum_perm_sq_pair_le (x := x) hQ hs hm hil
          calc
            |(∑ p : Equiv.Perm (Fin m), x (p i) * x (p l) * x (p i) * x (p l))| =
                |(∑ p : Equiv.Perm (Fin m), x (p i) ^ 2 * x (p l) ^ 2)| := by
              congr 1
              apply Finset.sum_congr rfl
              intro p _
              ring
            _ ≤ K * (4 / (m : ℝ) ^ 2) := by simpa [K] using h
        · subst r; subst t
          have h := sum_perm_sq_pair_le (x := x) hQ hs hm (Ne.symm hil)
          calc
            |(∑ p : Equiv.Perm (Fin m), x (p i) * x (p l) * x (p l) * x (p i))| =
                |(∑ p : Equiv.Perm (Fin m), x (p l) ^ 2 * x (p i) ^ 2)| := by
              congr 1
              apply Finset.sum_congr rfl
              intro p _
              ring
            _ ≤ K * (4 / (m : ℝ) ^ 2) := by simpa [K] using h
      have hsamepos : 1 ≤ eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i := by
        rcases hsame with ⟨hri, htl⟩ | ⟨hrl, hti⟩
        · have h1 : eqIndicator r i = 1 := by simp [eqIndicator, hri]
          have h2 : eqIndicator t l = 1 := by simp [eqIndicator, htl]
          have hn : 0 ≤ eqIndicator r l * eqIndicator t i :=
            mul_nonneg (eqIndicator_nonneg r l) (eqIndicator_nonneg t i)
          rw [h1, h2]; linarith
        · have h1 : eqIndicator r l = 1 := by simp [eqIndicator, hrl]
          have h2 : eqIndicator t i = 1 := by simp [eqIndicator, hti]
          have hn : 0 ≤ eqIndicator r i * eqIndicator t l :=
            mul_nonneg (eqIndicator_nonneg r i) (eqIndicator_nonneg t l)
          rw [h1, h2]; linarith
      have hgoal : K * (4 / (m : ℝ) ^ 2) ≤ K * (16 / (m : ℝ) ^ 4) +
          K * (8 / (m : ℝ) ^ 3) * (eqIndicator r i + eqIndicator r l + eqIndicator t i +
            eqIndicator t l) + K * (4 / (m : ℝ) ^ 2) *
              (eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i) := by
        have hterm : 0 ≤ K * (8 / (m : ℝ) ^ 3) * (eqIndicator r i + eqIndicator r l +
            eqIndicator t i + eqIndicator t l) :=
          mul_nonneg (mul_nonneg hK0 (by positivity)) hsh_nonneg
        have hterm2 : K * (4 / (m : ℝ) ^ 2) ≤
            K * (4 / (m : ℝ) ^ 2) * (eqIndicator r i * eqIndicator t l +
              eqIndicator r l * eqIndicator t i) := by
          have h1 : (1 : ℝ) ≤ eqIndicator r i * eqIndicator t l +
              eqIndicator r l * eqIndicator t i := hsamepos
          nlinarith [hC2, hsame_nonneg, h1]
        linarith [hC4, hC3, hterm, hterm2]
      exact hpair.trans hgoal
    · have h3bound : |(∑ p : Equiv.Perm (Fin m),
          x (p i) * x (p l) * x (p r) * x (p t))| ≤ K * (8 / (m : ℝ) ^ 3) := by
        by_cases hri : r = i
        · subst r
          have hlt' : l ≠ t := by intro h; exact hsame (Or.inl ⟨rfl, h.symm⟩)
          have h := sum_perm_sq_triple_le (x := x) hQ hs hm hil hrt hlt'
          calc
            |(∑ p : Equiv.Perm (Fin m), x (p i) * x (p l) * x (p i) * x (p t))| =
                |(∑ p : Equiv.Perm (Fin m), x (p i) ^ 2 * x (p l) * x (p t))| := by
              congr 1
              apply Finset.sum_congr rfl
              intro p _
              ring
            _ ≤ K * (8 / (m : ℝ) ^ 3) := by simpa [K] using h
        · by_cases hrl : r = l
          · subst r
            have hit' : i ≠ t := by intro h; exact hsame (Or.inr ⟨rfl, h.symm⟩)
            have h := sum_perm_sq_triple_le (x := x) hQ hs hm (Ne.symm hil) hrt hit' 
            calc
              |(∑ p : Equiv.Perm (Fin m), x (p i) * x (p l) * x (p l) * x (p t))| =
                  |(∑ p : Equiv.Perm (Fin m), x (p l) ^ 2 * x (p i) * x (p t))| := by
                congr 1
                apply Finset.sum_congr rfl
                intro p _
                ring
              _ ≤ K * (8 / (m : ℝ) ^ 3) := by simpa [K] using h
          · by_cases hti : t = i
            · subst t
              have hrl' : l ≠ r := Ne.symm hrl
              have h := sum_perm_sq_triple_le (x := x) hQ hs hm hil (Ne.symm hrt) hrl'
              calc
                |(∑ p : Equiv.Perm (Fin m), x (p i) * x (p l) * x (p r) * x (p i))| =
                    |(∑ p : Equiv.Perm (Fin m), x (p i) ^ 2 * x (p l) * x (p r))| := by
                  congr 1
                  apply Finset.sum_congr rfl
                  intro p _
                  ring
                _ ≤ K * (8 / (m : ℝ) ^ 3) := by simpa [K] using h
            · have htl : t = l := by
                by_contra htl
                exact hall ⟨Ne.symm hri, Ne.symm hti, Ne.symm hrl, Ne.symm htl⟩
              subst t
              have hir : i ≠ r := Ne.symm hri
              have hlr : l ≠ r := Ne.symm hrl
              have h := sum_perm_sq_triple_le (x := x) hQ hs hm (Ne.symm hil) hlr hir
              calc
                |(∑ p : Equiv.Perm (Fin m), x (p i) * x (p l) * x (p r) * x (p l))| =
                    |(∑ p : Equiv.Perm (Fin m), x (p l) ^ 2 * x (p i) * x (p r))| := by
                  congr 1
                  apply Finset.sum_congr rfl
                  intro p _
                  ring
                _ ≤ K * (8 / (m : ℝ) ^ 3) := by simpa [K] using h
      have hshare1 : 1 ≤ eqIndicator r i + eqIndicator r l + eqIndicator t i + eqIndicator t l := by
        have h1 := eqIndicator_nonneg r l
        have h2 := eqIndicator_nonneg t i
        have h3 := eqIndicator_nonneg t l
        have h4 := eqIndicator_nonneg r i
        by_cases hri : r = i
        · have h0 : eqIndicator r i = 1 := by simp [eqIndicator, hri]
          rw [h0]; linarith [h1, h2, h3]
        · by_cases hrl : r = l
          · have h0 : eqIndicator r l = 1 := by simp [eqIndicator, hrl]
            rw [h0]; linarith [h2, h3, h4]
          · by_cases hti : t = i
            · have h0 : eqIndicator t i = 1 := by simp [eqIndicator, hti]
              rw [h0]; linarith [h1, h3, h4]
            · have htl : t = l := by
                by_contra htl
                exact hall ⟨Ne.symm hri, Ne.symm hti, Ne.symm hrl, Ne.symm htl⟩
              have h0 : eqIndicator t l = 1 := by simp [eqIndicator, htl]
              rw [h0]; linarith [h1, h2, h4]
      have hgoal : K * (8 / (m : ℝ) ^ 3) ≤ K * (16 / (m : ℝ) ^ 4) +
          K * (8 / (m : ℝ) ^ 3) * (eqIndicator r i + eqIndicator r l + eqIndicator t i +
            eqIndicator t l) + K * (4 / (m : ℝ) ^ 2) *
              (eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i) := by
        have hterm : K * (8 / (m : ℝ) ^ 3) ≤ K * (8 / (m : ℝ) ^ 3) *
            (eqIndicator r i + eqIndicator r l + eqIndicator t i + eqIndicator t l) := by
          nlinarith [hC3, hsh_nonneg, hshare1]
        have hterm2 : 0 ≤ K * (4 / (m : ℝ) ^ 2) *
            (eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i) :=
          mul_nonneg hC2 hsame_nonneg
        linarith [hC4, hterm, hterm2]
      exact h3bound.trans hgoal

/-- The sum of the entries of `y` in the `j`-th of `b` consecutive bins of the first `n` places. -/
def binIncrement {n : ℕ} (y : Fin (n + 1) → ℝ) (b : ℕ) (j : Fin b) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
    ⌊(n : ℝ) * ((j : ℝ) / b)⌋₊ ≤ (i : ℕ) ∧ (i : ℕ) < ⌊(n : ℝ) * (((j : ℝ) + 1) / b)⌋₊), y i

private lemma binIncrement_eq_sum_binSet {n : ℕ} (y : Fin (n + 1) → ℝ) (b : ℕ) (j : Fin b) :
    binIncrement y b j = ∑ i ∈ binSet n b j, y i := rfl

private lemma momentBound_nonneg {m : ℕ} {A C : ℝ} (x : Fin m → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) :
    0 ≤ momentBound A C := by
  obtain ⟨hR1, -, -, -, -⟩ := moment_basic x hQ hs
  have hR0 : 0 ≤ momentR A C := by linarith
  dsimp [momentBound]
  positivity

private lemma sum_indicator_le_of_imp_lt {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) {P : α → Prop} [DecidablePred P] {t : ℝ} (ht : 0 < t)
    (himp : ∀ a, P a → t < f a) :
    (∑ a, if P a then (1 : ℝ) else 0) ≤ (∑ a, f a) / t := by
  refine le_trans ?_ (sum_indicator_lt_le f hf ht)
  apply Finset.sum_le_sum
  intro a _
  by_cases hP : P a
  · have hlt := himp a hP
    simp [hP, hlt]
  · by_cases hlt : t < f a <;> simp [hP, hlt]

private lemma exists_nat_pos_div_le {A B : ℝ} (hB : 0 < B) :
    ∃ n : ℕ, 0 < n ∧ A / (n : ℝ) ≤ B := by
  obtain ⟨k, hk⟩ := exists_nat_ge (A / B)
  refine ⟨max k 1, by omega, ?_⟩
  have hk' : A / B ≤ ((max k 1 : ℕ) : ℝ) := hk.trans (by exact_mod_cast Nat.le_max_left k 1)
  have hN : (0 : ℝ) < ((max k 1 : ℕ) : ℝ) := by
    have : 0 < max k 1 := by omega
    exact_mod_cast this
  have h1 : A ≤ ((max k 1 : ℕ) : ℝ) * B := (div_le_iff₀ hB).1 hk'
  rw [div_le_iff₀ hN]
  simpa [mul_comm] using h1

private lemma eventually_const_div_nat_add_one_le {K δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, K / (((n : ℝ) + 1) * δ ^ 2) ≤ t := by
  obtain ⟨N, hN⟩ := exists_nat_ge (K / (δ ^ 2 * t))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hδ2t : 0 < δ ^ 2 * t := by positivity
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hle : K / (δ ^ 2 * t) ≤ (n : ℝ) := hN.trans hnN
  have hKle : K ≤ (n : ℝ) * (δ ^ 2 * t) := (div_le_iff₀ hδ2t).1 hle
  have hKle' : K ≤ ((n : ℝ) + 1) * (δ ^ 2 * t) := by
    have hn1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have h2 : (n : ℝ) * (δ ^ 2 * t) ≤ ((n : ℝ) + 1) * (δ ^ 2 * t) :=
      mul_le_mul_of_nonneg_right hn1 hδ2t.le
    linarith
  have hpos : 0 < ((n : ℝ) + 1) * δ ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  calc
    K ≤ ((n : ℝ) + 1) * (δ ^ 2 * t) := hKle'
    _ = t * (((n : ℝ) + 1) * δ ^ 2) := by ring

private lemma sq_lt_sq_of_lt_abs {δ x : ℝ} (hδ : 0 < δ) (h : δ < |x|) :
    δ ^ 2 < x ^ 2 := by
  have h1 : δ ^ 2 < |x| ^ 2 :=
    pow_lt_pow_left₀ h hδ.le (by norm_num : (2 : ℕ) ≠ 0)
  simpa [sq_abs] using h1

private lemma abs_le_add_sq_div {x ε : ℝ} (hε : 0 < ε) :
    |x| ≤ ε + x ^ 2 / ε := by
  have hsq : 2 * ε * |x| ≤ ε ^ 2 + x ^ 2 := by
    have h0 : 0 ≤ (ε - |x|) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs] at h0
    nlinarith [h0]
  have h2ε : 0 < 2 * ε := by positivity
  have hle : |x| ≤ (ε ^ 2 + x ^ 2) / (2 * ε) := by
    rw [le_div_iff₀ h2ε]
    linarith [hsq]
  have hbound : (ε ^ 2 + x ^ 2) / (2 * ε) ≤ ε + x ^ 2 / ε := by
    rw [div_le_iff₀ h2ε]
    have hcalc : (ε + x ^ 2 / ε) * (2 * ε) = 2 * ε ^ 2 + 2 * x ^ 2 := by
      field_simp [hε.ne']
    rw [hcalc]
    nlinarith [sq_nonneg ε, sq_nonneg x]
  exact hle.trans hbound


private lemma sum_const_finset {α : Type*} [DecidableEq α] (s : Finset α) (c : ℝ) :
    (∑ _x ∈ s, c) = (s.card : ℝ) * c := by
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma sum_indicator_mem_cast {α : Type*} [DecidableEq α] (s t : Finset α) :
    (∑ x ∈ s, if x ∈ t then (1 : ℝ) else 0) = ((s ∩ t).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  have h : s.filter (fun x => x ∈ t) = s ∩ t := by
    ext x
    simp [Finset.mem_inter]
  rw [h, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_eqIndicator_mem {m : ℕ} (s : Finset (Fin m)) (a : Fin m) :
    (∑ b ∈ s, eqIndicator b a) = if a ∈ s then (1 : ℝ) else 0 := by
  classical
  simp only [eqIndicator]
  rw [Finset.sum_ite_eq']

private lemma sum_finset_eqIndicator_inter {m : ℕ} (B B' : Finset (Fin m)) :
    (∑ i ∈ B, ∑ r ∈ B', eqIndicator r i) = ((B ∩ B').card : ℝ) := by
  calc
    (∑ i ∈ B, ∑ r ∈ B', eqIndicator r i)
      = ∑ i ∈ B, if i ∈ B' then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        exact sum_eqIndicator_mem B' i
    _ = ((B ∩ B').card : ℝ) := sum_indicator_mem_cast B B'

private lemma sum_four_eqIndicator_left {m : ℕ} (B B' : Finset (Fin m)) :
    (∑ i ∈ B, ∑ _l ∈ B, ∑ r ∈ B', ∑ _t ∈ B', eqIndicator r i) =
      ((B ∩ B').card : ℝ) * (B.card : ℝ) * (B'.card : ℝ) := by
  calc
    (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', eqIndicator r i)
      = ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', (B'.card : ℝ) * eqIndicator r i := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro r _
        rw [sum_const_finset]
    _ = ∑ i ∈ B, ∑ l ∈ B, (B'.card : ℝ) * (∑ r ∈ B', eqIndicator r i) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.mul_sum]
    _ = ∑ i ∈ B, (B.card : ℝ) * ((B'.card : ℝ) * (∑ r ∈ B', eqIndicator r i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [sum_const_finset]
    _ = (B.card : ℝ) * ((B'.card : ℝ) * (∑ i ∈ B, ∑ r ∈ B', eqIndicator r i)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = (B.card : ℝ) * ((B'.card : ℝ) * ((B ∩ B').card : ℝ)) := by
        rw [sum_finset_eqIndicator_inter]
    _ = ((B ∩ B').card : ℝ) * (B.card : ℝ) * (B'.card : ℝ) := by ring

private lemma sum_four_eqIndicator_right {m : ℕ} (B B' : Finset (Fin m)) :
    (∑ _i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ _t ∈ B', eqIndicator r l) =
      ((B ∩ B').card : ℝ) * (B.card : ℝ) * (B'.card : ℝ) := by
  calc
    (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', eqIndicator r l)
      = ∑ l ∈ B, ∑ i ∈ B, ∑ r ∈ B', ∑ t ∈ B', eqIndicator r l := by
        rw [Finset.sum_comm]
    _ = ((B ∩ B').card : ℝ) * (B.card : ℝ) * (B'.card : ℝ) :=
      sum_four_eqIndicator_left B B'

private lemma sum_four_eqIndicator_ti {m : ℕ} (B B' : Finset (Fin m)) :
    (∑ i ∈ B, ∑ _l ∈ B, ∑ _r ∈ B', ∑ t ∈ B', eqIndicator t i) =
      ((B ∩ B').card : ℝ) * (B.card : ℝ) * (B'.card : ℝ) := by
  calc
    (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', eqIndicator t i)
      = ∑ i ∈ B, ∑ l ∈ B, ∑ t ∈ B', ∑ r ∈ B', eqIndicator t i := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_comm]
    _ = ((B ∩ B').card : ℝ) * (B.card : ℝ) * (B'.card : ℝ) :=
      sum_four_eqIndicator_left B B'

private lemma eqIndicator_comm {m : ℕ} (a b : Fin m) :
    eqIndicator a b = eqIndicator b a := by
  by_cases h : a = b <;> simp [eqIndicator, h, eq_comm]

private lemma sum_four_eqIndicator_tl {m : ℕ} (B B' : Finset (Fin m)) :
    (∑ _i ∈ B, ∑ l ∈ B, ∑ _r ∈ B', ∑ t ∈ B', eqIndicator t l) =
      ((B ∩ B').card : ℝ) * (B.card : ℝ) * (B'.card : ℝ) := by
  calc
    (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', eqIndicator t l)
      = ∑ i ∈ B, ∑ l ∈ B, ∑ t ∈ B', (B'.card : ℝ) * eqIndicator t l := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        calc
          (∑ r ∈ B', ∑ t ∈ B', eqIndicator t l)
            = ∑ t ∈ B', ∑ r ∈ B', eqIndicator t l := by rw [Finset.sum_comm]
          _ = ∑ t ∈ B', (B'.card : ℝ) * eqIndicator t l := by
              apply Finset.sum_congr rfl
              intro t _
              rw [sum_const_finset]
    _ = ∑ i ∈ B, (B'.card : ℝ) * (∑ l ∈ B, ∑ t ∈ B', eqIndicator t l) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          (∑ l ∈ B, ∑ t ∈ B', (B'.card : ℝ) * eqIndicator t l)
            = ∑ l ∈ B, (B'.card : ℝ) * (∑ t ∈ B', eqIndicator t l) := by
              apply Finset.sum_congr rfl
              intro l _
              rw [Finset.mul_sum]
          _ = (B'.card : ℝ) * (∑ l ∈ B, ∑ t ∈ B', eqIndicator t l) := by
              rw [← Finset.mul_sum]
    _ = (B.card : ℝ) * ((B'.card : ℝ) * (∑ l ∈ B, ∑ t ∈ B', eqIndicator t l)) := by
        rw [sum_const_finset]
    _ = (B.card : ℝ) * ((B'.card : ℝ) * ((B ∩ B').card : ℝ)) := by
        rw [sum_finset_eqIndicator_inter]
    _ = ((B ∩ B').card : ℝ) * (B.card : ℝ) * (B'.card : ℝ) := by ring

private lemma sum_four_eqIndicator_prod {m : ℕ} (B B' : Finset (Fin m)) :
    (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
        eqIndicator r i * eqIndicator t l) = ((B ∩ B').card : ℝ) ^ 2 := by
  calc
    (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
        eqIndicator r i * eqIndicator t l)
      = ∑ i ∈ B, ∑ l ∈ B,
          (∑ r ∈ B', eqIndicator r i) * (∑ t ∈ B', eqIndicator t l) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_mul_sum]
    _ = ∑ i ∈ B, ∑ l ∈ B,
          (if i ∈ B' then (1 : ℝ) else 0) * (if l ∈ B' then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        rw [sum_eqIndicator_mem B' i, sum_eqIndicator_mem B' l]
    _ = (∑ i ∈ B, if i ∈ B' then (1 : ℝ) else 0) *
          (∑ l ∈ B, if l ∈ B' then (1 : ℝ) else 0) := by
        rw [Finset.sum_mul_sum]
    _ = ((B ∩ B').card : ℝ) * ((B ∩ B').card : ℝ) := by
        rw [sum_indicator_mem_cast B B']
    _ = ((B ∩ B').card : ℝ) ^ 2 := by ring


private lemma sum_four_const {m : ℕ} (B B' : Finset (Fin m)) (c : ℝ) :
    (∑ _i ∈ B, ∑ _l ∈ B, ∑ _r ∈ B', ∑ _t ∈ B', c) =
      (B.card : ℝ) ^ 2 * (B'.card : ℝ) ^ 2 * c := by
  simp [Finset.sum_const, nsmul_eq_mul, pow_two]
  ring

private lemma sum_four_mul {m : ℕ} (B B' : Finset (Fin m)) (c : ℝ)
    (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', c * f i l r t) =
      c * (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', f i l r t) := by
  symm
  simp_rw [Finset.mul_sum]

private lemma abs_sum_four_le {m : ℕ} (B B' : Finset (Fin m))
    (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    |(∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', f i l r t)| ≤
      ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', |f i l r t| := by
  calc
    |(∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', f i l r t)| ≤
        ∑ i ∈ B, |(∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', f i l r t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ B, ∑ l ∈ B, |(∑ r ∈ B', ∑ t ∈ B', f i l r t)| := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', |(∑ t ∈ B', f i l r t)| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro l _
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', |f i l r t| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro l _
      apply Finset.sum_le_sum
      intro r _
      exact Finset.abs_sum_le_sum_abs _ _

private lemma sum_perm_sum_four_comm {m : ℕ} (B B' : Finset (Fin m))
    (F : Equiv.Perm (Fin m) → Fin m → Fin m → Fin m → Fin m → ℝ) :
    (∑ p : Equiv.Perm (Fin m), ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', F p i l r t) =
      ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', ∑ p : Equiv.Perm (Fin m), F p i l r t := by
  calc
    (∑ p : Equiv.Perm (Fin m), ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', F p i l r t)
      = ∑ i ∈ B, ∑ p : Equiv.Perm (Fin m), ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', F p i l r t := by
        rw [Finset.sum_comm]
    _ = ∑ i ∈ B, ∑ l ∈ B, ∑ p : Equiv.Perm (Fin m), ∑ r ∈ B', ∑ t ∈ B', F p i l r t := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
    _ = ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ p : Equiv.Perm (Fin m), ∑ t ∈ B', F p i l r t := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.sum_comm]
    _ = ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', ∑ p : Equiv.Perm (Fin m), F p i l r t := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]

private lemma sum_four_bound_eq {m : ℕ} (B B' : Finset (Fin m)) (K : ℝ) :
    (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
      (K * (16 / (m : ℝ) ^ 4) +
       K * (8 / (m : ℝ) ^ 3) *
         (eqIndicator r i + eqIndicator r l + eqIndicator t i + eqIndicator t l) +
       K * (4 / (m : ℝ) ^ 2) *
         (eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i))) =
    K * (16 * (B.card : ℝ) ^ 2 * (B'.card : ℝ) ^ 2 / (m : ℝ) ^ 4 +
      32 * (B.card : ℝ) * (B'.card : ℝ) * ((B ∩ B').card : ℝ) / (m : ℝ) ^ 3 +
      8 * ((B ∩ B').card : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
  classical
  have h1 : (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', K * (16 / (m : ℝ) ^ 4)) =
      K * (16 / (m : ℝ) ^ 4) * ((B.card : ℝ) ^ 2 * (B'.card : ℝ) ^ 2) := by
    rw [sum_four_const]
    ring
  have h2 : (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
      K * (8 / (m : ℝ) ^ 3) * eqIndicator r i) =
      K * (8 / (m : ℝ) ^ 3) *
        (((B ∩ B').card : ℝ) * (B.card : ℝ) * (B'.card : ℝ)) := by
    rw [sum_four_mul]
    rw [sum_four_eqIndicator_left]
  have h3 : (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
      K * (8 / (m : ℝ) ^ 3) * eqIndicator r l) =
      K * (8 / (m : ℝ) ^ 3) *
        (((B ∩ B').card : ℝ) * (B.card : ℝ) * (B'.card : ℝ)) := by
    rw [sum_four_mul]
    rw [sum_four_eqIndicator_right]
  have h4 : (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
      K * (8 / (m : ℝ) ^ 3) * eqIndicator t i) =
      K * (8 / (m : ℝ) ^ 3) *
        (((B ∩ B').card : ℝ) * (B.card : ℝ) * (B'.card : ℝ)) := by
    rw [sum_four_mul]
    rw [sum_four_eqIndicator_ti]
  have h5 : (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
      K * (8 / (m : ℝ) ^ 3) * eqIndicator t l) =
      K * (8 / (m : ℝ) ^ 3) *
        (((B ∩ B').card : ℝ) * (B.card : ℝ) * (B'.card : ℝ)) := by
    rw [sum_four_mul]
    rw [sum_four_eqIndicator_tl]
  have h6 : (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
      K * (4 / (m : ℝ) ^ 2) * (eqIndicator r i * eqIndicator t l)) =
      K * (4 / (m : ℝ) ^ 2) * ((B ∩ B').card : ℝ) ^ 2 := by
    have hp := sum_four_eqIndicator_prod B B'
    calc
      (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
          K * (4 / (m : ℝ) ^ 2) * (eqIndicator r i * eqIndicator t l))
        = K * (4 / (m : ℝ) ^ 2) *
            (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
              eqIndicator r i * eqIndicator t l) := by
          rw [sum_four_mul]
      _ = K * (4 / (m : ℝ) ^ 2) * ((B ∩ B').card : ℝ) ^ 2 := by rw [hp]
  have h7 : (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
      K * (4 / (m : ℝ) ^ 2) * (eqIndicator r l * eqIndicator t i)) =
      K * (4 / (m : ℝ) ^ 2) * ((B ∩ B').card : ℝ) ^ 2 := by
    have hp : (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
        eqIndicator r l * eqIndicator t i) = ((B ∩ B').card : ℝ) ^ 2 := by
      calc
        (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
            eqIndicator r l * eqIndicator t i)
          = ∑ l ∈ B, ∑ i ∈ B, ∑ r ∈ B', ∑ t ∈ B',
              eqIndicator r l * eqIndicator t i := by
          rw [Finset.sum_comm]
        _ = ((B ∩ B').card : ℝ) ^ 2 := sum_four_eqIndicator_prod B B'
    calc
      (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
          K * (4 / (m : ℝ) ^ 2) * (eqIndicator r l * eqIndicator t i))
        = K * (4 / (m : ℝ) ^ 2) *
            (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
              eqIndicator r l * eqIndicator t i) := by
          rw [sum_four_mul]
      _ = K * (4 / (m : ℝ) ^ 2) * ((B ∩ B').card : ℝ) ^ 2 := by rw [hp]
  calc
    (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
      (K * (16 / (m : ℝ) ^ 4) +
       K * (8 / (m : ℝ) ^ 3) *
         (eqIndicator r i + eqIndicator r l + eqIndicator t i + eqIndicator t l) +
       K * (4 / (m : ℝ) ^ 2) *
         (eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i)))
      = (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', K * (16 / (m : ℝ) ^ 4)) +
        (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
          K * (8 / (m : ℝ) ^ 3) * eqIndicator r i) +
        (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
          K * (8 / (m : ℝ) ^ 3) * eqIndicator r l) +
        (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
          K * (8 / (m : ℝ) ^ 3) * eqIndicator t i) +
        (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
          K * (8 / (m : ℝ) ^ 3) * eqIndicator t l) +
        (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
          K * (4 / (m : ℝ) ^ 2) * (eqIndicator r i * eqIndicator t l)) +
        (∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
          K * (4 / (m : ℝ) ^ 2) * (eqIndicator r l * eqIndicator t i)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      abel
    _ = _ := by
      rw [h1, h2, h3, h4, h5, h6, h7]
      ring

private lemma offDiagFun_mul_expand {m : ℕ} (f : Fin m → ℝ) (B B' : Finset (Fin m)) :
    offDiagFun f B * offDiagFun f B' =
      ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
        if i ≠ l ∧ r ≠ t then f i * f l * f r * f t else 0 := by
  classical
  let g : Fin m → Fin m → ℝ := fun i l => if i ≠ l then f i * f l else 0
  let h : Fin m → Fin m → ℝ := fun r t => if r ≠ t then f r * f t else 0
  have hg : offDiagFun f B = ∑ i ∈ B, ∑ l ∈ B, g i l := rfl
  have hh : offDiagFun f B' = ∑ r ∈ B', ∑ t ∈ B', h r t := rfl
  calc
    offDiagFun f B * offDiagFun f B' =
        (∑ i ∈ B, ∑ l ∈ B, g i l) * (∑ r ∈ B', ∑ t ∈ B', h r t) := by
      rw [hg, hh]
    _ = ∑ i ∈ B, ∑ r ∈ B', (∑ l ∈ B, g i l) * (∑ t ∈ B', h r t) := by
      rw [Finset.sum_mul_sum]
    _ = ∑ i ∈ B, ∑ r ∈ B', ∑ l ∈ B, ∑ t ∈ B', g i l * h r t := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_mul_sum]
    _ = ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', g i l * h r t := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
        if i ≠ l ∧ r ≠ t then f i * f l * f r * f t else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro t _
      by_cases h1 : i = l
      · simp [g, h, h1]
      · by_cases h2 : r = t
        · simp [g, h, h1, h2]
        · simp [g, h, h1, h2]
          ring


private lemma abs_sum_perm_offDiagFun_mul_le {m : ℕ} {A C : ℝ} (x : Fin m → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) (hm : 8 ≤ m)
    (B B' : Finset (Fin m)) :
    |(∑ p : Equiv.Perm (Fin m),
        offDiagFun (x ∘ p) B * offDiagFun (x ∘ p) B')| ≤
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * momentBound A C *
        (16 * (B.card : ℝ) ^ 2 * (B'.card : ℝ) ^ 2 / (m : ℝ) ^ 4 +
         32 * (B.card : ℝ) * (B'.card : ℝ) * ((B ∩ B').card : ℝ) / (m : ℝ) ^ 3 +
         8 * ((B ∩ B').card : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
  classical
  let K : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * momentBound A C
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (momentBound_nonneg x hQ hs)
  let Bnd : Fin m → Fin m → Fin m → Fin m → ℝ := fun i l r t =>
    K * (16 / (m : ℝ) ^ 4) +
    K * (8 / (m : ℝ) ^ 3) *
      (eqIndicator r i + eqIndicator r l + eqIndicator t i + eqIndicator t l) +
    K * (4 / (m : ℝ) ^ 2) *
      (eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i)
  have hBnd_nonneg : ∀ i l r t, 0 ≤ Bnd i l r t := by
    intro i l r t
    have hc4 : 0 ≤ K * (16 / (m : ℝ) ^ 4) := mul_nonneg hK0 (by positivity)
    have hc3 : 0 ≤ K * (8 / (m : ℝ) ^ 3) := mul_nonneg hK0 (by positivity)
    have hc2 : 0 ≤ K * (4 / (m : ℝ) ^ 2) := mul_nonneg hK0 (by positivity)
    have hs1 : 0 ≤ eqIndicator r i + eqIndicator r l + eqIndicator t i + eqIndicator t l := by
      linarith [eqIndicator_nonneg r i, eqIndicator_nonneg r l,
        eqIndicator_nonneg t i, eqIndicator_nonneg t l]
    have hs2 : 0 ≤ eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i :=
      add_nonneg (mul_nonneg (eqIndicator_nonneg r i) (eqIndicator_nonneg t l))
        (mul_nonneg (eqIndicator_nonneg r l) (eqIndicator_nonneg t i))
    exact add_nonneg (add_nonneg hc4 (mul_nonneg hc3 hs1)) (mul_nonneg hc2 hs2)
  have hprod : (∑ p : Equiv.Perm (Fin m),
        offDiagFun (x ∘ p) B * offDiagFun (x ∘ p) B') =
      ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
        ∑ p : Equiv.Perm (Fin m),
          if i ≠ l ∧ r ≠ t then
            x (p i) * x (p l) * x (p r) * x (p t) else 0 := by
    calc
      (∑ p : Equiv.Perm (Fin m),
          offDiagFun (x ∘ p) B * offDiagFun (x ∘ p) B')
        = ∑ p : Equiv.Perm (Fin m), ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
            (if i ≠ l ∧ r ≠ t then
              (x ∘ p) i * (x ∘ p) l * (x ∘ p) r * (x ∘ p) t else 0) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [offDiagFun_mul_expand]
      _ = ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
            ∑ p : Equiv.Perm (Fin m),
              (if i ≠ l ∧ r ≠ t then
                (x ∘ p) i * (x ∘ p) l * (x ∘ p) r * (x ∘ p) t else 0) :=
          sum_perm_sum_four_comm B B' (fun p i l r t =>
            if i ≠ l ∧ r ≠ t then
              (x ∘ p) i * (x ∘ p) l * (x ∘ p) r * (x ∘ p) t else 0)
      _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro l _
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro p _
          simp [Function.comp_apply]
  have hstep : ∀ i l r t : Fin m,
      |(∑ p : Equiv.Perm (Fin m),
          if i ≠ l ∧ r ≠ t then
            x (p i) * x (p l) * x (p r) * x (p t) else 0)| ≤ Bnd i l r t := by
    intro i l r t
    by_cases hcond : i ≠ l ∧ r ≠ t
    · have hsum : (∑ p : Equiv.Perm (Fin m),
          if i ≠ l ∧ r ≠ t then
            x (p i) * x (p l) * x (p r) * x (p t) else 0) =
          ∑ p : Equiv.Perm (Fin m), x (p i) * x (p l) * x (p r) * x (p t) := by
        apply Finset.sum_congr rfl
        intro p _
        simp [hcond]
      rw [hsum]
      have hb := sum_perm_offDiag_product_bound x hQ hs hm hcond.1 hcond.2
      have heq : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * momentBound A C *
            (16 / (m : ℝ) ^ 4) +
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * momentBound A C * (8 / (m : ℝ) ^ 3) *
            (eqIndicator r i + eqIndicator r l + eqIndicator t i + eqIndicator t l) +
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * momentBound A C * (4 / (m : ℝ) ^ 2) *
            (eqIndicator r i * eqIndicator t l + eqIndicator r l * eqIndicator t i) =
          Bnd i l r t := by
        dsimp [Bnd, K]
      rwa [heq] at hb
    · have hzero : (∑ p : Equiv.Perm (Fin m),
          if i ≠ l ∧ r ≠ t then
            x (p i) * x (p l) * x (p r) * x (p t) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        simp [hcond]
      rw [hzero, abs_zero]
      exact hBnd_nonneg i l r t
  have hle : |(∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
        ∑ p : Equiv.Perm (Fin m),
          if i ≠ l ∧ r ≠ t then
            x (p i) * x (p l) * x (p r) * x (p t) else 0)| ≤
      ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', Bnd i l r t := by
    calc
      |(∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
          ∑ p : Equiv.Perm (Fin m),
            if i ≠ l ∧ r ≠ t then
              x (p i) * x (p l) * x (p r) * x (p t) else 0)| ≤
          ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
            |(∑ p : Equiv.Perm (Fin m),
              if i ≠ l ∧ r ≠ t then
                x (p i) * x (p l) * x (p r) * x (p t) else 0)| :=
        abs_sum_four_le B B' _
      _ ≤ ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', Bnd i l r t := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro l _
        apply Finset.sum_le_sum
        intro r _
        apply Finset.sum_le_sum
        intro t _
        exact hstep i l r t
  calc
    |(∑ p : Equiv.Perm (Fin m),
        offDiagFun (x ∘ p) B * offDiagFun (x ∘ p) B')|
      = |(∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B',
          ∑ p : Equiv.Perm (Fin m),
            if i ≠ l ∧ r ≠ t then
              x (p i) * x (p l) * x (p r) * x (p t) else 0)| := by rw [hprod]
    _ ≤ ∑ i ∈ B, ∑ l ∈ B, ∑ r ∈ B', ∑ t ∈ B', Bnd i l r t := hle
    _ = K * (16 * (B.card : ℝ) ^ 2 * (B'.card : ℝ) ^ 2 / (m : ℝ) ^ 4 +
          32 * (B.card : ℝ) * (B'.card : ℝ) * ((B ∩ B').card : ℝ) / (m : ℝ) ^ 3 +
          8 * ((B ∩ B').card : ℝ) ^ 2 / (m : ℝ) ^ 2) := sum_four_bound_eq B B' K
    _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * momentBound A C *
        (16 * (B.card : ℝ) ^ 2 * (B'.card : ℝ) ^ 2 / (m : ℝ) ^ 4 +
         32 * (B.card : ℝ) * (B'.card : ℝ) * ((B ∩ B').card : ℝ) / (m : ℝ) ^ 3 +
         8 * ((B ∩ B').card : ℝ) ^ 2 / (m : ℝ) ^ 2) := by dsimp [K]


private lemma inv_pow_le_inv_self {b : ℕ} (hb : 1 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / (b : ℝ) ^ k ≤ 1 / (b : ℝ) := by
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hpow : (b : ℝ) ≤ (b : ℝ) ^ k := by simpa using pow_le_pow_right₀ hbR hk
  exact one_div_le_one_div_of_le hbpos hpow

private lemma sum_perm_offDiagFun_sq_bin_le {n b : ℕ} {A C : ℝ} (x : Fin (n + 1) → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) (hm : 8 ≤ n + 1)
    (j : Fin b) :
    (∑ p : Equiv.Perm (Fin (n + 1)),
        offDiagFun (x ∘ p) (binSet n b j) ^ 2) ≤
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * momentBound A C *
        (16 * ((binSet n b j).card : ℝ) ^ 4 / ((n + 1 : ℕ) : ℝ) ^ 4 +
         32 * ((binSet n b j).card : ℝ) ^ 3 / ((n + 1 : ℕ) : ℝ) ^ 3 +
         8 * ((binSet n b j).card : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  classical
  let B : Finset (Fin (n + 1)) := binSet n b j
  let m : ℕ := n + 1
  have hle := abs_sum_perm_offDiagFun_mul_le (m := m) x hQ hs hm B B
  have hnonneg : 0 ≤ ∑ p : Equiv.Perm (Fin m),
      offDiagFun (x ∘ p) B * offDiagFun (x ∘ p) B :=
    Finset.sum_nonneg (fun p _ => mul_self_nonneg _)
  rw [abs_of_nonneg hnonneg] at hle
  have hsqeq : (∑ p : Equiv.Perm (Fin m), offDiagFun (x ∘ p) B ^ 2) =
      ∑ p : Equiv.Perm (Fin m),
        offDiagFun (x ∘ p) B * offDiagFun (x ∘ p) B := by
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hinter : (B ∩ B).card = B.card := by simp
  rw [hinter] at hle
  dsimp [B, m] at hle ⊢
  rw [hsqeq]
  convert hle using 2; ring


private lemma div_pow_le_div_self {b : ℕ} (hb : 1 ≤ b) (a : ℝ) (ha : 0 ≤ a)
    {k : ℕ} (hk : 1 ≤ k) :
    a / (b : ℝ) ^ k ≤ a / (b : ℝ) := by
  have h := inv_pow_le_inv_self hb hk
  calc
    a / (b : ℝ) ^ k = a * (1 / (b : ℝ) ^ k) := by ring
    _ ≤ a * (1 / (b : ℝ)) := mul_le_mul_of_nonneg_left h ha
    _ = a / (b : ℝ) := by ring

private lemma sum_perm_offDiag_bins_energy_le {n b : ℕ} {A C : ℝ} (x : Fin (n + 1) → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) (hm : 8 ≤ n + 1)
    (hb : 0 < b) (hbn : b ≤ n) :
    (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
        offDiagFun (x ∘ p) (binSet n b j) ^ 2) ≤
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * momentBound A C *
        (400 / (b : ℝ)) := by
  classical
  let m : ℕ := n + 1
  let D : ℝ := momentBound A C
  let Cperm : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hD0 : 0 ≤ D := momentBound_nonneg x hQ hs
  have hCperm0 : 0 ≤ Cperm := Nat.cast_nonneg _
  have hmR : (m : ℝ) = (n : ℝ) + 1 := by simp [m]
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb1 : 1 ≤ b := hb
  have hnm : (n : ℝ) ≤ (m : ℝ) := by simp [m]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin b,
      (∑ p : Equiv.Perm (Fin m), offDiagFun (x ∘ p) (binSet n b j) ^ 2) ≤
        Cperm * D *
          (16 * ((binSet n b j).card : ℝ) ^ 4 / (m : ℝ) ^ 4 +
           32 * ((binSet n b j).card : ℝ) ^ 3 / (m : ℝ) ^ 3 +
           8 * ((binSet n b j).card : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
    intro j
    have h := sum_perm_offDiagFun_sq_bin_le (n := n) (b := b) (A := A) (C := C)
      (x := x) hQ hs hm j
    simpa [Cperm, D, m] using h
  have hA : ∀ j : Fin b,
      16 * ((binSet n b j).card : ℝ) ^ 4 / (m : ℝ) ^ 4 =
        (16 / (m : ℝ) ^ 4) * ((binSet n b j).card : ℝ) ^ 4 := by
    intro j
    ring
  have hB : ∀ j : Fin b,
      32 * ((binSet n b j).card : ℝ) ^ 3 / (m : ℝ) ^ 3 =
        (32 / (m : ℝ) ^ 3) * ((binSet n b j).card : ℝ) ^ 3 := by
    intro j
    ring
  have hC : ∀ j : Fin b,
      8 * ((binSet n b j).card : ℝ) ^ 2 / (m : ℝ) ^ 2 =
        (8 / (m : ℝ) ^ 2) * ((binSet n b j).card : ℝ) ^ 2 := by
    intro j
    ring
  have hsplit : (∑ j : Fin b,
        (16 * ((binSet n b j).card : ℝ) ^ 4 / (m : ℝ) ^ 4 +
         32 * ((binSet n b j).card : ℝ) ^ 3 / (m : ℝ) ^ 3 +
         8 * ((binSet n b j).card : ℝ) ^ 2 / (m : ℝ) ^ 2)) =
      16 / (m : ℝ) ^ 4 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 4) +
        32 / (m : ℝ) ^ 3 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 3) +
        8 / (m : ℝ) ^ 2 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2) := by
    simp_rw [hA, hB, hC]
    simp_rw [Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcard2 := sum_binSet_card_sq_le (n := n) (b := b) hb hbn
  have hcard3 := sum_binSet_card_cube_le (n := n) (b := b) hb hbn
  have hcard4 := sum_binSet_card_fourth_le (n := n) (b := b) hb hbn
  have h2pow : ((n : ℝ) ^ 2) / ((m : ℝ) ^ 2) ≤ 1 := by
    have hpow : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hnm 2
    exact (div_le_one (by positivity : 0 < (m : ℝ) ^ 2)).2 hpow
  have h3pow : ((n : ℝ) ^ 3) / ((m : ℝ) ^ 3) ≤ 1 := by
    have hpow : (n : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hnm 3
    exact (div_le_one (by positivity : 0 < (m : ℝ) ^ 3)).2 hpow
  have h4pow : ((n : ℝ) ^ 4) / ((m : ℝ) ^ 4) ≤ 1 := by
    have hpow : (n : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hnm 4
    exact (div_le_one (by positivity : 0 < (m : ℝ) ^ 4)).2 hpow
  have hterm4 : 16 / (m : ℝ) ^ 4 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 4) ≤
      128 / (b : ℝ) ^ 3 := by
    calc
      16 / (m : ℝ) ^ 4 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 4)
        ≤ 16 / (m : ℝ) ^ 4 * (8 * (n : ℝ) ^ 4 / (b : ℝ) ^ 3) := by
          apply mul_le_mul_of_nonneg_left hcard4 (by positivity)
      _ = 128 * (((n : ℝ) ^ 4) / ((m : ℝ) ^ 4)) / (b : ℝ) ^ 3 := by
          field_simp [hmpos.ne', hbpos.ne']
          ring
      _ ≤ 128 / (b : ℝ) ^ 3 := by
          have hnum : 128 * (((n : ℝ) ^ 4) / ((m : ℝ) ^ 4)) ≤ 128 := by
            have := mul_le_mul_of_nonneg_left h4pow (by norm_num : (0 : ℝ) ≤ 128)
            simpa using this
          have hb3pos : 0 < (b : ℝ) ^ 3 := by positivity
          exact div_le_div_of_nonneg_right hnum hb3pos.le
  have hterm3 : 32 / (m : ℝ) ^ 3 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 3) ≤
      128 / (b : ℝ) ^ 2 := by
    calc
      32 / (m : ℝ) ^ 3 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 3)
        ≤ 32 / (m : ℝ) ^ 3 * (4 * (n : ℝ) ^ 3 / (b : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left hcard3 (by positivity)
      _ = 128 * (((n : ℝ) ^ 3) / ((m : ℝ) ^ 3)) / (b : ℝ) ^ 2 := by
          field_simp [hmpos.ne', hbpos.ne']
          ring
      _ ≤ 128 / (b : ℝ) ^ 2 := by
          have hnum : 128 * (((n : ℝ) ^ 3) / ((m : ℝ) ^ 3)) ≤ 128 := by
            have := mul_le_mul_of_nonneg_left h3pow (by norm_num : (0 : ℝ) ≤ 128)
            simpa using this
          have hb2pos : 0 < (b : ℝ) ^ 2 := by positivity
          exact div_le_div_of_nonneg_right hnum hb2pos.le
  have hterm2 : 8 / (m : ℝ) ^ 2 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2) ≤
      16 / (b : ℝ) := by
    calc
      8 / (m : ℝ) ^ 2 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2)
        ≤ 8 / (m : ℝ) ^ 2 * (2 * (n : ℝ) ^ 2 / (b : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hcard2 (by positivity)
      _ = 16 * (((n : ℝ) ^ 2) / ((m : ℝ) ^ 2)) / (b : ℝ) := by
          field_simp [hmpos.ne', hbpos.ne']
          ring
      _ ≤ 16 / (b : ℝ) := by
          have hnum : 16 * (((n : ℝ) ^ 2) / ((m : ℝ) ^ 2)) ≤ 16 := by
            have := mul_le_mul_of_nonneg_left h2pow (by norm_num : (0 : ℝ) ≤ 16)
            simpa using this
          exact div_le_div_of_nonneg_right hnum hbpos.le
  have hb3le : (128 : ℝ) / (b : ℝ) ^ 3 ≤ 128 / (b : ℝ) :=
    div_pow_le_div_self hb1 128 (by norm_num) (by norm_num)
  have hb2le : (128 : ℝ) / (b : ℝ) ^ 2 ≤ 128 / (b : ℝ) :=
    div_pow_le_div_self hb1 128 (by norm_num) (by norm_num)
  have h272 : (272 : ℝ) / (b : ℝ) ≤ 400 / (b : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) hbpos.le
  have hBIG : 16 / (m : ℝ) ^ 4 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 4) +
        32 / (m : ℝ) ^ 3 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 3) +
        8 / (m : ℝ) ^ 2 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2) ≤
      400 / (b : ℝ) := by
    have hsumle :
        (16 / (m : ℝ) ^ 4 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 4) +
          32 / (m : ℝ) ^ 3 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 3) +
          8 / (m : ℝ) ^ 2 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2)) ≤
        (128 : ℝ) / (b : ℝ) ^ 3 + 128 / (b : ℝ) ^ 2 + 16 / (b : ℝ) :=
      add_le_add (add_le_add hterm4 hterm3) hterm2
    have hmid : (128 : ℝ) / (b : ℝ) ^ 3 + 128 / (b : ℝ) ^ 2 + 16 / (b : ℝ) ≤
        (128 : ℝ) / (b : ℝ) + 128 / (b : ℝ) + 16 / (b : ℝ) :=
      add_le_add (add_le_add hb3le hb2le) (le_refl _)
    have heq : (128 : ℝ) / (b : ℝ) + 128 / (b : ℝ) + 16 / (b : ℝ) =
        (272 : ℝ) / (b : ℝ) := by ring
    calc
      16 / (m : ℝ) ^ 4 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 4) +
          32 / (m : ℝ) ^ 3 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 3) +
          8 / (m : ℝ) ^ 2 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2)
        ≤ (128 : ℝ) / (b : ℝ) ^ 3 + 128 / (b : ℝ) ^ 2 + 16 / (b : ℝ) := hsumle
      _ ≤ (128 : ℝ) / (b : ℝ) + 128 / (b : ℝ) + 16 / (b : ℝ) := hmid
      _ = (272 : ℝ) / (b : ℝ) := heq
      _ ≤ 400 / (b : ℝ) := h272
  calc
    (∑ j : Fin b, ∑ p : Equiv.Perm (Fin m), offDiagFun (x ∘ p) (binSet n b j) ^ 2)
      ≤ ∑ j : Fin b, Cperm * D *
          (16 * ((binSet n b j).card : ℝ) ^ 4 / (m : ℝ) ^ 4 +
           32 * ((binSet n b j).card : ℝ) ^ 3 / (m : ℝ) ^ 3 +
           8 * ((binSet n b j).card : ℝ) ^ 2 / (m : ℝ) ^ 2) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = Cperm * D * (∑ j : Fin b,
          (16 * ((binSet n b j).card : ℝ) ^ 4 / (m : ℝ) ^ 4 +
           32 * ((binSet n b j).card : ℝ) ^ 3 / (m : ℝ) ^ 3 +
           8 * ((binSet n b j).card : ℝ) ^ 2 / (m : ℝ) ^ 2)) := by
        rw [Finset.mul_sum]
    _ = Cperm * D *
        (16 / (m : ℝ) ^ 4 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 4) +
         32 / (m : ℝ) ^ 3 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 3) +
         8 / (m : ℝ) ^ 2 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2)) := by
        rw [hsplit]
    _ ≤ Cperm * D * (400 / (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hBIG (mul_nonneg hCperm0 hD0)
    _ = (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * momentBound A C *
        (400 / (b : ℝ)) := by simp [Cperm, D, m]


private lemma sum_perm_offDiag_bins_sq_le {n b : ℕ} {A C : ℝ} (x : Fin (n + 1) → ℝ)
    (hQ : (∑ i, x i ^ 2) ≤ C) (hs : |∑ i, x i| ≤ A) (hm : 8 ≤ n + 1)
    (hb : 0 < b) (hbn : b ≤ n) :
    (∑ p : Equiv.Perm (Fin (n + 1)),
        (∑ j : Fin b, offDiagFun (x ∘ p) (binSet n b j)) ^ 2) ≤
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * momentBound A C *
        (400 / (b : ℝ)) := by
  classical
  let m : ℕ := n + 1
  let D : ℝ := momentBound A C
  let Cperm : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  let ℓ : Fin b → ℝ := fun j => ((binSet n b j).card : ℝ)
  have hD0 : 0 ≤ D := momentBound_nonneg x hQ hs
  have hCperm0 : 0 ≤ Cperm := Nat.cast_nonneg _
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb1 : 1 ≤ b := hb
  have hnm : (n : ℝ) ≤ (m : ℝ) := by simp [m]
  have hexp : (∑ p : Equiv.Perm (Fin m),
        (∑ j : Fin b, offDiagFun (x ∘ p) (binSet n b j)) ^ 2) =
      ∑ j : Fin b, ∑ k : Fin b,
        ∑ p : Equiv.Perm (Fin m),
          offDiagFun (x ∘ p) (binSet n b j) *
            offDiagFun (x ∘ p) (binSet n b k) := by
    calc
      (∑ p : Equiv.Perm (Fin m),
          (∑ j : Fin b, offDiagFun (x ∘ p) (binSet n b j)) ^ 2)
        = ∑ p : Equiv.Perm (Fin m), ∑ j : Fin b, ∑ k : Fin b,
            offDiagFun (x ∘ p) (binSet n b j) *
              offDiagFun (x ∘ p) (binSet n b k) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ j : Fin b, ∑ k : Fin b,
            ∑ p : Equiv.Perm (Fin m),
              offDiagFun (x ∘ p) (binSet n b j) *
                offDiagFun (x ∘ p) (binSet n b k) := by
          calc
            (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b, ∑ k : Fin b,
                offDiagFun (x ∘ p) (binSet n b j) *
                  offDiagFun (x ∘ p) (binSet n b k))
              = ∑ j : Fin b, ∑ p : Equiv.Perm (Fin m), ∑ k : Fin b,
                  offDiagFun (x ∘ p) (binSet n b j) *
                    offDiagFun (x ∘ p) (binSet n b k) := by
                rw [Finset.sum_comm]
            _ = ∑ j : Fin b, ∑ k : Fin b,
                  ∑ p : Equiv.Perm (Fin m),
                    offDiagFun (x ∘ p) (binSet n b j) *
                      offDiagFun (x ∘ p) (binSet n b k) := by
                apply Finset.sum_congr rfl
                intro j _
                rw [Finset.sum_comm]
  have hterm : ∀ j k : Fin b,
      |(∑ p : Equiv.Perm (Fin m),
          offDiagFun (x ∘ p) (binSet n b j) *
            offDiagFun (x ∘ p) (binSet n b k))| ≤
        Cperm * D *
          (16 * (ℓ j) ^ 2 * (ℓ k) ^ 2 / (m : ℝ) ^ 4 +
           32 * (if j = k then (ℓ j) ^ 3 else 0) / (m : ℝ) ^ 3 +
           8 * (if j = k then (ℓ j) ^ 2 else 0) / (m : ℝ) ^ 2) := by
    intro j k
    have hcardinter : (((binSet n b j) ∩ (binSet n b k)).card : ℝ) =
        if j = k then ℓ j else 0 := by
      by_cases hjk : j = k
      · subst k
        simp [ℓ]
      · have hdisj := binSet_disjoint (n := n) (b := b) hjk
        have hempty : binSet n b j ∩ binSet n b k = ∅ :=
          Finset.disjoint_iff_inter_eq_empty.mp hdisj
        simp [ℓ, hjk, hempty]
    have h0 := abs_sum_perm_offDiagFun_mul_le (m := m) x hQ hs hm
      (binSet n b j) (binSet n b k)
    have h1 : |(∑ p : Equiv.Perm (Fin m),
          offDiagFun (x ∘ p) (binSet n b j) *
            offDiagFun (x ∘ p) (binSet n b k))| ≤
        Cperm * D *
          (16 * (ℓ j) ^ 2 * (ℓ k) ^ 2 / (m : ℝ) ^ 4 +
           32 * (ℓ j) * (ℓ k) * (((binSet n b j) ∩ (binSet n b k)).card : ℝ) /
              (m : ℝ) ^ 3 +
           8 * (((binSet n b j) ∩ (binSet n b k)).card : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
      simpa [Cperm, D, m, ℓ] using h0
    rw [hcardinter] at h1
    by_cases hjk : j = k
    · subst k
      have hpow3 : 32 * ℓ j * ℓ j * ℓ j = 32 * (ℓ j) ^ 3 := by ring
      simpa [hpow3] using h1
    · have hzero : (if j = k then ℓ j else 0) = 0 := by simp [hjk]
      have hpow0 : (if j = k then (ℓ j) ^ 3 else 0) = 0 := by simp [hjk]
      have hpow02 : (if j = k then (ℓ j) ^ 2 else 0) = 0 := by simp [hjk]
      simpa [hzero, hpow0, hpow02] using h1
  have hsum_abs : (∑ p : Equiv.Perm (Fin m),
        (∑ j : Fin b, offDiagFun (x ∘ p) (binSet n b j)) ^ 2) ≤
      ∑ j : Fin b, ∑ k : Fin b,
        Cperm * D *
          (16 * (ℓ j) ^ 2 * (ℓ k) ^ 2 / (m : ℝ) ^ 4 +
           32 * (if j = k then (ℓ j) ^ 3 else 0) / (m : ℝ) ^ 3 +
           8 * (if j = k then (ℓ j) ^ 2 else 0) / (m : ℝ) ^ 2) := by
    rw [hexp]
    calc
      (∑ j : Fin b, ∑ k : Fin b, ∑ p : Equiv.Perm (Fin m),
          offDiagFun (x ∘ p) (binSet n b j) *
            offDiagFun (x ∘ p) (binSet n b k))
        ≤ ∑ j : Fin b, ∑ k : Fin b,
            |(∑ p : Equiv.Perm (Fin m),
              offDiagFun (x ∘ p) (binSet n b j) *
                offDiagFun (x ∘ p) (binSet n b k))| := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro k _
          exact le_abs_self _
      _ ≤ ∑ j : Fin b, ∑ k : Fin b,
            Cperm * D *
              (16 * (ℓ j) ^ 2 * (ℓ k) ^ 2 / (m : ℝ) ^ 4 +
               32 * (if j = k then (ℓ j) ^ 3 else 0) / (m : ℝ) ^ 3 +
               8 * (if j = k then (ℓ j) ^ 2 else 0) / (m : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro k _
          exact hterm j k
  have hdiag3 : (∑ j : Fin b, ∑ k : Fin b,
      (if j = k then (ℓ j) ^ 3 else 0)) = ∑ j : Fin b, (ℓ j) ^ 3 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have : j ≠ k := Ne.symm hkj
      simp [this]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hdiag2 : (∑ j : Fin b, ∑ k : Fin b,
      (if j = k then (ℓ j) ^ 2 else 0)) = ∑ j : Fin b, (ℓ j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have : j ≠ k := Ne.symm hkj
      simp [this]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hA : (∑ j : Fin b, ∑ k : Fin b,
        16 * (ℓ j) ^ 2 * (ℓ k) ^ 2 / (m : ℝ) ^ 4) =
      16 / (m : ℝ) ^ 4 * (∑ j : Fin b, (ℓ j) ^ 2) ^ 2 := by
    have hstep : (∑ j : Fin b, ∑ k : Fin b,
          16 * (ℓ j) ^ 2 * (ℓ k) ^ 2 / (m : ℝ) ^ 4) =
        (16 / (m : ℝ) ^ 4) *
          (∑ j : Fin b, ∑ k : Fin b, (ℓ j) ^ 2 * (ℓ k) ^ 2) := by
      symm
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hstep, ← Finset.sum_mul_sum, pow_two]
  have hB : (∑ j : Fin b, ∑ k : Fin b,
        32 * (if j = k then (ℓ j) ^ 3 else 0) / (m : ℝ) ^ 3) =
      32 / (m : ℝ) ^ 3 * (∑ j : Fin b, (ℓ j) ^ 3) := by
    have hstep : (∑ j : Fin b, ∑ k : Fin b,
          32 * (if j = k then (ℓ j) ^ 3 else 0) / (m : ℝ) ^ 3) =
        (32 / (m : ℝ) ^ 3) *
          (∑ j : Fin b, ∑ k : Fin b, (if j = k then (ℓ j) ^ 3 else 0)) := by
      symm
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hstep, hdiag3]
  have hC2 : (∑ j : Fin b, ∑ k : Fin b,
        8 * (if j = k then (ℓ j) ^ 2 else 0) / (m : ℝ) ^ 2) =
      8 / (m : ℝ) ^ 2 * (∑ j : Fin b, (ℓ j) ^ 2) := by
    have hstep : (∑ j : Fin b, ∑ k : Fin b,
          8 * (if j = k then (ℓ j) ^ 2 else 0) / (m : ℝ) ^ 2) =
        (8 / (m : ℝ) ^ 2) *
          (∑ j : Fin b, ∑ k : Fin b, (if j = k then (ℓ j) ^ 2 else 0)) := by
      symm
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hstep, hdiag2]
  have hsum_eq : (∑ j : Fin b, ∑ k : Fin b,
        Cperm * D *
          (16 * (ℓ j) ^ 2 * (ℓ k) ^ 2 / (m : ℝ) ^ 4 +
           32 * (if j = k then (ℓ j) ^ 3 else 0) / (m : ℝ) ^ 3 +
           8 * (if j = k then (ℓ j) ^ 2 else 0) / (m : ℝ) ^ 2)) =
      Cperm * D *
        (16 / (m : ℝ) ^ 4 * (∑ j : Fin b, (ℓ j) ^ 2) ^ 2 +
         32 / (m : ℝ) ^ 3 * (∑ j : Fin b, (ℓ j) ^ 3) +
         8 / (m : ℝ) ^ 2 * (∑ j : Fin b, (ℓ j) ^ 2)) := by
    calc
      (∑ j : Fin b, ∑ k : Fin b,
          Cperm * D *
            (16 * (ℓ j) ^ 2 * (ℓ k) ^ 2 / (m : ℝ) ^ 4 +
             32 * (if j = k then (ℓ j) ^ 3 else 0) / (m : ℝ) ^ 3 +
             8 * (if j = k then (ℓ j) ^ 2 else 0) / (m : ℝ) ^ 2))
        = Cperm * D * (∑ j : Fin b, ∑ k : Fin b,
            (16 * (ℓ j) ^ 2 * (ℓ k) ^ 2 / (m : ℝ) ^ 4 +
             32 * (if j = k then (ℓ j) ^ 3 else 0) / (m : ℝ) ^ 3 +
             8 * (if j = k then (ℓ j) ^ 2 else 0) / (m : ℝ) ^ 2)) := by
          symm
          simp_rw [Finset.mul_sum]
      _ = Cperm * D *
            ((∑ j : Fin b, ∑ k : Fin b,
                16 * (ℓ j) ^ 2 * (ℓ k) ^ 2 / (m : ℝ) ^ 4) +
              (∑ j : Fin b, ∑ k : Fin b,
                32 * (if j = k then (ℓ j) ^ 3 else 0) / (m : ℝ) ^ 3) +
              (∑ j : Fin b, ∑ k : Fin b,
                8 * (if j = k then (ℓ j) ^ 2 else 0) / (m : ℝ) ^ 2)) := by
          congr 1
          simp_rw [Finset.sum_add_distrib]
      _ = _ := by rw [hA, hB, hC2]
  have hcard2 := sum_binSet_card_sq_le (n := n) (b := b) hb hbn
  have hcard3 := sum_binSet_card_cube_le (n := n) (b := b) hb hbn
  have hℓ2 : (∑ j : Fin b, (ℓ j) ^ 2) = ∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2 := rfl
  have hℓ3 : (∑ j : Fin b, (ℓ j) ^ 3) = ∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 3 := rfl
  have h2pow : ((n : ℝ) ^ 2) / ((m : ℝ) ^ 2) ≤ 1 := by
    have hpow : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hnm 2
    exact (div_le_one (by positivity : 0 < (m : ℝ) ^ 2)).2 hpow
  have h3pow : ((n : ℝ) ^ 3) / ((m : ℝ) ^ 3) ≤ 1 := by
    have hpow : (n : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hnm 3
    exact (div_le_one (by positivity : 0 < (m : ℝ) ^ 3)).2 hpow
  have h4pow : ((n : ℝ) ^ 4) / ((m : ℝ) ^ 4) ≤ 1 := by
    have hpow : (n : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hnm 4
    exact (div_le_one (by positivity : 0 < (m : ℝ) ^ 4)).2 hpow
  have hL1nonneg : 0 ≤ ∑ j : Fin b, (ℓ j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hL1sq : (∑ j : Fin b, (ℓ j) ^ 2) ^ 2 ≤ (2 * (n : ℝ) ^ 2 / (b : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hL1nonneg (by simpa [hℓ2] using hcard2) 2
  have htermA : 16 / (m : ℝ) ^ 4 * (∑ j : Fin b, (ℓ j) ^ 2) ^ 2 ≤
      64 / (b : ℝ) ^ 2 := by
    calc
      16 / (m : ℝ) ^ 4 * (∑ j : Fin b, (ℓ j) ^ 2) ^ 2
        ≤ 16 / (m : ℝ) ^ 4 * (2 * (n : ℝ) ^ 2 / (b : ℝ)) ^ 2 := by
          apply mul_le_mul_of_nonneg_left hL1sq (by positivity)
      _ = 64 * (((n : ℝ) ^ 4) / ((m : ℝ) ^ 4)) / (b : ℝ) ^ 2 := by
          field_simp [hmpos.ne', hbpos.ne']
          ring
      _ ≤ 64 / (b : ℝ) ^ 2 := by
          have hnum : 64 * (((n : ℝ) ^ 4) / ((m : ℝ) ^ 4)) ≤ 64 := by
            have := mul_le_mul_of_nonneg_left h4pow (by norm_num : (0 : ℝ) ≤ 64)
            simpa using this
          exact div_le_div_of_nonneg_right hnum (by positivity)
  have htermB : 32 / (m : ℝ) ^ 3 * (∑ j : Fin b, (ℓ j) ^ 3) ≤
      128 / (b : ℝ) ^ 2 := by
    calc
      32 / (m : ℝ) ^ 3 * (∑ j : Fin b, (ℓ j) ^ 3)
        ≤ 32 / (m : ℝ) ^ 3 * (4 * (n : ℝ) ^ 3 / (b : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left (by simpa [hℓ3] using hcard3) (by positivity)
      _ = 128 * (((n : ℝ) ^ 3) / ((m : ℝ) ^ 3)) / (b : ℝ) ^ 2 := by
          field_simp [hmpos.ne', hbpos.ne']
          ring
      _ ≤ 128 / (b : ℝ) ^ 2 := by
          have hnum : 128 * (((n : ℝ) ^ 3) / ((m : ℝ) ^ 3)) ≤ 128 := by
            have := mul_le_mul_of_nonneg_left h3pow (by norm_num : (0 : ℝ) ≤ 128)
            simpa using this
          exact div_le_div_of_nonneg_right hnum (by positivity)
  have htermC : 8 / (m : ℝ) ^ 2 * (∑ j : Fin b, (ℓ j) ^ 2) ≤
      16 / (b : ℝ) := by
    calc
      8 / (m : ℝ) ^ 2 * (∑ j : Fin b, (ℓ j) ^ 2)
        ≤ 8 / (m : ℝ) ^ 2 * (2 * (n : ℝ) ^ 2 / (b : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (by simpa [hℓ2] using hcard2) (by positivity)
      _ = 16 * (((n : ℝ) ^ 2) / ((m : ℝ) ^ 2)) / (b : ℝ) := by
          field_simp [hmpos.ne', hbpos.ne']
          ring
      _ ≤ 16 / (b : ℝ) := by
          have hnum : 16 * (((n : ℝ) ^ 2) / ((m : ℝ) ^ 2)) ≤ 16 := by
            have := mul_le_mul_of_nonneg_left h2pow (by norm_num : (0 : ℝ) ≤ 16)
            simpa using this
          exact div_le_div_of_nonneg_right hnum hbpos.le
  have h64le : (64 : ℝ) / (b : ℝ) ^ 2 ≤ 64 / (b : ℝ) :=
    div_pow_le_div_self hb1 64 (by norm_num) (by norm_num)
  have h128le : (128 : ℝ) / (b : ℝ) ^ 2 ≤ 128 / (b : ℝ) :=
    div_pow_le_div_self hb1 128 (by norm_num) (by norm_num)
  have h208 : (208 : ℝ) / (b : ℝ) ≤ 400 / (b : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) hbpos.le
  have hBIG : 16 / (m : ℝ) ^ 4 * (∑ j : Fin b, (ℓ j) ^ 2) ^ 2 +
        32 / (m : ℝ) ^ 3 * (∑ j : Fin b, (ℓ j) ^ 3) +
        8 / (m : ℝ) ^ 2 * (∑ j : Fin b, (ℓ j) ^ 2) ≤
      400 / (b : ℝ) := by
    have hsumle :
        (16 / (m : ℝ) ^ 4 * (∑ j : Fin b, (ℓ j) ^ 2) ^ 2 +
          32 / (m : ℝ) ^ 3 * (∑ j : Fin b, (ℓ j) ^ 3) +
          8 / (m : ℝ) ^ 2 * (∑ j : Fin b, (ℓ j) ^ 2)) ≤
        (64 : ℝ) / (b : ℝ) ^ 2 + 128 / (b : ℝ) ^ 2 + 16 / (b : ℝ) :=
      add_le_add (add_le_add htermA htermB) htermC
    have hmid : (64 : ℝ) / (b : ℝ) ^ 2 + 128 / (b : ℝ) ^ 2 + 16 / (b : ℝ) ≤
        (64 : ℝ) / (b : ℝ) + 128 / (b : ℝ) + 16 / (b : ℝ) :=
      add_le_add (add_le_add h64le h128le) (le_refl _)
    have heq : (64 : ℝ) / (b : ℝ) + 128 / (b : ℝ) + 16 / (b : ℝ) =
        (208 : ℝ) / (b : ℝ) := by ring
    calc
      16 / (m : ℝ) ^ 4 * (∑ j : Fin b, (ℓ j) ^ 2) ^ 2 +
          32 / (m : ℝ) ^ 3 * (∑ j : Fin b, (ℓ j) ^ 3) +
          8 / (m : ℝ) ^ 2 * (∑ j : Fin b, (ℓ j) ^ 2)
        ≤ (64 : ℝ) / (b : ℝ) ^ 2 + 128 / (b : ℝ) ^ 2 + 16 / (b : ℝ) := hsumle
      _ ≤ (64 : ℝ) / (b : ℝ) + 128 / (b : ℝ) + 16 / (b : ℝ) := hmid
      _ = (208 : ℝ) / (b : ℝ) := heq
      _ ≤ 400 / (b : ℝ) := h208
  calc
    (∑ p : Equiv.Perm (Fin m),
        (∑ j : Fin b, offDiagFun (x ∘ p) (binSet n b j)) ^ 2)
      ≤ ∑ j : Fin b, ∑ k : Fin b,
          Cperm * D *
            (16 * (ℓ j) ^ 2 * (ℓ k) ^ 2 / (m : ℝ) ^ 4 +
             32 * (if j = k then (ℓ j) ^ 3 else 0) / (m : ℝ) ^ 3 +
             8 * (if j = k then (ℓ j) ^ 2 else 0) / (m : ℝ) ^ 2) := hsum_abs
    _ = Cperm * D *
        (16 / (m : ℝ) ^ 4 * (∑ j : Fin b, (ℓ j) ^ 2) ^ 2 +
         32 / (m : ℝ) ^ 3 * (∑ j : Fin b, (ℓ j) ^ 3) +
         8 / (m : ℝ) ^ 2 * (∑ j : Fin b, (ℓ j) ^ 2)) := hsum_eq
    _ ≤ Cperm * D * (400 / (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hBIG (mul_nonneg hCperm0 hD0)
    _ = (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * momentBound A C *
        (400 / (b : ℝ)) := by simp [Cperm, D, m]


private lemma sum_pair_const {α : Type*} [DecidableEq α] (s : Finset α) (c : ℝ) :
    (∑ _i ∈ s, ∑ _l ∈ s, c) = (s.card : ℝ) ^ 2 * c := by
  simp [Finset.sum_const, nsmul_eq_mul, pow_two]
  ring

private lemma sum_perm_sq_entries_offDiag_bins_le {n b : ℕ} {A C : ℝ}
    (y : Fin (n + 1) → ℝ) (hQ : (∑ i, y i ^ 2) ≤ C) (hs : |∑ i, y i| ≤ A)
    (hm : 8 ≤ n + 1) (hb : 0 < b) (hbn : b ≤ n) :
    (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
        offDiagFun (fun i => (y ∘ p) i ^ 2) (binSet n b j)) ≤
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * momentBound A C *
        (8 / (b : ℝ)) := by
  classical
  let m : ℕ := n + 1
  let D : ℝ := momentBound A C
  let Cperm : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hD0 : 0 ≤ D := momentBound_nonneg y hQ hs
  have hCperm0 : 0 ≤ Cperm := Nat.cast_nonneg _
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hnm : (n : ℝ) ≤ (m : ℝ) := by simp [m]
  rw [Finset.sum_comm]
  have hterm : ∀ j : Fin b,
      (∑ p : Equiv.Perm (Fin m),
          offDiagFun (fun i => (y ∘ p) i ^ 2) (binSet n b j)) ≤
        Cperm * D *
          (4 / (m : ℝ) ^ 2 * ((binSet n b j).card : ℝ) ^ 2) := by
    intro j
    let B : Finset (Fin (n + 1)) := binSet n b j
    let ℓ : ℝ := (B.card : ℝ)
    have hexp : (∑ p : Equiv.Perm (Fin m),
          offDiagFun (fun i => (y ∘ p) i ^ 2) B) =
        ∑ i ∈ B, ∑ l ∈ B, ∑ p : Equiv.Perm (Fin m),
          if i ≠ l then y (p i) ^ 2 * y (p l) ^ 2 else 0 := by
      calc
        (∑ p : Equiv.Perm (Fin m),
            offDiagFun (fun i => (y ∘ p) i ^ 2) B)
          = ∑ p : Equiv.Perm (Fin m), ∑ i ∈ B, ∑ l ∈ B,
              (if i ≠ l then (y ∘ p) i ^ 2 * (y ∘ p) l ^ 2 else 0) := by
              apply Finset.sum_congr rfl
              intro p _
              rfl
        _ = ∑ i ∈ B, ∑ l ∈ B, ∑ p : Equiv.Perm (Fin m),
              (if i ≠ l then (y ∘ p) i ^ 2 * (y ∘ p) l ^ 2 else 0) := by
              calc
                (∑ p : Equiv.Perm (Fin m), ∑ i ∈ B, ∑ l ∈ B,
                    (if i ≠ l then (y ∘ p) i ^ 2 * (y ∘ p) l ^ 2 else 0))
                  = ∑ i ∈ B, ∑ p : Equiv.Perm (Fin m), ∑ l ∈ B,
                      (if i ≠ l then (y ∘ p) i ^ 2 * (y ∘ p) l ^ 2 else 0) := by
                      rw [Finset.sum_comm]
                _ = ∑ i ∈ B, ∑ l ∈ B, ∑ p : Equiv.Perm (Fin m),
                      (if i ≠ l then (y ∘ p) i ^ 2 * (y ∘ p) l ^ 2 else 0) := by
                      apply Finset.sum_congr rfl
                      intro i _
                      rw [Finset.sum_comm]
        _ = ∑ i ∈ B, ∑ l ∈ B, ∑ p : Equiv.Perm (Fin m),
              (if i ≠ l then y (p i) ^ 2 * y (p l) ^ 2 else 0) := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro l _
              apply Finset.sum_congr rfl
              intro p _
              simp [Function.comp_apply]
    have hpair : ∀ i l : Fin (n + 1),
        (∑ p : Equiv.Perm (Fin m),
          if i ≠ l then y (p i) ^ 2 * y (p l) ^ 2 else 0) ≤
          Cperm * D * (4 / (m : ℝ) ^ 2) := by
      intro i l
      have hbound_nonneg : 0 ≤ Cperm * D * (4 / (m : ℝ) ^ 2) := by
        exact mul_nonneg (mul_nonneg hCperm0 hD0) (by positivity)
      by_cases hil : i = l
      · subst l
        have hzero : (∑ p : Equiv.Perm (Fin m),
            if i ≠ i then y (p i) ^ 2 * y (p i) ^ 2 else 0) = 0 := by simp
        rw [hzero]
        exact hbound_nonneg
      · have hsum : (∑ p : Equiv.Perm (Fin m),
            if i ≠ l then y (p i) ^ 2 * y (p l) ^ 2 else 0) =
            ∑ p : Equiv.Perm (Fin m), y (p i) ^ 2 * y (p l) ^ 2 := by
          apply Finset.sum_congr rfl
          intro p _
          simp [hil]
        rw [hsum]
        have hb := sum_perm_sq_pair_le (m := m) (A := A) (C := C) y hQ hs hm hil
        have hle := (abs_le.mp hb).2
        simpa [Cperm, D] using hle
    calc
      (∑ p : Equiv.Perm (Fin m),
          offDiagFun (fun i => (y ∘ p) i ^ 2) B)
        = ∑ i ∈ B, ∑ l ∈ B, ∑ p : Equiv.Perm (Fin m),
            (if i ≠ l then y (p i) ^ 2 * y (p l) ^ 2 else 0) := hexp
      _ ≤ ∑ i ∈ B, ∑ l ∈ B, Cperm * D * (4 / (m : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro l _
          exact hpair i l
      _ = Cperm * D * (4 / (m : ℝ) ^ 2) * ℓ ^ 2 := by
          rw [sum_pair_const]
          ring
      _ = Cperm * D * (4 / (m : ℝ) ^ 2 * ((binSet n b j).card : ℝ) ^ 2) := by
          dsimp [ℓ, B]
          ring
  have hcard2 := sum_binSet_card_sq_le (n := n) (b := b) hb hbn
  have h2pow : ((n : ℝ) ^ 2) / ((m : ℝ) ^ 2) ≤ 1 := by
    have hpow : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hnm 2
    exact (div_le_one (by positivity : 0 < (m : ℝ) ^ 2)).2 hpow
  have hBIG : 4 / (m : ℝ) ^ 2 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2) ≤
      8 / (b : ℝ) := by
    calc
      4 / (m : ℝ) ^ 2 * (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2)
        ≤ 4 / (m : ℝ) ^ 2 * (2 * (n : ℝ) ^ 2 / (b : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hcard2 (by positivity)
      _ = 8 * (((n : ℝ) ^ 2) / ((m : ℝ) ^ 2)) / (b : ℝ) := by
          field_simp [hmpos.ne', hbpos.ne']
          ring
      _ ≤ 8 / (b : ℝ) := by
          have hnum : 8 * (((n : ℝ) ^ 2) / ((m : ℝ) ^ 2)) ≤ 8 := by
            have := mul_le_mul_of_nonneg_left h2pow (by norm_num : (0 : ℝ) ≤ 8)
            simpa using this
          exact div_le_div_of_nonneg_right hnum hbpos.le
  calc
    (∑ j : Fin b, ∑ p : Equiv.Perm (Fin m),
        offDiagFun (fun i => (y ∘ p) i ^ 2) (binSet n b j))
      ≤ ∑ j : Fin b, Cperm * D *
          (4 / (m : ℝ) ^ 2 * ((binSet n b j).card : ℝ) ^ 2) :=
        Finset.sum_le_sum (fun j _ => hterm j)
    _ = Cperm * D * (4 / (m : ℝ) ^ 2 *
          (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2)) := by
        symm
        simp_rw [Finset.mul_sum]
    _ ≤ Cperm * D * (8 / (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hBIG (mul_nonneg hCperm0 hD0)
    _ = (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * momentBound A C *
        (8 / (b : ℝ)) := by simp [Cperm, D, m]

private lemma sum_perm_bins_fourth_le {n b : ℕ} {C h : ℝ} (y : Fin (n + 1) → ℝ)
    (hy : ∀ i, |y i| ≤ h) (hQ : (∑ i, y i ^ 2) ≤ C) (hb : 0 < b) :
    (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
        ∑ i ∈ binSet n b j, (y ∘ p) i ^ 4) ≤
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * (h ^ 2 * C) := by
  classical
  have hper : ∀ p : Equiv.Perm (Fin (n + 1)),
      (∑ j : Fin b, ∑ i ∈ binSet n b j, (y ∘ p) i ^ 4) ≤ h ^ 2 * C := by
    intro p
    rw [sum_binSet_eq_sum_filter (n := n) (b := b) hb (fun i => (y ∘ p) i ^ 4)]
    have hfilter : (∑ i : Fin (n + 1), if (i : ℕ) < n then (y ∘ p) i ^ 4 else 0)
        ≤ ∑ i : Fin (n + 1), (y ∘ p) i ^ 4 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (i : ℕ) < n
      · simp [hi]
      · simp [hi]
        positivity
    have hperm4 : (∑ i : Fin (n + 1), (y ∘ p) i ^ 4) = ∑ i, y i ^ 4 := by
      simpa [Function.comp] using Equiv.sum_comp p (fun i => y i ^ 4)
    have hy4 : (∑ i, y i ^ 4) ≤ h ^ 2 * (∑ i, y i ^ 2) := by
      calc
        (∑ i, y i ^ 4) = ∑ i, y i ^ 2 * y i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ ≤ ∑ i, h ^ 2 * y i ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have h1 : y i ^ 2 ≤ h ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg (y i)) (hy i) 2
            simpa [sq_abs] using this
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = h ^ 2 * (∑ i, y i ^ 2) := by rw [Finset.mul_sum]
    have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
    calc
      (∑ i : Fin (n + 1), if (i : ℕ) < n then (y ∘ p) i ^ 4 else 0)
        ≤ ∑ i : Fin (n + 1), (y ∘ p) i ^ 4 := hfilter
      _ = ∑ i, y i ^ 4 := hperm4
      _ ≤ h ^ 2 * (∑ i, y i ^ 2) := hy4
      _ ≤ h ^ 2 * C := mul_le_mul_of_nonneg_left hQ hh2
  calc
    (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
        ∑ i ∈ binSet n b j, (y ∘ p) i ^ 4)
      ≤ ∑ _p : Equiv.Perm (Fin (n + 1)), h ^ 2 * C :=
        Finset.sum_le_sum (fun p _ => hper p)
    _ = (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * (h ^ 2 * C) := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma sum_perm_diag_sq_bins_le {n b : ℕ} {A C h : ℝ} (y : Fin (n + 1) → ℝ)
    (hy : ∀ i, |y i| ≤ h) (hQ : (∑ i, y i ^ 2) ≤ C)
    (hs : |∑ i, y i| ≤ A) (hm : 8 ≤ n + 1) (hb : 0 < b) (hbn : b ≤ n) :
    (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
        (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ^ 2) ≤
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) *
        (h ^ 2 * C + momentBound A C * (8 / (b : ℝ))) := by
  classical
  have hfourth := sum_perm_bins_fourth_le (n := n) (b := b) (C := C) (h := h)
    y hy hQ hb
  have hoff := sum_perm_sq_entries_offDiag_bins_le (n := n) (b := b) (A := A) (C := C)
    y hQ hs hm hb hbn
  have hpoint : ∀ p : Equiv.Perm (Fin (n + 1)), ∀ j : Fin b,
      (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ^ 2 =
        (∑ i ∈ binSet n b j, (y ∘ p) i ^ 4) +
          offDiagFun (fun i => (y ∘ p) i ^ 2) (binSet n b j) := by
    intro p j
    have hsq := sq_sum_eq_diag_add_offDiag (f := fun i => (y ∘ p) i ^ 2)
      (B := binSet n b j)
    rw [hsq]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsum_eq : (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
        (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ^ 2) =
      (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
        ∑ i ∈ binSet n b j, (y ∘ p) i ^ 4) +
      (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
        offDiagFun (fun i => (y ∘ p) i ^ 2) (binSet n b j)) := by
    simp_rw [hpoint]
    simp_rw [Finset.sum_add_distrib]
  calc
    (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
        (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ^ 2)
      = (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
          ∑ i ∈ binSet n b j, (y ∘ p) i ^ 4) +
        (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
          offDiagFun (fun i => (y ∘ p) i ^ 2) (binSet n b j)) := hsum_eq
    _ ≤ (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * (h ^ 2 * C) +
        (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * momentBound A C *
          (8 / (b : ℝ)) := add_le_add hfourth hoff
    _ = (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) *
        (h ^ 2 * C + momentBound A C * (8 / (b : ℝ))) := by ring


private lemma sum_perm_binIncrement_fourth_le {n b : ℕ} {A C h : ℝ}
    (y : Fin (n + 1) → ℝ) (hy : ∀ i, |y i| ≤ h) (hQ : (∑ i, y i ^ 2) ≤ C)
    (hs : |∑ i, y i| ≤ A) (hm : 8 ≤ n + 1) (hb : 0 < b) (hbn : b ≤ n) :
    (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
        binIncrement (y ∘ p) b j ^ 4) ≤
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) *
        (2 * h ^ 2 * C + 816 * momentBound A C / (b : ℝ)) := by
  classical
  let m : ℕ := n + 1
  let D : ℝ := momentBound A C
  let Cperm : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hD0 : 0 ≤ D := momentBound_nonneg y hQ hs
  have hdiag := sum_perm_diag_sq_bins_le (n := n) (b := b) (A := A) (C := C) (h := h)
    y hy hQ hs hm hb hbn
  have hoff := sum_perm_offDiag_bins_energy_le (n := n) (b := b) (A := A) (C := C)
    y hQ hs hm hb hbn
  have hpoint : ∀ p : Equiv.Perm (Fin m), ∀ j : Fin b,
      binIncrement (y ∘ p) b j ^ 4 ≤
        2 * (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ^ 2 +
          2 * offDiagFun (y ∘ p) (binSet n b j) ^ 2 := by
    intro p j
    let diag : ℝ := ∑ i ∈ binSet n b j, (y ∘ p) i ^ 2
    let off : ℝ := offDiagFun (y ∘ p) (binSet n b j)
    have hsq : binIncrement (y ∘ p) b j ^ 2 = diag + off := by
      rw [binIncrement_eq_sum_binSet]
      exact sq_sum_eq_diag_add_offDiag (y ∘ p) (binSet n b j)
    have hle : (diag + off) ^ 2 ≤ 2 * diag ^ 2 + 2 * off ^ 2 := by
      nlinarith [sq_nonneg (diag - off)]
    calc
      binIncrement (y ∘ p) b j ^ 4 = (binIncrement (y ∘ p) b j ^ 2) ^ 2 := by ring
      _ = (diag + off) ^ 2 := by rw [hsq]
      _ ≤ 2 * diag ^ 2 + 2 * off ^ 2 := hle
  have hsum_eq :
      (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
        (2 * (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ^ 2 +
          2 * offDiagFun (y ∘ p) (binSet n b j) ^ 2)) =
        2 * (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
          (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ^ 2) +
        2 * (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
          offDiagFun (y ∘ p) (binSet n b j) ^ 2) := by
    have h1 : (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
        2 * (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ^ 2) =
        2 * (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
          (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ^ 2) := by
      symm
      simp_rw [Finset.mul_sum]
    have h2 : (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
        2 * offDiagFun (y ∘ p) (binSet n b j) ^ 2) =
        2 * (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
          offDiagFun (y ∘ p) (binSet n b j) ^ 2) := by
      symm
      simp_rw [Finset.mul_sum]
    rw [show (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
          (2 * (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ^ 2 +
            2 * offDiagFun (y ∘ p) (binSet n b j) ^ 2)) =
        (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
          2 * (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ^ 2) +
        (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
          2 * offDiagFun (y ∘ p) (binSet n b j) ^ 2) by
      simp_rw [Finset.sum_add_distrib]]
    rw [h1, h2]
  calc
    (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b, binIncrement (y ∘ p) b j ^ 4)
      ≤ ∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
          (2 * (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ^ 2 +
            2 * offDiagFun (y ∘ p) (binSet n b j) ^ 2) := by
        apply Finset.sum_le_sum
        intro p _
        apply Finset.sum_le_sum
        intro j _
        exact hpoint p j
    _ = 2 * (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
          (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ^ 2) +
        2 * (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
          offDiagFun (y ∘ p) (binSet n b j) ^ 2) := hsum_eq
    _ ≤ 2 * (Cperm * (h ^ 2 * C + D * (8 / (b : ℝ)))) +
        2 * (Cperm * D * (400 / (b : ℝ))) := by
        have h1 := mul_le_mul_of_nonneg_left hdiag (by norm_num : (0 : ℝ) ≤ 2)
        have h2 := mul_le_mul_of_nonneg_left hoff (by norm_num : (0 : ℝ) ≤ 2)
        simpa [Cperm, D] using add_le_add h1 h2
    _ = Cperm * (2 * h ^ 2 * C + 816 * D / (b : ℝ)) := by ring
    _ = (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) *
        (2 * h ^ 2 * C + 816 * momentBound A C / (b : ℝ)) := by simp [Cperm, D, m]

private lemma sum_ite_mem_binSet_le_one {n b : ℕ} (hb : 0 < b) (i : Fin (n + 1)) :
    (∑ j : Fin b, if i ∈ binSet n b j then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases hi : (i : ℕ) < n
  · obtain ⟨j0, hj0, huniq⟩ := exists_unique_binSet_of_lt (n := n) (b := b) hb i hi
    rw [Finset.sum_eq_single j0]
    · simp [hj0]
    · intro j _ hjne
      have hji : i ∉ binSet n b j := by
        intro hmem
        exact hjne (huniq j hmem)
      simp [hji]
    · intro hjnot
      exact False.elim (hjnot (Finset.mem_univ j0))
  · have hzero : ∀ j : Fin b, i ∉ binSet n b j := by
      intro j hmem
      rw [mem_binSet_iff] at hmem
      have hle := binHi_le_n (n := n) hb j
      omega
    simp [hzero]

private lemma sum_perm_indicator_mem_mul_sq {m : ℕ} (x : Fin m → ℝ)
    (G : Finset (Fin m)) (hG : ∀ a ∈ G, x a = 0) {i r : Fin m} (hir : i ≠ r)
    (hm : 2 ≤ m) :
    (∑ p : Equiv.Perm (Fin m), if p r ∈ G then x (p i) ^ 2 else 0) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        ((G.card : ℝ) * (∑ a, x a ^ 2)) /
        ((m : ℝ) * ((m : ℝ) - 1)) := by
  classical
  let a : Fin 2 → Fin m := ![i, r]
  have ha : Function.Injective a := by
    rw [injective_fin_two_iff]
    simp [a, hir]
  have hcard : 0 < (injTuples m 2).card := by
    rw [card_injTuples_two]
    have h1 : 0 < m := by omega
    have h2 : 0 < m - 1 := by omega
    exact Nat.mul_pos h1 h2
  have hsum := sum_perm_inj_eq (fun f : Fin 2 → Fin m =>
      if f 1 ∈ G then x (f 0) ^ 2 else 0) a ha hcard
  have hnum : (∑ f : Fin 2 → Fin m,
      if Function.Injective f then (if f 1 ∈ G then x (f 0) ^ 2 else 0) else 0) =
      (G.card : ℝ) * (∑ a, x a ^ 2) := by
    rw [sum_fun_fin_two]
    have hstep : ∀ a b : Fin m,
        (if Function.Injective (![a, b] : Fin 2 → Fin m) then
          (if b ∈ G then x a ^ 2 else 0) else 0) =
        (if a ≠ b then (if b ∈ G then x a ^ 2 else 0) else 0) := by
      intro a b
      have hiff : Function.Injective (![a, b] : Fin 2 → Fin m) ↔ a ≠ b := by
        rw [injective_fin_two_iff]
        simp
      by_cases hab : a = b <;> simp [hiff, hab]
    have hstep_sum : (∑ a : Fin m, ∑ b : Fin m,
          (if Function.Injective (![a, b] : Fin 2 → Fin m) then
            (if b ∈ G then x a ^ 2 else 0) else 0)) =
        ∑ b : Fin m, ∑ a : Fin m,
          (if a ≠ b then (if b ∈ G then x a ^ 2 else 0) else 0) := by
      calc
        (∑ a : Fin m, ∑ b : Fin m,
            (if Function.Injective (![a, b] : Fin 2 → Fin m) then
              (if b ∈ G then x a ^ 2 else 0) else 0))
          = ∑ a : Fin m, ∑ b : Fin m,
              (if a ≠ b then (if b ∈ G then x a ^ 2 else 0) else 0) := by
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            exact hstep a b
        _ = ∑ b : Fin m, ∑ a : Fin m,
              (if a ≠ b then (if b ∈ G then x a ^ 2 else 0) else 0) := by
            rw [Finset.sum_comm]
    have hsimp : (∑ a : Fin m, ∑ b : Fin m,
          (if Function.Injective (![a, b] : Fin 2 → Fin m) then
            (if (![a, b] : Fin 2 → Fin m) 1 ∈ G then
              x ((![a, b] : Fin 2 → Fin m) 0) ^ 2 else 0) else 0)) =
        ∑ a : Fin m, ∑ b : Fin m,
          (if Function.Injective (![a, b] : Fin 2 → Fin m) then
            (if b ∈ G then x a ^ 2 else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp
    rw [hsimp, hstep_sum]
    have hinner : ∀ b : Fin m,
        (∑ a : Fin m, if a ≠ b then (if b ∈ G then x a ^ 2 else 0) else 0) =
          if b ∈ G then (∑ a : Fin m, x a ^ 2) else 0 := by
      intro b
      by_cases hb : b ∈ G
      · simp only [hb, ite_true]
        calc
          (∑ a : Fin m, if a ≠ b then x a ^ 2 else 0) =
              (∑ a : Fin m, x a ^ 2) - x b ^ 2 := sum_ite_ne_one (fun a => x a ^ 2) b
          _ = ∑ a : Fin m, x a ^ 2 := by rw [hG b hb]; ring
      · simp [hb]
    simp_rw [hinner]
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ.filter (fun b : Fin m => b ∈ G)) = G := by
      ext b
      simp
    rw [hfilter]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcard2 : ((injTuples m 2).card : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    rw [card_injTuples_two]
    have hm1 : 1 ≤ m := by omega
    rw [Nat.cast_mul, Nat.cast_sub hm1]
    norm_num
  calc
    (∑ p : Equiv.Perm (Fin m), if p r ∈ G then x (p i) ^ 2 else 0)
      = ∑ p : Equiv.Perm (Fin m),
          (if (fun t : Fin 2 => p (a t)) 1 ∈ G then
            x ((fun t : Fin 2 => p (a t)) 0) ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        simp [a]
    _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
          (∑ f : Fin 2 → Fin m,
            if Function.Injective f then (if f 1 ∈ G then x (f 0) ^ 2 else 0) else 0) /
          ((injTuples m 2).card : ℝ) := hsum
    _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
          ((G.card : ℝ) * (∑ a, x a ^ 2)) /
          ((m : ℝ) * ((m : ℝ) - 1)) := by
        rw [hnum, hcard2]


private lemma sum_perm_indicator_mem_mul_sq_diag {m : ℕ} (x : Fin m → ℝ)
    (G : Finset (Fin m)) (hG : ∀ a ∈ G, x a = 0) (i : Fin m) :
    (∑ p : Equiv.Perm (Fin m), if p i ∈ G then x (p i) ^ 2 else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro p _
  by_cases h : p i ∈ G
  · have hx : x (p i) = 0 := hG (p i) h
    simp [h, hx]
  · simp [h]

private lemma diag_le_marked_diag_term {n b : ℕ} (f : Fin (n + 1) → ℝ)
    (p : Equiv.Perm (Fin (n + 1))) (G : Finset (Fin (n + 1))) (j : Fin b) :
    (if ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j then
      ∑ i ∈ binSet n b j, f i ^ 2 else 0) ≤
      ∑ i ∈ binSet n b j, ∑ r ∈ binSet n b j,
        if p r ∈ G then f i ^ 2 else 0 := by
  classical
  by_cases hmark : ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j
  · have hif : (if ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j then
        ∑ i ∈ binSet n b j, f i ^ 2 else 0) =
        ∑ i ∈ binSet n b j, f i ^ 2 := by simp [hmark]
    rw [hif]
    obtain ⟨i0, hi0G, hi0B⟩ := hmark
    apply Finset.sum_le_sum
    intro i _
    calc
      f i ^ 2 = (if p i0 ∈ G then f i ^ 2 else 0) := by simp [hi0G]
      _ ≤ ∑ r ∈ binSet n b j, (if p r ∈ G then f i ^ 2 else 0) := by
        apply Finset.single_le_sum (s := binSet n b j)
          (f := fun r => if p r ∈ G then f i ^ 2 else 0)
        · intro r _
          by_cases hr : p r ∈ G
          · simp [hr, sq_nonneg]
          · simp [hr]
        · exact hi0B
  · have hif : (if ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j then
        ∑ i ∈ binSet n b j, f i ^ 2 else 0) = 0 := by simp [hmark]
    rw [hif]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro r _
    by_cases hr : p r ∈ G
    · simp [hr, sq_nonneg]
    · simp [hr]

private lemma marked_diag_le_sum {n b : ℕ} (f : Fin (n + 1) → ℝ)
    (p : Equiv.Perm (Fin (n + 1))) (G : Finset (Fin (n + 1))) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
        ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
      ∑ i ∈ binSet n b j, f i ^ 2) ≤
      ∑ j : Fin b, ∑ i ∈ binSet n b j, ∑ r ∈ binSet n b j,
        if p r ∈ G then f i ^ 2 else 0 := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  exact diag_le_marked_diag_term f p G j

private lemma sum_perm_marked_diag_le {n b : ℕ} {C Cmax : ℝ} (y : Fin (n + 1) → ℝ)
    (G : Finset (Fin (n + 1))) (N : ℕ) (hC : C ≤ Cmax) (hCmax0 : 0 ≤ Cmax)
    (hb : 0 < b) (hbn : b ≤ n) (hm : 8 ≤ n + 1)
    (hG : ∀ i ∈ G, y i = 0) (hQ : (∑ i, y i ^ 2) ≤ C) (hGcard : G.card ≤ N) :
    (∑ p : Equiv.Perm (Fin (n + 1)),
        ∑ j ∈ Finset.univ.filter (fun j : Fin b =>
          ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
          ∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) ≤
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) *
        (2 * (N : ℝ) * Cmax / (b : ℝ)) := by
  classical
  let m : ℕ := n + 1
  let Cperm : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  have hCperm0 : 0 ≤ Cperm := Nat.cast_nonneg _
  have hmR : (m : ℝ) = (n : ℝ) + 1 := by simp [m]
  have hmsub : (m : ℝ) - 1 = (n : ℝ) := by linarith
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm2 : 2 ≤ m := by omega
  have hnpos_nat : 0 < n := lt_of_lt_of_le hb hbn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos_nat
  have hdenpos : 0 < (m : ℝ) * ((m : ℝ) - 1) := by
    rw [hmsub, hmR]
    exact mul_pos (by linarith) hnpos
  have hratio : ((n : ℝ) ^ 2) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 := by
    rw [div_le_one hdenpos, hmsub, hmR]
    nlinarith [hn0]
  have hbound_nonneg :
      0 ≤ Cperm * ((N : ℝ) * Cmax) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    apply div_nonneg _ hdenpos.le
    exact mul_nonneg hCperm0 (mul_nonneg (Nat.cast_nonneg N) hCmax0)
  have hQle : (∑ a, y a ^ 2) ≤ Cmax := hQ.trans hC
  have hQ0 : 0 ≤ ∑ a : Fin m, y a ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hGle : (G.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hGcard
  have hmulGQ : (G.card : ℝ) * (∑ a : Fin m, y a ^ 2) ≤ (N : ℝ) * Cmax :=
    mul_le_mul hGle hQle hQ0 (Nat.cast_nonneg N)
  have hpair : ∀ i r : Fin m,
      (∑ p : Equiv.Perm (Fin m), if p r ∈ G then y (p i) ^ 2 else 0) ≤
        Cperm * ((N : ℝ) * Cmax) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro i r
    by_cases hir : i = r
    · subst r
      rw [sum_perm_indicator_mem_mul_sq_diag y G hG i]
      exact hbound_nonneg
    · rw [sum_perm_indicator_mem_mul_sq y G hG hir hm2]
      have hnum : Cperm * ((G.card : ℝ) * (∑ a : Fin m, y a ^ 2)) ≤
          Cperm * ((N : ℝ) * Cmax) :=
        mul_le_mul_of_nonneg_left hmulGQ hCperm0
      exact div_le_div_of_nonneg_right hnum hdenpos.le
  have hswap1 : (∑ p : Equiv.Perm (Fin m),
        ∑ j : Fin b, ∑ i ∈ binSet n b j, ∑ r ∈ binSet n b j,
          (if p r ∈ G then (y ∘ p) i ^ 2 else 0)) =
      ∑ j : Fin b, ∑ i ∈ binSet n b j, ∑ r ∈ binSet n b j,
        ∑ p : Equiv.Perm (Fin m), (if p r ∈ G then (y ∘ p) i ^ 2 else 0) := by
    calc
      (∑ p : Equiv.Perm (Fin m), ∑ j : Fin b, ∑ i ∈ binSet n b j,
          ∑ r ∈ binSet n b j, (if p r ∈ G then (y ∘ p) i ^ 2 else 0))
        = ∑ j : Fin b, ∑ p : Equiv.Perm (Fin m), ∑ i ∈ binSet n b j,
            ∑ r ∈ binSet n b j, (if p r ∈ G then (y ∘ p) i ^ 2 else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ j : Fin b, ∑ i ∈ binSet n b j, ∑ p : Equiv.Perm (Fin m),
            ∑ r ∈ binSet n b j, (if p r ∈ G then (y ∘ p) i ^ 2 else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_comm]
      _ = ∑ j : Fin b, ∑ i ∈ binSet n b j, ∑ r ∈ binSet n b j,
            ∑ p : Equiv.Perm (Fin m), (if p r ∈ G then (y ∘ p) i ^ 2 else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
  have hswap2 : (∑ j : Fin b, ∑ i ∈ binSet n b j, ∑ r ∈ binSet n b j,
        ∑ p : Equiv.Perm (Fin m), (if p r ∈ G then (y ∘ p) i ^ 2 else 0)) =
      ∑ j : Fin b, ∑ i ∈ binSet n b j, ∑ r ∈ binSet n b j,
        ∑ p : Equiv.Perm (Fin m), (if p r ∈ G then y (p i) ^ 2 else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro p _
    simp [Function.comp_apply]
  have hcard2 := sum_binSet_card_sq_le (n := n) (b := b) hb hbn
  have hsum_pair : (∑ j : Fin b, ∑ i ∈ binSet n b j, ∑ r ∈ binSet n b j,
        Cperm * ((N : ℝ) * Cmax) / ((m : ℝ) * ((m : ℝ) - 1))) =
      Cperm * ((N : ℝ) * Cmax) / ((m : ℝ) * ((m : ℝ) - 1)) *
        (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2) := by
    calc
      (∑ j : Fin b, ∑ i ∈ binSet n b j, ∑ r ∈ binSet n b j,
          Cperm * ((N : ℝ) * Cmax) / ((m : ℝ) * ((m : ℝ) - 1)))
        = ∑ j : Fin b, (Cperm * ((N : ℝ) * Cmax) /
            ((m : ℝ) * ((m : ℝ) - 1))) * ((binSet n b j).card : ℝ) ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          rw [sum_pair_const]
          ring
      _ = (Cperm * ((N : ℝ) * Cmax) / ((m : ℝ) * ((m : ℝ) - 1))) *
            (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
  have hBIG : Cperm * ((N : ℝ) * Cmax) / ((m : ℝ) * ((m : ℝ) - 1)) *
        (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2) ≤
      Cperm * (2 * (N : ℝ) * Cmax / (b : ℝ)) := by
    calc
      Cperm * ((N : ℝ) * Cmax) / ((m : ℝ) * ((m : ℝ) - 1)) *
          (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2)
        ≤ Cperm * ((N : ℝ) * Cmax) / ((m : ℝ) * ((m : ℝ) - 1)) *
            (2 * (n : ℝ) ^ 2 / (b : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hcard2
          exact div_nonneg (mul_nonneg hCperm0 (mul_nonneg (Nat.cast_nonneg N) hCmax0)) hdenpos.le
      _ = 2 * (Cperm * ((N : ℝ) * Cmax) *
            (((n : ℝ) ^ 2) / ((m : ℝ) * ((m : ℝ) - 1)))) / (b : ℝ) := by
          field_simp [hbpos.ne', hdenpos.ne']
      _ ≤ 2 * (Cperm * ((N : ℝ) * Cmax)) / (b : ℝ) := by
          have hnum : Cperm * ((N : ℝ) * Cmax) *
              (((n : ℝ) ^ 2) / ((m : ℝ) * ((m : ℝ) - 1))) ≤
              Cperm * ((N : ℝ) * Cmax) := by
            have h0 : 0 ≤ Cperm * ((N : ℝ) * Cmax) :=
              mul_nonneg hCperm0 (mul_nonneg (Nat.cast_nonneg N) hCmax0)
            have := mul_le_mul_of_nonneg_left hratio h0
            simpa using this
          have := mul_le_mul_of_nonneg_left hnum (by norm_num : (0 : ℝ) ≤ 2)
          exact div_le_div_of_nonneg_right this hbpos.le
      _ = Cperm * (2 * (N : ℝ) * Cmax / (b : ℝ)) := by ring
  calc
    (∑ p : Equiv.Perm (Fin (n + 1)),
        ∑ j ∈ Finset.univ.filter (fun j : Fin b =>
          ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
          ∑ i ∈ binSet n b j, (y ∘ p) i ^ 2)
      ≤ ∑ p : Equiv.Perm (Fin m), ∑ j : Fin b,
          ∑ i ∈ binSet n b j, ∑ r ∈ binSet n b j,
            (if p r ∈ G then (y ∘ p) i ^ 2 else 0) :=
        Finset.sum_le_sum (fun p _ => marked_diag_le_sum (y ∘ p) p G)
    _ = ∑ j : Fin b, ∑ i ∈ binSet n b j, ∑ r ∈ binSet n b j,
          ∑ p : Equiv.Perm (Fin m), (if p r ∈ G then (y ∘ p) i ^ 2 else 0) := hswap1
    _ = ∑ j : Fin b, ∑ i ∈ binSet n b j, ∑ r ∈ binSet n b j,
          ∑ p : Equiv.Perm (Fin m), (if p r ∈ G then y (p i) ^ 2 else 0) := hswap2
    _ ≤ ∑ j : Fin b, ∑ i ∈ binSet n b j, ∑ r ∈ binSet n b j,
          Cperm * ((N : ℝ) * Cmax) / ((m : ℝ) * ((m : ℝ) - 1)) := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro r _
        exact hpair i r
    _ = Cperm * ((N : ℝ) * Cmax) / ((m : ℝ) * ((m : ℝ) - 1)) *
          (∑ j : Fin b, ((binSet n b j).card : ℝ) ^ 2) := hsum_pair
    _ ≤ Cperm * (2 * (N : ℝ) * Cmax / (b : ℝ)) := hBIG
    _ = (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) *
          (2 * (N : ℝ) * Cmax / (b : ℝ)) := by simp [Cperm, m]


private lemma marked_off_le {n b : ℕ} (hb : 0 < b) (f : Fin (n + 1) → ℝ)
    (p : Equiv.Perm (Fin (n + 1))) (G : Finset (Fin (n + 1))) {ε : ℝ} (hε : 0 < ε) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
        ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
      |offDiagFun f (binSet n b j)|) ≤
      (G.card : ℝ) *
        (ε + (1 / ε) * ∑ j : Fin b, offDiagFun f (binSet n b j) ^ 2) := by
  classical
  let S : Finset (Fin (n + 1)) := G.image p.symm
  let off : Fin b → ℝ := fun j => offDiagFun f (binSet n b j)
  have hS_mem : ∀ i : Fin (n + 1), i ∈ S ↔ p i ∈ G := by
    intro i
    constructor
    · intro hi
      rcases Finset.mem_image.mp hi with ⟨b, hbG, rfl⟩
      simpa using hbG
    · intro hi
      exact Finset.mem_image.mpr ⟨p i, hi, by simp⟩
  have hScard : S.card = G.card := Finset.card_image_of_injective _ p.symm.injective
  have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
        ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j), |off j|) ≤
      ∑ i ∈ S, ∑ j : Fin b, if i ∈ binSet n b j then |off j| else 0 := by
    rw [Finset.sum_filter]
    calc
      (∑ j : Fin b,
          if (∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j) then |off j| else 0)
        ≤ ∑ j : Fin b, ∑ i ∈ S,
            if i ∈ binSet n b j then |off j| else 0 := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hm : ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j
          · simp only [hm, ite_true]
            obtain ⟨i0, hi0G, hi0B⟩ := hm
            have hi0S : i0 ∈ S := (hS_mem i0).mpr hi0G
            have hsingle : (if i0 ∈ binSet n b j then |off j| else 0) = |off j| := by
              simp [hi0B]
            calc
              |off j| = (if i0 ∈ binSet n b j then |off j| else 0) := hsingle.symm
              _ ≤ ∑ i ∈ S, (if i ∈ binSet n b j then |off j| else 0) := by
                apply Finset.single_le_sum (s := S)
                  (f := fun i => if i ∈ binSet n b j then |off j| else 0)
                · intro i _
                  by_cases hi : i ∈ binSet n b j
                  · simp [hi, abs_nonneg]
                  · simp [hi]
                · exact hi0S
          · simp only [hm, ite_false]
            apply Finset.sum_nonneg
            intro i _
            by_cases hi : i ∈ binSet n b j
            · simp [hi, abs_nonneg]
            · simp [hi]
      _ = ∑ i ∈ S, ∑ j : Fin b, if i ∈ binSet n b j then |off j| else 0 :=
          Finset.sum_comm
  have h2 : ∀ i : Fin (n + 1),
      (∑ j : Fin b, if i ∈ binSet n b j then |off j| else 0) ≤
        ε + (1 / ε) * (∑ j : Fin b, (off j) ^ 2) := by
    intro i
    have hstep : (∑ j : Fin b, if i ∈ binSet n b j then |off j| else 0) ≤
        ∑ j : Fin b, if i ∈ binSet n b j then (ε + (1 / ε) * (off j) ^ 2) else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hi : i ∈ binSet n b j
      · simp only [hi, ite_true]
        have h := abs_le_add_sq_div (x := off j) hε
        have heq : ε + (off j) ^ 2 / ε = ε + (1 / ε) * (off j) ^ 2 := by ring
        rwa [heq] at h
      · simp [hi]
    calc
      (∑ j : Fin b, if i ∈ binSet n b j then |off j| else 0)
        ≤ ∑ j : Fin b,
            if i ∈ binSet n b j then (ε + (1 / ε) * (off j) ^ 2) else 0 := hstep
      _ = ∑ j : Fin b,
            ((if i ∈ binSet n b j then ε else 0) +
              (if i ∈ binSet n b j then (1 / ε) * (off j) ^ 2 else 0)) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hi : i ∈ binSet n b j <;> simp [hi]
      _ = (∑ j : Fin b, if i ∈ binSet n b j then ε else 0) +
            (∑ j : Fin b, if i ∈ binSet n b j then (1 / ε) * (off j) ^ 2 else 0) :=
          Finset.sum_add_distrib
      _ = ε * (∑ j : Fin b, if i ∈ binSet n b j then (1 : ℝ) else 0) +
            (1 / ε) * (∑ j : Fin b, if i ∈ binSet n b j then (off j) ^ 2 else 0) := by
          congr 1
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            by_cases hi : i ∈ binSet n b j <;> simp [hi]
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            by_cases hi : i ∈ binSet n b j <;> simp [hi]
      _ ≤ ε * 1 + (1 / ε) * (∑ j : Fin b, (off j) ^ 2) := by
          have hcnt := sum_ite_mem_binSet_le_one (n := n) (b := b) hb i
          have hsq : (∑ j : Fin b, if i ∈ binSet n b j then (off j) ^ 2 else 0) ≤
              ∑ j : Fin b, (off j) ^ 2 := by
            apply Finset.sum_le_sum
            intro j _
            by_cases hi : i ∈ binSet n b j
            · simp [hi]
            · simp [hi]
              positivity
          have hA := mul_le_mul_of_nonneg_left hcnt hε.le
          have hB := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 1 / ε)
          linarith
      _ = ε + (1 / ε) * (∑ j : Fin b, (off j) ^ 2) := by ring
  calc
    (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
        ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
      |offDiagFun f (binSet n b j)|)
      = (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
          ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j), |off j|) := rfl
    _ ≤ ∑ i ∈ S, ∑ j : Fin b,
          if i ∈ binSet n b j then |off j| else 0 := h1
    _ ≤ ∑ i ∈ S, (ε + (1 / ε) * (∑ j : Fin b, (off j) ^ 2)) :=
        Finset.sum_le_sum (fun i _ => h2 i)
    _ = (S.card : ℝ) * (ε + (1 / ε) * (∑ j : Fin b, (off j) ^ 2)) :=
        sum_const_finset S _
    _ = (G.card : ℝ) *
        (ε + (1 / ε) * ∑ j : Fin b, offDiagFun f (binSet n b j) ^ 2) := by
        rw [hScard]


private lemma sum_binIncrement_sq_sub_eq {n b : ℕ} (hb : 0 < b)
    (y : Fin (n + 1) → ℝ) (p : Equiv.Perm (Fin (n + 1))) :
    (∑ j : Fin b, binIncrement (y ∘ p) b j ^ 2) - ∑ i, y i ^ 2 =
      (∑ j : Fin b, offDiagFun (y ∘ p) (binSet n b j)) -
        (y (p (Fin.last n))) ^ 2 := by
  classical
  have hdiag : (∑ j : Fin b, ∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) =
      (∑ i : Fin (n + 1), (y ∘ p) i ^ 2) - (y (p (Fin.last n))) ^ 2 := by
    have hsplit := sum_binSet_eq_sum_filter (n := n) (b := b) hb
      (fun i => (y ∘ p) i ^ 2)
    rw [hsplit]
    have hrewrite : (∑ i : Fin (n + 1), if (i : ℕ) < n then (y ∘ p) i ^ 2 else 0) =
        ∑ i : Fin (n + 1), if i ≠ Fin.last n then (y ∘ p) i ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : (i : ℕ) < n
      · have hne : i ≠ Fin.last n := by
          intro heq
          subst i
          simp [Fin.last] at hi
        simp [hi, hne]
      · have heq : i = Fin.last n := Fin.ext (by
          have hlt := i.isLt
          simp [Fin.last]
          omega)
        simp [heq]
    rw [hrewrite]
    simpa [Function.comp_apply] using
      (sum_ite_ne_one (fun i : Fin (n + 1) => (y ∘ p) i ^ 2) (Fin.last n))
  have hsq : ∀ j : Fin b, binIncrement (y ∘ p) b j ^ 2 =
      (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) +
        offDiagFun (y ∘ p) (binSet n b j) := by
    intro j
    rw [binIncrement_eq_sum_binSet]
    exact sq_sum_eq_diag_add_offDiag (y ∘ p) (binSet n b j)
  have hsumsq : (∑ j : Fin b, binIncrement (y ∘ p) b j ^ 2) =
      (∑ j : Fin b, ∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) +
        (∑ j : Fin b, offDiagFun (y ∘ p) (binSet n b j)) := by
    simp_rw [hsq]
    rw [Finset.sum_add_distrib]
  have hperm2 : (∑ i : Fin (n + 1), (y ∘ p) i ^ 2) = ∑ i, y i ^ 2 := by
    simpa [Function.comp] using Equiv.sum_comp p (fun i => y i ^ 2)
  calc
    (∑ j : Fin b, binIncrement (y ∘ p) b j ^ 2) - ∑ i, y i ^ 2
      = ((∑ j : Fin b, ∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) +
          ∑ j : Fin b, offDiagFun (y ∘ p) (binSet n b j)) - ∑ i, y i ^ 2 := by
        rw [hsumsq]
    _ = (((∑ i : Fin (n + 1), (y ∘ p) i ^ 2) - (y (p (Fin.last n))) ^ 2) +
          ∑ j : Fin b, offDiagFun (y ∘ p) (binSet n b j)) - ∑ i, y i ^ 2 := by
        rw [hdiag]
    _ = (∑ j : Fin b, offDiagFun (y ∘ p) (binSet n b j)) -
          (y (p (Fin.last n))) ^ 2 := by
        rw [hperm2]
        ring

private lemma sum_marked_binIncrement_sq_eq {n b : ℕ}
    (y : Fin (n + 1) → ℝ) (p : Equiv.Perm (Fin (n + 1))) (G : Finset (Fin (n + 1))) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
        ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
      binIncrement (y ∘ p) b j ^ 2) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
          ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
        ∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
          ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
        offDiagFun (y ∘ p) (binSet n b j)) := by
  classical
  have hpoint : ∀ j : Fin b, binIncrement (y ∘ p) b j ^ 2 =
      (∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) +
        offDiagFun (y ∘ p) (binSet n b j) := by
    intro j
    rw [binIncrement_eq_sum_binSet]
    exact sq_sum_eq_diag_add_offDiag (y ∘ p) (binSet n b j)
  rw [Finset.sum_congr rfl (fun j _ => hpoint j)]
  rw [Finset.sum_add_distrib]

private lemma marked_sum_le_diag_abs {n b : ℕ}
    (y : Fin (n + 1) → ℝ) (p : Equiv.Perm (Fin (n + 1))) (G : Finset (Fin (n + 1))) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
        ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
      binIncrement (y ∘ p) b j ^ 2) ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
          ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
        ∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
          ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
        |offDiagFun (y ∘ p) (binSet n b j)|) := by
  classical
  rw [sum_marked_binIncrement_sq_eq]
  set A := ∑ j ∈ Finset.univ.filter (fun j : Fin b =>
      ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
      ∑ i ∈ binSet n b j, (y ∘ p) i ^ 2
  set B := ∑ j ∈ Finset.univ.filter (fun j : Fin b =>
      ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
      offDiagFun (y ∘ p) (binSet n b j)
  have hB1 : B ≤ |B| := le_abs_self B
  have hB2 : |B| ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin b =>
      ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
      |offDiagFun (y ∘ p) (binSet n b j)| :=
    Finset.abs_sum_le_sum_abs _ _
  linarith


private lemma pow_four_lt_sum_pow_four_of_exists {b : ℕ} (z : Fin b → ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) (h : ∃ j, ρ < |z j|) : ρ ^ 4 < ∑ j, z j ^ 4 := by
  obtain ⟨j, hj⟩ := h
  have h1 : ρ ^ 4 < |z j| ^ 4 :=
    pow_lt_pow_left₀ hj hρ.le (by norm_num : (4 : ℕ) ≠ 0)
  have hz4 : |z j| ^ 4 = z j ^ 4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ z j ^ 4)]
  rw [hz4] at h1
  have hle : z j ^ 4 ≤ ∑ k : Fin b, z k ^ 4 :=
    Finset.single_le_sum (s := Finset.univ) (f := fun k : Fin b => z k ^ 4)
      (fun k _ => by positivity) (Finset.mem_univ j)
  linarith


private lemma marked_filter_eq_binSet {n b : ℕ} (p : Equiv.Perm (Fin (n + 1)))
    (G : Finset (Fin (n + 1))) :
    Finset.univ.filter (fun j : Fin b =>
      ∃ i : Fin (n + 1), p i ∈ G ∧ ⌊(n : ℝ) * ((j : ℝ) / b)⌋₊ ≤ (i : ℕ) ∧
        (i : ℕ) < ⌊(n : ℝ) * (((j : ℝ) + 1) / b)⌋₊) =
    Finset.univ.filter (fun j : Fin b =>
      ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j) := by
  classical
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hiG, hij⟩
    exact ⟨i, hiG, (mem_binSet_iff j i).mpr hij⟩
  · rintro ⟨i, hiG, hij⟩
    exact ⟨i, hiG, (mem_binSet_iff j i).mp hij⟩

private lemma sum_perm_apply_eq {m : ℕ} (g : Fin m → ℝ) (i : Fin m) (hm : 0 < m) :
    (∑ p : Equiv.Perm (Fin m), g (p i)) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (∑ a, g a) / (m : ℝ) := by
  classical
  let d : Fin m → ℝ := fun a => ∑ p : Equiv.Perm (Fin m), g (p a)
  have hconst : ∀ a b : Fin m, d a = d b := by
    intro a b
    dsimp [d]
    apply Fintype.sum_equiv (precompEquiv (Equiv.swap a b))
    intro p
    simp [precompEquiv]
  have hsum_d : (∑ a : Fin m, d a) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (∑ a, g a) := by
    dsimp [d]
    rw [Finset.sum_comm]
    calc
      (∑ p : Equiv.Perm (Fin m), ∑ a : Fin m, g (p a)) =
          ∑ p : Equiv.Perm (Fin m), ∑ a : Fin m, g a := by
        apply Finset.sum_congr rfl
        intro p _
        exact Equiv.sum_comp p g
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (∑ a, g a) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hmul : (m : ℝ) * d i = ∑ a : Fin m, d a := by
    symm
    calc
      (∑ a : Fin m, d a) = ∑ _a : Fin m, d i := by
        apply Finset.sum_congr rfl
        intro a _
        exact hconst a i
      _ = (m : ℝ) * d i := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [eq_div_iff hpos.ne']
  calc
    d i * (m : ℝ) = (m : ℝ) * d i := by ring
    _ = ∑ a : Fin m, d a := hmul
    _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * (∑ a, g a) := hsum_d

/-- With many bins, the sum of the squared bin increments of a uniformly permuted row is close to
the energy of the row. -/
theorem exists_measure_binIncrement_sq_sub_le {C A δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ᶠ n : ℕ in atTop, ∀ y : Fin (n + 1) → ℝ,
      (∑ i, y i ^ 2) ≤ C → |∑ i, y i| ≤ A →
      uniformOn (univ : Set (Equiv.Perm (Fin (n + 1))))
        {p | δ < |(∑ j, binIncrement (y ∘ p) b j ^ 2) - ∑ i, y i ^ 2|} ≤ ENNReal.ofReal κ := by
  classical
  let M : ℝ := max 0 (momentBound A C)
  let Cmax : ℝ := max 0 C
  have hM0 : 0 ≤ M := le_max_left _ _
  have hCmax0 : 0 ≤ Cmax := le_max_left _ _
  have hδ2 : 0 < δ ^ 2 := by positivity
  have h800M0 : 0 ≤ 800 * M := mul_nonneg (by norm_num) hM0
  obtain ⟨b₀, hb₀pos, hb₀⟩ :=
    exists_nat_pos_div_le (A := 800 * M / δ ^ 2) (B := κ / 2) (by linarith)
  refine ⟨b₀, ?_⟩
  intro b hbge
  have hbpos_nat : 0 < b := lt_of_lt_of_le hb₀pos hbge
  have hbudget : 800 * M / ((b : ℝ) * δ ^ 2) ≤ κ / 2 := by
    have hA0 : 0 ≤ 800 * M / δ ^ 2 := div_nonneg h800M0 hδ2.le
    have hbgeR : (b₀ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbge
    have hdiv : (800 * M / δ ^ 2) / (b : ℝ) ≤ (800 * M / δ ^ 2) / (b₀ : ℝ) :=
      div_le_div_of_nonneg_left hA0 (by exact_mod_cast hb₀pos) hbgeR
    have := hdiv.trans hb₀
    have heq : (800 * M / δ ^ 2) / (b : ℝ) = 800 * M / ((b : ℝ) * δ ^ 2) := by ring
    rwa [heq] at this
  have hev := eventually_const_div_nat_add_one_le (K := 2 * Cmax ^ 2) (t := κ / 2)
    hδ (by linarith)
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop 7, hev] with n hbn hn7 hsmall
  intro y hQ hs
  have hm8 : 8 ≤ n + 1 := by omega
  let Cperm : ℝ := (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)
  have hCperm0 : 0 ≤ Cperm := Nat.cast_nonneg _
  have hD0 : 0 ≤ momentBound A C := momentBound_nonneg y hQ hs
  have hDleM : momentBound A C ≤ M := le_max_right _ _
  have hQ0 : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (y i))
  have hC0 : 0 ≤ C := hQ0.trans hQ
  have hCmax0' : 0 ≤ Cmax := hCmax0
  have hCleCmax : C ≤ Cmax := le_max_right _ _
  have hQleCmax : (∑ i, y i ^ 2) ≤ Cmax := hQ.trans hCleCmax
  let Aoff : Equiv.Perm (Fin (n + 1)) → ℝ := fun p =>
    ∑ j : Fin b, offDiagFun (y ∘ p) (binSet n b j)
  let Blast : Equiv.Perm (Fin (n + 1)) → ℝ := fun p => (y (p (Fin.last n))) ^ 4
  let diff : Equiv.Perm (Fin (n + 1)) → ℝ := fun p =>
    (∑ j : Fin b, binIncrement (y ∘ p) b j ^ 2) - ∑ i, y i ^ 2
  have hoff := sum_perm_offDiag_bins_sq_le (n := n) (b := b) (A := A) (C := C)
    y hQ hs hm8 hbpos_nat hbn
  have hoffM : (∑ p : Equiv.Perm (Fin (n + 1)), Aoff p ^ 2) ≤
      Cperm * M * (400 / (b : ℝ)) := by
    have hbase : (∑ p : Equiv.Perm (Fin (n + 1)), Aoff p ^ 2) ≤
        Cperm * momentBound A C * (400 / (b : ℝ)) := by
      simpa [Aoff, Cperm] using hoff
    refine hbase.trans ?_
    have h400b0 : 0 ≤ (400 : ℝ) / (b : ℝ) := by positivity
    calc
      Cperm * momentBound A C * (400 / (b : ℝ))
        = Cperm * (400 / (b : ℝ)) * momentBound A C := by ring
      _ ≤ Cperm * (400 / (b : ℝ)) * M :=
          mul_le_mul_of_nonneg_left hDleM (mul_nonneg hCperm0 h400b0)
      _ = Cperm * M * (400 / (b : ℝ)) := by ring
  have hy4C : (∑ i, y i ^ 4) ≤ Cmax ^ 2 := by
    calc
      (∑ i, y i ^ 4) = ∑ i, y i ^ 2 * y i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i, Cmax * y i ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hsingle : y i ^ 2 ≤ ∑ j, y j ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
        have hle : y i ^ 2 ≤ Cmax := hsingle.trans hQleCmax
        exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = Cmax * (∑ i, y i ^ 2) := by rw [Finset.mul_sum]
      _ ≤ Cmax * Cmax := mul_le_mul_of_nonneg_left hQleCmax hCmax0'
      _ = Cmax ^ 2 := by ring
  have hlast_eq : (∑ p : Equiv.Perm (Fin (n + 1)), Blast p) =
      Cperm * (∑ i, y i ^ 4) / ((n + 1 : ℕ) : ℝ) := by
    have h := sum_perm_apply_eq (m := n + 1) (g := fun i => y i ^ 4)
      (i := Fin.last n) (by omega : 0 < n + 1)
    simpa [Blast, Cperm] using h
  have hlast_le : (∑ p : Equiv.Perm (Fin (n + 1)), Blast p) ≤
      Cperm * (Cmax ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
    calc
      (∑ p : Equiv.Perm (Fin (n + 1)), Blast p)
        = Cperm * (∑ i, y i ^ 4) / ((n + 1 : ℕ) : ℝ) := hlast_eq
      _ ≤ Cperm * Cmax ^ 2 / ((n + 1 : ℕ) : ℝ) := by
          have hnum := mul_le_mul_of_nonneg_left hy4C hCperm0
          exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = Cperm * (Cmax ^ 2 / ((n + 1 : ℕ) : ℝ)) := by ring
  have hpoint : ∀ p : Equiv.Perm (Fin (n + 1)),
      diff p ^ 2 ≤ 2 * Aoff p ^ 2 + 2 * Blast p := by
    intro p
    have hd : diff p = Aoff p - (y (p (Fin.last n))) ^ 2 := by
      dsimp [diff, Aoff]
      exact sum_binIncrement_sq_sub_eq hbpos_nat y p
    rw [hd]
    let B' : ℝ := (y (p (Fin.last n))) ^ 2
    have hle : (Aoff p - B') ^ 2 ≤ 2 * Aoff p ^ 2 + 2 * B' ^ 2 := by
      nlinarith [sq_nonneg (Aoff p + B')]
    have hB4 : B' ^ 2 = Blast p := by
      dsimp [B', Blast]
      ring
    simpa [hB4] using hle
  have hdiff_sum : (∑ p : Equiv.Perm (Fin (n + 1)), diff p ^ 2) ≤
      2 * (∑ p : Equiv.Perm (Fin (n + 1)), Aoff p ^ 2) +
        2 * (∑ p : Equiv.Perm (Fin (n + 1)), Blast p) := by
    calc
      (∑ p : Equiv.Perm (Fin (n + 1)), diff p ^ 2)
        ≤ ∑ p : Equiv.Perm (Fin (n + 1)), (2 * Aoff p ^ 2 + 2 * Blast p) :=
          Finset.sum_le_sum (fun p _ => hpoint p)
      _ = (∑ p : Equiv.Perm (Fin (n + 1)), 2 * Aoff p ^ 2) +
          (∑ p : Equiv.Perm (Fin (n + 1)), 2 * Blast p) := Finset.sum_add_distrib
      _ = 2 * (∑ p : Equiv.Perm (Fin (n + 1)), Aoff p ^ 2) +
          2 * (∑ p : Equiv.Perm (Fin (n + 1)), Blast p) := by
          have h1 : (∑ p : Equiv.Perm (Fin (n + 1)), 2 * Aoff p ^ 2) =
              2 * (∑ p : Equiv.Perm (Fin (n + 1)), Aoff p ^ 2) := by
            symm
            simp_rw [Finset.mul_sum]
          have h2 : (∑ p : Equiv.Perm (Fin (n + 1)), 2 * Blast p) =
              2 * (∑ p : Equiv.Perm (Fin (n + 1)), Blast p) := by
            symm
            simp_rw [Finset.mul_sum]
          rw [h1, h2]
  have hsecond : (∑ p : Equiv.Perm (Fin (n + 1)), diff p ^ 2) ≤
      Cperm * (800 * M / (b : ℝ) + 2 * Cmax ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
    calc
      (∑ p : Equiv.Perm (Fin (n + 1)), diff p ^ 2)
        ≤ 2 * (Cperm * M * (400 / (b : ℝ))) +
            2 * (Cperm * (Cmax ^ 2 / ((n + 1 : ℕ) : ℝ))) :=
          hdiff_sum.trans (add_le_add
            (mul_le_mul_of_nonneg_left hoffM (by norm_num : (0 : ℝ) ≤ 2))
            (mul_le_mul_of_nonneg_left hlast_le (by norm_num : (0 : ℝ) ≤ 2)))
      _ = Cperm * (800 * M / (b : ℝ) + 2 * Cmax ^ 2 / ((n + 1 : ℕ) : ℝ)) := by ring
  let P : Equiv.Perm (Fin (n + 1)) → Prop := fun p => δ < |diff p|
  have hf_nonneg : ∀ p : Equiv.Perm (Fin (n + 1)), 0 ≤ diff p ^ 2 := fun p => sq_nonneg _
  have himp : ∀ p : Equiv.Perm (Fin (n + 1)), P p → δ ^ 2 < diff p ^ 2 :=
    fun p hp => sq_lt_sq_of_lt_abs hδ hp
  have hcount1 := sum_indicator_le_of_imp_lt (P := P) (f := fun p => diff p ^ 2)
    hf_nonneg hδ2 himp
  have hbound : (∑ p : Equiv.Perm (Fin (n + 1)), diff p ^ 2) / δ ^ 2 ≤ Cperm * κ := by
    have hdiv_le : (∑ p : Equiv.Perm (Fin (n + 1)), diff p ^ 2) / δ ^ 2 ≤
        Cperm * ((800 * M / (b : ℝ) + 2 * Cmax ^ 2 / ((n + 1 : ℕ) : ℝ)) / δ ^ 2) := by
      calc
        (∑ p : Equiv.Perm (Fin (n + 1)), diff p ^ 2) / δ ^ 2
          ≤ (Cperm * (800 * M / (b : ℝ) + 2 * Cmax ^ 2 / ((n + 1 : ℕ) : ℝ))) / δ ^ 2 :=
            div_le_div_of_nonneg_right hsecond hδ2.le
        _ = Cperm * ((800 * M / (b : ℝ) + 2 * Cmax ^ 2 / ((n + 1 : ℕ) : ℝ)) / δ ^ 2) := by
            ring
    refine hdiv_le.trans ?_
    apply mul_le_mul_of_nonneg_left _ hCperm0
    have hinner : (800 * M / (b : ℝ) + 2 * Cmax ^ 2 / ((n + 1 : ℕ) : ℝ)) / δ ^ 2 ≤ κ := by
      rw [add_div]
      have h1e : (800 * M / (b : ℝ)) / δ ^ 2 = 800 * M / ((b : ℝ) * δ ^ 2) := by ring
      have h2e : (2 * Cmax ^ 2 / ((n + 1 : ℕ) : ℝ)) / δ ^ 2 =
          2 * Cmax ^ 2 / (((n + 1 : ℕ) : ℝ) * δ ^ 2) := by ring
      rw [h1e, h2e]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith [hbudget, hsmall]
    exact hinner
  have hcount : (∑ p : Equiv.Perm (Fin (n + 1)), if P p then (1 : ℝ) else 0) ≤
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * κ := by
    simpa [Cperm] using hcount1.trans hbound
  have hgoal := uniformOn_perm_le_ofReal' (m := n + 1) (P := P) hcount
  simpa [P, diff] using hgoal

/-- With many bins, a row with entries at most `h` has no bin increment above `ρ`, up to a
probability of order `h² / ρ⁴`. -/
theorem exists_measure_binIncrement_gt_le : ∃ K : ℝ, 0 < K ∧ ∀ {C A h ρ κ : ℝ}, 0 ≤ C → 0 < h →
    0 < ρ → 0 < κ → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ᶠ n : ℕ in atTop, ∀ y : Fin (n + 1) → ℝ,
      (∀ i, |y i| ≤ h) → (∑ i, y i ^ 2) ≤ C → |∑ i, y i| ≤ A →
      uniformOn (univ : Set (Equiv.Perm (Fin (n + 1))))
        {p | ∃ j, ρ < |binIncrement (y ∘ p) b j|} ≤ ENNReal.ofReal (K * C * h ^ 2 / ρ ^ 4 + κ) := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro C A h ρ κ hC hh hρ hκ
  let M : ℝ := max 0 (momentBound A C)
  have hM0 : 0 ≤ M := le_max_left _ _
  have hρ4 : 0 < ρ ^ 4 := by positivity
  have h816M0 : 0 ≤ 816 * M := mul_nonneg (by norm_num) hM0
  obtain ⟨b₀, hb₀pos, hb₀⟩ :=
    exists_nat_pos_div_le (A := 816 * M / ρ ^ 4) (B := κ) hκ
  refine ⟨b₀, ?_⟩
  intro b hbge
  have hbpos_nat : 0 < b := lt_of_lt_of_le hb₀pos hbge
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos_nat
  have hbudget : 816 * M / ((b : ℝ) * ρ ^ 4) ≤ κ := by
    have hA0 : 0 ≤ 816 * M / ρ ^ 4 := div_nonneg h816M0 hρ4.le
    have hbgeR : (b₀ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbge
    have hdiv : (816 * M / ρ ^ 4) / (b : ℝ) ≤ (816 * M / ρ ^ 4) / (b₀ : ℝ) :=
      div_le_div_of_nonneg_left hA0 (by exact_mod_cast hb₀pos) hbgeR
    have := hdiv.trans hb₀
    have heq : (816 * M / ρ ^ 4) / (b : ℝ) = 816 * M / ((b : ℝ) * ρ ^ 4) := by ring
    rwa [heq] at this
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop 7] with n hbn hn7
  intro y hy hQ hs
  have hm8 : 8 ≤ n + 1 := by omega
  let Cperm : ℝ := (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)
  have hCperm0 : 0 ≤ Cperm := Nat.cast_nonneg _
  have hDleM : momentBound A C ≤ M := le_max_right _ _
  have hfour := sum_perm_binIncrement_fourth_le (n := n) (b := b) (A := A) (C := C) (h := h)
    y hy hQ hs hm8 hbpos_nat hbn
  let fourSum : Equiv.Perm (Fin (n + 1)) → ℝ := fun p =>
    ∑ j : Fin b, binIncrement (y ∘ p) b j ^ 4
  have hfourM : (∑ p : Equiv.Perm (Fin (n + 1)), fourSum p) ≤
      Cperm * (2 * h ^ 2 * C + 816 * M / (b : ℝ)) := by
    have hbase : (∑ p : Equiv.Perm (Fin (n + 1)), fourSum p) ≤
        Cperm * (2 * h ^ 2 * C + 816 * momentBound A C / (b : ℝ)) := by
      simpa [fourSum, Cperm] using hfour
    refine hbase.trans ?_
    apply mul_le_mul_of_nonneg_left _ hCperm0
    have hterm : 816 * momentBound A C / (b : ℝ) ≤ 816 * M / (b : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hDleM (by norm_num : (0 : ℝ) ≤ 816)
      exact div_le_div_of_nonneg_right h1 hbpos.le
    linarith
  let P : Equiv.Perm (Fin (n + 1)) → Prop := fun p =>
    ∃ j : Fin b, ρ < |binIncrement (y ∘ p) b j|
  have hf_nonneg : ∀ p : Equiv.Perm (Fin (n + 1)), 0 ≤ fourSum p := by
    intro p
    apply Finset.sum_nonneg
    intro j _
    positivity
  have himp : ∀ p : Equiv.Perm (Fin (n + 1)), P p → ρ ^ 4 < fourSum p := by
    intro p hp
    exact pow_four_lt_sum_pow_four_of_exists
      (fun j : Fin b => binIncrement (y ∘ p) b j) hρ hp
  have hcount1 := sum_indicator_le_of_imp_lt (P := P) (f := fourSum) hf_nonneg hρ4 himp
  have hbound : (∑ p : Equiv.Perm (Fin (n + 1)), fourSum p) / ρ ^ 4 ≤
      Cperm * (2 * C * h ^ 2 / ρ ^ 4 + κ) := by
    have hdiv_le : (∑ p : Equiv.Perm (Fin (n + 1)), fourSum p) / ρ ^ 4 ≤
        Cperm * ((2 * h ^ 2 * C + 816 * M / (b : ℝ)) / ρ ^ 4) := by
      calc
        (∑ p : Equiv.Perm (Fin (n + 1)), fourSum p) / ρ ^ 4
          ≤ (Cperm * (2 * h ^ 2 * C + 816 * M / (b : ℝ))) / ρ ^ 4 :=
            div_le_div_of_nonneg_right hfourM hρ4.le
        _ = Cperm * ((2 * h ^ 2 * C + 816 * M / (b : ℝ)) / ρ ^ 4) := by ring
    refine hdiv_le.trans ?_
    apply mul_le_mul_of_nonneg_left _ hCperm0
    rw [add_div]
    have h1 : (2 * h ^ 2 * C) / ρ ^ 4 = 2 * C * h ^ 2 / ρ ^ 4 := by ring
    have h2 : (816 * M / (b : ℝ)) / ρ ^ 4 = 816 * M / ((b : ℝ) * ρ ^ 4) := by ring
    rw [h1, h2]
    linarith [hbudget]
  have hcount : (∑ p : Equiv.Perm (Fin (n + 1)), if P p then (1 : ℝ) else 0) ≤
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * (2 * C * h ^ 2 / ρ ^ 4 + κ) := by
    simpa [Cperm] using hcount1.trans hbound
  have hgoal := uniformOn_perm_le_ofReal' (m := n + 1) (P := P) hcount
  simpa [P, fourSum] using hgoal

/-- With many bins, the bins that meet a given set of at most `N` entries carry a small part of the
energy. -/
theorem exists_measure_markedBins_le {C A δ κ : ℝ} (N : ℕ) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∀ᶠ n : ℕ in atTop, ∀ (y : Fin (n + 1) → ℝ)
      (G : Finset (Fin (n + 1))), G.card ≤ N → (∀ i ∈ G, y i = 0) →
      (∑ i, y i ^ 2) ≤ C → |∑ i, y i| ≤ A →
      uniformOn (univ : Set (Equiv.Perm (Fin (n + 1))))
        {p | δ < ∑ j ∈ Finset.univ.filter (fun j : Fin b =>
            ∃ i : Fin (n + 1), p i ∈ G ∧ ⌊(n : ℝ) * ((j : ℝ) / b)⌋₊ ≤ (i : ℕ) ∧
              (i : ℕ) < ⌊(n : ℝ) * (((j : ℝ) + 1) / b)⌋₊), binIncrement (y ∘ p) b j ^ 2} ≤
        ENNReal.ofReal κ := by
  classical
  let Cmax : ℝ := max 0 C
  let M : ℝ := max 0 (momentBound A C)
  have hCmax0 : 0 ≤ Cmax := le_max_left _ _
  have hM0 : 0 ≤ M := le_max_left _ _
  have hCleCmax : C ≤ Cmax := le_max_right _ _
  let ε : ℝ := κ * δ / (4 * ((N : ℝ) + 1))
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNdenpos : 0 < (N : ℝ) + 1 := by linarith
  have hdenε : 0 < 4 * ((N : ℝ) + 1) := by positivity
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos (mul_pos hκ hδ) hdenε
  have hεδpos : 0 < ε * δ := mul_pos hε hδ
  have hA1nonneg : 0 ≤ 2 * (N : ℝ) * Cmax / δ := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) hN0) hCmax0
    · exact hδ.le
  have hA2nonneg : 0 ≤ 400 * (N : ℝ) * M / (ε * δ) := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) hN0) hM0
    · exact hεδpos.le
  obtain ⟨N1, hN1pos, hN1⟩ :=
    exists_nat_pos_div_le (A := 2 * (N : ℝ) * Cmax / δ) (B := κ / 2) (by linarith)
  obtain ⟨N2, hN2pos, hN2⟩ :=
    exists_nat_pos_div_le (A := 400 * (N : ℝ) * M / (ε * δ)) (B := κ / 4) (by linarith)
  refine ⟨max N1 N2, ?_⟩
  intro b hbge
  have hbge1 : N1 ≤ b := le_trans (Nat.le_max_left _ _) hbge
  have hbge2 : N2 ≤ b := le_trans (Nat.le_max_right _ _) hbge
  have hbpos_nat : 0 < b := lt_of_lt_of_le hN1pos hbge1
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos_nat
  have hbud1 : 2 * (N : ℝ) * Cmax / ((b : ℝ) * δ) ≤ κ / 2 := by
    have hbR : (N1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbge1
    have hdiv : (2 * (N : ℝ) * Cmax / δ) / (b : ℝ) ≤
        (2 * (N : ℝ) * Cmax / δ) / (N1 : ℝ) :=
      div_le_div_of_nonneg_left hA1nonneg (by exact_mod_cast hN1pos) hbR
    have := hdiv.trans hN1
    have heq : (2 * (N : ℝ) * Cmax / δ) / (b : ℝ) =
        2 * (N : ℝ) * Cmax / ((b : ℝ) * δ) := by ring
    rwa [heq] at this
  have hbud2 : 400 * (N : ℝ) * M / (ε * (b : ℝ) * δ) ≤ κ / 4 := by
    have hbR : (N2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbge2
    have hdiv : (400 * (N : ℝ) * M / (ε * δ)) / (b : ℝ) ≤
        (400 * (N : ℝ) * M / (ε * δ)) / (N2 : ℝ) :=
      div_le_div_of_nonneg_left hA2nonneg (by exact_mod_cast hN2pos) hbR
    have := hdiv.trans hN2
    have heq : (400 * (N : ℝ) * M / (ε * δ)) / (b : ℝ) =
        400 * (N : ℝ) * M / (ε * (b : ℝ) * δ) := by ring
    rwa [heq] at this
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop 7] with n hbn hn7
  intro y G hGcard hGzero hQ hs
  have hm8 : 8 ≤ n + 1 := by omega
  let Cperm : ℝ := (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)
  have hCperm0 : 0 ≤ Cperm := Nat.cast_nonneg _
  have hDleM : momentBound A C ≤ M := le_max_right _ _
  let md : Equiv.Perm (Fin (n + 1)) → ℝ := fun p =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin b =>
        ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
      ∑ i ∈ binSet n b j, (y ∘ p) i ^ 2
  let mo : Equiv.Perm (Fin (n + 1)) → ℝ := fun p =>
    ∑ j ∈ Finset.univ.filter (fun j : Fin b =>
        ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
      |offDiagFun (y ∘ p) (binSet n b j)|
  have hdiag := sum_perm_marked_diag_le (n := n) (b := b) (C := C) (Cmax := Cmax)
    y G N hCleCmax hCmax0 hbpos_nat hbn hm8 hGzero hQ hGcard
  have hdiagM : (∑ p : Equiv.Perm (Fin (n + 1)), md p) ≤
      Cperm * (2 * (N : ℝ) * Cmax / (b : ℝ)) := by
    simpa [md, Cperm] using hdiag
  have hoff := sum_perm_offDiag_bins_energy_le (n := n) (b := b) (A := A) (C := C)
    y hQ hs hm8 hbpos_nat hbn
  have hoffM : (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
      offDiagFun (y ∘ p) (binSet n b j) ^ 2) ≤ Cperm * M * (400 / (b : ℝ)) := by
    have hbase : (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
        offDiagFun (y ∘ p) (binSet n b j) ^ 2) ≤
        Cperm * momentBound A C * (400 / (b : ℝ)) := by
      simpa [Cperm] using hoff
    refine hbase.trans ?_
    have h400b0 : 0 ≤ (400 : ℝ) / (b : ℝ) := by positivity
    calc
      Cperm * momentBound A C * (400 / (b : ℝ))
        = Cperm * (400 / (b : ℝ)) * momentBound A C := by ring
      _ ≤ Cperm * (400 / (b : ℝ)) * M :=
          mul_le_mul_of_nonneg_left hDleM (mul_nonneg hCperm0 h400b0)
      _ = Cperm * M * (400 / (b : ℝ)) := by ring
  have hmo_point : ∀ p : Equiv.Perm (Fin (n + 1)),
      mo p ≤ (N : ℝ) * (ε + (1 / ε) *
        ∑ j : Fin b, offDiagFun (y ∘ p) (binSet n b j) ^ 2) := by
    intro p
    have h1 := marked_off_le (n := n) (b := b) hbpos_nat (y ∘ p) p G hε
    have hGleR : (G.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hGcard
    have hsum0 : 0 ≤ ∑ j : Fin b,
        offDiagFun (y ∘ p) (binSet n b j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hinv0 : 0 ≤ 1 / ε := by positivity
    have hnonneg : 0 ≤ ε + (1 / ε) *
        ∑ j : Fin b, offDiagFun (y ∘ p) (binSet n b j) ^ 2 :=
      add_nonneg hε.le (mul_nonneg hinv0 hsum0)
    exact h1.trans (mul_le_mul_of_nonneg_right hGleR hnonneg)
  have hmo_sum : (∑ p : Equiv.Perm (Fin (n + 1)), mo p) ≤
      Cperm * ((N : ℝ) * ε + 400 * (N : ℝ) * M / (ε * (b : ℝ))) := by
    have hstep1 := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hmo_point p)
    have hExpand : (∑ p : Equiv.Perm (Fin (n + 1)),
        (N : ℝ) * (ε + (1 / ε) *
          ∑ j : Fin b, offDiagFun (y ∘ p) (binSet n b j) ^ 2)) =
        Cperm * ((N : ℝ) * ε) +
          ((N : ℝ) / ε) * (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
            offDiagFun (y ∘ p) (binSet n b j) ^ 2) := by
      calc
        (∑ p : Equiv.Perm (Fin (n + 1)),
            (N : ℝ) * (ε + (1 / ε) *
              ∑ j : Fin b, offDiagFun (y ∘ p) (binSet n b j) ^ 2))
          = ∑ p : Equiv.Perm (Fin (n + 1)),
              ((N : ℝ) * ε + ((N : ℝ) / ε) *
                ∑ j : Fin b, offDiagFun (y ∘ p) (binSet n b j) ^ 2) := by
            apply Finset.sum_congr rfl
            intro p _
            ring
        _ = (∑ _p : Equiv.Perm (Fin (n + 1)), (N : ℝ) * ε) +
              (∑ p : Equiv.Perm (Fin (n + 1)),
                ((N : ℝ) / ε) *
                  ∑ j : Fin b, offDiagFun (y ∘ p) (binSet n b j) ^ 2) :=
            Finset.sum_add_distrib
        _ = Cperm * ((N : ℝ) * ε) +
              ((N : ℝ) / ε) * (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
                offDiagFun (y ∘ p) (binSet n b j) ^ 2) := by
            congr 1
            · simp [Finset.sum_const, nsmul_eq_mul, Cperm]
            · rw [Finset.mul_sum]
    have hNinv0 : 0 ≤ (N : ℝ) / ε := by positivity
    calc
      (∑ p : Equiv.Perm (Fin (n + 1)), mo p)
        ≤ ∑ p : Equiv.Perm (Fin (n + 1)),
            (N : ℝ) * (ε + (1 / ε) *
              ∑ j : Fin b, offDiagFun (y ∘ p) (binSet n b j) ^ 2) := hstep1
      _ = Cperm * ((N : ℝ) * ε) +
            ((N : ℝ) / ε) * (∑ p : Equiv.Perm (Fin (n + 1)), ∑ j : Fin b,
              offDiagFun (y ∘ p) (binSet n b j) ^ 2) := hExpand
      _ ≤ Cperm * ((N : ℝ) * ε) +
            ((N : ℝ) / ε) * (Cperm * M * (400 / (b : ℝ))) := by
          linarith [mul_le_mul_of_nonneg_left hoffM hNinv0]
      _ = Cperm * ((N : ℝ) * ε + 400 * (N : ℝ) * M / (ε * (b : ℝ))) := by ring
  have hsum_f : (∑ p : Equiv.Perm (Fin (n + 1)), (md p + mo p)) ≤
      Cperm * (2 * (N : ℝ) * Cmax / (b : ℝ) +
        ((N : ℝ) * ε + 400 * (N : ℝ) * M / (ε * (b : ℝ)))) := by
    calc
      (∑ p : Equiv.Perm (Fin (n + 1)), (md p + mo p))
        = (∑ p : Equiv.Perm (Fin (n + 1)), md p) +
            (∑ p : Equiv.Perm (Fin (n + 1)), mo p) := Finset.sum_add_distrib
      _ ≤ Cperm * (2 * (N : ℝ) * Cmax / (b : ℝ)) +
            Cperm * ((N : ℝ) * ε + 400 * (N : ℝ) * M / (ε * (b : ℝ))) :=
          add_le_add hdiagM hmo_sum
      _ = Cperm * (2 * (N : ℝ) * Cmax / (b : ℝ) +
            ((N : ℝ) * ε + 400 * (N : ℝ) * M / (ε * (b : ℝ)))) := by ring
  let P : Equiv.Perm (Fin (n + 1)) → Prop := fun p =>
    δ < ∑ j ∈ Finset.univ.filter (fun j : Fin b =>
        ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
      binIncrement (y ∘ p) b j ^ 2
  have hf_nonneg : ∀ p : Equiv.Perm (Fin (n + 1)), 0 ≤ md p + mo p := by
    intro p
    have hmd0 : 0 ≤ md p := by
      dsimp [md]
      apply Finset.sum_nonneg
      intro j _
      apply Finset.sum_nonneg
      intro i _
      positivity
    have hmo0 : 0 ≤ mo p := by
      dsimp [mo]
      apply Finset.sum_nonneg
      intro j _
      exact abs_nonneg _
    exact add_nonneg hmd0 hmo0
  have himp : ∀ p : Equiv.Perm (Fin (n + 1)), P p → δ < md p + mo p := by
    intro p hp
    have hle := marked_sum_le_diag_abs (n := n) (b := b) y p G
    have hlt : δ < (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
          ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
        ∑ i ∈ binSet n b j, (y ∘ p) i ^ 2) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
          ∃ i : Fin (n + 1), p i ∈ G ∧ i ∈ binSet n b j),
        |offDiagFun (y ∘ p) (binSet n b j)|) := lt_of_lt_of_le hp hle
    simpa [md, mo] using hlt
  have hcount1 := sum_indicator_le_of_imp_lt (P := P) (f := fun p => md p + mo p)
    hf_nonneg hδ himp
  have hbound : (∑ p : Equiv.Perm (Fin (n + 1)), (md p + mo p)) / δ ≤ Cperm * κ := by
    have hdiv_le : (∑ p : Equiv.Perm (Fin (n + 1)), (md p + mo p)) / δ ≤
        Cperm * ((2 * (N : ℝ) * Cmax / (b : ℝ) +
          ((N : ℝ) * ε + 400 * (N : ℝ) * M / (ε * (b : ℝ)))) / δ) := by
      calc
        (∑ p : Equiv.Perm (Fin (n + 1)), (md p + mo p)) / δ
          ≤ (Cperm * (2 * (N : ℝ) * Cmax / (b : ℝ) +
              ((N : ℝ) * ε + 400 * (N : ℝ) * M / (ε * (b : ℝ))))) / δ :=
            div_le_div_of_nonneg_right hsum_f hδ.le
        _ = Cperm * ((2 * (N : ℝ) * Cmax / (b : ℝ) +
              ((N : ℝ) * ε + 400 * (N : ℝ) * M / (ε * (b : ℝ)))) / δ) := by ring
    refine hdiv_le.trans ?_
    apply mul_le_mul_of_nonneg_left _ hCperm0
    have hinner : (2 * (N : ℝ) * Cmax / (b : ℝ) +
          ((N : ℝ) * ε + 400 * (N : ℝ) * M / (ε * (b : ℝ)))) / δ ≤ κ := by
      rw [add_div, add_div]
      have e1 : (2 * (N : ℝ) * Cmax / (b : ℝ)) / δ =
          2 * (N : ℝ) * Cmax / ((b : ℝ) * δ) := by ring
      have e3 : (400 * (N : ℝ) * M / (ε * (b : ℝ))) / δ =
          400 * (N : ℝ) * M / (ε * (b : ℝ) * δ) := by ring
      rw [e1, e3]
      have hεterm : (N : ℝ) * ε / δ ≤ κ / 4 := by
        have hratio : (N : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hNdenpos]
          linarith
        have hcalc : (N : ℝ) * ε / δ = ((N : ℝ) / ((N : ℝ) + 1)) * (κ / 4) := by
          dsimp [ε]
          field_simp [hδ.ne', hNdenpos.ne']
        rw [hcalc]
        have hk4 : 0 ≤ κ / 4 := by positivity
        calc
          ((N : ℝ) / ((N : ℝ) + 1)) * (κ / 4) ≤ 1 * (κ / 4) :=
            mul_le_mul_of_nonneg_right hratio hk4
          _ = κ / 4 := by ring
      linarith [hbud1, hbud2, hεterm]
    exact hinner
  have hcount : (∑ p : Equiv.Perm (Fin (n + 1)), if P p then (1 : ℝ) else 0) ≤
      (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) * κ := by
    simpa [Cperm] using hcount1.trans hbound
  have hgoal := uniformOn_perm_le_ofReal' (m := n + 1) (P := P) hcount
  have hset : {p : Equiv.Perm (Fin (n + 1)) |
      δ < ∑ j ∈ Finset.univ.filter (fun j : Fin b =>
        ∃ i : Fin (n + 1), p i ∈ G ∧ ⌊(n : ℝ) * ((j : ℝ) / b)⌋₊ ≤ (i : ℕ) ∧
          (i : ℕ) < ⌊(n : ℝ) * (((j : ℝ) + 1) / b)⌋₊),
        binIncrement (y ∘ p) b j ^ 2} = {p | P p} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    have hf := marked_filter_eq_binSet (n := n) (b := b) p G
    rw [hf]
  rw [hset]
  exact hgoal

end LevyMaps
