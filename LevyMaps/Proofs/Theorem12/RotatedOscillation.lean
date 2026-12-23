module

public import LevyMaps.Proofs.Theorem12.PairCodes
public import LevyMaps.Proofs.Theorem12.WordCutoff
public import LevyMaps.Proofs.Levy.Oscillation

/-!
# Oscillations of the path of a randomly arranged word
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod

open BGW.Skorokhod.ExchangeableBlockBridge

private abbrev rotPositions {n : ℕ} (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < j

private lemma rot_card_positions {n j : ℕ} (hj : j < n) :
    (rotPositions (n := n) j).card = j := by
  rw [show rotPositions (n := n) j = Finset.Iio (⟨j, hj⟩ : Fin n) by
    ext i; simp [rotPositions]; rfl]
  exact Fin.card_Iio _

private abbrev RotPerm (n : ℕ) := Equiv.Perm (Fin n)

private def rotSwapPositions {n : ℕ} (i l : Fin n) : Equiv.Perm (RotPerm n) where
  toFun π := (Equiv.swap i l).trans π
  invFun π := (Equiv.swap i l).trans π
  left_inv π := by ext u; simp
  right_inv π := by ext u; simp

private theorem rot_sum_ratio {α : Type*} (s t : Finset α) (ht : t ⊆ s) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ l ∈ s, f i = f l) :
    (s.card : ℝ) * ∑ i ∈ t, f i = (t.card : ℝ) * ∑ i ∈ s, f i := by
  by_cases hs : s.Nonempty
  · obtain ⟨u, hu⟩ := hs
    rw [Finset.sum_congr rfl (fun i hi => hf i (ht hi) u hu),
      Finset.sum_congr rfl (fun i hi => hf i hi u hu)]
    simp [mul_left_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at ht ⊢
    simp [Finset.subset_empty.mp ht]

private theorem rot_sum_class_prefix {n j m : ℕ} (hj : j ≤ m) (hm : m < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (C : Finset (RotPerm n))
    (hC : ∀ i l : Fin n, j ≤ i.val → j ≤ l.val →
      ∀ π, π ∈ C ↔ rotSwapPositions i l π ∈ C) :
    ((n : ℝ) - j) * ∑ π ∈ C, shuffledPrefix a π m =
      ((n : ℝ) - m) * ∑ π ∈ C, shuffledPrefix a π j := by
  classical
  let f (i : Fin n) := ∑ π ∈ C, a (π i)
  have heq (i l : Fin n) (hi : j ≤ i.val) (hl : j ≤ l.val) : f i = f l := by
    apply Finset.sum_bijective _ (rotSwapPositions i l).bijective (hC i l hi hl)
    intro π _
    simp [rotSwapPositions]
  have hsum (k : ℕ) : ∑ i ∈ (rotPositions k)ᶜ, f i = -∑ π ∈ C, shuffledPrefix a π k := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro π _
    have hz := (Equiv.sum_comp π a).trans ha
    have h := Finset.sum_add_sum_compl (rotPositions k) (fun i => a (π i))
    change _ = -(∑ i ∈ rotPositions k, a (π i))
    linarith only [h, hz]
  have hc (k : ℕ) (hk : k < n) :
      (((rotPositions (n := n) k)ᶜ.card : ℕ) : ℝ) = n - (k : ℝ) := by
    rw [Finset.card_compl, Fintype.card_fin, rot_card_positions hk, Nat.cast_sub hk.le]
  have h := rot_sum_ratio (rotPositions (n := n) j)ᶜ (rotPositions m)ᶜ (by
    intro i hi
    simp [rotPositions] at hi ⊢
    omega) f (by simpa [rotPositions] using fun i hi l hl => heq i l hi hl)
  rw [hc j (hj.trans_lt hm), hc m hm, hsum, hsum] at h
  linarith only [h]

private theorem rot_terminal_second_moment {n m : ℕ} (hm : m < n) (a : Fin n → ℝ)
    (ha : ∑ i, a i = 0) :
    (n : ℝ) * (n - 1 : ℝ) * ∑ π : RotPerm n, shuffledPrefix a π m ^ 2 =
      (m : ℝ) * (n - m : ℝ) * (Fintype.card (RotPerm n) : ℝ) * ∑ i, a i ^ 2 := by
  classical
  let A := rotPositions (n := n) m
  let d (i : Fin n) := ∑ π : RotPerm n, a (π i) ^ 2
  let c (i l : Fin n) := ∑ π : RotPerm n, a (π i) * a (π l)
  have dconst (i l : Fin n) : d i = d l := by
    apply Fintype.sum_equiv (rotSwapPositions i l)
    intro π
    simp [rotSwapPositions]
  have diag (i : Fin n) :
      (n : ℝ) * d i = (Fintype.card (RotPerm n) : ℝ) * ∑ u, a u ^ 2 := by
    calc
      _ = ∑ u : Fin n, d u := by simp [fun u => dconst u i]
      _ = _ := by
        dsimp only [d]
        rw [Finset.sum_comm]
        simp [Equiv.sum_comp _ (fun u => a u ^ 2)]
  have row (i : Fin n) (hi : i ∈ A) :
      ((n : ℝ) - 1) * ∑ l ∈ A, c i l = ((n : ℝ) - m) * d i := by
    let U := (Finset.univ : Finset (Fin n)).erase i
    have hconst (l : Fin n) (hl : l ∈ U) (u : Fin n) (hu : u ∈ U) : c i l = c i u := by
      have hli := (Finset.mem_erase.mp hl).1
      have hui := (Finset.mem_erase.mp hu).1
      apply Fintype.sum_equiv (rotSwapPositions l u)
      intro π
      simp [rotSwapPositions, Equiv.swap_apply_of_ne_of_ne hli.symm hui.symm]
    have hsub : A.erase i ⊆ U := Finset.erase_subset_erase _ (Finset.subset_univ _)
    have h := rot_sum_ratio U (A.erase i) hsub (c i) hconst
    have htotal : ∑ l, c i l = 0 := by
      dsimp only [c]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, Equiv.sum_comp, ha, mul_zero, Finset.sum_const_zero]
    have hdiag : c i i = d i := by simp [c, d, pow_two]
    have hU := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n)))
      (f := c i) (Finset.mem_univ i)
    have hA := Finset.sum_erase_add (s := A) (f := c i) hi
    rw [htotal, hdiag] at hU
    rw [hdiag] at hA
    have hc : A.card = m := rot_card_positions hm
    have hmpos := Finset.card_pos.mpr ⟨i, hi⟩
    simp only [U, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Finset.card_erase_of_mem hi, hc] at h
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ m)] at h
    change (∑ l ∈ U, c i l) + d i = 0 at hU
    simp only [Nat.cast_one] at h
    rw [show ∑ l ∈ U, c i l = -d i by linarith only [hU],
      show ∑ l ∈ A.erase i, c i l = (∑ l ∈ A, c i l) - d i by linarith only [hA]] at h
    linarith only [h]
  have hexpand : (∑ π : RotPerm n, shuffledPrefix a π m ^ 2) =
      ∑ i ∈ A, ∑ l ∈ A, c i l := by
    change (∑ π : RotPerm n, (∑ i ∈ A, a (π i)) ^ 2) = _
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [c, mul_comm]
  rw [hexpand, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_congr rfl row, Finset.mul_sum]
  calc
    _ = ∑ _i ∈ A, ((n : ℝ) - m) * ((Fintype.card (RotPerm n) : ℝ) * ∑ u, a u ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm, diag]
    _ = _ := by simp [A, rot_card_positions hm]; ring

private theorem rot_prefix_eq_of_agree {n j : ℕ} {a : Fin n → ℝ} {π τ : RotPerm n}
    (h : ∀ i : Fin n, i.val < j → π i = τ i) {k : ℕ} (hk : k ≤ j) :
    shuffledPrefix a π k = shuffledPrefix a τ k := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk)]

private lemma rot_shuffledPrefix_eq_sum_fin {n k : ℕ} (hk : k ≤ n) (a : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    shuffledPrefix a π k = ∑ i : Fin k, a (π ⟨i.val, i.isLt.trans_le hk⟩) := by
  classical
  unfold shuffledPrefix
  symm
  refine Finset.sum_bij (fun i _ => (⟨i.val, i.isLt.trans_le hk⟩ : Fin n))
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun i _ j _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun i hi => ?_) (fun i _ => rfl)
  refine ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, ?_⟩
  exact Fin.ext rfl

private def rotPrefixMap {n j : ℕ} (hj : j ≤ n) (π : Equiv.Perm (Fin n)) : Fin j → Fin n :=
  fun i => π ⟨i.val, i.isLt.trans_le hj⟩

private lemma rot_shuffledPrefix_eq_prefixMap_sum {n j : ℕ} (hj : j ≤ n) (a : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    shuffledPrefix a π j = ∑ i : Fin j, a (rotPrefixMap hj π i) :=
  rot_shuffledPrefix_eq_sum_fin hj a π

private lemma prefixClass_swap_closed {n j : ℕ} (π0 : Equiv.Perm (Fin n))
    {i l : Fin n} (hi : j ≤ i.val) (hl : j ≤ l.val) (π : Equiv.Perm (Fin n)) :
    π ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
        ∀ u : Fin n, u.val < j → τ u = π0 u) ↔
      rotSwapPositions i l π ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
        ∀ u : Fin n, u.val < j → τ u = π0 u) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h u hu
    have hui : u ≠ i := fun h' => by subst h'; omega
    have hul : u ≠ l := fun h' => by subst h'; omega
    simpa [rotSwapPositions, Equiv.swap_apply_of_ne_of_ne hui hul] using h u hu
  · intro h u hu
    have hui : u ≠ i := fun h' => by subst h'; omega
    have hul : u ≠ l := fun h' => by subst h'; omega
    have hh := h u hu
    simpa [rotSwapPositions, Equiv.swap_apply_of_ne_of_ne hui hul] using hh

private lemma fiber_weighted_sum {n j m : ℕ} (hjm : j ≤ m) (hm : m < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (π0 : Equiv.Perm (Fin n))
    (g : Equiv.Perm (Fin n) → ℝ)
    (hg : ∀ π, (∀ u : Fin n, u.val < j → π u = π0 u) → g π = g π0) :
    ((n : ℝ) - j) * ∑ π ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
        ∀ u : Fin n, u.val < j → τ u = π0 u),
        g π * shuffledPrefix a π m =
      ((n : ℝ) - m) * ∑ π ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
        ∀ u : Fin n, u.val < j → τ u = π0 u),
        g π * shuffledPrefix a π j := by
  classical
  let C' : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => ∀ u : Fin n, u.val < j → τ u = π0 u)
  have hC : ∀ i l : Fin n, j ≤ i.val → j ≤ l.val →
      ∀ π, π ∈ C' ↔ rotSwapPositions i l π ∈ C' := by
    intro i l hi hl π
    exact prefixClass_swap_closed π0 hi hl π
  have h := rot_sum_class_prefix hjm hm a ha C' hC
  have hgm : ∑ π ∈ C', g π * shuffledPrefix a π m =
      g π0 * ∑ π ∈ C', shuffledPrefix a π m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π hπ
    have hπ' := (Finset.mem_filter.mp hπ).2
    rw [hg π hπ', mul_comm]
  have hgj : ∑ π ∈ C', g π * shuffledPrefix a π j =
      g π0 * ∑ π ∈ C', shuffledPrefix a π j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π hπ
    have hπ' := (Finset.mem_filter.mp hπ).2
    rw [hg π hπ', mul_comm]
  rw [hgm, hgj]
  calc
    ((n : ℝ) - j) * (g π0 * ∑ π ∈ C', shuffledPrefix a π m) =
        g π0 * (((n : ℝ) - j) * ∑ π ∈ C', shuffledPrefix a π m) := by ring
    _ = g π0 * (((n : ℝ) - m) * ∑ π ∈ C', shuffledPrefix a π j) := by rw [h]
    _ = ((n : ℝ) - m) * (g π0 * ∑ π ∈ C', shuffledPrefix a π j) := by ring

private lemma weighted_sum_shuffledPrefix_eq {n j m : ℕ} (hjm : j ≤ m) (hm : m < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (g : Equiv.Perm (Fin n) → ℝ)
    (hg : ∀ π π', (∀ u : Fin n, u.val < j → π u = π' u) → g π = g π') :
    ((n : ℝ) - j) * ∑ π : Equiv.Perm (Fin n), g π * shuffledPrefix a π m =
      ((n : ℝ) - m) * ∑ π : Equiv.Perm (Fin n), g π * shuffledPrefix a π j := by
  classical
  have hjn : j ≤ n := le_of_lt (hjm.trans_lt hm)
  let F : Equiv.Perm (Fin n) → (Fin j → Fin n) := rotPrefixMap hjn
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin n))) F
    (fun π => g π * shuffledPrefix a π m)
  have hfibj := Finset.sum_fiberwise (Finset.univ : Finset (Equiv.Perm (Fin n))) F
    (fun π => g π * shuffledPrefix a π j)
  rw [← hfib, ← hfibj, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  let C : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun π => F π = y)
  by_cases hCne : C.Nonempty
  · obtain ⟨π0, hπ0⟩ := hCne
    have hsame : ∀ π ∈ C, ∀ u : Fin n, u.val < j → π u = π0 u := by
      intro π hπ u hu
      have hF : F π = F π0 := by
        rw [show F π = y from (Finset.mem_filter.mp hπ).2,
          show F π0 = y from (Finset.mem_filter.mp hπ0).2]
      have hh := congrFun hF (⟨u.val, by omega⟩ : Fin j)
      simpa [F, rotPrefixMap] using hh
    have hCeq : C = Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
        ∀ u : Fin n, u.val < j → τ u = π0 u) := by
      ext π
      constructor
      · intro hπ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame π hπ⟩
      · intro hπ
        have hπ' := (Finset.mem_filter.mp hπ).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        funext i
        have h0 : y i = π0 ⟨i.val, by omega⟩ := by
          rw [← (Finset.mem_filter.mp hπ0).2]
          rfl
        rw [h0]
        exact hπ' ⟨i.val, by omega⟩ i.isLt
    have hgC : ∀ π, (∀ u : Fin n, u.val < j → π u = π0 u) → g π = g π0 := fun π hπ =>
      hg π π0 hπ
    have hff := fiber_weighted_sum hjm hm a ha π0 g hgC
    simpa [C, hCeq] using hff
  · have hCempty : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => F π = y)) = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hCne
    rw [hCempty]
    simp

open scoped unitInterval


private noncomputable def centredM (n : ℕ) (a : Fin n → ℝ) (i : ℕ)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  ((n : ℝ) / ((n : ℝ) - (i : ℝ))) * shuffledPrefix a π i

private lemma centredM_zero (n : ℕ) (a : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    centredM n a 0 π = 0 := by
  simp [centredM, shuffledPrefix]

private lemma centredM_eq_of_agree {n j k : ℕ} (a : Fin n → ℝ) (hjk : k ≤ j)
    {π π' : Equiv.Perm (Fin n)} (h : ∀ i : Fin n, i.val < j → π i = π' i) :
    centredM n a k π = centredM n a k π' := by
  simp only [centredM]
  rw [rot_prefix_eq_of_agree h hjk]

private noncomputable def nextCross (Mseq : ℕ → ℝ) (N0 : ℕ) (δ : ℝ) (i : ℕ) : ℕ := by
  classical
  exact if hex : ∃ j, i < j ∧ j ≤ N0 ∧ δ < |Mseq j - Mseq i| then Nat.find hex else N0 + 1

private lemma nextCross_gt_le {Mseq : ℕ → ℝ} {N0 : ℕ} {δ : ℝ} {i : ℕ} (hi : i ≤ N0) :
    i < nextCross Mseq N0 δ i ∧ nextCross Mseq N0 δ i ≤ N0 + 1 := by
  unfold nextCross
  by_cases hex : ∃ j, i < j ∧ j ≤ N0 ∧ δ < |Mseq j - Mseq i|
  · rw [dite_eq_left hex]
    have hs := Nat.find_spec hex
    exact ⟨hs.1, hs.2.1.trans (Nat.le_succ N0)⟩
  · rw [dite_eq_right hex]
    omega

private lemma nextCross_le_N0_of_le {Mseq : ℕ → ℝ} {N0 : ℕ} {δ : ℝ} {i : ℕ} (hi : i ≤ N0) :
    nextCross Mseq N0 δ i ≤ N0 →
      i < nextCross Mseq N0 δ i ∧ δ < |Mseq (nextCross Mseq N0 δ i) - Mseq i| := by
  intro hle
  have hgt := (nextCross_gt_le (Mseq := Mseq) (N0 := N0) (δ := δ) hi).1
  refine ⟨hgt, ?_⟩
  unfold nextCross at hle ⊢
  by_cases hex : ∃ j, i < j ∧ j ≤ N0 ∧ δ < |Mseq j - Mseq i|
  · rw [dite_eq_left hex] at hle ⊢
    exact (Nat.find_spec hex).2.2
  · rw [dite_eq_right hex] at hle
    omega

private lemma nextCross_no_cross_of_gt_N0 {Mseq : ℕ → ℝ} {N0 : ℕ} {δ : ℝ} {i : ℕ}
    (h : nextCross Mseq N0 δ i = N0 + 1) :
    ∀ j, i < j → j ≤ N0 → ¬ δ < |Mseq j - Mseq i| := by
  intro j hij hj hlt
  have hex : ∃ j, i < j ∧ j ≤ N0 ∧ δ < |Mseq j - Mseq i| := ⟨j, hij, hj, hlt⟩
  unfold nextCross at h
  rw [dite_eq_left hex] at h
  have := (Nat.find_spec hex).2.1
  omega

private lemma nextCross_eq_iff {Mseq : ℕ → ℝ} {N0 : ℕ} {δ : ℝ} {i j : ℕ}
    (hij : i < j) (hj : j ≤ N0) :
    nextCross Mseq N0 δ i = j ↔
      δ < |Mseq j - Mseq i| ∧ ∀ k, i < k → k < j → ¬ δ < |Mseq k - Mseq i| := by
  constructor
  · intro h
    have hi : i ≤ N0 := by omega
    have hle : nextCross Mseq N0 δ i ≤ N0 := by rw [h]; exact hj
    have hspec := (nextCross_le_N0_of_le hi hle).2
    rw [h] at hspec
    refine ⟨hspec, ?_⟩
    intro k hik hkj hlt
    have hk : nextCross Mseq N0 δ i ≤ k := by
      unfold nextCross
      have hex : ∃ t, i < t ∧ t ≤ N0 ∧ δ < |Mseq t - Mseq i| := ⟨k, hik, by omega, hlt⟩
      rw [dite_eq_left hex]
      exact Nat.find_min' hex ⟨hik, by omega, hlt⟩
    omega
  · rintro ⟨hcross, hmin⟩
    have hex : ∃ t, i < t ∧ t ≤ N0 ∧ δ < |Mseq t - Mseq i| := ⟨j, hij, hj, hcross⟩
    unfold nextCross
    rw [dite_eq_left hex]
    have hle : Nat.find hex ≤ j := Nat.find_min' hex ⟨hij, hj, hcross⟩
    by_contra hne
    have hlt : Nat.find hex < j := lt_of_le_of_ne hle hne
    exact hmin (Nat.find hex) (Nat.find_spec hex).1 hlt (Nat.find_spec hex).2.2

private noncomputable def stopTau (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) :
    ℕ → Equiv.Perm (Fin n) → ℕ
  | 0, _ => 0
  | l + 1, π =>
      let cur := stopTau n a N0 δ l π
      if cur ≤ N0 then nextCross (fun i => centredM n a i π) N0 δ cur else cur

private lemma stopTau_zero (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ)
    (π : Equiv.Perm (Fin n)) : stopTau n a N0 δ 0 π = 0 := rfl

private lemma stopTau_succ (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) (l : ℕ)
    (π : Equiv.Perm (Fin n)) :
    stopTau n a N0 δ (l + 1) π =
      if stopTau n a N0 δ l π ≤ N0 then
        nextCross (fun i => centredM n a i π) N0 δ (stopTau n a N0 δ l π)
      else stopTau n a N0 δ l π := rfl

private lemma stopTau_le_succ (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) (l : ℕ)
    (π : Equiv.Perm (Fin n)) :
    stopTau n a N0 δ l π ≤ stopTau n a N0 δ (l + 1) π := by
  rw [stopTau_succ]
  split_ifs with h
  · exact (nextCross_gt_le h).1.le
  · exact le_rfl

private lemma stopTau_mono (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) (π : Equiv.Perm (Fin n)) :
    Monotone (fun l => stopTau n a N0 δ l π) :=
  monotone_nat_of_le_succ (stopTau_le_succ n a N0 δ · π)

private lemma stopTau_le_N0_succ (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) (l : ℕ)
    (π : Equiv.Perm (Fin n)) :
    stopTau n a N0 δ l π ≤ N0 + 1 := by
  induction l with
  | zero => simp [stopTau_zero]
  | succ l ih =>
      rw [stopTau_succ]
      split_ifs with h
      · exact (nextCross_gt_le h).2
      · exact ih

private lemma stopTau_lt_succ_of_le_N0 (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) (l : ℕ)
    (π : Equiv.Perm (Fin n)) (h : stopTau n a N0 δ l π ≤ N0) :
    stopTau n a N0 δ l π < stopTau n a N0 δ (l + 1) π := by
  rw [stopTau_succ, ite_eq_left h]
  exact (nextCross_gt_le h).1

private lemma stopTau_eq_of_gt_N0 (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) (l : ℕ)
    (π : Equiv.Perm (Fin n)) (h : N0 < stopTau n a N0 δ l π) :
    stopTau n a N0 δ (l + 1) π = stopTau n a N0 δ l π := by
  rw [stopTau_succ, ite_eq_right (by omega)]

private lemma stopTau_self_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) (l : ℕ)
    (π : Equiv.Perm (Fin n)) (h : stopTau n a N0 δ l π ≤ N0) :
    l ≤ stopTau n a N0 δ l π := by
  induction l with
  | zero => exact Nat.zero_le _
  | succ l ih =>
      by_cases hprev : stopTau n a N0 δ l π ≤ N0
      · have hlt := stopTau_lt_succ_of_le_N0 n a N0 δ l π hprev
        have := ih hprev
        omega
      · have hgt : N0 < stopTau n a N0 δ l π := by omega
        rw [stopTau_eq_of_gt_N0 n a N0 δ l π hgt] at h
        omega

private lemma stopTau_N0_succ (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ)
    (π : Equiv.Perm (Fin n)) :
    stopTau n a N0 δ (N0 + 1) π = N0 + 1 := by
  have hle := stopTau_le_N0_succ n a N0 δ (N0 + 1) π
  by_cases h : stopTau n a N0 δ (N0 + 1) π ≤ N0
  · have := stopTau_self_le n a N0 δ (N0 + 1) π h
    omega
  · omega

private lemma stopTau_block_M_osc (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (l : ℕ) (π : Equiv.Perm (Fin n)) {i j : ℕ}
    (hi1 : stopTau n a N0 δ l π ≤ i)
    (hi2 : i < stopTau n a N0 δ (l + 1) π)
    (hj1 : stopTau n a N0 δ l π ≤ j)
    (hj2 : j < stopTau n a N0 δ (l + 1) π)
    (hiN : i ≤ N0) (hjN : j ≤ N0) :
    |centredM n a i π - centredM n a j π| ≤ 2 * δ := by
  have hbase : ∀ k, stopTau n a N0 δ l π ≤ k → k < stopTau n a N0 δ (l + 1) π →
      k ≤ N0 →
      |centredM n a k π - centredM n a (stopTau n a N0 δ l π) π| ≤ δ := by
    intro k hk1 hk2 hkN
    by_cases hcur : stopTau n a N0 δ l π ≤ N0
    · rw [stopTau_succ, ite_eq_left hcur] at hk2
      have hgt := (nextCross_gt_le (Mseq := fun i => centredM n a i π) (N0 := N0) (δ := δ)
        hcur).1
      have hleN := (nextCross_gt_le (Mseq := fun i => centredM n a i π) (N0 := N0) (δ := δ)
        hcur).2
      by_cases heq : k = stopTau n a N0 δ l π
      · rw [heq, sub_self, abs_zero]
        exact hδ
      · have hk_gt : stopTau n a N0 δ l π < k := by omega
        have hnot : ¬ δ < |centredM n a k π - centredM n a (stopTau n a N0 δ l π) π| := by
          by_contra hlt
          have hnext_le : nextCross (fun i => centredM n a i π) N0 δ
              (stopTau n a N0 δ l π) ≤ k := by
            unfold nextCross
            have hex : ∃ t, stopTau n a N0 δ l π < t ∧ t ≤ N0 ∧
                δ < |centredM n a t π - centredM n a (stopTau n a N0 δ l π) π| :=
              ⟨k, hk_gt, hkN, hlt⟩
            rw [dite_eq_left hex]
            exact Nat.find_min' hex ⟨hk_gt, hkN, hlt⟩
          omega
        exact le_of_not_gt hnot
    · have hcur_eq : stopTau n a N0 δ l π = N0 + 1 := by
        have hle := stopTau_le_N0_succ n a N0 δ l π
        omega
      rw [stopTau_succ, ite_eq_right hcur] at hk2
      omega
  have h1 := hbase i hi1 hi2 hiN
  have h2 := hbase j hj1 hj2 hjN
  calc
    |centredM n a i π - centredM n a j π| =
        |(centredM n a i π - centredM n a (stopTau n a N0 δ l π) π) -
          (centredM n a j π - centredM n a (stopTau n a N0 δ l π) π)| := by ring_nf
    _ ≤ |centredM n a i π - centredM n a (stopTau n a N0 δ l π) π| +
        |centredM n a j π - centredM n a (stopTau n a N0 δ l π) π| := abs_sub _ _
    _ ≤ δ + δ := add_le_add h1 h2
    _ = 2 * δ := by ring


private def PrefixMeas {n : ℕ} (j : ℕ) (g : Equiv.Perm (Fin n) → ℝ) : Prop :=
  ∀ π π', (∀ i : Fin n, i.val < j → π i = π' i) → g π = g π'

private def IsPermStopping {n : ℕ} (τ : Equiv.Perm (Fin n) → ℕ) : Prop :=
  ∀ j : ℕ, ∀ π π', (∀ i : Fin n, i.val < j → π i = π' i) → (τ π = j ↔ τ π' = j)

private lemma prefixMeas_mul {n j : ℕ} {g h : Equiv.Perm (Fin n) → ℝ}
    (hg : PrefixMeas j g) (hh : PrefixMeas j h) : PrefixMeas j (fun π => g π * h π) := by
  intro π π' hagree
  change g π * h π = g π' * h π'
  rw [hg π π' hagree, hh π π' hagree]

private lemma prefixMeas_const {n j : ℕ} (c : ℝ) : PrefixMeas j (fun _ : Equiv.Perm (Fin n) => c) :=
  fun _ _ _ => rfl

private lemma stopping_le_iff {n : ℕ} {τ : Equiv.Perm (Fin n) → ℕ} (hτ : IsPermStopping τ)
    {k : ℕ} {π π' : Equiv.Perm (Fin n)}
    (h : ∀ i : Fin n, i.val < k → π i = π' i) : τ π ≤ k ↔ τ π' ≤ k := by
  constructor
  · intro hle
    let l := τ π
    have hlk : l ≤ k := hle
    have hl : τ π = l := rfl
    have h' := (hτ l π π' (fun i hi => h i (lt_of_lt_of_le hi hlk))).mp hl
    show τ π' ≤ k
    rw [h']
    exact hlk
  · intro hle
    let l := τ π'
    have hlk : l ≤ k := hle
    have hl : τ π' = l := rfl
    have h' := (hτ l π' π (fun i hi => (h i (lt_of_lt_of_le hi hlk)).symm)).mp hl
    show τ π ≤ k
    rw [h']
    exact hlk

private lemma prefixMeas_of_stopping_le {n : ℕ} {τ : Equiv.Perm (Fin n) → ℕ}
    (hτ : IsPermStopping τ) (j : ℕ) :
    PrefixMeas j (fun π => if τ π ≤ j then (1 : ℝ) else 0) := by
  intro π π' hagree
  have h := stopping_le_iff hτ hagree
  simp only [h]

private lemma prefixMeas_of_stopping_bound {n : ℕ} (a : Fin n → ℝ)
    {τ : Equiv.Perm (Fin n) → ℕ} (hτ : IsPermStopping τ) (k : ℕ) :
    PrefixMeas k (fun π => centredM n a (τ π) π * (if τ π ≤ k then (1 : ℝ) else 0)) := by
  intro π π' hagree
  have hle := stopping_le_iff hτ hagree
  by_cases hk : τ π ≤ k
  · have hk' : τ π' ≤ k := hle.mp hk
    let l := τ π
    have hl : τ π = l := rfl
    have hlk : l ≤ k := hk
    have hτeq : τ π' = l :=
      (hτ l π π' (fun i hi => hagree i (lt_of_lt_of_le hi hlk))).mp hl
    have hM : centredM n a (τ π) π = centredM n a (τ π') π' := by
      rw [hτeq]
      exact centredM_eq_of_agree a (le_refl l) (fun i hi =>
        hagree i (lt_of_lt_of_le hi hlk))
    simp [hk, hk', hM]
  · have hk' : ¬ τ π' ≤ k := fun h => hk (hle.mpr h)
    simp [hk, hk']

private lemma stopTau_stopping (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) (l : ℕ) :
    IsPermStopping (fun π => stopTau n a N0 δ l π) := by
  induction l with
  | zero =>
      intro j π π' _
      simp [stopTau_zero]
  | succ l ih =>
      intro j π π' hagree
      change stopTau n a N0 δ (l + 1) π = j ↔ stopTau n a N0 δ (l + 1) π' = j
      have h_eq_of_le : stopTau n a N0 δ l π ≤ j →
          stopTau n a N0 δ l π' = stopTau n a N0 δ l π := by
        intro hle
        let k := stopTau n a N0 δ l π
        have hkj : k ≤ j := hle
        exact (ih k π π' (fun i hi => hagree i (lt_of_lt_of_le hi hkj))).mp rfl
      have h_eq_of_le' : stopTau n a N0 δ l π' ≤ j →
          stopTau n a N0 δ l π = stopTau n a N0 δ l π' := by
        intro hle
        let k := stopTau n a N0 δ l π'
        have hkj : k ≤ j := hle
        exact (ih k π' π (fun i hi => (hagree i (lt_of_lt_of_le hi hkj)).symm)).mp rfl
      have h_lt_iff : stopTau n a N0 δ l π < j ↔ stopTau n a N0 δ l π' < j := by
        constructor
        · intro hlt
          have hle' : stopTau n a N0 δ l π' ≤ j :=
            (stopping_le_iff ih (k := j) hagree).mp hlt.le
          by_contra hnot
          have heq : stopTau n a N0 δ l π' = j := le_antisymm hle' (le_of_not_gt hnot)
          have hπ := (ih j π π' hagree).mpr heq
          omega
        · intro hlt
          have hle : stopTau n a N0 δ l π ≤ j :=
            (stopping_le_iff ih (k := j) hagree).mpr hlt.le
          by_contra hnot
          have heq : stopTau n a N0 δ l π = j := le_antisymm hle (le_of_not_gt hnot)
          have hπ' := (ih j π π' hagree).mp heq
          omega
      by_cases hjN : j ≤ N0
      · by_cases hlt : stopTau n a N0 δ l π < j
        · have heq' : stopTau n a N0 δ l π' = stopTau n a N0 δ l π := h_eq_of_le hlt.le
          let cur := stopTau n a N0 δ l π
          have hcurN : cur < N0 := lt_of_lt_of_le hlt hjN
          have hM_agree : ∀ k ≤ j, centredM n a k π = centredM n a k π' := by
            intro k hk
            exact centredM_eq_of_agree a hk hagree
          have hpred : (δ < |centredM n a j π - centredM n a cur π| ∧
                ∀ k, cur < k → k < j → ¬ δ < |centredM n a k π - centredM n a cur π|) ↔
              (δ < |centredM n a j π' - centredM n a cur π'| ∧
                ∀ k, cur < k → k < j → ¬ δ < |centredM n a k π' - centredM n a cur π'|) := by
            have hjM : centredM n a j π = centredM n a j π' := hM_agree j le_rfl
            have hcM : centredM n a cur π = centredM n a cur π' := hM_agree cur (le_of_lt hlt)
            have hkM : ∀ k, cur < k → k < j → centredM n a k π = centredM n a k π' :=
              fun k hk1 hk2 => hM_agree k (le_of_lt hk2)
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨by simpa [hjM, hcM] using h1, ?_⟩
              intro k hk1 hk2 hltδ
              apply h2 k hk1 hk2
              simpa [hkM k hk1 hk2, hcM] using hltδ
            · rintro ⟨h1, h2⟩
              refine ⟨by simpa [hjM, hcM] using h1, ?_⟩
              intro k hk1 hk2 hltδ
              apply h2 k hk1 hk2
              simpa [hkM k hk1 hk2, hcM] using hltδ
          have hcross1 := nextCross_eq_iff
            (Mseq := fun i => centredM n a i π) (N0 := N0) (δ := δ) (i := cur) (j := j)
            (by omega) hjN
          have hcross2 := nextCross_eq_iff
            (Mseq := fun i => centredM n a i π') (N0 := N0) (δ := δ) (i := cur) (j := j)
            (by omega) hjN
          rw [stopTau_succ, stopTau_succ,
            ite_eq_left (by omega : stopTau n a N0 δ l π ≤ N0),
            ite_eq_left (by omega : stopTau n a N0 δ l π' ≤ N0)]
          have hπ'cur : stopTau n a N0 δ l π' = cur := heq'
          rw [hπ'cur]
          constructor
          · intro h
            exact hcross2.mpr (hpred.mp (hcross1.mp h))
          · intro h
            exact hcross1.mpr (hpred.mpr (hcross2.mp h))
        · have hnot' : ¬ stopTau n a N0 δ l π' < j := fun h => hlt (h_lt_iff.mpr h)
          have hτπ_ge : j ≤ stopTau n a N0 δ l π := le_of_not_gt hlt
          have hτπ'_ge : j ≤ stopTau n a N0 δ l π' := le_of_not_gt hnot'
          constructor
          · intro hstep
            have hτl_le : stopTau n a N0 δ l π ≤ stopTau n a N0 δ (l + 1) π :=
              stopTau_le_succ n a N0 δ l π
            have : stopTau n a N0 δ l π = j := le_antisymm (hτl_le.trans_eq hstep) hτπ_ge
            have hleN : stopTau n a N0 δ l π ≤ N0 := by omega
            have hltN := stopTau_lt_succ_of_le_N0 n a N0 δ l π hleN
            omega
          · intro hstep
            have hτl_le : stopTau n a N0 δ l π' ≤ stopTau n a N0 δ (l + 1) π' :=
              stopTau_le_succ n a N0 δ l π'
            have hlej : stopTau n a N0 δ l π' ≤ j := hτl_le.trans_eq hstep
            have hτeq : stopTau n a N0 δ l π' = stopTau n a N0 δ l π := (h_eq_of_le' hlej).symm
            have heqτ : stopTau n a N0 δ l π' = j := le_antisymm hlej hτπ'_ge
            have hleN : stopTau n a N0 δ l π' ≤ N0 := by omega
            have hltN := stopTau_lt_succ_of_le_N0 n a N0 δ l π' hleN
            omega
      · by_cases hjmax : j = N0 + 1
        · subst j
          have hτeq : stopTau n a N0 δ l π' = stopTau n a N0 δ l π :=
            h_eq_of_le (stopTau_le_N0_succ n a N0 δ l π)
          by_cases hcur : stopTau n a N0 δ l π ≤ N0
          · have hcur' : stopTau n a N0 δ l π' ≤ N0 := by omega
            have hM_agree : ∀ k ≤ N0, centredM n a k π = centredM n a k π' := by
              intro k hk
              exact centredM_eq_of_agree (n := n) (j := N0 + 1) (k := k) a (by omega) hagree
            have hex_iff :
                (∃ t, stopTau n a N0 δ l π < t ∧ t ≤ N0 ∧
                    δ < |centredM n a t π - centredM n a (stopTau n a N0 δ l π) π|) ↔
                (∃ t, stopTau n a N0 δ l π' < t ∧ t ≤ N0 ∧
                    δ < |centredM n a t π' - centredM n a (stopTau n a N0 δ l π') π'|) := by
              rw [hτeq]
              constructor <;> rintro ⟨t, ht1, ht2, ht3⟩ <;> refine ⟨t, ht1, ht2, ?_⟩
              · simpa [hM_agree t ht2, hM_agree _ (by omega : stopTau n a N0 δ l π ≤ N0)] using ht3
              · simpa [hM_agree t ht2, hM_agree _ (by omega : stopTau n a N0 δ l π ≤ N0)] using ht3
            have hleN_iff (π0 : Equiv.Perm (Fin n)) (hπ0 : stopTau n a N0 δ l π0 ≤ N0) :
                nextCross (fun i => centredM n a i π0) N0 δ (stopTau n a N0 δ l π0) ≤ N0 ↔
                  ∃ t, stopTau n a N0 δ l π0 < t ∧ t ≤ N0 ∧
                    δ < |centredM n a t π0 - centredM n a (stopTau n a N0 δ l π0) π0| := by
              constructor
              · intro hle
                have hspec := nextCross_le_N0_of_le
                  (Mseq := fun i => centredM n a i π0) (N0 := N0) (δ := δ) hπ0 hle
                exact ⟨_, hspec.1, hle, hspec.2⟩
              · rintro ⟨t, h1, h2, h3⟩
                unfold nextCross
                have hex : ∃ s, stopTau n a N0 δ l π0 < s ∧ s ≤ N0 ∧
                    δ < |centredM n a s π0 - centredM n a (stopTau n a N0 δ l π0) π0| :=
                  ⟨t, h1, h2, h3⟩
                rw [dite_eq_left hex]
                exact (Nat.find_min' hex ⟨h1, h2, h3⟩).trans h2
            have hle_iff :
                nextCross (fun i => centredM n a i π) N0 δ (stopTau n a N0 δ l π) ≤ N0 ↔
                  nextCross (fun i => centredM n a i π') N0 δ (stopTau n a N0 δ l π') ≤ N0 := by
              have h1 := (hleN_iff π hcur).trans hex_iff
              have h2 := hleN_iff π' hcur'
              exact h1.trans h2.symm
            rw [stopTau_succ, stopTau_succ, ite_eq_left hcur, ite_eq_left hcur']
            have hfin (π0 : Equiv.Perm (Fin n)) (hπ0 : stopTau n a N0 δ l π0 ≤ N0) :
                (nextCross (fun i => centredM n a i π0) N0 δ (stopTau n a N0 δ l π0) = N0 + 1) ↔
                  ¬ nextCross (fun i => centredM n a i π0) N0 δ (stopTau n a N0 δ l π0) ≤ N0 := by
              have hgt := (nextCross_gt_le (Mseq := fun i => centredM n a i π0)
                (N0 := N0) (δ := δ) hπ0).2
              constructor
              · intro heq hle; omega
              · intro hnot
                omega
            rw [hfin π hcur, hfin π' hcur']
            exact not_congr hle_iff
          · have hcur_eq : stopTau n a N0 δ l π = N0 + 1 := by
              have := stopTau_le_N0_succ n a N0 δ l π; omega
            have hcur'_eq : stopTau n a N0 δ l π' = N0 + 1 := by
              have := stopTau_le_N0_succ n a N0 δ l π'; omega
            rw [stopTau_succ, stopTau_succ,
              ite_eq_right (by omega : ¬ stopTau n a N0 δ l π ≤ N0),
              ite_eq_right (by omega : ¬ stopTau n a N0 δ l π' ≤ N0)]
            rw [hcur_eq, hcur'_eq]
        · have hjgt : N0 + 1 < j := by omega
          have hle1 := stopTau_le_N0_succ n a N0 δ (l + 1) π
          have hle2 := stopTau_le_N0_succ n a N0 δ (l + 1) π'
          constructor
          · intro heq; omega
          · intro heq; omega

private lemma stopTau_min_N0_stopping (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) (l : ℕ) :
    IsPermStopping (fun π => min (stopTau n a N0 δ l π) N0) := by
  have hτ := stopTau_stopping n a N0 δ l
  intro j π π' hagree
  change min (stopTau n a N0 δ l π) N0 = j ↔ min (stopTau n a N0 δ l π') N0 = j
  by_cases hj : j < N0
  · have hiff : (min (stopTau n a N0 δ l π) N0 = j) ↔ (stopTau n a N0 δ l π = j) := by
      constructor
      · intro h; omega
      · intro h; omega
    have hiff' : (min (stopTau n a N0 δ l π') N0 = j) ↔ (stopTau n a N0 δ l π' = j) := by
      constructor
      · intro h; omega
      · intro h; omega
    rw [hiff, hiff', hτ j π π' hagree]
  · by_cases hjN : j = N0
    · subst j
      have hle_iff := stopping_le_iff hτ (k := N0) hagree
      -- min τ N0 = N0 ↔ τ ≥ N0 ↔ ¬ τ ≤ N0-1? For N0=0 handle.
      by_cases hN0 : N0 = 0
      · subst N0; simp
      · have hge_iff : N0 ≤ stopTau n a N0 δ l π ↔ N0 ≤ stopTau n a N0 δ l π' := by
          have hprev := stopping_le_iff hτ (k := N0 - 1)
            (fun i hi => hagree i (by omega))
          omega
        have hiff : (min (stopTau n a N0 δ l π) N0 = N0) ↔
            N0 ≤ stopTau n a N0 δ l π := by
          constructor
          · intro h; omega
          · intro h; omega
        have hiff' : (min (stopTau n a N0 δ l π') N0 = N0) ↔
            N0 ≤ stopTau n a N0 δ l π' := by
          constructor
          · intro h; omega
          · intro h; omega
        rw [hiff, hiff', hge_iff]
    · have hjgt : N0 < j := by omega
      have h1 := Nat.min_le_right (stopTau n a N0 δ l π) N0
      have h2 := Nat.min_le_right (stopTau n a N0 δ l π') N0
      constructor
      · intro h; omega
      · intro h; omega

private lemma weighted_centredM_eq {n j m : ℕ} (hjm : j ≤ m) (hm : m < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (g : Equiv.Perm (Fin n) → ℝ)
    (hg : PrefixMeas j g) :
    ∑ π, g π * centredM n a m π = ∑ π, g π * centredM n a j π := by
  have h := weighted_sum_shuffledPrefix_eq hjm hm a ha g hg
  have hnj : (0 : ℝ) < (n : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_le_of_lt hjm hm)
    linarith
  have hnm : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hm
    linarith
  have hA : ∑ π, g π * shuffledPrefix a π m =
      ((n : ℝ) - (m : ℝ)) / ((n : ℝ) - (j : ℝ)) *
        ∑ π, g π * shuffledPrefix a π j := by
    have h' : ((n : ℝ) - (j : ℝ)) * (∑ π, g π * shuffledPrefix a π m) =
        ((n : ℝ) - (m : ℝ)) * (∑ π, g π * shuffledPrefix a π j) := h
    rw [div_mul_eq_mul_div, eq_div_iff hnj.ne']
    linarith only [h']
  have hL : ∑ π, g π * centredM n a m π =
      ((n : ℝ) / ((n : ℝ) - (m : ℝ))) * ∑ π, g π * shuffledPrefix a π m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    simp only [centredM]
    ring
  have hR : ∑ π, g π * centredM n a j π =
      ((n : ℝ) / ((n : ℝ) - (j : ℝ))) * ∑ π, g π * shuffledPrefix a π j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    simp only [centredM]
    ring
  rw [hL, hR, hA]
  field_simp [hnj.ne', hnm.ne']

private lemma weighted_increment_zero {n i : ℕ} (hi : i + 1 < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (g : Equiv.Perm (Fin n) → ℝ)
    (hg : PrefixMeas i g) :
    ∑ π, g π * (centredM n a (i + 1) π - centredM n a i π) = 0 := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have h := weighted_centredM_eq (Nat.le_succ i) hi a ha g hg
  rw [h, sub_self]

private lemma sum_range_ite_Ico (f : ℕ → ℝ) {N r s : ℕ} (hsN : s ≤ N) :
    ∑ k ∈ Finset.range N, (if r ≤ k ∧ k < s then f k else 0) =
      ∑ k ∈ Finset.Ico r s, f k := by
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range N).filter (fun k => r ≤ k ∧ k < s) = Finset.Ico r s := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilter]

private lemma sum_Ico_succ_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst a
      simp
  | succ b ih =>
      by_cases h : a ≤ b
      · rw [Finset.sum_Ico_succ_top h, ih h]
        ring
      · have hab' : a = b + 1 := by omega
        subst a
        simp

private lemma telescope_range (f : ℕ → ℝ) (L : ℕ) :
    ∑ l ∈ Finset.range L, (f (l + 1) - f l) = f L - f 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private lemma sum_stopping_pair_eq {n : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    {N0 : ℕ} (hN0 : N0 < n)
    {r0 s0 : Equiv.Perm (Fin n) → ℕ}
    (hr0 : IsPermStopping r0) (hs0 : IsPermStopping s0)
    (_hr0N : ∀ π, r0 π ≤ N0) (hs0N : ∀ π, s0 π ≤ N0)
    (hle : ∀ π, r0 π ≤ s0 π) :
    ∑ π, centredM n a (r0 π) π * centredM n a (s0 π) π =
      ∑ π, centredM n a (r0 π) π ^ 2 := by
  have hpoint : ∀ π,
      centredM n a (s0 π) π - centredM n a (r0 π) π =
        ∑ k ∈ Finset.range N0,
          ((if r0 π ≤ k then (1 : ℝ) else 0) * (if k < s0 π then (1 : ℝ) else 0)) *
            (centredM n a (k + 1) π - centredM n a k π) := by
    intro π
    have hrs : r0 π ≤ s0 π := hle π
    have hsN : s0 π ≤ N0 := hs0N π
    have hterm : ∀ k,
        ((if r0 π ≤ k then (1 : ℝ) else 0) * (if k < s0 π then (1 : ℝ) else 0)) *
            (centredM n a (k + 1) π - centredM n a k π) =
          if r0 π ≤ k ∧ k < s0 π then
            (centredM n a (k + 1) π - centredM n a k π) else 0 := by
      intro k
      by_cases h1 : r0 π ≤ k
      · by_cases h2 : k < s0 π
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    simp_rw [hterm]
    rw [sum_range_ite_Ico _ hsN]
    exact (sum_Ico_succ_sub (fun k => centredM n a k π) hrs).symm
  have hdecomp : ∀ π, centredM n a (r0 π) π * centredM n a (s0 π) π =
      centredM n a (r0 π) π ^ 2 +
        centredM n a (r0 π) π * (centredM n a (s0 π) π - centredM n a (r0 π) π) := by
    intro π; ring
  simp_rw [hdecomp, Finset.sum_add_distrib]
  have hzero : ∑ π, centredM n a (r0 π) π *
      (centredM n a (s0 π) π - centredM n a (r0 π) π) = 0 := by
    simp_rw [hpoint, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k hk
    have hklt : k < N0 := Finset.mem_range.mp hk
    have hk1 : k + 1 < n := by omega
    let g : Equiv.Perm (Fin n) → ℝ := fun π =>
        centredM n a (r0 π) π * ((if r0 π ≤ k then (1 : ℝ) else 0) *
          (if k < s0 π then (1 : ℝ) else 0))
    have hg : PrefixMeas k g := by
      have h1 := prefixMeas_of_stopping_bound a hr0 k
      have h2 : PrefixMeas k (fun π : Equiv.Perm (Fin n) =>
          if k < s0 π then (1 : ℝ) else 0) := by
        intro π π' hagree
        have hle := stopping_le_iff hs0 hagree
        by_cases hks : k < s0 π
        · have hks' : k < s0 π' := by
            by_contra hnot
            have hle' : s0 π' ≤ k := le_of_not_gt hnot
            have : s0 π ≤ k := hle.mpr hle'
            omega
          simp [hks, hks']
        · have hks' : ¬ k < s0 π' := by
            intro hlt
            have hle1 : s0 π ≤ k := le_of_not_gt hks
            have hle2 : s0 π' ≤ k := hle.mp hle1
            omega
          simp [hks, hks']
      intro π π' hagree
      have h1' := h1 π π' hagree
      have h2' := h2 π π' hagree
      simpa [g, mul_assoc] using congrArg₂ (· * ·) h1' h2'
    have hsum := weighted_increment_zero hk1 a ha g hg
    simpa [g, mul_assoc] using hsum
  rw [hzero, add_zero]

private lemma sum_stopping_sq_le {n : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    {N0 : ℕ} (hN0 : N0 < n)
    {s0 : Equiv.Perm (Fin n) → ℕ} (hs0 : IsPermStopping s0)
    (hs0N : ∀ π, s0 π ≤ N0) :
    ∑ π, centredM n a (s0 π) π ^ 2 ≤ ∑ π, centredM n a N0 π ^ 2 := by
  have hconst : IsPermStopping (fun _ : Equiv.Perm (Fin n) => N0) := by
    intro j π π' _
    by_cases hj : N0 = j <;> simp [hj]
  have hp := sum_stopping_pair_eq a ha hN0 hs0 hconst hs0N (fun _ => le_rfl) (fun π => hs0N π)
  have hnonneg : 0 ≤ ∑ π, (centredM n a N0 π - centredM n a (s0 π) π) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ π, (centredM n a N0 π - centredM n a (s0 π) π) ^ 2 =
      ∑ π, centredM n a N0 π ^ 2 - ∑ π, centredM n a (s0 π) π ^ 2 := by
    have h1 : ∀ π, (centredM n a N0 π - centredM n a (s0 π) π) ^ 2 =
        centredM n a N0 π ^ 2 - 2 * (centredM n a (s0 π) π * centredM n a N0 π) +
          centredM n a (s0 π) π ^ 2 := by intro π; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2 : ∑ π, 2 * (centredM n a (s0 π) π * centredM n a N0 π) =
        2 * ∑ π, centredM n a (s0 π) π * centredM n a N0 π := by
      rw [Finset.mul_sum]
    rw [h2, hp]
    ring
  linarith


private lemma isPermStopping_min_const {n : ℕ} {τ : Equiv.Perm (Fin n) → ℕ} (c : ℕ)
    (hτ : IsPermStopping τ) : IsPermStopping (fun π => min (τ π) c) := by
  intro j π π' hagree
  change min (τ π) c = j ↔ min (τ π') c = j
  by_cases hj : j < c
  · have hiff : (min (τ π) c = j) ↔ (τ π = j) := by omega
    have hiff' : (min (τ π') c = j) ↔ (τ π' = j) := by omega
    rw [hiff, hiff', hτ j π π' hagree]
  · by_cases hjN : j = c
    · subst j
      by_cases hc : c = 0
      · subst c; simp
      · have hge : (c ≤ τ π) ↔ (c ≤ τ π') := by
          have hprev := stopping_le_iff hτ (k := c - 1)
            (fun i hi => hagree i (by omega))
          omega
        have hiff : (min (τ π) c = c) ↔ c ≤ τ π := by omega
        have hiff' : (min (τ π') c = c) ↔ c ≤ τ π' := by omega
        rw [hiff, hiff', hge]
    · have hjgt : c < j := by omega
      have h1 := Nat.min_le_right (τ π) c
      have h2 := Nat.min_le_right (τ π') c
      constructor
      · intro h; omega
      · intro h; omega

private lemma stopTau_min_N0_stopping' (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) (l : ℕ) :
    IsPermStopping (fun π => min (stopTau n a N0 δ l π) N0) :=
  isPermStopping_min_const N0 (stopTau_stopping n a N0 δ l)

private noncomputable def crossCount (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ l ∈ Finset.range (N0 + 1),
    if stopTau n a N0 δ (l + 1) π ≤ N0 then 1 else 0

private noncomputable def stopSigma (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ)
    (l : ℕ) (π : Equiv.Perm (Fin n)) : ℕ :=
  min (stopTau n a N0 δ l π) N0

private lemma stopSigma_stopping (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) (l : ℕ) :
    IsPermStopping (stopSigma n a N0 δ l) :=
  stopTau_min_N0_stopping' n a N0 δ l

private lemma stopSigma_zero (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ)
    (π : Equiv.Perm (Fin n)) : stopSigma n a N0 δ 0 π = 0 := by
  simp [stopSigma, stopTau_zero]

private lemma stopSigma_N0_succ (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ)
    (π : Equiv.Perm (Fin n)) : stopSigma n a N0 δ (N0 + 1) π = N0 := by
  simp [stopSigma, stopTau_N0_succ]

private lemma stopSigma_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ) (l : ℕ)
    (π : Equiv.Perm (Fin n)) : stopSigma n a N0 δ l π ≤ N0 :=
  Nat.min_le_right _ _

private lemma stopSigma_mono (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ)
    (π : Equiv.Perm (Fin n)) : Monotone (fun l => stopSigma n a N0 δ l π) := by
  intro l k hlk
  exact min_le_min (stopTau_mono n a N0 δ π hlk) le_rfl

private lemma stopTau_cross_spec (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (δ : ℝ)
    (l : ℕ) (π : Equiv.Perm (Fin n))
    (h : stopTau n a N0 δ (l + 1) π ≤ N0) :
    stopTau n a N0 δ l π < stopTau n a N0 δ (l + 1) π ∧
      δ < |centredM n a (stopTau n a N0 δ (l + 1) π) π -
        centredM n a (stopTau n a N0 δ l π) π| := by
  have hτl : stopTau n a N0 δ l π ≤ N0 :=
    (stopTau_le_succ n a N0 δ l π).trans h
  have hstep : stopTau n a N0 δ (l + 1) π =
      nextCross (fun i => centredM n a i π) N0 δ (stopTau n a N0 δ l π) := by
    rw [stopTau_succ, ite_eq_left hτl]
  rw [hstep] at h ⊢
  exact nextCross_le_N0_of_le (Mseq := fun i => centredM n a i π)
    (N0 := N0) (δ := δ) hτl h

private lemma sum_sigma_step_sq_eq (n : ℕ) (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    {N0 : ℕ} (hN0 : N0 < n) (δ : ℝ) (L : ℕ) :
    ∑ π : Equiv.Perm (Fin n), ∑ l ∈ Finset.range L,
        (centredM n a (stopSigma n a N0 δ (l + 1) π) π -
          centredM n a (stopSigma n a N0 δ l π) π) ^ 2 =
      ∑ π : Equiv.Perm (Fin n), centredM n a (stopSigma n a N0 δ L π) π ^ 2 -
        ∑ π : Equiv.Perm (Fin n), centredM n a (stopSigma n a N0 δ 0 π) π ^ 2 := by
  have hstep : ∀ l, ∑ π : Equiv.Perm (Fin n),
      (centredM n a (stopSigma n a N0 δ (l + 1) π) π -
        centredM n a (stopSigma n a N0 δ l π) π) ^ 2 =
      (∑ π : Equiv.Perm (Fin n), centredM n a (stopSigma n a N0 δ (l + 1) π) π ^ 2) -
        ∑ π : Equiv.Perm (Fin n), centredM n a (stopSigma n a N0 δ l π) π ^ 2 := by
    intro l
    have hpair := sum_stopping_pair_eq a ha hN0
      (stopSigma_stopping n a N0 δ l) (stopSigma_stopping n a N0 δ (l + 1))
      (fun π => stopSigma_le n a N0 δ l π) (fun π => stopSigma_le n a N0 δ (l + 1) π)
      (fun π => stopSigma_mono n a N0 δ π (Nat.le_succ l))
    have h1 : ∀ π : Equiv.Perm (Fin n),
        (centredM n a (stopSigma n a N0 δ (l + 1) π) π -
          centredM n a (stopSigma n a N0 δ l π) π) ^ 2 =
        centredM n a (stopSigma n a N0 δ (l + 1) π) π ^ 2 -
          2 * (centredM n a (stopSigma n a N0 δ l π) π *
            centredM n a (stopSigma n a N0 δ (l + 1) π) π) +
          centredM n a (stopSigma n a N0 δ l π) π ^ 2 := by intro π; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2 : ∑ π : Equiv.Perm (Fin n),
        2 * (centredM n a (stopSigma n a N0 δ l π) π *
          centredM n a (stopSigma n a N0 δ (l + 1) π) π) =
        2 * ∑ π : Equiv.Perm (Fin n),
          centredM n a (stopSigma n a N0 δ l π) π *
            centredM n a (stopSigma n a N0 δ (l + 1) π) π := by
      rw [Finset.mul_sum]
    rw [h2, hpair]
    ring
  have hswap : ∑ π : Equiv.Perm (Fin n), ∑ l ∈ Finset.range L,
        (centredM n a (stopSigma n a N0 δ (l + 1) π) π -
          centredM n a (stopSigma n a N0 δ l π) π) ^ 2 =
      ∑ l ∈ Finset.range L, ∑ π : Equiv.Perm (Fin n),
        (centredM n a (stopSigma n a N0 δ (l + 1) π) π -
          centredM n a (stopSigma n a N0 δ l π) π) ^ 2 := Finset.sum_comm
  rw [hswap]
  simp_rw [hstep]
  have hF := telescope_range
    (fun l => ∑ π : Equiv.Perm (Fin n), centredM n a (stopSigma n a N0 δ l π) π ^ 2) L
  exact hF

private lemma crossCount_bound (n : ℕ) (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    {N0 : ℕ} (hN0 : N0 < n) {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 * (∑ π : Equiv.Perm (Fin n), (crossCount n a N0 δ π : ℝ)) ≤
      ∑ π : Equiv.Perm (Fin n), centredM n a N0 π ^ 2 := by
  have hpoint : ∀ (π : Equiv.Perm (Fin n)) (l : ℕ),
      (if stopTau n a N0 δ (l + 1) π ≤ N0 then δ ^ 2 else 0) ≤
        (centredM n a (stopSigma n a N0 δ (l + 1) π) π -
          centredM n a (stopSigma n a N0 δ l π) π) ^ 2 := by
    intro π l
    by_cases h : stopTau n a N0 δ (l + 1) π ≤ N0
    · rw [ite_eq_left h]
      have hspec := stopTau_cross_spec n a N0 δ l π h
      have hτl : stopTau n a N0 δ l π ≤ N0 := hspec.1.le.trans h
      have hs1 : stopSigma n a N0 δ (l + 1) π = stopTau n a N0 δ (l + 1) π := by
        simp [stopSigma, min_eq_left h]
      have hs0 : stopSigma n a N0 δ l π = stopTau n a N0 δ l π := by
        simp [stopSigma, min_eq_left hτl]
      rw [hs1, hs0]
      have habs : δ ≤ |centredM n a (stopTau n a N0 δ (l + 1) π) π -
          centredM n a (stopTau n a N0 δ l π) π| := le_of_lt hspec.2
      have hsq : δ ^ 2 ≤ |centredM n a (stopTau n a N0 δ (l + 1) π) π -
          centredM n a (stopTau n a N0 δ l π) π| ^ 2 :=
        pow_le_pow_left₀ hδ habs 2
      simpa [sq_abs] using hsq
    · rw [ite_eq_right h]
      exact sq_nonneg _
  have hsum : δ ^ 2 * (∑ π : Equiv.Perm (Fin n), (crossCount n a N0 δ π : ℝ)) =
      ∑ π : Equiv.Perm (Fin n), ∑ l ∈ Finset.range (N0 + 1),
        (if stopTau n a N0 δ (l + 1) π ≤ N0 then δ ^ 2 else 0) := by
    simp only [crossCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : stopTau n a N0 δ (l + 1) π ≤ N0 <;> simp [h]
  rw [hsum]
  have hle1 : ∑ π : Equiv.Perm (Fin n), ∑ l ∈ Finset.range (N0 + 1),
        (if stopTau n a N0 δ (l + 1) π ≤ N0 then δ ^ 2 else 0) ≤
      ∑ π : Equiv.Perm (Fin n), ∑ l ∈ Finset.range (N0 + 1),
        (centredM n a (stopSigma n a N0 δ (l + 1) π) π -
          centredM n a (stopSigma n a N0 δ l π) π) ^ 2 :=
    Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun l _ => hpoint π l
  have hEq := sum_sigma_step_sq_eq n a ha hN0 δ (N0 + 1)
  have hle2 : ∑ π : Equiv.Perm (Fin n), centredM n a (stopSigma n a N0 δ (N0 + 1) π) π ^ 2 ≤
      ∑ π : Equiv.Perm (Fin n), centredM n a N0 π ^ 2 :=
    sum_stopping_sq_le a ha hN0 (stopSigma_stopping n a N0 δ (N0 + 1))
      (fun π => stopSigma_le n a N0 δ (N0 + 1) π)
  refine hle1.trans ?_
  rw [hEq]
  have h0 : ∑ π : Equiv.Perm (Fin n), centredM n a (stopSigma n a N0 δ 0 π) π ^ 2 = 0 := by
    simp [stopSigma_zero, centredM_zero]
  rw [h0, sub_zero]
  exact hle2


private lemma sum_centredM_sq_le {n N0 : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    (hN0 : N0 < n) (hN0half : 2 * N0 ≤ n) {B : ℝ} (hB0 : 0 ≤ B)
    (hQ : ∑ i, a i ^ 2 ≤ B) :
    ∑ π : Equiv.Perm (Fin n), centredM n a N0 π ^ 2 ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (2 * B) := by
  by_cases hN00 : N0 = 0
  · subst N0
    have hz : ∀ π : Equiv.Perm (Fin n), centredM n a 0 π = 0 := fun π => centredM_zero n a π
    simp [hz]
    positivity
  · have hn2 : 2 ≤ n := by omega
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hNlt : (N0 : ℝ) < (n : ℝ) := by exact_mod_cast hN0
    have hnm : (0 : ℝ) < (n : ℝ) - (N0 : ℝ) := by linarith
    have hQnon : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    let Ncard : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
    have hNnon : 0 ≤ Ncard := Nat.cast_nonneg _
    have hV := rot_terminal_second_moment hN0 a ha
    have hMsum : ∑ π : Equiv.Perm (Fin n), centredM n a N0 π ^ 2 =
        ((n : ℝ) / ((n : ℝ) - (N0 : ℝ))) ^ 2 *
          ∑ π : Equiv.Perm (Fin n), shuffledPrefix a π N0 ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π _
      simp only [centredM]
      ring
    have hS : ∑ π : Equiv.Perm (Fin n), shuffledPrefix a π N0 ^ 2 =
        (((N0 : ℝ) * ((n : ℝ) - (N0 : ℝ))) / ((n : ℝ) * ((n : ℝ) - 1))) *
          Ncard * (∑ i, a i ^ 2) := by
      have hden : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := mul_ne_zero hnpos.ne' hn1.ne'
      have h' : (n : ℝ) * ((n : ℝ) - 1) * ∑ π : Equiv.Perm (Fin n),
            shuffledPrefix a π N0 ^ 2 =
          (N0 : ℝ) * ((n : ℝ) - (N0 : ℝ)) * Ncard * ∑ i, a i ^ 2 := by
        simpa only [Ncard] using hV
      calc
        ∑ π : Equiv.Perm (Fin n), shuffledPrefix a π N0 ^ 2 =
            ((n : ℝ) * ((n : ℝ) - 1) * ∑ π : Equiv.Perm (Fin n),
              shuffledPrefix a π N0 ^ 2) / ((n : ℝ) * ((n : ℝ) - 1)) := by
              field_simp [hden]
        _ = ((N0 : ℝ) * ((n : ℝ) - (N0 : ℝ)) * Ncard * ∑ i, a i ^ 2) /
              ((n : ℝ) * ((n : ℝ) - 1)) := by rw [h']
        _ = (((N0 : ℝ) * ((n : ℝ) - (N0 : ℝ))) / ((n : ℝ) * ((n : ℝ) - 1))) *
              Ncard * (∑ i, a i ^ 2) := by ring
    have hcoef : ((n : ℝ) / ((n : ℝ) - (N0 : ℝ))) ^ 2 *
        (((N0 : ℝ) * ((n : ℝ) - (N0 : ℝ))) / ((n : ℝ) * ((n : ℝ) - 1))) =
        ((n : ℝ) * (N0 : ℝ)) / (((n : ℝ) - (N0 : ℝ)) * ((n : ℝ) - 1)) := by
      field_simp [hnpos.ne', hn1.ne', hnm.ne']
    have hcoef_le : ((n : ℝ) * (N0 : ℝ)) / (((n : ℝ) - (N0 : ℝ)) * ((n : ℝ) - 1)) ≤ 2 := by
      rw [div_le_iff₀ (mul_pos hnm hn1)]
      have hN0R : 2 * (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN0half
      have hmN : (N0 : ℝ) ≤ (n : ℝ) - (N0 : ℝ) := by linarith
      have hn1e : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      have hprod : 2 * (N0 : ℝ) * ((n : ℝ) - 1) ≤
          2 * ((n : ℝ) - (N0 : ℝ)) * ((n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hprod2 : (n : ℝ) * (N0 : ℝ) ≤ 2 * (N0 : ℝ) * ((n : ℝ) - 1) := by
        nlinarith
      linarith
    rw [hMsum, hS]
    have hrearr : ((n : ℝ) / ((n : ℝ) - (N0 : ℝ))) ^ 2 *
        ((((N0 : ℝ) * ((n : ℝ) - (N0 : ℝ))) / ((n : ℝ) * ((n : ℝ) - 1))) *
          Ncard * (∑ i, a i ^ 2)) =
        (((n : ℝ) * (N0 : ℝ)) / (((n : ℝ) - (N0 : ℝ)) * ((n : ℝ) - 1))) *
          Ncard * (∑ i, a i ^ 2) := by
      rw [← hcoef]
      ring
    rw [hrearr]
    have hcoefN : (((n : ℝ) * (N0 : ℝ)) / (((n : ℝ) - (N0 : ℝ)) * ((n : ℝ) - 1))) *
        Ncard ≤ 2 * Ncard := mul_le_mul_of_nonneg_right hcoef_le hNnon
    have hcoef_non : 0 ≤ ((n : ℝ) * (N0 : ℝ)) /
        (((n : ℝ) - (N0 : ℝ)) * ((n : ℝ) - 1)) := by
      have : 0 ≤ (N0 : ℝ) := Nat.cast_nonneg _
      positivity
    calc
      (((n : ℝ) * (N0 : ℝ)) / (((n : ℝ) - (N0 : ℝ)) * ((n : ℝ) - 1))) *
          Ncard * (∑ i, a i ^ 2)
          ≤ (2 * Ncard) * B := by
            have h1 := mul_le_mul hcoefN hQ hQnon (by positivity : 0 ≤ 2 * Ncard)
            simpa [mul_assoc] using h1
      _ = Ncard * (2 * B) := by ring

private noncomputable def Kval (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ)
    (π : Equiv.Perm (Fin n)) : ℝ :=
  (Finset.range (N0 + 1)).sup' ⟨0, by simp⟩ (fun i => |centredM n a i π|)

private lemma Kval_nonneg (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ)
    (π : Equiv.Perm (Fin n)) : 0 ≤ Kval n a N0 π :=
  le_trans (abs_nonneg _) (Finset.le_sup' (fun i => |centredM n a i π|)
    (Finset.mem_range.mpr (Nat.succ_pos N0)))

private lemma le_Kval_iff {n : ℕ} (a : Fin n → ℝ) (N0 : ℕ)
    (π : Equiv.Perm (Fin n)) {t : ℝ} :
    t ≤ Kval n a N0 π ↔ ∃ i, i ≤ N0 ∧ t ≤ |centredM n a i π| := by
  unfold Kval
  have hle := (Finset.le_sup'_iff (s := Finset.range (N0 + 1))
    (H := (⟨0, by simp⟩ : (Finset.range (N0 + 1)).Nonempty))
    (f := fun i => |centredM n a i π|) (a := t))
  rw [hle]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, by simpa [Finset.mem_range] using hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, by simpa [Finset.mem_range] using hi, h⟩

private noncomputable def firstHitTau (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (t : ℝ)
    (π : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact if hex : ∃ i, i ≤ N0 ∧ t ≤ |centredM n a i π| then Nat.find hex else N0 + 1

private lemma firstHitTau_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (t : ℝ)
    (π : Equiv.Perm (Fin n)) : firstHitTau n a N0 t π ≤ N0 + 1 := by
  unfold firstHitTau
  split_ifs with hex
  · exact (Nat.find_spec hex).1.trans (Nat.le_succ N0)
  · exact le_rfl

private lemma firstHitTau_eq_iff_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (t : ℝ)
    (π : Equiv.Perm (Fin n)) {j : ℕ} (hj : j ≤ N0) :
    firstHitTau n a N0 t π = j ↔
      (∀ k, k < j → ¬ (k ≤ N0 ∧ t ≤ |centredM n a k π|)) ∧
        (j ≤ N0 ∧ t ≤ |centredM n a j π|) := by
  unfold firstHitTau
  by_cases hex : ∃ i, i ≤ N0 ∧ t ≤ |centredM n a i π|
  · rw [dite_eq_left hex]
    constructor
    · intro hfind
      refine ⟨fun k hk hP => ?_, ?_⟩
      · exact Nat.find_min hex (by omega) hP
      · simpa [hfind] using Nat.find_spec hex
    · rintro ⟨hno, hPj⟩
      have hle : Nat.find hex ≤ j := Nat.find_min' hex hPj
      by_contra hne
      have hlt : Nat.find hex < j := lt_of_le_of_ne hle hne
      exact hno (Nat.find hex) hlt (Nat.find_spec hex)
  · rw [dite_eq_right hex]
    constructor
    · intro h
      have : N0 + 1 = j := h
      omega
    · rintro ⟨hno, hPj⟩
      exact (hex ⟨j, hPj⟩).elim

private lemma firstHitTau_eq_succ_iff (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (t : ℝ)
    (π : Equiv.Perm (Fin n)) :
    firstHitTau n a N0 t π = N0 + 1 ↔
      ∀ i, i ≤ N0 → ¬ t ≤ |centredM n a i π| := by
  unfold firstHitTau
  by_cases hex : ∃ i, i ≤ N0 ∧ t ≤ |centredM n a i π|
  · rw [dite_eq_left hex]
    constructor
    · intro h
      have hle := (Nat.find_spec hex).1
      omega
    · intro hno
      exact (hno (Nat.find hex) (Nat.find_spec hex).1 (Nat.find_spec hex).2).elim
  · rw [dite_eq_right hex]
    constructor
    · intro _ i hi ht
      exact hex ⟨i, hi, ht⟩
    · intro _; rfl

private lemma firstHitTau_stopping (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (t : ℝ) :
    IsPermStopping (firstHitTau n a N0 t) := by
  intro j π π' hagree
  by_cases hjN : j ≤ N0
  · rw [firstHitTau_eq_iff_le n a N0 t π hjN, firstHitTau_eq_iff_le n a N0 t π' hjN]
    have hM_agree : ∀ k ≤ j, centredM n a k π = centredM n a k π' := by
      intro k hk
      exact centredM_eq_of_agree a hk hagree
    have hP : ∀ k ≤ j, (k ≤ N0 ∧ t ≤ |centredM n a k π|) ↔
        (k ≤ N0 ∧ t ≤ |centredM n a k π'|) := by
      intro k hk
      rw [hM_agree k hk]
    constructor
    · rintro ⟨hno, hPj⟩
      refine ⟨fun k hk hPk' => hno k hk ((hP k (le_of_lt hk)).mpr hPk'), ?_⟩
      exact (hP j le_rfl).mp hPj
    · rintro ⟨hno, hPj⟩
      refine ⟨fun k hk hPk => hno k hk ((hP k (le_of_lt hk)).mp hPk), ?_⟩
      exact (hP j le_rfl).mpr hPj
  · by_cases hjmax : j = N0 + 1
    · subst j
      rw [firstHitTau_eq_succ_iff n a N0 t π, firstHitTau_eq_succ_iff n a N0 t π']
      have hM_agree : ∀ i ≤ N0, centredM n a i π = centredM n a i π' := by
        intro i hi
        exact centredM_eq_of_agree (n := n) (j := N0 + 1) (k := i) a (by omega) hagree
      constructor
      · intro hno i hi ht
        exact hno i hi (by simpa [hM_agree i hi] using ht)
      · intro hno i hi ht
        exact hno i hi (by simpa [hM_agree i hi] using ht)
    · have hjgt : N0 + 1 < j := by omega
      have h1 := firstHitTau_le n a N0 t π
      have h2 := firstHitTau_le n a N0 t π'
      constructor <;> intro h <;> omega

private noncomputable def hitSigma (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (t : ℝ)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  min (firstHitTau n a N0 t π) N0

private lemma hitSigma_stopping (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (t : ℝ) :
    IsPermStopping (hitSigma n a N0 t) :=
  isPermStopping_min_const N0 (firstHitTau_stopping n a N0 t)

private lemma Kval_tail_bound (n : ℕ) (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    {N0 : ℕ} (hN0 : N0 < n) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ Kval n a N0 π)).card : ℝ) * t ^ 2 ≤
      ∑ π : Equiv.Perm (Fin n), centredM n a N0 π ^ 2 := by
  classical
  let τ : Equiv.Perm (Fin n) → ℕ := fun π => hitSigma n a N0 t π
  have hτstop : IsPermStopping τ := hitSigma_stopping n a N0 t
  have hτle : ∀ π, τ π ≤ N0 := fun π => Nat.min_le_right _ _
  have hsum_eq : ∑ π : Equiv.Perm (Fin n), centredM n a (τ π) π ^ 2 ≤
      ∑ π : Equiv.Perm (Fin n), centredM n a N0 π ^ 2 :=
    sum_stopping_sq_le a ha hN0 hτstop hτle
  let B : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun π : Equiv.Perm (Fin n) => t ≤ Kval n a N0 π)
  have hterm : ∀ π ∈ B, t ^ 2 ≤ centredM n a (τ π) π ^ 2 := by
    intro π hπ
    have hK : t ≤ Kval n a N0 π := (Finset.mem_filter.mp hπ).2
    rw [le_Kval_iff] at hK
    obtain ⟨i, hiN, hit⟩ := hK
    have hex : ∃ i, i ≤ N0 ∧ t ≤ |centredM n a i π| := ⟨i, hiN, hit⟩
    have hfind : firstHitTau n a N0 t π ≤ N0 := by
      unfold firstHitTau
      rw [dite_eq_left (show ∃ i, i ≤ N0 ∧ t ≤ |centredM n a i π| from hex)]
      exact (Nat.find_spec hex).1
    have hτeq : τ π = firstHitTau n a N0 t π := by
      simp [τ, hitSigma, min_eq_left hfind]
    have hhit : t ≤ |centredM n a (τ π) π| := by
      rw [hτeq]
      have hspec := (Nat.find_spec hex)
      unfold firstHitTau
      rw [dite_eq_left hex]
      exact hspec.2
    have hsq := pow_le_pow_left₀ ht.le hhit 2
    simpa [sq_abs] using hsq
  calc
    ((B.card : ℝ) * t ^ 2) = ∑ π ∈ B, t ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ π ∈ B, centredM n a (τ π) π ^ 2 := Finset.sum_le_sum hterm
    _ ≤ ∑ π : Equiv.Perm (Fin n), centredM n a (τ π) π ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ π : Equiv.Perm (Fin n), centredM n a N0 π ^ 2 := hsum_eq


private lemma sum_pow_two (m : ℕ) :
    ∑ k ∈ Finset.range m, (2 : ℝ) ^ k = (2 : ℝ) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private lemma sum_inv_two_pow_le_two (L : ℕ) :
    ∑ k ∈ Finset.range L, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ k) =
      2 - 2 * ((1 / 2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  rw [h L]
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
  linarith

private lemma two_pow_ge_succ (L : ℕ) : L + 1 ≤ 2 ^ L := by
  induction L with
  | zero => norm_num
  | succ L ih =>
      rw [pow_succ]
      omega

private lemma sum_Kval_le {n : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    {N0 : ℕ} (hN0 : N0 < n) :
    ∑ π : Equiv.Perm (Fin n), Kval n a N0 π ≤
      4 * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        (1 + Real.sqrt ((∑ π : Equiv.Perm (Fin n), centredM n a N0 π ^ 2) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ))) := by
  classical
  let Ncard : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hNcard_pos : 0 < Ncard := by
    dsimp [Ncard]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin n)⟩
  let S : ℝ := ∑ π : Equiv.Perm (Fin n), centredM n a N0 π ^ 2
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  let t0 : ℝ := max 1 (Real.sqrt (S / Ncard))
  have ht0pos : 0 < t0 := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have ht0ge1 : 1 ≤ t0 := le_max_left 1 _
  let Kmax : ℝ := (Finset.univ : Finset (Equiv.Perm (Fin n))).sup'
    ⟨Equiv.refl (Fin n), Finset.mem_univ _⟩ (Kval n a N0)
  have hKle : ∀ π : Equiv.Perm (Fin n), Kval n a N0 π ≤ Kmax :=
    fun π => Finset.le_sup' (fun π : Equiv.Perm (Fin n) => Kval n a N0 π)
      (Finset.mem_univ π)
  let L : ℕ := Nat.floor Kmax + 1
  have hKmax_lt_L : Kmax < (L : ℝ) := by
    dsimp [L]
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one Kmax
  have hL_le_pow : (L : ℝ) ≤ (2 : ℝ) ^ L := by
    have hnat : L + 1 ≤ 2 ^ L := two_pow_ge_succ L
    have hR : (L : ℝ) + 1 ≤ (2 : ℝ) ^ L := by exact_mod_cast hnat
    linarith
  have hKmax_lt : Kmax < t0 * (2 : ℝ) ^ L := by
    have h1 : (L : ℝ) ≤ t0 * (2 : ℝ) ^ L := by
      have hmul : (2 : ℝ) ^ L ≤ t0 * (2 : ℝ) ^ L :=
        le_mul_of_one_le_left (by positivity) ht0ge1
      linarith
    linarith
  have hpoint : ∀ π : Equiv.Perm (Fin n), Kval n a N0 π ≤
      t0 + ∑ k ∈ Finset.range L,
        (t0 * (2 : ℝ) ^ k) *
          (if t0 * (2 : ℝ) ^ k ≤ Kval n a N0 π then (1 : ℝ) else 0) := by
    intro π
    have hK_lt : Kval n a N0 π < t0 * (2 : ℝ) ^ L :=
      lt_of_le_of_lt (hKle π) hKmax_lt
    let P : ℕ → Prop := fun k => Kval n a N0 π < t0 * (2 : ℝ) ^ k
    have hexP : ∃ k, P k := ⟨L, hK_lt⟩
    let m : ℕ := Nat.find hexP
    have hmL : m ≤ L := Nat.find_min' hexP hK_lt
    have hKm : Kval n a N0 π < t0 * (2 : ℝ) ^ m := Nat.find_spec hexP
    have hprev : ∀ k < m, t0 * (2 : ℝ) ^ k ≤ Kval n a N0 π := by
      intro k hk
      have hnot : ¬ P k := Nat.find_min hexP hk
      exact le_of_not_gt hnot
    have hsum_eq : ∑ k ∈ Finset.range L,
        (t0 * (2 : ℝ) ^ k) *
          (if t0 * (2 : ℝ) ^ k ≤ Kval n a N0 π then (1 : ℝ) else 0) =
        t0 * ((2 : ℝ) ^ m - 1) := by
      have hsimp : ∀ k : ℕ,
          (t0 * (2 : ℝ) ^ k) *
            (if t0 * (2 : ℝ) ^ k ≤ Kval n a N0 π then (1 : ℝ) else 0) =
          if t0 * (2 : ℝ) ^ k ≤ Kval n a N0 π then t0 * (2 : ℝ) ^ k else 0 := by
        intro k
        split_ifs <;> simp
      simp_rw [hsimp]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range L).filter
          (fun k => t0 * (2 : ℝ) ^ k ≤ Kval n a N0 π) = Finset.range m := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hkL, hle⟩
          by_contra hnot
          have hkm : m ≤ k := le_of_not_gt hnot
          have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ k :=
            pow_le_pow_right₀ (by norm_num) hkm
          have : t0 * (2 : ℝ) ^ m ≤ t0 * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hpow ht0pos.le
          linarith
        · intro hkm
          exact ⟨lt_of_lt_of_le hkm hmL, hprev k hkm⟩
      rw [hfilt, ← Finset.mul_sum, sum_pow_two]
    rw [hsum_eq]
    have : t0 + t0 * ((2 : ℝ) ^ m - 1) = t0 * (2 : ℝ) ^ m := by ring
    linarith
  have hsum1 : ∑ π : Equiv.Perm (Fin n), Kval n a N0 π ≤
      ∑ π : Equiv.Perm (Fin n),
        (t0 + ∑ k ∈ Finset.range L,
          (t0 * (2 : ℝ) ^ k) *
            (if t0 * (2 : ℝ) ^ k ≤ Kval n a N0 π then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum fun π _ => hpoint π
  have hsum2 : ∑ π : Equiv.Perm (Fin n),
        (t0 + ∑ k ∈ Finset.range L,
          (t0 * (2 : ℝ) ^ k) *
            (if t0 * (2 : ℝ) ^ k ≤ Kval n a N0 π then (1 : ℝ) else 0)) =
      Ncard * t0 + ∑ k ∈ Finset.range L,
        (t0 * (2 : ℝ) ^ k) *
          ((Finset.univ.filter
            (fun π : Equiv.Perm (Fin n) => t0 * (2 : ℝ) ^ k ≤ Kval n a N0 π)).card : ℝ) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_const, nsmul_eq_mul]
      dsimp [Ncard]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.mul_sum]
      congr 1
      simp
  have hcard_le : ∀ k ∈ Finset.range L,
      (t0 * (2 : ℝ) ^ k) *
        ((Finset.univ.filter
          (fun π : Equiv.Perm (Fin n) => t0 * (2 : ℝ) ^ k ≤ Kval n a N0 π)).card : ℝ) ≤
      (S / t0) * ((1 / 2 : ℝ) ^ k) := by
    intro k _
    have htpos : 0 < t0 * (2 : ℝ) ^ k := by positivity
    have hb := Kval_tail_bound n a ha hN0 htpos
    change ((Finset.univ.filter
      (fun π : Equiv.Perm (Fin n) => t0 * (2 : ℝ) ^ k ≤ Kval n a N0 π)).card : ℝ) *
        (t0 * (2 : ℝ) ^ k) ^ 2 ≤ S at hb
    have hdiv : (S / (t0 * (2 : ℝ) ^ k)) = (S / t0) * ((1 / 2 : ℝ) ^ k) := by
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hpow : ((1 / 2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ k := by
        rw [div_pow]
        norm_num
      rw [hpow]
      field_simp [ht0pos.ne', h2k.ne']
    rw [← hdiv]
    rw [le_div_iff₀ htpos]
    nlinarith [hb]
  have hsum3 : ∑ k ∈ Finset.range L,
        (t0 * (2 : ℝ) ^ k) *
          ((Finset.univ.filter
            (fun π : Equiv.Perm (Fin n) => t0 * (2 : ℝ) ^ k ≤ Kval n a N0 π)).card : ℝ) ≤
      2 * (S / t0) := by
    calc
      ∑ k ∈ Finset.range L, (t0 * (2 : ℝ) ^ k) *
          ((Finset.univ.filter
            (fun π : Equiv.Perm (Fin n) => t0 * (2 : ℝ) ^ k ≤ Kval n a N0 π)).card : ℝ)
          ≤ ∑ k ∈ Finset.range L, (S / t0) * ((1 / 2 : ℝ) ^ k) :=
            Finset.sum_le_sum hcard_le
      _ = (S / t0) * ∑ k ∈ Finset.range L, ((1 / 2 : ℝ) ^ k) := by
            rw [Finset.mul_sum]
      _ ≤ (S / t0) * 2 := by
            have hSt0 : 0 ≤ S / t0 := div_nonneg hSnonneg ht0pos.le
            exact mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two L) hSt0
      _ = 2 * (S / t0) := by ring
  have hbound1 : ∑ π : Equiv.Perm (Fin n), Kval n a N0 π ≤ Ncard * t0 + 2 * (S / t0) := by
    exact hsum1.trans (hsum2.trans_le (by linarith [hsum3]))
  let r : ℝ := Real.sqrt (S / Ncard)
  have hSN : 0 ≤ S / Ncard := div_nonneg hSnonneg hNcard_pos.le
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = S / Ncard := Real.sq_sqrt hSN
  have hfinal : t0 + 2 * (S / Ncard) / t0 ≤ 4 * (1 + r) := by
    rw [← hr_sq]
    rcases le_total 1 r with h1 | h1
    · have ht0r : t0 = r := max_eq_right h1
      rw [ht0r]
      have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one h1
      have hsimp : r + 2 * r ^ 2 / r ≤ 4 * (1 + r) := by
        rw [show 2 * r ^ 2 / r = 2 * r by field_simp [hrpos.ne']]
        linarith
      exact hsimp
    · have ht01 : t0 = 1 := max_eq_left h1
      rw [ht01]
      have hrle : r ≤ 1 := h1
      have hrsq_le : r ^ 2 ≤ r := by nlinarith
      nlinarith
  have hbound2 : Ncard * t0 + 2 * (S / t0) =
      Ncard * (t0 + 2 * (S / Ncard) / t0) := by
    field_simp [hNcard_pos.ne', ht0pos.ne']
  calc
    ∑ π : Equiv.Perm (Fin n), Kval n a N0 π ≤ Ncard * t0 + 2 * (S / t0) := hbound1
    _ = Ncard * (t0 + 2 * (S / Ncard) / t0) := hbound2
    _ ≤ Ncard * (4 * (1 + r)) := mul_le_mul_of_nonneg_left hfinal hNcard_pos.le
    _ = 4 * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        (1 + Real.sqrt (S / (Fintype.card (Equiv.Perm (Fin n)) : ℝ))) := by
          dsimp [Ncard, r, S]
          ring


private def OscBlock (S : ℕ → ℝ) (h : ℝ) (a b : ℕ) : Prop :=
  ∀ i j, a ≤ i → i < b → a ≤ j → j < b → |S i - S j| ≤ 2 * h

private def GoodBreakSet (S : ℕ → ℝ) (h : ℝ) (B : Finset ℕ) : Prop :=
  ∀ ⦃a b : ℕ⦄, a ∈ B → b ∈ B → a < b →
    (∀ z ∈ B, a < z → z < b → False) → OscBlock S h a b

private lemma OscBlock.mono {S : ℕ → ℝ} {h : ℝ} {a b x y : ℕ}
    (hax : a ≤ x) (hyb : y ≤ b) (hblock : OscBlock S h a b) : OscBlock S h x y := by
  intro i j hxi hiy hxj hjy
  exact hblock i j (le_trans hax hxi) (lt_of_lt_of_le hiy hyb)
    (le_trans hax hxj) (lt_of_lt_of_le hjy hyb)

private lemma oscBlock_of_no_between {S : ℕ → ℝ} {h : ℝ} {B : Finset ℕ} {lo hi x y : ℕ}
    (hlo : lo ∈ B) (hhi : hi ∈ B)
    (hgood : GoodBreakSet S h B)
    (hx : lo ≤ x) (hy : y ≤ hi) (hxy : x < y)
    (hno : ∀ z ∈ B, x < z → z < y → False) :
    OscBlock S h x y := by
  classical
  let A : Finset ℕ := B.filter (fun z => z ≤ x)
  have hAne : A.Nonempty := ⟨lo, Finset.mem_filter.mpr ⟨hlo, hx⟩⟩
  let a : ℕ := A.max' hAne
  have ha_memA : a ∈ A := Finset.max'_mem A hAne
  have haB : a ∈ B := (Finset.mem_filter.mp ha_memA).1
  have hax : a ≤ x := (Finset.mem_filter.mp ha_memA).2
  have ha_max : ∀ z ∈ A, z ≤ a := fun z hz => Finset.le_max' A z hz
  let C : Finset ℕ := B.filter (fun z => x < z)
  have hCne : C.Nonempty := ⟨hi, Finset.mem_filter.mpr ⟨hhi, lt_of_lt_of_le hxy hy⟩⟩
  let b : ℕ := C.min' hCne
  have hb_memC : b ∈ C := Finset.min'_mem C hCne
  have hbB : b ∈ B := (Finset.mem_filter.mp hb_memC).1
  have hxb : x < b := (Finset.mem_filter.mp hb_memC).2
  have hb_min : ∀ z ∈ C, b ≤ z := fun z hz => Finset.min'_le C z hz
  have hbge : y ≤ b := by
    by_contra hlt
    have hby : b < y := lt_of_not_ge hlt
    exact hno b hbB hxb hby
  have hno_ab : ∀ z ∈ B, a < z → z < b → False := by
    intro z hz haz hzb
    by_cases hzx : z ≤ x
    · have hzA : z ∈ A := Finset.mem_filter.mpr ⟨hz, hzx⟩
      have := ha_max z hzA
      omega
    · have hxz : x < z := lt_of_not_ge hzx
      have hzC : z ∈ C := Finset.mem_filter.mpr ⟨hz, hxz⟩
      have := hb_min z hzC
      omega
  have hab : a < b := lt_of_le_of_lt hax hxb
  exact (hgood haB hbB hab hno_ab).mono hax hbge

private lemma floor_mem_Ico_of_mem_Ico {n a b : ℕ} (hn : 0 < n) {u : I}
    (hu1 : (a : ℝ) / (n : ℝ) ≤ (u : ℝ)) (hu2 : (u : ℝ) < (b : ℝ) / (n : ℝ)) :
    a ≤ ⌊(n : ℝ) * (u : ℝ)⌋₊ ∧ ⌊(n : ℝ) * (u : ℝ)⌋₊ < b := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnonneg : 0 ≤ (n : ℝ) * (u : ℝ) := mul_nonneg hnpos.le u.2.1
  constructor
  · rw [Nat.le_floor_iff hnonneg]
    have h1 : (a : ℝ) ≤ (n : ℝ) * (u : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hu1 hnpos.le
      have ha_eq : (n : ℝ) * ((a : ℝ) / (n : ℝ)) = (a : ℝ) := by
        field_simp [hnpos.ne']
      linarith
    exact h1
  · rw [Nat.floor_lt hnonneg]
    have h2 : (n : ℝ) * (u : ℝ) < (b : ℝ) := by
      have hm := mul_lt_mul_of_pos_left hu2 hnpos
      have hb_eq : (n : ℝ) * ((b : ℝ) / (n : ℝ)) = (b : ℝ) := by
        field_simp [hnpos.ne']
      linarith
    exact h2

private lemma oscCover_of_goodBreakSet {n : ℕ} (hn : 0 < n) (r : ℝ) (k : ℕ → ℕ)
    {h : ℝ} {B : Finset ℕ} (h0 : 0 ∈ B) (hnB : n ∈ B)
    (hBle : ∀ z ∈ B, z ≤ n)
    (hgood : GoodBreakSet (fun j => (wordWalk k j : ℝ) / r) h B) :
    OscCover (wordPath n r k) h (B.card - 1) := by
  classical
  let l : List ℕ := B.sort (· ≤ ·)
  have hlen : l.length = B.card := by
    dsimp [l]
    exact Finset.length_sort (s := B) (r := fun a b : ℕ => a ≤ b)
  have hstrict : StrictMono l.get := (Finset.sortedLT_sort B).strictMono_get
  let τ : ℕ → ℝ := fun i =>
    if hi : i < l.length then (l.get ⟨i, hi⟩ : ℝ) / (n : ℝ) else 1
  have hBnon : B.Nonempty := ⟨0, h0⟩
  have hcardpos : 0 < B.card := Finset.card_pos.mpr hBnon
  have hcardge2 : 2 ≤ B.card := by
    have h0ne : (0 : ℕ) ≠ n := by omega
    have hsub : ({0, n} : Finset ℕ) ⊆ B := by
      intro z hz
      simp at hz
      rcases hz with rfl | rfl
      · exact h0
      · exact hnB
    have hcard2 : ({0, n} : Finset ℕ).card = 2 := by
      simp [h0ne]
    rw [← hcard2]
    exact Finset.card_le_card hsub
  have hlen_ge2 : 2 ≤ l.length := by omega
  have h0ne : (0 : ℕ) ≠ n := by omega
  have hτ0 : τ 0 = 0 := by
    have h0lt : 0 < l.length := by omega
    simp only [τ, h0lt, dite_true]
    have hmin : B.min' hBnon = 0 := le_antisymm (Finset.min'_le B 0 h0) (Nat.zero_le _)
    have hhead : l.get ⟨0, h0lt⟩ = 0 := by
      have := Finset.sorted_zero_eq_min'_aux B (by rw [hlen]; exact hcardpos) hBnon
      -- this lemma produces B.sort.get ... = B.min'
      simpa [l, hmin] using this
    rw [hhead]
    simp
  have hτq : τ (B.card - 1) = 1 := by
    have hqlt : B.card - 1 < l.length := by omega
    have hq : B.card - 1 = l.length - 1 := by omega
    simp only [τ, hqlt, dite_true]
    have hlast : l.get ⟨B.card - 1, hqlt⟩ = n := by
      have hsub : B.card - 1 = l.length - 1 := by omega
      have hmem : B.max' hBnon = n := le_antisymm (by
        apply Finset.max'_le
        intro z hz
        exact hBle z hz) (Finset.le_max' B n hnB)
      have := Finset.sorted_last_eq_max'_aux B (by
        rw [hlen]
        exact Nat.sub_lt hcardpos Nat.zero_lt_one) hBnon
      -- this gives B.sort[B.sort.length-1] = B.max'
      have hget : l.get ⟨B.card - 1, hqlt⟩ = B.max' hBnon := by
        have hlt2 : l.length - 1 < l.length := by omega
        have := Finset.sorted_last_eq_max'_aux B (by rw [hlen]; exact Nat.sub_lt hcardpos Nat.zero_lt_one) hBnon
        -- l is sort B; index B.card-1 = l.length-1
        simpa [l, hlen] using this
      rw [hget, hmem]
    rw [hlast]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hnR]
  have hτmono : Monotone τ := by
    intro i j hij
    simp only [τ]
    split_ifs with hi hj
    · have hgetle : l.get ⟨i, hi⟩ ≤ l.get ⟨j, hj⟩ :=
        (hstrict.monotone (Fin.mk_le_mk.mpr hij))
      exact div_le_div_of_nonneg_right (by exact_mod_cast hgetle) (Nat.cast_nonneg n)
    · have hgetle : l.get ⟨i, hi⟩ ≤ n := by
        have hmem : l.get ⟨i, hi⟩ ∈ B := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem l ⟨i, hi⟩)
        exact hBle _ hmem
      have hdiv : (l.get ⟨i, hi⟩ : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr hn)]
        exact_mod_cast hgetle
      exact hdiv
    · -- not hi but hj -> impossible since i ≤ j
      omega
    · exact le_rfl
  refine ⟨τ, hτmono, hτ0, hτq, ?_⟩
  intro i hi s t hs ht
  rw [Set.mem_Ico] at hs ht
  have hi_len : i + 1 < l.length := by omega
  have hi_lt : i < l.length := by omega
  have hτi : τ i = (l.get ⟨i, hi_lt⟩ : ℝ) / (n : ℝ) := by
    simp [τ, hi_lt]
  have hτi1 : τ (i + 1) = (l.get ⟨i + 1, hi_len⟩ : ℝ) / (n : ℝ) := by
    simp [τ, hi_len]
  rw [hτi] at hs ht
  rw [hτi1] at hs ht
  let a : ℕ := l.get ⟨i, hi_lt⟩
  let b : ℕ := l.get ⟨i + 1, hi_len⟩
  have haB : a ∈ B := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem l ⟨i, hi_lt⟩)
  have hbB : b ∈ B := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem l ⟨i + 1, hi_len⟩)
  have hab : a < b := hstrict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  have hnone : ∀ z ∈ B, a < z → z < b → False := by
    intro z hz haz hzb
    have hzl : z ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hz
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hzl
    have hkval : k.val < l.length := k.isLt
    rcases lt_trichotomy k.val i with hlt | heq | hgt
    · have hlt' : k < (⟨i, hi_lt⟩ : Fin l.length) := hlt
      have := hstrict hlt'
      rw [hk] at this
      linarith
    · have hkeq : k = (⟨i, hi_lt⟩ : Fin l.length) := Fin.ext heq
      rw [hkeq] at hk
      linarith
    · have hge : (⟨i + 1, hi_len⟩ : Fin l.length) ≤ k := by
        exact Fin.mk_le_mk.mpr (by omega)
      have := hstrict.monotone hge
      rw [hk] at this
      linarith
  have hblock : OscBlock (fun j => (wordWalk k j : ℝ) / r) h a b :=
    hgood haB hbB hab hnone
  have hs_floor := floor_mem_Ico_of_mem_Ico hn (a := a) (b := b) hs.1 hs.2
  have ht_floor := floor_mem_Ico_of_mem_Ico hn (a := a) (b := b) ht.1 ht.2
  change |(wordWalk k ⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / r -
    (wordWalk k ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r| ≤ 2 * h
  exact hblock _ _ hs_floor.1 hs_floor.2 ht_floor.1 ht_floor.2


private lemma card_image_range_monotone (f : ℕ → ℕ) :
    ∀ L : ℕ, Monotone f →
      ((Finset.range (L + 1)).image f).card =
        1 + ∑ l ∈ Finset.range L, if f l < f (l + 1) then 1 else 0 := by
  intro L
  induction L with
  | zero =>
      intro _
      simp
  | succ L ih =>
      intro hmono
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.image_insert]
      by_cases hlt : f L < f (L + 1)
      · rw [ite_eq_left hlt]
        have hnotmem : f (L + 1) ∉ (Finset.range (L + 1)).image f := by
          intro hmem
          obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp hmem
          have hkL : k ≤ L := by simpa [Finset.mem_range] using hk
          have hle : f k ≤ f L := hmono hkL
          omega
        rw [Finset.card_insert_of_notMem hnotmem, ih hmono]
        ring
      · rw [ite_eq_right hlt]
        have heq : f (L + 1) = f L := by
          have hle : f L ≤ f (L + 1) := hmono (Nat.le_succ L)
          omega
        have hmem : f (L + 1) ∈ (Finset.range (L + 1)).image f := by
          refine Finset.mem_image.mpr ⟨L, ?_, heq.symm⟩
          simp
        rw [Finset.insert_eq_of_mem hmem, ih hmono]
        ring

private noncomputable def halfL (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  max 1 (Nat.floor ((n : ℝ) * h / (8 * (1 + Kval n a N0 π))))

private noncomputable def halfR (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : ℕ :=
  (N0 + 1 + halfL n a N0 h π - 1) / halfL n a N0 h π

private noncomputable def halfCSet (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.range (N0 + 2)).image (fun l => stopTau n a N0 (h / 8) l π)

private noncomputable def halfMeshSet (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  (Finset.range (halfR n a N0 h π + 1)).image
    (fun k => min (N0 + 1) (k * halfL n a N0 h π))

private noncomputable def halfBreakSet (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  halfCSet n a N0 h π ∪ halfMeshSet n a N0 h π

private lemma halfL_pos (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : 0 < halfL n a N0 h π := by
  simp [halfL]

private lemma halfL_sub_one_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) {h : ℝ} (hh : 0 < h)
    (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    ((halfL n a N0 h π : ℕ) : ℝ) - 1 ≤
      (n : ℝ) * h / (8 * (1 + Kval n a N0 π)) := by
  have hK := Kval_nonneg n a N0 π
  have hden : 0 < 8 * (1 + Kval n a N0 π) := by positivity
  have hnonneg : 0 ≤ (n : ℝ) * h / (8 * (1 + Kval n a N0 π)) := by positivity
  have hfl := Nat.floor_le hnonneg
  by_cases h1 : 1 ≤ Nat.floor ((n : ℝ) * h / (8 * (1 + Kval n a N0 π)))
  · have hL : ((halfL n a N0 h π : ℕ) : ℝ) =
        (Nat.floor ((n : ℝ) * h / (8 * (1 + Kval n a N0 π))) : ℝ) := by
      simp [halfL, max_eq_right h1]
    rw [hL]
    linarith
  · have hfl0 : Nat.floor ((n : ℝ) * h / (8 * (1 + Kval n a N0 π))) = 0 := by omega
    have hL : ((halfL n a N0 h π : ℕ) : ℝ) = 1 := by
      simp [halfL, hfl0]
    rw [hL]
    norm_num
    exact hnonneg

private lemma halfMeshSet_zero_mem (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : 0 ∈ halfMeshSet n a N0 h π := by
  refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
  · simp
  · simp

private lemma halfMeshSet_top_mem (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : N0 + 1 ∈ halfMeshSet n a N0 h π := by
  have hLpos := halfL_pos n a N0 h π
  have hRdef : halfR n a N0 h π =
      (N0 + halfL n a N0 h π) / halfL n a N0 h π := by
    dsimp [halfR]
    congr 1
    omega
  have hRL : N0 + 1 ≤ halfR n a N0 h π * halfL n a N0 h π := by
    rw [hRdef]
    have hdivmod := Nat.div_add_mod (N0 + halfL n a N0 h π) (halfL n a N0 h π)
    have hmod := Nat.mod_lt (N0 + halfL n a N0 h π) hLpos
    have hmul : ((N0 + halfL n a N0 h π) / halfL n a N0 h π) * halfL n a N0 h π =
        halfL n a N0 h π * ((N0 + halfL n a N0 h π) / halfL n a N0 h π) := Nat.mul_comm _ _
    omega
  refine Finset.mem_image.mpr ⟨halfR n a N0 h π, ?_, ?_⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
  · exact min_eq_left hRL

private lemma halfMeshSet_mono_step (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : Monotone (fun k => min (N0 + 1) (k * halfL n a N0 h π)) := by
  intro i j hij
  exact min_le_min le_rfl (Nat.mul_le_mul_right _ hij)

private lemma halfCSet_zero_mem (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : 0 ∈ halfCSet n a N0 h π := by
  refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
  · simp
  · simp [stopTau_zero]

private lemma halfCSet_top_mem (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : N0 + 1 ∈ halfCSet n a N0 h π := by
  refine Finset.mem_image.mpr ⟨N0 + 1, ?_, ?_⟩
  · simp
  · exact stopTau_N0_succ n a N0 (h / 8) π

private lemma halfCSet_card (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) {h : ℝ} (_hh : 0 < h)
    (π : Equiv.Perm (Fin n)) :
    (halfCSet n a N0 h π).card = crossCount n a N0 (h / 8) π + 2 := by
  classical
  let τ : ℕ → ℕ := fun l => stopTau n a N0 (h / 8) l π
  have hmono : Monotone τ := stopTau_mono n a N0 (h / 8) π
  have hcard := card_image_range_monotone τ (N0 + 1) hmono
  have hstrict : ∀ l ≤ N0, (τ l < τ (l + 1)) ↔ (τ l ≤ N0) := by
    intro l hl
    dsimp only [τ]
    constructor
    · intro hlt
      by_contra hnot
      have hge : N0 < stopTau n a N0 (h / 8) l π := by omega
      have hle_tau : stopTau n a N0 (h / 8) l π ≤ N0 + 1 :=
        stopTau_le_N0_succ n a N0 (h / 8) l π
      have hnext := stopTau_eq_of_gt_N0 n a N0 (h / 8) l π hge
      omega
    · intro hle
      exact stopTau_lt_succ_of_le_N0 n a N0 (h / 8) l π hle
  have hsum_strict : ∑ l ∈ Finset.range (N0 + 1),
      (if τ l < τ (l + 1) then 1 else 0) =
      ∑ l ∈ Finset.range (N0 + 1), (if τ l ≤ N0 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro l hl
    have hlN : l ≤ N0 := by simpa [Finset.mem_range] using hl
    by_cases h1 : τ l < τ (l + 1) <;> by_cases h2 : τ l ≤ N0
    · simp [h1, h2]
    · exfalso; exact h2 ((hstrict l hlN).mp h1)
    · exfalso; exact h1 ((hstrict l hlN).mpr h2)
    · simp [h1, h2]
  have hsum_lt : ∑ l ∈ Finset.range (N0 + 1), (if τ l ≤ N0 then 1 else 0) =
      1 + crossCount n a N0 (h / 8) π := by
    have hcross_shift : ∑ l ∈ Finset.range (N0 + 1),
        (if τ l ≤ N0 then 1 else 0) =
        (if τ 0 ≤ N0 then 1 else 0) +
          ∑ l ∈ Finset.range N0, (if τ (l + 1) ≤ N0 then 1 else 0) := by
      rw [Finset.sum_range_succ']
      ring
    rw [hcross_shift]
    have hcross_eq : crossCount n a N0 (h / 8) π =
        ∑ l ∈ Finset.range N0, (if τ (l + 1) ≤ N0 then 1 else 0) := by
      dsimp [crossCount]
      rw [Finset.sum_range_succ]
      have hlast' : (if stopTau n a N0 (h / 8) (N0 + 1) π ≤ N0 then (1 : ℕ) else 0) = 0 := by
        rw [stopTau_N0_succ]
        simp
      rw [hlast']
      simp [τ]
    rw [hcross_eq]
    have h0 : (if τ 0 ≤ N0 then (1 : ℕ) else 0) = 1 := by
      simp [τ, stopTau_zero]
    rw [h0]
  dsimp [halfCSet]
  rw [hcard, hsum_strict, hsum_lt]
  ring


private lemma exists_gap_between {B : Finset ℕ} {lo hi x y : ℕ}
    (hlo : lo ∈ B) (hhi : hi ∈ B) (hx : lo ≤ x) (hy : y ≤ hi) (hxy : x < y)
    (hno : ∀ z ∈ B, x < z → z < y → False) :
    ∃ a b, a ∈ B ∧ b ∈ B ∧ a ≤ x ∧ y ≤ b ∧ a < b ∧
      (∀ z ∈ B, a < z → z < b → False) := by
  classical
  let A : Finset ℕ := B.filter (fun z => z ≤ x)
  have hAne : A.Nonempty := ⟨lo, Finset.mem_filter.mpr ⟨hlo, hx⟩⟩
  let a : ℕ := A.max' hAne
  have ha_memA : a ∈ A := Finset.max'_mem A hAne
  have haB : a ∈ B := (Finset.mem_filter.mp ha_memA).1
  have hax : a ≤ x := (Finset.mem_filter.mp ha_memA).2
  have ha_max : ∀ z ∈ A, z ≤ a := fun z hz => Finset.le_max' A z hz
  let C : Finset ℕ := B.filter (fun z => x < z)
  have hCne : C.Nonempty := ⟨hi, Finset.mem_filter.mpr ⟨hhi, lt_of_lt_of_le hxy hy⟩⟩
  let b : ℕ := C.min' hCne
  have hb_memC : b ∈ C := Finset.min'_mem C hCne
  have hbB : b ∈ B := (Finset.mem_filter.mp hb_memC).1
  have hxb : x < b := (Finset.mem_filter.mp hb_memC).2
  have hb_min : ∀ z ∈ C, b ≤ z := fun z hz => Finset.min'_le C z hz
  have hbge : y ≤ b := by
    by_contra hlt
    have hby : b < y := lt_of_not_ge hlt
    exact hno b hbB hxb hby
  have hno_ab : ∀ z ∈ B, a < z → z < b → False := by
    intro z hz haz hzb
    by_cases hzx : z ≤ x
    · have hzA : z ∈ A := Finset.mem_filter.mpr ⟨hz, hzx⟩
      have := ha_max z hzA
      omega
    · have hxz : x < z := lt_of_not_ge hzx
      have hzC : z ∈ C := Finset.mem_filter.mpr ⟨hz, hxz⟩
      have := hb_min z hzC
      omega
  exact ⟨a, b, haB, hbB, hax, hbge, lt_of_le_of_lt hax hxb, hno_ab⟩

private lemma consecutive_image_step {f : ℕ → ℕ} (hf : Monotone f) {M c d : ℕ}
    (hc : c ∈ (Finset.range (M + 1)).image f) (hd : d ∈ (Finset.range (M + 1)).image f)
    (hcd : c < d) (hnone : ∀ z ∈ (Finset.range (M + 1)).image f, c < z → z < d → False) :
    ∃ k < M, f k = c ∧ f (k + 1) = d := by
  classical
  let A : Finset ℕ := (Finset.range (M + 1)).filter (fun k => f k = c)
  have hAne : A.Nonempty := by
    obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp hc
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hfk⟩⟩
  let k : ℕ := A.max' hAne
  have hk_memA : k ∈ A := Finset.max'_mem A hAne
  have hkM : k ≤ M := by simpa [A, Finset.mem_range] using (Finset.mem_filter.mp hk_memA).1
  have hfk : f k = c := (Finset.mem_filter.mp hk_memA).2
  have hkmax : ∀ l, l ≤ M → f l = c → l ≤ k := by
    intro l hl hfl
    have hlA : l ∈ A := Finset.mem_filter.mpr ⟨by simpa [Finset.mem_range] using hl, hfl⟩
    exact Finset.le_max' A l hlA
  have hkM_lt : k < M := by
    by_contra hnot
    have hkM_eq : k = M := by omega
    obtain ⟨m, hm, hfm⟩ := Finset.mem_image.mp hd
    have hmM : m ≤ M := by simpa [Finset.mem_range] using hm
    have hmk : m ≤ k := by omega
    have hle : f m ≤ f k := hf hmk
    omega
  have hc_le_next : c ≤ f (k + 1) := by
    have h := hf (show k ≤ k + 1 by omega)
    rwa [hfk] at h
  have hnext_in : f (k + 1) ∈ (Finset.range (M + 1)).image f := by
    refine Finset.mem_image.mpr ⟨k + 1, ?_, rfl⟩
    simpa [Finset.mem_range] using hkM_lt
  have hnext_ge_d : d ≤ f (k + 1) := by
    by_contra hlt
    have hfd_lt : f (k + 1) < d := lt_of_not_ge hlt
    have hfc_lt : c < f (k + 1) := by
      by_contra hle
      have hfeq : f (k + 1) = c := le_antisymm (le_of_not_gt hle) hc_le_next
      have hk1le : k + 1 ≤ M := by omega
      have := hkmax (k + 1) hk1le hfeq
      omega
    exact hnone (f (k + 1)) hnext_in hfc_lt hfd_lt
  have hd_le_next : f (k + 1) ≤ d := by
    obtain ⟨m, hm, hfm⟩ := Finset.mem_image.mp hd
    have hmM : m ≤ M := by simpa [Finset.mem_range] using hm
    have hkm : k < m := by
      by_contra hle
      have hmk : m ≤ k := by omega
      have := hf hmk
      omega
    have hle := hf (Nat.succ_le_of_lt hkm)
    rwa [hfm] at hle
  exact ⟨k, hkM_lt, hfk, le_antisymm hd_le_next hnext_ge_d⟩

private lemma halfCSet_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) {z : ℕ} (hz : z ∈ halfCSet n a N0 h π) : z ≤ N0 + 1 := by
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hz
  exact stopTau_le_N0_succ n a N0 (h / 8) l π

private lemma halfMeshSet_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) {z : ℕ} (hz : z ∈ halfMeshSet n a N0 h π) : z ≤ N0 + 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
  exact min_le_left _ _


private lemma halfCSet_gap_M_osc (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) {h : ℝ} (hh : 0 < h)
    (π : Equiv.Perm (Fin n)) {c d : ℕ}
    (hc : c ∈ halfCSet n a N0 h π) (hd : d ∈ halfCSet n a N0 h π)
    (hcd : c < d) (hnone : ∀ z ∈ halfCSet n a N0 h π, c < z → z < d → False) :
    ∀ i j, c ≤ i → i < d → c ≤ j → j < d →
      |centredM n a i π - centredM n a j π| ≤ 2 * (h / 8) := by
  dsimp [halfCSet] at hc hd hnone
  have hmono : Monotone (fun l => stopTau n a N0 (h / 8) l π) :=
    stopTau_mono n a N0 (h / 8) π
  obtain ⟨k, hkM, hfk, hfk1⟩ :=
    consecutive_image_step hmono hc hd hcd hnone
  intro i j hi1 hi2 hj1 hj2
  have hiN : i ≤ N0 := by
    have := halfCSet_le n a N0 h π (show d ∈ halfCSet n a N0 h π from hd)
    omega
  have hjN : j ≤ N0 := by
    have := halfCSet_le n a N0 h π (show d ∈ halfCSet n a N0 h π from hd)
    omega
  have hδ : 0 ≤ h / 8 := by linarith
  have hblock := stopTau_block_M_osc n a N0 (h / 8) hδ k π
    (by rw [hfk]; exact hi1) (by rw [hfk1]; exact hi2)
    (by rw [hfk]; exact hj1) (by rw [hfk1]; exact hj2) hiN hjN
  exact hblock

private lemma halfMeshSet_gap_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) {c d : ℕ}
    (hc : c ∈ halfMeshSet n a N0 h π) (hd : d ∈ halfMeshSet n a N0 h π)
    (hcd : c < d) (hnone : ∀ z ∈ halfMeshSet n a N0 h π, c < z → z < d → False) :
    d - c ≤ halfL n a N0 h π := by
  let L := halfL n a N0 h π
  let f : ℕ → ℕ := fun k => min (N0 + 1) (k * L)
  have hmono : Monotone f := by
    intro i j hij
    exact min_le_min le_rfl (Nat.mul_le_mul_right _ hij)
  have hc' : c ∈ (Finset.range (halfR n a N0 h π + 1)).image f := by
    simpa [halfMeshSet, f, L] using hc
  have hd' : d ∈ (Finset.range (halfR n a N0 h π + 1)).image f := by
    simpa [halfMeshSet, f, L] using hd
  have hnone' : ∀ z ∈ (Finset.range (halfR n a N0 h π + 1)).image f,
      c < z → z < d → False := by
    intro z hz h1 h2
    exact hnone z (by simpa [halfMeshSet, f, L] using hz) h1 h2
  obtain ⟨k, _, hfk, hfk1⟩ := consecutive_image_step hmono hc' hd' hcd hnone'
  have hcalc : f (k + 1) - f k ≤ L := by
    by_cases hle : N0 + 1 ≤ k * L
    · have h1 : f k = N0 + 1 := min_eq_left hle
      have h2 : f (k + 1) = N0 + 1 := by
        apply min_eq_left
        have : k * L ≤ (k + 1) * L := Nat.mul_le_mul_right L (Nat.le_succ k)
        omega
      omega
    · have h1 : f k = k * L := by
        exact min_eq_right (by omega)
      have h2 : f (k + 1) ≤ (k + 1) * L := min_le_right _ _
      have h3 : (k + 1) * L = k * L + L := by ring
      omega
  omega

private lemma halfBreakSet_good {n N0 : ℕ} (hN0 : N0 < n) (a : Fin n → ℝ)
    {h : ℝ} (hh : 0 < h) (π : Equiv.Perm (Fin n))
    {S' : ℕ → ℝ} (hS' : ∀ i, S' i = shuffledPrefix a π i)
    {S : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hnc : (n : ℝ) * c ≤ h)
    (hSshift : ∀ i, i ≤ n → S i = S' i - (i : ℝ) * c) :
    GoodBreakSet S h (halfBreakSet n a N0 h π) := by
  classical
  have hn : 0 < n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  intro x y hx hy hxy hnone
  have hle_union : ∀ z ∈ halfBreakSet n a N0 h π, z ≤ N0 + 1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact halfCSet_le n a N0 h π hz
    · exact halfMeshSet_le n a N0 h π hz
  have hxle : x ≤ N0 + 1 := hle_union x hx
  have hyle : y ≤ N0 + 1 := hle_union y hy
  have hxN : x ≤ N0 := by omega
  have hnoC : ∀ z ∈ halfCSet n a N0 h π, x < z → z < y → False := by
    intro z hz hxz hzy
    exact hnone z (Finset.mem_union_left _ hz) hxz hzy
  have hnoM : ∀ z ∈ halfMeshSet n a N0 h π, x < z → z < y → False := by
    intro z hz hxz hzy
    exact hnone z (Finset.mem_union_right _ hz) hxz hzy
  obtain ⟨c0, d0, hc0mem, hd0mem, hc0le, hd0ge, hc0lt, hc0gap⟩ :=
    exists_gap_between (halfCSet_zero_mem n a N0 h π) (halfCSet_top_mem n a N0 h π)
      (Nat.zero_le x) hyle hxy hnoC
  obtain ⟨p0, q0, hp0mem, hq0mem, hp0le, hq0ge, hp0lt, hp0gap⟩ :=
    exists_gap_between (halfMeshSet_zero_mem n a N0 h π) (halfMeshSet_top_mem n a N0 h π)
      (Nat.zero_le x) hyle hxy hnoM
  have hLgap : q0 - p0 ≤ halfL n a N0 h π :=
    halfMeshSet_gap_le n a N0 h π hp0mem hq0mem hp0lt hp0gap
  have hLpos := halfL_pos n a N0 h π
  have hL1 : 1 ≤ halfL n a N0 h π := hLpos
  have hLsub := halfL_sub_one_le n a N0 hh (by omega : 0 < n) π
  intro i j hi1 hi2 hj1 hj2
  have hiN : i ≤ N0 := by omega
  have hjN : j ≤ N0 := by omega
  have hMosc : |centredM n a i π - centredM n a j π| ≤ 2 * (h / 8) :=
    halfCSet_gap_M_osc n a N0 hh π hc0mem hd0mem hc0lt hc0gap i j
      (le_trans hc0le (le_trans (by omega : x ≤ i) le_rfl)) (by omega)
      (le_trans hc0le (by omega : x ≤ j)) (by omega)
  -- Wait the arguments: c0 ≤ x ≤ i, i < y ≤ d0. Let's ensure.
  have hidx_abs : |(j : ℝ) - (i : ℝ)| ≤ (halfL n a N0 h π : ℝ) - 1 := by
    have hdist : max i j - min i j ≤ halfL n a N0 h π - 1 := by
      have hi_ge : p0 ≤ i := le_trans hp0le (by omega : x ≤ i)
      have hi_lt : i < q0 := lt_of_lt_of_le hi2 (by omega : y ≤ q0)
      have hj_ge : p0 ≤ j := le_trans hp0le (by omega : x ≤ j)
      have hj_lt : j < q0 := lt_of_lt_of_le hj2 (by omega : y ≤ q0)
      omega
    have habs_eq : |(j : ℝ) - (i : ℝ)| = ((max i j - min i j : ℕ) : ℝ) := by
      rcases le_total i j with hij | hij
      · have hmax : max i j = j := max_eq_right hij
        have hmin : min i j = i := min_eq_left hij
        rw [hmax, hmin]
        have hcast : (j : ℝ) - (i : ℝ) = ((j - i : ℕ) : ℝ) := by
          rw [Nat.cast_sub hij]
        rw [hcast, abs_of_nonneg (Nat.cast_nonneg _)]
      · have hmax : max i j = i := max_eq_left hij
        have hmin : min i j = j := min_eq_right hij
        rw [hmax, hmin]
        have hcast : (j : ℝ) - (i : ℝ) = -((i - j : ℕ) : ℝ) := by
          have hsub : (i : ℝ) - (j : ℝ) = ((i - j : ℕ) : ℝ) := by
            rw [Nat.cast_sub hij]
          linarith
        rw [hcast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [habs_eq]
    have hsubcast : ((halfL n a N0 h π - 1 : ℕ) : ℝ) = (halfL n a N0 h π : ℝ) - 1 := by
      rw [Nat.cast_sub hL1]; simp
    rw [← hsubcast]
    exact_mod_cast hdist
  have hfac : |1 - (i : ℝ) / (n : ℝ)| ≤ 1 := by
    have hi_ratio_ge : 0 ≤ (i : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) hnpos.le
    have hi_ratio_le1 : (i : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnpos]
      have : (i : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hiN
      have : (N0 : ℝ) < (n : ℝ) := by exact_mod_cast hN0
      linarith
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hS'_formula : ∀ k, k ≤ N0 → S' k =
      (1 - (k : ℝ) / (n : ℝ)) * centredM n a k π := by
    intro k hk
    have hkn : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
      have hkR : (k : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hk
      have hN0R : (N0 : ℝ) < (n : ℝ) := by exact_mod_cast hN0
      linarith
    rw [hS' k]
    simp only [centredM]
    field_simp [hnpos.ne', hkn.ne']
  have hdiff_formula : S' i - S' j =
      (1 - (i : ℝ) / (n : ℝ)) * (centredM n a i π - centredM n a j π) +
        centredM n a j π * ((j : ℝ) - (i : ℝ)) / (n : ℝ) := by
    rw [hS'_formula i hiN, hS'_formula j hjN]
    have hni : (0 : ℝ) < (n : ℝ) - (i : ℝ) := by
      have : (i : ℝ) < (n : ℝ) := by
        have : (i : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hiN
        have : (N0 : ℝ) < (n : ℝ) := by exact_mod_cast hN0
        linarith
      linarith
    have hnj : (0 : ℝ) < (n : ℝ) - (j : ℝ) := by
      have : (j : ℝ) < (n : ℝ) := by
        have : (j : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hjN
        have : (N0 : ℝ) < (n : ℝ) := by exact_mod_cast hN0
        linarith
      linarith
    simp only [centredM]
    field_simp [hnpos.ne', hni.ne', hnj.ne']
    ring
  have hK_j : |centredM n a j π| ≤ Kval n a N0 π := by
    exact Finset.le_sup' (fun i => |centredM n a i π|)
      (Finset.mem_range.mpr (by omega : j < N0 + 1))
  have hK_non : 0 ≤ Kval n a N0 π := Kval_nonneg n a N0 π
  have hK_bound : Kval n a N0 π * |(j : ℝ) - (i : ℝ)| / (n : ℝ) ≤ h / 8 := by
    calc
      Kval n a N0 π * |(j : ℝ) - (i : ℝ)| / (n : ℝ)
          ≤ Kval n a N0 π * ((halfL n a N0 h π : ℝ) - 1) / (n : ℝ) := by
            gcongr
      _ ≤ Kval n a N0 π * ((n : ℝ) * h / (8 * (1 + Kval n a N0 π))) / (n : ℝ) := by
            gcongr
      _ = Kval n a N0 π * h / (8 * (1 + Kval n a N0 π)) := by
            field_simp [hnpos.ne']
      _ ≤ h / 8 := by
            have hden : 0 < 8 * (1 + Kval n a N0 π) := by positivity
            rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 8)]
            nlinarith [hK_non, hh]
  have hS'diff : |S' i - S' j| ≤ 3 * h / 8 := by
    rw [hdiff_formula]
    have htri := abs_add_le
      ((1 - (i : ℝ) / (n : ℝ)) * (centredM n a i π - centredM n a j π))
      (centredM n a j π * ((j : ℝ) - (i : ℝ)) / (n : ℝ))
    have h1 : |(1 - (i : ℝ) / (n : ℝ)) * (centredM n a i π - centredM n a j π)| ≤
        2 * (h / 8) := by
      rw [abs_mul]
      calc
        |1 - (i : ℝ) / (n : ℝ)| * |centredM n a i π - centredM n a j π|
            ≤ 1 * (2 * (h / 8)) := by
              exact mul_le_mul hfac hMosc (abs_nonneg _) zero_le_one
        _ = 2 * (h / 8) := by ring
    have h2 : |centredM n a j π * ((j : ℝ) - (i : ℝ)) / (n : ℝ)| ≤ h / 8 := by
      have heq : centredM n a j π * ((j : ℝ) - (i : ℝ)) / (n : ℝ) =
          centredM n a j π * ((j : ℝ) - (i : ℝ)) * (n : ℝ)⁻¹ := by ring
      rw [heq, abs_mul, abs_mul, abs_inv, abs_of_pos hnpos]
      have hdiv : |centredM n a j π| * |(j : ℝ) - (i : ℝ)| / (n : ℝ) ≤ h / 8 := by
        calc
          |centredM n a j π| * |(j : ℝ) - (i : ℝ)| / (n : ℝ)
              ≤ Kval n a N0 π * |(j : ℝ) - (i : ℝ)| / (n : ℝ) := by
                gcongr
          _ ≤ h / 8 := hK_bound
      simpa [div_eq_mul_inv, mul_assoc] using hdiv
    have hsum := abs_add_le
      ((1 - (i : ℝ) / (n : ℝ)) * (centredM n a i π - centredM n a j π))
      (centredM n a j π * ((j : ℝ) - (i : ℝ)) / (n : ℝ))
    linarith
  have hShift : |S i - S j| ≤ |S' i - S' j| + (n : ℝ) * c := by
    have hdiff2 : S i - S j = (S' i - S' j) + ((j : ℝ) - (i : ℝ)) * c := by
      rw [hSshift i (by omega : i ≤ n), hSshift j (by omega : j ≤ n)]; ring
    have hidx_le : |(j : ℝ) - (i : ℝ)| ≤ (n : ℝ) := by
      rw [abs_le]
      constructor
      · have hiR : (i : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hiN
        have hjR : (j : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hjN
        have hN0R : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt hN0
        have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
        have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
        linarith
      · have hiR : (i : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hiN
        have hjR : (j : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hjN
        have hN0R : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt hN0
        have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
        have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
        linarith
    have htri := abs_add_le (S' i - S' j) (((j : ℝ) - (i : ℝ)) * c)
    have hcabs : |((j : ℝ) - (i : ℝ)) * c| ≤ (n : ℝ) * c := by
      rw [abs_mul, abs_of_nonneg hc0]
      exact mul_le_mul_of_nonneg_right hidx_le hc0
    rw [hdiff2]
    linarith
  linarith

private lemma halfBreakSet_card_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) {h : ℝ} (hh : 0 < h)
    (π : Equiv.Perm (Fin n)) :
    (halfBreakSet n a N0 h π).card - 1 ≤
      crossCount n a N0 (h / 8) π + halfR n a N0 h π + 2 := by
  have hc := halfCSet_card n a N0 hh π
  have hm : (halfMeshSet n a N0 h π).card ≤ halfR n a N0 h π + 1 := by
    dsimp [halfMeshSet]
    exact (Finset.card_image_le).trans (by simp)
  have hu : (halfBreakSet n a N0 h π).card ≤
      (halfCSet n a N0 h π).card + (halfMeshSet n a N0 h π).card := by
    dsimp [halfBreakSet]
    exact Finset.card_union_le _ _
  omega


private def revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans π

private lemma revPerm_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    revPerm π i = π (Fin.rev i) := rfl

private lemma revPerm_revPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    revPerm (revPerm π) = π := by
  ext i
  simp [revPerm]

private def permRevEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun := revPerm
  invFun := revPerm
  left_inv := revPerm_revPerm
  right_inv := revPerm_revPerm

private lemma rot_shuffledPrefix_rev {n : ℕ} (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    (π : Equiv.Perm (Fin n)) {j : ℕ} (hj : j ≤ n) :
    shuffledPrefix a (revPerm π) (n - j) = -shuffledPrefix a π j := by
  have he (i : Fin n) : i.rev.val < n - j ↔ ¬ i.val < j := by
    rw [Fin.val_rev]
    omega
  have hz : ∑ i, a (π i) = 0 := (Equiv.sum_comp π a).trans ha
  classical
  unfold shuffledPrefix
  rw [Finset.sum_filter]
  have hcomp := Equiv.sum_comp Fin.revPerm
    (fun i : Fin n => if i.val < n - j then a (revPerm π i) else 0)
  simp only [revPerm, Fin.revPerm_apply, Equiv.trans_apply, Fin.rev_rev, he] at hcomp
  change (∑ i : Fin n, if i.val < n - j then a (π i.rev) else 0) = _
  rw [← hcomp, ← Finset.sum_filter]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n => i.val < j) (fun i => a (π i))
  rw [hz] at hsplit
  linarith only [hsplit]

private noncomputable def rightBreakSet (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  (halfBreakSet n a N0 h (revPerm π)).image (fun b => min n (n + 1 - b))

private lemma rightBreakSet_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) {z : ℕ} (hz : z ∈ rightBreakSet n a N0 h π) : z ≤ n := by
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
  exact min_le_left _ _

private lemma halfBreakSet_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) {z : ℕ} (hz : z ∈ halfBreakSet n a N0 h π) : z ≤ N0 + 1 := by
  rcases Finset.mem_union.mp hz with hz | hz
  · exact halfCSet_le n a N0 h π hz
  · exact halfMeshSet_le n a N0 h π hz

private lemma rightBreakSet_top_mem (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : n ∈ rightBreakSet n a N0 h π := by
  refine Finset.mem_image.mpr ⟨0, ?_, ?_⟩
  · exact Finset.mem_union_left _ (halfCSet_zero_mem n a N0 h (revPerm π))
  · simp

private lemma rightBreakSet_low_mem (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) (hN0le : N0 ≤ n) : n - N0 ∈ rightBreakSet n a N0 h π := by
  refine Finset.mem_image.mpr ⟨N0 + 1, ?_, ?_⟩
  · exact Finset.mem_union_left _ (halfCSet_top_mem n a N0 h (revPerm π))
  · have : n + 1 - (N0 + 1) = n - N0 := by omega
    rw [this]
    exact min_eq_right (Nat.sub_le n N0)

private lemma rightBreakSet_ge (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) {z : ℕ} (hz : z ∈ rightBreakSet n a N0 h π) :
    n - N0 ≤ z := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
  have hb_le : b ≤ N0 + 1 := halfBreakSet_le n a N0 h (revPerm π) hb
  have h1 : n - N0 ≤ n + 1 - b := by omega
  have h2 : n - N0 ≤ n := by omega
  exact le_min h2 h1

private lemma rightBreakSet_good {n N0 : ℕ} (hN0 : N0 < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) {h : ℝ} (hh : 0 < h)
    (π : Equiv.Perm (Fin n)) {S : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hnc : (n : ℝ) * c ≤ h)
    (hSshift : ∀ i, i ≤ n → S i = shuffledPrefix a π i - (i : ℝ) * c)
    (hSn : S n = -(n : ℝ) * c) :
    GoodBreakSet S h (rightBreakSet n a N0 h π) := by
  classical
  let πr := revPerm π
  let R : ℕ → ℝ := fun j => S n - S (n - j)
  have hRshift : ∀ j, j ≤ n → R j = shuffledPrefix a πr j - (j : ℝ) * c := by
    intro j hj
    have hrev := rot_shuffledPrefix_rev a ha π (j := n - j) (Nat.sub_le _ _)
    have hsub : n - (n - j) = j := by omega
    rw [hsub] at hrev
    have hS_nj := hSshift (n - j) (Nat.sub_le _ _)
    have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hj
    dsimp [R, πr]
    rw [hS_nj, hSn, hcast]
    ring_nf
    rw [hrev]
    ring
  have hRgood : GoodBreakSet R h (halfBreakSet n a N0 h πr) :=
    halfBreakSet_good hN0 a hh πr (S' := fun j => shuffledPrefix a πr j)
      (fun i => rfl) hc0 hnc hRshift
  let B := halfBreakSet n a N0 h πr
  intro x y hx hy hxy hnone
  have hx_lt_n : x < n := lt_of_lt_of_le hxy (rightBreakSet_le n a N0 h π hy)
  have hy_le_n : y ≤ n := rightBreakSet_le n a N0 h π hy
  obtain ⟨bx, hbxB, hbx⟩ := Finset.mem_image.mp hx
  have hbx_le : bx ≤ n + 1 := by
    have := halfBreakSet_le n a N0 h πr hbxB
    omega
  have hbx_eq : bx = n + 1 - x := by
    by_cases hle : n + 1 - bx ≤ n
    · rw [min_eq_right hle] at hbx; omega
    · rw [min_eq_left (by omega)] at hbx; omega
  have hx_ge : n - N0 ≤ x := rightBreakSet_ge n a N0 h π hx
  let y' : ℕ := n + 1 - x
  have hxB : y' ∈ B := by
    dsimp [y']
    rw [← hbx_eq]
    exact hbxB
  let x' : ℕ := if y = n then (if (1 : ℕ) ∈ B then 1 else 0) else n + 1 - y
  have hx'B : x' ∈ B := by
    dsimp [x']
    split_ifs with hyn h1B
    · exact h1B
    · exact Finset.mem_union_left _ (halfCSet_zero_mem n a N0 h πr)
    · have hy_lt_n : y < n := by omega
      obtain ⟨by', hby'B, hby'⟩ := Finset.mem_image.mp hy
      have hby'_le : by' ≤ n + 1 := by
        have := halfBreakSet_le n a N0 h πr hby'B
        omega
      have hby'_eq : by' = n + 1 - y := by
        by_cases hle : n + 1 - by' ≤ n
        · rw [min_eq_right hle] at hby'; omega
        · rw [min_eq_left (by omega)] at hby'; omega
      rw [← hby'_eq]
      exact hby'B
  have hx'lt : x' < y' := by
    dsimp [x', y']
    split_ifs with hyn h1B <;> omega
  have hy'le : y' ≤ N0 + 1 := by
    dsimp [y']
    omega
  have hnoB : ∀ z ∈ B, x' < z → z < y' → False := by
    intro z hz hxz hzy
    have hfz_in : min n (n + 1 - z) ∈ rightBreakSet n a N0 h π :=
      Finset.mem_image.mpr ⟨z, hz, rfl⟩
    have hfz_gt : x < min n (n + 1 - z) := by
      have h1 : x < n := hx_lt_n
      have h2 : x < n + 1 - z := by dsimp [y'] at hzy; omega
      exact lt_min h1 h2
    have hfz_lt : min n (n + 1 - z) < y := by
      dsimp [x', y'] at hxz hzy
      split_ifs at hxz with hyn h1B
      · -- y = n and 1 ∈ B
        have hz2 : 2 ≤ z := by omega
        have : n + 1 - z < n := by omega
        exact lt_of_le_of_lt (min_le_right _ _) (by omega)
      · -- y = n and 1 ∉ B
        have hz_ne1 : z ≠ 1 := by
          intro heq; subst z; exact h1B hz
        have hz2 : 2 ≤ z := by omega
        have : n + 1 - z < n := by omega
        exact lt_of_le_of_lt (min_le_right _ _) (by omega)
      · -- y ≠ n
        have : n + 1 - z < y := by omega
        exact lt_of_le_of_lt (min_le_right _ _) this
    exact hnone (min n (n + 1 - z)) hfz_in hfz_gt hfz_lt
  have hblock : OscBlock R h x' y' :=
    oscBlock_of_no_between
      (Finset.mem_union_left _ (halfCSet_zero_mem n a N0 h πr))
      (Finset.mem_union_left _ (halfCSet_top_mem n a N0 h πr))
      hRgood (Nat.zero_le x') hy'le hx'lt hnoB
  intro i j hi1 hi2 hj1 hj2
  have hi_le_n : i ≤ n := by omega
  have hj_le_n : j ≤ n := by omega
  have hri_mem : n - i ∈ Set.Ico x' y' := by
    constructor
    · dsimp [x']
      split_ifs with hyn h1B
      · omega
      · omega
      · omega
    · dsimp [y']; omega
  have hrj_mem : n - j ∈ Set.Ico x' y' := by
    constructor
    · dsimp [x']
      split_ifs with hyn h1B
      · omega
      · omega
      · omega
    · dsimp [y']; omega
  have hRosc := hblock (n - i) (n - j) hri_mem.1 hri_mem.2 hrj_mem.1 hrj_mem.2
  have hsub_i : n - (n - i) = i := Nat.sub_sub_self hi_le_n
  have hsub_j : n - (n - j) = j := Nat.sub_sub_self hj_le_n
  have hdiff : R (n - i) - R (n - j) = -(S i - S j) := by
    dsimp [R]
    rw [hsub_i, hsub_j]
    ring
  rw [hdiff, abs_neg] at hRosc
  exact hRosc

private lemma rightBreakSet_card_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) {h : ℝ} (hh : 0 < h)
    (π : Equiv.Perm (Fin n)) :
    (rightBreakSet n a N0 h π).card - 1 ≤
      crossCount n a N0 (h / 8) (revPerm π) + halfR n a N0 h (revPerm π) + 2 := by
  have hcard : (rightBreakSet n a N0 h π).card ≤
      (halfBreakSet n a N0 h (revPerm π)).card := Finset.card_image_le
  have hle := halfBreakSet_card_le n a N0 hh (revPerm π)
  omega

private noncomputable def fullBreakSet (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : Finset ℕ :=
  halfBreakSet n a N0 h π ∪ rightBreakSet n a N0 h π

private lemma fullBreakSet_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) (hN0 : N0 < n) {z : ℕ} (hz : z ∈ fullBreakSet n a N0 h π) :
    z ≤ n := by
  rcases Finset.mem_union.mp hz with hz | hz
  · have : z ≤ N0 + 1 := by
      rcases Finset.mem_union.mp hz with h1 | h1
      · exact halfCSet_le n a N0 h π h1
      · exact halfMeshSet_le n a N0 h π h1
    omega
  · exact rightBreakSet_le n a N0 h π hz

private lemma fullBreakSet_zero_mem (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : 0 ∈ fullBreakSet n a N0 h π :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (halfCSet_zero_mem n a N0 h π))

private lemma fullBreakSet_top_mem (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) (h : ℝ)
    (π : Equiv.Perm (Fin n)) : n ∈ fullBreakSet n a N0 h π :=
  Finset.mem_union_right _ (rightBreakSet_top_mem n a N0 h π)


private lemma fullBreakSet_good_fwd {n N0 : ℕ} (hN0 : N0 < n) (hN0odd : n ≤ 2 * N0 + 1)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) {h : ℝ} (hh : 0 < h)
    (π : Equiv.Perm (Fin n)) {S : ℕ → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hnc : (n : ℝ) * c ≤ h)
    (hSshift : ∀ i, i ≤ n → S i = shuffledPrefix a π i - (i : ℝ) * c)
    (hSn : S n = -(n : ℝ) * c) :
    GoodBreakSet S h (fullBreakSet n a N0 h π) := by
  classical
  have hLgood : GoodBreakSet S h (halfBreakSet n a N0 h π) :=
    halfBreakSet_good hN0 a hh π (S' := fun i => shuffledPrefix a π i)
      (fun i => rfl) hc0 hnc hSshift
  have hRgood : GoodBreakSet S h (rightBreakSet n a N0 h π) :=
    rightBreakSet_good hN0 a ha hh π hc0 hnc hSshift hSn
  intro x y hx hy hxy hnone
  have hy_le_n : y ≤ n := fullBreakSet_le n a N0 h π hN0 hy
  have hnoL : ∀ z ∈ halfBreakSet n a N0 h π, x < z → z < y → False := by
    intro z hz h1 h2
    exact hnone z (Finset.mem_union_left _ hz) h1 h2
  have hnoR : ∀ z ∈ rightBreakSet n a N0 h π, x < z → z < y → False := by
    intro z hz h1 h2
    exact hnone z (Finset.mem_union_right _ hz) h1 h2
  by_cases hxN : x ≤ N0
  · have hyN : y ≤ N0 + 1 := by
      by_contra hlt
      have hle : N0 + 1 < y := lt_of_not_ge hlt
      have htopL : N0 + 1 ∈ halfBreakSet n a N0 h π :=
        Finset.mem_union_left _ (halfCSet_top_mem n a N0 h π)
      exact hnoL (N0 + 1) htopL (by omega) hle
    exact oscBlock_of_no_between
      (Finset.mem_union_left _ (halfCSet_zero_mem n a N0 h π))
      (Finset.mem_union_left _ (halfCSet_top_mem n a N0 h π))
      hLgood (Nat.zero_le x) hyN hxy hnoL
  · have hx_gtN : N0 < x := by omega
    have hx_ge : n - N0 ≤ x := by
      rcases Finset.mem_union.mp hx with hxL | hxR
      · have hxLle : x ≤ N0 + 1 := halfBreakSet_le n a N0 h π hxL
        have hx_eq : x = N0 + 1 := by omega
        omega
      · exact rightBreakSet_ge n a N0 h π hxR
    exact oscBlock_of_no_between
      (rightBreakSet_low_mem n a N0 h π (Nat.le_of_lt hN0))
      (rightBreakSet_top_mem n a N0 h π)
      hRgood hx_ge hy_le_n hxy hnoR

private lemma fullBreakSet_card_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) {h : ℝ} (hh : 0 < h)
    (π : Equiv.Perm (Fin n)) :
    (fullBreakSet n a N0 h π).card - 1 ≤
      crossCount n a N0 (h / 8) π + halfR n a N0 h π +
        crossCount n a N0 (h / 8) (revPerm π) + halfR n a N0 h (revPerm π) + 6 := by
  have hL := halfBreakSet_card_le n a N0 hh π
  have hR := rightBreakSet_card_le n a N0 hh π
  have hu : (fullBreakSet n a N0 h π).card ≤
      (halfBreakSet n a N0 h π).card + (rightBreakSet n a N0 h π).card := by
    dsimp [fullBreakSet]
    exact Finset.card_union_le _ _
  omega


private lemma rot_finRotate_val {n : ℕ} (i : Fin n) :
    (((finRotate n) i : Fin n) : ℕ) = ((i : ℕ) + 1) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    rcases i with ⟨k, hk⟩
    by_cases h : k < n
    · rw [finRotate_of_lt h]
      exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ h)).symm
    · have hk' : k = n := by omega
      have hi : (⟨k, hk⟩ : Fin (n + 1)) = Fin.last n := by
        apply Fin.ext; simp [Fin.last, hk']
      rw [hi, finRotate_last]
      simp [Fin.last]

private lemma rot_finRotate_pow_val (n m : ℕ) (i : Fin n) :
    (((finRotate n ^ m) i : Fin n) : ℕ) = ((i : ℕ) + m) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, rot_finRotate_val, ih]
      rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma rotatePerm_apply_eq {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) (m : ℕ)
    (i : Fin n) :
    rotatePerm π m i = π ⟨((i : ℕ) + m) % n, Nat.mod_lt _ hn⟩ := by
  change (π * finRotate n ^ m) i = _
  rw [Equiv.Perm.mul_apply]
  congr 1
  apply Fin.ext
  exact rot_finRotate_pow_val n m i

private lemma prefix_eq_range_sum {n : ℕ} (y : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    {k : ℕ} (hk : k ≤ n) :
    shuffledPrefix y π k = ∑ t ∈ Finset.range k,
      (if h : t < n then y (π ⟨t, h⟩) else 0) := by
  rw [rot_shuffledPrefix_eq_sum_fin hk y π]
  have h1 := Fin.sum_univ_eq_sum_range
    (fun t : ℕ => if h : t < n then y (π ⟨t, h⟩) else 0) k
  rw [← h1]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i : ℕ) < n := lt_of_lt_of_le i.isLt hk
  simp [hi]

private lemma add_n_mod {n x : ℕ} (hx : x < n) : (x + n) % n = x := by
  rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hx

private lemma n_add_mod {n x : ℕ} (hx : x < n) : (n + x) % n = x := by
  rw [Nat.add_comm n x, add_n_mod hx]

private lemma rotated_prefix_eq_range_sum {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (m j : ℕ) (hj : j ≤ n) :
    shuffledPrefix y (rotatePerm π m) j =
      ∑ t ∈ Finset.range j,
        (if h : (t + m % n) % n < n then y (π ⟨(t + m % n) % n, h⟩) else 0) := by
  rw [rot_shuffledPrefix_eq_sum_fin hj y (rotatePerm π m)]
  have h1 := Fin.sum_univ_eq_sum_range
    (fun t : ℕ => if h : (t + m % n) % n < n then
      y (π ⟨(t + m % n) % n, h⟩) else 0) j
  rw [← h1]
  apply Finset.sum_congr rfl
  intro i _
  have hi_n : (i : ℕ) < n := lt_of_lt_of_le i.isLt hj
  have hmod : ((i : ℕ) + m) % n = ((i : ℕ) + m % n) % n :=
    (Nat.add_mod_mod i m n).symm
  have hmodlt : ((i : ℕ) + m % n) % n < n := Nat.mod_lt _ hn
  have hfin : (⟨((i : ℕ) + m) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      ⟨((i : ℕ) + m % n) % n, hmodlt⟩ := by
    apply Fin.ext
    exact hmod
  rw [rotatePerm_apply_eq hn π m ⟨i, hi_n⟩, hfin, dite_eq_left hmodlt]

private lemma shuffledPrefix_rotatePerm_le {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (m : ℕ) {j : ℕ} (hj : j ≤ n) (hle : j ≤ n - m % n) :
    shuffledPrefix y (rotatePerm π m) j =
      shuffledPrefix y π (j + m % n) - shuffledPrefix y π (m % n) := by
  classical
  let s := m % n
  let g : ℕ → ℝ := fun t => if h : t < n then y (π ⟨t, h⟩) else 0
  have hslt : s < n := Nat.mod_lt _ hn
  have hgt : j + s ≤ n := by omega
  have hspin : s ≤ j + s := Nat.le_add_left s j
  have hT : shuffledPrefix y (rotatePerm π m) j = ∑ t ∈ Finset.range j, g ((t + s) % n) := by
    simpa [g, s] using rotated_prefix_eq_range_sum hn y π m j hj
  rw [hT]
  have hmod : ∑ t ∈ Finset.range j, g ((t + s) % n) = ∑ t ∈ Finset.range j, g (t + s) := by
    apply Finset.sum_congr rfl
    intro t ht
    have htlt : t < j := Finset.mem_range.mp ht
    rw [Nat.mod_eq_of_lt (by omega : t + s < n)]
  rw [hmod]
  have hshift : ∑ t ∈ Finset.range j, g (t + s) = ∑ k ∈ Finset.Ico s (j + s), g k := by
    refine Finset.sum_bij (fun t _ => t + s) ?_ ?_ ?_ ?_
    · intro t ht
      have htlt : t < j := Finset.mem_range.mp ht
      exact Finset.mem_Ico.mpr ⟨Nat.le_add_left s t, by omega⟩
    · intro a _ b _ h
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨k - s, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t _
      rfl
  rw [hshift]
  have hsub : ∑ k ∈ Finset.range s, g k + ∑ k ∈ Finset.Ico s (j + s), g k =
      ∑ k ∈ Finset.range (j + s), g k := Finset.sum_range_add_sum_Ico g hspin
  have hP1 : shuffledPrefix y π s = ∑ k ∈ Finset.range s, g k := by
    simpa [g] using prefix_eq_range_sum y π (le_of_lt hslt)
  have hP2 : shuffledPrefix y π (j + s) = ∑ k ∈ Finset.range (j + s), g k := by
    simpa [g] using prefix_eq_range_sum y π hgt
  rw [hP1, hP2]
  linarith only [hsub]

private lemma shuffledPrefix_rotatePerm_gt {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (m : ℕ) {j : ℕ} (hj : j ≤ n) (hgt : n - m % n < j) :
    shuffledPrefix y (rotatePerm π m) j =
      (shuffledPrefix y π n - shuffledPrefix y π (m % n)) +
        shuffledPrefix y π (j - (n - m % n)) := by
  classical
  let s := m % n
  let g : ℕ → ℝ := fun t => if h : t < n then y (π ⟨t, h⟩) else 0
  have hslt : s < n := Nat.mod_lt _ hn
  have hle : n - s ≤ j := le_of_lt hgt
  have hT : shuffledPrefix y (rotatePerm π m) j = ∑ t ∈ Finset.range j, g ((t + s) % n) := by
    simpa [g, s] using rotated_prefix_eq_range_sum hn y π m j hj
  rw [hT]
  have hsplit := Finset.sum_range_add_sum_Ico (fun t => g ((t + s) % n)) hle
  have h1 : ∑ t ∈ Finset.range (n - s), g ((t + s) % n) =
      ∑ k ∈ Finset.Ico s n, g k := by
    refine Finset.sum_bij (fun t _ => t + s) ?_ ?_ ?_ ?_
    · intro t ht
      have htlt : t < n - s := Finset.mem_range.mp ht
      exact Finset.mem_Ico.mpr ⟨Nat.le_add_left s t, by omega⟩
    · intro a _ b _ h; omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      refine ⟨k - s, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      have htlt : t < n - s := Finset.mem_range.mp ht
      rw [Nat.mod_eq_of_lt (by omega : t + s < n)]
  have h2 : ∑ t ∈ Finset.Ico (n - s) j, g ((t + s) % n) =
      ∑ u ∈ Finset.range (j - (n - s)), g u := by
    refine Finset.sum_bij (fun t _ => t - (n - s)) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Ico] at ht
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb h
      rw [Finset.mem_Ico] at ha hb
      omega
    · intro u hu
      have hu' : u < j - (n - s) := Finset.mem_range.mp hu
      exact ⟨u + (n - s), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      rw [Finset.mem_Ico] at ht
      have hge : n ≤ t + s := by omega
      have hlt3 : t + s - n < n := by omega
      have hp : t - (n - s) = t + s - n := by omega
      rw [hp]
      change g ((t + s) % n) = g (t + s - n)
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt3]
  rw [h1, h2] at hsplit
  -- hsplit : sum range(n-s) + sum Ico(n-s)j = sum range j
  have hP1 : shuffledPrefix y π (n - s) = ∑ k ∈ Finset.range (n - s), g k := by
    simpa [g] using prefix_eq_range_sum y π (Nat.sub_le n s)
  have h2' : ∑ t ∈ Finset.Ico (n - s) j, g ((t + s) % n) =
      ∑ u ∈ Finset.range (j - (n - s)), g u := h2
  -- need combine: LHS from hT is sum range (n-s) + sum Ico
  have hIJ : ∑ k ∈ Finset.range s, g k + ∑ k ∈ Finset.Ico s n, g k =
      ∑ k ∈ Finset.range n, g k := Finset.sum_range_add_sum_Ico g (le_of_lt hslt)
  have hP2 : shuffledPrefix y π s = ∑ k ∈ Finset.range s, g k := by
    simpa [g] using prefix_eq_range_sum y π (le_of_lt hslt)
  have hPn : shuffledPrefix y π n = ∑ k ∈ Finset.range n, g k := by
    simpa [g] using prefix_eq_range_sum y π le_rfl
  have hP3 : shuffledPrefix y π (j - (n - s)) =
      ∑ u ∈ Finset.range (j - (n - s)), g u := by
    simpa [g] using prefix_eq_range_sum y π (by omega : j - (n - s) ≤ n)
  rw [hP1, h2', hP2, hPn, hP3] at *
  linarith only [hsplit, hIJ]


private lemma shuffledPrefix_rotatePerm_ge {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (m : ℕ) {j : ℕ} (hj : j ≤ n) (hge : n - m % n ≤ j) :
    shuffledPrefix y (rotatePerm π m) j =
      (shuffledPrefix y π n - shuffledPrefix y π (m % n)) +
        shuffledPrefix y π (j - (n - m % n)) := by
  by_cases heq : j = n - m % n
  · subst j
    rw [shuffledPrefix_rotatePerm_le (hn := hn) (y := y) (π := π) (m := m)
      (j := n - m % n) (Nat.sub_le n _) le_rfl]
    have hzero : n - m % n - (n - m % n) = 0 := by omega
    have hsumidx : n - m % n + m % n = n := by
      have := Nat.mod_lt m hn
      omega
    rw [hzero, hsumidx]
    simp [shuffledPrefix]
  · have hgt : n - m % n < j := lt_of_le_of_ne hge (Ne.symm heq)
    exact shuffledPrefix_rotatePerm_gt hn y π m hj hgt

private noncomputable def rotBreakSet (n : ℕ) (B : Finset ℕ) (m : ℕ) : Finset ℕ :=
  insert 0 (insert n (B.image (fun b => (b + n - m % n) % n)))

private lemma rotBreakSet_zero_mem (n : ℕ) (B : Finset ℕ) (m : ℕ) :
    0 ∈ rotBreakSet n B m := by
  simp [rotBreakSet]

private lemma rotBreakSet_top_mem (n : ℕ) (B : Finset ℕ) (m : ℕ) :
    n ∈ rotBreakSet n B m := by
  simp [rotBreakSet]

private lemma rotBreakSet_le {n : ℕ} (hn : 0 < n) (B : Finset ℕ) (m : ℕ) {z : ℕ}
    (hz : z ∈ rotBreakSet n B m) : z ≤ n := by
  dsimp [rotBreakSet] at hz
  simp only [Finset.mem_insert, Finset.mem_image] at hz
  rcases hz with rfl | rfl | ⟨b, _, rfl⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · exact (Nat.mod_lt _ hn).le

private lemma rotBreakSet_card_le (n : ℕ) (B : Finset ℕ) (m : ℕ) :
    (rotBreakSet n B m).card ≤ B.card + 2 := by
  dsimp [rotBreakSet]
  have h1 : (insert 0 (insert n (B.image (fun b => (b + n - m % n) % n)))).card ≤
      (insert n (B.image (fun b => (b + n - m % n) % n))).card + 1 :=
    Finset.card_insert_le _ _
  have h2 : (insert n (B.image (fun b => (b + n - m % n) % n))).card ≤
      (B.image (fun b => (b + n - m % n) % n)).card + 1 :=
    Finset.card_insert_le _ _
  have h3 : (B.image (fun b => (b + n - m % n) % n)).card ≤ B.card := Finset.card_image_le
  omega

private lemma rotBreakSet_good {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (m : ℕ) {h : ℝ} (hh : 0 < h) {B : Finset ℕ}
    (h0 : 0 ∈ B) (hnB : n ∈ B)
    (hgood : GoodBreakSet (fun j => shuffledPrefix y π j) h B) :
    GoodBreakSet (fun j => shuffledPrefix y (rotatePerm π m) j) h (rotBreakSet n B m) := by
  classical
  let s := m % n
  have hslt : s < n := Nat.mod_lt _ hn
  have hseam : n - s ∈ rotBreakSet n B m := by
    by_cases hs0 : s = 0
    · have : n - s = n := by omega
      rw [this]
      exact rotBreakSet_top_mem n B m
    · have hlt : n - s < n := by omega
      have hmod : (0 + n - s) % n = n - s := by
        simpa using Nat.mod_eq_of_lt hlt
      have himg : (0 + n - s) % n ∈ B.image (fun b => (b + n - m % n) % n) := by
        apply Finset.mem_image.mpr
        refine ⟨0, h0, ?_⟩
        dsimp [s]
      rw [hmod] at himg
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem himg)
  intro a b ha hb hab hnone
  have hb_le_n : b ≤ n := rotBreakSet_le hn B m hb
  have ha_lt_n : a < n := lt_of_lt_of_le hab hb_le_n
  intro i j hi1 hi2 hj1 hj2
  have hi_le_n : i ≤ n := by omega
  have hj_le_n : j ≤ n := by omega
  have hmem_rot (z : ℕ) (hz : z ∈ B) : (z + n - s) % n ∈ rotBreakSet n B m := by
    have himg : (z + n - s) % n ∈ B.image (fun b => (b + n - m % n) % n) := by
      apply Finset.mem_image.mpr
      refine ⟨z, hz, ?_⟩
      dsimp [s]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem himg)
  have hnot_mem_rot (u : ℕ) (hu1 : a < u) (hu2 : u < b) : u ∉ rotBreakSet n B m :=
    fun hu => hnone u hu hu1 hu2
  have hbound_le (u v : ℕ) (hu1 : a ≤ u) (hu2 : u < b) (hv1 : a ≤ v) (hv2 : v < b)
      (huv : u < v) (hle_seam : b ≤ n - s) :
      |shuffledPrefix y π (u + s) - shuffledPrefix y π (v + s)| ≤ 2 * h := by
    have hu_lt_n : u < n := by omega
    have hv_lt_n : v < n := by omega
    have hv_s_lt_n : v + s < n := by omega
    have hno : ∀ z ∈ B, u + s < z → z < v + s + 1 → False := by
      intro z hz h1 h2
      rcases lt_or_eq_of_le (show z ≤ v + s from by omega) with hltz | heqz
      · have hz_ge_s : s ≤ z := by omega
        have hpre : (z + n - s) % n = z - s := by
          have hrw : z + n - s = (z - s) + n := by omega
          rw [hrw, add_n_mod (by omega : z - s < n)]
        have hmem := hmem_rot z hz
        rw [hpre] at hmem
        exact hnone (z - s) hmem (by omega) (by omega)
      · subst z
        have hmem : (v + s + n - s) % n ∈ rotBreakSet n B m := hmem_rot (v + s) hz
        have hmod : (v + s + n - s) % n = v := by
          have hrw : v + s + n - s = v + n := by omega
          rw [hrw, add_n_mod hv_lt_n]
        rw [hmod] at hmem
        exact hnone v hmem (by omega) (by omega)
    have hosc := oscBlock_of_no_between h0 hnB hgood (Nat.zero_le _) (by omega : v + s + 1 ≤ n)
      (by omega : u + s < v + s + 1) hno
    exact hosc (u + s) (v + s) le_rfl (by omega) (by omega) (by omega)
  have hbound_gt (u v : ℕ) (hu1 : a ≤ u) (hu2 : u < b) (hv1 : a ≤ v) (hv2 : v < b)
      (huv : u < v) (hge_seam : n - s ≤ a) :
      |shuffledPrefix y π (u - (n - s)) - shuffledPrefix y π (v - (n - s))| ≤ 2 * h := by
    have hu_ge : n - s ≤ u := le_trans hge_seam hu1
    have hv_ge : n - s ≤ v := le_trans hge_seam hv1
    have hu_lt_n : u < n := by omega
    have hv_lt_n : v < n := by omega
    have huv' : u - (n - s) < v - (n - s) := by omega
    have hv'_le_n : v - (n - s) + 1 ≤ n := by omega
    have hno : ∀ z ∈ B, u - (n - s) < z → z < v - (n - s) + 1 → False := by
      intro z hz h1 h2
      rcases lt_or_eq_of_le (show z ≤ v - (n - s) from by omega) with hltz | heqz
      · have hz_lt_s : z < s := by omega
        have hpre : (z + n - s) % n = z + n - s := by
          rw [Nat.mod_eq_of_lt]
          omega
        have hmem := hmem_rot z hz
        rw [hpre] at hmem
        exact hnone (z + n - s) hmem (by omega) (by omega)
      · subst z
        have hmem : (v - (n - s) + n - s) % n ∈ rotBreakSet n B m := hmem_rot _ hz
        have hmod : (v - (n - s) + n - s) % n = v := by
          have hrw : v - (n - s) + n - s = v := by omega
          rw [hrw, Nat.mod_eq_of_lt hv_lt_n]
        rw [hmod] at hmem
        exact hnone v hmem (by omega) (by omega)
    have hosc := oscBlock_of_no_between h0 hnB hgood (Nat.zero_le _) hv'_le_n
      (by omega : u - (n - s) < v - (n - s) + 1) hno
    exact hosc (u - (n - s)) (v - (n - s)) le_rfl (by omega) (by omega) (by omega)
  by_cases hij : i = j
  · subst j
    rw [sub_self, abs_zero]
    linarith
  · have hT_le_diff (u v : ℕ) (hu : u ≤ n) (hv : v ≤ n)
        (hle : u ≤ n - s) (hle' : v ≤ n - s) :
        shuffledPrefix y (rotatePerm π m) u - shuffledPrefix y (rotatePerm π m) v =
          shuffledPrefix y π (u + s) - shuffledPrefix y π (v + s) := by
      rw [shuffledPrefix_rotatePerm_le hn y π m hu hle,
        shuffledPrefix_rotatePerm_le hn y π m hv hle']
      dsimp [s]; ring
    have hT_ge_diff (u v : ℕ) (hu : u ≤ n) (hv : v ≤ n)
        (hge : n - s ≤ u) (hge' : n - s ≤ v) :
        shuffledPrefix y (rotatePerm π m) u - shuffledPrefix y (rotatePerm π m) v =
          shuffledPrefix y π (u - (n - s)) - shuffledPrefix y π (v - (n - s)) := by
      rw [shuffledPrefix_rotatePerm_ge hn y π m hu hge,
        shuffledPrefix_rotatePerm_ge hn y π m hv hge']
      dsimp [s]; ring
    have hseam_le_a : b ≤ n - s ∨ n - s ≤ a := by
      by_contra hnot
      have h1 : ¬ b ≤ n - s := fun h => hnot (Or.inl h)
      have h2 : ¬ n - s ≤ a := fun h => hnot (Or.inr h)
      exact hnone (n - s) hseam (by omega) (by omega)
    rcases hseam_le_a with hle_seam | hge_seam
    · have hdiff : shuffledPrefix y (rotatePerm π m) i -
          shuffledPrefix y (rotatePerm π m) j =
          if i < j then
            shuffledPrefix y π (i + s) - shuffledPrefix y π (j + s)
          else
            -(shuffledPrefix y π (j + s) - shuffledPrefix y π (i + s)) := by
        rw [hT_le_diff i j hi_le_n hj_le_n (by omega) (by omega)]
        by_cases hlt : i < j
        · rw [ite_eq_left hlt]
        · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
          rw [ite_eq_right hlt]; ring
      rw [hdiff]
      by_cases hlt : i < j
      · rw [ite_eq_left hlt]
        exact hbound_le i j hi1 hi2 hj1 hj2 hlt hle_seam
      · rw [ite_eq_right hlt]
        have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
        rw [abs_neg]
        exact hbound_le j i hj1 hj2 hi1 hi2 hji hle_seam
    · have hdiff : shuffledPrefix y (rotatePerm π m) i -
          shuffledPrefix y (rotatePerm π m) j =
          if i < j then
            shuffledPrefix y π (i - (n - s)) - shuffledPrefix y π (j - (n - s))
          else
            -(shuffledPrefix y π (j - (n - s)) - shuffledPrefix y π (i - (n - s))) := by
        rw [hT_ge_diff i j hi_le_n hj_le_n (by omega) (by omega)]
        by_cases hlt : i < j
        · rw [ite_eq_left hlt]
        · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
          rw [ite_eq_right hlt]; ring
      rw [hdiff]
      by_cases hlt : i < j
      · rw [ite_eq_left hlt]
        exact hbound_gt i j hi1 hi2 hj1 hj2 hlt hge_seam
      · rw [ite_eq_right hlt]
        have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
        rw [abs_neg]
        exact hbound_gt j i hj1 hj2 hi1 hi2 hji hge_seam


private lemma sum_rescaled_eq {n : ℕ} {r : ℝ} (x : Fin n → ℕ)
    (hx : ∑ i, x i + 1 = n) :
    ∑ i : Fin n, (((x i : ℝ) - 1) / r) = -1 / r := by
  have hxR : (∑ i : Fin n, (x i : ℝ)) + 1 = (n : ℝ) := by
    exact_mod_cast hx
  have hsum : (∑ i : Fin n, ((x i : ℝ) - 1)) = -1 := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  rw [← Finset.sum_div, hsum]

private lemma shuffledPrefix_add_const {n : ℕ} (y : Fin n → ℝ) (c : ℝ)
    (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i ≤ n) :
    shuffledPrefix (fun k => y k + c) π i = shuffledPrefix y π i + (i : ℝ) * c := by
  rw [rot_shuffledPrefix_eq_sum_fin hi (fun k => y k + c) π,
    rot_shuffledPrefix_eq_sum_fin hi y π]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm]

private lemma wordWalk_arrangedWord_eq {n : ℕ} (r : ℝ) (x : Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) {j : ℕ} (hj : j ≤ n) :
    (wordWalk (arrangedWord x π) j : ℝ) / r =
      shuffledPrefix (fun i => ((x i : ℝ) - 1) / r) π j := by
  have hwalk : (wordWalk (arrangedWord x π) j : ℝ) =
      ∑ i : Fin j, ((x (π ⟨i.val, i.isLt.trans_le hj⟩) : ℝ) - 1) := by
    rw [wordWalk, Int.cast_sum]
    have hcast : (∑ t ∈ Finset.range j, (((arrangedWord x π t : ℤ) - 1 : ℤ) : ℝ)) =
        ∑ t ∈ Finset.range j, ((arrangedWord x π t : ℝ) - 1) := by
      apply Finset.sum_congr rfl
      intro t _
      push_cast
      ring
    rw [hcast]
    rw [← Fin.sum_univ_eq_sum_range (fun t : ℕ => ((arrangedWord x π t : ℝ) - 1)) j]
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.val < n := lt_of_lt_of_le i.isLt hj
    have hk : arrangedWord x π i.val = x (π ⟨i.val, hi⟩) := by
      simp [arrangedWord, hi]
    rw [hk]
  rw [hwalk, Finset.sum_div]
  rw [rot_shuffledPrefix_eq_sum_fin hj]

private lemma oscCover_wordPath_of_goodBreakSet {n : ℕ} (hn : 0 < n) (r : ℝ)
    (x : Fin n → ℕ) (π : Equiv.Perm (Fin n)) (y : Fin n → ℝ)
    (hy : ∀ i, y i = ((x i : ℝ) - 1) / r) {h : ℝ} {B : Finset ℕ}
    (h0 : 0 ∈ B) (hnB : n ∈ B) (hBle : ∀ z ∈ B, z ≤ n)
    (hgood : GoodBreakSet (fun j => shuffledPrefix y π j) h B) :
    OscCover (wordPath n r (arrangedWord x π)) h (B.card - 1) := by
  have hgood' : GoodBreakSet (fun j => (wordWalk (arrangedWord x π) j : ℝ) / r) h B := by
    intro a b ha hb hab hnone
    have hgood_ab := hgood ha hb hab hnone
    intro i j hi1 hi2 hj1 hj2
    have hi_le_n : i ≤ n := by have := hBle b hb; omega
    have hj_le_n : j ≤ n := by have := hBle b hb; omega
    change |(wordWalk (arrangedWord x π) i : ℝ) / r -
      (wordWalk (arrangedWord x π) j : ℝ) / r| ≤ 2 * h
    rw [wordWalk_arrangedWord_eq r x π hi_le_n, wordWalk_arrangedWord_eq r x π hj_le_n]
    have hfun : (fun i => ((x i : ℝ) - 1) / r) = y := funext fun i => (hy i).symm
    rw [hfun]
    exact hgood_ab i j hi1 hi2 hj1 hj2
  exact oscCover_of_goodBreakSet hn r (arrangedWord x π) h0 hnB hBle hgood'

private lemma oscCover_wordPath_zero_of_sparse {n : ℕ} (hn : 0 < n) (r : ℝ)
    (k : ℕ → ℕ) {J : ℕ}
    (hJ : ((Finset.range n).filter (fun i => k i ≠ 1)).card ≤ J) :
    ∃ q : ℕ, q ≤ J + 2 ∧ OscCover (wordPath n r k) 0 q := by
  classical
  let B : Finset ℕ := insert 0 (insert n
    (((Finset.range n).filter (fun i => k i ≠ 1)).image (fun i => i + 1)))
  have h0 : 0 ∈ B := Finset.mem_insert_self _ _
  have hnB : n ∈ B := by
    simp [B]
  have hBle : ∀ z ∈ B, z ≤ n := by
    intro z hz
    dsimp [B] at hz
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hz
    rcases hz with rfl | rfl | ⟨i, ⟨hi, _⟩, rfl⟩
    · exact Nat.zero_le _
    · exact le_rfl
    · omega
  have hSconst : ∀ a b, a ∈ B → b ∈ B → a < b →
      (∀ z ∈ B, a < z → z < b → False) →
      OscBlock (fun j => (wordWalk k j : ℝ) / r) 0 a b := by
    intro a b ha hb hab hnone
    -- show wordWalk constant on [a,b)
    have hstep_zero : ∀ t, a ≤ t → t + 1 < b → t < n → k t = 1 := by
      intro t hat htb htn
      by_contra hne
      have hmem_t1 : t + 1 ∈ B := by
        dsimp [B]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image.mpr
        refine ⟨t, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htn, hne⟩
      exact hnone (t + 1) hmem_t1 (by omega) htb
    have hconst : ∀ i j, a ≤ i → i < b → a ≤ j → j < b →
        (wordWalk k i : ℝ) / r = (wordWalk k j : ℝ) / r := by
      intro i j hi1 hi2 hj1 hj2
      -- show wordWalk i = wordWalk j
      have hwi : (wordWalk k i : ℝ) = (wordWalk k a : ℝ) := by
        have hsum : wordWalk k i - wordWalk k a = 0 := by
          have hsplit := Finset.sum_range_add_sum_Ico (fun t => ((k t : ℤ) - 1)) (by omega : a ≤ i)
          have hIco : ∑ t ∈ Finset.Ico a i, ((k t : ℤ) - 1) = 0 := by
            apply Finset.sum_eq_zero
            intro t ht
            rw [Finset.mem_Ico] at ht
            have hkt : k t = 1 := hstep_zero t ht.1 (by omega) (by have := hBle b hb; omega)
            simp [hkt]
          dsimp [wordWalk]
          linarith only [hsplit, hIco]
        have : (wordWalk k i : ℤ) = (wordWalk k a : ℤ) := by omega
        exact_mod_cast this
      have hwj : (wordWalk k j : ℝ) = (wordWalk k a : ℝ) := by
        have hsum : wordWalk k j - wordWalk k a = 0 := by
          have hsplit := Finset.sum_range_add_sum_Ico (fun t => ((k t : ℤ) - 1)) (by omega : a ≤ j)
          have hIco : ∑ t ∈ Finset.Ico a j, ((k t : ℤ) - 1) = 0 := by
            apply Finset.sum_eq_zero
            intro t ht
            rw [Finset.mem_Ico] at ht
            have hkt : k t = 1 := hstep_zero t ht.1 (by omega) (by have := hBle b hb; omega)
            simp [hkt]
          dsimp [wordWalk]
          linarith only [hsplit, hIco]
        have : (wordWalk k j : ℤ) = (wordWalk k a : ℤ) := by omega
        exact_mod_cast this
      rw [hwi, hwj]
    intro i j hi1 hi2 hj1 hj2
    change |(wordWalk k i : ℝ) / r - (wordWalk k j : ℝ) / r| ≤ 2 * 0
    rw [hconst i j hi1 hi2 hj1 hj2, sub_self, abs_zero]
    norm_num
  have hgood : GoodBreakSet (fun j => (wordWalk k j : ℝ) / r) 0 B :=
    fun a b ha hb hab hnone => hSconst a b ha hb hab hnone
  have hcard : B.card ≤ J + 3 := by
    dsimp [B]
    have h1 : (insert 0 (insert n
        (((Finset.range n).filter (fun i => k i ≠ 1)).image (fun i => i + 1)))).card ≤
        (insert n (((Finset.range n).filter (fun i => k i ≠ 1)).image (fun i => i + 1))).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (insert n (((Finset.range n).filter (fun i => k i ≠ 1)).image (fun i => i + 1))).card ≤
        (((Finset.range n).filter (fun i => k i ≠ 1)).image (fun i => i + 1)).card + 1 :=
      Finset.card_insert_le _ _
    have h3 : (((Finset.range n).filter (fun i => k i ≠ 1)).image (fun i => i + 1)).card ≤ J :=
      (Finset.card_image_le).trans hJ
    linarith
  refine ⟨B.card - 1, by omega, ?_⟩
  exact oscCover_of_goodBreakSet hn r k h0 hnB hBle hgood


private lemma half_lt_self {n : ℕ} (hn : 1 ≤ n) : n / 2 < n :=
  Nat.div_lt_self (by omega : 0 < n) (by norm_num : 1 < 2)

private lemma two_mul_half_le (n : ℕ) : 2 * (n / 2) ≤ n := by
  have := Nat.div_mul_le_self n 2
  omega

private lemma le_two_mul_half_add_one (n : ℕ) : n ≤ 2 * (n / 2) + 1 := by
  have h := Nat.div_add_mod n 2
  have hm := Nat.mod_lt n (by norm_num : 0 < 2)
  omega

private lemma halfR_le (n : ℕ) (a : Fin n → ℝ) (N0 : ℕ) {h : ℝ} (hh : 0 < h)
    (h2N0 : 2 * N0 ≤ n) (hN0 : N0 < n) (π : Equiv.Perm (Fin n)) :
    (halfR n a N0 h π : ℝ) ≤ 8 * (1 + Kval n a N0 π) / h + 1 := by
  classical
  let L := halfL n a N0 h π
  have hLpos : 0 < L := halfL_pos n a N0 h π
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hKnon : 0 ≤ Kval n a N0 π := Kval_nonneg n a N0 π
  have hden : 0 < 8 * (1 + Kval n a N0 π) := by nlinarith
  let d : ℝ := (n : ℝ) * h / (8 * (1 + Kval n a N0 π))
  have hdnonneg : 0 ≤ d := div_nonneg (mul_nonneg hnpos.le hh.le) hden.le
  have hR_eq : (halfR n a N0 h π : ℝ) = ((N0 / L : ℕ) : ℝ) + 1 := by
    have h1 : halfR n a N0 h π = (N0 + L) / L := by
      dsimp [halfR, L]
      congr 1
      omega
    rw [h1, Nat.add_div_right _ hLpos]
    push_cast
    ring
  rw [hR_eq]
  have hN0le : (N0 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 * N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2N0
    linarith
  have hN0L : ((N0 / L : ℕ) : ℝ) ≤ 8 * (1 + Kval n a N0 π) / h := by
    by_cases hfl1 : 1 ≤ Nat.floor d
    · have hL_eq_nat : L = Nat.floor d := by
        dsimp [L, halfL]
        exact max_eq_right hfl1
      have hL_eq : (L : ℝ) = (Nat.floor d : ℝ) := by exact_mod_cast hL_eq_nat
      have hL_ge : d / 2 ≤ (L : ℝ) := by
        rw [hL_eq]
        have hfl_le : (Nat.floor d : ℝ) ≤ d := Nat.floor_le hdnonneg
        have hfl_lt : d < (Nat.floor d : ℝ) + 1 := Nat.lt_floor_add_one d
        have hfl1R : (1 : ℝ) ≤ (Nat.floor d : ℝ) := by exact_mod_cast hfl1
        nlinarith
      have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
      have hdiv : ((N0 / L : ℕ) : ℝ) ≤ (N0 : ℝ) / (L : ℝ) := by
        have hnat : ((N0 / L : ℕ) : ℝ) * (L : ℝ) ≤ (N0 : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self N0 L
        rw [le_div_iff₀ hLposR]
        simpa [mul_comm] using hnat
      have hbound : (N0 : ℝ) / (L : ℝ) ≤ (n : ℝ) / d := by
        rw [div_le_div_iff₀ hLposR (by positivity : 0 < d)]
        nlinarith [hN0le, hL_ge, hdnonneg, hnpos]
      have hcalc : (n : ℝ) / d = 8 * (1 + Kval n a N0 π) / h := by
        dsimp [d]
        field_simp [hnpos.ne', hden.ne', hh.ne']
      exact hdiv.trans (hbound.trans_eq hcalc)
    · have hfl0 : Nat.floor d = 0 := by omega
      have hL1 : L = 1 := by
        have hfl0' : Nat.floor ((n : ℝ) * h / (8 * (1 + Kval n a N0 π))) = 0 := by
          simpa [d] using hfl0
        dsimp [L, halfL]
        rw [hfl0']
        simp
      have hdlt1 : d < 1 := by
        have := Nat.lt_floor_add_one d
        rw [hfl0] at this
        simpa using this
      have hcalc : (n : ℝ) / 2 ≤ 8 * (1 + Kval n a N0 π) / h := by
        have hn_lt : (n : ℝ) < 8 * (1 + Kval n a N0 π) / h := by
          have hmul := mul_lt_mul_of_pos_left hdlt1 hden
          have hd_eq : (8 * (1 + Kval n a N0 π)) * d = (n : ℝ) * h := by
            dsimp [d]
            field_simp [hden.ne']
          rw [hd_eq] at hmul
          rw [lt_div_iff₀ hh]
          nlinarith
        linarith
      rw [hL1]
      simpa using hN0le.trans hcalc
  linarith

private lemma sum_revPerm {n : ℕ} (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ p : Equiv.Perm (Fin n), f (revPerm p) = ∑ p : Equiv.Perm (Fin n), f p :=
  Equiv.sum_comp (permRevEquiv n) f

private noncomputable def CB (B : ℝ) : ℝ :=
  256 * B + 90 + 64 * Real.sqrt (2 * B) + 1

private lemma CB_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ CB B := by
  have hsqrt : 0 ≤ Real.sqrt (2 * B) := Real.sqrt_nonneg _
  dsimp [CB]
  nlinarith

private lemma sum_Q_le {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (ha : ∑ i, a i = 0)
    {B : ℝ} (hB0 : 0 ≤ B) (hQ : ∑ i, a i ^ 2 ≤ B) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ∑ p : Equiv.Perm (Fin n),
        (((crossCount n a (n / 2) (h / 8) p + halfR n a (n / 2) h p +
          crossCount n a (n / 2) (h / 8) (revPerm p) + halfR n a (n / 2) h (revPerm p) +
          8 : ℕ) : ℝ)) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (CB B / h ^ 2) := by
  classical
  let N0 := n / 2
  let Ncard : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hNcard_pos : 0 < Ncard := by
    dsimp [Ncard]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin n)⟩
  have hN0lt : N0 < n := by dsimp [N0]; exact half_lt_self hn
  have h2N0 : 2 * N0 ≤ n := by dsimp [N0]; exact two_mul_half_le n
  have hMsum : ∑ p : Equiv.Perm (Fin n), centredM n a N0 p ^ 2 ≤ Ncard * (2 * B) := by
    simpa [Ncard, N0] using sum_centredM_sq_le a ha hN0lt h2N0 hB0 hQ
  have hδ : 0 ≤ h / 8 := by linarith
  have hcross_base : (h / 8) ^ 2 * (∑ p : Equiv.Perm (Fin n),
      (crossCount n a N0 (h / 8) p : ℝ)) ≤ Ncard * (2 * B) :=
    (crossCount_bound n a ha hN0lt hδ).trans hMsum
  have hcross_sum : ∑ p : Equiv.Perm (Fin n),
      (crossCount n a N0 (h / 8) p : ℝ) ≤ Ncard * (128 * B / h ^ 2) := by
    have hh8 : (h / 8) ^ 2 = h ^ 2 / 64 := by ring
    have hpos : 0 < h ^ 2 / 64 := by positivity
    have hle := hcross_base
    rw [hh8] at hle
    have h1 : (∑ p, (crossCount n a N0 (h / 8) p : ℝ)) * (h ^ 2 / 64) ≤
        Ncard * (2 * B) := by
      rw [mul_comm]
      exact hle
    have h2 : (∑ p, (crossCount n a N0 (h / 8) p : ℝ)) ≤
        (Ncard * (2 * B)) / (h ^ 2 / 64) := (le_div_iff₀ hpos).mpr h1
    have h3 : (Ncard * (2 * B)) / (h ^ 2 / 64) = Ncard * (128 * B / h ^ 2) := by
      field_simp [show h ≠ 0 from hh.ne']
      ring
    simpa [h3] using h2
  have hcross_rev : ∑ p : Equiv.Perm (Fin n),
      (crossCount n a N0 (h / 8) (revPerm p) : ℝ) ≤ Ncard * (128 * B / h ^ 2) := by
    have := sum_revPerm (fun p : Equiv.Perm (Fin n) => (crossCount n a N0 (h / 8) p : ℝ))
    rw [this]
    exact hcross_sum
  have hKsum : ∑ p : Equiv.Perm (Fin n), Kval n a N0 p ≤
      Ncard * (4 * (1 + Real.sqrt (2 * B))) := by
    have h := sum_Kval_le a ha hN0lt
    have hratio : (∑ p : Equiv.Perm (Fin n), centredM n a N0 p ^ 2) / Ncard ≤ 2 * B := by
      rw [div_le_iff₀ hNcard_pos]
      simpa [mul_comm] using hMsum
    have hsqrt : Real.sqrt ((∑ p : Equiv.Perm (Fin n), centredM n a N0 p ^ 2) / Ncard) ≤
        Real.sqrt (2 * B) := Real.sqrt_le_sqrt hratio
    have hle : 4 * Ncard * (1 + Real.sqrt ((∑ p : Equiv.Perm (Fin n), centredM n a N0 p ^ 2) / Ncard)) ≤
        4 * Ncard * (1 + Real.sqrt (2 * B)) := by
      have h1 : 1 + Real.sqrt ((∑ p : Equiv.Perm (Fin n), centredM n a N0 p ^ 2) / Ncard) ≤
          1 + Real.sqrt (2 * B) := by linarith
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have heq : 4 * Ncard * (1 + Real.sqrt (2 * B)) =
        Ncard * (4 * (1 + Real.sqrt (2 * B))) := by ring
    exact h.trans (hle.trans_eq heq)
  have hhalf_sum : ∑ p : Equiv.Perm (Fin n), (halfR n a N0 h p : ℝ) ≤
      8 * (1 + 4 * (1 + Real.sqrt (2 * B))) * Ncard / h + Ncard := by
    have hterm : ∀ p : Equiv.Perm (Fin n),
        (halfR n a N0 h p : ℝ) ≤ 8 * (1 + Kval n a N0 p) / h + 1 :=
      fun p => halfR_le n a N0 hh h2N0 hN0lt p
    calc
      ∑ p, (halfR n a N0 h p : ℝ) ≤ ∑ p, (8 * (1 + Kval n a N0 p) / h + 1) :=
        Finset.sum_le_sum fun p _ => hterm p
      _ = (∑ p, (8 * (1 + Kval n a N0 p) / h)) + Ncard := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ = 8 / h * (Ncard + ∑ p, Kval n a N0 p) + Ncard := by
        congr 1
        calc
          ∑ p, (8 * (1 + Kval n a N0 p) / h) =
              ∑ p, 8 / h * (1 + Kval n a N0 p) := by
                apply Finset.sum_congr rfl
                intro p _
                ring
          _ = 8 / h * ∑ p, (1 + Kval n a N0 p) := by rw [Finset.mul_sum]
          _ = 8 / h * (Ncard + ∑ p, Kval n a N0 p) := by
                congr 1
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  mul_one]
      _ ≤ 8 / h * (Ncard + Ncard * (4 * (1 + Real.sqrt (2 * B)))) + Ncard := by
        have h1 : Ncard + ∑ p, Kval n a N0 p ≤
            Ncard + Ncard * (4 * (1 + Real.sqrt (2 * B))) := by linarith [hKsum]
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 / h)
        linarith
      _ = 8 * (1 + 4 * (1 + Real.sqrt (2 * B))) * Ncard / h + Ncard := by ring
  have hhalf_rev : ∑ p : Equiv.Perm (Fin n), (halfR n a N0 h (revPerm p) : ℝ) ≤
      8 * (1 + 4 * (1 + Real.sqrt (2 * B))) * Ncard / h + Ncard := by
    have := sum_revPerm (fun p : Equiv.Perm (Fin n) => (halfR n a N0 h p : ℝ))
    rw [this]
    exact hhalf_sum
  have hsumQ : ∑ p : Equiv.Perm (Fin n),
      (((crossCount n a N0 (h / 8) p + halfR n a N0 h p +
        crossCount n a N0 (h / 8) (revPerm p) + halfR n a N0 h (revPerm p) + 8 : ℕ) : ℝ)) =
      (∑ p, (crossCount n a N0 (h / 8) p : ℝ)) +
        (∑ p, (halfR n a N0 h p : ℝ)) +
        (∑ p, (crossCount n a N0 (h / 8) (revPerm p) : ℝ)) +
        (∑ p, (halfR n a N0 h (revPerm p) : ℝ)) + (8 * Ncard) := by
    simp_rw [Nat.cast_add, Nat.cast_ofNat]
    simp_rw [Finset.sum_add_distrib]
    have h8 : ∑ p : Equiv.Perm (Fin n), (8 : ℝ) = 8 * Ncard := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [Ncard]
      ring
    rw [h8]
  have hhalf_const : 8 * (1 + 4 * (1 + Real.sqrt (2 * B))) =
      40 + 32 * Real.sqrt (2 * B) := by ring
  rw [hhalf_const] at hhalf_sum hhalf_rev
  let sqrtB : ℝ := Real.sqrt (2 * B)
  have hsqrtB_nonneg : 0 ≤ sqrtB := Real.sqrt_nonneg _
  have hsum_bound :
      (∑ p : Equiv.Perm (Fin n),
        (((crossCount n a N0 (h / 8) p + halfR n a N0 h p +
          crossCount n a N0 (h / 8) (revPerm p) + halfR n a N0 h (revPerm p) + 8 : ℕ) : ℝ))) ≤
        Ncard * (256 * B / h ^ 2 + (80 + 64 * Real.sqrt (2 * B)) / h + 10) := by
    rw [hsumQ]
    have hcomb : (∑ p, (crossCount n a N0 (h / 8) p : ℝ)) +
        (∑ p, (halfR n a N0 h p : ℝ)) +
        (∑ p, (crossCount n a N0 (h / 8) (revPerm p) : ℝ)) +
        (∑ p, (halfR n a N0 h (revPerm p) : ℝ)) + (8 * Ncard) ≤
        Ncard * (128 * B / h ^ 2) + ((40 + 32 * Real.sqrt (2 * B)) * Ncard / h + Ncard) +
        Ncard * (128 * B / h ^ 2) + ((40 + 32 * Real.sqrt (2 * B)) * Ncard / h + Ncard) +
        8 * Ncard := by
      linarith [hcross_sum, hcross_rev, hhalf_sum, hhalf_rev]
    calc
      _ ≤ _ := hcomb
      _ = Ncard * (256 * B / h ^ 2 + (80 + 64 * Real.sqrt (2 * B)) / h + 10) := by
        field_simp [show h ≠ 0 from hh.ne']
        ring
  have h1h2 : 1 / h ≤ 1 / h ^ 2 := by
    have : h ^ 2 ≤ h := by nlinarith [hh, hh1]
    exact one_div_le_one_div_of_le (by positivity) this
  have h1le_h2 : (1 : ℝ) ≤ 1 / h ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hh, hh1]
  have hsum_bound2 :
      Ncard * (256 * B / h ^ 2 + (80 + 64 * Real.sqrt (2 * B)) / h + 10) ≤
        Ncard * ((256 * B + 90 + 64 * Real.sqrt (2 * B)) / h ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hNcard_pos.le
    have hterm1 : (80 + 64 * Real.sqrt (2 * B)) / h ≤
        (80 + 64 * Real.sqrt (2 * B)) / h ^ 2 := by
      rw [div_le_div_iff₀ hh (by positivity)]
      have hnon : 0 ≤ 80 + 64 * Real.sqrt (2 * B) := by positivity
      have hh2 : h ^ 2 ≤ h := by nlinarith [hh, hh1]
      nlinarith
    have hterm2 : (10 : ℝ) ≤ 10 / h ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hh, hh1]
    have heq : (256 * B + 90 + 64 * Real.sqrt (2 * B)) / h ^ 2 =
        256 * B / h ^ 2 + (80 + 64 * Real.sqrt (2 * B)) / h ^ 2 + 10 / h ^ 2 := by
      field_simp [show h ≠ 0 from hh.ne']
      ring
    rw [heq]
    linarith
  have hsum_bound3 :
      Ncard * ((256 * B + 90 + 64 * Real.sqrt (2 * B)) / h ^ 2) ≤
        Ncard * (CB B / h ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hNcard_pos.le
    have hCB : CB B = 256 * B + 90 + 64 * Real.sqrt (2 * B) + 1 := rfl
    rw [hCB]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact hsum_bound.trans (hsum_bound2.trans hsum_bound3)


private lemma goodBreakSet_wordWalk_of_shuffled {n : ℕ} (r : ℝ) (x : Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) (y : Fin n → ℝ)
    (hy : ∀ i, y i = ((x i : ℝ) - 1) / r) {h : ℝ} {B : Finset ℕ}
    (hBle : ∀ z ∈ B, z ≤ n)
    (hgood : GoodBreakSet (fun j => shuffledPrefix y π j) h B) :
    GoodBreakSet (fun j => (wordWalk (arrangedWord x π) j : ℝ) / r) h B := by
  intro a b ha hb hab hnone
  have hgood_ab := hgood ha hb hab hnone
  intro i j hi1 hi2 hj1 hj2
  have hi_le_n : i ≤ n := by have := hBle b hb; omega
  have hj_le_n : j ≤ n := by have := hBle b hb; omega
  change |(wordWalk (arrangedWord x π) i : ℝ) / r -
    (wordWalk (arrangedWord x π) j : ℝ) / r| ≤ 2 * h
  rw [wordWalk_arrangedWord_eq r x π hi_le_n, wordWalk_arrangedWord_eq r x π hj_le_n]
  have hfun : (fun i => ((x i : ℝ) - 1) / r) = y := funext fun i => (hy i).symm
  rw [hfun]
  exact hgood_ab i j hi1 hi2 hj1 hj2

private lemma uniformOn_perm_apply_finset {n : ℕ} (s : Finset (Equiv.Perm (Fin n))) :
    uniformOn (univ : Set (Equiv.Perm (Fin n))) (s : Set (Equiv.Perm (Fin n))) =
      (s.card : ENNReal) / (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) := by
  rw [uniformOn_univ, Measure.count_apply_finset' (s := s) (by trivial)]

private lemma uniformOn_gt_le {n : ℕ} (Q : Equiv.Perm (Fin n) → ℕ) {M C : ℝ}
    (hM : 0 < M) (_hC : 0 ≤ C)
    (hQ : ∑ p : Equiv.Perm (Fin n), (Q p : ℝ) ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * C) :
    uniformOn (univ : Set (Equiv.Perm (Fin n)))
        {p | M < (Q p : ℝ)} ≤ ENNReal.ofReal (C / M) := by
  classical
  let Ncard : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hNpos : 0 < Ncard := by
    dsimp [Ncard]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin n)⟩
  let B : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun p => M < (Q p : ℝ))
  have hset : {p : Equiv.Perm (Fin n) | M < (Q p : ℝ)} = (B : Set (Equiv.Perm (Fin n))) := by
    ext p
    simp [B]
  rw [hset, uniformOn_perm_apply_finset]
  have hcard : (B.card : ℝ) * M ≤ ∑ p : Equiv.Perm (Fin n), (Q p : ℝ) := by
    have h1 : (B.card : ℝ) * M = ∑ p ∈ B, M := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ p ∈ B, M ≤ ∑ p ∈ B, (Q p : ℝ) :=
      Finset.sum_le_sum fun p hp => le_of_lt (Finset.mem_filter.mp hp).2
    have h3 : ∑ p ∈ B, (Q p : ℝ) ≤ ∑ p : Equiv.Perm (Fin n), (Q p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        (fun _ _ _ => Nat.cast_nonneg _)
    linarith
  have hratio : (B.card : ℝ) / Ncard ≤ C / M := by
    rw [div_le_div_iff₀ hNpos hM]
    nlinarith
  have heq : (B.card : ENNReal) / (Fintype.card (Equiv.Perm (Fin n)) : ENNReal) =
      ENNReal.ofReal ((B.card : ℝ) / Ncard) := by
    rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal hratio

private lemma large_scale_cover {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (hr : 0 < r)
    (x : Fin n → ℕ) (hxsum : ∑ i, x i + 1 = n)
    (mval : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ)
    {h : ℝ} (hh : 0 < h) (hrh : 1 / r ≤ h) (π : Equiv.Perm (Fin n)) :
    let y : Fin n → ℝ := fun i => ((x i : ℝ) - 1) / r
    let a : Fin n → ℝ := fun i => y i + 1 / ((n : ℝ) * r)
    let N0 := n / 2
    ∃ q : ℕ, q ≤ crossCount n a N0 (h / 8) π + halfR n a N0 h π +
        crossCount n a N0 (h / 8) (revPerm π) + halfR n a N0 h (revPerm π) + 8 ∧
      OscCover (wordPath n r (rotatedWord mval (x, π))) h q := by
  classical
  let y : Fin n → ℝ := fun i => ((x i : ℝ) - 1) / r
  let c : ℝ := 1 / ((n : ℝ) * r)
  let a : Fin n → ℝ := fun i => y i + c
  let N0 := n / 2
  have hnpos : 0 < n := by omega
  have hnposR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hN0lt : N0 < n := by dsimp [N0]; exact half_lt_self hn
  have hN0odd : n ≤ 2 * N0 + 1 := by dsimp [N0]; exact le_two_mul_half_add_one n
  have hy_sum : ∑ i, y i = -1 / r := by
    dsimp [y]
    exact sum_rescaled_eq (r := r) x hxsum
  have hc_eq : (n : ℝ) * c = 1 / r := by
    dsimp [c]
    field_simp [hr.ne', hnposR.ne']
  have ha_sum : ∑ i, a i = 0 := by
    have h : ∑ i, a i = (∑ i, y i) + (n : ℝ) * c := by
      dsimp [a]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [h, hy_sum, hc_eq]
    ring
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hnc : (n : ℝ) * c ≤ h := by rw [hc_eq]; exact hrh
  have hSshift : ∀ i, i ≤ n → shuffledPrefix y π i =
      shuffledPrefix a π i - (i : ℝ) * c := by
    intro i hi
    have h := shuffledPrefix_add_const y c π hi
    have ha_eq : a = fun k => y k + c := rfl
    rw [ha_eq]
    linarith
  have hSn : shuffledPrefix y π n = -(n : ℝ) * c := by
    rw [rot_shuffledPrefix_eq_sum_fin le_rfl y π]
    have hsum : ∑ i : Fin n, y (π ⟨i.val, i.isLt⟩) = ∑ i, y i := by
      simpa using (Equiv.sum_comp π y)
    rw [hsum, hy_sum]
    have h1 : -1 / r = -(1 / r) := by ring
    rw [h1, ← hc_eq]
    ring
  have hgood_full_shuf : GoodBreakSet (fun j => shuffledPrefix y π j) h
      (fullBreakSet n a N0 h π) :=
    fullBreakSet_good_fwd hN0lt hN0odd a ha_sum hh π (S := fun j => shuffledPrefix y π j)
      hc0 hnc hSshift hSn
  have hfull_le : ∀ z ∈ fullBreakSet n a N0 h π, z ≤ n :=
    fun z hz => fullBreakSet_le n a N0 h π hN0lt hz
  have hgood_full_word : GoodBreakSet
      (fun j => (wordWalk (arrangedWord x π) j : ℝ) / r) h (fullBreakSet n a N0 h π) :=
    goodBreakSet_wordWalk_of_shuffled r x π y (fun i => rfl) hfull_le hgood_full_shuf
  have hgood_rot_shuf : GoodBreakSet
      (fun j => shuffledPrefix y (rotatePerm π (mval x π)) j) h
      (rotBreakSet n (fullBreakSet n a N0 h π) (mval x π)) :=
    rotBreakSet_good hnpos y π (mval x π) hh
      (fullBreakSet_zero_mem n a N0 h π) (fullBreakSet_top_mem n a N0 h π)
      hgood_full_shuf
  have hrot_le : ∀ z ∈ rotBreakSet n (fullBreakSet n a N0 h π) (mval x π), z ≤ n :=
    fun z hz => rotBreakSet_le hnpos _ _ hz
  have hgood_rot_word : GoodBreakSet
      (fun j => (wordWalk (rotatedWord mval (x, π)) j : ℝ) / r) h
      (rotBreakSet n (fullBreakSet n a N0 h π) (mval x π)) := by
    change GoodBreakSet (fun j => (wordWalk (arrangedWord x (rotatePerm π (mval x π))) j : ℝ) / r) h _
    exact goodBreakSet_wordWalk_of_shuffled r x (rotatePerm π (mval x π)) y (fun i => rfl)
      hrot_le hgood_rot_shuf
  have hcover : OscCover (wordPath n r (rotatedWord mval (x, π))) h
      ((rotBreakSet n (fullBreakSet n a N0 h π) (mval x π)).card - 1) :=
    oscCover_of_goodBreakSet hnpos r (rotatedWord mval (x, π))
      (rotBreakSet_zero_mem n (fullBreakSet n a N0 h π) (mval x π))
      (rotBreakSet_top_mem n (fullBreakSet n a N0 h π) (mval x π))
      hrot_le hgood_rot_word
  have hfullcard := fullBreakSet_card_le n a N0 hh π
  have hrotcard := rotBreakSet_card_le n (fullBreakSet n a N0 h π) (mval x π)
  have hq_le : (rotBreakSet n (fullBreakSet n a N0 h π) (mval x π)).card - 1 ≤
      crossCount n a N0 (h / 8) π + halfR n a N0 h π +
        crossCount n a N0 (h / 8) (revPerm π) + halfR n a N0 h (revPerm π) + 8 := by
    omega
  exact ⟨(rotBreakSet n (fullBreakSet n a N0 h π) (mval x π)).card - 1, hq_le, hcover⟩


private lemma OscCover.mono_threshold {b : ℝ} {g : D b ℝ} {r s : ℝ} {m : ℕ}
    (hrs : r ≤ s) (h : OscCover g r m) : OscCover g s m := by
  rcases h with ⟨τ, hτ, h0, hm, hosc⟩
  refine ⟨τ, hτ, h0, hm, ?_⟩
  intro i hi x y hx hy
  exact (hosc i hi x y hx hy).trans (by linarith)

private lemma sum_centered_sq_le {n : ℕ} (x : Fin n → ℕ) {r B : ℝ} (hr : 0 < r)
    (hn : 0 < n) (hxsum : ∑ i, x i + 1 = n)
    (hE : ∑ i, (((x i : ℝ) - 1) / r) ^ 2 ≤ B) :
    ∑ i, (((x i : ℝ) - 1) / r + 1 / ((n : ℝ) * r)) ^ 2 ≤ B := by
  let y : Fin n → ℝ := fun i => ((x i : ℝ) - 1) / r
  let c : ℝ := 1 / ((n : ℝ) * r)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hy_sum : ∑ i, y i = -1 / r := by
    dsimp [y]
    exact sum_rescaled_eq (r := r) x hxsum
  have hcalc : ∑ i, (y i + c) ^ 2 = (∑ i, y i ^ 2) - 1 / ((n : ℝ) * r ^ 2) := by
    calc
      ∑ i, (y i + c) ^ 2 = ∑ i, (y i ^ 2 + 2 * c * y i + c ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i, y i ^ 2) + 2 * c * (∑ i, y i) + (n : ℝ) * c ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∑ i, y i ^ 2) - 1 / ((n : ℝ) * r ^ 2) := by
        rw [hy_sum]
        dsimp [c]
        field_simp [hr.ne', hnpos.ne']
        ring
  have hnon : 0 ≤ 1 / ((n : ℝ) * r ^ 2) := by positivity
  calc
    ∑ i, (((x i : ℝ) - 1) / r + 1 / ((n : ℝ) * r)) ^ 2 = ∑ i, (y i + c) ^ 2 := rfl
    _ ≤ ∑ i, y i ^ 2 := by rw [hcalc]; linarith
    _ ≤ B := hE

private lemma card_neq_one_le {n : ℕ} (x : Fin n → ℕ) {r B t : ℝ} (hr : 0 < r)
    (hE : ∑ i, (((x i : ℝ) - 1) / r) ^ 2 ≤ B) (hrt : r ≤ t) :
    ((Finset.univ.filter (fun i : Fin n => x i ≠ 1)).card : ℝ) ≤ B * t ^ 2 := by
  classical
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) hE
  have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin n => x i ≠ 1),
      (1 : ℝ) ≤ r ^ 2 * (((x i : ℝ) - 1) / r) ^ 2 := by
    intro i hi
    have hne : x i ≠ 1 := (Finset.mem_filter.mp hi).2
    have hx_abs : (1 : ℝ) ≤ |(x i : ℝ) - 1| := by
      have hcases : x i = 0 ∨ 2 ≤ x i := by omega
      rcases hcases with h0 | h2
      · simp [h0]
      · have h2R : (2 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast h2
        have hpos : (0 : ℝ) ≤ (x i : ℝ) - 1 := by linarith
        rw [abs_of_nonneg hpos]
        linarith
    have hy_abs : 1 / r ≤ |((x i : ℝ) - 1) / r| := by
      rw [abs_div, abs_of_pos hr]
      exact div_le_div_of_nonneg_right hx_abs hr.le
    have hsq : (1 / r) ^ 2 ≤ (((x i : ℝ) - 1) / r) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hy_abs 2
      simpa [sq_abs] using h1
    calc
      (1 : ℝ) = r ^ 2 * (1 / r) ^ 2 := by field_simp [hr.ne']
      _ ≤ r ^ 2 * (((x i : ℝ) - 1) / r) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg r)
  calc
    ((Finset.univ.filter (fun i : Fin n => x i ≠ 1)).card : ℝ) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => x i ≠ 1), (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => x i ≠ 1),
        r ^ 2 * (((x i : ℝ) - 1) / r) ^ 2 := Finset.sum_le_sum hterm
    _ = r ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n => x i ≠ 1),
        (((x i : ℝ) - 1) / r) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ r ^ 2 * ∑ i, (((x i : ℝ) - 1) / r) ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)) (sq_nonneg r)
    _ ≤ r ^ 2 * B := mul_le_mul_of_nonneg_left hE (sq_nonneg r)
    _ ≤ B * t ^ 2 := by
      have hrt2 : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr.le hrt 2
      nlinarith

private lemma card_nonzero_rotatedWord {n : ℕ} (x : Fin n → ℕ)
    (mval : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) (p : Equiv.Perm (Fin n)) :
    ((Finset.range n).filter (fun i => rotatedWord mval (x, p) i ≠ 1)).card =
      (Finset.univ.filter (fun i : Fin n => x i ≠ 1)).card := by
  classical
  let q := rotatePerm p (mval x p)
  have hword : ∀ i : Fin n, rotatedWord mval (x, p) i.val = x (q i) := by
    intro i
    simp [rotatedWord, q, arrangedWord, i.isLt]
  refine Finset.card_bij
    (fun (i : ℕ) hi =>
      q ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
    ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hne : rotatedWord mval (x, p) i ≠ 1 := hi'.2
    have hval : rotatedWord mval (x, p) i = x (q ⟨i, Finset.mem_range.mp hi'.1⟩) := by
      simpa using hword ⟨i, Finset.mem_range.mp hi'.1⟩
    rwa [hval] at hne
  · intro a ha b hb hab
    have ha' : a < n := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' : b < n := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    exact congrArg Fin.val (q.injective hab)
  · intro y hy
    have hy' : x y ≠ 1 := (Finset.mem_filter.mp hy).2
    refine ⟨(q.symm y).val, ?_, ?_⟩
    · rw [Finset.mem_filter]
      have hlt : (q.symm y).val < n := (q.symm y).isLt
      refine ⟨Finset.mem_range.mpr hlt, ?_⟩
      have hval : rotatedWord mval (x, p) (q.symm y).val = x y := by
        rw [hword (q.symm y)]
        simp [q]
      rw [hval]
      exact hy'
    · apply Fin.ext
      have hq : q ⟨(q.symm y).val, (q.symm y).isLt⟩ = y := by
        simp
      exact congrArg Fin.val hq


private lemma row_bad_le {n : ℕ} (hn : 1 ≤ n) (r B A η : ℝ) (hr : 0 < r)
    (hB0 : 0 ≤ B) (hAB : B + 2 ≤ A) (hAη : 4 * CB B / η ≤ A) (hη : 0 < η)
    (x : Fin n → ℕ) (hxsum : ∑ i, x i + 1 = n)
    (hE : ∑ i, (((x i : ℝ) - 1) / r) ^ 2 ≤ B)
    (mval : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) :
    uniformOn (univ : Set (Equiv.Perm (Fin n)))
      {p | ¬ ∀ k : ℕ, ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
        OscCover (wordPath n r (rotatedWord mval (x, p))) ((2 : ℝ)⁻¹ ^ k) q} ≤
      ENNReal.ofReal (η / 2) := by
  classical
  have hnpos : 0 < n := by omega
  have hApos : 0 < A := by linarith
  have hCBnon : 0 ≤ CB B := CB_nonneg hB0
  let y : Fin n → ℝ := fun i => ((x i : ℝ) - 1) / r
  let a : Fin n → ℝ := fun i => y i + 1 / ((n : ℝ) * r)
  let N0 := n / 2
  have hnposR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hy_sum : ∑ i, y i = -1 / r := by
    dsimp [y]
    exact sum_rescaled_eq (r := r) x hxsum
  have hc_eq : (n : ℝ) * (1 / ((n : ℝ) * r)) = 1 / r := by
    field_simp [hr.ne', hnposR.ne']
  have ha_sum : ∑ i, a i = 0 := by
    have h : ∑ i, a i = (∑ i, y i) + (n : ℝ) * (1 / ((n : ℝ) * r)) := by
      dsimp [a]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [h, hy_sum, hc_eq]
    ring
  have haQ : ∑ i, a i ^ 2 ≤ B := by
    have := sum_centered_sq_le x hr hnpos hxsum hE
    simpa [a, y] using this
  let Q : ℕ → Equiv.Perm (Fin n) → ℕ := fun k p =>
    crossCount n a N0 ((2 : ℝ)⁻¹ ^ k / 8) p + halfR n a N0 ((2 : ℝ)⁻¹ ^ k) p +
      crossCount n a N0 ((2 : ℝ)⁻¹ ^ k / 8) (revPerm p) +
      halfR n a N0 ((2 : ℝ)⁻¹ ^ k) (revPerm p) + 8
  have hsmall_cover : ∀ k : ℕ, r ≤ (2 : ℝ) ^ k → ∀ p : Equiv.Perm (Fin n),
      ∃ q : ℕ, (q : ℝ) ≤ A * (8 : ℝ) ^ k ∧
        OscCover (wordPath n r (rotatedWord mval (x, p))) ((2 : ℝ)⁻¹ ^ k) q := by
    intro k hrt p
    let kword := rotatedWord mval (x, p)
    have hstep_card : ((Finset.range n).filter (fun i => kword i ≠ 1)).card =
        (Finset.univ.filter (fun i : Fin n => x i ≠ 1)).card :=
      card_nonzero_rotatedWord x mval p
    have hcard_real : (((Finset.range n).filter (fun i => kword i ≠ 1)).card : ℝ) ≤
        B * (4 : ℝ) ^ k := by
      have h := card_neq_one_le x hr hE hrt
      have h2 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [pow_two, ← mul_pow]
        norm_num
      have h' : ((Finset.univ.filter (fun i : Fin n => x i ≠ 1)).card : ℝ) ≤
          B * (4 : ℝ) ^ k := by simpa [h2] using h
      have hcast : (((Finset.range n).filter (fun i => kword i ≠ 1)).card : ℝ) =
          ((Finset.univ.filter (fun i : Fin n => x i ≠ 1)).card : ℝ) := by
        exact_mod_cast hstep_card
      exact hcast.le.trans h'
    obtain ⟨q, hqle, hcov0⟩ :=
      oscCover_wordPath_zero_of_sparse hnpos r kword le_rfl
    have hcov : OscCover (wordPath n r kword) ((2 : ℝ)⁻¹ ^ k) q :=
      OscCover.mono_threshold (by positivity) hcov0
    have hqreal : (q : ℝ) ≤ B * (4 : ℝ) ^ k + 2 := by
      have hqleR : (q : ℝ) ≤ (((Finset.range n).filter (fun i => kword i ≠ 1)).card : ℝ) + 2 := by
        exact_mod_cast hqle
      linarith
    have h8ge1 : (1 : ℝ) ≤ (8 : ℝ) ^ k := by
      exact one_le_pow₀ (by norm_num)
    have h4le8 : (4 : ℝ) ^ k ≤ (8 : ℝ) ^ k := by
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hB4 : B * (4 : ℝ) ^ k ≤ B * (8 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left h4le8 hB0
    have h2le : (2 : ℝ) ≤ 2 * (8 : ℝ) ^ k := by nlinarith
    have hAB8 : (B + 2) * (8 : ℝ) ^ k ≤ A * (8 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hAB (by positivity)
    have hqA : (q : ℝ) ≤ A * (8 : ℝ) ^ k := by nlinarith
    exact ⟨q, hqA, hcov⟩
  have hmeasure_k : ∀ k : ℕ,
      uniformOn (univ : Set (Equiv.Perm (Fin n)))
        {p | ¬ ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
          OscCover (wordPath n r (rotatedWord mval (x, p))) ((2 : ℝ)⁻¹ ^ k) q} ≤
        ENNReal.ofReal (CB B / (A * (2 : ℝ) ^ k)) := by
    intro k
    let h : ℝ := (2 : ℝ)⁻¹ ^ k
    have hh : 0 < h := by dsimp [h]; positivity
    have hh1 : h ≤ 1 := by
      dsimp [h]
      exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ ≤ 1)
    have h2sq : h ^ 2 = ((4 : ℝ) ^ k)⁻¹ := by
      dsimp [h]
      rw [pow_two, ← mul_pow]
      norm_num
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_pow]
    have hQbound : ∑ p : Equiv.Perm (Fin n), (Q k p : ℝ) ≤
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (CB B * (4 : ℝ) ^ k) := by
      have hsum := sum_Q_le hn a ha_sum hB0 haQ hh hh1
      have heq : CB B / h ^ 2 = CB B * (4 : ℝ) ^ k := by
        rw [h2sq]
        field_simp [show (4 : ℝ) ^ k ≠ 0 by positivity]
      rw [heq] at hsum
      simpa only [Q, N0, h] using hsum
    by_cases hlt : (2 : ℝ) ^ k < r
    · have hrh : 1 / r ≤ h := by
        have hpowpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hh_eq : h = 1 / (2 : ℝ) ^ k := by
          dsimp [h]
          rw [one_div, inv_pow]
        rw [hh_eq]
        exact one_div_le_one_div_of_le hpowpos hlt.le
      have hsubset : {p : Equiv.Perm (Fin n) | ¬ ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
          OscCover (wordPath n r (rotatedWord mval (x, p))) ((2 : ℝ)⁻¹ ^ k) q} ⊆
          {p : Equiv.Perm (Fin n) | A * (8 : ℝ) ^ k < (Q k p : ℝ)} := by
        intro p hp
        by_contra hnot
        have hQle : (Q k p : ℝ) ≤ A * (8 : ℝ) ^ k := le_of_not_gt hnot
        obtain ⟨q, hq, hcov⟩ :=
          large_scale_cover hn r hr x hxsum mval hh hrh p
        have hqQ : q ≤ Q k p := by
          simpa only [Q, N0, h, a, y] using hq
        have hqR : (q : ℝ) ≤ (Q k p : ℝ) := by exact_mod_cast hqQ
        exact hp ⟨q, hqR.trans hQle, hcov⟩
      have hMpos : 0 < A * (8 : ℝ) ^ k := by positivity
      have hgt := uniformOn_gt_le (Q k) (M := A * (8 : ℝ) ^ k)
        (C := CB B * (4 : ℝ) ^ k) hMpos
        (mul_nonneg hCBnon (by positivity)) hQbound
      have hratio : (CB B * (4 : ℝ) ^ k) / (A * (8 : ℝ) ^ k) =
          CB B / (A * (2 : ℝ) ^ k) := by
        have h8eq : (8 : ℝ) ^ k = (2 : ℝ) ^ k * (4 : ℝ) ^ k := by
          rw [← mul_pow]
          norm_num
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
        rw [h8eq]
        field_simp [hApos.ne', h2pos.ne', h4pos.ne']
      calc
        uniformOn (univ : Set (Equiv.Perm (Fin n)))
            {p | ¬ ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
              OscCover (wordPath n r (rotatedWord mval (x, p))) ((2 : ℝ)⁻¹ ^ k) q}
            ≤ uniformOn (univ : Set (Equiv.Perm (Fin n)))
              {p | A * (8 : ℝ) ^ k < (Q k p : ℝ)} := measure_mono hsubset
        _ ≤ ENNReal.ofReal ((CB B * (4 : ℝ) ^ k) / (A * (8 : ℝ) ^ k)) := hgt
        _ = ENNReal.ofReal (CB B / (A * (2 : ℝ) ^ k)) := by rw [hratio]
    · have hrt : r ≤ (2 : ℝ) ^ k := le_of_not_gt hlt
      have hempty : {p : Equiv.Perm (Fin n) | ¬ ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
          OscCover (wordPath n r (rotatedWord mval (x, p))) ((2 : ℝ)⁻¹ ^ k) q} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact hp (hsmall_cover k hrt p)
      rw [hempty, measure_empty]
      exact zero_le
  let K : ℕ := Nat.ceil r + 1
  have hKge : r ≤ (2 : ℝ) ^ K := by
    have hceil : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
    have hKcast : (K : ℝ) = (Nat.ceil r : ℝ) + 1 := by
      dsimp [K]; push_cast; ring
    have hpow_ge : (K : ℝ) ≤ (2 : ℝ) ^ K := by
      have hnat : K ≤ 2 ^ K := by
        have := two_pow_ge_succ K
        omega
      exact_mod_cast hnat
    linarith
  let BadRow : Set (Equiv.Perm (Fin n)) :=
    {p | ¬ ∀ k : ℕ, ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
      OscCover (wordPath n r (rotatedWord mval (x, p))) ((2 : ℝ)⁻¹ ^ k) q}
  have hBad_subset : BadRow ⊆ ⋃ k ∈ Finset.range K,
      {p : Equiv.Perm (Fin n) | ¬ ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
        OscCover (wordPath n r (rotatedWord mval (x, p))) ((2 : ℝ)⁻¹ ^ k) q} := by
    intro p hp
    have hex : ∃ k : ℕ, ¬ ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
        OscCover (wordPath n r (rotatedWord mval (x, p))) ((2 : ℝ)⁻¹ ^ k) q := by
      by_contra hnot
      have hall : ∀ k : ℕ, ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
          OscCover (wordPath n r (rotatedWord mval (x, p))) ((2 : ℝ)⁻¹ ^ k) q := by
        intro k
        by_contra hk
        exact hnot ⟨k, hk⟩
      exact hp hall
    obtain ⟨k, hk⟩ := hex
    have hkK : k < K := by
      by_contra hge
      have hKk : K ≤ k := le_of_not_gt hge
      have hpow_le : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hKk
      have hrt : r ≤ (2 : ℝ) ^ k := hKge.trans hpow_le
      exact hk (hsmall_cover k hrt p)
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    exact Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hkK, hk⟩
  calc
    uniformOn (univ : Set (Equiv.Perm (Fin n))) BadRow
        ≤ uniformOn (univ : Set (Equiv.Perm (Fin n)))
          (⋃ k ∈ Finset.range K,
            {p : Equiv.Perm (Fin n) | ¬ ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
              OscCover (wordPath n r (rotatedWord mval (x, p))) ((2 : ℝ)⁻¹ ^ k) q}) :=
          measure_mono hBad_subset
    _ ≤ ∑ k ∈ Finset.range K,
          uniformOn (univ : Set (Equiv.Perm (Fin n)))
            {p : Equiv.Perm (Fin n) | ¬ ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
              OscCover (wordPath n r (rotatedWord mval (x, p))) ((2 : ℝ)⁻¹ ^ k) q} := by
          exact measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (CB B / (A * (2 : ℝ) ^ k)) :=
          Finset.sum_le_sum fun k _ => hmeasure_k k
    _ = ENNReal.ofReal (∑ k ∈ Finset.range K, CB B / (A * (2 : ℝ) ^ k)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro k _
          positivity
    _ ≤ ENNReal.ofReal (2 * CB B / A) := by
          apply ENNReal.ofReal_le_ofReal
          have hterm : ∀ k : ℕ, CB B / (A * (2 : ℝ) ^ k) =
              (CB B / A) * ((1 / 2 : ℝ) ^ k) := by
            intro k
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            have hpow : ((1 / 2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ k := by
              rw [div_pow]; norm_num
            rw [hpow]
            field_simp [hApos.ne', h2pos.ne']
          calc
            ∑ k ∈ Finset.range K, CB B / (A * (2 : ℝ) ^ k) =
                (CB B / A) * ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ k) := by
                  simp_rw [hterm, ← Finset.mul_sum]
            _ ≤ (CB B / A) * 2 :=
                  mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two K) (by positivity)
            _ = 2 * CB B / A := by ring
    _ ≤ ENNReal.ofReal (η / 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hle : 2 * CB B / A ≤ η / 2 := by
            rw [div_le_iff₀ hApos]
            have hmul := mul_le_mul_of_nonneg_left hAη hη.le
            have hleft : η * (4 * CB B / η) = 4 * CB B := by
              field_simp [hη.ne']
            nlinarith [hmul, hCBnon, hη]
          exact hle

variable {N : ℕ → ℕ} {r : ℕ → ℝ} {ν : ∀ j, Measure (Fin (N j) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)]

private lemma arrangedLaw_apply_lintegral {n : ℕ} (ν : Measure (Fin n → ℕ))
    (S : Set ((Fin n → ℕ) × Equiv.Perm (Fin n))) :
    arrangedLaw ν S = ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n)))
      (Prod.mk x ⁻¹' S) ∂ν := by
  rw [arrangedLaw, Measure.prod_apply (MeasurableSet.of_discrete)]

/-- If the rescaled paths of uniformly arranged words are bounded in probability, then with probability close
to one the path of the word read from an arbitrary position has, for all `k` simultaneously, at most `A 8^k`
pieces on which it oscillates by at most `2 · 2⁻ᵏ`. -/
theorem exists_eventually_measure_not_oscCover_le (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | ¬ ∀ k : ℕ, ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
        OscCover (wordPath (N j) (r j) (rotatedWord (m j) ω)) ((2 : ℝ)⁻¹ ^ k) q} ≤ ENNReal.ofReal η := by
  classical
  obtain ⟨c, hcpos, henergy⟩ := exists_le_measure_permutedPath_energy
  obtain ⟨AE0, hAE0⟩ := hbdd (c * η / 2) (by positivity)
  let AE : ℝ := max AE0 1
  have hAEpos : 0 < AE := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let B : ℝ := 32 * AE ^ 2
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hsupAE : ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | ∃ u : I, AE < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal (c * η / 2) := by
    filter_upwards [hAE0] with j hj
    refine le_trans ?_ hj
    apply measure_mono
    rintro ω ⟨u, hu⟩
    exact ⟨u, lt_of_le_of_lt (le_max_left AE0 1) hu⟩
  have hR : ∀ᶠ j in atTop, (max (1 / (2 * AE)) 1 : ℝ) ≤ r j :=
    hr.eventually (eventually_ge_atTop _)
  have hEnergy : ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | B < ∑ i : Fin (N j), (((ω.1 i : ℝ) - 1) / r j) ^ 2} ≤
      ENNReal.ofReal (η / 2) := by
    filter_upwards [hR, hsupAE] with j hRj hsupj
    have hr1 : 1 ≤ r j := le_trans (le_max_right (1 / (2 * AE)) 1) hRj
    have hrpos : 0 < r j := by linarith
    have hr_mean : 1 / (2 * r j) ≤ AE := by
      have hle : 1 / (2 * AE) ≤ r j :=
        le_trans (le_max_left (1 / (2 * AE)) 1) hRj
      have h2AE : 0 < 2 * AE := by positivity
      have hmul := mul_le_mul_of_nonneg_left hle h2AE.le
      have hcancel : (2 * AE) * (1 / (2 * AE)) = 1 := by field_simp [hAEpos.ne']
      rw [hcancel] at hmul
      rw [div_le_iff₀ (by positivity : 0 < 2 * r j)]
      nlinarith [hmul, hrpos]
    have h := arrangedLaw_energy_cancel (ν j) (c := c) (η := η) (r := r j) (A := AE)
      hcpos henergy hrpos hAEpos hr_mean (hsum j) hsupj
    simpa [B] using h
  let A : ℝ := max (B + 2) (4 * CB B / η)
  have hAB : B + 2 ≤ A := le_max_left _ _
  have hAη : 4 * CB B / η ≤ A := le_max_right _ _
  have hApos : 0 < A := by linarith
  refine ⟨A, ?_⟩
  have hRow : ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | ¬ B < ∑ i : Fin (N j), (((ω.1 i : ℝ) - 1) / r j) ^ 2 ∧
        ¬ ∀ k : ℕ, ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
          OscCover (wordPath (N j) (r j) (rotatedWord (m j) ω)) ((2 : ℝ)⁻¹ ^ k) q} ≤
      ENNReal.ofReal (η / 2) := by
    filter_upwards [hr.eventually (eventually_ge_atTop 1)] with j hr1
    have hrpos : 0 < r j := by linarith
    let S : Set ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) :=
      {ω | ¬ B < ∑ i : Fin (N j), (((ω.1 i : ℝ) - 1) / r j) ^ 2 ∧
        ¬ ∀ k : ℕ, ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
          OscCover (wordPath (N j) (r j) (rotatedWord (m j) ω)) ((2 : ℝ)⁻¹ ^ k) q}
    rw [arrangedLaw_apply_lintegral]
    calc
      ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin (N j))))
          (Prod.mk x ⁻¹' S) ∂ν j
          ≤ ∫⁻ _x : Fin (N j) → ℕ, ENNReal.ofReal (η / 2) ∂ν j := by
            apply lintegral_mono_ae
            filter_upwards [hsum j] with x hx
            by_cases hE : B < ∑ i : Fin (N j), (((x i : ℝ) - 1) / r j) ^ 2
            · have hpre : Prod.mk x ⁻¹' S = ∅ := by
                ext p
                simp [S, hE]
              rw [hpre, measure_empty]
              exact zero_le
            · have hEle : ∑ i : Fin (N j), (((x i : ℝ) - 1) / r j) ^ 2 ≤ B :=
                le_of_not_gt hE
              have hNge1 : 1 ≤ N j := by
                have : 0 ≤ ∑ i : Fin (N j), x i := Nat.zero_le _
                omega
              have hpre : Prod.mk x ⁻¹' S =
                  {p : Equiv.Perm (Fin (N j)) | ¬ ∀ k : ℕ, ∃ q : ℕ,
                    (q : ℝ) ≤ A * 8 ^ k ∧
                    OscCover (wordPath (N j) (r j) (rotatedWord (m j) (x, p)))
                      ((2 : ℝ)⁻¹ ^ k) q} := by
                ext p
                constructor
                · intro hp
                  exact hp.2
                · intro hp
                  exact ⟨hE, hp⟩
              rw [hpre]
              exact row_bad_le hNge1 (r j) B A η hrpos hB0 hAB hAη hη x hx hEle (m j)
      _ = ENNReal.ofReal (η / 2) := by simp
  have hBad : ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | ¬ ∀ k : ℕ, ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
        OscCover (wordPath (N j) (r j) (rotatedWord (m j) ω)) ((2 : ℝ)⁻¹ ^ k) q} ≤
      ENNReal.ofReal η := by
    filter_upwards [hEnergy, hRow] with j hjE hjR
    let E : Set ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) :=
      {ω | B < ∑ i : Fin (N j), (((ω.1 i : ℝ) - 1) / r j) ^ 2}
    let S : Set ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) :=
      {ω | ¬ B < ∑ i : Fin (N j), (((ω.1 i : ℝ) - 1) / r j) ^ 2 ∧
        ¬ ∀ k : ℕ, ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
          OscCover (wordPath (N j) (r j) (rotatedWord (m j) ω)) ((2 : ℝ)⁻¹ ^ k) q}
    let Bad : Set ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) :=
      {ω | ¬ ∀ k : ℕ, ∃ q : ℕ, (q : ℝ) ≤ A * 8 ^ k ∧
        OscCover (wordPath (N j) (r j) (rotatedWord (m j) ω)) ((2 : ℝ)⁻¹ ^ k) q}
    have hsub : Bad ⊆ E ∪ S := by
      intro ω hω
      by_cases hE : B < ∑ i : Fin (N j), (((ω.1 i : ℝ) - 1) / r j) ^ 2
      · exact Or.inl hE
      · exact Or.inr ⟨hE, hω⟩
    calc
      arrangedLaw (ν j) Bad ≤ arrangedLaw (ν j) (E ∪ S) := measure_mono hsub
      _ ≤ arrangedLaw (ν j) E + arrangedLaw (ν j) S := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hjE hjR
      _ = ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
  exact hBad

end LevyMaps
