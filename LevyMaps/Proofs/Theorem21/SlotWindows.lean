module

public import LevyMaps.Proofs.Theorem21.RecordSlots
public import LevyMaps.Proofs.Levy.PermutedPath

/-!
# Sums of slot errors in a sampling without replacement
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
  BGW.Skorokhod.ExchangeableBlockBridge
open scoped NNReal ENNReal Classical

private lemma shuffledPrefix_eq_sum_fin {m k : ℕ} (hk : k ≤ m) (x : Fin m → ℝ)
    (p : Equiv.Perm (Fin m)) :
    shuffledPrefix x p k = ∑ a : Fin k, x (p ⟨a.val, a.isLt.trans_le hk⟩) := by
  classical
  unfold shuffledPrefix
  symm
  refine Finset.sum_bij (fun a _ => (⟨a.val, a.isLt.trans_le hk⟩ : Fin m))
    (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun i hi => ?_) (fun a _ => rfl)
  refine ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, ?_⟩
  exact Fin.ext rfl

private abbrev positions {n : ℕ} (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < j

private theorem card_positions {n j : ℕ} (hj : j < n) :
    (positions (n := n) j).card = j := by
  rw [show positions j = Finset.Iio (⟨j, hj⟩ : Fin n) by ext i; simp [positions]; rfl]
  exact Fin.card_Iio _

private abbrev PermFinShuffle (n : ℕ) := Equiv.Perm (Fin n)

private def swapPositions {n : ℕ} (i l : Fin n) : Equiv.Perm (PermFinShuffle n) where
  toFun π := (Equiv.swap i l).trans π
  invFun π := (Equiv.swap i l).trans π
  left_inv π := by ext u; simp
  right_inv π := by ext u; simp

private theorem sum_ratio {α : Type*} (s t : Finset α) (ht : t ⊆ s) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ l ∈ s, f i = f l) :
    (s.card : ℝ) * ∑ i ∈ t, f i = (t.card : ℝ) * ∑ i ∈ s, f i := by
  by_cases hs : s.Nonempty
  · obtain ⟨u, hu⟩ := hs
    rw [Finset.sum_congr rfl (fun i hi => hf i (ht hi) u hu),
      Finset.sum_congr rfl (fun i hi => hf i hi u hu)]
    simp [mul_left_comm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at ht ⊢
    simp [Finset.subset_empty.mp ht]

private theorem sum_class_prefix {n j m : ℕ} (hj : j ≤ m) (hm : m < n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) (C : Finset (PermFinShuffle n))
    (hC : ∀ i l : Fin n, j ≤ i.val → j ≤ l.val →
      ∀ π, π ∈ C ↔ swapPositions i l π ∈ C) :
    ((n : ℝ) - j) * ∑ π ∈ C, shuffledPrefix a π m =
      ((n : ℝ) - m) * ∑ π ∈ C, shuffledPrefix a π j := by
  classical
  let f (i : Fin n) := ∑ π ∈ C, a (π i)
  have heq (i l : Fin n) (hi : j ≤ i.val) (hl : j ≤ l.val) : f i = f l := by
    apply Finset.sum_bijective _ (swapPositions i l).bijective (hC i l hi hl)
    intro π _
    simp [swapPositions]
  have hsum (k : ℕ) : ∑ i ∈ (positions k)ᶜ, f i = -∑ π ∈ C, shuffledPrefix a π k := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro π _
    have hz := (Equiv.sum_comp π a).trans ha
    have h := Finset.sum_add_sum_compl (positions k) (fun i => a (π i))
    change _ = -(∑ i ∈ positions k, a (π i))
    linarith only [h, hz]
  have hc (k : ℕ) (hk : k < n) :
      (((positions (n := n) k)ᶜ.card : ℕ) : ℝ) = n - (k : ℝ) := by
    rw [Finset.card_compl, Fintype.card_fin, card_positions hk, Nat.cast_sub hk.le]
  have h := sum_ratio (positions (n := n) j)ᶜ (positions m)ᶜ (by
    intro i hi
    simp [positions] at hi ⊢
    omega) f (by simpa [positions] using fun i hi l hl => heq i l hi hl)
  rw [hc j (hj.trans_lt hm), hc m hm, hsum, hsum] at h
  linarith only [h]

private theorem terminal_second_moment {n m : ℕ} (hm : m < n) (a : Fin n → ℝ)
    (ha : ∑ i, a i = 0) :
    (n : ℝ) * (n - 1 : ℝ) * ∑ π : PermFinShuffle n, shuffledPrefix a π m ^ 2 =
      (m : ℝ) * (n - m : ℝ) * (Fintype.card (PermFinShuffle n) : ℝ) * ∑ i, a i ^ 2 := by
  classical
  let A := positions (n := n) m
  let d (i : Fin n) := ∑ π : PermFinShuffle n, a (π i) ^ 2
  let c (i l : Fin n) := ∑ π : PermFinShuffle n, a (π i) * a (π l)
  have dconst (i l : Fin n) : d i = d l := by
    apply Fintype.sum_equiv (swapPositions i l)
    intro π
    simp [swapPositions]
  have diag (i : Fin n) :
      (n : ℝ) * d i = (Fintype.card (PermFinShuffle n) : ℝ) * ∑ u, a u ^ 2 := by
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
      apply Fintype.sum_equiv (swapPositions l u)
      intro π
      simp [swapPositions, Equiv.swap_apply_of_ne_of_ne hli.symm hui.symm]
    have hsub : A.erase i ⊆ U := Finset.erase_subset_erase _ (Finset.subset_univ _)
    have h := sum_ratio U (A.erase i) hsub (c i) hconst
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
    have hc : A.card = m := card_positions hm
    have hmpos := Finset.card_pos.mpr ⟨i, hi⟩
    simp only [U, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Finset.card_erase_of_mem hi, hc] at h
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ m)] at h
    change (∑ l ∈ U, c i l) + d i = 0 at hU
    simp only [Nat.cast_one] at h
    rw [show ∑ l ∈ U, c i l = -d i by linarith only [hU],
      show ∑ l ∈ A.erase i, c i l = (∑ l ∈ A, c i l) - d i by linarith only [hA]] at h
    linarith only [h]
  have hexpand : (∑ π : PermFinShuffle n, shuffledPrefix a π m ^ 2) =
      ∑ i ∈ A, ∑ l ∈ A, c i l := by
    change (∑ π : PermFinShuffle n, (∑ i ∈ A, a (π i)) ^ 2) = _
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [c, mul_comm]
  rw [hexpand, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_congr rfl row, Finset.mul_sum]
  calc
    _ = ∑ _i ∈ A, ((n : ℝ) - m) * ((Fintype.card (PermFinShuffle n) : ℝ) * ∑ u, a u ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_left_comm, diag]
    _ = _ := by simp [A, card_positions hm]; ring

private theorem prefix_eq_of_agree {n j : ℕ} {a : Fin n → ℝ} {π τ : PermFinShuffle n}
    (h : ∀ i : Fin n, i.val < j → π i = τ i) {k : ℕ} (hk : k ≤ j) :
    shuffledPrefix a π k = shuffledPrefix a τ k := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk)]

private theorem first_crossing_energy {n m : ℕ} (hm : m < n) (a : Fin n → ℝ)
    (ha : ∑ i, a i = 0) {r : ℝ} (hr : 0 < r) :
    (((n : ℝ) - m) * r) ^ 2 * ((badPrefixes a r m).card : ℝ) ≤
      (n : ℝ) ^ 2 * ∑ π : PermFinShuffle n, shuffledPrefix a π m ^ 2 := by
  classical
  let B := badPrefixes a r m
  let hit (π : PermFinShuffle n) (j : ℕ) := r ≤ |shuffledPrefix a π j| ∨ j = m + 1
  have hex (π : PermFinShuffle n) : ∃ j, hit π j := ⟨m + 1, Or.inr rfl⟩
  let first (π : PermFinShuffle n) := Nat.find (hex π)
  let word (π : PermFinShuffle n) (j : ℕ) (i : Fin n) := if i.val < j then some (π i) else none
  let key (π : PermFinShuffle n) := (first π, word π (first π))
  let C (v : ℕ × (Fin n → Option (Fin n))) := B.filter fun π => key π = v
  have crossing (π : PermFinShuffle n) (hπ : π ∈ B) :
      first π ≤ m ∧ r ≤ |shuffledPrefix a π (first π)| := by
    obtain ⟨u, hu, hv⟩ := (Finset.mem_filter.mp hπ).2
    have hle : first π ≤ u.val := Nat.find_min' _ (Or.inl hv : hit π u.val)
    refine ⟨hle.trans hu, ?_⟩
    exact (Nat.find_spec (hex π)).resolve_right (by dsimp only [first] at *; omega)
  have agree (π τ : PermFinShuffle n) (hk : key τ = key π) :
      ∀ i : Fin n, i.val < first π → τ i = π i := by
    intro i hi
    have ht : first τ = first π := congrArg Prod.fst hk
    have hw := congrFun (congrArg Prod.snd hk) i
    simpa [key, word, ht, hi] using hw
  have stable (π τ : PermFinShuffle n) (hπ : π ∈ B)
      (h : ∀ i : Fin n, i.val < first π → π i = τ i) :
      τ ∈ B ∧ key τ = key π := by
    obtain ⟨hm', hc⟩ := crossing π hπ
    have hhit (j : ℕ) (hj : j ≤ first π) : hit π j ↔ hit τ j := by
      simp only [hit, prefix_eq_of_agree (a := a) h hj]
    have ht : first τ ≤ first π :=
      Nat.find_min' _ ((hhit _ le_rfl).mp (Nat.find_spec _))
    have he : first τ = first π := le_antisymm ht
      (Nat.find_min' _ ((hhit _ ht).mpr (Nat.find_spec _)))
    refine ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨first π, by omega⟩, hm', ?_⟩, ?_⟩
    · simpa only [← prefix_eq_of_agree (a := a) h le_rfl] using hc
    · apply Prod.ext he
      funext i
      by_cases hi : i.val < first π <;> simp [key, word, he, hi, h]
  let W := (((n : ℝ) - m) * r) ^ 2
  have hclass (π : PermFinShuffle n) (hπ : π ∈ B) :
      W * ((C (key π)).card : ℝ) ≤
        (n : ℝ) ^ 2 * ∑ τ ∈ C (key π), shuffledPrefix a τ m ^ 2 := by
    let j := first π
    let F := C (key π)
    obtain ⟨hj, hhit⟩ := crossing π hπ
    have hmem : π ∈ F := Finset.mem_filter.mpr ⟨hπ, rfl⟩
    have hswap (i l : Fin n) (hi : j ≤ i.val) (hl : j ≤ l.val) (τ : PermFinShuffle n) :
        τ ∈ F → swapPositions i l τ ∈ F := by
      intro ht
      obtain ⟨hB, hk⟩ := Finset.mem_filter.mp ht
      have hfirst : first τ = j := congrArg Prod.fst hk
      have hs := stable τ (swapPositions i l τ) hB (by
        intro u hu
        rw [hfirst] at hu
        have hui : u ≠ i := fun e => (Nat.not_lt_of_ge hi) (e ▸ hu)
        have hul : u ≠ l := fun e => (Nat.not_lt_of_ge hl) (e ▸ hu)
        simp [swapPositions, Equiv.swap_apply_of_ne_of_ne hui hul])
      exact Finset.mem_filter.mpr ⟨hs.1, hs.2.trans hk⟩
    have hmean := sum_class_prefix hj hm a ha F (fun i l hi hl τ =>
      ⟨hswap i l hi hl τ, fun ht => by
        have h' := hswap i l hi hl _ ht
        exact (swapPositions i l).left_inv τ ▸ h'⟩)
    have hval (τ : PermFinShuffle n) (hτ : τ ∈ F) :
        shuffledPrefix a τ j = shuffledPrefix a π j :=
      prefix_eq_of_agree (agree π τ (Finset.mem_filter.mp hτ).2) le_rfl
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul] at hmean
    let avg := ((n : ℝ) - m) * shuffledPrefix a π j / ((n : ℝ) - j)
    have hm' : (m : ℝ) < n := by exact_mod_cast hm
    have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
    have hden : 0 < (n : ℝ) - j := by linarith
    have havg : (∑ τ ∈ F, shuffledPrefix a τ m) = (F.card : ℝ) * avg := by
      dsimp only [avg]
      rw [← mul_div_assoc, eq_div_iff hden.ne']
      linarith only [hmean]
    have hlow : ((n : ℝ) - m) * r ≤ n * |avg| := by
      have hpos := sub_nonneg.mpr hm'.le
      dsimp only [avg]
      rw [abs_div, abs_mul, abs_of_nonneg hpos, abs_of_pos hden, ← mul_div_assoc,
        le_div_iff₀ hden]
      have h₁ := mul_le_mul_of_nonneg_left hhit hpos
      have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have h₃ := mul_nonneg (mul_nonneg hpos hr.le) (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      linarith only [h₂, h₃]
    have hsquare := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hm'.le) hr.le) hlow 2
    rw [mul_pow (n : ℝ), sq_abs] at hsquare
    have hCS := sq_sum_le_card_mul_sum_sq (s := F) (f := fun τ => shuffledPrefix a τ m)
    rw [havg, mul_pow] at hCS
    have hcount : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨π, hmem⟩)
    have hjensen : (F.card : ℝ) * avg ^ 2 ≤ ∑ τ ∈ F, shuffledPrefix a τ m ^ 2 := by
      apply (mul_le_mul_iff_right₀ hcount).mp
      linarith only [hCS]
    calc
      _ ≤ ((n : ℝ) ^ 2 * avg ^ 2) * F.card := mul_le_mul_of_nonneg_right hsquare hcount.le
      _ = (n : ℝ) ^ 2 * (F.card * avg ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hjensen (sq_nonneg _)
  have hmaps (π : PermFinShuffle n) (hπ : π ∈ B) : key π ∈ B.image key :=
    Finset.mem_image_of_mem key hπ
  have hc := Finset.card_eq_sum_card_fiberwise hmaps
  have hs := Finset.sum_fiberwise_of_maps_to hmaps (fun π => shuffledPrefix a π m ^ 2)
  change W * (B.card : ℝ) ≤ _
  calc
    _ = ∑ v ∈ B.image key, W * ((C v).card : ℝ) := by
      rw [← Finset.mul_sum, hc]
      push_cast
      rfl
    _ ≤ ∑ v ∈ B.image key, (n : ℝ) ^ 2 * ∑ τ ∈ C v, shuffledPrefix a τ m ^ 2 := by
      apply Finset.sum_le_sum
      rintro v hv
      obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hv
      exact hclass π hπ
    _ = (n : ℝ) ^ 2 * ∑ π ∈ B, shuffledPrefix a π m ^ 2 := by
      rw [← Finset.mul_sum, ← hs]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun π _ _ => sq_nonneg _)) (sq_nonneg _)


private lemma badPrefixes_zero_eq_empty {n : ℕ} {a : Fin n → ℝ} {r : ℝ} (hr : 0 < r) :
    badPrefixes a r 0 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro π hπ
  obtain ⟨j, hj, hc⟩ := (Finset.mem_filter.mp hπ).2
  have hj0 : j.val = 0 := Nat.eq_zero_of_le_zero hj
  have hz : shuffledPrefix a π j.val = 0 := by
    rw [hj0]
    simp [shuffledPrefix]
  rw [hz, abs_zero] at hc
  exact hr.not_ge hc

private lemma shuffledPrefix_cutoff_bound {n j : ℕ} (hj : j ≤ n / 2)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * ((badPrefixes a r j).card : ℝ) ≤
      4 * (j : ℝ) / (n : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i, a i ^ 2 := by
  classical
  by_cases hn : n < 2
  · have hj0 : j = 0 := by omega
    subst j
    rw [badPrefixes_zero_eq_empty hr]
    simp
  have hn2 : 2 ≤ n := by omega
  by_cases hj0 : j = 0
  · subst j
    rw [badPrefixes_zero_eq_empty hr]
    simp
  have hjn : j < n := by omega
  have hE := first_crossing_energy hjn a ha hr
  have hV := terminal_second_moment hjn a ha
  let N : ℝ := Fintype.card (Equiv.Perm (Fin n))
  let Q : ℝ := ∑ i, a i ^ 2
  let C : ℝ := ((badPrefixes a r j).card : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnj : (0 : ℝ) < (n : ℝ) - (j : ℝ) := by
    have : (j : ℝ) < n := by exact_mod_cast hjn
    linarith
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (a i)
  have hV' : (n : ℝ) * ((n : ℝ) - 1) * (∑ π : Equiv.Perm (Fin n), shuffledPrefix a π j ^ 2) =
      (j : ℝ) * ((n : ℝ) - (j : ℝ)) * N * Q := by
    simpa [N, Q] using hV
  have hstep : (n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) - (j : ℝ)) * r) ^ 2 * C
      ≤ (n : ℝ) ^ 2 * ((j : ℝ) * ((n : ℝ) - (j : ℝ)) * N * Q) := by
    calc
      _ ≤ (n : ℝ) * ((n : ℝ) - 1) * (n : ℝ) ^ 2 *
            (∑ π : Equiv.Perm (Fin n), shuffledPrefix a π j ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hE
          (by positivity : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1))
        simpa [C, mul_assoc] using hmul
      _ = (n : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1) *
            (∑ π : Equiv.Perm (Fin n), shuffledPrefix a π j ^ 2)) := by ring
      _ = (n : ℝ) ^ 2 * ((j : ℝ) * ((n : ℝ) - (j : ℝ)) * N * Q) := by rw [hV']
  have hA : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ)) * (r ^ 2 * C) ≤
      (n : ℝ) ^ 2 * (j : ℝ) * N * Q := by
    have htmp : ((n : ℝ) - (j : ℝ)) *
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ)) * (r ^ 2 * C)) ≤
        ((n : ℝ) - (j : ℝ)) * ((n : ℝ) ^ 2 * (j : ℝ) * N * Q) := by
      calc
        _ = (n : ℝ) * ((n : ℝ) - 1) * (((n : ℝ) - (j : ℝ)) * r) ^ 2 * C := by ring
        _ ≤ (n : ℝ) ^ 2 * ((j : ℝ) * ((n : ℝ) - (j : ℝ)) * N * Q) := hstep
        _ = _ := by ring
    exact le_of_mul_le_mul_left htmp hnj
  have hfac : (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ)) := by
    have hjR : (j : ℝ) ≤ (n : ℝ) / 2 := by
      have h2j : 2 * j ≤ n := by omega
      have h2jR : (2 : ℝ) * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2j
      linarith
    have hnj2 : (n : ℝ) / 2 ≤ (n : ℝ) - (j : ℝ) := by linarith
    have h1 : 4 * ((n : ℝ) - 1) * ((n : ℝ) / 2) ≤
        4 * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ)) :=
      mul_le_mul_of_nonneg_left hnj2 (by positivity)
    have h2 : 2 * (n : ℝ) * ((n : ℝ) - 1) = 4 * ((n : ℝ) - 1) * ((n : ℝ) / 2) := by ring
    have h3 : (n : ℝ) ^ 2 ≤ 2 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    linarith
  have hA' : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ)) * (r ^ 2 * C) ≤
      4 * (j : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ)) * N * Q := by
    have hNQ : 0 ≤ (j : ℝ) * N * Q := by positivity
    have hfacq := mul_le_mul_of_nonneg_right hfac hNQ
    nlinarith [hA, hfacq]
  have hL : r ^ 2 * C * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ))) ≤
      (4 * (j : ℝ) / (n : ℝ) * N * Q) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ))) := by
    have hR : (4 * (j : ℝ) / (n : ℝ) * N * Q) *
        ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ))) =
        4 * (j : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ)) * N * Q := by
      field_simp
    rw [hR]
    calc
      r ^ 2 * C * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ))) =
          (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ)) * (r ^ 2 * C) := by ring
      _ ≤ _ := hA'
  have hL' : ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ))) * (r ^ 2 * C) ≤
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ))) *
        (4 * (j : ℝ) / (n : ℝ) * N * Q) := by
    calc
      _ = r ^ 2 * C * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ))) := by ring
      _ ≤ _ := hL
      _ = _ := by ring
  have hfinal := le_of_mul_le_mul_left hL'
    (by positivity : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - (j : ℝ)))
  simpa [C, N, Q] using hfinal


/-- The maximal inequality for a uniform permutation of a zero-sum row at any cutoff. -/
private lemma shuffledPrefix_window_bound {n j : ℕ} (hj : j ≤ n)
    (a : Fin n → ℝ) (ha : ∑ i, a i = 0) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * ((badPrefixes a r j).card : ℝ) ≤
      8 * (j : ℝ) / (n : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i, a i ^ 2 := by
  classical
  by_cases hn : n = 0
  · subst n
    have hj0 : j = 0 := by omega
    subst j
    rw [badPrefixes_zero_eq_empty hr]
    simp
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  by_cases hjhalf : j ≤ n / 2
  · have h := shuffledPrefix_cutoff_bound hjhalf a ha hr
    have h8 : 4 * (j : ℝ) / (n : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          ∑ i, a i ^ 2 ≤
        8 * (j : ℝ) / (n : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          ∑ i, a i ^ 2 := by
      let K : ℝ := (j : ℝ) / (n : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        ∑ i, a i ^ 2
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have h4 : 4 * (j : ℝ) / (n : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
            ∑ i, a i ^ 2 = 4 * K := by dsimp [K]; ring
      have h8' : 8 * (j : ℝ) / (n : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
            ∑ i, a i ^ 2 = 8 * K := by dsimp [K]; ring
      rw [h4, h8']
      nlinarith
    exact le_trans h h8
  · have hjN : j ≤ n := hj
    have hsub : (badPrefixes a r j).card ≤ (badPrefixes a r n).card := by
      apply Finset.card_le_card
      intro p hp
      rw [badPrefixes, Finset.mem_filter] at hp ⊢
      obtain ⟨_, k, hk, hc⟩ := hp
      exact ⟨Finset.mem_univ _, k, by omega, hc⟩
    have hcard2 : (badPrefixes a r j).card ≤ 2 * (badPrefixes a r (n / 2)).card :=
      le_trans hsub (badPrefixes_card_le_twice_half a ha r)
    have hhalf := shuffledPrefix_firstHalf_bound a ha hr
    have hcardReal : ((badPrefixes a r j).card : ℝ) ≤
        2 * ((badPrefixes a r (n / 2)).card : ℝ) := by exact_mod_cast hcard2
    have hstep1 : r ^ 2 * ((badPrefixes a r j).card : ℝ) ≤
        4 * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i, a i ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hcardReal (sq_nonneg r)
      nlinarith [h, hhalf]
    have hjgt : (n : ℝ) / 2 < (j : ℝ) := by
      have hnot : n / 2 < j := Nat.lt_of_not_ge hjhalf
      have h2 : n < 2 * j := by omega
      have h2R : (n : ℝ) < 2 * (j : ℝ) := by exact_mod_cast h2
      linarith
    have hjdiv : (1 / 2 : ℝ) < (j : ℝ) / (n : ℝ) := by
      rw [lt_div_iff₀ hnpos]
      linarith
    have hcoef : (4 : ℝ) ≤ 8 * ((j : ℝ) / (n : ℝ)) := by linarith
    have hnonneg : 0 ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i, a i ^ 2 := by positivity
    have hstep2 : 4 * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i, a i ^ 2 ≤
        8 * (j : ℝ) / (n : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i, a i ^ 2 := by
      let K : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i, a i ^ 2
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have hL : 4 * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i, a i ^ 2 = 4 * K := by
        dsimp [K]; ring
      have hR : 8 * (j : ℝ) / (n : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
            ∑ i, a i ^ 2 = 8 * ((j : ℝ) / (n : ℝ)) * K := by dsimp [K]; ring
      rw [hL, hR]
      nlinarith [mul_le_mul_of_nonneg_right hcoef hK]
    exact le_trans hstep1 hstep2

private lemma sum_fin_val (k : ℕ) :
    ∑ r : Fin k, ((r : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp [ih]
      ring

private lemma sum_range_min_val_succ_succ (k : ℕ) :
    ∑ r ∈ Finset.range (k + 2), min r (k + 2 - r) =
      (∑ r ∈ Finset.range k, min r (k - r)) + k + 1 := by
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.zero_min, add_zero]
  have hterm : ∀ r ∈ Finset.range (k + 1),
      min (r + 1) (k + 2 - (r + 1)) = min r (k - r) + 1 := by
    intro r hr
    have hle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub : k + 2 - (r + 1) = (k - r) + 1 := by omega
    rw [hsub]
    by_cases h : r ≤ k - r
    · rw [min_eq_left (by omega : r + 1 ≤ (k - r) + 1), min_eq_left h]
    · have hle' : k - r ≤ r := le_of_not_ge h
      rw [min_eq_right (by omega : (k - r) + 1 ≤ r + 1), min_eq_right hle']
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_id]
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.min_zero, add_zero]
  omega

private lemma sum_range_min_val_nat (k : ℕ) :
    ∑ r ∈ Finset.range k, min r (k - r) = k ^ 2 / 4 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      calc
        ∑ r ∈ Finset.range (k + 2), min r (k + 2 - r)
            = (∑ r ∈ Finset.range k, min r (k - r)) + k + 1 :=
                sum_range_min_val_succ_succ k
        _ = k ^ 2 / 4 + k + 1 := by rw [ih k (by omega)]
        _ = (k + 2) ^ 2 / 4 := by
              rw [show (k + 2) ^ 2 = k ^ 2 + 4 * (k + 1) by ring]
              rw [Nat.add_mul_div_left (k ^ 2) (k + 1) (by norm_num : 0 < 4)]
              omega

private lemma sum_fin_min (k : ℕ) :
    ∑ r : Fin k, min ((r : ℕ) : ℝ) ((k : ℝ) - ((r : ℕ) : ℝ)) = ((k ^ 2 / 4 : ℕ) : ℝ) := by
  have hterm : ∀ r : Fin k,
      min ((r : ℕ) : ℝ) ((k : ℝ) - ((r : ℕ) : ℝ)) =
        ((min (r : ℕ) (k - (r : ℕ)) : ℕ) : ℝ) := by
    intro r
    have hr : (r : ℕ) ≤ k := le_of_lt r.isLt
    have hcast : ((k - (r : ℕ) : ℕ) : ℝ) = (k : ℝ) - ((r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hr]
    rw [← hcast, Nat.cast_min]
  calc
    ∑ r : Fin k, min ((r : ℕ) : ℝ) ((k : ℝ) - ((r : ℕ) : ℝ))
        = ∑ r : Fin k, ((min (r : ℕ) (k - (r : ℕ)) : ℕ) : ℝ) :=
            Finset.sum_congr rfl (fun r _ => hterm r)
    _ = ∑ j ∈ Finset.range k, ((min j (k - j) : ℕ) : ℝ) :=
            Fin.sum_univ_eq_sum_range (fun j : ℕ => ((min j (k - j) : ℕ) : ℝ)) k
    _ = ((∑ r ∈ Finset.range k, min r (k - r) : ℕ) : ℝ) :=
            (Nat.cast_sum (s := Finset.range k) (f := fun r => min r (k - r))).symm
    _ = ((k ^ 2 / 4 : ℕ) : ℝ) :=
            congrArg (fun n : ℕ => (n : ℝ)) (sum_range_min_val_nat k)

private lemma card_slot {m : ℕ} (x : Fin m → ℕ) :
    Fintype.card (Slot x) = ∑ i, x i := by
  rw [Fintype.card_sigma]
  simp

private lemma smallDegreeEnergy_sup {m : ℕ} (x : Fin m → ℕ) :
    smallDegreeEnergy (Finset.univ.sup x) x =
      ∑ i : Fin m, (x i : ℝ) * ((x i : ℝ) - 1) := by
  unfold smallDegreeEnergy
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hle : x i ≤ Finset.univ.sup x := Finset.le_sup (Finset.mem_univ i)
  simp [hle]

private lemma energy_le_sq_sum {m : ℕ} (x : Fin m → ℕ) :
    smallDegreeEnergy (Finset.univ.sup x) x ≤ (∑ i, (x i : ℝ)) ^ 2 := by
  rw [smallDegreeEnergy_sup]
  calc
    ∑ i : Fin m, (x i : ℝ) * ((x i : ℝ) - 1) ≤ ∑ i : Fin m, (x i : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hx0 : (0 : ℝ) ≤ (x i : ℝ) := Nat.cast_nonneg _
      nlinarith
    _ ≤ (∑ i : Fin m, (x i : ℝ)) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => Nat.cast_nonneg _)

private lemma two_le_card_slot_of_energy_pos {m : ℕ} (x : Fin m → ℕ)
    (h : 0 < smallDegreeEnergy (Finset.univ.sup x) x) :
    2 ≤ Fintype.card (Slot x) := by
  rw [card_slot]
  by_contra hN
  have hN1 : ∑ i, x i ≤ 1 := by omega
  have hzero : smallDegreeEnergy (Finset.univ.sup x) x = 0 := by
    rw [smallDegreeEnergy]
    apply Finset.sum_eq_zero
    intro i _
    have hi : x i ≤ 1 := le_trans
      (Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)) hN1
    have hxi : x i = 0 ∨ x i = 1 := by omega
    rcases hxi with h0 | h1
    · rw [h0]
      norm_num
    · rw [h1]
      norm_num
  linarith

private lemma sum_slotError_degree (a : ℝ) (k : ℕ) :
    ∑ j : Fin k, slotError a (k, (j : ℕ)) =
      ((k : ℝ) - (if Odd k then 1 else 0) - a * (k : ℝ) * ((k : ℝ) - 1)) / 4 := by
  have hterm : ∀ j : Fin k,
      slotError a (k, (j : ℕ)) =
        min ((j : ℕ) : ℝ) ((k : ℝ) - ((j : ℕ) : ℝ)) - ((1 + a) / 2) * ((j : ℕ) : ℝ) := by
    intro j
    unfold slotError distanceTerm
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fin_min, sum_fin_val]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hodd : ¬ Odd (2 * m) := by
      rw [Nat.odd_iff]
      norm_num
    have hdiv : ((2 * m) ^ 2 / 4 : ℕ) = m ^ 2 := by
      rw [show (2 * m) ^ 2 = 4 * m ^ 2 by ring]
      exact Nat.mul_div_right (m ^ 2) (by norm_num)
    rw [hdiv]
    simp only [hodd, ↓reduceIte]
    push_cast
    ring
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    have hdiv : ((2 * m + 1) ^ 2 / 4 : ℕ) = m ^ 2 + m := by
      rw [show (2 * m + 1) ^ 2 = 1 + 4 * (m ^ 2 + m) by ring]
      rw [Nat.add_mul_div_left 1 (m ^ 2 + m) (by norm_num : 0 < 4)]
      simp
    rw [hdiv]
    simp only [hodd, ↓reduceIte]
    push_cast
    ring

private def slotWeight {m : ℕ} (a : ℝ) (B : ℕ) (x : Fin m → ℕ) (q : Slot x) : ℝ :=
  if x q.1 ≤ B then slotError a (x q.1, (q.2 : ℕ)) else 0

private lemma sum_slotWeight_eq_smallSlotBias {m : ℕ} (a : ℝ) (B : ℕ) (x : Fin m → ℕ) :
    ∑ q : Slot x, slotWeight a B x q = smallSlotBias a B x := by
  unfold smallSlotBias
  rw [Fintype.sum_sigma, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i ≤ B
  · simp [slotWeight, h, sum_slotError_degree]
  · simp [slotWeight, h]

private lemma abs_slotError_le (a : ℝ) {k j : ℕ} (hj : j < k) :
    |slotError a (k, j)| ≤ (1 + |a| / 2) * (k : ℝ) := by
  dsimp [slotError, distanceTerm]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hjk : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (le_of_lt hj)
  have hmin0 : 0 ≤ min (j : ℝ) ((k : ℝ) - (j : ℝ)) := le_min hj0 (by linarith)
  have hmin_le : min (j : ℝ) ((k : ℝ) - (j : ℝ)) ≤ (k : ℝ) / 2 := by
    have h1 : min (j : ℝ) ((k : ℝ) - (j : ℝ)) ≤ (j : ℝ) := min_le_left _ _
    have h2 : min (j : ℝ) ((k : ℝ) - (j : ℝ)) ≤ (k : ℝ) - (j : ℝ) := min_le_right _ _
    linarith
  have hdist : |min (j : ℝ) ((k : ℝ) - (j : ℝ)) - (j : ℝ) / 2| ≤ (k : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have htri : |min (j : ℝ) ((k : ℝ) - (j : ℝ)) - (j : ℝ) / 2 - (a / 2) * (j : ℝ)| ≤
      |min (j : ℝ) ((k : ℝ) - (j : ℝ)) - (j : ℝ) / 2| + |(a / 2) * (j : ℝ)| :=
    abs_sub _ _
  have haj : |(a / 2) * (j : ℝ)| ≤ |a| / 2 * (k : ℝ) := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hj0]
    exact mul_le_mul_of_nonneg_left hjk (by positivity : 0 ≤ |a| / 2)
  have hlin : (k : ℝ) + |a| / 2 * (k : ℝ) = (1 + |a| / 2) * (k : ℝ) := by ring
  linarith

private lemma sum_sq_slotError_degree_le (a : ℝ) (B k : ℕ) :
    ∑ j : Fin k, (if k ≤ B then slotError a (k, (j : ℕ)) else 0) ^ 2 ≤
      2 * (1 + |a| / 2) ^ 2 * (B : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) := by
  by_cases hkB : k ≤ B
  · by_cases hk2 : 2 ≤ k
    · have hCa_nonneg : 0 ≤ 1 + |a| / 2 := by positivity
      have hterm : ∀ j : Fin k,
          (if k ≤ B then slotError a (k, (j : ℕ)) else 0) ^ 2 ≤
            (1 + |a| / 2) ^ 2 * (k : ℝ) ^ 2 := by
        intro j
        have hw : (if k ≤ B then slotError a (k, (j : ℕ)) else 0) =
            slotError a (k, (j : ℕ)) := by simp [hkB]
        rw [hw]
        have hle := abs_slotError_le a (k := k) (j := (j : ℕ)) j.isLt
        have h1 : |slotError a (k, (j : ℕ))| ≤ (1 + |a| / 2) * (k : ℝ) := hle
        have h2 : |slotError a (k, (j : ℕ))| ^ 2 ≤ ((1 + |a| / 2) * (k : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow] at h2
        exact h2
      have hsum : ∑ j : Fin k, (if k ≤ B then slotError a (k, (j : ℕ)) else 0) ^ 2 ≤
          (k : ℝ) * ((1 + |a| / 2) ^ 2 * (k : ℝ) ^ 2) := by
        calc
          ∑ j : Fin k, (if k ≤ B then slotError a (k, (j : ℕ)) else 0) ^ 2
              ≤ ∑ _j : Fin k, (1 + |a| / 2) ^ 2 * (k : ℝ) ^ 2 :=
                Finset.sum_le_sum (fun j _ => hterm j)
          _ = (k : ℝ) * ((1 + |a| / 2) ^ 2 * (k : ℝ) ^ 2) := by
                simp [Finset.sum_const, nsmul_eq_mul]
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have hBk : (k : ℝ) ≤ (B : ℝ) := by exact_mod_cast hkB
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by linarith
      have hpoly : (k : ℝ) ^ 3 ≤ 2 * (B : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) := by
        have h2 : (k : ℝ) ^ 2 ≤ 2 * ((k : ℝ) * ((k : ℝ) - 1)) := by
          have hm : 0 ≤ (k : ℝ) * ((k : ℝ) - 2) :=
            mul_nonneg hk0 (by linarith)
          nlinarith
        have hk1_nonneg : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) :=
          mul_nonneg hk0 (by linarith)
        calc
          (k : ℝ) ^ 3 = (k : ℝ) * (k : ℝ) ^ 2 := by ring
          _ ≤ (k : ℝ) * (2 * ((k : ℝ) * ((k : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left h2 hk0
          _ ≤ (B : ℝ) * (2 * ((k : ℝ) * ((k : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_right hBk (by nlinarith [hk1_nonneg])
          _ = 2 * (B : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) := by ring
      calc
        ∑ j : Fin k, (if k ≤ B then slotError a (k, (j : ℕ)) else 0) ^ 2
            ≤ (k : ℝ) * ((1 + |a| / 2) ^ 2 * (k : ℝ) ^ 2) := hsum
        _ = (1 + |a| / 2) ^ 2 * (k : ℝ) ^ 3 := by ring
        _ ≤ (1 + |a| / 2) ^ 2 * (2 * (B : ℝ) * ((k : ℝ) * ((k : ℝ) - 1))) := by gcongr
        _ = 2 * (1 + |a| / 2) ^ 2 * (B : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) := by ring
    · have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · simp
      · have hzero : ∀ j : Fin 1, (if 1 ≤ B then slotError a (1, (j : ℕ)) else 0) = 0 := by
          intro j
          fin_cases j
          simp [slotError, distanceTerm, hkB]
        have hsum0 : ∑ j : Fin 1, (if 1 ≤ B then slotError a (1, (j : ℕ)) else 0) ^ 2 = 0 := by
          rw [Fin.sum_univ_one, hzero 0]
          norm_num
        rw [hsum0]
        norm_num
  · have hk1 : 1 ≤ k := by omega
    have hzero : ∀ j : Fin k, (if k ≤ B then slotError a (k, (j : ℕ)) else 0) = 0 := by
      intro j
      simp [hkB]
    have hsum0 : ∑ j : Fin k, (if k ≤ B then slotError a (k, (j : ℕ)) else 0) ^ 2 = 0 := by
      simp [hzero]
    rw [hsum0]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1R : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hB0 : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
    have hprod : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := mul_nonneg hk0 hk1R
    positivity

private lemma sum_sq_slotWeight_le {m : ℕ} (a : ℝ) (B : ℕ) (x : Fin m → ℕ) :
    ∑ q : Slot x, slotWeight a B x q ^ 2 ≤
      2 * (1 + |a| / 2) ^ 2 * (B : ℝ) *
        smallDegreeEnergy (Finset.univ.sup x) x := by
  rw [Fintype.sum_sigma]
  have hstep : ∀ i : Fin m,
      ∑ j : Fin (x i), slotWeight a B x ⟨i, j⟩ ^ 2 ≤
        2 * (1 + |a| / 2) ^ 2 * (B : ℝ) * ((x i : ℝ) * ((x i : ℝ) - 1)) := by
    intro i
    simpa [slotWeight] using sum_sq_slotError_degree_le a B (x i)
  calc
    ∑ i : Fin m, ∑ j : Fin (x i), slotWeight a B x ⟨i, j⟩ ^ 2
        ≤ ∑ i : Fin m, 2 * (1 + |a| / 2) ^ 2 * (B : ℝ) * ((x i : ℝ) * ((x i : ℝ) - 1)) :=
          Finset.sum_le_sum (fun i _ => hstep i)
    _ = 2 * (1 + |a| / 2) ^ 2 * (B : ℝ) *
          ∑ i : Fin m, ((x i : ℝ) * ((x i : ℝ) - 1)) := by
          rw [← Finset.mul_sum]
    _ = 2 * (1 + |a| / 2) ^ 2 * (B : ℝ) *
          smallDegreeEnergy (Finset.univ.sup x) x := by
          rw [smallDegreeEnergy_sup]

private lemma sum_map_filter_map_eq_sum_range {α β : Type*} (p : α → Prop) [DecidablePred p]
    (q : β → Prop) [DecidablePred q] (g : α → β) (f : β → ℝ) (l : List α)
    (hpq : ∀ a, q (g a) ↔ p a) :
    (((l.map g).filter q).map f).sum =
      ∑ t ∈ Finset.range l.length,
        if h : t < l.length then
          (if p (l[t]'h) then f (g (l[t]'h)) else 0)
        else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.length_cons]
      rw [Finset.sum_range_succ']
      have h0 : (if h : 0 < l.length + 1 then
            (if p ((a :: l)[0]'h) then f (g ((a :: l)[0]'h)) else 0) else 0) =
          (if p a then f (g a) else 0) := by
        simp
      have htail : (∑ k ∈ Finset.range l.length,
            if h : k + 1 < l.length + 1 then
              (if p ((a :: l)[k + 1]'h) then f (g ((a :: l)[k + 1]'h)) else 0)
            else 0) =
          ∑ k ∈ Finset.range l.length,
            if h : k < l.length then
              (if p (l[k]'h) then f (g (l[k]'h)) else 0)
            else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hlt : k < l.length := Finset.mem_range.mp hk
        have hlt' : k + 1 < l.length + 1 := by omega
        have hget : (a :: l)[k + 1]'hlt' = l[k]'hlt := by
          simp
        simp [hlt, hlt', hget]
      rw [h0, htail]
      by_cases ha : p a
      · have hqa : q (g a) := (hpq a).mpr ha
        simp [ha, hqa, ih]
        ring
      · have hqa : ¬ q (g a) := fun h => ha ((hpq a).mp h)
        simp [ha, hqa, ih]

private lemma sum_take_drop_map_filter_map {α β : Type*} (p : α → Prop) [DecidablePred p]
    (q : β → Prop) [DecidablePred q] (g : α → β) (f : β → ℝ) (l : List α)
    (hpq : ∀ a, q (g a) ↔ p a) (i j : ℕ) :
    ((((l.map g).take j).drop i).filter q |>.map f).sum =
      ∑ t ∈ Finset.Ico i (min j l.length),
        if h : t < l.length then
          (if p (l[t]'h) then f (g (l[t]'h)) else 0)
        else 0 := by
  rw [← List.map_take, ← List.map_drop]
  rw [sum_map_filter_map_eq_sum_range p q g f ((l.take j).drop i) hpq]
  by_cases hi : i < min j l.length
  · have hlen : ((l.take j).drop i).length = min j l.length - i := by
      simp [List.length_drop, List.length_take]
    have hrange : Finset.range ((l.take j).drop i).length =
        Finset.range (min j l.length - i) := by rw [hlen]
    rw [hrange]
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro s hs
    have hs' : s < min j l.length - i := Finset.mem_range.mp hs
    have hlt : i + s < min j l.length := by omega
    have hll : i + s < l.length := lt_of_lt_of_le hlt (min_le_right _ _)
    have hjl : i + s < j := lt_of_lt_of_le hlt (min_le_left _ _)
    have htrue : s < ((l.take j).drop i).length := by rw [hlen]; exact hs'
    have hget : ((l.take j).drop i)[s]'htrue = l[i + s]'hll := by
      rw [List.getElem_drop, List.getElem_take]
    simp [hs', hll, hget]
  · have hlen0 : (l.take j).length ≤ i := by
      have he : (l.take j).length = min j l.length := by simp [List.length_take]
      rw [he]
      omega
    rw [List.drop_eq_nil_of_le hlen0]
    have hempty : Finset.Ico i (min j l.length) = ∅ :=
      Finset.Ico_eq_empty_iff.mpr (by omega)
    simp [hempty]

private def slotSeq {m : ℕ} (a : ℝ) (B : ℕ) (x : Fin m → ℕ) (σ : SlotOrder x) (t : ℕ) : ℝ :=
  if h : t < ∑ i, x i then slotWeight a B x (σ ⟨t, h⟩) else 0

private lemma windowSum_slotPrefix_eq_sum_Ico {m : ℕ} (a : ℝ) (B : ℕ) (x : Fin m → ℕ)
    (σ : SlotOrder x) {H : ℕ} (hH : H ≤ ∑ i, x i) (i j : ℕ) :
    windowSum B (slotError a) ((slotPrefix σ H).map fun q => (x q.1, (q.2 : ℕ))) i j =
      ∑ t ∈ Finset.Ico i (min j H), slotSeq a B x σ t := by
  classical
  let N := ∑ i, x i
  let l : List (Slot x) := List.ofFn (fun t : Fin N => σ t)
  let g : Slot x → ℕ × ℕ := fun q => (x q.1, (q.2 : ℕ))
  have hslot : (slotPrefix σ H).map (fun q : Fin m × ℕ => (x q.1, (q.2 : ℕ))) =
      (l.map g).take H := by
    unfold slotPrefix
    rw [List.map_take]
    have hcomp : List.ofFn (fun i : Fin N => ((σ i).1, ((σ i).2 : ℕ))) =
        l.map (fun q : Slot x => (q.1, (q.2 : ℕ))) :=
      List.ofFn_comp' (fun i : Fin N => σ i) (fun q : Slot x => (q.1, (q.2 : ℕ)))
    rw [hcomp, List.map_map]
    rfl
  have hwin : windowSum B (slotError a) ((slotPrefix σ H).map fun q => (x q.1, (q.2 : ℕ))) i j =
      ((((((l.map g).take (min j H)).drop i).filter (fun q : ℕ × ℕ => q.1 ≤ B)).map
        (slotError a)).sum) := by
    unfold windowSum
    rw [hslot, List.take_take]
  rw [hwin]
  have hp : ∀ q : Slot x, (g q).1 ≤ B ↔ x q.1 ≤ B := fun q => Iff.rfl
  have h1 := sum_take_drop_map_filter_map (fun q : Slot x => x q.1 ≤ B)
    (fun q : ℕ × ℕ => q.1 ≤ B) g (slotError a) l hp i (min j H)
  have hmin : min (min j H) l.length = min j H := by
    dsimp [l]
    rw [List.length_ofFn]
    exact min_eq_left (le_trans (min_le_right _ _) hH)
  rw [hmin] at h1
  rw [h1]
  apply Finset.sum_congr rfl
  intro t ht
  have htlt : t < min j H := (Finset.mem_Ico.mp ht).2
  have htN : t < N := lt_of_lt_of_le htlt (le_trans (min_le_right _ _) hH)
  have htrue : t < l.length := by
    dsimp [l]
    rw [List.length_ofFn]
    exact htN
  have hget : l[t]'htrue = σ ⟨t, htN⟩ := by
    dsimp [l]
    simp [List.getElem_ofFn]
  have htN' : t < ∑ i, x i := htN
  simp [slotSeq, slotWeight, htN', htrue, hget, g]

private def slotOrderEquivPerm {m : ℕ} (x : Fin m → ℕ)
    (e : Slot x ≃ Fin (∑ i, x i)) :
    SlotOrder x ≃ Equiv.Perm (Fin (∑ i, x i)) where
  toFun σ := σ.trans e
  invFun p := p.trans e.symm
  left_inv σ := by
    apply Equiv.ext
    intro i
    simp
  right_inv p := by
    apply Equiv.ext
    intro i
    simp

private lemma slotPrefix_sum_eq_shuffled {m : ℕ} (a : ℝ) (B : ℕ) (x : Fin m → ℕ)
    (σ : SlotOrder x) (e : Slot x ≃ Fin (∑ i, x i)) {k : ℕ} (hk : k ≤ ∑ i, x i) (μ : ℝ) :
    (∑ t ∈ Finset.range k, slotSeq a B x σ t) =
      shuffledPrefix (fun i => slotWeight a B x (e.symm i) - μ) (σ.trans e) k +
        (k : ℝ) * μ := by
  rw [shuffledPrefix_eq_sum_fin hk]
  let f : ℕ → ℝ := fun t => if h : t < ∑ i, x i then
    slotWeight a B x (e.symm ((σ.trans e) ⟨t, h⟩)) - μ else 0
  have hsum : (∑ t : Fin k,
        (slotWeight a B x (e.symm ((σ.trans e) ⟨t.val, t.isLt.trans_le hk⟩)) - μ)) =
      ∑ t ∈ Finset.range k, (slotSeq a B x σ t - μ) := by
    have hfin : (∑ t : Fin k,
          (slotWeight a B x (e.symm ((σ.trans e) ⟨t.val, t.isLt.trans_le hk⟩)) - μ)) =
        ∑ t : Fin k, f t.val := by
      apply Finset.sum_congr rfl
      intro t _
      have hlt : t.val < ∑ i, x i := lt_of_lt_of_le t.isLt hk
      simp [f, hlt]
    rw [hfin, Fin.sum_univ_eq_sum_range f k]
    apply Finset.sum_congr rfl
    intro t ht
    have hlt : t < ∑ i, x i := lt_of_lt_of_le (Finset.mem_range.mp ht) hk
    simp [f, slotSeq, hlt, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [hsum, Finset.sum_sub_distrib]
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma sum_sub_mean_sq_le {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ∑ i : Fin n, (a i - (∑ j, a j) / (n : ℝ)) ^ 2 ≤ ∑ i : Fin n, a i ^ 2 := by
  let μ : ℝ := (∑ j, a j) / (n : ℝ)
  change ∑ i : Fin n, (a i - μ) ^ 2 ≤ ∑ i : Fin n, a i ^ 2
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : ∑ i : Fin n, (a i - μ) ^ 2 = ∑ i : Fin n, a i ^ 2 - (n : ℝ) * μ ^ 2 := by
    have h1 : ∑ i : Fin n, (a i - μ) ^ 2 =
        ∑ i : Fin n, (a i ^ 2 - 2 * μ * a i + μ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2 : ∑ i : Fin n, 2 * μ * a i = 2 * μ * (∑ i, a i) := by
      rw [← Finset.mul_sum]
    have h3 : ∑ _i : Fin n, μ ^ 2 = (n : ℝ) * μ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h2, h3]
    dsimp [μ]
    field_simp [hnR.ne']
    ring
  rw [hsum]
  have hnonneg : 0 ≤ (n : ℝ) * μ ^ 2 := by positivity
  linarith


private lemma slot_event_subset_badPrefixes {m : ℕ} (a : ℝ) (B : ℕ) (x : Fin m → ℕ)
    (σ : SlotOrder x) (e : Slot x ≃ Fin (∑ i, x i)) (H i j : ℕ) (μ thr r δ : ℝ)
    (z : Fin (∑ i, x i) → ℝ)
    (hz : z = fun k => slotWeight a B x (e.symm k) - μ)
    (hH : H ≤ ∑ i, x i)
    (hthr : thr = δ * r / 4)
    (hHmu : (H : ℝ) * |μ| ≤ δ * r / 2)
    (hdr : 0 < δ * r)
    (hwin : δ * r < |windowSum B (slotError a)
      ((slotPrefix σ H).map fun q => (x q.1, q.2)) i j|)
    (hnot : σ.trans e ∉ badPrefixes z thr H) : False := by
  classical
  have hsmall : ∀ k : ℕ, k ≤ H → k ≤ ∑ i, x i → |shuffledPrefix z (σ.trans e) k| < thr := by
    intro k hkH hkN
    by_contra hge
    have hge' : thr ≤ |shuffledPrefix z (σ.trans e) k| := le_of_not_gt hge
    apply hnot
    rw [badPrefixes, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ⟨k, by omega⟩, hkH, hge'⟩
  have hwinIco := windowSum_slotPrefix_eq_sum_Ico a B x σ hH i j
  by_cases hi : i < min j H
  · have hIco : ∑ t ∈ Finset.Ico i (min j H), slotSeq a B x σ t =
        (∑ t ∈ Finset.range (min j H), slotSeq a B x σ t) -
          (∑ t ∈ Finset.range i, slotSeq a B x σ t) :=
      Finset.sum_Ico_eq_sub _ hi.le
    have hps_e := slotPrefix_sum_eq_shuffled a B x σ e
      (k := min j H) (le_trans (min_le_right _ _) hH) μ
    have hps_i := slotPrefix_sum_eq_shuffled a B x σ e
      (k := i) (le_trans hi.le (le_trans (min_le_right _ _) hH)) μ
    have hwin_expr : windowSum B (slotError a)
          ((slotPrefix σ H).map fun q => (x q.1, q.2)) i j =
        (shuffledPrefix z (σ.trans e) (min j H) - shuffledPrefix z (σ.trans e) i) +
          (((min j H - i : ℕ) : ℝ) * μ) := by
      rw [hwinIco, hIco, hps_e, hps_i]
      rw [← hz]
      rw [Nat.cast_sub hi.le]
      ring
    have hbound : |windowSum B (slotError a)
          ((slotPrefix σ H).map fun q => (x q.1, q.2)) i j| ≤
        |shuffledPrefix z (σ.trans e) (min j H)| +
          |shuffledPrefix z (σ.trans e) i| + ((min j H - i : ℕ) : ℝ) * |μ| := by
      rw [hwin_expr]
      calc
        |(shuffledPrefix z (σ.trans e) (min j H) - shuffledPrefix z (σ.trans e) i) +
            (((min j H - i : ℕ) : ℝ) * μ)| ≤
            |shuffledPrefix z (σ.trans e) (min j H) - shuffledPrefix z (σ.trans e) i| +
              |(((min j H - i : ℕ) : ℝ) * μ)| := abs_add_le _ _
        _ = |shuffledPrefix z (σ.trans e) (min j H) - shuffledPrefix z (σ.trans e) i| +
              (((min j H - i : ℕ) : ℝ) * |μ|) := by
              have habs : |(((min j H - i : ℕ) : ℝ) * μ)| =
                  (((min j H - i : ℕ) : ℝ) * |μ|) := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (min j H - i))]
              rw [habs]
        _ ≤ (|shuffledPrefix z (σ.trans e) (min j H)| +
              |shuffledPrefix z (σ.trans e) i|) +
              (((min j H - i : ℕ) : ℝ) * |μ|) := by
              have htri : |shuffledPrefix z (σ.trans e) (min j H) -
                    shuffledPrefix z (σ.trans e) i| ≤
                  |shuffledPrefix z (σ.trans e) (min j H)| +
                    |shuffledPrefix z (σ.trans e) i| := by
                calc
                  |shuffledPrefix z (σ.trans e) (min j H) -
                      shuffledPrefix z (σ.trans e) i| =
                      |shuffledPrefix z (σ.trans e) (min j H) +
                        (-shuffledPrefix z (σ.trans e) i)| := by rw [sub_eq_add_neg]
                  _ ≤ |shuffledPrefix z (σ.trans e) (min j H)| +
                        |-shuffledPrefix z (σ.trans e) i| := abs_add_le _ _
                  _ = |shuffledPrefix z (σ.trans e) (min j H)| +
                        |shuffledPrefix z (σ.trans e) i| := by rw [abs_neg]
              linarith [htri]
        _ = |shuffledPrefix z (σ.trans e) (min j H)| +
              |shuffledPrefix z (σ.trans e) i| + ((min j H - i : ℕ) : ℝ) * |μ| := by
              ring
    have hsmall_e : |shuffledPrefix z (σ.trans e) (min j H)| < thr :=
      hsmall (min j H) (min_le_right _ _) (le_trans (min_le_right _ _) hH)
    have hsmall_i : |shuffledPrefix z (σ.trans e) i| < thr :=
      hsmall i (le_trans hi.le (min_le_right _ _))
        (le_trans hi.le (le_trans (min_le_right _ _) hH))
    have hC_le : ((min j H - i : ℕ) : ℝ) * |μ| ≤ (H : ℝ) * |μ| := by
      apply mul_le_mul_of_nonneg_right ?_ (abs_nonneg μ)
      have hsub : min j H - i ≤ H := (Nat.sub_le _ _).trans (min_le_right _ _)
      exact_mod_cast hsub
    have hbound2 : |windowSum B (slotError a)
          ((slotPrefix σ H).map fun q => (x q.1, q.2)) i j| ≤
        |shuffledPrefix z (σ.trans e) (min j H)| +
          |shuffledPrefix z (σ.trans e) i| + (H : ℝ) * |μ| := by
      have hbound' : |windowSum B (slotError a)
            ((slotPrefix σ H).map fun q => (x q.1, q.2)) i j| ≤
          (|shuffledPrefix z (σ.trans e) (min j H)| +
            |shuffledPrefix z (σ.trans e) i|) +
            (((min j H - i : ℕ) : ℝ) * |μ|) := by
        simpa [add_assoc] using hbound
      linarith [hbound', hC_le]
    rw [hthr] at hsmall_e hsmall_i
    have hlt : |windowSum B (slotError a)
          ((slotPrefix σ H).map fun q => (x q.1, q.2)) i j| < δ * r := by
      linarith [hbound2, hsmall_e, hsmall_i, hHmu]
    linarith [hwin, hlt]
  · have hempty : Finset.Ico i (min j H) = ∅ := Finset.Ico_eq_empty_iff.mpr hi
    have hzero : windowSum B (slotError a)
          ((slotPrefix σ H).map fun q => (x q.1, q.2)) i j = 0 := by
      rw [hwinIco, hempty]
      simp
    rw [hzero, abs_zero] at hwin
    linarith

private lemma slotProb_le_badPrefixes_card {m : ℕ} (x : Fin m → ℕ)
    (e : Slot x ≃ Fin (∑ i, x i)) (z : Fin (∑ i, x i) → ℝ)
    (E : Set (SlotOrder x)) (thr : ℝ) (H : ℕ)
    (hzsum : ∑ i, z i = 0) (hthr_pos : 0 < thr) (hHle : H ≤ ∑ i, x i)
    (hsubE : ∀ σ : SlotOrder x, σ ∈ E → σ.trans e ∈ badPrefixes z thr H) :
    slotProb x E ≤
      8 * ((H : ℝ) / ((∑ i, x i : ℕ) : ℝ)) * (∑ i, z i ^ 2) / thr ^ 2 := by
  classical
  let N : ℕ := ∑ i, x i
  have hHleN : H ≤ N := hHle
  let Efin : Finset (SlotOrder x) := Finset.univ.filter (fun σ => σ ∈ E)
  have hNatE : Nat.card E = Efin.card :=
    Nat.card_eq_fintype_card.trans (Fintype.card_subtype (fun σ : SlotOrder x => σ ∈ E))
  have hcardOrder : Nat.card (SlotOrder x) = Fintype.card (Equiv.Perm (Fin N)) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_congr (slotOrderEquivPerm x e)
  have hsubB : Efin.image (slotOrderEquivPerm x e) ⊆ badPrefixes z thr H := by
    intro p hp
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hp
    exact hsubE σ (Finset.mem_filter.mp hσ).2
  have hcard_le : Efin.card ≤ (badPrefixes z thr H).card := by
    have himg := Finset.card_image_of_injective Efin (slotOrderEquivPerm x e).injective
    rw [← himg]
    exact Finset.card_le_card hsubB
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin N)⟩
  have hmax := shuffledPrefix_window_bound hHleN z hzsum hthr_pos
  unfold slotProb
  rw [hNatE, hcardOrder]
  have hcross : (Efin.card : ℝ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≤
      ((badPrefixes z thr H).card : ℝ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    apply div_le_div_of_nonneg_right
    · exact_mod_cast hcard_le
    · exact hperm_pos.le
  have hthr2_pos : 0 < thr ^ 2 := sq_pos_of_pos hthr_pos
  have hbad_div : ((badPrefixes z thr H).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≤
      8 * ((H : ℝ) / (N : ℝ)) * (∑ i : Fin N, z i ^ 2) / thr ^ 2 := by
    rw [div_le_iff₀ hperm_pos]
    have hmax' : ((badPrefixes z thr H).card : ℝ) ≤
        8 * (H : ℝ) / (N : ℝ) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
          (∑ i : Fin N, z i ^ 2) / thr ^ 2 := by
      rw [le_div_iff₀ hthr2_pos]
      calc
        ((badPrefixes z thr H).card : ℝ) * thr ^ 2 =
            thr ^ 2 * ((badPrefixes z thr H).card : ℝ) := by ring
        _ ≤ 8 * (H : ℝ) / (N : ℝ) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
              (∑ i : Fin N, z i ^ 2) := hmax
    calc
      ((badPrefixes z thr H).card : ℝ)
          ≤ 8 * (H : ℝ) / (N : ℝ) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
              (∑ i : Fin N, z i ^ 2) / thr ^ 2 := hmax'
      _ = (8 * ((H : ℝ) / (N : ℝ)) * (∑ i : Fin N, z i ^ 2) / thr ^ 2) *
            (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by ring
  exact le_trans hcross hbad_div


/-- In a uniform enumeration of the slots, all the sums of the slot errors of the degrees at most `B` over
the windows of the first `A m / r + 1` slots are small, if `B / r` and the total error over `r ^ 2` are. -/
theorem slotProb_window_le {a A c C δ η : ℝ} (ha : 0 ≤ a) (hA : 0 < A) (hc : 0 < c) (hcC : c ≤ C)
    (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε₀ τ R : ℝ, 0 < ε₀ ∧ 0 < τ ∧ 1 ≤ R ∧
      ∀ (m : ℕ) (x : Fin m → ℕ) (r : ℝ) (B H : ℕ), R ≤ r →
        (∑ i, x i) + 1 = m →
        c * r ^ 2 ≤ smallDegreeEnergy (Finset.univ.sup x) x →
        smallDegreeEnergy (Finset.univ.sup x) x ≤ C * r ^ 2 →
        (B : ℝ) ≤ ε₀ * r → |smallSlotBias a B x| ≤ τ * r ^ 2 →
        (H : ℝ) ≤ A * m / r + 1 → H ≤ ∑ i, x i →
        slotProb x {σ | ∃ i j : ℕ, δ * r <
          |windowSum B (slotError a) ((slotPrefix σ H).map fun q => (x q.1, q.2)) i j|} ≤ η := by
  have _ : 0 ≤ a := ha
  classical
  let Ca : ℝ := 1 + |a| / 2
  have hCa_pos : 0 < Ca := by
    dsimp [Ca]
    positivity
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let K : ℝ := A + (A + 1) / Real.sqrt c
  have hK_pos : 0 < K := by
    dsimp [K]
    have hA1 : 0 < A + 1 := by linarith
    positivity
  let τ : ℝ := δ / (2 * K)
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hc hcC
  let ε₀ : ℝ := η * δ ^ 2 / (512 * K * Ca ^ 2 * C)
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    positivity
  refine ⟨ε₀, τ, 1, hε₀_pos, hτ_pos, le_rfl, ?_⟩
  intro m x r B H hr hx hclow hcupp hB hbias hHbound hHle
  have hr1 : 1 ≤ r := hr
  have hrpos : 0 < r := by linarith
  let N : ℕ := ∑ i, x i
  have hHleN : H ≤ N := hHle
  have hxN : N + 1 = m := hx
  have hEpos : 0 < smallDegreeEnergy (Finset.univ.sup x) x := by
    have hcr : 0 < c * r ^ 2 := by positivity
    linarith [hclow]
  have hN2 : 2 ≤ N := by
    have h2card : 2 ≤ Fintype.card (Slot x) := two_le_card_slot_of_energy_pos x hEpos
    have hcardN : Fintype.card (Slot x) = N := card_slot x
    omega
  have hNpos : 0 < N := by omega
  have hNposR : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hmR : (m : ℝ) = (N : ℝ) + 1 := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hxN
    push_cast at this
    linarith
  have hNR : (N : ℝ) = ∑ i, (x i : ℝ) := by
    dsimp [N]
    push_cast
    rfl
  have hE_le_Nsq : smallDegreeEnergy (Finset.univ.sup x) x ≤ (N : ℝ) ^ 2 := by
    calc
      smallDegreeEnergy (Finset.univ.sup x) x ≤ (∑ i, (x i : ℝ)) ^ 2 :=
        energy_le_sq_sum x
      _ = (N : ℝ) ^ 2 := by rw [hNR]
  have hN_sqrt : Real.sqrt c * r ≤ (N : ℝ) := by
    have hsq : (Real.sqrt c * r) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le]
      exact le_trans hclow hE_le_Nsq
    calc
      Real.sqrt c * r = Real.sqrt ((Real.sqrt c * r) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg hsqrt_pos.le hrpos.le)).symm
      _ ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (N : ℝ) := Real.sqrt_sq (Nat.cast_nonneg N)
  have hHN : (H : ℝ) / (N : ℝ) ≤ K / r := by
    have hstep : (H : ℝ) / (N : ℝ) ≤ (A * (m : ℝ) / r + 1) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right hHbound hNposR.le
    have hsplit : (A * (m : ℝ) / r + 1) / (N : ℝ) =
        A / r + A / (r * (N : ℝ)) + 1 / (N : ℝ) := by
      rw [hmR]
      field_simp [hrpos.ne', hNposR.ne']
    have hterm1 : A / (r * (N : ℝ)) ≤ A / (Real.sqrt c * r) := by
      apply div_le_div_of_nonneg_left hA.le (by positivity) ?_
      have hprod_nonneg : 0 ≤ Real.sqrt c * r := by positivity
      have h1 := mul_le_mul_of_nonneg_left hN_sqrt hrpos.le
      have h2 : Real.sqrt c * r ≤ r * (Real.sqrt c * r) := by
        calc
          Real.sqrt c * r = 1 * (Real.sqrt c * r) := by ring
          _ ≤ r * (Real.sqrt c * r) := mul_le_mul_of_nonneg_right hr1 hprod_nonneg
      linarith
    have hterm2 : 1 / (N : ℝ) ≤ 1 / (Real.sqrt c * r) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hN_sqrt
    calc
      (H : ℝ) / (N : ℝ) ≤ (A * (m : ℝ) / r + 1) / (N : ℝ) := hstep
      _ = A / r + A / (r * (N : ℝ)) + 1 / (N : ℝ) := hsplit
      _ ≤ A / r + A / (Real.sqrt c * r) + 1 / (Real.sqrt c * r) := by linarith
      _ = K / r := by
        dsimp [K]
        field_simp [hrpos.ne', hsqrt_pos.ne']
        ring
  let e : Slot x ≃ Fin N := Fintype.equivFinOfCardEq (card_slot x)
  let y : Slot x → ℝ := fun q => slotWeight a B x q
  let μ : ℝ := (∑ q : Slot x, y q) / (N : ℝ)
  have hsumy : ∑ q : Slot x, y q = smallSlotBias a B x := by
    dsimp [y]
    exact sum_slotWeight_eq_smallSlotBias a B x
  have hμ_bound : |μ| ≤ (τ * r ^ 2) / (N : ℝ) := by
    dsimp [μ]
    rw [abs_div, abs_of_pos hNposR, hsumy]
    exact div_le_div_of_nonneg_right hbias hNposR.le
  have hHmu : (H : ℝ) * |μ| ≤ δ * r / 2 := by
    have hstep : (H : ℝ) * |μ| ≤ (H : ℝ) * ((τ * r ^ 2) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hμ_bound (Nat.cast_nonneg H)
    have heq : (H : ℝ) * ((τ * r ^ 2) / (N : ℝ)) =
        ((H : ℝ) / (N : ℝ)) * (τ * r ^ 2) := by ring
    rw [heq] at hstep
    have h2 : ((H : ℝ) / (N : ℝ)) * (τ * r ^ 2) ≤ (K / r) * (τ * r ^ 2) :=
      mul_le_mul_of_nonneg_right hHN (by positivity)
    have h3 : (K / r) * (τ * r ^ 2) = K * τ * r := by
      field_simp [hrpos.ne']
    have hτdef : K * τ = δ / 2 := by
      dsimp [τ]
      field_simp [hK_pos.ne']
    rw [h3, hτdef] at h2
    have h4 : (δ / 2) * r = δ * r / 2 := by ring
    rw [h4] at h2
    exact le_trans hstep h2
  let z : Fin N → ℝ := fun i => y (e.symm i) - μ
  have hperm_sum : ∑ i : Fin N, y (e.symm i) = ∑ q : Slot x, y q :=
    Equiv.sum_comp e.symm y
  have hzsum : ∑ i : Fin N, z i = 0 := by
    have h1 : ∑ i : Fin N, z i = (∑ i : Fin N, y (e.symm i)) - ∑ _i : Fin N, μ := by
      dsimp [z]
      rw [Finset.sum_sub_distrib]
    rw [h1, hperm_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [μ]
    field_simp [hNposR.ne']
    ring
  have hQ_le : ∑ i : Fin N, z i ^ 2 ≤ ∑ q : Slot x, y q ^ 2 := by
    have hmean : μ = (∑ i : Fin N, y (e.symm i)) / (N : ℝ) := by
      dsimp [μ]
      rw [hperm_sum]
    calc
      ∑ i : Fin N, z i ^ 2 = ∑ i : Fin N, (y (e.symm i) - μ) ^ 2 := rfl
      _ ≤ ∑ i : Fin N, (y (e.symm i)) ^ 2 := by
        rw [hmean]
        exact sum_sub_mean_sq_le hNpos (fun i => y (e.symm i))
      _ = ∑ q : Slot x, y q ^ 2 :=
        Equiv.sum_comp e.symm (fun q => y q ^ 2)
  let thr : ℝ := δ * r / 4
  have hthr_pos : 0 < thr := by
    dsimp [thr]
    positivity
  let E : Set (SlotOrder x) := {σ | ∃ i j : ℕ, δ * r <
    |windowSum B (slotError a) ((slotPrefix σ H).map fun q => (x q.1, q.2)) i j|}
  change slotProb x E ≤ η
  have hdr : 0 < δ * r := by positivity
  have hsubE : ∀ σ : SlotOrder x, σ ∈ E → σ.trans e ∈ badPrefixes z thr H := by
    intro σ hσ
    obtain ⟨i, j, hwin⟩ := hσ
    by_contra hnot
    exact slot_event_subset_badPrefixes a B x σ e H i j μ thr r δ z rfl hHle rfl hHmu hdr hwin hnot
  have hprob_le : slotProb x E ≤
      8 * ((H : ℝ) / (N : ℝ)) * (∑ i : Fin N, z i ^ 2) / thr ^ 2 :=
    slotProb_le_badPrefixes_card x e z E thr H hzsum hthr_pos hHle hsubE
  have hQ_bound : ∑ i : Fin N, z i ^ 2 ≤ 2 * Ca ^ 2 * C * ε₀ * r ^ 3 := by
    have h1 : ∑ i : Fin N, z i ^ 2 ≤ ∑ q : Slot x, y q ^ 2 := hQ_le
    have h2 : ∑ q : Slot x, y q ^ 2 ≤
        2 * (1 + |a| / 2) ^ 2 * (B : ℝ) *
          smallDegreeEnergy (Finset.univ.sup x) x := by
      dsimp [y]
      exact sum_sq_slotWeight_le a B x
    have h3 : 2 * (1 + |a| / 2) ^ 2 * (B : ℝ) *
          smallDegreeEnergy (Finset.univ.sup x) x ≤
        2 * Ca ^ 2 * (B : ℝ) * (C * r ^ 2) := by
      have hcoef : 0 ≤ 2 * Ca ^ 2 * (B : ℝ) := by
        have hB0 : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
        positivity
      have h := mul_le_mul_of_nonneg_left hcupp hcoef
      simpa [Ca] using h
    have h4 : 2 * Ca ^ 2 * (B : ℝ) * (C * r ^ 2) ≤
        2 * Ca ^ 2 * C * ε₀ * r ^ 3 := by
      have hBle' : (B : ℝ) * (C * r ^ 2) ≤ (ε₀ * r) * (C * r ^ 2) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
      calc
        2 * Ca ^ 2 * (B : ℝ) * (C * r ^ 2) =
            2 * Ca ^ 2 * ((B : ℝ) * (C * r ^ 2)) := by ring
        _ ≤ 2 * Ca ^ 2 * ((ε₀ * r) * (C * r ^ 2)) :=
              mul_le_mul_of_nonneg_left hBle' (by positivity)
        _ = 2 * Ca ^ 2 * C * ε₀ * r ^ 3 := by ring
    exact le_trans (le_trans h1 h2) (le_trans h3 h4)
  have hthr_sq : thr ^ 2 = δ ^ 2 * r ^ 2 / 16 := by
    dsimp [thr]
    ring
  have hQ_nonneg : 0 ≤ ∑ i : Fin N, z i ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hnum : 8 * ((H : ℝ) / (N : ℝ)) * (∑ i : Fin N, z i ^ 2) ≤
      8 * (K / r) * (2 * Ca ^ 2 * C * ε₀ * r ^ 3) := by
    have h1 : 8 * ((H : ℝ) / (N : ℝ)) * (∑ i : Fin N, z i ^ 2) ≤
        8 * ((H : ℝ) / (N : ℝ)) * (2 * Ca ^ 2 * C * ε₀ * r ^ 3) := by
      apply mul_le_mul_of_nonneg_left hQ_bound
      positivity
    have h2 : 8 * ((H : ℝ) / (N : ℝ)) * (2 * Ca ^ 2 * C * ε₀ * r ^ 3) ≤
        8 * (K / r) * (2 * Ca ^ 2 * C * ε₀ * r ^ 3) := by
      have hnonneg : 0 ≤ 2 * Ca ^ 2 * C * ε₀ * r ^ 3 := by positivity
      have hh : 8 * ((H : ℝ) / (N : ℝ)) ≤ 8 * (K / r) := by
        nlinarith [hHN]
      exact mul_le_mul_of_nonneg_right hh hnonneg
    exact le_trans h1 h2
  rw [hthr_sq] at hprob_le
  have hdiv_le := div_le_div_of_nonneg_right hnum (sq_pos_of_pos hthr_pos).le
  rw [hthr_sq] at hdiv_le
  have hfinal : 8 * (K / r) * (2 * Ca ^ 2 * C * ε₀ * r ^ 3) / (δ ^ 2 * r ^ 2 / 16) = η / 2 := by
    dsimp [ε₀]
    field_simp [hK_pos.ne', hCa_pos.ne', hC_pos.ne', hδ.ne', hrpos.ne']
    ring
  calc
    slotProb x E ≤ 8 * ((H : ℝ) / (N : ℝ)) * (∑ i : Fin N, z i ^ 2) / (δ ^ 2 * r ^ 2 / 16) :=
      hprob_le
    _ ≤ 8 * (K / r) * (2 * Ca ^ 2 * C * ε₀ * r ^ 3) / (δ ^ 2 * r ^ 2 / 16) := hdiv_le
    _ = η / 2 := hfinal
    _ ≤ η := by linarith [hη]

end LevyMaps
