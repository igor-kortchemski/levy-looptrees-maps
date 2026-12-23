module

public import LevyMaps.Proofs.Levy.Oscillation

/-!
# Oscillation covers and the Vervaat transform
-/

@[expose] public section

namespace LevyMaps

open Set BGW.Skorokhod


private def vervaatRotateBreak (τ : ℕ → ℝ) (g : ℝ) (m k i : ℕ) : ℝ :=
  if i ≤ m - k then max 0 (τ (k + i) - g)
  else if i ≤ m then min 1 (τ (i - (m - k)) + 1 - g)
  else 1

private lemma vervaatRotateBreak_zero (τ : ℕ → ℝ) (g : ℝ) (m k : ℕ)
    (hτk : τ k ≤ g) : vervaatRotateBreak τ g m k 0 = 0 := by
  rw [vervaatRotateBreak, ite_eq_left (Nat.zero_le _)]
  simpa using max_eq_left (sub_nonpos.mpr hτk)

private lemma vervaatRotateBreak_early {τ : ℕ → ℝ} {g : ℝ} {m k i : ℕ}
    (hτmono : Monotone τ) (hτk1 : g < τ (k + 1))
    (hi1 : 1 ≤ i) (himk : i ≤ m - k) :
    vervaatRotateBreak τ g m k i = τ (k + i) - g := by
  rw [vervaatRotateBreak, ite_eq_left himk]
  have hle : k + 1 ≤ k + i := by omega
  have hτ : τ (k + 1) ≤ τ (k + i) := hτmono hle
  exact max_eq_right (sub_nonneg.mpr (le_of_lt (lt_of_lt_of_le hτk1 hτ)))

private lemma vervaatRotateBreak_early_ge (τ : ℕ → ℝ) (g : ℝ) (m k i : ℕ)
    (himk : i ≤ m - k) : τ (k + i) - g ≤ vervaatRotateBreak τ g m k i := by
  rw [vervaatRotateBreak, ite_eq_left himk]
  exact le_max_right _ _

private lemma vervaatRotateBreak_at_mk {τ : ℕ → ℝ} {g : ℝ} {m k : ℕ}
    (hk : k < m) (hτm : τ m = 1) (hg1 : g ≤ 1) :
    vervaatRotateBreak τ g m k (m - k) = 1 - g := by
  rw [vervaatRotateBreak, ite_eq_left le_rfl]
  have hsum : k + (m - k) = m := Nat.add_sub_of_le (le_of_lt hk)
  rw [hsum, hτm]
  exact max_eq_right (sub_nonneg.mpr hg1)

private lemma vervaatRotateBreak_late {τ : ℕ → ℝ} {g : ℝ} {m k i : ℕ}
    (hτmono : Monotone τ) (hk : k < m) (hτk : τ k ≤ g)
    (hnle : ¬ i ≤ m - k) (him : i ≤ m) :
    vervaatRotateBreak τ g m k i = τ (i - (m - k)) + 1 - g := by
  rw [vervaatRotateBreak, ite_eq_right hnle, ite_eq_left him]
  have hidx : i - (m - k) ≤ k := by omega
  have hτ : τ (i - (m - k)) ≤ g := (hτmono hidx).trans hτk
  exact min_eq_right (by linarith)

private lemma vervaatRotateBreak_m {τ : ℕ → ℝ} {g : ℝ} {m k : ℕ}
    (hτ0 : τ 0 = 0) (hτm : τ m = 1) (hk : k < m) (hτk : τ k ≤ g)
    (hg1 : g ≤ 1) : vervaatRotateBreak τ g m k m = τ k + 1 - g := by
  by_cases hk0 : k = 0
  · subst k
    rw [vervaatRotateBreak, ite_eq_left (by omega : m ≤ m - 0)]
    simpa [Nat.zero_add, hτ0, hτm] using
      max_eq_right (sub_nonneg.mpr hg1 : 0 ≤ (1 : ℝ) - g)
  · rw [vervaatRotateBreak, ite_eq_right (by omega : ¬ m ≤ m - k), ite_eq_left le_rfl]
    have hidx : m - (m - k) = k := by omega
    rw [hidx]
    exact min_eq_right (by linarith)

private lemma vervaatRotateBreak_succ_m (τ : ℕ → ℝ) (g : ℝ) (m k : ℕ)
    (hk : k < m) : vervaatRotateBreak τ g m k (m + 1) = 1 := by
  rw [vervaatRotateBreak, ite_eq_right (by omega : ¬ m + 1 ≤ m - k),
    ite_eq_right (by omega : ¬ m + 1 ≤ m)]

private lemma vervaatRotateBreak_mono {τ : ℕ → ℝ} {g : ℝ} {m k : ℕ}
    (hτmono : Monotone τ) (hτ0 : τ 0 = 0) (hτm : τ m = 1)
    (hk : k < m) (hτk : τ k ≤ g) (hg1 : g ≤ 1) (hτk1 : g < τ (k + 1)) :
    Monotone (vervaatRotateBreak τ g m k) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi0 : i = 0
  · subst i
    rw [vervaatRotateBreak_zero τ g m k hτk]
    have hmk1 : 1 ≤ m - k := by omega
    have hearly : vervaatRotateBreak τ g m k 1 = τ (k + 1) - g :=
      vervaatRotateBreak_early hτmono hτk1 (by omega) hmk1
    rw [hearly]
    exact (sub_pos.mpr hτk1).le
  · have hi_pos : 1 ≤ i := by omega
    by_cases hltmk : i < m - k
    · rw [vervaatRotateBreak_early hτmono hτk1 hi_pos (by omega),
        vervaatRotateBreak_early hτmono hτk1 (by omega : 1 ≤ i + 1) (by omega)]
      exact sub_le_sub_right (hτmono (by omega : k + i ≤ k + (i + 1))) g
    · have himk : m - k ≤ i := le_of_not_gt hltmk
      by_cases hltm : i < m
      · by_cases heqm : i = m - k
        · subst i
          rw [vervaatRotateBreak_at_mk hk hτm hg1]
          have hlate : vervaatRotateBreak τ g m k (m - k + 1) =
              τ (m - k + 1 - (m - k)) + 1 - g :=
            vervaatRotateBreak_late hτmono hk hτk (by omega) (by omega)
          have hidx : m - k + 1 - (m - k) = 1 := by omega
          rw [hlate, hidx]
          have hτ1 : 0 ≤ τ 1 := by
            simpa [hτ0] using hτmono (Nat.zero_le 1)
          linarith
        · have hgtmk : m - k < i := by omega
          have hσi := vervaatRotateBreak_late (i := i) hτmono hk hτk (by omega) (by omega)
          have hσi1 := vervaatRotateBreak_late (i := i + 1) hτmono hk hτk (by omega) (by omega)
          rw [hσi, hσi1]
          have hτle := hτmono (show i - (m - k) ≤ i + 1 - (m - k) by omega)
          linarith
      · have hm_le_i : m ≤ i := le_of_not_gt hltm
        by_cases heqm : i = m
        · subst i
          rw [vervaatRotateBreak_m hτ0 hτm hk hτk hg1,
            vervaatRotateBreak_succ_m τ g m k hk]
          linarith
        · have hmi : m < i := by omega
          rw [show vervaatRotateBreak τ g m k i = 1 by
                rw [vervaatRotateBreak, ite_eq_right (by omega : ¬ i ≤ m - k),
                  ite_eq_right (by omega : ¬ i ≤ m)]]
          rw [show vervaatRotateBreak τ g m k (i + 1) = 1 by
                rw [vervaatRotateBreak, ite_eq_right (by omega : ¬ i + 1 ≤ m - k),
                  ite_eq_right (by omega : ¬ i + 1 ≤ m)]]

private lemma vervaatD_apply (f : D 1 ℝ) (t : Icc (0 : ℝ) 1) :
    vervaatD f t =
      if (vervaatTime f : ℝ) + (t : ℝ) ≤ 1 then
        f (projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ))) - ⨅ s, f s
      else
        f (projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ) - 1)) +
          f 1 - (⨅ s, f s) - f 0 := rfl

private lemma vervaatD_apply_le (f : D 1 ℝ) {t : Icc (0 : ℝ) 1}
    (ht : (vervaatTime f : ℝ) + (t : ℝ) ≤ 1) :
    vervaatD f t =
      f (projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ))) - ⨅ s, f s := by
  rw [vervaatD_apply, ite_eq_left ht]

private lemma vervaatD_apply_one_le (f : D 1 ℝ) (h0 : f 0 = 0) (h1 : f 1 = 0)
    {t : Icc (0 : ℝ) 1} (ht : 1 ≤ (vervaatTime f : ℝ) + (t : ℝ)) :
    vervaatD f t =
      f (projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ) - 1)) -
        ⨅ s, f s := by
  rw [vervaatD_apply]
  by_cases hle : (vervaatTime f : ℝ) + (t : ℝ) ≤ 1
  · have heq : (vervaatTime f : ℝ) + (t : ℝ) = 1 := le_antisymm hle ht
    rw [ite_eq_left hle]
    have hp1 : projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ)) =
        (1 : Icc (0 : ℝ) 1) := by
      rw [heq]
      simp
    have hp0 : projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ) - 1) =
        (0 : Icc (0 : ℝ) 1) := by
      have harg : (vervaatTime f : ℝ) + (t : ℝ) - 1 = 0 := by linarith
      rw [harg]
      simp
    rw [hp1, hp0, h1, h0]
  · rw [ite_eq_right hle, h1, h0]
    ring

private lemma vervaatD_eq_sub_inf_of_vervaatTime_eq_one (f : D 1 ℝ)
    (h0 : f 0 = 0) (h1 : f 1 = 0) (hg : (vervaatTime f : ℝ) = 1)
    (t : Icc (0 : ℝ) 1) :
    vervaatD f t = f t - ⨅ s, f s := by
  by_cases ht0 : (t : ℝ) = 0
  · have ht_eq : t = (0 : Icc (0 : ℝ) 1) := Subtype.ext ht0
    have hle : (vervaatTime f : ℝ) + (t : ℝ) ≤ 1 := by rw [hg, ht0]; norm_num
    rw [vervaatD_apply_le f hle]
    have hp1 : projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ)) =
        (1 : Icc (0 : ℝ) 1) := by
      have harg : (vervaatTime f : ℝ) + (t : ℝ) = 1 := by rw [hg, ht0]; norm_num
      rw [harg]
      simp
    rw [hp1, ht_eq, h1, h0]
  · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have hge : 1 ≤ (vervaatTime f : ℝ) + (t : ℝ) := by
      rw [hg]
      linarith
    rw [vervaatD_apply_one_le f h0 h1 hge]
    have hproj : projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ) - 1) = t := by
      apply Subtype.ext
      change (projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ) - 1) : ℝ) = (t : ℝ)
      have harg : (vervaatTime f : ℝ) + (t : ℝ) - 1 = (t : ℝ) := by
        rw [hg]
        ring
      rw [harg, projIcc_of_mem zero_le_one t.2]
    rw [hproj]

private lemma abs_vervaatD_sub_le_nonwrap {f : D 1 ℝ} {r : ℝ} {τ : ℕ → ℝ} {m l : ℕ}
    (hosc : ∀ i < m, ∀ s t : Icc (0 : ℝ) 1,
      (s : ℝ) ∈ Ico (τ i) (τ (i + 1)) →
      (t : ℝ) ∈ Ico (τ i) (τ (i + 1)) → |f s - f t| ≤ 2 * r)
    (hl : l < m) {s t : Icc (0 : ℝ) 1}
    (hs1 : (vervaatTime f : ℝ) + (s : ℝ) < 1)
    (ht1 : (vervaatTime f : ℝ) + (t : ℝ) < 1)
    (hs_lo : τ l ≤ (vervaatTime f : ℝ) + (s : ℝ))
    (hs_hi : (vervaatTime f : ℝ) + (s : ℝ) < τ (l + 1))
    (ht_lo : τ l ≤ (vervaatTime f : ℝ) + (t : ℝ))
    (ht_hi : (vervaatTime f : ℝ) + (t : ℝ) < τ (l + 1)) :
    |vervaatD f s - vervaatD f t| ≤ 2 * r := by
  let u : Icc (0 : ℝ) 1 :=
    ⟨(vervaatTime f : ℝ) + (s : ℝ),
      add_nonneg (vervaatTime f).2.1 s.2.1, hs1.le⟩
  let v : Icc (0 : ℝ) 1 :=
    ⟨(vervaatTime f : ℝ) + (t : ℝ),
      add_nonneg (vervaatTime f).2.1 t.2.1, ht1.le⟩
  have hproj_u : projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (s : ℝ)) = u := by
    apply Subtype.ext
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one u.2)
  have hproj_v : projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ)) = v := by
    apply Subtype.ext
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one v.2)
  have hDu : vervaatD f s = f u - ⨅ x, f x := by
    rw [vervaatD_apply_le f hs1.le, hproj_u]
  have hDv : vervaatD f t = f v - ⨅ x, f x := by
    rw [vervaatD_apply_le f ht1.le, hproj_v]
  have hdiff : (f u - ⨅ x, f x) - (f v - ⨅ x, f x) = f u - f v := by ring
  calc
    |vervaatD f s - vervaatD f t| = |f u - f v| := by rw [hDu, hDv, hdiff]
    _ ≤ 2 * r := hosc l hl u v ⟨hs_lo, hs_hi⟩ ⟨ht_lo, ht_hi⟩

private lemma abs_vervaatD_sub_le_wrap {f : D 1 ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0)
    {r : ℝ} {τ : ℕ → ℝ} {m l : ℕ}
    (hosc : ∀ i < m, ∀ s t : Icc (0 : ℝ) 1,
      (s : ℝ) ∈ Ico (τ i) (τ (i + 1)) →
      (t : ℝ) ∈ Ico (τ i) (τ (i + 1)) → |f s - f t| ≤ 2 * r)
    (hl : l < m) {s t : Icc (0 : ℝ) 1}
    (hs1 : 1 ≤ (vervaatTime f : ℝ) + (s : ℝ))
    (ht1 : 1 ≤ (vervaatTime f : ℝ) + (t : ℝ))
    (hs_lo : τ l ≤ (vervaatTime f : ℝ) + (s : ℝ) - 1)
    (hs_hi : (vervaatTime f : ℝ) + (s : ℝ) - 1 < τ (l + 1))
    (ht_lo : τ l ≤ (vervaatTime f : ℝ) + (t : ℝ) - 1)
    (ht_hi : (vervaatTime f : ℝ) + (t : ℝ) - 1 < τ (l + 1)) :
    |vervaatD f s - vervaatD f t| ≤ 2 * r := by
  let u : Icc (0 : ℝ) 1 :=
    ⟨(vervaatTime f : ℝ) + (s : ℝ) - 1,
      by linarith, by linarith [(vervaatTime f).2.2, s.2.2]⟩
  let v : Icc (0 : ℝ) 1 :=
    ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
      by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩
  have hproj_u : projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (s : ℝ) - 1) = u := by
    apply Subtype.ext
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one u.2)
  have hproj_v : projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ) - 1) = v := by
    apply Subtype.ext
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one v.2)
  have hDu : vervaatD f s = f u - ⨅ x, f x := by
    rw [vervaatD_apply_one_le f h0 h1 hs1, hproj_u]
  have hDv : vervaatD f t = f v - ⨅ x, f x := by
    rw [vervaatD_apply_one_le f h0 h1 ht1, hproj_v]
  have hdiff : (f u - ⨅ x, f x) - (f v - ⨅ x, f x) = f u - f v := by ring
  calc
    |vervaatD f s - vervaatD f t| = |f u - f v| := by rw [hDu, hDv, hdiff]
    _ ≤ 2 * r := hosc l hl u v ⟨hs_lo, hs_hi⟩ ⟨ht_lo, ht_hi⟩

/-- The Vervaat transform of a path vanishing at both ends needs at most one more interval. -/
theorem OscCover.vervaatD {f : D 1 ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0) {r : ℝ} {m : ℕ}
    (h : OscCover f r m) : OscCover (vervaatD f) r (m + 1) := by
  rcases h with ⟨τ, hτmono, hτ0, hτm, hosc⟩
  have hmpos : 0 < m := by
    by_contra hm
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    rw [hm0] at hτm
    linarith
  have hg_nonneg : 0 ≤ (vervaatTime f : ℝ) := (vervaatTime f).2.1
  have hg_le_one : (vervaatTime f : ℝ) ≤ 1 := (vervaatTime f).2.2
  rcases lt_or_eq_of_le hg_le_one with hg_lt | hg_eq
  · have hex : ∃ j : ℕ, (vervaatTime f : ℝ) < τ j :=
      ⟨m, by rw [hτm]; exact hg_lt⟩
    let j : ℕ := Nat.find hex
    have hj_spec : (vervaatTime f : ℝ) < τ j := Nat.find_spec hex
    have hj_le_m : j ≤ m := Nat.find_min' hex (by rw [hτm]; exact hg_lt)
    have hj_pos : 0 < j := by
      by_contra hnot
      have hj0 : j = 0 := Nat.eq_zero_of_not_pos hnot
      rw [hj0, hτ0] at hj_spec
      linarith
    let k : ℕ := j - 1
    have hk1 : k + 1 = j := by omega
    have hk_lt_m : k < m := by omega
    have hτk_le_g : τ k ≤ (vervaatTime f : ℝ) := by
      apply le_of_not_gt
      intro hgt
      exact Nat.find_min hex (by omega : k < j) hgt
    have hg_lt_τk1 : (vervaatTime f : ℝ) < τ (k + 1) := by
      simpa [hk1] using hj_spec
    let σ : ℕ → ℝ := vervaatRotateBreak τ (vervaatTime f : ℝ) m k
    have hσ0 : σ 0 = 0 := vervaatRotateBreak_zero τ _ m k hτk_le_g
    have hσsucc : σ (m + 1) = 1 := vervaatRotateBreak_succ_m τ _ m k hk_lt_m
    have hσmono : Monotone σ :=
      vervaatRotateBreak_mono hτmono hτ0 hτm hk_lt_m hτk_le_g hg_le_one hg_lt_τk1
    refine ⟨σ, hσmono, hσ0, hσsucc, ?_⟩
    intro i hi s t hs ht
    rw [Set.mem_Ico] at hs ht
    by_cases hltmk : i < m - k
    · have himk1 : i + 1 ≤ m - k := by omega
      have hσi1 : σ (i + 1) = τ (k + (i + 1)) - (vervaatTime f : ℝ) :=
        vervaatRotateBreak_early hτmono hg_lt_τk1 (by omega : 1 ≤ i + 1) himk1
      have hσlo : τ (k + i) - (vervaatTime f : ℝ) ≤ σ i :=
        vervaatRotateBreak_early_ge τ _ m k i (by omega : i ≤ m - k)
      have hidx_le_m : k + (i + 1) ≤ m := by omega
      have hτ_upper : τ (k + (i + 1)) ≤ 1 := by
        rw [← hτm]
        exact hτmono hidx_le_m
      have hsl := hs.2
      rw [hσi1] at hsl
      have ht_l := ht.2
      rw [hσi1] at ht_l
      have hs1 : (vervaatTime f : ℝ) + (s : ℝ) < 1 := by linarith
      have ht1 : (vervaatTime f : ℝ) + (t : ℝ) < 1 := by linarith
      have hs_lo : τ (k + i) ≤ (vervaatTime f : ℝ) + (s : ℝ) := by linarith [hs.1, hσlo]
      have ht_lo : τ (k + i) ≤ (vervaatTime f : ℝ) + (t : ℝ) := by linarith [ht.1, hσlo]
      have hs_hi : (vervaatTime f : ℝ) + (s : ℝ) < τ (k + (i + 1)) := by linarith
      have ht_hi : (vervaatTime f : ℝ) + (t : ℝ) < τ (k + (i + 1)) := by linarith
      exact abs_vervaatD_sub_le_nonwrap hosc (by omega : k + i < m) hs1 ht1
        hs_lo hs_hi ht_lo ht_hi
    · by_cases hltm : i < m
      · have himk : m - k ≤ i := le_of_not_gt hltmk
        let l : ℕ := i - (m - k)
        have hl_lt_m : l < m := by omega
        have hσ_lo_eq : σ i = τ l + 1 - (vervaatTime f : ℝ) := by
          by_cases heq : i = m - k
          · rw [heq, show l = 0 by omega, hτ0, zero_add]
            exact vervaatRotateBreak_at_mk hk_lt_m hτm hg_le_one
          · exact vervaatRotateBreak_late hτmono hk_lt_m hτk_le_g (by omega) (by omega)
        have hσ_succ_eq : σ (i + 1) = τ (l + 1) + 1 - (vervaatTime f : ℝ) := by
          have hlate := vervaatRotateBreak_late (τ := τ) (g := (vervaatTime f : ℝ))
            (m := m) (k := k) (i := i + 1) hτmono hk_lt_m hτk_le_g (by omega) (by omega)
          have hidx : (i + 1) - (m - k) = l + 1 := by omega
          simpa [hidx] using hlate
        have hsl := hs.1
        rw [hσ_lo_eq] at hsl
        have hsu := hs.2
        rw [hσ_succ_eq] at hsu
        have htl := ht.1
        rw [hσ_lo_eq] at htl
        have htu := ht.2
        rw [hσ_succ_eq] at htu
        have hτl_nonneg : 0 ≤ τ l := by
          simpa [hτ0] using hτmono (Nat.zero_le l)
        have hs1 : 1 ≤ (vervaatTime f : ℝ) + (s : ℝ) := by linarith
        have ht1 : 1 ≤ (vervaatTime f : ℝ) + (t : ℝ) := by linarith
        have hs_lo : τ l ≤ (vervaatTime f : ℝ) + (s : ℝ) - 1 := by linarith
        have ht_lo : τ l ≤ (vervaatTime f : ℝ) + (t : ℝ) - 1 := by linarith
        have hs_hi : (vervaatTime f : ℝ) + (s : ℝ) - 1 < τ (l + 1) := by linarith
        have ht_hi : (vervaatTime f : ℝ) + (t : ℝ) - 1 < τ (l + 1) := by linarith
        exact abs_vervaatD_sub_le_wrap h0 h1 hosc hl_lt_m hs1 ht1
          hs_lo hs_hi ht_lo ht_hi
      · have hi_eq : i = m := by omega
        subst i
        have hσm : σ m = τ k + 1 - (vervaatTime f : ℝ) :=
          vervaatRotateBreak_m hτ0 hτm hk_lt_m hτk_le_g hg_le_one
        have hσm1 : σ (m + 1) = 1 := vervaatRotateBreak_succ_m τ _ m k hk_lt_m
        have hsl := hs.1
        rw [hσm] at hsl
        have hsu := hs.2
        rw [hσm1] at hsu
        have htl := ht.1
        rw [hσm] at htl
        have htu := ht.2
        rw [hσm1] at htu
        have hτk_nonneg : 0 ≤ τ k := by
          simpa [hτ0] using hτmono (Nat.zero_le k)
        have hs1 : 1 ≤ (vervaatTime f : ℝ) + (s : ℝ) := by linarith
        have ht1 : 1 ≤ (vervaatTime f : ℝ) + (t : ℝ) := by linarith
        have hs_lo : τ k ≤ (vervaatTime f : ℝ) + (s : ℝ) - 1 := by linarith
        have ht_lo : τ k ≤ (vervaatTime f : ℝ) + (t : ℝ) - 1 := by linarith
        have hs_hi : (vervaatTime f : ℝ) + (s : ℝ) - 1 < τ (k + 1) := by linarith
        have ht_hi : (vervaatTime f : ℝ) + (t : ℝ) - 1 < τ (k + 1) := by linarith
        exact abs_vervaatD_sub_le_wrap h0 h1 hosc hk_lt_m hs1 ht1
          hs_lo hs_hi ht_lo ht_hi
  · let σ : ℕ → ℝ := fun i => if i ≤ m then τ i else 1
    have hσ0 : σ 0 = 0 := by simp [σ, hτ0]
    have hσm1 : σ (m + 1) = 1 := by simp [σ]
    have hσmono : Monotone σ := by
      apply monotone_nat_of_le_succ
      intro i
      by_cases him : i < m
      · have hi_le : i ≤ m := Nat.le_of_lt him
        have hi1_le : i + 1 ≤ m := Nat.succ_le_of_lt him
        rw [show σ i = τ i from ite_eq_left hi_le,
          show σ (i + 1) = τ (i + 1) from ite_eq_left hi1_le]
        exact hτmono (Nat.le_succ i)
      · by_cases heqm : i = m
        · subst i
          rw [show σ m = τ m from ite_eq_left le_rfl,
            show σ (m + 1) = 1 from ite_eq_right (by omega : ¬ m + 1 ≤ m), hτm]
        · rw [show σ i = 1 from ite_eq_right (by omega : ¬ i ≤ m),
            show σ (i + 1) = 1 from ite_eq_right (by omega : ¬ i + 1 ≤ m)]
    refine ⟨σ, hσmono, hσ0, hσm1, ?_⟩
    intro i hi s t hs ht
    by_cases him : i < m
    · have hi_le : i ≤ m := Nat.le_of_lt him
      have hi1_le : i + 1 ≤ m := Nat.succ_le_of_lt him
      have hσi : σ i = τ i := ite_eq_left hi_le
      have hσi1 : σ (i + 1) = τ (i + 1) := ite_eq_left hi1_le
      rw [Set.mem_Ico, hσi, hσi1] at hs ht
      have hDs : BGW.Skorokhod.vervaatD f s = f s - ⨅ x, f x :=
        vervaatD_eq_sub_inf_of_vervaatTime_eq_one f h0 h1 hg_eq s
      have hDt : BGW.Skorokhod.vervaatD f t = f t - ⨅ x, f x :=
        vervaatD_eq_sub_inf_of_vervaatTime_eq_one f h0 h1 hg_eq t
      rw [hDs, hDt]
      have hdiff : (f s - ⨅ x, f x) - (f t - ⨅ x, f x) = f s - f t := by ring
      rw [hdiff]
      exact hosc i him s t hs ht
    · have hi_eq : i = m := by omega
      subst i
      have hσm : σ m = 1 := by simp [σ, hτm]
      have hσm' : σ (m + 1) = 1 := by simp [σ]
      rw [Set.mem_Ico, hσm, hσm'] at hs
      linarith [hs.1, hs.2]

end LevyMaps
