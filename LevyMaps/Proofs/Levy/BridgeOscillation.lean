module

public import LevyMaps.Proofs.Levy.BridgePrefix
public import BGW.Skorokhod.ShiftIncrement
public import LevyMaps.Proofs.Levy.Oscillation

/-! # Partitions with small oscillation for the bridge -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod Filter
open scoped NNReal ENNReal Topology

private noncomputable def bridgeOscTime (j : ℕ) : ℝ≥0 :=
  ⟨1 / 2 - 1 / (j + 3 : ℝ), by
    have hj : (0 : ℝ) < j + 3 := by positivity
    have hj3 : (3 : ℝ) ≤ j + 3 := by exact_mod_cast (show 3 ≤ j + 3 by omega)
    have hi : 1 / (j + 3 : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hj3
    linarith⟩

private lemma bridgeOscTime_pos (j : ℕ) : 0 < bridgeOscTime j := by
  change 0 < 1 / 2 - 1 / (j + 3 : ℝ)
  have hj : (0 : ℝ) < j + 3 := by positivity
  have hj3 : (3 : ℝ) ≤ j + 3 := by exact_mod_cast (show 3 ≤ j + 3 by omega)
  have hi : 1 / (j + 3 : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hj3
  linarith

private lemma bridgeOscTime_lt_half (j : ℕ) : (bridgeOscTime j : ℝ) < 1 / 2 := by
  change 1 / 2 - 1 / (j + 3 : ℝ) < 1 / 2
  have : (0 : ℝ) < 1 / (j + 3 : ℝ) := by positivity
  linarith

private lemma monotone_bridgeOscTime : Monotone bridgeOscTime := by
  intro j l hjl
  apply NNReal.coe_le_coe.mp
  change 1 / 2 - 1 / (j + 3 : ℝ) ≤ 1 / 2 - 1 / (l + 3 : ℝ)
  have hjl' : (j + 3 : ℝ) ≤ l + 3 := by exact_mod_cast (show j + 3 ≤ l + 3 by omega)
  have hi := one_div_le_one_div_of_le (show (0 : ℝ) < j + 3 by positivity) hjl'
  linarith

private lemma exists_bridgeOscTime_ge {b : ℝ} (_hb0 : 0 ≤ b) (hb : b < 1 / 2) :
    ∃ j, b ≤ bridgeOscTime j := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (K := ℝ) (sub_pos.mpr hb)
  refine ⟨j, ?_⟩
  change b ≤ 1 / 2 - 1 / (j + 3 : ℝ)
  have hmono : 1 / (j + 3 : ℝ) ≤ 1 / (j + 1 : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show j + 1 ≤ j + 3 by omega)
  change 1 / (j + 1 : ℝ) < 1 / 2 - b at hj
  linarith

/-- Centered increments after time `1/2`, restricted to a duration `b`. -/
private noncomputable def bridgeIncrement (b : ℝ≥0) (hb : (1 / 2 : ℝ) + b ≤ 1)
    (f : D 1 ℝ) : D (b : ℝ) ℝ :=
  BGW.Skorokhod.restrict (show (b : ℝ) ≤ 1 - 1 / 2 by linarith)
    (BGW.Skorokhod.shiftIncrement (T := 1) (s := 1 / 2) (by norm_num) (by norm_num) f)

private lemma measurable_bridgeIncrement (b : ℝ≥0) (hb : (1 / 2 : ℝ) + b ≤ 1) :
    Measurable (bridgeIncrement b hb) :=
  (BGW.Skorokhod.measurable_restrict _).comp
    (BGW.Skorokhod.measurable_shiftIncrement (by norm_num) (by norm_num))

private lemma bridgeIncrement_apply (b : ℝ≥0) (hb : (1 / 2 : ℝ) + b ≤ 1)
    (f : D 1 ℝ) (t : Set.Icc (0 : ℝ) (b : ℝ)) :
    bridgeIncrement b hb f t =
      f ⟨1 / 2 + (t : ℝ), add_nonneg (by norm_num) t.2.1, by linarith [t.2.2]⟩ -
        f ⟨1 / 2, by norm_num, by norm_num⟩ := rfl

private noncomputable abbrev bridgeHalf : ℝ≥0 := ⟨1 / 2, by norm_num⟩

private noncomputable def prefixIncrement (b : ℝ≥0)
    (g : D ((bridgeHalf + b : ℝ≥0) : ℝ) ℝ) : D (b : ℝ) ℝ :=
  BGW.Skorokhod.restrict
    (show (b : ℝ) ≤ ((bridgeHalf + b : ℝ≥0) : ℝ) - 1 / 2 by
      change (b : ℝ) ≤ 1 / 2 + b - 1 / 2
      ring_nf
      exact le_rfl)
    (BGW.Skorokhod.shiftIncrement (T := ((bridgeHalf + b : ℝ≥0) : ℝ)) (s := 1 / 2)
      (by norm_num) (by change (1 / 2 : ℝ) ≤ 1 / 2 + b; linarith [b.coe_nonneg]) g)

private lemma measurable_prefixIncrement (b : ℝ≥0) : Measurable (prefixIncrement b) :=
  (BGW.Skorokhod.measurable_restrict _).comp
    (BGW.Skorokhod.measurable_shiftIncrement (by norm_num)
      (by change (1 / 2 : ℝ) ≤ 1 / 2 + b; linarith [b.coe_nonneg]))

private lemma bridgeIncrement_eq_prefix (b : ℝ≥0) (hb : (1 / 2 : ℝ) + b ≤ 1) (f : D 1 ℝ) :
    bridgeIncrement b hb f = prefixIncrement b (BGW.Skorokhod.restrict hb f) := rfl

private lemma map_bridgeIncrement {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → DLoc} {Q : Measure (D 1 ℝ)} (hXm : Measurable X) (hQ : IsBridgeLaw X P Q)
    (b : ℝ≥0) (hb : (1 / 2 : ℝ) + b < 1) :
    Q.map (bridgeIncrement b hb.le) =
      (P.withDensity (bridgeWeight X P (bridgeHalf + b))).map
        (fun ω => DLoc.restrict b (DLoc.shift bridgeHalf (X ω))) := by
  have ha0 : 0 < bridgeHalf + b := by
    change (0 : ℝ) < 1 / 2 + (b : ℝ)
    positivity
  have ha1 : bridgeHalf + b < 1 := by exact_mod_cast hb
  have ha1real : (((bridgeHalf + b : ℝ≥0) : ℝ)) < 1 := by exact_mod_cast ha1
  have hrestr : Measurable (BGW.Skorokhod.restrict (E := ℝ) ha1real.le) :=
    BGW.Skorokhod.measurable_restrict _
  calc
    Q.map (bridgeIncrement b hb.le) =
        Q.map ((prefixIncrement b) ∘ (BGW.Skorokhod.restrict ha1real.le)) := by
          apply Measure.map_congr
          filter_upwards with f
          exact bridgeIncrement_eq_prefix b ha1real.le f
    _ = (Q.map (BGW.Skorokhod.restrict ha1real.le)).map (prefixIncrement b) :=
      (Measure.map_map (measurable_prefixIncrement b) hrestr).symm
    _ = (bridgePrefixLaw X P (bridgeHalf + b)).map (prefixIncrement b) := by
      rw [hQ.prefix_law (bridgeHalf + b) (by exact_mod_cast hb) ha0]
      rfl
    _ = (P.withDensity (bridgeWeight X P (bridgeHalf + b))).map
          ((prefixIncrement b) ∘ (fun ω => DLoc.restrict (bridgeHalf + b) (X ω))) := by
      unfold bridgePrefixLaw
      exact Measure.map_map (measurable_prefixIncrement b)
        ((DLoc.measurable_restrict (bridgeHalf + b)).comp hXm)
    _ = (P.withDensity (bridgeWeight X P (bridgeHalf + b))).map
        (fun ω => DLoc.restrict b (DLoc.shift bridgeHalf (X ω))) := by
      apply Measure.map_congr
      filter_upwards with ω
      ext t
      simp only [Function.comp_def, prefixIncrement, DLoc.restrict, DLoc.shift,
        BGW.Skorokhod.shiftIncrement, BGW.Skorokhod.restrict, BGW.Skorokhod.coe_mk]
      congr 1

private lemma oscCover_restrict {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) {g : D b ℝ} {r : ℝ} {m : ℕ}
    (h : OscCover g r m) : OscCover (BGW.Skorokhod.restrict hab g) r m := by
  obtain ⟨τ, hτ, hτ0, hτm, hosc⟩ := h
  refine ⟨fun i => min (τ i) a, hτ.min monotone_const, by simp [hτ0, ha0], by simp [hτm, hab], ?_⟩
  intro i hi s t hs ht
  have hs' : (s : ℝ) ∈ Set.Ico (τ i) (τ (i + 1)) := by
    change (s : ℝ) ∈ Set.Ico (min (τ i) a) (min (τ (i + 1)) a) at hs
    by_cases hia : τ i ≤ a
    · rw [min_eq_left hia] at hs
      exact ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    · have hai : a ≤ τ i := le_of_not_ge hia
      rw [min_eq_right hai] at hs
      exact (not_lt_of_ge hs.1 (hs.2.trans_le (min_le_right _ _))).elim
  have ht' : (t : ℝ) ∈ Set.Ico (τ i) (τ (i + 1)) := by
    change (t : ℝ) ∈ Set.Ico (min (τ i) a) (min (τ (i + 1)) a) at ht
    by_cases hia : τ i ≤ a
    · rw [min_eq_left hia] at ht
      exact ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    · have hai : a ≤ τ i := le_of_not_ge hia
      rw [min_eq_right hai] at ht
      exact (not_lt_of_ge ht.1 (ht.2.trans_le (min_le_right _ _))).elim
  exact hosc i hi ⟨s.1, s.2.1, s.2.2.trans hab⟩ ⟨t.1, t.2.1, t.2.2.trans hab⟩ hs' ht'

private lemma bridgeIncrement_restrict {a b : ℝ≥0} (hab : a ≤ b)
    (ha : (1 / 2 : ℝ) + a ≤ 1) (hb : (1 / 2 : ℝ) + b ≤ 1) (f : D 1 ℝ) :
    bridgeIncrement a ha f =
      BGW.Skorokhod.restrict (NNReal.coe_le_coe.mp hab) (bridgeIncrement b hb f) := by
  ext t
  rfl

private lemma oscCover_bridgeIncrement_mono {a b : ℝ≥0} (hab : a ≤ b)
    (ha : (1 / 2 : ℝ) + a ≤ 1) (hb : (1 / 2 : ℝ) + b ≤ 1)
    {f : D 1 ℝ} {r : ℝ} {m : ℕ} (h : OscCover (bridgeIncrement b hb f) r m) :
    OscCover (bridgeIncrement a ha f) r m := by
  rw [bridgeIncrement_restrict hab ha hb]
  exact oscCover_restrict a.coe_nonneg (NNReal.coe_le_coe.mp hab) h

private lemma exists_terminal_oscillation (f : D 1 ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 / 2 ∧ ∀ s t : Set.Icc (0 : ℝ) 1,
      (s : ℝ) ∈ Set.Ico (1 / 2 + b) 1 → (t : ℝ) ∈ Set.Ico (1 / 2 + b) 1 →
        |f s - f t| ≤ 2 * r := by
  let top : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩
  have hnear : ∀ᶠ s in 𝓝[<] top, dist (f s) (Function.leftLim f top) < r :=
    ((isCadlag f).tendsto_nhdsLT_leftLim top).eventually (Metric.ball_mem_nhds _ hr)
  have hbot : (⟨0, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) < top := by
    change (0 : ℝ) < 1
    norm_num
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hbot).1 hnear
  let b : ℝ := (a : ℝ) / 2
  have hb0 : 0 ≤ b := div_nonneg a.2.1 (by norm_num)
  have hb : b < 1 / 2 := by
    have ha1 : (a : ℝ) < 1 := ha
    dsimp [b]
    linarith
  refine ⟨b, hb0, hb, ?_⟩
  intro s t hs ht
  have has : (a : ℝ) < (s : ℝ) := by
    have ha1 : (a : ℝ) < 1 := ha
    have hslow : 1 / 2 + b ≤ (s : ℝ) := hs.1
    dsimp [b] at hslow
    linarith
  have hat : (a : ℝ) < (t : ℝ) := by
    have ha1 : (a : ℝ) < 1 := ha
    have htlow : 1 / 2 + b ≤ (t : ℝ) := ht.1
    dsimp [b] at htlow
    linarith
  have hsne : s ∈ Set.Ioo a top := ⟨has, hs.2⟩
  have htne : t ∈ Set.Ioo a top := ⟨hat, ht.2⟩
  have hds := hsub hsne
  have hdt := hsub htne
  change dist (f s) (Function.leftLim f top) < r at hds
  change dist (f t) (Function.leftLim f top) < r at hdt
  rw [Real.dist_eq] at hds hdt
  calc
    |f s - f t| ≤ |f s - Function.leftLim f top| + |Function.leftLim f top - f t| :=
      abs_sub_le _ _ _
    _ = |f s - Function.leftLim f top| + |f t - Function.leftLim f top| := by
      rw [show Function.leftLim f top - f t = -(f t - Function.leftLim f top) by ring, abs_neg]
    _ ≤ 2 * r := by linarith

private lemma oscCover_concatenate (f : D 1 ℝ) {r b : ℝ} {k : ℕ} {τ σ : ℕ → ℝ}
    (_hb0 : 0 ≤ b) (hb : b < 1 / 2)
    (hτ : Monotone τ) (hτ0 : τ 0 = 0) (hτk : τ k = 1 / 2)
    (hσ : Monotone σ) (hσ0 : σ 0 = 0) (hσk : σ k = b)
    (hfirst : ∀ i < k, ∀ s t : Set.Icc (0 : ℝ) 1,
      (s : ℝ) ∈ Set.Ico (τ i) (τ (i + 1)) → (t : ℝ) ∈ Set.Ico (τ i) (τ (i + 1)) →
        |f s - f t| ≤ 2 * r)
    (hmiddle : ∀ i < k, ∀ s t : Set.Icc (0 : ℝ) 1,
      (s : ℝ) ∈ Set.Ico (1 / 2 + σ i) (1 / 2 + σ (i + 1)) →
      (t : ℝ) ∈ Set.Ico (1 / 2 + σ i) (1 / 2 + σ (i + 1)) → |f s - f t| ≤ 2 * r)
    (hlast : ∀ s t : Set.Icc (0 : ℝ) 1,
      (s : ℝ) ∈ Set.Ico (1 / 2 + b) 1 → (t : ℝ) ∈ Set.Ico (1 / 2 + b) 1 →
        |f s - f t| ≤ 2 * r) : OscCover f r (2 * k + 1) := by
  let ρ : ℕ → ℝ := fun i => if i ≤ k then τ i else if i ≤ 2 * k then 1 / 2 + σ (i - k) else 1
  have hσ_nonneg (i : ℕ) : 0 ≤ σ i := by rw [← hσ0]; exact hσ (Nat.zero_le i)
  have hρ_first {i : ℕ} (hi : i ≤ k) : ρ i = τ i := by simp [ρ, hi]
  have hρ_middle {i : ℕ} (hki : k ≤ i) (hi : i ≤ 2 * k) :
      ρ i = 1 / 2 + σ (i - k) := by
    rcases eq_or_lt_of_le hki with rfl | hki
    · simp [ρ, hτk, hσ0]
    · simp [ρ, not_le.mpr hki, hi]
  have hρ_last : ρ (2 * k + 1) = 1 := by
    have h1 : ¬2 * k + 1 ≤ k := by omega
    have h2 : ¬2 * k + 1 ≤ 2 * k := by omega
    simp [ρ, h1, h2]
  have hρ : Monotone ρ := by
    intro i j hij
    by_cases hi : i ≤ k
    · rw [hρ_first hi]
      by_cases hj : j ≤ k
      · rw [hρ_first hj]
        exact hτ hij
      · have hki : k ≤ j := le_of_not_ge hj
        by_cases hj2 : j ≤ 2 * k
        · rw [hρ_middle hki hj2]
          calc
            τ i ≤ τ k := hτ hi
            _ = 1 / 2 := hτk
            _ ≤ 1 / 2 + σ (j - k) := by linarith [hσ_nonneg (j - k)]
        · have hρj : ρ j = 1 := by simp [ρ, hj, hj2]
          rw [hρj]
          exact (hτ hi).trans_eq hτk |>.trans (by norm_num)
    · have hki : k ≤ i := le_of_not_ge hi
      have hkj : k ≤ j := hki.trans hij
      by_cases hj2 : j ≤ 2 * k
      · have hi2 : i ≤ 2 * k := hij.trans hj2
        rw [hρ_middle hki hi2, hρ_middle hkj hj2]
        exact add_le_add (le_refl (1 / 2 : ℝ)) (hσ (show i - k ≤ j - k by omega))
      · have hρj : ρ j = 1 := by simp [ρ, (not_le.mpr (lt_of_lt_of_le (lt_of_not_ge hi) hij)), hj2]
        rw [hρj]
        by_cases hi2 : i ≤ 2 * k
        · rw [hρ_middle hki hi2]
          have hle : σ (i - k) ≤ b := hσk ▸ hσ (by omega)
          linarith
        · have hρi : ρ i = 1 := by simp [ρ, hi, hi2]
          rw [hρi]
  refine ⟨ρ, hρ, by simp [hρ_first (Nat.zero_le k), hτ0], hρ_last, ?_⟩
  intro i hi s t hs ht
  have hi2 : i ≤ 2 * k := by omega
  by_cases hik : i < k
  · have hi1 : i + 1 ≤ k := by omega
    apply hfirst i hik s t
    · simpa only [hρ_first hik.le, hρ_first hi1] using hs
    · simpa only [hρ_first hik.le, hρ_first hi1] using ht
  · by_cases hi2lt : i < 2 * k
    · have hki : k ≤ i := le_of_not_gt hik
      have hσindex : i - k + 1 = i + 1 - k := by omega
      apply hmiddle (i - k) (by omega) s t
      · simpa only [hρ_middle hki hi2, hρ_middle (hki.trans (Nat.le_succ i)) (by omega),
          hσindex] using hs
      · simpa only [hρ_middle hki hi2, hρ_middle (hki.trans (Nat.le_succ i)) (by omega),
          hσindex] using ht
    · have hieq : i = 2 * k := by omega
      subst i
      apply hlast s t
      · have hs' := hs
        rw [hρ_middle (by omega) le_rfl, hρ_last, show 2 * k - k = k by omega, hσk] at hs'
        exact hs'
      · have ht' := ht
        rw [hρ_middle (by omega) le_rfl, hρ_last, show 2 * k - k = k by omega, hσk] at ht'
        exact ht'

private lemma measure_prefix_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → DLoc} {Q : Measure (D 1 ℝ)} (hXm : Measurable X) (hQ : IsBridgeLaw X P Q)
    {a : ℝ≥0} (ha0 : 0 < a) (ha1 : (a : ℝ) < 1) {B : Set (D (a : ℝ) ℝ)}
    (hB : MeasurableSet B) {M : ℝ≥0}
    (hM : bridgePrefixLaw X P a ≤ (M : ℝ≥0∞) • P.map fun ω => DLoc.restrict a (X ω)) :
    Q (BGW.Skorokhod.restrict ha1.le ⁻¹' B) ≤
      (M : ℝ≥0∞) * P {ω | DLoc.restrict a (X ω) ∈ B} := by
  calc
    Q (BGW.Skorokhod.restrict ha1.le ⁻¹' B) =
        (Q.map (BGW.Skorokhod.restrict ha1.le)) B :=
      (Measure.map_apply (BGW.Skorokhod.measurable_restrict _) hB).symm
    _ = bridgePrefixLaw X P a B := by rw [hQ.prefix_law a ha1 ha0]; rfl
    _ ≤ ((M : ℝ≥0∞) • P.map fun ω => DLoc.restrict a (X ω)) B :=
      (Measure.le_iff.mp hM) B hB
    _ = (M : ℝ≥0∞) * P {ω | DLoc.restrict a (X ω) ∈ B} := by
      rw [Measure.smul_apply, smul_eq_mul]
      have hmap : Measurable (fun ω => DLoc.restrict a (X ω)) :=
        (DLoc.measurable_restrict a).comp hXm
      rw [Measure.map_apply hmap hB]
      rfl

private lemma measure_increment_bad_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → DLoc} {Q : Measure (D 1 ℝ)} (hXm : Measurable X) (hQ : IsBridgeLaw X P Q)
    (b : ℝ≥0) (hb : (1 / 2 : ℝ) + b < 1) {B : Set (D (b : ℝ) ℝ)}
    (hB : MeasurableSet B) {M : ℝ≥0}
    (hM : (P.withDensity (bridgeWeight X P (bridgeHalf + b))).map
        (fun ω => DLoc.restrict b (DLoc.shift bridgeHalf (X ω))) ≤
      (M : ℝ≥0∞) • P.map fun ω => DLoc.restrict b (X ω)) :
    Q (bridgeIncrement b hb.le ⁻¹' B) ≤
      (M : ℝ≥0∞) * P {ω | DLoc.restrict b (X ω) ∈ B} := by
  calc
    Q (bridgeIncrement b hb.le ⁻¹' B) = (Q.map (bridgeIncrement b hb.le)) B :=
      (Measure.map_apply (measurable_bridgeIncrement b hb.le) hB).symm
    _ = ((P.withDensity (bridgeWeight X P (bridgeHalf + b))).map
        (fun ω => DLoc.restrict b (DLoc.shift bridgeHalf (X ω)))) B := by
      rw [map_bridgeIncrement hXm hQ b hb]
    _ ≤ ((M : ℝ≥0∞) • P.map fun ω => DLoc.restrict b (X ω)) B :=
      (Measure.le_iff.mp hM) B hB
    _ = (M : ℝ≥0∞) * P {ω | DLoc.restrict b (X ω) ∈ B} := by
      rw [Measure.smul_apply, smul_eq_mul]
      have hmap : Measurable (fun ω => DLoc.restrict b (X ω)) :=
        (DLoc.measurable_restrict b).comp hXm
      rw [Measure.map_apply hmap hB]
      rfl

private lemma eventually_two_pow_le_psi {T : LevyTriple} (hT : T.Admissible) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ n ≤ T.psi ((2 : ℝ) ^ n) := by
  have hp : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hratio : Tendsto (fun n : ℕ => T.psi ((2 : ℝ) ^ n) / (2 : ℝ) ^ n) atTop atTop := by
    simpa only [Function.comp_def] using (tendsto_psi_div_atTop hT).comp hp
  filter_upwards [hratio.eventually (eventually_ge_atTop 1)] with n hn
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have h := (le_div_iff₀ hpos).mp hn
  simpa using h

private lemma tendsto_psi_two_pow {T : LevyTriple} (hT : T.Admissible) :
    Tendsto (fun n : ℕ => T.psi ((2 : ℝ) ^ n)) atTop atTop := by
  refine tendsto_atTop_mono' atTop (eventually_two_pow_le_psi hT) ?_
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

private lemma tendsto_bridgeOscScale {T : LevyTriple} (hT : T.Admissible)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * δ) * T.psi ((2 : ℝ) ^ n)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_psi_two_pow hT)
  filter_upwards [eventually_two_pow_le_psi hT] with n hn
  have hψ : 0 ≤ T.psi ((2 : ℝ) ^ n) := (by positivity : (0 : ℝ) ≤ 2 ^ n).trans hn
  have hp : 1 ≤ (2 : ℝ) ^ (n * δ) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hδ.le)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hψ

/-- Almost surely, for all large `n`, the interval `[0, 1)` is a union of at most
`2^{nδ} ψ(2^n) - 2` intervals on which the bridge oscillates by at most `2 · 2^{-n}`. -/
theorem IsBridgeLaw.ae_eventually_oscCover {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hpos : 0 < transitionDensity X P 1 0) (hQ : IsBridgeLaw X P Q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ f : D 1 ℝ ∂Q, ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      (m : ℝ) + 2 ≤ (2 : ℝ) ^ (n * δ) * T.psi ((2 : ℝ) ^ n) ∧ OscCover f ((2 : ℝ)⁻¹ ^ n) m := by
  classical
  obtain ⟨C, r₀, hC, hr₀, hCbound⟩ := exists_measure_not_oscCover_le hT hX
  obtain ⟨M₁, hM₁⟩ := exists_bridgePrefixLaw_le hX hint hpos
    (s := bridgeHalf) (by change ((1 / 2 : ℝ≥0) < 1); norm_num)
  obtain ⟨M₂, hM₂⟩ := exists_map_shift_bridgeWeight_le hT hX hint hpos
    (s := bridgeHalf) (by change (0 : ℝ) < 1 / 2; norm_num)
  have hhalf1 : bridgeHalf < 1 := by change (1 / 2 : ℝ≥0) < 1; norm_num
  have hhalf1real : (bridgeHalf : ℝ) < 1 := by exact_mod_cast hhalf1
  let M : ℝ≥0 := M₁ + M₂
  have hM₁le : (M₁ : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
    exact_mod_cast (show M₁ ≤ M by simp [M])
  have hM₂le : (M₂ : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
    exact_mod_cast (show M₂ ≤ M by simp [M])
  let A : ℕ → ℝ := fun n => (2 : ℝ) ^ (n * δ) * T.psi ((2 : ℝ) ^ n)
  let r : ℕ → ℝ := fun n => (2 : ℝ)⁻¹ ^ n
  let k : ℕ → ℕ := fun n => ⌈A n / 4⌉₊ + 1
  let good : ℕ → Prop := fun n => r n ≤ r₀ ∧ 14 ≤ A n ∧ 0 ≤ T.psi ((2 : ℝ) ^ n)
  have hkpos (n : ℕ) : 0 < k n := by dsimp [k]; omega
  let B : (n : ℕ) → (b : ℝ≥0) → Set (D (b : ℝ) ℝ) := fun n b =>
    if h : good n ∧ 0 < b ∧ b ≤ 1 then
      Classical.choose (hCbound (r n) (by positivity) h.1.1 b h.2.1 h.2.2 (k n) (hkpos n))
    else ∅
  have hBspec (n : ℕ) (b : ℝ≥0) (hg : good n) (hb : 0 < b) (hb1 : b ≤ 1) :
      MeasurableSet (B n b) ∧
      P {ω | DLoc.restrict b (X ω) ∈ B n b} ≤
        ENNReal.ofReal (C * T.psi ((2 : ℝ) ^ n) / k n) ∧
      ∀ g ∉ B n b, OscCover g (r n) (k n) := by
    have h : good n ∧ 0 < b ∧ b ≤ 1 := ⟨hg, hb, hb1⟩
    simp only [B, dite_eq_left h]
    simpa only [r, inv_pow, inv_inv] using
      (Classical.choose_spec (hCbound (r n) (by positivity) hg.1 b hb hb1 (k n) (hkpos n)))
  have hk_bounds (n : ℕ) (hg : good n) :
      2 * (k n : ℝ) + 3 ≤ A n ∧
        C * T.psi ((2 : ℝ) ^ n) / k n ≤ 4 * C * ((2 : ℝ) ^ (n * δ))⁻¹ := by
    have hA : 0 ≤ A n := le_trans (by norm_num) hg.2.1
    have hψ : 0 ≤ T.psi ((2 : ℝ) ^ n) := hg.2.2
    have hkl : A n / 4 ≤ (k n : ℝ) := by
      calc
        A n / 4 ≤ (⌈A n / 4⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (k n : ℝ) := by
          dsimp [k]
          exact_mod_cast Nat.le_succ (⌈A n / 4⌉₊)
    have hku : (k n : ℝ) < A n / 4 + 2 := by
      have h := Nat.ceil_lt_add_one (show 0 ≤ A n / 4 by positivity)
      dsimp [k]
      push_cast
      linarith
    have hkA : 2 * (k n : ℝ) + 3 ≤ A n := by nlinarith [hg.2.1]
    have hkR : (0 : ℝ) < k n := by exact_mod_cast hkpos n
    have hp : (0 : ℝ) < (2 : ℝ) ^ (n * δ) := Real.rpow_pos_of_pos (by norm_num) _
    have hdiv : T.psi ((2 : ℝ) ^ n) / k n ≤ 4 * ((2 : ℝ) ^ (n * δ))⁻¹ := by
      rw [div_le_iff₀ hkR]
      calc
        T.psi ((2 : ℝ) ^ n) = (4 * ((2 : ℝ) ^ (n * δ))⁻¹) * (A n / 4) := by
          dsimp [A]
          field_simp [ne_of_gt hp]
        _ ≤ (4 * ((2 : ℝ) ^ (n * δ))⁻¹) * k n :=
          mul_le_mul_of_nonneg_left hkl (by positivity)
    refine ⟨hkA, ?_⟩
    calc
      C * T.psi ((2 : ℝ) ^ n) / k n = C * (T.psi ((2 : ℝ) ^ n) / k n) := by ring
      _ ≤ C * (4 * ((2 : ℝ) ^ (n * δ))⁻¹) := mul_le_mul_of_nonneg_left hdiv hC.le
      _ = 4 * C * ((2 : ℝ) ^ (n * δ))⁻¹ := by ring
  have hbtime (j : ℕ) : (1 / 2 : ℝ) + bridgeOscTime j < 1 := by
    have := bridgeOscTime_lt_half j
    linarith
  have htime1 (j : ℕ) : bridgeOscTime j ≤ 1 := by
    have := bridgeOscTime_lt_half j
    exact_mod_cast (show (bridgeOscTime j : ℝ) ≤ 1 by linarith)
  let bad₁ : ℕ → Set (D 1 ℝ) := fun n =>
    BGW.Skorokhod.restrict (show (1 / 2 : ℝ) ≤ 1 by norm_num) ⁻¹' B n bridgeHalf
  let bad₂ : ℕ → ℕ → Set (D 1 ℝ) := fun n j =>
    {f | ¬OscCover (bridgeIncrement (bridgeOscTime j) (hbtime j).le f) (r n) (k n)}
  let bad : ℕ → Set (D 1 ℝ) := fun n =>
    if good n then bad₁ n ∪ ⋃ j, bad₂ n j else ∅
  have hbad₂mono (n : ℕ) : Monotone (bad₂ n) := by
    intro j l hjl f hf hlarge
    exact hf (oscCover_bridgeIncrement_mono (monotone_bridgeOscTime hjl)
      (hbtime j).le (hbtime l).le hlarge)
  have hbad (n : ℕ) : Q (bad n) ≤
      2 * ((M : ℝ≥0∞) * ENNReal.ofReal (4 * C * ((2 : ℝ) ^ (n * δ))⁻¹)) := by
    by_cases hg : good n
    · simp only [bad, ite_eq_left hg]
      have hreal := (hk_bounds n hg).2
      have h₁ : Q (bad₁ n) ≤
          (M : ℝ≥0∞) * ENNReal.ofReal (4 * C * ((2 : ℝ) ^ (n * δ))⁻¹) := by
        calc
          Q (bad₁ n) ≤ (M₁ : ℝ≥0∞) * P {ω | DLoc.restrict bridgeHalf (X ω) ∈ B n bridgeHalf} :=
            measure_prefix_bad_le hX.measurable hQ (by change (0 : ℝ) < 1 / 2; norm_num)
              hhalf1real
              (hBspec n bridgeHalf hg (by change (0 : ℝ) < 1 / 2; norm_num)
                hhalf1.le).1
              (hM₁ bridgeHalf (by change (0 : ℝ) < 1 / 2; norm_num) le_rfl)
          _ ≤ (M : ℝ≥0∞) * P {ω | DLoc.restrict bridgeHalf (X ω) ∈ B n bridgeHalf} :=
            mul_le_mul' hM₁le le_rfl
          _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (C * T.psi ((2 : ℝ) ^ n) / k n) :=
            mul_le_mul' le_rfl
              (hBspec n bridgeHalf hg (by change (0 : ℝ) < 1 / 2; norm_num)
                hhalf1.le).2.1
          _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (4 * C * ((2 : ℝ) ^ (n * δ))⁻¹) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hreal)
      have h₂ : Q (⋃ j, bad₂ n j) ≤
          (M : ℝ≥0∞) * ENNReal.ofReal (4 * C * ((2 : ℝ) ^ (n * δ))⁻¹) := by
        rw [(hbad₂mono n).measure_iUnion]
        refine iSup_le fun j => ?_
        calc
          Q (bad₂ n j) ≤ Q (bridgeIncrement (bridgeOscTime j) (hbtime j).le ⁻¹'
              B n (bridgeOscTime j)) := by
            apply measure_mono
            intro f hf
            by_contra hnot
            exact hf ((hBspec n (bridgeOscTime j) hg (bridgeOscTime_pos j) (htime1 j)).2.2 _ hnot)
          _ ≤ (M₂ : ℝ≥0∞) * P {ω | DLoc.restrict (bridgeOscTime j) (X ω) ∈
              B n (bridgeOscTime j)} :=
            measure_increment_bad_le hX.measurable hQ (bridgeOscTime j) (hbtime j)
              (hBspec n (bridgeOscTime j) hg (bridgeOscTime_pos j) (htime1 j)).1
              (hM₂ (bridgeOscTime j) (by exact_mod_cast hbtime j))
          _ ≤ (M : ℝ≥0∞) * P {ω | DLoc.restrict (bridgeOscTime j) (X ω) ∈
              B n (bridgeOscTime j)} := mul_le_mul' hM₂le le_rfl
          _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (C * T.psi ((2 : ℝ) ^ n) / k n) :=
            mul_le_mul' le_rfl
              (hBspec n (bridgeOscTime j) hg (bridgeOscTime_pos j) (htime1 j)).2.1
          _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (4 * C * ((2 : ℝ) ^ (n * δ))⁻¹) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hreal)
      calc
        Q (bad₁ n ∪ ⋃ j, bad₂ n j) ≤ Q (bad₁ n) + Q (⋃ j, bad₂ n j) :=
          measure_union_le _ _
        _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal (4 * C * ((2 : ℝ) ^ (n * δ))⁻¹) +
            (M : ℝ≥0∞) * ENNReal.ofReal (4 * C * ((2 : ℝ) ^ (n * δ))⁻¹) := add_le_add h₁ h₂
        _ = 2 * ((M : ℝ≥0∞) * ENNReal.ofReal (4 * C * ((2 : ℝ) ^ (n * δ))⁻¹)) :=
          (two_mul _).symm
    · simp [bad, hg]
  have hpow (n : ℕ) : ((2 : ℝ) ^ (n * δ))⁻¹ = ((2 : ℝ) ^ (-δ)) ^ n := by
    rw [← Real.rpow_neg (by norm_num), show -(n * δ) = -δ * (n : ℝ) by ring,
      Real.rpow_mul_natCast (by norm_num)]
  have hsummable : Summable (fun n : ℕ => 4 * C * ((2 : ℝ) ^ (n * δ))⁻¹) := by
    apply Summable.congr ((summable_geometric_of_lt_one
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_iff_pos.mpr hδ))).mul_left (4 * C))
    intro n
    rw [hpow]
  have hsum : (∑' n, Q (bad n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top (by simp) hsummable.tsum_ofReal_ne_top)
  have hrlim : Tendsto r atTop (𝓝 0) := by
    simpa only [r] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1))
  have hev_good : ∀ᶠ n : ℕ in atTop, good n := by
    have hev_r : ∀ᶠ n : ℕ in atTop, r n ≤ r₀ := hrlim.eventually (Iic_mem_nhds hr₀)
    have hev_A : ∀ᶠ n : ℕ in atTop, 14 ≤ A n :=
      (tendsto_bridgeOscScale hT hδ).eventually (eventually_ge_atTop 14)
    have hev_ψ : ∀ᶠ n : ℕ in atTop, 0 ≤ T.psi ((2 : ℝ) ^ n) := by
      filter_upwards [eventually_two_pow_le_psi hT] with n hn
      exact (by positivity : (0 : ℝ) ≤ 2 ^ n).trans hn
    filter_upwards [hev_r, hev_A, hev_ψ] with n hr hA hψ
    exact ⟨hr, hA, hψ⟩
  filter_upwards [ae_eventually_notMem hsum] with f hf
  filter_upwards [hf, hev_good] with n hfn hg
  have hfn' : f ∉ bad₁ n ∪ ⋃ j, bad₂ n j := by simpa only [bad, ite_eq_left hg] using hfn
  have h₁ : BGW.Skorokhod.restrict (show (1 / 2 : ℝ) ≤ 1 by norm_num) f ∉ B n bridgeHalf := by
    intro hmem
    apply hfn'
    exact Or.inl hmem
  have h₂ : ∀ j, OscCover (bridgeIncrement (bridgeOscTime j) (hbtime j).le f) (r n) (k n) := by
    intro j
    by_contra hj
    apply hfn'
    exact Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩)
  obtain ⟨τ, hτ, hτ0, hτk, hτosc⟩ :=
    (hBspec n bridgeHalf hg (by change (0 : ℝ) < 1 / 2; norm_num)
      hhalf1.le).2.2 _ h₁
  obtain ⟨b, hb0, hb, hterminal⟩ := exists_terminal_oscillation f (r := r n) (by positivity)
  let bNN : ℝ≥0 := ⟨b, hb0⟩
  obtain ⟨j, hbj⟩ := exists_bridgeOscTime_ge hb0 hb
  have hbNNtime : (1 / 2 : ℝ) + bNN < 1 := by
    have hbj' : (bNN : ℝ) ≤ (bridgeOscTime j : ℝ) := hbj
    have hle : (1 / 2 : ℝ) + bNN ≤ 1 / 2 + bridgeOscTime j :=
      add_le_add (le_refl _) hbj'
    exact hle.trans_lt (hbtime j)
  have hmidcover : OscCover (bridgeIncrement bNN hbNNtime.le f) (r n) (k n) := by
    apply oscCover_bridgeIncrement_mono (b := bridgeOscTime j) hbj hbNNtime.le (hbtime j).le
    exact h₂ j
  obtain ⟨σ, hσ, hσ0, hσk, hσosc⟩ := hmidcover
  refine ⟨2 * k n + 1, ?_, ?_⟩
  · have h := (hk_bounds n hg).1
    dsimp [A] at h
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linarith
  · change τ (k n) = 1 / 2 at hτk
    change σ (k n) = b at hσk
    apply oscCover_concatenate f (b := b) hb0 hb hτ hτ0 hτk hσ hσ0 hσk
    · intro i hi s t hs ht
      have hτle : τ (i + 1) ≤ 1 / 2 := by
        rw [← hτk]
        exact hτ (by omega)
      have hsle : (s : ℝ) ≤ 1 / 2 := hs.2.le.trans hτle
      have htle : (t : ℝ) ≤ 1 / 2 := ht.2.le.trans hτle
      exact hτosc i hi ⟨(s : ℝ), s.2.1, hsle⟩ ⟨(t : ℝ), t.2.1, htle⟩ hs ht
    · intro i hi s t hs ht
      have hσnonneg : 0 ≤ σ i := by rw [← hσ0]; exact hσ (Nat.zero_le i)
      have hσnext : σ (i + 1) ≤ b := by
        rw [← hσk]
        exact hσ (by omega)
      let u : Set.Icc (0 : ℝ) (bNN : ℝ) := ⟨(s : ℝ) - 1 / 2,
        by linarith [hs.1, hσnonneg], by change (s : ℝ) - 1 / 2 ≤ b; linarith [hs.2]⟩
      let v : Set.Icc (0 : ℝ) (bNN : ℝ) := ⟨(t : ℝ) - 1 / 2,
        by linarith [ht.1, hσnonneg], by change (t : ℝ) - 1 / 2 ≤ b; linarith [ht.2]⟩
      have hu : (u : ℝ) ∈ Set.Ico (σ i) (σ (i + 1)) := by
        dsimp [u]
        constructor <;> linarith [hs.1, hs.2]
      have hv : (v : ℝ) ∈ Set.Ico (σ i) (σ (i + 1)) := by
        dsimp [v]
        constructor <;> linarith [ht.1, ht.2]
      have h := hσosc i hi u v hu hv
      change |f s - f t| ≤ 2 * r n
      rw [bridgeIncrement_apply, bridgeIncrement_apply] at h
      have heval (x : Set.Icc (0 : ℝ) 1) (hx : 1 / 2 ≤ (x : ℝ)) (hxb : (x : ℝ) ≤ 1 / 2 + b) :
          f ⟨1 / 2 + ((x : ℝ) - 1 / 2), add_nonneg (by norm_num) (sub_nonneg.mpr hx),
              by linarith⟩ = f x := by
        congr 1
        apply Subtype.ext
        dsimp
        ring
      rw [heval s (by linarith [hs.1, hσnonneg]) (by linarith [hs.2]),
        heval t (by linarith [ht.1, hσnonneg]) (by linarith [ht.2])] at h
      simpa only [sub_sub_sub_cancel_right] using h
    · exact hterminal

end LevyMaps
