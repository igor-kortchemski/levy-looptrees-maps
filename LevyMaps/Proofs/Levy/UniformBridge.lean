module

public import LevyMaps.Proofs.Levy.BridgeOscillation
public import LevyMaps.Proofs.Levy.UniformOscillation

/-!
# Uniform oscillation covers for bridges
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory Filter BGW.Skorokhod
open scoped NNReal Topology

universe u

private noncomputable abbrev bridgeHalf : ℝ≥0 := ⟨1 / 2, by norm_num⟩

private lemma bridgeHalf_eq : bridgeHalf = (1 / 2 : ℝ≥0) := by
  apply NNReal.coe_injective
  change (1 / 2 : ℝ) = 1 / 2
  rfl

private lemma bridgeHalf_coe : (bridgeHalf : ℝ) = 1 / 2 := by
  rw [bridgeHalf_eq]
  norm_num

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

private lemma restrict_apply_eq {E : Type*} [TopologicalSpace E] {T a : ℝ} (ha : a ≤ T)
    (f : D T E) (x : Set.Icc (0 : ℝ) a) :
    BGW.Skorokhod.restrict ha f x = f ⟨(x : ℝ), x.2.1, x.2.2.trans ha⟩ := rfl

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

private lemma oscCover_mono_nat {b : ℝ} {g : D b ℝ} {r : ℝ} {m n : ℕ}
    (hmn : m ≤ n) (h : OscCover g r m) : OscCover g r n := by
  obtain ⟨τ, hτ, hτ0, hτm, hosc⟩ := h
  let τ' : ℕ → ℝ := fun i => if i ≤ m then τ i else b
  have h0 : τ' 0 = 0 := by simp [τ', hτ0]
  have hmono : Monotone τ' := by
    intro i j hij
    by_cases hj : j ≤ m
    · have hi : i ≤ m := hij.trans hj
      simp [τ', hi, hj, hτ hij]
    · simp only [τ', hj, ite_false]
      by_cases hi : i ≤ m
      · simp only [hi, ite_true]
        exact (hτ hi).trans_eq hτm
      · simp [hi]
  have hn : τ' n = b := by
    by_cases hnm : n ≤ m
    · have hen : n = m := le_antisymm hnm hmn
      subst n
      simp [τ', hτm]
    · simp [τ', hnm]
  refine ⟨τ', hmono, h0, hn, ?_⟩
  intro i hi s t hs ht
  by_cases him : i < m
  · have hi1 : i + 1 ≤ m := by omega
    have hs' : (s : ℝ) ∈ Set.Ico (τ i) (τ (i + 1)) := by
      simpa only [τ', him.le, ite_true, hi1, ite_true] using hs
    have ht' : (t : ℝ) ∈ Set.Ico (τ i) (τ (i + 1)) := by
      simpa only [τ', him.le, ite_true, hi1, ite_true] using ht
    exact hosc i him s t hs' ht'
  · have him' : m ≤ i := le_of_not_gt him
    have htle : τ' (i + 1) = b := by
      have := le_trans him' (Nat.le_succ i)
      simp [τ', show ¬ i + 1 ≤ m by omega]
    have hile : τ' i = b := by
      by_cases hie : i = m
      · subst i; simp [τ', hτm]
      · have : ¬ i ≤ m := by omega
        simp [τ', this]
    rw [hile, htle] at hs
    exact (not_lt_of_ge hs.1 hs.2).elim

private noncomputable def targetWeight {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → DLoc) (P : Measure Ω) (x : ℝ) (a : ℝ≥0) (ω : Ω) : ENNReal :=
  ENNReal.ofReal
    (transitionDensity X P (1 - a) (x - DLoc.eval a (X ω)) /
      transitionDensity X P 1 x)

private lemma lintegral_transitionDensity_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {t : ℝ≥0} (ht : 0 < t) :
    ∫⁻ x, ENNReal.ofReal (transitionDensity X P t x) ∂volume = 1 := by
  have hmeas : Measurable (fun ω => DLoc.eval t (X ω)) :=
    (DLoc.measurable_eval t).comp hX.measurable
  have h := congrArg (fun μ : Measure ℝ => μ Set.univ) (map_eval_eq_withDensity hX hint ht)
  rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h.symm

private lemma integrable_transitionDensity_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (transitionDensity X P t) := by
  have hmeas : AEStronglyMeasurable (transitionDensity X P t) volume :=
    (continuous_transitionDensity hint ht).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume] transitionDensity X P t :=
    Filter.Eventually.of_forall (transitionDensity_nonneg hX hint ht)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  rw [lintegral_transitionDensity_of_pos hX hint ht]
  exact ENNReal.one_lt_top

private lemma integral_transitionDensity_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {t : ℝ≥0} (ht : 0 < t) :
    ∫ x, transitionDensity X P t x ∂volume = 1 := by
  have h_int : Integrable (transitionDensity X P t) :=
    integrable_transitionDensity_of_pos hX hint ht
  have h_nn : 0 ≤ᵐ[volume] transitionDensity X P t :=
    Filter.Eventually.of_forall (transitionDensity_nonneg hX hint ht)
  have h := ofReal_integral_eq_lintegral_ofReal h_int h_nn
  rw [lintegral_transitionDensity_of_pos hX hint ht] at h
  exact (ENNReal.ofReal_eq_one).mp h

private lemma transitionDensity_add_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (transitionDensity X P s y) *
        ENNReal.ofReal (transitionDensity X P t (x - y)) ∂volume =
      ENNReal.ofReal (transitionDensity X P (s + t) x) := by
  obtain ⟨M, hM⟩ := exists_transitionDensity_le hX hint ht
  have hfirst : Integrable (transitionDensity X P s) :=
    integrable_transitionDensity_of_pos hX hint hs
  have hsecond_cont : Continuous (fun y => transitionDensity X P t (x - y)) :=
    (continuous_transitionDensity hint ht).comp (continuous_const.sub continuous_id)
  have hbound : ∀ y, ‖transitionDensity X P t (x - y)‖ ≤ M := by
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (transitionDensity_nonneg hX hint ht (x - y))]
    exact hM t le_rfl (x - y)
  have hprod_int : Integrable
      (fun y => transitionDensity X P s y * transitionDensity X P t (x - y)) :=
    hfirst.mul_bdd hsecond_cont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hprod_nonneg : 0 ≤ᵐ[volume]
      (fun y => transitionDensity X P s y * transitionDensity X P t (x - y)) :=
    Filter.Eventually.of_forall fun y =>
      mul_nonneg (transitionDensity_nonneg hX hint hs y)
        (transitionDensity_nonneg hX hint ht (x - y))
  have hintegral := transitionDensity_add hX hint hs ht x
  calc
    ∫⁻ y, ENNReal.ofReal (transitionDensity X P s y) *
        ENNReal.ofReal (transitionDensity X P t (x - y)) ∂volume
        = ∫⁻ y, ENNReal.ofReal (transitionDensity X P s y *
            transitionDensity X P t (x - y)) ∂volume := by
            apply lintegral_congr
            intro y
            exact (ENNReal.ofReal_mul (transitionDensity_nonneg hX hint hs y)).symm
    _ = ENNReal.ofReal (∫ y, transitionDensity X P s y *
            transitionDensity X P t (x - y)) :=
            (ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nonneg).symm
    _ = ENNReal.ofReal (transitionDensity X P (s + t) x) := by rw [← hintegral]

private lemma transitionDensity_half_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {x M : ℝ}
    (hpos : 0 < transitionDensity X P 1 x)
    (hM : ∀ y : ℝ, transitionDensity X P (1 / 2) y ≤ M * transitionDensity X P 1 x)
    {s : ℝ≥0} (hs : 0 < s) (y : ℝ) :
    transitionDensity X P ((1 / 2 : ℝ≥0) + s) y ≤
      max M 1 * transitionDensity X P 1 x := by
  let M' := max M 1
  have hM_le : M ≤ M' := le_max_left _ _
  have hhalf : (0 : ℝ≥0) < 1 / 2 := by norm_num
  rw [transitionDensity_add hX hint hhalf hs y]
  have hp_half_int : Integrable (transitionDensity X P (1 / 2)) :=
    integrable_transitionDensity_of_pos hX hint hhalf
  obtain ⟨B, hB⟩ := exists_transitionDensity_le hX hint hs
  have hB_nonneg : 0 ≤ B := by
    have h := transitionDensity_nonneg hX hint hs 0
    exact h.trans (hB s le_rfl 0)
  have hps_cont : Continuous (fun u : ℝ => transitionDensity X P s (y - u)) :=
    (continuous_transitionDensity hint hs).comp (continuous_const.sub continuous_id)
  have hps_bound : ∀ u, ‖transitionDensity X P s (y - u)‖ ≤ B := by
    intro u
    rw [Real.norm_eq_abs, abs_of_nonneg (transitionDensity_nonneg hX hint hs (y - u))]
    exact hB s le_rfl (y - u)
  have hprod_int : Integrable
      (fun u => transitionDensity X P (1 / 2) u * transitionDensity X P s (y - u)) :=
    hp_half_int.mul_bdd hps_cont.aestronglyMeasurable (Filter.Eventually.of_forall hps_bound)
  have hps_int : Integrable (fun u : ℝ => transitionDensity X P s (y - u)) :=
    (integrable_transitionDensity_of_pos hX hint hs).comp_sub_left y
  have hconst_int : Integrable
      (fun u : ℝ => (M' * transitionDensity X P 1 x) * transitionDensity X P s (y - u)) :=
    hps_int.const_mul _
  have hpoint : ∀ u, transitionDensity X P (1 / 2) u * transitionDensity X P s (y - u) ≤
      (M' * transitionDensity X P 1 x) * transitionDensity X P s (y - u) := by
    intro u
    have h1 : transitionDensity X P (1 / 2) u ≤ M' * transitionDensity X P 1 x := by
      calc
        transitionDensity X P (1 / 2) u ≤ M * transitionDensity X P 1 x := hM u
        _ ≤ M' * transitionDensity X P 1 x :=
          mul_le_mul_of_nonneg_right hM_le hpos.le
    exact mul_le_mul_of_nonneg_right h1 (transitionDensity_nonneg hX hint hs (y - u))
  calc
    ∫ u, transitionDensity X P (1 / 2) u * transitionDensity X P s (y - u)
        ≤ ∫ u, (M' * transitionDensity X P 1 x) * transitionDensity X P s (y - u) :=
          integral_mono hprod_int hconst_int hpoint
    _ = (M' * transitionDensity X P 1 x) * ∫ u, transitionDensity X P s (y - u) := by
          rw [integral_const_mul]
    _ = (M' * transitionDensity X P 1 x) * ∫ u, transitionDensity X P s u := by
          rw [integral_sub_left_eq_self (f := fun u => transitionDensity X P s u)
            (μ := volume) y]
    _ = (M' * transitionDensity X P 1 x) * 1 := by
          rw [integral_transitionDensity_eq_one hX hint hs]
    _ = M' * transitionDensity X P 1 x := by ring

private lemma transitionDensity_ge_half_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {x M : ℝ}
    (hpos : 0 < transitionDensity X P 1 x)
    (hM : ∀ y : ℝ, transitionDensity X P (1 / 2) y ≤ M * transitionDensity X P 1 x)
    {t : ℝ≥0} (ht : (1 / 2 : ℝ≥0) ≤ t) (y : ℝ) :
    transitionDensity X P t y ≤ max M 1 * transitionDensity X P 1 x := by
  by_cases hEq : t = 1 / 2
  · subst t
    exact (hM y).trans (mul_le_mul_of_nonneg_right (le_max_left M 1) hpos.le)
  · have htgt : (1 / 2 : ℝ≥0) < t := lt_of_le_of_ne ht (Ne.symm hEq)
    have hs : 0 < t - 1 / 2 := tsub_pos_of_lt htgt
    have hsum : (1 / 2 : ℝ≥0) + (t - 1 / 2) = t := add_tsub_cancel_of_le ht
    rw [← hsum]
    exact transitionDensity_half_add_le hX hint hpos hM hs y

private lemma map_bridgeIncrement_target {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → DLoc} {Q : Measure (D 1 ℝ)} (hXm : Measurable X) (x : ℝ)
    (hLaw : ∀ (a : ℝ≥0) (ha : (a : ℝ) < 1), 0 < a →
      Q.map (BGW.Skorokhod.restrict ha.le) =
        (P.withDensity (targetWeight X P x a)).map
          fun ω => DLoc.restrict a (X ω))
    (b : ℝ≥0) (hb : (1 / 2 : ℝ) + b < 1) :
    Q.map (bridgeIncrement b hb.le) =
      (P.withDensity (targetWeight X P x (bridgeHalf + b))).map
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
    _ = ((P.withDensity (targetWeight X P x (bridgeHalf + b))).map
          (fun ω => DLoc.restrict (bridgeHalf + b) (X ω))).map (prefixIncrement b) := by
      rw [hLaw (bridgeHalf + b) ha1real ha0]
    _ = (P.withDensity (targetWeight X P x (bridgeHalf + b))).map
          ((prefixIncrement b) ∘ (fun ω => DLoc.restrict (bridgeHalf + b) (X ω))) := by
      exact Measure.map_map (measurable_prefixIncrement b)
        ((DLoc.measurable_restrict (bridgeHalf + b)).comp hXm)
    _ = (P.withDensity (targetWeight X P x (bridgeHalf + b))).map
        (fun ω => DLoc.restrict b (DLoc.shift bridgeHalf (X ω))) := by
      apply Measure.map_congr
      filter_upwards with ω
      ext t
      simp only [Function.comp_def, prefixIncrement, DLoc.restrict, DLoc.shift,
        BGW.Skorokhod.shiftIncrement, BGW.Skorokhod.restrict, BGW.Skorokhod.coe_mk]
      congr 1

private lemma measure_prefix_bad_le_target {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → DLoc} {Q : Measure (D 1 ℝ)} (hXm : Measurable X) (x : ℝ)
    (hLaw : ∀ (a : ℝ≥0) (ha : (a : ℝ) < 1), 0 < a →
      Q.map (BGW.Skorokhod.restrict ha.le) =
        (P.withDensity (targetWeight X P x a)).map
          fun ω => DLoc.restrict a (X ω))
    {a : ℝ≥0} (ha0 : 0 < a) (ha1 : (a : ℝ) < 1) {B : Set (D (a : ℝ) ℝ)}
    (hB : MeasurableSet B) {M : ℝ}
    (hM : ∀ ω, targetWeight X P x a ω ≤ ENNReal.ofReal M) :
    Q (BGW.Skorokhod.restrict ha1.le ⁻¹' B) ≤
      ENNReal.ofReal M * P {ω | DLoc.restrict a (X ω) ∈ B} := by
  have hmeas : Measurable (fun ω => DLoc.restrict a (X ω)) :=
    (DLoc.measurable_restrict a).comp hXm
  calc
    Q (BGW.Skorokhod.restrict ha1.le ⁻¹' B) =
        (Q.map (BGW.Skorokhod.restrict ha1.le)) B :=
      (Measure.map_apply (BGW.Skorokhod.measurable_restrict _) hB).symm
    _ = ((P.withDensity (targetWeight X P x a)).map
          (fun ω => DLoc.restrict a (X ω))) B := by
      rw [hLaw a ha1 ha0]
    _ ≤ ((P.withDensity (fun _ => ENNReal.ofReal M)).map
          (fun ω => DLoc.restrict a (X ω))) B := by
      apply Measure.map_mono _ hmeas
      exact withDensity_mono (Filter.Eventually.of_forall hM)
    _ = ENNReal.ofReal M * P {ω | DLoc.restrict a (X ω) ∈ B} := by
      rw [withDensity_const]
      rw [Measure.map_smul _ hmeas.aemeasurable]
      rw [Measure.smul_apply, smul_eq_mul]
      rw [Measure.map_apply hmeas hB]
      rfl

private lemma map_shift_targetWeight_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {x M : ℝ} (hpos : 0 < transitionDensity X P 1 x)
    (hM : ∀ y : ℝ, transitionDensity X P (1 / 2) y ≤ M * transitionDensity X P 1 x)
    {r : ℝ≥0} (hr : (1 / 2 : ℝ) + r < 1) :
    (P.withDensity (targetWeight X P x (bridgeHalf + r))).map
        (fun ω => DLoc.restrict r (DLoc.shift bridgeHalf (X ω))) ≤
      ENNReal.ofReal (max M 1) • P.map (fun ω => DLoc.restrict r (X ω)) := by
  classical
  let s : ℝ≥0 := bridgeHalf
  have hs : 0 < s := by change (0 : ℝ) < 1 / 2; norm_num
  let Mmax : ℝ := max M 1
  have hMmax_nonneg : 0 ≤ Mmax := le_trans zero_le_one (le_max_right _ _)
  refine Measure.le_iff.mpr ?_
  intro C hC
  change ((P.withDensity (targetWeight X P x (s + r))).map
      (fun ω => DLoc.restrict r (DLoc.shift s (X ω)))) C ≤
    (ENNReal.ofReal Mmax • P.map (fun ω => DLoc.restrict r (X ω))) C
  have hs_eq : s = (1 / 2 : ℝ≥0) := bridgeHalf_eq
  have hsr : (s : ℝ) + (r : ℝ) < 1 := by
    rw [hs_eq]
    have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hc]
    exact hr
  have h1sr : 0 < (1 : ℝ≥0) - (s + r) := tsub_pos_of_lt hsr
  have hr1 : r ≤ 1 := by
    have hsrR : (s : ℝ) + (r : ℝ) ≤ 1 := hsr.le
    have hsR : (0 : ℝ) ≤ (s : ℝ) := s.2
    have hrR : (r : ℝ) ≤ 1 := by linarith
    exact_mod_cast hrR
  have hs_le : s ≤ (1 : ℝ≥0) - r := (le_tsub_iff_right hr1).mpr hsr.le
  have hhalf_le : (1 / 2 : ℝ≥0) ≤ 1 - r := by
    rw [← hs_eq]
    exact hs_le
  let U : Ω → ℝ := fun ω => DLoc.eval s (X ω)
  let Z : Ω → DLoc := fun ω => DLoc.shift s (X ω)
  let W : Ω → D (r : ℝ) ℝ := fun ω => DLoc.restrict r (Z ω)
  let Y : Ω → ℝ := fun ω => DLoc.eval r (Z ω)
  let F : Ω → D (r : ℝ) ℝ × ℝ := fun ω => (W ω, Y ω)
  have hZ_meas : Measurable Z :=
    DLoc.measurable_shift.comp (measurable_const.prodMk hX.measurable)
  have hW_meas : Measurable W := (DLoc.measurable_restrict r).comp hZ_meas
  have hY_meas : Measurable Y := (DLoc.measurable_eval r).comp hZ_meas
  have hF_meas : Measurable F := hW_meas.prodMk hY_meas
  have hU_meas : Measurable U := (DLoc.measurable_eval s).comp hX.measurable
  have hIndep_UZ : IndepFun U Z P := by
    let es : Set.Icc (0 : ℝ) (s : ℝ) := ⟨(s : ℝ), s.2, le_rfl⟩
    have heval : Measurable (fun p : D (s : ℝ) ℝ => p es) := measurable_eval es
    have h0 : IndepFun (fun ω => DLoc.restrict s (X ω)) Z P :=
      hX.indepFun_restrict_shift s
    have h1 : IndepFun ((fun p : D (s : ℝ) ℝ => p es) ∘
        (fun ω => DLoc.restrict s (X ω))) Z P :=
      h0.comp heval measurable_id
    have hU_eq : ((fun p : D (s : ℝ) ℝ => p es) ∘
        (fun ω => DLoc.restrict s (X ω))) = U := rfl
    rw [hU_eq] at h1
    exact h1
  have hPairMeas : Measurable (fun p : DLoc =>
      (DLoc.restrict r p, DLoc.eval r p)) :=
    (DLoc.measurable_restrict r).prodMk (DLoc.measurable_eval r)
  have hIndep_UF : IndepFun U F P := by
    have h := hIndep_UZ.comp measurable_id hPairMeas
    simpa only [Function.comp_def, id_eq, F, W, Y] using h
  have hProd : P.map (fun ω => (U ω, F ω)) = (P.map U).prod (P.map F) :=
    hIndep_UF.map_prod_eq_prod_map_map hU_meas.aemeasurable hF_meas.aemeasurable
  have hUlaw : P.map U = volume.withDensity
      (fun x => ENNReal.ofReal (transitionDensity X P s x)) :=
    map_eval_eq_withDensity hX hint hs
  let K : ℝ × (D (r : ℝ) ℝ × ℝ) → ENNReal := fun q =>
    if q.2.1 ∈ C then
      ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (x - (q.1 + q.2.2)) /
        transitionDensity X P 1 x)
    else 0
  have hK_meas : Measurable K := by
    have harg : Measurable (fun q : ℝ × (D (r : ℝ) ℝ × ℝ) => x - (q.1 + q.2.2)) :=
      measurable_const.sub (measurable_fst.add (measurable_snd.comp measurable_snd))
    have hcont : Measurable (fun q : ℝ × (D (r : ℝ) ℝ × ℝ) =>
        transitionDensity X P (1 - (s + r)) (x - (q.1 + q.2.2)) /
          transitionDensity X P 1 x) :=
      ((continuous_transitionDensity hint h1sr).measurable.comp harg).div_const _
    exact Measurable.ite (hC.preimage (measurable_fst.comp measurable_snd))
      (ENNReal.measurable_ofReal.comp hcont) measurable_const
  have hcomp : (fun ω => K (U ω, F ω)) =
      (W ⁻¹' C).indicator (targetWeight X P x (s + r)) := by
    funext ω
    have hXsr : DLoc.eval (s + r) (X ω) = U ω + Y ω := by
      dsimp only [U, Y, Z, DLoc.eval, DLoc.shift]
      ring
    change (if W ω ∈ C then ENNReal.ofReal
        (transitionDensity X P (1 - (s + r)) (x - (U ω + Y ω)) /
          transitionDensity X P 1 x) else 0) =
      (W ⁻¹' C).indicator (targetWeight X P x (s + r)) ω
    by_cases hω : W ω ∈ C
    · rw [ite_eq_left hω, Set.indicator_of_mem (show ω ∈ W ⁻¹' C from hω), targetWeight, hXsr]
    · rw [ite_eq_right hω, Set.indicator_of_notMem (show ω ∉ W ⁻¹' C from hω)]
  have hLHS : ((P.withDensity (targetWeight X P x (s + r))).map W) C =
      ∫⁻ ω, (W ⁻¹' C).indicator (targetWeight X P x (s + r)) ω ∂P := by
    calc
      ((P.withDensity (targetWeight X P x (s + r))).map W) C
          = (P.withDensity (targetWeight X P x (s + r))) (W ⁻¹' C) := by
              rw [Measure.map_apply hW_meas hC]
      _ = ∫⁻ ω in W ⁻¹' C, targetWeight X P x (s + r) ω ∂P := by
              rw [withDensity_apply _ (hW_meas hC)]
      _ = ∫⁻ ω, (W ⁻¹' C).indicator (targetWeight X P x (s + r)) ω ∂P := by
              rw [lintegral_indicator (hW_meas hC)]
  have hsumsr : s + ((1 : ℝ≥0) - (s + r)) = 1 - r := by
    apply NNReal.coe_injective
    have hsrR : (s : ℝ) + (r : ℝ) ≤ 1 := by exact_mod_cast hsr.le
    rw [NNReal.coe_add, NNReal.coe_sub hsr.le, NNReal.coe_sub hr1]
    push_cast
    ring
  have hInner : ∀ q : D (r : ℝ) ℝ × ℝ,
      ∫⁻ x', K (x', q) ∂(P.map U) ≤
        if q.1 ∈ C then ENNReal.ofReal Mmax else 0 := by
    intro q
    have hKq_meas : Measurable (fun x' : ℝ => K (x', q)) :=
      hK_meas.comp (measurable_id.prodMk measurable_const)
    have hinner_eq : ∫⁻ x', K (x', q) ∂(P.map U) =
        ∫⁻ x', ENNReal.ofReal (transitionDensity X P s x') * K (x', q) ∂volume := by
      calc
        ∫⁻ x', K (x', q) ∂(P.map U)
            = ∫⁻ x', K (x', q) ∂(volume.withDensity
                (fun x => ENNReal.ofReal (transitionDensity X P s x))) := by rw [hUlaw]
        _ = ∫⁻ x', ENNReal.ofReal (transitionDensity X P s x') * K (x', q) ∂volume := by
                exact lintegral_withDensity_eq_lintegral_mul volume
                  (ENNReal.measurable_ofReal.comp
                    (continuous_transitionDensity hint hs).measurable)
                  (g := fun x' => K (x', q)) hKq_meas
    rw [hinner_eq]
    by_cases hq : q.1 ∈ C
    · simp only [K, hq, ite_true]
      have hconv : ∫⁻ x', ENNReal.ofReal (transitionDensity X P s x') *
            ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (x - (x' + q.2))) ∂volume =
          ENNReal.ofReal (transitionDensity X P (1 - r) (x - q.2)) := by
        have h1 := transitionDensity_add_lintegral hX hint hs h1sr (x - q.2)
        rw [hsumsr] at h1
        calc
          ∫⁻ x', ENNReal.ofReal (transitionDensity X P s x') *
              ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (x - (x' + q.2))) ∂volume
              = ∫⁻ x', ENNReal.ofReal (transitionDensity X P s x') *
                  ENNReal.ofReal (transitionDensity X P (1 - (s + r))
                    ((x - q.2) - x')) ∂volume := by
                  apply lintegral_congr
                  intro x'
                  congr 2
                  ring_nf
          _ = ENNReal.ofReal (transitionDensity X P (1 - r) (x - q.2)) := h1
      have hfg_meas : Measurable (fun x' : ℝ =>
          ENNReal.ofReal (transitionDensity X P s x') *
          ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (x - (x' + q.2)))) :=
        (ENNReal.measurable_ofReal.comp (continuous_transitionDensity hint hs).measurable).mul
          (ENNReal.measurable_ofReal.comp
            ((continuous_transitionDensity hint h1sr).measurable.comp
              (measurable_const.sub (measurable_id.add measurable_const))))
      have hp_bound : transitionDensity X P (1 - r) (x - q.2) ≤
          Mmax * transitionDensity X P 1 x :=
        transitionDensity_ge_half_le hX hint hpos hM hhalf_le (x - q.2)
      calc
        ∫⁻ x', ENNReal.ofReal (transitionDensity X P s x') *
            ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (x - (x' + q.2)) /
              transitionDensity X P 1 x) ∂volume
            = ∫⁻ x', ENNReal.ofReal (transitionDensity X P s x') *
                (ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (x - (x' + q.2))) *
                  (ENNReal.ofReal (transitionDensity X P 1 x))⁻¹) ∂volume := by
                apply lintegral_congr
                intro x'
                rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
        _ = ∫⁻ x', (ENNReal.ofReal (transitionDensity X P s x') *
                ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (x - (x' + q.2)))) *
                (ENNReal.ofReal (transitionDensity X P 1 x))⁻¹ ∂volume := by
                apply lintegral_congr
                intro x'
                rw [mul_assoc]
        _ = (∫⁻ x', ENNReal.ofReal (transitionDensity X P s x') *
                ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (x - (x' + q.2))) ∂volume) *
                (ENNReal.ofReal (transitionDensity X P 1 x))⁻¹ := by
                rw [lintegral_mul_const _ hfg_meas]
        _ = ENNReal.ofReal (transitionDensity X P (1 - r) (x - q.2)) *
                (ENNReal.ofReal (transitionDensity X P 1 x))⁻¹ := by rw [hconv]
        _ ≤ ENNReal.ofReal Mmax := by
                have hle : transitionDensity X P (1 - r) (x - q.2) /
                    transitionDensity X P 1 x ≤ Mmax :=
                  (div_le_iff₀ hpos).mpr hp_bound
                have hof := ENNReal.ofReal_le_ofReal hle
                rwa [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv] at hof
    · simp [K, hq]
  have hCalc : ∫⁻ ω, K (U ω, F ω) ∂P =
      ∫⁻ q, ∫⁻ x', K (x', q) ∂(P.map U) ∂(P.map F) := by
    calc
      ∫⁻ ω, K (U ω, F ω) ∂P
          = ∫⁻ z, K z ∂(P.map fun ω => (U ω, F ω)) := by
              rw [lintegral_map hK_meas (hU_meas.prodMk hF_meas)]
      _ = ∫⁻ z, K z ∂((P.map U).prod (P.map F)) := by rw [hProd]
      _ = ∫⁻ q, ∫⁻ x', K (x', q) ∂(P.map U) ∂(P.map F) := by
              rw [lintegral_prod_symm _ hK_meas.aemeasurable]
  have hOuter : ∫⁻ q, (if q.1 ∈ C then ENNReal.ofReal Mmax else 0) ∂(P.map F) =
      ENNReal.ofReal Mmax * (P.map W) C := by
    let h : D (r : ℝ) ℝ → ENNReal := fun w =>
      if w ∈ C then ENNReal.ofReal Mmax else 0
    have hh_meas : Measurable h :=
      Measurable.ite hC measurable_const measurable_const
    calc
      ∫⁻ q, (if q.1 ∈ C then ENNReal.ofReal Mmax else 0) ∂(P.map F)
          = ∫⁻ q, h (Prod.fst q) ∂(P.map F) := rfl
      _ = ∫⁻ w, h w ∂((P.map F).map Prod.fst) :=
              (lintegral_map hh_meas measurable_fst).symm
      _ = ∫⁻ w, h w ∂(P.map W) := by
              rw [Measure.map_map measurable_fst hF_meas]
              congr 1
      _ = ∫⁻ w in C, ENNReal.ofReal Mmax ∂(P.map W) := by
              rw [← lintegral_indicator hC]
              apply lintegral_congr
              intro w
              by_cases hw : w ∈ C <;> simp [h, hw]
      _ = ENNReal.ofReal Mmax * (P.map W) C := by
              rw [setLIntegral_const]
  have hZLaw : P.map Z = P.map X := (hX.map_eq hT (hX.shift s)).symm
  have hWLaw : P.map W = P.map (fun ω => DLoc.restrict r (X ω)) := by
    calc
      P.map W = (P.map Z).map (DLoc.restrict r) := by
          rw [Measure.map_map (DLoc.measurable_restrict r) hZ_meas]
          rfl
      _ = (P.map X).map (DLoc.restrict r) := by rw [hZLaw]
      _ = P.map (fun ω => DLoc.restrict r (X ω)) := by
          rw [Measure.map_map (DLoc.measurable_restrict r) hX.measurable]
          rfl
  calc
    ((P.withDensity (targetWeight X P x (s + r))).map W) C
        = ∫⁻ ω, K (U ω, F ω) ∂P := by rw [hLHS, hcomp]
    _ = ∫⁻ q, ∫⁻ x', K (x', q) ∂(P.map U) ∂(P.map F) := hCalc
    _ ≤ ∫⁻ q, (if q.1 ∈ C then ENNReal.ofReal Mmax else 0) ∂(P.map F) := by
            apply lintegral_mono
            intro q
            exact hInner q
    _ = ENNReal.ofReal Mmax * (P.map W) C := hOuter
    _ = ENNReal.ofReal Mmax * (P.map fun ω => DLoc.restrict r (X ω)) C := by rw [hWLaw]
    _ = (ENNReal.ofReal Mmax • P.map fun ω => DLoc.restrict r (X ω)) C := by
            rw [Measure.smul_apply, smul_eq_mul]

private lemma measure_increment_bad_le_target {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → DLoc} {Q : Measure (D 1 ℝ)} (hXm : Measurable X) (x : ℝ)
    (hLaw : ∀ (a : ℝ≥0) (ha : (a : ℝ) < 1), 0 < a →
      Q.map (BGW.Skorokhod.restrict ha.le) =
        (P.withDensity (targetWeight X P x a)).map
          fun ω => DLoc.restrict a (X ω))
    (b : ℝ≥0) (hb : (1 / 2 : ℝ) + b < 1) {B : Set (D (b : ℝ) ℝ)}
    (hB : MeasurableSet B) {M : ℝ}
    (hM : (P.withDensity (targetWeight X P x (bridgeHalf + b))).map
        (fun ω => DLoc.restrict b (DLoc.shift bridgeHalf (X ω))) ≤
      ENNReal.ofReal M • P.map fun ω => DLoc.restrict b (X ω)) :
    Q (bridgeIncrement b hb.le ⁻¹' B) ≤
      ENNReal.ofReal M * P {ω | DLoc.restrict b (X ω) ∈ B} := by
  calc
    Q (bridgeIncrement b hb.le ⁻¹' B) = (Q.map (bridgeIncrement b hb.le)) B :=
      (Measure.map_apply (measurable_bridgeIncrement b hb.le) hB).symm
    _ = ((P.withDensity (targetWeight X P x (bridgeHalf + b))).map
        (fun ω => DLoc.restrict b (DLoc.shift bridgeHalf (X ω)))) B := by
      rw [map_bridgeIncrement_target hXm x hLaw b hb]
    _ ≤ (ENNReal.ofReal M • P.map fun ω => DLoc.restrict b (X ω)) B :=
      (Measure.le_iff.mp hM) B hB
    _ = ENNReal.ofReal M * P {ω | DLoc.restrict b (X ω) ∈ B} := by
      rw [Measure.smul_apply, smul_eq_mul]
      have hmap : Measurable (fun ω => DLoc.restrict b (X ω)) :=
        (DLoc.measurable_restrict b).comp hXm
      rw [Measure.map_apply hmap hB]
      rfl

private lemma measure_liminf_le_liminf_atTop {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : ℕ → Set α) :
    μ (liminf s atTop) ≤ liminf (fun n => μ (s n)) atTop := by
  let T : ℕ → Set α := fun N => ⋂ j ≥ N, s j
  have hlim : liminf s atTop = ⋃ N, T N := by
    ext x
    rw [Filter.mem_liminf_iff_eventually_mem]
    simp only [Set.mem_iUnion, Set.mem_iInter, ge_iff_le, T, eventually_atTop]
  have hTmono : Monotone T := by
    intro N M hNM x hx
    simp only [T, Set.mem_iInter, ge_iff_le] at hx ⊢
    intro j hj
    exact hx j (le_trans hNM hj)
  calc
    μ (liminf s atTop) = μ (⋃ N, T N) := by rw [hlim]
    _ = ⨆ N, μ (T N) := hTmono.measure_iUnion
    _ ≤ ⨆ N, ⨅ j ≥ N, μ (s j) := by
        apply iSup_mono
        intro N
        apply le_iInf
        intro j
        apply le_iInf
        intro hj
        exact measure_mono (show T N ⊆ s j from by
          intro x hx
          simp only [T, Set.mem_iInter, ge_iff_le] at hx
          exact hx j hj)
    _ = liminf (fun n => μ (s n)) atTop := by
        rw [Filter.liminf_eq_iSup_iInf_of_nat]

/-- Let `Q` be the law of the bridge of `X` to `x`. If the characteristic exponent is at most
`C (1 + u²)` and `p_{1/2} ≤ M p_1(x)`, then for `0 < r ≤ 1` the bridge has a cover by `2 m + 3` intervals
of oscillation at most `2 r`, outside an event of probability at most `K / (m r²)`, where `K` depends only
on `C` and `M`. -/
theorem exists_measure_not_oscCover_bridge_le (C M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {T : LevyTriple} {X : Ω → DLoc}, T.Admissible → IsLevyProcess T X P → HasIntegrableCharFun X P →
      (∀ v : ℝ, ‖T.charExponent v‖ ≤ C * (1 + v ^ 2)) → ∀ x : ℝ, 0 < transitionDensity X P 1 x →
      (∀ y : ℝ, transitionDensity X P (1 / 2) y ≤ M * transitionDensity X P 1 x) →
      ∀ (Q : Measure (D 1 ℝ)) [IsProbabilityMeasure Q],
        (∀ (a : ℝ≥0) (ha : (a : ℝ) < 1), 0 < a →
          Q.map (restrict ha.le) =
            (P.withDensity fun ω => ENNReal.ofReal
              (transitionDensity X P (1 - a) (x - DLoc.eval a (X ω)) / transitionDensity X P 1 x)).map
                fun ω => DLoc.restrict a (X ω)) →
        ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ, 0 < m →
          Q {f | ¬ OscCover f r (2 * m + 3)} ≤ ENNReal.ofReal (K / (m * r ^ 2)) := by
  obtain ⟨K0, hK0pos, hK0⟩ := exists_measure_not_oscCover_le_of_charExponent_le C
  let Mmax : ℝ := max M 1
  have hMmax_pos : 0 < Mmax := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hMmax_nonneg : 0 ≤ Mmax := hMmax_pos.le
  refine ⟨2 * Mmax * K0, mul_pos (mul_pos (by norm_num) hMmax_pos) hK0pos, ?_⟩
  intro Ω _ P _ T X hT hX hint hC x hpos hM Q _ hLaw r hr hr1 m hm
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let c : ℝ := Mmax * K0 / (m * r ^ 2)
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (mul_nonneg hMmax_nonneg hK0pos.le)
      (mul_nonneg hm_pos.le (sq_nonneg r))
  have hbtime (j : ℕ) : (1 / 2 : ℝ) + bridgeOscTime j < 1 := by
    have h := bridgeOscTime_lt_half j
    linarith
  have hbtime_le (j : ℕ) : bridgeOscTime j ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    have h := bridgeOscTime_lt_half j
    show (bridgeOscTime j : ℝ) ≤ 1
    linarith
  obtain ⟨Bhalf, hBhalf_meas, hBhalf_prob, hBhalf_cover⟩ :=
    hK0 P hT hX hC r hr hr1 bridgeHalf
      (by change (0 : ℝ) < 1 / 2; norm_num)
      (by change (1 / 2 : ℝ) ≤ 1; norm_num) m hm
  let Bt : (j : ℕ) → Set (D ((bridgeOscTime j : ℝ≥0) : ℝ) ℝ) := fun j =>
    Classical.choose (hK0 P hT hX hC r hr hr1 (bridgeOscTime j) (bridgeOscTime_pos j)
      (hbtime_le j) m hm)
  have hBt_spec (j : ℕ) :
      MeasurableSet (Bt j) ∧
      P {ω | DLoc.restrict (bridgeOscTime j) (X ω) ∈ Bt j} ≤
        ENNReal.ofReal (K0 / (m * r ^ 2)) ∧
      ∀ g ∉ Bt j, OscCover g r m :=
    Classical.choose_spec (hK0 P hT hX hC r hr hr1 (bridgeOscTime j) (bridgeOscTime_pos j)
      (hbtime_le j) m hm)
  let Cseq : ℕ → Set (D 1 ℝ) := fun j =>
    bridgeIncrement (bridgeOscTime j) (hbtime j).le ⁻¹' Bt j
  let E1 : Set (D 1 ℝ) :=
    BGW.Skorokhod.restrict (show (1 / 2 : ℝ) ≤ 1 by norm_num) ⁻¹' Bhalf
  let E2 : Set (D 1 ℝ) := liminf Cseq atTop
  have hE1 : Q E1 ≤ ENNReal.ofReal c := by
    have hbound : ∀ ω, targetWeight X P x bridgeHalf ω ≤ ENNReal.ofReal Mmax := by
      intro ω
      have h1sub : (1 : ℝ≥0) - bridgeHalf = bridgeHalf := by
        rw [bridgeHalf_eq]
        apply NNReal.coe_injective
        rw [NNReal.coe_sub (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)]
        norm_num
      have hnum : transitionDensity X P (1 - bridgeHalf)
            (x - DLoc.eval bridgeHalf (X ω)) ≤
          Mmax * transitionDensity X P 1 x := by
        rw [h1sub]
        calc
          transitionDensity X P (1 / 2) (x - DLoc.eval bridgeHalf (X ω)) ≤
              M * transitionDensity X P 1 x := hM _
          _ ≤ Mmax * transitionDensity X P 1 x :=
              mul_le_mul_of_nonneg_right (le_max_left M 1) hpos.le
      dsimp only [targetWeight]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpos).mpr hnum)
    calc
      Q E1 ≤ ENNReal.ofReal Mmax * P {ω | DLoc.restrict bridgeHalf (X ω) ∈ Bhalf} :=
        measure_prefix_bad_le_target hX.measurable x hLaw
          (by change (0 : ℝ) < 1 / 2; norm_num)
          (by change (1 / 2 : ℝ) < 1; norm_num) hBhalf_meas hbound
      _ ≤ ENNReal.ofReal Mmax * ENNReal.ofReal (K0 / (m * r ^ 2)) :=
        mul_le_mul' le_rfl hBhalf_prob
      _ = ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_mul hMmax_nonneg]
        congr 1
        dsimp [c]
        ring
  have hCj : ∀ j : ℕ, Q (Cseq j) ≤ ENNReal.ofReal c := by
    intro j
    have hdom := map_shift_targetWeight_le hT hX hint hpos hM (r := bridgeOscTime j) (hbtime j)
    calc
      Q (Cseq j) = Q (bridgeIncrement (bridgeOscTime j) (hbtime j).le ⁻¹' Bt j) := rfl
      _ ≤ ENNReal.ofReal Mmax * P {ω | DLoc.restrict (bridgeOscTime j) (X ω) ∈ Bt j} :=
        measure_increment_bad_le_target hX.measurable x hLaw (bridgeOscTime j) (hbtime j)
          (hBt_spec j).1 hdom
      _ ≤ ENNReal.ofReal Mmax * ENNReal.ofReal (K0 / (m * r ^ 2)) :=
        mul_le_mul' le_rfl (hBt_spec j).2.1
      _ = ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_mul hMmax_nonneg]
        congr 1
        dsimp [c]
        ring
  have hE2 : Q E2 ≤ ENNReal.ofReal c := by
    calc
      Q (liminf Cseq atTop) ≤ liminf (fun j => Q (Cseq j)) atTop :=
        measure_liminf_le_liminf_atTop Q Cseq
      _ ≤ ENNReal.ofReal c := by
        rw [Filter.liminf_eq_iSup_iInf_of_nat]
        apply iSup_le
        intro N
        exact (iInf₂_le N le_rfl).trans (hCj N)
  have hsubset : {f : D 1 ℝ | ¬ OscCover f r (2 * m + 3)} ⊆ E1 ∪ E2 := by
    intro f hf
    by_contra hnot
    have hfE1 : f ∉ E1 := fun h => hnot (Or.inl h)
    have hfE2 : f ∉ E2 := fun h => hnot (Or.inr h)
    obtain ⟨τ, hτmono, hτ0, hτm, hτosc⟩ := hBhalf_cover _ hfE1
    have hfreq : ∃ᶠ j in atTop, f ∉ Cseq j := by
      rw [← Filter.not_eventually]
      intro hev
      exact hfE2 (Filter.mem_liminf_iff_eventually_mem.mpr hev)
    obtain ⟨b, hb0, hb, hterminal⟩ := exists_terminal_oscillation f hr
    obtain ⟨j0, hj0⟩ := exists_bridgeOscTime_ge hb0 hb
    obtain ⟨j, hfj, hjge⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop j0)).exists
    have hbj : b ≤ bridgeOscTime j := by
      have hmonoR : (bridgeOscTime j0 : ℝ) ≤ (bridgeOscTime j : ℝ) := by
        exact_mod_cast monotone_bridgeOscTime hjge
      exact hj0.trans hmonoR
    have hfj' : bridgeIncrement (bridgeOscTime j) (hbtime j).le f ∉ Bt j := by
      simpa [Cseq] using hfj
    have hcoverj : OscCover (bridgeIncrement (bridgeOscTime j) (hbtime j).le f) r m :=
      (hBt_spec j).2.2 _ hfj'
    let bNN : ℝ≥0 := ⟨b, hb0⟩
    have hbNN_le : bNN ≤ bridgeOscTime j := by
      apply NNReal.coe_le_coe.mpr
      exact hbj
    have hbNNtime : (1 / 2 : ℝ) + (bNN : ℝ) < 1 := by
      change (1 / 2 : ℝ) + b < 1
      linarith
    have hmidcover : OscCover (bridgeIncrement bNN hbNNtime.le f) r m :=
      oscCover_bridgeIncrement_mono hbNN_le hbNNtime.le (hbtime j).le hcoverj
    obtain ⟨σ, hσmono, hσ0, hσm, hσosc⟩ := hmidcover
    have hcover16 : OscCover f r (2 * m + 1) := by
      apply oscCover_concatenate f hb0 hb hτmono hτ0 hτm hσmono hσ0 hσm
      · intro i hi s t hs ht
        have hτle : τ (i + 1) ≤ (bridgeHalf : ℝ) :=
          (hτmono (by omega : i + 1 ≤ m)).trans_eq hτm
        have hsle : (s : ℝ) ≤ (bridgeHalf : ℝ) := hs.2.le.trans hτle
        have htle : (t : ℝ) ≤ (bridgeHalf : ℝ) := ht.2.le.trans hτle
        let su : Set.Icc (0 : ℝ) (bridgeHalf : ℝ) := ⟨(s : ℝ), s.2.1, hsle⟩
        let tu : Set.Icc (0 : ℝ) (bridgeHalf : ℝ) := ⟨(t : ℝ), t.2.1, htle⟩
        have hs' : (su : ℝ) ∈ Set.Ico (τ i) (τ (i + 1)) := by simpa [su] using hs
        have ht' : (tu : ℝ) ∈ Set.Ico (τ i) (τ (i + 1)) := by simpa [tu] using ht
        have h := hτosc i hi su tu hs' ht'
        have hhalf_le_one : (bridgeHalf : ℝ) ≤ 1 := by
          rw [bridgeHalf_coe]
          norm_num
        change |f ⟨(su : ℝ), su.2.1, su.2.2.trans hhalf_le_one⟩ -
            f ⟨(tu : ℝ), tu.2.1, tu.2.2.trans hhalf_le_one⟩| ≤ 2 * r at h
        dsimp [su, tu] at h
        exact h
      · intro i hi s t hs ht
        have hσnonneg : 0 ≤ σ i := by
          rw [← hσ0]
          exact hσmono (Nat.zero_le i)
        have hσnext : σ (i + 1) ≤ b := by
          have h := (hσmono (by omega : i + 1 ≤ m)).trans_eq hσm
          exact h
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
        change |f s - f t| ≤ 2 * r
        rw [bridgeIncrement_apply, bridgeIncrement_apply] at h
        have heval (x : Set.Icc (0 : ℝ) 1) (hx : 1 / 2 ≤ (x : ℝ))
            (hxb : (x : ℝ) ≤ 1 / 2 + b) :
            f ⟨1 / 2 + ((x : ℝ) - 1 / 2), add_nonneg (by norm_num) (sub_nonneg.mpr hx),
                by linarith⟩ = f x := by
          congr 1
          apply Subtype.ext
          dsimp
          ring
        rw [heval s (by linarith [hs.1, hσnonneg]) (by linarith [hs.2, hσnext]),
          heval t (by linarith [ht.1, hσnonneg]) (by linarith [ht.2, hσnext])] at h
        simpa only [sub_sub_sub_cancel_right] using h
      · exact hterminal
    exact hf (oscCover_mono_nat (by omega : 2 * m + 1 ≤ 2 * m + 3) hcover16)
  calc
    Q {f | ¬ OscCover f r (2 * m + 3)} ≤ Q (E1 ∪ E2) := measure_mono hsubset
    _ ≤ Q E1 + Q E2 := measure_union_le _ _
    _ ≤ ENNReal.ofReal c + ENNReal.ofReal c := add_le_add hE1 hE2
    _ = ENNReal.ofReal ((2 * Mmax * K0) / (m * r ^ 2)) := by
        rw [← ENNReal.ofReal_add hc_nonneg hc_nonneg]
        congr 1
        dsimp [c]
        ring

/-- If the transition densities converge uniformly in space at every positive time, the densities
`p_{1/2} / p_1(x)` are bounded by the same constant for the whole sequence. -/
theorem exists_forall_transitionDensity_half_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
    {X' : Ω' → DLoc}
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop) (x : ℝ) (hpos : ∀ n, 0 < transitionDensity (X n) (P n) 1 x)
    (hpos' : 0 < transitionDensity X' P' 1 x) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (y : ℝ),
      transitionDensity (X n) (P n) (1 / 2) y ≤ M * transitionDensity (X n) (P n) 1 x := by
  have hhalfpos : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have honepos : (0 : ℝ≥0) < 1 := by norm_num
  obtain ⟨A, hA⟩ := exists_transitionDensity_le hX' hint' hhalfpos
  have hA_nonneg : 0 ≤ A :=
    (transitionDensity_nonneg hX' hint' hhalfpos 0).trans (hA (1 / 2) le_rfl 0)
  have hunif_half : ∀ᶠ n in atTop,
      ∀ y, transitionDensity (X n) (P n) (1 / 2) y < A + 1 := by
    have h := (Metric.tendstoUniformly_iff.mp (hconv (1 / 2 : ℝ≥0) hhalfpos)) 1 zero_lt_one
    filter_upwards [h] with n hn y
    have hb := hn y
    rw [Real.dist_eq] at hb
    have hlt : transitionDensity (X n) (P n) (1 / 2) y <
        transitionDensity X' P' (1 / 2) y + 1 := by
      have := (abs_lt.mp hb).1
      linarith
    exact hlt.trans_le (by linarith [hA (1 / 2) le_rfl y])
  have hunif_one : ∀ᶠ n in atTop,
      transitionDensity X' P' 1 x / 2 < transitionDensity (X n) (P n) 1 x := by
    have h := (Metric.tendstoUniformly_iff.mp (hconv 1 honepos))
      (transitionDensity X' P' 1 x / 2) (half_pos hpos')
    filter_upwards [h] with n hn
    have hb := hn x
    rw [Real.dist_eq] at hb
    linarith [(abs_lt.mp hb).2]
  have hev : ∀ᶠ n in atTop,
      (∀ y, transitionDensity (X n) (P n) (1 / 2) y ≤ A + 1) ∧
        transitionDensity X' P' 1 x / 2 < transitionDensity (X n) (P n) 1 x := by
    filter_upwards [hunif_half, hunif_one] with n hn1 hn2
    exact ⟨fun y => (hn1 y).le, hn2⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hBex : ∀ n : ℕ, ∃ B : ℝ,
      ∀ t ≥ (1 / 2 : ℝ≥0), ∀ y, transitionDensity (X n) (P n) t y ≤ B :=
    fun n => exists_transitionDensity_le (hX n) (hint n) hhalfpos
  let B : ℕ → ℝ := fun n => Classical.choose (hBex n)
  have hB : ∀ n : ℕ, ∀ t ≥ (1 / 2 : ℝ≥0), ∀ y,
      transitionDensity (X n) (P n) t y ≤ B n :=
    fun n => Classical.choose_spec (hBex n)
  let Mfin : ℝ := 1 + ∑ n ∈ Finset.range N,
    |B n / transitionDensity (X n) (P n) 1 x|
  let M : ℝ := max Mfin ((A + 1) / (transitionDensity X' P' 1 x / 2))
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range N,
      |B n / transitionDensity (X n) (P n) 1 x| :=
    Finset.sum_nonneg fun n _ => abs_nonneg _
  have hMfin_pos : 0 < Mfin := by dsimp [Mfin]; linarith
  have hM_pos : 0 < M := lt_of_lt_of_le hMfin_pos (le_max_left _ _)
  refine ⟨M, hM_pos, ?_⟩
  intro n y
  by_cases hn : n < N
  · have hps_pos : 0 < transitionDensity (X n) (P n) 1 x := hpos n
    have hterm_le : |B n / transitionDensity (X n) (P n) 1 x| ≤
        ∑ k ∈ Finset.range N, |B k / transitionDensity (X k) (P k) 1 x| :=
      Finset.single_le_sum
        (f := fun k => |B k / transitionDensity (X k) (P k) 1 x|)
        (a := n) (fun k _ => abs_nonneg _) (Finset.mem_range.mpr hn)
    have hratio : B n / transitionDensity (X n) (P n) 1 x ≤ M := by
      calc
        B n / transitionDensity (X n) (P n) 1 x ≤
            |B n / transitionDensity (X n) (P n) 1 x| := le_abs_self _
        _ ≤ ∑ k ∈ Finset.range N, |B k / transitionDensity (X k) (P k) 1 x| := hterm_le
        _ ≤ Mfin := by dsimp [Mfin]; linarith
        _ ≤ M := le_max_left _ _
    have hmult : transitionDensity (X n) (P n) (1 / 2) y ≤
        M * transitionDensity (X n) (P n) 1 x := by
      exact (hB n (1 / 2) le_rfl y).trans ((div_le_iff₀ hps_pos).mp hratio)
    exact hmult
  · have hnle : N ≤ n := le_of_not_gt hn
    have hlarge := hN n hnle
    have hcpos : 0 < transitionDensity X' P' 1 x / 2 := half_pos hpos'
    have hM_ge : (A + 1) / (transitionDensity X' P' 1 x / 2) ≤ M := le_max_right _ _
    have hRight : A + 1 ≤ M * transitionDensity (X n) (P n) 1 x := by
      calc
        A + 1 = ((A + 1) / (transitionDensity X' P' 1 x / 2)) *
              (transitionDensity X' P' 1 x / 2) := by
                field_simp [ne_of_gt hcpos]
        _ ≤ M * (transitionDensity X' P' 1 x / 2) :=
              mul_le_mul_of_nonneg_right hM_ge hcpos.le
        _ ≤ M * transitionDensity (X n) (P n) 1 x :=
              mul_le_mul_of_nonneg_left (hlarge.2.le) hM_pos.le
    exact (hlarge.1 y).trans hRight

end LevyMaps
