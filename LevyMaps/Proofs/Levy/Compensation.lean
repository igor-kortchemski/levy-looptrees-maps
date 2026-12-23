module

public import LevyMaps.Proofs.Levy.Markov
public import LevyMaps.Proofs.Levy.SmallTime
public import Mathlib.MeasureTheory.Measure.Prod

/-! # A compensation inequality for the jumps of the Lévy process -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}


private lemma bounded_of_continuous_tendsto_atTop_zero
    {b : ℝ → ℝ} (hb : Continuous b) {a L : ℝ}
    (hzero : ∀ x ≤ a, b x = 0) (hlim : Tendsto b atTop (𝓝 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |b x| ≤ C := by
  have hball : ∀ᶠ x in atTop, |b x - L| < 1 := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds L zero_lt_one)] with x hx
    simpa [Real.dist_eq] using hx
  rw [Filter.eventually_atTop] at hball
  obtain ⟨R, hR⟩ := hball
  let R' : ℝ := max R (a + 1)
  have hbdd : BddAbove (|b| '' Icc a R') := by
    apply IsCompact.bddAbove_image isCompact_Icc
    exact hb.abs.continuousOn
  obtain ⟨C1, hC1⟩ := hbdd
  have hCnonneg : 0 ≤ max C1 (|L| + 1) :=
    le_trans (show (0 : ℝ) ≤ |L| + 1 by positivity) (le_max_right _ _)
  refine ⟨max C1 (|L| + 1), hCnonneg, fun x => ?_⟩
  by_cases hxa : x ≤ a
  · have hx0 : |b x| = 0 := by simp [hzero x hxa]
    rw [hx0]
    exact (show (0 : ℝ) ≤ |L| + 1 by positivity).trans (le_max_right _ _)
  · have hx0 : a ≤ x := le_of_lt (lt_of_not_ge hxa)
    by_cases hxR : x ≤ R'
    · have hmem : |b x| ∈ |b| '' Icc a R' := ⟨x, ⟨hx0, hxR⟩, rfl⟩
      exact (hC1 hmem).trans (le_max_left _ _)
    · have hxR' : R' ≤ x := le_of_lt (lt_of_not_ge hxR)
      have hxR0 : R ≤ x := (le_max_left R (a + 1)).trans hxR'
      have hd := hR x hxR0
      have htri : |b x| ≤ |b x - L| + |L| := by
        simpa using abs_add_le (b x - L) L
      have hle : |b x| ≤ 1 + |L| := by linarith
      calc |b x| ≤ 1 + |L| := hle
        _ = |L| + 1 := by ring
        _ ≤ max C1 (|L| + 1) := le_max_right _ _

private lemma measure_Ioi_lt_top_of_admissible (hT : T.Admissible) {a : ℝ} (ha : 0 < a) :
    T.π (Ioi a) ≠ ∞ := by
  let c : ℝ := min a (a ^ 2)
  have hcpos : 0 < c := lt_min ha (by positivity)
  have hmin_ge : ∀ r ∈ Ioi a, c ≤ min r (r ^ 2) := by
    intro r hr
    have har : a < r := hr
    have h1 : a ≤ r := le_of_lt har
    have h2 : a ^ 2 ≤ r ^ 2 := by
      have hr0 : 0 ≤ r := (lt_trans ha har).le
      nlinarith
    exact le_min ((min_le_left a (a ^ 2)).trans h1) ((min_le_right a (a ^ 2)).trans h2)
  have hfin : ∫⁻ r, ENNReal.ofReal (min r (r ^ 2)) ∂T.π < ∞ :=
    Integrable.lintegral_lt_top hT.integrable_min
  have hconst : ∫⁻ r in Ioi a, ENNReal.ofReal c ∂T.π =
      ENNReal.ofReal c * T.π (Ioi a) := by
    rw [lintegral_const, Measure.restrict_apply_univ]
  have hle1 : ENNReal.ofReal c * T.π (Ioi a) ≤
      ∫⁻ r in Ioi a, ENNReal.ofReal (min r (r ^ 2)) ∂T.π := by
    rw [← hconst]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ENNReal.ofReal_le_ofReal (hmin_ge r hr)
  have hle2 : ∫⁻ r in Ioi a, ENNReal.ofReal (min r (r ^ 2)) ∂T.π ≤
      ∫⁻ r, ENNReal.ofReal (min r (r ^ 2)) ∂T.π :=
    setLIntegral_le_lintegral _ _
  have hlt : ENNReal.ofReal c * T.π (Ioi a) < ∞ := lt_of_le_of_lt (hle1.trans hle2) hfin
  intro htop
  rw [htop] at hlt
  have hcne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
  have htopmul : ENNReal.ofReal c * (∞ : ℝ≥0∞) = ∞ := ENNReal.mul_top hcne
  rw [htopmul] at hlt
  exact lt_irrefl ∞ hlt

private lemma integrable_b_of_admissible (hT : T.Admissible)
    {b : ℝ → ℝ} (hb : Continuous b)
    {a L : ℝ} (ha : 0 < a) (hzero : ∀ x ≤ a, b x = 0)
    (hlim : Tendsto b atTop (𝓝 L)) : Integrable b T.π := by
  obtain ⟨C, -, hC⟩ := bounded_of_continuous_tendsto_atTop_zero hb hzero hlim
  have hπ : T.π (Ioi a) ≠ ∞ := measure_Ioi_lt_top_of_admissible hT ha
  refine ⟨hb.measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hle : ∫⁻ r, ENNReal.ofReal ‖b r‖ ∂T.π ≤
      ∫⁻ r, ENNReal.ofReal C * (Ioi a).indicator (fun _ => (1 : ℝ≥0∞)) r ∂T.π := by
    apply lintegral_mono
    intro r
    by_cases hr : r ∈ Ioi a
    · have h := ENNReal.ofReal_le_ofReal (hC r)
      simpa [Real.norm_eq_abs, Set.indicator_of_mem hr] using h
    · have hrb : b r = 0 := hzero r (le_of_not_gt (by simpa [Ioi] using hr))
      simp [Set.indicator_of_notMem hr, hrb]
  calc ∫⁻ r, ENNReal.ofReal ‖b r‖ ∂T.π
      ≤ ∫⁻ r, ENNReal.ofReal C * (Ioi a).indicator (fun _ => (1 : ℝ≥0∞)) r ∂T.π := hle
    _ = ENNReal.ofReal C * T.π (Ioi a) := by
        rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Ioi)]
        congr 1
        exact lintegral_indicator_one measurableSet_Ioi
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hπ)

private lemma countable_setOf_leftLim_ne_of_left_limit {f : ℝ≥0 → ℝ}
    (hleft : ∀ t : ℝ≥0, 0 < t → ∃ l, Tendsto f (𝓝[<] t) (𝓝 l)) :
    {t : ℝ≥0 | 0 < t ∧ Function.leftLim f t ≠ f t}.Countable := by
  classical
  let A : ℕ → Set ℝ≥0 := fun n =>
    {t | 0 < t ∧ 1 / (n + 1 : ℝ) < |Function.leftLim f t - f t|}
  have hA : ∀ n, (A n).Countable := by
    intro n
    have hex : ∀ t ∈ A n, ∃ r : ℝ≥0, r < t ∧ (Ioo r t ∩ A n) = ∅ := by
      intro t ht
      by_contra h
      push Not at h
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht.1⟩
      obtain ⟨l, hl⟩ := hleft t ht.1
      have hleftLim_t : Function.leftLim f t = l :=
        leftLim_eq_of_tendsto (a := t) (f := f) (by simpa using hl)
      have hl' : Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)) := by
        rwa [hleftLim_t]
      have hcont : ContinuousWithinAt (Function.leftLim f) (Iic t) t :=
        continuousWithinAt_leftLim_Iic hl'
      have hlim1 : Tendsto (fun u : ℝ≥0 => Function.leftLim f u) (𝓝[<] t)
          (𝓝 (Function.leftLim f t)) :=
        hcont.tendsto.mono_left (nhdsWithin_mono t Iio_subset_Iic_self)
      have habs : Tendsto (fun u : ℝ≥0 => |Function.leftLim f u - f u|) (𝓝[<] t) (𝓝 0) := by
        have hsub := hlim1.sub hl'
        simpa [sub_self] using hsub.abs
      have hev : ∀ᶠ u in 𝓝[<] t, |Function.leftLim f u - f u| < 1 / (n + 1 : ℝ) :=
        (tendsto_order.1 habs).2 _ (by positivity)
      obtain ⟨r, hrt, hrsub⟩ :=
        ((nhdsLT_basis_of_exists_lt (a := t) ⟨0, ht.1⟩).eventually_iff).mp hev
      apply (h r hrt).ne_empty
      rw [Set.eq_empty_iff_forall_notMem]
      intro u hu
      exact (not_lt_of_ge (hrsub hu.1).le) hu.2.2
    let rho : A n → ℝ≥0 := fun t => Classical.choose (hex t t.2)
    have hrho_lt (t : A n) : rho t < t :=
      (Classical.choose_spec (hex t t.2)).1
    have hrho_disj (t : A n) : Ioo (rho t) (t : ℝ≥0) ∩ A n = ∅ :=
      (Classical.choose_spec (hex t t.2)).2
    have hpd : (Set.univ : Set (A n)).PairwiseDisjoint (fun t : A n => Ioo (rho t) (t : ℝ≥0)) := by
      intro s _ t _ hst
      rw [Function.onFun, Set.disjoint_left]
      intro x hxs hxt
      rcases lt_or_gt_of_ne hst with hlt | hgt
      · have hs_mem : (s : ℝ≥0) ∈ Ioo (rho t) (t : ℝ≥0) ∩ A n :=
          ⟨⟨lt_trans hxt.1 hxs.2, hlt⟩, s.2⟩
        rw [hrho_disj t] at hs_mem
        exact hs_mem
      · have ht_mem : (t : ℝ≥0) ∈ Ioo (rho s) (s : ℝ≥0) ∩ A n :=
          ⟨⟨lt_trans hxs.1 hxt.2, hgt⟩, t.2⟩
        rw [hrho_disj s] at ht_mem
        exact ht_mem
    have hc_sub : (Set.univ : Set (A n)).Countable :=
      Set.PairwiseDisjoint.countable_of_isOpen hpd
        (fun t _ => isOpen_Ioo)
        (fun t _ => nonempty_Ioo.mpr (hrho_lt t))
    exact Set.countable_univ_iff.mp hc_sub
  have hsub : {t : ℝ≥0 | 0 < t ∧ Function.leftLim f t ≠ f t} ⊆ ⋃ n, A n := by
    intro t ht
    have hpos : 0 < |Function.leftLim f t - f t| :=
      abs_pos.mpr (sub_ne_zero.mpr ht.2)
    obtain ⟨n, hn⟩ := exists_nat_gt (|Function.leftLim f t - f t|)⁻¹
    have hn' : (|Function.leftLim f t - f t|)⁻¹ < (n + 1 : ℝ) := by
      exact hn.trans (by norm_num)
    have hfrac : 1 / (n + 1 : ℝ) < |Function.leftLim f t - f t| := by
      rw [div_lt_iff₀ (by positivity)]
      calc 1 < (n + 1 : ℝ) * |Function.leftLim f t - f t| := by
            have := mul_lt_mul_of_pos_left hn' hpos
            field_simp at this
            nlinarith
        _ = |Function.leftLim f t - f t| * (n + 1 : ℝ) := by ring
    exact Set.mem_iUnion.mpr ⟨n, ht.1, hfrac⟩
  exact (countable_iUnion hA).mono hsub

private noncomputable def leftApproxReal (n : ℕ) (s : ℝ≥0) : ℝ :=
  ((⌈(2 : ℝ) ^ n * (s : ℝ)⌉₊ - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n

private noncomputable def leftApprox (n : ℕ) (s : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (leftApproxReal n s)

private lemma leftApproxReal_nonneg (n : ℕ) (s : ℝ≥0) : 0 ≤ leftApproxReal n s := by
  dsimp [leftApproxReal]
  positivity

private lemma leftApproxReal_le (n : ℕ) (s : ℝ≥0) : leftApproxReal n s ≤ s := by
  by_cases hs : s = 0
  · subst hs
    simp [leftApproxReal]
  · dsimp [leftApproxReal]
    let a : ℝ := (2 : ℝ) ^ n
    have ha : 0 < a := by dsimp [a]; positivity
    have hs0 : 0 < (s : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
    let m : ℕ := ⌈a * (s : ℝ)⌉₊
    have hmpos : 0 < m := by
      dsimp [m]
      rw [Nat.ceil_pos]
      positivity
    have hsub : (m - 1 : ℕ) < ⌈a * (s : ℝ)⌉₊ := by
      simpa [m] using (Nat.sub_one_lt_of_lt hmpos)
    have hlt : ((m - 1 : ℕ) : ℝ) < a * (s : ℝ) :=
      (Nat.lt_ceil (α := ℝ) (a := a * (s : ℝ))).mp hsub
    rw [div_le_iff₀ ha]
    calc ((m - 1 : ℕ) : ℝ) ≤ a * (s : ℝ) := hlt.le
      _ = (s : ℝ) * a := mul_comm _ _

private lemma leftApproxReal_lt (n : ℕ) {s : ℝ≥0} (hs : s ≠ 0) :
    leftApproxReal n s < s := by
  dsimp [leftApproxReal]
  let a : ℝ := (2 : ℝ) ^ n
  have ha : 0 < a := by dsimp [a]; positivity
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
  let m : ℕ := ⌈a * (s : ℝ)⌉₊
  have hm1 : 1 ≤ m := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hm0
    have hle0 : a * (s : ℝ) ≤ 0 := by
      simpa [m] using (Nat.ceil_eq_zero.mp hm0)
    linarith [mul_pos ha hs0]
  have hltm : ((m - 1 : ℕ) : ℝ) < a * (s : ℝ) := by
    have hsub : (m - 1 : ℕ) < ⌈a * (s : ℝ)⌉₊ := by
      simpa [m] using (Nat.sub_one_lt_of_lt (by omega : 0 < m))
    exact (Nat.lt_ceil (α := ℝ) (a := a * (s : ℝ))).mp hsub
  rw [div_lt_iff₀ ha]
  calc ((m - 1 : ℕ) : ℝ) < a * (s : ℝ) := hltm
    _ = (s : ℝ) * a := mul_comm _ _

private lemma leftApprox_coe (n : ℕ) (s : ℝ≥0) :
    (leftApprox n s : ℝ) = leftApproxReal n s :=
  Real.coe_toNNReal _ (leftApproxReal_nonneg n s)

private lemma leftApprox_le (n : ℕ) (s : ℝ≥0) : leftApprox n s ≤ s := by
  rw [← NNReal.coe_le_coe, leftApprox_coe]
  exact leftApproxReal_le n s

private lemma leftApprox_lt_of_ne (n : ℕ) {s : ℝ≥0} (hs : s ≠ 0) :
    leftApprox n s < s := by
  rw [← NNReal.coe_lt_coe, leftApprox_coe]
  exact leftApproxReal_lt n hs

private lemma leftApprox_tendsto (s : ℝ≥0) :
    Tendsto (fun n => leftApprox n s) atTop (𝓝 s) := by
  by_cases hs : s = 0
  · subst hs
    simp [leftApprox, leftApproxReal]
  · rw [← NNReal.tendsto_coe]
    have hs0 : 0 < (s : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hs
    have hqle : ∀ n, (leftApprox n s : ℝ) ≤ (s : ℝ) := by
      intro n
      rw [leftApprox_coe]
      exact leftApproxReal_le n s
    have hdiff : ∀ n, (s : ℝ) - (leftApprox n s : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by
      intro n
      let a : ℝ := (2 : ℝ) ^ n
      have ha : 0 < a := by dsimp [a]; positivity
      let m : ℕ := ⌈a * (s : ℝ)⌉₊
      have hm : a * (s : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
      have hmpos : 0 < m := by
        dsimp [m]
        rw [Nat.ceil_pos]
        positivity
      have hm1 : 1 ≤ m := hmpos
      have hqeq : (leftApprox n s : ℝ) = ((m - 1 : ℕ) : ℝ) / a := by
        rw [leftApprox_coe]
        dsimp [leftApproxReal, m, a]
      have hdiv : (s : ℝ) ≤ (m : ℝ) / a := by
        rw [le_div_iff₀ ha]
        simpa [mul_comm] using hm
      have h1 : (s : ℝ) - 1 / a ≤ (m : ℝ) / a - 1 / a := by linarith
      have h2 : 1 / a = ((2 : ℝ) ^ n)⁻¹ := by simp [a]
      have h3 : (m : ℝ) / a - 1 / a = ((m - 1 : ℕ) : ℝ) / a := by
        rw [← sub_div, Nat.cast_sub hm1]
        norm_num
      rw [hqeq]
      linarith
    have hnonneg : ∀ n, 0 ≤ (s : ℝ) - (leftApprox n s : ℝ) := fun n =>
      sub_nonneg.mpr (hqle n)
    have hzero : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
      simpa [Function.comp_def] using h
    have hsub : Tendsto (fun n => (s : ℝ) - (leftApprox n s : ℝ)) atTop (𝓝 0) :=
      squeeze_zero hnonneg hdiff hzero
    have hback : Tendsto (fun n => (s : ℝ) - ((s : ℝ) - (leftApprox n s : ℝ))) atTop
        (𝓝 ((s : ℝ) - 0)) :=
      tendsto_const_nhds.sub hsub
    simpa [sub_sub_cancel] using hback

private lemma measurable_uncurry_leftLim {Ω : Type*} [MeasurableSpace Ω]
    (H : ℝ≥0 → Ω → ℝ) (hHmeas : Measurable (Function.uncurry H))
    (hHleft : ∀ ω, ∀ t : ℝ≥0, 0 < t →
      ∃ l, Tendsto (fun s => H s ω) (𝓝[<] t) (𝓝 l)) :
    Measurable (fun p : ℝ≥0 × Ω => Function.leftLim (fun s => H s p.2) p.1) := by
  classical
  have hqmeas (n : ℕ) : Measurable (leftApprox n) := by
    change Measurable (fun s : ℝ≥0 => Real.toNNReal (leftApproxReal n s))
    apply measurable_real_toNNReal.comp
    unfold leftApproxReal
    apply Measurable.div_const
    have hceil : Measurable (fun s : ℝ≥0 => ⌈(2 : ℝ) ^ n * (s : ℝ)⌉₊) :=
      Nat.measurable_ceil.comp (measurable_const.mul
        (measurable_subtype_coe.comp measurable_id))
    have hnum : Measurable (fun s : ℝ≥0 =>
        ((⌈(2 : ℝ) ^ n * (s : ℝ)⌉₊ - 1 : ℕ) : ℝ)) :=
      (measurable_of_countable (fun k : ℕ => ((k - 1 : ℕ) : ℝ))).comp hceil
    exact hnum
  let F : ℕ → ℝ≥0 × Ω → ℝ := fun n p => H (leftApprox n p.1) p.2
  have hF_meas (n : ℕ) : Measurable (F n) := by
    have hmap : Measurable (fun p : ℝ≥0 × Ω => (leftApprox n p.1, p.2)) :=
      ((hqmeas n).comp measurable_fst).prodMk measurable_snd
    simpa [F, Function.comp_def, Function.uncurry] using hHmeas.comp hmap
  have hlim : ∀ p : ℝ≥0 × Ω, Tendsto (fun n => F n p) atTop
      (𝓝 (Function.leftLim (fun s => H s p.2) p.1)) := by
    intro p
    rcases eq_or_ne p.1 0 with h0 | hne
    · rw [h0]
      have hleft0 : Function.leftLim (fun s : ℝ≥0 => H s p.2) 0 = H 0 p.2 :=
        leftLim_eq_of_isBot (f := fun s : ℝ≥0 => H s p.2) isBot_zero
      rw [hleft0]
      have hz : ∀ n, leftApprox n 0 = 0 := by
        intro n
        rw [← NNReal.coe_inj, leftApprox_coe]
        simp [leftApproxReal]
      have hconst : (fun n => F n p) = fun _ => H 0 p.2 := by
        funext n
        simp [F, h0, hz n]
      rw [hconst]
      exact tendsto_const_nhds
    · have hp0 : 0 < p.1 := pos_iff_ne_zero.mpr hne
      have : (𝓝[<] p.1).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hp0⟩
      obtain ⟨l, hl⟩ := hHleft p.2 p.1 hp0
      have hleft_eq : Function.leftLim (fun s => H s p.2) p.1 = l :=
        leftLim_eq_of_tendsto (by simpa using hl)
      rw [hleft_eq]
      have hq_lt : ∀ᶠ n in atTop, leftApprox n p.1 < p.1 :=
        Eventually.of_forall fun n => leftApprox_lt_of_ne n hne
      have hq_within : Tendsto (fun n => leftApprox n p.1) atTop (𝓝[<] p.1) :=
        tendsto_nhdsWithin_iff.mpr ⟨leftApprox_tendsto p.1, hq_lt⟩
      exact hl.comp hq_within
  exact measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr hlim)


private noncomputable def gridStep (K : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  K / (n + 1 : ℝ≥0)

private noncomputable def gridTime (K : ℝ≥0) (n : ℕ) (i : ℕ) : ℝ≥0 :=
  (i : ℝ≥0) * gridStep K n

private noncomputable def gridLeft (K : ℝ≥0) (n : ℕ) (s : ℝ) : ℝ≥0 :=
  ((⌈s / (gridStep K n : ℝ)⌉₊ - 1 : ℕ) : ℝ≥0) * gridStep K n

private lemma gridStep_pos {K : ℝ≥0} (hK : 0 < K) (n : ℕ) : 0 < gridStep K n := by
  dsimp [gridStep]
  exact div_pos hK (by positivity : (0 : ℝ≥0) < (n + 1 : ℝ≥0))

private lemma gridStep_coe (K : ℝ≥0) (n : ℕ) :
    (gridStep K n : ℝ) = (K : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  simp [gridStep, NNReal.coe_div]

private lemma gridStep_tendsto_R (K : ℝ≥0) :
    Tendsto (fun n : ℕ => (gridStep K n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (K : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (K : ℝ)).comp (tendsto_add_atTop_nat 1)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  exact (gridStep_coe K n).symm

private lemma gridTime_coe (K : ℝ≥0) (n i : ℕ) :
    (gridTime K n i : ℝ) = (i : ℝ) * (gridStep K n : ℝ) := by
  simp [gridTime, NNReal.coe_mul]

private lemma gridTime_zero (K : ℝ≥0) (n : ℕ) : gridTime K n 0 = 0 := by
  simp [gridTime]

private lemma gridTime_last (K : ℝ≥0) (n : ℕ) : gridTime K n (n + 1) = K := by
  rw [← NNReal.coe_inj, gridTime_coe, gridStep_coe]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

private lemma gridTime_mono (K : ℝ≥0) (n : ℕ) : Monotone (gridTime K n) := by
  intro a b hab
  rw [← NNReal.coe_le_coe, gridTime_coe, gridTime_coe]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (gridStep K n).2

private lemma gridTime_strictMono {K : ℝ≥0} (hK : 0 < K) (n : ℕ) :
    StrictMono (gridTime K n) := by
  intro a b hab
  rw [← NNReal.coe_lt_coe, gridTime_coe, gridTime_coe]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) (gridStep_pos hK n)

private lemma gridTime_le_K {K : ℝ≥0} {n i : ℕ} (hi : i ≤ n + 1) :
    gridTime K n i ≤ K := by
  simpa [gridTime_last] using gridTime_mono K n hi

private lemma gridTime_sub_one (K : ℝ≥0) (n i : ℕ) :
    (gridTime K n (i + 1) : ℝ) - (gridTime K n i : ℝ) = (gridStep K n : ℝ) := by
  rw [gridTime_coe, gridTime_coe]
  push_cast
  ring

private lemma gridLeft_eq_gridTime (K : ℝ≥0) (n : ℕ) (s : ℝ) :
    gridLeft K n s = gridTime K n (⌈s / (gridStep K n : ℝ)⌉₊ - 1) := rfl

private lemma gridLeft_coe (K : ℝ≥0) (n : ℕ) (s : ℝ) :
    (gridLeft K n s : ℝ) =
      ((⌈s / (gridStep K n : ℝ)⌉₊ - 1 : ℕ) : ℝ) * (gridStep K n : ℝ) := by
  dsimp [gridLeft]
  norm_cast

private lemma gridLeft_le {K : ℝ≥0} (hK : 0 < K) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (gridLeft K n s : ℝ) ≤ s := by
  have hpos : 0 < (gridStep K n : ℝ) := by exact_mod_cast gridStep_pos hK n
  let m : ℕ := ⌈s / (gridStep K n : ℝ)⌉₊
  by_cases hs0 : s = 0
  · subst hs0
    simp [gridLeft]
  · have hsgt : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hm : 0 < m := by
      dsimp [m]
      rw [Nat.ceil_pos]
      positivity
    have hlt : ((m - 1 : ℕ) : ℝ) < s / (gridStep K n : ℝ) := by
      have hsub : (m - 1 : ℕ) < ⌈s / (gridStep K n : ℝ)⌉₊ := by
        simpa [m] using (Nat.sub_one_lt_of_lt hm)
      exact (Nat.lt_ceil (α := ℝ) (a := s / (gridStep K n : ℝ))).mp hsub
    have hle : ((m - 1 : ℕ) : ℝ) ≤ s / (gridStep K n : ℝ) := hlt.le
    rw [gridLeft_coe]
    have := (le_div_iff₀ hpos).mp hle
    simpa [mul_comm] using this

private lemma gridLeft_lt {K : ℝ≥0} (hK : 0 < K) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (gridLeft K n s : ℝ) < s := by
  have hpos : 0 < (gridStep K n : ℝ) := by exact_mod_cast gridStep_pos hK n
  let m : ℕ := ⌈s / (gridStep K n : ℝ)⌉₊
  have hm : 0 < m := by
    dsimp [m]
    rw [Nat.ceil_pos]
    positivity
  have hsub : (m - 1 : ℕ) < ⌈s / (gridStep K n : ℝ)⌉₊ := by
    simpa [m] using (Nat.sub_one_lt_of_lt hm)
  have hlt : ((m - 1 : ℕ) : ℝ) < s / (gridStep K n : ℝ) :=
    (Nat.lt_ceil (α := ℝ) (a := s / (gridStep K n : ℝ))).mp hsub
  rw [gridLeft_coe]
  have := (lt_div_iff₀ hpos).mp hlt
  simpa [mul_comm] using this

private lemma gridLeft_sub_le {K : ℝ≥0} (hK : 0 < K) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s - (gridLeft K n s : ℝ) ≤ (gridStep K n : ℝ) := by
  have hpos : 0 < (gridStep K n : ℝ) := by exact_mod_cast gridStep_pos hK n
  let m : ℕ := ⌈s / (gridStep K n : ℝ)⌉₊
  by_cases hs0 : s = 0
  · subst hs0
    simp [gridLeft]
  · have hsgt : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hm : 0 < m := by
      dsimp [m]
      rw [Nat.ceil_pos]
      positivity
    have hleceil : s / (gridStep K n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hle : s ≤ (m : ℝ) * (gridStep K n : ℝ) := by
      have := (div_le_iff₀ hpos).mp hleceil
      simpa [mul_comm] using this
    have hm1 : 1 ≤ m := hm
    have hmcast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
      have hnat : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
      have h' : (m : ℝ) = ((m - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa using h'
    rw [gridLeft_coe]
    calc s - ((m - 1 : ℕ) : ℝ) * (gridStep K n : ℝ)
        ≤ (m : ℝ) * (gridStep K n : ℝ) - ((m - 1 : ℕ) : ℝ) * (gridStep K n : ℝ) := by
          linarith
      _ = ((m : ℝ) - ((m - 1 : ℕ) : ℝ)) * (gridStep K n : ℝ) := by ring
      _ = 1 * (gridStep K n : ℝ) := by rw [hmcast]; ring
      _ = (gridStep K n : ℝ) := one_mul _

private lemma gridLeft_tendsto {K : ℝ≥0} (hK : 0 < K) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => gridLeft K n s) atTop (𝓝 (Real.toNNReal s)) := by
  rw [← NNReal.tendsto_coe, Real.coe_toNNReal s hs]
  have hnonneg : ∀ n : ℕ, 0 ≤ s - (gridLeft K n s : ℝ) := fun n =>
    sub_nonneg.mpr (gridLeft_le hK n hs)
  have hbound : ∀ n : ℕ, s - (gridLeft K n s : ℝ) ≤ (gridStep K n : ℝ) := fun n =>
    gridLeft_sub_le hK n hs
  have hsub : Tendsto (fun n : ℕ => s - (gridLeft K n s : ℝ)) atTop (𝓝 0) :=
    squeeze_zero hnonneg hbound (gridStep_tendsto_R K)
  have hback : Tendsto (fun n : ℕ => s - (s - (gridLeft K n s : ℝ))) atTop (𝓝 (s - 0)) :=
    tendsto_const_nhds.sub hsub
  simpa [sub_sub_cancel] using hback

private lemma gridLeft_eq_of_mem_Ioc {K : ℝ≥0} (hK : 0 < K) (n i : ℕ) {s : ℝ}
    (hs : s ∈ Ioc (gridTime K n i : ℝ) (gridTime K n (i + 1) : ℝ)) :
    gridLeft K n s = gridTime K n i := by
  rw [gridLeft_eq_gridTime]
  have hpos : 0 < (gridStep K n : ℝ) := by exact_mod_cast gridStep_pos hK n
  have hti : (gridTime K n i : ℝ) = (i : ℝ) * (gridStep K n : ℝ) := gridTime_coe K n i
  have hti1 : (gridTime K n (i + 1) : ℝ) = ((i + 1 : ℕ) : ℝ) * (gridStep K n : ℝ) :=
    gridTime_coe K n (i + 1)
  have hlo : (i : ℝ) < s / (gridStep K n : ℝ) := by
    have hlt : (i : ℝ) * (gridStep K n : ℝ) < s := by simpa [hti] using hs.1
    exact (lt_div_iff₀ hpos).mpr hlt
  have hhi : s / (gridStep K n : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by
    have hle : s ≤ ((i + 1 : ℕ) : ℝ) * (gridStep K n : ℝ) := by
      simpa [hti1] using hs.2
    exact (div_le_iff₀ hpos).mpr hle
  have hceil_ge : i < ⌈s / (gridStep K n : ℝ)⌉₊ :=
    (Nat.lt_ceil (α := ℝ) (a := s / (gridStep K n : ℝ))).mpr hlo
  have hceil_le : ⌈s / (gridStep K n : ℝ)⌉₊ ≤ i + 1 :=
    (Nat.ceil_le).mpr hhi
  have heq : ⌈s / (gridStep K n : ℝ)⌉₊ = i + 1 := le_antisymm hceil_le (Nat.succ_le_of_lt hceil_ge)
  rw [heq]
  simp

private lemma lintegral_gridLeft (A : ℝ≥0 → ℝ≥0∞) {K : ℝ≥0} (hK : 0 < K) (n : ℕ) :
    ∫⁻ s in Icc (0 : ℝ) (K : ℝ), A (gridLeft K n s) =
      ∑ i ∈ Finset.range (n + 1),
        A (gridTime K n i) * ENNReal.ofReal (gridStep K n : ℝ) := by
  have hIoc : Ioc (0 : ℝ) (K : ℝ) =
      ⋃ i ∈ Finset.range (n + 1),
        Ioc (gridTime K n i : ℝ) (gridTime K n (i + 1) : ℝ) := by
    ext s
    constructor
    · rintro ⟨hs0, hsK⟩
      have hpos : 0 < s := hs0
      have hstep : 0 < (gridStep K n : ℝ) := by exact_mod_cast gridStep_pos hK n
      let j : ℕ := ⌈s / (gridStep K n : ℝ)⌉₊ - 1
      have hceil_ge : 0 < ⌈s / (gridStep K n : ℝ)⌉₊ := by
        rw [Nat.ceil_pos]
        positivity
      have hjle : j ≤ n := by
        have hle : s / (gridStep K n : ℝ) ≤ (n + 1 : ℝ) := by
          have hKval : (K : ℝ) = (n + 1 : ℝ) * (gridStep K n : ℝ) := by
            have hlast := congrArg (fun x : ℝ≥0 => (x : ℝ)) (gridTime_last K n)
            simpa [gridTime_coe] using hlast.symm
          rw [div_le_iff₀ hstep]
          calc s ≤ (K : ℝ) := hsK
            _ = (n + 1 : ℝ) * (gridStep K n : ℝ) := hKval
        have hceil_le : ⌈s / (gridStep K n : ℝ)⌉₊ ≤ n + 1 :=
          (Nat.ceil_le).mpr (by simpa [Nat.cast_add, Nat.cast_one] using hle)
        dsimp [j]
        omega
      have hjlt : (j : ℝ) < s / (gridStep K n : ℝ) := by
        dsimp [j]
        have hsub : (⌈s / (gridStep K n : ℝ)⌉₊ - 1 : ℕ) <
            ⌈s / (gridStep K n : ℝ)⌉₊ := Nat.sub_one_lt_of_lt hceil_ge
        exact (Nat.lt_ceil (α := ℝ) (a := s / (gridStep K n : ℝ))).mp hsub
      have hle_j : s / (gridStep K n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
        dsimp [j]
        have hceil_le_self : s / (gridStep K n : ℝ) ≤
            (⌈s / (gridStep K n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        have hadd : ((⌈s / (gridStep K n : ℝ)⌉₊ - 1 : ℕ) + 1 : ℕ) =
            ⌈s / (gridStep K n : ℝ)⌉₊ := Nat.sub_add_cancel (Nat.succ_le_of_lt hceil_ge)
        rw [hadd]
        exact hceil_le_self
      refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hjle), ?_⟩
      have hlo : (gridTime K n j : ℝ) < s := by
        rw [gridTime_coe]
        exact (lt_div_iff₀ hstep).mp hjlt
      have hhi : s ≤ (gridTime K n (j + 1) : ℝ) := by
        rw [gridTime_coe]
        have := (div_le_iff₀ hstep).mp hle_j
        simpa [mul_comm] using this
      exact ⟨hlo, hhi⟩
    · intro hs
      rcases Set.mem_iUnion₂.mp hs with ⟨i, hi, hsi⟩
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h0le : (0 : ℝ) ≤ (gridTime K n i : ℝ) := by positivity
      exact ⟨lt_of_le_of_lt h0le hsi.1, le_trans hsi.2 (gridTime_le_K (by omega))⟩
  have hpd : Set.PairwiseDisjoint (↑(Finset.range (n + 1)))
      (fun i : ℕ => Ioc (gridTime K n i : ℝ) (gridTime K n (i + 1) : ℝ)) := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro s hsi hsj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (gridTime K n (i + 1) : ℝ) ≤ (gridTime K n j : ℝ) := by
        have hmos : (i + 1) ≤ j := Nat.succ_le_of_lt hlt
        exact_mod_cast gridTime_mono K n hmos
      exact (not_lt_of_ge (le_trans hsi.2 hle)) hsj.1
    · have hle : (gridTime K n (j + 1) : ℝ) ≤ (gridTime K n i : ℝ) := by
        have hmos : (j + 1) ≤ i := Nat.succ_le_of_lt hgt
        exact_mod_cast gridTime_mono K n hmos
      exact (not_lt_of_ge (le_trans hsj.2 hle)) hsi.1
  calc ∫⁻ s in Icc (0 : ℝ) (K : ℝ), A (gridLeft K n s)
      = ∫⁻ s in Ioc (0 : ℝ) (K : ℝ), A (gridLeft K n s) := by
        rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (α := ℝ) (a := (0 : ℝ)) (b := (K : ℝ)))]
    _ = ∫⁻ s in ⋃ i ∈ Finset.range (n + 1),
          Ioc (gridTime K n i : ℝ) (gridTime K n (i + 1) : ℝ), A (gridLeft K n s) := by
        rw [hIoc]
    _ = ∑ i ∈ Finset.range (n + 1),
          ∫⁻ s in Ioc (gridTime K n i : ℝ) (gridTime K n (i + 1) : ℝ), A (gridLeft K n s) := by
        rw [lintegral_biUnion_finset hpd (fun i _ => measurableSet_Ioc)]
    _ = ∑ i ∈ Finset.range (n + 1),
          A (gridTime K n i) * ENNReal.ofReal (gridStep K n : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hcon : ∀ s ∈ Ioc (gridTime K n i : ℝ) (gridTime K n (i + 1) : ℝ),
            A (gridLeft K n s) = A (gridTime K n i) := by
          intro s hs
          rw [gridLeft_eq_of_mem_Ioc hK n i hs]
        rw [setLIntegral_congr_fun measurableSet_Ioc hcon]
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, gridTime_sub_one]


private lemma gridLeft_measurable (K : ℝ≥0) (n : ℕ) : Measurable (gridLeft K n) := by
  have hceil : Measurable (fun s : ℝ => ⌈s / (gridStep K n : ℝ)⌉₊) :=
    Nat.measurable_ceil.comp (measurable_id.div_const _)
  have hindex : Measurable (fun s : ℝ => ((⌈s / (gridStep K n : ℝ)⌉₊ - 1 : ℕ) : ℝ≥0)) :=
    (measurable_of_countable (fun k : ℕ => ((k - 1 : ℕ) : ℝ≥0))).comp hceil
  exact hindex.mul_const (gridStep K n)

private lemma lintegral_leftLim_eq_target
    {H : ℝ≥0 → Ω → ℝ} (hHmeas : Measurable (Function.uncurry H))
    (hHleft : ∀ ω, ∀ t : ℝ≥0, 0 < t → ∃ l, Tendsto (fun s => H s ω) (𝓝[<] t) (𝓝 l))
    {K : ℝ≥0} :
    ∫⁻ s in Icc (0 : ℝ) (K : ℝ),
        ∫⁻ ω, ENNReal.ofReal (Function.leftLim (fun u : ℝ≥0 => H u ω) s.toNNReal) ∂P
      = ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) (K : ℝ),
          ENNReal.ofReal (H s.toNNReal ω) ∂volume ∂P := by
  let L : ℝ → Ω → ℝ≥0∞ := fun s ω =>
    ENNReal.ofReal (Function.leftLim (fun u : ℝ≥0 => H u ω) s.toNNReal)
  have hL_uncurry : Measurable (Function.uncurry L) := by
    have h1 : Measurable (fun p : ℝ≥0 × Ω =>
        ENNReal.ofReal (Function.leftLim (fun u : ℝ≥0 => H u p.2) p.1)) :=
      ENNReal.measurable_ofReal.comp (measurable_uncurry_leftLim H hHmeas hHleft)
    have hmap : Measurable (fun p : ℝ × Ω => (Real.toNNReal p.1, p.2)) :=
      (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
    change Measurable (fun p : ℝ × Ω =>
      ENNReal.ofReal (Function.leftLim (fun u : ℝ≥0 => H u p.2) (Real.toNNReal p.1)))
    exact h1.comp hmap
  rw [lintegral_lintegral_swap (μ := volume.restrict (Icc (0 : ℝ) (K : ℝ))) (ν := P)
    hL_uncurry.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards with ω
  let D : Set ℝ≥0 := {u | 0 < u ∧ Function.leftLim (fun u : ℝ≥0 => H u ω) u ≠ H u ω}
  have hD : D.Countable := countable_setOf_leftLim_ne_of_left_limit (hHleft ω)
  let S : Set ℝ := {s | s ∈ Icc (0 : ℝ) (K : ℝ) ∧ Real.toNNReal s ∈ D}
  have hS : S.Countable := by
    refine MapsTo.countable_of_injOn (f := Real.toNNReal) ?_ ?_ hD
    · intro s hs
      exact hs.2
    · intro s hs r hr hsr
      have hs0 : 0 ≤ s := hs.1.1
      have hr0 : 0 ≤ r := hr.1.1
      have hval : s = r := by
        have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hsr
        simpa [Real.coe_toNNReal s hs0, Real.coe_toNNReal r hr0] using this
      exact hval
  have hae : (fun s => L s ω) =ᵐ[volume.restrict (Icc (0 : ℝ) (K : ℝ))]
      fun s => ENNReal.ofReal (H s.toNNReal ω) := by
    filter_upwards [ae_mono Measure.restrict_le_self (hS.ae_notMem volume),
      ae_restrict_mem measurableSet_Icc] with s hnotS hmem
    by_cases hs0 : s = 0
    · subst hs0
      have hleft0 : Function.leftLim (fun u : ℝ≥0 => H u ω) 0 = H 0 ω :=
        leftLim_eq_of_isBot (f := fun u : ℝ≥0 => H u ω) isBot_zero
      simp [L, Real.toNNReal_zero, hleft0]
    · have hsgt : 0 < s := lt_of_le_of_ne hmem.1 (Ne.symm hs0)
      have hu_pos : 0 < Real.toNNReal s := Real.toNNReal_pos.mpr hsgt
      have hnotD : Real.toNNReal s ∉ D := fun hmemD => hnotS ⟨hmem, hmemD⟩
      have hleft_eq : Function.leftLim (fun u : ℝ≥0 => H u ω) (Real.toNNReal s) =
          H (Real.toNNReal s) ω := by
        by_contra hne
        exact hnotD ⟨hu_pos, hne⟩
      simp [L, hleft_eq]
  exact lintegral_congr_ae hae

private lemma tendsto_lintegral_gridLeft_target
    {H : ℝ≥0 → Ω → ℝ} {M : ℝ} (hHmeas : Measurable (Function.uncurry H))
    (hHleft : ∀ ω, ∀ t : ℝ≥0, 0 < t → ∃ l, Tendsto (fun s => H s ω) (𝓝[<] t) (𝓝 l))
    (hHM : ∀ s ω, H s ω ≤ M) {K : ℝ≥0} (hK : 0 < K) :
    Tendsto (fun n : ℕ => ∫⁻ s in Icc (0 : ℝ) (K : ℝ),
      ∫⁻ ω, ENNReal.ofReal (H (gridLeft K n s) ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) (K : ℝ),
        ENNReal.ofReal (H s.toNNReal ω) ∂volume ∂P)) := by
  classical
  let F : ℕ → ℝ → Ω → ℝ≥0∞ := fun n s ω => ENNReal.ofReal (H (gridLeft K n s) ω)
  have hF_meas (n : ℕ) : Measurable (Function.uncurry (F n)) := by
    have hmap : Measurable (fun p : ℝ × Ω => (gridLeft K n p.1, p.2)) :=
      (gridLeft_measurable K n).comp measurable_fst |>.prodMk measurable_snd
    change Measurable (fun p : ℝ × Ω => ENNReal.ofReal (H (gridLeft K n p.1) p.2))
    exact ENNReal.measurable_ofReal.comp (hHmeas.comp hmap)
  let G : ℕ → ℝ → ℝ≥0∞ := fun n s => ∫⁻ ω, F n s ω ∂P
  have hG_meas (n : ℕ) : Measurable (G n) :=
    (hF_meas n).lintegral_prod_right
  have hinner (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (K : ℝ)) :
      Tendsto (fun n => G n s) atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal
          (Function.leftLim (fun u : ℝ≥0 => H u ω) s.toNNReal) ∂P)) := by
    let Φ : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
      (Function.leftLim (fun u : ℝ≥0 => H u ω) s.toNNReal)
    have hFs_meas (n : ℕ) : Measurable (F n s) := by
      have hmap : Measurable (fun ω : Ω => (gridLeft K n s, ω)) :=
        measurable_const.prodMk measurable_id
      have h := hHmeas.comp hmap
      simpa [F, Function.uncurry, Function.comp_def] using
        ENNReal.measurable_ofReal.comp h
    have hbound (n : ℕ) : F n s ≤ᵐ[P] fun _ => ENNReal.ofReal M :=
      Eventually.of_forall fun ω => ENNReal.ofReal_le_ofReal (hHM _ ω)
    have hfin : ∫⁻ _, ENNReal.ofReal M ∂P ≠ ∞ := by simp
    have hlimω : ∀ᵐ ω ∂P, Tendsto (fun n => F n s ω) atTop (𝓝 (Φ ω)) := by
      filter_upwards with ω
      have hHlim : Tendsto (fun n => H (gridLeft K n s) ω) atTop
          (𝓝 (Function.leftLim (fun u : ℝ≥0 => H u ω) s.toNNReal)) := by
        by_cases hs0 : s = 0
        · subst hs0
          have hg0 : ∀ n, gridLeft K n 0 = 0 := by
            intro n
            simp [gridLeft]
          have hleft0 : Function.leftLim (fun u : ℝ≥0 => H u ω) (Real.toNNReal 0) =
              H 0 ω := by
            simpa [Real.toNNReal_zero] using
              (leftLim_eq_of_isBot (f := fun u : ℝ≥0 => H u ω) isBot_zero)
          simp only [hg0]
          rw [hleft0]
          exact tendsto_const_nhds
        · have hsgt : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have hsge : 0 ≤ s := hs.1
          have hu_pos : 0 < Real.toNNReal s := Real.toNNReal_pos.mpr hsgt
          have : (𝓝[<] (Real.toNNReal s)).NeBot :=
            nhdsLT_neBot_of_exists_lt ⟨0, hu_pos⟩
          obtain ⟨l, hl⟩ := hHleft ω (Real.toNNReal s) hu_pos
          have hleft_eq : Function.leftLim (fun u : ℝ≥0 => H u ω) (Real.toNNReal s) = l :=
            leftLim_eq_of_tendsto (by simpa using hl)
          rw [hleft_eq]
          have hq_lt : ∀ᶠ n in atTop, gridLeft K n s < Real.toNNReal s := by
            refine Eventually.of_forall fun n => ?_
            rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hsge]
            exact gridLeft_lt hK n hsgt
          have hq_within : Tendsto (fun n => gridLeft K n s) atTop
              (𝓝[<] (Real.toNNReal s)) :=
            tendsto_nhdsWithin_iff.mpr ⟨gridLeft_tendsto hK hsge, hq_lt⟩
          exact hl.comp hq_within
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hHlim
    exact tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal M)
      hFs_meas hbound hfin hlimω
  let Glim : ℝ → ℝ≥0∞ := fun s => ∫⁻ ω, ENNReal.ofReal
    (Function.leftLim (fun u : ℝ≥0 => H u ω) s.toNNReal) ∂P
  have hG_bound (n : ℕ) :
      G n ≤ᵐ[volume.restrict (Icc (0 : ℝ) (K : ℝ))] fun _ => ENNReal.ofReal M := by
    refine Eventually.of_forall fun s => ?_
    dsimp [G]
    calc ∫⁻ ω, F n s ω ∂P ≤ ∫⁻ _, ENNReal.ofReal M ∂P :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hHM _ ω)
      _ = ENNReal.ofReal M := by simp
  have hG_fin : ∫⁻ s in Icc (0 : ℝ) (K : ℝ), ENNReal.ofReal M ∂volume ≠ ∞ := by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    simp [ENNReal.mul_ne_top]
  have h_outer_lim : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (K : ℝ))),
      Tendsto (fun n => G n s) atTop (𝓝 (Glim s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hinner s hs
  have houter := tendsto_lintegral_of_dominated_convergence
    (μ := volume.restrict (Icc (0 : ℝ) (K : ℝ))) (F := G) (f := Glim)
    (fun _ => ENNReal.ofReal M) hG_meas hG_bound hG_fin h_outer_lim
  have hlim_eq : ∫⁻ s in Icc (0 : ℝ) (K : ℝ), Glim s =
      ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) (K : ℝ),
        ENNReal.ofReal (H s.toNNReal ω) ∂volume ∂P :=
    lintegral_leftLim_eq_target hHmeas hHleft
  simpa [G, Glim, hlim_eq] using houter


private lemma gridIndex_le_of_le_K {K : ℝ≥0} (hK : 0 < K) (n : ℕ) {r : ℝ≥0} (hrK : r ≤ K) :
    ⌈(r : ℝ) / (gridStep K n : ℝ)⌉₊ - 1 ≤ n := by
  have hpos : 0 < (gridStep K n : ℝ) := by exact_mod_cast gridStep_pos hK n
  have hKval : (K : ℝ) = ((n + 1 : ℕ) : ℝ) * (gridStep K n : ℝ) := by
    have hlast := congrArg (fun x : ℝ≥0 => (x : ℝ)) (gridTime_last K n)
    simpa [gridTime_coe] using hlast.symm
  have hle : (r : ℝ) / (gridStep K n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hpos]
    calc (r : ℝ) ≤ (K : ℝ) := by exact_mod_cast hrK
      _ = ((n + 1 : ℕ) : ℝ) * (gridStep K n : ℝ) := hKval
  have hceil : ⌈(r : ℝ) / (gridStep K n : ℝ)⌉₊ ≤ n + 1 := (Nat.ceil_le).mpr hle
  omega

private noncomputable def gridNext (K : ℝ≥0) (n : ℕ) (r : ℝ≥0) : ℝ≥0 :=
  gridTime K n ⌈(r : ℝ) / (gridStep K n : ℝ)⌉₊

private lemma gridNext_ge {K : ℝ≥0} (hK : 0 < K) (n : ℕ) (r : ℝ≥0) :
    r ≤ gridNext K n r := by
  have hpos : 0 < (gridStep K n : ℝ) := by exact_mod_cast gridStep_pos hK n
  have hle : (r : ℝ) / (gridStep K n : ℝ) ≤
      (⌈(r : ℝ) / (gridStep K n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hmul : (r : ℝ) ≤
      (⌈(r : ℝ) / (gridStep K n : ℝ)⌉₊ : ℝ) * (gridStep K n : ℝ) := by
    have := (div_le_iff₀ hpos).mp hle
    simpa [mul_comm] using this
  rw [← NNReal.coe_le_coe, gridNext, gridTime_coe]
  exact hmul

private lemma gridNext_sub_le {K : ℝ≥0} (hK : 0 < K) (n : ℕ) (r : ℝ≥0) :
    (gridNext K n r : ℝ) - (r : ℝ) ≤ (gridStep K n : ℝ) := by
  have hpos : 0 < (gridStep K n : ℝ) := by exact_mod_cast gridStep_pos hK n
  have hx0 : 0 ≤ (r : ℝ) / (gridStep K n : ℝ) := by positivity
  have hltceil : (⌈(r : ℝ) / (gridStep K n : ℝ)⌉₊ : ℝ) <
      (r : ℝ) / (gridStep K n : ℝ) + 1 := Nat.ceil_lt_add_one hx0
  have hlt : (⌈(r : ℝ) / (gridStep K n : ℝ)⌉₊ : ℝ) * (gridStep K n : ℝ) <
      ((r : ℝ) / (gridStep K n : ℝ) + 1) * (gridStep K n : ℝ) :=
    mul_lt_mul_of_pos_right hltceil hpos
  have hsimp : ((r : ℝ) / (gridStep K n : ℝ) + 1) * (gridStep K n : ℝ) =
      (r : ℝ) + (gridStep K n : ℝ) := by
    field_simp [ne_of_gt hpos]
  rw [gridNext, gridTime_coe]
  linarith

private lemma gridNext_tendsto {K : ℝ≥0} (hK : 0 < K) (r : ℝ≥0) :
    Tendsto (fun n => gridNext K n r) atTop (𝓝 r) := by
  rw [← NNReal.tendsto_coe]
  have hnonneg : ∀ n : ℕ, 0 ≤ (gridNext K n r : ℝ) - (r : ℝ) := fun n =>
    sub_nonneg.mpr (by exact_mod_cast gridNext_ge hK n r)
  have hbound : ∀ n : ℕ, (gridNext K n r : ℝ) - (r : ℝ) ≤ (gridStep K n : ℝ) :=
    fun n => gridNext_sub_le hK n r
  have hsub : Tendsto (fun n : ℕ => (gridNext K n r : ℝ) - (r : ℝ)) atTop (𝓝 0) :=
    squeeze_zero hnonneg hbound (gridStep_tendsto_R K)
  have hback : Tendsto (fun n : ℕ => (r : ℝ) + ((gridNext K n r : ℝ) - (r : ℝ))) atTop
      (𝓝 ((r : ℝ) + 0)) :=
    tendsto_const_nhds.add hsub
  simpa [add_sub_cancel] using hback

private lemma tendsto_right_of_ge {f : ℝ≥0 → ℝ} {u : ℕ → ℝ≥0} {r : ℝ≥0}
    (hf : ContinuousWithinAt f (Ioi r) r) (hu : Tendsto u atTop (𝓝 r))
    (hge : ∀ᶠ n in atTop, r ≤ u n) : Tendsto (fun n => f (u n)) atTop (𝓝 (f r)) := by
  have hIci : Ici r = insert r (Ioi r) := by
    ext x
    simp [le_iff_lt_or_eq, or_comm]
  have hci : ContinuousWithinAt f (Ici r) r := by
    rw [hIci]
    exact hf.insert
  exact hci.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu, hge⟩)

private lemma tsum_jump_le_liminf_grid
    {H : ℝ≥0 → ℝ} {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hHleft : ∀ t : ℝ≥0, 0 < t → ∃ l, Tendsto H (𝓝[<] t) (𝓝 l))
    {b : ℝ → ℝ} (hb : Continuous b) {K : ℝ≥0} (hK : 0 < K) :
    (∑' r : Ioc (0 : ℝ≥0) K,
      ENNReal.ofReal (Function.leftLim H r * b (x r - Function.leftLim x r))) ≤
      (atTop.liminf fun n : ℕ => ∑ i ∈ Finset.range (n + 1),
        ENNReal.ofReal (H (gridTime K n i) *
          b (x (gridTime K n (i + 1)) - x (gridTime K n i)))) := by
  classical
  let termAt : ℕ → ℕ → ℝ≥0∞ := fun n i =>
    ENNReal.ofReal (H (gridTime K n i) *
      b (x (gridTime K n (i + 1)) - x (gridTime K n i)))
  let Jseq : ℕ → ℝ≥0∞ := fun n => ∑ i ∈ Finset.range (n + 1), termAt n i
  let jumpTerm : Ioc (0 : ℝ≥0) K → ℝ≥0∞ := fun r =>
    ENNReal.ofReal (Function.leftLim H r * b (x r - Function.leftLim x r))
  let idx : ℕ → ℝ≥0 → ℕ := fun n r => ⌈(r : ℝ) / (gridStep K n : ℝ)⌉₊ - 1
  let cellTerm : ℕ → Ioc (0 : ℝ≥0) K → ℝ≥0∞ := fun n r => termAt n (idx n r)
  have hcell_tendsto (r : Ioc (0 : ℝ≥0) K) :
      Tendsto (fun n => cellTerm n r) atTop (𝓝 (jumpTerm r)) := by
    let t1 : ℕ → ℝ≥0 := fun n => gridTime K n (idx n r)
    let t2 : ℕ → ℝ≥0 := fun n => gridTime K n (idx n r + 1)
    have hrpos : 0 < (r : ℝ≥0) := r.2.1
    have hpos (n : ℕ) : 0 < (gridStep K n : ℝ) := by exact_mod_cast gridStep_pos hK n
    have hceil_pos (n : ℕ) :
        1 ≤ ⌈((r : ℝ≥0) : ℝ) / (gridStep K n : ℝ)⌉₊ := by
      rw [Nat.one_le_ceil_iff]
      exact div_pos (by exact_mod_cast hrpos) (hpos n)
    have ht1_eq (n : ℕ) : t1 n = gridLeft K n (r : ℝ) := rfl
    have ht1_tendsto : Tendsto t1 atTop (𝓝 (r : ℝ≥0)) := by
      have h := gridLeft_tendsto (K := K) hK (s := ((r : ℝ≥0) : ℝ))
        (by exact_mod_cast r.2.1.le)
      rw [Real.toNNReal_coe] at h
      simpa [t1, gridTime, idx, gridLeft] using h
    have ht1_lt (n : ℕ) : t1 n < (r : ℝ≥0) := by
      rw [← NNReal.coe_lt_coe]
      have hrR : 0 < ((r : ℝ≥0) : ℝ) := by exact_mod_cast hrpos
      have h := gridLeft_lt hK n hrR
      simpa [t1, gridTime, idx, gridLeft] using h
    have ht1_within : Tendsto t1 atTop (𝓝[<] (r : ℝ≥0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht1_tendsto, Eventually.of_forall ht1_lt⟩
    have ht2_eq (n : ℕ) : t2 n = gridNext K n r := by
      dsimp [t2, gridNext, idx]
      rw [Nat.sub_add_cancel (hceil_pos n)]
    have ht2_ge (n : ℕ) : (r : ℝ≥0) ≤ t2 n := by
      rw [ht2_eq]
      exact gridNext_ge hK n r
    have ht2_tendsto : Tendsto t2 atTop (𝓝 (r : ℝ≥0)) := by
      have h := gridNext_tendsto hK r
      refine h.congr' (Eventually.of_forall fun n => ?_)
      exact (ht2_eq n).symm
    have hHconv : Tendsto (fun n => H (t1 n)) atTop (𝓝 (Function.leftLim H (r : ℝ≥0))) := by
      have : (𝓝[<] (r : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hrpos⟩
      obtain ⟨l, hl⟩ := hHleft (r : ℝ≥0) hrpos
      have hleft_eq : Function.leftLim H (r : ℝ≥0) = l :=
        leftLim_eq_of_tendsto (by simpa using hl)
      rw [hleft_eq]
      exact hl.comp ht1_within
    have hx1 : Tendsto (fun n => x (t1 n)) atTop (𝓝 (Function.leftLim x (r : ℝ≥0))) :=
      (hx.tendsto_nhdsLT_leftLim (r : ℝ≥0)).comp ht1_within
    have hx2 : Tendsto (fun n => x (t2 n)) atTop (𝓝 (x (r : ℝ≥0))) :=
      tendsto_right_of_ge (hx.isRightContinuous (r : ℝ≥0)) ht2_tendsto
        (Eventually.of_forall ht2_ge)
    have hdiff : Tendsto (fun n => x (t2 n) - x (t1 n)) atTop
        (𝓝 (x (r : ℝ≥0) - Function.leftLim x (r : ℝ≥0))) := hx2.sub hx1
    have hbconv : Tendsto (fun n => b (x (t2 n) - x (t1 n))) atTop
        (𝓝 (b (x (r : ℝ≥0) - Function.leftLim x (r : ℝ≥0)))) :=
      hb.continuousAt.tendsto.comp hdiff
    have hprod : Tendsto (fun n => H (t1 n) * b (x (t2 n) - x (t1 n))) atTop
        (𝓝 (Function.leftLim H (r : ℝ≥0) *
          b (x (r : ℝ≥0) - Function.leftLim x (r : ℝ≥0)))) :=
      hHconv.mul hbconv
    have hof := ENNReal.continuous_ofReal.tendsto _ |>.comp hprod
    refine hof.congr' (Eventually.of_forall fun n => ?_)
    rfl
  have hF (F : Finset (Ioc (0 : ℝ≥0) K)) :
      ∑ r ∈ F, jumpTerm r ≤ atTop.liminf Jseq := by
    have hsep : ∀ᶠ n in atTop, ∀ r ∈ F, ∀ s ∈ F, r ≠ s →
        (gridStep K n : ℝ) < |((r : ℝ≥0) : ℝ) - ((s : ℝ≥0) : ℝ)| := by
      rw [Finset.eventually_all]
      intro r hr
      rw [Finset.eventually_all]
      intro s hs
      by_cases hrs : r = s
      · exact Eventually.of_forall fun _ hne => absurd hrs hne
      · have hpos : 0 < |((r : ℝ≥0) : ℝ) - ((s : ℝ≥0) : ℝ)| := by
          apply abs_pos.mpr
          exact sub_ne_zero.mpr (fun h => hrs (Subtype.ext (NNReal.coe_inj.mp h)))
        exact ((gridStep_tendsto_R K).eventually_lt_const hpos).mono
          (fun n hn _ => hn)
    have hle_ev : ∀ᶠ n in atTop, ∑ r ∈ F, cellTerm n r ≤ Jseq n := by
      filter_upwards [hsep] with n hn
      have hinj : ∀ r ∈ F, ∀ s ∈ F, idx n r = idx n s → r = s := by
        intro r hr s hs heq
        by_contra hne
        have hdist : (gridStep K n : ℝ) <
            |((r : ℝ≥0) : ℝ) - ((s : ℝ≥0) : ℝ)| := hn r hr s hs hne
        have hboth_r : ((r : ℝ≥0) : ℝ) ∈ Ioc (gridTime K n (idx n r) : ℝ)
            (gridTime K n (idx n r + 1) : ℝ) := by
          have hlt : (gridTime K n (idx n r) : ℝ) < ((r : ℝ≥0) : ℝ) := by
            have hrR : 0 < ((r : ℝ≥0) : ℝ) := by exact_mod_cast r.2.1
            simpa [idx, gridTime, gridLeft] using gridLeft_lt hK n hrR
          have hle : ((r : ℝ≥0) : ℝ) ≤ (gridTime K n (idx n r + 1) : ℝ) := by
            have hceil : 1 ≤ ⌈((r : ℝ≥0) : ℝ) / (gridStep K n : ℝ)⌉₊ := by
              rw [Nat.one_le_ceil_iff]
              exact div_pos (by exact_mod_cast r.2.1) (by exact_mod_cast gridStep_pos hK n)
            have hidx : idx n r + 1 = ⌈((r : ℝ≥0) : ℝ) / (gridStep K n : ℝ)⌉₊ := by
              dsimp [idx]
              exact Nat.sub_add_cancel hceil
            rw [hidx]
            simpa [gridNext] using gridNext_ge hK n (r : ℝ≥0)
          exact ⟨hlt, hle⟩
        have hboth_s : ((s : ℝ≥0) : ℝ) ∈ Ioc (gridTime K n (idx n s) : ℝ)
            (gridTime K n (idx n s + 1) : ℝ) := by
          have hlt : (gridTime K n (idx n s) : ℝ) < ((s : ℝ≥0) : ℝ) := by
            have hsR : 0 < ((s : ℝ≥0) : ℝ) := by exact_mod_cast s.2.1
            simpa [idx, gridTime, gridLeft] using gridLeft_lt hK n hsR
          have hle : ((s : ℝ≥0) : ℝ) ≤ (gridTime K n (idx n s + 1) : ℝ) := by
            have hceil : 1 ≤ ⌈((s : ℝ≥0) : ℝ) / (gridStep K n : ℝ)⌉₊ := by
              rw [Nat.one_le_ceil_iff]
              exact div_pos (by exact_mod_cast s.2.1) (by exact_mod_cast gridStep_pos hK n)
            have hidx : idx n s + 1 = ⌈((s : ℝ≥0) : ℝ) / (gridStep K n : ℝ)⌉₊ := by
              dsimp [idx]
              exact Nat.sub_add_cancel hceil
            rw [hidx]
            simpa [gridNext] using gridNext_ge hK n (s : ℝ≥0)
          exact ⟨hlt, hle⟩
        have hboth_s' : ((s : ℝ≥0) : ℝ) ∈ Ioc (gridTime K n (idx n r) : ℝ)
            (gridTime K n (idx n r + 1) : ℝ) := by
          simpa [heq] using hboth_s
        have hwidth := gridTime_sub_one K n (idx n r)
        have hdist_le : |((r : ℝ≥0) : ℝ) - ((s : ℝ≥0) : ℝ)| ≤ (gridStep K n : ℝ) := by
          have h1 : ((r : ℝ≥0) : ℝ) - ((s : ℝ≥0) : ℝ) ≤ (gridStep K n : ℝ) := by
            linarith [hboth_r.2, hboth_s'.1, hwidth]
          have h2 : ((s : ℝ≥0) : ℝ) - ((r : ℝ≥0) : ℝ) ≤ (gridStep K n : ℝ) := by
            linarith [hboth_s'.2, hboth_r.1, hwidth]
          rw [abs_le]
          constructor <;> linarith [h1, h2]
        linarith
      let f : Ioc (0 : ℝ≥0) K → ℕ := fun r => idx n (r : ℝ≥0)
      have hsub : F.image f ⊆ Finset.range (n + 1) := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
        rw [Finset.mem_range]
        have hrK : (r : ℝ≥0) ≤ K := r.2.2
        have hle := gridIndex_le_of_le_K hK n hrK
        dsimp [f]
        exact Nat.lt_succ_of_le hle
      calc ∑ r ∈ F, cellTerm n r
          = ∑ i ∈ F.image f, termAt n i := by
            change ∑ r ∈ F, termAt n (f r) = ∑ i ∈ F.image f, termAt n i
            rw [Finset.sum_image]
            intro r hr s hs heq
            exact hinj r hr s hs (by simpa [f] using heq)
        _ ≤ ∑ i ∈ Finset.range (n + 1), termAt n i := by
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => bot_le)
        _ = Jseq n := rfl
    have hsum_lim : Tendsto (fun n => ∑ r ∈ F, cellTerm n r) atTop
        (𝓝 (∑ r ∈ F, jumpTerm r)) :=
      tendsto_finsetSum F (fun r _ => hcell_tendsto r)
    have hliminf_le : Filter.liminf (fun n => ∑ r ∈ F, cellTerm n r) atTop ≤
        Filter.liminf Jseq atTop :=
      Filter.liminf_le_liminf hle_ev
    calc ∑ r ∈ F, jumpTerm r
        = Filter.liminf (fun n => ∑ r ∈ F, cellTerm n r) atTop :=
          hsum_lim.liminf_eq.symm
      _ ≤ Filter.liminf Jseq atTop := hliminf_le
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun F => hF F


private lemma gridTime_add_step (K : ℝ≥0) (n i : ℕ) :
    gridTime K n i + gridStep K n = gridTime K n (i + 1) := by
  simp [gridTime, add_mul]

private lemma lintegral_grid_sum_eq (hX : IsLevyProcess T X P)
    {b : ℝ → ℝ} (hb : Continuous b) {H : ℝ≥0 → Ω → ℝ}
    (hH0 : ∀ s ω, 0 ≤ H s ω) (hHmeas : Measurable (Function.uncurry H))
    (hHadapted : ∀ s, Measurable[MeasurableSpace.comap X (DLoc.rawFiltration s)] (H s))
    {K : ℝ≥0} (hK : 0 < K) (n : ℕ) :
    ∫⁻ ω, (∑ i ∈ Finset.range (n + 1),
      ENNReal.ofReal (H (gridTime K n i) ω *
        b (DLoc.eval (gridTime K n (i + 1)) (X ω) - DLoc.eval (gridTime K n i) (X ω)))) ∂P
      = (∑ i ∈ Finset.range (n + 1),
          ∫⁻ ω, ENNReal.ofReal (H (gridTime K n i) ω) ∂P) *
        (∫⁻ ω, ENNReal.ofReal (b (DLoc.eval (gridStep K n) (X ω))) ∂P) := by
  classical
  have hstep : (gridStep K n : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast gridStep_pos hK n)
  have hterm_meas (i : ℕ) : Measurable (fun ω : Ω =>
      ENNReal.ofReal (H (gridTime K n i) ω *
        b (DLoc.eval (gridTime K n (i + 1)) (X ω) - DLoc.eval (gridTime K n i) (X ω)))) := by
    have hHs : Measurable (fun ω : Ω => H (gridTime K n i) ω) := by
      have hmap : Measurable (fun ω : Ω => (gridTime K n i, ω)) :=
        measurable_const.prodMk measurable_id
      simpa [Function.uncurry, Function.comp_def] using hHmeas.comp hmap
    have hev : Measurable (fun ω : Ω =>
        DLoc.eval (gridTime K n (i + 1)) (X ω) - DLoc.eval (gridTime K n i) (X ω)) :=
      ((DLoc.measurable_eval _).comp hX.measurable).sub
        ((DLoc.measurable_eval _).comp hX.measurable)
    exact ENNReal.measurable_ofReal.comp (hHs.mul (hb.measurable.comp hev))
  have hterm_int (i : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (H (gridTime K n i) ω *
        b (DLoc.eval (gridTime K n (i + 1)) (X ω) - DLoc.eval (gridTime K n i) (X ω))) ∂P
        = (∫⁻ ω, ENNReal.ofReal (H (gridTime K n i) ω) ∂P) *
          (∫⁻ ω, ENNReal.ofReal (b (DLoc.eval (gridStep K n) (X ω))) ∂P) := by
    let s : ℝ≥0 := gridTime K n i
    let h : ℝ≥0 := gridStep K n
    have hsh : gridTime K n (i + 1) = s + h := by
      rw [← gridTime_add_step K n i]
    have hdiff_sh : ∀ ω : Ω,
        DLoc.eval (gridTime K n (i + 1)) (X ω) - DLoc.eval (gridTime K n i) (X ω) =
          DLoc.eval h (DLoc.shift s (X ω)) := by
      intro ω
      rw [hsh]
      rfl
    have hinteq : ∫⁻ ω, ENNReal.ofReal (H (gridTime K n i) ω *
        b (DLoc.eval (gridTime K n (i + 1)) (X ω) - DLoc.eval (gridTime K n i) (X ω))) ∂P
        = ∫⁻ ω, ENNReal.ofReal (H s ω) *
            ENNReal.ofReal (b (DLoc.eval h (DLoc.shift s (X ω)))) ∂P := by
      apply lintegral_congr
      intro ω
      rw [hdiff_sh ω]
      exact ENNReal.ofReal_mul (hH0 s ω)
    rw [hinteq]
    let Y : Ω → DLoc := fun ω => DLoc.shift s (X ω)
    let f : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (H s ω)
    let g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (b (DLoc.eval h (Y ω)))
    have hf_meas : Measurable f := by
      have hHs : Measurable (fun ω : Ω => H s ω) := by
        have hmap : Measurable (fun ω : Ω => (s, ω)) := measurable_const.prodMk measurable_id
        simpa [Function.uncurry, Function.comp_def] using hHmeas.comp hmap
      exact ENNReal.measurable_ofReal.comp hHs
    have hg_meas : Measurable g := by
      have hd : Measurable (fun ω : Ω => DLoc.eval h (Y ω)) :=
        (DLoc.measurable_eval h).comp ((DLoc.measurable_shift.comp
          (measurable_const.prodMk measurable_id)).comp hX.measurable)
      exact ENNReal.measurable_ofReal.comp (hb.measurable.comp hd)
    have hg_comap : Measurable[MeasurableSpace.comap Y inferInstance]
        (fun ω : Ω => DLoc.eval h (Y ω)) := by
      rw [measurable_iff_comap_le]
      have hcomp : MeasurableSpace.comap (fun ω : Ω => DLoc.eval h (Y ω)) inferInstance =
          MeasurableSpace.comap Y (MeasurableSpace.comap (DLoc.eval h) inferInstance) := by
        simp [Function.comp_def, MeasurableSpace.comap_comp]
      rw [hcomp]
      exact MeasurableSpace.comap_mono (DLoc.measurable_eval h).comap_le
    have hind : f ⟂ᵢ[P] g := by
      have hind0 : IndepFun (H s) (fun ω : Ω => DLoc.eval h (Y ω)) P :=
        ProbabilityTheory.indep_of_indep_of_le (hX.indep_rawFiltration_shift s)
          (measurable_iff_comap_le.mp (hHadapted s))
          (measurable_iff_comap_le.mp hg_comap)
      exact hind0.comp ENNReal.measurable_ofReal
        (ENNReal.measurable_ofReal.comp hb.measurable)
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf_meas hg_meas hind
    have hstat := (hX.stationary s h).comp
      (ENNReal.measurable_ofReal.comp hb.measurable)
    have hB : ∫⁻ ω, ENNReal.ofReal (b (DLoc.eval h (Y ω))) ∂P =
        ∫⁻ ω, ENNReal.ofReal (b (DLoc.eval h (X ω))) ∂P := by
      have h := hstat.lintegral_eq
      simpa [Y, DLoc.eval, DLoc.shift] using h
    simpa [f, g, hB] using hmul
  rw [lintegral_finsetSum _ (fun i _ => hterm_meas i)]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  exact hterm_int i


private lemma integrable_b_eval (hX : IsLevyProcess T X P)
    {b : ℝ → ℝ} (hb : Continuous b) {a L : ℝ}
    (hzero : ∀ x ≤ a, b x = 0) (hlim : Tendsto b atTop (𝓝 L)) (h : ℝ≥0) :
    Integrable (fun ω => b (DLoc.eval h (X ω))) P := by
  obtain ⟨C, hC0, hC⟩ := bounded_of_continuous_tendsto_atTop_zero hb hzero hlim
  have hmeas : Measurable (fun ω => b (DLoc.eval h (X ω))) :=
    hb.measurable.comp ((DLoc.measurable_eval h).comp hX.measurable)
  have hle : ∀ᵐ ω ∂P, ‖b (DLoc.eval h (X ω))‖ ≤ ‖C‖ := by
    filter_upwards with ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC0]
    exact hC _
  exact (integrable_const C).mono hmeas.aestronglyMeasurable hle

private lemma lintegral_b_eval_eq (hX : IsLevyProcess T X P)
    {b : ℝ → ℝ} (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x) {a L : ℝ}
    (hzero : ∀ x ≤ a, b x = 0) (hlim : Tendsto b atTop (𝓝 L)) (h : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (b (DLoc.eval h (X ω))) ∂P =
      ENNReal.ofReal (∫ ω, b (DLoc.eval h (X ω)) ∂P) := by
  have hint := integrable_b_eval hX hb hzero hlim h
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ω => hb0 _)).symm

private lemma tendsto_gridStep_inv_mul_b (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {b : ℝ → ℝ} (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x) {a L : ℝ} (ha : 0 < a)
    (hzero : ∀ x ≤ a, b x = 0) (hlim : Tendsto b atTop (𝓝 L)) {K : ℝ≥0} (hK : 0 < K) :
    Tendsto (fun n : ℕ => ENNReal.ofReal
      (((gridStep K n : ℝ)⁻¹) * ∫ ω, b (DLoc.eval (gridStep K n) (X ω)) ∂P))
      atTop (𝓝 (∫⁻ r, ENNReal.ofReal (b r) ∂T.π)) := by
  have hstep_R : Tendsto (fun n : ℕ => (gridStep K n : ℝ)) atTop (𝓝 0) :=
    gridStep_tendsto_R K
  have hstep_NN : Tendsto (fun n : ℕ => gridStep K n) atTop (𝓝 (0 : ℝ≥0)) := by
    rw [← NNReal.tendsto_coe]
    simpa using hstep_R
  have hstep_within : Tendsto (fun n : ℕ => gridStep K n) atTop (𝓝[>] (0 : ℝ≥0)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hstep_NN, Eventually.of_forall fun n => gridStep_pos hK n⟩
  have hsmall := (tendsto_inv_mul_integral_eval hT hX hb ha hzero hlim).comp hstep_within
  have hsmall_enn : Tendsto (fun n : ℕ => ENNReal.ofReal
      (((gridStep K n : ℝ)⁻¹) * ∫ ω, b (DLoc.eval (gridStep K n) (X ω)) ∂P))
      atTop (𝓝 (ENNReal.ofReal (∫ r, b r ∂T.π))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsmall
  have hbint := integrable_b_of_admissible hT hb ha hzero hlim
  have hlin : ENNReal.ofReal (∫ r, b r ∂T.π) =
      ∫⁻ r, ENNReal.ofReal (b r) ∂T.π :=
    ofReal_integral_eq_lintegral_ofReal hbint (Eventually.of_forall hb0)
  rwa [hlin] at hsmall_enn

private lemma ofReal_mul_inv_mul {h x : ℝ} (hh : 0 < h) :
    ENNReal.ofReal x = ENNReal.ofReal h * ENNReal.ofReal (h⁻¹ * x) := by
  rw [← ENNReal.ofReal_mul hh.le]
  congr 1
  field_simp [ne_of_gt hh]

/-- For `H` nonnegative, bounded, adapted and with left limits, the sum over the jumps of
`H_{r-} b(ΔX_r)`, `r ≤ K`, is dominated by a random variable of mean at most
`E ∫_0^K H_s ds ∫ b dπ`. -/
theorem exists_measurable_ge_tsum_jump (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {b : ℝ → ℝ} (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x) {a L : ℝ} (ha : 0 < a)
    (hzero : ∀ x ≤ a, b x = 0) (hlim : Tendsto b atTop (𝓝 L)) {H : ℝ≥0 → Ω → ℝ} {M : ℝ}
    (hH0 : ∀ s ω, 0 ≤ H s ω) (hHM : ∀ s ω, H s ω ≤ M)
    (hHmeas : Measurable (Function.uncurry H))
    (hHadapted : ∀ s, Measurable[MeasurableSpace.comap X (DLoc.rawFiltration s)] (H s))
    (hHleft : ∀ ω, ∀ t : ℝ≥0, 0 < t → ∃ l, Tendsto (fun s => H s ω) (𝓝[<] t) (𝓝 l)) (K : ℝ≥0) :
    ∃ J : Ω → ℝ≥0∞, Measurable J ∧
      (∀ᵐ ω ∂P, ∑' r : Ioc 0 K,
        ENNReal.ofReal (Function.leftLim (fun s => H s ω) r *
          b (DLoc.eval r (X ω) - Function.leftLim (fun s => DLoc.eval s (X ω)) r)) ≤ J ω) ∧
      ∫⁻ ω, J ω ∂P ≤
        (∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) K, ENNReal.ofReal (H s.toNNReal ω)) ∂P) *
          ∫⁻ r, ENNReal.ofReal (b r) ∂T.π := by
  by_cases hK0 : K = 0
  · subst K
    refine ⟨0, measurable_const, ?_, ?_⟩
    · filter_upwards with ω
      simp
    · simp
  · have hKpos : 0 < K := lt_of_le_of_ne (show (0 : ℝ≥0) ≤ K from bot_le) (Ne.symm hK0)
    let Jseq : ℕ → Ω → ℝ≥0∞ := fun n ω =>
      ∑ i ∈ Finset.range (n + 1),
        ENNReal.ofReal (H (gridTime K n i) ω *
          b (DLoc.eval (gridTime K n (i + 1)) (X ω) -
            DLoc.eval (gridTime K n i) (X ω)))
    let J : Ω → ℝ≥0∞ := fun ω => atTop.liminf (fun n => Jseq n ω)
    have hterm_meas (n i : ℕ) : Measurable (fun ω : Ω =>
        ENNReal.ofReal (H (gridTime K n i) ω *
          b (DLoc.eval (gridTime K n (i + 1)) (X ω) -
            DLoc.eval (gridTime K n i) (X ω)))) := by
      have hHs : Measurable (fun ω : Ω => H (gridTime K n i) ω) := by
        have hmap : Measurable (fun ω : Ω => (gridTime K n i, ω)) :=
          measurable_const.prodMk measurable_id
        simpa [Function.uncurry, Function.comp_def] using hHmeas.comp hmap
      have hev : Measurable (fun ω : Ω =>
          DLoc.eval (gridTime K n (i + 1)) (X ω) -
            DLoc.eval (gridTime K n i) (X ω)) :=
        ((DLoc.measurable_eval _).comp hX.measurable).sub
          ((DLoc.measurable_eval _).comp hX.measurable)
      exact ENNReal.measurable_ofReal.comp (hHs.mul (hb.measurable.comp hev))
    have hJseq_meas (n : ℕ) : Measurable (Jseq n) := by
      apply Finset.measurable_sum
      intro i hi
      exact hterm_meas n i
    have hJ_meas : Measurable J := by
      simpa [J] using Measurable.liminf hJseq_meas
    have hdom : ∀ ω : Ω,
        (∑' r : Ioc (0 : ℝ≥0) K,
          ENNReal.ofReal (Function.leftLim (fun s => H s ω) r *
            b (DLoc.eval r (X ω) -
              Function.leftLim (fun s => DLoc.eval s (X ω)) r))) ≤ J ω := by
      intro ω
      have hh := tsum_jump_le_liminf_grid (H := fun s => H s ω)
        (x := fun s => DLoc.eval s (X ω)) (X ω).2 (hHleft ω) hb hKpos
      simpa [J, Jseq] using hh
    have hfatou : ∫⁻ ω, J ω ∂P ≤
        atTop.liminf (fun n : ℕ => ∫⁻ ω, Jseq n ω ∂P) := by
      have h := lintegral_liminf_le (μ := P) (u := atTop) (f := Jseq) hJseq_meas
      simpa [J] using h
    let A : ℕ → ℝ≥0∞ := fun n =>
      ∑ i ∈ Finset.range (n + 1),
        ∫⁻ ω, ENNReal.ofReal (H (gridTime K n i) ω) ∂P
    let R : ℕ → ℝ≥0∞ := fun n =>
      ∫⁻ s in Icc (0 : ℝ) (K : ℝ),
        ∫⁻ ω, ENNReal.ofReal (H (gridLeft K n s) ω) ∂P
    let C : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal
      (((gridStep K n : ℝ)⁻¹) * ∫ ω, b (DLoc.eval (gridStep K n) (X ω)) ∂P)
    have hJseq_int (n : ℕ) : ∫⁻ ω, Jseq n ω ∂P = R n * C n := by
      have hlin := lintegral_grid_sum_eq hX hb hH0 hHmeas hHadapted hKpos n
      have hB : ∫⁻ ω, ENNReal.ofReal (b (DLoc.eval (gridStep K n) (X ω))) ∂P =
          ENNReal.ofReal (gridStep K n : ℝ) * C n := by
        have h1 := lintegral_b_eval_eq hX hb hb0 hzero hlim (gridStep K n)
        have h2 := ofReal_mul_inv_mul (h := (gridStep K n : ℝ))
          (x := ∫ ω, b (DLoc.eval (gridStep K n) (X ω)) ∂P)
          (by exact_mod_cast gridStep_pos hKpos n)
        calc ∫⁻ ω, ENNReal.ofReal (b (DLoc.eval (gridStep K n) (X ω))) ∂P
            = ENNReal.ofReal (∫ ω, b (DLoc.eval (gridStep K n) (X ω)) ∂P) := h1
          _ = ENNReal.ofReal (gridStep K n : ℝ) * C n := h2
      have hR_eq : R n = ∑ i ∈ Finset.range (n + 1),
          (∫⁻ ω, ENNReal.ofReal (H (gridTime K n i) ω) ∂P) *
            ENNReal.ofReal (gridStep K n : ℝ) := by
        simpa [R] using
          (lintegral_gridLeft (A := fun s : ℝ≥0 =>
            ∫⁻ ω, ENNReal.ofReal (H s ω) ∂P) hKpos n)
      have hsum_mul : ∑ i ∈ Finset.range (n + 1),
          (∫⁻ ω, ENNReal.ofReal (H (gridTime K n i) ω) ∂P) *
            ENNReal.ofReal (gridStep K n : ℝ) =
          A n * ENNReal.ofReal (gridStep K n : ℝ) := by
        simpa [A] using (Finset.sum_mul (Finset.range (n + 1))
          (fun i => ∫⁻ ω, ENNReal.ofReal (H (gridTime K n i) ω) ∂P)
          (ENNReal.ofReal (gridStep K n : ℝ))).symm
      calc ∫⁻ ω, Jseq n ω ∂P
          = A n * (∫⁻ ω, ENNReal.ofReal (b (DLoc.eval (gridStep K n) (X ω))) ∂P) := by
            simpa [Jseq, A] using hlin
        _ = A n * (ENNReal.ofReal (gridStep K n : ℝ) * C n) := by rw [hB]
        _ = (A n * ENNReal.ofReal (gridStep K n : ℝ)) * C n := by rw [mul_assoc]
        _ = R n * C n := by rw [← hsum_mul, ← hR_eq]
    have hR_lim : Tendsto R atTop (𝓝 (∫⁻ ω,
        ∫⁻ s in Icc (0 : ℝ) (K : ℝ),
          ENNReal.ofReal (H s.toNNReal ω) ∂volume ∂P)) :=
      tendsto_lintegral_gridLeft_target hHmeas hHleft hHM hKpos
    have hC_lim : Tendsto C atTop (𝓝 (∫⁻ r, ENNReal.ofReal (b r) ∂T.π)) :=
      tendsto_gridStep_inv_mul_b hT hX hb hb0 ha hzero hlim hKpos
    have hlblim_fin : (∫⁻ r, ENNReal.ofReal (b r) ∂T.π) ≠ ∞ :=
      (Integrable.lintegral_lt_top
        (integrable_b_of_admissible hT hb ha hzero hlim)).ne
    have hfirst_fin : (∫⁻ ω,
        ∫⁻ s in Icc (0 : ℝ) (K : ℝ),
          ENNReal.ofReal (H s.toNNReal ω) ∂volume ∂P) ≠ ∞ := by
      have hle : (∫⁻ ω,
          ∫⁻ s in Icc (0 : ℝ) (K : ℝ),
            ENNReal.ofReal (H s.toNNReal ω) ∂volume ∂P) ≤
          ENNReal.ofReal M * ENNReal.ofReal (K : ℝ) := by
        calc ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ),
              ENNReal.ofReal (H s.toNNReal ω) ∂volume) ∂P
            ≤ ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ),
                ENNReal.ofReal M ∂volume) ∂P := by
              apply lintegral_mono
              intro ω'
              apply lintegral_mono
              intro s
              exact ENNReal.ofReal_le_ofReal (hHM s.toNNReal ω')
          _ = ENNReal.ofReal M * ENNReal.ofReal (K : ℝ) := by
              simp [lintegral_const, Real.volume_Icc]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) hle
    have hprod_lim : Tendsto (fun n => R n * C n) atTop
        (𝓝 ((∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) (K : ℝ),
            ENNReal.ofReal (H s.toNNReal ω) ∂volume ∂P) *
          ∫⁻ r, ENNReal.ofReal (b r) ∂T.π)) :=
      ENNReal.Tendsto.mul hR_lim (Or.inr hlblim_fin) hC_lim (Or.inr hfirst_fin)
    have hseq_lim : Tendsto (fun n : ℕ => ∫⁻ ω, Jseq n ω ∂P) atTop
        (𝓝 ((∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) (K : ℝ),
            ENNReal.ofReal (H s.toNNReal ω) ∂volume ∂P) *
          ∫⁻ r, ENNReal.ofReal (b r) ∂T.π)) := by
      refine hprod_lim.congr' (Eventually.of_forall fun n => ?_)
      exact (hJseq_int n).symm
    refine ⟨J, hJ_meas, ?_, ?_⟩
    · filter_upwards with ω
      exact hdom ω
    · calc ∫⁻ ω, J ω ∂P
          ≤ atTop.liminf (fun n : ℕ => ∫⁻ ω, Jseq n ω ∂P) := hfatou
        _ = (∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) (K : ℝ),
              ENNReal.ofReal (H s.toNNReal ω) ∂volume ∂P) *
            ∫⁻ r, ENNReal.ofReal (b r) ∂T.π := hseq_lim.liminf_eq

end LevyMaps
