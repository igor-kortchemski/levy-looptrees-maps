module

public import LevyMaps.Statements.LabelledLooptree
public import LevyMaps.Proofs.Looptree.PathVariance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Compact

/-!
# The covariance of the labels
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory BGW.Skorokhod
open scoped unitInterval
open scoped Classical

variable {f : D 1 ℝ}

/-! ### Elementary bounds for one jump -/

private lemma pathImage_bddBelow (s t : I) : BddBelow (f '' Icc s t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨f 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (f u) (f 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma pathInf_le {s t u : I} (hu : u ∈ Icc s t) : pathInf f s t ≤ f u := by
  unfold pathInf
  exact csInf_le (pathImage_bddBelow s t) ⟨u, hu, rfl⟩

private lemma pathInf_self (t : I) : pathInf f t t = f t := by
  apply le_antisymm
  · exact pathInf_le ⟨le_rfl, le_rfl⟩
  · refine le_csInf (s := f '' Icc t t) ?_ ?_
    · exact ⟨f t, t, ⟨le_rfl, le_rfl⟩, rfl⟩
    · rintro y ⟨u, hu, rfl⟩
      have : u = t := le_antisymm hu.2 hu.1
      rw [this]

private lemma residual_nonneg (hf : NoNegJump f) (r t : I) : 0 ≤ residual f r t := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · exact sub_nonneg.mpr hprec.2
    · subst r
      rw [pathInf_self]
      exact sub_nonneg.mpr (hf t)
  · exact le_rfl

private lemma residual_le_jump (hf : NoNegJump f) (r t : I) :
    residual f r t ≤ f r - Function.leftLim f r := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · have hle : pathInf f r t ≤ f r := pathInf_le ⟨le_rfl, hprec.1.le⟩
      linarith
    · subst r
      rw [pathInf_self]
  · exact sub_nonneg.mpr (hf r)

private lemma residual_mem_Icc (hf : NoNegJump f) (r t : I) :
    residual f r t ∈ Icc 0 (f r - Function.leftLim f r) :=
  ⟨residual_nonneg hf r t, residual_le_jump hf r t⟩

private lemma pathLabelTerm_nonneg {x h : ℝ} (hx : 0 ≤ x) (hh0 : 0 ≤ h) (hhx : h ≤ x) :
    0 ≤ h - h ^ 2 / x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hh0' : h = 0 := le_antisymm hhx hh0
    simp [hh0']
  · have hmul : 0 ≤ x * (h - h ^ 2 / x) := by
      have hrew : x * (h - h ^ 2 / x) = h * (x - h) := by
        rw [mul_sub, mul_div_cancel₀ (h ^ 2) hxpos.ne']
        ring
      rw [hrew]
      exact mul_nonneg hh0 (sub_nonneg.mpr hhx)
    exact (mul_nonneg_iff_of_pos_left hxpos).mp hmul

private lemma pathLabelTerm_le_abs {x h : ℝ} (hx : 0 ≤ x) :
    h - h ^ 2 / x ≤ h := by
  have hdiv : 0 ≤ h ^ 2 / x := div_nonneg (sq_nonneg h) hx
  linarith

private lemma pathLabelTerm_eq_pair (x p q : ℝ) :
    |p - q| - |p - q| ^ 2 / x =
      (p - p ^ 2 / x) + (q - q ^ 2 / x) -
        2 * (min p q - p * q / x) := by
  rcases le_total p q with hpq | hqp
  · simp only [min_eq_left hpq, abs_of_nonpos (sub_nonpos.mpr hpq), div_eq_mul_inv]
    ring
  · simp only [min_eq_right hqp, abs_of_nonneg (sub_nonneg.mpr hqp), div_eq_mul_inv]
    ring

private lemma min_sub_mul_div_nonneg {x p q : ℝ} (hx : 0 ≤ x)
    (hp : p ∈ Icc 0 x) (hq : q ∈ Icc 0 x) :
    0 ≤ min p q - p * q / x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hp0 : p = 0 := le_antisymm hp.2 hp.1
    have hq0 : q = 0 := le_antisymm hq.2 hq.1
    simp [hp0, hq0]
  · rcases le_total p q with hpq | hqp
    · rw [min_eq_left hpq]
      have hpq_le : p * q / x ≤ p := by
        rw [div_le_iff₀ hxpos]
        exact mul_le_mul_of_nonneg_left hq.2 hp.1
      linarith
    · rw [min_eq_right hqp]
      have hpq_le : p * q / x ≤ q := by
        rw [div_le_iff₀ hxpos]
        have hle : q * p ≤ q * x := mul_le_mul_of_nonneg_left hp.2 hq.1
        simpa [mul_comm] using hle
      linarith

private lemma min_sub_mul_div_le_left {x p q : ℝ} (hx : 0 ≤ x)
    (hp : p ∈ Icc 0 x) (hq : q ∈ Icc 0 x) :
    min p q - p * q / x ≤ p := by
  have hdiv : 0 ≤ p * q / x := div_nonneg (mul_nonneg hp.1 hq.1) hx
  have hmin : min p q ≤ p := min_le_left _ _
  linarith

private lemma summable_residual_var (hf : NoNegJump f) (t : I) :
    Summable fun r : I =>
      residual f r t - residual f r t ^ 2 / (f r - Function.leftLim f r) := by
  have hsum := NoNegJump.summable_residual hf t
  refine hsum.of_nonneg_of_le ?_ ?_
  · intro r
    exact pathLabelTerm_nonneg (sub_nonneg.mpr (hf r))
      (residual_nonneg hf r t) (residual_le_jump hf r t)
  · intro r
    exact pathLabelTerm_le_abs (sub_nonneg.mpr (hf r))

private lemma summable_min_var (hf : NoNegJump f) (s t : I) :
    Summable fun r : I =>
      min (residual f r s) (residual f r t) -
        residual f r s * residual f r t / (f r - Function.leftLim f r) := by
  have hsum := NoNegJump.summable_residual hf s
  refine hsum.of_nonneg_of_le ?_ ?_
  · intro r
    exact min_sub_mul_div_nonneg (sub_nonneg.mpr (hf r))
      (residual_mem_Icc hf r s) (residual_mem_Icc hf r t)
  · intro r
    exact min_sub_mul_div_le_left (sub_nonneg.mpr (hf r))
      (residual_mem_Icc hf r s) (residual_mem_Icc hf r t)

private lemma sInf_continuousPart_self (s : I) :
    sInf (continuousPart f '' uIcc s s) = continuousPart f s := by
  have himg : continuousPart f '' uIcc s s = {continuousPart f s} := by
    rw [uIcc_self]
    ext y
    simp
  rw [himg, csInf_singleton]

theorem labelCovariance_comm (a : ℝ) (f : D 1 ℝ) (s t : I) :
    labelCovariance a f s t = labelCovariance a f t s := by
  unfold labelCovariance
  rw [uIcc_comm s t]
  congr 1
  apply tsum_congr
  intro r
  rw [min_comm (residual f r s) (residual f r t)]
  ring

/-- The variance of an increment. -/
theorem NoNegJump.labelCovariance_increment (hf : NoNegJump f) (a : ℝ) (s t : I) :
    labelCovariance a f s s + labelCovariance a f t t - 2 * labelCovariance a f s t =
      pathLabelVar a f s t := by
  have hss : (∑' r : I, (min (residual f r s) (residual f r s) -
      residual f r s * residual f r s / (f r - Function.leftLim f r))) =
      ∑' r : I, (residual f r s - residual f r s ^ 2 / (f r - Function.leftLim f r)) := by
    apply tsum_congr
    intro r
    rw [min_self]
    ring
  have htt : (∑' r : I, (min (residual f r t) (residual f r t) -
      residual f r t * residual f r t / (f r - Function.leftLim f r))) =
      ∑' r : I, (residual f r t - residual f r t ^ 2 / (f r - Function.leftLim f r)) := by
    apply tsum_congr
    intro r
    rw [min_self]
    ring
  unfold labelCovariance
  rw [sInf_continuousPart_self s, sInf_continuousPart_self t, hss, htt,
    NoNegJump.pathLabelVar_eq hf a s t]
  unfold continuousPartDist
  ring

/-! ### Positive semidefiniteness of a single bridge covariance -/

private lemma abs_mul_le_one_of_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * |b| := mul_le_mul_of_nonneg_right ha (abs_nonneg b)
    _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hb zero_le_one
    _ = 1 := one_mul 1

private lemma integrable_restrict_Ioc_of_bound {x C : ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ t, |g t| ≤ C) :
    Integrable g (volume.restrict (Ioc 0 x)) := by
  refine Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hb)

private lemma integral_indicator_Iio_Ioc {x p : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x) :
    ∫ t in Ioc 0 x, (Iio p).indicator (fun _ => (1 : ℝ)) t = p := by
  rw [setIntegral_indicator measurableSet_Iio]
  have hset : Ioc 0 x ∩ Iio p = Ioo 0 p := by
    ext t
    constructor
    · rintro ⟨⟨h0, hx⟩, hp⟩
      exact ⟨h0, hp⟩
    · rintro ⟨h0, hp⟩
      exact ⟨⟨h0, le_trans hp.le hpx⟩, hp⟩
  rw [hset, setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  linarith

private lemma integral_bridgeFun_mul_Ioc {x p q : ℝ} (hx : 0 < x) (hp0 : 0 ≤ p) (hpx : p ≤ x)
    (hq0 : 0 ≤ q) (hqx : q ≤ x) :
    ∫ t in Ioc 0 x,
      ((Iio p).indicator (fun _ => (1 : ℝ)) t - p / x) *
        ((Iio q).indicator (fun _ => (1 : ℝ)) t - q / x) =
      min p q - p * q / x := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 x)
  let Ip : ℝ → ℝ := (Iio p).indicator (fun _ => (1 : ℝ))
  let Iq : ℝ → ℝ := (Iio q).indicator (fun _ => (1 : ℝ))
  change ∫ t, (Ip t - p / x) * (Iq t - q / x) ∂μ = min p q - p * q / x
  have hIp_meas : Measurable Ip := measurable_const.indicator measurableSet_Iio
  have hIq_meas : Measurable Iq := measurable_const.indicator measurableSet_Iio
  have hIp_bound : ∀ t, |Ip t| ≤ 1 := by
    intro t
    by_cases h : t < p
    · simp [Ip, h]
    · simp [Ip, h]
  have hIq_bound : ∀ t, |Iq t| ≤ 1 := by
    intro t
    by_cases h : t < q
    · simp [Iq, h]
    · simp [Iq, h]
  have hIp_int : Integrable Ip μ :=
    integrable_restrict_Ioc_of_bound hIp_meas hIp_bound
  have hIq_int : Integrable Iq μ :=
    integrable_restrict_Ioc_of_bound hIq_meas hIq_bound
  have hIpq_bound : ∀ t, |Ip t * Iq t| ≤ 1 :=
    fun t => abs_mul_le_one_of_le_one (hIp_bound t) (hIq_bound t)
  have hIpq_int : Integrable (fun t => Ip t * Iq t) μ :=
    integrable_restrict_Ioc_of_bound (hIp_meas.mul hIq_meas) hIpq_bound
  have hA_int : Integrable (fun t => (q / x) * Ip t) μ := hIp_int.const_mul (q / x)
  have hB_int : Integrable (fun t => (p / x) * Iq t) μ := hIq_int.const_mul (p / x)
  have hC_int : Integrable (fun t => (p / x) * (q / x)) μ := integrable_const _
  have hEq : (fun t => (Ip t - p / x) * (Iq t - q / x)) =
      fun t => ((Ip t * Iq t - (q / x) * Ip t) - (p / x) * Iq t) + (p / x) * (q / x) := by
    funext t
    ring
  rw [hEq]
  have h1 : ∫ t, (Ip t * Iq t - (q / x) * Ip t) ∂μ =
      (∫ t, Ip t * Iq t ∂μ) - ∫ t, (q / x) * Ip t ∂μ :=
    integral_sub hIpq_int hA_int
  have h2 : ∫ t, ((Ip t * Iq t - (q / x) * Ip t) - (p / x) * Iq t) ∂μ =
      (∫ t, (Ip t * Iq t - (q / x) * Ip t) ∂μ) - ∫ t, (p / x) * Iq t ∂μ :=
    integral_sub (hIpq_int.sub hA_int) hB_int
  have h3 : ∫ t, (((Ip t * Iq t - (q / x) * Ip t) - (p / x) * Iq t) +
      (p / x) * (q / x)) ∂μ =
      (∫ t, ((Ip t * Iq t - (q / x) * Ip t) - (p / x) * Iq t) ∂μ) +
        ∫ t, (p / x) * (q / x) ∂μ :=
    integral_add (hIpq_int.sub hA_int |>.sub hB_int) hC_int
  have hIp_eval : ∫ t, Ip t ∂μ = p := by
    simpa [Ip, μ] using integral_indicator_Iio_Ioc (x := x) hp0 hpx
  have hIq_eval : ∫ t, Iq t ∂μ = q := by
    simpa [Iq, μ] using integral_indicator_Iio_Ioc (x := x) hq0 hqx
  have hIpq_eval : ∫ t, Ip t * Iq t ∂μ = min p q := by
    have hfun : (fun t => Ip t * Iq t) = (Iio (min p q)).indicator (fun _ => (1 : ℝ)) := by
      funext t
      by_cases hpt : t < p <;> by_cases hqt : t < q
      · have hmin : t < min p q := lt_min hpt hqt
        simp [Ip, Iq, hpt, hqt, hmin]
      · have hmin : ¬ t < min p q := fun h => hqt (lt_of_lt_of_le h (min_le_right _ _))
        simp [Ip, Iq, hpt, hqt, hmin]
      · have hmin : ¬ t < min p q := fun h => hpt (lt_of_lt_of_le h (min_le_left _ _))
        simp [Ip, Iq, hpt, hqt, hmin]
      · have hmin : ¬ t < min p q := fun h => hpt (lt_of_lt_of_le h (min_le_left _ _))
        simp [Ip, Iq, hpt, hqt, hmin]
    rw [hfun]
    simpa [μ] using integral_indicator_Iio_Ioc (x := x) (p := min p q)
      (le_min hp0 hq0) (le_trans (min_le_left p q) hpx)
  have hUniv : μ.real univ = x := by
    simp only [μ, measureReal_restrict_apply_univ]
    rw [Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx.le]
  have h4 : ∫ t, (p / x) * (q / x) ∂μ = (p / x) * (q / x) * x := by
    rw [integral_const, hUniv, smul_eq_mul]
    ring
  rw [h3, h4, h2, h1, integral_const_mul, integral_const_mul,
    hIpq_eval, hIp_eval, hIq_eval]
  field_simp
  ring

private lemma jump_kernel_sum_nonneg {x : ℝ} (hx : 0 ≤ x) (S : Finset I) (u c : I → ℝ)
    (hu0 : ∀ s ∈ S, 0 ≤ u s) (hux : ∀ s ∈ S, u s ≤ x) :
    0 ≤ ∑ s ∈ S, ∑ t ∈ S, c s * c t * (min (u s) (u t) - u s * u t / x) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · apply Finset.sum_nonneg
    intro s hs
    apply Finset.sum_nonneg
    intro t ht
    have hus : u s = 0 := le_antisymm (hux s hs) (hu0 s hs)
    have hut : u t = 0 := le_antisymm (hux t ht) (hu0 t ht)
    simp [hus, hut]
  · let μ : Measure ℝ := volume.restrict (Ioc 0 x)
    let g : I → ℝ → ℝ := fun s t =>
      (Iio (u s)).indicator (fun _ => (1 : ℝ)) t - u s / x
    have hg_meas : ∀ s : I, Measurable (g s) := fun s =>
      (measurable_const.indicator measurableSet_Iio).sub measurable_const
    have hg_bound : ∀ s ∈ S, ∀ t : ℝ, |g s t| ≤ 1 := by
      intro s hs t
      have hu1 : 0 ≤ u s / x := div_nonneg (hu0 s hs) hxpos.le
      have hu2 : u s / x ≤ 1 := (div_le_one hxpos).mpr (hux s hs)
      by_cases h : t < u s
      · have hval : g s t = 1 - u s / x := by simp [g, h]
        rw [hval, abs_of_nonneg (by linarith)]
        linarith
      · have hval : g s t = -(u s / x) := by simp [g, h]
        rw [hval, abs_neg, abs_of_nonneg hu1]
        exact hu2
    have hprod_int : ∀ s ∈ S, ∀ t ∈ S, Integrable (fun r => g s r * g t r) μ := by
      intro s hs t ht
      have h : Integrable (fun r => g s r * g t r) (volume.restrict (Ioc 0 x)) :=
        integrable_restrict_Ioc_of_bound (hg_meas s |>.mul (hg_meas t))
          (C := 1) (fun r => abs_mul_le_one_of_le_one (hg_bound s hs r) (hg_bound t ht r))
      simpa [μ] using h
    have hg_eval : ∀ s ∈ S, ∀ t ∈ S,
        ∫ r, g s r * g t r ∂μ = min (u s) (u t) - u s * u t / x := by
      intro s hs t ht
      simpa [g, μ] using integral_bridgeFun_mul_Ioc hxpos (hu0 s hs) (hux s hs)
        (hu0 t ht) (hux t ht)
    have hsq : (fun r => (∑ s ∈ S, c s * g s r) ^ 2) =
        fun r => ∑ s ∈ S, ∑ t ∈ S, c s * c t * (g s r * g t r) := by
      funext r
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro t ht
      ring
    have hinner_int : ∀ s ∈ S,
        Integrable (fun r => ∑ t ∈ S, c s * c t * (g s r * g t r)) μ := by
      intro s hs
      refine integrable_finsetSum S (fun t ht => ?_)
      exact (hprod_int s hs t ht).const_mul (c s * c t)
    have hsum_int : ∫ r, (∑ s ∈ S, c s * g s r) ^ 2 ∂μ =
        ∑ s ∈ S, ∑ t ∈ S, c s * c t * (min (u s) (u t) - u s * u t / x) := by
      rw [hsq]
      rw [integral_finsetSum S hinner_int]
      apply Finset.sum_congr rfl
      intro s hs
      have hinner2 : ∀ t ∈ S,
          Integrable (fun r => c s * c t * (g s r * g t r)) μ :=
        fun t ht => (hprod_int s hs t ht).const_mul (c s * c t)
      rw [integral_finsetSum S hinner2]
      apply Finset.sum_congr rfl
      intro t ht
      rw [integral_const_mul, hg_eval s hs t ht]
    have hnonneg : 0 ≤ ∫ r, (∑ s ∈ S, c s * g s r) ^ 2 ∂μ :=
      integral_nonneg (fun r => sq_nonneg _)
    rwa [hsum_int] at hnonneg

/-! ### Positive semidefiniteness of the tree covariance -/

private lemma mem_uIcc_of_not_both_lt_of_not_both_gt {s t p : I}
    (h1 : ¬ (s < p ∧ t < p)) (h2 : ¬ (p < s ∧ p < t)) : p ∈ uIcc s t := by
  by_cases hsp : s < p
  · by_cases htp : t < p
    · exact absurd ⟨hsp, htp⟩ h1
    · exact mem_uIcc_of_le hsp.le (le_of_not_gt htp)
  · by_cases hps : p < s
    · by_cases hpt : p < t
      · exact absurd ⟨hps, hpt⟩ h2
      · exact mem_uIcc_of_ge (le_of_not_gt hpt) hps.le
    · have hseq : s = p := le_antisymm (le_of_not_gt hps) (le_of_not_gt hsp)
      subst hseq
      exact left_mem_uIcc

private lemma sInf_image_sub_const_of_continuous {C : I → ℝ} (hC : Continuous C) (s t : I)
    (m0 : ℝ) :
    sInf ((fun q => C q - m0) '' uIcc s t) = sInf (C '' uIcc s t) - m0 := by
  have hne : (uIcc s t).Nonempty := ⟨s, left_mem_uIcc⟩
  have hK : IsCompact (uIcc s t) := isCompact_uIcc
  obtain ⟨q0, hq0, hmin⟩ := hK.exists_isMinOn hne hC.continuousOn
  have hval : C q0 = sInf (C '' uIcc s t) := by
    apply le_antisymm
    · exact le_csInf ⟨C q0, q0, hq0, rfl⟩ (by
        rintro y ⟨q, hq, rfl⟩
        exact hmin hq)
    · exact csInf_le (hK.bddBelow_image hC.continuousOn) ⟨q0, hq0, rfl⟩
  have hval' : C q0 - m0 = sInf ((fun q => C q - m0) '' uIcc s t) := by
    apply le_antisymm
    · exact le_csInf ⟨C q0 - m0, q0, hq0, rfl⟩ (by
        rintro y ⟨q, hq, rfl⟩
        have hle : C q0 ≤ C q := hmin hq
        change C q0 - m0 ≤ C q - m0
        linarith)
    · exact csInf_le (hK.bddBelow_image ((hC.sub continuous_const).continuousOn))
        ⟨q0, hq0, rfl⟩
  rw [← hval]
  exact hval'.symm

private lemma tree_kernel_nonneg_aux :
    ∀ (n : ℕ) (C : I → ℝ), Continuous C → (∀ t, 0 ≤ C t) →
      ∀ (S : Finset I), S.card = n → ∀ (c : I → ℝ),
        0 ≤ ∑ s ∈ S, ∑ t ∈ S, c s * c t * sInf (C '' uIcc s t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C hC hC0 S hn c
    rcases S.eq_empty_or_nonempty with hS | hne
    · subst hS
      simp
    · let a := S.min' hne
      let b := S.max' hne
      have haS : a ∈ S := S.min'_mem hne
      have hbS : b ∈ S := S.max'_mem hne
      have hab : a ≤ b := S.min'_le b hbS
      have hmem_ab : ∀ s ∈ S, s ∈ uIcc a b := by
        intro s hs
        rw [uIcc_of_le hab]
        exact ⟨S.min'_le s hs, S.le_max' s hs⟩
      have hcomp : IsCompact (uIcc a b) := isCompact_uIcc
      obtain ⟨p, hp_mem, hp_min⟩ :=
        hcomp.exists_isMinOn (⟨a, left_mem_uIcc⟩ : (uIcc a b).Nonempty) hC.continuousOn
      let m0 := C p
      have hm0_nonneg : 0 ≤ m0 := hC0 p
      let C' : I → ℝ := fun q => max (C q - m0) 0
      have hC'cont : Continuous C' := (hC.sub continuous_const).max continuous_const
      have hC'0 : ∀ q, 0 ≤ C' q := fun q => le_max_right _ _
      let L : Finset I := S.filter (fun s => s < p)
      let R : Finset I := S.filter (fun s => p < s)
      have hLsub : L ⊆ S := Finset.filter_subset _ _
      have hRsub : R ⊆ S := Finset.filter_subset _ _
      have hLlt : L.card < S.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset hLsub]
        by_cases hpS : p ∈ S
        · exact ⟨p, hpS, by simp [L]⟩
        · refine ⟨b, hbS, ?_⟩
          have hpb : p ≤ b := by
            have := hp_mem
            rw [uIcc_of_le hab] at this
            exact this.2
          have hlt : p < b := lt_of_le_of_ne hpb (fun h => hpS (h.symm ▸ hbS))
          simp [L, hbS, not_lt.mpr hlt.le]
      have hRlt : R.card < S.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset hRsub]
        by_cases hpS : p ∈ S
        · exact ⟨p, hpS, by simp [R]⟩
        · refine ⟨a, haS, ?_⟩
          have hap : a ≤ p := by
            have := hp_mem
            rw [uIcc_of_le hab] at this
            exact this.1
          have hlt : a < p := lt_of_le_of_ne hap (fun h => hpS (h ▸ haS))
          simp [R, haS, not_lt.mpr hlt.le]
      have hsInf_eq : ∀ s ∈ S, ∀ t ∈ S,
          sInf (C '' uIcc s t) - m0 = sInf (C' '' uIcc s t) := by
        intro s hs t ht
        have hsubst : ∀ q ∈ uIcc s t, C' q = C q - m0 := by
          intro q hq
          have hq_ab : q ∈ uIcc a b :=
            uIcc_subset_uIcc (hmem_ab s hs) (hmem_ab t ht) hq
          have hCq : m0 ≤ C q := hp_min hq_ab
          simp only [C']
          exact max_eq_left (sub_nonneg.mpr hCq)
        have himg : C' '' uIcc s t = (fun q => C q - m0) '' uIcc s t := by
          ext y
          constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨q, hq, (hsubst q hq).symm⟩
          · rintro ⟨q, hq, rfl⟩
            exact ⟨q, hq, hsubst q hq⟩
        rw [himg, sInf_image_sub_const_of_continuous hC s t m0]
      let f : I × I → ℝ := fun q =>
        c q.1 * c q.2 * (sInf (C '' uIcc q.1 q.2) - m0)
      have hsub_prod : (L ×ˢ L) ∪ (R ×ˢ R) ⊆ S ×ˢ S := by
        rw [Finset.union_subset_iff]
        exact ⟨Finset.product_subset_product hLsub hLsub,
          Finset.product_subset_product hRsub hRsub⟩
      have hvan : ∀ q ∈ S ×ˢ S, q ∉ (L ×ˢ L) ∪ (R ×ˢ R) → f q = 0 := by
        intro q hq hnot
        rw [Finset.mem_product] at hq
        obtain ⟨hqS, hqS'⟩ := hq
        have hnotL : ¬ (q.1 ∈ L ∧ q.2 ∈ L) := by
          intro h
          exact hnot (Finset.mem_union_left _ (Finset.mem_product.mpr h))
        have hnotR : ¬ (q.1 ∈ R ∧ q.2 ∈ R) := by
          intro h
          exact hnot (Finset.mem_union_right _ (Finset.mem_product.mpr h))
        have h1 : ¬ (q.1 < p ∧ q.2 < p) := by
          intro h
          exact hnotL ⟨by simp [L, hqS, h.1], by simp [L, hqS', h.2]⟩
        have h2 : ¬ (p < q.1 ∧ p < q.2) := by
          intro h
          exact hnotR ⟨by simp [R, hqS, h.1], by simp [R, hqS', h.2]⟩
        have hpI : p ∈ uIcc q.1 q.2 :=
          mem_uIcc_of_not_both_lt_of_not_both_gt h1 h2
        have hmin_eq : sInf (C '' uIcc q.1 q.2) = m0 := by
          apply le_antisymm
          · exact csInf_le (isCompact_uIcc.bddBelow_image hC.continuousOn) ⟨p, hpI, rfl⟩
          · exact le_csInf ⟨C q.1, q.1, left_mem_uIcc, rfl⟩ (by
              rintro y ⟨u, hu, rfl⟩
              exact hp_min (uIcc_subset_uIcc (hmem_ab q.1 hqS) (hmem_ab q.2 hqS') hu))
        simp [f, hmin_eq]
      have hdisjLR : Disjoint L R := by
        rw [Finset.disjoint_left]
        intro x hxL hxR
        simp [L, R] at hxL hxR
        exact lt_asymm hxL.2 hxR.2
      have hdisj_prod : Disjoint (L ×ˢ L) (R ×ˢ R) :=
        Finset.disjoint_product.mpr (Or.inl hdisjLR)
      have hdiff_eq :
          ∑ s ∈ S, ∑ t ∈ S, c s * c t * (sInf (C '' uIcc s t) - m0) =
            (∑ s ∈ L, ∑ t ∈ L, c s * c t * sInf (C' '' uIcc s t)) +
              ∑ s ∈ R, ∑ t ∈ R, c s * c t * sInf (C' '' uIcc s t) := by
        calc
          ∑ s ∈ S, ∑ t ∈ S, c s * c t * (sInf (C '' uIcc s t) - m0)
              = ∑ st ∈ S ×ˢ S, f st := (Finset.sum_product S S f).symm
          _ = ∑ st ∈ (L ×ˢ L) ∪ (R ×ˢ R), f st :=
                (Finset.sum_subset hsub_prod hvan).symm
          _ = (∑ st ∈ L ×ˢ L, f st) + (∑ st ∈ R ×ˢ R, f st) :=
                Finset.sum_union hdisj_prod
          _ = (∑ s ∈ L, ∑ t ∈ L, f (s, t)) + (∑ s ∈ R, ∑ t ∈ R, f (s, t)) := by
                rw [Finset.sum_product, Finset.sum_product]
          _ = (∑ s ∈ L, ∑ t ∈ L, c s * c t * sInf (C' '' uIcc s t)) +
                  ∑ s ∈ R, ∑ t ∈ R, c s * c t * sInf (C' '' uIcc s t) := by
                congr 1
                · apply Finset.sum_congr rfl
                  intro s hs
                  have hsS : s ∈ S := hLsub hs
                  apply Finset.sum_congr rfl
                  intro t ht
                  have htS : t ∈ S := hLsub ht
                  simp only [f]
                  rw [hsInf_eq s hsS t htS]
                · apply Finset.sum_congr rfl
                  intro s hs
                  have hsS : s ∈ S := hRsub hs
                  apply Finset.sum_congr rfl
                  intro t ht
                  have htS : t ∈ S := hRsub ht
                  simp only [f]
                  rw [hsInf_eq s hsS t htS]
      have hM0 :
          ∑ s ∈ S, ∑ t ∈ S, c s * c t * m0 =
            m0 * (∑ s ∈ S, c s) * (∑ t ∈ S, c t) := by
        have h1 : ∑ s ∈ S, ∑ t ∈ S, c s * c t * m0 =
            m0 * ∑ s ∈ S, ∑ t ∈ S, c s * c t := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro s hs
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          ring
        have h2 : ∑ s ∈ S, ∑ t ∈ S, c s * c t =
            (∑ s ∈ S, c s) * (∑ t ∈ S, c t) := by
          rw [Finset.sum_mul_sum]
        rw [h1, h2]
        ring
      have hQeq :
          ∑ s ∈ S, ∑ t ∈ S, c s * c t * sInf (C '' uIcc s t) =
            (∑ s ∈ S, ∑ t ∈ S, c s * c t * m0) +
              ∑ s ∈ S, ∑ t ∈ S, c s * c t * (sInf (C '' uIcc s t) - m0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s hs
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t ht
        ring
      have hQdecomp :
          ∑ s ∈ S, ∑ t ∈ S, c s * c t * sInf (C '' uIcc s t) =
            m0 * (∑ s ∈ S, c s) * (∑ t ∈ S, c t) +
              (∑ s ∈ L, ∑ t ∈ L, c s * c t * sInf (C' '' uIcc s t)) +
                ∑ s ∈ R, ∑ t ∈ R, c s * c t * sInf (C' '' uIcc s t) := by
        calc
          ∑ s ∈ S, ∑ t ∈ S, c s * c t * sInf (C '' uIcc s t)
              = (∑ s ∈ S, ∑ t ∈ S, c s * c t * m0) +
                  ∑ s ∈ S, ∑ t ∈ S, c s * c t * (sInf (C '' uIcc s t) - m0) := hQeq
          _ = m0 * (∑ s ∈ S, c s) * (∑ t ∈ S, c t) +
                  ((∑ s ∈ L, ∑ t ∈ L, c s * c t * sInf (C' '' uIcc s t)) +
                    ∑ s ∈ R, ∑ t ∈ R, c s * c t * sInf (C' '' uIcc s t)) := by
                  rw [hM0, hdiff_eq]
          _ = m0 * (∑ s ∈ S, c s) * (∑ t ∈ S, c t) +
                  (∑ s ∈ L, ∑ t ∈ L, c s * c t * sInf (C' '' uIcc s t)) +
                    ∑ s ∈ R, ∑ t ∈ R, c s * c t * sInf (C' '' uIcc s t) := by
                  ring
      have hL_nonneg :
          0 ≤ ∑ s ∈ L, ∑ t ∈ L, c s * c t * sInf (C' '' uIcc s t) := by
        have hlt : L.card < n := by rw [← hn]; exact hLlt
        exact ih L.card hlt C' hC'cont hC'0 L rfl c
      have hR_nonneg :
          0 ≤ ∑ s ∈ R, ∑ t ∈ R, c s * c t * sInf (C' '' uIcc s t) := by
        have hlt : R.card < n := by rw [← hn]; exact hRlt
        exact ih R.card hlt C' hC'cont hC'0 R rfl c
      rw [hQdecomp]
      have hbase : 0 ≤ m0 * (∑ s ∈ S, c s) * (∑ t ∈ S, c t) := by
        have hrew : m0 * (∑ s ∈ S, c s) * (∑ t ∈ S, c t) =
            m0 * ((∑ s ∈ S, c s) * (∑ t ∈ S, c t)) := by ring
        rw [hrew]
        exact mul_nonneg hm0_nonneg (mul_self_nonneg _)
      exact add_nonneg (add_nonneg hbase hL_nonneg) hR_nonneg

private lemma tree_kernel_nonneg (C : I → ℝ) (hC : Continuous C) (hC0 : ∀ t, 0 ≤ C t)
    (S : Finset I) (c : I → ℝ) :
    0 ≤ ∑ s ∈ S, ∑ t ∈ S, c s * c t * sInf (C '' uIcc s t) :=
  tree_kernel_nonneg_aux S.card C hC hC0 S rfl c

/-- The covariance is positive semidefinite. -/
theorem NoNegJump.sum_labelCovariance_nonneg (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a) (S : Finset I)
    (c : I → ℝ) : 0 ≤ ∑ s ∈ S, ∑ t ∈ S, c s * c t * labelCovariance a f s t := by
  let m : I → I → ℝ := fun s t => sInf (continuousPart f '' uIcc s t)
  let M : I → I → I → ℝ := fun r s t =>
    min (residual f r s) (residual f r t) -
      residual f r s * residual f r t / (f r - Function.leftLim f r)
  have hsplit : ∀ s t : I, c s * c t * labelCovariance a f s t =
      a * (c s * c t * m s t) + c s * c t * (∑' r : I, M r s t) := by
    intro s t
    change c s * c t * (a * m s t + ∑' r : I, M r s t) = _
    ring
  have hfirst :
      ∑ s ∈ S, ∑ t ∈ S, a * (c s * c t * m s t) =
        a * (∑ s ∈ S, ∑ t ∈ S, c s * c t * m s t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mul_sum]
  have hQ :
      ∑ s ∈ S, ∑ t ∈ S, c s * c t * labelCovariance a f s t =
        a * (∑ s ∈ S, ∑ t ∈ S, c s * c t * m s t) +
          ∑ s ∈ S, ∑ t ∈ S, ∑' r : I, c s * c t * M r s t := by
    calc
      ∑ s ∈ S, ∑ t ∈ S, c s * c t * labelCovariance a f s t
          = ∑ s ∈ S, ∑ t ∈ S, (a * (c s * c t * m s t) +
              c s * c t * (∑' r : I, M r s t)) := by
              apply Finset.sum_congr rfl; intro s hs
              apply Finset.sum_congr rfl; intro t ht
              exact hsplit s t
      _ = (∑ s ∈ S, ∑ t ∈ S, a * (c s * c t * m s t)) +
              ∑ s ∈ S, ∑ t ∈ S, c s * c t * (∑' r : I, M r s t) := by
              simp_rw [Finset.sum_add_distrib]
      _ = a * (∑ s ∈ S, ∑ t ∈ S, c s * c t * m s t) +
              ∑ s ∈ S, ∑ t ∈ S, ∑' r : I, c s * c t * M r s t := by
              rw [hfirst]
              simp_rw [← tsum_mul_left]
  have hprod_summable : ∀ st : I × I,
      Summable (fun r : I => c st.1 * c st.2 * M r st.1 st.2) :=
    fun st => (summable_min_var hf st.1 st.2).mul_left (c st.1 * c st.2)
  have hswap :
      ∑ s ∈ S, ∑ t ∈ S, ∑' r : I, c s * c t * M r s t =
        ∑' r : I, ∑ s ∈ S, ∑ t ∈ S, c s * c t * M r s t := by
    calc
      ∑ s ∈ S, ∑ t ∈ S, ∑' r : I, c s * c t * M r s t
          = ∑ st ∈ S ×ˢ S, ∑' r : I, c st.1 * c st.2 * M r st.1 st.2 :=
              (Finset.sum_product S S
                (fun st : I × I => ∑' r : I, c st.1 * c st.2 * M r st.1 st.2)).symm
      _ = ∑' r : I, ∑ st ∈ S ×ˢ S, c st.1 * c st.2 * M r st.1 st.2 :=
              (Summable.tsum_finsetSum (s := S ×ˢ S) (fun st _ => hprod_summable st)).symm
      _ = ∑' r : I, ∑ s ∈ S, ∑ t ∈ S, c s * c t * M r s t := by
              apply tsum_congr
              intro r
              exact Finset.sum_product S S
                (fun st : I × I => c st.1 * c st.2 * M r st.1 st.2)
  have htree :
      0 ≤ ∑ s ∈ S, ∑ t ∈ S, c s * c t * m s t :=
    tree_kernel_nonneg (continuousPart f) (NoNegJump.continuous_continuousPart hf)
      (fun t => measureReal_nonneg) S c
  have hjump_term : ∀ r : I,
      0 ≤ ∑ s ∈ S, ∑ t ∈ S, c s * c t * M r s t := by
    intro r
    have hx : 0 ≤ f r - Function.leftLim f r := sub_nonneg.mpr (hf r)
    exact jump_kernel_sum_nonneg hx S (fun s => residual f r s) c
      (fun s _ => residual_nonneg hf r s) (fun s _ => residual_le_jump hf r s)
  have hjump :
      0 ≤ ∑' r : I, ∑ s ∈ S, ∑ t ∈ S, c s * c t * M r s t :=
    tsum_nonneg hjump_term
  rw [hQ, hswap]
  exact add_nonneg (mul_nonneg ha htree) hjump

end LevyMaps
