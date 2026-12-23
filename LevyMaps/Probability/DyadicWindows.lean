module

public import LevyMaps.Probability.BrownianExit
public import BrownianMotion.Gaussian.BrownianMotion
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries

/-!
# Scales at which Brownian motion spends a long time below a level before a passage
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private noncomputable def poly (u : ℝ) : ℝ :=
  -(1 / 2) * min u 1 - min (max (u - 5 / 2) 0) 1

private lemma poly_zero : poly 0 = 0 := by norm_num [poly]
private lemma poly_one : poly 1 = -1/2 := by norm_num [poly]
private lemma poly_five_halves : poly (5/2) = -1/2 := by norm_num [poly]
private lemma poly_seven_halves : poly (7/2) = -3/2 := by norm_num [poly]
private lemma poly_four : poly 4 = -3/2 := by norm_num [poly]

private lemma poly_eq_early {u : ℝ} (hu : u ≤ 1) : poly u = -(1 / 2) * u := by
  unfold poly
  have hmax : max (u - 5/2) 0 = 0 := max_eq_right (by linarith)
  rw [min_eq_left hu, hmax, min_eq_left zero_le_one]
  norm_num

private lemma poly_eq_mid {u : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ 5/2) : poly u = -1/2 := by
  unfold poly
  have hmax : max (u - 5/2) 0 = 0 := max_eq_right (by linarith)
  rw [min_eq_right h1, hmax, min_eq_left zero_le_one]
  norm_num

private lemma poly_eq_ramp {u : ℝ} (h1 : 5/2 ≤ u) (h2 : u ≤ 7/2) : poly u = 2 - u := by
  unfold poly
  have hmax : max (u - 5/2) 0 = u - 5/2 := max_eq_left (by linarith)
  have hmin1 : min u 1 = 1 := min_eq_right (by linarith)
  have hmin2 : min (u - 5/2) 1 = u - 5/2 := min_eq_left (by linarith)
  rw [hmin1, hmax, hmin2]
  ring

private lemma poly_eq_late {u : ℝ} (h1 : 7/2 ≤ u) : poly u = -3/2 := by
  unfold poly
  have hmax : max (u - 5/2) 0 = u - 5/2 := max_eq_left (by linarith)
  have hmin1 : min u 1 = 1 := min_eq_right (by linarith)
  have hmin2 : min (u - 5/2) 1 = 1 := min_eq_right (by linarith)
  rw [hmin1, hmax, hmin2]
  ring

private lemma poly_continuous : Continuous poly := by
  unfold poly
  fun_prop

private lemma poly_nonincrease {u v : ℝ} (huv : u ≤ v) : poly v ≤ poly u := by
  by_cases hv1 : v ≤ 1
  · have hu1 : u ≤ 1 := huv.trans hv1
    rw [poly_eq_early hu1, poly_eq_early hv1]; nlinarith
  · by_cases hu1 : u ≤ 1
    · rw [poly_eq_early hu1]
      by_cases hv25 : v ≤ 5/2
      · rw [poly_eq_mid (by linarith) hv25]; nlinarith
      · by_cases hv35 : v ≤ 7/2
        · rw [poly_eq_ramp (by linarith) hv35]; nlinarith
        · rw [poly_eq_late (by linarith)]; nlinarith
    · have h1u : 1 ≤ u := by linarith
      by_cases hv25 : v ≤ 5/2
      · have hu25 : u ≤ 5/2 := huv.trans hv25
        rw [poly_eq_mid h1u hu25, poly_eq_mid (by linarith) hv25]
      · by_cases hu25 : u ≤ 5/2
        · rw [poly_eq_mid h1u hu25]
          by_cases hv35 : v ≤ 7/2
          · rw [poly_eq_ramp (by linarith) hv35]; nlinarith
          · rw [poly_eq_late (by linarith)]; nlinarith
        · have h25u : 5/2 ≤ u := by linarith
          by_cases hv35 : v ≤ 7/2
          · have hu35 : u ≤ 7/2 := huv.trans hv35
            rw [poly_eq_ramp h25u hu35, poly_eq_ramp (by linarith) hv35]; nlinarith
          · by_cases hu35 : u ≤ 7/2
            · rw [poly_eq_ramp h25u hu35, poly_eq_late (by linarith)]; nlinarith
            · have h35u : 7/2 ≤ u := by linarith
              rw [poly_eq_late h35u, poly_eq_late (by linarith)]

private lemma poly_sub_le_linear {u v : ℝ} (huv : u ≤ v) : poly u - poly v ≤ v - u := by
  by_cases hv1 : v ≤ 1
  · have hu1 : u ≤ 1 := huv.trans hv1
    rw [poly_eq_early hu1, poly_eq_early hv1]; nlinarith
  · by_cases hu1 : u ≤ 1
    · rw [poly_eq_early hu1]
      by_cases hv25 : v ≤ 5/2
      · rw [poly_eq_mid (by linarith) hv25]; nlinarith
      · by_cases hv35 : v ≤ 7/2
        · rw [poly_eq_ramp (by linarith) hv35]; nlinarith
        · rw [poly_eq_late (by linarith)]; nlinarith
    · have h1u : 1 ≤ u := by linarith
      by_cases hv25 : v ≤ 5/2
      · have hu25 : u ≤ 5/2 := huv.trans hv25
        rw [poly_eq_mid h1u hu25, poly_eq_mid (by linarith) hv25]; linarith
      · by_cases hu25 : u ≤ 5/2
        · rw [poly_eq_mid h1u hu25]
          by_cases hv35 : v ≤ 7/2
          · rw [poly_eq_ramp (by linarith) hv35]; nlinarith
          · rw [poly_eq_late (by linarith)]; nlinarith
        · have h25u : 5/2 ≤ u := by linarith
          by_cases hv35 : v ≤ 7/2
          · have hu35 : u ≤ 7/2 := huv.trans hv35
            rw [poly_eq_ramp h25u hu35, poly_eq_ramp (by linarith) hv35]; nlinarith
          · by_cases hu35 : u ≤ 7/2
            · rw [poly_eq_ramp h25u hu35, poly_eq_late (by linarith)]; nlinarith
            · have h35u : 7/2 ≤ u := by linarith
              rw [poly_eq_late h35u, poly_eq_late (by linarith)]
              linarith

private lemma abs_poly_sub_le (u v : ℝ) : |poly v - poly u| ≤ |v - u| := by
  by_cases huv : u ≤ v
  · rw [abs_of_nonneg (by linarith : 0 ≤ v - u)]
    rw [abs_of_nonpos (by linarith [poly_nonincrease huv] : poly v - poly u ≤ 0)]
    linarith [poly_sub_le_linear huv]
  · have hvu : v ≤ u := by linarith
    rw [show |v - u| = u - v by
      rw [abs_of_nonpos (by linarith : v - u ≤ 0)]; ring]
    rw [abs_of_nonneg (by linarith [poly_nonincrease hvu] : 0 ≤ poly v - poly u)]
    linarith [poly_sub_le_linear hvu]

private lemma poly_le_zero {u : ℝ} (hu : 0 ≤ u) : poly u ≤ 0 := by
  unfold poly
  have h1 : 0 ≤ min u 1 := le_min hu zero_le_one
  have h2 : 0 ≤ min (max (u - 5 / 2) 0) 1 := le_min (le_max_right _ _) zero_le_one
  nlinarith

private lemma poly_ge_neg_half {u : ℝ} (hu : u ≤ 5 / 2) : -1 / 2 ≤ poly u := by
  by_cases h1 : u ≤ 1
  · rw [poly_eq_early h1]; nlinarith
  · rw [poly_eq_mid (by linarith) hu]


private lemma gaussian_density_bound (h : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 h x ≤ (√(2 * Real.pi * (h:ℝ)))⁻¹ := by
  rw [gaussianPDFReal]
  have hpos : 0 ≤ (√(2 * Real.pi * (h:ℝ)))⁻¹ := by positivity
  have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (h:ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hden : (0:ℝ) ≤ 2 * (h:ℝ) := by positivity
    have hnum : -(x - 0) ^ 2 ≤ 0 := neg_nonpos.mpr (sq_nonneg (x - 0))
    exact div_nonpos_of_nonpos_of_nonneg hnum hden
  simpa using mul_le_mul_of_nonneg_left hexp hpos

private lemma gaussian_mass_small_interval_aux (h : ℝ≥0) (hh : h = 1/100000) :
    (gaussianReal 0 h).real (Icc (0:ℝ) (h:ℝ)) ≤ 1/100 := by
  subst hh
  rw [measureReal_def]
  rw [gaussianReal_apply_eq_integral _ (by norm_num : (1/100000 : ℝ≥0) ≠ 0)]
  rw [ENNReal.toReal_ofReal (by
    apply integral_nonneg
    intro x
    exact gaussianPDFReal_nonneg _ _ _)]
  have hbound : (∫ x in Icc (0:ℝ) (1/100000), gaussianPDFReal 0 (1/100000 : ℝ≥0) x) ≤
      ∫ x in Icc (0:ℝ) (1/100000), (1000 : ℝ) := by
    refine setIntegral_mono_on ?_ ?_ measurableSet_Icc ?_
    · exact (integrable_gaussianPDFReal _ _).restrict
    · exact integrableOn_const (by simp)
    · intro x hx
      refine (gaussian_density_bound _ x).trans ?_
      have hsqrt : (1/1000 : ℝ) ≤ √(2 * Real.pi * (1/100000 : ℝ≥0)) := by
        rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/1000)]
        apply Real.sqrt_le_sqrt
        have hpi : (3:ℝ) < Real.pi := Real.pi_gt_three
        norm_num
        nlinarith
      have hpos : 0 < √(2 * Real.pi * (1/100000 : ℝ≥0)) := by
        have : (0:ℝ) < 2 * Real.pi * (1/100000 : ℝ≥0) := by positivity
        positivity
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith
  have hvol : (∫ x in Icc (0:ℝ) (1/100000), (1000 : ℝ)) = 1/100 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  exact hbound.trans (by rw [hvol])

private lemma gaussian_mass_small_interval :
    (gaussianReal 0 (1/100000 : ℝ≥0)).real (Icc (0:ℝ) (1/100000)) ≤ 1/100 :=
  gaussian_mass_small_interval_aux _ rfl

private lemma gaussian_interval_mass_ge_third_aux
    {c : ℝ} (hc : |c| ≤ (1/80 : ℝ) + (1/100000 : ℝ)) :
    (gaussianReal 0 (1/100000 : ℝ≥0)).real (Icc (c - 1/80) (c + 1/80)) ≥ 1/3 := by
  let ν := gaussianReal 0 (1/100000 : ℝ≥0)
  have : NullSingletonClass ν := nullSingletonClass_gaussianReal (by norm_num : (1/100000 : ℝ≥0) ≠ 0)
  have hneg : ν.map (fun x : ℝ => -x) = ν := by
    simpa [ν] using gaussianReal_map_neg (μ := (0:ℝ)) (v := (1/100000 : ℝ≥0))
  have hpre_neg : (fun x : ℝ => -x) ⁻¹' Ioo (0:ℝ) (1/80) = Ioo (-(1/80 : ℝ)) 0 := by
    ext x; constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  have hsymm : ν.real (Ioo (0:ℝ) (1/80)) = ν.real (Ioo (-(1/80 : ℝ)) 0) := by
    have h1 : (ν.map (fun x : ℝ => -x)).real (Ioo (0:ℝ) (1/80)) = ν.real (Ioo (0:ℝ) (1/80)) := by rw [hneg]
    have h2 : (ν.map (fun x : ℝ => -x)).real (Ioo (0:ℝ) (1/80)) = ν.real (Ioo (-(1/80 : ℝ)) 0) := by
      rw [Measure.real, Measure.real, Measure.map_apply measurable_neg measurableSet_Ioo, hpre_neg]
    exact h1.symm.trans h2
  have htail : ν.real {x : ℝ | (1/80 : ℝ) ≤ |x|} ≤ 1/10 := by
    have hraw := meas_ge_le_variance_div_sq (μ := ν) (X := id)
      (memLp_id_gaussianReal 2) (c := (1/80 : ℝ)) (by norm_num)
    have hint : ν[id] = 0 := by simp [ν]
    rw [hint] at hraw
    have hset : {ω : ℝ | (1/80 : ℝ) ≤ |id ω - 0|} = {x : ℝ | (1/80 : ℝ) ≤ |x|} := by ext; simp
    rw [hset] at hraw
    have hvar : variance id ν = (1/100000 : ℝ) := by simp [ν]
    have hr2 : (1/80 : ℝ) ^ 2 = (1/6400 : ℝ) := by norm_num
    have hle : variance id ν / (1/80 : ℝ) ^ 2 ≤ (1/10 : ℝ) := by rw [hvar, hr2]; norm_num
    have h' : ν {x : ℝ | (1/80 : ℝ) ≤ |x|} ≤ ENNReal.ofReal (1/10) :=
      hraw.trans (ENNReal.ofReal_le_ofReal hle)
    change (ν {x : ℝ | (1/80 : ℝ) ≤ |x|}).toReal ≤ 1/10
    rw [← ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/10)]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by simp)).2 h'
  have hball_ge : ν.real {x : ℝ | |x| < (1/80 : ℝ)} ≥ 9/10 := by
    have hcomp : {x : ℝ | |x| < (1/80 : ℝ)} = ({x : ℝ | (1/80 : ℝ) ≤ |x|})ᶜ := by ext x; simp [not_le]
    have hmeas : MeasurableSet {x : ℝ | (1/80 : ℝ) ≤ |x|} :=
      measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_id)
    rw [hcomp, measureReal_compl hmeas]
    have huniv : ν.real Set.univ = 1 := by simp [Measure.real]
    linarith
  have hdisj1 : Disjoint (Ioo (-(1/80 : ℝ)) (0:ℝ)) (Ioo (0:ℝ) (1/80)) := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
  have hdisj2 : Disjoint (Ioo (-(1/80 : ℝ)) (0:ℝ) ∪ Ioo (0:ℝ) (1/80)) ({0} : Set ℝ) := by
    rw [Set.disjoint_left]; intro x h1 h2; simp at h2; subst h2
    rcases h1 with h1 | h1 <;> linarith [h1.2, h1.1]
  have hmeas2 : MeasurableSet (Ioo (0:ℝ) (1/80)) := measurableSet_Ioo
  have hball_split : ν.real {x : ℝ | |x| < (1/80 : ℝ)} =
      ν.real (Ioo (-(1/80 : ℝ)) 0) + ν.real {0} + ν.real (Ioo (0:ℝ) (1/80)) := by
    have hset : {x : ℝ | |x| < (1/80 : ℝ)} =
        (Ioo (-(1/80 : ℝ)) 0 ∪ Ioo (0:ℝ) (1/80)) ∪ {0} := by
      ext x; simp only [mem_ofPred_eq, abs_lt, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy x 0 with hlt | rfl | hgt
        · left; left; exact ⟨h1, hlt⟩
        · right; rfl
        · left; right; exact ⟨hgt, h2⟩
      · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl)
        · exact ⟨h1, by linarith⟩
        · exact ⟨by linarith, h2⟩
        · norm_num
    rw [hset]
    rw [measureReal_union hdisj2 (measurableSet_singleton (0:ℝ)) (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [measureReal_union hdisj1 hmeas2 (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hzero : ν.real ({0} : Set ℝ) = 0 := by
    change (ν {0}).toReal = 0
    rw [measure_singleton]
    simp
  have h0r_ge : ν.real (Ioo (0:ℝ) (1/80)) ≥ 9/20 := by
    rw [hzero] at hball_split
    linarith [hball_split, hsymm]
  have hsmall : ν.real (Icc (0:ℝ) (1/100000)) ≤ 1/100 := by
    simpa [ν] using gaussian_mass_small_interval
  have hsmall' : ν.real (Ioc (0:ℝ) (1/100000)) ≤ 1/100 := by
    have hsub : Ioc (0:ℝ) (1/100000) ⊆ Icc (0:ℝ) (1/100000) := Ioc_subset_Icc_self
    exact (measureReal_mono (μ := ν) hsub (measure_ne_top _ _)).trans hsmall
  have hdisj3 : Disjoint (Ioc (0:ℝ) (1/100000)) (Ioo (1/100000:ℝ) (1/80)) := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
  have hmid : ν.real (Ioo (1/100000 : ℝ) (1/80)) ≥ 11/25 := by
    have hset : Ioo (0:ℝ) (1/80) = Ioc (0:ℝ) (1/100000) ∪ Ioo (1/100000:ℝ) (1/80) := by
      ext x; simp only [mem_Ioo, mem_Ioc, mem_union]
      constructor
      · intro ⟨hx0, hxr⟩
        by_cases hle : x ≤ (1/100000 : ℝ)
        · left; exact ⟨hx0, hle⟩
        · right; exact ⟨lt_of_not_ge hle, hxr⟩
      · intro h
        rcases h with ⟨h0, hh⟩ | ⟨hh, hr⟩
        · exact ⟨h0, by linarith⟩
        · exact ⟨by linarith, hr⟩
    have hunion := measureReal_union (μ := ν) hdisj3 measurableSet_Ioo (measure_ne_top _ _) (measure_ne_top _ _)
    rw [← hset] at hunion
    linarith
  have hcontains : (if 0 ≤ c then Icc (1/100000 : ℝ) (1/80) else Icc (-(1/80 : ℝ)) (-(1/100000 : ℝ)))
      ⊆ Icc (c - 1/80) (c + 1/80) := by
    split_ifs with hc0
    · intro x hx
      simp only [mem_Icc] at hx
      have hc1 : c ≤ 1/80 + 1/100000 := (le_abs_self c).trans hc
      constructor <;> linarith [hx.1, hx.2, hc0, hc1]
    · intro x hx
      simp only [mem_Icc] at hx
      have hc1 : -(1/80 + 1/100000) ≤ c := by have := neg_abs_le c; linarith
      constructor <;> linarith [hx.1, hx.2, hc0, hc1]
  have hmeasure_contains : ν.real (Icc (c - 1/80) (c + 1/80)) ≥
      ν.real (if 0 ≤ c then Icc (1/100000 : ℝ) (1/80) else Icc (-(1/80 : ℝ)) (-(1/100000 : ℝ))) :=
    measureReal_mono (μ := ν) hcontains (measure_ne_top _ _)
  have hbetween : ν.real (Icc (1/100000 : ℝ) (1/80)) ≥ 11/25 := by
    have hsub : Ioo (1/100000 : ℝ) (1/80) ⊆ Icc (1/100000 : ℝ) (1/80) := Ioo_subset_Icc_self
    have hle := measureReal_mono (μ := ν) hsub (measure_ne_top _ _)
    linarith
  have hbetween_neg : ν.real (Icc (-(1/80 : ℝ)) (-(1/100000 : ℝ))) ≥ 11/25 := by
    have hpre : (fun x : ℝ => -x) ⁻¹' Icc (-(1/80 : ℝ)) (-(1/100000 : ℝ)) =
        Icc (1/100000 : ℝ) (1/80) := by
      ext x; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hsym : ν.real (Icc (-(1/80 : ℝ)) (-(1/100000 : ℝ))) = ν.real (Icc (1/100000 : ℝ) (1/80)) := by
      have h1 : (ν.map (fun x : ℝ => -x)).real (Icc (-(1/80 : ℝ)) (-(1/100000 : ℝ))) =
          ν.real (Icc (-(1/80 : ℝ)) (-(1/100000 : ℝ))) := by rw [hneg]
      have h2 : (ν.map (fun x : ℝ => -x)).real (Icc (-(1/80 : ℝ)) (-(1/100000 : ℝ))) =
          ν.real (Icc (1/100000 : ℝ) (1/80)) := by
        rw [Measure.real, Measure.real, Measure.map_apply measurable_neg measurableSet_Icc, hpre]
      exact h1.symm.trans h2
    rw [hsym]
    exact hbetween
  split_ifs at hmeasure_contains with hc0
  · linarith
  · linarith

private lemma gaussian_interval_mass_ge_third
    {c : ℝ} (hc : |c| ≤ (1/80 : ℝ) + (1/100000 : ℝ)) :
    (gaussianReal 0 (1/100000 : ℝ≥0)).real (Icc (c - 1/80) (c + 1/80)) ≥ 1/3 :=
  gaussian_interval_mass_ge_third_aux hc

-- Process helpers
private noncomputable def evalAtZ {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (x : ℝ) : Ω → ℝ :=
  fun ω => if h : 0 ≤ x then Z ⟨x, h⟩ ω else 0

private lemma measurable_evalAtZ {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ t, Measurable (Z t)) (x : ℝ) :
    Measurable (evalAtZ Z x) := by
  by_cases hx : 0 ≤ x
  · have hEq : evalAtZ Z x = Z ⟨x, hx⟩ := by funext ω; simp [evalAtZ, hx]
    rw [hEq]; exact hZ _
  · have hEq : evalAtZ Z x = fun _ => 0 := by funext ω; simp [evalAtZ, hx]
    rw [hEq]; exact measurable_const

private noncomputable def ratSupGe {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (H : ℝ≥0) (b : ℝ) : Set Ω :=
  {ω | ∃ q : ℚ, (0:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ (H:ℝ) ∧ b ≤ |evalAtZ Z (q:ℝ) ω|}

private lemma measurableSet_ratSupGe_m {Ω : Type*} (m : MeasurableSpace Ω)
    {Z : ℝ≥0 → Ω → ℝ} (H : ℝ≥0) (b : ℝ) (hZ : ∀ t : ℝ≥0, t ≤ H → Measurable[m] (Z t)) :
    MeasurableSet[m] (ratSupGe Z H b) := by
  have hset : ratSupGe Z H b = ⋃ q : ℚ, {ω | (0:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ (H:ℝ) ∧
      b ≤ |evalAtZ Z (q:ℝ) ω|} := by ext; simp [ratSupGe]
  rw [hset]
  refine MeasurableSet.iUnion (m := m) fun q => ?_
  by_cases hq0 : (0:ℝ) ≤ (q:ℝ)
  · by_cases hqH : (q:ℝ) ≤ (H:ℝ)
    · have hsetq : {ω | (0:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ (H:ℝ) ∧ b ≤ |evalAtZ Z (q:ℝ) ω|} =
          {ω | b ≤ |Z ⟨(q:ℝ), hq0⟩ ω|} := by
        ext ω; simp [hq0, hqH, evalAtZ]
      rw [hsetq]
      have ht : (⟨(q:ℝ), hq0⟩ : ℝ≥0) ≤ H := by exact_mod_cast hqH
      exact measurableSet_le (mδ := m) measurable_const
        (continuous_abs.measurable.comp (hZ _ ht))
    · simp [hq0, hqH]
  · simp [hq0]

private noncomputable def ratSupLt {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (H : ℝ≥0) (b : ℝ) : Set Ω :=
  {ω | ∀ q : ℚ, (0:ℝ) ≤ (q:ℝ) → (q:ℝ) ≤ (H:ℝ) → |evalAtZ Z (q:ℝ) ω| < b}

private lemma ratSupLt_eq_compl_ratSupGe {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (H : ℝ≥0) (b : ℝ) :
    ratSupLt Z H b = (ratSupGe Z H b)ᶜ := by
  ext ω
  simp [ratSupLt, ratSupGe]

private lemma measurableSet_ratSupLt_m {Ω : Type*} (m : MeasurableSpace Ω)
    {Z : ℝ≥0 → Ω → ℝ} (H : ℝ≥0) (b : ℝ) (hZ : ∀ t : ℝ≥0, t ≤ H → Measurable[m] (Z t)) :
    MeasurableSet[m] (ratSupLt Z H b) := by
  rw [ratSupLt_eq_compl_ratSupGe]
  exact (measurableSet_ratSupGe_m m H b hZ).compl

private lemma measurableSet_ratSupGe {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℝ≥0 → Ω → ℝ} (H : ℝ≥0) (b : ℝ) (hZ : ∀ t : ℝ≥0, t ≤ H → Measurable (Z t)) :
    MeasurableSet (ratSupGe Z H b) :=
  measurableSet_ratSupGe_m inferInstance H b hZ

private lemma measurableSet_ratSupLt {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℝ≥0 → Ω → ℝ} (H : ℝ≥0) (b : ℝ) (hZ : ∀ t : ℝ≥0, t ≤ H → Measurable (Z t)) :
    MeasurableSet (ratSupLt Z H b) :=
  measurableSet_ratSupLt_m inferInstance H b hZ

-- Reflection bound numerical
private lemma step_reflection_bound : 4 * Real.exp (-20) ≤ 1/100 := by
  have hexp : (400 : ℝ) ≤ Real.exp 20 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc (400 : ℝ) ≤ (2:ℝ)^20 := by norm_num
      _ ≤ (Real.exp 1)^20 := pow_le_pow_left₀ (by norm_num) h2 20
      _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg]
  have hpos : 0 < Real.exp 20 := Real.exp_pos 20
  have hinv : (Real.exp 20)⁻¹ ≤ (400 : ℝ)⁻¹ := by
    exact inv_anti₀ (by norm_num) hexp
  have h400 : (400 : ℝ)⁻¹ = 1/400 := by norm_num
  rw [h400] at hinv
  nlinarith [hinv]

-- Step probability lemma
private lemma step_prob_ge_quarter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} (hZ : IsBrownianReal Z P)
    (hZm : ∀ t, Measurable (Z t)) {c : ℝ} (hc : |c| ≤ (1/80 : ℝ) + (1/100000 : ℝ)) :
    P.real {ω | |Z (1/100000 : ℝ≥0) ω - c| ≤ 1/80 ∧
      ω ∈ ratSupLt Z (1/100000 : ℝ≥0) (1/50)} ≥ 1/4 := by
  let H : ℝ≥0 := 1/100000
  let A : Set Ω := {ω | |Z H ω - c| ≤ 1/80}
  let B : Set Ω := ratSupGe Z H (1/50)
  have hA : MeasurableSet A := by
    refine measurableSet_le ?_ measurable_const
    exact continuous_abs.measurable.comp ((hZm H).sub measurable_const)
  have hB : MeasurableSet B := measurableSet_ratSupGe H (1/50) (fun t _ => hZm t)
  have hAprob : P.real A ≥ 1/3 := by
    have hlaw := hZ.hasLaw_eval H
    have hp : MeasurableSet {x : ℝ | |x - c| ≤ 1/80} := by
      exact measurableSet_le (continuous_abs.measurable.comp (measurable_id.sub measurable_const)) measurable_const
    have heq : P.real A = (gaussianReal 0 H).real {x : ℝ | |x - c| ≤ 1/80} := by
      simpa [A, H, abs_sub_comm] using hlaw.measureReal_eq (p := fun x => |x - c| ≤ 1/80) hp
    have hset : {x : ℝ | |x - c| ≤ 1/80} = Icc (c - 1/80) (c + 1/80) := by
      ext x; simp only [mem_ofPred_eq, mem_Icc, abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [heq, hset]
    exact gaussian_interval_mass_ge_third (by simpa [H] using hc)
  have hBprob : P.real B ≤ 1/100 := by
    let E : Set Ω := {ω | ∃ s : ℝ≥0, s ≤ H ∧ (1/50 : ℝ) ≤ |Z s ω|}
    have hsub : B ⊆ E := by
      intro ω hω
      rcases hω with ⟨q, hq0, hqH, hb⟩
      refine ⟨⟨(q:ℝ), hq0⟩, ?_, ?_⟩
      · exact_mod_cast hqH
      · simpa [evalAtZ, hq0] using hb
    have hmono : P.real B ≤ P.real E := measureReal_mono hsub (measure_ne_top _ _)
    have href := brownian_measure_exists_abs_ge_le hZ (b := (1/50 : ℝ)) (by norm_num) (H := H) (by norm_num [H])
    have hE : P.real E ≤ 1/100 := by
      have hE_enn : P E ≤ ENNReal.ofReal (1/100) := by
        refine href.trans (ENNReal.ofReal_le_ofReal ?_)
        have hexp : -(1/50 : ℝ)^2 / (2 * (H:ℝ)) = -20 := by norm_num [H]
        rw [hexp]
        exact step_reflection_bound
      change (P E).toReal ≤ 1/100
      rw [← ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/100)]
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by simp)).2 hE_enn
    exact hmono.trans hE
  have hgood_eq : {ω | |Z H ω - c| ≤ 1/80 ∧ ω ∈ ratSupLt Z H (1/50)} = A ∩ Bᶜ := by
    ext ω; simp [A, B, ratSupLt_eq_compl_ratSupGe]
  rw [hgood_eq]
  have hdiff : P.real (A ∩ Bᶜ) = P.real A - P.real (A ∩ B) := by
    have hset : A ∩ Bᶜ = A \ (A ∩ B) := by
      ext ω; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto
    rw [hset, measureReal_sdiff (Set.inter_subset_left) (hA.inter hB) (measure_ne_top _ _)]
  have hinter_le : P.real (A ∩ B) ≤ P.real B :=
    measureReal_mono Set.inter_subset_right (measure_ne_top _ _)
  linarith


-- Grid and step events
private noncomputable def Hgrid : ℝ≥0 := 1/100000
private noncomputable def Nsteps : ℕ := 400000
private noncomputable def gridTime (j : ℕ) : ℝ≥0 := (j : ℝ≥0) * Hgrid

private lemma gridTime_succ (j : ℕ) : gridTime (j+1) = gridTime j + Hgrid := by
  simp [gridTime, Nat.cast_add, add_mul]

private lemma gridTime_Nsteps : gridTime Nsteps = 4 := by
  norm_num [gridTime, Nsteps, Hgrid]

private lemma gridTime_mono {i j : ℕ} (hij : i ≤ j) : gridTime i ≤ gridTime j := by
  simp only [gridTime]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) zero_le

private noncomputable def stepAt {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) : Set Ω :=
  {ω | |X (u + Hgrid) ω - poly ((u + Hgrid : ℝ≥0) : ℝ)| ≤ 1/80 ∧
       ω ∈ ratSupLt (fun t ω => X (u + t) ω - X u ω) Hgrid (1/50)}

private lemma measurableSet_stepAt {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (u : ℝ≥0) :
    MeasurableSet (stepAt X u) := by
  have h1 : MeasurableSet {ω : Ω | |X (u + Hgrid) ω - poly ((u + Hgrid : ℝ≥0) : ℝ)| ≤ 1/80} := by
    refine measurableSet_le ?_ measurable_const
    exact continuous_abs.measurable.comp ((hX _).sub measurable_const)
  have hY : ∀ t, Measurable (fun ω => X (u + t) ω - X u ω) :=
    fun t => (hX _).sub (hX _)
  exact h1.inter (measurableSet_ratSupLt Hgrid (1/50) (fun t _ => hY t))

private lemma measurable_at_comap {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} (s t : ℝ≥0) (ht : t ≤ s) :
    Measurable[MeasurableSpace.comap (fun ω (u : Set.Iic s) => X (u : ℝ≥0) ω) inferInstance]
      (fun ω => X t ω) := by
  let F : Ω → (Set.Iic s → ℝ) := fun ω u => X (u : ℝ≥0) ω
  exact (measurable_pi_apply (⟨t, ht⟩ : Set.Iic s)).comp (comap_measurable F)

private lemma measurableSet_ratSupLt_comap {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} (s : ℝ≥0)
    (Z : ℝ≥0 → Ω → ℝ) (H : ℝ≥0) (b : ℝ)
    (hZ : ∀ t : ℝ≥0, t ≤ H → Measurable[MeasurableSpace.comap (fun ω (u : Set.Iic s) => X (u : ℝ≥0) ω) inferInstance] (Z t)) :
    MeasurableSet[MeasurableSpace.comap (fun ω (u : Set.Iic s) => X (u : ℝ≥0) ω) inferInstance]
      (ratSupLt Z H b) :=
  measurableSet_ratSupLt_m (MeasurableSpace.comap (fun ω (u : Set.Iic s) => X (u : ℝ≥0) ω) inferInstance) H b hZ

private lemma measurableSet_stepAt_comap {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} (s : ℝ≥0)
    (u : ℝ≥0) (hu : u + Hgrid ≤ s) :
    MeasurableSet[MeasurableSpace.comap (fun ω (t : Set.Iic s) => X (t : ℝ≥0) ω) inferInstance]
      (stepAt X u) := by
  let m : MeasurableSpace Ω := MeasurableSpace.comap (fun ω (t : Set.Iic s) => X (t : ℝ≥0) ω) inferInstance
  have hmeas_at : ∀ (t : ℝ≥0), t ≤ s → Measurable[m] (X t) :=
    fun t ht => measurable_at_comap s t ht
  have h1 : MeasurableSet[m] {ω : Ω | |X (u + Hgrid) ω - poly ((u + Hgrid : ℝ≥0) : ℝ)| ≤ 1/80} := by
    refine measurableSet_le (mδ := m) ?_ measurable_const
    exact continuous_abs.measurable.comp ((hmeas_at _ hu).sub measurable_const)
  let Z : ℝ≥0 → Ω → ℝ := fun t ω => X (u + t) ω - X u ω
  have hu_le : u ≤ s := le_trans (le_add_right le_rfl) hu
  have hZ : ∀ t : ℝ≥0, t ≤ Hgrid → Measurable[m] (Z t) := by
    intro t ht
    have hut : u + t ≤ s := by
      have : u + t ≤ u + Hgrid := by gcongr
      exact this.trans hu
    exact (hmeas_at _ hut).sub (hmeas_at _ hu_le)
  have h2 : MeasurableSet[m] (ratSupLt Z Hgrid (1/50)) :=
    measurableSet_ratSupLt_m m Hgrid (1/50) hZ
  exact h1.inter h2

private noncomputable def stepEvent {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (j : ℕ) : Set Ω :=
  stepAt X (gridTime j)

private noncomputable def goodGrid {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (m : ℕ) : Set Ω :=
  {ω | ∀ j < m, ω ∈ stepEvent X j}

private lemma measurableSet_goodGrid_comap {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → ℝ} (m : ℕ) :
    MeasurableSet[MeasurableSpace.comap (fun ω (t : Set.Iic (gridTime m)) => X (t : ℝ≥0) ω) inferInstance]
      (goodGrid X m) := by
  have hset : goodGrid X m = ⋂ j : Fin m, stepAt X (gridTime j.1) := by
    ext ω
    simp only [goodGrid, stepEvent, mem_ofPred_eq, mem_iInter]
    constructor
    · intro h j; exact h j.1 j.2
    · intro h j hj; exact h ⟨j, hj⟩
  rw [hset]
  refine MeasurableSet.iInter fun j => ?_
  apply measurableSet_stepAt_comap (gridTime m)
  rw [← gridTime_succ]
  apply gridTime_mono
  exact Nat.succ_le_of_lt j.2


private noncomputable def evalNN (f : ℝ≥0 → ℝ) (x : ℝ) : ℝ :=
  if h : 0 ≤ x then f ⟨x, h⟩ else 0

private lemma measurable_evalNN (x : ℝ) :
    Measurable (fun f : ℝ≥0 → ℝ => evalNN f x) := by
  by_cases hx : 0 ≤ x
  · have hEq : (fun f : ℝ≥0 → ℝ => evalNN f x) = fun f => f ⟨x, hx⟩ := by funext f; simp [evalNN, hx]
    rw [hEq]; exact measurable_pi_apply _
  · have hEq : (fun f : ℝ≥0 → ℝ => evalNN f x) = fun _ => 0 := by funext f; simp [evalNN, hx]
    rw [hEq]; exact measurable_const

private lemma continuous_abs_le_of_rat {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {H : ℝ≥0} (hH : 0 < H) {b : ℝ}
    (h : ∀ q : ℚ, (0:ℝ) ≤ (q:ℝ) → (q:ℝ) ≤ (H:ℝ) → |evalNN f (q:ℝ)| ≤ b) :
    ∀ s : ℝ≥0, s ≤ H → |f s| ≤ b := by
  intro s hs
  by_contra hnot
  have hgt : b < |f s| := lt_of_not_ge hnot
  have hcont : ContinuousAt (fun u : ℝ≥0 => |f u|) s :=
    (continuous_abs.comp hf).continuousAt
  obtain ⟨ε, hεpos, hε⟩ := Metric.continuousAt_iff.1 hcont (|f s| - b) (by linarith)
  have hHpos : (0:ℝ) < (H:ℝ) := by exact_mod_cast hH
  have hs0 : (0:ℝ) ≤ (s:ℝ) := s.coe_nonneg
  have hsH : (s:ℝ) ≤ (H:ℝ) := by exact_mod_cast hs
  have hmax_lt_min : max (0:ℝ) ((s:ℝ) - ε/2) < min (H:ℝ) ((s:ℝ) + ε/2) := by
    apply lt_min
    · apply max_lt
      · linarith
      · linarith
    · have h1 : max (0:ℝ) ((s:ℝ) - ε/2) < (s:ℝ) + ε/2 := by
        apply max_lt <;> linarith
      exact h1.trans_le (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hmax_lt_min
  have hq0 : (0:ℝ) ≤ (q:ℝ) := (le_max_left _ _).trans hq1.le
  have hqH : (q:ℝ) ≤ (H:ℝ) := hq2.le.trans (min_le_left _ _)
  let u : ℝ≥0 := ⟨(q:ℝ), hq0⟩
  have hdist : dist u s < ε := by
    rw [NNReal.dist_eq]
    have huval : ((u:ℝ)) = (q:ℝ) := rfl
    rw [huval]
    have : |(q:ℝ) - (s:ℝ)| < ε/2 := by
      rw [abs_lt]
      constructor <;> linarith [hq1, hq2, min_le_right (H:ℝ) ((s:ℝ) + ε/2), le_max_right (0:ℝ) ((s:ℝ) - ε/2)]
    linarith
  have hclose := hε (x := u) hdist
  have hval : |f u| > b := by
    rw [Real.dist_eq] at hclose
    have habs := abs_lt.mp hclose
    linarith
  have hle := h q hq0 hqH
  have hevalu : evalNN f (q:ℝ) = f u := by simp [evalNN, hq0, u]
  rw [hevalu] at hle
  linarith

private noncomputable def tubeSet : Set (ℝ≥0 → ℝ) :=
  {f | ∀ q : ℚ, (0:ℝ) ≤ (q:ℝ) → (q:ℝ) ≤ 4 → |evalNN f (q:ℝ) - poly (q:ℝ)| ≤ 1/20}

private lemma measurableSet_tubeSet : MeasurableSet tubeSet := by
  have hset : tubeSet = ⋂ q : ℚ, {f : ℝ≥0 → ℝ | (0:ℝ) ≤ (q:ℝ) → (q:ℝ) ≤ 4 →
      |evalNN f (q:ℝ) - poly (q:ℝ)| ≤ 1/20} := by ext; simp [tubeSet]
  rw [hset]
  refine MeasurableSet.iInter fun q => ?_
  by_cases hq0 : (0:ℝ) ≤ (q:ℝ)
  · by_cases hq4 : (q:ℝ) ≤ 4
    · simp only [hq0, hq4, true_implies]
      exact measurableSet_le (continuous_abs.measurable.comp ((measurable_evalNN _).sub measurable_const)) measurable_const
    · simp [hq4]
  · simp [hq0]

private lemma tubeSet_iff_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) :
    f ∈ tubeSet ↔ ∀ v : ℝ≥0, (v:ℝ) ≤ 4 → |f v - poly (v:ℝ)| ≤ 1/20 := by
  constructor
  · intro hf_tube
    have hg : Continuous (fun u : ℝ≥0 => f u - poly (u:ℝ)) :=
      hf.sub (poly_continuous.comp continuous_subtype_val)
    have hrat : ∀ q : ℚ, (0:ℝ) ≤ (q:ℝ) → (q:ℝ) ≤ (4:ℝ) →
        |evalNN (fun u : ℝ≥0 => f u - poly (u:ℝ)) (q:ℝ)| ≤ 1/20 := by
      intro q hq0 hq4
      have hmem := hf_tube q hq0 hq4
      have hev : evalNN (fun u : ℝ≥0 => f u - poly (u:ℝ)) (q:ℝ) =
          evalNN f (q:ℝ) - poly (q:ℝ) := by
        simp only [evalNN]
        rw [dite_eq_left hq0, dite_eq_left hq0]
        rfl
      rw [hev]
      exact hmem
    have hall := continuous_abs_le_of_rat hg (H := 4) (by norm_num) hrat
    intro v hv
    exact hall v hv
  · intro hf_all q hq0 hq4
    let v : ℝ≥0 := ⟨(q:ℝ), hq0⟩
    have hv : ((v:ℝ) ≤ (4:ℝ)) := by show (q:ℝ) ≤ (4:ℝ); exact hq4
    have hle := hf_all v hv
    have hev : evalNN f (q:ℝ) = f v := by simp [evalNN, hq0, v]
    rw [hev]
    exact hle

private noncomputable def stepCond (u : ℝ≥0) : Set ((Set.Iic u → ℝ) × (ℝ≥0 → ℝ)) :=
  {pg | |pg.1 ⟨u, by simp⟩ + pg.2 Hgrid - poly ((u + Hgrid : ℝ≥0) : ℝ)| ≤ 1/80 ∧
         ∀ q : ℚ, (0:ℝ) ≤ (q:ℝ) → (q:ℝ) ≤ (Hgrid:ℝ) → |evalNN pg.2 (q:ℝ)| < 1/50}

private lemma measurableSet_stepCond (u : ℝ≥0) : MeasurableSet (stepCond u) := by
  have h1 : MeasurableSet {pg : (Set.Iic u → ℝ) × (ℝ≥0 → ℝ) |
      |pg.1 ⟨u, by simp⟩ + pg.2 Hgrid - poly ((u + Hgrid : ℝ≥0) : ℝ)| ≤ 1/80} := by
    have hpu : Measurable (fun pg : (Set.Iic u → ℝ) × (ℝ≥0 → ℝ) => pg.1 ⟨u, by simp⟩) :=
      (measurable_pi_apply (⟨u, by simp⟩ : Set.Iic u)).comp measurable_fst
    have hgh : Measurable (fun pg : (Set.Iic u → ℝ) × (ℝ≥0 → ℝ) => pg.2 Hgrid) :=
      (measurable_pi_apply Hgrid).comp measurable_snd
    refine measurableSet_le ?_ measurable_const
    exact continuous_abs.measurable.comp ((hpu.add hgh).sub measurable_const)
  have h2 : MeasurableSet {pg : (Set.Iic u → ℝ) × (ℝ≥0 → ℝ) |
      ∀ q : ℚ, (0:ℝ) ≤ (q:ℝ) → (q:ℝ) ≤ (Hgrid:ℝ) → |evalNN pg.2 (q:ℝ)| < 1/50} := by
    have hset : {pg : (Set.Iic u → ℝ) × (ℝ≥0 → ℝ) |
        ∀ q : ℚ, (0:ℝ) ≤ (q:ℝ) → (q:ℝ) ≤ (Hgrid:ℝ) → |evalNN pg.2 (q:ℝ)| < 1/50} =
        ⋂ q : ℚ, {pg : (Set.Iic u → ℝ) × (ℝ≥0 → ℝ) |
          (0:ℝ) ≤ (q:ℝ) → (q:ℝ) ≤ (Hgrid:ℝ) → |evalNN pg.2 (q:ℝ)| < 1/50} := by ext; simp
    rw [hset]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hq0 : (0:ℝ) ≤ (q:ℝ)
    · by_cases hqH : (q:ℝ) ≤ (Hgrid:ℝ)
      · simp only [hq0, hqH, true_implies]
        have hmeas : Measurable (fun pg : (Set.Iic u → ℝ) × (ℝ≥0 → ℝ) =>
            |evalNN pg.2 (q:ℝ)|) :=
          continuous_abs.measurable.comp ((measurable_evalNN (q:ℝ)).comp measurable_snd)
        exact measurableSet_lt hmeas measurable_const
      · simp [hq0, hqH]
    · simp [hq0]
  have hset : stepCond u = {pg : (Set.Iic u → ℝ) × (ℝ≥0 → ℝ) |
      |pg.1 ⟨u, by simp⟩ + pg.2 Hgrid - poly ((u + Hgrid : ℝ≥0) : ℝ)| ≤ 1/80} ∩
      {pg : (Set.Iic u → ℝ) × (ℝ≥0 → ℝ) |
        ∀ q : ℚ, (0:ℝ) ≤ (q:ℝ) → (q:ℝ) ≤ (Hgrid:ℝ) → |evalNN pg.2 (q:ℝ)| < 1/50} := by
    ext; simp [stepCond]
  rw [hset]
  exact h1.inter h2

private lemma evalAtZ_of_nonneg {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    evalAtZ Z x = Z ⟨x, hx⟩ := by
  funext ω; simp [evalAtZ, hx]

private lemma evalNN_of_nonneg {f : ℝ≥0 → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    evalNN f x = f ⟨x, hx⟩ := by
  simp [evalNN, hx]

private lemma stepAt_eq_preimage {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (u : ℝ≥0) :
    stepAt X u = (fun ω => (fun (t : Set.Iic u) => X (t : ℝ≥0) ω,
      fun (t : ℝ≥0) => X (u + t) ω - X u ω)) ⁻¹' stepCond u := by
  ext ω
  simp only [stepAt, stepCond, mem_ofPred_eq, mem_preimage, ratSupLt]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hs : X u ω + (X (u + Hgrid) ω - X u ω) = X (u + Hgrid) ω := by ring
      simpa [hs] using h1
    · intro q hq0 hqH
      have hq := h2 q hq0 hqH
      have heq1 : evalNN (fun t => X (u + t) ω - X u ω) (q:ℝ) =
          evalAtZ (fun t ω => X (u + t) ω - X u ω) (q:ℝ) ω := by
        rw [evalNN_of_nonneg hq0, evalAtZ_of_nonneg hq0]
      rw [heq1]
      exact hq
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have hs : X u ω + (X (u + Hgrid) ω - X u ω) = X (u + Hgrid) ω := by ring
      simpa [hs] using h1
    · intro q hq0 hqH
      have hq := h2 q hq0 hqH
      have heq1 : evalNN (fun t => X (u + t) ω - X u ω) (q:ℝ) =
          evalAtZ (fun t ω => X (u + t) ω - X u ω) (q:ℝ) ω := by
        rw [evalNN_of_nonneg hq0, evalAtZ_of_nonneg hq0]
      rw [← heq1]
      exact hq


private lemma prod_measureReal_ge_of_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) {S : Set (α × β)} (hS : MeasurableSet S)
    {q : ℝ} (hq : 0 ≤ q)
    (hsec : ∀ p ∈ A, ENNReal.ofReal q ≤ ν (Prod.mk p ⁻¹' S)) :
    (μ.prod ν).real (S ∩ (A ×ˢ Set.univ)) ≥ q * μ.real A := by
  classical
  have hT : MeasurableSet (S ∩ (A ×ˢ (Set.univ : Set β))) :=
    hS.inter (hA.prod MeasurableSet.univ)
  have h_enn : (μ.prod ν) (S ∩ (A ×ˢ Set.univ)) ≥ ENNReal.ofReal q * μ A := by
    rw [Measure.prod_apply hT]
    have hmono : ∀ p : α,
        (if p ∈ A then ENNReal.ofReal q else 0) ≤ ν (Prod.mk p ⁻¹' (S ∩ (A ×ˢ Set.univ))) := by
      intro p
      by_cases hp : p ∈ A
      · simp [hp]
        exact hsec p hp
      · simp [hp]
    calc ∫⁻ p, ν (Prod.mk p ⁻¹' (S ∩ (A ×ˢ Set.univ))) ∂μ
        ≥ ∫⁻ p, (if p ∈ A then ENNReal.ofReal q else 0) ∂μ := lintegral_mono hmono
      _ = ENNReal.ofReal q * μ A := by
          have hfun : (fun p => if p ∈ A then ENNReal.ofReal q else 0) =
              A.indicator (fun _ => ENNReal.ofReal q) := by
            funext p; by_cases hp : p ∈ A <;> simp [hp]
          rw [hfun, lintegral_indicator_const hA]
  have hfin1 : (μ.prod ν) (S ∩ (A ×ˢ Set.univ)) ≠ ⊤ := measure_ne_top _ _
  have hfin2 : ENNReal.ofReal q * μ A ≠ ⊤ := by finiteness
  have hreal : ((μ.prod ν) (S ∩ (A ×ˢ Set.univ))).toReal ≥ (ENNReal.ofReal q * μ A).toReal :=
    ENNReal.toReal_mono hfin1 h_enn
  have hreal' : (μ.prod ν).real (S ∩ (A ×ˢ Set.univ)) ≥ q * μ.real A := by
    calc (μ.prod ν).real (S ∩ (A ×ˢ Set.univ))
        = ((μ.prod ν) (S ∩ (A ×ˢ Set.univ))).toReal := rfl
      _ ≥ (ENNReal.ofReal q * μ A).toReal := hreal
      _ = q * (μ A).toReal := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq]
      _ = q * μ.real A := rfl
  exact hreal'


private lemma cond_step_ge_quarter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    (hXm : ∀ t, Measurable (X t)) (u : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω (t : Set.Iic u) => X (t : ℝ≥0) ω) inferInstance] A)
    (hAerr : ∀ ω ∈ A, |X u ω - poly (u:ℝ)| ≤ 1/80) :
    P.real (A ∩ stepAt X u) ≥ (1/4) * P.real A := by
  classical
  let Fpast : Ω → (Set.Iic u → ℝ) := fun ω t => X (t : ℝ≥0) ω
  let Ffut : Ω → (ℝ≥0 → ℝ) := fun ω t => X (u + t) ω - X u ω
  have hFpast : Measurable Fpast := measurable_pi_iff.2 fun t => hXm _
  have hFfut : Measurable Ffut := measurable_pi_iff.2 fun t => (hXm _).sub (hXm _)
  have hA_comap : MeasurableSet[MeasurableSpace.comap Fpast inferInstance] A := by
    simpa [Fpast] using hA
  obtain ⟨A', hA'meas, hA'eq⟩ := MeasurableSpace.measurableSet_comap.1 hA_comap
  let A'' : Set (Set.Iic u → ℝ) := A' ∩ {p | |p ⟨u, by simp⟩ - poly (u:ℝ)| ≤ 1/80}
  have hA''meas : MeasurableSet A'' := by
    refine hA'meas.inter ?_
    have hpu : Measurable (fun p : Set.Iic u → ℝ => p ⟨u, by simp⟩) := measurable_pi_apply _
    exact measurableSet_le (continuous_abs.measurable.comp (hpu.sub measurable_const)) measurable_const
  have hA_pre : A = Fpast ⁻¹' A'' := by
    ext ω
    constructor
    · intro hω
      have hω' : Fpast ω ∈ A' := by
        have : ω ∈ Fpast ⁻¹' A' := hA'eq.symm ▸ hω
        exact this
      refine ⟨hω', ?_⟩
      have := hAerr ω hω
      simpa [Fpast] using this
    · intro hω
      have hω' : ω ∈ Fpast ⁻¹' A' := hω.1
      rwa [hA'eq] at hω' 
  have hA_real : (P.map Fpast).real A'' = P.real A := by
    rw [hA_pre, map_measureReal_apply hFpast hA''meas]
  have hIndep : Fpast ⟂ᵢ[P] Ffut := by
    have h := hX.toIsPreBrownianReal.indepFun_shift u
    simpa [Fpast, Ffut] using h.symm
  have hprod : P.map (fun ω => (Fpast ω, Ffut ω)) = (P.map Fpast).prod (P.map Ffut) :=
    hIndep.map_prod_eq_prod_map_map hFpast.aemeasurable hFfut.aemeasurable
  let T : Set ((Set.Iic u → ℝ) × (ℝ≥0 → ℝ)) := stepCond u ∩ (A'' ×ˢ Set.univ)
  have hTmeas : MeasurableSet T :=
    (measurableSet_stepCond u).inter (hA''meas.prod MeasurableSet.univ)
  have hstep_pre : A ∩ stepAt X u = (fun ω => (Fpast ω, Ffut ω)) ⁻¹' T := by
    rw [hA_pre, stepAt_eq_preimage]
    ext ω
    simp [Fpast, Ffut, T, and_comm]
  have hprob : P.real (A ∩ stepAt X u) = ((P.map Fpast).prod (P.map Ffut)).real T := by
    rw [hstep_pre, ← hprod]
    exact (map_measureReal_apply (hFpast.prodMk hFfut) hTmeas).symm
  have hsec : ∀ p ∈ A'', ENNReal.ofReal (1/4) ≤ (P.map Ffut) (Prod.mk p ⁻¹' stepCond u) := by
    intro p hp
    let Bp : Set (ℝ≥0 → ℝ) := {g | (p, g) ∈ stepCond u}
    have hBp_meas : MeasurableSet Bp :=
      (measurableSet_stepCond u).preimage (measurable_const.prodMk measurable_id)
    have hBp_pre : Prod.mk p ⁻¹' stepCond u = Bp := rfl
    rw [hBp_pre]
    let Y : ℝ≥0 → Ω → ℝ := fun t ω => X (u + t) ω - X u ω
    have hY : IsBrownianReal Y P := by
      have h := hX.shift u
      simpa [Y] using h
    have hYm : ∀ t, Measurable (Y t) := fun t => (hXm _).sub (hXm _)
    let c : ℝ := poly ((u + Hgrid : ℝ≥0) : ℝ) - p ⟨u, by simp⟩
    have hc : |c| ≤ (1/80 : ℝ) + (1/100000 : ℝ) := by
      have hp_err : |p ⟨u, by simp⟩ - poly (u:ℝ)| ≤ 1/80 := hp.2
      have hlip : |poly ((u + Hgrid : ℝ≥0) : ℝ) - poly (u:ℝ)| ≤ (Hgrid : ℝ) := by
        have h := abs_poly_sub_le (u:ℝ) ((u + Hgrid : ℝ≥0) : ℝ)
        have hdiff : ((u + Hgrid : ℝ≥0) : ℝ) - (u:ℝ) = (Hgrid:ℝ) := by simp
        rw [hdiff, abs_of_nonneg Hgrid.coe_nonneg] at h
        exact h
      have hc_eq : c = (poly ((u + Hgrid : ℝ≥0) : ℝ) - poly (u:ℝ)) -
          (p ⟨u, by simp⟩ - poly (u:ℝ)) := by ring
      rw [hc_eq]
      have htri : |(poly ((u + Hgrid : ℝ≥0) : ℝ) - poly (u:ℝ)) - (p ⟨u, by simp⟩ - poly (u:ℝ))| ≤
          |poly ((u + Hgrid : ℝ≥0) : ℝ) - poly (u:ℝ)| + |p ⟨u, by simp⟩ - poly (u:ℝ)| := abs_sub _ _
      have hHgrid : (Hgrid : ℝ) = 1/100000 := by norm_num [Hgrid]
      linarith
    have hstep := step_prob_ge_quarter hY hYm hc
    have hHgrid : Hgrid = (1/100000 : ℝ≥0) := rfl
    have hset_eq : Ffut ⁻¹' Bp = {ω | |Y (1/100000 : ℝ≥0) ω - c| ≤ 1/80 ∧
        ω ∈ ratSupLt Y (1/100000 : ℝ≥0) (1/50)} := by
      rw [← hHgrid]
      ext ω
      simp only [Bp, stepCond, mem_ofPred_eq, mem_preimage, ratSupLt, Y, Ffut, c]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · have hs : p ⟨u, by simp⟩ + (X (u + Hgrid) ω - X u ω) - poly ((u + Hgrid : ℝ≥0) : ℝ) =
              (X (u + Hgrid) ω - X u ω) - (poly ((u + Hgrid : ℝ≥0) : ℝ) - p ⟨u, by simp⟩) := by ring
          rw [hs] at h1
          exact h1
        · intro q hq0 hqH
          have hq := h2 q hq0 hqH
          rw [evalNN_of_nonneg hq0] at hq
          rw [evalAtZ_of_nonneg hq0]
          simpa [Y, Ffut] using hq
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · have hs : p ⟨u, by simp⟩ + (X (u + Hgrid) ω - X u ω) - poly ((u + Hgrid : ℝ≥0) : ℝ) =
              (X (u + Hgrid) ω - X u ω) - (poly ((u + Hgrid : ℝ≥0) : ℝ) - p ⟨u, by simp⟩) := by ring
          rw [← hs] at h1
          exact h1
        · intro q hq0 hqH
          have hq := h2 q hq0 hqH
          rw [evalAtZ_of_nonneg hq0] at hq
          rw [evalNN_of_nonneg hq0]
          simpa [Y, Ffut] using hq
    have hν_real : (P.map Ffut).real Bp ≥ 1/4 := by
      rw [map_measureReal_apply hFfut hBp_meas]
      rw [hset_eq]
      exact hstep
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map Ffut) Bp)]
    exact ENNReal.ofReal_le_ofReal hν_real
  have hprod_ge : ((P.map Fpast).prod (P.map Ffut)).real T ≥ (1/4) * (P.map Fpast).real A'' :=
    prod_measureReal_ge_of_sections hA''meas (measurableSet_stepCond u) (by norm_num) hsec
  rw [hprob, ← hA_real]
  exact hprod_ge


private lemma goodGrid_step {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (m : ℕ) :
    goodGrid X (m+1) = goodGrid X m ∩ stepEvent X m := by
  ext ω
  simp only [goodGrid, mem_ofPred_eq, mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h m (Nat.lt_succ_self m)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact h1 j hlt
    · exact h2

private lemma goodGrid_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P)
    (hXm : ∀ t, Measurable (X t)) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    ∀ m : ℕ, P.real (goodGrid X m) ≥ (1/4) ^ m := by
  have hstep : ∀ m ≥ 1, P.real (goodGrid X (m+1)) ≥ (1/4) * P.real (goodGrid X m) := by
    intro m hm
    have hA : MeasurableSet[MeasurableSpace.comap
        (fun ω (t : Set.Iic (gridTime m)) => X (t : ℝ≥0) ω) inferInstance] (goodGrid X m) :=
      measurableSet_goodGrid_comap m
    have hAerr : ∀ ω ∈ goodGrid X m, |X (gridTime m) ω - poly (gridTime m : ℝ)| ≤ 1/80 := by
      intro ω hω
      have hmem : ω ∈ stepEvent X (m-1) := hω (m-1) (by omega)
      have hgrid : gridTime (m-1) + Hgrid = gridTime m := by
        have h := gridTime_succ (m-1)
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
        simpa [hm1] using h.symm
      have h1 := hmem.1
      change |X (gridTime (m-1) + Hgrid) ω - poly ((gridTime (m-1) + Hgrid : ℝ≥0) : ℝ)| ≤ 1/80 at h1
      rw [hgrid] at h1
      exact h1
    have hcond := cond_step_ge_quarter hX hXm (gridTime m) hA hAerr
    rw [goodGrid_step]
    exact hcond
  have hbase1 : P.real (goodGrid X 1) ≥ (1/4) ^ 1 := by
    let F0 : Ω → (Set.Iic (gridTime 0) → ℝ) := fun ω t => X (t : ℝ≥0) ω
    let A0 : Set Ω := {ω | X (gridTime 0) ω = 0}
    have hA0 : MeasurableSet[MeasurableSpace.comap F0 inferInstance] A0 := by
      have hmeas : Measurable[MeasurableSpace.comap F0 inferInstance] (fun ω => X (gridTime 0) ω) :=
        measurable_at_comap (gridTime 0) (gridTime 0) le_rfl
      have hpre : (fun ω => X (gridTime 0) ω) ⁻¹' ({0} : Set ℝ) = A0 := by
        ext ω; simp [A0]
      rw [← hpre]
      exact hmeas (measurableSet_singleton (0:ℝ))
    have hA0err : ∀ ω ∈ A0, |X (gridTime 0) ω - poly (gridTime 0 : ℝ)| ≤ 1/80 := by
      intro ω hω
      have hg0 : gridTime 0 = 0 := by simp [gridTime]
      have hX0ω : X (gridTime 0) ω = 0 := hω
      have hpoly0 : poly (gridTime 0 : ℝ) = 0 := by rw [hg0]; exact poly_zero
      rw [hX0ω, hpoly0]
      norm_num
    have hcond := cond_step_ge_quarter hX hXm (gridTime 0) hA0 hA0err
    have hA0_ae : ∀ᵐ ω ∂P, ω ∈ A0 := by
      filter_upwards [hX0] with ω hω
      simp [A0, gridTime, hω]
    have hA0_real : P.real A0 = 1 := by
      have hEq : A0 =ᵐ[P] Set.univ := by
        filter_upwards [hA0_ae] with ω hω
        simp [hω]
      rw [measureReal_congr hEq]
      simp [Measure.real]
    have hgood_ae : goodGrid X 1 =ᵐ[P] (A0 ∩ stepAt X (gridTime 0)) := by
      filter_upwards [hA0_ae] with ω hω
      simp [goodGrid, stepEvent, hω]
    have hreal_eq : P.real (goodGrid X 1) = P.real (A0 ∩ stepAt X (gridTime 0)) :=
      measureReal_congr hgood_ae
    rw [hreal_eq]
    have hc := hcond
    rw [hA0_real] at hc
    norm_num at hc ⊢
    exact hc
  have hsucc : ∀ m : ℕ, P.real (goodGrid X (m+1)) ≥ (1/4) ^ (m+1) := by
    intro m
    induction m with
    | zero => simpa using hbase1
    | succ m ih =>
      have hms : 1 ≤ m + 1 := by omega
      have hstepm := hstep (m+1) hms
      have hp : (1/4 : ℝ) ^ (m+1+1) = (1/4) * (1/4) ^ (m+1) := by ring
      rw [hp]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1/4)).trans hstepm
  intro m
  cases m with
  | zero =>
    have : goodGrid X 0 = Set.univ := by ext ω; simp [goodGrid]
    rw [this]
    simp [Measure.real]
  | succ m => simpa using hsucc m


private lemma goodGrid_step_sup {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hXcont : ∀ ω, Continuous (X · ω)) {ω : Ω} (hω : ω ∈ goodGrid X Nsteps)
    {j : ℕ} (hj : j < Nsteps) :
    ∀ t : ℝ≥0, t ≤ Hgrid → |X (gridTime j + t) ω - X (gridTime j) ω| ≤ 1/50 := by
  let Z : ℝ≥0 → Ω → ℝ := fun t ω => X (gridTime j + t) ω - X (gridTime j) ω
  have hZmem : ω ∈ ratSupLt Z Hgrid (1/50) := (hω j hj).2
  let f : ℝ≥0 → ℝ := fun t => X (gridTime j + t) ω - X (gridTime j) ω
  have hf : Continuous f := by
    have h1 : Continuous (fun t : ℝ≥0 => X (gridTime j + t) ω) :=
      (hXcont ω).comp (continuous_const.add continuous_id)
    exact h1.sub continuous_const
  have hH : 0 < Hgrid := by norm_num [Hgrid]
  have hrat : ∀ q : ℚ, (0:ℝ) ≤ (q:ℝ) → (q:ℝ) ≤ (Hgrid:ℝ) → |evalNN f (q:ℝ)| ≤ 1/50 := by
    intro q hq0 hqH
    have hq := hZmem q hq0 hqH
    have heq : evalNN f (q:ℝ) = evalAtZ Z (q:ℝ) ω := by
      rw [evalNN_of_nonneg hq0, evalAtZ_of_nonneg hq0]
    rw [heq]
    exact le_of_lt hq
  exact continuous_abs_le_of_rat hf hH hrat

private lemma goodGrid_grid_error {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hX0 : ∀ ω, X 0 ω = 0) {ω : Ω} (hω : ω ∈ goodGrid X Nsteps)
    {k : ℕ} (hk : k ≤ Nsteps) :
    |X (gridTime k) ω - poly (gridTime k : ℝ)| ≤ 1/80 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hg0 : gridTime 0 = 0 := by simp [gridTime]
    rw [hg0, hX0 ω]
    change |(0:ℝ) - poly (0:ℝ)| ≤ 1/80
    rw [poly_zero]
    norm_num
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hmem : ω ∈ stepEvent X (k-1) := hω (k-1) (by omega)
    have h1 := hmem.1
    have hsucc := gridTime_succ (k-1)
    have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hgrid : gridTime (k-1) + Hgrid = gridTime k := by
      simpa [hk'] using hsucc.symm
    change |X (gridTime (k-1) + Hgrid) ω - poly ((gridTime (k-1) + Hgrid : ℝ≥0) : ℝ)| ≤ 1/80 at h1
    rwa [hgrid] at h1

private lemma goodGrid_point_bound {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hXcont : ∀ ω, Continuous (X · ω)) {ω : Ω} (hω : ω ∈ goodGrid X Nsteps)
    {j : ℕ} (hj : j < Nsteps) {t : ℝ≥0} (ht : t ≤ Hgrid)
    (hgerr : |X (gridTime j) ω - poly (gridTime j : ℝ)| ≤ 1/80) :
    |X (gridTime j + t) ω - poly ((gridTime j + t : ℝ≥0) : ℝ)| ≤ 1/20 := by
  have hsup := goodGrid_step_sup hXcont hω hj t ht
  have hpoly : |poly (gridTime j : ℝ) - poly ((gridTime j + t : ℝ≥0) : ℝ)| ≤ (Hgrid : ℝ) := by
    have h := abs_poly_sub_le ((gridTime j + t : ℝ≥0) : ℝ) (gridTime j : ℝ)
    have hdiff : (gridTime j : ℝ) - ((gridTime j + t : ℝ≥0) : ℝ) = -(t:ℝ) := by simp
    rw [hdiff, abs_neg, abs_of_nonneg t.coe_nonneg] at h
    exact h.trans (by exact_mod_cast ht)
  have htri1 : |X (gridTime j + t) ω - poly ((gridTime j + t : ℝ≥0) : ℝ)| ≤
      |X (gridTime j + t) ω - X (gridTime j) ω| +
      |X (gridTime j) ω - poly ((gridTime j + t : ℝ≥0) : ℝ)| := abs_sub_le _ _ _
  have htri2 : |X (gridTime j) ω - poly ((gridTime j + t : ℝ≥0) : ℝ)| ≤
      |X (gridTime j) ω - poly (gridTime j : ℝ)| +
      |poly (gridTime j : ℝ) - poly ((gridTime j + t : ℝ≥0) : ℝ)| := abs_sub_le _ _ _
  have hH : (Hgrid : ℝ) = 1/100000 := by norm_num [Hgrid]
  linarith

private lemma goodGrid_subset_tube {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    (hXcont : ∀ ω, Continuous (X · ω)) (hX0 : ∀ ω, X 0 ω = 0) :
    goodGrid X Nsteps ⊆ {ω | ∀ v : ℝ≥0, (v:ℝ) ≤ 4 → |X v ω - poly (v:ℝ)| ≤ 1/20} := by
  intro ω hω v hv
  have hNpos : 0 < Nsteps := by norm_num [Nsteps]
  have hHgrid_pos : (0:ℝ) < (Hgrid:ℝ) := by norm_num [Hgrid]
  have hNreal : (Nsteps:ℝ) * (Hgrid:ℝ) = 4 := by norm_num [Nsteps, Hgrid]
  rcases eq_or_lt_of_le hv with hv_eq | hv_lt
  · -- v = 4
    have hj : Nsteps - 1 < Nsteps := by omega
    have hgerr : |X (gridTime (Nsteps - 1)) ω - poly (gridTime (Nsteps - 1) : ℝ)| ≤ 1/80 :=
      goodGrid_grid_error hX0 hω (k := Nsteps - 1) (by omega)
    have hpoint := goodGrid_point_bound hXcont hω hj (t := Hgrid) le_rfl hgerr
    have hvval : gridTime (Nsteps - 1) + Hgrid = v := by
      have h1 : Nsteps - 1 + 1 = Nsteps := Nat.sub_add_cancel (by omega : 1 ≤ Nsteps)
      have h2 : gridTime (Nsteps - 1) + Hgrid = gridTime Nsteps := by
        simpa [h1] using (gridTime_succ (Nsteps - 1)).symm
      rw [h2, gridTime_Nsteps]
      exact_mod_cast hv_eq.symm
    simpa [hvval] using hpoint
  · -- v < 4
    let x : ℝ := (v:ℝ) / (Hgrid:ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hxN : x < (Nsteps:ℝ) := by
      have : (v:ℝ) < (Nsteps:ℝ) * (Hgrid:ℝ) := by linarith [hNreal, hv_lt]
      rw [div_lt_iff₀ hHgrid_pos]
      exact this
    let k : ℕ := Nat.floor x
    have hk_lt : k < Nsteps := (Nat.floor_lt hx0).2 hxN
    have hk_le : k ≤ Nsteps := Nat.le_of_lt hk_lt
    have hk_floor : (k:ℝ) ≤ x := Nat.floor_le hx0
    have hk_mul : (k:ℝ) * (Hgrid:ℝ) ≤ (v:ℝ) := by
      have := mul_le_mul_of_nonneg_right hk_floor (le_of_lt hHgrid_pos)
      simpa [x, div_mul_cancel₀ _ hHgrid_pos.ne'] using this
    have hkg_le : gridTime k ≤ v := by
      change (gridTime k : ℝ) ≤ (v : ℝ)
      simpa [gridTime] using hk_mul
    let t : ℝ≥0 := v - gridTime k
    have ht : t ≤ Hgrid := by
      change (t : ℝ) ≤ (Hgrid : ℝ)
      have hlt : x < (k:ℝ) + 1 := Nat.lt_floor_add_one x
      have hv_lt2 : (v:ℝ) < ((k:ℝ) + 1) * (Hgrid:ℝ) := by
        have := mul_lt_mul_of_pos_right hlt hHgrid_pos
        simpa [x, div_mul_cancel₀ _ hHgrid_pos.ne'] using this
      have ht_coe : (t : ℝ) = (v : ℝ) - (k:ℝ) * (Hgrid:ℝ) := by
        change ((v - gridTime k : ℝ≥0) : ℝ) = (v : ℝ) - (k:ℝ) * (Hgrid:ℝ)
        rw [NNReal.coe_sub hkg_le]
        simp [gridTime]
      rw [ht_coe]
      nlinarith [hv_lt2]
    have hgerr : |X (gridTime k) ω - poly (gridTime k : ℝ)| ≤ 1/80 :=
      goodGrid_grid_error hX0 hω hk_le
    have hpoint := goodGrid_point_bound hXcont hω hk_lt ht hgerr
    have hvval : gridTime k + t = v := by
      simp [t, add_tsub_cancel_of_le hkg_le]
    simpa [hvval] using hpoint


private noncomputable def scaledProcess {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (s a : ℝ≥0) :
    ℝ≥0 → Ω → ℝ :=
  fun v ω => (B (s + v * a ^ 2) ω - B s ω) / (a : ℝ)

private lemma scaledProcess_zero {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (s a : ℝ≥0) (ω : Ω) :
    scaledProcess B s a 0 ω = 0 := by
  simp [scaledProcess]

private lemma scaledProcess_measurable {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t)) (s a : ℝ≥0) (v : ℝ≥0) :
    Measurable (scaledProcess B s a v) := by
  change Measurable (fun ω => (B (s + v * a ^ 2) ω - B s ω) / (a : ℝ))
  exact ((hBm _).sub (hBm _)).div_const _

private lemma scaledProcess_continuous {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hBc : ∀ ω, Continuous (B · ω)) (s a : ℝ≥0) (ω : Ω) :
    Continuous (fun v : ℝ≥0 => scaledProcess B s a v ω) := by
  have h1 : Continuous (fun v : ℝ≥0 => B (s + v * a ^ 2) ω) :=
    (hBc ω).comp (continuous_const.add (continuous_id.mul continuous_const))
  exact (h1.sub continuous_const).div_const _

private lemma scaledProcess_isBrownian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (s a : ℝ≥0) (ha : a ≠ 0) :
    IsBrownianReal (scaledProcess B s a) P := by
  have hshift : IsBrownianReal (fun t ω => B (s + t) ω - B s ω) P := hB.shift s
  have hsmul := hshift.smul (c := a ^ 2) (by exact pow_ne_zero 2 ha)
  rw [show scaledProcess B s a = (fun t ω => (↑a)⁻¹ * (B (s + a ^ 2 * t) ω - B s ω)) by
    funext t ω
    simp [scaledProcess, div_eq_inv_mul, mul_comm t (a ^ 2)]]
  simpa [NNReal.sqrt_sq] using hsmul

private noncomputable def windowTube {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (s a : ℝ≥0) : Set Ω :=
  {ω | (fun v : ℝ≥0 => scaledProcess B s a v ω) ∈ tubeSet}

private lemma goodGrid_subset_windowTube {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (s a : ℝ≥0)
    (hBc : ∀ ω, Continuous (B · ω)) :
    goodGrid (scaledProcess B s a) Nsteps ⊆ windowTube B s a := by
  intro ω hω
  have hXcont : ∀ ω, Continuous (scaledProcess B s a · ω) :=
    fun ω => scaledProcess_continuous hBc s a ω
  have hX0 : ∀ ω, scaledProcess B s a 0 ω = 0 := fun ω => scaledProcess_zero B s a ω
  have hbound := goodGrid_subset_tube hXcont hX0 hω
  rw [windowTube, mem_ofPred_eq]
  rw [tubeSet_iff_continuous (hXcont ω)]
  exact hbound


private lemma windowTube_prob_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω))
    (s a : ℝ≥0) (ha : a ≠ 0) :
    P.real (windowTube B s a) ≥ (1/4) ^ Nsteps := by
  let X : ℝ≥0 → Ω → ℝ := scaledProcess B s a
  have hX : IsBrownianReal X P := scaledProcess_isBrownian hB s a ha
  have hXm : ∀ v : ℝ≥0, Measurable (X v) := fun v => scaledProcess_measurable hBm s a v
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 := Filter.Eventually.of_forall fun ω => scaledProcess_zero B s a ω
  have hgrid := goodGrid_lower_bound hX hXm hX0 Nsteps
  have hsub : goodGrid X Nsteps ⊆ windowTube B s a := goodGrid_subset_windowTube s a hBc
  exact hgrid.trans (measureReal_mono hsub (measure_ne_top _ _))


private noncomputable def scaleMap (a : ℝ≥0) : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ) :=
  fun g v => g (v * a ^ 2) / (a : ℝ)

private lemma measurable_scaleMap (a : ℝ≥0) : Measurable (scaleMap a) := by
  refine measurable_pi_iff.2 fun v => ?_
  exact ((measurable_pi_apply (v * a ^ 2)).div_const _)

private lemma measurableSet_scaleMap_tube (a : ℝ≥0) :
    MeasurableSet (scaleMap a ⁻¹' tubeSet) :=
  measurableSet_tubeSet.preimage (measurable_scaleMap a)

private lemma tubeSet_scaleMap_congr {a : ℝ≥0} {g₁ g₂ : ℝ≥0 → ℝ}
    (h : ∀ t : ℝ≥0, t ≤ 4 * a ^ 2 → g₁ t = g₂ t) :
    scaleMap a g₁ ∈ tubeSet ↔ scaleMap a g₂ ∈ tubeSet := by
  unfold tubeSet
  have hmain : ∀ (g₁ g₂ : ℝ≥0 → ℝ), (∀ t : ℝ≥0, t ≤ 4 * a ^ 2 → g₁ t = g₂ t) →
      ∀ q : ℚ, (0:ℝ) ≤ (q:ℝ) → (q:ℝ) ≤ 4 →
        |evalNN (scaleMap a g₁) (q:ℝ) - poly (q:ℝ)| ≤ 1/20 →
        |evalNN (scaleMap a g₂) (q:ℝ) - poly (q:ℝ)| ≤ 1/20 := by
    intro g₁ g₂ h q hq0 hq4 hh
    let v : ℝ≥0 := ⟨(q:ℝ), hq0⟩
    have hv4 : (v : ℝ) ≤ (4 : ℝ) := by dsimp [v]; exact hq4
    have hv4' : v ≤ 4 := by exact_mod_cast hv4
    have ht : v * a ^ 2 ≤ 4 * a ^ 2 := mul_le_mul_of_nonneg_right hv4' zero_le
    have h1 : evalNN (scaleMap a g₁) (q:ℝ) = scaleMap a g₁ v := by
      unfold evalNN
      rw [dite_eq_left hq0]
    have h2 : evalNN (scaleMap a g₂) (q:ℝ) = scaleMap a g₂ v := by
      unfold evalNN
      rw [dite_eq_left hq0]
    have hsc : scaleMap a g₁ v = scaleMap a g₂ v := by
      simp only [scaleMap]
      rw [h _ ht]
    rw [h1, hsc] at hh
    rw [h2]
    exact hh
  constructor
  · intro hh q hq0 hq4
    exact hmain g₁ g₂ h q hq0 hq4 (hh q hq0 hq4)
  · intro hh q hq0 hq4
    have hsymm : ∀ t : ℝ≥0, t ≤ 4 * a ^ 2 → g₂ t = g₁ t := fun t ht => (h t ht).symm
    exact hmain g₂ g₁ hsymm q hq0 hq4 (hh q hq0 hq4)

private lemma windowTube_measurable_comap {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (s t a : ℝ≥0) (hsub : s + 4 * a ^ 2 ≤ t) :
    MeasurableSet[MeasurableSpace.comap (fun ω (u : Set.Iic t) => B (u : ℝ≥0) ω) inferInstance]
      (windowTube B s a) := by
  let Ffut : Ω → (ℝ≥0 → ℝ) := fun ω u => B (s + u) ω - B s ω
  let Ftrunc : Ω → (ℝ≥0 → ℝ) := fun ω u => if u ≤ 4 * a ^ 2 then Ffut ω u else 0
  let m : MeasurableSpace Ω :=
    MeasurableSpace.comap (fun ω (u : Set.Iic t) => B (u : ℝ≥0) ω) inferInstance
  change MeasurableSet[m] (windowTube B s a)
  have hFtrunc : Measurable[m] Ftrunc := by
    rw [@measurable_pi_iff Ω ℝ≥0 (fun _ => ℝ) m (fun _ => inferInstance) Ftrunc]
    intro u
    by_cases hu : u ≤ 4 * a ^ 2
    · have hut : s + u ≤ t := by
        have h1 : s + u ≤ s + 4 * a ^ 2 := by gcongr
        exact h1.trans hsub
      have hB1 : Measurable[m] (fun ω => B (s + u) ω) := measurable_at_comap t (s + u) hut
      have hBs : Measurable[m] (fun ω => B s ω) :=
        measurable_at_comap t s (le_trans (le_add_right le_rfl) hsub)
      have hEq : (fun ω => Ftrunc ω u) = fun ω => B (s + u) ω - B s ω := by
        funext ω; simp [Ftrunc, Ffut, hu]
      rw [hEq]
      exact hB1.sub hBs
    · have hEq : (fun ω => Ftrunc ω u) = fun _ => (0:ℝ) := by
        funext ω; simp [Ftrunc, hu]
      rw [hEq]
      exact measurable_const
  let S : Set (ℝ≥0 → ℝ) := scaleMap a ⁻¹' tubeSet
  have hS : MeasurableSet S := measurableSet_scaleMap_tube a
  have hpre : windowTube B s a = Ftrunc ⁻¹' S := by
    ext ω
    simp only [windowTube, S, mem_preimage, mem_ofPred_eq]
    have hcong := tubeSet_scaleMap_congr (a := a) (g₁ := Ffut ω) (g₂ := Ftrunc ω)
      (fun u hu => by simp [Ftrunc, Ffut, hu])
    have hFfut_eq : (fun v : ℝ≥0 => scaledProcess B s a v ω) = scaleMap a (Ffut ω) := by
      funext v; simp [scaledProcess, Ffut, scaleMap]
    rw [hFfut_eq]
    exact hcong
  rw [hpre]
  exact hFtrunc hS


private lemma iIndep_of_sequential {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [LinearOrder ι]
    (m : ι → MeasurableSpace Ω)
    (hseq : ∀ k : ι, Indep (⨆ i < k, m i) (m k) P) :
    iIndep m P := by
  classical
  rw [iIndep_iff]
  intro S f' hf'
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert k S hk ih =>
    have hset_eq : ⋂ i ∈ insert k S, f' i = (⋂ i ∈ S, f' i) ∩ f' k := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert]
      constructor
      · intro h
        refine ⟨fun i hi => h i (Or.inr hi), h k (Or.inl rfl)⟩
      · rintro ⟨h1, h2⟩ i (rfl | hi)
        · exact h2
        · exact h1 i hi
    rw [hset_eq]
    have hS_meas : MeasurableSet[⨆ i < k, m i] (⋂ i ∈ S, f' i) := by
      have hEq : (⋂ i ∈ S, f' i) = ⋂ i : S, f' i.1 := by
        ext ω; simp
      rw [hEq]
      refine @MeasurableSet.iInter Ω S (⨆ i < k, m i) _ (fun i : S => f' i.1) ?_
      intro i
      have hle : m i.1 ≤ ⨆ j < k, m j := le_iSup₂ (f := fun j _ => m j) i.1 (hk i.1 i.2)
      exact hle (f' i.1) (hf' i.1 (Finset.mem_insert_of_mem i.2))
    have hk_meas : MeasurableSet[m k] (f' k) := hf' k (Finset.mem_insert_self k S)
    have hind := (Indep_iff (⨆ i < k, m i) (m k) P).1 (hseq k)
      (⋂ i ∈ S, f' i) (f' k) hS_meas hk_meas
    have ih' := ih (fun i hi => hf' i (Finset.mem_insert_of_mem hi))
    have hknot : k ∉ S := fun hmem => lt_irrefl k (hk k hmem)
    rw [hind, ih', Finset.prod_insert hknot, mul_comm]


private lemma windowTube_eq_preimage_future {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (s a : ℝ≥0) :
    windowTube B s a =
      (fun ω => fun t : ℝ≥0 => B (s + t) ω - B s ω) ⁻¹' (scaleMap a ⁻¹' tubeSet) := by
  ext ω
  simp only [windowTube, mem_ofPred_eq, mem_preimage]
  have hfun : (fun v : ℝ≥0 => scaledProcess B s a v ω) =
      scaleMap a (fun t : ℝ≥0 => B (s + t) ω - B s ω) := by
    funext v
    simp [scaledProcess, scaleMap]
  rw [hfun]

private lemma windowTube_measurable {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t)) (s a : ℝ≥0) :
    MeasurableSet (windowTube B s a) := by
  rw [windowTube_eq_preimage_future]
  have hF : Measurable (fun ω => fun t : ℝ≥0 => B (s + t) ω - B s ω) :=
    measurable_pi_iff.2 fun t => (hBm _).sub (hBm _)
  exact hF (measurableSet_scaleMap_tube a)

private lemma iIndep_windowTube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {K : ℕ} (s a : ℕ → ℝ≥0)
    (hdisj : ∀ i k : Fin K, i < k → s i.1 + 4 * (a i.1) ^ 2 ≤ s k.1) :
    iIndep (fun k : Fin K => MeasurableSpace.generateFrom {windowTube B (s k.1) (a k.1)}) P := by
  apply iIndep_of_sequential
  intro k
  let Fpast : Ω → (Set.Iic (s k.1) → ℝ) := fun ω t => B (t : ℝ≥0) ω
  let Ffut : Ω → (ℝ≥0 → ℝ) := fun ω t => B (s k.1 + t) ω - B (s k.1) ω
  have hIndep0 := hB.toIsPreBrownianReal.indepFun_shift (s k.1)
  have hIndep : Indep (MeasurableSpace.comap Fpast inferInstance)
      (MeasurableSpace.comap Ffut inferInstance) P := by
    have h0 : Ffut ⟂ᵢ[P] Fpast := by simpa [Ffut, Fpast] using hIndep0
    have h := (IndepFun_iff_Indep Ffut Fpast P).1 h0
    exact h.symm
  have hAk_fut : MeasurableSet[MeasurableSpace.comap Ffut inferInstance]
      (windowTube B (s k.1) (a k.1)) := by
    rw [windowTube_eq_preimage_future]
    refine MeasurableSpace.measurableSet_comap.2
      ⟨scaleMap (a k.1) ⁻¹' tubeSet, measurableSet_scaleMap_tube (a k.1), ?_⟩
    rfl
  have hgen_k : MeasurableSpace.generateFrom {windowTube B (s k.1) (a k.1)} ≤
      MeasurableSpace.comap Ffut inferInstance := by
    refine MeasurableSpace.generateFrom_le ?_
    intro t ht
    have ht_eq : t = windowTube B (s k.1) (a k.1) := by simpa using ht
    rw [ht_eq]
    exact hAk_fut
  have hprev_le : (⨆ i < k, MeasurableSpace.generateFrom
      {windowTube B (s i.1) (a i.1)}) ≤ MeasurableSpace.comap Fpast inferInstance := by
    refine iSup_le fun i => iSup_le fun hik => ?_
    refine MeasurableSpace.generateFrom_le ?_
    intro t ht
    have ht_eq : t = windowTube B (s i.1) (a i.1) := by simpa using ht
    rw [ht_eq]
    have hsub : s i.1 + 4 * (a i.1) ^ 2 ≤ s k.1 := hdisj i k hik
    simpa [Fpast] using windowTube_measurable_comap (s := s i.1) (t := s k.1) (a := a i.1) hsub
  exact indep_of_indep_of_le hIndep hprev_le hgen_k


private noncomputable def twoVal {Ω : Type*} (A : Set Ω) (v₀ v₁ : ℝ) : Ω → ℝ :=
  fun ω => v₁ + (v₀ - v₁) * A.indicator (fun _ => (1 : ℝ)) ω

private lemma twoVal_of_mem {Ω : Type*} (A : Set Ω) (v₀ v₁ : ℝ) {ω : Ω}
    (hω : ω ∈ A) : twoVal A v₀ v₁ ω = v₀ := by
  simp [twoVal, Set.indicator_of_mem hω]

private lemma twoVal_of_notMem {Ω : Type*} (A : Set Ω) (v₀ v₁ : ℝ) {ω : Ω}
    (hω : ω ∉ A) : twoVal A v₀ v₁ ω = v₁ := by
  simp [twoVal, Set.indicator_of_notMem hω]

private lemma measurable_generateFrom_twoVal {Ω : Type*} (A : Set Ω) (v₀ v₁ : ℝ) :
    Measurable[MeasurableSpace.generateFrom {A}] (twoVal A v₀ v₁) := by
  have hA : MeasurableSet[MeasurableSpace.generateFrom {A}] A :=
    MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton A)
  have h1 : Measurable[MeasurableSpace.generateFrom {A}]
      (A.indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hA
  exact measurable_const.add (measurable_const.mul h1)

private lemma measurable_twoVal {Ω : Type*} [MeasurableSpace Ω]
    {A : Set Ω} (hA : MeasurableSet A) (v₀ v₁ : ℝ) :
    Measurable (twoVal A v₀ v₁) := by
  have h1 : Measurable (A.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hA
  exact measurable_const.add (measurable_const.mul h1)


private lemma prod_twoVal_eq_exp {Ω : Type*} {K : ℕ} {A : Fin K → Set Ω} (ω : Ω) :
    (∏ k : Fin K, twoVal (A k) (Real.exp (-1)) 1 ω) =
      Real.exp (-(∑ k : Fin K, (A k).indicator (fun _ => (1 : ℝ)) ω)) := by
  classical
  have hg : ∀ k : Fin K, twoVal (A k) (Real.exp (-1)) 1 ω =
      if ω ∈ A k then Real.exp (-1) else 1 := by
    intro k
    by_cases h : ω ∈ A k
    · rw [twoVal_of_mem _ _ _ h]; simp [h]
    · rw [twoVal_of_notMem _ _ _ h]; simp [h]
  rw [Finset.prod_congr rfl (fun k _ => hg k)]
  have hprod_ite : (∏ k : Fin K, (if ω ∈ A k then Real.exp (-1) else (1:ℝ))) =
      (∏ k ∈ Finset.univ.filter (fun k : Fin K => ω ∈ A k), (Real.exp (-1))) *
        (∏ k ∈ Finset.univ.filter (fun k : Fin K => ¬ ω ∈ A k), (1:ℝ)) := by
    simpa using (Finset.prod_ite (s := (Finset.univ : Finset (Fin K)))
      (p := fun k => ω ∈ A k) (f := fun _ => Real.exp (-1)) (g := fun _ => (1:ℝ)))
  rw [hprod_ite]
  simp only [Finset.prod_const]
  have hsum : (∑ k : Fin K, (A k).indicator (fun _ => (1:ℝ)) ω) =
      ((Finset.univ.filter (fun k : Fin K => ω ∈ A k)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro k hk
    by_cases h : ω ∈ A k
    · simp [h]
    · simp [h]
  rw [hsum, ← Real.exp_nat_mul (-1)]
  ring_nf


private lemma chernoff_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {A : Fin K → Set Ω}
    (hAmeas : ∀ k, MeasurableSet (A k))
    (hIndep : iIndep (fun k : Fin K => MeasurableSpace.generateFrom {A k}) P)
    {p : ℝ} (hprob : ∀ k, P.real (A k) ≥ p) :
    P.real {ω | (∑ k : Fin K, (A k).indicator (fun _ => (1 : ℝ)) ω) < p * (K:ℝ) / 2} ≤
      Real.exp (-(p * (1/2 - Real.exp (-1))) * (K:ℝ)) := by
  classical
  let g : Fin K → Ω → ℝ := fun k => twoVal (A k) (Real.exp (-1)) 1
  let S : Ω → ℝ := fun ω => ∑ k : Fin K, (A k).indicator (fun _ => (1 : ℝ)) ω
  let c : ℝ := 1 - Real.exp (-1)
  have hc_pos : 0 < c := by
    have hlt : Real.exp (-1) < 1 := by simp
    dsimp [c]; linarith
  have hc_nonneg : 0 ≤ c := le_of_lt hc_pos
  have hIndep_g : iIndepFun g P := by
    rw [iIndepFun_iff_iIndep]
    refine iIndep_of_iIndep_of_le hIndep fun k => ?_
    have hk : Measurable[MeasurableSpace.generateFrom {A k}] (g k) := by
      simpa [g] using measurable_generateFrom_twoVal (A k) (Real.exp (-1)) 1
    exact (measurable_iff_comap_le (m₁ := MeasurableSpace.generateFrom {A k})
      (m₂ := inferInstance) (f := g k)).1 hk
  have hgm : ∀ k : Fin K, AEStronglyMeasurable (g k) P :=
    fun k => (measurable_twoVal (hAmeas k) (Real.exp (-1)) 1).aestronglyMeasurable
  have hprod_int : ∫ ω, ∏ k : Fin K, g k ω ∂P = ∏ k : Fin K, ∫ ω, g k ω ∂P :=
    iIndepFun.integral_fun_prod_eq_prod_integral hIndep_g hgm
  have hint_k : ∀ k : Fin K, ∫ ω, g k ω ∂P = 1 - c * P.real (A k) := by
    intro k
    have hconst : Integrable (fun _ : Ω => (1:ℝ)) P := integrable_const _
    have hind : Integrable ((A k).indicator (fun _ => (1:ℝ))) P :=
      (integrable_const (1:ℝ)).indicator (hAmeas k)
    have hmul : Integrable (fun ω => (Real.exp (-1) - 1) * (A k).indicator (fun _ => (1:ℝ)) ω) P :=
      hind.const_mul _
    calc ∫ ω, g k ω ∂P
        = ∫ ω, ((1:ℝ) + (Real.exp (-1) - 1) * (A k).indicator (fun _ => (1:ℝ)) ω) ∂P := rfl
      _ = (∫ ω, (1:ℝ) ∂P) +
          ∫ ω, (Real.exp (-1) - 1) * (A k).indicator (fun _ => (1:ℝ)) ω ∂P :=
          integral_add hconst hmul
      _ = 1 + (Real.exp (-1) - 1) * P.real (A k) := by
          rw [integral_const, integral_const_mul, integral_indicator_const (1:ℝ) (hAmeas k)]
          simp [Measure.real]
      _ = 1 - c * P.real (A k) := by dsimp [c]; ring
  have hint_le : ∀ k : Fin K, ∫ ω, g k ω ∂P ≤ Real.exp (-(c * p)) := by
    intro k
    have hx_ge : c * p ≤ c * P.real (A k) :=
      mul_le_mul_of_nonneg_left (hprob k) hc_nonneg
    have h1 : 1 - c * P.real (A k) ≤ Real.exp (-(c * P.real (A k))) := by
      have := Real.add_one_le_exp (-(c * P.real (A k)))
      linarith
    have h2 : Real.exp (-(c * P.real (A k))) ≤ Real.exp (-(c * p)) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (hint_k k).trans_le (h1.trans h2)
  have hprod_le : ∏ k : Fin K, ∫ ω, g k ω ∂P ≤ Real.exp (-(c * p) * (K:ℝ)) := by
    have hfac_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ ∫ ω, g k ω ∂P := by
      intro k _
      rw [hint_k k]
      have hle1 : c * P.real (A k) ≤ 1 := by
        have hPA_le1 : P.real (A k) ≤ 1 := by
          have := measureReal_mono (μ := P) (Set.subset_univ (A k)) (measure_ne_top _ _)
          simpa [Measure.real] using this
        have hc_le1 : c ≤ 1 := by
          dsimp [c]; have := Real.exp_pos (-1); linarith
        calc c * P.real (A k) ≤ 1 * 1 := by
              exact mul_le_mul hc_le1 hPA_le1 (measureReal_nonneg (μ := P) (s := A k)) (by norm_num : (0:ℝ) ≤ 1)
          _ = 1 := by norm_num
      linarith
    calc ∏ k : Fin K, ∫ ω, g k ω ∂P
        ≤ ∏ k : Fin K, Real.exp (-(c * p)) := by
          exact Finset.prod_le_prod₀ hfac_nonneg (fun k _ => hint_le k)
      _ = Real.exp (-(c * p)) ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = Real.exp ((K:ℝ) * (-(c * p))) := by rw [Real.exp_nat_mul]
      _ = Real.exp (-(c * p) * (K:ℝ)) := by congr 1; ring
  have hS_meas : Measurable S := by
    dsimp [S]
    refine Finset.measurable_sum _ fun k _ => ?_
    exact measurable_const.indicator (hAmeas k)
  have hS_nonneg : ∀ ω, 0 ≤ S ω := by
    intro ω
    refine Finset.sum_nonneg fun k _ => ?_
    by_cases h : ω ∈ A k
    · rw [Set.indicator_of_mem h]; norm_num
    · rw [Set.indicator_of_notMem h]
  have hint_exp : ∫ ω, Real.exp (-S ω) ∂P ≤ Real.exp (-(c * p) * (K:ℝ)) := by
    have hfun : (fun ω => Real.exp (-S ω)) = fun ω => ∏ k : Fin K, g k ω := by
      funext ω
      exact (prod_twoVal_eq_exp (A := A) ω).symm
    rw [hfun, hprod_int]
    exact hprod_le
  let Bad : Set Ω := {ω | S ω < p * (K:ℝ) / 2}
  have hBad_meas : MeasurableSet Bad :=
    measurableSet_lt hS_meas measurable_const
  have hExp_meas : AEStronglyMeasurable (fun ω => Real.exp (-S ω)) P :=
    (Real.continuous_exp.measurable.comp hS_meas.neg).aestronglyMeasurable
  have hExp_int : Integrable (fun ω => Real.exp (-S ω)) P := by
    refine Integrable.of_bound hExp_meas 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hS_nonneg ω])
  have hconst_le : ∀ ω ∈ Bad, Real.exp (-(p * (K:ℝ) / 2)) ≤ Real.exp (-S ω) := by
    intro ω hω
    have hlt : S ω < p * (K:ℝ) / 2 := by simpa [Bad] using hω
    exact Real.exp_le_exp.mpr (by linarith)
  have hBad_int : IntegrableOn (fun _ : Ω => Real.exp (-(p * (K:ℝ) / 2))) Bad P :=
    (integrable_const _).integrableOn
  have hmono := setIntegral_mono_on hBad_int hExp_int.integrableOn hBad_meas hconst_le
  have hBad_left : ∫ ω in Bad, Real.exp (-(p * (K:ℝ) / 2)) ∂P =
      P.real Bad * Real.exp (-(p * (K:ℝ) / 2)) := by
    rw [setIntegral_const, smul_eq_mul]
  have hset_le : ∫ ω in Bad, Real.exp (-S ω) ∂P ≤ ∫ ω, Real.exp (-S ω) ∂P :=
    setIntegral_le_integral hExp_int (by
      filter_upwards with ω
      exact le_of_lt (Real.exp_pos _))
  have hineq : P.real Bad * Real.exp (-(p * (K:ℝ) / 2)) ≤
      Real.exp (-(c * p) * (K:ℝ)) := by
    rw [← hBad_left]
    exact (hmono.trans hset_le).trans hint_exp
  have hpos : 0 < Real.exp (-(p * (K:ℝ) / 2)) := Real.exp_pos _
  have hBad_bound : P.real Bad ≤
      Real.exp (-(c * p) * (K:ℝ)) * Real.exp (p * (K:ℝ) / 2) := by
    have := (le_div_iff₀ hpos).2 hineq
    -- above: P.real Bad ≤ exp(...) / exp(-c0)
    rw [div_eq_mul_inv, ← Real.exp_neg] at this
    simpa [neg_neg] using this
  have hexp_eq : Real.exp (-(c * p) * (K:ℝ)) * Real.exp (p * (K:ℝ) / 2) =
      Real.exp (-(p * (1/2 - Real.exp (-1))) * (K:ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  change P.real {ω | S ω < p * (K:ℝ) / 2} ≤
    Real.exp (-(p * (1/2 - Real.exp (-1))) * (K:ℝ))
  exact hBad_bound.trans (le_of_eq hexp_eq)


private noncomputable def rSeq (n : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ n
private noncomputable def LSeq (n : ℕ) : ℝ := Real.log (1 / rSeq n)
private noncomputable def KSeq (n : ℕ) : ℕ := ⌊LSeq n / (Real.log (LSeq n)) ^ (3 : ℕ)⌋₊
private noncomputable def aSeq (n k : ℕ) : ℝ := rSeq n * (LSeq n) ^ (10 * k)
private noncomputable def sVal (n k : ℕ) : ℝ := (aSeq n k) ^ 2 / (LSeq n) ^ 4
private noncomputable def aNN (n k : ℕ) : ℝ≥0 := Real.toNNReal (aSeq n k)
private noncomputable def sNN (n k : ℕ) : ℝ≥0 := Real.toNNReal (sVal n k)

private lemma rSeq_pos (n : ℕ) : 0 < rSeq n := by
  unfold rSeq
  exact pow_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹) n
private lemma rSeq_le_one (n : ℕ) : rSeq n ≤ 1 := by
  unfold rSeq
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma LSeq_eq (n : ℕ) : LSeq n = (n : ℝ) * Real.log 2 := by
  unfold LSeq rSeq
  have h1 : (1:ℝ) / ((2:ℝ)⁻¹ ^ n) = (2:ℝ) ^ n := by
    rw [inv_pow]
    field_simp
  rw [h1, Real.log_pow]

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num : (1:ℝ) < 2)

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)]
  have h := Real.exp_one_gt_two
  simpa using h

private lemma log_two_gt_half : (1/2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)]
  rw [Real.exp_half 1]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.exp 1) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (Real.exp 1)) ^ 2 = Real.exp 1 := Real.sq_sqrt (Real.exp_pos 1).le
  have hlt3 := Real.exp_one_lt_three
  nlinarith

private lemma LSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < LSeq n := by
  rw [LSeq_eq]
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  exact mul_pos hnpos log_two_pos

private lemma aSeq_pos {n k : ℕ} (hL : 0 < LSeq n) : 0 < aSeq n k := by
  unfold aSeq
  exact mul_pos (rSeq_pos n) (pow_pos hL _)

private lemma sVal_pos {n k : ℕ} (hL : 0 < LSeq n) : 0 < sVal n k := by
  unfold sVal
  have ha2 : 0 < (aSeq n k) ^ 2 := sq_pos_of_ne_zero (aSeq_pos hL).ne'
  have hL4 : 0 < (LSeq n) ^ 4 := pow_pos hL 4
  exact div_pos ha2 hL4

private lemma aNN_coe {n k : ℕ} (hL : 0 < LSeq n) : (aNN n k : ℝ) = aSeq n k := by
  unfold aNN
  exact Real.coe_toNNReal _ (aSeq_pos hL).le

private lemma sNN_coe {n k : ℕ} (hL : 0 < LSeq n) : (sNN n k : ℝ) = sVal n k := by
  unfold sNN
  exact Real.coe_toNNReal _ (sVal_pos hL).le

private lemma aNN_pos {n k : ℕ} (hL : 0 < LSeq n) : 0 < aNN n k := by
  rw [← NNReal.coe_pos, aNN_coe hL]
  exact aSeq_pos hL

private lemma sNN_pos {n k : ℕ} (hL : 0 < LSeq n) : 0 < sNN n k := by
  rw [← NNReal.coe_pos, sNN_coe hL]
  exact sVal_pos hL


private lemma aSeq_succ (n k : ℕ) :
    aSeq n (k + 1) = aSeq n k * (LSeq n) ^ 10 := by
  unfold aSeq
  rw [show 10 * (k + 1) = 10 * k + 10 by ring, pow_add]
  ring

private lemma sVal_succ {n k : ℕ} (hL : LSeq n ≠ 0) :
    sVal n (k + 1) = (aSeq n k) ^ 2 * (LSeq n) ^ 16 := by
  unfold sVal
  rw [aSeq_succ]
  field_simp [hL]

private lemma sVal_mono {n : ℕ} (hL : 1 ≤ LSeq n) {i k : ℕ} (hik : i ≤ k) :
    sVal n i ≤ sVal n k := by
  have hLpos : 0 < LSeq n := by linarith
  have ha_le : aSeq n i ≤ aSeq n k := by
    unfold aSeq
    refine mul_le_mul_of_nonneg_left ?_ (rSeq_pos n).le
    exact pow_le_pow_right₀ hL (by omega : 10 * i ≤ 10 * k)
  have hai_pos : 0 < aSeq n i := aSeq_pos hLpos
  have hak_pos : 0 < aSeq n k := aSeq_pos hLpos
  have hsq : (aSeq n i) ^ 2 ≤ (aSeq n k) ^ 2 := by
    exact sq_le_sq' (by linarith [hai_pos, hak_pos]) (by linarith [hai_pos, ha_le])
  unfold sVal
  exact (div_le_div_iff_of_pos_right (pow_pos hLpos 4)).2 hsq

private lemma window_disjoint {n i k : ℕ} (hL : 2 ≤ LSeq n) (hik : i < k) :
    sVal n i + 4 * (aSeq n i) ^ 2 ≤ sVal n k := by
  have hLpos : 0 < LSeq n := by linarith
  have hL4 : 1 ≤ (LSeq n) ^ 4 := one_le_pow₀ (by linarith)
  have hinv : 1 / (LSeq n) ^ 4 ≤ 1 := by
    rw [div_le_one (pow_pos hLpos 4)]
    exact hL4
  have hpow : (2 : ℝ) ^ 16 ≤ (LSeq n) ^ 16 :=
    pow_le_pow_left₀ (by norm_num) hL 16
  have h16 : (5 : ℝ) ≤ (LSeq n) ^ 16 := by norm_num at hpow ⊢; linarith
  have hcoef : 1 / (LSeq n) ^ 4 + 4 ≤ (LSeq n) ^ 16 := by linarith
  have h1 : sVal n i + 4 * (aSeq n i) ^ 2 =
      (aSeq n i) ^ 2 * (1 / (LSeq n) ^ 4 + 4) := by
    unfold sVal
    field_simp [hLpos.ne']
  have h2 : (aSeq n i) ^ 2 * (1 / (LSeq n) ^ 4 + 4) ≤ (aSeq n i) ^ 2 * (LSeq n) ^ 16 :=
    mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
  have h3 : sVal n (i + 1) = (aSeq n i) ^ 2 * (LSeq n) ^ 16 :=
    sVal_succ hLpos.ne'
  have hmono : sVal n (i + 1) ≤ sVal n k :=
    sVal_mono (by linarith) (Nat.succ_le_of_lt hik)
  linarith

private lemma KSeq_ge_mul_log {M : ℝ} (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, M * Real.log (n:ℝ) ≤ (KSeq n : ℝ) := by
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le (by norm_num) (le_max_right M 1)
  have hM'_ge1 : 1 ≤ M' := le_max_right M 1
  let ε : ℝ := Real.log 2 / (2 * M')
  have hε_pos : 0 < ε := by
    exact div_pos log_two_pos (by positivity)
  have hlit := (Asymptotics.isLittleO_iff.1 (Real.isLittleO_pow_log_id_atTop (n := 4)) (c := ε) hε_pos)
  have hnat : ∀ᶠ n : ℕ in atTop, ‖Real.log (n:ℝ) ^ 4‖ ≤ ε * ‖(n:ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlit
  filter_upwards [hnat, eventually_ge_atTop (6 : ℕ)] with n hbd hn6
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nonneg : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have habs_n : ‖(n:ℝ)‖ = (n:ℝ) := Real.norm_of_nonneg hnpos.le
  have hlog4_abs : ‖Real.log (n:ℝ) ^ 4‖ = Real.log (n:ℝ) ^ 4 := by
    rw [Real.norm_of_nonneg (pow_nonneg hlog_nonneg 4)]
  rw [hlog4_abs, habs_n] at hbd
  have hL_ge2 : 2 ≤ LSeq n := by
    rw [LSeq_eq]
    have hnreal : (6:ℝ) ≤ n := by exact_mod_cast hn6
    have := log_two_gt_half
    nlinarith
  have hL_ge3 : 3 ≤ LSeq n := by
    rw [LSeq_eq]
    have hnreal : (6:ℝ) ≤ n := by exact_mod_cast hn6
    have := log_two_gt_half
    nlinarith
  have hL_le_n : LSeq n ≤ (n:ℝ) := by
    rw [LSeq_eq]
    have hlog2_le1 := log_two_lt_one.le
    nlinarith [show (0:ℝ) < n by exact_mod_cast (by omega : 0 < n)]
  have hlogL_le : Real.log (LSeq n) ≤ Real.log (n:ℝ) :=
    Real.log_le_log (by linarith) hL_le_n
  have hlogL_pos : 0 < Real.log (LSeq n) := by
    have hlogL_ge1 : 1 ≤ Real.log (LSeq n) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have hexp := Real.exp_one_lt_three
      linarith
    linarith
  have hlogL_pow_le : (Real.log (LSeq n)) ^ 3 ≤ (Real.log (n:ℝ)) ^ 3 :=
    pow_le_pow_left₀ hlogL_pos.le hlogL_le 3
  have hlogL_pow_pos : 0 < (Real.log (LSeq n)) ^ 3 := pow_pos hlogL_pos 3
  have hx_ge : 2 * M' * Real.log (n:ℝ) ≤ LSeq n / (Real.log (LSeq n)) ^ 3 := by
    have hL_div : (n:ℝ) * Real.log 2 / (Real.log (n:ℝ)) ^ 3 ≤
        LSeq n / (Real.log (LSeq n)) ^ 3 := by
      rw [← LSeq_eq n]
      exact div_le_div_of_nonneg_left (by linarith : 0 ≤ LSeq n) hlogL_pow_pos hlogL_pow_le
    have hbase : 2 * M' * Real.log (n:ℝ) ≤ (n:ℝ) * Real.log 2 / (Real.log (n:ℝ)) ^ 3 := by
      have hlog3_pos : 0 < (Real.log (n:ℝ)) ^ 3 := pow_pos (by linarith) 3
      have hbd' : Real.log (n:ℝ) ^ 4 ≤ ε * (n:ℝ) := hbd
      have hε' : ε * (n:ℝ) * (2 * M') = (n:ℝ) * Real.log 2 := by
        dsimp [ε]
        field_simp [hM'_pos.ne']
      have hmul : 2 * M' * (Real.log (n:ℝ) ^ 4) ≤ (n:ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hbd' (by positivity : 0 ≤ 2 * M')
        linarith [hε']
      have h1 : 2 * M' * Real.log (n:ℝ) * (Real.log (n:ℝ)) ^ 3 ≤ (n:ℝ) * Real.log 2 := by
        have : Real.log (n:ℝ) * (Real.log (n:ℝ)) ^ 3 = Real.log (n:ℝ) ^ 4 := by ring
        nlinarith [hmul]
      rw [le_div_iff₀ hlog3_pos]
      linarith
    exact hbase.trans hL_div
  have hx_ge2 : 2 ≤ LSeq n / (Real.log (LSeq n)) ^ 3 := by
    have hlog_ge1 : 1 ≤ Real.log (n:ℝ) := by
      rw [Real.le_log_iff_exp_le hnpos]
      have hnreal : (6:ℝ) ≤ n := by exact_mod_cast hn6
      have := Real.exp_one_lt_three
      linarith
    have h2 : 2 ≤ 2 * M' * Real.log (n:ℝ) := by
      have := hM'_ge1
      nlinarith
    exact h2.trans hx_ge
  have hK_ge : LSeq n / (Real.log (LSeq n)) ^ 3 - 1 ≤ (KSeq n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (LSeq n / (Real.log (LSeq n)) ^ 3)
    unfold KSeq
    linarith
  have hK_half : LSeq n / (Real.log (LSeq n)) ^ 3 / 2 ≤ (KSeq n : ℝ) := by linarith
  have hMlog : M * Real.log (n:ℝ) ≤ M' * Real.log (n:ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left M 1) hlog_nonneg
  have h2 : 2 * M' * Real.log (n:ℝ) / 2 = M' * Real.log (n:ℝ) := by ring
  linarith

private lemma summable_exp_neg_KSeq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * (KSeq n : ℝ))) := by
  have hM : 0 < 2 / c := by positivity
  have hev := KSeq_ge_mul_log hM
  have hsum_ps : Summable (fun n : ℕ => ((n:ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hsum_ps ?_
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hlog_nonneg : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hKge : 2 * Real.log (n:ℝ) ≤ c * (KSeq n : ℝ) := by
    have hcn : c * (2 / c) = 2 := by field_simp [hc.ne']
    have h := mul_le_mul_of_nonneg_left hn hc.le
    calc 2 * Real.log (n:ℝ) = c * (2 / c * Real.log (n:ℝ)) := by rw [← mul_assoc, hcn]
      _ ≤ c * (KSeq n : ℝ) := h
  have hle : Real.exp (-c * (KSeq n : ℝ)) ≤ Real.exp (-2 * Real.log (n:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hrhs : Real.exp (-2 * Real.log (n:ℝ)) = ((n:ℝ) ^ 2)⁻¹ := by
    have hrew : -2 * Real.log (n:ℝ) = ((2:ℕ):ℝ) * (-Real.log (n:ℝ)) := by ring
    rw [hrew, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hnpos, inv_pow]
  have hnorm : ‖Real.exp (-c * (KSeq n : ℝ))‖ = Real.exp (-c * (KSeq n : ℝ)) :=
    Real.norm_of_nonneg (Real.exp_pos _).le
  rw [hnorm]
  exact hle.trans (le_of_eq hrhs)


private noncomputable def preWindow {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (n k : ℕ) : Set Ω :=
  {ω | ∀ s : ℝ≥0, s ≤ sNN n k → |B s ω| < aSeq n k / 10}

private lemma preWindow_failure_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {n k : ℕ} (hL : 0 < LSeq n) :
    P.real (preWindow B n k)ᶜ ≤ 4 * Real.exp (-(LSeq n) ^ 4 / 200) := by
  have hset : (preWindow B n k)ᶜ =
      {ω | ∃ s : ℝ≥0, s ≤ sNN n k ∧ aSeq n k / 10 ≤ |B s ω|} := by
    ext ω
    simp only [preWindow, mem_compl_iff, mem_ofPred_eq]
    constructor
    · intro h
      push Not at h
      rcases h with ⟨s, hs, hlt⟩
      exact ⟨s, hs, hlt⟩
    · rintro ⟨s, hs, hle⟩ h
      have := h s hs
      linarith
  rw [hset]
  have hb_pos : 0 < aSeq n k / 10 := div_pos (aSeq_pos hL) (by norm_num)
  have hH_pos : 0 < sNN n k := sNN_pos hL
  have href := brownian_measure_exists_abs_ge_le hB (b := aSeq n k / 10) hb_pos (H := sNN n k) hH_pos
  have ha_ne : aSeq n k ≠ 0 := (aSeq_pos hL).ne'
  have hHval : (sNN n k : ℝ) = (aSeq n k) ^ 2 / (LSeq n) ^ 4 := by
    rw [sNN_coe hL]
    rfl
  have hexp : -(aSeq n k / 10) ^ 2 / (2 * (sNN n k : ℝ)) = -(LSeq n) ^ 4 / 200 := by
    rw [hHval]
    field_simp [ha_ne, (pow_pos hL 4).ne']
    ring
  have h_enn : P {ω | ∃ s : ℝ≥0, s ≤ sNN n k ∧ aSeq n k / 10 ≤ |B s ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-(LSeq n) ^ 4 / 200)) := by
    refine href.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hexp]
  change (P {ω | ∃ s : ℝ≥0, s ≤ sNN n k ∧ aSeq n k / 10 ≤ |B s ω|}).toReal ≤
    4 * Real.exp (-(LSeq n) ^ 4 / 200)
  rw [← ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 4 * Real.exp (-(LSeq n) ^ 4 / 200))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn


private lemma nnreal_sub_div_mul {x s d : ℝ≥0} (hs : s ≤ x) (hd : d ≠ 0) :
    s + ((x - s) / d) * d = x := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_sub hs]
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  field_simp [hdR]
  ring

private lemma tube_implies_hit {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {s : ℝ≥0} {aN : ℝ≥0} (ha : 0 < aN) {r : ℝ} (hr : 0 < r)
    (hpre : ∀ u : ℝ≥0, u ≤ s → |f u| < (aN:ℝ) / 10)
    (htube : ∀ v : ℝ≥0, (v:ℝ) ≤ 4 →
      |(f (s + v * aN^2) - f s) / (aN:ℝ) - poly (v:ℝ)| ≤ 1/20)
    (hbig : r < (7/20) * (aN:ℝ)) :
    ∃ t : ℝ≥0, IsLeast {u : ℝ≥0 | f u = -(aN:ℝ)} t ∧
      ((aN:ℝ)^2 ≤ (t:ℝ)) ∧
      (∀ u : ℝ≥0, u ≤ t → (t:ℝ) - (aN:ℝ)^2 < (u:ℝ) → f u < -r) ∧
      (∀ u : ℝ≥0, u ≤ t → f u < (aN:ℝ)) := by
  let a : ℝ := (aN:ℝ)
  have haR : 0 < a := by simpa [a] using ha
  have ha2R : 0 < a ^ 2 := sq_pos_of_ne_zero haR.ne'
  let F : ℝ≥0 → ℝ := fun v => f (s + v * aN ^ 2)
  have hFcont : Continuous F :=
    hf.comp (continuous_const.add (continuous_id.mul continuous_const))
  have hFshift : ∀ v : ℝ≥0, (v:ℝ) ≤ 4 →
      |F v - (f s + a * poly (v:ℝ))| ≤ a / 20 := by
    intro v hv
    have h := htube v hv
    have hdiv : (F v - f s) / a - poly (v:ℝ) = (F v - (f s + a * poly (v:ℝ))) / a := by
      field_simp [haR.ne']
      ring
    rw [show (aN:ℝ) = a by rfl] at h
    rw [hdiv, abs_div, abs_of_pos haR] at h
    have := (div_le_iff₀ haR).1 h
    calc |F v - (f s + a * poly (v:ℝ))| ≤ 1/20 * a := this
      _ = a / 20 := by ring
  have hfs_low : -a / 10 < f s := by
    have := (abs_lt.mp (hpre s le_rfl)).1
    simpa [a, neg_div] using this
  have hfs_high : f s < a / 10 := by
    have := (abs_lt.mp (hpre s le_rfl)).2
    simpa [a] using this
  have hF_bound : ∀ v : ℝ≥0, (v:ℝ) ≤ 4 →
      f s + a * poly (v:ℝ) - a / 20 ≤ F v ∧ F v ≤ f s + a * poly (v:ℝ) + a / 20 := by
    intro v hv
    have h := abs_le.mp (hFshift v hv)
    constructor <;> linarith
  have hF_early : ∀ v : ℝ≥0, (v:ℝ) ≤ 1 →
      -(13/20) * a < F v ∧ F v < (3/20) * a := by
    intro v hv
    have hp : poly (v:ℝ) = -(1/2) * (v:ℝ) := poly_eq_early (by simpa using hv)
    have hb := hF_bound v (by linarith)
    have hv0 : 0 ≤ (v:ℝ) := v.coe_nonneg
    constructor <;> nlinarith
  have hF_mid : ∀ v : ℝ≥0, (1:ℝ) ≤ (v:ℝ) → (v:ℝ) ≤ 5/2 →
      -(13/20) * a < F v ∧ F v < -(7/20) * a := by
    intro v hv1 hv2
    have hp : poly (v:ℝ) = -1/2 := poly_eq_mid (by exact_mod_cast hv1) (by exact_mod_cast hv2)
    have hb := hF_bound v (by linarith)
    constructor <;> nlinarith
  have hF_ramp : ∀ v : ℝ≥0, (5/2:ℝ) ≤ (v:ℝ) → (v:ℝ) ≤ 7/2 →
      F v < -(7/20) * a := by
    intro v hv1 hv2
    have hp : poly (v:ℝ) = 2 - (v:ℝ) := poly_eq_ramp (by exact_mod_cast hv1) (by exact_mod_cast hv2)
    have hb := hF_bound v (by linarith)
    nlinarith
  have hF_ramp_all : ∀ v : ℝ≥0, (1:ℝ) ≤ (v:ℝ) → (v:ℝ) ≤ 7/2 →
      F v < -(7/20) * a := by
    intro v hv1 hv2
    by_cases hv25 : (v:ℝ) ≤ 5/2
    · exact (hF_mid v hv1 hv25).2
    · exact hF_ramp v (by linarith) hv2
  have hF_late : ∀ v : ℝ≥0, (7/2:ℝ) ≤ (v:ℝ) → (v:ℝ) ≤ 4 →
      F v < -(27/20) * a := by
    intro v hv1 hv2
    have hp : poly (v:ℝ) = -3/2 := poly_eq_late (by exact_mod_cast hv1)
    have hb := hF_bound v hv2
    nlinarith
  have hF_before25 : ∀ v : ℝ≥0, (v:ℝ) ≤ 5/2 → -(13/20) * a < F v := by
    intro v hv
    have hb := hF_bound v (by linarith)
    have hp : -1/2 ≤ poly (v:ℝ) := poly_ge_neg_half (by exact_mod_cast hv)
    nlinarith
  have hF_lt_a : ∀ v : ℝ≥0, (v:ℝ) ≤ 4 → F v < a := by
    intro v hv
    have hb := hF_bound v hv
    have hp : poly (v:ℝ) ≤ 0 := poly_le_zero v.coe_nonneg
    nlinarith
  -- F at 5/2 and 7/2
  have hF52 : -(a) < F (5/2 : ℝ≥0) := by
    have := hF_before25 (5/2 : ℝ≥0) (by norm_num)
    nlinarith
  have hF72 : F (7/2 : ℝ≥0) < -(a) := by
    have := hF_late (7/2 : ℝ≥0) (by norm_num) (by norm_num)
    nlinarith
  have hIVT : ∃ v : ℝ≥0, (5/2:ℝ) ≤ (v:ℝ) ∧ (v:ℝ) ≤ 7/2 ∧ F v = -a := by
    have hle : (5/2 : ℝ≥0) ≤ (7/2 : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]
      norm_num
    have himg := intermediate_value_Icc' hle (f := F) hFcont.continuousOn
    have hmem : -a ∈ Set.Icc (F (7/2 : ℝ≥0)) (F (5/2 : ℝ≥0)) := ⟨by linarith, by linarith⟩
    rcases himg hmem with ⟨v, hvmem, hvF⟩
    exact ⟨v, by exact_mod_cast hvmem.1, by exact_mod_cast hvmem.2, hvF⟩
  let Tset : Set ℝ≥0 := {u | f u = -a}
  have hTnonempty : Tset.Nonempty := by
    rcases hIVT with ⟨v, hv1, hv2, hvF⟩
    refine ⟨s + v * aN ^ 2, ?_⟩
    change f (s + v * aN ^ 2) = -a
    exact hvF
  have hTclosed : IsClosed Tset := isClosed_singleton.preimage hf
  have hleast : IsLeast Tset (sInf Tset) :=
    hTclosed.isLeast_csInf hTnonempty (OrderBot.bddBelow Tset)
  have ha2ne : aN ^ 2 ≠ 0 := (pow_pos ha 2).ne'
  have hF_of_u : ∀ u : ℝ≥0, s ≤ u → f u = F ((u - s) / (aN ^ 2)) := by
    intro u hsu
    dsimp [F]
    rw [nnreal_sub_div_mul hsu ha2ne]
  have hgt_before : ∀ u : ℝ≥0, u ≤ s + (5/2 : ℝ≥0) * aN ^ 2 → -a < f u := by
    intro u hu
    by_cases hus : u ≤ s
    · have hlow : -a / 10 < f u := by
        have := (abs_lt.mp (hpre u hus)).1
        simpa [a, neg_div] using this
      nlinarith
    · have hsu : s ≤ u := le_of_not_ge hus
      let v : ℝ≥0 := (u - s) / (aN ^ 2)
      have hvR : (v:ℝ) = ((u:ℝ) - (s:ℝ)) / (aN:ℝ)^2 := by
        dsimp [v]
        rw [NNReal.coe_sub hsu]
      have hvle : (v:ℝ) ≤ 5/2 := by
        have huR : (u:ℝ) ≤ (s:ℝ) + (5/2) * (aN:ℝ)^2 := by
          have hh := NNReal.coe_le_coe.mpr hu
          push_cast at hh
          linarith
        rw [hvR, div_le_iff₀ (pow_pos haR 2)]
        linarith
      have hFu : f u = F v := hF_of_u u hsu
      have hbound := hF_before25 v (by simpa using hvle)
      nlinarith
  have ht_gt : s + (5/2 : ℝ≥0) * aN ^ 2 < sInf Tset := by
    by_contra hle
    have hle' : sInf Tset ≤ s + (5/2 : ℝ≥0) * aN ^ 2 := le_of_not_gt hle
    have hmemT : f (sInf Tset) = -a := hleast.1
    have := hgt_before (sInf Tset) hle'
    linarith
  have ht_le : sInf Tset ≤ s + (7/2 : ℝ≥0) * aN ^ 2 := by
    rcases hIVT with ⟨v, hv1, hv2, hvF⟩
    have hmem : s + v * aN ^ 2 ∈ Tset := by
      change f (s + v * aN ^ 2) = -a
      exact hvF
    have hle_u : s + v * aN ^ 2 ≤ s + (7/2 : ℝ≥0) * aN ^ 2 := by
      gcongr
      -- v ≤ 7/2 as ℝ≥0
      exact_mod_cast hv2
    exact (hleast.2 hmem).trans hle_u
  refine ⟨sInf Tset, hleast, ?_, ?_, ?_⟩
  · -- a^2 ≤ t
    have htR : (s:ℝ) + (5/2) * (aN:ℝ)^2 < ((sInf Tset : ℝ≥0) : ℝ) := by
      have hh := NNReal.coe_lt_coe.mpr ht_gt
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat] using hh
    have hs_nonneg : (0:ℝ) ≤ (s:ℝ) := s.coe_nonneg
    have hsq_pos : (0:ℝ) < (aN:ℝ)^2 := pow_pos haR 2
    nlinarith
  · -- last a^2 below -r
    intro u hu htu
    have ht_leR : ((sInf Tset : ℝ≥0) : ℝ) ≤ (s:ℝ) + (7/2) * (aN:ℝ)^2 := by
      have hh := NNReal.coe_le_coe.mpr ht_le
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat] using hh
    have ht_gtR : (s:ℝ) + (5/2) * (aN:ℝ)^2 < ((sInf Tset : ℝ≥0) : ℝ) := by
      have hh := NNReal.coe_lt_coe.mpr ht_gt
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat] using hh
    have hu_leR : (u:ℝ) ≤ (s:ℝ) + (7/2) * (aN:ℝ)^2 := by
      have hh : (u:ℝ) ≤ ((sInf Tset : ℝ≥0) : ℝ) := by exact_mod_cast hu
      linarith
    have hu_gt_s : (s:ℝ) < (u:ℝ) := by
      have h0 : (s:ℝ) + (1/2) * (aN:ℝ)^2 < (u:ℝ) := by linarith
      have hpos2 : 0 < (1/2) * (aN:ℝ)^2 := by positivity
      have hs_nonneg : (0:ℝ) ≤ (s:ℝ) := s.coe_nonneg
      linarith
    have hsu : s ≤ u := by exact_mod_cast le_of_lt hu_gt_s
    let v : ℝ≥0 := (u - s) / (aN ^ 2)
    have hvR : (v:ℝ) = ((u:ℝ) - (s:ℝ)) / (aN:ℝ)^2 := by
      dsimp [v]
      rw [NNReal.coe_sub hsu]
    have hv1 : (1:ℝ) ≤ (v:ℝ) := by
      rw [hvR, le_div_iff₀ (pow_pos haR 2)]
      linarith
    have hv35 : (v:ℝ) ≤ 7/2 := by
      rw [hvR, div_le_iff₀ (pow_pos haR 2)]
      linarith
    have hFu : f u = F v := hF_of_u u hsu
    have hbound := hF_ramp_all v hv1 hv35
    nlinarith
  · -- before t below a
    intro u hu
    have hleR : (u:ℝ) ≤ (s:ℝ) + (7/2) * (aN:ℝ)^2 := by
      have hh : (u:ℝ) ≤ ((sInf Tset : ℝ≥0) : ℝ) := by exact_mod_cast hu
      have ht_leR : ((sInf Tset : ℝ≥0) : ℝ) ≤ (s:ℝ) + (7/2) * (aN:ℝ)^2 := by
        have h2 := NNReal.coe_le_coe.mpr ht_le
        simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat] using h2
      linarith
    by_cases hus : u ≤ s
    · have := (abs_lt.mp (hpre u hus)).2
      have hlt : f u < a / 10 := by simpa [a] using this
      nlinarith
    · have hsu : s ≤ u := le_of_not_ge hus
      let v : ℝ≥0 := (u - s) / (aN ^ 2)
      have hvR : (v:ℝ) = ((u:ℝ) - (s:ℝ)) / (aN:ℝ)^2 := by
        dsimp [v]
        rw [NNReal.coe_sub hsu]
      have hv4 : (v:ℝ) ≤ 4 := by
        rw [hvR, div_le_iff₀ (pow_pos haR 2)]
        linarith
      have hFu : f u = F v := hF_of_u u hsu
      have hbound := hF_lt_a v hv4
      simpa [hFu, a] using hbound


private lemma rSeq_lt_seven_twentieths_aSeq {n k : ℕ} (hL : 2 ≤ LSeq n) (hk : 1 ≤ k) :
    rSeq n < (7/20) * aSeq n k := by
  have hLpos : 0 < LSeq n := by linarith
  have hpow : (2:ℝ) ^ (10 * k) ≤ (LSeq n) ^ (10 * k) :=
    pow_le_pow_left₀ (by norm_num) hL _
  have hk1 : 10 * 1 ≤ 10 * k := by omega
  have hpow2 : (2:ℝ) ^ (10 * 1) ≤ (2:ℝ) ^ (10 * k) :=
    pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk1
  have hbig : (1024 : ℝ) ≤ (LSeq n) ^ (10 * k) := by
    have := hpow2.trans hpow
    norm_num at this ⊢
    exact this
  have hcoef : (1:ℝ) < (7/20) * (LSeq n) ^ (10 * k) := by nlinarith
  have hrpos := rSeq_pos n
  calc rSeq n = rSeq n * 1 := by ring
    _ < rSeq n * ((7/20) * (LSeq n) ^ (10 * k)) := mul_lt_mul_of_pos_left hcoef hrpos
    _ = (7/20) * aSeq n k := by unfold aSeq; ring

private lemma summable_KSeq_exp_L :
    Summable (fun n : ℕ => (KSeq n : ℝ) * (4 * Real.exp (-(LSeq n) ^ 4 / 200))) := by
  let c₀ : ℝ := (Real.log 2 / 2) ^ 4 / 200
  have hc₀_pos : 0 < c₀ := by
    have h := log_two_pos
    positivity
  have hlit := (Asymptotics.isLittleO_iff.1 Real.isLittleO_log_id_atTop (c := c₀ / 3) (by positivity))
  have hnat : ∀ᶠ n : ℕ in atTop, ‖Real.log (n:ℝ)‖ ≤ (c₀ / 3) * ‖(n:ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hlit
  have hsum_ps : Summable (fun n : ℕ => 4 * ((n:ℝ) ^ 2)⁻¹) :=
    ((Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)).mul_left 4
  refine Summable.of_norm_bounded_eventually_nat hsum_ps ?_
  filter_upwards [hnat, eventually_ge_atTop (6 : ℕ)] with n hbd hn6
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_nonneg : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg hnpos.le] at hbd
  have hL_ge : (Real.log 2 / 2) * (n:ℝ) ≤ LSeq n := by
    rw [LSeq_eq]
    have hlog2_pos := log_two_pos
    nlinarith
  have hL4_ge : ((Real.log 2 / 2) * (n:ℝ)) ^ 4 ≤ (LSeq n) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hL_ge 4
  have hc0_le : c₀ * (n:ℝ) ^ 4 ≤ (LSeq n) ^ 4 / 200 := by
    dsimp [c₀]
    have := hL4_ge
    field_simp
    -- hL4_ge: ((log2/2)*n)^4 ≤ L^4 = (log2/2)^4 * n^4
    nlinarith [pow_pos (show (0:ℝ) < Real.log 2 / 2 by positivity) 4]
  have hlog_le : 3 * Real.log (n:ℝ) ≤ c₀ * (n:ℝ) ^ 4 := by
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hcube : (n:ℝ) ≤ (n:ℝ) ^ 4 := by
      have hn0 : (0:ℝ) ≤ n := hnpos.le
      nlinarith [sq_nonneg (n:ℝ), sq_nonneg ((n:ℝ) - 1)]
    nlinarith
  have hexp_le : Real.exp (-(LSeq n) ^ 4 / 200) ≤ ((n:ℝ) ^ 3)⁻¹ := by
    have h1 : Real.exp (-(LSeq n) ^ 4 / 200) ≤ Real.exp (-c₀ * (n:ℝ) ^ 4) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-c₀ * (n:ℝ) ^ 4) ≤ Real.exp (-3 * Real.log (n:ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h3 : Real.exp (-3 * Real.log (n:ℝ)) = ((n:ℝ) ^ 3)⁻¹ := by
      have hrew : -3 * Real.log (n:ℝ) = ((3:ℕ):ℝ) * (-Real.log (n:ℝ)) := by ring
      rw [hrew, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hnpos, inv_pow]
    rw [← h3]
    exact h1.trans h2
  have hL_le : LSeq n ≤ (n:ℝ) := by
    rw [LSeq_eq]
    have hlog2_le1 := log_two_lt_one.le
    nlinarith
  have hlogL_ge1 : 1 ≤ Real.log (LSeq n) := by
    have hL_ge3 : (3:ℝ) ≤ LSeq n := by
      rw [LSeq_eq]
      have hnreal : (6:ℝ) ≤ n := by exact_mod_cast hn6
      have := log_two_gt_half
      nlinarith
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_three
    linarith
  have hLpos : 0 < LSeq n := by
    have hhalf : 0 < Real.log 2 / 2 := by positivity
    exact lt_of_lt_of_le (mul_pos hhalf hnpos) hL_ge
  have hK_le : (KSeq n : ℝ) ≤ (n:ℝ) := by
    have hx_le : LSeq n / (Real.log (LSeq n)) ^ 3 ≤ (n:ℝ) := by
      have hlogL_pow_ge1 : 1 ≤ (Real.log (LSeq n)) ^ 3 := one_le_pow₀ hlogL_ge1
      have hdiv_le : LSeq n / (Real.log (LSeq n)) ^ 3 ≤ LSeq n := by
        rw [div_le_iff₀ (pow_pos (by linarith : 0 < Real.log (LSeq n)) 3)]
        exact le_mul_of_one_le_right hLpos.le hlogL_pow_ge1
      exact hdiv_le.trans hL_le
    have hfloor_le : (KSeq n : ℝ) ≤ LSeq n / (Real.log (LSeq n)) ^ 3 := by
      unfold KSeq
      refine Nat.floor_le ?_
      exact div_nonneg hLpos.le
        (le_of_lt (pow_pos (by linarith : 0 < Real.log (LSeq n)) 3))
    exact hfloor_le.trans hx_le
  have hnorm : ‖(KSeq n : ℝ) * (4 * Real.exp (-(LSeq n) ^ 4 / 200))‖ =
      (KSeq n : ℝ) * (4 * Real.exp (-(LSeq n) ^ 4 / 200)) := by
    refine Real.norm_of_nonneg ?_
    positivity
  rw [hnorm]
  have hK_nonneg : 0 ≤ (KSeq n : ℝ) := Nat.cast_nonneg _
  have hbound : (KSeq n : ℝ) * (4 * Real.exp (-(LSeq n) ^ 4 / 200)) ≤
      (n:ℝ) * (4 * ((n:ℝ) ^ 3)⁻¹) := by
    apply mul_le_mul hK_le (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity) hnpos.le
  have hsimpl : (n:ℝ) * (4 * ((n:ℝ) ^ 3)⁻¹) = 4 * ((n:ℝ) ^ 2)⁻¹ := by
    have hnne : (n:ℝ) ≠ 0 := hnpos.ne'
    field_simp [hnne]
  rw [hsimpl] at hbound
  exact hbound


private lemma LSeq_ge_two {n : ℕ} (hn : 6 ≤ n) : (2:ℝ) ≤ LSeq n := by
  rw [LSeq_eq]
  have hnreal : (6:ℝ) ≤ n := by exact_mod_cast hn
  have := log_two_gt_half
  nlinarith

private lemma sum_indicator_eq_card_image {Ω : Type*} {K : ℕ} {A : Fin K → Set Ω} (ω : Ω)
    [DecidablePred (fun k : Fin K => ω ∈ A k)] :
    (∑ k : Fin K, (A k).indicator (fun _ => (1:ℝ)) ω) =
      (((Finset.univ.filter (fun k : Fin K => ω ∈ A k)).image (fun k : Fin K => k.1 + 1)).card : ℝ) := by
  classical
  have hinj : Function.Injective (fun k : Fin K => k.1 + 1) := by
    intro a b h
    exact Fin.ext (Nat.succ.inj h)
  rw [Finset.card_image_of_injective _ hinj]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl ?_
  intro k hk
  by_cases h : ω ∈ A k
  · simp [h]
  · simp [h]

private noncomputable def badEvent {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (n : ℕ) : Set Ω :=
  let K := KSeq n
  {ω | (∃ k : Fin K, ω ∉ preWindow M n (k.1 + 1)) ∨
    (∑ k : Fin K, (windowTube M (sNN n (k.1 + 1)) (aNN n (k.1 + 1))).indicator
      (fun _ => (1:ℝ)) ω) < ((1/4 : ℝ) ^ Nsteps) * (K:ℝ) / 2}

private lemma badEvent_prob_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℝ≥0 → Ω → ℝ} (hM : IsBrownianReal M P)
    (hMm : ∀ t, Measurable (M t)) (hMc : ∀ ω, Continuous (M · ω)) {n : ℕ} (hn : 6 ≤ n) :
    P (badEvent M n) ≤ ENNReal.ofReal ((KSeq n : ℝ) * (4 * Real.exp (-(LSeq n) ^ 4 / 200)) +
      Real.exp (-(((1/4:ℝ)^Nsteps) * (1/2 - Real.exp (-1))) * (KSeq n : ℝ))) := by
  let K := KSeq n
  let p : ℝ := (1/4 : ℝ) ^ Nsteps
  have hLpos : 0 < LSeq n := LSeq_pos (by omega)
  have hLge2 : 2 ≤ LSeq n := LSeq_ge_two hn
  have hp_pos : 0 < p := by positivity
  have hbad_eq : badEvent M n =
      (⋃ k : Fin K, (preWindow M n (k.1 + 1))ᶜ) ∪
        {ω | (∑ k : Fin K, (windowTube M (sNN n (k.1 + 1)) (aNN n (k.1 + 1))).indicator
          (fun _ => (1:ℝ)) ω) < p * (K:ℝ) / 2} := by
    ext ω
    simp [badEvent, K, p]
  have hU_le : P.real (⋃ k : Fin K, (preWindow M n (k.1 + 1))ᶜ) ≤
      (K:ℝ) * (4 * Real.exp (-(LSeq n) ^ 4 / 200)) := by
    calc P.real (⋃ k : Fin K, (preWindow M n (k.1 + 1))ᶜ)
        ≤ ∑ k : Fin K, P.real (preWindow M n (k.1 + 1))ᶜ :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ k : Fin K, 4 * Real.exp (-(LSeq n) ^ 4 / 200) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact preWindow_failure_bound hM hLpos
      _ = (K:ℝ) * (4 * Real.exp (-(LSeq n) ^ 4 / 200)) := by simp
  let sFn : ℕ → ℝ≥0 := fun k => sNN n (k + 1)
  let aFn : ℕ → ℝ≥0 := fun k => aNN n (k + 1)
  let A : Fin K → Set Ω := fun k => windowTube M (sFn k.1) (aFn k.1)
  have hAmeas : ∀ k : Fin K, MeasurableSet (A k) := fun k =>
    windowTube_measurable (s := sFn k.1) (a := aFn k.1) hMm
  have hdisj : ∀ i k : Fin K, i < k → sFn i.1 + 4 * (aFn i.1) ^ 2 ≤ sFn k.1 := by
    intro i k hik
    have hval := window_disjoint (n := n) (i := i.1 + 1) (k := k.1 + 1) hLge2 (by omega)
    rw [← NNReal.coe_le_coe]
    simpa [sFn, aFn, sNN_coe hLpos, aNN_coe hLpos, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_pow, NNReal.coe_ofNat] using hval
  have hIndep : iIndep (fun k : Fin K => MeasurableSpace.generateFrom {A k}) P :=
    iIndep_windowTube hM sFn aFn hdisj
  have hprob : ∀ k : Fin K, P.real (A k) ≥ p := by
    intro k
    have ha_ne : aFn k.1 ≠ 0 := (aNN_pos hLpos).ne'
    simpa [A, p, sFn, aFn] using
      windowTube_prob_ge hM hMm hMc (sFn k.1) (aFn k.1) ha_ne
  have hV_le : P.real {ω | (∑ k : Fin K, (windowTube M (sNN n (k.1 + 1)) (aNN n (k.1 + 1))).indicator
          (fun _ => (1:ℝ)) ω) < p * (K:ℝ) / 2} ≤
      Real.exp (-(p * (1/2 - Real.exp (-1))) * (K:ℝ)) := by
    have hcher := chernoff_bound hAmeas hIndep hprob
    simpa [A, sFn, aFn] using hcher
  have hreal : P.real (badEvent M n) ≤
      (K:ℝ) * (4 * Real.exp (-(LSeq n) ^ 4 / 200)) +
        Real.exp (-(p * (1/2 - Real.exp (-1))) * (K:ℝ)) := by
    rw [hbad_eq]
    exact (measureReal_union_le _ _).trans (add_le_add hU_le hV_le)
  have hbound_eq : (K:ℝ) * (4 * Real.exp (-(LSeq n) ^ 4 / 200)) +
        Real.exp (-(p * (1/2 - Real.exp (-1))) * (K:ℝ)) =
      (KSeq n : ℝ) * (4 * Real.exp (-(LSeq n) ^ 4 / 200)) +
        Real.exp (-(((1/4:ℝ)^Nsteps) * (1/2 - Real.exp (-1))) * (KSeq n : ℝ)) := by
    rfl
  rw [← hbound_eq]
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (badEvent M n))]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Almost surely, at all small dyadic scales, for a positive proportion of the indices `k` the last stretch of length
`a_k²` before the first passage at `-a_k` is spent below `-r`, before any visit of `a_k`. -/
theorem exists_brownian_ae_dyadic_windows :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}, IsBrownianReal W P →
        ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
          let r : ℝ := ((2 : ℝ)⁻¹) ^ n
          let L := Real.log (1 / r)
          let K : ℕ := ⌊L / (Real.log L) ^ (3 : ℕ)⌋₊
          let a := fun k : ℕ => r * L ^ (10 * k)
          ∃ good : Finset ℕ, c * (K : ℝ) ≤ (good.card : ℝ) ∧
            ∀ k ∈ good, 1 ≤ k ∧ k ≤ K ∧
              ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -a k} t ∧
                (a k) ^ (2 : ℕ) ≤ (t : ℝ) ∧
                (∀ s : ℝ≥0, s ≤ t → (t : ℝ) - (a k) ^ (2 : ℕ) < (s : ℝ) → W s ω < -r) ∧
                (∀ s : ℝ≥0, s ≤ t → W s ω < a k) := by

  classical
  let p : ℝ := (1/4 : ℝ) ^ Nsteps
  have hp_pos : 0 < p := by positivity
  have hp_lt_one : p < 1 := by
    have hbase : (1/4 : ℝ) < 1 := by norm_num
    have hN : 0 < Nsteps := by norm_num [Nsteps]
    exact pow_lt_one₀ (by norm_num) hbase hN.ne'
  refine ⟨p / 2, ⟨by positivity, by linarith⟩, ?_⟩
  intro Ω _ P _ W hW
  let M : ℝ≥0 → Ω → ℝ := hW.toIsPreBrownianReal.mk W
  have hM : IsBrownianReal M P := by
    simpa [M] using hW.toIsPreBrownianReal.isBrownianReal_mk
  have hMm : ∀ t, Measurable (M t) := fun t => hW.toIsPreBrownianReal.measurable_mk t
  have hMc : ∀ ω, Continuous (M · ω) := fun ω => hW.toIsPreBrownianReal.continuous_mk ω
  have hMeq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, M t ω = W t ω := by
    simpa [M] using (IsBrownianReal.mk_ae_forall_eq hW)
  -- Borel-Cantelli for badEvent M
  let bound : ℕ → ℝ := fun n =>
    (KSeq n : ℝ) * (4 * Real.exp (-(LSeq n) ^ 4 / 200)) +
      Real.exp (-(p * (1/2 - Real.exp (-1))) * (KSeq n : ℝ))
  have hc_tube_pos : 0 < p * (1/2 - Real.exp (-1)) := by
    have hexp_half : Real.exp (-1) < 1/2 := by
      rw [Real.exp_neg]
      have hp1 : 0 < Real.exp 1 := Real.exp_pos 1
      have h2 : 2 < Real.exp 1 := Real.exp_one_gt_two
      have hinv := (inv_lt_inv₀ hp1 (by norm_num : (0:ℝ) < 2)).2 h2
      simpa using hinv
    nlinarith [hp_pos]
  have hsum_bound : Summable bound := by
    have h1 : Summable (fun n : ℕ => (KSeq n : ℝ) * (4 * Real.exp (-(LSeq n) ^ 4 / 200))) :=
      summable_KSeq_exp_L
    have h2 : Summable (fun n : ℕ => Real.exp (-(p * (1/2 - Real.exp (-1))) * (KSeq n : ℝ))) :=
      summable_exp_neg_KSeq hc_tube_pos
    simpa [bound] using h1.add h2
  have hsum_shift : Summable (fun m : ℕ => bound (m + 6)) :=
    hsum_bound.comp_injective (add_left_injective 6)
  have hne_top : (∑' m : ℕ, ENNReal.ofReal (bound (m + 6))) ≠ ∞ :=
    hsum_shift.tsum_ofReal_ne_top
  have hle_all : ∀ m : ℕ, P (badEvent M (m + 6)) ≤ ENNReal.ofReal (bound (m + 6)) := by
    intro m
    have hn : 6 ≤ m + 6 := by omega
    have h := badEvent_prob_bound hM hMm hMc hn
    simpa [bound, p, add_comm] using h
  have htsum_le : ∑' m : ℕ, P (badEvent M (m + 6)) ≤
      ∑' m : ℕ, ENNReal.ofReal (bound (m + 6)) :=
    ENNReal.tsum_le_tsum hle_all
  have htsum_ne : (∑' m : ℕ, P (badEvent M (m + 6))) ≠ ∞ :=
    ne_top_of_le_ne_top hne_top htsum_le
  have hae_shift := ae_eventually_notMem (μ := P) (s := fun m : ℕ => badEvent M (m + 6)) htsum_ne
  have hae : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ badEvent M n := by
    filter_upwards [hae_shift] with ω hω
    obtain ⟨M0, hM0⟩ := eventually_atTop.1 hω
    refine eventually_atTop.2 ⟨M0 + 6, fun n hn => ?_⟩
    have hM0le : M0 ≤ n - 6 := by omega
    have hmem := hM0 (n - 6) hM0le
    have hn6 : 6 ≤ n := by omega
    have : n - 6 + 6 = n := Nat.sub_add_cancel hn6
    simpa [this] using hmem
  filter_upwards [hae, hMeq] with ω hωbad hωeq
  filter_upwards [hωbad, eventually_ge_atTop (6 : ℕ)] with n hn_bad hn6
  change ∃ good : Finset ℕ, (p / 2) * ((KSeq n : ℕ) : ℝ) ≤ (good.card : ℝ) ∧
    ∀ k ∈ good, 1 ≤ k ∧ k ≤ KSeq n ∧
      ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -aSeq n k} t ∧
        (aSeq n k) ^ (2 : ℕ) ≤ (t : ℝ) ∧
        (∀ s : ℝ≥0, s ≤ t → (t : ℝ) - (aSeq n k) ^ (2 : ℕ) < (s : ℝ) → W s ω < -rSeq n) ∧
        (∀ s : ℝ≥0, s ≤ t → W s ω < aSeq n k)
  let K : ℕ := KSeq n
  let L : ℝ := LSeq n
  let r : ℝ := rSeq n
  have hLpos : 0 < LSeq n := LSeq_pos (by omega)
  have hLge2 : 2 ≤ LSeq n := LSeq_ge_two hn6
  have hKdef : K = KSeq n := rfl
  let good : Finset ℕ :=
    (Finset.univ.filter (fun k : Fin K =>
      ω ∈ windowTube M (sNN n (k.1 + 1)) (aNN n (k.1 + 1)))).image (fun k : Fin K => k.1 + 1)
  have hcard_eq : ((good.card : ℕ) : ℝ) =
      ∑ k : Fin K, (windowTube M (sNN n (k.1 + 1)) (aNN n (k.1 + 1))).indicator
        (fun _ => (1:ℝ)) ω := by
    have h := sum_indicator_eq_card_image
      (A := fun k : Fin K => windowTube M (sNN n (k.1 + 1)) (aNN n (k.1 + 1))) ω
    simpa [good] using h.symm
  have hcount : p * (K : ℝ) / 2 ≤
      ∑ k : Fin K, (windowTube M (sNN n (k.1 + 1)) (aNN n (k.1 + 1))).indicator
        (fun _ => (1:ℝ)) ω := by
    by_contra hlt
    have hlt' : (∑ k : Fin K, (windowTube M (sNN n (k.1 + 1)) (aNN n (k.1 + 1))).indicator
        (fun _ => (1:ℝ)) ω) < p * (K : ℝ) / 2 := lt_of_not_ge hlt
    apply hn_bad
    have : ω ∈ badEvent M n := by
      dsimp [badEvent]
      exact Or.inr hlt'
    exact this
  have hpre_all : ∀ k : Fin K, ω ∈ preWindow M n (k.1 + 1) := by
    intro k
    by_contra hk
    apply hn_bad
    have : ω ∈ badEvent M n := by
      dsimp [badEvent]
      exact Or.inl ⟨k, hk⟩
    exact this
  have hcard_ge_c : (p / 2) * (K : ℝ) ≤ (good.card : ℝ) := by
    rw [hcard_eq]
    have : p * (K : ℝ) / 2 = (p / 2) * (K : ℝ) := by ring
    rw [← this]
    exact hcount
  refine ⟨good, ?_, ?_⟩
  · exact hcard_ge_c
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨k', hk'mem, rfl⟩
    have hk'prop := Finset.mem_filter.mp hk'mem
    have hTube : ω ∈ windowTube M (sNN n (k'.1 + 1)) (aNN n (k'.1 + 1)) := hk'prop.2
    have hprek : ω ∈ preWindow M n (k'.1 + 1) := hpre_all k'
    have hk1 : 1 ≤ k'.1 + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hkK : k'.1 + 1 ≤ K := Nat.succ_le_of_lt k'.isLt
    refine ⟨hk1, ?_, ?_⟩
    · exact hkK
    let s0 : ℝ≥0 := sNN n (k'.1 + 1)
    let aN : ℝ≥0 := aNN n (k'.1 + 1)
    have haN_pos : 0 < aN := aNN_pos hLpos
    have hpreM : ∀ u : ℝ≥0, u ≤ s0 → |M u ω| < (aN:ℝ) / 10 := by
      intro u hu
      have hh := hprek u hu
      simpa [s0, aN, aNN_coe hLpos] using hh
    have hTubeMem : (fun v : ℝ≥0 => scaledProcess M s0 aN v ω) ∈ tubeSet := by
      simpa [s0, aN, windowTube] using hTube
    have hcontScaled : Continuous (fun v : ℝ≥0 => scaledProcess M s0 aN v ω) :=
      scaledProcess_continuous hMc s0 aN ω
    have hTubeAll := (tubeSet_iff_continuous hcontScaled).1 hTubeMem
    have htubeM : ∀ v : ℝ≥0, (v:ℝ) ≤ 4 →
        |(M (s0 + v * aN ^ 2) ω - M s0 ω) / (aN:ℝ) - poly (v:ℝ)| ≤ 1/20 := by
      intro v hv
      have := hTubeAll v hv
      simpa [scaledProcess] using this
    have hbig0 := rSeq_lt_seven_twentieths_aSeq (n := n) (k := k'.1 + 1) hLge2 (by omega)
    have hbigM : rSeq n < (7/20) * (aN:ℝ) := by
      simpa [aN, aNN_coe hLpos] using hbig0
    obtain ⟨t, hleastM, ht_geM, ht_lastM, ht_beforeM⟩ :=
      tube_implies_hit (hf := hMc ω) (ha := haN_pos) (hr := rSeq_pos n) hpreM htubeM hbigM
    rw [aNN_coe hLpos] at hleastM ht_geM ht_lastM ht_beforeM
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · have hset : {s : ℝ≥0 | W s ω = -aSeq n (k'.1 + 1)} =
          {s : ℝ≥0 | M s ω = -aSeq n (k'.1 + 1)} := by
        ext s
        simp only [Set.mem_ofPred_eq]
        rw [hωeq s]
      rw [hset]
      exact hleastM
    · exact ht_geM
    · intro s hs hlt
      have := ht_lastM s hs hlt
      simpa [hωeq s] using this
    · intro s hs
      have := ht_beforeM s hs
      simpa [hωeq s] using this


end LevyMaps
