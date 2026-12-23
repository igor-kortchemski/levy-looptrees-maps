module

public import LevyMaps.Statements.Definitions
public import BGW.StableTrees.Scalar.DensityLawAnalytic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.LConvolution
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Independence.CharacteristicFunction

/-! # Fourier inversion for the transition densities -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod
open scoped NNReal Topology FourierTransform MeasureTheory
open Filter ProbabilityTheory Complex Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}

/-- The inverse Fourier integral associated with a real probability measure. -/
private noncomputable def inverseDensity (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (∫ u : ℝ, charFun μ u * Complex.exp (-(u * x * Complex.I))).re

omit [IsProbabilityMeasure P] in
private lemma transitionDensity_eq_inverseDensity (t : ℝ≥0) (x : ℝ) :
    transitionDensity X P t x = inverseDensity (P.map fun ω => DLoc.eval t (X ω)) x := by
  simp only [transitionDensity, inverseDensity, mul_comm (Complex.exp _)]

private lemma integrable_inverseDensity_integrand {μ : Measure ℝ}
    (hμ : Integrable (charFun μ)) (x : ℝ) :
    Integrable (fun u : ℝ => charFun μ u * Complex.exp (-(u * x * Complex.I))) := by
  exact hμ.mul_bdd (by fun_prop) (Eventually.of_forall fun u =>
    (BGW.StableTrees.Scalar.norm_cexp_neg_mul_I u x).le)

private lemma continuous_inverseDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (charFun μ)) : Continuous (inverseDensity μ) := by
  apply Continuous.const_mul
  apply Complex.continuous_re.comp
  apply continuous_of_dominated (bound := fun u => ‖charFun μ u‖)
  · intro x
    exact (integrable_inverseDensity_integrand hμ x).aestronglyMeasurable
  · intro x
    exact Eventually.of_forall fun u => by
      rw [norm_mul, BGW.StableTrees.Scalar.norm_cexp_neg_mul_I, mul_one]
  · exact hμ.norm
  · exact Eventually.of_forall fun u => by fun_prop

private lemma abs_inverseDensity_le {μ : Measure ℝ} (x : ℝ) :
    |inverseDensity μ x| ≤ (2 * Real.pi)⁻¹ * ∫ u : ℝ, ‖charFun μ u‖ := by
  rw [inverseDensity, abs_mul, abs_of_pos (by positivity)]
  gcongr
  calc
    |(∫ u : ℝ, charFun μ u * Complex.exp (-(u * x * Complex.I))).re| ≤
        ‖∫ u : ℝ, charFun μ u * Complex.exp (-(u * x * Complex.I))‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ∫ u : ℝ, ‖charFun μ u * Complex.exp (-(u * x * Complex.I))‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ u : ℝ, ‖charFun μ u‖ := by
      congr 1
      funext u
      rw [norm_mul, BGW.StableTrees.Scalar.norm_cexp_neg_mul_I, mul_one]

/-- The damped inverse Fourier integral is real. -/
private lemma integral_charFun_mul_cexp_real (μ : Measure ℝ) (x : ℝ) :
    ((∫ u : ℝ, charFun μ u * Complex.exp (-(u * x * Complex.I))).re : ℂ) =
      ∫ u : ℝ, charFun μ u * Complex.exp (-(u * x * Complex.I)) := by
  rw [← Complex.conj_eq_iff_re, ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  congr 1
  funext u
  rw [charFun_neg, map_mul, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Gaussian smoothing gives the damped inverse Fourier integral of any real law. -/
private lemma integral_gaussian_eq_inverseDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∫ y : ℝ, (1 / Real.sqrt (4 * Real.pi * ε)) *
        Real.exp (-((x - y) ^ 2) / (4 * ε)) ∂μ) =
      (1 / (2 * Real.pi)) * (∫ u : ℝ, charFun μ u *
        (Real.exp (-ε * u ^ 2) : ℂ) * Complex.exp (-(u * x * Complex.I))).re := by
  let F : ℝ → ℝ → ℂ := fun u y =>
    ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ) * Complex.exp ((u * y : ℝ) * Complex.I) *
      Complex.exp (-(u * x * Complex.I))
  have hFint : Integrable (Function.uncurry F) (volume.prod μ) := by
    have hprod : Integrable (fun z : ℝ × ℝ => Real.exp (-ε * z.1 ^ 2) * 1)
        (volume.prod μ) := (integrable_exp_neg_mul_sq hε).mul_prod (integrable_const 1)
    refine hprod.mono' (by fun_prop : AEStronglyMeasurable (Function.uncurry F) _)
      (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_one]
    rw [show ((z.1 * z.2 : ℝ) : ℂ) * Complex.I =
        -(((-z.1 : ℝ) : ℂ) * z.2 * Complex.I) by push_cast; ring,
      BGW.StableTrees.Scalar.norm_cexp_neg_mul_I,
      BGW.StableTrees.Scalar.norm_cexp_neg_mul_I, mul_one]
    simp
  have hμint (u : ℝ) : ∫ y, F u y ∂μ =
      ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ) * charFun μ u *
        Complex.exp (-(u * x * Complex.I)) := by
    have hchar : charFun μ u = ∫ y, Complex.exp ((u * y : ℝ) * Complex.I) ∂μ := by
      rw [charFun_apply_real]
      congr 1
      funext y
      congr 1
      push_cast
      ring
    rw [hchar]
    calc
      ∫ y, F u y ∂μ = ∫ y, (((Real.exp (-ε * u ^ 2) : ℝ) : ℂ) *
          Complex.exp (-(u * x * Complex.I))) * Complex.exp ((u * y : ℝ) * Complex.I) ∂μ := by
        congr 1
        funext y
        simp only [F]
        ring
      _ = (((Real.exp (-ε * u ^ 2) : ℝ) : ℂ) * Complex.exp (-(u * x * Complex.I))) *
          ∫ y, Complex.exp ((u * y : ℝ) * Complex.I) ∂μ := integral_const_mul _ _
      _ = _ := by ring
  let G : ℝ → ℝ := fun y => (1 / Real.sqrt (4 * Real.pi * ε)) *
    Real.exp (-((x - y) ^ 2) / (4 * ε))
  have hsqrt : 2 * Real.pi * (1 / Real.sqrt (4 * Real.pi * ε)) =
      Real.sqrt (Real.pi / ε) := by
    have h : 4 * Real.pi * ε = (2 * ε) ^ 2 * (Real.pi / ε) := by
      field_simp
      ring
    rw [h, Real.sqrt_mul (sq_nonneg (2 * ε)), Real.sqrt_sq (by positivity)]
    have hr : (Real.sqrt (Real.pi / ε)) ^ 2 * ε = Real.pi := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    field_simp
    nlinarith
  have huint (y : ℝ) : ∫ u, F u y = ((2 * Real.pi * G y : ℝ) : ℂ) := by
    calc
      ∫ u, F u y = ∫ u : ℝ, Complex.exp (-(((x - y : ℝ) : ℂ) * u * Complex.I)) *
          ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun u => by
          simp only [F, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1
          push_cast
          ring
      _ = ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) *
          ((Real.exp (-(x - y) ^ 2 / (4 * ε)) : ℝ) : ℂ) :=
        BGW.StableTrees.Scalar.integral_cexp_mul_gaussian hε (x - y)
      _ = _ := by
        have hsqrt' := congrArg (fun r : ℝ => (r : ℂ)) hsqrt
        push_cast at hsqrt'
        simp only [G]
        push_cast
        rw [← mul_assoc, ← hsqrt']
  have hcomplex :
      (∫ u : ℝ, charFun μ u * (Real.exp (-ε * u ^ 2) : ℂ) *
        Complex.exp (-(u * x * Complex.I))) = (2 * Real.pi : ℂ) * (∫ y, G y ∂μ : ℝ) := by
    calc
      (∫ u : ℝ, charFun μ u * (Real.exp (-ε * u ^ 2) : ℂ) *
          Complex.exp (-(u * x * Complex.I))) = ∫ u, ∫ y, F u y ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun u => by
          dsimp only
          rw [hμint]
          ring
      _ = ∫ y, (∫ u, F u y) ∂μ := integral_integral_swap hFint
      _ = ∫ y, ((2 * Real.pi * G y : ℝ) : ℂ) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall huint
      _ = _ := by
        simp_rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [integral_const_mul, integral_complex_ofReal]
  have hreal := congrArg Complex.re hcomplex
  norm_num only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero,
    sub_zero] at hreal
  have h2re : (2 : ℂ).re = 2 := by norm_num
  rw [h2re] at hreal
  change (∫ y, G y ∂μ) = _
  rw [hreal]
  field_simp

private lemma tendsto_integral_gaussian_inverseDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (charFun μ)) (x : ℝ) :
    Tendsto (fun ε : ℝ => ∫ y : ℝ, (1 / Real.sqrt (4 * Real.pi * ε)) *
      Real.exp (-((x - y) ^ 2) / (4 * ε)) ∂μ) (𝓝[>] 0) (𝓝 (inverseDensity μ x)) := by
  let F : ℝ → ℝ → ℂ := fun ε u => charFun μ u * (Real.exp (-ε * u ^ 2) : ℂ) *
    Complex.exp (-(u * x * Complex.I))
  have htendsto : Tendsto (fun ε => ∫ u, F ε u) (𝓝[>] 0)
      (𝓝 (∫ u, charFun μ u * Complex.exp (-(u * x * Complex.I)))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖charFun μ u‖)
    · exact Eventually.of_forall fun ε =>
        (measurable_charFun.mul (by fun_prop)).mul (by fun_prop) |>.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Eventually.of_forall fun u => by
        simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), BGW.StableTrees.Scalar.norm_cexp_neg_mul_I, mul_one]
        have hε' : 0 < ε := hε
        have hexp : Real.exp (-ε * u ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
        calc
          ‖charFun μ u‖ * Real.exp (-ε * u ^ 2) ≤ ‖charFun μ u‖ * 1 := by gcongr
          _ = ‖charFun μ u‖ := mul_one _
    · exact hμ.norm
    · refine Eventually.of_forall fun u => ?_
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have hc : Continuous fun ε : ℝ => F ε u := by fun_prop
      simpa [F] using hc.tendsto 0
  have hmain : Tendsto (fun ε => (1 / (2 * Real.pi)) * (∫ u, F ε u).re) (𝓝[>] 0)
      (𝓝 (inverseDensity μ x)) := by
    have hre := (Complex.continuous_re.tendsto _).comp htendsto
    simpa only [inverseDensity, one_div, Function.comp_apply] using hre.const_mul (1 / (2 * Real.pi))
  apply hmain.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_gaussian_eq_inverseDensity hε x).symm

private lemma inverseDensity_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (charFun μ)) (x : ℝ) : 0 ≤ inverseDensity μ x := by
  apply ge_of_tendsto (tendsto_integral_gaussian_inverseDensity hμ x)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact integral_nonneg fun y => mul_nonneg (by positivity) (Real.exp_pos _).le

private lemma continuous_charFun_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Continuous (charFun μ) := by
  rw [show charFun μ = (fun u : ℝ => ∫ y, Complex.exp ((u : ℂ) * y * Complex.I) ∂μ) from
    funext fun u => charFun_apply_real u]
  apply continuous_of_dominated (bound := fun _ : ℝ => (1 : ℝ))
  · intro u
    exact (by fun_prop : Continuous fun y : ℝ =>
      Complex.exp ((u : ℂ) * y * Complex.I)).aestronglyMeasurable
  · intro u
    exact Eventually.of_forall fun y => by simp [Complex.norm_exp]
  · exact integrable_const 1
  · exact Eventually.of_forall fun y => by fun_prop

/-- Gaussian damping bounds the total mass of the inverse Fourier density. -/
private lemma integral_inverseDensity_mul_gaussian_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (charFun μ)) {b : ℝ} (hb : 0 < b) :
    ∫ x, inverseDensity μ x * Real.exp (-b * x ^ 2) ≤ 1 := by
  let g : ℝ → ℝ := fun x => Real.exp (-b * x ^ 2)
  have hgi : Integrable g := integrable_exp_neg_mul_sq hb
  let A : ℝ → ℝ → ℂ := fun u x =>
    charFun μ u * Complex.exp (-((u : ℂ) * x * Complex.I)) * (g x : ℂ)
  have hAint : Integrable (Function.uncurry A) (volume.prod volume) := by
    have hprod : Integrable (fun z : ℝ × ℝ => ‖charFun μ z.1‖ * g z.2)
        (volume.prod volume) := hμ.norm.mul_prod hgi
    refine hprod.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((measurable_charFun.comp measurable_fst).mul (by fun_prop)).mul
        (by fun_prop) |>.aestronglyMeasurable
    · simp only [Function.uncurry, A, norm_mul]
      rw [BGW.StableTrees.Scalar.norm_cexp_neg_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have key : ∫ x, inverseDensity μ x * g x =
      (1 / (2 * Real.pi)) * (∫ u, ∫ x, A u x).re := by
    rw [integral_integral_swap hAint]
    have e1 : ∀ x, inverseDensity μ x * g x =
        (1 / (2 * Real.pi)) * (∫ u, A u x).re := by
      intro x
      rw [inverseDensity]
      simp only [A]
      rw [integral_mul_const, mul_assoc, mul_comm _ (g x), Complex.re_mul_ofReal]
      ring
    simp_rw [e1]
    rw [integral_const_mul]
    congr 1
    exact integral_re hAint.integral_prod_right
  rw [key]
  have e2 : ∀ u, ∫ x, A u x = charFun μ u * (((Real.sqrt (Real.pi / b) : ℝ) : ℂ) *
      ((Real.exp (-u ^ 2 / (4 * b)) : ℝ) : ℂ)) := by
    intro u
    rw [← BGW.StableTrees.Scalar.integral_cexp_mul_gaussian hb u, ← integral_const_mul]
    congr 1
    funext x
    simp only [A, g]
    ring
  simp_rw [e2]
  have hgauss : ∫ u : ℝ, Real.sqrt (Real.pi / b) * Real.exp (-u ^ 2 / (4 * b)) =
      2 * Real.pi := by
    rw [integral_const_mul]
    have he : ∀ u : ℝ, Real.exp (-u ^ 2 / (4 * b)) =
        Real.exp (-(1 / (4 * b)) * u ^ 2) := by
      intro u
      congr 1
      field_simp
    simp_rw [he]
    rw [integral_gaussian, ← Real.sqrt_mul (by positivity)]
    rw [show Real.pi / b * (Real.pi / (1 / (4 * b))) = (2 * Real.pi) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity)]
  calc
    (1 / (2 * Real.pi)) * (∫ u, charFun μ u * (((Real.sqrt (Real.pi / b) : ℝ) : ℂ) *
        ((Real.exp (-u ^ 2 / (4 * b)) : ℝ) : ℂ))).re ≤
        (1 / (2 * Real.pi)) * ∫ u : ℝ, Real.sqrt (Real.pi / b) *
          Real.exp (-u ^ 2 / (4 * b)) := by
      gcongr
      refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      apply integral_mono_of_nonneg (Eventually.of_forall fun u => norm_nonneg _)
      · exact (integrable_exp_neg_mul_sq (b := 1 / (4 * b)) (by positivity)).const_mul _
          |>.congr (Eventually.of_forall fun u => by simp only; congr 2; field_simp)
      · refine Eventually.of_forall fun u => ?_
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _)]
        calc
          ‖charFun μ u‖ * (Real.sqrt (Real.pi / b) * Real.exp (-u ^ 2 / (4 * b))) ≤
              1 * (Real.sqrt (Real.pi / b) * Real.exp (-u ^ 2 / (4 * b))) := by
            gcongr
            exact norm_charFun_le_one u
          _ = _ := one_mul _
    _ = 1 := by rw [hgauss]; field_simp

private lemma integrable_inverseDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (charFun μ)) : Integrable (inverseDensity μ) := by
  have hnn := inverseDensity_nonneg hμ
  have hcont := continuous_inverseDensity hμ
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
  let f : ℕ → ℝ → ENNReal := fun j x =>
    ENNReal.ofReal (inverseDensity μ x * Real.exp (-(1 / ((j : ℝ) + 1)) * x ^ 2))
  have hmeas : ∀ j, AEMeasurable (f j) := fun j => by
    exact ENNReal.measurable_ofReal.comp (hcont.mul (by fun_prop)).measurable |>.aemeasurable
  have hmono : ∀ᵐ x, Monotone fun j => f j x := by
    refine Eventually.of_forall fun x j k hjk => ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (hnn x)
    apply Real.exp_le_exp.2
    have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk
      linarith
    nlinarith [sq_nonneg x]
  have hlim : ∀ᵐ x, Tendsto (fun j => f j x) atTop
      (𝓝 (ENNReal.ofReal (inverseDensity μ x))) := by
    refine Eventually.of_forall fun x => ?_
    apply (ENNReal.continuous_ofReal.tendsto _).comp
    have h1 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun j : ℕ => Real.exp (-(1 / ((j : ℝ) + 1)) * x ^ 2)) atTop
        (𝓝 (Real.exp (-0 * x ^ 2))) :=
      ((Real.continuous_exp.tendsto _).comp ((h1.neg).mul_const _))
    rw [neg_zero, zero_mul, Real.exp_zero] at h2
    have h3 := h2.const_mul (inverseDensity μ x)
    rwa [mul_one] at h3
  have hT := lintegral_tendsto_of_tendsto_of_monotone hmeas hmono hlim
  have hle : ∀ j, ∫⁻ x, f j x ≤ 1 := by
    intro j
    have hint : Integrable
        (fun x => inverseDensity μ x * Real.exp (-(1 / ((j : ℝ) + 1)) * x ^ 2)) := by
      exact (integrable_exp_neg_mul_sq (b := 1 / ((j : ℝ) + 1)) (by positivity)).bdd_mul
        hcont.aestronglyMeasurable (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact (abs_inverseDensity_le x).trans (le_of_eq rfl))
    rw [show f j = fun x => ENNReal.ofReal
        (inverseDensity μ x * Real.exp (-(1 / ((j : ℝ) + 1)) * x ^ 2)) from rfl,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun x => mul_nonneg (hnn x) (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_one.2 (integral_inverseDensity_mul_gaussian_le hμ (by positivity))
  exact lt_of_le_of_lt (le_of_tendsto' hT hle) ENNReal.one_lt_top

private lemma fourier_charFun_scaled {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    𝓕 (fun u : ℝ => charFun μ (2 * Real.pi * u)) = fun x => (inverseDensity μ x : ℂ) := by
  funext x
  rw [Real.fourier_real_eq_integral_exp_smul]
  have e1 : ∀ u : ℝ, Complex.exp (((-2 * Real.pi * u * x : ℝ) : ℂ) * Complex.I) •
      charFun μ (2 * Real.pi * u) =
      (fun v : ℝ => charFun μ v * Complex.exp (-(v * x * Complex.I))) (2 * Real.pi * u) := by
    intro u
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  simp_rw [e1]
  have h3 := Measure.integral_comp_mul_left
    (fun v : ℝ => charFun μ v * Complex.exp (-(v * x * Complex.I))) (2 * Real.pi)
  rw [h3, ← integral_charFun_mul_cexp_real μ x, inverseDensity,
    abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), Complex.real_smul]
  push_cast
  ring

private lemma charFun_withDensity_inverseDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (charFun μ)) (u : ℝ) :
    charFun (volume.withDensity fun x => ENNReal.ofReal (inverseDensity μ x)) u = charFun μ u := by
  have hnn := inverseDensity_nonneg hμ
  let f : ℝ → ℂ := fun v => charFun μ (2 * Real.pi * v)
  have hfc : Continuous f := (continuous_charFun_probability μ).comp (by fun_prop)
  have hfi : Integrable f := hμ.comp_mul_left' (by positivity)
  have hFf : 𝓕 f = fun x => (inverseDensity μ x : ℂ) := fourier_charFun_scaled
  have hFi : Integrable (𝓕 f) := by
    rw [hFf]
    exact (integrable_inverseDensity hμ).ofReal
  have hinv := hfc.fourierInv_fourier_eq hfi hFi
  rw [hFf] at hinv
  have h2 := congrFun hinv (u / (2 * Real.pi))
  rw [Real.fourierInv_eq'] at h2
  rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul
    (f := fun x => ENNReal.ofReal (inverseDensity μ x))
    (ENNReal.measurable_ofReal.comp (continuous_inverseDensity hμ).measurable)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  simp only [f] at h2
  rw [show 2 * Real.pi * (u / (2 * Real.pi)) = u by field_simp] at h2
  rw [← h2]
  congr 1
  funext v
  rw [ENNReal.toReal_ofReal (hnn v), Complex.real_smul, smul_eq_mul, mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  field_simp

private lemma measure_eq_withDensity_inverseDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (charFun μ)) :
    μ = volume.withDensity fun x => ENNReal.ofReal (inverseDensity μ x) := by
  let _ : IsFiniteMeasure (volume.withDensity fun x => ENNReal.ofReal (inverseDensity μ x)) :=
    isFiniteMeasure_withDensity_ofReal (integrable_inverseDensity hμ).hasFiniteIntegral
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_withDensity_inverseDensity hμ]

theorem continuous_transitionDensity (hint : HasIntegrableCharFun X P) {t : ℝ≥0} (ht : 0 < t) :
    Continuous (transitionDensity X P t) := by
  rw [show transitionDensity X P t = inverseDensity
    (P.map fun ω => DLoc.eval t (X ω)) from funext fun x => transitionDensity_eq_inverseDensity t x]
  exact continuous_inverseDensity (hint t ht)

theorem transitionDensity_nonneg (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) : 0 ≤ transitionDensity X P t x := by
  have _hX := hX
  rw [transitionDensity_eq_inverseDensity]
  exact inverseDensity_nonneg (hint t ht) x

theorem map_eval_eq_withDensity (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {t : ℝ≥0} (ht : 0 < t) :
    P.map (fun ω => DLoc.eval t (X ω)) =
      volume.withDensity fun x => ENNReal.ofReal (transitionDensity X P t x) := by
  have _hX := hX
  simpa only [transitionDensity_eq_inverseDensity] using
    measure_eq_withDensity_inverseDensity (hint t ht)

omit [IsProbabilityMeasure P] in
private lemma measurable_eval_process (hX : IsLevyProcess T X P) (t : ℝ≥0) :
    Measurable (fun ω => DLoc.eval t (X ω)) :=
  (DLoc.measurable_eval t).comp hX.measurable

private lemma charFun_eval_add (hX : IsLevyProcess T X P) (s t : ℝ≥0) (u : ℝ) :
    charFun (P.map fun ω => DLoc.eval (s + t) (X ω)) u =
      charFun (P.map fun ω => DLoc.eval s (X ω)) u *
        charFun (P.map fun ω => DLoc.eval t (X ω)) u := by
  have hi : (fun ω => DLoc.eval s (X ω)) ⟂ᵢ[P]
      (fun ω => DLoc.eval (s + t) (X ω) - DLoc.eval s (X ω)) :=
    hX.indep.indepFun_eval_sub (show 0 ≤ s from bot_le)
      (show s ≤ s + t from le_self_add) hX.start
  have hfactor := congrFun (hi.charFun_map_fun_add_eq_mul
    (measurable_eval_process hX s).aemeasurable
    ((measurable_eval_process hX (s + t)).sub (measurable_eval_process hX s)).aemeasurable) u
  simp only [Pi.mul_apply, Pi.sub_apply] at hfactor
  have hadd : (fun ω => DLoc.eval s (X ω) +
      (DLoc.eval (s + t) (X ω) - DLoc.eval s (X ω))) =
      (fun ω => DLoc.eval (s + t) (X ω)) := by
    funext ω
    ring
  have hstat : P.map ((fun ω => DLoc.eval (s + t) (X ω)) -
      (fun ω => DLoc.eval s (X ω))) = P.map (fun ω => DLoc.eval t (X ω)) :=
    (hX.stationary s t).map_eq
  rw [hadd, hstat] at hfactor
  exact hfactor

private lemma map_eval_add_eq_conv (hX : IsLevyProcess T X P) (s t : ℝ≥0) :
    P.map (fun ω => DLoc.eval (s + t) (X ω)) =
      (P.map fun ω => DLoc.eval s (X ω)) ∗ (P.map fun ω => DLoc.eval t (X ω)) := by
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_conv]
  exact charFun_eval_add hX s t u

private lemma norm_charFun_eval_le (hX : IsLevyProcess T X P) {s t : ℝ≥0}
    (hst : s ≤ t) (u : ℝ) :
    ‖charFun (P.map fun ω => DLoc.eval t (X ω)) u‖ ≤
      ‖charFun (P.map fun ω => DLoc.eval s (X ω)) u‖ := by
  rw [show t = s + (t - s) from (add_tsub_cancel_of_le hst).symm,
    charFun_eval_add hX s (t - s) u, norm_mul]
  calc
    ‖charFun (P.map fun ω => DLoc.eval s (X ω)) u‖ *
        ‖charFun (P.map fun ω => DLoc.eval (t - s) (X ω)) u‖ ≤
      ‖charFun (P.map fun ω => DLoc.eval s (X ω)) u‖ * 1 := by
        gcongr
        exact norm_charFun_le_one u
    _ = _ := mul_one _

private lemma integrable_transitionDensity (hint : HasIntegrableCharFun X P)
    {t : ℝ≥0} (ht : 0 < t) : Integrable (transitionDensity X P t) := by
  rw [show transitionDensity X P t = inverseDensity
    (P.map fun ω => DLoc.eval t (X ω)) from funext fun x => transitionDensity_eq_inverseDensity t x]
  exact integrable_inverseDensity (hint t ht)

theorem exists_transitionDensity_le (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {s : ℝ≥0} (hs : 0 < s) : ∃ M : ℝ, ∀ t ≥ s, ∀ x, transitionDensity X P t x ≤ M := by
  refine ⟨(2 * Real.pi)⁻¹ * ∫ u : ℝ,
    ‖charFun (P.map fun ω => DLoc.eval s (X ω)) u‖, ?_⟩
  intro t hst x
  have ht : 0 < t := hs.trans_le hst
  rw [transitionDensity_eq_inverseDensity]
  calc
    inverseDensity (P.map fun ω => DLoc.eval t (X ω)) x ≤
        |inverseDensity (P.map fun ω => DLoc.eval t (X ω)) x| := le_abs_self _
    _ ≤ (2 * Real.pi)⁻¹ * ∫ u : ℝ,
        ‖charFun (P.map fun ω => DLoc.eval t (X ω)) u‖ := abs_inverseDensity_le x
    _ ≤ (2 * Real.pi)⁻¹ * ∫ u : ℝ,
        ‖charFun (P.map fun ω => DLoc.eval s (X ω)) u‖ := by
      exact mul_le_mul_of_nonneg_left
        (integral_mono (hint t ht).norm (hint s hs).norm (norm_charFun_eval_le hX hst))
        (by positivity)

theorem transitionDensity_add (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    transitionDensity X P (s + t) x =
      ∫ y, transitionDensity X P s y * transitionDensity X P t (x - y) := by
  let fs : ℝ → ENNReal := fun y => ENNReal.ofReal (transitionDensity X P s y)
  let ft : ℝ → ENNReal := fun y => ENNReal.ofReal (transitionDensity X P t y)
  let fr : ℝ → ENNReal := fun y => ENNReal.ofReal (transitionDensity X P (s + t) y)
  let fconv : ℝ → ENNReal := MeasureTheory.lconvolution fs ft volume
  let convVal : ℝ → ℝ := fun z => ∫ y, transitionDensity X P s y * transitionDensity X P t (z - y)
  have hfs : Measurable fs :=
    ENNReal.measurable_ofReal.comp (continuous_transitionDensity hint hs).measurable
  have hft : Measurable ft :=
    ENNReal.measurable_ofReal.comp (continuous_transitionDensity hint ht).measurable
  have hfr : Measurable fr := ENNReal.measurable_ofReal.comp
    (continuous_transitionDensity hint (add_pos hs ht)).measurable
  have hmeas : volume.withDensity fs ∗ volume.withDensity ft = volume.withDensity fr := by
    change (volume.withDensity (fun y => ENNReal.ofReal (transitionDensity X P s y))) ∗
        (volume.withDensity (fun y => ENNReal.ofReal (transitionDensity X P t y))) =
      volume.withDensity (fun y => ENNReal.ofReal (transitionDensity X P (s + t) y))
    rw [← map_eval_eq_withDensity hX hint hs, ← map_eval_eq_withDensity hX hint ht,
      ← map_eval_eq_withDensity hX hint (add_pos hs ht)]
    exact (map_eval_add_eq_conv hX s t).symm
  have hmeasure : volume.withDensity fconv = volume.withDensity fr := by
    rw [← MeasureTheory.conv_withDensity_eq_lconvolution hfs hft]
    exact hmeas
  have hfconv : AEMeasurable fconv volume :=
    MeasureTheory.aemeasurable_lconvolution hfs.aemeasurable hft.aemeasurable
  have hconv_ae : fconv =ᵐ[volume] fr := by
    have hderiv := congrArg (fun m : Measure ℝ => m.rnDeriv volume) hmeasure
    have hleft := Measure.rnDeriv_withDensity₀ volume hfconv
    have hright := Measure.rnDeriv_withDensity₀ volume hfr.aemeasurable
    filter_upwards [hleft, hright] with z hleft hright
    calc
      fconv z = (volume.withDensity fconv).rnDeriv volume z := hleft.symm
      _ = (volume.withDensity fr).rnDeriv volume z := congrFun hderiv z
      _ = fr z := hright
  obtain ⟨M, hM⟩ := exists_transitionDensity_le hX hint ht
  have hconv_value (z : ℝ) : fconv z = ENNReal.ofReal (convVal z) := by
    have hfirst : Integrable (transitionDensity X P s) := integrable_transitionDensity hint hs
    have hsecond_cont : Continuous (fun y => transitionDensity X P t (z - y)) :=
      (continuous_transitionDensity hint ht).comp (continuous_const.sub continuous_id)
    have hbound : ∀ y, ‖transitionDensity X P t (z - y)‖ ≤ M := by
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (transitionDensity_nonneg hX hint ht (z - y))]
      exact hM t le_rfl (z - y)
    have hprod_integrable :
        Integrable (fun y => transitionDensity X P s y * transitionDensity X P t (z - y)) :=
      hfirst.mul_bdd hsecond_cont.aestronglyMeasurable (Eventually.of_forall hbound)
    have hprod_nonneg : ∀ y, 0 ≤ transitionDensity X P s y * transitionDensity X P t (z - y) :=
      fun y => mul_nonneg (transitionDensity_nonneg hX hint hs y)
        (transitionDensity_nonneg hX hint ht (z - y))
    change ∫⁻ y, fs y * ft (-y + z) =
      ENNReal.ofReal (∫ y, transitionDensity X P s y * transitionDensity X P t (z - y))
    rw [ofReal_integral_eq_lintegral_ofReal hprod_integrable
      (Eventually.of_forall hprod_nonneg)]
    apply lintegral_congr
    intro y
    simp only [fs, ft]
    rw [show -y + z = z - y by ring,
      ← ENNReal.ofReal_mul (transitionDensity_nonneg hX hint hs y)]
  have hconv_real : convVal =ᵐ[volume] transitionDensity X P (s + t) := by
    filter_upwards [hconv_ae] with z hz
    have hreal := congrArg ENNReal.toReal hz
    rw [hconv_value z, ENNReal.toReal_ofReal
      (integral_nonneg_of_ae (Eventually.of_forall fun y => mul_nonneg
        (transitionDensity_nonneg hX hint hs y) (transitionDensity_nonneg hX hint ht (z - y)))),
      ENNReal.toReal_ofReal (transitionDensity_nonneg hX hint (add_pos hs ht) z)] at hreal
    exact hreal
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hbound_range : BddAbove (Set.range fun y => ‖transitionDensity X P t y‖) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨y, rfl⟩
    change ‖transitionDensity X P t y‖ ≤ M
    rw [Real.norm_eq_abs, abs_of_nonneg (transitionDensity_nonneg hX hint ht y)]
    exact hM t le_rfl y
  have hconv_cont : Continuous convVal := by
    have h := hbound_range.continuous_convolution_right_of_integrable L
      (integrable_transitionDensity hint hs) (continuous_transitionDensity hint ht)
    exact h
  have hpoint := (Continuous.ae_eq_iff_eq volume hconv_cont
    (continuous_transitionDensity hint (add_pos hs ht))).mp hconv_real
  exact (congrFun hpoint x).symm

end LevyMaps
