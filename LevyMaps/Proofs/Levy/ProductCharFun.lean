module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Products of characteristic functions of a bounded centred variable

For a bounded function `H` on `[0,1]` with integral zero, the product over `i` of the characteristic
functions of `H` at `x i` depends asymptotically only on the energy `∑ x i ^ 2` and on the entries that
do not tend to zero.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Filter Topology MeasureTheory

/-- The characteristic function of `H` under the uniform law on `[0,1]`. -/
def unitCharFun (H : ℝ → ℝ) (x : ℝ) : ℂ := ∫ v in (0 : ℝ)..1, Complex.exp (((x * H v : ℝ) : ℂ) * Complex.I)

private lemma intervalIntegrable_real_of_measurable_bound {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ v, |f v| ≤ C) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := C) measure_Icc_lt_top.ne hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun v => by
    simpa [Real.norm_eq_abs] using hC v)

private lemma intervalIntegrable_complex_of_measurable_bound {f : ℝ → ℂ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ v, ‖f v‖ ≤ C) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := C) measure_Icc_lt_top.ne hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall hC

private lemma unitCharFun_arg_measurable (H : ℝ → ℝ) (hH : Measurable H) (x : ℝ) :
    Measurable (fun v : ℝ => ((x * H v : ℝ) : ℂ) * Complex.I) := by
  have h1 : Measurable (fun v : ℝ => x * H v) := measurable_const.mul hH
  exact (Complex.continuous_ofReal.measurable.comp h1).mul measurable_const

private lemma unitCharFun_exp_measurable (H : ℝ → ℝ) (hH : Measurable H) (x : ℝ) :
    Measurable (fun v : ℝ => Complex.exp (((x * H v : ℝ) : ℂ) * Complex.I)) :=
  Complex.continuous_exp.measurable.comp (unitCharFun_arg_measurable H hH x)

private lemma unitCharFun_exp_integrable (H : ℝ → ℝ) (hH : Measurable H) (x : ℝ) :
    IntervalIntegrable (fun v : ℝ => Complex.exp (((x * H v : ℝ) : ℂ) * Complex.I)) volume 0 1 := by
  apply intervalIntegrable_complex_of_measurable_bound (unitCharFun_exp_measurable H hH x)
    (C := 1)
  intro v
  rw [Complex.norm_exp]
  simp

private lemma norm_unitCharFun_le_one (H : ℝ → ℝ) (x : ℝ) :
    ‖unitCharFun H x‖ ≤ 1 := by
  unfold unitCharFun
  have hpoint : ∀ v ∈ Set.uIoc (0 : ℝ) 1,
      ‖Complex.exp (((x * H v : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
    intro v hv
    rw [Complex.norm_exp]
    simp
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  simpa using h

private lemma norm_exp_I_mul_sub_exp_I_mul_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ 2 * |a - b| := by
  have hsub : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 1
    push_cast
    ring_nf
  rw [hsub, norm_mul]
  have hn : ‖Complex.exp ((b : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hn, one_mul]
  by_cases h : |a - b| ≤ 1
  · have hw' : ‖(((a - b : ℝ) : ℂ) * Complex.I)‖ = |a - b| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hw : ‖(((a - b : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
      rwa [hw']
    have hle := Complex.norm_exp_sub_one_le hw
    rwa [hw'] at hle
  · have hgt : 1 < |a - b| := lt_of_not_ge h
    have hnorm : ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
      calc
        ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖
            ≤ ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
        _ = 2 := by
          rw [Complex.norm_exp]
          norm_num
    linarith

private lemma norm_unitCharFun_sub_unitCharFun_le {H : ℝ → ℝ} (hH : Measurable H)
    {M : ℝ} (hM : ∀ v, |H v| ≤ M) (x y : ℝ) :
    ‖unitCharFun H x - unitCharFun H y‖ ≤ 2 * M * |x - y| := by
  have hM0 : 0 ≤ M := (abs_nonneg (H 0)).trans (hM 0)
  have hIx := unitCharFun_exp_integrable H hH x
  have hIy := unitCharFun_exp_integrable H hH y
  unfold unitCharFun
  rw [← intervalIntegral.integral_sub hIx hIy]
  have hpoint : ∀ v ∈ Set.uIoc (0 : ℝ) 1,
      ‖Complex.exp (((x * H v : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((y * H v : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * M * |x - y| := by
    intro v hv
    have h := norm_exp_I_mul_sub_exp_I_mul_le (x * H v) (y * H v)
    have hdiff : |x * H v - y * H v| = |x - y| * |H v| := by
      rw [← sub_mul, abs_mul]
    rw [hdiff] at h
    have hHv : |H v| ≤ M := hM v
    have hxy0 : 0 ≤ |x - y| := abs_nonneg _
    calc
      ‖Complex.exp (((x * H v : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((y * H v : ℝ) : ℂ) * Complex.I)‖
          ≤ 2 * (|x - y| * |H v|) := h
      _ ≤ 2 * (|x - y| * M) := by
        gcongr
      _ = 2 * M * |x - y| := by ring
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  simpa using hInt

private lemma abs_exp_neg_sub_one_add_le {a : ℝ} (ha : 0 ≤ a) :
    |Real.exp (-a) - 1 + a| ≤ a ^ 2 / 2 := by
  have hlow : 1 - a ≤ Real.exp (-a) := Real.one_sub_le_exp_neg a
  have hpos : 0 ≤ Real.exp (-a) - 1 + a := by linarith
  have hup : Real.exp (-a) ≤ 1 - a + a ^ 2 / 2 := by
    let q : ℝ := 1 - a + a ^ 2 / 2
    have hqpos : 0 < q := by
      dsimp [q]
      nlinarith [sq_nonneg (a - 1)]
    have hquad : 1 + a + a ^ 2 / 2 ≤ Real.exp a := Real.quadratic_le_exp_of_nonneg ha
    have hprod : 1 ≤ q * Real.exp a := by
      have hle := mul_le_mul_of_nonneg_left hquad hqpos.le
      have hident : q * (1 + a + a ^ 2 / 2) = 1 + a ^ 4 / 4 := by
        dsimp [q]
        ring
      have ha4 : 0 ≤ a ^ 4 / 4 := div_nonneg (pow_nonneg ha 4) (by norm_num)
      linarith
    have hinv : (Real.exp a)⁻¹ ≤ q := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos a)]
      exact hprod
    simpa [Real.exp_neg, q] using hinv
  rw [abs_of_nonneg hpos]
  linarith

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  rcases le_total a b with hab | hba
  · have hnonneg : 0 ≤ Real.exp (-a) - Real.exp (-b) := by
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    rw [abs_of_nonneg hnonneg, abs_of_nonpos (sub_nonpos.mpr hab), show -(a - b) = b - a by ring]
    have hfactor : Real.exp (-a) - Real.exp (-b) =
        Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    rw [hfactor]
    have hfa0 : 0 ≤ Real.exp (-a) := Real.exp_nonneg _
    have hfa1 : Real.exp (-a) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have hstep0 : 0 ≤ 1 - Real.exp (-(b - a)) := by
      have h1 : Real.exp (-(b - a)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      linarith
    calc
      Real.exp (-a) * (1 - Real.exp (-(b - a)))
          ≤ 1 * (1 - Real.exp (-(b - a))) := by
            exact mul_le_mul_of_nonneg_right hfa1 hstep0
      _ = 1 - Real.exp (-(b - a)) := by rw [one_mul]
      _ ≤ b - a := by
            have := Real.one_sub_le_exp_neg (b - a)
            linarith
  · have hnonneg : 0 ≤ Real.exp (-b) - Real.exp (-a) := by
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    rw [abs_sub_comm, abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hba)]
    have hfactor : Real.exp (-b) - Real.exp (-a) =
        Real.exp (-b) * (1 - Real.exp (-(a - b))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    rw [hfactor]
    have hfb1 : Real.exp (-b) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have hstep0 : 0 ≤ 1 - Real.exp (-(a - b)) := by
      have h1 : Real.exp (-(a - b)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      linarith
    calc
      Real.exp (-b) * (1 - Real.exp (-(a - b)))
          ≤ 1 * (1 - Real.exp (-(a - b))) := by
            exact mul_le_mul_of_nonneg_right hfb1 hstep0
      _ = 1 - Real.exp (-(a - b)) := by rw [one_mul]
      _ ≤ a - b := by
            have := Real.one_sub_le_exp_neg (a - b)
            linarith

private lemma taylorConst_nonneg {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ M ^ 3 * Real.exp M + M ^ 4 / 8 + 1 := by
  have h3 : 0 ≤ M ^ 3 := pow_nonneg hM 3
  have h4 : 0 ≤ M ^ 4 / 8 := div_nonneg (pow_nonneg hM 4) (by norm_num)
  have he : 0 ≤ Real.exp M := Real.exp_nonneg M
  positivity

private lemma one_le_taylorConst {M : ℝ} (hM : 0 ≤ M) :
    1 ≤ M ^ 3 * Real.exp M + M ^ 4 / 8 + 1 := by
  have h3 : 0 ≤ M ^ 3 * Real.exp M := mul_nonneg (pow_nonneg hM 3) (Real.exp_nonneg M)
  have h4 : 0 ≤ M ^ 4 / 8 := div_nonneg (pow_nonneg hM 4) (by norm_num)
  linarith

private lemma norm_unitCharFun_sub_exp_neg_mul_le {H : ℝ → ℝ} (hH : Measurable H)
    {M : ℝ} (hM : ∀ v, |H v| ≤ M)
    (h0 : ∫ v in (0 : ℝ)..1, H v = 0) {x : ℝ} (hx : |x| ≤ 1) :
    ‖unitCharFun H x -
        Complex.exp (-(((x ^ 2 * (∫ v in (0 : ℝ)..1, H v ^ 2) / 2 : ℝ)) : ℂ))‖ ≤
      (M ^ 3 * Real.exp M + M ^ 4 / 8 + 1) * |x| ^ 3 := by
  let h2 : ℝ := ∫ v in (0 : ℝ)..1, H v ^ 2
  let a : ℝ := x ^ 2 * h2 / 2
  let w : ℝ → ℂ := fun v => (((x * H v : ℝ) : ℂ)) * Complex.I
  have hM0 : 0 ≤ M := (abs_nonneg (H 0)).trans (hM 0)
  have hH_int : IntervalIntegrable H volume 0 1 :=
    intervalIntegrable_real_of_measurable_bound hH hM
  have hH2_int : IntervalIntegrable (fun v => H v ^ 2) volume 0 1 := by
    apply intervalIntegrable_real_of_measurable_bound (hH.pow_const 2)
    intro v
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg (H v)) (hM v) 2
  have h2_nonneg : 0 ≤ h2 := by
    exact intervalIntegral.integral_nonneg zero_le_one (fun v _ => sq_nonneg (H v))
  have hh2_bound : h2 ≤ M ^ 2 := by
    have hpoint : ∀ v ∈ Set.uIoc (0 : ℝ) 1, ‖H v ^ 2‖ ≤ M ^ 2 := by
      intro v hv
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg (H v)) (hM v) 2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    have h' : |h2| ≤ M ^ 2 := by
      simpa [h2] using h
    simpa [abs_of_nonneg h2_nonneg] using h'
  have hw_meas : Measurable w := by
    dsimp [w]
    exact (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hH)).mul measurable_const
  have hw_bound : ∀ v, ‖w v‖ ≤ |x| * M := by
    intro v
    have hn : ‖w v‖ = |x * H v| := by
      simp [w, Complex.norm_real, Real.norm_eq_abs]
    rw [hn, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM v) (abs_nonneg x)
  have hw_intI : IntervalIntegrable w volume 0 1 :=
    intervalIntegrable_complex_of_measurable_bound hw_meas hw_bound
  have hw2_meas : Measurable (fun v => w v ^ 2 / 2) := (hw_meas.pow_const 2).div_const 2
  have hw2_bound : ∀ v, ‖w v ^ 2 / 2‖ ≤ (|x| * M) ^ 2 / 2 := by
    intro v
    rw [norm_div, norm_pow]
    norm_num
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg (w v)) (hw_bound v) 2) (by norm_num)
  have hw2_intI : IntervalIntegrable (fun v => w v ^ 2 / 2) volume 0 1 :=
    intervalIntegrable_complex_of_measurable_bound hw2_meas hw2_bound
  have hExp_intI : IntervalIntegrable (fun v => Complex.exp (w v)) volume 0 1 := by
    simpa [w] using unitCharFun_exp_integrable H hH x
  have hOne_intI : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) volume 0 1 :=
    intervalIntegrable_const
  have hw_int : ∫ v in (0 : ℝ)..1, w v = 0 := by
    have hEq : w = fun v => ((x : ℂ) * Complex.I) * ((H v : ℝ) : ℂ) := by
      funext v
      simp only [w]
      push_cast
      ring
    rw [hEq, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, h0]
    simp
  have hw2_int : ∫ v in (0 : ℝ)..1, w v ^ 2 / 2 = -(((a : ℝ) : ℂ)) := by
    have hEq : (fun v => w v ^ 2 / 2) = fun v => -(((x ^ 2 * (H v) ^ 2 / 2 : ℝ) : ℂ)) := by
      funext v
      simp only [w]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hEq, intervalIntegral.integral_neg, intervalIntegral.integral_ofReal]
    have hEq2 : (fun v => x ^ 2 * (H v) ^ 2 / 2) = fun v => (x ^ 2 / 2) * (H v) ^ 2 := by
      funext v
      ring
    rw [hEq2, intervalIntegral.integral_const_mul]
    change -(((x ^ 2 / 2) * h2 : ℝ) : ℂ) = -(((x ^ 2 * h2 / 2 : ℝ) : ℂ))
    have hring : (x ^ 2 / 2) * h2 = x ^ 2 * h2 / 2 := by ring
    rw [hring]
  have hpint : ∫ v in (0 : ℝ)..1, (1 + w v + w v ^ 2 / 2) = 1 - ((a : ℝ) : ℂ) := by
    have h12 : IntervalIntegrable (fun v => 1 + w v) volume 0 1 := hOne_intI.add hw_intI
    have hpoly : IntervalIntegrable (fun v => 1 + w v + w v ^ 2 / 2) volume 0 1 :=
      h12.add hw2_intI
    rw [intervalIntegral.integral_add h12 hw2_intI,
      intervalIntegral.integral_add hOne_intI hw_intI,
      intervalIntegral.integral_const, hw_int, hw2_int]
    simp
    ring
  have hφdiff : unitCharFun H x - (1 - ((a : ℝ) : ℂ)) =
      ∫ v in (0 : ℝ)..1, (Complex.exp (w v) - (1 + w v + w v ^ 2 / 2)) := by
    unfold unitCharFun
    have hpoly : IntervalIntegrable (fun v => 1 + w v + w v ^ 2 / 2) volume 0 1 :=
      (hOne_intI.add hw_intI).add hw2_intI
    rw [← hpint]
    exact (intervalIntegral.integral_sub hExp_intI hpoly).symm
  have hpoint : ∀ v ∈ Set.uIoc (0 : ℝ) 1,
      ‖Complex.exp (w v) - (1 + w v + w v ^ 2 / 2)‖ ≤
        (M ^ 3 * Real.exp M) * |x| ^ 3 := by
    intro v hv
    have hTaylor := Complex.norm_exp_sub_sum_le_norm_mul_exp (w v) 3
    have hsum : (∑ m ∈ Finset.range 3, (w v) ^ m / (m.factorial : ℂ)) =
        1 + w v + w v ^ 2 / 2 := by
      simp [Finset.sum_range_succ]
    rw [hsum] at hTaylor
    have hwnorm : ‖w v‖ = |x| * |H v| := by
      have hn : ‖w v‖ = |x * H v| := by
        simp [w, Complex.norm_real, Real.norm_eq_abs]
      rw [hn, abs_mul]
    have hwle1 : ‖w v‖ ≤ M := by
      rw [hwnorm]
      calc
        |x| * |H v| ≤ 1 * M := by
          exact mul_le_mul hx (hM v) (abs_nonneg _) zero_le_one
        _ = M := by rw [one_mul]
    have hwnorm_le : ‖w v‖ ≤ |x| * M := by
      rw [hwnorm]
      exact mul_le_mul_of_nonneg_left (hM v) (abs_nonneg x)
    have hpow : ‖w v‖ ^ 3 ≤ (|x| * M) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hwnorm_le 3
    have hexp : Real.exp ‖w v‖ ≤ Real.exp M := Real.exp_le_exp.mpr hwle1
    calc
      ‖Complex.exp (w v) - (1 + w v + w v ^ 2 / 2)‖
          ≤ ‖w v‖ ^ 3 * Real.exp ‖w v‖ := hTaylor
      _ ≤ (|x| * M) ^ 3 * Real.exp M := by
        exact mul_le_mul hpow hexp (Real.exp_nonneg _) (pow_nonneg (mul_nonneg (abs_nonneg x) hM0) 3)
      _ = (M ^ 3 * Real.exp M) * |x| ^ 3 := by ring
  have hFirst : ‖unitCharFun H x - (1 - ((a : ℝ) : ℂ))‖ ≤
      (M ^ 3 * Real.exp M) * |x| ^ 3 := by
    rw [hφdiff]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    simpa using h
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (mul_nonneg (sq_nonneg x) h2_nonneg) (by norm_num)
  have hSecondReal : ‖(1 - ((a : ℝ) : ℂ)) - Complex.exp (-((a : ℝ) : ℂ))‖ ≤ a ^ 2 / 2 := by
    have hExp : Complex.exp (-((a : ℝ) : ℂ)) = (Real.exp (-a) : ℂ) := by
      have hneg : -((a : ℝ) : ℂ) = ((-a : ℝ) : ℂ) := by push_cast; ring
      rw [hneg]
      exact (Complex.ofReal_exp (-a)).symm
    have hEq : (1 - ((a : ℝ) : ℂ)) - Complex.exp (-((a : ℝ) : ℂ)) =
        -(((Real.exp (-a) - 1 + a : ℝ) : ℂ)) := by
      rw [hExp]
      push_cast
      ring
    rw [hEq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact abs_exp_neg_sub_one_add_le ha_nonneg
  have hSecond : ‖(1 - ((a : ℝ) : ℂ)) - Complex.exp (-((a : ℝ) : ℂ))‖ ≤
      (M ^ 4 / 8) * |x| ^ 3 := by
    refine hSecondReal.trans ?_
    have ha_sq : a ^ 2 / 2 = x ^ 4 * h2 ^ 2 / 8 := by
      dsimp [a]
      ring
    rw [ha_sq]
    have hx4 : x ^ 4 = |x| ^ 4 := by
      have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      calc
        x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = (|x| ^ 2) ^ 2 := by rw [hsq]
        _ = |x| ^ 4 := by ring
    have hxpow : |x| ^ 4 ≤ |x| ^ 3 := by
      have h0 : 0 ≤ |x| := abs_nonneg x
      calc
        |x| ^ 4 = |x| ^ 3 * |x| := by ring
        _ ≤ |x| ^ 3 * 1 := by
          exact mul_le_mul_of_nonneg_left hx (pow_nonneg h0 3)
        _ = |x| ^ 3 := by rw [mul_one]
    have hh2sq : h2 ^ 2 ≤ M ^ 4 := by
      have h := pow_le_pow_left₀ h2_nonneg hh2_bound 2
      have hM4 : (M ^ 2) ^ 2 = M ^ 4 := by ring
      rwa [hM4] at h
    have hmul : |x| ^ 4 * h2 ^ 2 ≤ |x| ^ 3 * M ^ 4 :=
      mul_le_mul hxpow hh2sq (sq_nonneg h2) (pow_nonneg (abs_nonneg x) 3)
    calc
      x ^ 4 * h2 ^ 2 / 8 = |x| ^ 4 * h2 ^ 2 / 8 := by rw [hx4]
      _ ≤ |x| ^ 3 * M ^ 4 / 8 := div_le_div_of_nonneg_right hmul (by norm_num)
      _ = (M ^ 4 / 8) * |x| ^ 3 := by ring
  have htri : ‖unitCharFun H x - Complex.exp (-((a : ℝ) : ℂ))‖ ≤
      ‖unitCharFun H x - (1 - ((a : ℝ) : ℂ))‖ +
        ‖(1 - ((a : ℝ) : ℂ)) - Complex.exp (-((a : ℝ) : ℂ))‖ := by
    have hEq : unitCharFun H x - Complex.exp (-((a : ℝ) : ℂ)) =
        (unitCharFun H x - (1 - ((a : ℝ) : ℂ))) +
          ((1 - ((a : ℝ) : ℂ)) - Complex.exp (-((a : ℝ) : ℂ))) := by ring
    rw [hEq]
    exact norm_add_le _ _
  calc
    ‖unitCharFun H x - Complex.exp (-((a : ℝ) : ℂ))‖
        ≤ (M ^ 3 * Real.exp M) * |x| ^ 3 + (M ^ 4 / 8) * |x| ^ 3 :=
          htri.trans (add_le_add hFirst hSecond)
    _ ≤ (M ^ 3 * Real.exp M + M ^ 4 / 8 + 1) * |x| ^ 3 := by
      have hx3 : 0 ≤ |x| ^ 3 := pow_nonneg (abs_nonneg x) 3
      nlinarith


private lemma norm_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℂ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have ha_i : ‖a i‖ ≤ 1 := ha i (by simp)
      have hb_i : ‖b i‖ ≤ 1 := hb i (by simp)
      have ha_s : ∀ j ∈ s, ‖a j‖ ≤ 1 := fun j hj => ha j (by simp [hj])
      have hb_s : ∀ j ∈ s, ‖b j‖ ≤ 1 := fun j hj => hb j (by simp [hj])
      have hih := ih ha_s hb_s
      have hprod_b : ‖∏ j ∈ s, b j‖ ≤ 1 := by
        refine (Finset.norm_prod_le s b).trans ?_
        exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) hb_s
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      have hdecomp : a i * (∏ j ∈ s, a j) - b i * (∏ j ∈ s, b j) =
          a i * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j)) +
            (a i - b i) * (∏ j ∈ s, b j) := by ring
      rw [hdecomp]
      calc
        ‖a i * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j)) +
            (a i - b i) * (∏ j ∈ s, b j)‖
          ≤ ‖a i * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j))‖ +
              ‖(a i - b i) * (∏ j ∈ s, b j)‖ := norm_add_le _ _
        _ = ‖a i‖ * ‖(∏ j ∈ s, a j) - (∏ j ∈ s, b j)‖ +
              ‖a i - b i‖ * ‖∏ j ∈ s, b j‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖(∏ j ∈ s, a j) - (∏ j ∈ s, b j)‖ + ‖a i - b i‖ := by
            have h1 : ‖a i‖ * ‖(∏ j ∈ s, a j) - (∏ j ∈ s, b j)‖ ≤
                1 * ‖(∏ j ∈ s, a j) - (∏ j ∈ s, b j)‖ :=
              mul_le_mul_of_nonneg_right ha_i (norm_nonneg _)
            have h2 : ‖a i - b i‖ * ‖∏ j ∈ s, b j‖ ≤ ‖a i - b i‖ * 1 :=
              mul_le_mul_of_nonneg_left hprod_b (norm_nonneg _)
            calc
              _ ≤ 1 * ‖(∏ j ∈ s, a j) - (∏ j ∈ s, b j)‖ + ‖a i - b i‖ * 1 :=
                    add_le_add h1 h2
              _ = ‖(∏ j ∈ s, a j) - (∏ j ∈ s, b j)‖ + ‖a i - b i‖ := by ring
        _ ≤ ∑ j ∈ s, ‖a j - b j‖ + ‖a i - b i‖ := by
            exact add_le_add hih le_rfl
        _ = ‖a i - b i‖ + ∑ j ∈ s, ‖a j - b j‖ := by ring

private lemma prod_exp_neg_mul_sq_eq {ι : Type*} (s : Finset ι) (u : ι → ℝ) (c : ℝ) :
    (∏ i ∈ s, Complex.exp (-(((c * u i ^ 2 : ℝ)) : ℂ))) =
      Complex.exp (-(((c * ∑ i ∈ s, u i ^ 2 : ℝ)) : ℂ)) := by
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_neg_distrib]

private lemma card_filter_abs_lt_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) {δ K : ℝ} (hδ : 0 < δ) (hu : ∑ i, u i ^ 2 ≤ K) :
    ((Finset.univ.filter (fun i => δ < |u i|)).card : ℝ) ≤ K / δ ^ 2 := by
  let S : Finset ι := Finset.univ.filter (fun i => δ < |u i|)
  have hSsum : (S.card : ℝ) * δ ^ 2 ≤ ∑ i ∈ S, u i ^ 2 := by
    calc
      (S.card : ℝ) * δ ^ 2 = ∑ i ∈ S, δ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, u i ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hlt : δ < |u i| := by simpa [S] using hi
        have hsq : δ ^ 2 ≤ |u i| ^ 2 := pow_le_pow_left₀ hδ.le hlt.le 2
        simpa [sq_abs] using hsq
  have hsum_le : ∑ i ∈ S, u i ^ 2 ≤ ∑ i, u i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => sq_nonneg _)
  have hS : (S.card : ℝ) * δ ^ 2 ≤ K := hSsum.trans (hsum_le.trans hu)
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rwa [le_div_iff₀ hδ2]

private lemma card_bad_le {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → ℝ)
    {δ K : ℝ} (hδ : 0 < δ) (hu : ∑ i, u i ^ 2 ≤ K) (hv : ∑ i, v i ^ 2 ≤ K) :
    ((Finset.univ.filter (fun i => δ < |u i| ∨ δ < |v i|)).card : ℝ) ≤ 2 * K / δ ^ 2 := by
  let S : Finset ι := Finset.univ.filter (fun i => δ < |u i|)
  let T : Finset ι := Finset.univ.filter (fun i => δ < |v i|)
  have hS := card_filter_abs_lt_sq_le u hδ hu
  have hT := card_filter_abs_lt_sq_le v hδ hv
  have hunion : Finset.univ.filter (fun i => δ < |u i| ∨ δ < |v i|) = S ∪ T := by
    simp [S, T, Finset.filter_or]
  have hcard_nat : (Finset.univ.filter (fun i => δ < |u i| ∨ δ < |v i|)).card ≤
      S.card + T.card := by
    rw [hunion]
    exact Finset.card_union_le S T
  have hcard : ((Finset.univ.filter (fun i => δ < |u i| ∨ δ < |v i|)).card : ℝ) ≤
      (S.card : ℝ) + (T.card : ℝ) := by exact_mod_cast hcard_nat
  calc
    _ ≤ (S.card : ℝ) + (T.card : ℝ) := hcard
    _ ≤ K / δ ^ 2 + K / δ ^ 2 := add_le_add hS hT
    _ = 2 * K / δ ^ 2 := by ring

private lemma sum_abs_cube_le_of_le {ι : Type*} [Fintype ι] (s : Finset ι) (u : ι → ℝ) {δ K : ℝ}
    (hδ : 0 ≤ δ) (hle : ∀ i ∈ s, |u i| ≤ δ) (hu : ∑ i, u i ^ 2 ≤ K) :
    ∑ i ∈ s, |u i| ^ 3 ≤ δ * K := by
  have hterm : ∀ i ∈ s, |u i| ^ 3 ≤ δ * u i ^ 2 := by
    intro i hi
    have hui : |u i| ≤ δ := hle i hi
    have hsq : |u i| ^ 3 = |u i| * u i ^ 2 := by
      rw [show |u i| ^ 3 = |u i| * |u i| ^ 2 by ring, sq_abs]
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hui (sq_nonneg _)
  calc
    ∑ i ∈ s, |u i| ^ 3 ≤ ∑ i ∈ s, δ * u i ^ 2 := Finset.sum_le_sum hterm
    _ = δ * ∑ i ∈ s, u i ^ 2 := by rw [Finset.mul_sum]
    _ ≤ δ * ∑ i, u i ^ 2 := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => sq_nonneg _))
        hδ
    _ ≤ δ * K := mul_le_mul_of_nonneg_left hu hδ

private lemma complex_exp_neg_ofReal (r : ℝ) :
    Complex.exp (-((r : ℝ) : ℂ)) = (Real.exp (-r) : ℂ) := by
  have hneg : -((r : ℝ) : ℂ) = ((-r : ℝ) : ℂ) := by push_cast; ring
  rw [hneg]
  exact (Complex.ofReal_exp (-r)).symm

private lemma norm_complex_exp_neg_real_le_one {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.exp (-((r : ℝ) : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  simp only [Complex.neg_re, Complex.ofReal_re]
  exact Real.exp_le_one_iff.mpr (by linarith)

private lemma norm_exp_neg_real_sub_le {c A B : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ‖Complex.exp (-(((c * A : ℝ)) : ℂ)) - Complex.exp (-(((c * B : ℝ)) : ℂ))‖ ≤
      c * |A - B| := by
  have hreal := abs_exp_neg_sub_exp_neg_le (mul_nonneg hc hA) (mul_nonneg hc hB)
  have h1 : Complex.exp (-(((c * A : ℝ)) : ℂ)) = (Real.exp (-(c * A)) : ℂ) :=
    complex_exp_neg_ofReal (c * A)
  have h2 : Complex.exp (-(((c * B : ℝ)) : ℂ)) = (Real.exp (-(c * B)) : ℂ) :=
    complex_exp_neg_ofReal (c * B)
  have hnorm : ‖Complex.exp (-(((c * A : ℝ)) : ℂ)) - Complex.exp (-(((c * B : ℝ)) : ℂ))‖ =
      |Real.exp (-(c * A)) - Real.exp (-(c * B))| := by
    rw [h1, h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  calc
    |Real.exp (-(c * A)) - Real.exp (-(c * B))| ≤ |c * A - c * B| := hreal
    _ = c * |A - B| := by rw [← mul_sub, abs_mul, abs_of_nonneg hc]


private lemma norm_prod_unitCharFun_sub_P_le {H : ℝ → ℝ} (hH : Measurable H)
    {M : ℝ} (hM : ∀ v, |H v| ≤ M) (h0 : ∫ v in (0 : ℝ)..1, H v = 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (J : Finset ι)
    {δ K : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu_sq : ∑ i, u i ^ 2 ≤ K)
    (hgood : ∀ i, i ∉ J → |u i| ≤ δ) :
    ‖(∏ i, unitCharFun H (u i)) -
        (∏ i ∈ J, unitCharFun H (u i)) *
          Complex.exp (-(((((∫ v in (0 : ℝ)..1, H v ^ 2) / 2) *
            ∑ i ∈ Jᶜ, u i ^ 2 : ℝ)) : ℂ))‖
      ≤ (M ^ 3 * Real.exp M + M ^ 4 / 8 + 1) * δ * K := by
  let h2 : ℝ := ∫ v in (0 : ℝ)..1, H v ^ 2
  let c : ℝ := h2 / 2
  have hM0 : 0 ≤ M := (abs_nonneg (H 0)).trans (hM 0)
  have h2_nonneg : 0 ≤ h2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun v _ => sq_nonneg (H v))
  have hc_nonneg : 0 ≤ c := by dsimp [c]; linarith
  let g : ι → ℂ := fun i =>
    if i ∈ J then unitCharFun H (u i)
    else Complex.exp (-(((c * u i ^ 2 : ℝ)) : ℂ))
  have hg_norm : ∀ i ∈ (Finset.univ : Finset ι), ‖g i‖ ≤ 1 := by
    intro i hi
    by_cases hJ : i ∈ J
    · simp [g, hJ, norm_unitCharFun_le_one H (u i)]
    · simp only [g, ite_eq_right hJ]
      exact norm_complex_exp_neg_real_le_one (mul_nonneg hc_nonneg (sq_nonneg _))
  have hφ_norm : ∀ i ∈ (Finset.univ : Finset ι), ‖unitCharFun H (u i)‖ ≤ 1 :=
    fun i _ => norm_unitCharFun_le_one H (u i)
  have hD := norm_prod_sub_prod_le (Finset.univ : Finset ι) (fun i => unitCharFun H (u i)) g
    hφ_norm hg_norm
  have hzeroJ : ∑ i ∈ J, ‖unitCharFun H (u i) - g i‖ = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [g, hi]
  have hsum_eq : ∑ i, ‖unitCharFun H (u i) - g i‖ =
      ∑ i ∈ Jᶜ, ‖unitCharFun H (u i) - g i‖ := by
    rw [← Finset.sum_add_sum_compl J (fun i => ‖unitCharFun H (u i) - g i‖),
      hzeroJ, zero_add]
  have hsum_bound : ∑ i ∈ Jᶜ, ‖unitCharFun H (u i) - g i‖ ≤
      (M ^ 3 * Real.exp M + M ^ 4 / 8 + 1) * δ * K := by
    have hterm : ∀ i ∈ Jᶜ, ‖unitCharFun H (u i) - g i‖ ≤
        (M ^ 3 * Real.exp M + M ^ 4 / 8 + 1) * |u i| ^ 3 := by
      intro i hi
      have hnot : i ∉ J := Finset.mem_compl.mp hi
      have hu_le_delta : |u i| ≤ δ := hgood i hnot
      have hu_le_one : |u i| ≤ 1 := hu_le_delta.trans hδ1
      have hargC : -(((c * u i ^ 2 : ℝ)) : ℂ) =
          -((u i ^ 2 * (∫ v in (0 : ℝ)..1, H v ^ 2) / 2 : ℝ) : ℂ) := by
        rw [show c * u i ^ 2 = u i ^ 2 * (∫ v in (0 : ℝ)..1, H v ^ 2) / 2 by
          dsimp [c, h2]
          ring]
      have ht := norm_unitCharFun_sub_exp_neg_mul_le hH hM h0 hu_le_one (x := u i)
      rw [show g i = Complex.exp (-(((c * u i ^ 2 : ℝ)) : ℂ)) by simp [g, hnot], hargC]
      exact ht
    have h1 : ∑ i ∈ Jᶜ, ‖unitCharFun H (u i) - g i‖ ≤
        ∑ i ∈ Jᶜ, (M ^ 3 * Real.exp M + M ^ 4 / 8 + 1) * |u i| ^ 3 :=
      Finset.sum_le_sum hterm
    have h2 := sum_abs_cube_le_of_le (Jᶜ) u hδ.le
      (fun i hi => hgood i (Finset.mem_compl.mp hi)) hu_sq
    calc
      ∑ i ∈ Jᶜ, ‖unitCharFun H (u i) - g i‖
          ≤ ∑ i ∈ Jᶜ, (M ^ 3 * Real.exp M + M ^ 4 / 8 + 1) * |u i| ^ 3 := h1
      _ = (M ^ 3 * Real.exp M + M ^ 4 / 8 + 1) * ∑ i ∈ Jᶜ, |u i| ^ 3 := by
            rw [Finset.mul_sum]
      _ ≤ (M ^ 3 * Real.exp M + M ^ 4 / 8 + 1) * (δ * K) := by
            exact mul_le_mul_of_nonneg_left h2 (by
              have h3 : 0 ≤ M ^ 3 * Real.exp M :=
                mul_nonneg (pow_nonneg hM0 3) (Real.exp_nonneg M)
              have h4 : 0 ≤ M ^ 4 / 8 := div_nonneg (pow_nonneg hM0 4) (by norm_num)
              linarith)
      _ = (M ^ 3 * Real.exp M + M ^ 4 / 8 + 1) * δ * K := by ring
  have hprod_split : (∏ i, g i) = (∏ i ∈ J, g i) * (∏ i ∈ Jᶜ, g i) :=
    (Finset.prod_mul_prod_compl J g).symm
  have hprodJ : (∏ i ∈ J, g i) = ∏ i ∈ J, unitCharFun H (u i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [g, hi]
  have hprodC : (∏ i ∈ Jᶜ, g i) =
      Complex.exp (-((((c * ∑ i ∈ Jᶜ, u i ^ 2 : ℝ)) : ℂ))) := by
    have hpoint : ∀ i ∈ Jᶜ, g i = Complex.exp (-(((c * u i ^ 2 : ℝ)) : ℂ)) := by
      intro i hi
      have hnot : i ∉ J := Finset.mem_compl.mp hi
      simp [g, hnot]
    rw [Finset.prod_congr rfl hpoint]
    exact prod_exp_neg_mul_sq_eq (Jᶜ) u c
  have hprod_g_eq : (∏ i, g i) =
      (∏ i ∈ J, unitCharFun H (u i)) *
        Complex.exp (-(((((∫ v in (0 : ℝ)..1, H v ^ 2) / 2) *
          ∑ i ∈ Jᶜ, u i ^ 2 : ℝ)) : ℂ)) := by
    rw [hprod_split, hprodJ, hprodC]
  rw [← hprod_g_eq]
  exact hD.trans (hsum_eq.trans_le hsum_bound)

/-- If two rows with bounded energies have asymptotically equal energies and uniformly close entries,
the products of the characteristic functions of a bounded centred function at their entries are
asymptotically equal. -/
theorem tendsto_prod_unitCharFun_sub {H : ℝ → ℝ} (hH : Measurable H) {M : ℝ} (hM : ∀ v, |H v| ≤ M)
    (h0 : ∫ v in (0 : ℝ)..1, H v = 0) {m : ℕ → ℕ} (x y : ∀ n, Fin (m n) → ℝ) {K : ℝ}
    (hx : ∀ n, ∑ i, x n i ^ 2 ≤ K) (hy : ∀ n, ∑ i, y n i ^ 2 ≤ K)
    (hsq : Tendsto (fun n => ∑ i, x n i ^ 2 - ∑ i, y n i ^ 2) atTop (𝓝 0))
    (hxy : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |x n i - y n i| ≤ ε) :
    Tendsto (fun n => ∏ i, unitCharFun H (x n i) - ∏ i, unitCharFun H (y n i)) atTop (𝓝 0) := by
  let C : ℝ := M ^ 3 * Real.exp M + M ^ 4 / 8 + 1
  let h2 : ℝ := ∫ v in (0 : ℝ)..1, H v ^ 2
  let c : ℝ := h2 / 2
  have hM0 : 0 ≤ M := (abs_nonneg (H 0)).trans (hM 0)
  have hK0 : 0 ≤ K :=
    le_trans (Finset.sum_nonneg (fun i _ => sq_nonneg (x 0 i))) (hx 0)
  have hC1 : 1 ≤ C := by
    dsimp [C]
    exact one_le_taylorConst hM0
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have h2_nonneg : 0 ≤ h2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun v _ => sq_nonneg (H v))
  have hc_nonneg : 0 ≤ c := by dsimp [c]; linarith
  have h2_le : h2 ≤ M ^ 2 := by
    have hpoint : ∀ v ∈ Set.uIoc (0 : ℝ) 1, ‖H v ^ 2‖ ≤ M ^ 2 := by
      intro v hv
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg (H v)) (hM v) 2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    have h' : |h2| ≤ M ^ 2 := by simpa [h2] using h
    simpa [abs_of_nonneg h2_nonneg] using h'
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min 1 (ε / (4 * C * (K + 1)))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    apply lt_min zero_lt_one
    have hK1 : 0 < K + 1 := by linarith
    positivity
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le : δ ≤ ε / (4 * C * (K + 1)) := min_le_right _ _
  have hδK : 2 * C * δ * K ≤ ε / 2 := by
    have hfac : 0 ≤ 2 * C * K := by positivity
    have hK1 : 0 < K + 1 := by linarith
    have hden : 0 < 4 * C * (K + 1) := by positivity
    calc
      2 * C * δ * K = (2 * C * K) * δ := by ring
      _ ≤ (2 * C * K) * (ε / (4 * C * (K + 1))) :=
            mul_le_mul_of_nonneg_left hδ_le hfac
      _ = (ε / 2) * (K / (K + 1)) := by
            field_simp [ne_of_gt hCpos, ne_of_gt hK1]
            ring
      _ ≤ ε / 2 := by
            have hratio : K / (K + 1) ≤ 1 := by
              rw [div_le_one hK1]
              linarith
            nlinarith [hε.le]
  let Q : ℝ := 2 * K / δ ^ 2
  have hQ_nonneg : 0 ≤ Q := by
    dsimp [Q]
    exact div_nonneg (mul_nonneg (by norm_num) hK0) (sq_nonneg δ)
  let D : ℝ := Q * (2 * M) + (M ^ 2 / 2) * Q * (2 * Real.sqrt K)
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    have hsqrt : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
    have hM2 : 0 ≤ M ^ 2 / 2 := div_nonneg (sq_nonneg M) (by norm_num)
    positivity
  let ηs : ℝ := (ε / 4) / (M ^ 2 / 2 + 1)
  let η : ℝ := (ε / 4) / (D + 1)
  have hηs_pos : 0 < ηs := by
    dsimp [ηs]
    have hden : 0 < M ^ 2 / 2 + 1 := by positivity
    positivity
  have hη_pos : 0 < η := by
    dsimp [η]
    have hden : 0 < D + 1 := by linarith
    positivity
  have hsq_event : ∀ᶠ n in Filter.atTop,
      |(∑ i, x n i ^ 2) - (∑ i, y n i ^ 2)| < ηs := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsq ηs hηs_pos
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn => by
      have h := hN n hn
      simpa [Real.dist_eq] using h⟩
  have hxy_event : ∀ᶠ n in Filter.atTop, ∀ i, |x n i - y n i| ≤ η := hxy η hη_pos
  let J : (n : ℕ) → Finset (Fin (m n)) := fun n =>
    Finset.univ.filter (fun i => δ < |x n i| ∨ δ < |y n i|)
  let Ax : ℕ → ℝ := fun n => ∑ i ∈ (J n)ᶜ, x n i ^ 2
  let By : ℕ → ℝ := fun n => ∑ i ∈ (J n)ᶜ, y n i ^ 2
  let Px : ℕ → ℂ := fun n =>
    (∏ i ∈ J n, unitCharFun H (x n i)) *
      Complex.exp (-((((c * Ax n : ℝ)) : ℂ)))
  let Py : ℕ → ℂ := fun n =>
    (∏ i ∈ J n, unitCharFun H (y n i)) *
      Complex.exp (-((((c * By n : ℝ)) : ℂ)))
  have hP_event : ∀ᶠ n in Filter.atTop, ‖Px n - Py n‖ < ε / 2 := by
    filter_upwards [hsq_event, hxy_event] with n hsqn hclose
    let Jn : Finset (Fin (m n)) := J n
    let Sx : ℝ := ∑ i, x n i ^ 2
    let Sy : ℝ := ∑ i, y n i ^ 2
    let An : ℝ := Ax n
    let Bn : ℝ := By n
    have hcardJ : (Jn.card : ℝ) ≤ Q := by
      dsimp [Jn, J, Q]
      exact card_bad_le (x n) (y n) hδ_pos (hx n) (hy n)
    have hAx : An + ∑ i ∈ Jn, x n i ^ 2 = Sx := by
      dsimp [An, Ax, Sx, Jn]
      rw [add_comm]
      exact Finset.sum_add_sum_compl (J n) (fun i => x n i ^ 2)
    have hBy : Bn + ∑ i ∈ Jn, y n i ^ 2 = Sy := by
      dsimp [Bn, By, Sy, Jn]
      rw [add_comm]
      exact Finset.sum_add_sum_compl (J n) (fun i => y n i ^ 2)
    have hx_sqrt : ∀ i, |x n i| ≤ Real.sqrt K := by
      intro i
      have hsingle : x n i ^ 2 ≤ Sx := by
        dsimp [Sx]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (x n j)) (Finset.mem_univ i)
      have hleK : x n i ^ 2 ≤ K := hsingle.trans (hx n)
      have hsq : x n i ^ 2 ≤ (Real.sqrt K) ^ 2 := by rwa [Real.sq_sqrt hK0]
      exact abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg K)
    have hy_sqrt : ∀ i, |y n i| ≤ Real.sqrt K := by
      intro i
      have hsingle : y n i ^ 2 ≤ Sy := by
        dsimp [Sy]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (y n j)) (Finset.mem_univ i)
      have hleK : y n i ^ 2 ≤ K := hsingle.trans (hy n)
      have hsq : y n i ^ 2 ≤ (Real.sqrt K) ^ 2 := by rwa [Real.sq_sqrt hK0]
      exact abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg K)
    have hsum_sqdiff : ∑ i ∈ Jn, |x n i ^ 2 - y n i ^ 2| ≤
        (Jn.card : ℝ) * (2 * Real.sqrt K * η) := by
      calc
        ∑ i ∈ Jn, |x n i ^ 2 - y n i ^ 2| ≤
            ∑ i ∈ Jn, 2 * Real.sqrt K * η := by
          apply Finset.sum_le_sum
          intro i hi
          have hfact : x n i ^ 2 - y n i ^ 2 =
              (x n i - y n i) * (x n i + y n i) := by ring
          rw [hfact, abs_mul]
          have hsum_abs : |x n i + y n i| ≤ |x n i| + |y n i| := abs_add_le _ _
          have htwo : |x n i + y n i| ≤ 2 * Real.sqrt K := by
            linarith [hx_sqrt i, hy_sqrt i]
          have h1 : |x n i - y n i| * |x n i + y n i| ≤
              η * (2 * Real.sqrt K) :=
            mul_le_mul (hclose i) htwo (abs_nonneg _) hη_pos.le
          calc
            |x n i - y n i| * |x n i + y n i| ≤ η * (2 * Real.sqrt K) := h1
            _ = 2 * Real.sqrt K * η := by ring
        _ = (Jn.card : ℝ) * (2 * Real.sqrt K * η) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hA_diff : An - Bn = (Sx - Sy) - ∑ i ∈ Jn, (x n i ^ 2 - y n i ^ 2) := by
      rw [Finset.sum_sub_distrib]
      linarith
    have hA_abs : |An - Bn| ≤ |Sx - Sy| + (Jn.card : ℝ) * (2 * Real.sqrt K * η) := by
      calc
        |An - Bn| = |(Sx - Sy) + (-(∑ i ∈ Jn, (x n i ^ 2 - y n i ^ 2)))| := by
          rw [hA_diff]
          ring_nf
        _ ≤ |Sx - Sy| + |-(∑ i ∈ Jn, (x n i ^ 2 - y n i ^ 2))| := abs_add_le _ _
        _ = |Sx - Sy| + |∑ i ∈ Jn, (x n i ^ 2 - y n i ^ 2)| := by rw [abs_neg]
        _ ≤ |Sx - Sy| + ∑ i ∈ Jn, |x n i ^ 2 - y n i ^ 2| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ |Sx - Sy| + (Jn.card : ℝ) * (2 * Real.sqrt K * η) := by
          gcongr
    have hprodJ_bound :
        ‖(∏ i ∈ Jn, unitCharFun H (x n i)) -
            (∏ i ∈ Jn, unitCharFun H (y n i))‖ ≤
          ((Jn.card : ℝ) * (2 * M)) * η := by
      have h1 := norm_prod_sub_prod_le Jn
        (fun i => unitCharFun H (x n i)) (fun i => unitCharFun H (y n i))
        (fun i _ => norm_unitCharFun_le_one H _)
        (fun i _ => norm_unitCharFun_le_one H _)
      refine h1.trans ?_
      have hsum : ∑ i ∈ Jn, ‖unitCharFun H (x n i) - unitCharFun H (y n i)‖ ≤
          ∑ i ∈ Jn, 2 * M * η := by
        apply Finset.sum_le_sum
        intro i hi
        exact (norm_unitCharFun_sub_unitCharFun_le hH hM (x n i) (y n i)).trans
          (mul_le_mul_of_nonneg_left (hclose i) (by nlinarith [hM0]))
      refine hsum.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      ring_nf
      exact le_rfl
    have hPxJ_norm : ‖∏ i ∈ Jn, unitCharFun H (x n i)‖ ≤ 1 := by
      refine (Finset.norm_prod_le Jn (fun i => unitCharFun H (x n i))).trans ?_
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
        (fun i _ => norm_unitCharFun_le_one H _)
    have hEy_norm : ‖Complex.exp (-((((c * Bn : ℝ)) : ℂ)))‖ ≤ 1 := by
      apply norm_complex_exp_neg_real_le_one
      exact mul_nonneg hc_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    have hExp_diff :
        ‖Complex.exp (-((((c * An : ℝ)) : ℂ))) -
            Complex.exp (-((((c * Bn : ℝ)) : ℂ)))‖ ≤
          c * |Sx - Sy| + c * ((Jn.card : ℝ) * (2 * Real.sqrt K * η)) := by
      have hAn_nonneg : 0 ≤ An := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have hBn_nonneg : 0 ≤ Bn := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have h := (norm_exp_neg_real_sub_le hc_nonneg hAn_nonneg hBn_nonneg).trans
        (mul_le_mul_of_nonneg_left hA_abs hc_nonneg)
      exact h.trans_eq (mul_add c _ _)
    have hP_bound2 :
        ‖Px n - Py n‖ ≤ D * η + (M ^ 2 / 2) * ηs := by
      have hPx_decomp : Px n - Py n =
          (∏ i ∈ Jn, unitCharFun H (x n i)) *
              (Complex.exp (-((((c * An : ℝ)) : ℂ))) -
                Complex.exp (-((((c * Bn : ℝ)) : ℂ)))) +
            ((∏ i ∈ Jn, unitCharFun H (x n i)) -
                (∏ i ∈ Jn, unitCharFun H (y n i))) *
              Complex.exp (-((((c * Bn : ℝ)) : ℂ))) := by
        dsimp [Px, Py, Jn, An, Bn]
        ring
      have hstep :
          ‖Px n - Py n‖ ≤
            ‖Complex.exp (-((((c * An : ℝ)) : ℂ))) -
                Complex.exp (-((((c * Bn : ℝ)) : ℂ)))‖ +
              ‖(∏ i ∈ Jn, unitCharFun H (x n i)) -
                (∏ i ∈ Jn, unitCharFun H (y n i))‖ := by
        rw [hPx_decomp]
        calc
          ‖(∏ i ∈ Jn, unitCharFun H (x n i)) *
                (Complex.exp (-((((c * An : ℝ)) : ℂ))) -
                  Complex.exp (-((((c * Bn : ℝ)) : ℂ)))) +
              ((∏ i ∈ Jn, unitCharFun H (x n i)) -
                  (∏ i ∈ Jn, unitCharFun H (y n i))) *
                Complex.exp (-((((c * Bn : ℝ)) : ℂ)))‖
              ≤ ‖(∏ i ∈ Jn, unitCharFun H (x n i)) *
                    (Complex.exp (-((((c * An : ℝ)) : ℂ))) -
                      Complex.exp (-((((c * Bn : ℝ)) : ℂ))))‖ +
                  ‖((∏ i ∈ Jn, unitCharFun H (x n i)) -
                      (∏ i ∈ Jn, unitCharFun H (y n i))) *
                    Complex.exp (-((((c * Bn : ℝ)) : ℂ)))‖ := norm_add_le _ _
          _ = ‖∏ i ∈ Jn, unitCharFun H (x n i)‖ *
                  ‖Complex.exp (-((((c * An : ℝ)) : ℂ))) -
                    Complex.exp (-((((c * Bn : ℝ)) : ℂ)))‖ +
                ‖(∏ i ∈ Jn, unitCharFun H (x n i)) -
                    (∏ i ∈ Jn, unitCharFun H (y n i))‖ *
                  ‖Complex.exp (-((((c * Bn : ℝ)) : ℂ)))‖ := by
                rw [norm_mul, norm_mul]
          _ ≤ 1 * ‖Complex.exp (-((((c * An : ℝ)) : ℂ))) -
                    Complex.exp (-((((c * Bn : ℝ)) : ℂ)))‖ +
                ‖(∏ i ∈ Jn, unitCharFun H (x n i)) -
                    (∏ i ∈ Jn, unitCharFun H (y n i))‖ * 1 := by
                have h1 := mul_le_mul_of_nonneg_right hPxJ_norm
                  (norm_nonneg (Complex.exp (-((((c * An : ℝ)) : ℂ))) -
                    Complex.exp (-((((c * Bn : ℝ)) : ℂ)))))
                have h2 := mul_le_mul_of_nonneg_left hEy_norm
                  (norm_nonneg ((∏ i ∈ Jn, unitCharFun H (x n i)) -
                    (∏ i ∈ Jn, unitCharFun H (y n i))))
                exact add_le_add h1 h2
          _ = ‖Complex.exp (-((((c * An : ℝ)) : ℂ))) -
                    Complex.exp (-((((c * Bn : ℝ)) : ℂ)))‖ +
                ‖(∏ i ∈ Jn, unitCharFun H (x n i)) -
                    (∏ i ∈ Jn, unitCharFun H (y n i))‖ := by ring
      have hcM2 : c ≤ M ^ 2 / 2 := by dsimp [c]; linarith
      have hM2_nonneg : 0 ≤ M ^ 2 / 2 := div_nonneg (sq_nonneg M) (by norm_num)
      have hsqrt_nonneg : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
      have hfirst : ((Jn.card : ℝ) * (2 * M)) * η ≤ Q * (2 * M) * η := by
        have hcM : (Jn.card : ℝ) * (2 * M) ≤ Q * (2 * M) :=
          mul_le_mul_of_nonneg_right hcardJ (by nlinarith [hM0])
        exact mul_le_mul_of_nonneg_right hcM hη_pos.le
      have hmid : c * |Sx - Sy| ≤ (M ^ 2 / 2) * ηs := by
        have h1 : c * |Sx - Sy| ≤ (M ^ 2 / 2) * |Sx - Sy| :=
          mul_le_mul_of_nonneg_right hcM2 (abs_nonneg _)
        have h2 : (M ^ 2 / 2) * |Sx - Sy| ≤ (M ^ 2 / 2) * ηs :=
          mul_le_mul_of_nonneg_left hsqn.le hM2_nonneg
        exact h1.trans h2
      have hthird : c * ((Jn.card : ℝ) * (2 * Real.sqrt K * η)) ≤
          (M ^ 2 / 2) * (Q * (2 * Real.sqrt K * η)) := by
        have h2sqrt : 0 ≤ 2 * Real.sqrt K * η := by positivity
        have hcardFactor : (Jn.card : ℝ) * (2 * Real.sqrt K * η) ≤
            Q * (2 * Real.sqrt K * η) :=
          mul_le_mul_of_nonneg_right hcardJ h2sqrt
        have hA_nonneg : 0 ≤ (Jn.card : ℝ) * (2 * Real.sqrt K * η) := by positivity
        exact mul_le_mul hcM2 hcardFactor hA_nonneg hM2_nonneg
      calc
        ‖Px n - Py n‖ ≤
            ‖Complex.exp (-((((c * An : ℝ)) : ℂ))) -
                Complex.exp (-((((c * Bn : ℝ)) : ℂ)))‖ +
              ‖(∏ i ∈ Jn, unitCharFun H (x n i)) -
                (∏ i ∈ Jn, unitCharFun H (y n i))‖ := hstep
        _ ≤ (c * |Sx - Sy| + c * ((Jn.card : ℝ) * (2 * Real.sqrt K * η))) +
              ((Jn.card : ℝ) * (2 * M)) * η := add_le_add hExp_diff hprodJ_bound
        _ ≤ ((M ^ 2 / 2) * ηs + (M ^ 2 / 2) * (Q * (2 * Real.sqrt K * η))) +
              Q * (2 * M) * η := add_le_add (add_le_add hmid hthird) hfirst
        _ = D * η + (M ^ 2 / 2) * ηs := by dsimp [D]; ring
    have hDη : D * η < ε / 4 := by
      have hden : 0 < D + 1 := by linarith
      have hratio : D / (D + 1) < 1 := (div_lt_one hden).mpr (by linarith)
      calc
        D * η = (ε / 4) * (D / (D + 1)) := by
          dsimp [η]
          field_simp [ne_of_gt hden]
        _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left hratio (by linarith)
        _ = ε / 4 := by ring
    have hMηs : (M ^ 2 / 2) * ηs < ε / 4 := by
      have hM2_nonneg : 0 ≤ M ^ 2 / 2 := div_nonneg (sq_nonneg M) (by norm_num)
      have hden : 0 < M ^ 2 / 2 + 1 := by linarith
      have hratio : (M ^ 2 / 2) / (M ^ 2 / 2 + 1) < 1 :=
        (div_lt_one hden).mpr (by linarith)
      calc
        (M ^ 2 / 2) * ηs = (ε / 4) * ((M ^ 2 / 2) / (M ^ 2 / 2 + 1)) := by
          dsimp [ηs]
          field_simp [ne_of_gt hden]
        _ < (ε / 4) * 1 := mul_lt_mul_of_pos_left hratio (by linarith)
        _ = ε / 4 := by ring
    have hsumlt : D * η + (M ^ 2 / 2) * ηs < ε / 2 := by
      linarith [hDη, hMηs]
    exact hP_bound2.trans_lt hsumlt
  have hgood_x : ∀ n i, i ∉ J n → |x n i| ≤ δ := by
    intro n i hi
    have hp : ¬ (δ < |x n i| ∨ δ < |y n i|) := by
      intro h
      exact hi (by dsimp [J]; simp [h])
    exact le_of_not_gt (fun hlt => hp (Or.inl hlt))
  have hgood_y : ∀ n i, i ∉ J n → |y n i| ≤ δ := by
    intro n i hi
    have hp : ¬ (δ < |x n i| ∨ δ < |y n i|) := by
      intro h
      exact hi (by dsimp [J]; simp [h])
    exact le_of_not_gt (fun hlt => hp (Or.inr hlt))
  have hprod_x_le : ∀ n, ‖(∏ i, unitCharFun H (x n i)) - Px n‖ ≤ C * δ * K := by
    intro n
    have h := norm_prod_unitCharFun_sub_P_le hH hM h0 (x n) (J n)
      hδ_pos hδ_le1 (hx n) (hgood_x n)
    simpa [C, Px, c, Ax, h2] using h
  have hprod_y_le : ∀ n, ‖(∏ i, unitCharFun H (y n i)) - Py n‖ ≤ C * δ * K := by
    intro n
    have h := norm_prod_unitCharFun_sub_P_le hH hM h0 (y n) (J n)
      hδ_pos hδ_le1 (hy n) (hgood_y n)
    simpa [C, Py, c, By, h2] using h
  have hprod_norm_bound : ∀ n,
      ‖(∏ i, unitCharFun H (x n i)) - (∏ i, unitCharFun H (y n i))‖ ≤
        C * δ * K + ‖Px n - Py n‖ + C * δ * K := by
    intro n
    have hdx := hprod_x_le n
    have hdy := hprod_y_le n
    have hdy' : ‖Py n - ∏ i, unitCharFun H (y n i)‖ ≤ C * δ * K := by
      rw [norm_sub_rev]
      exact hdy
    have hEq : (∏ i, unitCharFun H (x n i)) - (∏ i, unitCharFun H (y n i)) =
        ((∏ i, unitCharFun H (x n i)) - Px n) + (Px n - Py n) +
          (Py n - ∏ i, unitCharFun H (y n i)) := by abel
    rw [hEq]
    calc
      ‖((∏ i, unitCharFun H (x n i)) - Px n) + (Px n - Py n) +
          (Py n - ∏ i, unitCharFun H (y n i))‖
          ≤ ‖((∏ i, unitCharFun H (x n i)) - Px n) + (Px n - Py n)‖ +
              ‖Py n - ∏ i, unitCharFun H (y n i)‖ := norm_add_le _ _
      _ ≤ (‖(∏ i, unitCharFun H (x n i)) - Px n‖ + ‖Px n - Py n‖) +
              ‖Py n - ∏ i, unitCharFun H (y n i)‖ := by
            exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (C * δ * K + ‖Px n - Py n‖) + C * δ * K :=
            add_le_add (add_le_add hdx le_rfl) hdy'
      _ = C * δ * K + ‖Px n - Py n‖ + C * δ * K := by ring
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hP_event
  refine ⟨N, fun n hn => ?_⟩
  have hPb : ‖Px n - Py n‖ < ε / 2 := hN n hn
  have hnorm : ‖(∏ i, unitCharFun H (x n i)) - (∏ i, unitCharFun H (y n i))‖ < ε := by
    calc
      ‖(∏ i, unitCharFun H (x n i)) - (∏ i, unitCharFun H (y n i))‖
          ≤ C * δ * K + ‖Px n - Py n‖ + C * δ * K := hprod_norm_bound n
      _ < C * δ * K + ε / 2 + C * δ * K := by linarith
      _ = 2 * C * δ * K + ε / 2 := by ring
      _ ≤ ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  simpa [dist_eq_norm] using hnorm

end LevyMaps
