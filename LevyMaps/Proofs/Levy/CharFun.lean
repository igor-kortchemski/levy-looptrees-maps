module

public import LevyMaps.Statements.Definitions
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.NNRat.Lemmas

/-! # The characteristic function of the Lévy process -/

@[expose] public section

namespace LevyMaps

open Filter Topology MeasureTheory BGW.Skorokhod ProbabilityTheory
open scoped Topology NNReal

/-! ## The complex Laplace exponent -/

/-- The complex argument `-i u` at which the complex Laplace exponent is the characteristic
exponent. -/
private noncomputable def charArg (u : ℝ) : ℂ := -(u : ℂ) * Complex.I

private lemma charArg_re (u : ℝ) : (charArg u).re = 0 := by
  simp [charArg]

private lemma charArg_im (u : ℝ) : (charArg u).im = -u := by
  simp [charArg]

private lemma charArg_norm (u : ℝ) : ‖charArg u‖ = |u| := by
  simp [charArg, Complex.norm_real]

/-- The complex Laplace exponent `-d z + β z² + ∫ (e^{-z r} - 1 + z r) π(dr)`. -/
private noncomputable def complexPsi (T : LevyTriple) (z : ℂ) : ℂ :=
  -(T.d : ℂ) * z + (T.β : ℂ) * z ^ 2 +
    ∫ r : ℝ, (Complex.exp (-z * r) - 1 + z * r) ∂T.π

private lemma norm_exp_sub_one_sub_id_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1 - w‖ ≤ 3 * min ‖w‖ (‖w‖ ^ 2) := by
  by_cases hw1 : ‖w‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_sub_id_le hw1
    have hmin : min ‖w‖ (‖w‖ ^ 2) = ‖w‖ ^ 2 := by
      rw [min_eq_right (by nlinarith [norm_nonneg w])]
    rw [hmin]
    nlinarith [norm_nonneg w]
  · push Not at hw1
    have hexp : ‖Complex.exp w‖ ≤ 1 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hw
    have hmin : min ‖w‖ (‖w‖ ^ 2) = ‖w‖ := by
      rw [min_eq_left (by nlinarith [norm_nonneg w])]
    rw [hmin]
    calc
      ‖Complex.exp w - 1 - w‖ ≤ ‖Complex.exp w - 1‖ + ‖w‖ :=
        norm_sub_le (Complex.exp w - 1) w
      _ ≤ (‖Complex.exp w‖ + ‖(1 : ℂ)‖) + ‖w‖ :=
        add_le_add (norm_sub_le (Complex.exp w) (1 : ℂ)) le_rfl
      _ = ‖Complex.exp w‖ + 1 + ‖w‖ := by simp
      _ ≤ 3 * ‖w‖ := by linarith

private lemma norm_one_sub_exp_le_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) :
    ‖1 - Complex.exp (-w)‖ ≤ 2 * ‖w‖ := by
  by_cases hw1 : ‖w‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_le (x := -w) (by simpa using hw1)
    have h' : ‖Complex.exp (-w) - 1‖ = ‖1 - Complex.exp (-w)‖ := by
      rw [← norm_neg]
      ring_nf
    rw [h'] at h
    simpa using h
  · push Not at hw1
    have hexp : ‖Complex.exp (-w)‖ ≤ 1 := by
      rw [Complex.norm_exp]
      simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
    have h1 : ‖1 - Complex.exp (-w)‖ ≤ 1 + ‖Complex.exp (-w)‖ := by
      simpa using norm_sub_le (1 : ℂ) (Complex.exp (-w))
    linarith

private lemma norm_complexPsi_kernel_le (z : ℂ) (hz : 0 ≤ z.re) {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.exp (-z * r) - 1 + z * r‖ ≤
      3 * (1 + ‖z‖ ^ 2) * min r (r ^ 2) := by
  have hwre : (-z * r).re ≤ 0 := by
    rw [Complex.mul_re]
    simp [Complex.neg_re]
    nlinarith [hz, hr]
  have hEq : Complex.exp (-z * r) - 1 + z * r = Complex.exp (-z * r) - 1 - (-z * r) := by
    ring
  rw [hEq]
  have h := norm_exp_sub_one_sub_id_le_of_re_nonpos (w := -z * r) hwre
  have hw_norm : ‖-z * r‖ = ‖z‖ * r := by
    rw [norm_mul, norm_neg]
    simp [Real.norm_eq_abs, abs_of_nonneg hr]
  have hmin : min ‖-z * r‖ (‖-z * r‖ ^ 2) ≤ (1 + ‖z‖ ^ 2) * min r (r ^ 2) := by
    by_cases hr1 : r ≤ 1
    · have hminr : min r (r ^ 2) = r ^ 2 := by
        rw [min_eq_right (by nlinarith [hr])]
      rw [hminr]
      have hle : min ‖-z * r‖ (‖-z * r‖ ^ 2) ≤ ‖-z * r‖ ^ 2 := min_le_right _ _
      rw [hw_norm] at hle ⊢
      calc
        min (‖z‖ * r) ((‖z‖ * r) ^ 2) ≤ (‖z‖ * r) ^ 2 := min_le_right _ _
        _ = ‖z‖ ^ 2 * r ^ 2 := by ring
        _ ≤ (1 + ‖z‖ ^ 2) * r ^ 2 := by
          have : 0 ≤ r ^ 2 := sq_nonneg r
          nlinarith [sq_nonneg ‖z‖]
    · push Not at hr1
      have hminr : min r (r ^ 2) = r := by
        rw [min_eq_left (by nlinarith [hr])]
      rw [hminr]
      have hle : min ‖-z * r‖ (‖-z * r‖ ^ 2) ≤ ‖-z * r‖ := min_le_left _ _
      rw [hw_norm] at hle ⊢
      calc
        min (‖z‖ * r) ((‖z‖ * r) ^ 2) ≤ ‖z‖ * r := hle
        _ ≤ (1 + ‖z‖ ^ 2) * r := by
          have hzle : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
          exact mul_le_mul_of_nonneg_right hzle hr
  calc
    ‖Complex.exp (-z * r) - 1 - (-z * r)‖
        ≤ 3 * min ‖-z * r‖ (‖-z * r‖ ^ 2) := h
    _ ≤ 3 * ((1 + ‖z‖ ^ 2) * min r (r ^ 2)) := by
      exact mul_le_mul_of_nonneg_left hmin (by positivity)
    _ = 3 * (1 + ‖z‖ ^ 2) * min r (r ^ 2) := by ring

private lemma norm_complexPsi_deriv_le (z : ℂ) (hz : 0 ≤ z.re) {R r : ℝ} (hR : 1 ≤ R)
    (hzR : ‖z‖ ≤ R) (hr : 0 ≤ r) :
    ‖-r * Complex.exp (-z * r) + r‖ ≤ 2 * R * min r (r ^ 2) := by
  have hwre : 0 ≤ (z * r).re := by
    rw [Complex.mul_re]
    simp
    nlinarith [hz, hr]
  have hnest : ‖1 - Complex.exp (-(z * r))‖ ≤ 2 * ‖z * r‖ :=
    norm_one_sub_exp_le_of_re_nonneg hwre
  have hbound2 : ‖1 - Complex.exp (-(z * r))‖ ≤ 2 := by
    have hexp : ‖Complex.exp (-(z * r))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      simpa using Real.exp_le_one_iff.mpr (neg_nonpos.mpr hwre)
    have h1 : ‖1 - Complex.exp (-(z * r))‖ ≤ 1 + ‖Complex.exp (-(z * r))‖ := by
      simpa using norm_sub_le (1 : ℂ) (Complex.exp (-(z * r)))
    linarith
  have hEq : -r * Complex.exp (-z * r) + r =
      (r : ℂ) * (1 - Complex.exp (-(z * r))) := by
    have hneg : -(z * r) = -z * r := by ring
    rw [hneg]
    ring
  rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hw_norm : ‖z * r‖ = ‖z‖ * r := by
    rw [norm_mul]
    simp [Real.norm_eq_abs, abs_of_nonneg hr]
  by_cases hr1 : r ≤ 1
  · have hminr : min r (r ^ 2) = r ^ 2 := by
      rw [min_eq_right (by nlinarith [hr])]
    rw [hminr]
    have h1 : r * ‖1 - Complex.exp (-(z * r))‖ ≤ r * (2 * (‖z‖ * r)) := by
      rw [← hw_norm]
      exact mul_le_mul_of_nonneg_left hnest hr
    calc
      r * ‖1 - Complex.exp (-(z * r))‖ ≤ r * (2 * (‖z‖ * r)) := h1
      _ = 2 * ‖z‖ * r ^ 2 := by ring
      _ ≤ 2 * R * r ^ 2 := by
        have : 0 ≤ 2 * r ^ 2 := by positivity
        nlinarith [hzR, sq_nonneg r]
  · push Not at hr1
    have hminr : min r (r ^ 2) = r := by
      rw [min_eq_left (by nlinarith [hr])]
    rw [hminr]
    have h1 : r * ‖1 - Complex.exp (-(z * r))‖ ≤ r * 2 :=
      mul_le_mul_of_nonneg_left hbound2 hr
    calc
      r * ‖1 - Complex.exp (-(z * r))‖ ≤ 2 * r := by linarith
      _ ≤ 2 * R * r := by nlinarith [hR, hr]

private lemma ae_pos_of_measure_Iic_zero {μ : Measure ℝ} (h : μ (Set.Iic 0) = 0) :
    ∀ᵐ r ∂μ, 0 < r := by
  rw [ae_iff]
  have hset : {r : ℝ | ¬ 0 < r} = Set.Iic 0 := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, not_lt]
  rw [hset, h]

private lemma integrable_complexPsi_kernel (T : LevyTriple) (hT : T.Admissible) {z : ℂ}
    (hz : 0 ≤ z.re) :
    Integrable (fun r : ℝ => Complex.exp (-z * r) - 1 + z * r) T.π := by
  have hcont : Continuous (fun r : ℝ => Complex.exp (-z * r) - 1 + z * r) := by
    fun_prop
  refine (hT.integrable_min.const_mul (3 * (1 + ‖z‖ ^ 2))).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_pos_of_measure_Iic_zero hT.measure_Iic_zero] with r hr
  exact norm_complexPsi_kernel_le z hz hr.le

private lemma differentiableOn_complexPsi (T : LevyTriple) (hT : T.Admissible) :
    DifferentiableOn ℂ (complexPsi T) {z : ℂ | 0 < z.re} := by
  intro z0 hz0
  set ε : ℝ := z0.re / 2 with hεdef
  have hε : 0 < ε := half_pos hz0
  set s : Set ℂ := Metric.ball z0 ε with hsdef
  have hs : s ∈ 𝓝 z0 := Metric.ball_mem_nhds z0 hε
  set R : ℝ := max 1 (‖z0‖ + ε + 1) with hRdef
  have hR : 1 ≤ R := le_max_left _ _
  have hzR : ∀ z ∈ s, ‖z‖ ≤ R := by
    intro z hz
    have hdist : ‖z - z0‖ < ε := by simpa [s, Metric.mem_ball, dist_eq_norm] using hz
    calc
      ‖z‖ = ‖(z - z0) + z0‖ := by ring_nf
      _ ≤ ‖z - z0‖ + ‖z0‖ := norm_add_le _ _
      _ ≤ ε + ‖z0‖ := by linarith
      _ ≤ R := by
        have hle : ‖z0‖ + ε ≤ max 1 (‖z0‖ + ε + 1) := by
          have h := le_max_right 1 (‖z0‖ + ε + 1)
          linarith
        linarith
  have hzre : ∀ z ∈ s, 0 ≤ z.re := by
    intro z hz
    have hdist : ‖z - z0‖ < ε := by simpa [s, Metric.mem_ball, dist_eq_norm] using hz
    have habs : |z.re - z0.re| < ε :=
      lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - z0)) hdist
    have hgt : -ε < z.re - z0.re := (abs_lt.mp habs).1
    have hz0eq : z0.re = 2 * ε := by rw [hεdef]; ring
    have : 0 < z.re := by linarith
    exact this.le
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := T.π) (𝕜 := ℂ) (E := ℂ)
    (F := fun z r => Complex.exp (-z * r) - 1 + z * r)
    (F' := fun z r => -r * Complex.exp (-z * r) + r)
    (x₀ := z0) (s := s) (bound := fun r : ℝ => 2 * R * min r (r ^ 2))
    hs
    (Eventually.of_forall fun z => by
      have hcont : Continuous (fun r : ℝ => Complex.exp (-z * r) - 1 + z * r) := by
        fun_prop
      exact hcont.aestronglyMeasurable)
    (integrable_complexPsi_kernel T hT (le_of_lt hz0))
    (by
      have hcont : Continuous (fun r : ℝ => -r * Complex.exp (-z0 * r) + r) := by
        fun_prop
      exact hcont.aestronglyMeasurable)
    (by
      filter_upwards [ae_pos_of_measure_Iic_zero hT.measure_Iic_zero] with r hr
      intro z hz
      exact norm_complexPsi_deriv_le z (hzre z hz) hR (hzR z hz) hr.le)
    (hT.integrable_min.const_mul (2 * R))
    (by
      refine Eventually.of_forall fun r z _ => ?_
      have hlin : HasDerivAt (fun w : ℂ => -w * (r : ℂ)) (-(r : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (r : ℂ)
      have hexp := hlin.cexp
      have hlin2 : HasDerivAt (fun w : ℂ => w * (r : ℂ)) (r : ℂ) z := by
        simpa using (hasDerivAt_id z).mul_const (r : ℂ)
      have h := (hexp.sub_const 1).add hlin2
      exact h.congr_deriv (by ring))
  have hP : HasDerivAt (fun z : ℂ => -(T.d : ℂ) * z + (T.β : ℂ) * z ^ 2)
      (-(T.d : ℂ) + (T.β : ℂ) * (2 * z0)) z0 := by
    have h1 : HasDerivAt (fun z : ℂ => -(T.d : ℂ) * z) (-(T.d : ℂ)) z0 := by
      simpa using (hasDerivAt_id z0).const_mul (-(T.d : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z0) z0 := by
      simpa using hasDerivAt_pow 2 z0
    exact h1.add (h2.const_mul (T.β : ℂ))
  have hPsi : HasDerivAt (complexPsi T)
      (-(T.d : ℂ) + (T.β : ℂ) * (2 * z0) +
        ∫ r : ℝ, (-r * Complex.exp (-z0 * r) + r) ∂T.π) z0 := by
    exact hP.add hderiv.2
  exact hPsi.differentiableAt.differentiableWithinAt

private lemma complexPsi_ofReal (T : LevyTriple) (hT : T.Admissible) {l : ℝ} (hl : 0 ≤ l) :
    complexPsi T (l : ℂ) = (T.psi l : ℂ) := by
  have hsupp := ae_pos_of_measure_Iic_zero hT.measure_Iic_zero
  have hkernel_int : Integrable (fun r : ℝ => Real.exp (-l * r) - 1 + l * r) T.π := by
    have hcont : Continuous (fun r : ℝ => Real.exp (-l * r) - 1 + l * r) := by
      fun_prop
    refine (hT.integrable_min.const_mul (max 1 (l ^ 2))).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [hsupp] with r hr
    have hk_nonneg : 0 ≤ Real.exp (-l * r) - 1 + l * r := by
      simpa [LevyKernel.kernel] using LevyKernel.kernel_nonneg (l * r)
    rw [Real.norm_eq_abs, abs_of_nonneg hk_nonneg]
    have hk_le : Real.exp (-l * r) - 1 + l * r ≤ LevyKernel.truncation (l * r) := by
      simpa [LevyKernel.kernel] using LevyKernel.kernel_le_truncation (show 0 ≤ l * r by positivity)
    refine hk_le.trans ?_
    rw [LevyKernel.truncation]
    by_cases hr1 : r ≤ 1
    · have hminr : min r (r ^ 2) = r ^ 2 := by
        rw [min_eq_right (by nlinarith [hr.le])]
      rw [hminr]
      calc
        min (l * r) ((l * r) ^ 2) ≤ (l * r) ^ 2 := min_le_right _ _
        _ = l ^ 2 * r ^ 2 := by ring
        _ ≤ max 1 (l ^ 2) * r ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg r)
    · push Not at hr1
      have hminr : min r (r ^ 2) = r := by
        rw [min_eq_left (by nlinarith [hr.le])]
      rw [hminr]
      have hl_max : l ≤ max 1 (l ^ 2) := by
        by_cases hl1 : l ≤ 1
        · exact hl1.trans (le_max_left _ _)
        · push Not at hl1
          have : l ≤ l ^ 2 := by nlinarith
          exact this.trans (le_max_right _ _)
      calc
        min (l * r) ((l * r) ^ 2) ≤ l * r := min_le_left _ _
        _ ≤ max 1 (l ^ 2) * r := mul_le_mul_of_nonneg_right hl_max hr.le
  unfold complexPsi LevyTriple.psi LaplaceExponent.tripletExponent LaplaceExponent.jumpPart
  have hInt : (∫ r : ℝ, (Complex.exp (-(l : ℂ) * r) - 1 + (l : ℂ) * r) ∂T.π) =
      ((∫ r : ℝ, (Real.exp (-l * r) - 1 + l * r) ∂T.π : ℝ) : ℂ) := by
    have hEq : (fun r : ℝ => Complex.exp (-(l : ℂ) * r) - 1 + (l : ℂ) * r) =
        fun r : ℝ => ((Real.exp (-l * r) - 1 + l * r : ℝ) : ℂ) := by
      funext r
      have h1 : -(l : ℂ) * (r : ℂ) = ((-l * r : ℝ) : ℂ) := by push_cast; ring
      rw [h1, ← Complex.ofReal_exp]
      push_cast
      ring
    rw [hEq]
    exact integral_complex_ofReal
  have hin : (∫ r : ℝ, (Real.exp (-l * r) - 1 + l * r) ∂T.π) =
      ∫ r : ℝ, LevyKernel.kernel (l * r) ∂T.π := by
    congr 1
    ext r
    simp [LevyKernel.kernel]
  rw [hInt, hin]
  push_cast
  ring

private lemma tendsto_complexPsi (T : LevyTriple) (hT : T.Admissible) (u : ℝ) :
    Tendsto (fun ε : ℝ => complexPsi T ((ε : ℂ) + charArg u)) (𝓝[>] 0)
      (𝓝 (complexPsi T (charArg u))) := by
  unfold complexPsi
  have hε : Tendsto (fun ε : ℝ => (ε : ℂ) + charArg u) (𝓝[>] 0) (𝓝 (charArg u)) := by
    have h0 : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h0.add_const (charArg u)
  have hpoly : Tendsto (fun ε : ℝ => -(T.d : ℂ) * ((ε : ℂ) + charArg u) +
      (T.β : ℂ) * ((ε : ℂ) + charArg u) ^ 2) (𝓝[>] 0)
      (𝓝 (-(T.d : ℂ) * charArg u + (T.β : ℂ) * charArg u ^ 2)) := by
    have hcont : Continuous fun z : ℂ => -(T.d : ℂ) * z + (T.β : ℂ) * z ^ 2 := by
      fun_prop
    simpa [Function.comp_def] using hcont.tendsto (charArg u) |>.comp hε
  have hint : Tendsto (fun ε : ℝ => ∫ r : ℝ,
        (Complex.exp (-((ε : ℂ) + charArg u) * r) - 1 +
          ((ε : ℂ) + charArg u) * r) ∂T.π) (𝓝[>] 0)
      (𝓝 (∫ r : ℝ, (Complex.exp (-charArg u * r) - 1 + charArg u * r) ∂T.π)) := by
    set R : ℝ := max 1 (|u| + 1) with hRdef
    have hR : 1 ≤ R := le_max_left _ _
    have hF_meas : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        AEStronglyMeasurable (fun r : ℝ => Complex.exp (-((ε : ℂ) + charArg u) * r) - 1 +
          ((ε : ℂ) + charArg u) * r) T.π := by
      refine Eventually.of_forall fun ε => ?_
      have hcont : Continuous (fun r : ℝ => Complex.exp (-((ε : ℂ) + charArg u) * r) - 1 +
          ((ε : ℂ) + charArg u) * r) := by
        fun_prop
      exact hcont.aestronglyMeasurable
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ r : ℝ ∂T.π,
        ‖Complex.exp (-((ε : ℂ) + charArg u) * r) - 1 + ((ε : ℂ) + charArg u) * r‖ ≤
          3 * (1 + R ^ 2) * min r (r ^ 2) := by
      have hε1 : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      filter_upwards [self_mem_nhdsWithin, hε1] with ε hεpos hε1
      have hεle : ε ≤ 1 := hε1.le
      have hzre : 0 ≤ ((ε : ℂ) + charArg u).re := by
        rw [Complex.add_re, Complex.ofReal_re, charArg_re]
        simpa using hεpos.le
      have hznorm : ‖(ε : ℂ) + charArg u‖ ≤ R := by
        calc
          ‖(ε : ℂ) + charArg u‖ ≤ ‖(ε : ℂ)‖ + ‖charArg u‖ := norm_add_le _ _
          _ = ε + |u| := by
            rw [Complex.norm_real, charArg_norm, Real.norm_eq_abs, abs_of_nonneg hεpos.le]
          _ ≤ 1 + |u| := by linarith
          _ ≤ R := by
            have hle : 1 + |u| ≤ max 1 (|u| + 1) := by
              have h := le_max_right 1 (|u| + 1)
              linarith
            linarith
      filter_upwards [ae_pos_of_measure_Iic_zero hT.measure_Iic_zero] with r hr
      calc
        ‖Complex.exp (-((ε : ℂ) + charArg u) * r) - 1 + ((ε : ℂ) + charArg u) * r‖
            ≤ 3 * (1 + ‖(ε : ℂ) + charArg u‖ ^ 2) * min r (r ^ 2) :=
              norm_complexPsi_kernel_le _ hzre hr.le
        _ ≤ 3 * (1 + R ^ 2) * min r (r ^ 2) := by
          have hsq : ‖(ε : ℂ) + charArg u‖ ^ 2 ≤ R ^ 2 := by
            nlinarith [norm_nonneg ((ε : ℂ) + charArg u), hznorm]
          have hmin : 0 ≤ min r (r ^ 2) := le_min hr.le (sq_nonneg r)
          nlinarith
    have hlim : ∀ᵐ r : ℝ ∂T.π, Tendsto (fun ε : ℝ =>
        Complex.exp (-((ε : ℂ) + charArg u) * r) - 1 + ((ε : ℂ) + charArg u) * r) (𝓝[>] 0)
        (𝓝 (Complex.exp (-charArg u * r) - 1 + charArg u * r)) := by
      refine Eventually.of_forall fun r => ?_
      have hcont : Continuous (fun ε : ℝ =>
          Complex.exp (-((ε : ℂ) + charArg u) * r) - 1 + ((ε : ℂ) + charArg u) * r) := by
        fun_prop
      have h0 : Tendsto (fun ε : ℝ =>
          Complex.exp (-((ε : ℂ) + charArg u) * r) - 1 + ((ε : ℂ) + charArg u) * r) (𝓝 0)
          (𝓝 (Complex.exp (-((0 : ℂ) + charArg u) * r) - 1 + ((0 : ℂ) + charArg u) * r)) :=
        hcont.tendsto 0
      simpa using h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact tendsto_integral_filter_of_dominated_convergence
      (bound := fun r : ℝ => 3 * (1 + R ^ 2) * min r (r ^ 2))
      hF_meas hbound (hT.integrable_min.const_mul (3 * (1 + R ^ 2))) hlim
  exact hpoly.add hint

/-- The characteristic exponent `i d u - β u² + ∫ (e^{iur} - 1 - iur) π(dr)`. -/
noncomputable def LevyTriple.charExponent (T : LevyTriple) (u : ℝ) : ℂ :=
  Complex.I * T.d * u - T.β * u ^ 2 +
    ∫ r : ℝ, (Complex.exp (Complex.I * u * r) - 1 - Complex.I * u * r) ∂T.π

private lemma charExponent_zero (T : LevyTriple) : T.charExponent 0 = 0 := by
  simp [LevyTriple.charExponent]

private lemma charExponent_eq_complexPsi (T : LevyTriple) (u : ℝ) :
    T.charExponent u = complexPsi T (charArg u) := by
  unfold LevyTriple.charExponent complexPsi charArg
  have hpoly : Complex.I * (T.d : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2 =
      -(T.d : ℂ) * (-(u : ℂ) * Complex.I) + (T.β : ℂ) * (-(u : ℂ) * Complex.I) ^ 2 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  have hint : (∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * r) - 1 -
        Complex.I * (u : ℂ) * r) ∂T.π) =
      ∫ r : ℝ, (Complex.exp (-(-(u : ℂ) * Complex.I) * r) - 1 +
        (-(u : ℂ) * Complex.I) * r) ∂T.π := by
    congr 1
    ext r
    have harg : Complex.I * (u : ℂ) * (r : ℂ) =
        -(-(u : ℂ) * Complex.I) * (r : ℂ) := by ring
    rw [harg]
    ring
  rw [hpoly, hint]

private lemma continuous_charExponent (T : LevyTriple) (hT : T.Admissible) :
    Continuous T.charExponent := by
  unfold LevyTriple.charExponent
  have hpoly : Continuous (fun u : ℝ => Complex.I * (T.d : ℂ) * (u : ℂ) -
      (T.β : ℂ) * (u : ℂ) ^ 2) := by
    fun_prop
  have hint : Continuous (fun u : ℝ => ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * r) - 1 -
      Complex.I * (u : ℂ) * r) ∂T.π) := by
    rw [continuous_iff_continuousAt]
    intro u0
    have heq : (fun u : ℝ => ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * r) - 1 -
        Complex.I * (u : ℂ) * r) ∂T.π) =
        fun u : ℝ => ∫ r : ℝ, (Complex.exp (-charArg u * r) - 1 + charArg u * r) ∂T.π := by
      funext u
      congr 1
      ext r
      dsimp [charArg]
      have harg : Complex.I * (u : ℂ) * (r : ℂ) =
          -(-(u : ℂ) * Complex.I) * (r : ℂ) := by ring
      rw [harg]
      ring
    rw [heq]
    set R : ℝ := max 1 (|u0| + 1) with hRdef
    have hR : 1 ≤ R := le_max_left _ _
    have hF_meas : ∀ᶠ u : ℝ in 𝓝 u0,
        AEStronglyMeasurable (fun r : ℝ => Complex.exp (-charArg u * r) - 1 +
          charArg u * r) T.π := by
      refine Eventually.of_forall fun u => ?_
      have hcont : Continuous (fun r : ℝ => Complex.exp (-charArg u * r) - 1 +
          charArg u * r) := by
        fun_prop
      exact hcont.aestronglyMeasurable
    have hbound : ∀ᶠ u : ℝ in 𝓝 u0, ∀ᵐ r : ℝ ∂T.π,
        ‖Complex.exp (-charArg u * r) - 1 + charArg u * r‖ ≤
          3 * (1 + R ^ 2) * min r (r ^ 2) := by
      have hnear_abs : ∀ᶠ u : ℝ in 𝓝 u0, |u| < |u0| + 1 := by
        have hmem : Set.Iio (|u0| + 1) ∈ 𝓝 |u0| :=
          Iio_mem_nhds (show |u0| < |u0| + 1 by linarith)
        simpa using (continuous_abs.tendsto u0).eventually hmem
      filter_upwards [hnear_abs] with u hu
      have hzre : 0 ≤ (charArg u).re := by rw [charArg_re]
      have hznorm : ‖charArg u‖ ≤ R := by
        calc
          ‖charArg u‖ = |u| := charArg_norm u
          _ ≤ |u0| + 1 := hu.le
          _ ≤ R := le_max_right _ _
      filter_upwards [ae_pos_of_measure_Iic_zero hT.measure_Iic_zero] with r hr
      calc
        ‖Complex.exp (-charArg u * r) - 1 + charArg u * r‖
            ≤ 3 * (1 + ‖charArg u‖ ^ 2) * min r (r ^ 2) :=
              norm_complexPsi_kernel_le _ hzre hr.le
        _ ≤ 3 * (1 + R ^ 2) * min r (r ^ 2) := by
          have hsq : ‖charArg u‖ ^ 2 ≤ R ^ 2 := by
            nlinarith [norm_nonneg (charArg u), hznorm]
          have hmin : 0 ≤ min r (r ^ 2) := le_min hr.le (sq_nonneg r)
          nlinarith
    have hlim : ∀ᵐ r : ℝ ∂T.π, Tendsto (fun u : ℝ =>
        Complex.exp (-charArg u * r) - 1 + charArg u * r) (𝓝 u0)
        (𝓝 (Complex.exp (-charArg u0 * r) - 1 + charArg u0 * r)) := by
      refine Eventually.of_forall fun r => ?_
      have hcont : Continuous (fun u : ℝ => Complex.exp (-charArg u * r) - 1 +
          charArg u * r) := by
        unfold charArg
        fun_prop
      exact hcont.tendsto u0
    exact tendsto_integral_filter_of_dominated_convergence
      (bound := fun r : ℝ => 3 * (1 + R ^ 2) * min r (r ^ 2))
      hF_meas hbound (hT.integrable_min.const_mul (3 * (1 + R ^ 2))) hlim
  exact hpoly.add hint


private lemma charFun_zero_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} : charFun (P.map Y) 0 = 1 := by
  rw [charFun_zero, Measure.real]
  simp

private lemma charFun_map_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : Measurable Y) (u : ℝ) :
    charFun (P.map Y) u =
      ∫ ω, Complex.exp (((u * Y ω : ℝ) : ℂ) * Complex.I) ∂P := by
  rw [charFun_apply_real, integral_map hY.aemeasurable]
  · congr 1
    ext ω
    congr 1
    push_cast
    ring
  · exact (show Continuous fun x : ℝ =>
        Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) from by fun_prop).aestronglyMeasurable

private lemma continuous_roots_of_unity_eq_one {n : ℕ} (hn : 0 < n) {g : ℝ → ℂ}
    (hg : Continuous g) (hpow : ∀ u, g u ^ n = 1) (h0 : g 0 = 1) :
    ∀ u, g u = 1 := by
  let S : Finset ℂ := Polynomial.nthRootsFinset n (1 : ℂ)
  have hmem : ∀ u, g u ∈ S := fun u => (Polynomial.mem_nthRootsFinset hn 1).mpr (hpow u)
  have hsep : ∀ u : ℝ, ∃ δ > 0, ∀ w ∈ (S : Set ℂ), dist w (g u) < δ → w = g u := by
    intro u
    let T : Finset ℂ := S.erase (g u)
    by_cases hT : T.Nonempty
    · set δ := T.inf' hT (fun w => dist w (g u))
      have hδpos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro w hw
        have hne : w ≠ g u := (Finset.mem_erase.mp hw).1
        exact dist_pos.mpr hne
      refine ⟨δ, hδpos, fun w hw hlt => ?_⟩
      by_contra hne
      have hwT : w ∈ T := Finset.mem_erase.mpr ⟨hne, hw⟩
      have hle : δ ≤ dist w (g u) := Finset.inf'_le _ hwT
      linarith
    · have hsub : (S : Set ℂ) ⊆ {g u} := by
        intro w hw
        have hw' : w = g u := by
          by_contra hne
          exact hT ⟨w, Finset.mem_erase.mpr ⟨hne, hw⟩⟩
        exact Set.mem_singleton_iff.mpr hw'
      refine ⟨1, zero_lt_one, fun w hw _ => ?_⟩
      exact hsub hw
  have hA : IsOpen {u : ℝ | g u = 1} := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨δ, hδpos, hδ⟩ := hsep u
    have hev : ∀ᶠ v in 𝓝 u, dist (g v) (g u) < δ :=
      (hg.tendsto u).eventually (Metric.ball_mem_nhds (g u) hδpos)
    filter_upwards [hev] with v hv
    have hveq : g v = g u := hδ (g v) (by simpa using hmem v) (by simpa using hv)
    exact hveq.trans hu
  have hB : IsOpen {u : ℝ | g u ≠ 1} := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨δ, hδpos, hδ⟩ := hsep u
    have hev : ∀ᶠ v in 𝓝 u, dist (g v) (g u) < δ :=
      (hg.tendsto u).eventually (Metric.ball_mem_nhds (g u) hδpos)
    filter_upwards [hev] with v hv
    have hveq : g v = g u := hδ (g v) (by simpa using hmem v) (by simpa using hv)
    rwa [hveq]
  by_contra hnot
  push Not at hnot
  obtain ⟨u0, hu0⟩ := hnot
  have hcover : (Set.univ : Set ℝ) ⊆ {u | g u = 1} ∪ {u | g u ≠ 1} := by
    intro u _
    by_cases hu : g u = 1 <;> simp [hu]
  have hAne : (Set.univ ∩ {u | g u = 1}).Nonempty := ⟨0, by simp, h0⟩
  have hBne : (Set.univ ∩ {u | g u ≠ 1}).Nonempty := ⟨u0, by simp, hu0⟩
  have hpre : IsPreconnected (Set.univ : Set ℝ) :=
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).isPreconnected
  obtain ⟨x, -, hxAB⟩ := hpre _ _ hA hB hcover hAne hBne
  exact hxAB.2 hxAB.1

private theorem charFun_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (u : ℝ) :
    charFun (P.map fun ω => DLoc.eval 1 (X ω)) u = Complex.exp (T.charExponent u) := by
  let Y : Ω → ℝ := fun ω => DLoc.eval 1 (X ω)
  let Y' : Ω → ℝ := fun ω => -DLoc.eval 1 (X ω)
  have hY_meas : Measurable Y := (DLoc.measurable_eval 1).comp hX.measurable
  have hY'_meas : Measurable Y' := hY_meas.neg
  have hY'_int : Set.Ici (0 : ℝ) ⊆ integrableExpSet Y' P := by
    intro l hl
    have h := (hX.laplace l hl).1
    have h' : Integrable (fun ω => Real.exp (l * Y' ω)) P := by
      convert h using 1
      ext ω
      simp [Y', mul_neg]
    exact h'
  have hIoi_int : Set.Ioi (0 : ℝ) ⊆ interior (integrableExpSet Y' P) := by
    intro t ht
    have hmono := interior_mono hY'_int
    have ht' : t ∈ interior (Set.Ici (0 : ℝ)) := by simpa using ht
    exact hmono ht'
  have hMGF_an : AnalyticOnNhd ℂ (complexMGF Y' P) {z : ℂ | 0 < z.re} := by
    refine analyticOnNhd_complexMGF.mono ?_
    intro z hz
    exact hIoi_int hz
  have hSopen : IsOpen {z : ℂ | 0 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hPsi_an : AnalyticOnNhd ℂ (complexPsi T) {z : ℂ | 0 < z.re} :=
    (differentiableOn_complexPsi T hT).analyticOnNhd hSopen
  have hExpPsi_an : AnalyticOnNhd ℂ (fun z : ℂ => Complex.exp (complexPsi T z))
      {z : ℂ | 0 < z.re} := hPsi_an.cexp
  have hreal_eq : ∀ l : ℝ, 0 < l →
      complexMGF Y' P (l : ℂ) = Complex.exp (complexPsi T (l : ℂ)) := by
    intro l hl
    have h_lap := hX.laplace l hl.le
    have hMGF : complexMGF Y' P (l : ℂ) = Complex.exp ((T.psi l : ℝ) : ℂ) := by
      unfold complexMGF
      have hEq : (fun ω : Ω => Complex.exp ((l : ℂ) * Y' ω)) =
          fun ω => ((Real.exp (-l * Y ω) : ℝ) : ℂ) := by
        funext ω
        have h1 : (l : ℂ) * Y' ω = ((-l * Y ω : ℝ) : ℂ) := by
          simp [Y', Y]
        rw [h1, ← Complex.ofReal_exp]
      rw [hEq, integral_complex_ofReal, h_lap.2, Complex.ofReal_exp]
    rw [hMGF, complexPsi_ofReal T hT hl.le]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      complexMGF Y' P z = Complex.exp (complexPsi T z) := by
    have hmem : (1 : ℂ) ∈ closure
        ({z : ℂ | complexMGF Y' P z = Complex.exp (complexPsi T z)} \ {1}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set δ : ℝ := ε / 2 with hδ
      have hδpos : 0 < δ := half_pos hε
      refine ⟨((1 + δ : ℝ) : ℂ), ?_, ?_⟩
      · constructor
        · have hre : 0 < (1 + δ : ℝ) := by linarith
          exact hreal_eq (1 + δ) hre
        · intro h1
          have : (1 + δ : ℝ) = 1 := by
            exact_mod_cast congrArg Complex.re h1
          linarith
      · have hdist : dist (1 : ℂ) (((1 + δ : ℝ) : ℂ)) = δ := by
          rw [dist_eq_norm]
          have hsub : (1 : ℂ) - ((1 + δ : ℝ) : ℂ) = -((δ : ℝ) : ℂ) := by push_cast; ring
          rw [hsub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδpos.le]
        rw [hdist]
        linarith
    exact mem_closure_ne_iff_frequently_within.mp hmem
  have hEqOnS : Set.EqOn (complexMGF Y' P) (fun z : ℂ => Complex.exp (complexPsi T z))
      {z : ℂ | 0 < z.re} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hMGF_an hExpPsi_an
      (_root_.convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) ?_ hfreq
    simp
  have hlim_MGF : Tendsto (fun ε : ℝ => complexMGF Y' P (charArg u + (ε : ℂ))) (𝓝[>] 0)
      (𝓝 (charFun (P.map Y) u)) := by
    have hchar : charFun (P.map Y) u = ∫ ω, Complex.exp (charArg u * Y' ω) ∂P := by
      rw [charFun_map_real hY_meas u]
      congr 1
      ext ω
      have harg : charArg u * Y' ω = (((u * Y ω : ℝ) : ℂ) * Complex.I) := by
        simp [charArg, Y', Y]
        ring
      rw [harg]
    rw [hchar]
    unfold complexMGF
    have hpoint : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ ω,
        ‖Complex.exp ((charArg u + (ε : ℂ)) * Y' ω)‖ ≤ 1 + Real.exp (-Y ω) := by
      intro ε hεpos hεle ω
      rw [Complex.norm_exp]
      have hre : ((charArg u + (ε : ℂ)) * Y' ω).re = -ε * Y ω := by
        rw [Complex.mul_re]
        have h1 : (charArg u + (ε : ℂ)).re = ε := by simp [charArg]
        have h2 : (charArg u + (ε : ℂ)).im = -u := by simp [charArg]
        have h3 : ((Y' ω : ℝ) : ℂ).im = 0 := by simp
        have h4 : ((Y' ω : ℝ) : ℂ).re = -Y ω := by simp [Y', Y]
        rw [h1, h2, h3, h4]
        ring
      rw [hre]
      by_cases hYω : 0 ≤ Y ω
      · have hle0 : -ε * Y ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hYω
        have h1 : Real.exp (-ε * Y ω) ≤ 1 := Real.exp_le_one_iff.mpr hle0
        linarith [Real.exp_pos (-Y ω)]
      · push Not at hYω
        have hle : -ε * Y ω ≤ -Y ω := by nlinarith
        have h1 : Real.exp (-ε * Y ω) ≤ Real.exp (-Y ω) := Real.exp_le_exp.mpr hle
        linarith [Real.exp_pos (-Y ω)]
    have hF_meas : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        AEStronglyMeasurable (fun ω => Complex.exp ((charArg u + (ε : ℂ)) * Y' ω)) P := by
      refine Eventually.of_forall fun ε => ?_
      have hY'_cmeas : Measurable (fun ω => ((Y' ω : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp hY'_meas
      exact (Complex.continuous_exp.measurable.comp
        (measurable_const.mul hY'_cmeas)).aestronglyMeasurable
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P,
        ‖Complex.exp ((charArg u + (ε : ℂ)) * Y' ω)‖ ≤ 1 + Real.exp (-Y ω) := by
      have hε1 : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      filter_upwards [self_mem_nhdsWithin, hε1] with ε hεpos hε1
      exact Eventually.of_forall (hpoint ε hεpos hε1.le)
    have hbound_int : Integrable (fun ω : Ω => 1 + Real.exp (-Y ω)) P := by
      have hYint : Integrable (fun ω => Real.exp (-Y ω)) P := by
        simpa [Y] using (hX.laplace 1 zero_le_one).1
      exact (integrable_const (1 : ℝ)).add hYint
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun ε : ℝ =>
        Complex.exp ((charArg u + (ε : ℂ)) * Y' ω)) (𝓝[>] 0)
        (𝓝 (Complex.exp (charArg u * Y' ω))) := by
      refine Eventually.of_forall fun ω => ?_
      have hcont : Continuous (fun ε : ℝ =>
          Complex.exp ((charArg u + (ε : ℂ)) * Y' ω)) := by
        fun_prop
      have h0 : Tendsto (fun ε : ℝ =>
          Complex.exp ((charArg u + (ε : ℂ)) * Y' ω)) (𝓝 0)
          (𝓝 (Complex.exp ((charArg u + ((0 : ℝ) : ℂ)) * Y' ω))) := hcont.tendsto 0
      simpa using h0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    exact tendsto_integral_filter_of_dominated_convergence
      (bound := fun ω : Ω => 1 + Real.exp (-Y ω)) hF_meas hbound hbound_int hlim
  have hlim_expr : Tendsto (fun ε : ℝ =>
      Complex.exp (complexPsi T (charArg u + (ε : ℂ)))) (𝓝[>] 0)
      (𝓝 (Complex.exp (complexPsi T (charArg u)))) := by
    have hPsiT : Tendsto (fun ε : ℝ => complexPsi T (charArg u + (ε : ℂ))) (𝓝[>] 0)
        (𝓝 (complexPsi T (charArg u))) := by
      simpa [add_comm] using tendsto_complexPsi T hT u
    exact (Complex.continuous_exp.tendsto (complexPsi T (charArg u))).comp hPsiT
  have heq_ev : (fun ε : ℝ => complexMGF Y' P (charArg u + (ε : ℂ))) =ᶠ[𝓝[>] 0]
      fun ε : ℝ => Complex.exp (complexPsi T (charArg u + (ε : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hre : (charArg u + (ε : ℂ)).re = ε := by
      simp [charArg]
    refine hEqOnS ?_
    change 0 < (charArg u + (ε : ℂ)).re
    rw [hre]
    exact hε
  have hfinal : charFun (P.map Y) u = Complex.exp (complexPsi T (charArg u)) :=
    tendsto_nhds_unique_of_eventuallyEq hlim_MGF hlim_expr heq_ev
  rw [charExponent_eq_complexPsi T u]
  simpa [Y] using hfinal

private lemma charFun_tendsto_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
    (hX : IsLevyProcess T X P) (t : ℝ≥0) (u : ℝ) :
    Tendsto (fun s : ℝ≥0 => charFun (P.map fun ω => DLoc.eval s (X ω)) u) (𝓝[>] t)
      (𝓝 (charFun (P.map fun ω => DLoc.eval t (X ω)) u)) := by
  have hEq : ∀ s : ℝ≥0,
      charFun (P.map fun ω => DLoc.eval s (X ω)) u =
        ∫ ω, Complex.exp (((u * DLoc.eval s (X ω) : ℝ) : ℂ) * Complex.I) ∂P := fun s =>
    charFun_map_real ((DLoc.measurable_eval s).comp hX.measurable) u
  rw [show (fun s : ℝ≥0 => charFun (P.map fun ω => DLoc.eval s (X ω)) u) =
      fun s : ℝ≥0 => ∫ ω, Complex.exp (((u * DLoc.eval s (X ω) : ℝ) : ℂ) * Complex.I) ∂P
    from funext hEq]
  rw [hEq t]
  have hF_meas : ∀ᶠ s : ℝ≥0 in 𝓝[>] t,
      AEStronglyMeasurable (fun ω => Complex.exp (((u * DLoc.eval s (X ω) : ℝ) : ℂ) *
        Complex.I)) P := by
    refine Eventually.of_forall fun s => ?_
    have hYs : Measurable (fun ω => DLoc.eval s (X ω)) :=
      (DLoc.measurable_eval s).comp hX.measurable
    have harg : Measurable (fun ω => (((u * DLoc.eval s (X ω) : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hYs)).mul measurable_const
    exact (Complex.continuous_exp.measurable.comp harg).aestronglyMeasurable
  have hbound : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, ∀ᵐ ω ∂P,
      ‖Complex.exp (((u * DLoc.eval s (X ω) : ℝ) : ℂ) * Complex.I)‖ ≤ (1 : ℝ) := by
    filter_upwards with s
    refine Eventually.of_forall fun ω => ?_
    rw [Complex.norm_exp]
    have hz : (((u * DLoc.eval s (X ω) : ℝ) : ℂ) * Complex.I).re = 0 := by simp
    rw [hz, Real.exp_zero]
  have hbound_int : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const 1
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun s : ℝ≥0 =>
      Complex.exp (((u * DLoc.eval s (X ω) : ℝ) : ℂ) * Complex.I)) (𝓝[>] t)
      (𝓝 (Complex.exp (((u * DLoc.eval t (X ω) : ℝ) : ℂ) * Complex.I))) := by
    refine Eventually.of_forall fun ω => ?_
    have hcont : Continuous (fun y : ℝ =>
        Complex.exp (((u * y : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    exact (hcont.tendsto (DLoc.eval t (X ω))).comp ((X ω).2.isRightContinuous t)
  exact tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ : Ω => (1 : ℝ)) hF_meas hbound hbound_int hlim

theorem charFun_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (t : ℝ≥0) (u : ℝ) :
    charFun (P.map fun ω => DLoc.eval t (X ω)) u = Complex.exp ((t : ℝ) * T.charExponent u) := by
  let φ : ℝ≥0 → ℝ → ℂ := fun s v => charFun (P.map fun ω => DLoc.eval s (X ω)) v
  have hφ0 : ∀ v : ℝ, φ 0 v = 1 := by
    intro v
    simp only [φ]
    have heq : (fun ω => Complex.exp (((v * DLoc.eval 0 (X ω) : ℝ) : ℂ) * Complex.I)) =ᵐ[P]
        fun _ => (1 : ℂ) := by
      filter_upwards [hX.start] with ω hω
      rw [hω]
      simp
    rw [charFun_map_real (P := P) (Y := fun ω => DLoc.eval 0 (X ω))
      ((DLoc.measurable_eval 0).comp hX.measurable) v, integral_congr_ae heq]
    simp
  have hφ1 : ∀ v : ℝ, φ 1 v = Complex.exp (T.charExponent v) := fun v =>
    charFun_one hT hX v
  have hcont_u : ∀ s : ℝ≥0, Continuous (φ s) := fun s =>
    continuous_charFun (μ := P.map fun ω => DLoc.eval s (X ω))
  have hφadd : ∀ s t : ℝ≥0, ∀ v : ℝ, φ (s + t) v = φ s v * φ t v := by
    intro s t v
    have hind : (fun ω => DLoc.eval s (X ω)) ⟂ᵢ[P]
        (fun ω => DLoc.eval (s + t) (X ω) - DLoc.eval s (X ω)) :=
      hX.indep.indepFun_eval_sub (r := 0) (s := s) (t := s + t) (by simp) (by simp) hX.start
    have hmeas_s : AEMeasurable (fun ω => DLoc.eval s (X ω)) P :=
      ((DLoc.measurable_eval s).comp hX.measurable).aemeasurable
    have hmeas_inc : AEMeasurable
        (fun ω => DLoc.eval (s + t) (X ω) - DLoc.eval s (X ω)) P :=
      (((DLoc.measurable_eval (s + t)).comp hX.measurable).sub
        ((DLoc.measurable_eval s).comp hX.measurable)).aemeasurable
    have hchar := congrFun (hind.charFun_map_fun_add_eq_mul hmeas_s hmeas_inc) v
    simp only [Pi.mul_apply] at hchar
    have hfun_eq : (fun ω => DLoc.eval s (X ω) +
        (DLoc.eval (s + t) (X ω) - DLoc.eval s (X ω))) =
        fun ω => DLoc.eval (s + t) (X ω) := by
      funext ω
      ring
    rw [hfun_eq, (hX.stationary s t).map_eq] at hchar
    simpa [φ] using hchar
  have hφ_nsmul : ∀ (n : ℕ) (s : ℝ≥0) (v : ℝ), φ (n • s) v = (φ s v) ^ n := by
    intro n s v
    induction n with
    | zero => simp [φ, hφ0]
    | succ n ih =>
        rw [succ_nsmul, hφadd, ih, pow_succ]
  have hφnat : ∀ (m : ℕ) (v : ℝ),
      φ (m : ℝ≥0) v = Complex.exp ((m : ℝ) * T.charExponent v) := by
    intro m v
    have h1 : φ (m : ℝ≥0) v = (φ 1 v) ^ m := by
      have hm : (m : ℝ≥0) = m • (1 : ℝ≥0) := by simp
      rw [hm, hφ_nsmul]
    rw [h1, hφ1 v, ← Complex.exp_nat_mul]
    exact congrArg Complex.exp (by norm_cast)
  have hφ_rat : ∀ (q : ℚ≥0) (v : ℝ),
      φ (q : ℝ≥0) v = Complex.exp ((q : ℝ) * T.charExponent v) := by
    intro q v
    let n : ℕ := q.den
    let m : ℕ := q.num
    have hnpos : 0 < n := q.den_pos
    have hnq : (n : ℝ≥0) * (q : ℝ≥0) = (m : ℝ≥0) := by
      have h := NNRat.den_mul_eq_num q
      have hcast : ((q.den * q : ℚ≥0) : ℝ≥0) = (q.num : ℝ≥0) :=
        congrArg (fun x : ℚ≥0 => (x : ℝ≥0)) h
      rw [NNRat.cast_mul] at hcast
      simpa [n, m] using hcast
    have hnqR : (n : ℝ) * (q : ℝ) = (m : ℝ) := by
      exact_mod_cast hnq
    let g : ℝ → ℂ := fun w => φ (q : ℝ≥0) w *
      Complex.exp (-((q : ℝ) * T.charExponent w))
    have hgpow : ∀ w, g w ^ n = 1 := by
      intro w
      have hφ_pow : (φ (q : ℝ≥0) w) ^ n = Complex.exp ((m : ℝ) * T.charExponent w) := by
        have h1 := (hφ_nsmul n (q : ℝ≥0) w).symm
        have hns_eq : n • (q : ℝ≥0) = (m : ℝ≥0) := by
          rw [nsmul_eq_mul, hnq]
        rw [hns_eq, hφnat m w] at h1
        exact h1
      have hexp_pow : (Complex.exp (-((q : ℝ) * T.charExponent w))) ^ n =
          Complex.exp (-((m : ℝ) * T.charExponent w)) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        have hnqC : (n : ℂ) * (q : ℂ) = (m : ℂ) := by exact_mod_cast hnqR
        have hqC : ((q : ℝ) : ℂ) = (q : ℂ) := by norm_cast
        have hmC : ((m : ℝ) : ℂ) = (m : ℂ) := by norm_cast
        rw [hqC, hmC]
        calc
          (n : ℂ) * -((q : ℂ) * T.charExponent w) =
              -(((n : ℂ) * (q : ℂ)) * T.charExponent w) := by ring
          _ = -((m : ℂ) * T.charExponent w) := by rw [hnqC]
      dsimp only [g]
      rw [mul_pow, hφ_pow, hexp_pow, ← Complex.exp_add]
      have hzero : (((m : ℝ) : ℂ) * T.charExponent w) +
          -(((m : ℝ) : ℂ) * T.charExponent w) = 0 := by ring
      rw [hzero, Complex.exp_zero]
    have hgcont : Continuous g := by
      have hΨ : Continuous (fun w : ℝ => T.charExponent w) := continuous_charExponent T hT
      have harg : Continuous (fun w : ℝ => -(((q : ℝ) : ℂ) * T.charExponent w)) :=
        (continuous_const.mul hΨ).neg
      exact (hcont_u (q : ℝ≥0)).mul (Complex.continuous_exp.comp harg)
    have hg0 : g 0 = 1 := by
      simp [g, φ, charExponent_zero]
    have hgu : g v = 1 :=
      continuous_roots_of_unity_eq_one hnpos hgcont hgpow hg0 v
    change φ (q : ℝ≥0) v * Complex.exp (-((q : ℝ) * T.charExponent v)) = 1 at hgu
    calc
      φ (q : ℝ≥0) v = (φ (q : ℝ≥0) v * Complex.exp (-((q : ℝ) * T.charExponent v))) *
          Complex.exp ((q : ℝ) * T.charExponent v) := by
            rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp ((q : ℝ) * T.charExponent v) := by rw [hgu, one_mul]
  obtain ⟨q, _, hq_gt, hq_tendsto⟩ :=
    Real.exists_seq_rat_strictAnti_tendsto (t : ℝ)
  have hq_ge : ∀ k, (t : ℝ) ≤ (q k : ℝ) := fun k => (hq_gt k).le
  have hq_pos : ∀ k, (0 : ℚ) ≤ q k := fun k => by
    have h := hq_ge k
    exact_mod_cast le_trans t.coe_nonneg h
  let r : ℕ → ℝ≥0 := fun k => ⟨(q k : ℝ), le_trans t.coe_nonneg (hq_ge k)⟩
  let qnn : ℕ → ℚ≥0 := fun k => (q k).toNNRat
  have hqnn_eq : ∀ k, (qnn k : ℝ≥0) = r k := by
    intro k
    ext
    change ((qnn k : ℝ≥0) : ℝ) = (q k : ℝ)
    have h1 : (qnn k : ℚ) = q k := Rat.coe_toNNRat (q k) (hq_pos k)
    have h2 : ((qnn k : ℝ≥0) : ℝ) = ((qnn k : ℚ) : ℝ) := rfl
    rw [h2, h1]
  have hr_tendsto : Tendsto r atTop (𝓝 t) := by
    apply tendsto_subtype_rng.mpr
    simpa [r] using hq_tendsto
  have hr_gt : ∀ k, t < r k := by
    intro k
    have hltR : (t : ℝ) < (r k : ℝ) := by
      have hrk : (r k : ℝ) = (q k : ℝ) := rfl
      rw [hrk]
      exact hq_gt k
    exact_mod_cast hltR
  have hr_within : Tendsto r atTop (𝓝[>] t) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hr_tendsto, eventually_atTop.mpr ⟨0, fun k _ => hr_gt k⟩⟩
  have hLHS : Tendsto (fun k => φ (r k) u) atTop (𝓝 (φ t u)) := by
    simpa [φ, Function.comp_def] using (charFun_tendsto_right hX t u).comp hr_within
  have hRHS : Tendsto (fun k => Complex.exp ((r k : ℝ) * T.charExponent u)) atTop
      (𝓝 (Complex.exp ((t : ℝ) * T.charExponent u))) := by
    have h1 : Tendsto (fun k => (r k : ℝ)) atTop (𝓝 (t : ℝ)) := by
      have hfun : (fun k : ℕ => (r k : ℝ)) = fun k : ℕ => (q k : ℝ) := by
        funext k
        rfl
      rw [hfun]
      exact hq_tendsto
    have h2 : Tendsto (fun k => ((r k : ℝ) : ℂ) * T.charExponent u) atTop
        (𝓝 (((t : ℝ) : ℂ) * T.charExponent u)) :=
      ((Complex.continuous_ofReal.tendsto (t : ℝ)).comp h1).mul_const (T.charExponent u)
    have h3 := (Complex.continuous_exp.tendsto _).comp h2
    simpa [Function.comp_def] using h3
  have heq_all : ∀ k, φ (r k) u = Complex.exp ((r k : ℝ) * T.charExponent u) := by
    intro k
    have h := hφ_rat (qnn k) u
    rw [hqnn_eq k] at h
    have hcast : (qnn k : ℝ) = (r k : ℝ) :=
      congrArg (fun x : ℝ≥0 => (x : ℝ)) (hqnn_eq k)
    rwa [hcast] at h
  have hfinal := tendsto_nhds_unique_of_eventuallyEq hLHS hRHS (Eventually.of_forall heq_all)
  simpa [φ] using hfinal

end LevyMaps
