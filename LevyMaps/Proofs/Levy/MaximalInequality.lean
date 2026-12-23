module

public import LevyMaps.Proofs.Levy.Maximal

/-!
# A maximal inequality with a universal constant
-/

set_option autoImplicit false

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal unitInterval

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
private lemma integrable_complexPsi_kernel (T : LevyTriple) (hπ : T.π (Set.Iic 0) = 0)
    (hint : Integrable (fun r : ℝ => min r (r ^ 2)) T.π) {z : ℂ}
    (hz : 0 ≤ z.re) :
    Integrable (fun r : ℝ => Complex.exp (-z * r) - 1 + z * r) T.π := by
  have hcont : Continuous (fun r : ℝ => Complex.exp (-z * r) - 1 + z * r) := by
    fun_prop
  refine (hint.const_mul (3 * (1 + ‖z‖ ^ 2))).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_pos_of_measure_Iic_zero hπ] with r hr
  exact norm_complexPsi_kernel_le z hz hr.le

private lemma differentiableOn_complexPsi (T : LevyTriple) (hπ : T.π (Set.Iic 0) = 0)
    (hint : Integrable (fun r : ℝ => min r (r ^ 2)) T.π) :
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
    (integrable_complexPsi_kernel T hπ hint (le_of_lt hz0))
    (by
      have hcont : Continuous (fun r : ℝ => -r * Complex.exp (-z0 * r) + r) := by
        fun_prop
      exact hcont.aestronglyMeasurable)
    (by
      filter_upwards [ae_pos_of_measure_Iic_zero hπ] with r hr
      intro z hz
      exact norm_complexPsi_deriv_le z (hzre z hz) hR (hzR z hz) hr.le)
    (hint.const_mul (2 * R))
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

private lemma complexPsi_ofReal (T : LevyTriple) (hπ : T.π (Set.Iic 0) = 0)
    (hint : Integrable (fun r : ℝ => min r (r ^ 2)) T.π) {l : ℝ} (hl : 0 ≤ l) :
    complexPsi T (l : ℂ) = (T.psi l : ℂ) := by
  have hsupp := ae_pos_of_measure_Iic_zero hπ
  have hkernel_int : Integrable (fun r : ℝ => Real.exp (-l * r) - 1 + l * r) T.π := by
    have hcont : Continuous (fun r : ℝ => Real.exp (-l * r) - 1 + l * r) := by
      fun_prop
    refine (hint.const_mul (max 1 (l ^ 2))).mono' hcont.aestronglyMeasurable ?_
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

private lemma tendsto_complexPsi (T : LevyTriple) (hπ : T.π (Set.Iic 0) = 0)
    (hint : Integrable (fun r : ℝ => min r (r ^ 2)) T.π) (u : ℝ) :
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
      filter_upwards [ae_pos_of_measure_Iic_zero hπ] with r hr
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
      hF_meas hbound (hint.const_mul (3 * (1 + R ^ 2))) hlim
  exact hpoly.add hint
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

private lemma continuous_charExponent (T : LevyTriple) (hπ : T.π (Set.Iic 0) = 0)
    (hint : Integrable (fun r : ℝ => min r (r ^ 2)) T.π) :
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
      filter_upwards [ae_pos_of_measure_Iic_zero hπ] with r hr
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
      hF_meas hbound (hint.const_mul (3 * (1 + R ^ 2))) hlim
  exact hpoly.add hint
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
    (hπ : T.π (Set.Iic 0) = 0)
    (hint : Integrable (fun r : ℝ => min r (r ^ 2)) T.π) (hX : IsLevyProcess T X P) (u : ℝ) :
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
    (differentiableOn_complexPsi T hπ hint).analyticOnNhd hSopen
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
    rw [hMGF, complexPsi_ofReal T hπ hint hl.le]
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
      simpa [add_comm] using tendsto_complexPsi T hπ hint u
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
private theorem mim_charFun_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} (hπ : T.π (Set.Iic 0) = 0)
    (hint : Integrable (fun r : ℝ => min r (r ^ 2)) T.π) (hX : IsLevyProcess T X P)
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
    charFun_one hπ hint hX v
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
      have hΨ : Continuous (fun w : ℝ => T.charExponent w) := continuous_charExponent T hπ hint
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

private lemma maximal_norm_exp_sub_one_sub_id_le {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1 - w‖ ≤ 3 * min ‖w‖ (‖w‖ ^ 2) := by
  by_cases hw1 : ‖w‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_sub_id_le hw1
    rw [min_eq_right (by nlinarith [norm_nonneg w])]
    nlinarith [norm_nonneg w]
  · have hexp : ‖Complex.exp w‖ ≤ 1 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hw
    rw [min_eq_left (by nlinarith [norm_nonneg w])]
    calc
      ‖Complex.exp w - 1 - w‖ ≤ ‖Complex.exp w - 1‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp w‖ + 1) + ‖w‖ :=
        add_le_add (by simpa only [norm_one] using norm_sub_le (Complex.exp w) (1 : ℂ)) le_rfl
      _ ≤ 3 * ‖w‖ := by linarith

private lemma mim_ae_nonneg {T : LevyTriple} (hπ : T.π (Set.Iic 0) = 0) :
    ∀ᵐ r ∂T.π, 0 ≤ r := by
  have hpos : ∀ᵐ r ∂T.π, 0 < r := by
    rw [ae_iff]
    have hset : {r : ℝ | ¬ 0 < r} = Set.Iic 0 := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, not_lt]
    rw [hset, hπ]
  filter_upwards [hpos] with r hr
  exact hr.le

private lemma maximal_kernel_bound {x u r : ℝ}
    (hx : 0 < x) (hu : |u| ≤ 2 * x⁻¹) (hr : 0 ≤ r) :
    ‖Complex.exp (Complex.I * u * r) - 1 - Complex.I * u * r‖ ≤
      36 * LevyKernel.kernel (x⁻¹ * r) := by
  have hw : (Complex.I * (u : ℂ) * (r : ℂ)).re ≤ 0 := by simp
  have h := maximal_norm_exp_sub_one_sub_id_le hw
  have hnorm : ‖Complex.I * (u : ℂ) * (r : ℂ)‖ = |u| * r := by
    simp [Complex.norm_real, abs_of_nonneg hr]
  rw [hnorm] at h
  have ha : 0 ≤ |u| * r := mul_nonneg (abs_nonneg u) hr
  have hb : 0 ≤ x⁻¹ * r := mul_nonneg (inv_nonneg.mpr hx.le) hr
  have hur : |u| * r ≤ 2 * (x⁻¹ * r) := by
    have := mul_le_mul_of_nonneg_right hu hr
    nlinarith
  have hsq : (|u| * r) ^ 2 ≤ (2 * (x⁻¹ * r)) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hur) (add_nonneg ha (by positivity : 0 ≤ 2 * (x⁻¹ * r)))]
  have hmin : min (|u| * r) ((|u| * r) ^ 2) ≤
      4 * LevyKernel.truncation (x⁻¹ * r) := by
    refine (min_le_min hur hsq).trans ?_
    rw [LevyKernel.truncation]
    rw [mul_min_of_nonneg (x⁻¹ * r) ((x⁻¹ * r) ^ 2) (by norm_num : (0 : ℝ) ≤ 4)]
    exact le_min
      ((min_le_left _ _).trans (by nlinarith))
      ((min_le_right _ _).trans (by ring_nf; exact le_rfl))
  have hk := LevyKernel.third_truncation_le_kernel hb
  change (1 / 3 : ℝ) * min (x⁻¹ * r) ((x⁻¹ * r) ^ 2) ≤ LevyKernel.kernel (x⁻¹ * r) at hk
  calc
    ‖Complex.exp (Complex.I * u * r) - 1 - Complex.I * u * r‖
        ≤ 3 * min (|u| * r) ((|u| * r) ^ 2) := h
    _ ≤ 3 * (4 * min (x⁻¹ * r) ((x⁻¹ * r) ^ 2)) :=
      mul_le_mul_of_nonneg_left hmin (by norm_num)
    _ = 36 * ((1 / 3 : ℝ) * min (x⁻¹ * r) ((x⁻¹ * r) ^ 2)) := by ring
    _ ≤ 36 * LevyKernel.kernel (x⁻¹ * r) := mul_le_mul_of_nonneg_left hk (by norm_num)

private lemma mim_corrected_exponent_nonneg {T : LevyTriple} (hβ : 0 ≤ T.β)
    {x : ℝ} (hx : 0 < x) : 0 ≤ 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹ := by
  rw [LevyTriple.psi, add_comm, LaplaceExponent.positive_drift_correction]
  exact add_nonneg
    (add_nonneg (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hx.le))
      (mul_nonneg hβ (sq_nonneg _)))
    (LaplaceExponent.jumpPart_nonneg _ _)

private lemma maximal_norm_one_sub_exp_le {z : ℂ} (hz : z.re ≤ 0) :
    ‖1 - Complex.exp z‖ ≤ 2 * ‖z‖ := by
  by_cases hz1 : ‖z‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_le hz1
    rw [← norm_neg]
    simpa only [neg_sub, sub_neg_eq_add, neg_add_rev, neg_neg, add_comm] using h
  · have hnorm : 1 < ‖z‖ := lt_of_not_ge hz1
    have hexp : ‖Complex.exp z‖ ≤ 1 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_one_iff.mpr hz
    calc
      ‖1 - Complex.exp z‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp z‖ := norm_sub_le _ _
      _ ≤ 2 * ‖z‖ := by simp only [norm_one]; linarith

private lemma maximal_kernel_two_mul_le {v : ℝ} (hv : 0 ≤ v) :
    LevyKernel.kernel (2 * v) ≤ 12 * LevyKernel.kernel v := by
  have htr : LevyKernel.truncation (2 * v) ≤ 4 * LevyKernel.truncation v := by
    rw [LevyKernel.truncation, LevyKernel.truncation,
      mul_min_of_nonneg v (v ^ 2) (by norm_num : (0 : ℝ) ≤ 4)]
    exact le_min
      ((min_le_left _ _).trans (by nlinarith))
      ((min_le_right _ _).trans (by nlinarith [sq_nonneg v]))
  have h1 := LevyKernel.kernel_le_truncation (by positivity : 0 ≤ 2 * v)
  have h2 := LevyKernel.third_truncation_le_kernel hv
  calc
    LevyKernel.kernel (2 * v) ≤ LevyKernel.truncation (2 * v) := h1
    _ ≤ 4 * LevyKernel.truncation v := htr
    _ = 12 * ((1 / 3 : ℝ) * LevyKernel.truncation v) := by ring
    _ ≤ 12 * LevyKernel.kernel v := mul_le_mul_of_nonneg_left h2 (by norm_num)

private lemma mim_corrected_exponent_half_le {T : LevyTriple} (hβ : 0 ≤ T.β)
    (hπ : T.π (Set.Iic 0) = 0) (hint : Integrable (fun r : ℝ => min r (r ^ 2)) T.π)
    {x : ℝ} (hx : 0 < x) :
    2 * max T.d 0 * (x / 2)⁻¹ + T.psi (x / 2)⁻¹ ≤
      12 * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹) := by
  have hsupp := mim_ae_nonneg hπ
  have hint : Integrable LevyKernel.truncation T.π := by
    change Integrable (fun r : ℝ => min r (r ^ 2)) T.π
    exact hint
  have hi := LevyKernel.integrable_kernel_mul (lam := x⁻¹) (inv_nonneg.mpr hx.le) hsupp hint
  have hi2 := LevyKernel.integrable_kernel_mul (lam := 2 * x⁻¹)
    (by positivity) hsupp hint
  have hpoint : ∀ᵐ r ∂T.π, LevyKernel.kernel ((2 * x⁻¹) * r) ≤
      12 * LevyKernel.kernel (x⁻¹ * r) := by
    filter_upwards [hsupp] with r hr
    have h := maximal_kernel_two_mul_le (mul_nonneg (inv_nonneg.mpr hx.le) hr)
    simpa only [mul_assoc] using h
  have hInt : LaplaceExponent.jumpPart T.π (2 * x⁻¹) ≤
      12 * LaplaceExponent.jumpPart T.π x⁻¹ := by
    unfold LaplaceExponent.jumpPart
    calc
      (∫ r, LevyKernel.kernel (2 * x⁻¹ * r) ∂T.π) ≤
          ∫ r, 12 * LevyKernel.kernel (x⁻¹ * r) ∂T.π :=
        integral_mono_ae hi2 (hi.const_mul 12) hpoint
      _ = 12 * ∫ r, LevyKernel.kernel (x⁻¹ * r) ∂T.π := integral_const_mul _ _
  have hinv : (x / 2)⁻¹ = 2 * x⁻¹ := by field_simp
  rw [hinv]
  have hd0 : 0 ≤ |T.d| * x⁻¹ := mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hx.le)
  have hg0 : 0 ≤ T.β * (x⁻¹) ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have hj0 : 0 ≤ LaplaceExponent.jumpPart T.π x⁻¹ := LaplaceExponent.jumpPart_nonneg _ _
  rw [LevyTriple.psi, add_comm (2 * max T.d 0 * (2 * x⁻¹)),
    add_comm (2 * max T.d 0 * x⁻¹), LaplaceExponent.positive_drift_correction,
    LaplaceExponent.positive_drift_correction]
  nlinarith

private lemma mim_measureReal_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc} {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ {x u : ℝ}, 0 < x → |u| ≤ 2 * x⁻¹ →
      ‖T.charExponent u‖ ≤ C * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹))
    (hβ : 0 ≤ T.β) (hπ : T.π (Set.Iic 0) = 0)
    (hint : Integrable (fun r : ℝ => min r (r ^ 2)) T.π)
    (hX : IsLevyProcess T X P) (s : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    (P.map fun ω => DLoc.eval s (X ω)).real {y | x / 2 < |y|} ≤
      48 * C * (s : ℝ) * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹) := by
  let H : ℝ := 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹
  let H2 : ℝ := 2 * max T.d 0 * (x / 2)⁻¹ + T.psi (x / 2)⁻¹
  have hH2 : 0 ≤ H2 := mim_corrected_exponent_nonneg hβ (half_pos hx)
  have hH : 0 ≤ H := mim_corrected_exponent_nonneg hβ hx
  have hhalf : H2 ≤ 12 * H := mim_corrected_exponent_half_le hβ hπ hint hx
  have hpoint : ∀ u ∈ Set.uIoc (-2 * (x / 2)⁻¹) (2 * (x / 2)⁻¹),
      ‖1 - charFun (P.map fun ω => DLoc.eval s (X ω)) u‖ ≤ 2 * (s : ℝ) * (C * H2) := by
    intro u hu
    have hu' : |u| ≤ 2 * (x / 2)⁻¹ := by
      have hpos : 0 < 2 * (x / 2)⁻¹ := by positivity
      rw [Set.mem_uIoc] at hu
      rcases hu with hu | hu <;> rw [abs_le] <;> constructor <;> linarith [hu.1, hu.2]
    rw [mim_charFun_eval hπ hint hX]
    have hre : (((s : ℝ) : ℂ) * T.charExponent u).re ≤ 0 := by
      have hn := norm_charFun_le_one (μ := P.map fun ω => DLoc.eval s (X ω)) u
      rw [mim_charFun_eval hπ hint hX, Complex.norm_exp] at hn
      exact Real.exp_le_one_iff.mp hn
    calc
      ‖1 - Complex.exp ((s : ℝ) * T.charExponent u)‖
          ≤ 2 * ‖((s : ℝ) : ℂ) * T.charExponent u‖ := maximal_norm_one_sub_exp_le hre
      _ = 2 * (s : ℝ) * ‖T.charExponent u‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg]
        ring
      _ ≤ 2 * (s : ℝ) * (C * H2) := by
        gcongr
        exact hC (half_pos hx) hu'
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  have htail := measureReal_abs_gt_le_integral_charFun
    (μ := P.map fun ω => DLoc.eval s (X ω)) (half_pos hx)
  have hlen : |2 * (x / 2)⁻¹ - -2 * (x / 2)⁻¹| = 8 * x⁻¹ := by
    rw [show 2 * (x / 2)⁻¹ - -2 * (x / 2)⁻¹ = 8 * x⁻¹ by field_simp; ring]
    exact abs_of_nonneg (by positivity)
  calc
    (P.map fun ω => DLoc.eval s (X ω)).real {y | x / 2 < |y|}
        ≤ 2⁻¹ * (x / 2) * ‖∫ u in (-2 * (x / 2)⁻¹)..(2 * (x / 2)⁻¹),
            1 - charFun (P.map fun ω => DLoc.eval s (X ω)) u‖ := htail
    _ ≤ 2⁻¹ * (x / 2) * ((2 * (s : ℝ) * (C * H2)) *
          |2 * (x / 2)⁻¹ - -2 * (x / 2)⁻¹|) :=
      mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = 4 * ((s : ℝ) * C * H2) := by rw [hlen]; field_simp; ring
    _ ≤ 4 * ((s : ℝ) * C * (12 * H)) := by
      gcongr
    _ = 48 * C * (s : ℝ) * H := by ring

private lemma mim_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc} {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ {x u : ℝ}, 0 < x → |u| ≤ 2 * x⁻¹ →
      ‖T.charExponent u‖ ≤ C * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹))
    (hβ : 0 ≤ T.β) (hπ : T.π (Set.Iic 0) = 0)
    (hint : Integrable (fun r : ℝ => min r (r ^ 2)) T.π)
    (hX : IsLevyProcess T X P) (δ : ℝ≥0) (n : ℕ) {x : ℝ}
    (hx : 0 < x)
    (hA : 48 * C * ((n • δ : ℝ≥0) : ℝ) * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹) < 1 / 2) :
    P.real {ω | ∃ k ≤ n, x < |DLoc.eval (k • δ) (X ω)|} ≤
      96 * C * ((n • δ : ℝ≥0) : ℝ) * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹) := by
  let H : ℝ := 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹
  have hH : 0 ≤ H := mim_corrected_exponent_nonneg hβ hx
  let Z : ℕ → Ω → ℝ := fun i ω =>
    DLoc.eval ((i + 1) • δ) (X ω) - DLoc.eval (i • δ) (X ω)
  let ν : ProbabilityMeasure ℝ :=
    ⟨P.map fun ω => DLoc.eval δ (X ω), inferInstance⟩
  have hmeas (s : ℝ≥0) : Measurable (fun ω => DLoc.eval s (X ω)) :=
    (DLoc.measurable_eval s).comp hX.measurable
  have hZmeas (i : ℕ) : Measurable (Z i) := (hmeas ((i + 1) • δ)).sub (hmeas (i • δ))
  have hZindep : ProbabilityTheory.iIndepFun Z P := by
    apply hX.indep.nat (t := fun i => i • δ)
    intro i j hij
    exact nsmul_le_nsmul_left δ.coe_nonneg hij
  have hZlaw (i : ℕ) : P.map (Z i) = (ν : Measure ℝ) := by
    have h := (hX.stationary (i • δ) δ).map_eq
    change P.map (Z i) = P.map fun ω => DLoc.eval δ (X ω)
    simpa only [Z, succ_nsmul] using h
  let walk : Ω → ℕ → ℝ := fun ω i => Z i ω
  have hwalk : Measurable walk := measurable_pi_iff.mpr hZmeas
  have hmap : P.map walk = (BGW.Probability.RealWalk.iidLaw ν : Measure (ℕ → ℝ)) := by
    rw [hZindep.map_fun_eq_infinitePi_map hZmeas]
    change Measure.infinitePi (fun i => P.map (Z i)) = Measure.infinitePi (fun _ => (ν : Measure ℝ))
    congr 1
    funext i
    exact hZlaw i
  have hsum (j : ℕ) : (BGW.Probability.RealWalk.sumLaw ν j : Measure ℝ) =
      P.map fun ω => DLoc.eval (j • δ) (X ω) := by
    apply Measure.ext_of_charFun
    funext u
    rw [BGW.Probability.RealWalk.charFun_sumLaw, mim_charFun_eval hπ hint hX]
    change charFun (P.map fun ω => DLoc.eval δ (X ω)) u ^ j = _
    rw [mim_charFun_eval hπ hint hX, ← Complex.exp_nat_mul]
    congr 1
    simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    push_cast
    ring
  have hsafe : ∀ j ≤ n, (1 / 2 : ℝ) ≤
      (BGW.Probability.RealWalk.sumLaw ν j : Measure ℝ).real {y | |y| ≤ x / 2} := by
    intro j hjn
    have htime : j • δ ≤ n • δ := nsmul_le_nsmul_left δ.coe_nonneg hjn
    have htail : (BGW.Probability.RealWalk.sumLaw ν j : Measure ℝ).real {y | x / 2 < |y|} <
        1 / 2 := by
      rw [hsum]
      calc
        (P.map fun ω => DLoc.eval (j • δ) (X ω)).real {y | x / 2 < |y|}
            ≤ 48 * C * ((j • δ : ℝ≥0) : ℝ) * H := mim_measureReal_tail hC0 hC hβ hπ hint hX _ hx
        _ ≤ 48 * C * ((n • δ : ℝ≥0) : ℝ) * H := by
          have htimeR : ((j • δ : ℝ≥0) : ℝ) ≤ ((n • δ : ℝ≥0) : ℝ) := by exact_mod_cast htime
          nlinarith [mul_nonneg hC0 hH]
        _ < 1 / 2 := hA
    have hset : {y : ℝ | |y| ≤ x / 2} = {y : ℝ | x / 2 < |y|}ᶜ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    rw [hset, measureReal_compl (measurableSet_lt measurable_const (by fun_prop)), probReal_univ]
    linarith
  have hpartial (ω : Ω) (k : ℕ) : BGW.Probability.RealWalk.partialSum (walk ω) k =
      DLoc.eval (k • δ) (X ω) - DLoc.eval 0 (X ω) := by
    induction k with
    | zero => simp [BGW.Probability.RealWalk.partialSum]
    | succ k ih =>
      rw [show BGW.Probability.RealWalk.partialSum (walk ω) (k + 1) =
        BGW.Probability.RealWalk.partialSum (walk ω) k + Z k ω by
          simp [BGW.Probability.RealWalk.partialSum, Finset.sum_range_succ]
          rfl, ih]
      simp only [Z, succ_nsmul]
      ring
  have hEW : {ω | ∃ k ≤ n, x < |DLoc.eval (k • δ) (X ω)|} =ᵐ[P]
      walk ⁻¹' BGW.Probability.RealWalk.maxExceed n x := by
    filter_upwards [hX.start] with ω h0
    apply propext
    change (∃ k ≤ n, x < |DLoc.eval (k • δ) (X ω)|) ↔
      ∃ k ≤ n, x < |BGW.Probability.RealWalk.partialSum (walk ω) k|
    simp_rw [hpartial, h0, sub_zero]
  calc
    P.real {ω | ∃ k ≤ n, x < |DLoc.eval (k • δ) (X ω)|} =
        P.real (walk ⁻¹' BGW.Probability.RealWalk.maxExceed n x) :=
      congrArg ENNReal.toReal (measure_congr hEW)
    _ = (P.map walk).real (BGW.Probability.RealWalk.maxExceed n x) :=
      (map_measureReal_apply hwalk (BGW.Probability.RealWalk.measurableSet_maxExceed n x)).symm
    _ = BGW.Probability.RealWalk.maxTail ν n x := by rw [hmap]; rfl
    _ = BGW.Probability.RealWalk.maxTail ν n (2 * (x / 2)) := by ring_nf
    _ ≤ 2 * (BGW.Probability.RealWalk.sumLaw ν n : Measure ℝ).real {y | x / 2 < |y|} :=
      BGW.Probability.RealWalk.maximal_le_two_mul_tail ν n (x / 2) hsafe
    _ = 2 * (P.map fun ω => DLoc.eval (n • δ) (X ω)).real {y | x / 2 < |y|} := by rw [hsum]
    _ ≤ 2 * (48 * C * ((n • δ : ℝ≥0) : ℝ) * H) := by
      gcongr
      exact mim_measureReal_tail hC0 hC hβ hπ hint hX _ hx
    _ = 96 * C * ((n • δ : ℝ≥0) : ℝ) * H := by ring

private lemma mim_exists_dyadic {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t) :
    ∃ m k : ℕ, k ≤ 2 ^ m ∧ a ≤ k • (t / (2 ^ m : ℝ≥0)) ∧
      k • (t / (2 ^ m : ℝ≥0)) < b := by
  have ht : (0 : ℝ) < (t : ℝ) := by
    have : (0 : ℝ) ≤ (a : ℝ) := a.coe_nonneg
    have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    have hbtR : (b : ℝ) ≤ (t : ℝ) := by exact_mod_cast hbt
    linarith
  have he : 0 < (((b : ℝ) - (a : ℝ)) / (t : ℝ)) := by
    have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (y := (1 / 2 : ℝ)) he
    (by norm_num : (1 / 2 : ℝ) < 1)
  let p : ℝ := (2 : ℝ) ^ m
  have hp : 0 < p := by dsimp [p]; positivity
  have hm' : (1 : ℝ) / p < (((b : ℝ) - (a : ℝ)) / (t : ℝ)) := by
    simpa only [p, one_div_pow] using hm
  have hmesh : (t : ℝ) < (((b : ℝ) - (a : ℝ))) * p :=
    by simpa using (div_lt_div_iff₀ hp ht).mp hm'
  let k : ℕ := ⌈(a : ℝ) * p / (t : ℝ)⌉₊
  have ha0 : 0 ≤ (a : ℝ) * p / (t : ℝ) := by positivity
  have hceil : (a : ℝ) * p / (t : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hceil1 : (k : ℝ) < (a : ℝ) * p / (t : ℝ) + 1 := Nat.ceil_lt_add_one ha0
  have haq : (a : ℝ) ≤ (k : ℝ) * (t : ℝ) / p := by
    apply (le_div_iff₀ hp).2
    have h := (div_le_iff₀ ht).mp hceil
    nlinarith
  have hqb : (k : ℝ) * (t : ℝ) / p < (b : ℝ) := by
    apply (div_lt_iff₀ hp).2
    have h := mul_lt_mul_of_pos_right hceil1 ht
    rw [add_mul, div_mul_cancel₀ _ ht.ne'] at h
    nlinarith
  have hkR : (k : ℝ) < p := by
    have hbtR : (b : ℝ) ≤ (t : ℝ) := by exact_mod_cast hbt
    have hqt : (k : ℝ) * (t : ℝ) / p < (t : ℝ) := hqb.trans_le hbtR
    have h := (div_lt_iff₀ hp).mp hqt
    nlinarith
  have hk : k ≤ 2 ^ m := by
    exact_mod_cast (show (k : ℝ) ≤ (2 : ℝ) ^ m by simpa only [p] using hkR.le)
  refine ⟨m, k, hk, ?_, ?_⟩
  · apply NNReal.coe_le_coe.mp
    simpa [nsmul_eq_mul, p, div_eq_mul_inv, mul_assoc] using haq
  · apply NNReal.coe_lt_coe.mp
    simpa [nsmul_eq_mul, p, div_eq_mul_inv, mul_assoc] using hqb
private lemma mim_exists_norm_charExponent_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : LevyTriple}, 0 ≤ T.β → T.π (Set.Iic 0) = 0 →
      Integrable (fun r : ℝ => min r (r ^ 2)) T.π →
      ∀ {x u : ℝ}, 0 < x → |u| ≤ 2 * x⁻¹ →
      ‖T.charExponent u‖ ≤ C * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹) := by
  refine ⟨36, by norm_num, ?_⟩
  intro T hβ hπ hint x u hx hu
  let f : ℝ → ℂ := fun r => Complex.exp (Complex.I * u * r) - 1 - Complex.I * u * r
  have hsupp := mim_ae_nonneg hπ
  have hkint : Integrable (fun r => 36 * LevyKernel.kernel (x⁻¹ * r)) T.π := by
    apply Integrable.const_mul
    apply LevyKernel.integrable_kernel_mul (inv_nonneg.mpr hx.le) hsupp
    change Integrable (fun r : ℝ => min r (r ^ 2)) T.π
    exact hint
  have hf : Integrable f T.π := by
    apply hkint.mono' (by fun_prop)
    filter_upwards [hsupp] with r hr
    exact maximal_kernel_bound hx hu hr
  have hpoint : ∀ᵐ r ∂T.π, ‖f r‖ ≤ 36 * LevyKernel.kernel (x⁻¹ * r) := by
    filter_upwards [hsupp] with r hr
    exact maximal_kernel_bound hx hu hr
  have hInt : ‖∫ r, f r ∂T.π‖ ≤ 36 * LaplaceExponent.jumpPart T.π x⁻¹ := by
    calc
      ‖∫ r, f r ∂T.π‖ ≤ ∫ r, ‖f r‖ ∂T.π := norm_integral_le_integral_norm _
      _ ≤ ∫ r, 36 * LevyKernel.kernel (x⁻¹ * r) ∂T.π :=
        integral_mono_ae hf.norm hkint hpoint
      _ = 36 * LaplaceExponent.jumpPart T.π x⁻¹ := by
        rw [integral_const_mul]
        rfl
  have hd : ‖Complex.I * (T.d : ℂ) * (u : ℂ)‖ ≤ 2 * (|T.d| * x⁻¹) := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg T.d]
  have hu_sq : |u| ^ 2 ≤ (2 * x⁻¹) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (abs_nonneg u)
      (by positivity : 0 ≤ 2 * x⁻¹))]
  have hg : ‖(T.β : ℂ) * (u : ℂ) ^ 2‖ ≤ 4 * (T.β * (x⁻¹) ^ 2) := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_of_nonneg hβ]
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr hu_sq)]
  have hnorm : ‖T.charExponent u‖ ≤
      2 * (|T.d| * x⁻¹) + 4 * (T.β * (x⁻¹) ^ 2) +
        36 * LaplaceExponent.jumpPart T.π x⁻¹ := by
    unfold LevyTriple.charExponent
    calc
      ‖Complex.I * (T.d : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2 + ∫ r, f r ∂T.π‖
          ≤ ‖Complex.I * (T.d : ℂ) * (u : ℂ)‖ + ‖(T.β : ℂ) * (u : ℂ) ^ 2‖ +
            ‖∫ r, f r ∂T.π‖ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add hd hg) hInt
  have hH : 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹ =
      |T.d| * x⁻¹ + T.β * (x⁻¹) ^ 2 + LaplaceExponent.jumpPart T.π x⁻¹ := by
    rw [LevyTriple.psi, add_comm, LaplaceExponent.positive_drift_correction]
  rw [hH]
  have hd0 : 0 ≤ |T.d| * x⁻¹ := mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hx.le)
  have hg0 : 0 ≤ T.β * (x⁻¹) ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have hj0 : 0 ≤ LaplaceExponent.jumpPart T.π x⁻¹ := LaplaceExponent.jumpPart_nonneg _ _
  linarith
private lemma mim_exists_measure_sup_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : LevyTriple} {X : Ω → DLoc}, 0 ≤ T.β → T.π (Set.Iic 0) = 0 →
      Integrable (fun r : ℝ => min r (r ^ 2)) T.π → IsLevyProcess T X P →
      ∀ (t : ℝ≥0) {x : ℝ}, 0 < x →
        P {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} ≤
          ENNReal.ofReal (C * t * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹)) := by
  obtain ⟨C, hCpos, hC⟩ := mim_exists_norm_charExponent_le
  refine ⟨96 * C, mul_pos (by norm_num) hCpos, ?_⟩
  intro T X hβ hπ hint hX t x hx
  let H : ℝ := 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹
  let A : ℝ := 48 * C * (t : ℝ) * H
  have hH : 0 ≤ H := mim_corrected_exponent_nonneg hβ hx
  by_cases hA : A < 1 / 2
  · let δ : ℕ → ℝ≥0 := fun m => t / (2 ^ m : ℝ≥0)
    let E : ℕ → Set Ω := fun m =>
      {ω | ∃ k ≤ 2 ^ m, x < |DLoc.eval (k • δ m) (X ω)|}
    have htime (m : ℕ) : (2 ^ m) • δ m = t := by
      simp only [δ, nsmul_eq_mul]
      field_simp
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      ring
    have hgrid (m : ℕ) : P.real (E m) ≤ 96 * C * (t : ℝ) * H := by
      have hAm : 48 * C * (((2 ^ m) • δ m : ℝ≥0) : ℝ) * H < 1 / 2 := by
        rw [htime]
        exact hA
      simpa only [htime] using mim_grid hCpos.le (hC hβ hπ hint) hβ hπ hint hX (δ m) (2 ^ m) hx hAm
    have hδ (m : ℕ) : δ m = 2 • δ (m + 1) := by
      simp only [δ, nsmul_eq_mul, pow_succ, Nat.cast_ofNat, div_eq_mul_inv,
        mul_inv_rev]
      ring
    have hmono : Monotone E := by
      apply monotone_nat_of_le_succ
      intro m ω hω
      rcases hω with ⟨k, hk, hxk⟩
      refine ⟨2 * k, ?_, ?_⟩
      · rw [pow_succ]
        omega
      · have heq : (2 * k) • δ (m + 1) = k • δ m := by
          rw [hδ]
          simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          ring
        rwa [heq]
    have hUnion : (⋃ m, E m) = {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} := by
      ext ω
      constructor
      · intro hω
        rcases Set.mem_iUnion.mp hω with ⟨m, k, hk, hxk⟩
        refine ⟨k • δ m, ?_, hxk⟩
        calc
          k • δ m ≤ (2 ^ m) • δ m := nsmul_le_nsmul_left (δ m).coe_nonneg hk
          _ = t := htime m
      · rintro ⟨s, hst, hxs⟩
        by_cases hs : s = t
        · subst s
          apply Set.mem_iUnion.mpr
          refine ⟨0, 1, by norm_num, ?_⟩
          simpa only [E, δ, pow_zero, Nat.cast_one, div_one, one_smul] using hxs
        · have hstlt : s < t := lt_of_le_of_ne hst hs
          have hcont : ∀ᶠ q in 𝓝[Set.Ioi s] s, x < |DLoc.eval q (X ω)| := by
            have hc := (X ω).2.isRightContinuous s
            have hn := hc.norm.eventually
              (isOpen_Ioi.mem_nhds (show x < ‖DLoc.eval s (X ω)‖ by simpa using hxs))
            simpa only [DLoc.eval, Real.norm_eq_abs] using hn
          obtain ⟨b, hsb, hb⟩ := (nhdsGT_basis s).mem_iff.mp hcont
          let c : ℝ≥0 := min b t
          have hsc : s < c := lt_min hsb hstlt
          have hct : c ≤ t := min_le_right _ _
          obtain ⟨m, k, hk, hsq, hqc⟩ := mim_exists_dyadic hsc hct
          apply Set.mem_iUnion.mpr
          refine ⟨m, k, hk, ?_⟩
          have hqb : k • δ m < b := hqc.trans_le (min_le_left _ _)
          rcases hsq.eq_or_lt with heq | hsq'
          · rwa [← heq]
          · exact hb ⟨hsq', hqb⟩
    have htend := tendsto_measure_iUnion_atTop (μ := P) hmono
    have htendReal := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ m, E m))).comp htend
    change Tendsto (fun m => P.real (E m)) atTop (𝓝 (P.real (⋃ m, E m))) at htendReal
    have hreal : P.real {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} ≤
        96 * C * (t : ℝ) * H := by
      rw [← hUnion]
      exact le_of_tendsto htendReal (Eventually.of_forall hgrid)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|})]
    exact ENNReal.ofReal_le_ofReal hreal
  · have hA' : 1 / 2 ≤ A := le_of_not_gt hA
    calc
      P {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (96 * C * (t : ℝ) * H) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [A] at hA'
        linarith

private lemma mim_exp_one_mul_kernel_ge_one {y : ℝ} (hy : 1 ≤ y) :
    1 ≤ Real.exp 1 * LevyKernel.kernel y := by
  have hu : 0 ≤ y - 1 := by linarith
  have h1 : 1 - Real.exp (-(y - 1)) ≤ y - 1 := by
    have h := Real.add_one_le_exp (-(y - 1))
    linarith
  have he : 1 ≤ Real.exp 1 := by
    simp
  have h2 : y - 1 ≤ Real.exp 1 * (y - 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he) hu]
  have hexp : Real.exp (-y) = Real.exp (-1) * Real.exp (-(y - 1)) := by
    rw [show -y = -1 + -(y - 1) by ring, Real.exp_add]
  have hcancel : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add]
    simp
  have hrewrite : Real.exp 1 * LevyKernel.kernel y =
      Real.exp (-(y - 1)) + Real.exp 1 * (y - 1) := by
    unfold LevyKernel.kernel
    rw [hexp]
    calc
      Real.exp 1 * (Real.exp (-1) * Real.exp (-(y - 1)) - 1 + y)
          = (Real.exp 1 * Real.exp (-1)) * Real.exp (-(y - 1)) +
              Real.exp 1 * (y - 1) := by ring
      _ = Real.exp (-(y - 1)) + Real.exp 1 * (y - 1) := by rw [hcancel, one_mul]
  rw [hrewrite]
  linarith

private lemma mim_jump_tail_le {T : LevyTriple} (hβ : 0 ≤ T.β)
    (hπ : T.π (Set.Iic 0) = 0)
    (hint : Integrable (fun r : ℝ => min r (r ^ 2)) T.π)
    {x : ℝ} (hx : 0 < x) :
    T.π (Set.Ioi x) ≤
      ENNReal.ofReal (Real.exp 1 * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹)) := by
  let H : ℝ := 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹
  have hsupp := mim_ae_nonneg hπ
  have htrunc : Integrable LevyKernel.truncation T.π := by
    change Integrable (fun r : ℝ => min r (r ^ 2)) T.π
    exact hint
  have hkint : Integrable (fun r : ℝ => LevyKernel.kernel (x⁻¹ * r)) T.π :=
    LevyKernel.integrable_kernel_mul (inv_nonneg.mpr hx.le) hsupp htrunc
  have hfint : Integrable (fun r : ℝ => Real.exp 1 * LevyKernel.kernel (x⁻¹ * r)) T.π :=
    hkint.const_mul (Real.exp 1)
  have hfnonneg : ∀ᵐ r ∂T.π, 0 ≤ Real.exp 1 * LevyKernel.kernel (x⁻¹ * r) :=
    Eventually.of_forall fun r =>
      mul_nonneg (Real.exp_pos 1).le (LevyKernel.kernel_nonneg _)
  have hmeas : MeasurableSet (Set.Ioi x) := measurableSet_Ioi
  have hstep1 : T.π (Set.Ioi x) =
      ∫⁻ r in Set.Ioi x, (1 : ℝ≥0∞) ∂T.π := (setLIntegral_one _).symm
  have hstep2 : ∫⁻ r in Set.Ioi x, (1 : ℝ≥0∞) ∂T.π ≤
      ∫⁻ r in Set.Ioi x,
        ENNReal.ofReal (Real.exp 1 * LevyKernel.kernel (x⁻¹ * r)) ∂T.π := by
    apply setLIntegral_mono' hmeas
    intro r hr
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply mim_exp_one_mul_kernel_ge_one
    have hxinv : 0 < x⁻¹ := inv_pos.mpr hx
    have hmul := mul_lt_mul_of_pos_left hr hxinv
    rw [inv_mul_cancel₀ hx.ne'] at hmul
    exact hmul.le
  have hstep3 : ∫⁻ r in Set.Ioi x,
        ENNReal.ofReal (Real.exp 1 * LevyKernel.kernel (x⁻¹ * r)) ∂T.π ≤
      ∫⁻ r, ENNReal.ofReal (Real.exp 1 * LevyKernel.kernel (x⁻¹ * r)) ∂T.π := by
    simpa only [Measure.restrict_univ] using
      (lintegral_mono_set (s := Set.Ioi x) (t := Set.univ)
        (f := fun r => ENNReal.ofReal (Real.exp 1 * LevyKernel.kernel (x⁻¹ * r)))
        (Set.subset_univ _))
  have hstep4 : (∫⁻ r,
        ENNReal.ofReal (Real.exp 1 * LevyKernel.kernel (x⁻¹ * r)) ∂T.π) =
      ENNReal.ofReal (∫ r, Real.exp 1 * LevyKernel.kernel (x⁻¹ * r) ∂T.π) :=
    (ofReal_integral_eq_lintegral_ofReal hfint hfnonneg).symm
  have hH_eq : H =
      |T.d| * x⁻¹ + T.β * (x⁻¹) ^ 2 + LaplaceExponent.jumpPart T.π x⁻¹ := by
    dsimp [H]
    rw [LevyTriple.psi, add_comm, LaplaceExponent.positive_drift_correction]
  have hInt : (∫ r, Real.exp 1 * LevyKernel.kernel (x⁻¹ * r) ∂T.π) ≤ Real.exp 1 * H := by
    rw [integral_const_mul]
    have hj : LaplaceExponent.jumpPart T.π x⁻¹ ≤ H := by
      rw [hH_eq]
      have hd0 : 0 ≤ |T.d| * x⁻¹ := mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hx.le)
      have hg0 : 0 ≤ T.β * (x⁻¹) ^ 2 := mul_nonneg hβ (sq_nonneg _)
      linarith
    calc
      Real.exp 1 * ∫ r, LevyKernel.kernel (x⁻¹ * r) ∂T.π
          = Real.exp 1 * LaplaceExponent.jumpPart T.π x⁻¹ := rfl
      _ ≤ Real.exp 1 * H :=
        mul_le_mul_of_nonneg_left hj (Real.exp_pos 1).le
  calc
    T.π (Set.Ioi x) ≤
        ∫⁻ r, ENNReal.ofReal (Real.exp 1 * LevyKernel.kernel (x⁻¹ * r)) ∂T.π :=
      hstep1.le.trans (hstep2.trans hstep3)
    _ = ENNReal.ofReal (∫ r, Real.exp 1 * LevyKernel.kernel (x⁻¹ * r) ∂T.π) := hstep4
    _ ≤ ENNReal.ofReal (Real.exp 1 * H) := ENNReal.ofReal_le_ofReal hInt

private lemma mim_norm_charExponent_le {T : LevyTriple} (hβ : 0 ≤ T.β)
    (hπ : T.π (Set.Iic 0) = 0)
    (hint : Integrable (fun r : ℝ => min r (r ^ 2)) T.π)
    {x u : ℝ} (hx : 0 < x) (hu : |u| ≤ 2 * x⁻¹) :
    ‖T.charExponent u‖ ≤ 36 * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹) := by
  let f : ℝ → ℂ := fun r => Complex.exp (Complex.I * u * r) - 1 - Complex.I * u * r
  have hsupp := mim_ae_nonneg hπ
  have hkint : Integrable (fun r => 36 * LevyKernel.kernel (x⁻¹ * r)) T.π := by
    apply Integrable.const_mul
    apply LevyKernel.integrable_kernel_mul (inv_nonneg.mpr hx.le) hsupp
    change Integrable (fun r : ℝ => min r (r ^ 2)) T.π
    exact hint
  have hf : Integrable f T.π := by
    apply hkint.mono' (by fun_prop)
    filter_upwards [hsupp] with r hr
    exact maximal_kernel_bound hx hu hr
  have hpoint : ∀ᵐ r ∂T.π, ‖f r‖ ≤ 36 * LevyKernel.kernel (x⁻¹ * r) := by
    filter_upwards [hsupp] with r hr
    exact maximal_kernel_bound hx hu hr
  have hInt : ‖∫ r, f r ∂T.π‖ ≤ 36 * LaplaceExponent.jumpPart T.π x⁻¹ := by
    calc
      ‖∫ r, f r ∂T.π‖ ≤ ∫ r, ‖f r‖ ∂T.π := norm_integral_le_integral_norm _
      _ ≤ ∫ r, 36 * LevyKernel.kernel (x⁻¹ * r) ∂T.π :=
        integral_mono_ae hf.norm hkint hpoint
      _ = 36 * LaplaceExponent.jumpPart T.π x⁻¹ := by
        rw [integral_const_mul]
        rfl
  have hd : ‖Complex.I * (T.d : ℂ) * (u : ℂ)‖ ≤ 2 * (|T.d| * x⁻¹) := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [abs_nonneg T.d]
  have hu_sq : |u| ^ 2 ≤ (2 * x⁻¹) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg (abs_nonneg u)
      (by positivity : 0 ≤ 2 * x⁻¹))]
  have hg : ‖(T.β : ℂ) * (u : ℂ) ^ 2‖ ≤ 4 * (T.β * (x⁻¹) ^ 2) := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_of_nonneg hβ]
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr hu_sq)]
  have hnorm : ‖T.charExponent u‖ ≤
      2 * (|T.d| * x⁻¹) + 4 * (T.β * (x⁻¹) ^ 2) +
        36 * LaplaceExponent.jumpPart T.π x⁻¹ := by
    unfold LevyTriple.charExponent
    calc
      ‖Complex.I * (T.d : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2 + ∫ r, f r ∂T.π‖
          ≤ ‖Complex.I * (T.d : ℂ) * (u : ℂ)‖ + ‖(T.β : ℂ) * (u : ℂ) ^ 2‖ +
            ‖∫ r, f r ∂T.π‖ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add hd hg) hInt
  have hH : 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹ =
      |T.d| * x⁻¹ + T.β * (x⁻¹) ^ 2 + LaplaceExponent.jumpPart T.π x⁻¹ := by
    rw [LevyTriple.psi, add_comm, LaplaceExponent.positive_drift_correction]
  rw [hH]
  have hd0 : 0 ≤ |T.d| * x⁻¹ := mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hx.le)
  have hg0 : 0 ≤ T.β * (x⁻¹) ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have hj0 : 0 ≤ LaplaceExponent.jumpPart T.π x⁻¹ := LaplaceExponent.jumpPart_nonneg _ _
  calc
    ‖T.charExponent u‖ ≤ 2 * (|T.d| * x⁻¹) + 4 * (T.β * (x⁻¹) ^ 2) +
        36 * LaplaceExponent.jumpPart T.π x⁻¹ := hnorm
    _ ≤ 36 * (|T.d| * x⁻¹) + 36 * (T.β * (x⁻¹) ^ 2) +
        36 * LaplaceExponent.jumpPart T.π x⁻¹ := by nlinarith [hd0, hg0, hj0]
    _ = 36 * (|T.d| * x⁻¹ + T.β * (x⁻¹) ^ 2 +
        LaplaceExponent.jumpPart T.π x⁻¹) := by ring

private lemma mim_sup_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
    (hβ : 0 ≤ T.β) (hπ : T.π (Set.Iic 0) = 0)
    (hint : Integrable (fun r : ℝ => min r (r ^ 2)) T.π)
    (hX : IsLevyProcess T X P) (t : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    P {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} ≤
      ENNReal.ofReal (96 * 36 * t * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹)) := by
  let C : ℝ := 36
  have hCpos : 0 < C := by norm_num [C]
  have hC : ∀ {x u : ℝ}, 0 < x → |u| ≤ 2 * x⁻¹ →
      ‖T.charExponent u‖ ≤ C * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹) := by
    intro x u hx hu
    simpa [C] using mim_norm_charExponent_le hβ hπ hint hx hu
  change P {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} ≤
      ENNReal.ofReal (96 * C * t * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹))
  let H : ℝ := 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹
  let A : ℝ := 48 * C * (t : ℝ) * H
  have hH : 0 ≤ H := mim_corrected_exponent_nonneg hβ hx
  by_cases hA : A < 1 / 2
  · let δ : ℕ → ℝ≥0 := fun m => t / (2 ^ m : ℝ≥0)
    let E : ℕ → Set Ω := fun m =>
      {ω | ∃ k ≤ 2 ^ m, x < |DLoc.eval (k • δ m) (X ω)|}
    have htime (m : ℕ) : (2 ^ m) • δ m = t := by
      simp only [δ, nsmul_eq_mul]
      field_simp
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      ring
    have hgrid (m : ℕ) : P.real (E m) ≤ 96 * C * (t : ℝ) * H := by
      have hAm : 48 * C * (((2 ^ m) • δ m : ℝ≥0) : ℝ) * H < 1 / 2 := by
        rw [htime]
        exact hA
      simpa only [htime] using mim_grid hCpos.le hC hβ hπ hint hX (δ m) (2 ^ m) hx hAm
    have hδ (m : ℕ) : δ m = 2 • δ (m + 1) := by
      simp only [δ, nsmul_eq_mul, pow_succ, Nat.cast_ofNat, div_eq_mul_inv,
        mul_inv_rev]
      ring
    have hmono : Monotone E := by
      apply monotone_nat_of_le_succ
      intro m ω hω
      rcases hω with ⟨k, hk, hxk⟩
      refine ⟨2 * k, ?_, ?_⟩
      · rw [pow_succ]
        omega
      · have heq : (2 * k) • δ (m + 1) = k • δ m := by
          rw [hδ]
          simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          ring
        rwa [heq]
    have hUnion : (⋃ m, E m) = {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} := by
      ext ω
      constructor
      · intro hω
        rcases Set.mem_iUnion.mp hω with ⟨m, k, hk, hxk⟩
        refine ⟨k • δ m, ?_, hxk⟩
        calc
          k • δ m ≤ (2 ^ m) • δ m := nsmul_le_nsmul_left (δ m).coe_nonneg hk
          _ = t := htime m
      · rintro ⟨s, hst, hxs⟩
        by_cases hs : s = t
        · subst s
          apply Set.mem_iUnion.mpr
          refine ⟨0, 1, by norm_num, ?_⟩
          simpa only [E, δ, pow_zero, Nat.cast_one, div_one, one_smul] using hxs
        · have hstlt : s < t := lt_of_le_of_ne hst hs
          have hcont : ∀ᶠ q in 𝓝[Set.Ioi s] s, x < |DLoc.eval q (X ω)| := by
            have hc := (X ω).2.isRightContinuous s
            have hn := hc.norm.eventually
              (isOpen_Ioi.mem_nhds (show x < ‖DLoc.eval s (X ω)‖ by simpa using hxs))
            simpa only [DLoc.eval, Real.norm_eq_abs] using hn
          obtain ⟨b, hsb, hb⟩ := (nhdsGT_basis s).mem_iff.mp hcont
          let c : ℝ≥0 := min b t
          have hsc : s < c := lt_min hsb hstlt
          have hct : c ≤ t := min_le_right _ _
          obtain ⟨m, k, hk, hsq, hqc⟩ := mim_exists_dyadic hsc hct
          apply Set.mem_iUnion.mpr
          refine ⟨m, k, hk, ?_⟩
          have hqb : k • δ m < b := hqc.trans_le (min_le_left _ _)
          rcases hsq.eq_or_lt with heq | hsq'
          · rwa [← heq]
          · exact hb ⟨hsq', hqb⟩
    have htend := tendsto_measure_iUnion_atTop (μ := P) hmono
    have htendReal := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ m, E m))).comp htend
    change Tendsto (fun m => P.real (E m)) atTop (𝓝 (P.real (⋃ m, E m))) at htendReal
    have hreal : P.real {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} ≤
        96 * C * (t : ℝ) * H := by
      rw [← hUnion]
      exact le_of_tendsto htendReal (Eventually.of_forall hgrid)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|})]
    exact ENNReal.ofReal_le_ofReal hreal
  · have hA' : 1 / 2 ≤ A := le_of_not_gt hA
    calc
      P {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (96 * C * (t : ℝ) * H) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [A] at hA'
        linarith

/-- The maximal inequality of Lemma 5.2, with one constant for all Lévy processes without negative jumps. -/
theorem exists_levy_maximal_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {T : LevyTriple} {X : Ω → DLoc}, 0 ≤ T.β → T.π (Iic 0) = 0 →
      Integrable (fun r : ℝ => min r (r ^ 2)) T.π → IsLevyProcess T X P →
      ∀ (t : ℝ≥0) {x : ℝ}, 0 < x →
        P {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} + t * T.π (Ioi x) ≤
          ENNReal.ofReal (C * t * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹)) := by
  refine ⟨96 * 36 + Real.exp 1, by positivity, ?_⟩
  intro Ω _ P _ T X hβ hπ hint hX t x hx
  let H : ℝ := 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹
  have hH : 0 ≤ H := mim_corrected_exponent_nonneg hβ hx
  have hfirst : P {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} ≤
      ENNReal.ofReal (96 * 36 * (t : ℝ) * H) :=
    mim_sup_le hβ hπ hint hX t hx
  have hsecond : T.π (Set.Ioi x) ≤ ENNReal.ofReal (Real.exp 1 * H) :=
    mim_jump_tail_le hβ hπ hint hx
  have ha0 : 0 ≤ 96 * 36 * (t : ℝ) * H :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by norm_num)) t.coe_nonneg) hH
  have hb0 : 0 ≤ (t : ℝ) * (Real.exp 1 * H) :=
    mul_nonneg t.coe_nonneg (mul_nonneg (Real.exp_pos 1).le hH)
  have hsecond' : (t : ℝ≥0∞) * T.π (Set.Ioi x) ≤
      ENNReal.ofReal ((t : ℝ) * (Real.exp 1 * H)) := by
    calc
      (t : ℝ≥0∞) * T.π (Set.Ioi x)
          ≤ (t : ℝ≥0∞) * ENNReal.ofReal (Real.exp 1 * H) :=
            mul_le_mul_of_nonneg_left hsecond (by positivity : (0 : ℝ≥0∞) ≤ (t : ℝ≥0∞))
      _ = ENNReal.ofReal ((t : ℝ) * (Real.exp 1 * H)) := by
            rw [← ENNReal.ofReal_coe_nnreal (p := t), ← ENNReal.ofReal_mul t.coe_nonneg]
  have hsum : ENNReal.ofReal (96 * 36 * (t : ℝ) * H) +
      ENNReal.ofReal ((t : ℝ) * (Real.exp 1 * H)) =
      ENNReal.ofReal ((96 * 36 + Real.exp 1) * t * H) := by
    rw [← ENNReal.ofReal_add ha0 hb0]
    congr 1
    ring
  calc
    P {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} + (t : ℝ≥0∞) * T.π (Set.Ioi x)
        ≤ ENNReal.ofReal (96 * 36 * (t : ℝ) * H) +
            ENNReal.ofReal ((t : ℝ) * (Real.exp 1 * H)) :=
          add_le_add hfirst hsecond'
    _ = ENNReal.ofReal ((96 * 36 + Real.exp 1) * t * H) := hsum

end LevyMaps
