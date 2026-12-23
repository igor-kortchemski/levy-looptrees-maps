module

public import LevyMaps.Proofs.Levy.CharFun
public import LevyMaps.Proofs.Levy.Inversion
public import LevyMaps.Proofs.Levy.Laplace
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Proof of the transition densities
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod
open Filter Topology
open scoped NNReal Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}

/-- For positive `l`, the function `(1 - exp (-l x)) / l` is nonincreasing in `l`. -/
private lemma one_sub_exp_div_antitone {x l1 l2 : ℝ} (hl1 : 0 < l1) (hle : l1 ≤ l2) :
    (1 - Real.exp (-l2 * x)) / l2 ≤ (1 - Real.exp (-l1 * x)) / l1 := by
  have hl2 : 0 < l2 := hl1.trans_le hle
  let t : ℝ := l1 / l2
  have ht0 : 0 ≤ t := div_nonneg hl1.le hl2.le
  have ht1 : t ≤ 1 := (div_le_one hl2).mpr hle
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-l2 * x))
    (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
  have harg : (1 - t) • (0 : ℝ) + t • (-l2 * x) = -l1 * x := by
    simp only [smul_eq_mul, t]
    field_simp [hl2.ne']
    ring
  rw [harg, Real.exp_zero] at hconv
  have hmain : l1 * (1 - Real.exp (-l2 * x)) ≤ l2 * (1 - Real.exp (-l1 * x)) := by
    have hmul : l2 * Real.exp (-l1 * x) ≤
        l2 * (1 - l1 / l2 + (l1 / l2) * Real.exp (-l2 * x)) :=
      mul_le_mul_of_nonneg_left (by simpa [t] using hconv) hl2.le
    have hsimp : l2 * (1 - l1 / l2 + (l1 / l2) * Real.exp (-l2 * x)) =
        l2 - l1 + l1 * Real.exp (-l2 * x) := by
      field_simp [hl2.ne']
    rw [hsimp] at hmul
    linarith
  exact (div_le_div_iff₀ hl2 hl1).mpr (by simpa [mul_comm] using hmain)

/-- For positive `l`, `(1 - exp (-l x)) / l ≤ x`. -/
private lemma one_sub_exp_div_le_id (l x : ℝ) (hl : 0 < l) :
    (1 - Real.exp (-l * x)) / l ≤ x := by
  have h := Real.one_sub_le_exp_neg (l * x)
  rw [show -(l * x) = -l * x by ring] at h
  rw [div_le_iff₀ hl]
  rw [mul_comm x l]
  linarith

/-- If `a l → 0` and `a l / l → c`, then `(1 - exp (t a l)) / l → -t c` as `l ↓ 0`. -/
private lemma tendsto_one_sub_exp_mul_div {a : ℝ → ℝ} {c : ℝ}
    (ha0 : Tendsto a (𝓝[>] 0) (𝓝 0))
    (hac : Tendsto (fun l : ℝ => a l / l) (𝓝[>] 0) (𝓝 c)) (t : ℝ) :
    Tendsto (fun l : ℝ => (1 - Real.exp (t * a l)) / l) (𝓝[>] 0) (𝓝 (-t * c)) := by
  let y : ℝ → ℝ := fun l => t * a l
  have hy0 : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    simpa [y] using (tendsto_const_nhds.mul ha0)
  have hyd : Tendsto (fun l => y l / l) (𝓝[>] 0) (𝓝 (t * c)) := by
    have h := hac.const_mul t
    refine h.congr' ?_
    filter_upwards with l
    simp only [y]
    ring
  have hy_abs : Tendsto (fun l => |y l|) (𝓝[>] 0) (𝓝 0) := by simpa using hy0.abs
  have hyd_abs : Tendsto (fun l => |y l / l|) (𝓝[>] 0) (𝓝 |t * c|) := hyd.abs
  have hprod : Tendsto (fun l => |y l| * |y l / l|) (𝓝[>] 0) (𝓝 0) := by
    simpa using hy_abs.mul hyd_abs
  have hy_small : ∀ᶠ l : ℝ in 𝓝[>] 0, |y l| ≤ 1 := by
    have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
    filter_upwards [hy0.eventually hball] with l hl
    have : |y l| < 1 := by simpa [Real.dist_eq, sub_zero] using hl
    exact this.le
  let e : ℝ → ℝ := fun l => (Real.exp (y l) - 1 - y l) / l
  have he_bound : ∀ᶠ l : ℝ in 𝓝[>] 0, |e l| ≤ |y l| * |y l / l| := by
    filter_upwards [self_mem_nhdsWithin, hy_small] with l hl hsmall
    have hlpos : 0 < l := hl
    have hexp := Real.abs_exp_sub_one_sub_id_le hsmall
    dsimp [e]
    rw [abs_div, abs_of_pos hlpos]
    have h2 : |y l| * |y l / l| = y l ^ 2 / l := by
      rw [abs_div, abs_of_pos hlpos, ← mul_div_assoc, ← sq, sq_abs]
    rw [h2]
    exact div_le_div_of_nonneg_right hexp hlpos.le
  have he_abs_zero : Tendsto (fun l => |e l|) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun l => abs_nonneg _) he_bound hprod
  have he_zero : Tendsto e (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using he_abs_zero)
  have hcomb : Tendsto (fun l => -(y l / l) - e l) (𝓝[>] 0) (𝓝 (-(t * c) - 0)) :=
    hyd.neg.sub he_zero
  have hlim_eq : (fun l : ℝ => (1 - Real.exp (t * a l)) / l) =ᶠ[𝓝[>] 0]
      (fun l => -(y l / l) - e l) := by
    filter_upwards [self_mem_nhdsWithin] with l hl
    have hlne : l ≠ 0 := ne_of_gt hl
    dsimp only [e, y]
    field_simp [hlne]
    ring
  have hfinal : Tendsto (fun l => -(y l / l) - e l) (𝓝[>] 0) (𝓝 (-t * c)) := by
    simpa using hcomb
  exact hfinal.congr' hlim_eq.symm

/-- `(1 - exp (-l x)) / l → x` as `l ↓ 0`. -/
private lemma tendsto_one_sub_exp_neg_mul_div (x : ℝ) :
    Tendsto (fun l : ℝ => (1 - Real.exp (-l * x)) / l) (𝓝[>] 0) (𝓝 x) := by
  have ha0 : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hac : Tendsto (fun l : ℝ => l / l) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    field_simp [ne_of_gt hl]
  have h := tendsto_one_sub_exp_mul_div ha0 hac (-x)
  have h' : Tendsto (fun l : ℝ => (1 - Real.exp ((-x) * l)) / l) (𝓝[>] 0) (𝓝 x) := by
    simpa using h
  refine h'.congr' ?_
  filter_upwards with l
  congr 2
  ring_nf

/-- The Laplace exponent satisfies `ψ(l) / l → -d` as `l ↓ 0`. -/
private lemma tendsto_psi_div_zero (hT : T.Admissible) :
    Tendsto (fun l : ℝ => T.psi l / l) (𝓝[>] 0) (𝓝 (-T.d)) := by
  have hsupp : ∀ᵐ r ∂T.π, 0 ≤ r := by
    have h := compl_mem_ae_iff.mpr hT.measure_Iic_zero
    filter_upwards [h] with r hr
    simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hr
    exact hr.le
  have hlim_int : Tendsto (fun l : ℝ => ∫ r, LevyKernel.kernel (l * r) / l ∂T.π)
      (𝓝[>] 0) (𝓝 0) := by
    have hbound_int : Integrable (fun r : ℝ => |min r (r ^ 2)|) T.π := by
      simpa [Real.norm_eq_abs] using hT.integrable_min.norm
    have hconv : Tendsto (fun l : ℝ => ∫ r, LevyKernel.kernel (l * r) / l ∂T.π)
        (𝓝[>] 0) (𝓝 (∫ r : ℝ, (0 : ℝ) ∂T.π)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (μ := T.π) (l := 𝓝[>] (0 : ℝ))
        (F := fun (l : ℝ) (r : ℝ) => LevyKernel.kernel (l * r) / l)
        (f := fun _ : ℝ => (0 : ℝ))
        (bound := fun r : ℝ => |min r (r ^ 2)|) ?_ ?_ hbound_int ?_
      · filter_upwards with l
        have hcont : Continuous (fun r : ℝ => LevyKernel.kernel (l * r) / l) :=
          (LevyKernel.continuous_kernel.comp (continuous_const.mul continuous_id)).div_const l
        exact hcont.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),
          nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with l hl hl1
        have hlpos : 0 < l := hl
        have hle1 : l ≤ 1 := hl1.le
        filter_upwards [hsupp] with r hr
        have hlr : 0 ≤ l * r := mul_nonneg hlpos.le hr
        have hk_nonneg := LevyKernel.kernel_nonneg (l * r)
        have hk_le := LevyKernel.kernel_le_truncation hlr
        have hmin_nonneg : 0 ≤ min r (r ^ 2) := le_min hr (sq_nonneg r)
        have hk_le' : LevyKernel.kernel (l * r) ≤ min (l * r) ((l * r) ^ 2) := by
          simpa [LevyKernel.truncation] using hk_le
        have hbound : LevyKernel.kernel (l * r) / l ≤ min r (r ^ 2) := by
          rcases le_total r 1 with hr1 | hr1
          · have h4 : min r (r ^ 2) = r ^ 2 := min_eq_right (by nlinarith [hr])
            rw [h4]
            calc
              LevyKernel.kernel (l * r) / l ≤ min (l * r) ((l * r) ^ 2) / l :=
                div_le_div_of_nonneg_right hk_le' hlpos.le
              _ ≤ ((l * r) ^ 2) / l :=
                div_le_div_of_nonneg_right (min_le_right _ _) hlpos.le
              _ = l * r ^ 2 := by field_simp [hlpos.ne']
              _ ≤ r ^ 2 := by nlinarith [sq_nonneg r, hlpos, hle1]
          · have h4 : min r (r ^ 2) = r := min_eq_left (by nlinarith [hr1, hr])
            rw [h4]
            calc
              LevyKernel.kernel (l * r) / l ≤ min (l * r) ((l * r) ^ 2) / l :=
                div_le_div_of_nonneg_right hk_le' hlpos.le
              _ ≤ (l * r) / l :=
                div_le_div_of_nonneg_right (min_le_left _ _) hlpos.le
              _ = r := by field_simp [hlpos.ne']
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hk_nonneg hlpos.le),
          abs_of_nonneg hmin_nonneg]
        exact hbound
      · filter_upwards [hsupp] with r hr
        have hl0 : Tendsto (fun l : ℝ => l * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
          have hid : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa using hid.mul_const (r ^ 2)
        refine squeeze_zero' ?_ ?_ hl0
        · filter_upwards [self_mem_nhdsWithin] with l hl
          exact div_nonneg (LevyKernel.kernel_nonneg (l * r)) (le_of_lt hl)
        · filter_upwards [self_mem_nhdsWithin] with l hl
          have hlr : 0 ≤ l * r := mul_nonneg (le_of_lt hl) hr
          have hk_le := LevyKernel.kernel_le_quadratic hlr
          rw [div_le_iff₀ hl]
          calc
            LevyKernel.kernel (l * r) ≤ (l * r) ^ 2 := hk_le
            _ = (l * r ^ 2) * l := by ring
    simpa using hconv
  have hEq : (fun l : ℝ => T.psi l / l) =ᶠ[𝓝[>] 0]
      (fun l => -T.d + T.β * l + ∫ r, LevyKernel.kernel (l * r) / l ∂T.π) := by
    filter_upwards [self_mem_nhdsWithin] with l hl
    have hlne : l ≠ 0 := ne_of_gt hl
    have hJ : (∫ r, LevyKernel.kernel (l * r) ∂T.π) / l =
        ∫ r, LevyKernel.kernel (l * r) / l ∂T.π :=
      (MeasureTheory.integral_div l (fun r => LevyKernel.kernel (l * r))).symm
    have hpsi : T.psi l / l =
        (-T.d * l + T.β * l ^ 2 + ∫ r, LevyKernel.kernel (l * r) ∂T.π) / l := by
      unfold LevyTriple.psi LaplaceExponent.tripletExponent LaplaceExponent.jumpPart
      rfl
    rw [hpsi, add_div, add_div, hJ]
    field_simp [hlne]
  have hlim_full : Tendsto (fun l : ℝ => -T.d + T.β * l +
      ∫ r, LevyKernel.kernel (l * r) / l ∂T.π) (𝓝[>] 0) (𝓝 (-T.d)) := by
    have hid : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hβ : Tendsto (fun l : ℝ => T.β * l) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.const_mul T.β
    have h : Tendsto (fun l : ℝ => -T.d + T.β * l +
        ∫ r, LevyKernel.kernel (l * r) / l ∂T.π) (𝓝[>] 0) (𝓝 (-T.d + 0 + 0)) :=
      ((tendsto_const_nhds (x := -T.d)).add hβ).add hlim_int
    simpa using h
  exact hlim_full.congr' hEq.symm

/-- Real part of `exp (x i) - 1 - x i`. -/
private lemma re_exp_ofReal_mul_I_sub (x : ℝ) :
    (Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I).re =
      Real.cos x - 1 := by
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
  ring

/-- Imaginary part of `exp (x i) - 1 - x i`. -/
private lemma im_exp_ofReal_mul_I_sub (x : ℝ) :
    (Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I).im =
      Real.sin x - x := by
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im]
  ring

/-- A quadratic bound for `1 - cos θ`, matching the Lévy integrability scale. -/
private lemma abs_cos_sub_one_le_min (θ : ℝ) :
    |Real.cos θ - 1| ≤ 2 * min |θ| (|θ| ^ 2) := by
  by_cases h : |θ| ≤ 1
  · have hcomplex := Complex.norm_exp_sub_one_sub_id_le
      (x := ((θ : ℝ) : ℂ) * Complex.I) (by simpa using h)
    have hre : (Complex.exp (((θ : ℝ) : ℂ) * Complex.I) - 1
        - ((θ : ℝ) : ℂ) * Complex.I).re = Real.cos θ - 1 :=
      re_exp_ofReal_mul_I_sub θ
    have hre_le : |Real.cos θ - 1| ≤
        ‖Complex.exp (((θ : ℝ) : ℂ) * Complex.I) - 1 - ((θ : ℝ) : ℂ) * Complex.I‖ := by
      rw [← hre]
      exact Complex.abs_re_le_norm _
    have hnorm2 : ‖((θ : ℝ) : ℂ) * Complex.I‖ ^ 2 = |θ| ^ 2 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
    have hmin : min |θ| (|θ| ^ 2) = |θ| ^ 2 :=
      min_eq_right (by nlinarith [abs_nonneg θ, h])
    rw [hmin]
    calc
      |Real.cos θ - 1| ≤
          ‖Complex.exp (((θ : ℝ) : ℂ) * Complex.I) - 1 - ((θ : ℝ) : ℂ) * Complex.I‖ := hre_le
      _ ≤ ‖((θ : ℝ) : ℂ) * Complex.I‖ ^ 2 := hcomplex
      _ = |θ| ^ 2 := hnorm2
      _ ≤ 2 * |θ| ^ 2 := by nlinarith [sq_nonneg |θ|]
  · push Not at h
    have h1 : |Real.cos θ - 1| ≤ 2 := by
      have h2 : |Real.cos θ - 1| ≤ |Real.cos θ| + 1 := by
        calc
          |Real.cos θ - 1| ≤ |Real.cos θ| + |(1 : ℝ)| := abs_sub _ _
          _ = |Real.cos θ| + 1 := by simp
      linarith [Real.abs_cos_le_one θ]
    have hmin : min |θ| (|θ| ^ 2) = |θ| :=
      min_eq_left (by nlinarith [abs_nonneg θ, h.le])
    rw [hmin]
    calc
      |Real.cos θ - 1| ≤ 2 := h1
      _ ≤ 2 * |θ| := by linarith

/-- A linear bound for `θ - sin θ`, matching the Lévy integrability scale. -/
private lemma abs_sub_sin_le_min (θ : ℝ) :
    |θ - Real.sin θ| ≤ 2 * min |θ| (|θ| ^ 2) := by
  by_cases h : |θ| ≤ 1
  · have h1 := Real.abs_sub_sin_le θ
    have hmin : min |θ| (|θ| ^ 2) = |θ| ^ 2 :=
      min_eq_right (by nlinarith [abs_nonneg θ, h])
    rw [hmin]
    have h3 : |θ| ^ 3 / 6 ≤ |θ| ^ 2 := by nlinarith [abs_nonneg θ, h]
    nlinarith [h1, h3, sq_nonneg |θ|]
  · push Not at h
    have hsin : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
    have h2 : |θ - Real.sin θ| ≤ |θ| + 1 := by
      exact (abs_sub _ _).trans (by linarith)
    have hmin : min |θ| (|θ| ^ 2) = |θ| :=
      min_eq_left (by nlinarith [abs_nonneg θ, h.le])
    rw [hmin]
    have : |θ| + 1 ≤ 2 * |θ| := by linarith
    linarith

/-- Norm bound for the compensated complex exponential kernel. -/
private lemma norm_charKernel_le (u r : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 - Complex.I * (u : ℂ) * (r : ℂ)‖ ≤
      4 * max |u| (u ^ 2) * |min r (r ^ 2)| := by
  have harg : Complex.I * (u : ℂ) * (r : ℂ) = ((u * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hsplit : Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 - Complex.I * (u : ℂ) * (r : ℂ) =
      ((Real.cos (u * r) - 1 : ℝ) : ℂ) +
        ((Real.sin (u * r) - u * r : ℝ) : ℂ) * Complex.I := by
    rw [harg, Complex.exp_ofReal_mul_I]
    push_cast
    ring
  rw [hsplit]
  have hnorm_add : ‖((Real.cos (u * r) - 1 : ℝ) : ℂ) +
      ((Real.sin (u * r) - u * r : ℝ) : ℂ) * Complex.I‖ ≤
      |Real.cos (u * r) - 1| + |Real.sin (u * r) - u * r| := by
    calc
      ‖((Real.cos (u * r) - 1 : ℝ) : ℂ) +
          ((Real.sin (u * r) - u * r : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((Real.cos (u * r) - 1 : ℝ) : ℂ)‖ +
            ‖((Real.sin (u * r) - u * r : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |Real.cos (u * r) - 1| + |Real.sin (u * r) - u * r| := by
        rw [Complex.norm_real, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]
  have hcos := abs_cos_sub_one_le_min (u * r)
  have hsin0 := abs_sub_sin_le_min (u * r)
  have hsin : |Real.sin (u * r) - u * r| ≤ 2 * min |u * r| (|u * r| ^ 2) := by
    simpa [abs_sub_comm] using hsin0
  have hmin_bound : min |u * r| (|u * r| ^ 2) ≤ max |u| (u ^ 2) * |min r (r ^ 2)| := by
    have h1 : |u * r| = |u| * |r| := abs_mul u r
    have h2 : |u * r| ^ 2 = u ^ 2 * r ^ 2 := by
      rw [h1, mul_pow, sq_abs, sq_abs]
    rw [h2, h1]
    have hC1 : |u| ≤ max |u| (u ^ 2) := le_max_left _ _
    have hC2 : u ^ 2 ≤ max |u| (u ^ 2) := le_max_right _ _
    by_cases hr : |r| ≤ 1
    · rcases le_total 0 r with hrpos | hrneg
      · have hrle : r ≤ 1 := by simpa [abs_of_nonneg hrpos] using hr
        have hmin_eq : |min r (r ^ 2)| = r ^ 2 := by
          rw [min_eq_right (by nlinarith [hrpos, hrle]), abs_of_nonneg (sq_nonneg r)]
        rw [hmin_eq]
        calc
          min (|u| * |r|) (u ^ 2 * r ^ 2) ≤ u ^ 2 * r ^ 2 := min_le_right _ _
          _ ≤ max |u| (u ^ 2) * r ^ 2 :=
            mul_le_mul_of_nonneg_right hC2 (sq_nonneg r)
      · have hmin_eq : |min r (r ^ 2)| = -r := by
          rw [min_eq_left (by nlinarith [hrneg]), abs_of_nonpos hrneg]
        rw [hmin_eq]
        have hr_abs : |r| = -r := abs_of_nonpos hrneg
        rw [hr_abs] at hr ⊢
        have hsq : r ^ 2 ≤ -r := by nlinarith [hrneg, hr]
        calc
          min (|u| * -r) (u ^ 2 * r ^ 2) ≤ u ^ 2 * r ^ 2 := min_le_right _ _
          _ ≤ u ^ 2 * (-r) := mul_le_mul_of_nonneg_left hsq (sq_nonneg u)
          _ ≤ max |u| (u ^ 2) * (-r) :=
            mul_le_mul_of_nonneg_right hC2 (neg_nonneg.mpr hrneg)
    · push Not at hr
      have hmin_eq : |min r (r ^ 2)| = |r| := by
        rcases le_total 0 r with hrpos | hrneg
        · have hrge : 1 ≤ r := by simpa [abs_of_nonneg hrpos] using hr.le
          rw [min_eq_left (by nlinarith [hrge])]
        · have hrle : r ≤ -1 := by
            have hle := hr.le
            rw [abs_of_nonpos hrneg] at hle
            linarith
          rw [min_eq_left (by nlinarith [hrle])]
      rw [hmin_eq]
      calc
        min (|u| * |r|) (u ^ 2 * r ^ 2) ≤ |u| * |r| := min_le_left _ _
        _ ≤ max |u| (u ^ 2) * |r| := mul_le_mul_of_nonneg_right hC1 (abs_nonneg r)
  have hC_nonneg : 0 ≤ max |u| (u ^ 2) := le_trans (abs_nonneg u) (le_max_left _ _)
  calc
    ‖((Real.cos (u * r) - 1 : ℝ) : ℂ) +
        ((Real.sin (u * r) - u * r : ℝ) : ℂ) * Complex.I‖
        ≤ |Real.cos (u * r) - 1| + |Real.sin (u * r) - u * r| := hnorm_add
    _ ≤ 2 * min |u * r| (|u * r| ^ 2) + 2 * min |u * r| (|u * r| ^ 2) := by gcongr
    _ ≤ 4 * max |u| (u ^ 2) * |min r (r ^ 2)| := by
      nlinarith [hmin_bound, abs_nonneg (min r (r ^ 2)), hC_nonneg]

/-- Integrability of the compensated complex exponential kernel against the Lévy measure. -/
private lemma integrable_charKernel (hT : T.Admissible) (u : ℝ) :
    Integrable (fun r : ℝ => Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
      - Complex.I * (u : ℂ) * (r : ℂ)) T.π := by
  have hg : Integrable (fun r : ℝ => 4 * max |u| (u ^ 2) * |min r (r ^ 2)|) T.π := by
    have hmin : Integrable (fun r : ℝ => |min r (r ^ 2)|) T.π := by
      simpa [Real.norm_eq_abs] using hT.integrable_min.norm
    exact hmin.const_mul _
  refine Integrable.mono' hg ?_ ?_
  · have hcont : Continuous (fun r : ℝ => Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
        - Complex.I * (u : ℂ) * (r : ℂ)) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards with r
    exact norm_charKernel_le u r

/-- Integrability of `u r - sin (u r)` against the Lévy measure. -/
private lemma integrable_sin_sub (hT : T.Admissible) (u : ℝ) :
    Integrable (fun r : ℝ => u * r - Real.sin (u * r)) T.π := by
  have hcomplex := integrable_charKernel hT u
  have him : Integrable (fun r : ℝ =>
      Complex.imCLM (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
        - Complex.I * (u : ℂ) * (r : ℂ))) T.π :=
    Complex.imCLM.integrable_comp hcomplex
  have hcongr : (fun r : ℝ =>
      Complex.imCLM (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
        - Complex.I * (u : ℂ) * (r : ℂ))) =ᵐ[T.π]
      (fun r : ℝ => Real.sin (u * r) - u * r) := by
    filter_upwards with r
    have harg : Complex.I * (u : ℂ) * (r : ℂ) = ((u * r : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [Complex.imCLM_apply, harg]
    simpa [Complex.imCLM_apply] using im_exp_ofReal_mul_I_sub (u * r)
  have hsin : Integrable (fun r : ℝ => Real.sin (u * r) - u * r) T.π :=
    him.congr hcongr
  have hneg : (fun r : ℝ => u * r - Real.sin (u * r)) =
      fun r => -(Real.sin (u * r) - u * r) := by
    ext r
    ring
  rw [hneg]
  exact hsin.neg

/-- The real part of the characteristic exponent. -/
private lemma charExponent_re (hT : T.Admissible) (u : ℝ) :
    (T.charExponent u).re =
      -T.β * u ^ 2 + ∫ r : ℝ, (Real.cos (u * r) - 1) ∂T.π := by
  have hint := integrable_charKernel hT u
  have hre_int : (∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
      - Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π).re =
      ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
      - Complex.I * (u : ℂ) * (r : ℂ)).re ∂T.π :=
    (integral_re hint).symm
  have hI : Complex.I * (T.d : ℂ) * (u : ℂ) = ((T.d * u : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hβc : (T.β : ℂ) * (u : ℂ) ^ 2 = ((T.β * u ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hpoly : (Complex.I * (T.d : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2).re =
      -T.β * u ^ 2 := by
    rw [hI, hβc]
    rw [Complex.sub_re]
    have h1 : (((T.d * u : ℝ) : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_re]
    have h2 : (((T.β * u ^ 2 : ℝ) : ℂ)).re = T.β * u ^ 2 := Complex.ofReal_re _
    rw [h1, h2]
    ring
  have harg : ∀ r : ℝ, Complex.I * (u : ℂ) * (r : ℂ) = ((u * r : ℝ) : ℂ) * Complex.I := by
    intro r
    push_cast
    ring
  have hre_integrand : ∀ r : ℝ,
      (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
        - Complex.I * (u : ℂ) * (r : ℂ)).re = Real.cos (u * r) - 1 := by
    intro r
    rw [harg r]
    exact re_exp_ofReal_mul_I_sub (u * r)
  calc
    (T.charExponent u).re = (Complex.I * (T.d : ℂ) * (u : ℂ) -
        (T.β : ℂ) * (u : ℂ) ^ 2).re +
        (∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
            - Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π).re := by
          unfold LevyTriple.charExponent
          rw [Complex.add_re]
    _ = -T.β * u ^ 2 + ∫ r : ℝ, (Real.cos (u * r) - 1) ∂T.π := by
          rw [hpoly, hre_int]
          congr 1
          exact MeasureTheory.integral_congr_ae (Eventually.of_forall hre_integrand)

/-- The imaginary part of the characteristic exponent. -/
private lemma charExponent_im (hT : T.Admissible) (u : ℝ) :
    (T.charExponent u).im =
      T.d * u - ∫ r : ℝ, (u * r - Real.sin (u * r)) ∂T.π := by
  have hint := integrable_charKernel hT u
  have him_int : (∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
      - Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π).im =
      ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
      - Complex.I * (u : ℂ) * (r : ℂ)).im ∂T.π :=
    (integral_im hint).symm
  have hI : Complex.I * (T.d : ℂ) * (u : ℂ) = ((T.d * u : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hβc : (T.β : ℂ) * (u : ℂ) ^ 2 = ((T.β * u ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hpoly : (Complex.I * (T.d : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2).im =
      T.d * u := by
    rw [hI, hβc, Complex.sub_im]
    have h1 : (((T.d * u : ℝ) : ℂ) * Complex.I).im = T.d * u := by
      simp [Complex.mul_im]
    have h2 : (((T.β * u ^ 2 : ℝ) : ℂ)).im = 0 := Complex.ofReal_im _
    rw [h1, h2]
    ring
  have harg : ∀ r : ℝ, Complex.I * (u : ℂ) * (r : ℂ) = ((u * r : ℝ) : ℂ) * Complex.I := by
    intro r
    push_cast
    ring
  have him_integrand : ∀ r : ℝ,
      (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
        - Complex.I * (u : ℂ) * (r : ℂ)).im = Real.sin (u * r) - u * r := by
    intro r
    rw [harg r]
    exact im_exp_ofReal_mul_I_sub (u * r)
  calc
    (T.charExponent u).im = (Complex.I * (T.d : ℂ) * (u : ℂ) -
        (T.β : ℂ) * (u : ℂ) ^ 2).im +
        (∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
            - Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π).im := by
          unfold LevyTriple.charExponent
          rw [Complex.add_im]
    _ = T.d * u + ∫ r : ℝ, (Real.sin (u * r) - u * r) ∂T.π := by
          rw [hpoly, him_int]
          congr 1
          exact MeasureTheory.integral_congr_ae (Eventually.of_forall him_integrand)
    _ = T.d * u - ∫ r : ℝ, (u * r - Real.sin (u * r)) ∂T.π := by
          have hneg : (fun r : ℝ => Real.sin (u * r) - u * r) =
              fun r => -(u * r - Real.sin (u * r)) := by
            ext r
            ring
          rw [hneg, MeasureTheory.integral_neg]
          ring

/-- A positive Gaussian coefficient raises the real part of the characteristic exponent. -/
private lemma beta_mul_sq_le_neg_re (hT : T.Admissible) (u : ℝ) :
    T.β * u ^ 2 ≤ -(T.charExponent u).re := by
  have hre := charExponent_re hT u
  have hnonneg : 0 ≤ ∫ r : ℝ, (1 - Real.cos (u * r)) ∂T.π :=
    MeasureTheory.integral_nonneg (fun r => sub_nonneg.mpr (Real.cos_le_one (u * r)))
  have hint_cos : Integrable (fun r : ℝ => Real.cos (u * r) - 1) T.π := by
    have hcomplex := integrable_charKernel hT u
    have hre_comp : Integrable (fun r : ℝ => (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
        - Complex.I * (u : ℂ) * (r : ℂ)).re) T.π :=
      Complex.reCLM.integrable_comp hcomplex
    have hcongr : (fun r : ℝ => (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1
        - Complex.I * (u : ℂ) * (r : ℂ)).re) =ᵐ[T.π]
        (fun r : ℝ => Real.cos (u * r) - 1) := by
      filter_upwards with r
      have harg : Complex.I * (u : ℂ) * (r : ℂ) = ((u * r : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg]
      exact re_exp_ofReal_mul_I_sub (u * r)
    exact hre_comp.congr hcongr
  have hneg : -(T.charExponent u).re =
      T.β * u ^ 2 + ∫ r : ℝ, (1 - Real.cos (u * r)) ∂T.π := by
    rw [hre]
    have hIntNeg : (∫ r : ℝ, (Real.cos (u * r) - 1) ∂T.π) =
        - ∫ r : ℝ, (1 - Real.cos (u * r)) ∂T.π := by
      rw [← MeasureTheory.integral_neg]
      congr 1
      ext r
      ring
    rw [hIntNeg]
    ring
  linarith

/-- No linear bound for the characteristic exponent is compatible with infinite variation. -/
private lemma no_linear_charExponent_bound (hT : T.Admissible) (C : ℝ)
    (hC : ∀ u : ℝ, ‖T.charExponent u‖ ≤ C * |u|) : False := by
  by_cases hβ : 0 < T.β
  · let u : ℝ := (|C| + 1) / T.β
    have hu_pos : 0 < u := by
      dsimp [u]
      positivity
    have hu_abs : |u| = u := abs_of_pos hu_pos
    have hβineq := beta_mul_sq_le_neg_re hT u
    have hCineq := hC u
    have hre_le1 : -(T.charExponent u).re ≤ ‖T.charExponent u‖ :=
      (neg_le_abs (T.charExponent u).re).trans (Complex.abs_re_le_norm _)
    have hre_le : T.β * u ^ 2 ≤ C * |u| := by linarith
    have hCabs : C * |u| ≤ |C| * |u| := by
      gcongr
      exact le_abs_self C
    have hineq : T.β * u ^ 2 ≤ |C| * |u| := hre_le.trans hCabs
    rw [hu_abs] at hineq
    have hlhs : T.β * u ^ 2 = (|C| + 1) * u := by
      dsimp [u]
      field_simp [ne_of_gt hβ]
    have hcontra : (|C| + 1) * u ≤ |C| * u := by
      simpa [hlhs] using hineq
    have hdiff : (|C| + 1) * u = |C| * u + u := by ring
    linarith
  · have hβ0 : T.β = 0 := le_antisymm (le_of_not_gt hβ) hT.beta_nonneg
    have hinf : (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r ∂T.π) = ∞ := by
      rcases hT.infinite_variation with h | h
      · exact absurd h hβ
      · exact h
    have hsupp : ∀ᵐ r ∂T.π, 0 ≤ r := by
      have h0 := compl_mem_ae_iff.mpr hT.measure_Iic_zero
      filter_upwards [h0] with r hr
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hr
      exact hr.le
    let v : ℕ → ℝ := fun n => (n : ℝ) + 1
    have hv_pos : ∀ n, 0 < v n := fun n => by dsimp [v]; positivity
    let g : ℕ → ℝ → ℝ := fun n r => r - Real.sin (v n * r) / v n
    have hg_int : ∀ n, Integrable (g n) T.π := by
      intro n
      have hsin := integrable_sin_sub hT (v n)
      have hcongr : (fun r : ℝ => (v n * r - Real.sin (v n * r)) / v n) = g n := by
        ext r
        dsimp [g]
        field_simp [ne_of_gt (hv_pos n)]
      rw [← hcongr]
      exact hsin.div_const (v n)
    have hg_nonneg : ∀ n, ∀ᵐ r ∂T.π, 0 ≤ g n r := by
      intro n
      filter_upwards [hsupp] with r hr
      dsimp [g]
      have hvinv : 0 < v n := hv_pos n
      have hle : Real.sin (v n * r) ≤ v n * r := Real.sin_le (mul_nonneg hvinv.le hr)
      have : Real.sin (v n * r) / v n ≤ r := (div_le_iff₀ hvinv).mpr (by linarith)
      linarith
    have hg_upper : ∀ n, ∫ r : ℝ, g n r ∂T.π ≤ T.d + C := by
      intro n
      have hdiv : (T.charExponent (v n)).im / v n =
          T.d - ∫ r : ℝ, g n r ∂T.π := by
        rw [charExponent_im hT (v n)]
        have hvne : v n ≠ 0 := ne_of_gt (hv_pos n)
        have hcalc : (T.d * v n -
            ∫ r : ℝ, (v n * r - Real.sin (v n * r)) ∂T.π) / v n =
            T.d - ∫ r : ℝ, (r - Real.sin (v n * r) / v n) ∂T.π := by
          rw [sub_div, mul_div_cancel_right₀ _ hvne]
          congr 1
          rw [← MeasureTheory.integral_div]
          congr 1
          ext r
          field_simp [hvne]
        simpa [g] using hcalc
      have hIm_le : |(T.charExponent (v n)).im| ≤ C * v n := by
        have h1 : |(T.charExponent (v n)).im| ≤ ‖T.charExponent (v n)‖ := Complex.abs_im_le_norm _
        have h2 := hC (v n)
        have hv_abs : |v n| = v n := abs_of_pos (hv_pos n)
        calc
          |(T.charExponent (v n)).im| ≤ ‖T.charExponent (v n)‖ := h1
          _ ≤ C * |v n| := h2
          _ = C * v n := by rw [hv_abs]
      have hIm_ge : -(C * v n) ≤ (T.charExponent (v n)).im := by
        have hneg := neg_abs_le (T.charExponent (v n)).im
        linarith [hIm_le]
      have hdiv_ge : -C ≤ (T.charExponent (v n)).im / v n := by
        rw [le_div_iff₀ (hv_pos n)]
        linarith
      have : T.d - ∫ r : ℝ, g n r ∂T.π ≥ -C := by
        rw [← hdiv]
        exact hdiv_ge
      linarith
    have hg_lim : ∀ r : ℝ, Tendsto (fun n => g n r) atTop (𝓝 r) := by
      intro r
      have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hquot_abs : Tendsto (fun n : ℕ => |Real.sin (v n * r) / v n|) atTop (𝓝 0) := by
        refine squeeze_zero' (g := fun n : ℕ => 1 / v n)
          (Eventually.of_forall fun n => abs_nonneg _) ?_ ?_
        · filter_upwards with n
          rw [abs_div]
          have hsin : |Real.sin (v n * r)| ≤ 1 := Real.abs_sin_le_one _
          have hposv : 0 < v n := hv_pos n
          have h2 : |v n| = v n := abs_of_pos hposv
          rw [h2]
          calc
            |Real.sin (v n * r)| / v n ≤ 1 / v n := by gcongr
            _ = 1 / v n := rfl
        · simpa [v] using hinv
      have hquot : Tendsto (fun n : ℕ => Real.sin (v n * r) / v n) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs, abs_div] using hquot_abs)
      have h : Tendsto (fun n : ℕ => r - Real.sin (v n * r) / v n) atTop (𝓝 (r - 0)) :=
        (tendsto_const_nhds (x := r)).sub hquot
      simpa [g] using h
    let F : ℕ → ℝ → ENNReal := fun n r => ENNReal.ofReal (g n r)
    have hF_meas : ∀ n, Measurable (F n) := by
      intro n
      have hcont : Continuous (fun r : ℝ => g n r) := by
        dsimp [g]
        fun_prop
      exact ENNReal.measurable_ofReal.comp hcont.measurable
    have hfat := MeasureTheory.lintegral_liminf_le (μ := T.π) (f := F) (u := atTop) hF_meas
    have hleft : ∫⁻ r, liminf (fun n => F n r) atTop ∂T.π =
        ∫⁻ r, ENNReal.ofReal r ∂T.π := by
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards with r
      have hlimF : Tendsto (fun n => F n r) atTop (𝓝 (ENNReal.ofReal r)) :=
        (ENNReal.continuous_ofReal.tendsto r).comp (hg_lim r)
      exact hlimF.liminf_eq
    have hright : liminf (fun n => ∫⁻ r, F n r ∂T.π) atTop ≤ ENNReal.ofReal (T.d + C) := by
      have hB_nonneg : 0 ≤ T.d + C := by
        have h0 := hg_upper 0
        have hg0_nonneg : 0 ≤ ∫ r : ℝ, g 0 r ∂T.π :=
          MeasureTheory.integral_nonneg_of_ae (hg_nonneg 0)
        linarith
      have hterm_le : ∀ n, ∫⁻ r, F n r ∂T.π ≤ ENNReal.ofReal (T.d + C) := by
        intro n
        have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hg_int n) (hg_nonneg n)
        rw [← hof]
        exact ENNReal.ofReal_le_ofReal (hg_upper n)
      exact Filter.liminf_le_of_frequently_le' (Frequently.of_forall hterm_le)
    have hineq : ∫⁻ r, ENNReal.ofReal r ∂T.π ≤ ENNReal.ofReal (T.d + C) := by
      rw [← hleft]
      exact hfat.trans hright
    have hinf_full : ∫⁻ r, ENNReal.ofReal r ∂T.π = ∞ := by
      have hle := MeasureTheory.lintegral_mono_set (μ := T.π)
        (s := Set.Ioo (0 : ℝ) 1) (t := Set.univ) (f := fun r => ENNReal.ofReal r)
        (Set.subset_univ _)
      rw [hinf] at hle
      have hle' : ∞ ≤ ∫⁻ r, ENNReal.ofReal r ∂T.π := by simpa using hle
      exact le_antisymm le_top hle' 
    rw [hinf_full] at hineq
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hineq)

/-- Integrability of `X_t` and its mean, from the Laplace transforms. -/
private lemma integrable_eval_and_integral
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hlap : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
      Integrable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) P ∧
        ∫ ω, Real.exp (-l * DLoc.eval t (X ω)) ∂P = Real.exp (t * T.psi l))
    (t : ℝ≥0) :
    Integrable (fun ω => DLoc.eval t (X ω)) P ∧
      ∫ ω, DLoc.eval t (X ω) ∂P = (t : ℝ) * T.d := by
  let Y : Ω → ℝ := fun ω => DLoc.eval t (X ω)
  have hY_meas : Measurable Y := (DLoc.measurable_eval t).comp hX.measurable
  let L : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hL_pos : ∀ n, 0 < L n := fun n => by
    dsimp [L]
    positivity
  have hL_le_one : ∀ n, L n ≤ 1 := fun n => by
    dsimp [L]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL_antitone : Antitone L := by
    intro n m hnm
    dsimp [L]
    have hnmR : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hnm
    exact one_div_le_one_div_of_le (by positivity) hnmR
  have hL_tendsto : Tendsto L atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [L] using h
  let F : ℕ → Ω → ℝ := fun n ω => (1 - Real.exp (-L n * Y ω)) / L n
  have hF_meas : ∀ n, Measurable (F n) := by
    intro n
    have h1 : Measurable (fun ω => Real.exp (-L n * Y ω)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hY_meas)
    exact (measurable_const.sub h1).div_const (L n)
  have hF_int : ∀ n, Integrable (F n) P := by
    intro n
    have h := (hlap t (L n) (hL_pos n).le).1
    exact ((integrable_const (1 : ℝ)).sub h).div_const (L n)
  have hF_integral : ∀ n, ∫ ω, F n ω ∂P =
      (1 - Real.exp ((t : ℝ) * T.psi (L n))) / L n := by
    intro n
    have hlapn := hlap t (L n) (hL_pos n).le
    have hsub : Integrable (fun ω => 1 - Real.exp (-L n * Y ω)) P :=
      (integrable_const (1 : ℝ)).sub hlapn.1
    calc
      ∫ ω, F n ω ∂P = ∫ ω, (1 - Real.exp (-L n * Y ω)) / L n ∂P := rfl
      _ = (∫ ω, (1 - Real.exp (-L n * Y ω)) ∂P) / L n := by
            rw [MeasureTheory.integral_div]
      _ = ((∫ ω, (1 : ℝ) ∂P) - ∫ ω, Real.exp (-L n * Y ω) ∂P) / L n := by
            rw [MeasureTheory.integral_sub (integrable_const (1 : ℝ)) hlapn.1]
      _ = (1 - Real.exp ((t : ℝ) * T.psi (L n))) / L n := by
            rw [hlapn.2]
            simp
  have hF_mono : ∀ n m, n ≤ m → F n ≤ F m := by
    intro n m hnm ω
    dsimp [F]
    exact one_sub_exp_div_antitone (hL_pos m) (hL_antitone hnm)
  have hY_le : ∀ n ω, F n ω ≤ Y ω := by
    intro n ω
    dsimp [F]
    exact one_sub_exp_div_le_id (L n) (Y ω) (hL_pos n)
  have hL_nhdsGT : Tendsto L atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hL_tendsto, Eventually.of_forall hL_pos⟩
  have hF_tendsto : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (Y ω)) := by
    intro ω
    exact (tendsto_one_sub_exp_neg_mul_div (Y ω)).comp hL_nhdsGT
  have hpsi_div := tendsto_psi_div_zero (T := T) hT
  have hpsi_zero : Tendsto (fun l : ℝ => T.psi l) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h : Tendsto (fun l : ℝ => l * (T.psi l / l)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.mul hpsi_div
    have hcongr : (fun l : ℝ => l * (T.psi l / l)) =ᶠ[𝓝[>] 0] (fun l => T.psi l) := by
      filter_upwards [self_mem_nhdsWithin] with l hl
      field_simp [ne_of_gt hl]
    exact h.congr' hcongr
  have hlim_real : Tendsto (fun l : ℝ => (1 - Real.exp ((t : ℝ) * T.psi l)) / l)
      (𝓝[>] 0) (𝓝 ((t : ℝ) * T.d)) := by
    have h := tendsto_one_sub_exp_mul_div hpsi_zero hpsi_div (t : ℝ)
    have hlim : -(t : ℝ) * (-T.d) = (t : ℝ) * T.d := by ring
    rw [hlim] at h
    exact h
  have hF_integral_tendsto : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 ((t : ℝ) * T.d)) := by
    have h := hlim_real.comp hL_nhdsGT
    have hcongr : (fun n : ℕ => (1 - Real.exp ((t : ℝ) * T.psi (L n))) / L n) =ᶠ[atTop]
        (fun n => ∫ ω, F n ω ∂P) := by
      filter_upwards with n
      exact (hF_integral n).symm
    exact h.congr' hcongr
  have hF_bdd : BddAbove (Set.range fun n => ∫ ω, F n ω ∂P) :=
    hF_integral_tendsto.bddAbove_range
  obtain ⟨B, hB⟩ := hF_bdd
  have hB' : ∀ n, ∫ ω, F n ω ∂P ≤ B := fun n => hB ⟨n, rfl⟩
  have hP_int : ∀ n, Integrable (fun ω => max (F n ω) 0) P := fun n => (hF_int n).pos_part
  have hN_int : ∀ n, Integrable (fun ω => max (-F n ω) 0) P := fun n => (hF_int n).neg_part
  have hsplitFn : ∀ n, F n = fun ω => max (F n ω) 0 - max (-F n ω) 0 := by
    intro n
    ext ω
    rcases le_total (F n ω) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      simp
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      simp
  have hsplit_int : ∀ n, ∫ ω, F n ω ∂P =
      (∫ ω, max (F n ω) 0 ∂P) - (∫ ω, max (-F n ω) 0 ∂P) := by
    intro n
    have h := MeasureTheory.integral_sub (hP_int n) (hN_int n)
    rw [← hsplitFn n] at h
    exact h
  have hN_le : ∀ n ω, max (-F n ω) 0 ≤ max (-F 0 ω) 0 := by
    intro n ω
    have hle := hF_mono 0 n (Nat.zero_le n) ω
    gcongr
  have hN_bound : ∀ n, ∫ ω, max (-F n ω) 0 ∂P ≤ ∫ ω, max (-F 0 ω) 0 ∂P := by
    intro n
    exact MeasureTheory.integral_mono (hN_int n) (hN_int 0) (fun ω => hN_le n ω)
  have hP_bound : ∀ n, ∫ ω, max (F n ω) 0 ∂P ≤ B + ∫ ω, max (-F 0 ω) 0 ∂P := by
    intro n
    have h1 := hB' n
    have h2 := hsplit_int n
    have h3 := hN_bound n
    linarith
  let Cbound : ℝ := B + ∫ ω, max (-F 0 ω) 0 ∂P
  have hCbound_nonneg : 0 ≤ Cbound := by
    have h0 := hP_bound 0
    have hpos : 0 ≤ ∫ ω, max (F 0 ω) 0 ∂P :=
      MeasureTheory.integral_nonneg (fun ω => le_max_right _ _)
    dsimp [Cbound]
    linarith
  let G : ℕ → Ω → ENNReal := fun n ω => ENNReal.ofReal (max (F n ω) 0)
  let Glim : Ω → ENNReal := fun ω => ENNReal.ofReal (max (Y ω) 0)
  have hG_meas : ∀ n, Measurable (G n) := by
    intro n
    have hmax : Measurable (fun ω => max (F n ω) 0) := (hF_meas n).max measurable_const
    exact ENNReal.measurable_ofReal.comp hmax
  have hG_mono : ∀ ω, Monotone (fun n => G n ω) := by
    intro ω n m hnm
    exact ENNReal.ofReal_le_ofReal (max_le_max (hF_mono n m hnm ω) le_rfl)
  have hG_tendsto : ∀ ω, Tendsto (fun n => G n ω) atTop (𝓝 (Glim ω)) := by
    intro ω
    have hmax : Tendsto (fun n => max (F n ω) 0) atTop (𝓝 (max (Y ω) 0)) :=
      (hF_tendsto ω).max (tendsto_const_nhds (x := (0 : ℝ)))
    exact (ENNReal.continuous_ofReal.tendsto (max (Y ω) 0)).comp hmax
  have hG_tendsto_lintegral : Tendsto (fun n => ∫⁻ ω, G n ω ∂P) atTop
      (𝓝 (∫⁻ ω, Glim ω ∂P)) :=
    MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
      (μ := P) (f := G) (F := Glim) (fun n => (hG_meas n).aemeasurable)
      (Eventually.of_forall hG_mono) (Eventually.of_forall hG_tendsto)
  have hG_int_eq : ∀ n, ∫⁻ ω, G n ω ∂P =
      ENNReal.ofReal (∫ ω, max (F n ω) 0 ∂P) := by
    intro n
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hP_int n)
      (Eventually.of_forall fun ω => le_max_right _ _)).symm
  have hG_bound : ∀ n, ∫⁻ ω, G n ω ∂P ≤ ENNReal.ofReal Cbound := by
    intro n
    rw [hG_int_eq n]
    exact ENNReal.ofReal_le_ofReal (hP_bound n)
  have hGlim_bound : ∫⁻ ω, Glim ω ∂P ≤ ENNReal.ofReal Cbound :=
    le_of_tendsto hG_tendsto_lintegral (Eventually.of_forall hG_bound)
  have hYpos_int : Integrable (fun ω => max (Y ω) 0) P := by
    have hmeas : AEStronglyMeasurable (fun ω => max (Y ω) 0) P :=
      (hY_meas.max measurable_const).aestronglyMeasurable
    have hne_top : ∫⁻ ω, ENNReal.ofReal (max (Y ω) 0) ∂P ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hGlim_bound
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hmeas
      (Eventually.of_forall fun ω => le_max_right _ _)).mp hne_top
  have hYneg_int : Integrable (fun ω => max (-Y ω) 0) P := by
    refine (hN_int 0).mono ((hY_meas.neg.max measurable_const).aestronglyMeasurable) ?_
    filter_upwards with ω
    have hFY : F 0 ω ≤ Y ω := hY_le 0 ω
    have hle : max (-Y ω) 0 ≤ max (-F 0 ω) 0 :=
      max_le_max (by linarith [hFY]) le_rfl
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
    exact hle
  have hsplitY : Y = fun ω => max (Y ω) 0 - max (-Y ω) 0 := by
    ext ω
    rcases le_total (Y ω) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      simp
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      simp
  have hY_int : Integrable Y P := by
    rw [hsplitY]
    exact hYpos_int.sub hYneg_int
  have hY_integral_tendsto : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) :=
    MeasureTheory.integral_tendsto_of_tendsto_of_monotone hF_int hY_int
      (Eventually.of_forall fun ω => fun n m hnm => hF_mono n m hnm ω)
      (Eventually.of_forall hF_tendsto)
  have hY_mean : ∫ ω, Y ω ∂P = (t : ℝ) * T.d :=
    tendsto_nhds_unique hY_integral_tendsto hF_integral_tendsto
  exact ⟨hY_int, hY_mean⟩

/-- An exponential-linear bound, valid for `0 ≤ s ≤ 1`. -/
private lemma exp_mul_sub_one_le (y s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp (s * y) - 1 ≤ s * |y| * Real.exp |y| := by
  by_cases hy : 0 ≤ y
  · have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ y)
      (by linarith : 0 ≤ 1 - s) hs0 (by ring : (1 - s) + s = 1)
    have harg : (1 - s) • (0 : ℝ) + s • y = s * y := by simp
    rw [harg, Real.exp_zero] at hconv
    simp only [smul_eq_mul, mul_one] at hconv
    have h1 : Real.exp y - 1 ≤ y * Real.exp y := by
      have h := Real.one_sub_le_exp_neg y
      have hpos : 0 < Real.exp y := Real.exp_pos y
      have hmul := mul_le_mul_of_nonneg_left h hpos.le
      have hcancel : Real.exp y * Real.exp (-y) = 1 := by
        rw [← Real.exp_add]
        simp
      have hexpand : Real.exp y * (1 - y) = Real.exp y - y * Real.exp y := by ring
      rw [hexpand, hcancel] at hmul
      linarith
    have hstep1 : Real.exp (s * y) - 1 ≤ s * (Real.exp y - 1) := by
      have h' : Real.exp (s * y) ≤ 1 + s * (Real.exp y - 1) := by
        calc
          Real.exp (s * y) ≤ 1 - s + s * Real.exp y := hconv
          _ = 1 + s * (Real.exp y - 1) := by ring
      linarith
    have hstep2 : s * (Real.exp y - 1) ≤ s * y * Real.exp y := by
      calc
        s * (Real.exp y - 1) ≤ s * (y * Real.exp y) :=
          mul_le_mul_of_nonneg_left h1 hs0
        _ = s * y * Real.exp y := by ring
    have hy_abs : |y| = y := abs_of_nonneg hy
    rw [hy_abs]
    exact hstep1.trans hstep2
  · push Not at hy
    have hexp_le : Real.exp (s * y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hs0 hy.le
    have hleft : Real.exp (s * y) - 1 ≤ 0 := by linarith
    have hright : 0 ≤ s * |y| * Real.exp |y| :=
      mul_nonneg (mul_nonneg hs0 (abs_nonneg y)) (Real.exp_pos _).le
    exact hleft.trans hright

/-- Integrability and integral of the compensated exponential kernel. -/
private lemma integrable_kernel_eval
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hlap : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
      Integrable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) P ∧
        ∫ ω, Real.exp (-l * DLoc.eval t (X ω)) ∂P = Real.exp (t * T.psi l))
    (t : ℝ≥0) :
    Integrable (fun ω => LevyKernel.kernel (DLoc.eval t (X ω))) P ∧
      ∫ ω, LevyKernel.kernel (DLoc.eval t (X ω)) ∂P =
        Real.exp ((t : ℝ) * T.psi 1) - 1 + (t : ℝ) * T.d := by
  obtain ⟨hY_int, hY_mean⟩ := integrable_eval_and_integral hT hX hlap t
  have hlap1 := hlap t 1 zero_le_one
  have hexp_int : Integrable (fun ω => Real.exp (-DLoc.eval t (X ω))) P := by
    refine hlap1.1.congr ?_
    filter_upwards with ω
    congr 1
    ring
  have hexp_val : ∫ ω, Real.exp (-DLoc.eval t (X ω)) ∂P =
      Real.exp ((t : ℝ) * T.psi 1) := by
    have h := hlap1.2
    have hfun : (fun ω => Real.exp (-1 * DLoc.eval t (X ω))) =
        fun ω => Real.exp (-DLoc.eval t (X ω)) := by
      ext ω
      congr 1
      ring
    rwa [hfun] at h
  have hconst : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const 1
  have hsub_int : Integrable (fun ω => Real.exp (-DLoc.eval t (X ω)) - 1) P :=
    hexp_int.sub hconst
  have hker_int : Integrable (fun ω => LevyKernel.kernel (DLoc.eval t (X ω))) P := by
    have hcongr : (fun ω => Real.exp (-DLoc.eval t (X ω)) - 1 + DLoc.eval t (X ω)) =ᵐ[P]
        (fun ω => LevyKernel.kernel (DLoc.eval t (X ω))) := by
      filter_upwards with ω
      simp [LevyKernel.kernel]
    exact (hsub_int.add hY_int).congr hcongr
  have hker_val : ∫ ω, LevyKernel.kernel (DLoc.eval t (X ω)) ∂P =
      Real.exp ((t : ℝ) * T.psi 1) - 1 + (t : ℝ) * T.d := by
    calc
      ∫ ω, LevyKernel.kernel (DLoc.eval t (X ω)) ∂P =
          ∫ ω, (Real.exp (-DLoc.eval t (X ω)) - 1) + DLoc.eval t (X ω) ∂P := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with ω
            simp [LevyKernel.kernel]
      _ = (∫ ω, (Real.exp (-DLoc.eval t (X ω)) - 1) ∂P) + ∫ ω, DLoc.eval t (X ω) ∂P :=
            MeasureTheory.integral_add hsub_int hY_int
      _ = ((∫ ω, Real.exp (-DLoc.eval t (X ω)) ∂P) - ∫ ω, (1 : ℝ) ∂P) +
            ∫ ω, DLoc.eval t (X ω) ∂P := by
            rw [MeasureTheory.integral_sub hexp_int hconst]
      _ = Real.exp ((t : ℝ) * T.psi 1) - 1 + (t : ℝ) * T.d := by
            rw [hexp_val, hY_mean]
            simp
  exact ⟨hker_int, hker_val⟩

/-- Linear growth in small time of the expected compensated exponential. -/
private lemma exists_kernel_linear_bound
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hlap : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
      Integrable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) P ∧
        ∫ ω, Real.exp (-l * DLoc.eval t (X ω)) ∂P = Real.exp (t * T.psi l)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0, 0 < (t : ℝ) → (t : ℝ) ≤ 1 →
      ∫ ω, LevyKernel.kernel (DLoc.eval t (X ω)) ∂P ≤ C * (t : ℝ) := by
  let y : ℝ := T.psi 1
  let C : ℝ := |y| * Real.exp |y| + |T.d| + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    have h1 : 0 ≤ |y| * Real.exp |y| := mul_nonneg (abs_nonneg y) (Real.exp_pos |y|).le
    have h2 : 0 ≤ |T.d| := abs_nonneg T.d
    linarith
  refine ⟨C, hC_pos, ?_⟩
  intro t ht0 ht1
  obtain ⟨_, hval⟩ := integrable_kernel_eval hT hX hlap t
  rw [hval]
  have h1 := exp_mul_sub_one_le y (t : ℝ) ht0.le ht1
  have h2 : (t : ℝ) * T.d ≤ (t : ℝ) * |T.d| :=
    mul_le_mul_of_nonneg_left (le_abs_self T.d) ht0.le
  have h3 : |T.d| ≤ C := by
    dsimp [C]
    have h := mul_nonneg (abs_nonneg y) (Real.exp_pos |y|).le
    linarith
  have h4 : |y| * Real.exp |y| ≤ C := by
    dsimp [C]
    have := abs_nonneg T.d
    linarith
  have hmul1 : (t : ℝ) * |y| * Real.exp |y| ≤ C * (t : ℝ) := by
    calc
      (t : ℝ) * |y| * Real.exp |y| = (t : ℝ) * (|y| * Real.exp |y|) := by ring
      _ ≤ (t : ℝ) * C := mul_le_mul_of_nonneg_left h4 ht0.le
      _ = C * (t : ℝ) := by ring
  have hmul2 : (t : ℝ) * |T.d| ≤ C * (t : ℝ) := by
    calc
      (t : ℝ) * |T.d| ≤ (t : ℝ) * C := mul_le_mul_of_nonneg_left h3 ht0.le
      _ = C * (t : ℝ) := by ring
  linarith

/-- Linear lower bound for the compensated exponential kernel away from `0`. -/
private lemma exists_kernel_lower_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, δ ≤ |x| → c * |x| ≤ LevyKernel.kernel x := by
  let c : ℝ := (1 / 6) * min δ 1
  have hmin_pos : 0 < min δ 1 := lt_min hδ zero_lt_one
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨c, hc_pos, ?_⟩
  intro x hx
  rcases le_total 0 x with hx0 | hx0
  · have hxabs : |x| = x := abs_of_nonneg hx0
    have hxδ : δ ≤ x := by simpa [hxabs] using hx
    have hthird := LevyKernel.third_truncation_le_kernel hx0
    have hthird' : (1 / 3) * min x (x ^ 2) ≤ LevyKernel.kernel x := by
      simpa [LevyKernel.truncation] using hthird
    have hm_le : min δ 1 ≤ x := le_trans (min_le_left _ _) hxδ
    have hmin_ge : min δ 1 * x ≤ min x (x ^ 2) := by
      rcases le_total x 1 with hx1 | hx1
      · have hminx : min x (x ^ 2) = x ^ 2 := min_eq_right (by nlinarith [hx0, hx1])
        rw [hminx]
        calc
          min δ 1 * x ≤ x * x := mul_le_mul_of_nonneg_right hm_le hx0
          _ = x ^ 2 := by ring
      · have hminx : min x (x ^ 2) = x := min_eq_left (by nlinarith [hx0, hx1])
        rw [hminx]
        calc
          min δ 1 * x ≤ 1 * x := mul_le_mul_of_nonneg_right (min_le_right _ _) hx0
          _ = x := one_mul x
    have hc_le : c ≤ (1 / 3) * min δ 1 := by
      dsimp [c]
      linarith [hmin_pos]
    calc
      c * |x| = c * x := by rw [hxabs]
      _ ≤ (1 / 3) * min δ 1 * x := mul_le_mul_of_nonneg_right hc_le hx0
      _ = (1 / 3) * (min δ 1 * x) := by ring
      _ ≤ (1 / 3) * min x (x ^ 2) :=
          mul_le_mul_of_nonneg_left hmin_ge (by norm_num)
      _ ≤ LevyKernel.kernel x := hthird'
  · have hxabs : |x| = -x := abs_of_nonpos hx0
    have hxδ : δ ≤ -x := by simpa [hxabs] using hx
    have hk_eq : LevyKernel.kernel x = Real.exp (-x) - 1 - (-x) := by
      dsimp [LevyKernel.kernel]
      ring
    have hk_ge : (1 / 2) * (-x) ^ 2 ≤ LevyKernel.kernel x := by
      rw [hk_eq]
      have hquad := Real.quadratic_le_exp_of_nonneg (show 0 ≤ -x by linarith [hδ, hxδ])
      linarith
    have hm_le : min δ 1 ≤ -x := le_trans (min_le_left _ _) hxδ
    have hsq : c * |x| ≤ (1 / 2) * (-x) ^ 2 := by
      rw [hxabs]
      have hcdef : c = (1 / 6) * min δ 1 := rfl
      rw [hcdef]
      have hu_pos : 0 < -x := by linarith [hδ, hxδ]
      have h1 : (1 / 6) * min δ 1 * (-x) ≤ (1 / 6) * (-x) * (-x) := by
        have hm := mul_le_mul_of_nonneg_left hm_le (by norm_num : (0 : ℝ) ≤ 1 / 6)
        exact mul_le_mul_of_nonneg_right hm hu_pos.le
      have h2 : (1 / 6) * (-x) * (-x) ≤ (1 / 2) * (-x) ^ 2 := by
        nlinarith [sq_nonneg (-x)]
      exact h1.trans h2
    exact hsq.trans hk_ge

/-- Limit of `(exp (s w) - 1) / s` as `s ↓ 0` in the complex plane. -/
private lemma tendsto_complex_exp_mul_sub_one_div (w : ℂ) :
    Tendsto (fun s : ℝ => (Complex.exp (s * w) - 1) / s) (𝓝[>] 0) (𝓝 w) := by
  let e : ℝ → ℂ := fun s => (Complex.exp (s * w) - 1 - s * w) / s
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖(s : ℂ) * w‖ ≤ 1 := by
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hscaled : Tendsto (fun s : ℝ => s * ‖w‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.mul_const ‖w‖
    filter_upwards [self_mem_nhdsWithin,
      hscaled.eventually (eventually_lt_nhds zero_lt_one)] with s hs hs1
    have hs_norm : ‖(s : ℂ) * w‖ = s * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    rw [hs_norm]
    exact hs1.le
  have he_bound : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖e s‖ ≤ s * ‖w‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with s hs hsmall
    have hs_pos : 0 < s := hs
    have hnorm := Complex.norm_exp_sub_one_sub_id_le (x := (s : ℂ) * w) hsmall
    dsimp [e]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    have hnorm2 : ‖(s : ℂ) * w‖ ^ 2 = s * (s * ‖w‖ ^ 2) := by
      have h1 : ‖(s : ℂ) * w‖ = s * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      rw [h1]
      ring
    rw [hnorm2] at hnorm
    exact (div_le_iff₀ hs_pos).mpr (by simpa [mul_comm, mul_assoc] using hnorm)
  have hzero_bound : Tendsto (fun s : ℝ => s * ‖w‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.mul_const (‖w‖ ^ 2)
  have he_zero : Tendsto e (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) he_bound hzero_bound)
  have hcomb : Tendsto (fun s : ℝ => w + e s) (𝓝[>] 0) (𝓝 (w + 0)) :=
    (tendsto_const_nhds (x := w)).add he_zero
  have hfinal : Tendsto (fun s : ℝ => w + e s) (𝓝[>] 0) (𝓝 w) := by
    simpa using hcomb
  have heq : (fun s : ℝ => w + e s) =ᶠ[𝓝[>] 0]
      (fun s : ℝ => (Complex.exp (s * w) - 1) / s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsne : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
    dsimp [e]
    field_simp [hsne]
    ring
  exact hfinal.congr' heq

/-- A uniform moment bound along a sequence tending to zero gives a linear bound on the
characteristic exponent. -/
private lemma charExponent_linear_bound_of_moment_bound
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hlap : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
      Integrable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) P ∧
        ∫ ω, Real.exp (-l * DLoc.eval t (X ω)) ∂P = Real.exp (t * T.psi l))
    (s : ℕ → ℝ≥0) (hs_pos : ∀ n, 0 < (s n : ℝ))
    (hs_tendsto : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 0))
    {C : ℝ} (hmoment : ∀ n, ∫ ω, |DLoc.eval (s n) (X ω)| ∂P ≤ C * (s n : ℝ)) :
    ∀ u : ℝ, ‖T.charExponent u‖ ≤ C * |u| := by
  intro u
  let Y : ℕ → Ω → ℝ := fun n ω => DLoc.eval (s n) (X ω)
  have hY_meas : ∀ n, Measurable (Y n) := fun n =>
    (DLoc.measurable_eval (s n)).comp hX.measurable
  have hY_abs_int : ∀ n, Integrable (fun ω => |Y n ω|) P := fun n =>
    (integrable_eval_and_integral hT hX hlap (s n)).1.abs
  have hbound : ∀ n, ‖charFun (P.map (Y n)) u - 1‖ ≤ |u| * C * (s n : ℝ) := by
    intro n
    have hchar : charFun (P.map (Y n)) u =
        ∫ ω, Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real]
      have hmap : ∫ x : ℝ, Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) ∂(P.map (Y n)) =
          ∫ ω, Complex.exp ((u : ℂ) * (Y n ω : ℂ) * Complex.I) ∂P := by
        refine MeasureTheory.integral_map (μ := P) (φ := Y n)
          (f := fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
          (hY_meas n).aemeasurable ?_
        have harg_meas : Measurable (fun x : ℝ => (u : ℂ) * (x : ℂ) * Complex.I) :=
          ((measurable_const.mul Complex.continuous_ofReal.measurable).mul measurable_const)
        exact (Complex.continuous_exp.measurable.comp harg_meas).aestronglyMeasurable
      rw [hmap]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with ω
      congr 1
      push_cast
      ring
    have harg_meas : Measurable (fun ω => (((u * Y n ω : ℝ) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (hY_meas n))).mul
        measurable_const
    have hexp_meas : Measurable (fun ω =>
        Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.measurable.comp harg_meas
    have hexp_int : Integrable (fun ω =>
        Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I)) P := by
      refine Integrable.of_bound hexp_meas.aestronglyMeasurable 1 ?_
      filter_upwards with ω
      exact (Complex.norm_exp_ofReal_mul_I (u * Y n ω)).le
    have hsub : charFun (P.map (Y n)) u - 1 =
        ∫ ω, (Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I) - 1) ∂P := by
      calc
        charFun (P.map (Y n)) u - 1
            = (∫ ω, Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I) ∂P) - 1 := by
                rw [hchar]
        _ = (∫ ω, Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I) ∂P) -
              ∫ ω, (1 : ℂ) ∂P := by simp
        _ = ∫ ω, (Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I) - 1) ∂P :=
            (MeasureTheory.integral_sub hexp_int (integrable_const (1 : ℂ))).symm
    have hnorm_int : ‖charFun (P.map (Y n)) u - 1‖ ≤
        ∫ ω, ‖Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I) - 1‖ ∂P := by
      rw [hsub]
      exact MeasureTheory.norm_integral_le_integral_norm _
    have hpoint : ∀ ω, ‖Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I) - 1‖ ≤
        |u| * |Y n ω| := by
      intro ω
      have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * Y n ω)
      have h' : ‖Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |u * Y n ω| := by
        simpa [mul_comm] using h
      simpa [abs_mul] using h'
    have hnorm_intble : Integrable (fun ω =>
        ‖Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I) - 1‖) P := by
      have hnorm_meas : Measurable (fun ω =>
          ‖Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I) - 1‖) :=
        continuous_norm.measurable.comp (hexp_meas.sub measurable_const)
      refine Integrable.of_bound hnorm_meas.aestronglyMeasurable 2 ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      calc
        ‖Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I) - 1‖
            ≤ ‖Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ :=
              norm_sub_le _ _
        _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I]; norm_num
    have hint_abs : Integrable (fun ω => |u| * |Y n ω|) P :=
      (hY_abs_int n).const_mul |u|
    calc
      ‖charFun (P.map (Y n)) u - 1‖ ≤
          ∫ ω, ‖Complex.exp (((u * Y n ω : ℝ) : ℂ) * Complex.I) - 1‖ ∂P := hnorm_int
      _ ≤ ∫ ω, |u| * |Y n ω| ∂P :=
          MeasureTheory.integral_mono hnorm_intble hint_abs (fun ω => hpoint ω)
      _ = |u| * ∫ ω, |Y n ω| ∂P := MeasureTheory.integral_const_mul |u| _
      _ ≤ |u| * (C * (s n : ℝ)) := by
          gcongr
          exact hmoment n
      _ = |u| * C * (s n : ℝ) := by ring
  have hchar_eval : ∀ n, ‖Complex.exp ((s n : ℝ) * T.charExponent u) - 1‖ ≤
      |u| * C * (s n : ℝ) := by
    intro n
    have h' : ‖charFun (P.map (Y n)) u - 1‖ ≤ |u| * C * (s n : ℝ) := hbound n
    have hce : charFun (P.map (Y n)) u = Complex.exp ((s n : ℝ) * T.charExponent u) := by
      simpa [Y] using charFun_eval hT hX (s n) u
    rwa [hce] at h'
  have hdiv_bound : ∀ n, ‖(Complex.exp ((s n : ℝ) * T.charExponent u) - 1) / (s n : ℝ)‖ ≤
      |u| * C := by
    intro n
    have h := hchar_eval n
    have hs := hs_pos n
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_le_iff₀ hs]
    exact h
  have hs_nhdsGT : Tendsto (fun n => (s n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs_tendsto, Eventually.of_forall hs_pos⟩
  have hlim := (tendsto_complex_exp_mul_sub_one_div (T.charExponent u)).comp hs_nhdsGT
  have hlim_norm : Tendsto (fun n =>
      ‖(Complex.exp ((s n : ℝ) * T.charExponent u) - 1) / (s n : ℝ)‖)
      atTop (𝓝 ‖T.charExponent u‖) := hlim.norm
  have hfinal : ‖T.charExponent u‖ ≤ |u| * C :=
    le_of_tendsto' hlim_norm hdiv_bound
  simpa [mul_comm] using hfinal

/-- Upper bound for the positive part of `X_s` when the interval `(2 A s, δ)` has measure zero. -/
private lemma integral_posPart_le_of_zero
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hlap : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
      Integrable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) P ∧
        ∫ ω, Real.exp (-l * DLoc.eval t (X ω)) ∂P = Real.exp (t * T.psi l))
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    {s : ℝ≥0} (hs : 0 < (s : ℝ)) (hs1 : (s : ℝ) ≤ 1)
    (hzero : (P.map fun ω => DLoc.eval s (X ω))
      (Set.Ioo (2 * A * (s : ℝ)) δ) = 0)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hCbound : ∀ t : ℝ≥0, 0 < (t : ℝ) → (t : ℝ) ≤ 1 →
      ∫ ω, LevyKernel.kernel (DLoc.eval t (X ω)) ∂P ≤ C * (t : ℝ))
    (hclower : ∀ x : ℝ, δ ≤ |x| → c * |x| ≤ LevyKernel.kernel x) :
    ∫ ω, max (DLoc.eval s (X ω)) 0 ∂P ≤ (2 * A + C / c) * (s : ℝ) := by
  let Y : Ω → ℝ := fun ω => DLoc.eval s (X ω)
  have hY_meas : Measurable Y := (DLoc.measurable_eval s).comp hX.measurable
  have hY_int : Integrable Y P := (integrable_eval_and_integral hT hX hlap s).1
  have hker_int : Integrable (fun ω => LevyKernel.kernel (Y ω)) P :=
    (integrable_kernel_eval hT hX hlap s).1
  have hker_bound : ∫ ω, LevyKernel.kernel (Y ω) ∂P ≤ C * (s : ℝ) :=
    hCbound s hs hs1
  let E2 : Set Ω := Y ⁻¹' Set.Ioo (2 * A * (s : ℝ)) δ
  have hE2_meas : MeasurableSet E2 := hY_meas measurableSet_Ioo
  have hE2_zero : P E2 = 0 := by
    rw [← Measure.map_apply hY_meas measurableSet_Ioo]
    exact hzero
  let f : Ω → ℝ := fun ω => max (Y ω) 0
  let g : Ω → ℝ := fun ω => 2 * A * (s : ℝ) + (1 / c) * LevyKernel.kernel (Y ω)
  have hf_int : Integrable f P := hY_int.pos_part
  have hg_int : Integrable g P :=
    (integrable_const _).add (hker_int.const_mul (1 / c))
  have hconst_nonneg : 0 ≤ 2 * A * (s : ℝ) :=
    mul_nonneg (mul_nonneg (by linarith) hA) (le_of_lt hs)
  have hmono : ∀ ω, ω ∉ E2 → f ω ≤ g ω := by
    intro ω hω
    have hnot : ¬ (2 * A * (s : ℝ) < Y ω ∧ Y ω < δ) := hω
    have hcases : Y ω ≤ 2 * A * (s : ℝ) ∨ δ ≤ Y ω := by
      by_cases hle : Y ω ≤ 2 * A * (s : ℝ)
      · exact Or.inl hle
      · push Not at hle
        right
        by_contra hlt
        push Not at hlt
        exact hnot ⟨hle, hlt⟩
    have hk_nonneg := LevyKernel.kernel_nonneg (Y ω)
    have hterm_nonneg : 0 ≤ (1 / c) * LevyKernel.kernel (Y ω) :=
      mul_nonneg (by positivity) hk_nonneg
    rcases hcases with hle | hge
    · have hmax : f ω ≤ 2 * A * (s : ℝ) := max_le hle hconst_nonneg
      dsimp [f, g]
      linarith
    · have hypos : 0 < Y ω := lt_of_lt_of_le hδ hge
      have habs : δ ≤ |Y ω| := by rw [abs_of_pos hypos]; exact hge
      have hcle := hclower (Y ω) habs
      have hcle' : c * Y ω ≤ LevyKernel.kernel (Y ω) := by
        simpa [abs_of_pos hypos] using hcle
      have hdiv : Y ω ≤ (1 / c) * LevyKernel.kernel (Y ω) := by
        have h1 : Y ω ≤ LevyKernel.kernel (Y ω) / c :=
          (le_div_iff₀ hc).mpr (by linarith)
        have h2 : (1 / c) * LevyKernel.kernel (Y ω) = LevyKernel.kernel (Y ω) / c := by
          rw [one_div, div_eq_mul_inv, mul_comm]
        linarith
      dsimp [f, g]
      rw [max_eq_left hypos.le]
      linarith
  have hcompl : ∫ ω, f ω ∂P = ∫ ω in E2ᶜ, f ω ∂P := by
    have h := MeasureTheory.integral_add_compl (μ := P) hE2_meas hf_int
    have hz : ∫ ω in E2, f ω ∂P = 0 := MeasureTheory.setIntegral_measure_zero _ hE2_zero
    simpa [hz] using h.symm
  have hset_mono : ∫ ω in E2ᶜ, f ω ∂P ≤ ∫ ω in E2ᶜ, g ω ∂P := by
    refine MeasureTheory.integral_mono_ae hf_int.integrableOn hg_int.integrableOn ?_
    filter_upwards [MeasureTheory.ae_restrict_mem (μ := P) hE2_meas.compl] with ω hω
    exact hmono ω hω
  have hset_le : ∫ ω in E2ᶜ, g ω ∂P ≤ ∫ ω, g ω ∂P :=
    MeasureTheory.setIntegral_le_integral hg_int (Eventually.of_forall fun ω =>
      add_nonneg hconst_nonneg (mul_nonneg (by positivity) (LevyKernel.kernel_nonneg _)))
  have hint_g : ∫ ω, g ω ∂P =
      2 * A * (s : ℝ) + (1 / c) * ∫ ω, LevyKernel.kernel (Y ω) ∂P := by
    calc
      ∫ ω, g ω ∂P = ∫ ω, (2 * A * (s : ℝ) + (1 / c) * LevyKernel.kernel (Y ω)) ∂P := rfl
      _ = (∫ ω, (2 * A * (s : ℝ)) ∂P) +
            ∫ ω, (1 / c) * LevyKernel.kernel (Y ω) ∂P :=
            MeasureTheory.integral_add (integrable_const _) (hker_int.const_mul (1 / c))
      _ = 2 * A * (s : ℝ) + (1 / c) * ∫ ω, LevyKernel.kernel (Y ω) ∂P := by
            rw [MeasureTheory.integral_const_mul (1 / c)]
            simp
  calc
    ∫ ω, max (DLoc.eval s (X ω)) 0 ∂P = ∫ ω, f ω ∂P := rfl
    _ = ∫ ω in E2ᶜ, f ω ∂P := hcompl
    _ ≤ ∫ ω in E2ᶜ, g ω ∂P := hset_mono
    _ ≤ ∫ ω, g ω ∂P := hset_le
    _ = 2 * A * (s : ℝ) + (1 / c) * ∫ ω, LevyKernel.kernel (Y ω) ∂P := hint_g
    _ ≤ 2 * A * (s : ℝ) + (1 / c) * (C * (s : ℝ)) := by
        have hterm : (1 / c) * ∫ ω, LevyKernel.kernel (Y ω) ∂P ≤
            (1 / c) * (C * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hker_bound (one_div_nonneg.mpr hc.le)
        linarith
    _ = (2 * A + C / c) * (s : ℝ) := by
        field_simp [hc.ne']

/-- Upper bound for the negative part of `X_s` when the interval `(-δ, -2 A s)` has measure zero. -/
private lemma integral_negPart_le_of_zero
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hlap : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
      Integrable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) P ∧
        ∫ ω, Real.exp (-l * DLoc.eval t (X ω)) ∂P = Real.exp (t * T.psi l))
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    {s : ℝ≥0} (hs : 0 < (s : ℝ)) (hs1 : (s : ℝ) ≤ 1)
    (hzero : (P.map fun ω => DLoc.eval s (X ω))
      (Set.Ioo (-δ) (-(2 * A * (s : ℝ)))) = 0)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hCbound : ∀ t : ℝ≥0, 0 < (t : ℝ) → (t : ℝ) ≤ 1 →
      ∫ ω, LevyKernel.kernel (DLoc.eval t (X ω)) ∂P ≤ C * (t : ℝ))
    (hclower : ∀ x : ℝ, δ ≤ |x| → c * |x| ≤ LevyKernel.kernel x) :
    ∫ ω, max (-(DLoc.eval s (X ω))) 0 ∂P ≤ (2 * A + C / c) * (s : ℝ) := by
  let Y : Ω → ℝ := fun ω => DLoc.eval s (X ω)
  have hY_meas : Measurable Y := (DLoc.measurable_eval s).comp hX.measurable
  have hY_int : Integrable Y P := (integrable_eval_and_integral hT hX hlap s).1
  have hker_int : Integrable (fun ω => LevyKernel.kernel (Y ω)) P :=
    (integrable_kernel_eval hT hX hlap s).1
  have hker_bound : ∫ ω, LevyKernel.kernel (Y ω) ∂P ≤ C * (s : ℝ) :=
    hCbound s hs hs1
  let E2 : Set Ω := Y ⁻¹' Set.Ioo (-δ) (-(2 * A * (s : ℝ)))
  have hE2_meas : MeasurableSet E2 := hY_meas measurableSet_Ioo
  have hE2_zero : P E2 = 0 := by
    rw [← Measure.map_apply hY_meas measurableSet_Ioo]
    exact hzero
  let f : Ω → ℝ := fun ω => max (-Y ω) 0
  let g : Ω → ℝ := fun ω => 2 * A * (s : ℝ) + (1 / c) * LevyKernel.kernel (Y ω)
  have hf_int : Integrable f P := hY_int.neg_part
  have hg_int : Integrable g P :=
    (integrable_const _).add (hker_int.const_mul (1 / c))
  have hconst_nonneg : 0 ≤ 2 * A * (s : ℝ) :=
    mul_nonneg (mul_nonneg (by linarith) hA) (le_of_lt hs)
  have hmono : ∀ ω, ω ∉ E2 → f ω ≤ g ω := by
    intro ω hω
    have hnot : ¬ (-δ < Y ω ∧ Y ω < -(2 * A * (s : ℝ))) := hω
    have hcases : Y ω ≤ -δ ∨ -(2 * A * (s : ℝ)) ≤ Y ω := by
      by_cases hle : Y ω ≤ -δ
      · exact Or.inl hle
      · push Not at hle
        right
        by_contra hlt
        push Not at hlt
        exact hnot ⟨hle, hlt⟩
    have hk_nonneg := LevyKernel.kernel_nonneg (Y ω)
    have hterm_nonneg : 0 ≤ (1 / c) * LevyKernel.kernel (Y ω) :=
      mul_nonneg (by positivity) hk_nonneg
    rcases hcases with hle | hge
    · have hyneg : Y ω < 0 := by linarith [hδ, hle]
      have habs : |Y ω| = -Y ω := abs_of_nonpos hyneg.le
      have hδ_abs : δ ≤ |Y ω| := by rw [habs]; linarith
      have hcle := hclower (Y ω) hδ_abs
      have hcle' : c * (-Y ω) ≤ LevyKernel.kernel (Y ω) := by
        simpa [habs] using hcle
      have hdiv : -Y ω ≤ (1 / c) * LevyKernel.kernel (Y ω) := by
        have h1 : -Y ω ≤ LevyKernel.kernel (Y ω) / c :=
          (le_div_iff₀ hc).mpr (by linarith)
        have h2 : (1 / c) * LevyKernel.kernel (Y ω) = LevyKernel.kernel (Y ω) / c := by
          rw [one_div, div_eq_mul_inv, mul_comm]
        linarith
      dsimp [f, g]
      rw [max_eq_left (neg_nonneg.mpr hyneg.le)]
      linarith
    · have hmax : f ω ≤ 2 * A * (s : ℝ) := max_le (by linarith) hconst_nonneg
      dsimp [g]
      linarith
  have hcompl : ∫ ω, f ω ∂P = ∫ ω in E2ᶜ, f ω ∂P := by
    have h := MeasureTheory.integral_add_compl (μ := P) hE2_meas hf_int
    have hz : ∫ ω in E2, f ω ∂P = 0 := MeasureTheory.setIntegral_measure_zero _ hE2_zero
    simpa [hz] using h.symm
  have hset_mono : ∫ ω in E2ᶜ, f ω ∂P ≤ ∫ ω in E2ᶜ, g ω ∂P := by
    refine MeasureTheory.integral_mono_ae hf_int.integrableOn hg_int.integrableOn ?_
    filter_upwards [MeasureTheory.ae_restrict_mem (μ := P) hE2_meas.compl] with ω hω
    exact hmono ω hω
  have hset_le : ∫ ω in E2ᶜ, g ω ∂P ≤ ∫ ω, g ω ∂P :=
    MeasureTheory.setIntegral_le_integral hg_int (Eventually.of_forall fun ω =>
      add_nonneg hconst_nonneg (mul_nonneg (by positivity) (LevyKernel.kernel_nonneg _)))
  have hint_g : ∫ ω, g ω ∂P =
      2 * A * (s : ℝ) + (1 / c) * ∫ ω, LevyKernel.kernel (Y ω) ∂P := by
    calc
      ∫ ω, g ω ∂P = ∫ ω, (2 * A * (s : ℝ) + (1 / c) * LevyKernel.kernel (Y ω)) ∂P := rfl
      _ = (∫ ω, (2 * A * (s : ℝ)) ∂P) +
            ∫ ω, (1 / c) * LevyKernel.kernel (Y ω) ∂P :=
            MeasureTheory.integral_add (integrable_const _) (hker_int.const_mul (1 / c))
      _ = 2 * A * (s : ℝ) + (1 / c) * ∫ ω, LevyKernel.kernel (Y ω) ∂P := by
            rw [MeasureTheory.integral_const_mul (1 / c)]
            simp
  calc
    ∫ ω, max (-(DLoc.eval s (X ω))) 0 ∂P = ∫ ω, f ω ∂P := rfl
    _ = ∫ ω in E2ᶜ, f ω ∂P := hcompl
    _ ≤ ∫ ω in E2ᶜ, g ω ∂P := hset_mono
    _ ≤ ∫ ω, g ω ∂P := hset_le
    _ = 2 * A * (s : ℝ) + (1 / c) * ∫ ω, LevyKernel.kernel (Y ω) ∂P := hint_g
    _ ≤ 2 * A * (s : ℝ) + (1 / c) * (C * (s : ℝ)) := by
        have hterm : (1 / c) * ∫ ω, LevyKernel.kernel (Y ω) ∂P ≤
            (1 / c) * (C * (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hker_bound (one_div_nonneg.mpr hc.le)
        linarith
    _ = (2 * A + C / c) * (s : ℝ) := by
        field_simp [hc.ne']

/-- On a sequence where `(2 A s, δ)` has measure zero, `|X_s|` has expectation `O(s)`. -/
private lemma abs_eval_integral_le_of_pos_zero
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hlap : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
      Integrable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) P ∧
        ∫ ω, Real.exp (-l * DLoc.eval t (X ω)) ∂P = Real.exp (t * T.psi l))
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    {s : ℝ≥0} (hs : 0 < (s : ℝ)) (hs1 : (s : ℝ) ≤ 1)
    (hzero : (P.map fun ω => DLoc.eval s (X ω))
      (Set.Ioo (2 * A * (s : ℝ)) δ) = 0)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hCbound : ∀ t : ℝ≥0, 0 < (t : ℝ) → (t : ℝ) ≤ 1 →
      ∫ ω, LevyKernel.kernel (DLoc.eval t (X ω)) ∂P ≤ C * (t : ℝ))
    (hclower : ∀ x : ℝ, δ ≤ |x| → c * |x| ≤ LevyKernel.kernel x) :
    ∫ ω, |DLoc.eval s (X ω)| ∂P ≤ (2 * (2 * A + C / c) + |T.d|) * (s : ℝ) := by
  let Y : Ω → ℝ := fun ω => DLoc.eval s (X ω)
  obtain ⟨hY_int, hY_mean⟩ := integrable_eval_and_integral hT hX hlap s
  have hpos := integral_posPart_le_of_zero hT hX hlap hA hδ hs hs1 hzero hC hc hCbound hclower
  let C' : ℝ := 2 * A + C / c
  have hsplit : Y = fun ω => max (Y ω) 0 - max (-Y ω) 0 := by
    ext ω
    rcases le_total (Y ω) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      simp
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      simp
  have hrel : ∫ ω, Y ω ∂P = (∫ ω, max (Y ω) 0 ∂P) - (∫ ω, max (-Y ω) 0 ∂P) := by
    have h := MeasureTheory.integral_sub hY_int.pos_part hY_int.neg_part
    rw [← hsplit] at h
    exact h
  have hneg_bound : ∫ ω, max (-Y ω) 0 ∂P ≤ C' * (s : ℝ) + |T.d| * (s : ℝ) := by
    have h1 : ∫ ω, max (-Y ω) 0 ∂P = (∫ ω, max (Y ω) 0 ∂P) - T.d * (s : ℝ) := by
      linarith [hrel, hY_mean]
    have h2 : -(T.d * (s : ℝ)) ≤ |T.d| * (s : ℝ) := by
      have h := mul_le_mul_of_nonneg_right (neg_le_abs T.d) hs.le
      simpa [neg_mul] using h
    have hpos' : ∫ ω, max (Y ω) 0 ∂P ≤ C' * (s : ℝ) := hpos
    linarith
  have habs_eq : ∫ ω, |Y ω| ∂P =
      (∫ ω, max (Y ω) 0 ∂P) + (∫ ω, max (-Y ω) 0 ∂P) := by
    have h : (fun ω => |Y ω|) = fun ω => max (Y ω) 0 + max (-Y ω) 0 := by
      ext ω
      rcases le_total (Y ω) 0 with hle | hle
      · rw [abs_of_nonpos hle, max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
        ring
      · rw [abs_of_nonneg hle, max_eq_left hle, max_eq_right (neg_nonpos.mpr hle)]
        ring
    rw [h]
    exact MeasureTheory.integral_add hY_int.pos_part hY_int.neg_part
  have hpos' : ∫ ω, max (Y ω) 0 ∂P ≤ C' * (s : ℝ) := hpos
  calc
    ∫ ω, |DLoc.eval s (X ω)| ∂P = ∫ ω, |Y ω| ∂P := rfl
    _ = (∫ ω, max (Y ω) 0 ∂P) + (∫ ω, max (-Y ω) 0 ∂P) := habs_eq
    _ ≤ C' * (s : ℝ) + (C' * (s : ℝ) + |T.d| * (s : ℝ)) := add_le_add hpos' hneg_bound
    _ = (2 * (2 * A + C / c) + |T.d|) * (s : ℝ) := by
        dsimp [C']
        ring

/-- On a sequence where `(-δ, -2 A s)` has measure zero, `|X_s|` has expectation `O(s)`. -/
private lemma abs_eval_integral_le_of_neg_zero
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hlap : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
      Integrable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) P ∧
        ∫ ω, Real.exp (-l * DLoc.eval t (X ω)) ∂P = Real.exp (t * T.psi l))
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    {s : ℝ≥0} (hs : 0 < (s : ℝ)) (hs1 : (s : ℝ) ≤ 1)
    (hzero : (P.map fun ω => DLoc.eval s (X ω))
      (Set.Ioo (-δ) (-(2 * A * (s : ℝ)))) = 0)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hCbound : ∀ t : ℝ≥0, 0 < (t : ℝ) → (t : ℝ) ≤ 1 →
      ∫ ω, LevyKernel.kernel (DLoc.eval t (X ω)) ∂P ≤ C * (t : ℝ))
    (hclower : ∀ x : ℝ, δ ≤ |x| → c * |x| ≤ LevyKernel.kernel x) :
    ∫ ω, |DLoc.eval s (X ω)| ∂P ≤ (2 * (2 * A + C / c) + |T.d|) * (s : ℝ) := by
  let Y : Ω → ℝ := fun ω => DLoc.eval s (X ω)
  obtain ⟨hY_int, hY_mean⟩ := integrable_eval_and_integral hT hX hlap s
  have hneg := integral_negPart_le_of_zero hT hX hlap hA hδ hs hs1 hzero hC hc hCbound hclower
  let C' : ℝ := 2 * A + C / c
  have hsplit : Y = fun ω => max (Y ω) 0 - max (-Y ω) 0 := by
    ext ω
    rcases le_total (Y ω) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      simp
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      simp
  have hrel : ∫ ω, Y ω ∂P = (∫ ω, max (Y ω) 0 ∂P) - (∫ ω, max (-Y ω) 0 ∂P) := by
    have h := MeasureTheory.integral_sub hY_int.pos_part hY_int.neg_part
    rw [← hsplit] at h
    exact h
  have hpos_bound : ∫ ω, max (Y ω) 0 ∂P ≤ C' * (s : ℝ) + |T.d| * (s : ℝ) := by
    have h1 : ∫ ω, max (Y ω) 0 ∂P = T.d * (s : ℝ) + ∫ ω, max (-Y ω) 0 ∂P := by
      linarith [hrel, hY_mean]
    have h2 : T.d * (s : ℝ) ≤ |T.d| * (s : ℝ) :=
      mul_le_mul_of_nonneg_right (le_abs_self T.d) hs.le
    have hneg' : ∫ ω, max (-Y ω) 0 ∂P ≤ C' * (s : ℝ) := hneg
    linarith
  have habs_eq : ∫ ω, |Y ω| ∂P =
      (∫ ω, max (Y ω) 0 ∂P) + (∫ ω, max (-Y ω) 0 ∂P) := by
    have h : (fun ω => |Y ω|) = fun ω => max (Y ω) 0 + max (-Y ω) 0 := by
      ext ω
      rcases le_total (Y ω) 0 with hle | hle
      · rw [abs_of_nonpos hle, max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
        ring
      · rw [abs_of_nonneg hle, max_eq_left hle, max_eq_right (neg_nonpos.mpr hle)]
        ring
    rw [h]
    exact MeasureTheory.integral_add hY_int.pos_part hY_int.neg_part
  have hneg' : ∫ ω, max (-Y ω) 0 ∂P ≤ C' * (s : ℝ) := hneg
  calc
    ∫ ω, |DLoc.eval s (X ω)| ∂P = ∫ ω, |Y ω| ∂P := rfl
    _ = (∫ ω, max (Y ω) 0 ∂P) + (∫ ω, max (-Y ω) 0 ∂P) := habs_eq
    _ ≤ (C' * (s : ℝ) + |T.d| * (s : ℝ)) + C' * (s : ℝ) := add_le_add hpos_bound hneg'
    _ = (2 * (2 * A + C / c) + |T.d|) * (s : ℝ) := by
        dsimp [C']
        ring

/-- Small-time positivity of the upper interval `(2 A s, δ)`. -/
private lemma eventually_map_eval_Ioo_upper_pos
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hlap : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
      Integrable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) P ∧
        ∫ ω, Real.exp (-l * DLoc.eval t (X ω)) ∂P = Real.exp (t * T.psi l))
    (A : ℝ) (hA : 0 ≤ A) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ s : ℝ≥0, 0 < (s : ℝ) → (s : ℝ) < s0 →
      0 < (P.map fun ω => DLoc.eval s (X ω)) (Set.Ioo (2 * A * (s : ℝ)) δ) := by
  by_contra h
  push Not at h
  have hseq : ∀ n : ℕ, ∃ s : ℝ≥0, 0 < (s : ℝ) ∧ (s : ℝ) < 1 / ((n : ℝ) + 1) ∧
      (P.map fun ω => DLoc.eval s (X ω)) (Set.Ioo (2 * A * (s : ℝ)) δ) = 0 := by
    intro n
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    obtain ⟨s, hs0, hslt, hsle⟩ := h (1 / ((n : ℝ) + 1)) hpos
    refine ⟨s, hs0, hslt, ?_⟩
    exact le_antisymm hsle zero_le
  let s : ℕ → ℝ≥0 := fun n => (hseq n).choose
  have hs_pos : ∀ n, 0 < (s n : ℝ) := fun n => (hseq n).choose_spec.1
  have hs_lt : ∀ n, (s n : ℝ) < 1 / ((n : ℝ) + 1) := fun n => (hseq n).choose_spec.2.1
  have hs_zero : ∀ n, (P.map fun ω => DLoc.eval (s n) (X ω))
      (Set.Ioo (2 * A * (s n : ℝ)) δ) = 0 := fun n => (hseq n).choose_spec.2.2
  have hs_le_one : ∀ n, (s n : ℝ) ≤ 1 := by
    intro n
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (hs_lt n).le.trans h1
  have hs_tendsto : Tendsto (fun n : ℕ => (s n : ℝ)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero' (Eventually.of_forall fun n => (hs_pos n).le) ?_ hupper
    filter_upwards with n
    exact (hs_lt n).le
  obtain ⟨C, hCpos, hCbound⟩ := exists_kernel_linear_bound (T := T) hT hX hlap
  obtain ⟨c, hcpos, hclower⟩ := exists_kernel_lower_bound δ hδ
  let Cmom : ℝ := 2 * (2 * A + C / c) + |T.d|
  have hmoment : ∀ n, ∫ ω, |DLoc.eval (s n) (X ω)| ∂P ≤ Cmom * (s n : ℝ) := by
    intro n
    have h := abs_eval_integral_le_of_pos_zero hT hX hlap hA hδ (hs_pos n) (hs_le_one n)
      (hs_zero n) hCpos hcpos hCbound hclower
    simpa [Cmom] using h
  exact no_linear_charExponent_bound hT Cmom
    (charExponent_linear_bound_of_moment_bound hT hX hlap s hs_pos hs_tendsto hmoment)

/-- Small-time positivity of the lower interval `(-δ, -2 A s)`. -/
private lemma eventually_map_eval_Ioo_lower_pos
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hlap : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
      Integrable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) P ∧
        ∫ ω, Real.exp (-l * DLoc.eval t (X ω)) ∂P = Real.exp (t * T.psi l))
    (A : ℝ) (hA : 0 ≤ A) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ s : ℝ≥0, 0 < (s : ℝ) → (s : ℝ) < s0 →
      0 < (P.map fun ω => DLoc.eval s (X ω)) (Set.Ioo (-δ) (-(2 * A * (s : ℝ)))) := by
  by_contra h
  push Not at h
  have hseq : ∀ n : ℕ, ∃ s : ℝ≥0, 0 < (s : ℝ) ∧ (s : ℝ) < 1 / ((n : ℝ) + 1) ∧
      (P.map fun ω => DLoc.eval s (X ω)) (Set.Ioo (-δ) (-(2 * A * (s : ℝ)))) = 0 := by
    intro n
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    obtain ⟨s, hs0, hslt, hsle⟩ := h (1 / ((n : ℝ) + 1)) hpos
    refine ⟨s, hs0, hslt, ?_⟩
    exact le_antisymm hsle zero_le
  let s : ℕ → ℝ≥0 := fun n => (hseq n).choose
  have hs_pos : ∀ n, 0 < (s n : ℝ) := fun n => (hseq n).choose_spec.1
  have hs_lt : ∀ n, (s n : ℝ) < 1 / ((n : ℝ) + 1) := fun n => (hseq n).choose_spec.2.1
  have hs_zero : ∀ n, (P.map fun ω => DLoc.eval (s n) (X ω))
      (Set.Ioo (-δ) (-(2 * A * (s n : ℝ)))) = 0 := fun n => (hseq n).choose_spec.2.2
  have hs_le_one : ∀ n, (s n : ℝ) ≤ 1 := by
    intro n
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (hs_lt n).le.trans h1
  have hs_tendsto : Tendsto (fun n : ℕ => (s n : ℝ)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero' (Eventually.of_forall fun n => (hs_pos n).le) ?_ hupper
    filter_upwards with n
    exact (hs_lt n).le
  obtain ⟨C, hCpos, hCbound⟩ := exists_kernel_linear_bound (T := T) hT hX hlap
  obtain ⟨c, hcpos, hclower⟩ := exists_kernel_lower_bound δ hδ
  let Cmom : ℝ := 2 * (2 * A + C / c) + |T.d|
  have hmoment : ∀ n, ∫ ω, |DLoc.eval (s n) (X ω)| ∂P ≤ Cmom * (s n : ℝ) := by
    intro n
    have h := abs_eval_integral_le_of_neg_zero hT hX hlap hA hδ (hs_pos n) (hs_le_one n)
      (hs_zero n) hCpos hcpos hCbound hclower
    simpa [Cmom] using h
  exact no_linear_charExponent_bound hT Cmom
    (charExponent_linear_bound_of_moment_bound hT hX hlap s hs_pos hs_tendsto hmoment)

/-- Small-time positivity of both intervals around zero. -/
private lemma eventually_map_eval_Ioo_pos
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hlap : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
      Integrable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) P ∧
        ∫ ω, Real.exp (-l * DLoc.eval t (X ω)) ∂P = Real.exp (t * T.psi l))
    (A : ℝ) (hA : 0 ≤ A) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ s : ℝ≥0, 0 < (s : ℝ) → (s : ℝ) < s0 →
      0 < (P.map fun ω => DLoc.eval s (X ω)) (Set.Ioo (2 * A * (s : ℝ)) δ) ∧
      0 < (P.map fun ω => DLoc.eval s (X ω)) (Set.Ioo (-δ) (-(2 * A * (s : ℝ)))) := by
  obtain ⟨sU, hsUpos, hU⟩ := eventually_map_eval_Ioo_upper_pos hT hX hlap A hA δ hδ
  obtain ⟨sL, hsLpos, hL⟩ := eventually_map_eval_Ioo_lower_pos hT hX hlap A hA δ hδ
  refine ⟨min sU sL, lt_min hsUpos hsLpos, ?_⟩
  intro s hs0 hslt
  constructor
  · exact hU s hs0 (lt_of_lt_of_le hslt (min_le_left _ _))
  · exact hL s hs0 (lt_of_lt_of_le hslt (min_le_right _ _))

/-- Integrability of the transition density. -/
private lemma integrable_transitionDensity'
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {t : ℝ≥0} (ht : 0 < t) : Integrable (transitionDensity X P t) := by
  have hmap := map_eval_eq_withDensity hX hint ht
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (transitionDensity X P t x)) :=
    ENNReal.measurable_ofReal.comp (continuous_transitionDensity hint ht).measurable
  have hlin : ∫⁻ x, ENNReal.ofReal (transitionDensity X P t x) ∂volume ≠ ∞ := by
    have huniv : (volume.withDensity fun x : ℝ =>
        ENNReal.ofReal (transitionDensity X P t x)) Set.univ ≠ ∞ := by
      rw [← hmap]
      have hmeas_Y : Measurable (fun ω => DLoc.eval t (X ω)) :=
        (DLoc.measurable_eval t).comp hX.measurable
      have hprob : (P.map fun ω => DLoc.eval t (X ω)) Set.univ = 1 := by
        rw [Measure.map_apply hmeas_Y MeasurableSet.univ]
        simp
      rw [hprob]
      simp
    rwa [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
    (continuous_transitionDensity hint ht).aestronglyMeasurable
    (Eventually.of_forall fun x => transitionDensity_nonneg hX hint ht x)).mp hlin

/-- Positivity of the transition density is closed under adding independent increments. -/
private lemma transitionDensity_pos_add
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) {x y : ℝ}
    (hx : 0 < transitionDensity X P s x)
    (hy : 0 < transitionDensity X P t y) :
    0 < transitionDensity X P (s + t) (x + y) := by
  rw [transitionDensity_add hX hint hs ht (x + y)]
  let F : ℝ → ℝ := fun z =>
    transitionDensity X P s z * transitionDensity X P t (x + y - z)
  change 0 < ∫ z : ℝ, F z
  have hsecond_cont : Continuous (fun z : ℝ => transitionDensity X P t (x + y - z)) :=
    (continuous_transitionDensity hint ht).comp (continuous_const.sub continuous_id)
  have hF_cont : Continuous F :=
    (continuous_transitionDensity hint hs).mul hsecond_cont
  have hF_nonneg : ∀ z : ℝ, 0 ≤ F z := fun z =>
    mul_nonneg (transitionDensity_nonneg hX hint hs z)
      (transitionDensity_nonneg hX hint ht (x + y - z))
  have hF_int : Integrable F volume := by
    obtain ⟨M, hM⟩ := exists_transitionDensity_le hX hint ht
    have hbound : ∀ z : ℝ, ‖transitionDensity X P t (x + y - z)‖ ≤ M := by
      intro z
      rw [Real.norm_eq_abs,
        abs_of_nonneg (transitionDensity_nonneg hX hint ht (x + y - z))]
      exact hM t le_rfl (x + y - z)
    exact (integrable_transitionDensity' hX hint hs).mul_bdd
      hsecond_cont.aestronglyMeasurable (Eventually.of_forall hbound)
  have hF_pos : 0 < F x := by
    dsimp [F]
    rw [show x + y - x = y by ring]
    exact mul_pos hx hy
  exact integral_pos_of_integrable_nonneg_nonzero hF_cont hF_int hF_nonneg (ne_of_gt hF_pos)

/-- Positive transition densities add at equal time increments. -/
private lemma transitionDensity_pos_nsmul
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {s : ℝ≥0} (hs : 0 < s) {x : ℝ} (hx : 0 < transitionDensity X P s x) :
    ∀ n : ℕ, 1 ≤ n → 0 < transitionDensity X P ((n : ℝ≥0) * s) ((n : ℝ) * x) := by
  have hP : ∀ k : ℕ, 0 < transitionDensity X P (((k + 1 : ℕ) : ℝ≥0) * s)
      (((k + 1 : ℕ) : ℝ) * x) := by
    intro k
    induction k with
    | zero =>
        simpa using hx
    | succ k ih =>
        have htime : (((k + 2 : ℕ) : ℝ≥0) * s) =
            (((k + 1 : ℕ) : ℝ≥0) * s) + s := by
          push_cast
          ring
        have hpos : (((k + 2 : ℕ) : ℝ) * x) = (((k + 1 : ℕ) : ℝ) * x) + x := by
          push_cast
          ring
        rw [htime, hpos]
        exact transitionDensity_pos_add hX hint
          (mul_pos (by exact_mod_cast Nat.succ_pos k) hs) hs ih hx
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hP k

/-- Positive density for the intermediate mixed sums `i v - (N - i) u`. -/
private lemma transitionDensity_pos_mixed
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {s : ℝ≥0} (hs : 0 < s) {u v : ℝ}
    (hneg : 0 < transitionDensity X P s (-u))
    (hpos : 0 < transitionDensity X P s v) {i N : ℕ} (hi : i ≤ N) (hN : 1 ≤ N) :
    0 < transitionDensity X P ((N : ℝ≥0) * s)
      ((i : ℝ) * v - ((N - i : ℕ) : ℝ) * u) := by
  rcases Nat.eq_zero_or_pos i with hi0 | hipos
  · rw [hi0]
    have hpow := transitionDensity_pos_nsmul hX hint hs hneg N hN
    have hsimp : ((0 : ℕ) : ℝ) * v - ((N - 0 : ℕ) : ℝ) * u = (N : ℝ) * (-u) := by
      rw [Nat.sub_zero]
      push_cast
      ring
    rwa [hsimp]
  · by_cases hiN : i = N
    · rw [hiN]
      have hpow := transitionDensity_pos_nsmul hX hint hs hpos N hN
      have hsimp : (N : ℝ) * v - ((N - N : ℕ) : ℝ) * u = (N : ℝ) * v := by
        rw [Nat.sub_self]
        push_cast
        ring
      rwa [hsimp]
    · have hNi_pos : 0 < N - i := Nat.sub_pos_of_lt (lt_of_le_of_ne hi hiN)
      have hpowneg := transitionDensity_pos_nsmul hX hint hs hneg (N - i) hNi_pos
      have hpowpos := transitionDensity_pos_nsmul hX hint hs hpos i hipos
      have htime : ((N - i : ℕ) : ℝ≥0) * s + (i : ℝ≥0) * s = (N : ℝ≥0) * s := by
        have hcast : ((N - i : ℕ) : ℝ≥0) + (i : ℝ≥0) = (N : ℝ≥0) := by
          exact_mod_cast Nat.sub_add_cancel hi
        calc
          ((N - i : ℕ) : ℝ≥0) * s + (i : ℝ≥0) * s =
              (((N - i : ℕ) : ℝ≥0) + (i : ℝ≥0)) * s := by ring
          _ = (N : ℝ≥0) * s := by rw [hcast]
      have hx : ((N - i : ℕ) : ℝ) * (-u) + (i : ℝ) * v =
          (i : ℝ) * v - ((N - i : ℕ) : ℝ) * u := by ring
      have hadd := transitionDensity_pos_add hX hint
        (mul_pos (by exact_mod_cast hNi_pos) hs) (mul_pos (by exact_mod_cast hipos) hs)
        hpowneg hpowpos
      rw [htime, hx] at hadd
      exact hadd

/-- A point with positive density in an open interval where the law has positive mass. -/
private lemma exists_pos_of_measure_Ioo_pos
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {s : ℝ≥0} (hs : 0 < s) {a b : ℝ}
    (hpos : 0 < (P.map fun ω => DLoc.eval s (X ω)) (Set.Ioo a b)) :
    ∃ x ∈ Set.Ioo a b, 0 < transitionDensity X P s x := by
  have hmap := map_eval_eq_withDensity hX hint hs
  have hpos' : 0 < (volume.withDensity fun x : ℝ =>
      ENNReal.ofReal (transitionDensity X P s x)) (Set.Ioo a b) := by
    rwa [← hmap]
  rw [MeasureTheory.withDensity_apply _ measurableSet_Ioo] at hpos'
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (transitionDensity X P s x)) :=
    ENNReal.measurable_ofReal.comp (continuous_transitionDensity hint hs).measurable
  have hsupp : 0 < volume (Function.support (fun x : ℝ =>
      ENNReal.ofReal (transitionDensity X P s x)) ∩ Set.Ioo a b) := by
    rwa [MeasureTheory.setLIntegral_pos_iff hmeas] at hpos'
  have hne : (Function.support (fun x : ℝ =>
      ENNReal.ofReal (transitionDensity X P s x)) ∩ Set.Ioo a b).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hsupp
    simp at hsupp
  obtain ⟨x, hxsupp, hxIoo⟩ := hne
  refine ⟨x, hxIoo, ?_⟩
  have hne0 : ENNReal.ofReal (transitionDensity X P s x) ≠ 0 := hxsupp
  rw [ENNReal.ofReal_ne_zero_iff] at hne0
  exact hne0

/-- Discrete intermediate value: stepping from below `b` to above `a` in steps smaller than
`b - a` hits the open interval `(a, b)`. -/
private lemma exists_mixed_sum_in_Ioo {N : ℕ} {u v a b : ℝ}
    (hstep : u + v < b - a)
    (h0 : - (N : ℝ) * u < b) (hNv : a < (N : ℝ) * v) :
    ∃ i : ℕ, i ≤ N ∧ a < (i : ℝ) * v - ((N - i : ℕ) : ℝ) * u ∧
      (i : ℝ) * v - ((N - i : ℕ) : ℝ) * u < b := by
  let y : ℕ → ℝ := fun i => (i : ℝ) * v - ((N - i : ℕ) : ℝ) * u
  by_contra hno
  push Not at hno
  have hy0_lt_b : y 0 < b := by simpa [y] using h0
  have hyN_gt_a : a < y N := by simpa [y] using hNv
  have hy0_le_a : y 0 ≤ a := by
    by_contra hgt
    push Not at hgt
    have hb := hno 0 (Nat.zero_le N) hgt
    linarith
  have hyN_ge_b : b ≤ y N := by
    by_contra hlt
    push Not at hlt
    have hb := hno N le_rfl hyN_gt_a
    linarith
  let p : ℕ → Prop := fun i => i ≤ N ∧ a < y i
  have hex : ∃ i, p i := ⟨N, le_rfl, hyN_gt_a⟩
  let k := Nat.find hex
  have hk : p k := Nat.find_spec hex
  have hk_le : k ≤ N := hk.1
  have hk_gt : a < y k := hk.2
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0
    have hgt0 : a < y 0 := by simpa [hk0'] using hk_gt
    linarith
  have hprev_not : ¬ p (k - 1) := Nat.find_min hex (by omega : k - 1 < k)
  have hprev_le_a : y (k - 1) ≤ a := by
    by_contra hgt
    push Not at hgt
    exact hprev_not ⟨by omega, hgt⟩
  have hk_ge_b : b ≤ y k := hno k hk_le hk_gt
  have hstep_y : ∀ i : ℕ, i + 1 ≤ N → y (i + 1) - y i = u + v := by
    intro i hi1
    have hNsub : N - i = (N - (i + 1)) + 1 := by omega
    dsimp [y]
    rw [hNsub]
    push_cast
    ring
  have hdiff : y k - y (k - 1) = u + v := by
    have hk_pred : k - 1 + 1 = k := by omega
    have h := hstep_y (k - 1) (by omega : (k - 1) + 1 ≤ N)
    simpa [hk_pred] using h
  have hba_le : b - a ≤ u + v := by linarith
  linarith

/-- The density of `X_1` is positive at `0`, given the Laplace transforms of the marginals. -/
theorem transitionDensity_one_zero_pos (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P)
    (hlap : ∀ (t : ℝ≥0) (l : ℝ), 0 ≤ l →
      Integrable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) P ∧
        ∫ ω, Real.exp (-l * DLoc.eval t (X ω)) ∂P = Real.exp (t * T.psi l)) :
    0 < transitionDensity X P 1 0 := by
  have hhalf : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hhalf_density_pos : ∃ x₀ : ℝ, 0 < transitionDensity X P (1 / 2) x₀ := by
    by_contra h
    push Not at h
    have hzero : ∀ x : ℝ, transitionDensity X P (1 / 2) x = 0 := fun x =>
      le_antisymm (h x) (transitionDensity_nonneg hX hint hhalf x)
    have hmap_half := map_eval_eq_withDensity hX hint hhalf
    have hmap_zero : P.map (fun ω => DLoc.eval (1 / 2) (X ω)) = 0 := by
      rw [hmap_half]
      ext s hs
      rw [MeasureTheory.withDensity_apply _ hs]
      change ∫⁻ a in s, ENNReal.ofReal (transitionDensity X P (1 / 2) a) = 0
      have hfun_zero : (fun a : ℝ => ENNReal.ofReal (transitionDensity X P (1 / 2) a)) =
          fun _ => 0 := by
        ext a
        rw [hzero a]
        simp
      rw [hfun_zero]
      simp
    have hmeas_half : Measurable (fun ω => DLoc.eval (1 / 2) (X ω)) :=
      (DLoc.measurable_eval (1 / 2)).comp hX.measurable
    have huniv : (P.map fun ω => DLoc.eval (1 / 2) (X ω)) Set.univ = 1 := by
      rw [Measure.map_apply hmeas_half MeasurableSet.univ]
      simp
    rw [hmap_zero] at huniv
    simp at huniv
  obtain ⟨x₀, hx₀⟩ := hhalf_density_pos
  have hcont_half := continuous_transitionDensity hint hhalf
  have hnhds : ∀ᶠ z : ℝ in 𝓝 x₀, 0 < transitionDensity X P (1 / 2) z :=
    (hcont_half.continuousAt.tendsto.eventually (Ioi_mem_nhds hx₀))
  have hmem : {z : ℝ | 0 < transitionDensity X P (1 / 2) z} ∈ 𝓝 x₀ := hnhds
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨δ, hδpos, hδsub⟩ := hmem
  have hball_pos : ∀ z : ℝ, |z - x₀| < δ → 0 < transitionDensity X P (1 / 2) z := by
    intro z hz
    have hz' : dist z x₀ < δ := by
      rw [Real.dist_eq]
      exact hz
    exact hδsub (Metric.mem_ball.mpr hz')
  let A : ℝ := |x₀|
  have hA : 0 ≤ A := abs_nonneg x₀
  obtain ⟨s0, hs0pos, hclaim⟩ :=
    eventually_map_eval_Ioo_pos hT hX hlap A hA (δ / 2) (by linarith)
  have htend : Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hinv
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ N ∧ (1 : ℝ) / (2 * (N : ℝ)) < s0 :=
    (eventually_ge_atTop (1 : ℕ)).and (htend.eventually (eventually_lt_nhds hs0pos))
  obtain ⟨N, hN1, hNsmall⟩ := hev.exists
  have hNpos : 0 < N := by omega
  have hNreal_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  let sN : ℝ≥0 := ⟨(1 : ℝ) / (2 * (N : ℝ)), by positivity⟩
  have hsN_real : (sN : ℝ) = (1 : ℝ) / (2 * (N : ℝ)) := rfl
  have hN_sN_coe : ((N : ℝ≥0) * sN : ℝ) = (1 / 2 : ℝ) := by
    change (N : ℝ) * (sN : ℝ) = (1 / 2 : ℝ)
    rw [show (sN : ℝ) = (1 : ℝ) / (2 * (N : ℝ)) from rfl]
    field_simp [ne_of_gt hNreal_pos]
  have hN_sN : (N : ℝ≥0) * sN = (1 / 2 : ℝ≥0) := by
    apply NNReal.coe_injective
    simpa using hN_sN_coe
  have hsN_pos : 0 < (sN : ℝ) := by
    rw [hsN_real]
    positivity
  have hsN_small : (sN : ℝ) < s0 := by
    rw [hsN_real]
    exact hNsmall
  have hsN_nnpos : (0 : ℝ≥0) < sN := by
    exact_mod_cast hsN_pos
  have hclaim_s := hclaim sN hsN_pos hsN_small
  obtain ⟨v, hvIoo, hvp⟩ :=
    exists_pos_of_measure_Ioo_pos hX hint hsN_nnpos hclaim_s.1
  obtain ⟨z, hzIoo, hzp⟩ :=
    exists_pos_of_measure_Ioo_pos hX hint hsN_nnpos hclaim_s.2
  let u : ℝ := -z
  have huIoo : u ∈ Set.Ioo (2 * A * (sN : ℝ)) (δ / 2) := by
    rw [Set.mem_Ioo] at hzIoo ⊢
    constructor
    · linarith [hzIoo.2]
    · linarith [hzIoo.1]
  have hnegpos : 0 < transitionDensity X P sN (-u) := by
    have h : -u = z := by dsimp [u]; ring
    rwa [h]
  have hscale : 2 * A * (sN : ℝ) = A / (N : ℝ) := by
    rw [hsN_real]
    field_simp [ne_of_gt hNreal_pos]
  have hv_gt : A < (N : ℝ) * v := by
    have hv1 : 2 * A * (sN : ℝ) < v := hvIoo.1
    have hAv : A / (N : ℝ) < v := by rwa [← hscale]
    have hmul := mul_lt_mul_of_pos_left hAv hNreal_pos
    rwa [mul_div_cancel₀ _ (ne_of_gt hNreal_pos)] at hmul
  have hu_gt : A < (N : ℝ) * u := by
    have hu1 : 2 * A * (sN : ℝ) < u := huIoo.1
    have hAu : A / (N : ℝ) < u := by rwa [← hscale]
    have hmul := mul_lt_mul_of_pos_left hAu hNreal_pos
    rwa [mul_div_cancel₀ _ (ne_of_gt hNreal_pos)] at hmul
  let a : ℝ := -x₀ - δ
  let b : ℝ := -x₀ + δ
  have hstep : u + v < b - a := by
    dsimp [a, b]
    linarith [huIoo.2, hvIoo.2]
  have h0 : - (N : ℝ) * u < b := by
    have hnegA : -A ≤ -x₀ := neg_le_neg (le_abs_self x₀)
    dsimp [b, A] at *
    linarith [hu_gt]
  have hNv : a < (N : ℝ) * v := by
    have hnegA : -x₀ ≤ A := by
      dsimp [A]
      exact neg_le_abs x₀
    dsimp [a] at *
    linarith [hv_gt]
  obtain ⟨i, hiN, hylow, hyhigh⟩ :=
    exists_mixed_sum_in_Ioo (N := N) (u := u) (v := v) (a := a) (b := b) hstep h0 hNv
  let y : ℝ := (i : ℝ) * v - ((N - i : ℕ) : ℝ) * u
  have hy_low : a < y := hylow
  have hy_high : y < b := hyhigh
  have hy_abs : |y + x₀| < δ := by
    rw [abs_lt]
    constructor <;> dsimp [a, b] at hy_low hy_high <;> linarith
  have hy_pos : 0 < transitionDensity X P (1 / 2) y := by
    have h := transitionDensity_pos_mixed hX hint hsN_nnpos hnegpos hvp hiN hN1
    rw [hN_sN] at h
    exact h
  have hy_neg_pos : 0 < transitionDensity X P (1 / 2) (-y) := by
    apply hball_pos (-y)
    rw [show -y - x₀ = -(y + x₀) by ring, abs_neg]
    exact hy_abs
  have hfinal := transitionDensity_pos_add hX hint hhalf hhalf hy_pos hy_neg_pos
  have htime : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
  have hzero : y + (-y) = 0 := by ring
  simpa [htime, hzero] using hfinal

end LevyMaps
