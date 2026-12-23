module

public import LevyMaps.Statements.Definitions
public import LevyMaps.Analysis.LaplaceAsymptotics
public import LevyMaps.Analysis.LaplaceLinearGrowth
public import LevyMaps.Analysis.LevyKernelSplit
public import LevyMaps.Analysis.LevyTailControl
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Growth of the Laplace exponent -/

@[expose] public section

namespace LevyMaps

open Set Filter MeasureTheory

variable {T : LevyTriple}

/-- Almost every jump size of an admissible triple is positive. -/
private lemma ae_pos_of_admissible (hT : T.Admissible) : ∀ᵐ r ∂T.π, 0 < r := by
  have h : ∀ᵐ r ∂T.π, r ∉ Iic (0 : ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp hT.measure_Iic_zero
  filter_upwards [h] with r hr
  exact not_le.mp hr

/-- Derivative of the compensated exponential kernel. -/
private lemma hasDerivAt_kernel (v : ℝ) :
    HasDerivAt LevyKernel.kernel (1 - Real.exp (-v)) v := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-v)) v := by
    have h := (Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_id v).neg
    simpa only [Function.comp_def, mul_neg, mul_one] using h
  have h2 : HasDerivAt (fun y : ℝ => y) 1 v := hasDerivAt_id v
  have h := (h1.sub_const 1).add h2
  have hval : -Real.exp (-v) + 1 = 1 - Real.exp (-v) := by ring
  rw [hval] at h
  have hfun : (fun y : ℝ => Real.exp (-y) - 1) + (fun y : ℝ => y) =
      (fun y : ℝ => Real.exp (-y) - 1 + y) := by
    ext y
    rfl
  rw [hfun] at h
  have hker : LevyKernel.kernel = fun y : ℝ => Real.exp (-y) - 1 + y := rfl
  rw [hker]
  exact h

/-- The compensated kernel is superlinear under dilation by a factor at least one. -/
private lemma kernel_scaled_le {u c : ℝ} (hu : 0 ≤ u) (hc : 1 ≤ c) :
    c * LevyKernel.kernel u ≤ LevyKernel.kernel (c * u) := by
  let f : ℝ → ℝ := fun x => LevyKernel.kernel (x * u) - x * LevyKernel.kernel u
  have hf_deriv : ∀ x : ℝ,
      HasDerivAt f (1 - Real.exp (-u) - u * Real.exp (-(x * u))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => LevyKernel.kernel (x * u))
        (u * (1 - Real.exp (-(x * u)))) x := by
      have hcomp := (hasDerivAt_kernel (x * u)).comp x ((hasDerivAt_id x).mul_const u)
      simpa only [Function.comp_def, id_eq, mul_comm, mul_one] using hcomp
    have h2 : HasDerivAt (fun x : ℝ => x * LevyKernel.kernel u)
        (LevyKernel.kernel u) x := by
      simpa using (hasDerivAt_id x).mul_const (LevyKernel.kernel u)
    have hsub := h1.sub h2
    convert hsub using 1
    unfold LevyKernel.kernel
    ring
  have hderiv_nonneg : ∀ x ∈ Ici (1 : ℝ),
      0 ≤ 1 - Real.exp (-u) - u * Real.exp (-(x * u)) := by
    intro x hx
    have hxu : u ≤ x * u := by
      have := mul_le_mul_of_nonneg_right hx hu
      simpa only [one_mul] using this
    have hexp_le : Real.exp (-(x * u)) ≤ Real.exp (-u) :=
      Real.exp_le_exp.mpr (by linarith)
    have hber : 1 + u ≤ Real.exp u := by
      have := Real.add_one_le_exp u
      linarith
    have hpos := Real.exp_pos (-u)
    have hmul : (1 + u) * Real.exp (-u) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hber hpos.le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
    have hux : u * Real.exp (-(x * u)) ≤ u * Real.exp (-u) :=
      mul_le_mul_of_nonneg_left hexp_le hu
    have hsum : Real.exp (-u) + u * Real.exp (-u) = (1 + u) * Real.exp (-u) := by ring
    linarith
  have hmono : MonotoneOn f (Ici (1 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
      (by
        intro x hx
        rw [(hf_deriv x).deriv]
        exact hderiv_nonneg x (interior_subset hx))
  have hle := hmono (show (1 : ℝ) ∈ Ici 1 from le_rfl) hc hc
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1] at hle
  have hfc : f c = LevyKernel.kernel (c * u) - c * LevyKernel.kernel u := rfl
  rw [hfc] at hle
  linarith

theorem mul_psi_le_psi_mul (hT : T.Admissible) {c l : ℝ} (hc : 1 ≤ c) (hl : 0 ≤ l) :
    c * T.psi l ≤ T.psi (c * l) := by
  have hpos := ae_pos_of_admissible hT
  have hsupp : ∀ᵐ r ∂T.π, 0 ≤ r := hpos.mono fun _ h => h.le
  have hint : Integrable LevyKernel.truncation T.π := hT.integrable_min
  have hIc : Integrable (fun r => LevyKernel.kernel (l * r)) T.π :=
    LevyKernel.integrable_kernel_mul hl hsupp hint
  have hcl : 0 ≤ c * l := mul_nonneg (zero_le_one.trans hc) hl
  have hIcl : Integrable (fun r => LevyKernel.kernel ((c * l) * r)) T.π :=
    LevyKernel.integrable_kernel_mul hcl hsupp hint
  have hJ : c * (∫ r, LevyKernel.kernel (l * r) ∂T.π) ≤
      ∫ r, LevyKernel.kernel ((c * l) * r) ∂T.π := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hIc.const_mul c) hIcl
    filter_upwards [hpos] with r hr
    have h := kernel_scaled_le (mul_nonneg hl hr.le) hc
    simpa only [mul_assoc] using h
  have hpsi : T.psi (c * l) - c * T.psi l =
      T.β * l ^ 2 * (c ^ 2 - c) +
        (∫ r, LevyKernel.kernel ((c * l) * r) ∂T.π -
          c * ∫ r, LevyKernel.kernel (l * r) ∂T.π) := by
    unfold LevyTriple.psi LaplaceExponent.tripletExponent LaplaceExponent.jumpPart
    ring
  have hβ : 0 ≤ T.β * l ^ 2 * (c ^ 2 - c) :=
    mul_nonneg (mul_nonneg hT.beta_nonneg (sq_nonneg l)) (by nlinarith)
  linarith

theorem tendsto_psi_div_atTop (hT : T.Admissible) :
    Tendsto (fun l => T.psi l / l) atTop atTop := by
  have hsupp : ∀ᵐ r ∂T.π, 0 ≤ r := (ae_pos_of_admissible hT).mono fun _ h => h.le
  exact LaplaceLinearGrowth.tendsto_tripletExponent_div_atTop hsupp hT.integrable_min T.d
    hT.beta_nonneg hT.infinite_variation

theorem exists_psi_pos_strictMonoOn (hT : T.Admissible) :
    ∃ L : ℝ, 1 ≤ L ∧ (∀ l, L ≤ l → 0 < T.psi l) ∧ StrictMonoOn T.psi (Ici L) := by
  have hlim := tendsto_psi_div_atTop hT
  have hev : ∀ᶠ l : ℝ in atTop, (0 : ℝ) < T.psi l / l :=
    hlim.eventually (eventually_gt_atTop (0 : ℝ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L0, hL0⟩ := hev
  have hpos : ∀ l, max 1 L0 ≤ l → 0 < T.psi l := by
    intro l hl
    have hl0 : 0 < l := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hl)
    have hdiv : 0 < T.psi l / l := hL0 l (le_trans (le_max_right _ _) hl)
    exact (div_pos_iff_of_pos_right hl0).mp hdiv
  refine ⟨max 1 L0, le_max_left _ _, hpos, ?_⟩
  intro a ha b hb hab
  have ha1 : 1 ≤ a := le_trans (le_max_left _ _) ha
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hpos_a : 0 < T.psi a := hpos a ha
  set c := b / a with hcdef
  have hc_gt : 1 < c := (one_lt_div ha0).mpr hab
  have hc : 1 ≤ c := hc_gt.le
  have hcl : c * a = b := by rw [hcdef, div_mul_cancel₀ _ (ne_of_gt ha0)]
  have h1 := mul_psi_le_psi_mul hT hc ha0.le
  rw [hcl] at h1
  have hlt : T.psi a < c * T.psi a := by
    have := mul_pos (sub_pos.mpr hc_gt) hpos_a
    nlinarith
  exact lt_of_lt_of_le hlt h1

theorem exists_psi_le_sq (hT : T.Admissible) :
    ∃ C : ℝ, 0 < C ∧ ∀ l, 1 ≤ l → T.psi l ≤ C * l ^ 2 := by
  let C : ℝ := max 1 (T.β + |T.d| + ∫ r, LevyKernel.truncation r ∂T.π)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro l hl
  have hlpos : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have hpos := ae_pos_of_admissible hT
  have hsupp : ∀ᵐ r ∂T.π, 0 ≤ r := hpos.mono fun _ h => h.le
  have hint : Integrable LevyKernel.truncation T.π := hT.integrable_min
  have hIk : Integrable (fun r => LevyKernel.kernel (l * r)) T.π :=
    LevyKernel.integrable_kernel_mul hlpos.le hsupp hint
  have hIt : Integrable (fun r => l ^ 2 * LevyKernel.truncation r) T.π :=
    hint.const_mul (l ^ 2)
  have hbound : ∫ r, LevyKernel.kernel (l * r) ∂T.π ≤
      l ^ 2 * ∫ r, LevyKernel.truncation r ∂T.π := by
    calc
      ∫ r, LevyKernel.kernel (l * r) ∂T.π
          ≤ ∫ r, l ^ 2 * LevyKernel.truncation r ∂T.π := by
        apply integral_mono_ae hIk hIt
        filter_upwards [hpos] with r hr
        have h := LaplaceAsymptotics.kernel_div_sq_le_truncation hl hr.le
        have hl2 : 0 < l ^ 2 := sq_pos_of_pos hlpos
        rw [div_le_iff₀ hl2] at h
        simpa only [mul_comm] using h
      _ = l ^ 2 * ∫ r, LevyKernel.truncation r ∂T.π := by
        rw [integral_const_mul]
  have hdrift : -T.d * l ≤ |T.d| * l ^ 2 := by
    have hll : l ≤ l ^ 2 := by
      have : 0 ≤ l * (l - 1) := mul_nonneg hlpos.le (by linarith)
      nlinarith
    calc
      -T.d * l ≤ |T.d| * l := by
        exact mul_le_mul_of_nonneg_right (neg_le_abs T.d) hlpos.le
      _ ≤ |T.d| * l ^ 2 := mul_le_mul_of_nonneg_left hll (abs_nonneg T.d)
  have hint_nonneg : 0 ≤ ∫ r, LevyKernel.truncation r ∂T.π :=
    integral_nonneg_of_ae (by
      filter_upwards [hsupp] with r hr
      exact LevyKernel.truncation_nonneg hr)
  have hpsi : T.psi l =
      -T.d * l + T.β * l ^ 2 + ∫ r, LevyKernel.kernel (l * r) ∂T.π := rfl
  have hmain : T.psi l ≤
      l ^ 2 * (T.β + |T.d| + ∫ r, LevyKernel.truncation r ∂T.π) := by
    have hsum : |T.d| * l ^ 2 + T.β * l ^ 2 +
        l ^ 2 * (∫ r, LevyKernel.truncation r ∂T.π) =
        l ^ 2 * (T.β + |T.d| + ∫ r, LevyKernel.truncation r ∂T.π) := by ring
    linarith
  have hCoef : T.β + |T.d| + ∫ r, LevyKernel.truncation r ∂T.π ≤ C := le_max_right _ _
  calc
    T.psi l ≤ l ^ 2 * (T.β + |T.d| + ∫ r, LevyKernel.truncation r ∂T.π) := hmain
    _ ≤ l ^ 2 * C := mul_le_mul_of_nonneg_left hCoef (sq_nonneg l)
    _ = C * l ^ 2 := by ring

/-- The squared scaled jump size is controlled by twice the truncated kernel away from zero. -/
private lemma sq_div_sq_le_two_truncation {x y : ℝ} (hx : 0 < x) (hy0 : 0 < y)
    (hy : y ≤ 2 * x) :
    y ^ 2 / x ^ 2 ≤ 2 * LevyKernel.truncation (y / x) := by
  have hux : 0 ≤ y / x := div_nonneg hy0.le hx.le
  by_cases hyx : y ≤ x
  · have htrunc : LevyKernel.truncation (y / x) = (y / x) ^ 2 := by
      rw [LevyKernel.truncation]
      have hu1 : y / x ≤ 1 := (div_le_one hx).mpr hyx
      have hsq : (y / x) ^ 2 ≤ y / x := by
        have := mul_nonneg hux (sub_nonneg.mpr hu1)
        nlinarith
      exact min_eq_right hsq
    rw [htrunc, div_pow]
    have hnonneg : 0 ≤ y ^ 2 / x ^ 2 := div_nonneg (sq_nonneg y) (sq_nonneg x)
    linarith
  · have hx_lt : x < y := lt_of_not_ge hyx
    have htrunc : LevyKernel.truncation (y / x) = y / x := by
      rw [LevyKernel.truncation]
      have hu1 : 1 ≤ y / x := (one_le_div hx).mpr hx_lt.le
      have hsq : y / x ≤ (y / x) ^ 2 := by
        have := mul_nonneg hux (sub_nonneg.mpr hu1)
        nlinarith
      exact min_eq_left hsq
    rw [htrunc]
    have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
    rw [div_le_iff₀ hx2]
    have hre : 2 * (y / x) * x ^ 2 = 2 * y * x := by
      field_simp [ne_of_gt hx]
    rw [hre]
    have h := mul_le_mul_of_nonneg_left hy hy0.le
    nlinarith

theorem exists_tail_add_moment_le_psi (hT : T.Admissible) :
    ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 < C ∧ ∀ x, 0 < x → x ≤ x₀ →
      T.π.real (Ioi x) + x⁻¹ ^ 2 * ∫ y in Ioc 0 (2 * x), y ^ 2 ∂T.π ≤ C * T.psi x⁻¹ := by
  have hlim := tendsto_psi_div_atTop hT
  have hev : ∀ᶠ l : ℝ in atTop, 2 * |T.d| ≤ T.psi l / l :=
    hlim.eventually (eventually_ge_atTop (2 * |T.d|))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L0, hL0⟩ := hev
  set L : ℝ := max 1 L0 with hLdef
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set x₀ : ℝ := L⁻¹ with hx₀def
  have hx₀pos : 0 < x₀ := inv_pos.mpr hLpos
  refine ⟨x₀, 18, hx₀pos, by norm_num, ?_⟩
  intro x hx hxle
  have hpos := ae_pos_of_admissible hT
  have hsupp : ∀ᵐ r ∂T.π, 0 ≤ r := hpos.mono fun _ h => h.le
  have hint : Integrable LevyKernel.truncation T.π := hT.integrable_min
  set J : ℝ := LaplaceExponent.jumpPart T.π x⁻¹ with hJdef
  have hL_le_inv : L ≤ x⁻¹ := by
    have hxle' : x ≤ L⁻¹ := by simpa only [hx₀def] using hxle
    have hxL : x * L ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hxle' hLpos.le
      have hL : L⁻¹ * L = 1 := inv_mul_cancel₀ (ne_of_gt hLpos)
      rwa [hL] at this
    have hxL' : L * x ≤ 1 := by simpa [mul_comm] using hxL
    simpa only [one_div] using (le_div_iff₀ hx).mpr hxL'
  have hbase : 2 * |T.d| ≤ T.psi x⁻¹ / x⁻¹ :=
    hL0 (x⁻¹) (le_trans (le_max_right _ _) hL_le_inv)
  have hreward : T.psi x⁻¹ / x⁻¹ = x * T.psi x⁻¹ := by
    field_simp [ne_of_gt hx]
  rw [hreward] at hbase
  have hdrift : |T.d| / x ≤ T.psi x⁻¹ / 2 := by
    rw [div_le_iff₀ hx]
    have hrew : T.psi x⁻¹ / 2 * x = x * T.psi x⁻¹ / 2 := by ring
    rw [hrew]
    linarith
  have hpsi_eq : T.psi x⁻¹ =
      -T.d * x⁻¹ + T.β * x⁻¹ ^ 2 + J := rfl
  have hdterm : T.d * x⁻¹ ≤ T.psi x⁻¹ / 2 := by
    have habs : T.d * x⁻¹ ≤ |T.d| * x⁻¹ :=
      mul_le_mul_of_nonneg_right (le_abs_self T.d) (inv_nonneg.mpr hx.le)
    have hinv : |T.d| * x⁻¹ = |T.d| / x := by ring
    rw [hinv] at habs
    exact habs.trans hdrift
  have hbeta : 0 ≤ T.β * x⁻¹ ^ 2 := mul_nonneg hT.beta_nonneg (sq_nonneg _)
  have hpsi_nonneg : 0 ≤ T.psi x⁻¹ := by
    have hnonneg : 0 ≤ |T.d| / x := div_nonneg (abs_nonneg T.d) hx.le
    have : 0 ≤ T.psi x⁻¹ / 2 := le_trans hnonneg hdrift
    linarith
  have hJ_le : J ≤ 2 * T.psi x⁻¹ := by
    linarith
  have hsplit := LevyKernelSplit.jumpPart_control_split (μ := T.π) hx hsupp hint
  have hJlow : (1 / 3 : ℝ) * ((x ^ 2)⁻¹ * (∫ r in Ioc 0 x, r ^ 2 ∂T.π) +
      x⁻¹ * (∫ r in Ioi x, r ∂T.π)) ≤ J := hsplit.1
  have hA_nonneg : 0 ≤ (x ^ 2)⁻¹ * (∫ r in Ioc 0 x, r ^ 2 ∂T.π) :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg x))
      (integral_nonneg (fun r => sq_nonneg r))
  have hB_le : x⁻¹ * (∫ r in Ioi x, r ∂T.π) ≤ 3 * J := by
    linarith
  have htail : T.π.real (Ioi x) ≤ x⁻¹ * (∫ r in Ioi x, r ∂T.π) :=
    LevyTailControl.tailReal_le hx hsupp hint
  have htail_le : T.π.real (Ioi x) ≤ 3 * J := htail.trans hB_le
  have hMoment_step : x⁻¹ ^ 2 * (∫ y in Ioc 0 (2 * x), y ^ 2 ∂T.π) =
      ∫ y in Ioc 0 (2 * x), y ^ 2 / x ^ 2 ∂T.π := by
    rw [integral_div, inv_pow, div_eq_mul_inv, mul_comm]
  have hA2int : IntegrableOn (fun y : ℝ => y ^ 2 / x ^ 2) (Ioc 0 (2 * x)) T.π :=
    (LevyKernelSplit.integrableOn_sq_small (μ := T.π) (mul_pos two_pos hx) hsupp hint).div_const (x ^ 2)
  have hB2int : IntegrableOn (fun y : ℝ => 2 * LevyKernel.truncation (y / x))
      (Ioc 0 (2 * x)) T.π :=
    (LevyKernelSplit.integrable_truncation_div (μ := T.π) hx hsupp hint).integrableOn.const_mul 2
  have hpoint : ∀ y ∈ Ioc 0 (2 * x),
      y ^ 2 / x ^ 2 ≤ 2 * LevyKernel.truncation (y / x) := by
    intro y hy
    exact sq_div_sq_le_two_truncation hx hy.1 hy.2
  have hIntTrunc : Integrable (fun y : ℝ => LevyKernel.truncation (y / x)) T.π :=
    LevyKernelSplit.integrable_truncation_div (μ := T.π) hx hsupp hint
  have htrunc_nonneg : 0 ≤ᵐ[T.π] (fun y : ℝ => LevyKernel.truncation (y / x)) := by
    filter_upwards [hsupp] with r hr
    exact LevyKernel.truncation_nonneg (div_nonneg hr hx.le)
  have hMoment1 : ∫ y in Ioc 0 (2 * x), y ^ 2 / x ^ 2 ∂T.π ≤
      2 * ∫ y, LevyKernel.truncation (y / x) ∂T.π := by
    calc
      ∫ y in Ioc 0 (2 * x), y ^ 2 / x ^ 2 ∂T.π
          ≤ ∫ y in Ioc 0 (2 * x), 2 * LevyKernel.truncation (y / x) ∂T.π :=
        setIntegral_mono_on hA2int hB2int measurableSet_Ioc hpoint
      _ = 2 * ∫ y in Ioc 0 (2 * x), LevyKernel.truncation (y / x) ∂T.π := by
        rw [integral_const_mul]
      _ ≤ 2 * ∫ y, LevyKernel.truncation (y / x) ∂T.π := by
        have hsub := setIntegral_le_integral (s := Ioc 0 (2 * x)) hIntTrunc htrunc_nonneg
        have := mul_le_mul_of_nonneg_left hsub zero_le_two
        linarith
  have hIntTrunc_le : ∫ y, LevyKernel.truncation (y / x) ∂T.π ≤ 3 * J := by
    rw [LevyKernelSplit.integral_truncation_div_split (μ := T.π) hx hsupp hint]
    linarith
  have hMoment_le : x⁻¹ ^ 2 * (∫ y in Ioc 0 (2 * x), y ^ 2 ∂T.π) ≤ 6 * J := by
    rw [hMoment_step]
    calc
      ∫ y in Ioc 0 (2 * x), y ^ 2 / x ^ 2 ∂T.π
          ≤ 2 * ∫ y, LevyKernel.truncation (y / x) ∂T.π := hMoment1
      _ ≤ 2 * (3 * J) := mul_le_mul_of_nonneg_left hIntTrunc_le zero_le_two
      _ = 6 * J := by ring
  calc
    T.π.real (Ioi x) + x⁻¹ ^ 2 * ∫ y in Ioc 0 (2 * x), y ^ 2 ∂T.π
        ≤ 3 * J + 6 * J := add_le_add htail_le hMoment_le
    _ = 9 * J := by ring
    _ ≤ 9 * (2 * T.psi x⁻¹) := mul_le_mul_of_nonneg_left hJ_le (by norm_num)
    _ = 18 * T.psi x⁻¹ := by ring

end LevyMaps
