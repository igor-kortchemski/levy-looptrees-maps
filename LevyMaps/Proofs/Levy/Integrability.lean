module

public import LevyMaps.Proofs.Levy.CharFun
public import LevyMaps.Proofs.Theorem11.Stable
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Integrability of the characteristic function -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}

private lemma ae_pos_of_measure_Iic_zero_aux {μ : Measure ℝ} (h : μ (Set.Iic 0) = 0) :
    ∀ᵐ r ∂μ, 0 < r := by
  filter_upwards [compl_mem_ae_iff.2 h] with r hr
  exact lt_of_not_ge (by simpa using hr)

private lemma norm_charExponent_kernel_le_aux (u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 - Complex.I * (u : ℂ) * (r : ℂ)‖ ≤
      3 * (1 + |u| ^ 2) * min r (r ^ 2) := by
  let w : ℂ := Complex.I * (u : ℂ) * (r : ℂ)
  have hwre : w.re = 0 := by
    simp [w, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have hwnorm : ‖w‖ = |u| * r := by
    simp [w, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_of_nonneg hr]
  have hmin : min ‖w‖ (‖w‖ ^ 2) ≤ (1 + |u| ^ 2) * min r (r ^ 2) := by
    rw [hwnorm]
    by_cases hr1 : r ≤ 1
    · have hminr : min r (r ^ 2) = r ^ 2 := by
        rw [min_eq_right (by nlinarith [hr])]
      rw [hminr]
      have hle : min (|u| * r) ((|u| * r) ^ 2) ≤ (|u| * r) ^ 2 := min_le_right _ _
      calc
        min (|u| * r) ((|u| * r) ^ 2) ≤ (|u| * r) ^ 2 := hle
        _ = |u| ^ 2 * r ^ 2 := by ring
        _ ≤ (1 + |u| ^ 2) * r ^ 2 := by
          have : 0 ≤ r ^ 2 := sq_nonneg r
          nlinarith [sq_nonneg |u|]
    · push Not at hr1
      have hminr : min r (r ^ 2) = r := by
        rw [min_eq_left (by nlinarith [hr])]
      rw [hminr]
      have hle : min (|u| * r) ((|u| * r) ^ 2) ≤ |u| * r := min_le_left _ _
      calc
        min (|u| * r) ((|u| * r) ^ 2) ≤ |u| * r := hle
        _ ≤ (1 + |u| ^ 2) * r := by
          nlinarith [sq_nonneg (|u| - 1), abs_nonneg u, hr]
  have hnorm : ‖Complex.exp w - 1 - w‖ ≤ 3 * min ‖w‖ (‖w‖ ^ 2) := by
    by_cases hw1 : ‖w‖ ≤ 1
    · have h := Complex.norm_exp_sub_one_sub_id_le hw1
      have hminw : min ‖w‖ (‖w‖ ^ 2) = ‖w‖ ^ 2 := by
        rw [min_eq_right (by nlinarith [norm_nonneg w])]
      rw [hminw]
      nlinarith [norm_nonneg w]
    · push Not at hw1
      have hexp : ‖Complex.exp w‖ ≤ 1 := by
        rw [Complex.norm_exp, hwre]
        simp
      have hminw : min ‖w‖ (‖w‖ ^ 2) = ‖w‖ := by
        rw [min_eq_left (by nlinarith [norm_nonneg w])]
      rw [hminw]
      calc
        ‖Complex.exp w - 1 - w‖ ≤ ‖Complex.exp w - 1‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ ‖Complex.exp w‖ + 1 + ‖w‖ := by
            have h := norm_sub_le (Complex.exp w) (1 : ℂ)
            rw [norm_one] at h
            linarith
        _ ≤ 3 * ‖w‖ := by linarith
  calc
    ‖Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 - Complex.I * (u : ℂ) * (r : ℂ)‖
        = ‖Complex.exp w - 1 - w‖ := rfl
    _ ≤ 3 * min ‖w‖ (‖w‖ ^ 2) := hnorm
    _ ≤ 3 * ((1 + |u| ^ 2) * min r (r ^ 2)) := by nlinarith
    _ = 3 * (1 + |u| ^ 2) * min r (r ^ 2) := by ring

private lemma integrable_charExponent_kernel_aux (hT : T.Admissible) (u : ℝ) :
    Integrable (fun r : ℝ => Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (u : ℂ) * (r : ℂ)) T.π := by
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ => Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
        Complex.I * (u : ℂ) * (r : ℂ)) T.π :=
    (by fun_prop : Measurable (fun r : ℝ => Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (u : ℂ) * (r : ℂ))).aestronglyMeasurable
  have hbound : Integrable
      (fun r : ℝ => 3 * (1 + |u| ^ 2) * min r (r ^ 2)) T.π :=
    hT.integrable_min.const_mul (3 * (1 + |u| ^ 2))
  refine hbound.mono' hmeas ?_
  filter_upwards [ae_pos_of_measure_Iic_zero_aux hT.measure_Iic_zero] with r hr
  exact norm_charExponent_kernel_le_aux u hr.le

private lemma charExponent_re_eq_aux (hT : T.Admissible) (u : ℝ) :
    (T.charExponent u).re = -T.β * u ^ 2 - ∫ r : ℝ, (1 - Real.cos (u * r)) ∂T.π := by
  have hInt := integrable_charExponent_kernel_aux hT u
  have hpoly_re : (Complex.I * (T.d : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2).re =
      -T.β * u ^ 2 := by
    have hIterm : Complex.I * (T.d : ℂ) * (u : ℂ) = (((T.d * u : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    have hbeta_term : (T.β : ℂ) * (u : ℂ) ^ 2 = ((T.β * u ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hIterm, hbeta_term]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hkre : ∀ r : ℝ,
      (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
        Complex.I * (u : ℂ) * (r : ℂ)).re = Real.cos (u * r) - 1 := by
    intro r
    have harg : Complex.I * (u : ℂ) * (r : ℂ) = ((u * r : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re]
    ring
  have hreal : (∫ r : ℝ,
        (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
          Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π).re =
      ∫ r : ℝ, (Real.cos (u * r) - 1) ∂T.π := by
    have hcomm := Complex.reCLM.integral_comp_comm hInt
    calc
      (∫ r : ℝ,
          (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
            Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π).re
          = Complex.reCLM (∫ r : ℝ,
              (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
                Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π) :=
              (Complex.reCLM_apply _).symm
      _ = ∫ r : ℝ, Complex.reCLM
              (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
                Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π := hcomm.symm
      _ = ∫ r : ℝ, (Real.cos (u * r) - 1) ∂T.π := by
            congr 1
            funext r
            exact hkre r
  rw [LevyTriple.charExponent, Complex.add_re, hpoly_re, hreal]
  have hneg : (fun r : ℝ => Real.cos (u * r) - 1) =
      fun r : ℝ => -(1 - Real.cos (u * r)) := by
    funext r
    ring
  rw [hneg, MeasureTheory.integral_neg]
  ring

private lemma integral_one_sub_cos_nonneg_aux (μ : Measure ℝ) (u : ℝ) :
    0 ≤ ∫ r : ℝ, (1 - Real.cos (u * r)) ∂μ :=
  MeasureTheory.integral_nonneg (fun r => sub_nonneg.mpr (Real.cos_le_one (u * r)))

private lemma charExponent_re_le_neg_beta_aux (hT : T.Admissible) (u : ℝ) :
    (T.charExponent u).re ≤ -T.β * u ^ 2 := by
  rw [charExponent_re_eq_aux hT u]
  linarith [integral_one_sub_cos_nonneg_aux T.π u]

private lemma integrable_exp_neg_mul_abs_rpow_aux {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    Integrable (fun u : ℝ => Real.exp (-b * |u| ^ p)) := by
  let g : ℝ → ℝ := fun u => Real.exp (-b * |u| ^ p)
  have hpos_base : IntegrableOn (fun u : ℝ => Real.exp (-b * u ^ p)) (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := p) (s := 0) (b := b)
      (by norm_num : (-1 : ℝ) < 0) hp hb
    refine h.congr_fun ?_ measurableSet_Ioi
    intro u _
    simp [Real.rpow_zero]
  have hpos : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    refine hpos_base.congr_fun ?_ measurableSet_Ioi
    intro u hu
    simp [g, abs_of_pos hu]
  have hmap : (volume.restrict (Set.Ioi (0 : ℝ))).map (fun x : ℝ => -x) =
      volume.restrict (Set.Iio (0 : ℝ)) := by
    conv => rhs; rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    rw [measurableEmbedding_neg.restrict_map]
    simp
  have hneg : IntegrableOn g (Set.Iio (0 : ℝ)) := by
    rw [IntegrableOn, ← hmap, measurableEmbedding_neg.integrable_map_iff]
    exact hpos.congr_fun (fun x _ => by simp [g, abs_neg]) measurableSet_Ioi
  have hci : IntegrableOn g (Set.Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (f := g) (b := (0 : ℝ))).mpr hpos
  have hunion : IntegrableOn g (Set.univ) := by
    rw [← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hneg, hci⟩
  simpa [g] using hunion

private lemma stableTriple_pi_eq_aux {α : ℝ} (hα : 1 < α ∧ α < 2) :
    (stableTriple α).π = BGW.StableTrees.stableLevyMeasure α := by
  dsimp only [stableTriple]
  unfold BGW.StableTrees.stableLevyMeasure
  rw [BGW.Probability.Stable.levyConst_eq hα.1 hα.2]
  congr 1
  funext r
  congr 1
  ring_nf

private noncomputable def stableCharConst (α : ℝ) : ℝ :=
  BGW.Probability.Stable.levyConst α * (2 / Real.pi ^ 2) / (2 - α)

private lemma stableCharConst_pos {α : ℝ} (hα : 1 < α ∧ α < 2) : 0 < stableCharConst α := by
  unfold stableCharConst
  have hc : 0 < BGW.Probability.Stable.levyConst α :=
    BGW.Probability.Stable.levyConst_pos hα.1 hα.2
  have hK : 0 < 2 / Real.pi ^ 2 := by positivity
  have hden : 0 < 2 - α := by linarith [hα.2]
  exact div_pos (mul_pos hc hK) hden

private lemma stable_integral_ge_aux {α : ℝ} (hα : 1 < α ∧ α < 2) {u : ℝ} (hu : u ≠ 0) :
    stableCharConst α * |u| ^ α ≤
      ∫ r : ℝ, (1 - Real.cos (u * r)) ∂(stableTriple α).π := by
  let c := BGW.Probability.Stable.levyConst α
  have hc : 0 < c := BGW.Probability.Stable.levyConst_pos hα.1 hα.2
  let K := 2 / Real.pi ^ 2
  have hK : 0 < K := by positivity
  let M := 1 / |u|
  have huabs : 0 < |u| := abs_pos.mpr hu
  have hM : 0 < M := by dsimp [M]; positivity
  let f : ℝ → ℝ := fun r => (1 - Real.cos (u * r)) * (c * r ^ (-1 - α))
  let g : ℝ → ℝ := fun r => (c * K * u ^ 2) * r ^ (1 - α)
  have hI_eq : ∫ r : ℝ, (1 - Real.cos (u * r)) ∂(stableTriple α).π =
      ∫ r in Set.Ioi (0 : ℝ), f r := by
    rw [stableTriple_pi_eq_aux hα]
    unfold BGW.StableTrees.stableLevyMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (MeasureTheory.ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
    rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg hr.le _))]
    simp only [f, smul_eq_mul]
    ring
  have hf_nonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ f r := by
    intro r hr
    dsimp [f]
    exact mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
      (mul_nonneg hc.le (Real.rpow_nonneg hr.le _))
  have hf_int_1 : IntegrableOn f (Set.Ioc (0 : ℝ) 1) := by
    have hbase : IntegrableOn (fun r : ℝ => u ^ 2 * c * r ^ (1 - α)) (Set.Ioc (0 : ℝ) 1) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).2
        (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by linarith [hα.2])).const_mul (u ^ 2 * c))
    refine hbase.mono' ?_ ?_
    · exact (by dsimp [f]; fun_prop : Measurable f).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with r hr
      have hrpos : 0 < r := hr.1
      have hcos : 1 - Real.cos (u * r) ≤ (u * r) ^ 2 := by
        have h := Real.one_sub_sq_div_two_le_cos (x := u * r)
        nlinarith [sq_nonneg (u * r)]
      have hpow_nonneg : 0 ≤ c * r ^ (-1 - α) :=
        mul_nonneg hc.le (Real.rpow_nonneg hrpos.le _)
      have hf_nonneg_r : 0 ≤ f r := hf_nonneg r (Set.mem_Ioi.mpr hrpos)
      rw [Real.norm_of_nonneg hf_nonneg_r]
      have hrpow : r ^ (2 : ℝ) * r ^ (-1 - α) = r ^ (1 - α) := by
        rw [← Real.rpow_add hrpos]
        congr 1
        ring
      have hr2 : r ^ 2 = r ^ (2 : ℝ) := (Real.rpow_two (x := r)).symm
      calc
        f r = (1 - Real.cos (u * r)) * (c * r ^ (-1 - α)) := rfl
        _ ≤ (u * r) ^ 2 * (c * r ^ (-1 - α)) :=
            mul_le_mul_of_nonneg_right hcos hpow_nonneg
        _ = u ^ 2 * c * (r ^ (2 : ℝ) * r ^ (-1 - α)) := by
            rw [mul_pow, hr2]
            ring
        _ = u ^ 2 * c * r ^ (1 - α) := by rw [hrpow]
  have hf_int_2 : IntegrableOn f (Set.Ioi (1 : ℝ)) := by
    have hbase : IntegrableOn (fun r : ℝ => 2 * c * r ^ (-1 - α)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (a := -1 - α) (by linarith [hα.1]) zero_lt_one).const_mul (2 * c)
    refine hbase.mono' ?_ ?_
    · exact (by dsimp [f]; fun_prop : Measurable f).aestronglyMeasurable
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : (1 : ℝ) < r := by simpa using hr
      have hrpos : 0 < r := by linarith
      have hcos : 1 - Real.cos (u * r) ≤ 2 := by
        have := Real.neg_one_le_cos (u * r)
        linarith
      have hpow_nonneg : 0 ≤ c * r ^ (-1 - α) :=
        mul_nonneg hc.le (Real.rpow_nonneg hrpos.le _)
      have hf_nonneg_r : 0 ≤ f r := hf_nonneg r (Set.mem_Ioi.mpr hrpos)
      rw [Real.norm_of_nonneg hf_nonneg_r]
      calc
        f r = (1 - Real.cos (u * r)) * (c * r ^ (-1 - α)) := rfl
        _ ≤ 2 * (c * r ^ (-1 - α)) := mul_le_mul_of_nonneg_right hcos hpow_nonneg
        _ = 2 * c * r ^ (-1 - α) := by ring
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), MeasureTheory.integrableOn_union]
    exact ⟨hf_int_1, hf_int_2⟩
  have hmono1 : ∫ r in Set.Ioo (0 : ℝ) M, f r ≤ ∫ r in Set.Ioi (0 : ℝ), f r := by
    refine MeasureTheory.setIntegral_mono_set hf_int ?_ ?_
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with r hr
      exact hf_nonneg r hr
    · exact (show Set.Ioo (0 : ℝ) M ⊆ Set.Ioi (0 : ℝ) from fun r hr => hr.1).eventuallySubset
  have hgf_le : ∀ r ∈ Set.Ioo (0 : ℝ) M, g r ≤ f r := by
    intro r hr
    have hrpos : 0 < r := hr.1
    have hltM : r < 1 / |u| := by simpa [M] using hr.2
    have hur_lt : |u * r| < 1 := by
      rw [abs_mul, abs_of_pos hrpos]
      calc
        |u| * r < |u| * (1 / |u|) := mul_lt_mul_of_pos_left hltM huabs
        _ = 1 := by rw [mul_one_div, div_self (ne_of_gt huabs)]
    have hur_le_pi : |u * r| ≤ Real.pi := by
      linarith [hur_lt, Real.pi_gt_three]
    have hcos_le : Real.cos (u * r) ≤ 1 - (2 / Real.pi ^ 2) * (u * r) ^ 2 :=
      Real.cos_le_one_sub_mul_cos_sq hur_le_pi
    have h1cos_ge : (2 / Real.pi ^ 2) * (u * r) ^ 2 ≤ 1 - Real.cos (u * r) := by linarith
    have hpow_nonneg : 0 ≤ c * r ^ (-1 - α) :=
      mul_nonneg hc.le (Real.rpow_nonneg hrpos.le _)
    have hstep := mul_le_mul_of_nonneg_right h1cos_ge hpow_nonneg
    have hg_eq : g r = ((2 / Real.pi ^ 2) * (u * r) ^ 2) * (c * r ^ (-1 - α)) := by
      dsimp [g, K]
      have hrpow : r ^ (2 : ℝ) * r ^ (-1 - α) = r ^ (1 - α) := by
        rw [← Real.rpow_add hrpos]
        congr 1
        ring
      have hr2 : r ^ 2 = r ^ (2 : ℝ) := (Real.rpow_two (x := r)).symm
      calc
        c * (2 / Real.pi ^ 2) * u ^ 2 * r ^ (1 - α)
            = c * (2 / Real.pi ^ 2) * u ^ 2 * (r ^ (2 : ℝ) * r ^ (-1 - α)) := by
                rw [hrpow]
        _ = (2 / Real.pi ^ 2) * (u * r) ^ 2 * (c * r ^ (-1 - α)) := by
                rw [mul_pow, hr2]
                ring
    rw [hg_eq]
    exact hstep
  have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) M) := by
    have hbase : IntegrableOn (fun r : ℝ => r ^ (1 - α)) (Set.Ioo (0 : ℝ) M) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hM).mpr (by linarith [hα.2])
    exact hbase.const_mul (c * K * u ^ 2)
  have hf_int_M : IntegrableOn f (Set.Ioo (0 : ℝ) M) :=
    hf_int.mono_set (fun r hr => hr.1)
  have hmono2 : ∫ r in Set.Ioo (0 : ℝ) M, g r ≤ ∫ r in Set.Ioo (0 : ℝ) M, f r :=
    MeasureTheory.setIntegral_mono_on hg_int hf_int_M measurableSet_Ioo hgf_le
  have hInt_rpow : ∫ r in Set.Ioo (0 : ℝ) M, r ^ (1 - α) = M ^ (2 - α) / (2 - α) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hM.le]
    rw [integral_rpow (Or.inl (by linarith [hα.2]))]
    have hzero : (0 : ℝ) ^ ((1 - α) + 1) = 0 :=
      Real.zero_rpow (by linarith [hα.2])
    rw [hzero]
    have hExp : (1 - α) + 1 = 2 - α := by ring
    rw [hExp]
    ring
  have hMpow : M ^ (2 - α) = |u| ^ (α - 2) := by
    dsimp [M]
    rw [one_div, Real.inv_rpow huabs.le, ← Real.rpow_neg huabs.le]
    congr 1
    ring
  have hg_integral : ∫ r in Set.Ioo (0 : ℝ) M, g r = stableCharConst α * |u| ^ α := by
    have hfactor : ∫ r in Set.Ioo (0 : ℝ) M, g r =
        (c * K * u ^ 2) * ∫ r in Set.Ioo (0 : ℝ) M, r ^ (1 - α) := by
      simp only [g]
      rw [MeasureTheory.integral_const_mul]
    rw [hfactor, hInt_rpow]
    unfold stableCharConst
    dsimp [K, c]
    rw [hMpow]
    have hsq : u ^ 2 = |u| ^ (2 : ℝ) := by
      rw [Real.rpow_two, sq_abs]
    rw [hsq]
    calc
      BGW.Probability.Stable.levyConst α * (2 / Real.pi ^ 2) * |u| ^ (2 : ℝ) *
          (|u| ^ (α - 2) / (2 - α))
          = (BGW.Probability.Stable.levyConst α * (2 / Real.pi ^ 2) / (2 - α)) *
              (|u| ^ (2 : ℝ) * |u| ^ (α - 2)) := by ring
      _ = (BGW.Probability.Stable.levyConst α * (2 / Real.pi ^ 2) / (2 - α)) *
              |u| ^ ((2 : ℝ) + (α - 2)) := by rw [← Real.rpow_add huabs]
      _ = (BGW.Probability.Stable.levyConst α * (2 / Real.pi ^ 2) / (2 - α)) * |u| ^ α := by
            congr 1
            congr 1
            ring
  calc
    stableCharConst α * |u| ^ α = ∫ r in Set.Ioo (0 : ℝ) M, g r := hg_integral.symm
    _ ≤ ∫ r in Set.Ioo (0 : ℝ) M, f r := hmono2
    _ ≤ ∫ r in Set.Ioi (0 : ℝ), f r := hmono1
    _ = ∫ r : ℝ, (1 - Real.cos (u * r)) ∂(stableTriple α).π := hI_eq.symm

private lemma stable_charExponent_re_le_aux {α : ℝ} (hα : 1 < α ∧ α < 2) (u : ℝ) :
    ((stableTriple α).charExponent u).re ≤ -stableCharConst α * |u| ^ α := by
  have hT := stableTriple_admissible hα
  have hre := charExponent_re_eq_aux hT u
  have hbeta : (stableTriple α).β = 0 := rfl
  rw [hre, hbeta, neg_zero, zero_mul, zero_sub]
  by_cases hu : u = 0
  · subst hu
    simp [Real.zero_rpow (by linarith : α ≠ 0)]
  · have hlb := stable_integral_ge_aux hα hu
    linarith

theorem hasIntegrableCharFun_of_beta_pos_aux (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hβ : 0 < T.β) : HasIntegrableCharFun X P := by
  intro t ht
  have hfun : charFun (P.map fun ω => DLoc.eval t (X ω)) =
      fun u => Complex.exp ((t : ℝ) * T.charExponent u) := by
    funext u
    exact charFun_eval hT hX t u
  rw [hfun]
  have hcont : Continuous (fun u : ℝ => Complex.exp ((t : ℝ) * T.charExponent u)) := by
    have : (fun u : ℝ => Complex.exp ((t : ℝ) * T.charExponent u)) =
        charFun (P.map fun ω => DLoc.eval t (X ω)) := hfun.symm
    rw [this]
    exact continuous_charFun
  have hb : 0 < (t : ℝ) * T.β := mul_pos (by exact_mod_cast ht) hβ
  have hdom : Integrable (fun u : ℝ => Real.exp (-((t : ℝ) * T.β) * u ^ 2)) :=
    integrable_exp_neg_mul_sq hb
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with u
  calc
    ‖Complex.exp ((t : ℝ) * T.charExponent u)‖
        = Real.exp (((t : ℝ) * T.charExponent u).re) := Complex.norm_exp _
    _ = Real.exp ((t : ℝ) * (T.charExponent u).re) := by
          congr 1
          simp [Complex.mul_re]
    _ ≤ Real.exp (-((t : ℝ) * T.β) * u ^ 2) := by
          apply Real.exp_le_exp.mpr
          have hre := charExponent_re_le_neg_beta_aux hT u
          have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
          calc
            (t : ℝ) * (T.charExponent u).re ≤ (t : ℝ) * (-T.β * u ^ 2) :=
              mul_le_mul_of_nonneg_left hre ht0
            _ = -((t : ℝ) * T.β) * u ^ 2 := by ring

theorem hasIntegrableCharFun_stable {α : ℝ} (hα : 1 < α ∧ α < 2)
    (hX : IsLevyProcess (stableTriple α) X P) : HasIntegrableCharFun X P := by
  intro t ht
  have hT : (stableTriple α).Admissible := stableTriple_admissible hα
  have hfun : charFun (P.map fun ω => DLoc.eval t (X ω)) =
      fun u => Complex.exp ((t : ℝ) * (stableTriple α).charExponent u) := by
    funext u
    exact charFun_eval hT hX t u
  rw [hfun]
  have hcont : Continuous (fun u : ℝ =>
      Complex.exp ((t : ℝ) * (stableTriple α).charExponent u)) := by
    have : (fun u : ℝ => Complex.exp ((t : ℝ) * (stableTriple α).charExponent u)) =
        charFun (P.map fun ω => DLoc.eval t (X ω)) := hfun.symm
    rw [this]
    exact continuous_charFun
  have hκ : 0 < stableCharConst α := stableCharConst_pos hα
  have hb : 0 < (t : ℝ) * stableCharConst α := mul_pos (by exact_mod_cast ht) hκ
  have hdom : Integrable (fun u : ℝ => Real.exp (-((t : ℝ) * stableCharConst α) * |u| ^ α)) :=
    integrable_exp_neg_mul_abs_rpow_aux (by linarith [hα.1]) hb
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with u
  calc
    ‖Complex.exp ((t : ℝ) * (stableTriple α).charExponent u)‖
        = Real.exp (((t : ℝ) * (stableTriple α).charExponent u).re) := Complex.norm_exp _
    _ = Real.exp ((t : ℝ) * ((stableTriple α).charExponent u).re) := by
          congr 1
          simp [Complex.mul_re]
    _ ≤ Real.exp (-((t : ℝ) * stableCharConst α) * |u| ^ α) := by
          apply Real.exp_le_exp.mpr
          have hre := stable_charExponent_re_le_aux hα u
          have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
          calc
            (t : ℝ) * ((stableTriple α).charExponent u).re
                ≤ (t : ℝ) * (-stableCharConst α * |u| ^ α) :=
                  mul_le_mul_of_nonneg_left hre ht0
            _ = -((t : ℝ) * stableCharConst α) * |u| ^ α := by ring

end LevyMaps
