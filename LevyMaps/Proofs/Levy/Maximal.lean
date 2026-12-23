module

public import LevyMaps.Proofs.Levy.CharFun
public import BGW.Probability.RealWalkMaximal
public import Mathlib.MeasureTheory.Measure.IntegralCharFun

/-! # A maximal inequality for the Lévy process -/

@[expose] public section

namespace LevyMaps

open Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal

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

private lemma maximal_ae_nonneg {T : LevyTriple} (hT : T.Admissible) :
    ∀ᵐ r ∂T.π, 0 ≤ r := by
  have hpos : ∀ᵐ r ∂T.π, 0 < r := by
    rw [ae_iff]
    have hset : {r : ℝ | ¬ 0 < r} = Set.Iic 0 := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, not_lt]
    rw [hset, hT.measure_Iic_zero]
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

private lemma maximal_corrected_exponent_nonneg {T : LevyTriple} (hT : T.Admissible)
    {x : ℝ} (hx : 0 < x) : 0 ≤ 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹ := by
  rw [LevyTriple.psi, add_comm, LaplaceExponent.positive_drift_correction]
  exact add_nonneg
    (add_nonneg (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hx.le))
      (mul_nonneg hT.beta_nonneg (sq_nonneg _)))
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

private lemma maximal_corrected_exponent_half_le {T : LevyTriple} (hT : T.Admissible)
    {x : ℝ} (hx : 0 < x) :
    2 * max T.d 0 * (x / 2)⁻¹ + T.psi (x / 2)⁻¹ ≤
      12 * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹) := by
  have hsupp := maximal_ae_nonneg hT
  have hint : Integrable LevyKernel.truncation T.π := by
    change Integrable (fun r : ℝ => min r (r ^ 2)) T.π
    exact hT.integrable_min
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
  have hg0 : 0 ≤ T.β * (x⁻¹) ^ 2 := mul_nonneg hT.beta_nonneg (sq_nonneg _)
  have hj0 : 0 ≤ LaplaceExponent.jumpPart T.π x⁻¹ := LaplaceExponent.jumpPart_nonneg _ _
  rw [LevyTriple.psi, add_comm (2 * max T.d 0 * (2 * x⁻¹)),
    add_comm (2 * max T.d 0 * x⁻¹), LaplaceExponent.positive_drift_correction,
    LaplaceExponent.positive_drift_correction]
  nlinarith

private lemma maximal_measureReal_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc} {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ {x u : ℝ}, 0 < x → |u| ≤ 2 * x⁻¹ →
      ‖T.charExponent u‖ ≤ C * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹))
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (s : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    (P.map fun ω => DLoc.eval s (X ω)).real {y | x / 2 < |y|} ≤
      48 * C * (s : ℝ) * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹) := by
  let H : ℝ := 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹
  let H2 : ℝ := 2 * max T.d 0 * (x / 2)⁻¹ + T.psi (x / 2)⁻¹
  have hH2 : 0 ≤ H2 := maximal_corrected_exponent_nonneg hT (half_pos hx)
  have hH : 0 ≤ H := maximal_corrected_exponent_nonneg hT hx
  have hhalf : H2 ≤ 12 * H := maximal_corrected_exponent_half_le hT hx
  have hpoint : ∀ u ∈ Set.uIoc (-2 * (x / 2)⁻¹) (2 * (x / 2)⁻¹),
      ‖1 - charFun (P.map fun ω => DLoc.eval s (X ω)) u‖ ≤ 2 * (s : ℝ) * (C * H2) := by
    intro u hu
    have hu' : |u| ≤ 2 * (x / 2)⁻¹ := by
      have hpos : 0 < 2 * (x / 2)⁻¹ := by positivity
      rw [Set.mem_uIoc] at hu
      rcases hu with hu | hu <;> rw [abs_le] <;> constructor <;> linarith [hu.1, hu.2]
    rw [charFun_eval hT hX]
    have hre : (((s : ℝ) : ℂ) * T.charExponent u).re ≤ 0 := by
      have hn := norm_charFun_le_one (μ := P.map fun ω => DLoc.eval s (X ω)) u
      rw [charFun_eval hT hX, Complex.norm_exp] at hn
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

private lemma maximal_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc} {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ {x u : ℝ}, 0 < x → |u| ≤ 2 * x⁻¹ →
      ‖T.charExponent u‖ ≤ C * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹))
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (δ : ℝ≥0) (n : ℕ) {x : ℝ}
    (hx : 0 < x)
    (hA : 48 * C * ((n • δ : ℝ≥0) : ℝ) * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹) < 1 / 2) :
    P.real {ω | ∃ k ≤ n, x < |DLoc.eval (k • δ) (X ω)|} ≤
      96 * C * ((n • δ : ℝ≥0) : ℝ) * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹) := by
  let H : ℝ := 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹
  have hH : 0 ≤ H := maximal_corrected_exponent_nonneg hT hx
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
    rw [BGW.Probability.RealWalk.charFun_sumLaw, charFun_eval hT hX]
    change charFun (P.map fun ω => DLoc.eval δ (X ω)) u ^ j = _
    rw [charFun_eval hT hX, ← Complex.exp_nat_mul]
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
            ≤ 48 * C * ((j • δ : ℝ≥0) : ℝ) * H := maximal_measureReal_tail hC0 hC hT hX _ hx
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
      exact maximal_measureReal_tail hC0 hC hT hX _ hx
    _ = 96 * C * ((n • δ : ℝ≥0) : ℝ) * H := by ring

private lemma maximal_exists_dyadic {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t) :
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

theorem exists_norm_charExponent_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : LevyTriple}, T.Admissible → ∀ {x u : ℝ}, 0 < x → |u| ≤ 2 * x⁻¹ →
      ‖T.charExponent u‖ ≤ C * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹) := by
  refine ⟨36, by norm_num, ?_⟩
  intro T hT x u hx hu
  let f : ℝ → ℂ := fun r => Complex.exp (Complex.I * u * r) - 1 - Complex.I * u * r
  have hsupp := maximal_ae_nonneg hT
  have hkint : Integrable (fun r => 36 * LevyKernel.kernel (x⁻¹ * r)) T.π := by
    apply Integrable.const_mul
    apply LevyKernel.integrable_kernel_mul (inv_nonneg.mpr hx.le) hsupp
    change Integrable (fun r : ℝ => min r (r ^ 2)) T.π
    exact hT.integrable_min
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
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, abs_of_nonneg hT.beta_nonneg]
    nlinarith [mul_nonneg hT.beta_nonneg (sub_nonneg.mpr hu_sq)]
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
  have hg0 : 0 ≤ T.β * (x⁻¹) ^ 2 := mul_nonneg hT.beta_nonneg (sq_nonneg _)
  have hj0 : 0 ≤ LaplaceExponent.jumpPart T.π x⁻¹ := LaplaceExponent.jumpPart_nonneg _ _
  linarith

theorem exists_measure_sup_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : LevyTriple} {X : Ω → DLoc}, T.Admissible → IsLevyProcess T X P →
      ∀ (t : ℝ≥0) {x : ℝ}, 0 < x →
        P {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} ≤
          ENNReal.ofReal (C * t * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_charExponent_le
  refine ⟨96 * C, mul_pos (by norm_num) hCpos, ?_⟩
  intro T X hT hX t x hx
  let H : ℝ := 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹
  let A : ℝ := 48 * C * (t : ℝ) * H
  have hH : 0 ≤ H := maximal_corrected_exponent_nonneg hT hx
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
      simpa only [htime] using maximal_grid hCpos.le (hC hT) hT hX (δ m) (2 ^ m) hx hAm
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
          obtain ⟨m, k, hk, hsq, hqc⟩ := maximal_exists_dyadic hsc hct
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

end LevyMaps
