module

public import LevyMaps.Proofs.Levy.CharFun
public import BGW.Probability.RealWalkMaximal
public import Mathlib.MeasureTheory.Measure.IntegralCharFun

/-!
# A maximal inequality under a quadratic bound on the characteristic exponent
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal

universe u

private lemma uniformMaximal_norm_one_sub_exp_le {z : ℂ} (hz : z.re ≤ 0) :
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

private lemma uniformMaximal_measureReal_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc} {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ v : ℝ, ‖T.charExponent v‖ ≤ C * (1 + v ^ 2))
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (s : ℝ≥0) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (P.map fun ω => DLoc.eval s (X ω)).real {y | x / 2 < |y|} ≤
      68 * C * (s : ℝ) / x ^ 2 := by
  have hpoint : ∀ u ∈ Set.uIoc (-2 * (x / 2)⁻¹) (2 * (x / 2)⁻¹),
      ‖1 - charFun (P.map fun ω => DLoc.eval s (X ω)) u‖ ≤
        34 * C * (s : ℝ) / x ^ 2 := by
    intro u hu
    have hu' : |u| ≤ 2 * (x / 2)⁻¹ := by
      have hpos : 0 < 2 * (x / 2)⁻¹ := by positivity
      rw [Set.mem_uIoc] at hu
      rcases hu with hu | hu <;> rw [abs_le] <;> constructor <;> linarith [hu.1, hu.2]
    have hu4 : |u| ≤ 4 * x⁻¹ := by
      have hinv : (x / 2)⁻¹ = 2 * x⁻¹ := by field_simp
      rw [hinv] at hu'
      linarith
    have hxinv : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).mpr hx1
    have hxinv_sq : 1 ≤ (x⁻¹) ^ 2 := by
      nlinarith [hxinv, inv_nonneg.mpr hx0.le]
    have hu_sq : u ^ 2 ≤ (4 * x⁻¹) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg u) hu4 2
      simpa [sq_abs] using h
    have hu2 : u ^ 2 ≤ 16 * (x⁻¹) ^ 2 := by
      calc
        u ^ 2 ≤ (4 * x⁻¹) ^ 2 := hu_sq
        _ = 16 * (x⁻¹) ^ 2 := by ring
    have h1u : 1 + u ^ 2 ≤ 17 / x ^ 2 := by
      have : 1 + u ^ 2 ≤ 17 * (x⁻¹) ^ 2 := by nlinarith
      simpa [div_eq_mul_inv, inv_pow] using this
    rw [charFun_eval hT hX]
    have hre : (((s : ℝ) : ℂ) * T.charExponent u).re ≤ 0 := by
      have hn := norm_charFun_le_one (μ := P.map fun ω => DLoc.eval s (X ω)) u
      rw [charFun_eval hT hX, Complex.norm_exp] at hn
      exact Real.exp_le_one_iff.mp hn
    calc
      ‖1 - Complex.exp ((s : ℝ) * T.charExponent u)‖
          ≤ 2 * ‖((s : ℝ) : ℂ) * T.charExponent u‖ :=
        uniformMaximal_norm_one_sub_exp_le hre
      _ = 2 * (s : ℝ) * ‖T.charExponent u‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.coe_nonneg]
        ring
      _ ≤ 2 * (s : ℝ) * (C * (1 + u ^ 2)) := by
        exact mul_le_mul_of_nonneg_left (hC u) (by positivity)
      _ ≤ 2 * (s : ℝ) * (C * (17 / x ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left h1u hC0
      _ = 34 * C * (s : ℝ) / x ^ 2 := by ring
  have hInt := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  have htail := measureReal_abs_gt_le_integral_charFun
    (μ := P.map fun ω => DLoc.eval s (X ω)) (half_pos hx0)
  have hlen : |2 * (x / 2)⁻¹ - -2 * (x / 2)⁻¹| = 8 * x⁻¹ := by
    rw [show 2 * (x / 2)⁻¹ - -2 * (x / 2)⁻¹ = 8 * x⁻¹ by field_simp; ring]
    exact abs_of_nonneg (by positivity)
  calc
    (P.map fun ω => DLoc.eval s (X ω)).real {y | x / 2 < |y|}
        ≤ 2⁻¹ * (x / 2) * ‖∫ u in (-2 * (x / 2)⁻¹)..(2 * (x / 2)⁻¹),
            1 - charFun (P.map fun ω => DLoc.eval s (X ω)) u‖ := htail
    _ ≤ 2⁻¹ * (x / 2) * ((34 * C * (s : ℝ) / x ^ 2) *
          |2 * (x / 2)⁻¹ - -2 * (x / 2)⁻¹|) :=
      mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = 68 * C * (s : ℝ) / x ^ 2 := by
      rw [hlen]
      have hxne : x ≠ 0 := ne_of_gt hx0
      field_simp [hxne]
      ring

private lemma uniformMaximal_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc} {C : ℝ}
    (hC0 : 0 ≤ C)
    (hC : ∀ v : ℝ, ‖T.charExponent v‖ ≤ C * (1 + v ^ 2))
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (δ : ℝ≥0) (n : ℕ) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hA : 68 * C * ((n • δ : ℝ≥0) : ℝ) / x ^ 2 < 1 / 2) :
    P.real {ω | ∃ k ≤ n, x < |DLoc.eval (k • δ) (X ω)|} ≤
      136 * C * ((n • δ : ℝ≥0) : ℝ) / x ^ 2 := by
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
            ≤ 68 * C * ((j • δ : ℝ≥0) : ℝ) / x ^ 2 :=
          uniformMaximal_measureReal_tail hC0 hC hT hX _ hx0 hx1
        _ ≤ 68 * C * ((n • δ : ℝ≥0) : ℝ) / x ^ 2 := by
          have htimeR : ((j • δ : ℝ≥0) : ℝ) ≤ ((n • δ : ℝ≥0) : ℝ) := by
            exact_mod_cast htime
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left htimeR (mul_nonneg (by norm_num) hC0))
            (sq_nonneg x)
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
    _ ≤ 2 * (68 * C * ((n • δ : ℝ≥0) : ℝ) / x ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (uniformMaximal_measureReal_tail hC0 hC hT hX _ hx0 hx1) (by norm_num)
    _ = 136 * C * ((n • δ : ℝ≥0) : ℝ) / x ^ 2 := by ring

private lemma uniformMaximal_exists_dyadic {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t) :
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

/-- If the characteristic exponent is at most `C (1 + u²)`, then
`P(sup_{s ≤ t} |X_s| > h) ≤ K t / h²` for `0 < h ≤ 1`, where `K` depends only on `C`. -/
theorem exists_measure_sup_le_of_charExponent_le (C : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {T : LevyTriple} {X : Ω → DLoc}, T.Admissible → IsLevyProcess T X P →
      (∀ v : ℝ, ‖T.charExponent v‖ ≤ C * (1 + v ^ 2)) → ∀ (t : ℝ≥0) {h : ℝ}, 0 < h → h ≤ 1 →
        P {ω | ∃ s ≤ t, h < |DLoc.eval s (X ω)|} ≤ ENNReal.ofReal (K * t / h ^ 2) := by
  refine ⟨max 1 (136 * C), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro Ω _ P _ T X hT hX hC t h hh0 hh1
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    simpa using le_trans (norm_nonneg _) h0
  let A : ℝ := 68 * C * (t : ℝ) / h ^ 2
  by_cases hA : A < 1 / 2
  · let δ : ℕ → ℝ≥0 := fun m => t / (2 ^ m : ℝ≥0)
    let E : ℕ → Set Ω := fun m =>
      {ω | ∃ k ≤ 2 ^ m, h < |DLoc.eval (k • δ m) (X ω)|}
    have htime (m : ℕ) : (2 ^ m) • δ m = t := by
      simp only [δ, nsmul_eq_mul]
      field_simp
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      ring
    have hgrid (m : ℕ) : P.real (E m) ≤ 136 * C * (t : ℝ) / h ^ 2 := by
      have hAm : 68 * C * (((2 ^ m) • δ m : ℝ≥0) : ℝ) / h ^ 2 < 1 / 2 := by
        rw [htime]
        exact hA
      simpa only [htime] using
        uniformMaximal_grid hC0 hC hT hX (δ m) (2 ^ m) hh0 hh1 hAm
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
    have hUnion : (⋃ m, E m) = {ω | ∃ s ≤ t, h < |DLoc.eval s (X ω)|} := by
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
          have hcont : ∀ᶠ q in nhdsWithin s (Set.Ioi s), h < |DLoc.eval q (X ω)| := by
            have hc := (X ω).2.isRightContinuous s
            have hn := hc.norm.eventually
              (isOpen_Ioi.mem_nhds (show h < ‖DLoc.eval s (X ω)‖ by simpa using hxs))
            simpa only [DLoc.eval, Real.norm_eq_abs] using hn
          obtain ⟨b, hsb, hb⟩ := (nhdsGT_basis s).mem_iff.mp hcont
          let c : ℝ≥0 := min b t
          have hsc : s < c := lt_min hsb hstlt
          have hct : c ≤ t := min_le_right _ _
          obtain ⟨m, k, hk, hsq, hqc⟩ := uniformMaximal_exists_dyadic hsc hct
          apply Set.mem_iUnion.mpr
          refine ⟨m, k, hk, ?_⟩
          have hqb : k • δ m < b := hqc.trans_le (min_le_left _ _)
          rcases hsq.eq_or_lt with heq | hsq'
          · rwa [← heq]
          · exact hb ⟨hsq', hqb⟩
    have htend := tendsto_measure_iUnion_atTop (μ := P) hmono
    have htendReal := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ m, E m))).comp htend
    change Filter.Tendsto (fun m => P.real (E m)) Filter.atTop
      (nhds (P.real (⋃ m, E m))) at htendReal
    have hreal : P.real {ω | ∃ s ≤ t, h < |DLoc.eval s (X ω)|} ≤
        136 * C * (t : ℝ) / h ^ 2 := by
      rw [← hUnion]
      exact le_of_tendsto htendReal (Filter.Eventually.of_forall hgrid)
    have hrealK : P.real {ω | ∃ s ≤ t, h < |DLoc.eval s (X ω)|} ≤
        max 1 (136 * C) * (t : ℝ) / h ^ 2 := by
      refine hreal.trans ?_
      apply div_le_div_of_nonneg_right ?_ (sq_nonneg h)
      exact mul_le_mul_of_nonneg_right (le_max_right 1 (136 * C)) t.coe_nonneg
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | ∃ s ≤ t, h < |DLoc.eval s (X ω)|})]
    exact ENNReal.ofReal_le_ofReal hrealK
  · have hA' : 1 / 2 ≤ A := le_of_not_gt hA
    have hA2 : 1 ≤ 136 * C * (t : ℝ) / h ^ 2 := by
      have hdouble : 136 * C * (t : ℝ) / h ^ 2 = 2 * A := by
        dsimp [A]
        ring
      linarith
    have hK : 136 * C ≤ max 1 (136 * C) := le_max_right _ _
    have hsq : 0 < h ^ 2 := sq_pos_of_ne_zero hh0.ne'
    have hnum : h ^ 2 ≤ max 1 (136 * C) * (t : ℝ) := by
      have h1 : h ^ 2 ≤ 136 * C * (t : ℝ) := by
        have := (le_div_iff₀ hsq).mp hA2
        simpa using this
      exact h1.trans (mul_le_mul_of_nonneg_right hK t.coe_nonneg)
    have htarget : 1 ≤ max 1 (136 * C) * (t : ℝ) / h ^ 2 := by
      rw [le_div_iff₀ hsq]
      simpa using hnum
    calc
      P {ω | ∃ s ≤ t, h < |DLoc.eval s (X ω)|} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (max 1 (136 * C) * (t : ℝ) / h ^ 2) :=
        ENNReal.ofReal_le_ofReal htarget

end LevyMaps
