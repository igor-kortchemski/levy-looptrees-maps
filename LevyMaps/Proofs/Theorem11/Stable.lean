module

public import LevyMaps.Statements.Definitions
public import BGW.StableTrees.StableLevyMeasure

/-!
# Proof of the stable example
-/

@[expose] public section

namespace LevyMaps

private lemma stableTriple_pi_eq {α : ℝ} (hα : 1 < α ∧ α < 2) :
    (stableTriple α).π = BGW.StableTrees.stableLevyMeasure α := by
  dsimp only [stableTriple]
  unfold BGW.StableTrees.stableLevyMeasure
  rw [BGW.Probability.Stable.levyConst_eq hα.1 hα.2]
  congr 1
  funext r
  congr 1
  ring_nf

private lemma integrable_min_stableLevyMeasure {α : ℝ} (hα : 1 < α ∧ α < 2) :
    MeasureTheory.Integrable (fun r : ℝ => min r (r ^ 2))
      (BGW.StableTrees.stableLevyMeasure α) := by
  let c := BGW.Probability.Stable.levyConst α
  have hc : 0 < c := BGW.Probability.Stable.levyConst_pos hα.1 hα.2
  have hlocal : MeasureTheory.IntegrableOn
      (fun x => min x (x ^ 2) * (c * x ^ (-1 - α))) (Set.Ioc 0 1) := by
    have hp : MeasureTheory.IntegrableOn (fun x : ℝ => c * x ^ (1 - α)) (Set.Ioc 0 1) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).2
        (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by linarith : (-1 : ℝ) < 1 - α)).const_mul _)
    apply hp.congr_fun
    · intro x hx
      have hx0 : 0 < x := hx.1
      have hx2 : x ^ 2 ≤ x := by
        nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx.2)]
      change c * x ^ (1 - α) = min x (x ^ 2) * (c * x ^ (-1 - α))
      rw [min_eq_right hx2]
      calc
        c * x ^ (1 - α) = c * x ^ (2 + (-1 - α)) := by ring_nf
        _ = c * (x ^ (2 : ℝ) * x ^ (-1 - α)) := by rw [Real.rpow_add hx0]
        _ = x ^ 2 * (c * x ^ (-1 - α)) := by rw [Real.rpow_two]; ring
    · exact measurableSet_Ioc
  have htail : MeasureTheory.IntegrableOn
      (fun x => min x (x ^ 2) * (c * x ^ (-1 - α))) (Set.Ioi 1) := by
    have hp : MeasureTheory.IntegrableOn (fun x : ℝ => c * x ^ (-α)) (Set.Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith [hα.1]) zero_lt_one).const_mul _
    apply hp.congr_fun
    · intro x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      have hx2 : x ≤ x ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr hx) hx0]
      change c * x ^ (-α) = min x (x ^ 2) * (c * x ^ (-1 - α))
      rw [min_eq_left hx2]
      calc
        c * x ^ (-α) = c * x ^ (1 + (-1 - α)) := by ring_nf
        _ = c * (x ^ (1 : ℝ) * x ^ (-1 - α)) := by rw [Real.rpow_add hx0]
        _ = x * (c * x ^ (-1 - α)) := by rw [Real.rpow_one]; ring
    · exact measurableSet_Ioi
  have hweighted : MeasureTheory.IntegrableOn
      (fun x => min x (x ^ 2) * (c * x ^ (-1 - α))) (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      MeasureTheory.integrableOn_union]
    exact ⟨hlocal, htail⟩
  rw [BGW.StableTrees.stableLevyMeasure,
    MeasureTheory.integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (MeasureTheory.ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply hweighted.congr_fun
  · intro x hx
    change min x (x ^ 2) * (c * x ^ (-1 - α)) =
      (ENNReal.ofReal (c * x ^ (-1 - α))).toReal • min x (x ^ 2)
    rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg hx.le _))]
    simp only [smul_eq_mul]
    exact mul_comm _ _
  · exact measurableSet_Ioi

private lemma infinite_variation_stableLevyMeasure {α : ℝ} (hα : 1 < α ∧ α < 2) :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r ∂(BGW.StableTrees.stableLevyMeasure α) = ⊤ := by
  let c := BGW.Probability.Stable.levyConst α
  have hc : 0 < c := BGW.Probability.Stable.levyConst_pos hα.1 hα.2
  rw [BGW.StableTrees.stableLevyMeasure,
    MeasureTheory.setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) (by fun_prop)
      measurableSet_Ioo,
    MeasureTheory.Measure.restrict_restrict_of_subset Set.Ioo_subset_Ioi_self]
  have heq : (fun x : ℝ =>
      ENNReal.ofReal (c * x ^ (-1 - α)) * ENNReal.ofReal x) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo 0 1)]
      fun x => ENNReal.ofReal (c * x ^ (-α)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
    rw [← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.rpow_nonneg hx.1.le _))]
    congr 1
    calc
      c * x ^ (-1 - α) * x = c * (x ^ (-1 - α) * x ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = c * x ^ ((-1 - α) + 1) := by rw [Real.rpow_add hx.1]
      _ = c * x ^ (-α) := by ring_nf
  change (∫⁻ x in Set.Ioo (0 : ℝ) 1,
    ENNReal.ofReal (c * x ^ (-1 - α)) * ENNReal.ofReal x) = ⊤
  rw [MeasureTheory.lintegral_congr_ae heq]
  by_contra htop
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => c * x ^ (-α)) (Set.Ioo 0 1) :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg hc.le (Real.rpow_nonneg hx.1.le _))).mp htop
  have hp : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-α)) (Set.Ioo 0 1) := by
    have h := hint.const_mul c⁻¹
    have heq' : (fun x : ℝ => c⁻¹ * (c * x ^ (-α))) = fun x => x ^ (-α) := by
      funext x
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    rw [heq'] at h
    exact h
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (zero_lt_one)).mp hp
  linarith

theorem stableTriple_admissible {α : ℝ} (hα : 1 < α ∧ α < 2) : (stableTriple α).Admissible := by
  refine ⟨?_, ?_, ?_, Or.inr ?_⟩
  · exact le_rfl
  · rw [stableTriple_pi_eq hα]
    exact BGW.StableTrees.stableLevyMeasure_Iic_zero α
  · rw [stableTriple_pi_eq hα]
    exact integrable_min_stableLevyMeasure hα
  · rw [stableTriple_pi_eq hα]
    exact infinite_variation_stableLevyMeasure hα

theorem stableTriple_psi {α : ℝ} (hα : 1 < α ∧ α < 2) {l : ℝ} (hl : 0 ≤ l) :
    (stableTriple α).psi l = l ^ α := by
  rcases hl.eq_or_lt with rfl | hl
  · simp [LevyTriple.psi, LaplaceExponent.tripletExponent,
      Real.zero_rpow (by linarith : α ≠ 0)]
  have hk := BGW.Analysis.StableKernel.integral_powKernel hα.1 hα.2 hl.le
  let c := BGW.Probability.Stable.levyConst α
  have hc : 0 < c := BGW.Probability.Stable.levyConst_pos hα.1 hα.2
  have hGamma : c * Real.Gamma (-α) = 1 := by
    exact inv_mul_cancel₀ (BGW.Analysis.StableKernel.Gamma_neg_pos hα.1 hα.2).ne'
  change -(0 : ℝ) * l + (0 : ℝ) * l ^ 2 +
    LaplaceExponent.jumpPart (stableTriple α).π l = l ^ α
  simp only [neg_zero, zero_mul, zero_add]
  rw [stableTriple_pi_eq hα]
  unfold LaplaceExponent.jumpPart BGW.StableTrees.stableLevyMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (MeasureTheory.ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  calc
    (∫ x, (ENNReal.ofReal (c * x ^ (-1 - α))).toReal • LevyKernel.kernel (l * x)
        ∂MeasureTheory.volume.restrict (Set.Ioi 0)) =
        ∫ x in Set.Ioi (0 : ℝ), c *
          ((Real.exp (-(l * x)) - 1 + l * x) * x ^ (-1 - α)) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg hx.le _))]
      simp only [smul_eq_mul, LevyKernel.kernel]
      ring
    _ = c * ∫ x in Set.Ioi (0 : ℝ),
          (Real.exp (-(l * x)) - 1 + l * x) * x ^ (-1 - α) := by
      rw [MeasureTheory.integral_const_mul]
    _ = c * (Real.Gamma (-α) * l ^ α) := by rw [hk.2]
    _ = l ^ α := by rw [← mul_assoc, hGamma, one_mul]

end LevyMaps
