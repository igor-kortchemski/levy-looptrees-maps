module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence in law under a change of measure
-/

@[expose] public section

namespace LevyMaps

open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

private def trunc (R y : ℝ) : ℝ :=
  max 0 (min 1 (R + 1 - |y|))

private lemma continuous_trunc (R : ℝ) : Continuous (trunc R) := by
  unfold trunc
  fun_prop

private lemma trunc_nonneg (R y : ℝ) : 0 ≤ trunc R y := le_max_left _ _

private lemma trunc_le_one (R y : ℝ) : trunc R y ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma trunc_eq_one (R y : ℝ) (hy : |y| ≤ R) : trunc R y = 1 := by
  have h1 : 1 ≤ R + 1 - |y| := by linarith
  unfold trunc
  rw [min_eq_left h1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

private lemma trunc_eq_zero (R y : ℝ) (hy : R + 1 ≤ |y|) : trunc R y = 0 := by
  have h0 : R + 1 - |y| ≤ 0 := by linarith
  have h1 : min (1 : ℝ) (R + 1 - |y|) ≤ 0 := (min_le_right _ _).trans h0
  exact max_eq_left h1

private lemma tendsto_trunc_nat (y : ℝ) :
    Tendsto (fun n : ℕ => trunc (n : ℝ) y) atTop (𝓝 1) := by
  have hev : ∀ᶠ n : ℕ in atTop, trunc (n : ℝ) y = 1 := by
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil |y|, fun n hn => ?_⟩
    apply trunc_eq_one
    exact (Nat.le_ceil |y|).trans (by exact_mod_cast hn)
  exact Tendsto.congr' (hev.mono fun _ hn => hn.symm) tendsto_const_nhds

private lemma exists_boundedContinuous_mul_trunc {w' : ℝ → ℝ} (hw' : Continuous w') (R : ℝ) :
    ∃ K : ℝ →ᵇ ℝ, ∀ y, K y = w' y * trunc R y := by
  have hcont : Continuous (fun y : ℝ => w' y * trunc R y) := hw'.mul (continuous_trunc R)
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-(R + 1)) (R + 1))).exists_bound_of_continuousOn
      hcont.continuousOn
  let C := max B 0
  have hC : ∀ y : ℝ, |w' y * trunc R y| ≤ C := by
    intro y
    by_cases hy : y ∈ Set.Icc (-(R + 1)) (R + 1)
    · have h := hB y hy
      have h1 : |w' y * trunc R y| ≤ B := by simpa [Real.norm_eq_abs] using h
      exact h1.trans (le_max_left _ _)
    · have hyabs : R + 1 ≤ |y| := by
        have hnot : ¬ |y| ≤ R + 1 := by
          intro hle
          exact hy (Set.mem_Icc.mpr (abs_le.mp hle))
        exact le_of_lt (not_le.mp hnot)
      rw [trunc_eq_zero R y hyabs, mul_zero, abs_zero]
      exact le_max_right _ _
  refine ⟨BoundedContinuousFunction.mkOfBound
    { toFun := fun y : ℝ => w' y * trunc R y
      continuous_toFun := hcont }
    (2 * C) ?_, fun _ => rfl⟩
  intro y₁ y₂
  change dist (w' y₁ * trunc R y₁) (w' y₂ * trunc R y₂) ≤ 2 * C
  rw [Real.dist_eq]
  calc |w' y₁ * trunc R y₁ - w' y₂ * trunc R y₂|
      ≤ |w' y₁ * trunc R y₁| + |w' y₂ * trunc R y₂| := abs_sub _ _
    _ ≤ C + C := add_le_add (hC y₁) (hC y₂)
    _ = 2 * C := by ring

private lemma integrable_mul_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {C : ℝ} (hf : Integrable f μ)
    (hg_meas : AEStronglyMeasurable g μ) (hg_bound : ∀ ω, |g ω| ≤ C) :
    Integrable (fun ω => f ω * g ω) μ := by
  have h := hf.bdd_mul hg_meas
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hg_bound ω)
  exact h.congr (Eventually.of_forall fun ω => by ring)

private lemma abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ} {M : ℝ} (hb_nonneg : ∀ ω, 0 ≤ b ω)
    (hbound : ∀ ω, |a ω| ≤ M) (hb_int : Integrable b μ) :
    |∫ ω, a ω * b ω ∂μ| ≤ M * ∫ ω, b ω ∂μ := by
  calc
    |∫ ω, a ω * b ω ∂μ| = ‖∫ ω, a ω * b ω ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖a ω * b ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, M * b ω ∂μ := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun _ => norm_nonneg _
        · exact hb_int.const_mul M
        · exact Eventually.of_forall fun ω => by
            change ‖a ω * b ω‖ ≤ M * b ω
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nonneg ω)]
            exact mul_le_mul_of_nonneg_right (hbound ω) (hb_nonneg ω)
    _ = M * ∫ ω, b ω ∂μ := integral_const_mul M b

private lemma abs_integral_weighted_complement_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (F : Ω → X) (u chi : Ω → ℝ) (H : X →ᵇ ℝ)
    (hu : Integrable u μ) (hu_nonneg : ∀ ω, 0 ≤ u ω)
    (hchi0 : ∀ ω, 0 ≤ chi ω) (hchi1 : ∀ ω, chi ω ≤ 1)
    (hchi_meas : AEStronglyMeasurable chi μ)
    (hH_bound : ∀ ω, |H (F ω)| ≤ ‖H‖) :
    |∫ ω, H (F ω) * u ω * (1 - chi ω) ∂μ|
      ≤ ‖H‖ * (∫ ω, u ω ∂μ - ∫ ω, u ω * chi ω ∂μ) := by
  let b : Ω → ℝ := fun ω => u ω * (1 - chi ω)
  have hb_nonneg : ∀ ω, 0 ≤ b ω :=
    fun ω => mul_nonneg (hu_nonneg ω) (sub_nonneg.mpr (hchi1 ω))
  have h1minus_meas : AEStronglyMeasurable (fun ω => 1 - chi ω) μ :=
    aestronglyMeasurable_const.sub hchi_meas
  have h1minus_bound : ∀ ω, |1 - chi ω| ≤ 1 := by
    intro ω
    rw [abs_le]
    constructor <;> linarith [hchi0 ω, hchi1 ω]
  have hb_int : Integrable b μ := integrable_mul_bdd hu h1minus_meas h1minus_bound
  have hchi_bound : ∀ ω, |chi ω| ≤ 1 := by
    intro ω
    rw [abs_le]
    constructor <;> linarith [hchi0 ω, hchi1 ω]
  have huchi_int : Integrable (fun ω => u ω * chi ω) μ :=
    integrable_mul_bdd hu hchi_meas hchi_bound
  have hb_eq : ∫ ω, b ω ∂μ = ∫ ω, u ω ∂μ - ∫ ω, u ω * chi ω ∂μ := by
    calc
      ∫ ω, b ω ∂μ = ∫ ω, (u ω - u ω * chi ω) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun ω => by simp [b]; ring
      _ = ∫ ω, u ω ∂μ - ∫ ω, u ω * chi ω ∂μ := integral_sub hu huchi_int
  have hbound_int :
      |∫ ω, H (F ω) * b ω ∂μ| ≤ ‖H‖ * ∫ ω, b ω ∂μ :=
    abs_integral_mul_le hb_nonneg hH_bound hb_int
  calc
    |∫ ω, H (F ω) * u ω * (1 - chi ω) ∂μ|
        = |∫ ω, H (F ω) * b ω ∂μ| := by
            congr 1
            apply integral_congr_ae
            exact Eventually.of_forall fun ω => by simp [b]; ring
    _ ≤ ‖H‖ * ∫ ω, b ω ∂μ := hbound_int
    _ = ‖H‖ * (∫ ω, u ω ∂μ - ∫ ω, u ω * chi ω ∂μ) := by rw [hb_eq]

private lemma integral_weighted_split
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (F : Ω → X) (u chi : Ω → ℝ) (H : X →ᵇ ℝ)
    (hu : Integrable u μ)
    (hchi0 : ∀ ω, 0 ≤ chi ω) (hchi1 : ∀ ω, chi ω ≤ 1)
    (hchi_meas : AEStronglyMeasurable chi μ)
    (hH_meas : AEStronglyMeasurable (fun ω => H (F ω)) μ) :
    ∫ ω, H (F ω) * u ω ∂μ =
      ∫ ω, H (F ω) * u ω * chi ω ∂μ +
      ∫ ω, H (F ω) * u ω * (1 - chi ω) ∂μ := by
  have hchi_bound : ∀ ω, |chi ω| ≤ 1 := by
    intro ω
    rw [abs_le]
    constructor <;> linarith [hchi0 ω, hchi1 ω]
  have h1minus_bound : ∀ ω, |1 - chi ω| ≤ 1 := by
    intro ω
    rw [abs_le]
    constructor <;> linarith [hchi0 ω, hchi1 ω]
  have h1minus_meas : AEStronglyMeasurable (fun ω => 1 - chi ω) μ :=
    aestronglyMeasurable_const.sub hchi_meas
  have hHchi_meas : AEStronglyMeasurable (fun ω => H (F ω) * chi ω) μ :=
    hH_meas.mul hchi_meas
  have hH1_meas : AEStronglyMeasurable (fun ω => H (F ω) * (1 - chi ω)) μ :=
    hH_meas.mul h1minus_meas
  have hH_bound : ∀ ω, |H (F ω)| ≤ ‖H‖ := fun ω => by
    simpa [Real.norm_eq_abs] using (H.norm_coe_le_norm (F ω))
  have hHchi_bound : ∀ ω, |H (F ω) * chi ω| ≤ ‖H‖ := by
    intro ω
    rw [abs_mul]
    exact (mul_le_mul (hH_bound ω) (hchi_bound ω) (abs_nonneg _) (norm_nonneg H)).trans_eq
      (mul_one ‖H‖)
  have hH1_bound : ∀ ω, |H (F ω) * (1 - chi ω)| ≤ ‖H‖ := by
    intro ω
    rw [abs_mul]
    exact (mul_le_mul (hH_bound ω) (h1minus_bound ω) (abs_nonneg _) (norm_nonneg H)).trans_eq
      (mul_one ‖H‖)
  have h1 : Integrable (fun ω => H (F ω) * u ω * chi ω) μ := by
    have h := integrable_mul_bdd hu hHchi_meas hHchi_bound
    exact h.congr (Eventually.of_forall fun ω => by ring)
  have h2 : Integrable (fun ω => H (F ω) * u ω * (1 - chi ω)) μ := by
    have h := integrable_mul_bdd hu hH1_meas hH1_bound
    exact h.congr (Eventually.of_forall fun ω => by ring)
  rw [← integral_add h1 h2]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by ring

private lemma with_metrizable_second_countable {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
    {P : Prop} (h : P) : P := h

variable {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- If `(F n, Y n)` converges in law to `(F', Y')`, and if the continuous weights `w n` have mean one and
converge locally uniformly to a weight `w'` of mean one, then the law of `F n` with density `w n (Y n)`
converges weakly to that of `F'` with density `w' (Y')`. -/
theorem tendsto_integral_mul_weight {F : ∀ n, Ω n → E} {Y : ∀ n, Ω n → ℝ} {F' : Ω' → E} {Y' : Ω' → ℝ}
    (h : TendstoInDistribution (fun n ω => (F n ω, Y n ω)) atTop (fun ω => (F' ω, Y' ω)) μ μ')
    {w : ℕ → ℝ → ℝ} {w' : ℝ → ℝ} (hw : ∀ n, Continuous (w n)) (hw0 : ∀ n y, 0 ≤ w n y)
    (hloc : TendstoLocallyUniformly w w' atTop)
    (hone : ∀ n, ∫ ω, w n (Y n ω) ∂μ n = 1) (hone' : ∫ ω, w' (Y' ω) ∂μ' = 1) (H : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, H (F n ω) * w n (Y n ω) ∂μ n) atTop (𝓝 (∫ ω, H (F' ω) * w' (Y' ω) ∂μ')) := by
  have hw' : Continuous w' := hloc.continuous (Frequently.of_forall hw)
  have hw'_nonneg : ∀ y, 0 ≤ w' y := by
    intro y
    have hpt : Tendsto (fun n => w n y) atTop (𝓝 (w' y)) :=
      (tendstoLocallyUniformlyOn_univ.mpr hloc).tendsto_at (Set.mem_univ y)
    exact ge_of_tendsto hpt (Eventually.of_forall fun n => hw0 n y)
  have hF' : AEMeasurable F' μ' := h.aemeasurable_limit.fst
  have hY' : AEMeasurable Y' μ' := h.aemeasurable_limit.snd
  have hint_w : ∀ n, Integrable (fun ω => w n (Y n ω)) (μ n) := fun n =>
    Integrable.of_integral_ne_zero (by rw [hone n]; norm_num)
  have hint_w' : Integrable (fun ω => w' (Y' ω)) μ' :=
    Integrable.of_integral_ne_zero (by rw [hone']; norm_num)
  have hdist : ∀ g : E × ℝ →ᵇ ℝ,
      Tendsto (fun n => ∫ ω, g (F n ω, Y n ω) ∂μ n) atTop
        (𝓝 (∫ ω, g (F' ω, Y' ω) ∂μ')) := by
    intro g
    have hg := (tendstoInDistribution_iff_forall_integral_rclike_tendsto (E := E × ℝ) ℝ
      h.forall_aemeasurable h.aemeasurable_limit).mp h g
    simpa [Function.comp_def] using hg
  have htrunc_test : ∀ (G : E →ᵇ ℝ) (R : ℝ),
      Tendsto (fun n => ∫ ω, G (F n ω) * w' (Y n ω) * trunc R (Y n ω) ∂μ n) atTop
        (𝓝 (∫ ω, G (F' ω) * w' (Y' ω) * trunc R (Y' ω) ∂μ')) := by
    intro G R
    obtain ⟨K, hK⟩ := exists_boundedContinuous_mul_trunc hw' R
    let g : E × ℝ →ᵇ ℝ :=
      (G.compContinuous ContinuousMap.fst) * (K.compContinuous ContinuousMap.snd)
    have hg := hdist g
    have h1 : (fun n => ∫ ω, g (F n ω, Y n ω) ∂μ n) =
        (fun n => ∫ ω, G (F n ω) * w' (Y n ω) * trunc R (Y n ω) ∂μ n) := by
      funext n
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by simp [g, hK]; ring
    have h2 : (∫ ω, g (F' ω, Y' ω) ∂μ') =
        ∫ ω, G (F' ω) * w' (Y' ω) * trunc R (Y' ω) ∂μ' := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by simp [g, hK]; ring
    rw [h1, h2] at hg
    exact hg
  have htrunc_all : ∀ (G : E →ᵇ ℝ) (R : ℝ),
      Tendsto (fun n => ∫ ω, G (F n ω) * w n (Y n ω) * trunc R (Y n ω) ∂μ n) atTop
        (𝓝 (∫ ω, G (F' ω) * w' (Y' ω) * trunc R (Y' ω) ∂μ')) := by
    intro G R
    have htest := htrunc_test G R
    obtain ⟨K, hK⟩ := exists_boundedContinuous_mul_trunc hw' R
    have hlocK : TendstoUniformlyOn w w' atTop (Set.Icc (-(R + 1)) (R + 1)) :=
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hloc) _ isCompact_Icc
    rw [Metric.tendsto_atTop]
    intro ε hε
    let η : ℝ := ε / (2 * (‖G‖ + 1))
    have hη : 0 < η := by
      have hden : 0 < 2 * (‖G‖ + 1) := by positivity
      exact div_pos hε hden
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hlocK) η hη)
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp htest (ε / 2) (by linarith)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
    have hF_n : AEMeasurable (F n) (μ n) := (h.forall_aemeasurable n).fst
    have hY_n : AEMeasurable (Y n) (μ n) := (h.forall_aemeasurable n).snd
    have hG_meas : AEStronglyMeasurable (fun ω => G (F n ω)) (μ n) :=
      (G.continuous.measurable.comp_aemeasurable hF_n).aestronglyMeasurable
    have hwn_meas : AEStronglyMeasurable (fun ω => w n (Y n ω)) (μ n) :=
      ((hw n).measurable.comp_aemeasurable hY_n).aestronglyMeasurable
    have hwp_meas : AEStronglyMeasurable (fun ω => w' (Y n ω)) (μ n) :=
      (hw'.measurable.comp_aemeasurable hY_n).aestronglyMeasurable
    have hchi_meas : AEStronglyMeasurable (fun ω => trunc R (Y n ω)) (μ n) :=
      ((continuous_trunc R).measurable.comp_aemeasurable hY_n).aestronglyMeasurable
    have hG_bound : ∀ ω, |G (F n ω)| ≤ ‖G‖ := fun ω => by
      simpa [Real.norm_eq_abs] using (G.norm_coe_le_norm (F n ω))
    have hchi0 : ∀ ω, 0 ≤ trunc R (Y n ω) := fun ω => trunc_nonneg R _
    have hchi1 : ∀ ω, trunc R (Y n ω) ≤ 1 := fun ω => trunc_le_one R _
    have hIntA : Integrable (fun ω => G (F n ω) * w n (Y n ω) * trunc R (Y n ω)) (μ n) := by
      have hmult_meas : AEStronglyMeasurable (fun ω => G (F n ω) * trunc R (Y n ω)) (μ n) :=
        hG_meas.mul hchi_meas
      have hmult_bound : ∀ ω, |G (F n ω) * trunc R (Y n ω)| ≤ ‖G‖ := by
        intro ω
        rw [abs_mul, abs_of_nonneg (hchi0 ω)]
        exact (mul_le_mul (hG_bound ω) (hchi1 ω) (hchi0 ω) (norm_nonneg G)).trans_eq
          (mul_one ‖G‖)
      have h := integrable_mul_bdd (hint_w n) hmult_meas hmult_bound
      exact h.congr (Eventually.of_forall fun ω => by ring)
    have hIntB : Integrable (fun ω => G (F n ω) * w' (Y n ω) * trunc R (Y n ω)) (μ n) := by
      have hmeas : AEStronglyMeasurable
          (fun ω => G (F n ω) * w' (Y n ω) * trunc R (Y n ω)) (μ n) :=
        (hG_meas.mul hwp_meas).mul hchi_meas
      have hbound : ∀ ω, |G (F n ω) * w' (Y n ω) * trunc R (Y n ω)| ≤ ‖G‖ * ‖K‖ := by
        intro ω
        have hKw : |w' (Y n ω)| * |trunc R (Y n ω)| ≤ ‖K‖ := by
          have hKval : |w' (Y n ω) * trunc R (Y n ω)| ≤ ‖K‖ := by
            rw [← hK (Y n ω)]
            simpa [Real.norm_eq_abs] using (K.norm_coe_le_norm (Y n ω))
          simpa [abs_mul] using hKval
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul (hG_bound ω) hKw (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg G)
      exact Integrable.of_bound hmeas (‖G‖ * ‖K‖) (Eventually.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using hbound ω)
    have hsub :
        (∫ ω, G (F n ω) * w n (Y n ω) * trunc R (Y n ω) ∂μ n) -
        (∫ ω, G (F n ω) * w' (Y n ω) * trunc R (Y n ω) ∂μ n)
        = ∫ ω, G (F n ω) * (w n (Y n ω) - w' (Y n ω)) * trunc R (Y n ω) ∂μ n := by
      rw [← integral_sub hIntA hIntB]
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by ring
    have hpoint : ∀ ω, |G (F n ω) * (w n (Y n ω) - w' (Y n ω)) * trunc R (Y n ω)| ≤ ε / 2 := by
      intro ω
      have hdiffchi : |w n (Y n ω) - w' (Y n ω)| * trunc R (Y n ω) ≤ η := by
        set y := Y n ω
        by_cases hy : y ∈ Set.Icc (-(R + 1)) (R + 1)
        · have hdist_y := hN1 n hn1 y hy
          have hdw : |w n y - w' y| < η := by
            simpa [Real.dist_eq, abs_sub_comm] using hdist_y
          calc |w n y - w' y| * trunc R y ≤ |w n y - w' y| * 1 :=
                mul_le_mul_of_nonneg_left (trunc_le_one R y) (abs_nonneg _)
            _ = |w n y - w' y| := mul_one _
            _ ≤ η := le_of_lt hdw
        · have hyabs : R + 1 ≤ |y| := by
            have hnot : ¬ |y| ≤ R + 1 := by
              intro hle
              exact hy (Set.mem_Icc.mpr (abs_le.mp hle))
            exact le_of_lt (not_le.mp hnot)
          rw [trunc_eq_zero R y hyabs, mul_zero]
          exact hη.le
      calc |G (F n ω) * (w n (Y n ω) - w' (Y n ω)) * trunc R (Y n ω)|
          = |G (F n ω)| * (|w n (Y n ω) - w' (Y n ω)| * trunc R (Y n ω)) := by
              rw [abs_mul, abs_mul, mul_assoc, abs_of_nonneg (hchi0 ω)]
        _ ≤ ‖G‖ * η :=
            mul_le_mul (hG_bound ω) hdiffchi
              (mul_nonneg (abs_nonneg _) (hchi0 ω)) (norm_nonneg G)
        _ ≤ ε / 2 := by
            have hM : ‖G‖ ≤ ‖G‖ + 1 := by linarith
            calc ‖G‖ * η ≤ (‖G‖ + 1) * η := mul_le_mul_of_nonneg_right hM hη.le
              _ = ε / 2 := by
                  dsimp [η]
                  have hden : 2 * (‖G‖ + 1) ≠ 0 := by positivity
                  field_simp [hden]
    have hAB_le :
        dist (∫ ω, G (F n ω) * w n (Y n ω) * trunc R (Y n ω) ∂μ n)
          (∫ ω, G (F n ω) * w' (Y n ω) * trunc R (Y n ω) ∂μ n) ≤ ε / 2 := by
      rw [Real.dist_eq]
      have hle : |(∫ ω, G (F n ω) * w n (Y n ω) * trunc R (Y n ω) ∂μ n) -
          (∫ ω, G (F n ω) * w' (Y n ω) * trunc R (Y n ω) ∂μ n)| ≤ ε / 2 := by
        rw [hsub]
        have h := norm_integral_le_of_norm_le_const (μ := μ n)
          (f := fun ω => G (F n ω) * (w n (Y n ω) - w' (Y n ω)) * trunc R (Y n ω))
          (C := ε / 2) (Eventually.of_forall fun ω => by
            simpa [Real.norm_eq_abs] using hpoint ω)
        simpa using h
      exact hle
    have hBA_lt :
        dist (∫ ω, G (F n ω) * w' (Y n ω) * trunc R (Y n ω) ∂μ n)
          (∫ ω, G (F' ω) * w' (Y' ω) * trunc R (Y' ω) ∂μ') < ε / 2 :=
      hN2 n hn2
    have htri := dist_triangle
      (∫ ω, G (F n ω) * w n (Y n ω) * trunc R (Y n ω) ∂μ n)
      (∫ ω, G (F n ω) * w' (Y n ω) * trunc R (Y n ω) ∂μ n)
      (∫ ω, G (F' ω) * w' (Y' ω) * trunc R (Y' ω) ∂μ')
    exact lt_of_le_of_lt htri (by linarith)
  have hTail : Tendsto
      (fun R : ℕ => ∫ ω, w' (Y' ω) * (1 - trunc (R : ℝ) (Y' ω)) ∂μ')
      atTop (𝓝 0) := by
    have hlim_pointwise : ∀ᵐ ω ∂μ',
        Tendsto (fun R : ℕ => w' (Y' ω) * (1 - trunc (R : ℝ) (Y' ω))) atTop (𝓝 0) := by
      refine Eventually.of_forall fun ω => ?_
      have htr := tendsto_trunc_nat (Y' ω)
      have hsub : Tendsto (fun R : ℕ => 1 - trunc (R : ℝ) (Y' ω)) atTop (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub htr
      have hmul : Tendsto (fun R : ℕ => w' (Y' ω) * (1 - trunc (R : ℝ) (Y' ω))) atTop
          (𝓝 (w' (Y' ω) * (1 - 1))) := tendsto_const_nhds.mul hsub
      simpa using hmul
    have h := tendsto_integral_of_dominated_convergence
      (μ := μ')
      (F := fun R : ℕ => fun ω => w' (Y' ω) * (1 - trunc (R : ℝ) (Y' ω)))
      (f := fun _ => 0)
      (bound := fun ω => w' (Y' ω))
      (fun R => by
        have hcont : Continuous (fun y : ℝ => w' y * (1 - trunc (R : ℝ) y)) :=
          hw'.mul (continuous_const.sub (continuous_trunc (R : ℝ)))
        exact (hcont.measurable.comp_aemeasurable hY').aestronglyMeasurable)
      hint_w'
      (fun R => by
        refine Eventually.of_forall fun ω => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw'_nonneg _),
          abs_of_nonneg (sub_nonneg.mpr (trunc_le_one _ _))]
        exact mul_le_of_le_one_right (hw'_nonneg _) (by
          linarith [trunc_nonneg (R : ℝ) (Y' ω)]))
      hlim_pointwise
    simpa using h
  let A : ℕ → ℝ := fun n => ∫ ω, H (F n ω) * w n (Y n ω) ∂μ n
  let L : ℝ := ∫ ω, H (F' ω) * w' (Y' ω) ∂μ'
  change Tendsto A atTop (𝓝 L)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hTailMul : Tendsto
      (fun R : ℕ => ‖H‖ * ∫ ω, w' (Y' ω) * (1 - trunc (R : ℝ) (Y' ω)) ∂μ')
      atTop (𝓝 0) := by
    have h := hTail.const_mul ‖H‖
    simpa using h
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hTailMul (ε / 6) (by linarith)
  let tail : ℝ := ∫ ω, w' (Y' ω) * (1 - trunc (R : ℝ) (Y' ω)) ∂μ'
  have hRsmall : ‖H‖ * tail < ε / 6 := by
    have h := hR R le_rfl
    have h' : |‖H‖ * tail| < ε / 6 := by
      simpa [tail, Real.dist_eq] using h
    exact lt_of_le_of_lt (le_abs_self _) h'
  let δ : ℝ := ε / (6 * (‖H‖ + 1))
  have hδ : 0 < δ := by
    have hden : 0 < 6 * (‖H‖ + 1) := by positivity
    exact div_pos hε hden
  have hMδsmall : ‖H‖ * δ < ε / 6 := by
    have hMlt : ‖H‖ < ‖H‖ + 1 := by linarith
    have hden : 0 < 6 * (‖H‖ + 1) := by positivity
    have hnum : ‖H‖ * ε < (‖H‖ + 1) * ε := mul_lt_mul_of_pos_right hMlt hε
    calc ‖H‖ * δ = (‖H‖ * ε) / (6 * (‖H‖ + 1)) := by
          dsimp [δ]
          field_simp [hden.ne']
      _ < ((‖H‖ + 1) * ε) / (6 * (‖H‖ + 1)) :=
          div_lt_div_of_pos_right hnum hden
      _ = ε / 6 := by
          field_simp [hden.ne']
  let C' : ℝ := ∫ ω, w' (Y' ω) * trunc (R : ℝ) (Y' ω) ∂μ'
  let AR' : ℝ := ∫ ω, H (F' ω) * w' (Y' ω) * trunc (R : ℝ) (Y' ω) ∂μ'
  let rem' : ℝ := ∫ ω, H (F' ω) * w' (Y' ω) * (1 - trunc (R : ℝ) (Y' ω)) ∂μ'
  have hOneR : Tendsto
      (fun n => ∫ ω, w n (Y n ω) * trunc (R : ℝ) (Y n ω) ∂μ n) atTop (𝓝 C') := by
    have h := htrunc_all (1 : E →ᵇ ℝ) (R : ℝ)
    simpa [C', BoundedContinuousFunction.coe_one] using h
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hOneR δ hδ
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp (htrunc_all H (R : ℝ)) (ε / 3) (by linarith)
  have hchimeas' : AEStronglyMeasurable (fun ω => trunc (R : ℝ) (Y' ω)) μ' :=
    ((continuous_trunc (R : ℝ)).measurable.comp_aemeasurable hY').aestronglyMeasurable
  have hw'meas' : AEStronglyMeasurable (fun ω => w' (Y' ω)) μ' :=
    (hw'.measurable.comp_aemeasurable hY').aestronglyMeasurable
  have hHmeas' : AEStronglyMeasurable (fun ω => H (F' ω)) μ' :=
    (H.continuous.measurable.comp_aemeasurable hF').aestronglyMeasurable
  have hHbound' : ∀ ω, |H (F' ω)| ≤ ‖H‖ := fun ω => by
    simpa [Real.norm_eq_abs] using (H.norm_coe_le_norm (F' ω))
  have hchi0' : ∀ ω, 0 ≤ trunc (R : ℝ) (Y' ω) := fun ω => trunc_nonneg (R : ℝ) _
  have hchi1' : ∀ ω, trunc (R : ℝ) (Y' ω) ≤ 1 := fun ω => trunc_le_one (R : ℝ) _
  have hchi_bound' : ∀ ω, |trunc (R : ℝ) (Y' ω)| ≤ 1 := by
    intro ω
    rw [abs_le]
    constructor <;> linarith [hchi0' ω, hchi1' ω]
  have hTailEq : 1 - C' = tail := by
    have hchi_int : Integrable (fun ω => w' (Y' ω) * trunc (R : ℝ) (Y' ω)) μ' :=
      integrable_mul_bdd hint_w' hchimeas' hchi_bound'
    calc
      1 - C' = ∫ ω, w' (Y' ω) ∂μ' - ∫ ω, w' (Y' ω) * trunc (R : ℝ) (Y' ω) ∂μ' := by
        dsimp [C']
        rw [hone']
      _ = ∫ ω, (w' (Y' ω) - w' (Y' ω) * trunc (R : ℝ) (Y' ω)) ∂μ' :=
        (integral_sub hint_w' hchi_int).symm
      _ = tail := by
        dsimp [tail]
        apply integral_congr_ae
        exact Eventually.of_forall fun ω => by ring
  have hSplit' : L = AR' + rem' := by
    have h := integral_weighted_split (F := F') (u := fun ω => w' (Y' ω))
      (chi := fun ω => trunc (R : ℝ) (Y' ω)) (H := H)
      hint_w' hchi0' hchi1' hchimeas' hHmeas'
    simpa [L, AR', rem'] using h
  have hRem'_abs : |rem'| ≤ ‖H‖ * tail := by
    have h := abs_integral_weighted_complement_le (F := F') (u := fun ω => w' (Y' ω))
      (chi := fun ω => trunc (R : ℝ) (Y' ω)) (H := H)
      hint_w' (fun ω => hw'_nonneg (Y' ω)) hchi0' hchi1' hchimeas' hHbound'
    have htail_eq_int : ∫ ω, w' (Y' ω) ∂μ' - ∫ ω, w' (Y' ω) * trunc (R : ℝ) (Y' ω) ∂μ' = tail := by
      dsimp [tail]
      have hchi_int : Integrable (fun ω => w' (Y' ω) * trunc (R : ℝ) (Y' ω)) μ' :=
        integrable_mul_bdd hint_w' hchimeas' hchi_bound'
      calc
        ∫ ω, w' (Y' ω) ∂μ' - ∫ ω, w' (Y' ω) * trunc (R : ℝ) (Y' ω) ∂μ'
            = ∫ ω, (w' (Y' ω) - w' (Y' ω) * trunc (R : ℝ) (Y' ω)) ∂μ' :=
              (integral_sub hint_w' hchi_int).symm
        _ = ∫ ω, w' (Y' ω) * (1 - trunc (R : ℝ) (Y' ω)) ∂μ' := by
              apply integral_congr_ae
              exact Eventually.of_forall fun ω => by ring
    simpa [rem', htail_eq_int] using h
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  let Cn : ℝ := ∫ ω, w n (Y n ω) * trunc (R : ℝ) (Y n ω) ∂μ n
  let ARn : ℝ := ∫ ω, H (F n ω) * w n (Y n ω) * trunc (R : ℝ) (Y n ω) ∂μ n
  let remn : ℝ := ∫ ω, H (F n ω) * w n (Y n ω) * (1 - trunc (R : ℝ) (Y n ω)) ∂μ n
  have hF_n : AEMeasurable (F n) (μ n) := (h.forall_aemeasurable n).fst
  have hY_n : AEMeasurable (Y n) (μ n) := (h.forall_aemeasurable n).snd
  have hHmeas_n : AEStronglyMeasurable (fun ω => H (F n ω)) (μ n) :=
    (H.continuous.measurable.comp_aemeasurable hF_n).aestronglyMeasurable
  have hwmeas_n : AEStronglyMeasurable (fun ω => w n (Y n ω)) (μ n) :=
    ((hw n).measurable.comp_aemeasurable hY_n).aestronglyMeasurable
  have hchimeas_n : AEStronglyMeasurable (fun ω => trunc (R : ℝ) (Y n ω)) (μ n) :=
    ((continuous_trunc (R : ℝ)).measurable.comp_aemeasurable hY_n).aestronglyMeasurable
  have hHbound_n : ∀ ω, |H (F n ω)| ≤ ‖H‖ := fun ω => by
    simpa [Real.norm_eq_abs] using (H.norm_coe_le_norm (F n ω))
  have hchi0_n : ∀ ω, 0 ≤ trunc (R : ℝ) (Y n ω) := fun ω => trunc_nonneg (R : ℝ) _
  have hchi1_n : ∀ ω, trunc (R : ℝ) (Y n ω) ≤ 1 := fun ω => trunc_le_one (R : ℝ) _
  have hchi_bound_n : ∀ ω, |trunc (R : ℝ) (Y n ω)| ≤ 1 := by
    intro ω
    rw [abs_le]
    constructor <;> linarith [hchi0_n ω, hchi1_n ω]
  have hSplit_n : A n = ARn + remn := by
    have h := integral_weighted_split (F := F n) (u := fun ω => w n (Y n ω))
      (chi := fun ω => trunc (R : ℝ) (Y n ω)) (H := H)
      (hint_w n) hchi0_n hchi1_n hchimeas_n hHmeas_n
    simpa [A, ARn, remn] using h
  have hRem_n_abs : |remn| ≤ ‖H‖ * (1 - Cn) := by
    have h := abs_integral_weighted_complement_le (F := F n) (u := fun ω => w n (Y n ω))
      (chi := fun ω => trunc (R : ℝ) (Y n ω)) (H := H)
      (hint_w n) (fun ω => hw0 n (Y n ω)) hchi0_n hchi1_n hchimeas_n hHbound_n
    have hchi_int : Integrable (fun ω => w n (Y n ω) * trunc (R : ℝ) (Y n ω)) (μ n) :=
      integrable_mul_bdd (hint_w n) hchimeas_n hchi_bound_n
    have hinner : ∫ ω, w n (Y n ω) ∂μ n - ∫ ω, w n (Y n ω) * trunc (R : ℝ) (Y n ω) ∂μ n
        = 1 - Cn := by
      dsimp [Cn]
      rw [hone n]
    simpa [remn, hinner] using h
  have hCn_close : |(1 - Cn) - tail| < δ := by
    have hC : dist Cn C' < δ := by simpa [Cn, C'] using hN1 n hn1
    have hCabs : |Cn - C'| < δ := by simpa [Real.dist_eq] using hC
    have h1 : |(1 - Cn) - (1 - C')| < δ := by
      have heq : |(1 - Cn) - (1 - C')| = |C' - Cn| := by
        congr 1
        ring
      rw [heq]
      simpa [abs_sub_comm] using hCabs
    rwa [hTailEq] at h1
  have hRem_n_bound : |remn| < ε / 3 := by
    have hCn_lt : 1 - Cn < tail + δ := by
      have hle : (1 - Cn) - tail ≤ |(1 - Cn) - tail| := le_abs_self _
      linarith
    have hMpos : 0 ≤ ‖H‖ := norm_nonneg H
    have h1 : ‖H‖ * (1 - Cn) < ε / 3 := by
      calc ‖H‖ * (1 - Cn) ≤ ‖H‖ * (tail + δ) := mul_le_mul_of_nonneg_left hCn_lt.le hMpos
        _ = ‖H‖ * tail + ‖H‖ * δ := mul_add _ _ _
        _ < ε / 6 + ε / 6 := add_lt_add hRsmall hMδsmall
        _ = ε / 3 := by ring
    exact lt_of_le_of_lt hRem_n_abs h1
  have hRem'_bound : |rem'| < ε / 3 := by
    exact lt_trans (lt_of_le_of_lt hRem'_abs hRsmall) (by linarith)
  have hAR_close : dist ARn AR' < ε / 3 := by
    have h := hN2 n hn2
    simpa [ARn, AR'] using h
  have hAR_abs : |ARn - AR'| < ε / 3 := by simpa [Real.dist_eq] using hAR_close
  have htri : |A n - L| ≤ |ARn - AR'| + |remn| + |rem'| := by
    rw [hSplit_n, hSplit']
    have heq : |(ARn + remn) - (AR' + rem')| = |(ARn - AR') + (remn - rem')| := by
      congr 1
      ring
    rw [heq]
    have htri2 : |remn - rem'| ≤ |remn| + |rem'| := by
      have h := abs_add_le remn (-rem')
      simpa [sub_eq_add_neg, abs_neg] using h
    calc
      |(ARn - AR') + (remn - rem')| ≤ |ARn - AR'| + |remn - rem'| := abs_add_le _ _
      _ ≤ |ARn - AR'| + (|remn| + |rem'|) := by linarith
      _ = |ARn - AR'| + |remn| + |rem'| := by ring
  have hFinalAbs : |A n - L| < ε := by
    linarith
  have hGoal : dist (A n) L < ε := by
    simpa [Real.dist_eq] using hFinalAbs
  exact with_metrizable_second_countable (E := E) hGoal

end LevyMaps
