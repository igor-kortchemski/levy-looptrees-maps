module

public import LevyMaps.Proofs.Levy.Laplace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.Piecewise

/-! # Small-time limit of the marginals -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}


namespace SmallTime

/-- The density used to compensate the small-time normalization. -/
private noncomputable def weight (y : ℝ) : ℝ := (Real.exp (-y) - 1) ^ 2

/-- The truncation of `exp (-y)` used to work on the unit interval. -/
private noncomputable def clip (y : ℝ) : ℝ := min (Real.exp (-y)) 1

private lemma weight_nonneg (y : ℝ) : 0 ≤ weight y := sq_nonneg _

private lemma weight_expand (y : ℝ) :
    weight y = Real.exp (-(2 : ℝ) * y) - 2 * Real.exp (-(1 : ℝ) * y) + 1 := by
  rw [show -(2 : ℝ) * y = -y + -y by ring, Real.exp_add]
  simp only [neg_mul, one_mul]
  unfold weight
  ring

private lemma continuous_weight : Continuous weight := by
  unfold weight
  fun_prop

private lemma continuous_clip : Continuous clip := by
  unfold clip
  fun_prop

private lemma clip_mem (y : ℝ) : clip y ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨le_min (Real.exp_pos _).le zero_le_one, min_le_right _ _⟩

private lemma clip_eq_exp_of_nonneg {y : ℝ} (hy : 0 ≤ y) : clip y = Real.exp (-y) := by
  exact min_eq_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy))

private lemma clip_eq_one_of_nonpos {y : ℝ} (hy : y ≤ 0) : clip y = 1 := by
  exact min_eq_right (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hy))

private lemma weight_le_truncation {r : ℝ} (hr : 0 ≤ r) :
    weight r ≤ min r (r ^ 2) := by
  have hexp0 : 0 ≤ Real.exp (-r) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have hlin : 1 - Real.exp (-r) ≤ r := by
    have h := Real.one_sub_le_exp_neg r
    linarith
  unfold weight
  by_cases hr1 : r ≤ 1
  · have hsq : r ^ 2 ≤ r := by nlinarith
    rw [min_eq_right hsq]
    nlinarith [sq_nonneg (1 - Real.exp (-r))]
  · have hr1' : 1 ≤ r := le_of_not_ge hr1
    have hsq : r ≤ r ^ 2 := by nlinarith
    rw [min_eq_left hsq]
    nlinarith [sq_nonneg (1 - Real.exp (-r))]

private lemma ae_pi_pos (hT : T.Admissible) : ∀ᵐ r ∂T.π, 0 < r := by
  have hset : {r : ℝ | ¬ 0 < r} = Set.Iic 0 := Set.ext fun _ => not_lt
  have hm := hT.measure_Iic_zero
  rw [← hset] at hm
  exact ae_iff.mpr hm

private lemma integrable_weight_pi (hT : T.Admissible) : Integrable weight T.π := by
  refine hT.integrable_min.mono continuous_weight.aestronglyMeasurable ?_
  filter_upwards [ae_pi_pos hT] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg r), Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ min r (r ^ 2) from LevyKernel.truncation_nonneg hr.le)]
  exact weight_le_truncation hr.le

private lemma psi_second (hT : T.Admissible) (n : ℕ) :
    T.psi ((n : ℝ) + 2) - 2 * T.psi ((n : ℝ) + 1) + T.psi n =
      2 * T.β + ∫ r, Real.exp (-(n : ℝ) * r) * weight r ∂T.π := by
  have hsupp : ∀ᵐ r ∂T.π, 0 ≤ r := (ae_pi_pos hT).mono fun _ h => h.le
  have hint (l : ℝ) (hl : 0 ≤ l) : Integrable (fun r => LevyKernel.kernel (l * r)) T.π :=
    LevyKernel.integrable_kernel_mul hl hsupp hT.integrable_min
  have hsub₁ : ∫ r, (LevyKernel.kernel (((n : ℝ) + 2) * r) -
      2 * LevyKernel.kernel (((n : ℝ) + 1) * r)) ∂T.π =
      (∫ r, LevyKernel.kernel (((n : ℝ) + 2) * r) ∂T.π) -
        2 * ∫ r, LevyKernel.kernel (((n : ℝ) + 1) * r) ∂T.π := by
    rw [integral_sub (hint _ (by positivity)) ((hint _ (by positivity)).const_mul 2),
      integral_const_mul]
  have hadd : ∫ r, (LevyKernel.kernel (((n : ℝ) + 2) * r) -
      2 * LevyKernel.kernel (((n : ℝ) + 1) * r) + LevyKernel.kernel ((n : ℝ) * r)) ∂T.π =
      (∫ r, (LevyKernel.kernel (((n : ℝ) + 2) * r) -
        2 * LevyKernel.kernel (((n : ℝ) + 1) * r)) ∂T.π) +
        ∫ r, LevyKernel.kernel ((n : ℝ) * r) ∂T.π :=
    integral_add ((hint _ (by positivity)).sub ((hint _ (by positivity)).const_mul 2))
      (hint _ (by positivity))
  unfold LevyTriple.psi LaplaceExponent.tripletExponent LaplaceExponent.jumpPart
  calc
    -T.d * ((n : ℝ) + 2) + T.β * ((n : ℝ) + 2) ^ 2 +
          ∫ r, LevyKernel.kernel (((n : ℝ) + 2) * r) ∂T.π -
        2 * (-T.d * ((n : ℝ) + 1) + T.β * ((n : ℝ) + 1) ^ 2 +
          ∫ r, LevyKernel.kernel (((n : ℝ) + 1) * r) ∂T.π) +
        (-T.d * (n : ℝ) + T.β * (n : ℝ) ^ 2 +
          ∫ r, LevyKernel.kernel ((n : ℝ) * r) ∂T.π) =
        2 * T.β + ((∫ r, LevyKernel.kernel (((n : ℝ) + 2) * r) ∂T.π) -
          2 * ∫ r, LevyKernel.kernel (((n : ℝ) + 1) * r) ∂T.π +
          ∫ r, LevyKernel.kernel ((n : ℝ) * r) ∂T.π) := by ring
    _ = 2 * T.β + ∫ r, Real.exp (-(n : ℝ) * r) * weight r ∂T.π := by
      rw [← hsub₁, ← hadd]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with r
      have he₁ : Real.exp (-(((n : ℝ) + 2) * r)) =
          Real.exp (-(n : ℝ) * r) * Real.exp (-r) * Real.exp (-r) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have he₂ : Real.exp (-(((n : ℝ) + 1) * r)) =
          Real.exp (-(n : ℝ) * r) * Real.exp (-r) := by
        rw [← Real.exp_add]
        congr 1
        ring
      unfold LevyKernel.kernel weight
      rw [he₁, he₂]
      ring_nf

private lemma integrable_weight_eval (hX : IsLevyProcess T X P) (h : ℝ≥0) :
    Integrable (fun ω => weight (DLoc.eval h (X ω))) P := by
  have h0 := (laplace_eval hX h (l := 0) (le_refl 0)).1
  have h1 := (laplace_eval hX h (l := 1) zero_le_one).1
  have h2 := (laplace_eval hX h (l := 2) (by norm_num)).1
  have heq : (fun ω => weight (DLoc.eval h (X ω))) = fun ω =>
      Real.exp (-(2 : ℝ) * DLoc.eval h (X ω)) -
        2 * Real.exp (-(1 : ℝ) * DLoc.eval h (X ω)) + 1 := by
    funext ω
    exact weight_expand _
  rw [heq]
  exact (h2.sub (h1.const_mul 2)).add (integrable_const 1)

private lemma integral_weight_eval (hX : IsLevyProcess T X P) (h : ℝ≥0) :
    ∫ ω, weight (DLoc.eval h (X ω)) ∂P =
      Real.exp (h * T.psi 2) - 2 * Real.exp (h * T.psi 1) + 1 := by
  have h1 := (laplace_eval hX h (l := 1) zero_le_one).2
  have h2 := (laplace_eval hX h (l := 2) (by norm_num)).2
  have hi1 := (laplace_eval hX h (l := 1) zero_le_one).1
  have hi2 := (laplace_eval hX h (l := 2) (by norm_num)).1
  simp_rw [weight_expand]
  rw [integral_add (f := fun ω => Real.exp (-(2 : ℝ) * DLoc.eval h (X ω)) -
      2 * Real.exp (-(1 : ℝ) * DLoc.eval h (X ω))) (g := fun _ => 1)
      (hi2.sub (hi1.const_mul 2)) (integrable_const 1),
    integral_sub (f := fun ω => Real.exp (-(2 : ℝ) * DLoc.eval h (X ω)))
      (g := fun ω => 2 * Real.exp (-(1 : ℝ) * DLoc.eval h (X ω)))
      hi2 (hi1.const_mul 2), integral_const_mul, h2, h1]
  simp

private lemma integral_exp_weight_eval (hX : IsLevyProcess T X P) (h : ℝ≥0) (n : ℕ) :
    ∫ ω, Real.exp (-(n : ℝ) * DLoc.eval h (X ω)) * weight (DLoc.eval h (X ω)) ∂P =
      Real.exp (h * T.psi ((n : ℝ) + 2)) -
        2 * Real.exp (h * T.psi ((n : ℝ) + 1)) + Real.exp (h * T.psi n) := by
  have hi (l : ℝ) (hl : 0 ≤ l) := (laplace_eval hX h hl).1
  have he (l : ℝ) (hl : 0 ≤ l) := (laplace_eval hX h hl).2
  have hpoint (ω : Ω) : Real.exp (-(n : ℝ) * DLoc.eval h (X ω)) *
      weight (DLoc.eval h (X ω)) =
      Real.exp (-((n : ℝ) + 2) * DLoc.eval h (X ω)) -
        2 * Real.exp (-((n : ℝ) + 1) * DLoc.eval h (X ω)) +
        Real.exp (-(n : ℝ) * DLoc.eval h (X ω)) := by
    have he₁ : Real.exp (-((n : ℝ) + 2) * DLoc.eval h (X ω)) =
        Real.exp (-(n : ℝ) * DLoc.eval h (X ω)) *
          Real.exp (-DLoc.eval h (X ω)) * Real.exp (-DLoc.eval h (X ω)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have he₂ : Real.exp (-((n : ℝ) + 1) * DLoc.eval h (X ω)) =
        Real.exp (-(n : ℝ) * DLoc.eval h (X ω)) * Real.exp (-DLoc.eval h (X ω)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he₁, he₂]
    unfold weight
    ring_nf
  simp_rw [hpoint]
  rw [integral_add (f := fun ω => Real.exp (-((n : ℝ) + 2) * DLoc.eval h (X ω)) -
      2 * Real.exp (-((n : ℝ) + 1) * DLoc.eval h (X ω)))
      ((hi _ (by positivity)).sub ((hi _ (by positivity)).const_mul 2)) (hi _ (by positivity)),
    integral_sub (hi _ (by positivity)) ((hi _ (by positivity)).const_mul 2),
    integral_const_mul, he _ (by positivity), he _ (by positivity), he _ (by positivity)]

private lemma tendsto_second_exp (n : ℕ) :
    Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ *
      (Real.exp (h * T.psi ((n : ℝ) + 2)) -
        2 * Real.exp (h * T.psi ((n : ℝ) + 1)) + Real.exp (h * T.psi n)))
      (𝓝[>] 0) (𝓝 (T.psi ((n : ℝ) + 2) - 2 * T.psi ((n : ℝ) + 1) + T.psi n)) := by
  let c₀ := T.psi n
  let c₁ := T.psi ((n : ℝ) + 1)
  let c₂ := T.psi ((n : ℝ) + 2)
  have hd : HasDerivAt (fun t : ℝ => Real.exp (t * c₂) - 2 * Real.exp (t * c₁) +
      Real.exp (t * c₀)) (c₂ - 2 * c₁ + c₀) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).mul_const c₂).exp.sub
      (((hasDerivAt_id (0 : ℝ)).mul_const c₁).exp.const_mul 2)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const c₀).exp using 1 <;> simp
    try ext t; simp
  have hcoe : Tendsto (fun h : ℝ≥0 => (h : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_subtype_val.continuousAt (x := (0 : ℝ≥0))).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact hh

  have ht := hd.tendsto_slope_zero_right.comp hcoe
  have hz : (1 : ℝ) - 2 + 1 = 0 := by norm_num
  simpa only [Function.comp_def, Function.comp_apply, zero_add, zero_mul, Real.exp_zero, mul_one, hz, sub_zero,
    smul_eq_mul, c₀, c₁, c₂] using ht

private lemma tendsto_sqrt_inv (hcoe : Tendsto (fun h : ℝ≥0 => (h : ℝ)) (𝓝[>] 0) (𝓝[>] 0)) :
    Tendsto (fun h : ℝ≥0 => (Real.sqrt (h : ℝ))⁻¹) (𝓝[>] 0) atTop := by
  have hs : Tendsto (fun h : ℝ≥0 => Real.sqrt (h : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
        (hcoe.mono_right nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact Real.sqrt_pos.2 hh
  exact tendsto_inv_nhdsGT_zero.comp hs

private lemma tendsto_inv_mul_exp_neg_sqrt_inv {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ *
      Real.exp (-ε * (Real.sqrt (h : ℝ))⁻¹)) (𝓝[>] 0) (𝓝 0) := by
  have hcoe : Tendsto (fun h : ℝ≥0 => (h : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_subtype_val.continuousAt (x := (0 : ℝ≥0))).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact hh
  have ht := tendsto_sqrt_inv hcoe
  have hz := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (ht.const_mul_atTop hε)
  have hz' := hz.const_mul (ε ^ 2)⁻¹
  have hz0 : Tendsto (fun h : ℝ≥0 => (ε ^ 2)⁻¹ *
      ((fun x : ℝ => x ^ 2 * Real.exp (-x)) ∘ fun x => ε * (Real.sqrt x)⁻¹) h)
      (𝓝[>] 0) (𝓝 0) := by simpa using hz'
  apply hz0.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hs : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.2 hh
  have hs2 : Real.sqrt (h : ℝ) ^ 2 = (h : ℝ) := Real.sq_sqrt hh.le
  have hε' : ε ≠ 0 := hε.ne'
  have hhs : (h : ℝ) ≠ 0 := hh.ne'
  dsimp only [Function.comp_def]
  field_simp
  ring_nf
  rw [hs2]

private noncomputable def tailBound (P : Measure Ω) (X : Ω → DLoc) (h : ℝ≥0) (n : ℕ) (ε : ℝ) : ℝ :=
  (h : ℝ)⁻¹ * ∫ ω, Set.indicator {ω | DLoc.eval h (X ω) ≤ -ε}
    (fun ω => Real.exp (-((n : ℝ) + 2) * DLoc.eval h (X ω))) ω ∂P

private lemma tailBound_nonneg (P : Measure Ω) (X : Ω → DLoc) (h : ℝ≥0) (n : ℕ) (ε : ℝ) : 0 ≤ tailBound P X h n ε := by
  unfold tailBound
  apply mul_nonneg (inv_nonneg.mpr (NNReal.zero_le_coe))
  apply integral_nonneg
  intro ω
  simp only [Pi.zero_apply]
  by_cases hω : DLoc.eval h (X ω) ≤ -ε
  · rw [Set.indicator_of_mem (show ω ∈ {ω | DLoc.eval h (X ω) ≤ -ε} from hω)]
    exact (Real.exp_pos _).le
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | DLoc.eval h (X ω) ≤ -ε} from hω)]

private lemma tailBound_le (hX : IsLevyProcess T X P) {h : ℝ≥0} (hh : 0 < h)
    (n : ℕ) (ε : ℝ) :
    tailBound P X h n ε ≤ (h : ℝ)⁻¹ *
      (Real.exp (-ε * (Real.sqrt (h : ℝ))⁻¹) *
        Real.exp (h * T.psi ((n : ℝ) + 2 + (Real.sqrt (h : ℝ))⁻¹))) := by
  let Y : Ω → ℝ := fun ω => DLoc.eval h (X ω)
  let l : ℝ := (Real.sqrt (h : ℝ))⁻¹
  let k : ℝ := (n : ℝ) + 2
  have hY : Measurable Y := (DLoc.measurable_eval h).comp hX.measurable
  have hl : 0 ≤ l := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hset : MeasurableSet {ω | Y ω ≤ -ε} := hY measurableSet_Iic
  have hi : Integrable (fun ω => Set.indicator {ω | Y ω ≤ -ε}
      (fun ω => Real.exp (-k * Y ω)) ω) P := by
    rw [integrable_indicator_iff hset]
    exact (laplace_eval hX h (show 0 ≤ k by dsimp [k]; positivity)).1.restrict
  have hir : Integrable (fun ω => Real.exp (-ε * l) * Real.exp (-(k + l) * Y ω)) P :=
    (laplace_eval hX h (show 0 ≤ k + l by dsimp [k]; positivity)).1.const_mul _
  have hpoint : ∀ ω, Set.indicator {ω | Y ω ≤ -ε} (fun ω => Real.exp (-k * Y ω)) ω ≤
      Real.exp (-ε * l) * Real.exp (-(k + l) * Y ω) := by
    intro ω
    by_cases hω : Y ω ≤ -ε
    · rw [Set.indicator_of_mem (show ω ∈ {ω | Y ω ≤ -ε} from hω), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hp : 0 ≤ l * (-ε - Y ω) := mul_nonneg hl (by linarith)
      dsimp [k]
      nlinarith
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | Y ω ≤ -ε} from hω)]
      positivity
  have hint : (∫ ω, Set.indicator {ω | Y ω ≤ -ε} (fun ω => Real.exp (-k * Y ω)) ω ∂P) ≤
      Real.exp (-ε * l) * Real.exp (h * T.psi (k + l)) := by
    calc
      _ ≤ ∫ ω, Real.exp (-ε * l) * Real.exp (-(k + l) * Y ω) ∂P :=
        integral_mono_ae hi hir (Eventually.of_forall hpoint)
      _ = Real.exp (-ε * l) * ∫ ω, Real.exp (-(k + l) * Y ω) ∂P := integral_const_mul _ _
      _ = _ := by rw [(laplace_eval hX h (show 0 ≤ k + l by dsimp [k]; positivity)).2]
  unfold tailBound
  change (h : ℝ)⁻¹ * (∫ ω, Set.indicator {ω | Y ω ≤ -ε}
    (fun ω => Real.exp (-k * Y ω)) ω ∂P) ≤ _
  exact mul_le_mul_of_nonneg_left (by simpa only [k, l, mul_comm ε] using hint)
    (inv_nonneg.mpr hh.le)

private lemma tendsto_tailBound (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun h => tailBound P X h n ε) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC, hCbound⟩ := exists_psi_le_sq hT
  let k : ℝ := (n : ℝ) + 2
  let M : ℝ := Real.exp (C * (1 + k) ^ 2)
  have hbase := (tendsto_inv_mul_exp_neg_sqrt_inv hε).const_mul M
  rw [mul_zero] at hbase
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase
  · exact Eventually.of_forall fun h => tailBound_nonneg P X h n ε
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (eventually_lt_nhds (show (0 : ℝ≥0) < 1 by norm_num))]
      with h hh hh1
    have hhR : (0 : ℝ) < (h : ℝ) := hh
    have hh1R : (h : ℝ) ≤ 1 := hh1.le
    let l : ℝ := (Real.sqrt (h : ℝ))⁻¹
    have hs : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.2 hhR
    have hs1 : Real.sqrt (h : ℝ) ≤ 1 := (Real.sqrt_le_one).mpr hh1R
    have hl : 1 ≤ l := (one_le_inv₀ hs).mpr hs1
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hkl : 1 ≤ k + l := by linarith
    have hsq : (k + l) ^ 2 ≤ (1 + k) ^ 2 * l ^ 2 := by
      have hprod := mul_nonneg hk (sub_nonneg.mpr hl)
      nlinarith [sq_nonneg (l - 1)]
    have hl2 : (h : ℝ) * l ^ 2 = 1 := by
      dsimp [l]
      rw [inv_pow, Real.sq_sqrt hhR.le]
      exact mul_inv_cancel₀ hhR.ne'
    have hpsi : (h : ℝ) * T.psi (k + l) ≤ C * (1 + k) ^ 2 := by
      calc
        _ ≤ (h : ℝ) * (C * (k + l) ^ 2) :=
          mul_le_mul_of_nonneg_left (hCbound _ hkl) hhR.le
        _ ≤ (h : ℝ) * (C * ((1 + k) ^ 2 * l ^ 2)) := by
          gcongr
        _ = C * (1 + k) ^ 2 := by rw [show (h : ℝ) * (C * ((1 + k) ^ 2 * l ^ 2)) =
            C * (1 + k) ^ 2 * ((h : ℝ) * l ^ 2) by ring, hl2, mul_one]
    have hb := tailBound_le hX hh n ε
    change tailBound P X h n ε ≤ M * ((h : ℝ)⁻¹ * Real.exp (-ε * l))
    refine hb.trans ?_
    change _ ≤ M * ((h : ℝ)⁻¹ * Real.exp (-ε * l))
    have he : Real.exp ((h : ℝ) * T.psi ((n : ℝ) + 2 + l)) ≤ M := by
      apply Real.exp_le_exp.mpr
      exact hpsi
    have hleft : 0 ≤ (h : ℝ)⁻¹ * Real.exp (-ε * l) := by positivity
    calc
      (h : ℝ)⁻¹ * (Real.exp (-ε * (Real.sqrt (h : ℝ))⁻¹) *
          Real.exp (h * T.psi ((n : ℝ) + 2 + l))) =
          ((h : ℝ)⁻¹ * Real.exp (-ε * l)) * Real.exp (h * T.psi (k + l)) := by
            dsimp [k, l]
            ring
      _ ≤ ((h : ℝ)⁻¹ * Real.exp (-ε * l)) * M := mul_le_mul_of_nonneg_left he hleft
      _ = M * ((h : ℝ)⁻¹ * Real.exp (-ε * l)) := by ring

private lemma clip_pow_eq_exp (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    clip y ^ n = Real.exp (-(n : ℝ) * y) := by
  rw [clip_eq_exp_of_nonneg hy, ← Real.exp_nat_mul]
  congr 1
  ring

private lemma weight_le_exp_sq_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    weight y ≤ Real.exp (-y) ^ 2 := by
  have he : 1 ≤ Real.exp (-y) := Real.one_le_exp_iff.mpr (neg_nonneg.mpr hy)
  unfold weight
  nlinarith [sq_nonneg (Real.exp (-y) - 1)]

private lemma clip_error_bound (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) :
    |clip y ^ n - Real.exp (-(n : ℝ) * y)| * weight y ≤
      (Real.exp ((n : ℝ) * ε) - 1) * weight y +
        Set.indicator (Set.Iic (-ε)) (fun z => Real.exp (-((n : ℝ) + 2) * z)) y := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc : 0 ≤ Real.exp ((n : ℝ) * ε) - 1 := by
    rw [sub_nonneg, Real.one_le_exp_iff]
    positivity
  by_cases hy : 0 ≤ y
  · rw [clip_pow_eq_exp n hy]
    simp only [sub_self, abs_zero, zero_mul]
    exact add_nonneg (mul_nonneg hc (weight_nonneg y))
      (Set.indicator_nonneg (s := Set.Iic (-ε))
        (f := fun z => Real.exp (-((n : ℝ) + 2) * z)) (fun z _ => (Real.exp_pos _).le) y)
  · have hy' : y ≤ 0 := le_of_not_ge hy
    have he : 1 ≤ Real.exp (-y) := Real.one_le_exp_iff.mpr (neg_nonneg.mpr hy')
    have hen : 1 ≤ Real.exp (-(n : ℝ) * y) := Real.one_le_exp_iff.mpr (by nlinarith)
    rw [clip_eq_one_of_nonpos hy', one_pow]
    by_cases hfar : y ≤ -ε
    · rw [Set.indicator_of_mem (show y ∈ Set.Iic (-ε) from hfar)]
      have hw := weight_le_exp_sq_of_nonpos hy'
      have habs : |1 - Real.exp (-(n : ℝ) * y)| ≤ Real.exp (-(n : ℝ) * y) := by
        rw [abs_of_nonpos (sub_nonpos.mpr hen)]
        linarith
      have hmul := mul_le_mul habs hw (weight_nonneg y) (Real.exp_pos _).le
      refine hmul.trans ?_
      rw [show Real.exp (-((n : ℝ) + 2) * y) =
        Real.exp (-(n : ℝ) * y) * Real.exp (-y) ^ 2 by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring]
      exact le_add_of_nonneg_left (mul_nonneg hc (weight_nonneg y))
    · rw [Set.indicator_of_notMem (show y ∉ Set.Iic (-ε) from hfar), add_zero]
      have hyeps : -(n : ℝ) * y ≤ (n : ℝ) * ε := by
        have hy'' : -ε < y := lt_of_not_ge hfar
        nlinarith
      have habs : |1 - Real.exp (-(n : ℝ) * y)| ≤ Real.exp ((n : ℝ) * ε) - 1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hen)]
        simpa only [neg_sub] using sub_le_sub_right (Real.exp_le_exp.mpr hyeps) 1
      exact mul_le_mul_of_nonneg_right habs (weight_nonneg y)

private lemma integrable_exp_weight_eval (hX : IsLevyProcess T X P) (h : ℝ≥0) (n : ℕ) :
    Integrable (fun ω => Real.exp (-(n : ℝ) * DLoc.eval h (X ω)) *
      weight (DLoc.eval h (X ω))) P := by
  have hi (l : ℝ) (hl : 0 ≤ l) := (laplace_eval hX h hl).1
  have hpoint (ω : Ω) : Real.exp (-(n : ℝ) * DLoc.eval h (X ω)) *
      weight (DLoc.eval h (X ω)) =
      Real.exp (-((n : ℝ) + 2) * DLoc.eval h (X ω)) -
        2 * Real.exp (-((n : ℝ) + 1) * DLoc.eval h (X ω)) +
        Real.exp (-(n : ℝ) * DLoc.eval h (X ω)) := by
    have he₁ : Real.exp (-((n : ℝ) + 2) * DLoc.eval h (X ω)) =
        Real.exp (-(n : ℝ) * DLoc.eval h (X ω)) *
          Real.exp (-DLoc.eval h (X ω)) * Real.exp (-DLoc.eval h (X ω)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have he₂ : Real.exp (-((n : ℝ) + 1) * DLoc.eval h (X ω)) =
        Real.exp (-(n : ℝ) * DLoc.eval h (X ω)) * Real.exp (-DLoc.eval h (X ω)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he₁, he₂]
    unfold weight
    ring_nf
  simp_rw [hpoint]
  exact ((hi _ (by positivity)).sub ((hi _ (by positivity)).const_mul 2)).add
    (hi _ (by positivity))

private lemma integrable_clip_power_weight_eval (hX : IsLevyProcess T X P)
    (h : ℝ≥0) (n : ℕ) : Integrable (fun ω => clip (DLoc.eval h (X ω)) ^ n *
      weight (DLoc.eval h (X ω))) P := by
  apply (integrable_weight_eval hX h).bdd_mul (c := 1)
  · exact ((continuous_clip.measurable.comp
      ((DLoc.measurable_eval h).comp hX.measurable)).pow_const n).aestronglyMeasurable
  · filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (clip_mem _).1 n)]
    exact pow_le_one₀ (clip_mem _).1 (clip_mem _).2

private lemma tendsto_exp_weight (hT : T.Admissible) (hX : IsLevyProcess T X P) (n : ℕ) :
    Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ * ∫ ω,
      Real.exp (-(n : ℝ) * DLoc.eval h (X ω)) * weight (DLoc.eval h (X ω)) ∂P)
      (𝓝[>] 0) (𝓝 (2 * T.β + ∫ r, Real.exp (-(n : ℝ) * r) * weight r ∂T.π)) := by
  rw [← psi_second hT n]
  convert tendsto_second_exp (T := T) n using 1
  ext h
  rw [integral_exp_weight_eval hX]

private noncomputable def mass (P : Measure Ω) (X : Ω → DLoc) (h : ℝ≥0) : ℝ :=
  (h : ℝ)⁻¹ * ∫ ω, weight (DLoc.eval h (X ω)) ∂P

private noncomputable def clipDifference (P : Measure Ω) (X : Ω → DLoc)
    (h : ℝ≥0) (n : ℕ) : ℝ :=
  (h : ℝ)⁻¹ * ((∫ ω, clip (DLoc.eval h (X ω)) ^ n * weight (DLoc.eval h (X ω)) ∂P) -
    ∫ ω, Real.exp (-(n : ℝ) * DLoc.eval h (X ω)) * weight (DLoc.eval h (X ω)) ∂P)

private lemma clipDifference_bound (hX : IsLevyProcess T X P) (h : ℝ≥0)
    (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    |clipDifference P X h n| ≤
      (Real.exp ((n : ℝ) * ε) - 1) * mass P X h + tailBound P X h n ε := by
  let Y : Ω → ℝ := fun ω => DLoc.eval h (X ω)
  let c : ℝ := Real.exp ((n : ℝ) * ε) - 1
  have hY : Measurable Y := (DLoc.measurable_eval h).comp hX.measurable
  have hset : MeasurableSet {ω | Y ω ≤ -ε} := hY measurableSet_Iic
  have hiC := integrable_clip_power_weight_eval hX h n
  have hiE := integrable_exp_weight_eval hX h n
  have hiW := integrable_weight_eval hX h
  have hiI : Integrable (fun ω => Set.indicator {ω | Y ω ≤ -ε}
      (fun ω => Real.exp (-((n : ℝ) + 2) * Y ω)) ω) P := by
    rw [integrable_indicator_iff hset]
    exact (laplace_eval hX h (show 0 ≤ (n : ℝ) + 2 by positivity)).1.restrict
  have hg : Integrable (fun ω => c * weight (Y ω) +
      Set.indicator {ω | Y ω ≤ -ε} (fun ω => Real.exp (-((n : ℝ) + 2) * Y ω)) ω) P :=
    (hiW.const_mul c).add hiI
  have hb := norm_integral_le_of_norm_le hg (f := fun ω =>
    (clip (Y ω) ^ n - Real.exp (-(n : ℝ) * Y ω)) * weight (Y ω))
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg _)]
      exact clip_error_bound n hε (Y ω))
  rw [integral_add (hiW.const_mul c) hiI, integral_const_mul] at hb
  unfold clipDifference mass tailBound
  rw [← integral_sub hiC hiE]
  have hpoint : (fun ω => clip (Y ω) ^ n * weight (Y ω) -
      Real.exp (-(n : ℝ) * Y ω) * weight (Y ω)) = fun ω =>
      (clip (Y ω) ^ n - Real.exp (-(n : ℝ) * Y ω)) * weight (Y ω) := by
    funext ω
    ring
  rw [hpoint, abs_mul, abs_of_nonneg (inv_nonneg.mpr (NNReal.zero_le_coe))]
  calc
    (h : ℝ)⁻¹ * |∫ ω, (clip (Y ω) ^ n - Real.exp (-(n : ℝ) * Y ω)) * weight (Y ω) ∂P|
        ≤ (h : ℝ)⁻¹ * (c * ∫ ω, weight (Y ω) ∂P +
          ∫ ω, Set.indicator {ω | Y ω ≤ -ε}
            (fun ω => Real.exp (-((n : ℝ) + 2) * Y ω)) ω ∂P) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (NNReal.zero_le_coe))
    _ = c * ((h : ℝ)⁻¹ * ∫ ω, weight (Y ω) ∂P) +
        (h : ℝ)⁻¹ * ∫ ω, Set.indicator {ω | Y ω ≤ -ε}
          (fun ω => Real.exp (-((n : ℝ) + 2) * Y ω)) ω ∂P := by ring

private lemma tendsto_clipDifference (hT : T.Admissible) (hX : IsLevyProcess T X P) (n : ℕ) :
    Tendsto (fun h => clipDifference P X h n) (𝓝[>] 0) (𝓝 0) := by
  have hmass : Tendsto (fun h => mass P X h) (𝓝[>] 0)
      (𝓝 (2 * T.β + ∫ r, weight r ∂T.π)) := by
    simpa only [mass, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul] using
      tendsto_exp_weight hT hX 0
  let B : ℝ := 2 * T.β + (∫ r, weight r ∂T.π) + 1
  have hmB : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), mass P X h < B :=
    (tendsto_order.1 hmass).2 B (lt_add_one _)
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have hlin : ContinuousAt (fun ε : ℝ => (n : ℝ) * ε) 0 := by fun_prop
  change Tendsto (fun ε : ℝ => (n : ℝ) * ε) (𝓝 0) (𝓝 ((n : ℝ) * 0)) at hlin
  have hlin' : Tendsto (fun ε : ℝ => (n : ℝ) * ε) (𝓝 0) (𝓝 0) := by simpa using hlin
  have hexp := (Real.continuous_exp.tendsto 0).comp hlin'
  have hc : Tendsto (fun ε : ℝ => (Real.exp ((n : ℝ) * ε) - 1) * B) (𝓝 0) (𝓝 0) := by
    simpa using (hexp.sub_const 1).mul_const B
  have hc' : Tendsto (fun ε : ℝ => (Real.exp ((n : ℝ) * ε) - 1) * B)
      (𝓝[>] 0) (𝓝 0) := hc.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (Real.exp ((n : ℝ) * ε) - 1) * B < δ / 2 :=
    (tendsto_order.1 hc').2 (δ / 2) (half_pos hδ)
  have hevpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hsmall⟩ := (hevpos.and hev).exists
  have htail : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), tailBound P X h n ε < δ / 2 :=
    (tendsto_order.1 (tendsto_tailBound hT hX n hε)).2 (δ / 2) (half_pos hδ)
  filter_upwards [Eventually.of_forall fun h => clipDifference_bound hX h n hε.le,
    hmB, htail] with h hb hm ht
  rw [dist_zero_right]
  calc
    |clipDifference P X h n| ≤ (Real.exp ((n : ℝ) * ε) - 1) * mass P X h +
        tailBound P X h n ε := hb
    _ < δ / 2 + δ / 2 := by
      have hmn : mass P X h ≤ B := hm.le
      have hcn : 0 ≤ Real.exp ((n : ℝ) * ε) - 1 := by
        rw [sub_nonneg, Real.one_le_exp_iff]
        positivity
      have hmul : (Real.exp ((n : ℝ) * ε) - 1) * mass P X h ≤
          (Real.exp ((n : ℝ) * ε) - 1) * B := mul_le_mul_of_nonneg_left hmn hcn
      linarith
    _ = δ := by ring

private lemma tendsto_clip_weight (hT : T.Admissible) (hX : IsLevyProcess T X P) (n : ℕ) :
    Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ * ∫ ω,
      clip (DLoc.eval h (X ω)) ^ n * weight (DLoc.eval h (X ω)) ∂P)
      (𝓝[>] 0) (𝓝 (2 * T.β + ∫ r, Real.exp (-(n : ℝ) * r) * weight r ∂T.π)) := by
  have hsum := (tendsto_exp_weight hT hX n).add (tendsto_clipDifference hT hX n)
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [] with h
  unfold clipDifference
  ring

private noncomputable def upoint (y : ℝ) : Set.Icc (0 : ℝ) 1 := ⟨clip y, clip_mem y⟩

private noncomputable def evalPair (P : Measure Ω) (X : Ω → DLoc) (h : ℝ≥0)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  (h : ℝ)⁻¹ * ∫ ω, g (upoint (DLoc.eval h (X ω))) * weight (DLoc.eval h (X ω)) ∂P

private noncomputable def jumpPair (T : LevyTriple) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  2 * T.β * g ⟨1, by norm_num⟩ + ∫ r, g (upoint r) * weight r ∂T.π

private lemma integrable_upoint_eval (hX : IsLevyProcess T X P) (h : ℝ≥0)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Integrable (fun ω => g (upoint (DLoc.eval h (X ω))) * weight (DLoc.eval h (X ω))) P := by
  apply (integrable_weight_eval hX h).bdd_mul (c := ‖g‖)
  · exact (g.continuous.measurable.comp (continuous_clip.measurable.subtype_mk.comp
      ((DLoc.measurable_eval h).comp hX.measurable))).aestronglyMeasurable
  · filter_upwards [] with ω
    exact g.norm_coe_le_norm _

private lemma integrable_upoint_pi (hT : T.Admissible) (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Integrable (fun r => g (upoint r) * weight r) T.π := by
  apply (integrable_weight_pi hT).bdd_mul (c := ‖g‖)
  · exact (g.continuous.measurable.comp continuous_clip.measurable.subtype_mk).aestronglyMeasurable
  · filter_upwards [] with r
    exact g.norm_coe_le_norm _

private lemma evalPair_add (hX : IsLevyProcess T X P) (h : ℝ≥0)
    (g k : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    evalPair P X h (g + k) = evalPair P X h g + evalPair P X h k := by
  unfold evalPair
  simp only [ContinuousMap.add_apply, add_mul]
  rw [integral_add (integrable_upoint_eval hX h g) (integrable_upoint_eval hX h k)]
  ring

private lemma jumpPair_add (hT : T.Admissible) (g k : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    jumpPair T (g + k) = jumpPair T g + jumpPair T k := by
  unfold jumpPair
  simp only [ContinuousMap.add_apply, add_mul]
  rw [integral_add (integrable_upoint_pi hT g) (integrable_upoint_pi hT k)]
  ring

private noncomputable def unitX : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (ContinuousMap.id ℝ).restrict (Set.Icc 0 1)

omit [IsProbabilityMeasure P] in
private lemma evalPair_const_mul (h : ℝ≥0) (c : ℝ)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    evalPair P X h (c • g) = c * evalPair P X h g := by
  unfold evalPair
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  simp_rw [show ∀ ω, c * g (upoint (DLoc.eval h (X ω))) * weight (DLoc.eval h (X ω)) =
    c * (g (upoint (DLoc.eval h (X ω))) * weight (DLoc.eval h (X ω))) from fun _ => by ring]
  rw [integral_const_mul]
  ring

private lemma jumpPair_const_mul (c : ℝ)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) : jumpPair T (c • g) = c * jumpPair T g := by
  unfold jumpPair
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  simp_rw [show ∀ r, c * g (upoint r) * weight r = c * (g (upoint r) * weight r) from
    fun _ => by ring]
  rw [integral_const_mul]
  ring

private lemma tendsto_evalPair_pow (hT : T.Admissible) (hX : IsLevyProcess T X P) (n : ℕ) :
    Tendsto (fun h => evalPair P X h (unitX ^ n)) (𝓝[>] 0) (𝓝 (jumpPair T (unitX ^ n))) := by
  have ht := tendsto_clip_weight hT hX n
  have htarget : jumpPair T (unitX ^ n) =
      2 * T.β + ∫ r, Real.exp (-(n : ℝ) * r) * weight r ∂T.π := by
    unfold jumpPair
    simp only [ContinuousMap.pow_apply]
    have hone : unitX ⟨1, by norm_num⟩ = (1 : ℝ) := by rfl
    rw [hone, one_pow, mul_one]
    apply congrArg (fun z : ℝ => 2 * T.β + z)
    apply integral_congr_ae
    filter_upwards [ae_pi_pos hT] with r hr
    change clip r ^ n * weight r = _
    rw [clip_pow_eq_exp n hr.le]
  rw [htarget]
  apply ht.congr'
  filter_upwards [] with h
  rfl

private lemma tendsto_evalPair_polynomial (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (p : Polynomial ℝ) :
    Tendsto (fun h => evalPair P X h (Polynomial.toContinuousMapOnAlgHom (Set.Icc 0 1) p))
      (𝓝[>] 0) (𝓝 (jumpPair T (Polynomial.toContinuousMapOnAlgHom (Set.Icc 0 1) p))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      convert hp.add hq using 1
      · ext h
        rw [map_add]
        exact evalPair_add hX h _ _
      · rw [map_add, jumpPair_add hT]
  | monomial n c =>
      have hm : Polynomial.toContinuousMapOnAlgHom (Set.Icc (0 : ℝ) 1) (Polynomial.monomial n c) =
          c • unitX ^ n := by
        ext x
        simp [Polynomial.toContinuousMapOn_apply, unitX]
      rw [hm]
      simp_rw [evalPair_const_mul, jumpPair_const_mul]
      exact (tendsto_evalPair_pow hT hX n).const_mul c

private lemma tendsto_evalPair_of_mem_polynomialFunctions (hT : T.Admissible)
    (hX : IsLevyProcess T X P) {g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hg : g ∈ polynomialFunctions (Set.Icc 0 1)) :
    Tendsto (fun h => evalPair P X h g) (𝓝[>] 0) (𝓝 (jumpPair T g)) := by
  change g ∈ (polynomialFunctions (R := ℝ) (Set.Icc 0 1) : Set C(Set.Icc (0 : ℝ) 1, ℝ)) at hg
  rw [polynomialFunctions_coe] at hg
  obtain ⟨p, rfl⟩ := hg
  exact tendsto_evalPair_polynomial hT hX p

private lemma evalPair_sub_bound (hX : IsLevyProcess T X P) (h : ℝ≥0)
    (g k : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    |evalPair P X h g - evalPair P X h k| ≤ ‖g - k‖ * mass P X h := by
  have hiG := integrable_upoint_eval hX h g
  have hiK := integrable_upoint_eval hX h k
  have hb := norm_integral_le_of_norm_le ((integrable_weight_eval hX h).const_mul ‖g - k‖)
    (f := fun ω => (g (upoint (DLoc.eval h (X ω))) - k (upoint (DLoc.eval h (X ω)))) *
      weight (DLoc.eval h (X ω))) (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg _)]
        exact mul_le_mul_of_nonneg_right ((g - k).norm_coe_le_norm _) (weight_nonneg _))
  rw [integral_const_mul] at hb
  unfold evalPair mass
  rw [← mul_sub, ← integral_sub hiG hiK]
  simp_rw [← sub_mul]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (NNReal.zero_le_coe))]
  convert mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (NNReal.zero_le_coe)) using 1; ring

private lemma jumpPair_sub_bound (hT : T.Admissible) (g k : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    |jumpPair T g - jumpPair T k| ≤ ‖g - k‖ * jumpPair T 1 := by
  have hiG := integrable_upoint_pi hT g
  have hiK := integrable_upoint_pi hT k
  have hb := norm_integral_le_of_norm_le ((integrable_weight_pi hT).const_mul ‖g - k‖)
    (f := fun r => (g (upoint r) - k (upoint r)) * weight r)
    (Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (weight_nonneg _)]
      exact mul_le_mul_of_nonneg_right ((g - k).norm_coe_le_norm _) (weight_nonneg _))
  unfold jumpPair
  simp only [ContinuousMap.one_apply, mul_one, one_mul]
  rw [show 2 * T.β * g ⟨1, by norm_num⟩ + (∫ r, g (upoint r) * weight r ∂T.π) -
      (2 * T.β * k ⟨1, by norm_num⟩ + ∫ r, k (upoint r) * weight r ∂T.π) =
    2 * T.β * (g ⟨1, by norm_num⟩ - k ⟨1, by norm_num⟩) +
      ((∫ r, g (upoint r) * weight r ∂T.π) - ∫ r, k (upoint r) * weight r ∂T.π) by ring,
    ← integral_sub hiG hiK]
  simp_rw [← sub_mul]
  rw [integral_const_mul] at hb
  have hβ : 0 ≤ 2 * T.β := mul_nonneg (by norm_num) hT.beta_nonneg
  have hfirst : |2 * T.β * (g - k) ⟨1, by norm_num⟩| ≤
      ‖g - k‖ * (2 * T.β) := by
    rw [abs_mul, abs_of_nonneg hβ]
    simpa only [Real.norm_eq_abs, mul_comm] using
      mul_le_mul_of_nonneg_left ((g - k).norm_coe_le_norm _) hβ
  calc
    |2 * T.β * (g - k) ⟨1, by norm_num⟩ +
        (∫ r, (g (upoint r) - k (upoint r)) * weight r ∂T.π)| ≤
        |2 * T.β * (g - k) ⟨1, by norm_num⟩| +
        |∫ r, (g (upoint r) - k (upoint r)) * weight r ∂T.π| := abs_add_le _ _
    _ ≤ ‖g - k‖ * (2 * T.β) + ‖g - k‖ * ∫ r, weight r ∂T.π :=
      add_le_add hfirst hb
    _ = ‖g - k‖ * (2 * T.β + ∫ r, weight r ∂T.π) := by ring

private lemma tendsto_evalPair (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Tendsto (fun h => evalPair P X h g) (𝓝[>] 0) (𝓝 (jumpPair T g)) := by
  let m : ℝ := jumpPair T 1
  let B : ℝ := m + 1
  have hm : jumpPair T 1 = 2 * T.β + ∫ r, weight r ∂T.π := by
    unfold jumpPair
    simp
  have hm0 : 0 ≤ m := by
    rw [show m = 2 * T.β + ∫ r, weight r ∂T.π from hm]
    exact add_nonneg (mul_nonneg (by norm_num) hT.beta_nonneg)
      (integral_nonneg fun r => weight_nonneg r)
  have hmass : Tendsto (fun h => mass P X h) (𝓝[>] 0) (𝓝 m) := by
    change Tendsto (fun h => mass P X h) (𝓝[>] 0) (𝓝 (jumpPair T 1))
    rw [hm]
    simpa only [mass, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul] using
      tendsto_exp_weight hT hX 0
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨η, hη, hηbound⟩ := exists_pos_mul_lt (show 0 < δ / 3 by positivity) (B + m)
  obtain ⟨p, hp, hgp⟩ := Metric.mem_closure_iff.mp
    (continuousMap_mem_polynomialFunctions_closure 0 1 g) η hη
  have hgp' : ‖g - p‖ < η := by simpa only [dist_eq_norm] using hgp
  have hpg : ‖p - g‖ < η := by simpa only [norm_sub_rev] using hgp'
  have hp' := tendsto_evalPair_of_mem_polynomialFunctions hT hX hp
  have hpclose : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), dist (evalPair P X h p) (jumpPair T p) < δ / 3 :=
    (Metric.tendsto_nhds.mp hp') (δ / 3) (by positivity)
  have hmB : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), mass P X h < B :=
    (tendsto_order.1 hmass).2 B (lt_add_one _)
  filter_upwards [hpclose, hmB] with h hpclose hmB
  have he₁ := evalPair_sub_bound hX h g p
  have he₂ := jumpPair_sub_bound hT p g
  calc
    dist (evalPair P X h g) (jumpPair T g) ≤ dist (evalPair P X h g) (evalPair P X h p) +
        dist (evalPair P X h p) (jumpPair T p) + dist (jumpPair T p) (jumpPair T g) :=
      dist_triangle4 _ _ _ _
    _ ≤ ‖g - p‖ * mass P X h + δ / 3 + ‖p - g‖ * m := by
      rw [dist_eq_norm, Real.norm_eq_abs, dist_eq_norm, Real.norm_eq_abs]
      exact add_le_add (add_le_add he₁ hpclose.le) he₂
    _ ≤ η * B + δ / 3 + η * m := by
      have hmn : mass P X h ≤ B := hmB.le
      have hmass0 : 0 ≤ mass P X h := mul_nonneg (inv_nonneg.mpr (NNReal.zero_le_coe))
        (integral_nonneg fun ω => weight_nonneg _)
      exact add_le_add (add_le_add
        (mul_le_mul hgp'.le hmn hmass0 hη.le)
        le_rfl) (mul_le_mul_of_nonneg_right hpg.le hm0)
    _ < δ := by
      have hsum : η * B + η * m = η * (B + m) := by ring
      linarith

private noncomputable def testFunction {b : ℝ → ℝ} (hb : Continuous b) {a L : ℝ}
    (ha : 0 < a) (hzero : ∀ x ≤ a, b x = 0) (hlim : Tendsto b atTop (𝓝 L)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun := Function.update (fun v : Set.Icc (0 : ℝ) 1 => b (-Real.log (v : ℝ)) /
    (1 - (v : ℝ)) ^ 2) ⟨0, by norm_num⟩ L
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro v
    by_cases hv0 : v = ⟨0, by norm_num⟩
    · subst v
      rw [continuousAt_update_same]
      have hcoe : Tendsto (fun z : Set.Icc (0 : ℝ) 1 => (z : ℝ))
          (𝓝[≠] ⟨0, by norm_num⟩) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact lt_of_le_of_ne z.property.1 (by
            intro heq
            apply hz
            apply Subtype.ext
            exact heq.symm)
      have hlog : Tendsto (fun z : Set.Icc (0 : ℝ) 1 => -Real.log (z : ℝ))
          (𝓝[≠] ⟨0, by norm_num⟩) atTop :=
        tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hcoe)
      have hden : Tendsto (fun z : Set.Icc (0 : ℝ) 1 => (1 - (z : ℝ)) ^ 2)
          (𝓝[≠] ⟨0, by norm_num⟩) (𝓝 1) := by
        have hc : Continuous fun z : Set.Icc (0 : ℝ) 1 => (1 - (z : ℝ)) ^ 2 := by fun_prop
        have hd : Tendsto (fun z : Set.Icc (0 : ℝ) 1 => (1 - (z : ℝ)) ^ 2)
            (𝓝[≠] ⟨0, by norm_num⟩) (𝓝 ((1 - (0 : ℝ)) ^ 2)) :=
          (hc.tendsto ⟨0, by norm_num⟩).mono_left nhdsWithin_le_nhds
        rwa [sub_zero, one_pow] at hd
      have hq := (hlim.comp hlog).div hden (by norm_num : (1 : ℝ) ≠ 0)
      rw [div_one] at hq
      exact hq
    · by_cases hv1 : (v : ℝ) = 1
      · have hthreshold : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
        have heq : (Function.update (fun z : Set.Icc (0 : ℝ) 1 => b (-Real.log (z : ℝ)) /
            (1 - (z : ℝ)) ^ 2) ⟨0, by norm_num⟩ L) =ᶠ[𝓝 v] fun _ => 0 := by
          filter_upwards [continuous_subtype_val.continuousAt.eventually
            (lt_mem_nhds (show Real.exp (-a) < (v : ℝ) by rw [hv1]; exact hthreshold))] with z hz
          have hz0 : z ≠ ⟨0, by norm_num⟩ := by
            intro heq0
            rw [heq0] at hz
            exact (Real.exp_pos (-a)).not_gt hz
          rw [Function.update_of_ne hz0]
          have hlog : -Real.log (z : ℝ) ≤ a := by
            have hl := (Real.lt_log_iff_exp_lt ((Real.exp_pos (-a)).trans hz)).mpr hz
            linarith
          rw [hzero _ hlog]
          simp
        exact continuousAt_const.congr_of_eventuallyEq heq
      · have hlog : ContinuousAt (fun z : Set.Icc (0 : ℝ) 1 => -Real.log (z : ℝ)) v :=
          (ContinuousAt.log continuous_subtype_val.continuousAt (by
            intro heq
            apply hv0
            apply Subtype.ext
            exact heq)).neg
        have hden : ContinuousAt (fun z : Set.Icc (0 : ℝ) 1 => (1 - (z : ℝ)) ^ 2) v := by
          fun_prop
        have hraw : ContinuousAt (fun z : Set.Icc (0 : ℝ) 1 => b (-Real.log (z : ℝ)) /
            (1 - (z : ℝ)) ^ 2) v :=
          (ContinuousAt.comp (g := b) hb.continuousAt hlog).div hden (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hv1)))
        apply hraw.congr_of_eventuallyEq
        filter_upwards [eventually_ne_nhds hv0] with z hz
        exact Function.update_of_ne hz _ _

private lemma testFunction_apply_mul_weight {b : ℝ → ℝ} (hb : Continuous b) {a L : ℝ}
    (ha : 0 < a) (hzero : ∀ x ≤ a, b x = 0) (hlim : Tendsto b atTop (𝓝 L)) (y : ℝ) :
    testFunction hb ha hzero hlim (upoint y) * weight y = b y := by
  have hclip0 : 0 < clip y := lt_min (Real.exp_pos _) zero_lt_one
  have hup : upoint y ≠ ⟨0, by norm_num⟩ := by
    intro heq
    have := congrArg Subtype.val heq
    exact hclip0.ne' this
  change Function.update (fun v : Set.Icc (0 : ℝ) 1 => b (-Real.log (v : ℝ)) /
    (1 - (v : ℝ)) ^ 2) ⟨0, by norm_num⟩ L (upoint y) * weight y = b y
  rw [Function.update_of_ne hup]
  by_cases hy : 0 < y
  · have he : Real.exp (-y) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)
    have hd : (1 - Real.exp (-y)) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr he.ne')
    change b (-Real.log (clip y)) / (1 - clip y) ^ 2 * weight y = b y
    rw [clip_eq_exp_of_nonneg hy.le, Real.log_exp, neg_neg]
    unfold weight
    rw [show (Real.exp (-y) - 1) ^ 2 = (1 - Real.exp (-y)) ^ 2 by ring]
    exact div_mul_cancel₀ _ hd
  · have hy' : y ≤ 0 := le_of_not_gt hy
    change b (-Real.log (clip y)) / (1 - clip y) ^ 2 * weight y = b y
    rw [clip_eq_one_of_nonpos hy', Real.log_one, neg_zero, hzero y (hy'.trans ha.le)]
    simp

end SmallTime

/-- For `b` continuous, zero on `(-∞, a]` with `a > 0` and convergent at infinity,
`h⁻¹ E[b(X_h)]` tends to `∫ b dπ` as `h ↓ 0`. -/
theorem tendsto_inv_mul_integral_eval (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {b : ℝ → ℝ} (hb : Continuous b) {a L : ℝ} (ha : 0 < a) (hzero : ∀ x ≤ a, b x = 0)
    (hlim : Tendsto b atTop (𝓝 L)) :
    Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ * ∫ ω, b (DLoc.eval h (X ω)) ∂P) (𝓝[>] 0)
      (𝓝 (∫ r, b r ∂T.π)) := by
  let g := SmallTime.testFunction hb ha hzero hlim
  have hpair := SmallTime.tendsto_evalPair hT hX g
  have htarget : SmallTime.jumpPair T g = ∫ r, b r ∂T.π := by
    have hg1 : g ⟨1, by norm_num⟩ = 0 := by
      have hne : (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ≠ ⟨0, by norm_num⟩ := by
        intro heq
        have hc := congrArg Subtype.val heq
        norm_num at hc
      change Function.update (fun v : Set.Icc (0 : ℝ) 1 => b (-Real.log (v : ℝ)) /
        (1 - (v : ℝ)) ^ 2) ⟨0, by norm_num⟩ L ⟨1, by norm_num⟩ = 0
      rw [Function.update_of_ne hne]
      simp
    unfold SmallTime.jumpPair
    rw [hg1, mul_zero, zero_add]
    apply integral_congr_ae
    filter_upwards [SmallTime.ae_pi_pos hT] with r hr
    exact SmallTime.testFunction_apply_mul_weight hb ha hzero hlim r
  rw [htarget] at hpair
  apply hpair.congr'
  filter_upwards [] with h
  unfold SmallTime.evalPair
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ω
  exact SmallTime.testFunction_apply_mul_weight hb ha hzero hlim _

end LevyMaps
