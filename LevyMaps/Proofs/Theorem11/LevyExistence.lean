module

public import LevyMaps.Statements.Definitions
public import BGW.Probability.Levy.Convolution
public import BGW.Probability.Levy.CadlagLaw
public import BGW.Probability.CompoundPoisson
public import BGW.Probability.LaplaceContinuity
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Proof of the existence of the Lévy process
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod
open Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal Topology
open BGW.Probability
open BGW.Probability.Levy

private lemma ae_pos_of_measure_Iic_zero {μ : Measure ℝ} (h : μ (Iic (0 : ℝ)) = 0) :
    ∀ᵐ r ∂μ, 0 < r := by
  have h' : ∀ᵐ r ∂μ, r ∉ Iic (0 : ℝ) := measure_eq_zero_iff_ae_notMem.mp h
  filter_upwards [h'] with r hr
  exact not_le.mp hr

/-- There is a positive point at which the Lévy measure has no atom. -/
private lemma exists_pos_notAtom (T : LevyTriple) (hT : T.Admissible) :
    ∃ a : ℝ, 0 < a ∧ T.π {a} = 0 := by
  classical
  let S : ℕ → Set ℝ := fun n => {r : ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ min r (r ^ 2)}
  have hS_fin (n : ℕ) : T.π (S n) < ∞ :=
    hT.integrable_min.measure_ge_lt_top (by positivity)
  have hS_cnt (n : ℕ) : {r : ℝ | r ∈ S n ∧ 0 < T.π {r}}.Countable := by
    let As : {r : ℝ // r ∈ S n} → Set ℝ := fun r => {r.1}
    have hmble : ∀ r, MeasurableSet (As r) := fun r => measurableSet_singleton r.1
    have hdisj : Pairwise (fun x y => Disjoint (As x) (As y)) := fun x y hne => by
      change Disjoint (As x) (As y)
      rw [Set.disjoint_singleton]
      intro hxy
      exact hne (Subtype.ext hxy)
    have hunion : (⋃ r : {r : ℝ // r ∈ S n}, As r) = S n := by
      ext r
      simp [As]
    have hfin_top : T.π (⋃ r : {r : ℝ // r ∈ S n}, As r) ≠ ∞ := by
      rw [hunion]
      exact (hS_fin n).ne
    have hc := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top
      (μ := T.π) hmble hdisj hfin_top
    have hsub : {r : ℝ | r ∈ S n ∧ 0 < T.π {r}} =
        Subtype.val '' {r : {r : ℝ // r ∈ S n} | 0 < T.π {r.1}} := by
      ext r
      constructor
      · rintro ⟨hrS, hrpos⟩
        exact ⟨⟨r, hrS⟩, hrpos, rfl⟩
      · rintro ⟨x, hxpos, rfl⟩
        exact ⟨x.2, hxpos⟩
    rw [hsub]
    exact hc.image Subtype.val
  have hAll : {r : ℝ | 0 < r ∧ 0 < T.π {r}}.Countable := by
    refine (countable_iUnion hS_cnt).mono ?_
    intro r hr
    obtain ⟨hrpos, hratom⟩ := hr
    have hminpos : 0 < min r (r ^ 2) := lt_min hrpos (sq_pos_of_pos hrpos)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hminpos
    exact mem_iUnion.mpr ⟨n, hn.le, hratom⟩
  have hnotcount : ¬ (Ioi (0 : ℝ)).Countable := by
    intro h
    have hle : Cardinal.mk (Ioi (0 : ℝ)) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr h
    rw [Cardinal.mk_Ioi_real 0] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  by_contra h
  push Not at h
  have hsub : Ioi (0 : ℝ) ⊆ {r : ℝ | 0 < r ∧ 0 < T.π {r}} := by
    intro r hr
    refine ⟨hr, ?_⟩
    have hne : T.π {r} ≠ 0 := h r hr
    exact bot_lt_iff_ne_bot.mpr hne
  exact hnotcount (hAll.mono hsub)

/-- The Lévy measure integrates the identity on `(a, ∞)` for every positive `a`. -/
private lemma integrable_id_restrict_Ioi {T : LevyTriple} (hT : T.Admissible) {a : ℝ}
    (ha : 0 < a) :
    Integrable (fun r : ℝ => r) (T.π.restrict (Ioi a)) := by
  let C : ℝ := max 1 a⁻¹
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  have hInt : Integrable (fun r : ℝ => C * min r (r ^ 2)) (T.π.restrict (Ioi a)) :=
    (hT.integrable_min.const_mul C).mono_measure Measure.restrict_le_self
  refine hInt.mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hrpos : 0 < r := ha.trans hr
  have hf_nonneg : 0 ≤ min r (r ^ 2) := le_min hrpos.le (sq_nonneg r)
  have hbound : r ≤ C * min r (r ^ 2) := by
    by_cases hr1 : r ≤ 1
    · have hmin : min r (r ^ 2) = r ^ 2 := by
        exact min_eq_right (by nlinarith [hrpos, hr1, mul_nonneg hrpos.le (sub_nonneg.mpr hr1)])
      rw [hmin]
      have hle : r ≤ a⁻¹ * r ^ 2 := by
        calc
          r = a⁻¹ * (a * r) := by field_simp [ha.ne']
          _ ≤ a⁻¹ * (r * r) := by
            gcongr
            exact le_of_lt hr
          _ = a⁻¹ * r ^ 2 := by ring
      calc
        r ≤ a⁻¹ * r ^ 2 := hle
        _ ≤ C * r ^ 2 := by
          gcongr
          exact le_max_right 1 a⁻¹
    · push Not at hr1
      have hmin : min r (r ^ 2) = r := min_eq_left (by nlinarith [hr1])
      rw [hmin]
      calc
        r = 1 * r := by ring
        _ ≤ C * r := by gcongr; exact le_max_left 1 a⁻¹
  simpa only [Real.norm_of_nonneg hrpos.le] using hbound

/-- Scaling the Lévy measure by `a` preserves the `min 1 (y^2)` integrability condition. -/
private lemma integrable_min_scaleMeasure {T : LevyTriple} (hT : T.Admissible) {a : ℝ}
    (_ha : 0 < a) :
    Integrable (fun y : ℝ => min 1 (y ^ 2)) (T.π.map (fun r : ℝ => r / a)) := by
  let C : ℝ := max 1 ((a⁻¹) ^ 2)
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  have hInt : Integrable (fun r : ℝ => C * min r (r ^ 2)) T.π :=
    hT.integrable_min.const_mul C
  have hcomp : Integrable (fun r : ℝ => min 1 ((r / a) ^ 2)) T.π := by
    refine hInt.mono' (by fun_prop : Continuous (fun r : ℝ => min 1 ((r / a) ^ 2))).aestronglyMeasurable ?_
    filter_upwards [ae_pos_of_measure_Iic_zero hT.measure_Iic_zero] with r hr
    have hf_nonneg : 0 ≤ min r (r ^ 2) := le_min hr.le (sq_nonneg r)
    have hbound : min 1 ((r / a) ^ 2) ≤ C * min r (r ^ 2) := by
      by_cases hr1 : r ≤ 1
      · have hmin : min r (r ^ 2) = r ^ 2 := by
          exact min_eq_right (by nlinarith [hr, hr1, mul_nonneg hr.le (sub_nonneg.mpr hr1)])
        rw [hmin]
        calc
          min 1 ((r / a) ^ 2) ≤ (r / a) ^ 2 := min_le_right _ _
          _ = (a⁻¹) ^ 2 * r ^ 2 := by
            rw [div_eq_mul_inv, mul_pow]
            ring
          _ ≤ C * r ^ 2 := by
            gcongr
            exact le_max_right 1 ((a⁻¹) ^ 2)
      · push Not at hr1
        have hmin : min r (r ^ 2) = r := min_eq_left (by nlinarith [hr1])
        rw [hmin]
        calc
          min 1 ((r / a) ^ 2) ≤ 1 := min_le_left _ _
          _ ≤ r := by linarith
          _ = 1 * r := by ring
          _ ≤ C * r := by gcongr; exact le_max_left 1 ((a⁻¹) ^ 2)
    simpa only [Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg _))] using hbound
  exact (integrable_map_measure (g := fun y : ℝ => min 1 (y ^ 2))
    (by fun_prop : Continuous (fun y : ℝ => min 1 (y ^ 2))).aestronglyMeasurable
    (by fun_prop : Measurable fun r : ℝ => r / a).aemeasurable).mpr hcomp


/-- The rescaled Lévy triple used to avoid a possible atom at `1`. -/
private noncomputable def scaledTriple (T : LevyTriple) (a : ℝ) (ha : 0 < a) :
    RealLevyTriple where
  b := (T.d - ∫ r in Ioi a, r ∂T.π) / a
  σ := ⟨Real.sqrt (2 * T.β) / a, div_nonneg (Real.sqrt_nonneg _) ha.le⟩
  Pi := T.π.map (fun r : ℝ => r / a)

/-- The rescaled jump measure lives on the nonnegative half-line. -/
private lemma scaledTriple_supp {T : LevyTriple} (hT : T.Admissible) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ y ∂(scaledTriple T a ha).Pi, 0 ≤ y := by
  change ∀ᵐ y ∂(T.π.map (fun r : ℝ => r / a)), 0 ≤ y
  rw [ae_map_iff (by fun_prop : Measurable fun r : ℝ => r / a).aemeasurable measurableSet_Ici]
  filter_upwards [ae_pos_of_measure_Iic_zero hT.measure_Iic_zero] with r hr
  exact div_nonneg hr.le ha.le

/-- The rescaled triple is valid whenever `a > 0` is not an atom of the Lévy measure. -/
private lemma scaledTriple_valid {T : LevyTriple} (hT : T.Admissible) {a : ℝ} (ha : 0 < a)
    (hπa : T.π {a} = 0) :
    IsValidRealLevyTriple (scaledTriple T a ha) := by
  have h0 : T.π ({0} : Set ℝ) = 0 := by
    have hsub : ({0} : Set ℝ) ⊆ Iic 0 := by
      intro x hx
      rw [mem_singleton_iff] at hx
      subst x
      simp
    exact measure_mono_null hsub hT.measure_Iic_zero
  refine ⟨?_, ?_, ?_, integrable_min_scaleMeasure hT ha⟩
  · change (T.π.map (fun r : ℝ => r / a)) {0} = 0
    rw [Measure.map_apply (by fun_prop : Measurable fun r : ℝ => r / a)
      (measurableSet_singleton 0)]
    have hpre : (fun r : ℝ => r / a) ⁻¹' ({0} : Set ℝ) = {0} := by
      ext r
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        field_simp [ha.ne'] at h
        simpa using h
      · intro h
        simp [h]
    rw [hpre]
    exact h0
  · change (T.π.map (fun r : ℝ => r / a)) {-1} = 0
    rw [Measure.map_apply (by fun_prop : Measurable fun r : ℝ => r / a)
      (measurableSet_singleton (-1))]
    have hpre : (fun r : ℝ => r / a) ⁻¹' ({-1} : Set ℝ) = {-a} := by
      ext r
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        field_simp [ha.ne'] at h
        linarith
      · intro h
        rw [h]
        field_simp [ha.ne']
    rw [hpre]
    have hsub : ({-a} : Set ℝ) ⊆ Iic 0 := by
      intro x hx
      rw [mem_singleton_iff] at hx
      subst x
      simp [ha.le]
    exact measure_mono_null hsub hT.measure_Iic_zero
  · change (T.π.map (fun r : ℝ => r / a)) {1} = 0
    rw [Measure.map_apply (by fun_prop : Measurable fun r : ℝ => r / a)
      (measurableSet_singleton 1)]
    have hpre : (fun r : ℝ => r / a) ⁻¹' ({1} : Set ℝ) = {a} := by
      ext r
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        field_simp [ha.ne'] at h
        linarith
      · intro h
        rw [h]
        field_simp [ha.ne']
    rw [hpre]
    exact hπa

/-- The compensation cutoff `y 1_{[-1,1]}(y)`. -/
private noncomputable def compensation (y : ℝ) : ℝ :=
  Set.indicator (Icc (-1 : ℝ) 1) id y

/-- The real Laplace jump integrand `e^{-s y} - 1 + s y 1_{[-1,1]}(y)`. -/
private noncomputable def realJumpTerm (s y : ℝ) : ℝ :=
  Real.exp (-(s * y)) - 1 + s * compensation y

private lemma measurable_realJumpTerm (s : ℝ) : Measurable (realJumpTerm s) := by
  unfold realJumpTerm compensation
  have h1 : Measurable (fun y : ℝ => Real.exp (-(s * y)) - 1) :=
    (by fun_prop : Measurable fun y : ℝ => Real.exp (-(s * y))).sub measurable_const
  have h2 : Measurable (fun y : ℝ => s * Set.indicator (Icc (-1 : ℝ) 1) id y) :=
    measurable_const.mul (measurable_id.indicator measurableSet_Icc)
  exact h1.add h2

private lemma abs_realJumpTerm_le {s : ℝ} (hs : 0 ≤ s) {y : ℝ} (hy : 0 ≤ y) :
    |realJumpTerm s y| ≤ max 1 (s ^ 2 * (s + 2)) * min 1 (y ^ 2) := by
  unfold realJumpTerm compensation
  by_cases hy1 : y ≤ 1
  · have hmin : min 1 (y ^ 2) = y ^ 2 := by
      apply min_eq_right
      nlinarith [hy, hy1, mul_nonneg hy (sub_nonneg.mpr hy1)]
    have hmem : y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hy1⟩
    rw [indicator_of_mem hmem, hmin]
    simp only [id_eq]
    by_cases hsy : s * y ≤ 1
    · have hx : |-(s * y)| ≤ 1 := by
        rw [abs_of_nonpos (by nlinarith [hs, hy])]
        nlinarith [hsy]
      have h := Real.abs_exp_sub_one_sub_id_le hx
      have heq : Real.exp (-(s * y)) - 1 + s * y = Real.exp (-(s * y)) - 1 - (-(s * y)) := by
        ring
      rw [heq]
      calc
        |Real.exp (-(s * y)) - 1 - (-(s * y))| ≤ (-(s * y)) ^ 2 := h
        _ = s ^ 2 * y ^ 2 := by ring
        _ ≤ max 1 (s ^ 2 * (s + 2)) * y ^ 2 := by
          have hs2 : s ^ 2 ≤ max 1 (s ^ 2 * (s + 2)) := by
            have h1 : s ^ 2 ≤ s ^ 2 * (s + 2) := by nlinarith [sq_nonneg s, hs]
            exact h1.trans (le_max_right _ _)
          exact mul_le_mul_of_nonneg_right hs2 (sq_nonneg y)
    · push Not at hsy
      have hypos : 0 < y := by nlinarith [hs, hy, hsy]
      have hspos : 0 < s := by nlinarith [hs, hy, hsy]
      have hexp_le : Real.exp (-(s * y)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs, hy])
      have hexp_abs : |Real.exp (-(s * y)) - 1| ≤ 1 := by
        have hpos := Real.exp_pos (-(s * y))
        rw [abs_of_nonpos (show Real.exp (-(s * y)) - 1 ≤ 0 by linarith)]
        linarith
      have htri : |Real.exp (-(s * y)) - 1 + s * y| ≤ 2 + s := by
        calc
          |Real.exp (-(s * y)) - 1 + s * y|
              ≤ |Real.exp (-(s * y)) - 1| + |s * y| := abs_add_le _ _
          _ ≤ 1 + s * y := by
            have h2 : |s * y| = s * y := by
              rw [abs_mul, abs_of_nonneg hs, abs_of_nonneg hy]
            rw [h2]
            linarith
          _ ≤ 1 + s * 1 := by
            have hsy_le : s * y ≤ s * 1 := mul_le_mul_of_nonneg_left hy1 hs
            linarith
          _ = 1 + s := by ring
          _ ≤ 2 + s := by linarith
      have hle : 2 + s ≤ max 1 (s ^ 2 * (s + 2)) * y ^ 2 := by
        have h1 : 1 < s ^ 2 * y ^ 2 := by
          nlinarith [hsy, sq_pos_of_pos hspos, sq_pos_of_pos hypos]
        have h2 : s ^ 2 * (s + 2) ≤ max 1 (s ^ 2 * (s + 2)) := le_max_right _ _
        have h3 : s + 2 ≤ s ^ 2 * (s + 2) * y ^ 2 := by
          have hpos : 0 < s + 2 := by linarith
          nlinarith [h1, hpos]
        have h4 : s ^ 2 * (s + 2) * y ^ 2 ≤ max 1 (s ^ 2 * (s + 2)) * y ^ 2 := by
          have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
          gcongr
        linarith
      exact htri.trans hle
  · push Not at hy1
    have hmin : min 1 (y ^ 2) = 1 := min_eq_left (by nlinarith [hy1] )
    have hnot : y ∉ Icc (-1 : ℝ) 1 := by
      intro hmem
      exact hy1.not_ge hmem.2
    rw [indicator_of_notMem hnot, hmin, mul_one, mul_zero, add_zero]
    have hexp_le : Real.exp (-(s * y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs, hy])
    have htri : |Real.exp (-(s * y)) - 1| ≤ 1 := by
      have hpos := Real.exp_pos (-(s * y))
      rw [abs_of_nonpos (show Real.exp (-(s * y)) - 1 ≤ 0 by linarith)]
      linarith
    exact htri.trans (le_max_left (1 : ℝ) (s ^ 2 * (s + 2)))

private lemma integrable_realJumpTerm {π : Measure ℝ}
    (hπ : Integrable (fun y : ℝ => min 1 (y ^ 2)) π)
    (hsupp : ∀ᵐ y ∂π, 0 ≤ y) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (realJumpTerm s) π := by
  let C : ℝ := max 1 (s ^ 2 * (s + 2))
  refine (hπ.const_mul C).mono' (measurable_realJumpTerm s).aestronglyMeasurable ?_
  filter_upwards [hsupp] with y hy
  calc
    ‖realJumpTerm s y‖ = |realJumpTerm s y| := Real.norm_eq_abs _
    _ ≤ C * min 1 (y ^ 2) := abs_realJumpTerm_le hs hy

/-- The real Laplace exponent of a real Lévy triple. -/
private noncomputable def realExponent (data : RealLevyTriple) (s : ℝ) : ℝ :=
  -data.b * s + ((data.σ : ℝ) ^ 2 / 2) * s ^ 2 +
    ∫ y, realJumpTerm s y ∂data.Pi

/-- Rescaling a triple by `a` and then multiplying the path by `a` preserves the Laplace
exponent. -/
private lemma realExponent_scaledTriple {T : LevyTriple} (hT : T.Admissible)
    {a : ℝ} (ha : 0 < a) {l : ℝ} (hl : 0 ≤ l) :
    realExponent (scaledTriple T a ha) (a * l) = T.psi l := by
  let data := scaledTriple T a ha
  let C : ℝ := ∫ r in Ioi a, r ∂T.π
  have hInt_r : Integrable (fun r : ℝ => r) (T.π.restrict (Ioi a)) :=
    integrable_id_restrict_Ioi hT ha
  have hInt_kernel : Integrable (fun r : ℝ => LevyKernel.kernel (l * r)) T.π :=
    LevyKernel.integrable_kernel_mul hl
      ((ae_pos_of_measure_Iic_zero hT.measure_Iic_zero).mono fun r hr => hr.le)
      hT.integrable_min
  have hI_map : (∫ y, realJumpTerm (a * l) y ∂data.Pi) =
      ∫ r, realJumpTerm (a * l) (r / a) ∂T.π := by
    change (∫ y, realJumpTerm (a * l) y ∂(T.π.map (fun r : ℝ => r / a))) = _
    exact integral_map (by fun_prop : Measurable fun r : ℝ => r / a).aemeasurable
      (measurable_realJumpTerm (a * l)).aestronglyMeasurable
  have hpt : ∀ᵐ r ∂T.π, realJumpTerm (a * l) (r / a) =
      LevyKernel.kernel (l * r) - l * r * Set.indicator (Ioi a) (fun _ => (1 : ℝ)) r := by
    filter_upwards [ae_pos_of_measure_Iic_zero hT.measure_Iic_zero] with r hr
    unfold realJumpTerm compensation
    have harg : -((a * l) * (r / a)) = -(l * r) := by
      field_simp [ha.ne']
    rw [harg]
    by_cases hra : r ≤ a
    · have hmem : r / a ∈ Icc (-1 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · have : 0 ≤ r / a := div_nonneg hr.le ha.le
          linarith
        · rw [div_le_one ha]
          exact hra
      have hnot : r ∉ Ioi a := by simp [not_lt.mpr hra]
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot]
      simp only [id_eq]
      unfold LevyKernel.kernel
      have hcoeff : (a * l) * (r / a) = l * r := by
        field_simp [ha.ne']
      rw [hcoeff]
      ring
    · push Not at hra
      have hnot : r / a ∉ Icc (-1 : ℝ) 1 := by
        intro hmem
        have hle : r ≤ a := by
          have := hmem.2
          rwa [div_le_one ha] at this
        exact hra.not_ge hle
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem (show r ∈ Ioi a from hra)]
      unfold LevyKernel.kernel
      ring
  have hInt_extra :
      Integrable (fun r : ℝ => l * r * Set.indicator (Ioi a) (fun _ => (1 : ℝ)) r) T.π := by
    have hfun : (fun r : ℝ => l * r * Set.indicator (Ioi a) (fun _ => (1 : ℝ)) r) =
        Set.indicator (Ioi a) (fun r : ℝ => l * r) := by
      funext r
      by_cases h : r ∈ Ioi a <;> simp [h]
    rw [hfun, integrable_indicator_iff measurableSet_Ioi]
    exact hInt_r.const_mul l
  have hI_split : (∫ r, realJumpTerm (a * l) (r / a) ∂T.π) =
      (∫ r, LevyKernel.kernel (l * r) ∂T.π) - l * C := by
    rw [integral_congr_ae hpt, integral_sub hInt_kernel hInt_extra]
    congr 1
    have hfun : (fun r : ℝ => l * r * Set.indicator (Ioi a) (fun _ => (1 : ℝ)) r) =
        Set.indicator (Ioi a) (fun r : ℝ => l * r) := by
      funext r
      by_cases h : r ∈ Ioi a <;> simp [h]
    rw [hfun, integral_indicator measurableSet_Ioi, integral_const_mul]
  unfold realExponent LevyTriple.psi LaplaceExponent.tripletExponent
    LaplaceExponent.jumpPart
  change -data.b * (a * l) + ((data.σ : ℝ) ^ 2 / 2) * (a * l) ^ 2 +
      (∫ y, realJumpTerm (a * l) y ∂data.Pi) =
    -T.d * l + T.β * l ^ 2 + ∫ r, LevyKernel.kernel (l * r) ∂T.π
  rw [hI_map, hI_split]
  have hb : data.b * (a * l) = (T.d - C) * l := by
    change ((T.d - C) / a) * (a * l) = (T.d - C) * l
    field_simp [ha.ne']
  have hσ : ((data.σ : ℝ) ^ 2 / 2) * (a * l) ^ 2 = T.β * l ^ 2 := by
    change ((Real.sqrt (2 * T.β) / a) ^ 2 / 2) * (a * l) ^ 2 = T.β * l ^ 2
    rw [div_pow, Real.sq_sqrt (by nlinarith [hT.beta_nonneg])]
    field_simp [ha.ne']
  have hneg : -data.b * (a * l) = -((T.d - C) * l) := by
    rw [neg_mul, hb]
  rw [hneg, hσ]
  ring


private noncomputable def jumpTerm (u y : ℝ) : ℂ :=
  Complex.exp (Complex.I * u * y) - 1 -
    Set.indicator (Icc (-1 : ℝ) 1) (fun z => Complex.I * u * z) y

private theorem measurable_jumpTerm (u : ℝ) : Measurable (jumpTerm u) := by
  unfold jumpTerm
  exact (by fun_prop : Measurable (fun y : ℝ => Complex.exp (Complex.I * u * y) - 1)).sub
    (Measurable.indicator (by fun_prop) measurableSet_Icc)

private theorem norm_jumpTerm_le (u y M : ℝ) (hu : |u| ≤ M) :
    ‖jumpTerm u y‖ ≤ (2 + 3 * M ^ 2) * min 1 (y ^ 2) := by
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  have hexp : ‖Complex.exp (Complex.I * u * y)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hsub : ‖Complex.exp (Complex.I * u * y) - 1‖ ≤ 2 := by
    simpa [hexp, one_add_one_eq_two] using norm_sub_le (Complex.exp (Complex.I * u * y)) (1 : ℂ)
  have hz : ‖Complex.I * (u : ℂ) * (y : ℂ)‖ = |u| * |y| := by
    simp
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · have hys : y ^ 2 ≤ 1 := by
      nlinarith [hy.1, hy.2, mul_nonneg (show 0 ≤ y + 1 by linarith [hy.1])
        (show 0 ≤ 1 - y by linarith [hy.2])]
    have hnormsq : ‖Complex.I * (u : ℂ) * y‖ ^ 2 ≤ M ^ 2 * y ^ 2 := by
      rw [hz, mul_pow, sq_abs y]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) hu 2) (sq_nonneg y)
    rw [jumpTerm, indicator_of_mem hy, min_eq_right hys]
    by_cases hsmall : ‖Complex.I * (u : ℂ) * y‖ ≤ 1
    · exact (Complex.norm_exp_sub_one_sub_id_le hsmall).trans (hnormsq.trans (by nlinarith))
    · have hlarge : 1 ≤ ‖Complex.I * (u : ℂ) * y‖ := (le_of_not_ge hsmall)
      calc
        _ ≤ ‖Complex.exp (Complex.I * u * y) - 1‖ + ‖Complex.I * (u : ℂ) * y‖ :=
          norm_sub_le _ _
        _ ≤ 3 * ‖Complex.I * (u : ℂ) * y‖ ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (norm_nonneg
            (Complex.I * (u : ℂ) * (y : ℂ)))]
        _ ≤ _ := by nlinarith
  · have hyabs : 1 ≤ |y| := by
      by_contra! h
      exact hy ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2.le]⟩
    have hys : 1 ≤ y ^ 2 := by nlinarith [sq_abs y]
    rw [jumpTerm, indicator_of_notMem hy, sub_zero, min_eq_left hys, mul_one]
    exact hsub.trans (by nlinarith [sq_nonneg M])

private theorem integrable_jumpTerm {πμ : Measure ℝ}
    (hπμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) πμ) (u : ℝ) :
    Integrable (jumpTerm u) πμ :=
  (hπμ.const_mul (2 + 3 * |u| ^ 2)).mono' (measurable_jumpTerm u).aestronglyMeasurable
    (ae_of_all _ fun y => norm_jumpTerm_le u y |u| le_rfl)

private def cutoff (n : ℕ) : Set ℝ :=
  {y | ((n : ℝ) + 1)⁻¹ < min 1 (y ^ 2)}

private theorem measurableSet_cutoff (n : ℕ) : MeasurableSet (cutoff n) :=
  measurableSet_lt measurable_const (by fun_prop)

private theorem finite_cutoff {πμ : Measure ℝ}
    (hπμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) πμ) (n : ℕ) :
    IsFiniteMeasure (πμ.restrict (cutoff n)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact hπμ.measure_gt_lt_top (by positivity)⟩

private theorem tendsto_cutoff_integral {πμ : Measure ℝ}
    (hπμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) πμ) (u : ℝ) :
    Tendsto (fun n => ∫ y in cutoff n, jumpTerm u y ∂πμ) atTop
      (𝓝 (∫ y, jumpTerm u y ∂πμ)) := by
  have hj := integrable_jumpTerm hπμ u
  simp_rw [← integral_indicator (measurableSet_cutoff _)]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖jumpTerm u y‖)
    (fun n => (hj.indicator (measurableSet_cutoff n)).aestronglyMeasurable) hj.norm ?_ ?_
  · intro n
    refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ cutoff n
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, norm_zero]
      exact norm_nonneg _
  · refine ae_of_all _ fun y => ?_
    by_cases hy : y = 0
    · subst y
      have h0 : jumpTerm u 0 = 0 := by simp [jumpTerm]
      have hcut (n : ℕ) : (cutoff n).indicator (jumpTerm u) 0 = 0 := by
        by_cases hn : (0 : ℝ) ∈ cutoff n
        · rw [indicator_of_mem hn, h0]
        · exact indicator_of_notMem hn _
      simp only [hcut, h0]
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · have hpos : 0 < min 1 (y ^ 2) := lt_min zero_lt_one (sq_pos_of_ne_zero hy)
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
            (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
      exact tendsto_const_nhds.congr' <| (hinv.eventually (eventually_lt_nhds hpos)).mono
        fun n hn => (indicator_of_mem (show y ∈ cutoff n from hn) _).symm

private theorem charFun_eq_integral (μ : Measure ℝ) (u : ℝ) :
    charFun μ u = ∫ y, Complex.exp (Complex.I * u * y) ∂μ := by
  rw [charFun_apply_real]
  congr 1
  funext y
  congr 1
  ring

private theorem integrable_jumpExp (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    Integrable (fun y : ℝ => Complex.exp (Complex.I * u * y)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  simp [Complex.norm_exp]

private theorem finite_convPow (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) :
    IsFiniteMeasure (convPow μ k) := by
  induction k with
  | zero => rw [convPow_zero]; infer_instance
  | succ k ih => rw [convPow_succ]; infer_instance

private theorem charFun_convPow (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) (k : ℕ) :
    charFun (convPow μ k) u = charFun μ u ^ k := by
  induction k with
  | zero => simp [convPow_zero]
  | succ k ih =>
    have := finite_convPow μ k
    rw [convPow_succ, charFun_conv, ih, pow_succ]

private theorem charFun_compoundPoisson (J : FiniteMeasure ℝ) (u : ℝ) :
    charFun (compoundPoisson J : Measure ℝ) u =
      Complex.exp (∫ y, (Complex.exp (Complex.I * u * y) - 1) ∂(J : Measure ℝ)) := by
  have hi := integrable_jumpExp (compoundPoisson J : Measure ℝ) u
  rw [coe_compoundPoisson_eq_sum_convPow] at hi
  rw [charFun_eq_integral, coe_compoundPoisson_eq_sum_convPow, integral_sum_measure hi]
  have hterm (k : ℕ) :
      (∫ y, Complex.exp (Complex.I * u * y) ∂
        (ENNReal.ofReal (Real.exp (-(J.mass : ℝ)) / (k.factorial : ℝ)) •
          convPow (J : Measure ℝ) k)) =
        Complex.exp (-(J.mass : ℂ)) *
          (charFun (J : Measure ℝ) u ^ k / (k.factorial : ℂ)) := by
    rw [integral_smul_measure, ← charFun_eq_integral, charFun_convPow,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_natCast]
    ring
  rw [tsum_congr hterm, tsum_mul_left,
    (NormedSpace.expSeries_div_hasSum_exp (charFun (J : Measure ℝ) u)).tsum_eq,
    ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add,
    integral_sub (integrable_jumpExp _ _) (integrable_const 1)]
  have hmass : (∫ _ : ℝ, (1 : ℂ) ∂(J : Measure ℝ)) = (J.mass : ℂ) := by
    rw [integral_const]
    simp [measureReal_def, ← FiniteMeasure.ennreal_mass, Complex.real_smul]
  rw [hmass, ← charFun_eq_integral]
  congr 1
  ring

private theorem compensation_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable compensation μ := by
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_id.indicator measurableSet_Icc).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · simpa [compensation, indicator_of_mem hy, abs_le] using hy
  · simp [compensation, indicator_of_notMem hy]

private theorem integral_jumpTerm_finite (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    (∫ y, jumpTerm u y ∂μ) =
      (∫ y, (Complex.exp (Complex.I * u * y) - 1) ∂μ) -
        Complex.I * u * (↑(∫ y, compensation y ∂μ) : ℂ) := by
  have hcomp (y : ℝ) :
      Set.indicator (Icc (-1 : ℝ) 1) (fun z => Complex.I * u * z) y =
        Complex.I * u * (compensation y : ℂ) := by
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · simp [compensation, indicator_of_mem hy]
    · simp [compensation, indicator_of_notMem hy]
  simp only [jumpTerm, hcomp]
  have h₁ : Integrable (fun y : ℝ => Complex.exp (Complex.I * u * y) - 1) μ :=
    (integrable_jumpExp μ u).sub (integrable_const 1)
  have h₂ : Integrable (fun y : ℝ => Complex.I * u * (compensation y : ℂ)) μ :=
    (compensation_integrable μ).ofReal.const_mul _
  rw [integral_sub h₁ h₂, integral_const_mul, integral_complex_ofReal]

private noncomputable def approximant (triple : RealLevyTriple)
    (hπ : Integrable (fun y : ℝ => min 1 (y ^ 2)) triple.Pi) (t : ℝ≥0) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  haveI := finite_cutoff hπ n
  let μ := triple.Pi.restrict (cutoff n)
  let J : FiniteMeasure ℝ := ⟨t • μ, inferInstance⟩
  let G := gaussianReal (t * triple.b) (t * triple.σ ^ 2)
  let P := compoundPoissonShift J (-(t * ∫ y, compensation y ∂μ))
  ⟨G.conv (P : Measure ℝ), inferInstance⟩

private theorem charFun_approximant (triple : RealLevyTriple)
    (hπ : Integrable (fun y : ℝ => min 1 (y ^ 2)) triple.Pi) (t : ℝ≥0) (n : ℕ) (u : ℝ) :
    charFun (approximant triple hπ t n : Measure ℝ) u =
      Complex.exp ((t : ℝ) * (-((1 / 2 : ℂ) * (triple.σ : ℝ) ^ 2 * (u : ℂ) ^ 2) +
        Complex.I * triple.b * u + ∫ y in cutoff n, jumpTerm u y ∂triple.Pi)) := by
  have := finite_cutoff hπ n
  let μ := triple.Pi.restrict (cutoff n)
  let J : FiniteMeasure ℝ := ⟨t • μ, inferInstance⟩
  have hJ : (J : Measure ℝ) = t • μ := rfl
  change charFun ((gaussianReal (t * triple.b) (t * triple.σ ^ 2)).conv
    (compoundPoissonShift J (-(t * ∫ y, compensation y ∂μ)) : Measure ℝ)) u = _
  rw [charFun_conv, charFun_gaussianReal, coe_compoundPoissonShift, charFun_map_add_const,
    charFun_compoundPoisson, hJ, ← Measure.coe_nnreal_smul, integral_smul_measure,
    ENNReal.coe_toReal, integral_jumpTerm_finite]
  simp only [← Complex.exp_add, Complex.real_smul, Real.inner_apply, Complex.ofReal_mul,
    Complex.ofReal_neg, NNReal.coe_mul, NNReal.coe_pow]
  congr 1
  dsimp only [μ]
  push_cast
  ring


private theorem tendsto_cutoff_integral_real {πμ : Measure ℝ}
    (hπμ : Integrable (fun y : ℝ => min 1 (y ^ 2)) πμ)
    (hsupp : ∀ᵐ y ∂πμ, 0 ≤ y) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => ∫ y in cutoff n, realJumpTerm s y ∂πμ) atTop
      (𝓝 (∫ y, realJumpTerm s y ∂πμ)) := by
  have hj := integrable_realJumpTerm hπμ hsupp hs
  simp_rw [← integral_indicator (measurableSet_cutoff _)]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖realJumpTerm s y‖)
    (fun n => (hj.indicator (measurableSet_cutoff n)).aestronglyMeasurable) hj.norm ?_ ?_
  · intro n
    refine ae_of_all _ fun y => ?_
    by_cases hy : y ∈ cutoff n
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, norm_zero]
      exact norm_nonneg _
  · refine ae_of_all _ fun y => ?_
    by_cases hy : y = 0
    · subst y
      have h0 : realJumpTerm s 0 = 0 := by simp [realJumpTerm, compensation]
      have hcut (n : ℕ) : (cutoff n).indicator (realJumpTerm s) 0 = 0 := by
        by_cases hn : (0 : ℝ) ∈ cutoff n
        · rw [indicator_of_mem hn, h0]
        · exact indicator_of_notMem hn _
      simp only [hcut, h0]
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · have hpos : 0 < min 1 (y ^ 2) := lt_min zero_lt_one (sq_pos_of_ne_zero hy)
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
            (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))
      exact tendsto_const_nhds.congr' <| (hinv.eventually (eventually_lt_nhds hpos)).mono
        fun n hn => (indicator_of_mem (show y ∈ cutoff n from hn) _).symm

private theorem integral_exp_neg_mul_approximant (data : RealLevyTriple)
    (hπ : Integrable (fun y : ℝ => min 1 (y ^ 2)) data.Pi)
    (hsupp : ∀ᵐ y ∂data.Pi, 0 ≤ y)
    (t : ℝ≥0) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x)) ∂(approximant data hπ t n : Measure ℝ) =
      Real.exp ((t : ℝ) * (-data.b * s + ((data.σ : ℝ) ^ 2 / 2) * s ^ 2 +
        ∫ y in cutoff n, realJumpTerm s y ∂data.Pi)) := by
  have := finite_cutoff hπ n
  let μ := data.Pi.restrict (cutoff n)
  let J : FiniteMeasure ℝ := ⟨t • μ, inferInstance⟩
  let d : ℝ := -((t : ℝ) * ∫ y, compensation y ∂μ)
  let G : Measure ℝ := gaussianReal (t * data.b) (t * data.σ ^ 2)
  let P : ProbabilityMeasure ℝ := compoundPoissonShift J d
  have hJ : (J : Measure ℝ) = t • μ := rfl
  change ∫ x, Real.exp (-(s * x)) ∂((G : Measure ℝ).conv (P : Measure ℝ)) = _
  have hμ_supp : ∀ᵐ x ∂μ, 0 ≤ x := ae_restrict_of_ae hsupp
  have hInt_μ_exp : Integrable (fun x : ℝ => Real.exp (-(s * x))) μ := by
    refine (integrable_const (1 : ℝ)).mono_nonneg
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-(s * x))).aestronglyMeasurable ?_ ?_
    · exact Eventually.of_forall fun x => (Real.exp_pos _).le
    · filter_upwards [hμ_supp] with x hx
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs hx))
  have hπ_Iio : data.Pi (Iio 0) = 0 := by
    have h := hsupp
    rw [ae_iff] at h
    have hset : {a : ℝ | ¬ (0 : ℝ) ≤ a} = Iio 0 := by
      ext x
      simp [not_le]
    rwa [hset] at h
  have hμ_Iio : μ (Iio 0) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iio]
    exact measure_mono_null Set.inter_subset_left hπ_Iio
  have hJ_Iio : (J : Measure ℝ) (Iio 0) = 0 := by
    rw [hJ, Measure.coe_nnreal_smul_apply]
    simp [hμ_Iio]
  have hInt_P : Integrable (fun x : ℝ => Real.exp (-(s * x))) (P : Measure ℝ) := by
    simpa [P] using integrable_exp_neg_mul_compoundPoissonShift J hJ_Iio d hs
  have hInt_G : Integrable (fun x : ℝ => Real.exp (-(s * x))) G := by
    have h := integrable_exp_mul_gaussianReal (μ := (t : ℝ) * data.b)
      (v := t * data.σ ^ 2) (-s)
    simpa only [neg_mul] using h
  have hInt_conv : Integrable (fun x : ℝ => Real.exp (-(s * x)))
      ((G : Measure ℝ).conv (P : Measure ℝ)) := by
    rw [integrable_conv_iff
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-(s * x))).aestronglyMeasurable]
    constructor
    · filter_upwards with x
      have hfac : (fun y : ℝ => Real.exp (-(s * (x + y)))) =
          fun y => Real.exp (-(s * x)) * Real.exp (-(s * y)) := by
        funext y
        rw [show -(s * (x + y)) = -(s * x) + -(s * y) by ring, Real.exp_add]
      rw [hfac]
      exact hInt_P.const_mul _
    · have hfun : (fun x : ℝ => ∫ y, ‖Real.exp (-(s * (x + y)))‖ ∂(P : Measure ℝ)) =
          fun x => Real.exp (-(s * x)) * ∫ y, Real.exp (-(s * y)) ∂(P : Measure ℝ) := by
        funext x
        simp_rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        have hfac : (fun y : ℝ => Real.exp (-(s * (x + y)))) =
            fun y => Real.exp (-(s * x)) * Real.exp (-(s * y)) := by
          funext y
          rw [show -(s * (x + y)) = -(s * x) + -(s * y) by ring, Real.exp_add]
        rw [hfac, integral_const_mul]
      rw [hfun]
      have h := hInt_G.const_mul (∫ y, Real.exp (-(s * y)) ∂(P : Measure ℝ))
      simpa [mul_comm] using h
  rw [integral_conv hInt_conv]
  have hinner (x : ℝ) :
      (∫ y, Real.exp (-(s * (x + y))) ∂(P : Measure ℝ)) =
        Real.exp (-(s * x)) * ∫ y, Real.exp (-(s * y)) ∂(P : Measure ℝ) := by
    have hfac : (fun y : ℝ => Real.exp (-(s * (x + y)))) =
        fun y => Real.exp (-(s * x)) * Real.exp (-(s * y)) := by
      funext y
      rw [show -(s * (x + y)) = -(s * x) + -(s * y) by ring, Real.exp_add]
    rw [hfac, integral_const_mul]
  simp_rw [hinner]
  rw [integral_mul_const]
  have hG_val : ∫ x, Real.exp (-(s * x)) ∂G =
      Real.exp ((t : ℝ) * (-data.b * s + ((data.σ : ℝ) ^ 2 / 2) * s ^ 2)) := by
    have hmgf := congrFun (mgf_id_gaussianReal (μ := (t : ℝ) * data.b)
      (v := t * data.σ ^ 2)) (-s)
    rw [mgf] at hmgf
    simp only [id_eq] at hmgf
    have hleft : (∫ x, Real.exp (-(s * x)) ∂G) =
        ∫ x, Real.exp (-s * x) ∂gaussianReal ((t : ℝ) * data.b) (t * data.σ ^ 2) := by
      change (∫ x, Real.exp (-(s * x))
        ∂gaussianReal ((t : ℝ) * data.b) (t * data.σ ^ 2)) = _
      congr 1
      funext x
      congr 1
      exact (neg_mul s x).symm
    rw [hleft, hmgf]
    congr 1
    simp only [NNReal.coe_mul, NNReal.coe_pow]
    ring
  have hP_val : ∫ x, Real.exp (-(s * x)) ∂(P : Measure ℝ) =
      Real.exp ((t : ℝ) * ∫ y in cutoff n, realJumpTerm s y ∂data.Pi) := by
    have hbase := integral_exp_neg_mul_compoundPoissonShift J hJ_Iio d hs
    change ∫ x, Real.exp (-(s * x)) ∂(compoundPoissonShift J d : Measure ℝ) = _
    rw [hbase]
    congr 1
    have hJeq : (J : Measure ℝ) = (t : ℝ≥0∞) • μ := by
      rw [hJ, Measure.coe_nnreal_smul]
    rw [hJeq, integral_smul_measure, ENNReal.coe_toReal]
    have hμ_exp_plus : Integrable (fun x : ℝ => Real.exp (-(s * x)) - 1) μ :=
      hInt_μ_exp.sub (integrable_const 1)
    have hμ_comp : Integrable (fun x : ℝ => s * compensation x) μ :=
      (compensation_integrable μ).const_mul s
    have hμ_real_eq :
        (∫ x, realJumpTerm s x ∂μ) =
          (∫ x, Real.exp (-(s * x)) - 1 ∂μ) + s * ∫ x, compensation x ∂μ := by
      unfold realJumpTerm
      rw [integral_add hμ_exp_plus hμ_comp, integral_const_mul]
    have hcut_eq : (∫ y in cutoff n, realJumpTerm s y ∂data.Pi) =
        ∫ x, realJumpTerm s x ∂μ := rfl
    rw [hcut_eq, hμ_real_eq]
    dsimp [d]
    ring
  rw [hG_val, hP_val, ← Real.exp_add]
  congr 1
  ring

private theorem semigroup_integral_exp {data : RealLevyTriple}
    (hvalid : IsValidRealLevyTriple data)
    {ν : ℝ≥0 → ProbabilityMeasure ℝ} (_hsg : IsContinuousConvolutionSemigroup ν)
    (hexp : HasLevyExponent data ν)
    (hsupp : ∀ᵐ y ∂data.Pi, 0 ≤ y) (t : ℝ≥0) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ => Real.exp (-s * x)) (ν t : Measure ℝ) ∧
      ∫ x, Real.exp (-s * x) ∂(ν t : Measure ℝ) =
        Real.exp ((t : ℝ) * realExponent data s) := by
  let approx : ℕ → ProbabilityMeasure ℝ := fun n => approximant data hvalid.2.2.2 t n
  have hchar : ∀ u : ℝ, Tendsto (fun n => charFun (approx n : Measure ℝ) u) atTop
      (𝓝 (charFun (ν t : Measure ℝ) u)) := by
    intro u
    have hlim : Tendsto (fun n => charFun (approx n : Measure ℝ) u) atTop
        (𝓝 (Complex.exp ((t : ℝ) * levyExponent data u))) := by
      simp only [approx, charFun_approximant]
      unfold levyExponent
      exact Complex.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds.add
          (tendsto_cutoff_integral hvalid.2.2.2 u)).const_mul ((t : ℝ) : ℂ))
    rw [hexp t u]
    exact hlim
  have hPQ : Tendsto approx atTop (𝓝 (ν t)) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    exact hchar
  have hL : ∀ r : ℝ, 0 < r → Tendsto
      (fun n => ∫ x, Real.exp (-r * x) ∂(approx n : Measure ℝ)) atTop
      (𝓝 (Real.exp ((t : ℝ) * realExponent data r))) := by
    intro r hr
    have hint (n : ℕ) :
        (∫ x, Real.exp (-r * x) ∂(approx n : Measure ℝ)) =
          Real.exp ((t : ℝ) * (-data.b * r + ((data.σ : ℝ) ^ 2 / 2) * r ^ 2 +
            ∫ y in cutoff n, realJumpTerm r y ∂data.Pi)) := by
      simpa only [neg_mul] using
        integral_exp_neg_mul_approximant data hvalid.2.2.2 hsupp t n hr.le
    simp only [hint]
    have hlim : Tendsto
        (fun n => Real.exp ((t : ℝ) * (-data.b * r + ((data.σ : ℝ) ^ 2 / 2) * r ^ 2 +
          ∫ y in cutoff n, realJumpTerm r y ∂data.Pi))) atTop
        (𝓝 (Real.exp ((t : ℝ) * (-data.b * r + ((data.σ : ℝ) ^ 2 / 2) * r ^ 2 +
          ∫ y, realJumpTerm r y ∂data.Pi)))) := by
      refine Real.continuous_exp.continuousAt.tendsto.comp ?_
      refine Tendsto.const_mul (t : ℝ) ?_
      exact tendsto_const_nhds.add (tendsto_cutoff_integral_real hvalid.2.2.2 hsupp hr.le)
    have hrhs : Real.exp ((t : ℝ) * realExponent data r) =
        Real.exp ((t : ℝ) * (-data.b * r + ((data.σ : ℝ) ^ 2 / 2) * r ^ 2 +
          ∫ y, realJumpTerm r y ∂data.Pi)) := rfl
    rwa [hrhs]
  exact BGW.Probability.laplace_eq_of_exponential_tendsto
    (Λ := fun r => (t : ℝ) * realExponent data r) hPQ hL hs


/-- Spatial scaling of a local càdlàg path. -/
private def scalePath (a : ℝ) (f : DLoc) : DLoc :=
  ⟨fun t => a * f.1 t, f.2.continuous_comp (continuous_const.mul continuous_id)⟩

private lemma measurable_scalePath (a : ℝ) : Measurable (scalePath a) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (scalePath a)
      (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp]
  change MeasurableSpace.comap (fun f : DLoc => DLoc.eval t (scalePath a f)) inferInstance ≤ _
  rw [show (fun f : DLoc => DLoc.eval t (scalePath a f)) =
      fun f : DLoc => a * DLoc.eval t f by
    funext f
    rfl]
  exact (measurable_const.mul (DLoc.measurable_eval t)).comap_le

/-- Independence is preserved when pushing a probability measure forward along a measurable map. -/
private lemma iIndepFun_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {g : Ω → Ω'} (hg : Measurable g) (hmap : ν = μ.map g)
    {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, Ω' → β i} (hf : ∀ i, Measurable (f i)) [IsProbabilityMeasure μ]
    (h : iIndepFun (fun i ω => f i (g ω)) μ) :
    iIndepFun f ν := by
  have hνprob : IsProbabilityMeasure ν := by
    rw [hmap]
    exact (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf i).aemeasurable)]
  have hF : Measurable (fun ω' : Ω' => fun i => f i ω') := measurable_pi_iff.mpr hf
  have hh := (iIndepFun_iff_map_fun_eq_pi_map
    (μ := μ) (f := fun i ω => f i (g ω))
    (fun i => ((hf i).comp hg).aemeasurable)).mp h
  calc
    ν.map (fun ω' i => f i ω') = (μ.map g).map (fun ω' i => f i ω') := by rw [hmap]
    _ = μ.map ((fun ω' i => f i ω') ∘ g) := Measure.map_map hF hg
    _ = μ.map (fun ω i => f i (g ω)) := rfl
    _ = Measure.pi (fun i => μ.map (fun ω => f i (g ω))) := hh
    _ = Measure.pi (fun i => ν.map (f i)) := by
      apply congrArg Measure.pi
      funext i
      rw [hmap, Measure.map_map (hf i) hg]
      rfl

theorem exists_isLevyProcess_aux {T : LevyTriple} (hT : T.Admissible) :
    ∃ P : Measure DLoc, IsProbabilityMeasure P ∧ IsLevyProcess T id P := by
  classical
  obtain ⟨a, ha, hπa⟩ := exists_pos_notAtom T hT
  let data := scaledTriple T a ha
  have hvalid : IsValidRealLevyTriple data := scaledTriple_valid hT ha hπa
  have hsupp : ∀ᵐ y ∂data.Pi, 0 ≤ y := scaledTriple_supp hT ha
  obtain ⟨ν, hsg, hexp⟩ := exists_levy_convolution_semigroup data hvalid
  have hadd : ∀ s t : ℝ≥0, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2) := by
    intro s t
    exact (hsg.2.1 s t).trans rfl
  obtain ⟨μ0, hzero, hind, hinc⟩ := exists_cadlag_convolution_law ν hsg.1 hadd hsg.2.2
  let P : Measure DLoc := (μ0 : Measure DLoc).map (scalePath a)
  have hPprob : IsProbabilityMeasure P := by
    rw [show P = (μ0 : Measure DLoc).map (scalePath a) from rfl]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_scalePath a).aemeasurable).mpr inferInstance
  have hs0 : MeasurableSet {x : ℝ | x = 0} := measurableSet_singleton 0
  have hstartμ : ∀ᵐ f ∂(μ0 : Measure DLoc), DLoc.eval 0 f = 0 := by
    rw [← ae_map_iff (DLoc.measurable_eval 0).aemeasurable hs0, hzero, ae_dirac_iff hs0]
  have h_eval (t : ℝ≥0) :
      (μ0 : Measure DLoc).map (fun p => DLoc.eval t p) = (ν t : Measure ℝ) := by
    have h := hinc 0 t bot_le
    have hae : (fun p : DLoc => p.1 t - p.1 0) =ᵐ[(μ0 : Measure DLoc)]
        fun p => DLoc.eval t p := by
      filter_upwards [hstartμ] with p hp
      have hp' : p.1 0 = 0 := hp
      simp [hp', DLoc.eval]
    rw [Measure.map_congr hae] at h
    simpa using h
  refine ⟨P, hPprob, ?_⟩
  refine ⟨measurable_id, ?_, ?_, ?_, ?_⟩
  · -- start
    have hsD : MeasurableSet {p : DLoc | DLoc.eval 0 p = 0} :=
      (DLoc.measurable_eval 0) (measurableSet_singleton (0 : ℝ))
    change ∀ᵐ p ∂((μ0 : Measure DLoc).map (scalePath a)), DLoc.eval 0 p = 0
    rw [ae_map_iff (measurable_scalePath a).aemeasurable hsD]
    filter_upwards [hstartμ] with f hf
    have hf' : f.1 0 = 0 := hf
    change DLoc.eval 0 (scalePath a f) = 0
    simp [scalePath, DLoc.eval, hf']
  · -- independent increments
    intro n t ht
    change iIndepFun (fun (i : Fin n) (p : DLoc) =>
        DLoc.eval (t i.succ) p - DLoc.eval (t i.castSucc) p)
      ((μ0 : Measure DLoc).map (scalePath a))
    refine iIndepFun_of_map (measurable_scalePath a) rfl
      (fun i => (DLoc.measurable_eval (t i.succ)).sub
        (DLoc.measurable_eval (t i.castSucc))) ?_
    have hbase := hind n t ht
    have hcomp : iIndepFun (fun (i : Fin n) (f : DLoc) =>
        a * (DLoc.eval (t i.succ) f - DLoc.eval (t i.castSucc) f)) (μ0 : Measure DLoc) :=
      hbase.comp (fun _ (x : ℝ) => a * x)
        (fun _ => measurable_const.mul measurable_id)
    refine hcomp.congr ?_
    intro i
    filter_upwards with f
    simp [scalePath, DLoc.eval]
    ring
  · -- stationary increments
    intro s t
    have hmap1 : (μ0 : Measure DLoc).map
        (fun f => DLoc.eval (s + t) f - DLoc.eval s f) = (ν t : Measure ℝ) := by
      have h := hinc s (s + t) (le_add_of_nonneg_right bot_le)
      have hsub : (s + t) - s = t := by
        rw [add_comm]
        exact add_tsub_cancel_right t s
      simpa [hsub, DLoc.eval] using h
    have hstatμ : IdentDistrib (fun f : DLoc => DLoc.eval (s + t) f - DLoc.eval s f)
        (fun f : DLoc => DLoc.eval t f) (μ0 : Measure DLoc) (μ0 : Measure DLoc) :=
      ⟨((DLoc.measurable_eval (s + t)).sub (DLoc.measurable_eval s)).aemeasurable,
        (DLoc.measurable_eval t).aemeasurable,
        hmap1.trans (h_eval t).symm⟩
    have hmul : Measurable (fun x : ℝ => a * x) := measurable_const.mul measurable_id
    have hscaled := hstatμ.comp hmul
    refine ⟨((DLoc.measurable_eval (s + t)).sub (DLoc.measurable_eval s)).aemeasurable,
      (DLoc.measurable_eval t).aemeasurable, ?_⟩
    change ((μ0 : Measure DLoc).map (scalePath a)).map
        (fun p : DLoc => DLoc.eval (s + t) p - DLoc.eval s p) =
      ((μ0 : Measure DLoc).map (scalePath a)).map (fun p : DLoc => DLoc.eval t p)
    have hmeas1 : Measurable (fun p : DLoc =>
        DLoc.eval (s + t) p - DLoc.eval s p) := by
      exact (DLoc.measurable_eval (s + t)).sub (DLoc.measurable_eval s)
    have hmeas2 : Measurable (fun p : DLoc => DLoc.eval t p) := DLoc.measurable_eval t
    rw [Measure.map_map hmeas1 (measurable_scalePath a),
      Measure.map_map hmeas2 (measurable_scalePath a)]
    have hfuneq1 : (fun f : DLoc =>
        DLoc.eval (s + t) (scalePath a f) - DLoc.eval s (scalePath a f)) =
        fun f : DLoc => a * (DLoc.eval (s + t) f - DLoc.eval s f) := by
      funext f
      simp [scalePath, DLoc.eval]
      ring
    have hfuneq2 : (fun f : DLoc => DLoc.eval t (scalePath a f)) =
        fun f : DLoc => a * DLoc.eval t f := by
      funext f
      simp [scalePath, DLoc.eval]
    simp only [Function.comp_def]
    rw [hfuneq1, hfuneq2]
    simpa only [Function.comp_def] using hscaled.map_eq
  · -- Laplace transform at time one
    intro l hl
    by_cases hl0 : l = 0
    · subst l
      constructor
      · have hconst : Integrable (fun _ : DLoc => (1 : ℝ)) P := integrable_const 1
        simpa only [neg_zero, zero_mul, Real.exp_zero, id_eq] using hconst
      · simp [LevyTriple.psi]
    · have hlpos : 0 < l := lt_of_le_of_ne hl (Ne.symm hl0)
      have hν := semigroup_integral_exp hvalid hsg hexp hsupp (1 : ℝ≥0)
        (show 0 < a * l by positivity)
      let e : ℝ → ℝ := fun x => Real.exp (-(a * l) * x)
      have he_cont : Continuous e := by
        dsimp [e]
        fun_prop
      have hInt_μ : Integrable (fun f : DLoc => e (DLoc.eval 1 f)) (μ0 : Measure DLoc) := by
        have hmap_int : Integrable e ((μ0 : Measure DLoc).map (DLoc.eval 1)) := by
          rw [h_eval 1]
          exact hν.1
        have hcomp := (integrable_map_measure (g := e) (μ := (μ0 : Measure DLoc))
          he_cont.aestronglyMeasurable (DLoc.measurable_eval 1).aemeasurable).mp hmap_int
        simpa only [Function.comp_def] using hcomp
      have hInt_μ_val : ∫ f, e (DLoc.eval 1 f) ∂(μ0 : Measure DLoc) = Real.exp (T.psi l) := by
        have hint := integral_map (μ := (μ0 : Measure DLoc)) (φ := DLoc.eval 1)
          (f := e) (DLoc.measurable_eval 1).aemeasurable he_cont.aestronglyMeasurable
        rw [← hint, h_eval 1, hν.2]
        congr 1
        rw [show ((1 : ℝ≥0) : ℝ) = 1 by norm_num, one_mul]
        exact realExponent_scaledTriple hT ha hl
      let g : DLoc → ℝ := fun p => Real.exp (-l * DLoc.eval 1 p)
      have hg_meas : Measurable g := by
        dsimp [g]
        exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-l * x)).measurable.comp
          (DLoc.measurable_eval 1)
      have hfun_eq : (fun f : DLoc => g (scalePath a f)) =
          fun f : DLoc => e (DLoc.eval 1 f) := by
        funext f
        dsimp [g, e, scalePath, DLoc.eval]
        congr 1
        ring
      have hInt_P : Integrable g P := by
        change Integrable g ((μ0 : Measure DLoc).map (scalePath a))
        rw [integrable_map_measure (g := g) (μ := (μ0 : Measure DLoc))
          hg_meas.aestronglyMeasurable (measurable_scalePath a).aemeasurable]
        simp only [Function.comp_def]
        rw [hfun_eq]
        exact hInt_μ
      have hInt_P_val : ∫ p, g p ∂P = Real.exp (T.psi l) := by
        change ∫ p, g p ∂((μ0 : Measure DLoc).map (scalePath a)) = _
        rw [integral_map (measurable_scalePath a).aemeasurable hg_meas.aestronglyMeasurable]
        rw [hfun_eq]
        exact hInt_μ_val
      exact ⟨hInt_P, hInt_P_val⟩

end LevyMaps
