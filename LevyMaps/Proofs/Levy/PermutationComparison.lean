module

public import LevyMaps.Proofs.Levy.PermutedCharFun
public import LevyMaps.Proofs.Levy.ProductCharFun
public import BGW.Probability.Feller.PathLawConvergence
public import BGW.Probability.WeakConvergence
public import BGW.Skorokhod.Measurable
public import BGW.Skorokhod.Restrict
public import BGW.Skorokhod.MeasurableJumps
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Comparison of two uniformly permuted rows
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval Topology BoundedContinuousFunction

private def extendRow (m m' : ℕ) (x : Fin m → ℝ) : Fin m' → ℝ :=
  fun i => if h : (i : ℕ) < m then x ⟨i, h⟩ else 0

private lemma sum_extendRow {m m' : ℕ} (hm : m ≤ m') (x : Fin m → ℝ) :
    ∑ i : Fin m', extendRow m m' x i = ∑ i : Fin m, x i := by
  classical
  rw [Finset.sum_fin_eq_sum_range (fun i : Fin m' => extendRow m m' x i)]
  rw [Finset.sum_fin_eq_sum_range (fun i : Fin m => x i)]
  have hcongr :
      (∑ i ∈ Finset.range m, if h : i < m then x ⟨i, h⟩ else 0) =
        (∑ i ∈ Finset.range m,
          if h : i < m' then extendRow m m' x ⟨i, h⟩ else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have him' : i < m' := lt_of_lt_of_le him hm
    simp [extendRow, him, him']
  rw [hcongr]
  rw [Finset.sum_subset (Finset.range_subset_range.mpr hm)]
  intro i hi hi'
  have him : ¬ i < m := by
    intro hlt
    exact hi' (Finset.mem_range.mpr hlt)
  have him' : i < m' := Finset.mem_range.mp hi
  simp [extendRow, him, him']

private lemma sum_sq_extendRow {m m' : ℕ} (hm : m ≤ m') (x : Fin m → ℝ) :
    ∑ i : Fin m', extendRow m m' x i ^ 2 = ∑ i : Fin m, x i ^ 2 := by
  have hfun : (fun i : Fin m' => extendRow m m' x i ^ 2) =
      extendRow m m' (fun i : Fin m => x i ^ 2) := by
    funext i
    unfold extendRow
    by_cases h : (i : ℕ) < m <;> simp [h]
  rw [hfun, sum_extendRow hm]

private lemma prod_extendRow_unitCharFun {H : ℝ → ℝ} (hH0 : unitCharFun H 0 = 1)
    {m m' : ℕ} (hm : m ≤ m') (x : Fin m → ℝ) :
    ∏ i : Fin m', unitCharFun H (extendRow m m' x i) =
      ∏ i : Fin m, unitCharFun H (x i) := by
  classical
  rw [Finset.prod_fin_eq_prod_range
    (fun i : Fin m' => unitCharFun H (extendRow m m' x i))]
  rw [Finset.prod_fin_eq_prod_range (fun i : Fin m => unitCharFun H (x i))]
  have hcongr :
      (∏ i ∈ Finset.range m, if h : i < m then unitCharFun H (x ⟨i, h⟩) else 1) =
        (∏ i ∈ Finset.range m,
          if h : i < m' then unitCharFun H (extendRow m m' x ⟨i, h⟩) else 1) := by
    apply Finset.prod_congr rfl
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have him' : i < m' := lt_of_lt_of_le him hm
    simp [extendRow, him, him']
  rw [hcongr]
  rw [Finset.prod_subset (Finset.range_subset_range.mpr hm)]
  intro i hi hi'
  have him : ¬ i < m := by
    intro hlt
    exact hi' (Finset.mem_range.mpr hlt)
  have him' : i < m' := Finset.mem_range.mp hi
  simp [extendRow, him, him', hH0]

private lemma unitCharFun_zero (H : ℝ → ℝ) : unitCharFun H 0 = 1 := by
  simp [unitCharFun]

private lemma norm_unitCharFun_le_one (H : ℝ → ℝ) (x : ℝ) :
    ‖unitCharFun H x‖ ≤ 1 := by
  unfold unitCharFun
  have hpoint : ∀ v ∈ Set.uIoc (0 : ℝ) 1,
      ‖Complex.exp (((x * H v : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
    intro v _
    rw [Complex.norm_exp]
    simp
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  simpa using h

private lemma norm_prod_unitCharFun_le_one {J : Type*} [Fintype J]
    (H : ℝ → ℝ) (u : J → ℝ) :
    ‖∏ i, unitCharFun H (u i)‖ ≤ 1 := by
  refine (Finset.norm_prod_le Finset.univ (fun i => unitCharFun H (u i))).trans ?_
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    (fun i _ => norm_unitCharFun_le_one H (u i))

private lemma norm_cexp_sub_le {a b : ℝ} :
    ‖Complex.exp (((a : ℝ) : ℂ) * Complex.I) - Complex.exp (((b : ℝ) : ℂ) * Complex.I)‖ ≤
      |a - b| := by
  have h1 : Complex.exp (((a : ℝ) : ℂ) * Complex.I) - Complex.exp (((b : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((b : ℝ) : ℂ) * Complex.I) *
        (Complex.exp ((((a - b : ℝ) : ℂ) * Complex.I)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ =
      ‖Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1‖ := by rw [mul_comm]
  rw [h2]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

private lemma norm_exp_mul_sub_exp_mul_le {a b : ℝ} {p q : ℂ}
    (hp : ‖p‖ ≤ 1) :
    ‖Complex.exp (((a : ℝ) : ℂ) * Complex.I) * p -
        Complex.exp (((b : ℝ) : ℂ) * Complex.I) * q‖ ≤ |a - b| + ‖p - q‖ := by
  have hExp : ‖Complex.exp (((b : ℝ) : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I b
  have hEq :
      Complex.exp (((a : ℝ) : ℂ) * Complex.I) * p -
          Complex.exp (((b : ℝ) : ℂ) * Complex.I) * q =
        (Complex.exp (((a : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((b : ℝ) : ℂ) * Complex.I)) * p +
          Complex.exp (((b : ℝ) : ℂ) * Complex.I) * (p - q) := by
    ring
  rw [hEq]
  calc
    ‖(Complex.exp (((a : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((b : ℝ) : ℂ) * Complex.I)) * p +
        Complex.exp (((b : ℝ) : ℂ) * Complex.I) * (p - q)‖
        ≤ ‖(Complex.exp (((a : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((b : ℝ) : ℂ) * Complex.I)) * p‖ +
            ‖Complex.exp (((b : ℝ) : ℂ) * Complex.I) * (p - q)‖ := norm_add_le _ _
    _ = ‖Complex.exp (((a : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((b : ℝ) : ℂ) * Complex.I)‖ * ‖p‖ +
          ‖Complex.exp (((b : ℝ) : ℂ) * Complex.I)‖ * ‖p - q‖ := by
          rw [norm_mul, norm_mul]
    _ ≤ |a - b| * 1 + 1 * ‖p - q‖ := by
          exact add_le_add
            (mul_le_mul (norm_cexp_sub_le) hp (norm_nonneg _) (abs_nonneg _))
            (by rw [hExp])
    _ = |a - b| + ‖p - q‖ := by ring

private lemma markTest_measurable {J : Type*} [Fintype J] (t : J → I) (u : J → ℝ) :
    Measurable (markTest t u) := by
  unfold markTest
  refine Finset.measurable_sum Finset.univ ?_
  intro j _
  refine Measurable.mul measurable_const ?_
  refine Measurable.sub ?_ measurable_const
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma abs_step_le_one {v t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(if v ≤ t then (1 : ℝ) else 0) - t| ≤ 1 := by
  split_ifs with h
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos (by linarith : (0 : ℝ) - t ≤ 0)]
    linarith

private lemma abs_markTest_le {J : Type*} [Fintype J] (t : J → I) (u : J → ℝ) (v : ℝ) :
    |markTest t u v| ≤ ∑ j, |u j| := by
  unfold markTest
  calc
    |∑ j, u j * ((if v ≤ (t j : ℝ) then (1 : ℝ) else 0) - (t j : ℝ))|
        ≤ ∑ j, |u j * ((if v ≤ (t j : ℝ) then (1 : ℝ) else 0) - (t j : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |u j| * |(if v ≤ (t j : ℝ) then (1 : ℝ) else 0) - (t j : ℝ)| := by
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_mul]
    _ ≤ ∑ j, |u j| * 1 := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left
            (abs_step_le_one (t j).property.1 (t j).property.2) (abs_nonneg (u j))
    _ = ∑ j, |u j| := by simp

private lemma intervalIntegrable_of_measurable_bound {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ v, |f v| ≤ C) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := C) measure_Icc_lt_top.ne hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun v => by
    simpa [Real.norm_eq_abs] using hC v)

private lemma intervalIntegral_indicator_Iic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ v in (0 : ℝ)..1, (if v ≤ t then (1 : ℝ) else 0) = t := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  let s : Set ℝ := {v | v ≤ t}
  have hs : MeasurableSet s := measurableSet_Iic
  have hfun : (fun v : ℝ => if v ≤ t then (1 : ℝ) else 0) =
      s.indicator (fun _ => (1 : ℝ)) := by
    funext v
    by_cases hv : v ≤ t <;> simp [s, hv]
  rw [hfun]
  rw [integral_indicator_const (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (s := s) (e := (1 : ℝ)) hs]
  simp only [smul_eq_mul, mul_one]
  rw [measureReal_restrict_apply hs]
  have hset : s ∩ Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) t := by
    ext x
    constructor
    · rintro ⟨hx, h0, h1⟩
      exact ⟨h0, hx⟩
    · rintro ⟨h0, hx⟩
      exact ⟨hx, h0, hx.trans ht1⟩
  rw [hset, Real.volume_real_Ioc]
  simp [ht0]

private lemma intervalIntegral_markTest {J : Type*} [Fintype J] (t : J → I) (u : J → ℝ) :
    ∫ v in (0 : ℝ)..1, markTest t u v = 0 := by
  unfold markTest
  have hterm_int (j : J) :
      IntervalIntegrable
        (fun v : ℝ => u j * ((if v ≤ (t j : ℝ) then (1 : ℝ) else 0) - (t j : ℝ))) volume 0 1 := by
    apply intervalIntegrable_of_measurable_bound
    · exact measurable_const.mul
        ((Measurable.ite measurableSet_Iic measurable_const measurable_const).sub measurable_const)
    · intro v
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_step_le_one (t j).property.1 (t j).property.2) (abs_nonneg (u j))
  rw [intervalIntegral.integral_finsetSum (fun j _ => hterm_int j)]
  apply Finset.sum_eq_zero
  intro j _
  have ht0 : (0 : ℝ) ≤ (t j : ℝ) := (t j).property.1
  have ht1 : (t j : ℝ) ≤ 1 := (t j).property.2
  have hEq :
      (fun v : ℝ => u j * ((if v ≤ (t j : ℝ) then (1 : ℝ) else 0) - (t j : ℝ))) =
        fun v : ℝ => u j * (if v ≤ (t j : ℝ) then (1 : ℝ) else 0) - u j * (t j : ℝ) := by
    funext v
    ring
  rw [hEq]
  have hI1 : IntervalIntegrable
      (fun v : ℝ => u j * (if v ≤ (t j : ℝ) then (1 : ℝ) else 0)) volume 0 1 := by
    apply intervalIntegrable_of_measurable_bound
    · exact measurable_const.mul
        (Measurable.ite measurableSet_Iic measurable_const measurable_const)
    · intro v
      rw [abs_mul]
      have hle1 : |(if v ≤ (t j : ℝ) then (1 : ℝ) else 0)| ≤ 1 := by
        split_ifs <;> simp
      have := mul_le_mul_of_nonneg_left hle1 (abs_nonneg (u j))
      simpa using this
  have hI2 : IntervalIntegrable (fun _ : ℝ => u j * (t j : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  rw [intervalIntegral.integral_sub hI1 hI2]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral_indicator_Iic ht0 ht1]
  have hconst : ∫ v in (0 : ℝ)..1, u j * (t j : ℝ) = u j * (t j : ℝ) := by
    simp
  rw [hconst]
  ring

private lemma continuous_exp_sum_mul {J : Type*} [Fintype J] (u : J → ℝ) :
    Continuous (fun z : J → ℝ => Complex.exp (((∑ j, u j * z j : ℝ) : ℂ) * Complex.I)) := by
  apply Complex.continuous_exp.comp
  refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
  exact continuous_finsetSum Finset.univ (fun j _ => continuous_const.mul (continuous_apply j))

private structure RowPairData (K δ : ℝ) where
  m : ℕ
  m' : ℕ
  x : Fin m → ℝ
  y : Fin m' → ℝ
  hmm' : m ≤ m'
  hxsum : |∑ i, x i| ≤ K
  hysum : |∑ i, y i| ≤ K
  hxsq : ∑ i, x i ^ 2 ≤ K
  hysq : ∑ i, y i ^ 2 ≤ K
  hsumdiff : |∑ i, x i - ∑ i, y i| ≤ δ
  hsqdiff : |∑ i, x i ^ 2 - ∑ i, y i ^ 2| ≤ δ
  hentry : ∀ i : Fin m', |(if h : (i : ℕ) < m then x ⟨i, h⟩ else 0) - y i| ≤ δ

private lemma tendsto_zero_of_abs_le {f g : ℕ → ℝ} (hfg : ∀ n, |f n| ≤ g n)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have habs : Tendsto (fun n => |f n|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg (f n)) hfg hg
  simpa [tendsto_zero_iff_norm_tendsto_zero, Real.norm_eq_abs] using habs

private lemma tendsto_charFun_permutedPath_sub
    {s : Finset I} (u : s → ℝ)
    {m m' : ℕ → ℕ} {x : ∀ n, Fin (m n) → ℝ} {y : ∀ n, Fin (m' n) → ℝ}
    (hm : Tendsto m atTop atTop) (hm' : Tendsto m' atTop atTop)
    (hmm' : ∀ n, m n ≤ m' n)
    {K : ℝ} (hxsum : ∀ n, |∑ i, x n i| ≤ K) (hysum : ∀ n, |∑ i, y n i| ≤ K)
    (hxsq : ∀ n, ∑ i, x n i ^ 2 ≤ K) (hysq : ∀ n, ∑ i, y n i ^ 2 ≤ K)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (hδnonneg : ∀ n, 0 ≤ δ n)
    (hsumdiff : ∀ n, |∑ i, x n i - ∑ i, y n i| ≤ δ n)
    (hsqdiff : ∀ n, |∑ i, x n i ^ 2 - ∑ i, y n i ^ 2| ≤ δ n)
    (hentry : ∀ n (i : Fin (m' n)),
      |extendRow (m n) (m' n) (x n) i - y n i| ≤ δ n) :
    Tendsto (fun n =>
      (∫ p, Complex.exp (((∑ j : s, u j * permutedPath (x n) p j : ℝ) : ℂ) * Complex.I)
          ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m n)))))) -
      (∫ p, Complex.exp (((∑ j : s, u j * permutedPath (y n) p j : ℝ) : ℂ) * Complex.I)
          ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m' n))))))) atTop (𝓝 0) := by
  classical
  let t : s → I := fun j => j.1
  let H : ℝ → ℝ := markTest t u
  let M : ℝ := ∑ j : s, |u j|
  let A : ℝ := ∑ j : s, u j * (t j : ℝ)
  let x' : ∀ n, Fin (m' n) → ℝ := fun n => extendRow (m n) (m' n) (x n)
  have hHmeas : Measurable H := markTest_measurable t u
  have hHbound : ∀ v, |H v| ≤ M := abs_markTest_le t u
  have hHint : ∫ v in (0 : ℝ)..1, H v = 0 := intervalIntegral_markTest t u
  have hx'sq : ∀ n, ∑ i : Fin (m' n), x' n i ^ 2 ≤ K := by
    intro n
    rw [sum_sq_extendRow (hmm' n) (x n)]
    exact hxsq n
  have hsqdiff' : Tendsto
      (fun n => ∑ i : Fin (m' n), x' n i ^ 2 - ∑ i : Fin (m' n), y n i ^ 2) atTop (𝓝 0) := by
    have heq : (fun n => ∑ i : Fin (m' n), x' n i ^ 2 -
          ∑ i : Fin (m' n), y n i ^ 2) =
        fun n => ∑ i : Fin (m n), x n i ^ 2 - ∑ i : Fin (m' n), y n i ^ 2 := by
      funext n
      rw [sum_sq_extendRow (hmm' n) (x n)]
    rw [heq]
    exact tendsto_zero_of_abs_le hsqdiff hδ
  have hxy : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i : Fin (m' n), |x' n i - y n i| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδ ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn i => ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδnonneg n)] at hdist
    exact (hentry n i).trans hdist.le
  have hprod : Tendsto
      (fun n => ∏ i : Fin (m' n), unitCharFun H (x' n i) -
          ∏ i : Fin (m' n), unitCharFun H (y n i)) atTop (𝓝 0) :=
    tendsto_prod_unitCharFun_sub (H := H) hHmeas hHbound hHint (m := m') x' y
      hx'sq hysq hsqdiff' hxy
  rw [Metric.tendsto_atTop]
  intro η hη
  have hη4 : 0 < η / 4 := by linarith
  obtain ⟨Nchar, hNchar⟩ := exists_forall_norm_charFun_permutedPath_sub_le t u K hη4
  have hδA_event : ∀ᶠ n in atTop, δ n * |A| < η / 4 := by
    have ht : Tendsto (fun n => δ n * |A|) atTop (𝓝 0) := by
      simpa using hδ.mul_const |A|
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (η / 4) hη4
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (hδnonneg n) (abs_nonneg A))] at h
    exact h
  have hprod_event : ∀ᶠ n in atTop,
      ‖(∏ i : Fin (m' n), unitCharFun H (x' n i)) -
        (∏ i : Fin (m' n), unitCharFun H (y n i))‖ < η / 4 := by
    have ht : Tendsto
        (fun n => ‖(∏ i : Fin (m' n), unitCharFun H (x' n i)) -
          (∏ i : Fin (m' n), unitCharFun H (y n i))‖) atTop (𝓝 0) := by
      simpa using hprod.norm
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (η / 4) hη4
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    exact h
  obtain ⟨Nm, hNm⟩ := tendsto_atTop_atTop.mp hm Nchar
  obtain ⟨Nm', hNm'⟩ := tendsto_atTop_atTop.mp hm' Nchar
  obtain ⟨NdA, hNdA⟩ := Filter.eventually_atTop.mp hδA_event
  obtain ⟨Np, hNp⟩ := Filter.eventually_atTop.mp hprod_event
  refine ⟨Nm + Nm' + NdA + Np, fun n hn => ?_⟩
  have hNm_le : Nm ≤ n := by omega
  have hNm'_le : Nm' ≤ n := by omega
  have hNdA_le : NdA ≤ n := by omega
  have hNp_le : Np ≤ n := by omega
  let Cx : ℂ :=
    ∫ p, Complex.exp (((∑ j : s, u j * permutedPath (x n) p j : ℝ) : ℂ) * Complex.I)
      ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m n)))))
  let Cy : ℂ :=
    ∫ p, Complex.exp (((∑ j : s, u j * permutedPath (y n) p j : ℝ) : ℂ) * Complex.I)
      ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m' n)))))
  let Px : ℂ := ∏ i : Fin (m n), unitCharFun H (x n i)
  let Py : ℂ := ∏ i : Fin (m' n), unitCharFun H (y n i)
  let Px' : ℂ := ∏ i : Fin (m' n), unitCharFun H (x' n i)
  let Ex : ℂ := Complex.exp (((((∑ i : Fin (m n), x n i) * A) : ℝ) : ℂ) * Complex.I)
  let Ey : ℂ := Complex.exp (((((∑ i : Fin (m' n), y n i) * A) : ℝ) : ℂ) * Complex.I)
  have hPx_eq : Px' = Px :=
    prod_extendRow_unitCharFun (unitCharFun_zero H) (hmm' n) (x n)
  have hcharX : ‖Cx - Ex * Px‖ ≤ η / 4 := by
    simpa [Cx, Ex, Px, A, H, t, unitCharFun] using
      hNchar (m n) (hNm n hNm_le) (x n) (hxsum n) (hxsq n)
  have hcharY : ‖Cy - Ey * Py‖ ≤ η / 4 := by
    simpa [Cy, Ey, Py, A, H, t, unitCharFun] using
      hNchar (m' n) (hNm' n hNm'_le) (y n) (hysum n) (hysq n)
  have hmid : ‖Ex * Px - Ey * Py‖ < η / 2 := by
    have hδAn : δ n * |A| < η / 4 := hNdA n hNdA_le
    have hprodN : ‖Px' - Py‖ < η / 4 := hNp n hNp_le
    have hPx_norm : ‖Px‖ ≤ 1 := norm_prod_unitCharFun_le_one H (x n)
    have hPy_norm : ‖Py‖ ≤ 1 := norm_prod_unitCharFun_le_one H (y n)
    have hExp_mul := norm_exp_mul_sub_exp_mul_le
      (a := (∑ i : Fin (m n), x n i) * A)
      (b := (∑ i : Fin (m' n), y n i) * A)
      (p := Px) (q := Py) hPx_norm
    have hdiffA : |(∑ i : Fin (m n), x n i) * A - (∑ i : Fin (m' n), y n i) * A| =
        |∑ i : Fin (m n), x n i - ∑ i : Fin (m' n), y n i| * |A| := by
      rw [← sub_mul, abs_mul]
    have hdiffA_lt :
        |(∑ i : Fin (m n), x n i) * A - (∑ i : Fin (m' n), y n i) * A| < η / 4 := by
      rw [hdiffA]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hsumdiff n) (abs_nonneg A)) hδAn
    have hprod_lt : ‖Px - Py‖ < η / 4 := by
      rw [← hPx_eq]
      exact hprodN
    calc
      ‖Ex * Px - Ey * Py‖
          ≤ |(∑ i : Fin (m n), x n i) * A - (∑ i : Fin (m' n), y n i) * A| + ‖Px - Py‖ :=
            hExp_mul
      _ < η / 4 + η / 4 := add_lt_add hdiffA_lt hprod_lt
      _ = η / 2 := by ring
  have hnorm1 : ‖Ey * Py - Cy‖ ≤ η / 4 := by
    rw [norm_sub_rev]
    exact hcharY
  have hEq : Cx - Cy = (Cx - Ex * Px) + (Ex * Px - Ey * Py) + (Ey * Py - Cy) := by ring
  rw [dist_eq_norm, sub_zero, hEq]
  calc
    ‖(Cx - Ex * Px) + (Ex * Px - Ey * Py) + (Ey * Py - Cy)‖
        ≤ ‖(Cx - Ex * Px) + (Ex * Px - Ey * Py)‖ + ‖Ey * Py - Cy‖ := norm_add_le _ _
    _ ≤ (‖Cx - Ex * Px‖ + ‖Ex * Px - Ey * Py‖) + ‖Ey * Py - Cy‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ < (η / 4 + η / 2) + η / 4 :=
          add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hcharX hmid) hnorm1
    _ = η := by ring

private lemma ae_continuousAt_eval_of_no_jump
    (Q : ProbabilityMeasure (D 1 ℝ)) (t : Set.Icc (0 : ℝ) 1)
    (ht : (Q : Measure (D 1 ℝ)) {p | Function.leftLim p t ≠ p t} = 0) :
    ∀ᵐ p ∂(Q : Measure (D 1 ℝ)), ContinuousAt (fun q : D 1 ℝ => q t) p := by
  have hj : ∀ᵐ p : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), Function.leftLim p t = p t := by
    simpa only [ae_iff, not_not] using ht
  filter_upwards [hj] with p hp
  apply continuousAt_eval
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · change Tendsto p (𝓝[<] t) (𝓝 (p t))
    simpa [hp] using (isCadlag p).tendsto_nhdsLT_leftLim t
  · exact (isCadlag p).isRightContinuous t

private lemma ae_continuousAt_eval_top
    (Q : ProbabilityMeasure (D 1 ℝ)) :
    ∀ᵐ p ∂(Q : Measure (D 1 ℝ)),
      ContinuousAt (fun q : D 1 ℝ => q ⟨1, zero_le_one, le_rfl⟩) p := by
  have hLip : LipschitzWith 1 (fun q : D 1 ℝ => q ⟨1, zero_le_one, le_rfl⟩) :=
    LipschitzWith.of_dist_le_mul fun f g => by simpa using dist_eval_top_le zero_le_one f g
  exact Eventually.of_forall fun _ => hLip.continuous.continuousAt

private lemma ae_continuousAt_finset_eval
    (Q : ProbabilityMeasure (D 1 ℝ)) (T : Set (Set.Icc (0 : ℝ) 1))
    (hT : ∀ t ∈ T, (t : ℝ) < 1 →
      (Q : Measure (D 1 ℝ)) {p | Function.leftLim p t ≠ p t} = 0)
    (s : Finset (Set.Icc (0 : ℝ) 1)) (hs : (↑s : Set (Set.Icc (0 : ℝ) 1)) ⊆ T) :
    ∀ᵐ p ∂(Q : Measure (D 1 ℝ)),
      ContinuousAt (fun q : D 1 ℝ => fun t : s => q t) p := by
  have hinterior (t : s) (ht : (t.1 : ℝ) < 1) :
      ∀ᵐ p ∂(Q : Measure (D 1 ℝ)), ContinuousAt (fun q : D 1 ℝ => q t.1) p :=
    ae_continuousAt_eval_of_no_jump Q t.1 (hT t.1 (hs t.2) ht)
  have htop (t : s) (ht : (t.1 : ℝ) = 1) :
      ∀ᵐ p ∂(Q : Measure (D 1 ℝ)), ContinuousAt (fun q : D 1 ℝ => q t.1) p := by
    have heq : t.1 = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext ht
    rw [heq]
    exact ae_continuousAt_eval_top Q
  have heach (t : s) : ∀ᵐ p ∂(Q : Measure (D 1 ℝ)),
      ContinuousAt (fun q : D 1 ℝ => q t.1) p := by
    by_cases ht : (t.1 : ℝ) < 1
    · exact hinterior t ht
    · exact htop t (le_antisymm t.1.2.2 (not_lt.mp ht))
  filter_upwards [ae_all_iff.mpr heach] with p hp
  exact continuousAt_pi.mpr hp

private lemma exists_dense_terminal_times_without_fixed_jumps_pair
    (μ ν : ProbabilityMeasure (D 1 ℝ)) :
    ∃ continuityTimes : Set (Set.Icc (0 : ℝ) 1), Dense continuityTimes ∧
      (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) ∈ continuityTimes ∧
      (∀ t ∈ continuityTimes, (t : ℝ) < 1 →
        (μ : Measure (D 1 ℝ)) {p | Function.leftLim p t ≠ p t} = 0) ∧
      (∀ t ∈ continuityTimes, (t : ℝ) < 1 →
        (ν : Measure (D 1 ℝ)) {p | Function.leftLim p t ≠ p t} = 0) := by
  classical
  let badμ : Set (Set.Icc (0 : ℝ) 1) :=
    {t | (μ : Measure (D 1 ℝ)) {p | Function.leftLim p t ≠ p t} ≠ 0}
  let badν : Set (Set.Icc (0 : ℝ) 1) :=
    {t | (ν : Measure (D 1 ℝ)) {p | Function.leftLim p t ≠ p t} ≠ 0}
  let badR : Set ℝ := Subtype.val '' (badμ ∪ badν)
  have hbadμ : badμ.Countable := countable_setOf_measure_jump_ne_zero μ
  have hbadν : badν.Countable := countable_setOf_measure_jump_ne_zero ν
  have hbadR : badR.Countable := (hbadμ.union hbadν).image Subtype.val
  have hdenseReal : Dense badRᶜ := hbadR.dense_compl ℝ
  let terminal : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let good : Set (Set.Icc (0 : ℝ) 1) := {t | t ∉ badμ ∪ badν} ∪ {terminal}
  refine ⟨good, ?hdense, Or.inr (mem_singleton terminal), ?hμ, ?hν⟩
  · rw [Metric.dense_iff]
    intro t r hr
    by_cases ht : (t : ℝ) = 1
    · refine ⟨t, Metric.mem_ball_self hr, Or.inr ?_⟩
      exact mem_singleton_iff.mpr (Subtype.ext ht)
    · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht
      obtain ⟨u, hu, htu, hub⟩ := hdenseReal.exists_mem_open isOpen_Ioo
        (Set.nonempty_Ioo.mpr (lt_min htlt (by linarith : (t : ℝ) < (t : ℝ) + r)))
      let v : Set.Icc (0 : ℝ) 1 :=
        ⟨u, t.2.1.trans htu.le, (hub.trans_le (min_le_left _ _)).le⟩
      refine ⟨v, ?_, Or.inl ?_⟩
      · rw [Metric.mem_ball]
        change dist u (t : ℝ) < r
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htu)]
        linarith [hub, min_le_right 1 ((t : ℝ) + r)]
      · change v ∉ badμ ∪ badν
        intro hv
        rcases hv with h | h
        · exact hu ⟨v, Or.inl h, rfl⟩
        · exact hu ⟨v, Or.inr h, rfl⟩
  · intro t ht hlt
    have hnot : t ∉ badμ ∪ badν := by
      rcases ht with ht | ht
      · exact ht
      · have heq : t = terminal := mem_singleton_iff.mp ht
        exfalso
        have : (t : ℝ) = 1 := congrArg Subtype.val heq
        linarith
    by_contra hne
    exact hnot (Or.inl hne)
  · intro t ht hlt
    have hnot : t ∉ badμ ∪ badν := by
      rcases ht with ht | ht
      · exact ht
      · have heq : t = terminal := mem_singleton_iff.mp ht
        exfalso
        have : (t : ℝ) = 1 := congrArg Subtype.val heq
        linarith
    by_contra hne
    exact hnot (Or.inr hne)

/-- Two long rows with bounded sums and energies, close sums, close energies and uniformly close entries
(the shorter row being completed by zeros) give, after uniform permutations, paths with close laws. -/
theorem exists_forall_abs_integral_permutedPath_sub_le (F : D 1 ℝ →ᵇ ℝ) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N : ℕ, ∀ m m' : ℕ, N ≤ m → m ≤ m' → ∀ (x : Fin m → ℝ) (y : Fin m' → ℝ),
      |∑ i, x i| ≤ K → |∑ i, y i| ≤ K → ∑ i, x i ^ 2 ≤ K → ∑ i, y i ^ 2 ≤ K →
      |∑ i, x i - ∑ i, y i| ≤ δ → |∑ i, x i ^ 2 - ∑ i, y i ^ 2| ≤ δ →
      (∀ i : Fin m', |(if h : (i : ℕ) < m then x ⟨i, h⟩ else 0) - y i| ≤ δ) →
      |∫ p, F (permutedPath x p) ∂uniformOn (univ : Set (Equiv.Perm (Fin m))) -
        ∫ p, F (permutedPath y p) ∂uniformOn (univ : Set (Equiv.Perm (Fin m')))| ≤ ε := by
  classical
  by_contra h
  push Not at h
  have hstep : ∀ n : ℕ, ∃ (m m' : ℕ) (x : Fin m → ℝ) (y : Fin m' → ℝ),
      n ≤ m ∧ m ≤ m' ∧ |∑ i, x i| ≤ K ∧ |∑ i, y i| ≤ K ∧
        ∑ i, x i ^ 2 ≤ K ∧ ∑ i, y i ^ 2 ≤ K ∧
        |∑ i, x i - ∑ i, y i| ≤ 1 / ((n : ℝ) + 1) ∧
        |∑ i, x i ^ 2 - ∑ i, y i ^ 2| ≤ 1 / ((n : ℝ) + 1) ∧
        (∀ i : Fin m',
          |(if h : (i : ℕ) < m then x ⟨i, h⟩ else 0) - y i| ≤ 1 / ((n : ℝ) + 1)) ∧
        ε < |∫ p, F (permutedPath x p) ∂uniformOn (univ : Set (Equiv.Perm (Fin m))) -
              ∫ p, F (permutedPath y p) ∂uniformOn (univ : Set (Equiv.Perm (Fin m')))| := by
    intro n
    obtain ⟨m, m', hnm, hmm', x, y, hxsum, hysum, hxsq, hysq, hsumdiff, hsqdiff,
      hentry, hlarge⟩ := h (1 / ((n : ℝ) + 1)) (by positivity) n
    exact ⟨m, m', x, y, hnm, hmm', hxsum, hysum, hxsq, hysq, hsumdiff, hsqdiff,
      hentry, hlarge⟩
  choose m m' x y hprops using hstep
  have hm_le (n : ℕ) : n ≤ m n := by
    rcases hprops n with ⟨h1, _⟩
    exact h1
  have hmm' (n : ℕ) : m n ≤ m' n := by
    rcases hprops n with ⟨_, h1, _⟩
    exact h1
  have hxsum (n : ℕ) : |∑ i, x n i| ≤ K := by
    rcases hprops n with ⟨_, _, h1, _⟩
    exact h1
  have hysum (n : ℕ) : |∑ i, y n i| ≤ K := by
    rcases hprops n with ⟨_, _, _, h1, _⟩
    exact h1
  have hxsq (n : ℕ) : ∑ i, x n i ^ 2 ≤ K := by
    rcases hprops n with ⟨_, _, _, _, h1, _⟩
    exact h1
  have hysq (n : ℕ) : ∑ i, y n i ^ 2 ≤ K := by
    rcases hprops n with ⟨_, _, _, _, _, h1, _⟩
    exact h1
  have hsumdiff (n : ℕ) : |∑ i, x n i - ∑ i, y n i| ≤ 1 / ((n : ℝ) + 1) := by
    rcases hprops n with ⟨_, _, _, _, _, _, h1, _⟩
    exact h1
  have hsqdiff (n : ℕ) : |∑ i, x n i ^ 2 - ∑ i, y n i ^ 2| ≤ 1 / ((n : ℝ) + 1) := by
    rcases hprops n with ⟨_, _, _, _, _, _, _, h1, _⟩
    exact h1
  have hentry (n : ℕ) (i : Fin (m' n)) :
      |(if h : (i : ℕ) < m n then x n ⟨i, h⟩ else 0) - y n i| ≤ 1 / ((n : ℝ) + 1) := by
    rcases hprops n with ⟨_, _, _, _, _, _, _, _, h1, _⟩
    exact h1 i
  have hlarge (n : ℕ) :
      ε < |∫ p, F (permutedPath (x n) p) ∂uniformOn (univ : Set (Equiv.Perm (Fin (m n)))) -
            ∫ p, F (permutedPath (y n) p) ∂uniformOn (univ : Set (Equiv.Perm (Fin (m' n))))| := by
    rcases hprops n with ⟨_, _, _, _, _, _, _, _, _, h1⟩
    exact h1
  have hm_tendsto : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨N, fun n hn => le_trans hn (hm_le n)⟩
  have hm'_tendsto : Tendsto m' atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨N, fun n hn => le_trans (le_trans hn (hm_le n)) (hmm' n)⟩
  let Pprob : ℕ → ProbabilityMeasure (D 1 ℝ) := fun n =>
    ⟨(uniformOn (univ : Set (Equiv.Perm (Fin (m n))))).map (permutedPath (x n)), inferInstance⟩
  let Qprob : ℕ → ProbabilityMeasure (D 1 ℝ) := fun n =>
    ⟨(uniformOn (univ : Set (Equiv.Perm (Fin (m' n))))).map (permutedPath (y n)), inferInstance⟩
  have hPtight : IsTightMeasureSet (range fun n =>
      (uniformOn (univ : Set (Equiv.Perm (Fin (m n))))).map (permutedPath (x n))) :=
    isTightMeasureSet_range_permutedPath hm_tendsto x hxsum hxsq
  have hPtight' : IsTightMeasureSet
      {((μ : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) | μ ∈ Set.range Pprob} := by
    have hset : {((μ : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) | μ ∈ Set.range Pprob}
        = Set.range fun n =>
          (uniformOn (univ : Set (Equiv.Perm (Fin (m n))))).map (permutedPath (x n)) := by
      ext μ
      constructor
      · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨Pprob n, ⟨n, rfl⟩, rfl⟩
    rw [hset]
    exact hPtight
  have hPcompact : IsCompact (closure (Set.range Pprob)) :=
    (isTightMeasureSet_iff_isCompact_closure_D (Set.range Pprob)).mp hPtight'
  have hQtight : IsTightMeasureSet (range fun n =>
      (uniformOn (univ : Set (Equiv.Perm (Fin (m' n))))).map (permutedPath (y n))) :=
    isTightMeasureSet_range_permutedPath hm'_tendsto y hysum hysq
  have hQtight' : IsTightMeasureSet
      {((μ : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) | μ ∈ Set.range Qprob} := by
    have hset : {((μ : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) | μ ∈ Set.range Qprob}
        = Set.range fun n =>
          (uniformOn (univ : Set (Equiv.Perm (Fin (m' n))))).map (permutedPath (y n)) := by
      ext μ
      constructor
      · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨Qprob n, ⟨n, rfl⟩, rfl⟩
    rw [hset]
    exact hQtight
  have hQcompact : IsCompact (closure (Set.range Qprob)) :=
    (isTightMeasureSet_iff_isCompact_closure_D (Set.range Qprob)).mp hQtight'
  obtain ⟨μ, hμmem, φ, hφ, hPlim⟩ := hPcompact.tendsto_subseq (x := Pprob)
    (fun n => subset_closure ⟨n, rfl⟩)
  obtain ⟨ν, hνmem, ψ, hψ, hQlim⟩ := hQcompact.tendsto_subseq
    (x := fun n => Qprob (φ n)) (fun n => subset_closure ⟨φ n, rfl⟩)
  let a : ℕ → ℕ := fun n => φ (ψ n)
  have ha : Tendsto a atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hPlim' : Tendsto (fun n => Pprob (a n)) atTop (𝓝 μ) :=
    hPlim.comp hψ.tendsto_atTop
  have hQlim' : Tendsto (fun n => Qprob (a n)) atTop (𝓝 ν) := hQlim
  have hm_a : Tendsto (fun n => m (a n)) atTop atTop := hm_tendsto.comp ha
  have hm'_a : Tendsto (fun n => m' (a n)) atTop atTop := hm'_tendsto.comp ha
  let δa : ℕ → ℝ := fun n => 1 / ((a n : ℝ) + 1)
  have hδa : Tendsto δa atTop (𝓝 0) := by
    have hδ0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact hδ0.comp ha
  obtain ⟨T, hTdense, hTterm, hTμ, hTν⟩ :=
    exists_dense_terminal_times_without_fixed_jumps_pair μ ν
  have hμν : μ = ν := by
    apply BGW.Skorokhod.ext_of_finiteDimensional hTdense zero_le_one hTterm
    intro s hs
    let evalS : D 1 ℝ → (s → ℝ) := fun p t => p t
    change μ.map evalS = ν.map evalS
    have hmeas_evalS : Measurable evalS :=
      Measurable.of_eval (fun t : s => measurable_eval (t : Set.Icc (0 : ℝ) 1))
    have hcont_μ : ∀ᵐ p ∂(μ : Measure (D 1 ℝ)), ContinuousAt evalS p :=
      ae_continuousAt_finset_eval μ T hTμ s hs
    have hcont_ν : ∀ᵐ p ∂(ν : Measure (D 1 ℝ)), ContinuousAt evalS p :=
      ae_continuousAt_finset_eval ν T hTν s hs
    have hPmap : Tendsto (fun n => (Pprob (a n)).map evalS) atTop (𝓝 (μ.map evalS)) :=
      BGW.Probability.tendsto_map_of_ae_continuousAt hPlim'
        (fun n => hmeas_evalS.aemeasurable) hcont_μ
    have hQmap : Tendsto (fun n => (Qprob (a n)).map evalS) atTop (𝓝 (ν.map evalS)) :=
      BGW.Probability.tendsto_map_of_ae_continuousAt hQlim'
        (fun n => hmeas_evalS.aemeasurable) hcont_ν
    have hchar_int_eq : ∀ u : s → ℝ,
        (∫ p, Complex.exp (((∑ j : s, u j * p j : ℝ) : ℂ) * Complex.I)
            ∂(μ : Measure (D 1 ℝ))) =
        (∫ p, Complex.exp (((∑ j : s, u j * p j : ℝ) : ℂ) * Complex.I)
            ∂(ν : Measure (D 1 ℝ))) := by
      intro u
      let Fχ : (s → ℝ) →ᵇ ℂ :=
        { toFun := fun z => Complex.exp (((∑ j : s, u j * z j : ℝ) : ℂ) * Complex.I)
          continuous_toFun := continuous_exp_sum_mul u
          map_bounded' := by
            refine ⟨2, fun z w => ?_⟩
            have hnorm : ∀ z : s → ℝ,
                ‖Complex.exp (((∑ j : s, u j * z j : ℝ) : ℂ) * Complex.I)‖ = 1 :=
              fun z => Complex.norm_exp_ofReal_mul_I _
            calc
              dist (Complex.exp (((∑ j : s, u j * z j : ℝ) : ℂ) * Complex.I))
                   (Complex.exp (((∑ j : s, u j * w j : ℝ) : ℂ) * Complex.I))
                  = ‖Complex.exp (((∑ j : s, u j * z j : ℝ) : ℂ) * Complex.I) -
                      Complex.exp (((∑ j : s, u j * w j : ℝ) : ℂ) * Complex.I)‖ :=
                    dist_eq_norm _ _
              _ ≤ ‖Complex.exp (((∑ j : s, u j * z j : ℝ) : ℂ) * Complex.I)‖ +
                    ‖Complex.exp (((∑ j : s, u j * w j : ℝ) : ℂ) * Complex.I)‖ :=
                    norm_sub_le _ _
              _ = 2 := by rw [hnorm z, hnorm w]; norm_num
        }
      have hPmap_int : Tendsto
          (fun n => ∫ z, Fχ z ∂((Pprob (a n)).map evalS)) atTop
          (𝓝 (∫ z, Fχ z ∂(μ.map evalS))) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto (Ω := s → ℝ) ℂ).mp
          hPmap Fχ
      have hQmap_int : Tendsto
          (fun n => ∫ z, Fχ z ∂((Qprob (a n)).map evalS)) atTop
          (𝓝 (∫ z, Fχ z ∂(ν.map evalS))) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto (Ω := s → ℝ) ℂ).mp
          hQmap Fχ
      have hPint_eq (n : ℕ) :
          ∫ z, Fχ z ∂((Pprob (a n)).map evalS) =
            ∫ p, Complex.exp
                (((∑ j : s, u j * permutedPath (x (a n)) p j : ℝ) : ℂ) * Complex.I)
              ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m (a n)))))) := by
        have hPcoe : (Pprob (a n) : Measure (D 1 ℝ)) =
            ((uniformOn (univ : Set (Equiv.Perm (Fin (m (a n)))))).map
              (permutedPath (x (a n)))) := rfl
        have hperm : Measurable (permutedPath (x (a n))) := fun _ _ => trivial
        rw [ProbabilityMeasure.toMeasure_map, hPcoe]
        rw [Measure.map_map hmeas_evalS hperm]
        rw [show ∫ z, Fχ z ∂
              (Measure.map (evalS ∘ permutedPath (x (a n)))
                (uniformOn (univ : Set (Equiv.Perm (Fin (m (a n))))))) =
            ∫ p, Fχ (evalS (permutedPath (x (a n)) p))
              ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m (a n)))))) from
            integral_map (μ := uniformOn (univ : Set (Equiv.Perm (Fin (m (a n))))))
              (φ := evalS ∘ permutedPath (x (a n))) (f := Fχ)
              (hmeas_evalS.comp hperm).aemeasurable
              Fχ.continuous.measurable.aestronglyMeasurable]
        congr 1
      have hQint_eq (n : ℕ) :
          ∫ z, Fχ z ∂((Qprob (a n)).map evalS) =
            ∫ p, Complex.exp
                (((∑ j : s, u j * permutedPath (y (a n)) p j : ℝ) : ℂ) * Complex.I)
              ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n)))))) := by
        have hQcoe : (Qprob (a n) : Measure (D 1 ℝ)) =
            ((uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n)))))).map
              (permutedPath (y (a n)))) := rfl
        have hperm : Measurable (permutedPath (y (a n))) := fun _ _ => trivial
        rw [ProbabilityMeasure.toMeasure_map, hQcoe]
        rw [Measure.map_map hmeas_evalS hperm]
        rw [show ∫ z, Fχ z ∂
              (Measure.map (evalS ∘ permutedPath (y (a n)))
                (uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n))))))) =
            ∫ p, Fχ (evalS (permutedPath (y (a n)) p))
              ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n)))))) from
            integral_map (μ := uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n))))))
              (φ := evalS ∘ permutedPath (y (a n))) (f := Fχ)
              (hmeas_evalS.comp hperm).aemeasurable
              Fχ.continuous.measurable.aestronglyMeasurable]
        congr 1
      have hPfun : (fun n => ∫ z, Fχ z ∂((Pprob (a n)).map evalS)) =
          fun n => ∫ p, Complex.exp
              (((∑ j : s, u j * permutedPath (x (a n)) p j : ℝ) : ℂ) * Complex.I)
            ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m (a n)))))) := by
        funext n
        exact hPint_eq n
      have hQfun : (fun n => ∫ z, Fχ z ∂((Qprob (a n)).map evalS)) =
          fun n => ∫ p, Complex.exp
              (((∑ j : s, u j * permutedPath (y (a n)) p j : ℝ) : ℂ) * Complex.I)
            ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n)))))) := by
        funext n
        exact hQint_eq n
      rw [hPfun] at hPmap_int
      rw [hQfun] at hQmap_int
      have hdiff : Tendsto (fun n =>
          (∫ p, Complex.exp
              (((∑ j : s, u j * permutedPath (x (a n)) p j : ℝ) : ℂ) * Complex.I)
              ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m (a n))))))) -
          (∫ p, Complex.exp
              (((∑ j : s, u j * permutedPath (y (a n)) p j : ℝ) : ℂ) * Complex.I)
              ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n)))))))) atTop (𝓝 0) :=
        tendsto_charFun_permutedPath_sub (s := s) u
          (m := fun n => m (a n)) (m' := fun n => m' (a n))
          (x := fun n => x (a n)) (y := fun n => y (a n))
          hm_a hm'_a (fun n => hmm' (a n))
          (fun n => hxsum (a n)) (fun n => hysum (a n))
          (fun n => hxsq (a n)) (fun n => hysq (a n))
          hδa (fun n => by positivity)
          (fun n => hsumdiff (a n)) (fun n => hsqdiff (a n))
          (fun n i => hentry (a n) i)
      have hzero : (∫ z, Fχ z ∂(μ.map evalS)) - (∫ z, Fχ z ∂(ν.map evalS)) = 0 :=
        tendsto_nhds_unique (hPmap_int.sub hQmap_int) hdiff
      have hAB : ∫ z, Fχ z ∂(μ.map evalS) = ∫ z, Fχ z ∂(ν.map evalS) :=
        sub_eq_zero.mp hzero
      have hμF : ∫ z, Fχ z ∂(μ.map evalS) =
          ∫ p, Complex.exp (((∑ j : s, u j * p j : ℝ) : ℂ) * Complex.I)
            ∂(μ : Measure (D 1 ℝ)) := by
        rw [ProbabilityMeasure.toMeasure_map]
        rw [show ∫ z, Fχ z ∂((μ : Measure (D 1 ℝ)).map evalS) =
            ∫ p, Fχ (evalS p) ∂(μ : Measure (D 1 ℝ)) from
            integral_map (μ := (μ : Measure (D 1 ℝ))) (φ := evalS) (f := Fχ)
              hmeas_evalS.aemeasurable Fχ.continuous.measurable.aestronglyMeasurable]
        congr 1
      have hνF : ∫ z, Fχ z ∂(ν.map evalS) =
          ∫ p, Complex.exp (((∑ j : s, u j * p j : ℝ) : ℂ) * Complex.I)
            ∂(ν : Measure (D 1 ℝ)) := by
        rw [ProbabilityMeasure.toMeasure_map]
        rw [show ∫ z, Fχ z ∂((ν : Measure (D 1 ℝ)).map evalS) =
            ∫ p, Fχ (evalS p) ∂(ν : Measure (D 1 ℝ)) from
            integral_map (μ := (ν : Measure (D 1 ℝ))) (φ := evalS) (f := Fχ)
              hmeas_evalS.aemeasurable Fχ.continuous.measurable.aestronglyMeasurable]
        congr 1
      rw [hμF, hνF] at hAB
      exact hAB
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext_of_charFunDual
    funext L
    let uL : s → ℝ := fun j => L (Pi.single j (1 : ℝ))
    have hLdec : ∀ z : s → ℝ, L z = ∑ j : s, uL j * z j := by
      intro z
      have hz : z = ∑ j : s, z j • Pi.single j (1 : ℝ) := by
        funext k
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk
          simp [Ne.symm hjk]
        · intro hk
          simp at hk
      conv_lhs => rw [hz]
      simp only [map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp [uL, mul_comm]
    have hμchar :
        charFunDual ((μ.map evalS : ProbabilityMeasure (s → ℝ)) : Measure (s → ℝ)) L =
          ∫ p, Complex.exp (((∑ j : s, uL j * p j : ℝ) : ℂ) * Complex.I)
            ∂(μ : Measure (D 1 ℝ)) := by
      rw [charFunDual_apply]
      have hfun : (fun z : s → ℝ => Complex.exp ((L z : ℂ) * Complex.I)) =
          fun z : s → ℝ => Complex.exp (((∑ j : s, uL j * z j : ℝ) : ℂ) * Complex.I) := by
        funext z
        rw [hLdec z]
      rw [hfun]
      rw [ProbabilityMeasure.toMeasure_map]
      simpa [evalS] using
        (integral_map (μ := (μ : Measure (D 1 ℝ))) (φ := evalS)
          (f := fun z : s → ℝ => Complex.exp (((∑ j : s, uL j * z j : ℝ) : ℂ) * Complex.I))
          hmeas_evalS.aemeasurable ((continuous_exp_sum_mul uL).measurable).aestronglyMeasurable)
    have hνchar :
        charFunDual ((ν.map evalS : ProbabilityMeasure (s → ℝ)) : Measure (s → ℝ)) L =
          ∫ p, Complex.exp (((∑ j : s, uL j * p j : ℝ) : ℂ) * Complex.I)
            ∂(ν : Measure (D 1 ℝ)) := by
      rw [charFunDual_apply]
      have hfun : (fun z : s → ℝ => Complex.exp ((L z : ℂ) * Complex.I)) =
          fun z : s → ℝ => Complex.exp (((∑ j : s, uL j * z j : ℝ) : ℂ) * Complex.I) := by
        funext z
        rw [hLdec z]
      rw [hfun]
      rw [ProbabilityMeasure.toMeasure_map]
      simpa [evalS] using
        (integral_map (μ := (ν : Measure (D 1 ℝ))) (φ := evalS)
          (f := fun z : s → ℝ => Complex.exp (((∑ j : s, uL j * z j : ℝ) : ℂ) * Complex.I))
          hmeas_evalS.aemeasurable ((continuous_exp_sum_mul uL).measurable).aestronglyMeasurable)
    rw [hμchar, hνchar, hchar_int_eq uL]
  have hPintF (n : ℕ) :
      ∫ p, F p ∂(Pprob (a n) : Measure (D 1 ℝ)) =
        ∫ p, F (permutedPath (x (a n)) p)
          ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m (a n)))))) := by
    have hPcoe : (Pprob (a n) : Measure (D 1 ℝ)) =
        (uniformOn (univ : Set (Equiv.Perm (Fin (m (a n)))))).map
          (permutedPath (x (a n))) := rfl
    have hperm : Measurable (permutedPath (x (a n))) := fun _ _ => trivial
    rw [hPcoe]
    exact integral_map (μ := uniformOn (univ : Set (Equiv.Perm (Fin (m (a n))))))
      (φ := permutedPath (x (a n))) (f := F) hperm.aemeasurable
      F.continuous.measurable.aestronglyMeasurable
  have hQintF (n : ℕ) :
      ∫ p, F p ∂(Qprob (a n) : Measure (D 1 ℝ)) =
        ∫ p, F (permutedPath (y (a n)) p)
          ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n)))))) := by
    have hQcoe : (Qprob (a n) : Measure (D 1 ℝ)) =
        (uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n)))))).map
          (permutedPath (y (a n))) := rfl
    have hperm : Measurable (permutedPath (y (a n))) := fun _ _ => trivial
    rw [hQcoe]
    exact integral_map (μ := uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n))))))
      (φ := permutedPath (y (a n))) (f := F) hperm.aemeasurable
      F.continuous.measurable.aestronglyMeasurable
  have hPlimF : Tendsto (fun n =>
      ∫ p, F (permutedPath (x (a n)) p)
        ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m (a n))))))) atTop
      (𝓝 (∫ p, F p ∂(μ : Measure (D 1 ℝ)))) := by
    have hT := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).mp hPlim' F
    have hfun : (fun n => ∫ p, F p ∂(Pprob (a n) : Measure (D 1 ℝ))) =
        fun n => ∫ p, F (permutedPath (x (a n)) p)
          ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m (a n)))))) := by
      funext n
      exact hPintF n
    rwa [hfun] at hT
  have hQlimF : Tendsto (fun n =>
      ∫ p, F (permutedPath (y (a n)) p)
        ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n))))))) atTop
      (𝓝 (∫ p, F p ∂(ν : Measure (D 1 ℝ)))) := by
    have hT := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).mp hQlim' F
    have hfun : (fun n => ∫ p, F p ∂(Qprob (a n) : Measure (D 1 ℝ))) =
        fun n => ∫ p, F (permutedPath (y (a n)) p)
          ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n)))))) := by
      funext n
      exact hQintF n
    rwa [hfun] at hT
  have hQlimF' : Tendsto (fun n =>
      ∫ p, F (permutedPath (y (a n)) p)
        ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n))))))) atTop
      (𝓝 (∫ p, F p ∂(μ : Measure (D 1 ℝ)))) := by
    simpa [hμν] using hQlimF
  have hdiffF : Tendsto (fun n =>
      (∫ p, F (permutedPath (x (a n)) p)
        ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m (a n))))))) -
      (∫ p, F (permutedPath (y (a n)) p)
        ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m' (a n)))))))) atTop (𝓝 0) := by
    have hsub := hPlimF.sub hQlimF'
    simpa using hsub
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiffF ε hε
  have hdist := hN N (le_refl N)
  rw [Real.dist_eq, sub_zero] at hdist
  exact lt_asymm (hlarge (a N)) hdist

end LevyMaps
