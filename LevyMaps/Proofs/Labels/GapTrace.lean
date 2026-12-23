module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Process.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Brownian motion on a closed set, with two bridges on each gap

Lemma 4.11 of the paper, for a deterministic closed set and deterministic lengths. Each bridge is
written with its own Brownian motion.
-/

@[expose] public section

namespace LevyMaps

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

/-- The bridge of duration `l` from `x` to `y` driven by the path `b`:
`x + b(t) - (t / l) b(l) + (t / l) (y - x)`. -/
noncomputable def drivenBridge (b : ℝ≥0 → ℝ) (l : ℝ≥0) (x y : ℝ) (t : ℝ≥0) : ℝ :=
  x + b t - (t / l : ℝ) * b l + (t / l : ℝ) * (y - x)

private lemma hasGaussianLaw_of_isGaussianProcess_fintype {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) :
    HasGaussianLaw (fun ω (i : ι) => X i ω) P := by
  let I : Finset ι := Finset.univ
  have h := hX.hasGaussianLaw I
  let L : (I → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi (R := ℝ)
      (φ := fun _ : ι => ℝ)
      (fun i => ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : I => ℝ) ⟨i, Finset.mem_univ i⟩)
  have hL := HasGaussianLaw.map_of_measurable L h L.measurable
  convert hL using 1
  ext ω i
  simp [L]

private lemma isGaussianProcess_of_hasGaussianLaw_fintype {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω (i : ι) => X i ω) P) :
    IsGaussianProcess X P := by
  refine ⟨fun I => ?_⟩
  let L : (ι → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi (R := ℝ) (φ := fun _ : I => ℝ)
      (fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i.1)
  have hL := HasGaussianLaw.map_of_measurable L hX L.measurable
  convert hL using 1
  ext ω i
  simp [L]

private noncomputable def evalDiffCLM {I : Finset ℝ≥0} {a b : ℝ≥0}
    (ha : a ∈ I) (hb : b ∈ I) : (I → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨b, hb⟩) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨a, ha⟩)

private lemma evalDiffCLM_apply {I : Finset ℝ≥0} {a b : ℝ≥0}
    (ha : a ∈ I) (hb : b ∈ I) (f : I → ℝ) :
    evalDiffCLM ha hb f = f ⟨b, hb⟩ - f ⟨a, ha⟩ := by
  simp [evalDiffCLM]

private lemma hasGaussianLaw_increments {Ω ι Pidx : Type*}
    [MeasurableSpace Ω] [Fintype Pidx] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsPreBrownianReal (B k) P)
    (hindep : iIndepFun (fun k ω t => B k t ω) P)
    (driver : Pidx → Option (ι × Bool)) (lo hi : Pidx → ℝ≥0) :
    HasGaussianLaw
      (fun ω (p : Pidx) => B (driver p) (hi p) ω - B (driver p) (lo p) ω) P := by
  classical
  let D : Finset (Option (ι × Bool)) := Finset.univ.image driver
  let V : (d : {x // x ∈ D}) → Ω → (Pidx → ℝ) := fun d ω p =>
    if driver p = d.1 then B d.1 (hi p) ω - B d.1 (lo p) ω else 0
  have hVgauss : ∀ d : {x // x ∈ D}, HasGaussianLaw (V d) P := by
    intro d
    have hGP : IsGaussianProcess (fun (p : Pidx) (ω : Ω) => V d ω p) P := by
      apply (hB d.1).isGaussianProcess.of_isGaussianProcess
      intro p
      by_cases h : driver p = d.1
      · refine ⟨{lo p, hi p}, evalDiffCLM (a := lo p) (b := hi p) (by simp) (by simp), ?_⟩
        intro ω
        simp [V, h, evalDiffCLM_apply]
      · refine ⟨∅, 0, ?_⟩
        intro ω
        simp [V, h]
    exact hasGaussianLaw_of_isGaussianProcess_fintype hGP
  let F : (d : {x // x ∈ D}) → (ℝ≥0 → ℝ) → (Pidx → ℝ) := fun d f p =>
    if driver p = d.1 then f (hi p) - f (lo p) else 0
  have hFmeas : ∀ d : {x // x ∈ D}, Measurable (F d) := by
    intro d
    rw [measurable_pi_iff]
    intro p
    by_cases h : driver p = d.1
    · simp only [F, h, ite_true]
      exact (measurable_pi_apply (hi p)).sub (measurable_pi_apply (lo p))
    · simp only [F, h, ite_false]
      exact measurable_const
  have hindepD : iIndepFun (fun (d : {x // x ∈ D}) ω t => B d.1 t ω) P :=
    hindep.precomp Subtype.val_injective
  have hVindep : iIndepFun V P := by
    have hcomp := hindepD.comp F hFmeas
    convert hcomp using 1
    ext d ω p
    rfl
  have hJointD : HasGaussianLaw (fun ω (d : {x // x ∈ D}) => V d ω) P :=
    iIndepFun.hasGaussianLaw hVgauss hVindep
  let dOf : Pidx → {x // x ∈ D} := fun p =>
    ⟨driver p, by simp [D]⟩
  let L : ((d : {x // x ∈ D}) → (Pidx → ℝ)) →L[ℝ] (Pidx → ℝ) :=
    ContinuousLinearMap.pi (R := ℝ) (φ := fun _ : Pidx => ℝ)
      (fun p => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Pidx => ℝ) p).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : {x // x ∈ D} => (Pidx → ℝ)) (dOf p)))
  have hL := HasGaussianLaw.map_of_measurable L hJointD L.measurable
  convert hL using 1
  ext ω p
  simp [L, dOf, V]

private lemma indepFun_increment_of_driver_ne {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ}
    (hindep : iIndepFun (fun k ω t => B k t ω) P)
    {k l : Option (ι × Bool)} (hkl : k ≠ l) {a b c e : ℝ≥0} :
    IndepFun (fun ω => B k b ω - B k a ω) (fun ω => B l e ω - B l c ω) P := by
  have hg1 : Measurable (fun f : ℝ≥0 → ℝ => f b - f a) :=
    (measurable_pi_apply b).sub (measurable_pi_apply a)
  have hg2 : Measurable (fun f : ℝ≥0 → ℝ => f e - f c) :=
    (measurable_pi_apply e).sub (measurable_pi_apply c)
  have h := (hindep.indepFun hkl).comp hg1 hg2
  simpa [Function.comp_def] using h

private lemma measureReal_inter_preimage_eq_mul_of_indepFun {Ω β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → β} {Y : Ω → γ} (h : X ⟂ᵢ[P] Y)
    {s : Set β} {t : Set γ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.real (X ⁻¹' s ∩ Y ⁻¹' t) = P.real (X ⁻¹' s) * P.real (Y ⁻¹' t) := by
  have hh := h.measure_inter_preimage_eq_mul s t hs ht
  rw [Measure.real, hh, ENNReal.toReal_mul]
  rfl

private lemma cov_increment_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsPreBrownianReal (B k) P)
    (hindep : iIndepFun (fun k ω t => B k t ω) P)
    {k l : Option (ι × Bool)} {a b c e : ℝ≥0}
    (hab : a ≤ b) (hce : c ≤ e)
    (hdisj : k ≠ l ∨ b ≤ c ∨ e ≤ a) :
    cov[fun ω => B k b ω - B k a ω, fun ω => B l e ω - B l c ω; P] = 0 := by
  have hmem (m : Option (ι × Bool)) (t : ℝ≥0) : MemLp (B m t) 2 P :=
    IsGaussianProcess.hasGaussianLaw_eval (hB m).isGaussianProcess t |>.memLp_two
  rw [covariance_fun_sub_fun_sub (hmem k b) (hmem k a) (hmem l e) (hmem l c)]
  by_cases hkl : k = l
  · subst l
    simp_rw [hB k |>.covariance_fun_eval, NNReal.coe_min]
    rcases hdisj with hne | hbc | hea
    · exact (hne rfl).elim
    · have hba : (a : ℝ) ≤ b := by exact_mod_cast hab
      have hbc' : (b : ℝ) ≤ c := by exact_mod_cast hbc
      have hce' : (c : ℝ) ≤ e := by exact_mod_cast hce
      have h1 : min (b : ℝ) e = b := min_eq_left (hbc'.trans hce')
      have h2 : min (b : ℝ) c = b := min_eq_left hbc'
      have h3 : min (a : ℝ) e = a := min_eq_left (hba.trans (hbc'.trans hce'))
      have h4 : min (a : ℝ) c = a := min_eq_left (hba.trans hbc')
      rw [h1, h2, h3, h4]
      ring
    · have hba : (a : ℝ) ≤ b := by exact_mod_cast hab
      have hce' : (c : ℝ) ≤ e := by exact_mod_cast hce
      have hea' : (e : ℝ) ≤ a := by exact_mod_cast hea
      have h1 : min (b : ℝ) e = e := min_eq_right (hea'.trans hba)
      have h2 : min (b : ℝ) c = c := min_eq_right (hce'.trans (hea'.trans hba))
      have h3 : min (a : ℝ) e = e := min_eq_right hea'
      have h4 : min (a : ℝ) c = c := min_eq_right (hce'.trans hea')
      rw [h1, h2, h3, h4]
      ring
  · have hcov (r s : ℝ≥0) :
        cov[fun ω => B k r ω, fun ω => B l s ω; P] = 0 := by
      have hi := (hindep.indepFun hkl).comp (measurable_pi_apply r) (measurable_pi_apply s)
      simpa [Function.comp_def] using hi.covariance_eq_zero (hmem k r) (hmem l s)
    rw [hcov b e, hcov b c, hcov a e, hcov a c]
    ring

private lemma tendsto_nat_add_two_atTop :
    Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
  have hnat : Tendsto (fun n : ℕ => n + 2) atTop atTop := tendsto_add_atTop_nat 2
  have hcast : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hnat
  simpa [Nat.cast_add] using hcast

private lemma eventually_log_add_two_le_mul {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log ((n : ℝ) + 2) ≤ c * (n : ℝ) := by
  have hO := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_nat_add_two_atTop).bound
    (half_pos hc)
  filter_upwards [hO, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hpos : 0 < (n : ℝ) + 2 := by positivity
  have hlog : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hn' : Real.log ((n : ℝ) + 2) ≤ (c / 2) * ((n : ℝ) + 2) := by
    simpa [Real.norm_of_nonneg hlog, Real.norm_of_nonneg hpos.le] using hn
  have hle : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  nlinarith

private lemma eventually_log_add_two_sq_le_mul {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (Real.log ((n : ℝ) + 2)) ^ 2 ≤ c * (n : ℝ) := by
  have hO := ((isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) (r := (2 : ℝ)) one_pos).comp_tendsto
    tendsto_nat_add_two_atTop).bound (half_pos hc)
  filter_upwards [hO, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hpos : 0 < (n : ℝ) + 2 := by positivity
  have hsq : 0 ≤ (Real.log ((n : ℝ) + 2)) ^ 2 := sq_nonneg _
  have hn' : (Real.log ((n : ℝ) + 2)) ^ 2 ≤ (c / 2) * ((n : ℝ) + 2) := by
    simpa [Real.norm_of_nonneg hsq, Real.norm_of_nonneg hpos.le, Real.rpow_one] using hn
  have hle : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  nlinarith

private lemma hasLaw_div_sqrt_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hv : 0 < v) :
    HasLaw (fun ω => X ω / Real.sqrt (v : ℝ)) (gaussianReal 0 (1 : ℝ≥0)) P := by
  have hdiv := gaussianReal_div_const hX (Real.sqrt (v : ℝ))
  have hvcast : (⟨(Real.sqrt (v : ℝ)) ^ 2, sq_nonneg _⟩ : ℝ≥0) = v := by
    apply NNReal.eq
    change (Real.sqrt (v : ℝ)) ^ 2 = (v : ℝ)
    exact Real.sq_sqrt (show 0 ≤ (v : ℝ) by positivity)
  simpa [hvcast, div_self hv.ne'] using hdiv

private lemma measure_lt_neg_ge_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hv : 0 < v) {c : ℝ} (_hc : 0 < c)
    (hc3 : c ≤ 3 * Real.sqrt (v : ℝ)) :
    (gaussianReal 0 (1 : ℝ≥0)).real (Set.Iio (-3)) ≤
      P.real {ω | X ω < -c} := by
  have hsv : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hv)
  have hStd := hasLaw_div_sqrt_gaussianReal hX hv
  let f : Ω → ℝ := fun ω => X ω / Real.sqrt (v : ℝ)
  have hpre : {ω | X ω < -c} = f ⁻¹' Set.Iio (-c / Real.sqrt (v : ℝ)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio, f]
    rw [div_lt_div_iff_of_pos_right hsv]
  have hEq : P.real (f ⁻¹' Set.Iio (-c / Real.sqrt (v : ℝ))) =
      (gaussianReal 0 (1 : ℝ≥0)).real (Set.Iio (-c / Real.sqrt (v : ℝ))) := by
    rw [← map_measureReal_apply_of_aemeasurable hStd.aemeasurable measurableSet_Iio, hStd.map_eq]
  have hsub : Set.Iio (-3 : ℝ) ⊆ Set.Iio (-c / Real.sqrt (v : ℝ)) := by
    intro x hx
    simp only [Set.mem_Iio] at hx ⊢
    have hle : c / Real.sqrt (v : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hsv]
      exact hc3
    have hle' : -3 ≤ -c / Real.sqrt (v : ℝ) := by
      rw [neg_div]
      linarith
    linarith
  calc
    (gaussianReal 0 (1 : ℝ≥0)).real (Set.Iio (-3))
        ≤ (gaussianReal 0 (1 : ℝ≥0)).real (Set.Iio (-c / Real.sqrt (v : ℝ))) :=
          measureReal_mono hsub
    _ = P.real {ω | X ω < -c} := by rw [← hEq, hpre]

private lemma measure_lt_neg_ge_nndist_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {s A : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 (nndist s (s / A))) P)
    (hA2 : (2 : ℝ≥0) ≤ A) (hs : 0 < s) :
    (gaussianReal 0 (1 : ℝ≥0)).real (Set.Iio (-3)) ≤
      P.real {ω | X ω < -(2 * Real.sqrt (s : ℝ))} := by
  have hA1 : (1 : ℝ≥0) ≤ A := le_trans (by norm_num) hA2
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_two hA2
  have hsA_le : s / A ≤ s := div_le_self hs.le hA1
  have hv_eq : nndist s (s / A) = s - s / A := by
    rw [NNReal.nndist_eq]
    have hzero : s / A - s = 0 := tsub_eq_zero_of_le hsA_le
    simp [hzero]
  have hgc_le : s / A ≤ s / 2 := by
    rw [div_le_div_iff₀ hApos (by norm_num : (0 : ℝ≥0) < 2)]
    -- s * 2 ≤ s * A
    exact mul_le_mul_of_nonneg_left hA2 hs.le
  have hsub_cast : ((s - s / A : ℝ≥0) : ℝ) = (s : ℝ) - (s : ℝ) / (A : ℝ) := by
    rw [NNReal.coe_sub hsA_le]
    push_cast
    rfl
  have hv_ge_half : (s : ℝ) / 2 ≤ (nndist s (s / A) : ℝ) := by
    rw [hv_eq, hsub_cast]
    have hsR : 0 ≤ (s : ℝ) := by positivity
    have hA2R : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
    have hAposR : 0 < (A : ℝ) := by positivity
    have hdiv : (s : ℝ) / (A : ℝ) ≤ (s : ℝ) / 2 := by
      rw [div_le_div_iff₀ hAposR (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hsR, hA2R]
    linarith
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hvposR : 0 < (nndist s (s / A) : ℝ) := by linarith
  have hvpos : 0 < nndist s (s / A) := by exact_mod_cast hvposR
  have hcpos : 0 < 2 * Real.sqrt (s : ℝ) := by positivity
  have hcale : 2 * Real.sqrt (s : ℝ) ≤ 3 * Real.sqrt (nndist s (s / A) : ℝ) := by
    have hsq : (2 * Real.sqrt (s : ℝ)) ^ 2 ≤
        (3 * Real.sqrt (nndist s (s / A) : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hsR.le, Real.sq_sqrt hvposR.le]
      nlinarith [hv_ge_half]
    have h1 : 0 ≤ 2 * Real.sqrt (s : ℝ) := by positivity
    have h2 : 0 ≤ 3 * Real.sqrt (nndist s (s / A) : ℝ) := by positivity
    nlinarith [hsq, h1, h2]
  have h := measure_lt_neg_ge_gaussianReal hX hvpos hcpos hcale
  have hset : {ω | X ω < -(2 * Real.sqrt (s : ℝ))} =
      {ω | X ω < -(2 * Real.sqrt (s : ℝ))} := rfl
  simpa using h

private lemma measure_ge_le_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v V : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hV : v ≤ V) (hV0 : 0 < V) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | a ≤ X ω} ≤ Real.exp (- a ^ 2 / (2 * (V : ℝ))) := by
  let t : ℝ := a / (V : ℝ)
  have hVr : 0 < (V : ℝ) := by exact_mod_cast hV0
  have ht0 : 0 ≤ t := by positivity
  have hInt : Integrable (fun ω => Real.exp (t * X ω)) P := by
    have h := hX.integrable_comp (f := fun x : ℝ => Real.exp (t * x))
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v) t)
    simpa [Function.comp_def] using h
  have h := measure_ge_le_exp_mul_mgf (μ := P) (X := X) a ht0 hInt
  calc
    P.real {ω | a ≤ X ω}
        ≤ Real.exp (-t * a) * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
          simpa [mgf_gaussianReal hX t] using h
    _ = Real.exp (-(t * a) + (v : ℝ) * t ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
    _ ≤ Real.exp (- a ^ 2 / (2 * (V : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hvr : (v : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
      have h1 : (v : ℝ) * t ^ 2 / 2 ≤ (V : ℝ) * t ^ 2 / 2 := by gcongr
      have h2 : -(t * a) + (V : ℝ) * t ^ 2 / 2 = - a ^ 2 / (2 * (V : ℝ)) := by
        dsimp [t]
        field_simp [hVr.ne']
        ring
      linarith

private lemma measure_le_neg_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v V : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hV : v ≤ V) (hV0 : 0 < V) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | X ω ≤ -a} ≤ Real.exp (- a ^ 2 / (2 * (V : ℝ))) := by
  let t : ℝ := -a / (V : ℝ)
  have hVr : 0 < (V : ℝ) := by exact_mod_cast hV0
  have ht : t ≤ 0 := by
    have h : 0 ≤ a / (V : ℝ) := by positivity
    have h' : -(a / (V : ℝ)) ≤ 0 := neg_nonpos.mpr h
    simpa [t, neg_div] using h' 
  have hInt : Integrable (fun ω => Real.exp (t * X ω)) P := by
    have h := hX.integrable_comp (f := fun x : ℝ => Real.exp (t * x))
      (integrable_exp_mul_gaussianReal (μ := 0) (v := v) t)
    simpa [Function.comp_def] using h
  have h := measure_le_le_exp_mul_mgf (μ := P) (X := X) (-a) ht hInt
  calc
    P.real {ω | X ω ≤ -a}
        ≤ Real.exp (-t * (-a)) * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
          simpa [mgf_gaussianReal hX t] using h
    _ = Real.exp (t * a + (v : ℝ) * t ^ 2 / 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
    _ ≤ Real.exp (- a ^ 2 / (2 * (V : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hvr : (v : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
      have h1 : (v : ℝ) * t ^ 2 / 2 ≤ (V : ℝ) * t ^ 2 / 2 := by gcongr
      have h2 : t * a + (V : ℝ) * t ^ 2 / 2 = - a ^ 2 / (2 * (V : ℝ)) := by
        dsimp [t]
        field_simp [hVr.ne']
        ring
      linarith

private lemma measure_abs_ge_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v V : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hV : v ≤ V) (hV0 : 0 < V) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | a ≤ |X ω|} ≤ 2 * Real.exp (- a ^ 2 / (2 * (V : ℝ))) := by
  have hsub : {ω | a ≤ |X ω|} ⊆ {ω | a ≤ X ω} ∪ {ω | X ω ≤ -a} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_cases hx : 0 ≤ X ω
    · left
      rw [abs_of_nonneg hx] at hω
      exact hω
    · right
      have hxneg : X ω < 0 := lt_of_not_ge hx
      rw [abs_of_neg hxneg] at hω
      linarith
  calc
    P.real {ω | a ≤ |X ω|}
        ≤ P.real ({ω | a ≤ X ω} ∪ {ω | X ω ≤ -a}) := measureReal_mono hsub
    _ ≤ P.real {ω | a ≤ X ω} + P.real {ω | X ω ≤ -a} := measureReal_union_le _ _
    _ ≤ Real.exp (- a ^ 2 / (2 * (V : ℝ))) +
          Real.exp (- a ^ 2 / (2 * (V : ℝ))) := by
        gcongr
        · exact measure_ge_le_gaussianReal hX hV hV0 ha
        · exact measure_le_neg_gaussianReal hX hV hV0 ha
    _ = 2 * Real.exp (- a ^ 2 / (2 * (V : ℝ))) := by ring

private noncomputable def gtR (n : ℕ) : ℝ≥0 := (1 / 2 : ℝ≥0) ^ n

private noncomputable def gtA (n : ℕ) : ℝ≥0 := ((n + 2 : ℝ≥0) ^ 4)

private noncomputable def gtQ (n : ℕ) : ℝ≥0 := (gtA n) ^ 8

private noncomputable def gtH (δ : ℝ) (n : ℕ) : ℝ≥0 := (gtR n) ^ (2 * (1 - δ))

private noncomputable def gtS0 (n : ℕ) : ℝ≥0 := gtA n * (gtR n) ^ 2

private noncomputable def gtS (n k : ℕ) : ℝ≥0 := gtS0 n * (gtQ n) ^ k

private noncomputable def gtCδ (δ : ℝ) : ℝ := δ * Real.log 2 / 256

private noncomputable def gtM (δ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (gtCδ δ * (n : ℝ) / Real.log ((n : ℝ) + 2))

private def gtTr (F : Set ℝ≥0) (n k : ℕ) : Prop :=
  ∃ z ∈ F, gtS n k / gtA n ≤ z ∧ z ≤ gtA n * gtS n k

open Classical in
private noncomputable def gtZ (F : Set ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  if h : gtTr F n k then Classical.choose h else 0

open Classical in
private noncomputable def gtGapI {ι : Type*} (g d : ι → ℝ≥0) (n k : ℕ) : Option ι :=
  if h : ∃ i, g i < gtS n k / gtA n ∧ gtA n * gtS n k < d i then
    some (Classical.choose h) else none

open Classical in
private noncomputable def gtDrv {ι : Type*} (F : Set ℝ≥0) (g d : ι → ℝ≥0)
    (n k : ℕ) (j : Bool) : Option (ι × Bool) :=
  if gtTr F n k then none
  else
    match gtGapI g d n k with
    | some i => some (i, j)
    | none => none

open Classical in
private noncomputable def gtLo {ι : Type*} (F : Set ℝ≥0) (_g _d : ι → ℝ≥0)
    (n k : ℕ) (_j : Bool) : ℝ≥0 :=
  if gtTr F n k then gtZ F n k / gtA n else gtS n k / gtA n

open Classical in
private noncomputable def gtHi {ι : Type*} (F : Set ℝ≥0) (_g _d : ι → ℝ≥0)
    (n k : ℕ) (_j : Bool) : ℝ≥0 :=
  if gtTr F n k then gtZ F n k else gtS n k

private noncomputable def gtInc {Ω ι : Type*} (δ : ℝ) (F : Set ℝ≥0) (g d : ι → ℝ≥0)
    (B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ) (n : ℕ) (t : Fin (gtM δ n)) (j : Bool)
    (ω : Ω) : ℝ :=
  B (gtDrv F g d n t.val j) (gtHi F g d n t.val j) ω -
    B (gtDrv F g d n t.val j) (gtLo F g d n t.val j) ω

open Classical in
private noncomputable def gtSuccessSetFin {ι : Type*} (δ : ℝ) (F : Set ℝ≥0)
    (_g _d : ι → ℝ≥0) (n : ℕ) (t : Fin (gtM δ n)) : Set (Bool → ℝ) :=
  if gtTr F n t.val then
    {f | f false < -2 * Real.sqrt (gtZ F n t.val : ℝ)}
  else
    {f | ∀ j : Bool, f j < -2 * Real.sqrt (gtS n t.val : ℝ)}

private lemma gtA_ge_two (n : ℕ) : (2 : ℝ≥0) ≤ gtA n := by
  dsimp [gtA]
  have hbase : (2 : ℝ≥0) ≤ (n + 2 : ℝ≥0) := by
    exact_mod_cast (show 2 ≤ n + 2 by omega)
  calc
    (2 : ℝ≥0) ≤ 16 := by norm_num
    _ = (2 : ℝ≥0) ^ 4 := by norm_num
    _ ≤ (n + 2 : ℝ≥0) ^ 4 := by gcongr

private lemma gtA_pos (n : ℕ) : 0 < gtA n :=
  lt_of_lt_of_le zero_lt_two (gtA_ge_two n)

private lemma gtR_pos (n : ℕ) : 0 < gtR n := by
  dsimp [gtR]
  exact pow_pos (by norm_num) n

private lemma gtQ_one (n : ℕ) : (1 : ℝ≥0) ≤ gtQ n := by
  dsimp [gtQ]
  exact pow_le_pow_right' (le_trans (by norm_num) (gtA_ge_two n)) (by norm_num : 0 ≤ 8)

private lemma gtQ_pos (n : ℕ) : 0 < gtQ n :=
  lt_of_lt_of_le zero_lt_one (gtQ_one n)

private lemma gtS_pos (n k : ℕ) : 0 < gtS n k := by
  dsimp [gtS, gtS0]
  exact mul_pos (mul_pos (gtA_pos n) (pow_pos (gtR_pos n) 2)) (pow_pos (gtQ_pos n) k)

private noncomputable def gtTrialFail {Ω ι : Type*} (δ : ℝ) (F : Set ℝ≥0)
    (g d : ι → ℝ≥0) (B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ)
    (n : ℕ) (t : Fin (gtM δ n)) : Set Ω :=
  (fun ω (j : Bool) => gtInc δ F g d B n t j ω) ⁻¹'
    (gtSuccessSetFin δ F g d n t)ᶜ

private noncomputable def gtAllFail {Ω ι : Type*} (δ : ℝ) (F : Set ℝ≥0)
    (g d : ι → ℝ≥0) (B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ) (n : ℕ) : Set Ω :=
  ⋂ t : Fin (gtM δ n), gtTrialFail δ F g d B n t

open Classical in
private noncomputable def gtTrialErr {Ω ι : Type*} (δ : ℝ) (F : Set ℝ≥0)
    (g d : ι → ℝ≥0) (l : ι → Bool → ℝ≥0)
    (B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ)
    (n : ℕ) (t : Fin (gtM δ n)) : Set Ω :=
  if gtTr F n t.val then
    {ω | Real.sqrt (gtZ F n t.val : ℝ) <
      |B none (gtZ F n t.val / gtA n) ω|}
  else
    match gtGapI g d n t.val with
    | none => ∅
    | some i =>
      let c : ℝ := Real.sqrt (gtS n t.val : ℝ) / 4
      {ω | c < |B none (g i) ω| ∨
           (∃ j : Bool, c < |B (some (i, j)) (gtS n t.val / gtA n) ω|) ∨
           (∃ j : Bool, c < |(gtS n t.val : ℝ) / (l i j : ℝ) *
             B (some (i, j)) (l i j) ω|) ∨
           (∃ j : Bool, c < |(gtS n t.val : ℝ) / (l i j : ℝ) *
             (B none (d i) ω - B none (g i) ω)|)}

private noncomputable def gtErrSet {Ω ι : Type*} (δ : ℝ) (F : Set ℝ≥0)
    (g d : ι → ℝ≥0) (l : ι → Bool → ℝ≥0)
    (B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ) (n : ℕ) : Set Ω :=
  ⋃ t : Fin (gtM δ n), gtTrialErr δ F g d l B n t

private lemma gtSuccessSetFin_meas {ι : Type*} (δ : ℝ) (F : Set ℝ≥0)
    (g d : ι → ℝ≥0) (n : ℕ) (t : Fin (gtM δ n)) :
    MeasurableSet (gtSuccessSetFin δ F g d n t) := by
  classical
  dsimp [gtSuccessSetFin]
  by_cases htr : gtTr F n t.val
  · simp only [htr, ite_true]
    exact measurableSet_lt
      ((measurable_pi_apply false : Measurable (fun f : Bool → ℝ => f false)))
      measurable_const
  · simp only [htr, ite_false]
    have hset : {f : Bool → ℝ | ∀ j : Bool, f j < -2 * Real.sqrt (gtS n t.val : ℝ)}
        = ⋂ j : Bool, {f : Bool → ℝ | f j < -2 * Real.sqrt (gtS n t.val : ℝ)} := by
      ext f
      simp
    rw [hset]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt
        ((measurable_pi_apply j : Measurable (fun f : Bool → ℝ => f j)))
        measurable_const

private lemma gtInc_aemeasurable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Set ℝ≥0} {g d : ι → ℝ≥0} {B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsPreBrownianReal (B k) P) (δ : ℝ) (n : ℕ)
    (t : Fin (gtM δ n)) (j : Bool) :
    AEMeasurable (fun ω => gtInc δ F g d B n t j ω) P := by
  exact ((hB (gtDrv F g d n t.val j)).aemeasurable (gtHi F g d n t.val j)).sub
    ((hB (gtDrv F g d n t.val j)).aemeasurable (gtLo F g d n t.val j))

private lemma trial_indep {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {F : Set ℝ≥0} {g d : ι → ℝ≥0} {B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ}
    (δ : ℝ) (n : ℕ)
    (hB : ∀ k, IsPreBrownianReal (B k) P)
    (hindep : iIndepFun (fun k ω t => B k t ω) P)
    (hA1 : (1 : ℝ≥0) ≤ gtA n)
    (hsep : ∀ k l : ℕ, k < l → l < gtM δ n →
      gtA n * gtS n k ≤ gtS n l / (gtA n) ^ 2)
    (htrz : ∀ k : ℕ, k < gtM δ n → gtTr F n k →
      gtZ F n k ∈ F ∧ gtS n k / gtA n ≤ gtZ F n k ∧
        gtZ F n k ≤ gtA n * gtS n k) :
    iIndepFun (fun t ω j => gtInc δ F g d B n t j ω) P := by
  classical
  have hApos : 0 < gtA n := gtA_pos n
  have hlo_le_hi : ∀ k j, gtLo F g d n k j ≤ gtHi F g d n k j := by
    intro k j
    by_cases htr : gtTr F n k
    · simp only [gtLo, gtHi, htr, ite_true]
      exact div_le_self zero_le hA1
    · simp only [gtLo, gtHi, htr, ite_false]
      exact div_le_self (le_of_lt (gtS_pos n k)) hA1
  have hhi_le : ∀ k j, k < gtM δ n → gtHi F g d n k j ≤ gtA n * gtS n k := by
    intro k j hk
    by_cases htr : gtTr F n k
    · have hz := (htrz k hk htr).2.2
      simpa [gtHi, htr] using hz
    · simp only [gtHi, htr, ite_false]
      exact le_mul_of_one_le_left (le_of_lt (gtS_pos n k)) hA1
  have hlo_ge : ∀ k j, k < gtM δ n →
      gtS n k / (gtA n) ^ 2 ≤ gtLo F g d n k j := by
    intro k j hk
    by_cases htr : gtTr F n k
    · have hz := (htrz k hk htr).2.1
      have h1 : gtS n k / (gtA n) ^ 2 = (gtS n k / gtA n) / gtA n := by
        rw [div_div, sq]
      simp only [gtLo, htr, ite_true]
      rw [h1]
      exact div_le_div_of_nonneg_right hz hApos.le
    · simp only [gtLo, htr, ite_false]
      have h2 : gtS n k / (gtA n) ^ 2 ≤ gtS n k / gtA n := by
        rw [div_le_div_iff₀ (pow_pos hApos 2) hApos]
        have hA2 : gtA n ≤ (gtA n) ^ 2 := by
          simpa using pow_le_pow_right' hA1 (by norm_num : 1 ≤ 2)
        exact mul_le_mul_of_nonneg_left hA2 (le_of_lt (gtS_pos n k))
      exact h2
  let e := Equiv.sigmaEquivProd (Fin (gtM δ n)) Bool
  have hjoint : HasGaussianLaw
      (fun ω (p : Fin (gtM δ n) × Bool) => gtInc δ F g d B n p.1 p.2 ω) P :=
    hasGaussianLaw_increments hB hindep
      (fun p : Fin (gtM δ n) × Bool => gtDrv F g d n p.1.val p.2)
      (fun p => gtLo F g d n p.1.val p.2)
      (fun p => gtHi F g d n p.1.val p.2)
  have hGPProd : IsGaussianProcess
      (fun (p : Fin (gtM δ n) × Bool) (ω : Ω) => gtInc δ F g d B n p.1 p.2 ω) P :=
    isGaussianProcess_of_hasGaussianLaw_fintype hjoint
  have hGPSigma : IsGaussianProcess
      (fun (p : Sigma (fun _ : Fin (gtM δ n) => Bool)) (ω : Ω) =>
        gtInc δ F g d B n p.1 p.2 ω) P := by
    have h := hGPProd.comp_right e
    simpa [e, Function.comp_def] using h
  refine hGPSigma.iIndepFun_of_covariance_eq_zero ?_ ?_
  · intro t j
    exact ((hB (gtDrv F g d n t.val j)).aemeasurable (gtHi F g d n t.val j)).sub
      ((hB (gtDrv F g d n t.val j)).aemeasurable (gtLo F g d n t.val j))
  · intro t1 t2 ht12 j1 j2
    have hdisj : gtDrv F g d n t1.val j1 ≠ gtDrv F g d n t2.val j2 ∨
        gtHi F g d n t1.val j1 ≤ gtLo F g d n t2.val j2 ∨
        gtHi F g d n t2.val j2 ≤ gtLo F g d n t1.val j1 := by
      rcases lt_or_gt_of_ne (fun h => ht12 (Fin.ext h)) with hlt | hgt
      · right; left
        exact (hhi_le t1.val j1 t1.isLt).trans
          ((hsep t1.val t2.val hlt t2.isLt).trans (hlo_ge t2.val j2 t2.isLt))
      · right; right
        exact (hhi_le t2.val j2 t2.isLt).trans
          ((hsep t2.val t1.val hgt t1.isLt).trans (hlo_ge t1.val j1 t1.isLt))
    change cov[fun ω =>
        B (gtDrv F g d n t1.val j1) (gtHi F g d n t1.val j1) ω -
          B (gtDrv F g d n t1.val j1) (gtLo F g d n t1.val j1) ω,
      fun ω =>
        B (gtDrv F g d n t2.val j2) (gtHi F g d n t2.val j2) ω -
          B (gtDrv F g d n t2.val j2) (gtLo F g d n t2.val j2) ω; P] = 0
    exact cov_increment_eq_zero hB hindep (hlo_le_hi t1.val j1) (hlo_le_hi t2.val j2) hdisj

private lemma dyadic_at_scale {Ω ι : Type*} [MeasurableSpace Ω]
    {F : Set ℝ≥0} {g d : ι → ℝ≥0} {l : ι → Bool → ℝ≥0}
    {B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ}
    (δ : ℝ) (n : ℕ) (ω : Ω)
    (hl : ∀ i j, d i - g i ≤ l i j)
    (hA1 : (1 : ℝ≥0) ≤ gtA n) (hA2 : (2 : ℝ≥0) ≤ gtA n)
    (hAs : ∀ k : ℕ, k < gtM δ n → gtA n * gtS n k ≤ gtH δ n)
    (htrz : ∀ k : ℕ, k < gtM δ n → gtTr F n k →
      gtZ F n k ∈ F ∧ gtS n k / gtA n ≤ gtZ F n k ∧
        gtZ F n k ≤ gtA n * gtS n k)
    (hgap : ∀ k : ℕ, k < gtM δ n → ¬ gtTr F n k →
      ∃ i, gtGapI g d n k = some i ∧ g i < gtS n k / gtA n ∧
        gtA n * gtS n k < d i)
    (hnotErr : ω ∉ gtErrSet δ F g d l B n)
    (hnotFail : ω ∉ gtAllFail δ F g d B n) :
    (∃ t ∈ F, t ≤ gtH δ n ∧ B none t ω ≤ -(gtR n : ℝ)) ∨
      ∃ i, g i < gtH δ n ∧ ∀ j : Bool,
        ∃ t ≤ min (l i j) (gtH δ n),
          drivenBridge (fun u => B (some (i, j)) u ω) (l i j)
            (B none (g i) ω) (B none (d i) ω) t ≤ -(gtR n : ℝ) := by
  classical
  have hnotall : ∃ t : Fin (gtM δ n), ω ∉ gtTrialFail δ F g d B n t := by
    by_contra h
    push Not at h
    apply hnotFail
    simp [gtAllFail, h]
  obtain ⟨t, ht⟩ := hnotall
  have hsucc : (fun j : Bool => gtInc δ F g d B n t j ω) ∈
      gtSuccessSetFin δ F g d n t := by
    by_contra h
    apply ht
    simpa [gtTrialFail] using h
  have hnotTE : ω ∉ gtTrialErr δ F g d l B n t := by
    intro h
    exact hnotErr (by
      dsimp [gtErrSet]
      exact Set.mem_iUnion_of_mem t h)
  have hApos : 0 < gtA n := lt_of_lt_of_le zero_lt_two hA2
  by_cases htr : gtTr F n t.val
  · left
    obtain ⟨hzF, hzlo, hzhi⟩ := htrz t.val t.isLt htr
    have hsucc' : gtInc δ F g d B n t false ω <
        -2 * Real.sqrt (gtZ F n t.val : ℝ) := by
      simpa [gtSuccessSetFin, htr] using hsucc
    have hErrEq : gtTrialErr δ F g d l B n t =
        {ω | Real.sqrt (gtZ F n t.val : ℝ) <
          |B none (gtZ F n t.val / gtA n) ω|} := by
      dsimp [gtTrialErr]
      simp [htr]
    rw [hErrEq] at hnotTE
    have hWabs : |B none (gtZ F n t.val / gtA n) ω| ≤
        Real.sqrt (gtZ F n t.val : ℝ) := le_of_not_gt hnotTE
    have hz_le_H : gtZ F n t.val ≤ gtH δ n :=
      hzhi.trans (hAs t.val t.isLt)
    have hr_le_sqrt : (gtR n : ℝ) ≤ Real.sqrt (gtZ F n t.val : ℝ) := by
      have hzloR : (gtS n t.val : ℝ) / (gtA n : ℝ) ≤
          (gtZ F n t.val : ℝ) := by exact_mod_cast hzlo
      have hAposR : 0 < (gtA n : ℝ) := by exact_mod_cast hApos
      have hcastS : (gtS n t.val : ℝ) =
          (gtA n : ℝ) * (gtR n : ℝ) ^ 2 * ((gtQ n : ℝ) ^ t.val) := by
        dsimp [gtS, gtS0]
      have hQpow : (1 : ℝ) ≤ (gtQ n : ℝ) ^ t.val := by
        exact_mod_cast (one_le_pow₀ (gtQ_one n) (n := t.val))
      have hdiv : (gtS n t.val : ℝ) / (gtA n : ℝ) =
          (gtR n : ℝ) ^ 2 * ((gtQ n : ℝ) ^ t.val) := by
        rw [hcastS]
        field_simp [hAposR.ne']
      have hzge : (gtR n : ℝ) ^ 2 ≤ (gtZ F n t.val : ℝ) := by
        have hr2 : 0 ≤ (gtR n : ℝ) ^ 2 := sq_nonneg _
        nlinarith [hzloR, hdiv, hQpow, hr2]
      exact Real.le_sqrt_of_sq_le hzge
    have hinc_eq : gtInc δ F g d B n t false ω =
        B none (gtZ F n t.val) ω -
          B none (gtZ F n t.val / gtA n) ω := by
      simp [gtInc, gtDrv, gtHi, gtLo, htr]
    have hWz_le : B none (gtZ F n t.val) ω ≤ -(gtR n : ℝ) := by
      have hBA_le : B none (gtZ F n t.val / gtA n) ω ≤
          Real.sqrt (gtZ F n t.val : ℝ) :=
        (le_abs_self _).trans hWabs
      have hsum_eq : B none (gtZ F n t.val) ω =
          gtInc δ F g d B n t false ω +
            B none (gtZ F n t.val / gtA n) ω := by
        rw [hinc_eq]
        ring
      have hsq_eq : -2 * Real.sqrt (gtZ F n t.val : ℝ) +
          Real.sqrt (gtZ F n t.val : ℝ) =
          -Real.sqrt (gtZ F n t.val : ℝ) := by ring
      linarith
    exact ⟨gtZ F n t.val, hzF, hz_le_H, hWz_le⟩
  · right
    obtain ⟨i, hgiI, hg_lt, hd_gt⟩ := hgap t.val t.isLt htr
    have hsA_le_As : gtS n t.val / gtA n ≤ gtA n * gtS n t.val :=
      (div_le_self (gtS_pos n t.val).le hA1).trans
        (le_mul_of_one_le_left (gtS_pos n t.val).le hA1)
    have hg_ltH : g i < gtH δ n :=
      hg_lt.trans_le ((hsA_le_As).trans (hAs t.val t.isLt))
    have hs_le_H : gtS n t.val ≤ gtH δ n :=
      (le_mul_of_one_le_left (gtS_pos n t.val).le hA1).trans (hAs t.val t.isLt)
    have hg_lt_d : g i < d i :=
      hg_lt.trans (hsA_le_As.trans_lt hd_gt)
    have hg_le_dNN : g i ≤ d i := le_of_lt hg_lt_d
    have hdg_cast : ((d i - g i : ℝ≥0) : ℝ) = (d i : ℝ) - (g i : ℝ) :=
      NNReal.coe_sub hg_le_dNN
    have hs_le_l : ∀ j : Bool, gtS n t.val ≤ l i j := by
      intro j
      have hsRpos : 0 < (gtS n t.val : ℝ) := by
        exact_mod_cast gtS_pos n t.val
      have hA2R : (2 : ℝ) ≤ (gtA n : ℝ) := by exact_mod_cast hA2
      have hAposR : 0 < (gtA n : ℝ) := by positivity
      have hgR : (g i : ℝ) < (gtS n t.val : ℝ) / (gtA n : ℝ) := by exact_mod_cast hg_lt
      have hdR : (gtA n : ℝ) * (gtS n t.val : ℝ) < (d i : ℝ) := by exact_mod_cast hd_gt
      have hsA_le_half : (gtS n t.val : ℝ) / (gtA n : ℝ) ≤
          (gtS n t.val : ℝ) / 2 := by
        rw [div_le_div_iff₀ hAposR (by norm_num)]
        nlinarith [hsRpos, hA2R]
      have hdg_ge_s : (gtS n t.val : ℝ) ≤ (d i : ℝ) - (g i : ℝ) := by
        nlinarith [hgR, hdR, hsA_le_half, hsRpos, hA2R]
      have hlR : (d i : ℝ) - (g i : ℝ) ≤ (l i j : ℝ) := by
        rw [← hdg_cast]
        exact_mod_cast hl i j
      exact_mod_cast (hdg_ge_s.trans hlR)
    have hsucc' : ∀ j : Bool, gtInc δ F g d B n t j ω <
        -2 * Real.sqrt (gtS n t.val : ℝ) := by
      simpa [gtSuccessSetFin, htr] using hsucc
    let c : ℝ := Real.sqrt (gtS n t.val : ℝ) / 4
    have hErrEq : gtTrialErr δ F g d l B n t =
        {ω | c < |B none (g i) ω| ∨
             (∃ j : Bool, c < |B (some (i, j)) (gtS n t.val / gtA n) ω|) ∨
             (∃ j : Bool, c < |(gtS n t.val : ℝ) / (l i j : ℝ) *
               B (some (i, j)) (l i j) ω|) ∨
             (∃ j : Bool, c < |(gtS n t.val : ℝ) / (l i j : ℝ) *
               (B none (d i) ω - B none (g i) ω)|)} := by
      dsimp [gtTrialErr]
      simp only [htr, ite_false]
      rw [hgiI]
    rw [hErrEq] at hnotTE
    have hnot : ¬ (c < |B none (g i) ω| ∨
        (∃ j : Bool, c < |B (some (i, j)) (gtS n t.val / gtA n) ω|) ∨
        (∃ j : Bool, c < |(gtS n t.val : ℝ) / (l i j : ℝ) *
          B (some (i, j)) (l i j) ω|) ∨
        (∃ j : Bool, c < |(gtS n t.val : ℝ) / (l i j : ℝ) *
          (B none (d i) ω - B none (g i) ω)|)) := by
      simpa [Set.mem_ofPred_eq] using hnotTE
    push Not at hnot
    rcases hnot with ⟨hWg_le, hBA_le, hBL_le, hWinc_le⟩
    have hs_ge_r2 : (gtR n : ℝ) ^ 2 ≤ (gtS n t.val : ℝ) := by
      have hcastS : (gtS n t.val : ℝ) =
          (gtA n : ℝ) * (gtR n : ℝ) ^ 2 * ((gtQ n : ℝ) ^ t.val) := by
        dsimp [gtS, gtS0]
      have hA1R : (1 : ℝ) ≤ (gtA n : ℝ) := by exact_mod_cast hA1
      have hQpow : (1 : ℝ) ≤ (gtQ n : ℝ) ^ t.val := by
        exact_mod_cast (one_le_pow₀ (gtQ_one n) (n := t.val))
      have hAQ : (1 : ℝ) ≤ (gtA n : ℝ) * ((gtQ n : ℝ) ^ t.val) := by
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (gtA n : ℝ) * ((gtQ n : ℝ) ^ t.val) := by gcongr
      calc
        (gtR n : ℝ) ^ 2 = (gtR n : ℝ) ^ 2 * 1 := by ring
        _ ≤ (gtR n : ℝ) ^ 2 * ((gtA n : ℝ) * ((gtQ n : ℝ) ^ t.val)) := by gcongr
        _ = (gtA n : ℝ) * (gtR n : ℝ) ^ 2 * ((gtQ n : ℝ) ^ t.val) := by ring
        _ = (gtS n t.val : ℝ) := hcastS.symm
    have hsqrt_ge : (gtR n : ℝ) ≤ Real.sqrt (gtS n t.val : ℝ) :=
      Real.le_sqrt_of_sq_le hs_ge_r2
    refine ⟨i, hg_ltH, ?_⟩
    intro j
    have hs_le_min : gtS n t.val ≤ min (l i j) (gtH δ n) :=
      le_min (hs_le_l j) hs_le_H
    refine ⟨gtS n t.val, hs_le_min, ?_⟩
    have hbridge_eq :
        drivenBridge (fun u => B (some (i, j)) u ω) (l i j)
            (B none (g i) ω) (B none (d i) ω) (gtS n t.val) =
          gtInc δ F g d B n t j ω +
            (B none (g i) ω + B (some (i, j)) (gtS n t.val / gtA n) ω -
              (gtS n t.val : ℝ) / (l i j : ℝ) * B (some (i, j)) (l i j) ω +
              (gtS n t.val : ℝ) / (l i j : ℝ) *
                (B none (d i) ω - B none (g i) ω)) := by
      dsimp [drivenBridge, gtInc, gtDrv, gtHi, gtLo]
      simp [htr, hgiI]
      ring
    have herr_abs : |B none (g i) ω + B (some (i, j)) (gtS n t.val / gtA n) ω -
          (gtS n t.val : ℝ) / (l i j : ℝ) * B (some (i, j)) (l i j) ω +
          (gtS n t.val : ℝ) / (l i j : ℝ) *
            (B none (d i) ω - B none (g i) ω)| ≤
        Real.sqrt (gtS n t.val : ℝ) := by
      have h1 : |B none (g i) ω + B (some (i, j)) (gtS n t.val / gtA n) ω -
            (gtS n t.val : ℝ) / (l i j : ℝ) * B (some (i, j)) (l i j) ω +
            (gtS n t.val : ℝ) / (l i j : ℝ) *
              (B none (d i) ω - B none (g i) ω)| ≤
          |B none (g i) ω + B (some (i, j)) (gtS n t.val / gtA n) ω -
            (gtS n t.val : ℝ) / (l i j : ℝ) * B (some (i, j)) (l i j) ω| +
          |(gtS n t.val : ℝ) / (l i j : ℝ) *
              (B none (d i) ω - B none (g i) ω)| := abs_add_le _ _
      have h2 : |B none (g i) ω + B (some (i, j)) (gtS n t.val / gtA n) ω -
            (gtS n t.val : ℝ) / (l i j : ℝ) * B (some (i, j)) (l i j) ω| ≤
          |B none (g i) ω + B (some (i, j)) (gtS n t.val / gtA n) ω| +
          |(gtS n t.val : ℝ) / (l i j : ℝ) * B (some (i, j)) (l i j) ω| :=
        abs_sub _ _
      have h3 : |B none (g i) ω + B (some (i, j)) (gtS n t.val / gtA n) ω| ≤
          |B none (g i) ω| + |B (some (i, j)) (gtS n t.val / gtA n) ω| :=
        abs_add_le _ _
      have hc4 : 4 * c = Real.sqrt (gtS n t.val : ℝ) := by
        dsimp [c]; ring
      linarith [h1, h2, h3, hWg_le, hBA_le j, hBL_le j, hWinc_le j]
    have hbridge_le :
        drivenBridge (fun u => B (some (i, j)) u ω) (l i j)
            (B none (g i) ω) (B none (d i) ω) (gtS n t.val) ≤
          -(gtR n : ℝ) := by
      rw [hbridge_eq]
      have herr_le : B none (g i) ω + B (some (i, j)) (gtS n t.val / gtA n) ω -
            (gtS n t.val : ℝ) / (l i j : ℝ) * B (some (i, j)) (l i j) ω +
            (gtS n t.val : ℝ) / (l i j : ℝ) *
              (B none (d i) ω - B none (g i) ω) ≤
          Real.sqrt (gtS n t.val : ℝ) :=
        (le_abs_self _).trans herr_abs
      linarith [hsucc' j, herr_le, hsqrt_ge]
    exact hbridge_le

private lemma trial_fail_bound {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {F : Set ℝ≥0} {g d : ι → ℝ≥0} {B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ}
    (δ : ℝ) (n : ℕ) (t : Fin (gtM δ n))
    (hB : ∀ k, IsPreBrownianReal (B k) P)
    (hindep : iIndepFun (fun k ω t => B k t ω) P)
    (hA2 : (2 : ℝ≥0) ≤ gtA n)
    (hspos : 0 < gtS n t.val)
    (htrz : gtTr F n t.val →
      gtZ F n t.val ∈ F ∧ gtS n t.val / gtA n ≤ gtZ F n t.val ∧
        gtZ F n t.val ≤ gtA n * gtS n t.val)
    (hgap : ¬ gtTr F n t.val →
      ∃ i, gtGapI g d n t.val = some i ∧ g i < gtS n t.val / gtA n ∧
        gtA n * gtS n t.val < d i)
    {p0 pR : ℝ}
    (hp0def : p0 = (gaussianReal 0 (1 : ℝ≥0)).real (Set.Iio (-3)))
    (hp0pos : 0 < p0) (_hp0le : p0 ≤ 1)
    (hpRle0 : pR ≤ p0) (hpRleSq : pR ≤ p0 ^ 2) :
    P.real (gtTrialFail δ F g d B n t) ≤ 1 - pR := by
  classical
  let S : Set Ω := (fun ω (j : Bool) => gtInc δ F g d B n t j ω) ⁻¹'
    gtSuccessSetFin δ F g d n t
  have hFail_eq : gtTrialFail δ F g d B n t = Sᶜ := rfl
  have hApos : 0 < gtA n := gtA_pos n
  by_cases htr' : gtTr F n t.val
  · obtain ⟨_, hzlo, _⟩ := htrz htr'
    have hzpos : 0 < gtZ F n t.val := lt_of_lt_of_le (div_pos hspos hApos) hzlo
    have hSucc_eq : S = {ω | gtInc δ F g d B n t false ω <
        -(2 * Real.sqrt (gtZ F n t.val : ℝ))} := by
      dsimp [S, gtSuccessSetFin]
      simp [htr']
    have hinc_eq : (fun ω => gtInc δ F g d B n t false ω) =
        fun ω => B none (gtZ F n t.val) ω - B none (gtZ F n t.val / gtA n) ω := by
      funext ω
      simp [gtInc, gtDrv, gtHi, gtLo, htr']
    have hlaw : HasLaw (fun ω => gtInc δ F g d B n t false ω)
        (gaussianReal 0 (nndist (gtZ F n t.val) (gtZ F n t.val / gtA n))) P := by
      rw [hinc_eq]
      exact (hB none).hasLaw_sub (gtZ F n t.val) (gtZ F n t.val / gtA n)
    have hlow := measure_lt_neg_ge_nndist_div hlaw hA2 hzpos
    have hSucc_low : p0 ≤ P.real S := by
      rw [hSucc_eq, hp0def]
      exact hlow
    have hnull : NullMeasurableSet S P := by
      rw [hSucc_eq]
      change NullMeasurableSet ((fun ω => gtInc δ F g d B n t false ω) ⁻¹'
        {x : ℝ | x < -(2 * Real.sqrt (gtZ F n t.val : ℝ))}) P
      exact (gtInc_aemeasurable hB δ n t false).nullMeasurableSet_preimage
        (measurableSet_lt measurable_id measurable_const)
    have hcompl : P.real (gtTrialFail δ F g d B n t) = 1 - P.real S := by
      rw [hFail_eq, measureReal_compl₀ hnull, probReal_univ]
    rw [hcompl]
    linarith [hSucc_low, hpRle0]
  · obtain ⟨i, hgiI, hg_lt, _⟩ := hgap htr'
    have hSucc_eq : S =
        {ω | gtInc δ F g d B n t false ω < -2 * Real.sqrt (gtS n t.val : ℝ)} ∩
        {ω | gtInc δ F g d B n t true ω < -2 * Real.sqrt (gtS n t.val : ℝ)} := by
      dsimp [S, gtSuccessSetFin]
      simp [htr', Bool.forall_bool]
      ext ω
      simp
    have hlaw : ∀ j : Bool, HasLaw (fun ω => gtInc δ F g d B n t j ω)
        (gaussianReal 0 (nndist (gtS n t.val) (gtS n t.val / gtA n))) P := by
      intro j
      have hinc_eq : (fun ω => gtInc δ F g d B n t j ω) =
          fun ω => B (some (i, j)) (gtS n t.val) ω -
            B (some (i, j)) (gtS n t.val / gtA n) ω := by
        funext ω
        simp [gtInc, gtDrv, gtHi, gtLo, htr', hgiI]
      rw [hinc_eq]
      exact (hB (some (i, j))).hasLaw_sub (gtS n t.val) (gtS n t.val / gtA n)
    have hlow : ∀ j : Bool,
        p0 ≤ P.real {ω | gtInc δ F g d B n t j ω < -2 * Real.sqrt (gtS n t.val : ℝ)} := by
      intro j
      have h := measure_lt_neg_ge_nndist_div (hlaw j) hA2 hspos
      have hset : {ω | gtInc δ F g d B n t j ω <
            -(2 * Real.sqrt (gtS n t.val : ℝ))} =
          {ω | gtInc δ F g d B n t j ω < -2 * Real.sqrt (gtS n t.val : ℝ)} := by
        ext ω
        ring_nf
      simpa [hset, hp0def] using h
    have hind : IndepFun (fun ω => gtInc δ F g d B n t false ω)
        (fun ω => gtInc δ F g d B n t true ω) P := by
      have h := indepFun_increment_of_driver_ne hindep
        (k := some (i, false)) (l := some (i, true)) (by simp)
        (a := gtS n t.val / gtA n) (b := gtS n t.val)
        (c := gtS n t.val / gtA n) (e := gtS n t.val)
      simpa [gtInc, gtDrv, gtHi, gtLo, htr', hgiI] using h
    have hmeas : MeasurableSet {x : ℝ | x < -2 * Real.sqrt (gtS n t.val : ℝ)} :=
      measurableSet_lt measurable_id measurable_const
    have hinter := measureReal_inter_preimage_eq_mul_of_indepFun hind hmeas hmeas
    have hSucc_low : p0 ^ 2 ≤ P.real S := by
      rw [hSucc_eq]
      change p0 ^ 2 ≤ P.real
        ((fun ω => gtInc δ F g d B n t false ω) ⁻¹' {x : ℝ | x < -2 * Real.sqrt (gtS n t.val : ℝ)} ∩
         (fun ω => gtInc δ F g d B n t true ω) ⁻¹' {x : ℝ | x < -2 * Real.sqrt (gtS n t.val : ℝ)})
      rw [hinter]
      change p0 ^ 2 ≤ P.real {ω | gtInc δ F g d B n t false ω < -2 * Real.sqrt (gtS n t.val : ℝ)} *
        P.real {ω | gtInc δ F g d B n t true ω < -2 * Real.sqrt (gtS n t.val : ℝ)}
      have h0 := hlow false
      have h1 := hlow true
      nlinarith [hp0pos, h0, h1]
    have hnull0 : NullMeasurableSet
        {ω | gtInc δ F g d B n t false ω < -2 * Real.sqrt (gtS n t.val : ℝ)} P := by
      change NullMeasurableSet ((fun ω => gtInc δ F g d B n t false ω) ⁻¹'
        {x : ℝ | x < -2 * Real.sqrt (gtS n t.val : ℝ)}) P
      exact (gtInc_aemeasurable hB δ n t false).nullMeasurableSet_preimage
        (measurableSet_lt measurable_id measurable_const)
    have hnull1 : NullMeasurableSet
        {ω | gtInc δ F g d B n t true ω < -2 * Real.sqrt (gtS n t.val : ℝ)} P := by
      change NullMeasurableSet ((fun ω => gtInc δ F g d B n t true ω) ⁻¹'
        {x : ℝ | x < -2 * Real.sqrt (gtS n t.val : ℝ)}) P
      exact (gtInc_aemeasurable hB δ n t true).nullMeasurableSet_preimage
        (measurableSet_lt measurable_id measurable_const)
    have hnull : NullMeasurableSet S P := by
      rw [hSucc_eq]
      exact hnull0.inter hnull1
    have hcompl : P.real (gtTrialFail δ F g d B n t) = 1 - P.real S := by
      rw [hFail_eq, measureReal_compl₀ hnull, probReal_univ]
    rw [hcompl]
    linarith [hSucc_low, hpRleSq]

private lemma trial_err_bound {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {F : Set ℝ≥0} {g d : ι → ℝ≥0} {l : ι → Bool → ℝ≥0}
    {B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ}
    (δ : ℝ) (n : ℕ) (t : Fin (gtM δ n))
    (hB : ∀ k, IsPreBrownianReal (B k) P)
    (hA2 : (2 : ℝ≥0) ≤ gtA n)
    (hspos : 0 < gtS n t.val)
    (htr : gtTr F n t.val →
      gtZ F n t.val ∈ F ∧ gtS n t.val / gtA n ≤ gtZ F n t.val ∧
        gtZ F n t.val ≤ gtA n * gtS n t.val)
    (hgap : ¬ gtTr F n t.val →
      ∃ i, gtGapI g d n t.val = some i ∧ g i < gtS n t.val / gtA n ∧
        gtA n * gtS n t.val < d i)
    (hl : ∀ i j, d i - g i ≤ l i j) :
    P.real (gtTrialErr δ F g d l B n t) ≤ 16 * Real.exp (-(gtA n : ℝ) / 64) := by
  classical
  have hApos : 0 < gtA n := lt_of_lt_of_le zero_lt_two hA2
  have hAposR : 0 < (gtA n : ℝ) := by exact_mod_cast hApos
  have hsR : 0 < (gtS n t.val : ℝ) := by exact_mod_cast hspos
  by_cases htr' : gtTr F n t.val
  · obtain ⟨_, hzlo, _⟩ := htr htr'
    have hzpos : 0 < gtZ F n t.val := lt_of_lt_of_le (div_pos hspos hApos) hzlo
    have hzR : 0 < (gtZ F n t.val : ℝ) := by exact_mod_cast hzpos
    have hVpos : 0 < gtZ F n t.val / gtA n := div_pos hzpos hApos
    have htail := measure_abs_ge_gaussianReal (P := P)
      (X := fun ω => B none (gtZ F n t.val / gtA n) ω)
      (v := gtZ F n t.val / gtA n) (V := gtZ F n t.val / gtA n)
      ((hB none).hasLaw_eval (gtZ F n t.val / gtA n)) le_rfl hVpos
      (a := Real.sqrt (gtZ F n t.val : ℝ)) (Real.sqrt_nonneg _)
    have hErr : gtTrialErr δ F g d l B n t =
        {ω | Real.sqrt (gtZ F n t.val : ℝ) <
          |B none (gtZ F n t.val / gtA n) ω|} := by
      dsimp [gtTrialErr]
      simp only [htr', ite_true]
    rw [hErr]
    have hsub : {ω | Real.sqrt (gtZ F n t.val : ℝ) <
          |B none (gtZ F n t.val / gtA n) ω|} ⊆
        {ω | Real.sqrt (gtZ F n t.val : ℝ) ≤
          |B none (gtZ F n t.val / gtA n) ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact le_of_lt hω
    have hexp' : -(Real.sqrt (gtZ F n t.val : ℝ)) ^ 2 /
        (2 * ((gtZ F n t.val / gtA n : ℝ≥0) : ℝ)) = -(gtA n : ℝ) / 2 := by
      rw [Real.sq_sqrt hzR.le]
      push_cast
      field_simp [hzR.ne', hAposR.ne']
    calc
      P.real {ω | Real.sqrt (gtZ F n t.val : ℝ) <
            |B none (gtZ F n t.val / gtA n) ω|}
          ≤ P.real {ω | Real.sqrt (gtZ F n t.val : ℝ) ≤
            |B none (gtZ F n t.val / gtA n) ω|} := measureReal_mono hsub
      _ ≤ 2 * Real.exp (- (Real.sqrt (gtZ F n t.val : ℝ)) ^ 2 /
            (2 * ((gtZ F n t.val / gtA n : ℝ≥0) : ℝ))) := htail
      _ = 2 * Real.exp (-(gtA n : ℝ) / 2) := by rw [hexp']
      _ ≤ 16 * Real.exp (-(gtA n : ℝ) / 64) := by
        have hmono : Real.exp (-(gtA n : ℝ) / 2) ≤ Real.exp (-(gtA n : ℝ) / 64) :=
          Real.exp_le_exp.mpr (by linarith)
        have hpos : 0 < Real.exp (-(gtA n : ℝ) / 64) := Real.exp_pos _
        linarith
  · obtain ⟨i, hgiI, hg_lt, hd_gt⟩ := hgap htr'
    let c : ℝ := Real.sqrt (gtS n t.val : ℝ) / 4
    let V : ℝ≥0 := (2 * gtS n t.val) / gtA n
    have hVpos : 0 < V := div_pos (by positivity) hApos
    have hVposR : 0 < (V : ℝ) := by exact_mod_cast hVpos
    have hcnonneg : 0 ≤ c := by dsimp [c]; positivity
    have hV_cast : (V : ℝ) = 2 * (gtS n t.val : ℝ) / (gtA n : ℝ) := by
      dsimp [V]
    have hexp' : - c ^ 2 / (2 * (V : ℝ)) = -(gtA n : ℝ) / 64 := by
      dsimp [c]
      rw [div_pow, hV_cast, Real.sq_sqrt hsR.le]
      field_simp [hsR.ne', hAposR.ne']
      norm_num
    have htail_of_law : ∀ (X : Ω → ℝ) (v : ℝ≥0),
        HasLaw X (gaussianReal 0 v) P → v ≤ V →
        P.real {ω | c < |X ω|} ≤ 2 * Real.exp (-(gtA n : ℝ) / 64) := by
      intro X v hX hv
      have hsub : {ω | c < |X ω|} ⊆ {ω | c ≤ |X ω|} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact le_of_lt hω
      calc
        P.real {ω | c < |X ω|} ≤ P.real {ω | c ≤ |X ω|} := measureReal_mono hsub
        _ ≤ 2 * Real.exp (- c ^ 2 / (2 * (V : ℝ))) :=
          measure_abs_ge_gaussianReal hX hv hVpos hcnonneg
        _ = 2 * Real.exp (-(gtA n : ℝ) / 64) := by
          congr 1
          rw [hexp']
    have hg_le_V : (g i : ℝ≥0) ≤ V := by
      rw [← NNReal.coe_le_coe, hV_cast]
      have h1 : (g i : ℝ) ≤ (gtS n t.val : ℝ) / (gtA n : ℝ) := by
        exact_mod_cast hg_lt.le
      have h2 : (gtS n t.val : ℝ) / (gtA n : ℝ) ≤
          2 * (gtS n t.val : ℝ) / (gtA n : ℝ) := by
        rw [mul_div_assoc]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
      linarith
    have hsa_le_V : (gtS n t.val / gtA n : ℝ≥0) ≤ V := by
      rw [← NNReal.coe_le_coe, hV_cast]
      have h2 : (gtS n t.val : ℝ) / (gtA n : ℝ) ≤
          2 * (gtS n t.val : ℝ) / (gtA n : ℝ) := by
        rw [mul_div_assoc]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
      simpa [NNReal.coe_div] using h2
    have hgr : (0 : ℝ) < (gtS n t.val : ℝ) := hsR
    have hAgap : (gtS n t.val : ℝ) / (gtA n : ℝ) ≤
        (gtA n : ℝ) * (gtS n t.val : ℝ) / 2 := by
      have hA2R : (2 : ℝ) ≤ (gtA n : ℝ) := by exact_mod_cast hA2
      rw [div_le_iff₀ hAposR]
      have hA2sq : (2 : ℝ) ≤ (gtA n : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_pos hAposR hsR]
    have hg_ltR : (g i : ℝ) < (gtS n t.val : ℝ) / (gtA n : ℝ) := by exact_mod_cast hg_lt
    have hAgtR : (gtA n : ℝ) * (gtS n t.val : ℝ) < (d i : ℝ) := by exact_mod_cast hd_gt
    have hhalfpos : 0 < (gtA n : ℝ) * (gtS n t.val : ℝ) / 2 := by positivity
    have hdg_ge : (gtA n : ℝ) * (gtS n t.val : ℝ) / 2 ≤
        (d i : ℝ) - (g i : ℝ) := by linarith
    have hg_le_d : (g i : ℝ) ≤ (d i : ℝ) := by linarith [hg_ltR, hAgap, hhalfpos, hdg_ge]
    have hg_le_dNN : g i ≤ d i := by exact_mod_cast hg_le_d
    have hdg_cast : ((d i - g i : ℝ≥0) : ℝ) = (d i : ℝ) - (g i : ℝ) :=
      NNReal.coe_sub hg_le_dNN
    have hl_ge_any : ∀ j : Bool, (d i : ℝ) - (g i : ℝ) ≤ (l i j : ℝ) := by
      intro j
      have hle_nn : d i - g i ≤ l i j := hl i j
      rw [← hdg_cast]
      exact_mod_cast hle_nn
    have hl_pos' : ∀ j : Bool, 0 < (l i j : ℝ) := by
      intro j
      exact lt_of_lt_of_le (by
        have : (0:ℝ) < (gtA n : ℝ) * (gtS n t.val : ℝ) / 2 := by positivity
        linarith [hdg_ge]) (hl_ge_any j)
    have hdg_pos : 0 < (d i : ℝ) - (g i : ℝ) := by linarith [hdg_ge, hhalfpos]
    have hv3 : ∀ j : Bool,
        (NNReal.mk (((gtS n t.val : ℝ) / (l i j : ℝ)) ^ 2) (sq_nonneg _) * l i j) ≤ V := by
      intro j
      rw [← NNReal.coe_le_coe, hV_cast]
      have hlj := hl_pos' j
      have hlj_le : (d i : ℝ) - (g i : ℝ) ≤ (l i j : ℝ) := hl_ge_any j
      have hdg_gt : (d i : ℝ) - (g i : ℝ) ≥
          (gtA n : ℝ) * (gtS n t.val : ℝ) / 2 := hdg_ge
      have hratio : ((gtS n t.val : ℝ) / (l i j : ℝ)) ^ 2 * (l i j : ℝ) ≤
          2 * (gtS n t.val : ℝ) / (gtA n : ℝ) := by
        have hsquare : ((gtS n t.val : ℝ) / (l i j : ℝ)) ^ 2 * (l i j : ℝ) =
            (gtS n t.val : ℝ) ^ 2 / (l i j : ℝ) := by
          field_simp [hlj.ne']
        rw [hsquare]
        have hhalfpos : 0 < (gtA n : ℝ) * (gtS n t.val : ℝ) / 2 := by positivity
        rw [div_le_div_iff₀ hlj hAposR]
        nlinarith [mul_pos hAposR hsR]
      simpa [NNReal.coe_mul] using hratio
    have hv4 : ∀ j : Bool,
        (NNReal.mk (((gtS n t.val : ℝ) / (l i j : ℝ)) ^ 2) (sq_nonneg _) *
          nndist (d i : ℝ) (g i : ℝ)) ≤ V := by
      intro j
      rw [← NNReal.coe_le_coe, hV_cast]
      have hlj := hl_pos' j
      have hnd : (nndist (d i : ℝ) (g i : ℝ) : ℝ) = (d i : ℝ) - (g i : ℝ) := by
        rw [coe_nndist, Real.dist_eq, abs_of_nonneg (by linarith)]
      have hdg_gt : (d i : ℝ) - (g i : ℝ) ≥
          (gtA n : ℝ) * (gtS n t.val : ℝ) / 2 := hdg_ge
      have hratio : ((gtS n t.val : ℝ) / (l i j : ℝ)) ^ 2 *
          ((nndist (d i : ℝ) (g i : ℝ) : ℝ≥0) : ℝ) ≤
          2 * (gtS n t.val : ℝ) / (gtA n : ℝ) := by
        rw [hnd]
        have hsquare : ((gtS n t.val : ℝ) / (l i j : ℝ)) ^ 2 *
            ((d i : ℝ) - (g i : ℝ)) =
            (gtS n t.val : ℝ) ^ 2 * ((d i : ℝ) - (g i : ℝ)) / (l i j : ℝ) ^ 2 := by
          field_simp [hlj.ne']
        rw [hsquare]
        have hhalfpos : 0 < (gtA n : ℝ) * (gtS n t.val : ℝ) / 2 := by positivity
        have hlj2 : 0 < (l i j : ℝ) ^ 2 := pow_pos hlj 2
        have hle_ratio : ((gtS n t.val : ℝ) ^ 2 * ((d i : ℝ) - (g i : ℝ))) /
            (l i j : ℝ) ^ 2 ≤ (gtS n t.val : ℝ) ^ 2 / ((d i : ℝ) - (g i : ℝ)) := by
          rw [div_le_div_iff₀ hlj2 hdg_pos]
          have hlge_dg : (d i : ℝ) - (g i : ℝ) ≤ (l i j : ℝ) := hl_ge_any j
          have hsq_le : ((d i : ℝ) - (g i : ℝ)) ^ 2 ≤ (l i j : ℝ) ^ 2 := by
            nlinarith [hdg_pos, hlj, hlge_dg]
          have hmul := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg (gtS n t.val : ℝ))
          nlinarith [hmul]
        refine hle_ratio.trans ?_
        rw [div_le_div_iff₀ hdg_pos hAposR]
        nlinarith [mul_pos hAposR hsR]
      simpa [NNReal.coe_mul] using hratio
    let E1 : Set Ω := {ω | c < |B none (g i) ω|}
    let E2 : Bool → Set Ω := fun j => {ω | c < |B (some (i, j)) (gtS n t.val / gtA n) ω|}
    let E2both : Set Ω := E2 false ∪ E2 true
    let E3 : Bool → Set Ω := fun j =>
      {ω | c < |(gtS n t.val : ℝ) / (l i j : ℝ) * B (some (i, j)) (l i j) ω|}
    let E3both : Set Ω := E3 false ∪ E3 true
    let E4 : Bool → Set Ω := fun j =>
      {ω | c < |(gtS n t.val : ℝ) / (l i j : ℝ) *
        (B none (d i) ω - B none (g i) ω)|}
    let E4both : Set Ω := E4 false ∪ E4 true
    have hErrSub : gtTrialErr δ F g d l B n t ⊆
        E1 ∪ E2both ∪ E3both ∪ E4both := by
      dsimp [gtTrialErr, E1, E2, E2both, E3, E3both, E4, E4both, c]
      simp only [htr', ite_false]
      rw [hgiI]
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Bool.exists_bool] at hω ⊢
      tauto
    have hmono := measureReal_mono (μ := P) hErrSub (by finiteness)
    have hb1 : P.real E1 ≤ 2 * Real.exp (-(gtA n : ℝ) / 64) :=
      htail_of_law (fun ω => B none (g i) ω) (g i) ((hB none).hasLaw_eval (g i)) hg_le_V
    have hb2 : ∀ j, P.real (E2 j) ≤ 2 * Real.exp (-(gtA n : ℝ) / 64) := by
      intro j
      exact htail_of_law (fun ω => B (some (i, j)) (gtS n t.val / gtA n) ω)
        (gtS n t.val / gtA n) ((hB (some (i, j))).hasLaw_eval _) hsa_le_V
    have hb3 : ∀ j, P.real (E3 j) ≤ 2 * Real.exp (-(gtA n : ℝ) / 64) := by
      intro j
      have hlaw := gaussianReal_const_mul ((hB (some (i, j))).hasLaw_eval (l i j))
        ((gtS n t.val : ℝ) / (l i j : ℝ))
      have hlaw' : HasLaw (fun ω => (gtS n t.val : ℝ) / (l i j : ℝ) *
          B (some (i, j)) (l i j) ω)
          (gaussianReal 0 (NNReal.mk (((gtS n t.val : ℝ) / (l i j : ℝ)) ^ 2)
            (sq_nonneg _) * l i j)) P := by
        simpa only [mul_zero] using hlaw
      exact htail_of_law (fun ω => (gtS n t.val : ℝ) / (l i j : ℝ) *
          B (some (i, j)) (l i j) ω)
        (NNReal.mk (((gtS n t.val : ℝ) / (l i j : ℝ)) ^ 2) (sq_nonneg _) * l i j)
        hlaw' (hv3 j)
    have hb4 : ∀ j, P.real (E4 j) ≤ 2 * Real.exp (-(gtA n : ℝ) / 64) := by
      intro j
      have hlaw := gaussianReal_const_mul
        ((hB none).hasLaw_sub (d i) (g i))
        ((gtS n t.val : ℝ) / (l i j : ℝ))
      have hlaw' : HasLaw (fun ω => (gtS n t.val : ℝ) / (l i j : ℝ) *
          (B none (d i) ω - B none (g i) ω))
          (gaussianReal 0 (NNReal.mk (((gtS n t.val : ℝ) / (l i j : ℝ)) ^ 2)
            (sq_nonneg _) * nndist (d i : ℝ) (g i : ℝ))) P := by
        simpa [mul_zero, Pi.sub_apply] using hlaw
      exact htail_of_law (fun ω => (gtS n t.val : ℝ) / (l i j : ℝ) *
          (B none (d i) ω - B none (g i) ω))
        (NNReal.mk (((gtS n t.val : ℝ) / (l i j : ℝ)) ^ 2) (sq_nonneg _) *
          nndist (d i : ℝ) (g i : ℝ)) hlaw' (hv4 j)
    have hE := Real.exp_pos (-(gtA n : ℝ) / 64)
    have huA := measureReal_union_le (μ := P) ((E1 ∪ E2both) ∪ E3both) E4both
    have huB := measureReal_union_le (μ := P) (E1 ∪ E2both) E3both
    have huC := measureReal_union_le (μ := P) E1 E2both
    have h2both : P.real E2both ≤ 4 * Real.exp (-(gtA n : ℝ) / 64) := by
      have hu := measureReal_union_le (μ := P) (E2 false) (E2 true)
      linarith [hu, hb2 false, hb2 true]
    have h3both : P.real E3both ≤ 4 * Real.exp (-(gtA n : ℝ) / 64) := by
      have hu := measureReal_union_le (μ := P) (E3 false) (E3 true)
      linarith [hu, hb3 false, hb3 true]
    have h4both : P.real E4both ≤ 4 * Real.exp (-(gtA n : ℝ) / 64) := by
      have hu := measureReal_union_le (μ := P) (E4 false) (E4 true)
      linarith [hu, hb4 false, hb4 true]
    calc
      P.real (gtTrialErr δ F g d l B n t)
          ≤ P.real (E1 ∪ E2both ∪ E3both ∪ E4both) := hmono
      _ ≤ P.real ((E1 ∪ E2both) ∪ E3both) + P.real E4both := huA
      _ ≤ (P.real (E1 ∪ E2both) + P.real E3both) + P.real E4both := by linarith [huB]
      _ ≤ ((P.real E1 + P.real E2both) + P.real E3both) + P.real E4both := by linarith [huC]
      _ ≤ 14 * Real.exp (-(gtA n : ℝ) / 64) := by
        linarith [hb1, h2both, h3both, h4both]
      _ ≤ 16 * Real.exp (-(gtA n : ℝ) / 64) := by linarith [hE]

private lemma err_prob_bound {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {F : Set ℝ≥0} {g d : ι → ℝ≥0} {l : ι → Bool → ℝ≥0}
    {B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ}
    (δ : ℝ) (n : ℕ)
    (hB : ∀ k, IsPreBrownianReal (B k) P)
    (hl : ∀ i j, d i - g i ≤ l i j)
    (hA2 : (2 : ℝ≥0) ≤ gtA n)
    (hMle : gtM δ n ≤ n)
    (htrz : ∀ k : ℕ, k < gtM δ n → gtTr F n k →
      gtZ F n k ∈ F ∧ gtS n k / gtA n ≤ gtZ F n k ∧
        gtZ F n k ≤ gtA n * gtS n k)
    (hgap : ∀ k : ℕ, k < gtM δ n → ¬ gtTr F n k →
      ∃ i, gtGapI g d n k = some i ∧ g i < gtS n k / gtA n ∧
        gtA n * gtS n k < d i) :
    P.real (gtErrSet δ F g d l B n) ≤
      (n : ℝ) * (16 * Real.exp (-(gtA n : ℝ) / 64)) := by
  classical
  have hset : gtErrSet δ F g d l B n =
      ⋃ t ∈ (Finset.univ : Finset (Fin (gtM δ n))), gtTrialErr δ F g d l B n t := by
    simp [gtErrSet]
  calc
    P.real (gtErrSet δ F g d l B n)
        = P.real (⋃ t ∈ (Finset.univ : Finset (Fin (gtM δ n))),
            gtTrialErr δ F g d l B n t) := by rw [hset]
    _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin (gtM δ n))),
          P.real (gtTrialErr δ F g d l B n t) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ (Finset.univ : Finset (Fin (gtM δ n))),
          16 * Real.exp (-(gtA n : ℝ) / 64) := by
        exact Finset.sum_le_sum fun t _ =>
          trial_err_bound δ n t hB hA2 (gtS_pos n t.val)
            (fun ht => htrz t.val t.isLt ht) (fun ht => hgap t.val t.isLt ht) hl
    _ = (gtM δ n : ℝ) * (16 * Real.exp (-(gtA n : ℝ) / 64)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (16 * Real.exp (-(gtA n : ℝ) / 64)) := by
        gcongr

private lemma allFail_prob_bound {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {F : Set ℝ≥0} {g d : ι → ℝ≥0} {B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ}
    (δ : ℝ) (n : ℕ)
    (hB : ∀ k, IsPreBrownianReal (B k) P)
    (hindep : iIndepFun (fun k ω t => B k t ω) P)
    (hA1 : (1 : ℝ≥0) ≤ gtA n)
    (hsep : ∀ k l : ℕ, k < l → l < gtM δ n →
      gtA n * gtS n k ≤ gtS n l / (gtA n) ^ 2)
    (htrz : ∀ k : ℕ, k < gtM δ n → gtTr F n k →
      gtZ F n k ∈ F ∧ gtS n k / gtA n ≤ gtZ F n k ∧
        gtZ F n k ≤ gtA n * gtS n k)
    (hgap : ∀ k : ℕ, k < gtM δ n → ¬ gtTr F n k →
      ∃ i, gtGapI g d n k = some i ∧ g i < gtS n k / gtA n ∧
        gtA n * gtS n k < d i)
    {p0 pR : ℝ}
    (hp0def : p0 = (gaussianReal 0 (1 : ℝ≥0)).real (Set.Iio (-3)))
    (hp0pos : 0 < p0) (_hp0le : p0 ≤ 1)
    (hpRle0 : pR ≤ p0) (hpRleSq : pR ≤ p0 ^ 2) (_hpRle1 : pR ≤ 1) :
    P.real (gtAllFail δ F g d B n) ≤ (1 - pR) ^ gtM δ n := by
  classical
  have hindepTrial : iIndepFun (fun t ω j => gtInc δ F g d B n t j ω) P :=
    trial_indep (F := F) (g := g) (d := d) (B := B) δ n hB hindep hA1 hsep htrz
  have hENN : P (gtAllFail δ F g d B n) =
      ∏ t : Fin (gtM δ n), P (gtTrialFail δ F g d B n t) := by
    have h := hindepTrial.measure_inter_preimage_eq_mul (S := Finset.univ)
      (sets := fun t : Fin (gtM δ n) => (gtSuccessSetFin δ F g d n t)ᶜ)
      (fun t _ => (gtSuccessSetFin_meas δ F g d n t).compl)
    simpa [gtAllFail, gtTrialFail] using h
  have hReal : P.real (gtAllFail δ F g d B n) =
      ∏ t : Fin (gtM δ n), P.real (gtTrialFail δ F g d B n t) := by
    rw [Measure.real, hENN, ENNReal.toReal_prod]
    rfl
  rw [hReal]
  calc
    (∏ t : Fin (gtM δ n), P.real (gtTrialFail δ F g d B n t))
        ≤ ∏ _t : Fin (gtM δ n), (1 - pR) := by
          refine Finset.prod_le_prod₀ (fun t _ => measureReal_nonneg) ?_
          intro t _
          exact trial_fail_bound δ n t hB hindep (gtA_ge_two n) (gtS_pos n t.val)
            (fun ht => htrz t.val t.isLt ht) (fun ht => hgap t.val t.isLt ht)
            hp0def hp0pos _hp0le hpRle0 hpRleSq
    _ = (1 - pR) ^ gtM δ n := by simp

private lemma gtR_succ (n : ℕ) : gtR (n + 1) = gtR n / 2 := by
  dsimp [gtR]
  rw [pow_succ]
  apply NNReal.eq
  push_cast
  ring

private lemma gtH_le_next_rpow {δ ε : ℝ} (_hδltε : δ < ε) (_hεle1 : ε ≤ 1)
    {n : ℕ} (hn : 1 - ε ≤ (n : ℝ) * (ε - δ)) :
    gtH δ n ≤ (gtR (n + 1)) ^ (2 * (1 - ε)) := by
  have hrpos : 0 < gtR n := gtR_pos n
  have hpow : (gtR n) ^ (2 * (ε - δ)) ≤
      (1 / 2 : ℝ≥0) ^ (2 * (1 - ε)) := by
    have hcast : gtR n = (1 / 2 : ℝ≥0) ^ (n : ℝ) := by
      dsimp [gtR]
      exact (NNReal.rpow_natCast (1 / 2 : ℝ≥0) n).symm
    rw [hcast, ← NNReal.rpow_mul]
    apply NNReal.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    nlinarith
  calc
    gtH δ n = (gtR n) ^ (2 * (1 - ε)) * (gtR n) ^ (2 * (ε - δ)) := by
      dsimp [gtH]
      rw [← NNReal.rpow_add hrpos.ne']
      congr 1
      ring
    _ ≤ (gtR n) ^ (2 * (1 - ε)) * (1 / 2 : ℝ≥0) ^ (2 * (1 - ε)) :=
      mul_le_mul_right hpow _
    _ = (gtR n / 2) ^ (2 * (1 - ε)) := by
      rw [NNReal.div_rpow (x := gtR n) (y := 2)]
      rw [show (1 / 2 : ℝ≥0) = 1 / 2 by rfl, NNReal.div_rpow]
      simp [div_eq_mul_inv]
    _ = (gtR (n + 1)) ^ (2 * (1 - ε)) := by rw [gtR_succ]

private lemma eventually_sixteen_exp_le_exp :
    ∀ᶠ n : ℕ in atTop,
      16 * Real.exp (-(gtA n : ℝ) / 64) ≤ Real.exp (-(n : ℝ)) := by
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with n hn
  have hx8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hAcast : (gtA n : ℝ) = ((n : ℝ) + 2) ^ 4 := by
    dsimp [gtA]
    norm_num
  have hx2 : (64 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hx3 : (512 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith [hx8, hx2]
  have hx4 : 512 * (n : ℝ) ≤ (n : ℝ) ^ 4 := by nlinarith [hx3]
  have hlin : 64 * ((n : ℝ) + 20) ≤ 512 * (n : ℝ) := by nlinarith [hx8]
  have hpow_mono : (n : ℝ) ^ 4 ≤ ((n : ℝ) + 2) ^ 4 := by
    have hnn : 0 ≤ (n : ℝ) := by positivity
    gcongr
    linarith
  have hpoly : 64 * ((n : ℝ) + 20) ≤ (gtA n : ℝ) := by
    rw [hAcast]
    linarith
  have hA_ge : (n : ℝ) + 20 ≤ (gtA n : ℝ) / 64 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
    linarith
  have hexp_le : Real.exp (-(gtA n : ℝ) / 64) ≤ Real.exp (-((n : ℝ) + 20)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp20 : (16 : ℝ) ≤ Real.exp 20 := by
    linarith [Real.add_one_le_exp (20 : ℝ)]
  have hmul20 : Real.exp (-20) * Real.exp 20 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hcoef : 16 * Real.exp (-20) ≤ 1 := by
    nlinarith [hexp20, hmul20, Real.exp_pos (-20)]
  have hposx : 0 ≤ Real.exp (-(n : ℝ)) := le_of_lt (Real.exp_pos _)
  calc
    16 * Real.exp (-(gtA n : ℝ) / 64)
        ≤ 16 * Real.exp (-((n : ℝ) + 20)) := by gcongr
    _ = (16 * Real.exp (-20)) * Real.exp (-(n : ℝ)) := by
      rw [show -((n : ℝ) + 20) = -(n : ℝ) + -20 by ring, Real.exp_add]
      ring
    _ ≤ 1 * Real.exp (-(n : ℝ)) := by gcongr
    _ = Real.exp (-(n : ℝ)) := by ring

private lemma scale_geo {ι : Type*} {F : Set ℝ≥0} {g d : ι → ℝ≥0}
    (hd : ∀ i, d i ∈ F)
    (hcover : ∀ t ∉ F, ∃ i, g i < t ∧ t < d i)
    {δ K c1 : ℝ} (hK : 0 < K) (hCδpos : 0 < gtCδ δ)
    (hc1_left : 2 * c1 ≤ gtCδ δ)
    (hc1_right : c1 ≤ gtCδ δ / (2 * K))
    (n : ℕ)
    (hlog1 : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2))
    (hlogC : gtCδ δ ≤ Real.log ((n : ℝ) + 2))
    (hgeom8 : 8 * Real.log ((n : ℝ) + 2) ≤ (15 / 8) * δ * Real.log 2 * (n : ℝ))
    (hsq : (Real.log ((n : ℝ) + 2)) ^ 2 ≤ c1 * (n : ℝ)) :
    gtM δ n ≤ n ∧
    K * Real.log ((n : ℝ) + 2) ≤ (gtM δ n : ℝ) ∧
    (∀ k : ℕ, k < gtM δ n → gtA n * gtS n k ≤ gtH δ n) ∧
    (∀ k l : ℕ, k < l → l < gtM δ n → gtA n * gtS n k ≤ gtS n l / (gtA n) ^ 2) ∧
    (∀ k : ℕ, k < gtM δ n → gtTr F n k →
      gtZ F n k ∈ F ∧ gtS n k / gtA n ≤ gtZ F n k ∧ gtZ F n k ≤ gtA n * gtS n k) ∧
    (∀ k : ℕ, k < gtM δ n → ¬ gtTr F n k →
      ∃ i, gtGapI g d n k = some i ∧ g i < gtS n k / gtA n ∧ gtA n * gtS n k < d i) := by
    have hLpos : 0 < Real.log ((n : ℝ) + 2) := by linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hA2 : (2 : ℝ≥0) ≤ gtA n := by
      dsimp [gtA]
      have hbase : (2 : ℝ≥0) ≤ (n + 2 : ℝ≥0) := by
        exact_mod_cast (show 2 ≤ n + 2 by omega)
      calc
        (2 : ℝ≥0) ≤ 16 := by norm_num
        _ = (2 : ℝ≥0) ^ 4 := by norm_num
        _ ≤ (n + 2 : ℝ≥0) ^ 4 := by gcongr
    have hA1 : (1 : ℝ≥0) ≤ gtA n := le_trans (by norm_num) hA2
    have hApos : 0 < gtA n := lt_of_lt_of_le zero_lt_two hA2
    have hQ1 : (1 : ℝ≥0) ≤ gtQ n := by
      dsimp [gtQ]
      exact pow_le_pow_right' hA1 (by norm_num : 0 ≤ 8)
    have hQpos : 0 < gtQ n := lt_of_lt_of_le zero_lt_one hQ1
    have hrpos : 0 < gtR n := by
      dsimp [gtR]
      exact pow_pos (by norm_num) n
    have hspos : ∀ k : ℕ, 0 < gtS n k := by
      intro k
      dsimp [gtS, gtS0]
      exact mul_pos (mul_pos hApos (pow_pos hrpos 2)) (pow_pos hQpos k)
    have hMle_real : (gtM δ n : ℝ) ≤ gtCδ δ * (n : ℝ) / Real.log ((n : ℝ) + 2) := by
      dsimp [gtM]
      exact Nat.floor_le (by positivity)
    have hMle : gtM δ n ≤ n := by
      have hxle : gtCδ δ * (n : ℝ) / Real.log ((n : ℝ) + 2) ≤ (n : ℝ) := by
        rw [div_le_iff₀ hLpos]
        calc
          gtCδ δ * (n : ℝ) ≤ Real.log ((n : ℝ) + 2) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hlogC hn0
          _ = (n : ℝ) * Real.log ((n : ℝ) + 2) := by ring
      have : (gtM δ n : ℝ) ≤ (n : ℝ) := hMle_real.trans hxle
      exact_mod_cast this
    have hx_ge_two : (2 : ℝ) ≤ gtCδ δ * (n : ℝ) / Real.log ((n : ℝ) + 2) := by
      rw [le_div_iff₀ hLpos]
      have hL_le_sq : Real.log ((n : ℝ) + 2) ≤ (Real.log ((n : ℝ) + 2)) ^ 2 := by
        nlinarith [hlog1]
      have h2L2 : 2 * (Real.log ((n : ℝ) + 2)) ^ 2 ≤ 2 * c1 * (n : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      have h2c1n : 2 * c1 * (n : ℝ) ≤ gtCδ δ * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hc1_left hn0
      linarith
    have hfloor_half : (gtCδ δ * (n : ℝ) / Real.log ((n : ℝ) + 2)) / 2 ≤ (gtM δ n : ℝ) := by
      have hfloor : gtCδ δ * (n : ℝ) / Real.log ((n : ℝ) + 2) <
          (gtM δ n : ℝ) + 1 := by
        dsimp [gtM]
        exact Nat.lt_floor_add_one _
      linarith [hx_ge_two, hfloor]
    have hMge : K * Real.log ((n : ℝ) + 2) ≤ (gtM δ n : ℝ) := by
      have hKL2 : K * (Real.log ((n : ℝ) + 2)) ^ 2 ≤ gtCδ δ * (n : ℝ) / 2 := by
        have h2 : (2 * K) * (Real.log ((n : ℝ) + 2)) ^ 2 ≤ gtCδ δ * (n : ℝ) := by
          have hmul1 : (2 * K) * (Real.log ((n : ℝ) + 2)) ^ 2 ≤
              (2 * K) * (c1 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
          have hmul2 : (2 * K) * (c1 * (n : ℝ)) ≤
              (2 * K) * (gtCδ δ / (2 * K) * (n : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1_right hn0) (by positivity)
          have hcancel : (2 * K) * (gtCδ δ / (2 * K) * (n : ℝ)) = gtCδ δ * (n : ℝ) := by
            field_simp [hK.ne']
          linarith
        nlinarith
      have hKx : K * Real.log ((n : ℝ) + 2) ≤
          (gtCδ δ * (n : ℝ) / Real.log ((n : ℝ) + 2)) / 2 := by
        have heq : (gtCδ δ * (n : ℝ) / Real.log ((n : ℝ) + 2)) / 2 =
            gtCδ δ * (n : ℝ) / (2 * Real.log ((n : ℝ) + 2)) := by ring
        rw [heq]
        rw [le_div_iff₀ (by positivity : 0 < 2 * Real.log ((n : ℝ) + 2))]
        nlinarith [hKL2]
      linarith
    have hlogA : Real.log (gtA n : ℝ) = 4 * Real.log ((n : ℝ) + 2) := by
      have hcast : (gtA n : ℝ) = ((n : ℝ) + 2) ^ 4 := by
        dsimp [gtA]
        norm_num
      rw [hcast, Real.log_pow]
      norm_num
    have hlogr : Real.log (gtR n : ℝ) = -(n : ℝ) * Real.log 2 := by
      have hcast : (gtR n : ℝ) = (1 / 2 : ℝ) ^ n := by
        dsimp [gtR]
      rw [hcast, Real.log_pow]
      have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      rw [hhalf]
      ring
    have hlogQ : Real.log (gtQ n : ℝ) = 32 * Real.log ((n : ℝ) + 2) := by
      have hcast : (gtQ n : ℝ) = (gtA n : ℝ) ^ 8 := by
        dsimp [gtQ]
      rw [hcast, Real.log_pow, hlogA]
      ring
    have hlogH : Real.log (gtH δ n : ℝ) = 2 * (1 - δ) * (-(n : ℝ) * Real.log 2) := by
      have hcast : (gtH δ n : ℝ) = (gtR n : ℝ) ^ (2 * (1 - δ)) := by
        dsimp [gtH]
      rw [hcast, Real.log_rpow (by exact_mod_cast hrpos), hlogr]
    have hQbound : gtA n ^ 2 * (gtR n) ^ 2 * (gtQ n) ^ (gtM δ n) ≤ gtH δ n := by
      have hposL : 0 < ((gtA n ^ 2 * (gtR n) ^ 2 * (gtQ n) ^ (gtM δ n) : ℝ≥0) : ℝ) := by positivity
      have hposR : 0 < (gtH δ n : ℝ) := by exact_mod_cast NNReal.rpow_pos hrpos
      rw [← NNReal.coe_le_coe]
      apply (Real.log_le_log_iff hposL hposR).mp
      have hcastL : ((gtA n ^ 2 * (gtR n) ^ 2 * (gtQ n) ^ (gtM δ n) : ℝ≥0) : ℝ)
          = (gtA n : ℝ) ^ 2 * (gtR n : ℝ) ^ 2 * (gtQ n : ℝ) ^ (gtM δ n) := by
        push_cast
        ring
      rw [hcastL]
      have hA2pos : 0 < (gtA n : ℝ) ^ 2 := by positivity
      have hr2pos : 0 < (gtR n : ℝ) ^ 2 := by positivity
      have hQMpos : 0 < (gtQ n : ℝ) ^ (gtM δ n) := by positivity
      have hmulpos : 0 < (gtA n : ℝ) ^ 2 * (gtR n : ℝ) ^ 2 := mul_pos hA2pos hr2pos
      rw [Real.log_mul hmulpos.ne' hQMpos.ne', Real.log_mul hA2pos.ne' hr2pos.ne',
        Real.log_pow, Real.log_pow, Real.log_pow, hlogA, hlogr, hlogQ, hlogH]
      have hMterm : (gtM δ n : ℝ) * (32 * Real.log ((n : ℝ) + 2)) ≤
          gtCδ δ * 32 * (n : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hMle_real
          (show 0 ≤ 32 * Real.log ((n : ℝ) + 2) by positivity)
        have hcancel : gtCδ δ * (n : ℝ) / Real.log ((n : ℝ) + 2) *
            (32 * Real.log ((n : ℝ) + 2)) = gtCδ δ * 32 * (n : ℝ) := by
          field_simp [hLpos.ne']
        linarith
      have hC : gtCδ δ * 32 = (δ * Real.log 2) / 8 := by dsimp [gtCδ]; ring
      have hMterm' : (gtM δ n : ℝ) * (32 * Real.log ((n : ℝ) + 2)) ≤
          (δ * Real.log 2 / 8) * (n : ℝ) := by
        rw [← hC]
        exact hMterm
      have h1' : 8 * Real.log ((n : ℝ) + 2) ≤
          (15 / 8) * (δ * Real.log 2 * (n : ℝ)) := by
        convert hgeom8 using 1
        ring
      have h2' : (gtM δ n : ℝ) * (32 * Real.log ((n : ℝ) + 2)) ≤
          (1 / 8) * (δ * Real.log 2 * (n : ℝ)) := by
        convert hMterm' using 1
        ring
      ring_nf at h1' h2' ⊢
      linarith
    have hAs_le_H : ∀ k : ℕ, k < gtM δ n → gtA n * gtS n k ≤ gtH δ n := by
      intro k hk
      have hkM : k ≤ gtM δ n := le_of_lt hk
      have hpow_le : (gtQ n) ^ k ≤ (gtQ n) ^ (gtM δ n) :=
        pow_le_pow_right' hQ1 hkM
      have hspos' : 0 ≤ gtS0 n := by dsimp [gtS0]; positivity
      have hle1 : gtA n * gtS n k = gtA n ^ 2 * (gtR n) ^ 2 * (gtQ n) ^ k := by
        dsimp [gtS, gtS0, gtR]; ring
      rw [hle1]
      calc
        gtA n ^ 2 * (gtR n) ^ 2 * (gtQ n) ^ k
            ≤ gtA n ^ 2 * (gtR n) ^ 2 * (gtQ n) ^ (gtM δ n) :=
          mul_le_mul_right hpow_le _
        _ ≤ gtH δ n := hQbound
    have hsep : ∀ k l : ℕ, k < l → l < gtM δ n → gtA n * gtS n k ≤ gtS n l / (gtA n) ^ 2 := by
      intro k l hkl hlM
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hkl
      have hpow : gtS n l = gtS n k * (gtQ n) ^ (d + 1) := by
        dsimp [gtS]
        rw [hd, show k + d + 1 = k + (d + 1) by omega, pow_add]
        ring
      rw [hpow]
      have hA3Q : gtA n ^ 3 ≤ gtQ n := by
        dsimp [gtQ]
        calc
          gtA n ^ 3 ≤ gtA n ^ 8 := pow_le_pow_right' hA1 (by norm_num : 3 ≤ 8)
          _ = gtA n ^ 8 := rfl
      have hQpow : gtQ n ≤ (gtQ n) ^ (d + 1) := le_self_pow₀ hQ1 (Nat.succ_ne_zero d)
      have hA3pow : gtA n ^ 3 ≤ (gtQ n) ^ (d + 1) := hA3Q.trans hQpow
      have hposA2 : 0 < (gtA n) ^ 2 := pow_pos hApos 2
      rw [le_div_iff₀ hposA2]
      calc
        (gtA n * gtS n k) * (gtA n) ^ 2 = gtA n ^ 3 * gtS n k := by ring
        _ ≤ (gtQ n) ^ (d + 1) * gtS n k := by gcongr
        _ = gtS n k * (gtQ n) ^ (d + 1) := by ring
    have htrz : ∀ k : ℕ, k < gtM δ n → gtTr F n k →
        gtZ F n k ∈ F ∧ gtS n k / gtA n ≤ gtZ F n k ∧ gtZ F n k ≤ gtA n * gtS n k := by
      intro k _ htr
      dsimp [gtZ]
      rw [dite_eq_left htr]
      exact Classical.choose_spec htr
    have hgapEx : ∀ k : ℕ, k < gtM δ n → ¬ gtTr F n k →
        ∃ i, gtGapI g d n k = some i ∧ g i < gtS n k / gtA n ∧ gtA n * gtS n k < d i := by
      intro k _ hnot
      have hspos' := hspos k
      have hnotF : gtS n k / gtA n ∉ F := by
        intro hmem
        apply hnot
        refine ⟨gtS n k / gtA n, hmem, le_rfl, ?_⟩
        exact (div_le_self hspos'.le hA1).trans (le_mul_of_one_le_left hspos'.le hA1)
      obtain ⟨i, hgi, hdi⟩ := hcover (gtS n k / gtA n) hnotF
      have huniq : ∃ i, g i < gtS n k / gtA n ∧ gtA n * gtS n k < d i := by
        refine ⟨i, hgi, ?_⟩
        by_contra hnotgt
        have hle : d i ≤ gtA n * gtS n k := le_of_not_gt hnotgt
        have hdi_ge : gtS n k / gtA n ≤ d i := hdi.le
        apply hnot
        exact ⟨d i, hd i, hdi_ge, hle⟩
      have hE : ∃ i, g i < gtS n k / gtA n ∧ gtA n * gtS n k < d i := huniq
      refine ⟨Classical.choose hE, ?_, (Classical.choose_spec hE).1,
        (Classical.choose_spec hE).2⟩
      dsimp [gtGapI]
      rw [dite_eq_left hE]
    exact ⟨hMle, hMge, hAs_le_H, hsep, htrz, hgapEx⟩

/-- A variant of Lemma 4.11 of the paper. Let `F` contain `0`, let the intervals `(g i, d i)`, with end points in `F`, cover its
complement, and let `l i j ≥ d i - g i`. Take a Brownian motion `B none` and, on each gap, two bridges of
lengths `l i j` between its values at `g i` and `d i`, with independent drivers. Almost surely, for every
small `r > 0`, with `H = r ^ (2 (1 - ε))`, either the Brownian motion is at most `-r` at a point of
`F ∩ [0, H]`, or on one gap with `g i < H` both bridges are at most `-r` at times at most `H`. -/
theorem ae_eventually_trace_or_gap {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Set ℝ≥0} {g d : ι → ℝ≥0} {l : ι → Bool → ℝ≥0}
    {B : Option (ι × Bool) → ℝ≥0 → Ω → ℝ}
    (hF : IsClosed F) (h0 : 0 ∈ F) (hgd : ∀ i, g i < d i) (hg : ∀ i, g i ∈ F) (hd : ∀ i, d i ∈ F)
    (hcover : ∀ t ∉ F, ∃ i, g i < t ∧ t < d i) (hl : ∀ i j, d i - g i ≤ l i j)
    (hB : ∀ k, IsPreBrownianReal (B k) P) (hindep : iIndepFun (fun k ω t => B k t ω) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ r : ℝ≥0 in 𝓝[>] 0,
      (∃ t ∈ F, t ≤ r ^ (2 * (1 - ε)) ∧ B none t ω ≤ -r) ∨
        ∃ i, g i < r ^ (2 * (1 - ε)) ∧ ∀ j, ∃ t ≤ min (l i j) (r ^ (2 * (1 - ε))),
          drivenBridge (fun s => B (some (i, j)) s ω) (l i j) (B none (g i) ω) (B none (d i) ω) t
            ≤ -r := by
  classical
  have _hF := hF
  have _h0 := h0
  have _hgd := hgd
  have _hg := hg
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδltε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδle : δ ≤ 1 / 2 := min_le_right _ _
  let r : ℕ → ℝ≥0 := gtR
  let A : ℕ → ℝ≥0 := gtA
  let Q : ℕ → ℝ≥0 := gtQ
  let H : ℕ → ℝ≥0 := gtH δ
  let s0 : ℕ → ℝ≥0 := gtS0
  let s : ℕ → ℕ → ℝ≥0 := gtS
  let Cδ : ℝ := gtCδ δ
  have hCδ : 0 < Cδ := by
    dsimp [Cδ, gtCδ]
    positivity
  let M : ℕ → ℕ := gtM δ
  let tr : ℕ → ℕ → Prop := gtTr F
  let zOf : ℕ → ℕ → ℝ≥0 := gtZ F
  let gapI : ℕ → ℕ → Option ι := gtGapI g d
  let drv : ℕ → ℕ → Bool → Option (ι × Bool) := gtDrv F g d
  let lo : ℕ → ℕ → Bool → ℝ≥0 := gtLo F g d
  let hi : ℕ → ℕ → Bool → ℝ≥0 := gtHi F g d
  let inc : (n : ℕ) → Fin (M n) → Bool → Ω → ℝ := gtInc δ F g d B
  let p0 : ℝ := (gaussianReal 0 (1 : ℝ≥0)).real (Set.Iio (-3))
  have : Measure.IsOpenPosMeasure (gaussianReal 0 (1 : ℝ≥0)) :=
    (gaussianReal_absolutelyContinuous' (μ := 0) (v := (1 : ℝ≥0)) one_ne_zero).isOpenPosMeasure
  have hp0_pos : 0 < p0 := by
    have hpos : 0 < (gaussianReal 0 (1 : ℝ≥0)) (Set.Iio (-3 : ℝ)) :=
      isOpen_Iio.measure_pos (μ := gaussianReal 0 (1 : ℝ≥0)) ⟨-4, by norm_num⟩
    have hposR : 0 < (gaussianReal 0 (1 : ℝ≥0)).real (Set.Iio (-3 : ℝ)) := by
      rw [Measure.real]
      exact ENNReal.toReal_pos (ne_of_gt hpos) (measure_ne_top _ _)
    simpa [p0] using hposR
  have hp0_le_one : p0 ≤ 1 := by
    have h := measureReal_mono (μ := gaussianReal 0 (1 : ℝ≥0)) (Set.subset_univ (Set.Iio (-3 : ℝ)))
    simpa [p0, Measure.real] using h
  let pR : ℝ := p0 ^ 2 / 2
  have hpR_pos : 0 < pR := by dsimp [pR]; positivity
  have hpR_lt_one : pR < 1 := by
    dsimp [pR]
    nlinarith [hp0_pos, hp0_le_one]
  let qR : ℝ := 1 - pR
  have hqR_pos : 0 < qR := by dsimp [qR]; linarith
  have hqR_lt_one : qR < 1 := by dsimp [qR]; linarith
  let lam : ℝ := -Real.log qR
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    exact neg_pos.mpr (Real.log_neg hqR_pos hqR_lt_one)
  let K : ℝ := 4 / lam
  have hK_pos : 0 < K := by positivity
  let c1 : ℝ := min (Cδ / 2) (Cδ / (2 * K))
  have hc1_pos : 0 < c1 := lt_min (by positivity) (by positivity)
  let cgeom : ℝ := (15 / 64) * δ * Real.log 2
  have hcgeom_pos : 0 < cgeom := by positivity
  have hlog_tendsto : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_nat_add_two_atTop
  have hEventual : ∀ᶠ n : ℕ in atTop,
      Real.log ((n : ℝ) + 2) ≥ 1 ∧
      Real.log ((n : ℝ) + 2) ≥ Cδ ∧
      8 * Real.log ((n : ℝ) + 2) ≤ (15 / 8) * δ * Real.log 2 * (n : ℝ) ∧
      (Real.log ((n : ℝ) + 2)) ^ 2 ≤ c1 * (n : ℝ) := by
    filter_upwards [hlog_tendsto.eventually (eventually_ge_atTop (max 1 Cδ)),
      eventually_log_add_two_le_mul hcgeom_pos,
      eventually_log_add_two_sq_le_mul hc1_pos] with n hlog hgeom hsq
    refine ⟨le_trans (le_max_left _ _) hlog, le_trans (le_max_right _ _) hlog, ?_, hsq⟩
    have hmul : 8 * Real.log ((n : ℝ) + 2) ≤ 8 * (cgeom * (n : ℝ)) := by linarith
    have hcoef : 8 * cgeom = (15 / 8) * δ * Real.log 2 := by dsimp [cgeom]; ring
    calc
      8 * Real.log ((n : ℝ) + 2) ≤ 8 * (cgeom * (n : ℝ)) := hmul
      _ = (8 * cgeom) * (n : ℝ) := by ring
      _ = (15 / 8) * δ * Real.log 2 * (n : ℝ) := by rw [hcoef]
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hEventual
  let successSetFin : (n : ℕ) → Fin (M n) → Set (Bool → ℝ) := gtSuccessSetFin δ F g d
  have hsuccessSetFin_meas : ∀ n t, MeasurableSet (successSetFin n t) :=
    fun n t => gtSuccessSetFin_meas δ F g d n t
  let trialFail : (n : ℕ) → Fin (M n) → Set Ω := gtTrialFail δ F g d B
  let allFail : (n : ℕ) → Set Ω := gtAllFail δ F g d B
  let trialErr : (n : ℕ) → Fin (M n) → Set Ω := gtTrialErr δ F g d l B
  let errSet : (n : ℕ) → Set Ω := gtErrSet δ F g d l B
  let badAt : (n : ℕ) → Set Ω := fun n => errSet n ∪ allFail n
  let bad : ℕ → Set Ω := fun m => badAt (m + N0)
  have hGeo : ∀ n : ℕ, N0 ≤ n →
      M n ≤ n ∧
      K * Real.log ((n : ℝ) + 2) ≤ (M n : ℝ) ∧
      (∀ k : ℕ, k < M n → A n * s n k ≤ H n) ∧
      (∀ k l : ℕ, k < l → l < M n → A n * s n k ≤ s n l / (A n) ^ 2) ∧
      (∀ k : ℕ, k < M n → tr n k →
        zOf n k ∈ F ∧ s n k / A n ≤ zOf n k ∧ zOf n k ≤ A n * s n k) ∧
      (∀ k : ℕ, k < M n → ¬ tr n k →
        ∃ i, gapI n k = some i ∧ g i < s n k / A n ∧ A n * s n k < d i) := by
    intro n hn
    rcases hN0 n hn with ⟨hlog1, hlogC, hgeom8, hsq⟩
    have hc1_left : 2 * c1 ≤ Cδ := by
      have h := min_le_left (Cδ / 2) (Cδ / (2 * K))
      linarith
    have hc1_right : c1 ≤ Cδ / (2 * K) := min_le_right _ _
    exact scale_geo (hd := hd) (hcover := hcover) hK_pos hCδ hc1_left hc1_right n
      hlog1 hlogC hgeom8 hsq
  have herr_n : ∀ n : ℕ, N0 ≤ n →
      P.real (errSet n) ≤ (n : ℝ) * (16 * Real.exp (-(gtA n : ℝ) / 64)) := by
    intro n hn
    rcases hGeo n hn with ⟨hMle, hMge, hAs, hsep, htrz, hgap⟩
    exact err_prob_bound δ n hB hl (gtA_ge_two n) hMle htrz hgap
  have hfail_n : ∀ n : ℕ, N0 ≤ n →
      P.real (allFail n) ≤ (1 - pR) ^ (M n) := by
    intro n hn
    rcases hGeo n hn with ⟨hMle, hMge, hAs, hsep, htrz, hgap⟩
    have hp0def : p0 = (gaussianReal 0 (1 : ℝ≥0)).real (Set.Iio (-3)) := rfl
    have hpRle0 : pR ≤ p0 := by
      dsimp [pR]
      nlinarith [hp0_pos, hp0_le_one]
    have hpRleSq : pR ≤ p0 ^ 2 := by
      dsimp [pR]
      linarith [sq_nonneg p0]
    have hpRle1 : pR ≤ 1 := by linarith [hpR_lt_one]
    have hA1 : (1 : ℝ≥0) ≤ gtA n := le_trans (by norm_num) (gtA_ge_two n)
    simpa [allFail] using
      allFail_prob_bound δ n hB hindep hA1 hsep htrz hgap hp0def hp0_pos hp0_le_one
        hpRle0 hpRleSq hpRle1
  have hqb : ∀ n : ℕ, N0 ≤ n → (1 - pR) ^ (M n) ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    intro n hn
    rcases hGeo n hn with ⟨hMle, hMge, hAs, hsep, htrz, hgap⟩
    have hLpos : 0 < Real.log ((n : ℝ) + 2) := by linarith [(hN0 n hn).1]
    have hlogq : Real.log qR = -lam := by dsimp [lam]; ring
    have hMlam : 4 * Real.log ((n : ℝ) + 2) ≤ (M n : ℝ) * lam := by
      have hm := mul_le_mul_of_nonneg_right hMge hlam_pos.le
      have hKlam : K * lam = 4 := by dsimp [K]; field_simp [hlam_pos.ne']
      nlinarith [hm, hKlam]
    have hlogpow : qR ^ (M n) = Real.exp ((M n : ℝ) * Real.log qR) := by
      conv_lhs => rw [← Real.exp_log hqR_pos]
      rw [← Real.exp_nat_mul]
    have hMlog : (M n : ℝ) * Real.log qR ≤ -2 * Real.log ((n : ℝ) + 2) := by
      rw [hlogq]
      nlinarith [hMlam]
    have hexp2 : Real.exp (-2 * Real.log ((n : ℝ) + 2)) = 1 / ((n : ℝ) + 2) ^ 2 := by
      have hposn : 0 < (n : ℝ) + 2 := by positivity
      have hlog2 : 2 * Real.log ((n : ℝ) + 2) = Real.log (((n : ℝ) + 2) ^ 2) := by
        rw [Real.log_pow]
        norm_num
      rw [show -2 * Real.log ((n : ℝ) + 2) = -(2 * Real.log ((n : ℝ) + 2)) by ring]
      rw [Real.exp_neg, hlog2, Real.exp_log (pow_pos hposn 2), one_div]
    calc
      (1 - pR) ^ (M n) = qR ^ (M n) := rfl
      _ = Real.exp ((M n : ℝ) * Real.log qR) := hlogpow
      _ ≤ Real.exp (-2 * Real.log ((n : ℝ) + 2)) := Real.exp_le_exp.mpr hMlog
      _ = 1 / ((n : ℝ) + 2) ^ 2 := hexp2
  let seqF : ℕ → ℝ := fun m => P.real (bad m)
  let seqG : ℕ → ℝ := fun m =>
    ((m + N0 : ℕ) : ℝ) * Real.exp (-((m + N0 : ℕ) : ℝ)) +
      1 / (((m + N0 : ℕ) : ℝ) + 2) ^ 2
  have hFG : ∀ᶠ m : ℕ in atTop, seqF m ≤ seqG m := by
    have hev16 : ∀ᶠ m : ℕ in atTop,
        16 * Real.exp (-(gtA (m + N0) : ℝ) / 64) ≤
          Real.exp (-((m + N0 : ℕ) : ℝ)) :=
      (tendsto_add_atTop_nat N0).eventually eventually_sixteen_exp_le_exp
    filter_upwards [hev16] with m hm16
    have hn : N0 ≤ m + N0 := Nat.le_add_left N0 m
    have hu := measureReal_union_le (μ := P) (errSet (m + N0)) (allFail (m + N0))
    have he := herr_n (m + N0) hn
    have hf := hfail_n (m + N0) hn
    have hf' := hqb (m + N0) hn
    have hmul := mul_le_mul_of_nonneg_left hm16 (by positivity : (0 : ℝ) ≤ ((m + N0 : ℕ) : ℝ))
    dsimp [seqF, seqG, bad, badAt]
    linarith
  have hGsumm : Summable seqG := by
    have h1base : Summable (fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ))) := by
      simpa using Real.summable_pow_mul_exp_neg_nat_mul (k := 1) (r := 1) zero_lt_one
    have h1 : Summable (fun m : ℕ =>
        ((m + N0 : ℕ) : ℝ) * Real.exp (-((m + N0 : ℕ) : ℝ))) := by
      simpa [Nat.cast_add] using
        (summable_nat_add_iff N0 (f := fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ)))).mpr h1base
    have h2base : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
      simp [one_div]
    have h2 : Summable (fun m : ℕ => 1 / (((m + (N0 + 2) : ℕ) : ℝ) ^ 2)) := by
      have hs := (summable_nat_add_iff (N0 + 2)
        (f := fun n : ℕ => 1 / (n : ℝ) ^ 2)).mpr h2base
      simpa [Nat.cast_add] using hs
    convert h1.add h2 using 1
    ext m
    dsimp [seqG]
    push_cast
    ring
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp hFG
  have hFsumm : Summable seqF := by
    have htailG : Summable (fun k : ℕ => seqG (k + M0)) :=
      (summable_nat_add_iff M0).mpr hGsumm
    have htailF : Summable (fun k : ℕ => seqF (k + M0)) :=
      Summable.of_nonneg_of_le (fun k => measureReal_nonneg)
        (fun k => hM0 (k + M0) (by omega)) htailG
    exact (summable_nat_add_iff M0).mp htailF
  have hENNfinite : (∑' m : ℕ, P (bad m)) ≠ ∞ := by
    have hlt := hFsumm.tsum_ofReal_lt_top
    have heq : (∑' m : ℕ, P (bad m)) =
        ∑' m : ℕ, ENNReal.ofReal (P.real (bad m)) := by
      apply tsum_congr
      intro m
      exact (ofReal_measureReal (measure_ne_top P (bad m))).symm
    rw [heq]
    exact ne_of_lt hlt
  have hBC := ae_eventually_notMem (μ := P) (s := bad) hENNfinite
  filter_upwards [hBC] with ω hBCω
  obtain ⟨MBC, hMBC⟩ := eventually_atTop.mp hBCω
  have hεδ_pos : 0 < ε - δ := by linarith
  let arch : ℝ := (1 - ε) / (ε - δ)
  obtain ⟨N2, hN2⟩ := exists_nat_ge arch
  have hN2_le : ∀ n : ℕ, N2 ≤ n → 1 - ε ≤ (n : ℝ) * (ε - δ) := by
    intro n hn
    have hn' : arch ≤ (n : ℝ) := le_trans hN2 (by exact_mod_cast hn)
    have harch : arch * (ε - δ) = 1 - ε := by
      dsimp [arch]
      field_simp [hεδ_pos.ne']
    have hmul := mul_le_mul_of_nonneg_right hn' hεδ_pos.le
    nlinarith [hmul, harch]
  let N1 : ℕ := max (MBC + N0) N2
  let r0 : ℝ≥0 := gtR (N1 + 1)
  have hr0_pos : 0 < r0 := gtR_pos (N1 + 1)
  have hr0_le_one : r0 ≤ 1 := by
    dsimp [r0, gtR]
    exact pow_le_one₀ (by norm_num : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds hr0_pos] with r hr_lt hr_pos
  have hrpos : 0 < r := hr_pos
  have hrle1 : r ≤ 1 := (le_of_lt hr_lt).trans hr0_le_one
  obtain ⟨n, hnlowR, hnhighR⟩ := exists_nat_pow_near_of_lt_one
    (show (0 : ℝ) < (r : ℝ) by exact_mod_cast hrpos)
    (show (r : ℝ) ≤ 1 by exact_mod_cast hrle1)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num : (1 : ℝ) / 2 < 1)
  have hn_low : gtR (n + 1) < r := by
    rw [← NNReal.coe_lt_coe]
    dsimp [gtR]
    exact hnlowR
  have hn_high : r ≤ gtR n := by
    rw [← NNReal.coe_le_coe]
    dsimp [gtR]
    exact hnhighR
  have hN1n : N1 ≤ n := by
    by_contra h
    have hn1 : n + 1 ≤ N1 + 1 := by omega
    have hdec : gtR (N1 + 1) ≤ gtR (n + 1) := by
      dsimp [gtR]
      exact pow_le_pow_right_of_le_one' (by norm_num) hn1
    have : r0 < r0 := lt_of_le_of_lt hdec (lt_trans hn_low (by simpa [r0] using hr_lt))
    exact (lt_irrefl _ this)
  have hN0n : N0 ≤ n := by
    have : N0 ≤ MBC + N0 := Nat.le_add_left N0 MBC
    exact le_trans (this.trans (le_max_left _ _)) hN1n
  have hN2n : N2 ≤ n := le_trans (le_max_right _ _) hN1n
  have hMBC_le : MBC ≤ n - N0 := by omega
  have hn_sub_add : (n - N0) + N0 = n := Nat.sub_add_cancel hN0n
  have hnotbad : ω ∉ badAt n := by
    have h := hMBC (n - N0) hMBC_le
    simpa [bad, hn_sub_add] using h
  have hnots : ω ∉ errSet n ∧ ω ∉ allFail n := by
    simpa [badAt] using hnotbad
  rcases hGeo n hN0n with ⟨hMle, hMge, hAs, hsep, htrz, hgap⟩
  have hA2 : (2 : ℝ≥0) ≤ gtA n := gtA_ge_two n
  have hA1 : (1 : ℝ≥0) ≤ gtA n := le_trans (by norm_num) hA2
  have hdy := dyadic_at_scale δ n ω hl hA1 hA2 hAs htrz hgap hnots.1 hnots.2
  have hHle : gtH δ n ≤ r ^ (2 * (1 - ε)) := by
    by_cases hεle1 : ε ≤ 1
    · have hbase := gtH_le_next_rpow hδltε hεle1 (hN2_le n hN2n)
      have hmono : (gtR (n + 1)) ^ (2 * (1 - ε)) ≤ r ^ (2 * (1 - ε)) :=
        NNReal.rpow_le_rpow (le_of_lt hn_low) (by linarith)
      exact hbase.trans hmono
    · have hεgt1 : 1 < ε := lt_of_not_ge hεle1
      have hHle1 : gtH δ n ≤ 1 := by
        dsimp [gtH]
        apply NNReal.rpow_le_one
        · dsimp [gtR]
          exact pow_le_one₀ (by norm_num : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
        · linarith [hδle]
      have hrpow_ge1 : (1 : ℝ≥0) ≤ r ^ (2 * (1 - ε)) :=
        NNReal.one_le_rpow_of_pos_of_le_one_of_nonpos hrpos hrle1 (by nlinarith)
      exact hHle1.trans hrpow_ge1
  have hrn_ge_r : (r : ℝ) ≤ (gtR n : ℝ) := by exact_mod_cast hn_high
  rcases hdy with htrace | hgapres
  · left
    rcases htrace with ⟨t, htF, htH, htW⟩
    refine ⟨t, htF, htH.trans hHle, ?_⟩
    linarith [htW, hrn_ge_r]
  · right
    rcases hgapres with ⟨i, hgiH, hbridges⟩
    refine ⟨i, hgiH.trans_le hHle, fun j => ?_⟩
    rcases hbridges j with ⟨t, htmin, htbridge⟩
    refine ⟨t, ?_, ?_⟩
    · exact htmin.trans (min_le_min le_rfl hHle)
    · linarith [htbridge, hrn_ge_r]

end LevyMaps
