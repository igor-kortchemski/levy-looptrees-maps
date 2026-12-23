module

public import LevyMaps.Statements.LabelledLooptree
public import LevyMaps.Proofs.Labels.Chaining
public import LevyMaps.Proofs.Labels.Covariance
public import LevyMaps.Proofs.Labels.Measurability
public import LevyMaps.Proofs.Looptree.PathCover
public import LevyMaps.Proofs.Levy.NoNegJump
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# The labels are Hölder continuous for the looptree distance
-/

@[expose] public section

namespace LevyMaps

open Set Filter MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval NNReal ENNReal Topology

private noncomputable def denseTime : ℕ → I := TopologicalSpace.denseSeq I

private lemma denseRange_denseTime : DenseRange denseTime :=
  TopologicalSpace.denseRange_denseSeq I

private noncomputable def holderB (n : ℕ) : ℝ := 1 / 2 - 1 / ((n + 3 : ℕ) : ℝ)

private def holderM (n : ℕ) : ℕ := 8 * (n + 3)

private lemma holderB_pos (n : ℕ) : 0 < holderB n := by
  dsimp [holderB]
  have hle : (1 : ℝ) / ((n + 3 : ℕ) : ℝ) ≤ 1 / 3 := by
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3)
    push_cast
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  linarith

private lemma holderB_lt_half (n : ℕ) : holderB n < 1 / 2 := by
  dsimp [holderB]
  have hpos : 0 < (1 : ℝ) / ((n + 3 : ℕ) : ℝ) := by positivity
  linarith

private lemma exists_holderB_gt {b : ℝ} (hb : b < 1 / 2) : ∃ n : ℕ, b < holderB n := by
  have hεpos : 0 < 1 / 2 - b := sub_pos.mpr hb
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 / 2 - b))
  refine ⟨n, ?_⟩
  dsimp [holderB]
  have hpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
  have hmul : (1 : ℝ) < (1 / 2 - b) * ((n + 3 : ℕ) : ℝ) := by
    have hlt' : (1 : ℝ) / (1 / 2 - b) < ((n + 3 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h := mul_lt_mul_of_pos_left hlt' hεpos
    rwa [mul_one_div_cancel hεpos.ne'] at h
  have hlt : (1 : ℝ) / ((n + 3 : ℕ) : ℝ) < 1 / 2 - b :=
    (div_lt_iff₀ hpos).mpr hmul
  linarith

private noncomputable def pathLoopDistMeas (a : ℝ) (s t : I) : D 1 ℝ → ℝ :=
  (exists_measurable_pathLoopDist a s t).choose

private lemma measurable_pathLoopDistMeas (a : ℝ) (s t : I) :
    Measurable (pathLoopDistMeas a s t) :=
  (exists_measurable_pathLoopDist a s t).choose_spec.1

private lemma pathLoopDistMeas_eq (a : ℝ) {s t : I} {f : D 1 ℝ} (hf : NoNegJump f) :
    pathLoopDistMeas a s t f = pathLoopDist a f s t :=
  ((exists_measurable_pathLoopDist a s t).choose_spec.2 f hf).symm

private noncomputable def holderMeasProp (a : ℝ) (p : D 1 ℝ × C(I, ℝ)) : Prop :=
  ∀ n : ℕ, ∃ K : ℕ, ∀ i j : ℕ,
    |p.2 (denseTime i) - p.2 (denseTime j)| ≤
      (K : ℝ) * (pathLoopDistMeas a (denseTime i) (denseTime j) p.1) ^ (holderB n)

private lemma holderMeasProp_measurable (a : ℝ) :
    MeasurableSet {p : D 1 ℝ × C(I, ℝ) | holderMeasProp a p} := by
  classical
  have hterm : ∀ (n K i j : ℕ),
      MeasurableSet {p : D 1 ℝ × C(I, ℝ) |
        |p.2 (denseTime i) - p.2 (denseTime j)| ≤
          (K : ℝ) * (pathLoopDistMeas a (denseTime i) (denseTime j) p.1) ^ (holderB n)} := by
    intro n K i j
    have hzi : Measurable (fun p : D 1 ℝ × C(I, ℝ) => p.2 (denseTime i)) :=
      (continuous_eval_const (denseTime i)).measurable.comp measurable_snd
    have hzj : Measurable (fun p : D 1 ℝ × C(I, ℝ) => p.2 (denseTime j)) :=
      (continuous_eval_const (denseTime j)).measurable.comp measurable_snd
    have hG : Measurable (fun p : D 1 ℝ × C(I, ℝ) =>
        pathLoopDistMeas a (denseTime i) (denseTime j) p.1) :=
      (measurable_pathLoopDistMeas a (denseTime i) (denseTime j)).comp measurable_fst
    have hpow : Measurable (fun p : D 1 ℝ × C(I, ℝ) =>
        (pathLoopDistMeas a (denseTime i) (denseTime j) p.1) ^ (holderB n)) :=
      (Real.continuous_rpow_const (holderB_pos n).le).measurable.comp hG
    exact measurableSet_le (continuous_abs.measurable.comp (hzi.sub hzj))
      (measurable_const.mul hpow)
  have hset : {p : D 1 ℝ × C(I, ℝ) | holderMeasProp a p} =
      ⋂ n : ℕ, ⋃ K : ℕ, ⋂ i : ℕ, ⋂ j : ℕ,
        {p : D 1 ℝ × C(I, ℝ) |
          |p.2 (denseTime i) - p.2 (denseTime j)| ≤
            (K : ℝ) * (pathLoopDistMeas a (denseTime i) (denseTime j) p.1) ^ (holderB n)} := by
    ext p
    simp only [holderMeasProp, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [hset]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun K =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => hterm n K i j

private lemma lintegral_abs_pow_gaussianReal_le (m : ℕ) (w : ℝ≥0) :
    ∫⁻ x, (ENNReal.ofReal |x|) ^ (2 * m) ∂gaussianReal 0 w ≤
      ENNReal.ofReal ((Nat.factorial (2 * m) : ℝ) * 2 * Real.exp (1 / 2) * (w : ℝ) ^ m) := by
  rcases m with _ | m
  · simp only [Nat.mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    have h1 : (1 : ℝ) ≤ 2 * Real.exp (1 / 2) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    calc
      ∫⁻ x, (1 : ℝ≥0∞) ∂gaussianReal 0 w = 1 := by simp
      _ = ENNReal.ofReal 1 := by norm_num
      _ ≤ ENNReal.ofReal (2 * Real.exp (1 / 2)) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (1 * 2 * Real.exp (1 / 2)) := by
          congr 1; ring
  · by_cases hw : w = 0
    · subst w
      simp [gaussianReal_zero_var]
    · have hwR : (0 : ℝ) < (w : ℝ) := by
        exact_mod_cast (pos_iff_ne_zero.mpr hw)
      let s : ℝ := Real.sqrt (w : ℝ)
      have hs : 0 < s := Real.sqrt_pos.mpr hwR
      have hs_sq : s ^ 2 = (w : ℝ) := Real.sq_sqrt hwR.le
      let t : ℝ := 1 / s
      have hpoint : ∀ x : ℝ, |x| ^ (2 * (m + 1)) ≤
          (Nat.factorial (2 * (m + 1)) : ℝ) * s ^ (2 * (m + 1)) * Real.exp (|x| / s) := by
        intro x
        have hx : 0 ≤ |x| / s := div_nonneg (abs_nonneg x) hs.le
        have hfac : (0 : ℝ) < Nat.factorial (2 * (m + 1)) := by positivity
        have h1 : (|x| / s) ^ (2 * (m + 1)) / (Nat.factorial (2 * (m + 1)) : ℝ) ≤
            Real.exp (|x| / s) :=
          Real.pow_div_factorial_le_exp (|x| / s) hx (2 * (m + 1))
        have h2 : (|x| / s) ^ (2 * (m + 1)) ≤
            (Nat.factorial (2 * (m + 1)) : ℝ) * Real.exp (|x| / s) := by
          simpa [mul_comm] using (div_le_iff₀ hfac).mp h1
        calc
          |x| ^ (2 * (m + 1)) = s ^ (2 * (m + 1)) * (|x| / s) ^ (2 * (m + 1)) := by
            rw [div_pow]
            rw [mul_div_cancel₀ _ (pow_ne_zero _ hs.ne')]
          _ ≤ s ^ (2 * (m + 1)) *
              ((Nat.factorial (2 * (m + 1)) : ℝ) * Real.exp (|x| / s)) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg hs.le _)
          _ = (Nat.factorial (2 * (m + 1)) : ℝ) * s ^ (2 * (m + 1)) *
                Real.exp (|x| / s) := by ring
      have ht_pos : Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 w) :=
        integrable_exp_mul_gaussianReal (μ := 0) (v := w) t
      have ht_neg : Integrable (fun x : ℝ => Real.exp ((-t) * x)) (gaussianReal 0 w) :=
        integrable_exp_mul_gaussianReal (μ := 0) (v := w) (-t)
      have hsum_int : Integrable (fun x : ℝ => Real.exp (t * x) + Real.exp ((-t) * x))
          (gaussianReal 0 w) := ht_pos.add ht_neg
      have hexp_le : ∀ x : ℝ, Real.exp (|x| / s) ≤
          Real.exp (t * x) + Real.exp ((-t) * x) := by
        intro x
        have h1 : |x| / s = |x / s| := by rw [abs_div, abs_of_pos hs]
        have h2 : t * x = x / s := by simp [t, div_eq_mul_inv, mul_comm]
        have h3 : (-t) * x = -(x / s) := by
          rw [neg_mul, h2]
        rw [h1, h2, h3]
        exact Real.exp_abs_le (x / s)
      have hint_abs : Integrable (fun x : ℝ => Real.exp (|x| / s)) (gaussianReal 0 w) := by
        refine hsum_int.mono'
          (Real.continuous_exp.comp (continuous_abs.div_const s)).aestronglyMeasurable ?_
        exact Filter.Eventually.of_forall fun x => by
          simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hexp_le x
      have hdom : Integrable (fun x : ℝ =>
          (Nat.factorial (2 * (m + 1)) : ℝ) * s ^ (2 * (m + 1)) *
            Real.exp (|x| / s)) (gaussianReal 0 w) :=
        hint_abs.const_mul _
      have hint_pow : Integrable (fun x : ℝ => |x| ^ (2 * (m + 1)))
          (gaussianReal 0 w) := by
        refine hdom.mono' (continuous_abs.pow _).aestronglyMeasurable ?_
        exact Filter.Eventually.of_forall fun x => by
          simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) _)] using hpoint x
      have hint_bound : ∫ x : ℝ, |x| ^ (2 * (m + 1)) ∂gaussianReal 0 w ≤
          (Nat.factorial (2 * (m + 1)) : ℝ) * s ^ (2 * (m + 1)) *
            ∫ x : ℝ, Real.exp (|x| / s) ∂gaussianReal 0 w := by
        calc
          ∫ x : ℝ, |x| ^ (2 * (m + 1)) ∂gaussianReal 0 w
            ≤ ∫ x : ℝ, (Nat.factorial (2 * (m + 1)) : ℝ) * s ^ (2 * (m + 1)) *
                Real.exp (|x| / s) ∂gaussianReal 0 w :=
              integral_mono hint_pow hdom (fun x => hpoint x)
          _ = (Nat.factorial (2 * (m + 1)) : ℝ) * s ^ (2 * (m + 1)) *
                ∫ x : ℝ, Real.exp (|x| / s) ∂gaussianReal 0 w := by
              rw [integral_const_mul]
      have hmgf : ∀ r : ℝ, ∫ x : ℝ, Real.exp (r * x) ∂gaussianReal 0 w =
          Real.exp ((w : ℝ) * r ^ 2 / 2) := by
        intro r
        simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := w)) r
      have ht_sq : t ^ 2 = (s ^ 2)⁻¹ := by simp [t, inv_pow]
      have hexp_int_le : ∫ x : ℝ, Real.exp (|x| / s) ∂gaussianReal 0 w ≤
          2 * Real.exp (1 / 2) := by
        calc
          ∫ x : ℝ, Real.exp (|x| / s) ∂gaussianReal 0 w
            ≤ ∫ x : ℝ, (Real.exp (t * x) + Real.exp ((-t) * x)) ∂gaussianReal 0 w :=
              integral_mono hint_abs hsum_int (fun x => hexp_le x)
          _ = ∫ x : ℝ, Real.exp (t * x) ∂gaussianReal 0 w +
                ∫ x : ℝ, Real.exp ((-t) * x) ∂gaussianReal 0 w :=
              integral_add ht_pos ht_neg
          _ = 2 * Real.exp (1 / 2) := by
              rw [hmgf t, hmgf (-t)]
              have hneg : (-t) ^ 2 = t ^ 2 := by ring
              rw [hneg, ht_sq, hs_sq]
              have hw_ne : (w : ℝ) ≠ 0 := hwR.ne'
              have hcalc : (w : ℝ) * (w : ℝ)⁻¹ / 2 = 1 / 2 := by
                field_simp [hw_ne]
              rw [hcalc]
              ring
      have hint_bound2 : ∫ x : ℝ, |x| ^ (2 * (m + 1)) ∂gaussianReal 0 w ≤
          (Nat.factorial (2 * (m + 1)) : ℝ) * 2 * Real.exp (1 / 2) *
            (w : ℝ) ^ (m + 1) := by
        calc
          ∫ x : ℝ, |x| ^ (2 * (m + 1)) ∂gaussianReal 0 w
            ≤ (Nat.factorial (2 * (m + 1)) : ℝ) * s ^ (2 * (m + 1)) *
                ∫ x : ℝ, Real.exp (|x| / s) ∂gaussianReal 0 w := hint_bound
          _ ≤ (Nat.factorial (2 * (m + 1)) : ℝ) * s ^ (2 * (m + 1)) *
                (2 * Real.exp (1 / 2)) :=
              mul_le_mul_of_nonneg_left hexp_int_le (by positivity)
          _ = (Nat.factorial (2 * (m + 1)) : ℝ) * 2 * Real.exp (1 / 2) *
                (w : ℝ) ^ (m + 1) := by
              have hspow : s ^ (2 * (m + 1)) = (w : ℝ) ^ (m + 1) := by
                rw [pow_mul, hs_sq]
              rw [hspow]
              ring
      have hlin_eq : ENNReal.ofReal (∫ x : ℝ, |x| ^ (2 * (m + 1)) ∂gaussianReal 0 w) =
          ∫⁻ x, ENNReal.ofReal (|x| ^ (2 * (m + 1))) ∂gaussianReal 0 w :=
        ofReal_integral_eq_lintegral_ofReal hint_pow
          (Filter.Eventually.of_forall fun x => pow_nonneg (abs_nonneg x) _)
      have hrewrite : ∫⁻ x, (ENNReal.ofReal |x|) ^ (2 * (m + 1)) ∂gaussianReal 0 w =
          ∫⁻ x, ENNReal.ofReal (|x| ^ (2 * (m + 1))) ∂gaussianReal 0 w := by
        congr with x
        exact (ENNReal.ofReal_pow (abs_nonneg x) (2 * (m + 1))).symm
      calc
        ∫⁻ x, (ENNReal.ofReal |x|) ^ (2 * (m + 1)) ∂gaussianReal 0 w
          = ENNReal.ofReal (∫ x : ℝ, |x| ^ (2 * (m + 1)) ∂gaussianReal 0 w) := by
              rw [hrewrite, hlin_eq]
        _ ≤ ENNReal.ofReal ((Nat.factorial (2 * (m + 1)) : ℝ) * 2 * Real.exp (1 / 2) *
              (w : ℝ) ^ (m + 1)) := ENNReal.ofReal_le_ofReal hint_bound2

private lemma increment_law_of_gaussian {a : ℝ} (_ha : 0 ≤ a) {f : D 1 ℝ}
    (hf : NoNegJump f) {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ)
    (hmean : ∀ t, ∫ z, z t ∂μ = 0)
    (hcov : ∀ s t, ∫ z, z s * z t ∂μ = labelCovariance a f s t)
    (s t : I) :
    ∃ w : ℝ≥0, (w : ℝ) ≤ pathLoopDist a f s t ∧
      μ.map (fun z : C(I, ℝ) => z s - z t) = gaussianReal 0 w := by
  have hs : HasGaussianLaw (fun z : C(I, ℝ) => z s) μ := hGP.hasGaussianLaw_eval s
  have ht : HasGaussianLaw (fun z : C(I, ℝ) => z t) μ := hGP.hasGaussianLaw_eval t
  have hsub : HasGaussianLaw (fun z : C(I, ℝ) => z s - z t) μ :=
    (hGP.hasGaussianLaw_prodMk (s := s) (t := t)).fun_sub
  have hint : ∫ z, (z s - z t) ∂μ = 0 := by
    rw [integral_sub hs.integrable ht.integrable, hmean s, hmean t, sub_self]
  have hcov_st : covariance (fun z : C(I, ℝ) => z s) (fun z => z t) μ =
      labelCovariance a f s t := by
    rw [covariance_eq_sub hs.memLp_two ht.memLp_two]
    simp only [Pi.mul_apply]
    rw [hcov s t, hmean s, hmean t]
    ring
  have hvar_s : variance (fun z : C(I, ℝ) => z s) μ = labelCovariance a f s s := by
    rw [← covariance_self hs.aemeasurable]
    rw [covariance_eq_sub hs.memLp_two hs.memLp_two]
    simp only [Pi.mul_apply]
    rw [hcov s s, hmean s]
    ring
  have hvar_t : variance (fun z : C(I, ℝ) => z t) μ = labelCovariance a f t t := by
    rw [← covariance_self ht.aemeasurable]
    rw [covariance_eq_sub ht.memLp_two ht.memLp_two]
    simp only [Pi.mul_apply]
    rw [hcov t t, hmean t]
    ring
  have hvar_sub : variance (fun z : C(I, ℝ) => z s - z t) μ = pathLabelVar a f s t := by
    rw [variance_fun_sub hs.memLp_two ht.memLp_two, hvar_s, hvar_t, hcov_st,
      ← NoNegJump.labelCovariance_increment hf a s t]
    ring
  have hnonneg : 0 ≤ pathLabelVar a f s t := by
    rw [← hvar_sub]
    exact variance_nonneg _ _
  let w : ℝ≥0 := ⟨pathLabelVar a f s t, hnonneg⟩
  refine ⟨w, ?_, ?_⟩
  · exact NoNegJump.pathLabelVar_le_pathLoopDist hf a s t
  · rw [hsub.map_eq_gaussianReal, hint]
    have hw : (variance (fun z : C(I, ℝ) => z s - z t) μ).toNNReal = w := by
      apply NNReal.coe_inj.mp
      rw [hvar_sub, Real.coe_toNNReal', max_eq_left hnonneg]
      rfl
    rw [hw]

private lemma meas_gt_abs_le_of_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {w : ℝ≥0} (hlaw : P.map X = gaussianReal 0 w) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    P {ω | ε < |X ω|} ≤
      ENNReal.ofReal ((Nat.factorial (2 * m) : ℝ) * 2 * Real.exp (1 / 2) *
        (w : ℝ) ^ m / ε ^ (2 * m)) := by
  let f : Ω → ℝ≥0∞ := fun ω => (ENNReal.ofReal |X ω|) ^ (2 * m)
  let a : ℝ≥0∞ := (ENNReal.ofReal ε) ^ (2 * m)
  have hf_meas : Measurable f :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hX)).pow_const _
  have ha_ne_zero : a ≠ 0 := by
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hε).ne'
  have ha_ne_top : a ≠ ⊤ := by
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hsub : {ω | ε < |X ω|} ⊆ {ω | a ≤ f ω} := by
    intro ω hω
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_of_lt hω)) _
  have hmarkov : P {ω | a ≤ f ω} ≤ (∫⁻ ω, f ω ∂P) / a :=
    meas_ge_le_lintegral_div hf_meas.aemeasurable ha_ne_zero ha_ne_top
  have hf_integral : ∫⁻ ω, f ω ∂P =
      ∫⁻ x : ℝ, (ENNReal.ofReal |x|) ^ (2 * m) ∂gaussianReal 0 w := by
    have hbase : Measurable (fun x : ℝ => (ENNReal.ofReal |x|) ^ (2 * m)) :=
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_id)).pow_const _
    calc
      ∫⁻ ω, f ω ∂P = ∫⁻ x : ℝ, (ENNReal.ofReal |x|) ^ (2 * m) ∂(P.map X) := by
        exact (lintegral_map hbase hX).symm
      _ = ∫⁻ x : ℝ, (ENNReal.ofReal |x|) ^ (2 * m) ∂gaussianReal 0 w := by rw [hlaw]
  have hmoment : ∫⁻ ω, f ω ∂P ≤
      ENNReal.ofReal ((Nat.factorial (2 * m) : ℝ) * 2 * Real.exp (1 / 2) * (w : ℝ) ^ m) := by
    rw [hf_integral]
    exact lintegral_abs_pow_gaussianReal_le m w
  have hden : ENNReal.ofReal (ε ^ (2 * m)) = a := by
    dsimp [a]
    exact ENNReal.ofReal_pow hε.le (2 * m)
  have hpowpos : 0 < ε ^ (2 * m) := pow_pos hε _
  calc
    P {ω | ε < |X ω|} ≤ P {ω | a ≤ f ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, f ω ∂P) / a := hmarkov
    _ ≤ ENNReal.ofReal ((Nat.factorial (2 * m) : ℝ) * 2 * Real.exp (1 / 2) * (w : ℝ) ^ m) / a :=
        ENNReal.div_le_div_right hmoment a
    _ = ENNReal.ofReal (((Nat.factorial (2 * m) : ℝ) * 2 * Real.exp (1 / 2) * (w : ℝ) ^ m) /
          ε ^ (2 * m)) := by
        rw [← hden, ← ENNReal.ofReal_div_of_pos hpowpos]

private lemma sum_Ico_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k M : ℕ) :
    ∑ m ∈ Finset.Ico k M, q ^ m ≤ q ^ k * (1 - q)⁻¹ := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hfactor : ∀ j : ℕ, q ^ (k + j) = q ^ k * q ^ j := fun j => pow_add q k j
  simp_rw [hfactor]
  rw [← Finset.mul_sum]
  have hsum_le : ∑ j ∈ Finset.range (M - k), q ^ j ≤ ∑' j : ℕ, q ^ j :=
    Summable.sum_le_tsum (Finset.range (M - k)) (fun j _ => pow_nonneg hq0 j)
      (summable_geometric_of_lt_one hq0 hq1)
  calc
    q ^ k * ∑ j ∈ Finset.range (M - k), q ^ j
      ≤ q ^ k * ∑' j : ℕ, q ^ j := mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hq0 k)
    _ = q ^ k * (1 - q)⁻¹ := by rw [tsum_geometric_of_lt_one hq0 hq1]

private lemma abs_sub_le_sum_range {f : ℕ → ℝ} {k d : ℕ} :
    |f k - f (k + d)| ≤ ∑ i ∈ Finset.range d, |f (k + i) - f (k + i + 1)| := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep : |f k - f (k + (d + 1))| ≤
          |f k - f (k + d)| + |f (k + d) - f (k + d + 1)| := by
        have heq : k + d + 1 = k + (d + 1) := by omega
        rw [← heq]
        exact abs_sub_le _ _ _
      calc
        |f k - f (k + (d + 1))|
          ≤ |f k - f (k + d)| + |f (k + d) - f (k + d + 1)| := hstep
        _ ≤ (∑ i ∈ Finset.range d, |f (k + i) - f (k + i + 1)|) +
              |f (k + d) - f (k + d + 1)| := add_le_add ih le_rfl
        _ = ∑ i ∈ Finset.range (d + 1), |f (k + i) - f (k + i + 1)| := by
            rw [Finset.sum_range_succ]

private lemma abs_sub_le_sum_Ico {f : ℕ → ℝ} {k M : ℕ} (hkM : k ≤ M) :
    |f k - f M| ≤ ∑ m ∈ Finset.Ico k M, |f m - f (m + 1)| := by
  have h := abs_sub_le_sum_range (f := f) (k := k) (d := M - k)
  have hM : k + (M - k) = M := Nat.add_sub_of_le hkM
  rw [hM] at h
  rw [Finset.sum_Ico_eq_sum_range]
  convert h using 2

private lemma exists_nets {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f)
    {A : ℝ} (hA : ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧ OscCover f ((2 : ℝ)⁻¹ ^ k) m) :
    ∃ (m : ℕ → ℕ) (N : ℕ → Finset I),
      (∀ k, (m k : ℝ) ≤ A * 8 ^ k) ∧
      (∀ k, (N k).card ≤ m k + 1) ∧
      (∀ k (s : I), ∃ t ∈ N k, pathLoopDist a f s t ≤ 4 * max 1 a * (2 : ℝ)⁻¹ ^ k) := by
  classical
  let m : ℕ → ℕ := fun k => (hA k).choose
  have hm : ∀ k, (m k : ℝ) ≤ A * 8 ^ k ∧ OscCover f ((2 : ℝ)⁻¹ ^ k) (m k) :=
    fun k => (hA k).choose_spec
  have hc : ∀ k, ∃ c : Fin (m k + 1) → Set I,
      (⋃ i, c i) = univ ∧
      ∀ i, ∀ s ∈ c i, ∀ t ∈ c i, pathLoopDist a f s t ≤ 4 * max 1 a * (2 : ℝ)⁻¹ ^ k :=
    fun k => OscCover.exists_pathLoopDist_cover hf ha (hm k).2
  let c : ∀ k, Fin (m k + 1) → Set I := fun k => (hc k).choose
  have hc_univ : ∀ k, (⋃ i, c k i) = univ := fun k => (hc k).choose_spec.1
  have hc_diam : ∀ k i (s : I), s ∈ c k i → ∀ t : I, t ∈ c k i →
      pathLoopDist a f s t ≤ 4 * max 1 a * (2 : ℝ)⁻¹ ^ k :=
    fun k => (hc k).choose_spec.2
  let p : ∀ k, Fin (m k + 1) → I := fun k i =>
    if h : (c k i).Nonempty then h.choose else (0 : I)
  have hp_mem : ∀ k i, (c k i).Nonempty → p k i ∈ c k i := by
    intro k i h
    simp only [p, h, dite_true]
    exact h.choose_spec
  let N : ℕ → Finset I := fun k => Finset.univ.image (p k)
  refine ⟨m, N, fun k => (hm k).1, ?_, ?_⟩
  · intro k
    calc (N k).card ≤ (Finset.univ : Finset (Fin (m k + 1))).card := Finset.card_image_le
      _ = m k + 1 := by simp
  · intro k s
    have hs : s ∈ ⋃ i, c k i := by rw [hc_univ k]; exact Set.mem_univ s
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
    have hne : (c k i).Nonempty := ⟨s, hi⟩
    refine ⟨p k i, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · exact hc_diam k i s hi (p k i) (hp_mem k i hne)

private lemma ae_eventually_notMem_of_geometric_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {q C : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hC : 0 ≤ C)
    {s : ℕ → Set Ω} (hs : ∀ k, P (s k) ≤ ENNReal.ofReal (C * q ^ k)) :
    ∀ᵐ x ∂P, ∀ᶠ k in atTop, x ∉ s k := by
  have hnonneg : ∀ k : ℕ, 0 ≤ C * q ^ k := fun k => mul_nonneg hC (pow_nonneg hq0 k)
  have hsummable : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  have hsum_le : ∑' k, P (s k) ≤ ∑' k, ENNReal.ofReal (C * q ^ k) :=
    ENNReal.tsum_le_tsum hs
  have hsum_eq : (∑' k, ENNReal.ofReal (C * q ^ k)) = ENNReal.ofReal (C * (1 - q)⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsummable]
    congr 1
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hne_top : (∑' k, P (s k)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsum_le.trans_eq hsum_eq)
  exact MeasureTheory.ae_eventually_notMem hne_top

private lemma inv_two_pow_rpow (k : ℕ) (b : ℝ) :
    ((2 : ℝ)⁻¹ ^ k) ^ b = (((2 : ℝ)⁻¹) ^ b) ^ k := by
  rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) k]
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (k : ℝ) b]
  rw [mul_comm (k : ℝ) b]
  rw [Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) b (k : ℝ)]
  rw [Real.rpow_natCast]

private lemma pathLoopDist_nonneg_of_noNegJump {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ}
    (hf : NoNegJump f) (s t : I) : 0 ≤ pathLoopDist a f s t := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := f) (a := a) hf ha
  rw [← hd, ← CodedMetricMeasure.dist_project]
  exact dist_nonneg

private lemma pathLoopDist_self_eq {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f)
    (s : I) : pathLoopDist a f s s = 0 := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := f) (a := a) hf ha
  rw [← hd]
  exact d.self s

private lemma pathLoopDist_comm_eq {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f)
    (s t : I) : pathLoopDist a f s t = pathLoopDist a f t s := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := f) (a := a) hf ha
  rw [← hd]
  exact d.comm s t

private lemma pathLoopDist_triangle_le {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f)
    (s t u : I) :
    pathLoopDist a f s u ≤ pathLoopDist a f s t + pathLoopDist a f t u := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := f) (a := a) hf ha
  rw [← hd]
  exact d.triangle s t u

private lemma continuous_pathLoopDist {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f) :
    Continuous (fun p : I × I => pathLoopDist a f p.1 p.2) := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := f) (a := a) hf ha
  rw [← hd]
  exact d.continuous_distance

private lemma pathLoopDist_bdd {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s t : I, pathLoopDist a f s t ≤ M := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_univ : IsCompact (Set.univ : Set (I × I)))
    (continuous_pathLoopDist ha hf).continuousOn
  refine ⟨max C 1, le_max_right C 1, fun s t => ?_⟩
  have h := hC (s, t) (Set.mem_univ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (pathLoopDist_nonneg_of_noNegJump ha hf s t)] at h
  exact h.trans (le_max_left C 1)

private lemma ae_tendsto_near {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f)
    {near : ℕ → I → I}
    (hnear_dist : ∀ k s, pathLoopDist a f s (near k s) ≤ 4 * max 1 a * (2 : ℝ)⁻¹ ^ k)
    {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ)
    (hmean : ∀ t, ∫ z, z t ∂μ = 0)
    (hcov : ∀ s t, ∫ z, z s * z t ∂μ = labelCovariance a f s t)
    (s : I) :
    ∀ᵐ z ∂μ, Tendsto (fun k : ℕ => z (near k s)) atTop (𝓝 (z s)) := by
  let B : ℝ := 4 * max 1 a
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have hmax : (0 : ℝ) ≤ max 1 a := le_trans zero_le_one (le_max_left 1 a)
    nlinarith
  let r : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ k
  have hrpos : ∀ k, 0 < r k := fun k => pow_pos (by norm_num) k
  let q2 : ℝ := ((2 : ℝ)⁻¹) ^ ((1 : ℝ) / 2)
  have hq2_0 : 0 ≤ q2 := Real.rpow_nonneg (by norm_num) _
  have hq2_1 : q2 < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hq2_pos : 0 < q2 := Real.rpow_pos_of_pos (by norm_num) _
  let q4 : ℝ := ((2 : ℝ)⁻¹) ^ ((1 : ℝ) / 4)
  have hq4_0 : 0 ≤ q4 := Real.rpow_nonneg (by norm_num) _
  have hq4_1 : q4 < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let X : ℕ → C(I, ℝ) → ℝ := fun k z => z (near k s) - z s
  have hX_meas : ∀ k, Measurable (X k) := fun k =>
    ((continuous_eval_const (near k s)).sub (continuous_eval_const s)).measurable
  have hlaw : ∀ k, ∃ w : ℝ≥0, (w : ℝ) ≤ B * r k ∧
      μ.map (X k) = gaussianReal 0 w := by
    intro k
    obtain ⟨w, hw, hmap⟩ := increment_law_of_gaussian ha hf hGP hmean hcov (near k s) s
    have hred : pathLoopDist a f (near k s) s ≤ B * r k := by
      rw [pathLoopDist_comm_eq ha hf]
      exact hnear_dist k s
    exact ⟨w, hw.trans hred, hmap⟩
  let C : ℝ := (Nat.factorial 2 : ℝ) * 2 * Real.exp (1 / 2) * B
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  let bad : ℕ → Set (C(I, ℝ)) := fun k =>
    {z | (r k) ^ ((1 : ℝ) / 4) < |X k z|}
  have hbad_bound : ∀ k, μ (bad k) ≤ ENNReal.ofReal (C * q2 ^ k) := by
    intro k
    obtain ⟨w, hw, hmap⟩ := hlaw k
    have hrk_pos : 0 < r k := hrpos k
    have hεpos : 0 < (r k) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hrk_pos _
    have hmarkov := meas_gt_abs_le_of_gaussian μ (hX_meas k) hmap hεpos 1
    refine le_trans hmarkov ?_
    have hconst_nonneg : 0 ≤ (Nat.factorial (2 * 1) : ℝ) * 2 * Real.exp (1 / 2) := by positivity
    have hpow_le : (w : ℝ) ^ 1 ≤ B * r k := by simpa using hw
    have hnum : (Nat.factorial (2 * 1) : ℝ) * 2 * Real.exp (1 / 2) * (w : ℝ) ^ 1 ≤
        (Nat.factorial (2 * 1) : ℝ) * 2 * Real.exp (1 / 2) * (B * r k) :=
      mul_le_mul_of_nonneg_left hpow_le hconst_nonneg
    have hden_eq : (((r k) ^ ((1 : ℝ) / 4)) ^ (2 * 1)) = q2 ^ k := by
      have h1 : (((r k) ^ ((1 : ℝ) / 4)) ^ 2) = (r k) ^ ((1 : ℝ) / 2) := by
        calc
          (((r k) ^ ((1 : ℝ) / 4)) ^ 2)
              = ((r k) ^ ((1 : ℝ) / 4)) ^ (2 : ℝ) :=
                (Real.rpow_natCast ((r k) ^ ((1 : ℝ) / 4)) 2).symm
          _ = (r k) ^ (((1 : ℝ) / 4) * 2) :=
                (Real.rpow_mul hrk_pos.le ((1 : ℝ) / 4) (2 : ℝ)).symm
          _ = (r k) ^ ((1 : ℝ) / 2) := by norm_num
      rw [show 2 * 1 = 2 by norm_num, h1]
      dsimp [q2]
      exact inv_two_pow_rpow k ((1 : ℝ) / 2)
    have hq2k_pos : 0 < q2 ^ k := pow_pos hq2_pos k
    have hq2_sq : q2 ^ k * q2 ^ k = r k := by
      have hpow : (r k) ^ ((1 : ℝ) / 2) = q2 ^ k := by
        dsimp [q2]
        exact inv_two_pow_rpow k ((1 : ℝ) / 2)
      rw [← hpow]
      rw [← Real.rpow_add hrk_pos]
      rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hBexpr : (Nat.factorial (2 * 1) : ℝ) * 2 * Real.exp (1 / 2) * (B * r k) / q2 ^ k =
        C * q2 ^ k := by
      have hC_eq : C = (Nat.factorial (2 * 1) : ℝ) * 2 * Real.exp (1 / 2) * B := by
        dsimp [C]
      rw [hC_eq, ← hq2_sq]
      have hqk_ne : q2 ^ k ≠ 0 := hq2k_pos.ne'
      field_simp [hqk_ne]
    have hratio : ((Nat.factorial (2 * 1) : ℝ) * 2 * Real.exp (1 / 2) * (w : ℝ) ^ 1) /
          (((r k) ^ ((1 : ℝ) / 4)) ^ (2 * 1)) ≤ C * q2 ^ k := by
      rw [hden_eq]
      calc
        (Nat.factorial (2 * 1) : ℝ) * 2 * Real.exp (1 / 2) * (w : ℝ) ^ 1 / q2 ^ k
          ≤ (Nat.factorial (2 * 1) : ℝ) * 2 * Real.exp (1 / 2) * (B * r k) / q2 ^ k := by
              gcongr
        _ = C * q2 ^ k := hBexpr
    exact ENNReal.ofReal_le_ofReal hratio
  have hae := ae_eventually_notMem_of_geometric_bound μ hq2_0 hq2_1 hC0 hbad_bound
  filter_upwards [hae] with z hz
  have hbound : ∀ᶠ k : ℕ in atTop, |X k z| ≤ q4 ^ k := by
    filter_upwards [hz] with k hk
    have hle : ¬ ((r k) ^ ((1 : ℝ) / 4) < |X k z|) := hk
    have heq : (r k) ^ ((1 : ℝ) / 4) = q4 ^ k := by
      dsimp [r, q4]
      exact inv_two_pow_rpow k ((1 : ℝ) / 4)
    rw [heq] at hle
    exact le_of_not_gt hle
  have hzero : Tendsto (fun k : ℕ => |X k z|) atTop (𝓝 0) := by
    have hqlim : Tendsto (fun k : ℕ => q4 ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq4_0 hq4_1
    exact squeeze_zero' (Eventually.of_forall fun k => abs_nonneg _) hbound hqlim
  have hXzero : Tendsto (fun k : ℕ => X k z) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr hzero
  have hadd : Tendsto (fun k : ℕ => z (near k s)) atTop (𝓝 (z s)) := by
    have h := hXzero.add (tendsto_const_nhds (x := z s))
    simpa [X] using h
  exact hadd

private lemma pair_measure_bound {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f)
    {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ)
    (hmean : ∀ t, ∫ z, z t ∂μ = 0)
    (hcov : ∀ s t, ∫ z, z s * z t ∂μ = labelCovariance a f s t)
    (b : ℝ) (Mexp : ℕ) (s t : I) (k : ℕ)
    (hst : pathLoopDist a f s t ≤ 5 * (4 * max 1 a) * (2 : ℝ)⁻¹ ^ k) :
    μ {z | ((2 : ℝ)⁻¹ ^ k) ^ b < |z s - z t|} ≤
      ENNReal.ofReal (((Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) *
        (5 * (4 * max 1 a)) ^ Mexp) *
          ((2 : ℝ)⁻¹ ^ k) ^ ((Mexp : ℝ) * (1 - 2 * b))) := by
  obtain ⟨w, hw, hmap⟩ := increment_law_of_gaussian ha hf hGP hmean hcov s t
  let rk : ℝ := (2 : ℝ)⁻¹ ^ k
  have hrk_pos : 0 < rk := by dsimp [rk]; positivity
  have hεpos : 0 < rk ^ b := Real.rpow_pos_of_pos hrk_pos b
  have hX_meas : Measurable (fun z : C(I, ℝ) => z s - z t) :=
    ((continuous_eval_const s).sub (continuous_eval_const t)).measurable
  have hmarkov := meas_gt_abs_le_of_gaussian μ hX_meas hmap hεpos Mexp
  refine le_trans hmarkov ?_
  have h5B0 : 0 ≤ 5 * (4 * max 1 a) := by
    have hmax : (0 : ℝ) ≤ max 1 a := le_trans zero_le_one (le_max_left 1 a)
    nlinarith
  have hw_le : (w : ℝ) ≤ 5 * (4 * max 1 a) * rk := by
    exact hw.trans (by dsimp [rk]; exact hst)
  have hconst_nonneg : 0 ≤ (Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) := by
    positivity
  have hnum : (Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) * (w : ℝ) ^ Mexp ≤
      ((Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) *
        (5 * (4 * max 1 a)) ^ Mexp) * rk ^ Mexp := by
    calc
      (Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) * (w : ℝ) ^ Mexp
          ≤ (Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) *
              (5 * (4 * max 1 a) * rk) ^ Mexp :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w.2 hw_le Mexp) hconst_nonneg
      _ = (Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) *
              ((5 * (4 * max 1 a)) ^ Mexp * rk ^ Mexp) := by rw [mul_pow]
      _ = ((Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) *
              (5 * (4 * max 1 a)) ^ Mexp) * rk ^ Mexp := by ring
  have hden_eq : ((rk ^ b) ^ (2 * Mexp)) = rk ^ (b * (2 * (Mexp : ℝ))) := by
    rw [← Real.rpow_natCast (rk ^ b) (2 * Mexp)]
    have hcast : ((2 * Mexp : ℕ) : ℝ) = 2 * (Mexp : ℝ) := by push_cast; ring
    rw [hcast]
    exact (Real.rpow_mul hrk_pos.le b (2 * (Mexp : ℝ))).symm
  have hden_pos : 0 < rk ^ (b * (2 * (Mexp : ℝ))) :=
    Real.rpow_pos_of_pos hrk_pos _
  have hsplit : rk ^ Mexp = rk ^ ((Mexp : ℝ) * (1 - 2 * b)) *
      rk ^ (b * (2 * (Mexp : ℝ))) := by
    rw [← Real.rpow_natCast rk Mexp]
    calc
      rk ^ (Mexp : ℝ) = rk ^ ((Mexp : ℝ) * (1 - 2 * b) + b * (2 * (Mexp : ℝ))) := by
        congr 1
        ring
      _ = rk ^ ((Mexp : ℝ) * (1 - 2 * b)) * rk ^ (b * (2 * (Mexp : ℝ))) :=
        Real.rpow_add hrk_pos _ _
  have hratio : (Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) * (w : ℝ) ^ Mexp /
        ((rk ^ b) ^ (2 * Mexp)) ≤
      ((Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) *
        (5 * (4 * max 1 a)) ^ Mexp) * rk ^ ((Mexp : ℝ) * (1 - 2 * b)) := by
    rw [hden_eq]
    calc
      (Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) * (w : ℝ) ^ Mexp /
            rk ^ (b * (2 * (Mexp : ℝ)))
          ≤ (((Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) *
                (5 * (4 * max 1 a)) ^ Mexp) * rk ^ Mexp) /
              rk ^ (b * (2 * (Mexp : ℝ))) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
      _ = ((Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) *
                (5 * (4 * max 1 a)) ^ Mexp) *
              (rk ^ Mexp / rk ^ (b * (2 * (Mexp : ℝ)))) := by rw [mul_div_assoc]
      _ = ((Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) *
                (5 * (4 * max 1 a)) ^ Mexp) *
              ((rk ^ ((Mexp : ℝ) * (1 - 2 * b)) * rk ^ (b * (2 * (Mexp : ℝ)))) /
                rk ^ (b * (2 * (Mexp : ℝ)))) := by rw [hsplit]
      _ = ((Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) *
                (5 * (4 * max 1 a)) ^ Mexp) * rk ^ ((Mexp : ℝ) * (1 - 2 * b)) := by
            rw [mul_div_cancel_right₀ _ hden_pos.ne']
  simpa [rk] using ENNReal.ofReal_le_ofReal hratio

private lemma ae_eventually_net_good {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f)
    {A : ℝ} {m : ℕ → ℕ} {N : ℕ → Finset I}
    (hAm : ∀ k, (m k : ℝ) ≤ A * 8 ^ k)
    (hNcard : ∀ k, (N k).card ≤ m k + 1)
    {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ)
    (hmean : ∀ t, ∫ z, z t ∂μ = 0)
    (hcov : ∀ s t, ∫ z, z s * z t ∂μ = labelCovariance a f s t)
    (b : ℝ) (Mexp : ℕ) (hδ : 6 < (Mexp : ℝ) * (1 - 2 * b)) :
    ∀ᵐ z ∂μ, ∀ᶠ k : ℕ in atTop,
      ∀ s ∈ N k ∪ N (k + 1), ∀ t ∈ N k ∪ N (k + 1),
        pathLoopDist a f s t ≤ 5 * (4 * max 1 a) * (2 : ℝ)⁻¹ ^ k →
          |z s - z t| ≤ ((2 : ℝ)⁻¹ ^ k) ^ b := by
  classical
  let B : ℝ := 4 * max 1 a
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have hmax : (0 : ℝ) ≤ max 1 a := le_trans zero_le_one (le_max_left 1 a)
    nlinarith
  let r : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ k
  let U : ℕ → Finset I := fun k => N k ∪ N (k + 1)
  let δ : ℝ := (Mexp : ℝ) * (1 - 2 * b)
  let C0 : ℝ := (Nat.factorial (2 * Mexp) : ℝ) * 2 * Real.exp (1 / 2) *
    (5 * (4 * max 1 a)) ^ Mexp
  let Ac : ℝ := max A 1 + 1
  let Cpair : ℝ := (9 * Ac) ^ 2
  let q : ℝ := 64 * ((2 : ℝ)⁻¹) ^ δ
  let Ctot : ℝ := C0 * Cpair
  have hC0_nonneg : 0 ≤ C0 := by
    dsimp [C0]
    positivity
  have hCpair_nonneg : 0 ≤ Cpair := sq_nonneg _
  have hCtot_nonneg : 0 ≤ Ctot := mul_nonneg hC0_nonneg hCpair_nonneg
  have hq0 : 0 ≤ q := by
    dsimp [q]
    positivity
  have hq1 : q < 1 := by
    have hδ' : 6 < δ := by dsimp [δ]; exact hδ
    have hpow_lt : ((2 : ℝ)⁻¹) ^ δ < ((2 : ℝ)⁻¹) ^ (6 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hδ'
    have h6 : ((2 : ℝ)⁻¹) ^ (6 : ℝ) = (1 / 64 : ℝ) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    dsimp [q]
    linarith
  have hNbound : ∀ k, ((N k).card : ℝ) ≤ Ac * 8 ^ k := by
    intro k
    have hcard : ((N k).card : ℝ) ≤ (m k : ℝ) + 1 := by exact_mod_cast hNcard k
    have hA8 : (m k : ℝ) ≤ A * 8 ^ k := hAm k
    have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hA_le : A * 8 ^ k ≤ max A 1 * 8 ^ k :=
      mul_le_mul_of_nonneg_right (le_max_left A 1) (by positivity)
    have h1le : (1 : ℝ) ≤ 1 * 8 ^ k := by simpa using h8
    calc
      ((N k).card : ℝ) ≤ (m k : ℝ) + 1 := hcard
      _ ≤ A * 8 ^ k + 1 := by linarith
      _ ≤ max A 1 * 8 ^ k + 1 * 8 ^ k := by linarith
      _ = Ac * 8 ^ k := by dsimp [Ac]; ring
  have hUbound : ∀ k, ((U k).card : ℝ) ≤ 9 * Ac * 8 ^ k := by
    intro k
    have hcard_le : ((U k).card : ℝ) ≤ ((N k).card : ℝ) + ((N (k + 1)).card : ℝ) := by
      dsimp [U]
      exact_mod_cast Finset.card_union_le (N k) (N (k + 1))
    have h1 := hNbound k
    have h2 := hNbound (k + 1)
    have h8succ : (8 : ℝ) ^ (k + 1) = 8 * 8 ^ k := by rw [pow_succ]; ring
    calc
      ((U k).card : ℝ) ≤ ((N k).card : ℝ) + ((N (k + 1)).card : ℝ) := hcard_le
      _ ≤ Ac * 8 ^ k + Ac * 8 ^ (k + 1) := add_le_add h1 h2
      _ = Ac * 8 ^ k + Ac * (8 * 8 ^ k) := by rw [h8succ]
      _ = 9 * Ac * 8 ^ k := by ring
  let pairFinset : ℕ → Finset (I × I) := fun k => U k ×ˢ U k
  have hpaircard : ∀ k, ((pairFinset k).card : ℝ) ≤ Cpair * 64 ^ k := by
    intro k
    have hcard : ((pairFinset k).card : ℝ) = ((U k).card : ℝ) * ((U k).card : ℝ) := by
      dsimp [pairFinset]
      rw [Finset.card_product]
      push_cast
      ring
    have hsquare : ((U k).card : ℝ) ≤ 9 * Ac * 8 ^ k := hUbound k
    have hcard_nonneg : (0 : ℝ) ≤ ((U k).card : ℝ) := Nat.cast_nonneg _
    have h9Ac_nonneg : 0 ≤ 9 * Ac * 8 ^ k := by
      have hAc_nonneg : 0 ≤ Ac := by dsimp [Ac]; positivity
      positivity
    have hsq : ((U k).card : ℝ) * ((U k).card : ℝ) ≤
        (9 * Ac * 8 ^ k) * (9 * Ac * 8 ^ k) :=
      mul_le_mul hsquare hsquare hcard_nonneg h9Ac_nonneg
    have h64 : ((8 : ℝ) ^ k) ^ 2 = 64 ^ k := by
      calc
        ((8 : ℝ) ^ k) ^ 2 = 8 ^ (k * 2) := (pow_mul 8 k 2).symm
        _ = 8 ^ (2 * k) := by rw [mul_comm]
        _ = (8 ^ 2) ^ k := pow_mul 8 2 k
        _ = 64 ^ k := by norm_num
    calc
      ((pairFinset k).card : ℝ) = ((U k).card : ℝ) * ((U k).card : ℝ) := hcard
      _ ≤ (9 * Ac * 8 ^ k) * (9 * Ac * 8 ^ k) := hsq
      _ = (9 * Ac) ^ 2 * ((8 : ℝ) ^ k) ^ 2 := by ring
      _ = Cpair * 64 ^ k := by rw [h64]
  let bad : ℕ → Set (C(I, ℝ)) := fun k =>
    {z | ∃ s ∈ U k, ∃ t ∈ U k, pathLoopDist a f s t ≤ 5 * B * r k ∧ (r k) ^ b < |z s - z t|}
  have hbad_bound : ∀ k, μ (bad k) ≤ ENNReal.ofReal (Ctot * q ^ k) := by
    intro k
    have hset_eq : bad k = ⋃ p ∈ pairFinset k,
        {z : C(I, ℝ) | pathLoopDist a f p.1 p.2 ≤ 5 * B * r k ∧ (r k) ^ b < |z p.1 - z p.2|} := by
      ext z
      simp only [bad, pairFinset, U, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_product,
        Finset.mem_union, exists_prop]
      constructor
      · rintro ⟨s, hs, t, ht, hP⟩
        exact ⟨(s, t), ⟨hs, ht⟩, hP⟩
      · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, hP⟩
        exact ⟨s, hs, t, ht, hP⟩
    have hmeasure_union : μ (bad k) ≤ ∑ p ∈ pairFinset k,
        μ {z : C(I, ℝ) | pathLoopDist a f p.1 p.2 ≤ 5 * B * r k ∧
          (r k) ^ b < |z p.1 - z p.2|} := by
      rw [hset_eq]
      exact measure_biUnion_finset_le _ _
    have hsum_le : ∑ p ∈ pairFinset k,
        μ {z : C(I, ℝ) | pathLoopDist a f p.1 p.2 ≤ 5 * B * r k ∧
          (r k) ^ b < |z p.1 - z p.2|} ≤
        ∑ p ∈ pairFinset k, ENNReal.ofReal (C0 * (r k) ^ δ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      by_cases hst : pathLoopDist a f p.1 p.2 ≤ 5 * B * r k
      · have hsub : {z : C(I, ℝ) | pathLoopDist a f p.1 p.2 ≤ 5 * B * r k ∧
              (r k) ^ b < |z p.1 - z p.2|} ⊆
            {z : C(I, ℝ) | (r k) ^ b < |z p.1 - z p.2|} := by
          intro z hz
          exact hz.2
        refine (measure_mono hsub).trans ?_
        have hpair := pair_measure_bound ha hf hGP hmean hcov b Mexp p.1 p.2 k ?_
        · simpa [B, r, C0, δ] using hpair
        · simpa [B, r] using hst
      · have hempty : {z : C(I, ℝ) | pathLoopDist a f p.1 p.2 ≤ 5 * B * r k ∧
              (r k) ^ b < |z p.1 - z p.2|} = ∅ := by
          ext z
          simp [hst]
        rw [hempty]
        simp only [measure_empty]
        exact bot_le
    have hsum_const : ∑ p ∈ pairFinset k, ENNReal.ofReal (C0 * (r k) ^ δ) =
        ENNReal.ofReal (C0 * (r k) ^ δ) * ((pairFinset k).card : ℝ≥0∞) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard_bound : ((pairFinset k).card : ℝ≥0∞) ≤ ENNReal.ofReal (Cpair * 64 ^ k) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hpaircard k)
    have htotal : μ (bad k) ≤
        ENNReal.ofReal (C0 * (r k) ^ δ) * ENNReal.ofReal (Cpair * 64 ^ k) := by
      calc
        μ (bad k) ≤ ∑ p ∈ pairFinset k,
            μ {z : C(I, ℝ) | pathLoopDist a f p.1 p.2 ≤ 5 * B * r k ∧
              (r k) ^ b < |z p.1 - z p.2|} := hmeasure_union
        _ ≤ ∑ p ∈ pairFinset k, ENNReal.ofReal (C0 * (r k) ^ δ) := hsum_le
        _ = ENNReal.ofReal (C0 * (r k) ^ δ) * ((pairFinset k).card : ℝ≥0∞) := hsum_const
        _ ≤ ENNReal.ofReal (C0 * (r k) ^ δ) * ENNReal.ofReal (Cpair * 64 ^ k) :=
            mul_le_mul_of_nonneg_left hcard_bound bot_le
    have hfinal : ENNReal.ofReal (C0 * (r k) ^ δ) * ENNReal.ofReal (Cpair * 64 ^ k) =
        ENNReal.ofReal (Ctot * q ^ k) := by
      have hnonneg : 0 ≤ C0 * (r k) ^ δ :=
        mul_nonneg hC0_nonneg (Real.rpow_nonneg (by dsimp [r]; positivity) _)
      rw [← ENNReal.ofReal_mul hnonneg]
      congr 1
      have hrpow : (r k) ^ δ = (((2 : ℝ)⁻¹) ^ δ) ^ k := by
        dsimp [r]
        exact inv_two_pow_rpow k δ
      rw [hrpow]
      dsimp [Ctot, Cpair, q]
      rw [mul_pow]
      ring
    exact htotal.trans_eq hfinal
  have hae := ae_eventually_notMem_of_geometric_bound μ hq0 hq1 hCtot_nonneg hbad_bound
  filter_upwards [hae] with z hz
  filter_upwards [hz] with k hk s hs t ht hst
  by_contra hgt
  exact hk ⟨s, hs, t, ht, hst, lt_of_not_ge hgt⟩

private lemma holder_on_dense_of_net_good
    {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f)
    {N : ℕ → Finset I} {near : ℕ → I → I}
    (hnear_mem : ∀ k s, near k s ∈ N k)
    (hnear_dist : ∀ k s, pathLoopDist a f s (near k s) ≤ 4 * max 1 a * (2 : ℝ)⁻¹ ^ k)
    {b : ℝ} (hb0 : 0 < b) {k0 : ℕ} {z : C(I, ℝ)}
    (hnet : ∀ k ≥ k0, ∀ s ∈ N k ∪ N (k + 1), ∀ t ∈ N k ∪ N (k + 1),
      pathLoopDist a f s t ≤ 5 * (4 * max 1 a) * (2 : ℝ)⁻¹ ^ k →
        |z s - z t| ≤ ((2 : ℝ)⁻¹ ^ k) ^ b)
    (hnear_tendsto : ∀ j : ℕ, Tendsto (fun k : ℕ => z (near k (denseTime j))) atTop
      (𝓝 (z (denseTime j)))) :
    ∃ K : ℝ, ∀ i j : ℕ,
      |z (denseTime i) - z (denseTime j)| ≤
        K * pathLoopDist a f (denseTime i) (denseTime j) ^ b := by
  let B : ℝ := 4 * max 1 a
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have hmax : (0 : ℝ) ≤ max 1 a := le_trans zero_le_one (le_max_left 1 a)
    nlinarith
  let r : ℕ → ℝ := fun k => (2 : ℝ)⁻¹ ^ k
  have hrpos : ∀ k, 0 < r k := fun k => pow_pos (by norm_num) k
  let q : ℝ := ((2 : ℝ)⁻¹) ^ b
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hb0
  let Cb : ℝ := (1 - q)⁻¹
  have hCb_nonneg : 0 ≤ Cb := by
    dsimp [Cb]
    exact inv_nonneg.mpr (sub_nonneg.mpr hq1.le)
  have hrpow_eq : ∀ k : ℕ, (r k) ^ b = q ^ k := by
    intro k
    dsimp [r, q]
    exact inv_two_pow_rpow k b
  have hstep : ∀ (j m : ℕ), k0 ≤ m →
      |z (near m (denseTime j)) - z (near (m + 1) (denseTime j))| ≤ q ^ m := by
    intro j m hm
    let s := denseTime j
    have hmem1 : near m s ∈ N m ∪ N (m + 1) := Finset.mem_union_left _ (hnear_mem m s)
    have hmem2 : near (m + 1) s ∈ N m ∪ N (m + 1) :=
      Finset.mem_union_right _ (hnear_mem (m + 1) s)
    have hdist_pair : pathLoopDist a f (near m s) (near (m + 1) s) ≤ 5 * B * r m := by
      have htri1 : pathLoopDist a f (near m s) (near (m + 1) s) ≤
          pathLoopDist a f (near m s) s + pathLoopDist a f s (near (m + 1) s) :=
        pathLoopDist_triangle_le ha hf _ _ _
      have hcomm : pathLoopDist a f (near m s) s = pathLoopDist a f s (near m s) :=
        pathLoopDist_comm_eq ha hf _ _
      have h1 : pathLoopDist a f s (near m s) ≤ B * r m := hnear_dist m s
      have h2 : pathLoopDist a f s (near (m + 1) s) ≤ B * r (m + 1) :=
        hnear_dist (m + 1) s
      have hr_succ : r (m + 1) = (1 / 2) * r m := by
        dsimp [r]
        rw [pow_succ]
        ring
      have htri1' : pathLoopDist a f (near m s) (near (m + 1) s) ≤
          pathLoopDist a f s (near m s) + pathLoopDist a f s (near (m + 1) s) := by
        rwa [hcomm] at htri1
      have h3 : pathLoopDist a f (near m s) (near (m + 1) s) ≤
          B * r m + B * r (m + 1) :=
        htri1'.trans (add_le_add h1 h2)
      have h4 : B * r m + B * r (m + 1) = (3 / 2) * (B * r m) := by
        rw [hr_succ]
        ring
      have hnonneg : 0 ≤ B * r m := mul_nonneg hB0 (hrpos m).le
      have h5 : (3 / 2 : ℝ) * (B * r m) ≤ 5 * (B * r m) := by linarith
      calc
        pathLoopDist a f (near m s) (near (m + 1) s) ≤ B * r m + B * r (m + 1) := h3
        _ = (3 / 2) * (B * r m) := h4
        _ ≤ 5 * (B * r m) := h5
        _ = 5 * B * r m := by ring
    have hle := hnet m hm (near m s) hmem1 (near (m + 1) s) hmem2
      (by simpa [B, r] using hdist_pair)
    rwa [hrpow_eq m] at hle
  have hnear_bound : ∀ (j k : ℕ), k0 ≤ k →
      |z (denseTime j) - z (near k (denseTime j))| ≤ Cb * (r k) ^ b := by
    intro j k hk
    let s := denseTime j
    have htele : ∀ M : ℕ, k ≤ M →
        |z (near k s) - z (near M s)| ≤ ∑ m ∈ Finset.Ico k M, q ^ m := by
      intro M hkM
      have h1 : |z (near k s) - z (near M s)| ≤
          ∑ m ∈ Finset.Ico k M, |z (near m s) - z (near (m + 1) s)| :=
        abs_sub_le_sum_Ico (f := fun m : ℕ => z (near m s)) hkM
      refine h1.trans (Finset.sum_le_sum fun m hm => ?_)
      have hkm : k ≤ m := (Finset.mem_Ico.mp hm).1
      exact hstep j m (le_trans hk hkm)
    have hboundM : ∀ M : ℕ, k ≤ M →
        |z (near k s) - z (near M s)| ≤ Cb * (r k) ^ b := by
      intro M hkM
      calc
        |z (near k s) - z (near M s)| ≤ ∑ m ∈ Finset.Ico k M, q ^ m := htele M hkM
        _ ≤ q ^ k * (1 - q)⁻¹ := sum_Ico_pow_le hq0 hq1 k M
        _ = Cb * (r k) ^ b := by
            rw [hrpow_eq k]
            dsimp [Cb]
            ring
    have hlim : Tendsto (fun M : ℕ => |z (near k s) - z (near M s)|) atTop
        (𝓝 |z (near k s) - z s|) :=
      ((tendsto_const_nhds (x := z (near k s))).sub (hnear_tendsto j)).abs
    have hlim_le : |z (near k s) - z s| ≤ Cb * (r k) ^ b := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Filter.eventually_ge_atTop k] with M hM
      exact hboundM M hM
    rw [abs_sub_comm]
    exact hlim_le
  have hscale_bound : ∀ (i j k : ℕ), k0 ≤ k →
      pathLoopDist a f (denseTime i) (denseTime j) ≤ r k →
        |z (denseTime i) - z (denseTime j)| ≤ (2 * Cb + 1) * (r k) ^ b := by
    intro i j k hk hρ
    let s := denseTime i
    let t := denseTime j
    have hsi : |z s - z (near k s)| ≤ Cb * (r k) ^ b := hnear_bound i k hk
    have htj : |z t - z (near k t)| ≤ Cb * (r k) ^ b := hnear_bound j k hk
    have hmem_s : near k s ∈ N k ∪ N (k + 1) := Finset.mem_union_left _ (hnear_mem k s)
    have hmem_t : near k t ∈ N k ∪ N (k + 1) := Finset.mem_union_left _ (hnear_mem k t)
    have hpair_dist : pathLoopDist a f (near k s) (near k t) ≤ 5 * B * r k := by
      have h1 : pathLoopDist a f (near k s) (near k t) ≤
          pathLoopDist a f (near k s) s + pathLoopDist a f s (near k t) :=
        pathLoopDist_triangle_le ha hf _ _ _
      have h2 : pathLoopDist a f s (near k t) ≤
          pathLoopDist a f s t + pathLoopDist a f t (near k t) :=
        pathLoopDist_triangle_le ha hf _ _ _
      have hcomm : pathLoopDist a f (near k s) s = pathLoopDist a f s (near k s) :=
        pathLoopDist_comm_eq ha hf _ _
      have h3 : pathLoopDist a f (near k s) s ≤ B * r k := by
        rw [hcomm]
        exact hnear_dist k s
      have h4 : pathLoopDist a f t (near k t) ≤ B * r k := hnear_dist k t
      have h5 : pathLoopDist a f (near k s) (near k t) ≤ (2 * B + 1) * r k := by
        calc
          pathLoopDist a f (near k s) (near k t)
              ≤ pathLoopDist a f (near k s) s + pathLoopDist a f s (near k t) := h1
          _ ≤ pathLoopDist a f (near k s) s +
                (pathLoopDist a f s t + pathLoopDist a f t (near k t)) :=
              add_le_add_right h2 _
          _ ≤ B * r k + (r k + B * r k) := add_le_add h3 (add_le_add hρ h4)
          _ = (2 * B + 1) * r k := by ring
      have hBge : (1 : ℝ) ≤ 3 * B := by
        dsimp [B]
        have hmax : (1 : ℝ) ≤ max 1 a := le_max_left 1 a
        nlinarith
      have h5' : (2 * B + 1) * r k ≤ 5 * B * r k := by
        have hrk : 0 ≤ r k := (hrpos k).le
        nlinarith
      exact h5.trans h5'
    have hmid : |z (near k s) - z (near k t)| ≤ (r k) ^ b :=
      hnet k hk (near k s) hmem_s (near k t) hmem_t (by simpa [B, r] using hpair_dist)
    calc
      |z s - z t| ≤ |z s - z (near k s)| + |z (near k s) - z t| := abs_sub_le _ _ _
      _ ≤ |z s - z (near k s)| +
            (|z (near k s) - z (near k t)| + |z (near k t) - z t|) :=
            add_le_add_right (abs_sub_le _ _ _) _
      _ ≤ Cb * (r k) ^ b + ((r k) ^ b + Cb * (r k) ^ b) :=
            add_le_add hsi (add_le_add hmid (by rwa [abs_sub_comm] at htj))
      _ = (2 * Cb + 1) * (r k) ^ b := by ring
  obtain ⟨Mz, hMz⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_univ : IsCompact (Set.univ : Set I)) z.continuous.continuousOn
  have hMz_nonneg : 0 ≤ Mz := by
    have h := hMz (denseTime 0) (Set.mem_univ _)
    rw [Real.norm_eq_abs] at h
    exact (abs_nonneg _).trans h
  have hz_bound : ∀ s t : I, |z s - z t| ≤ 2 * Mz := by
    intro s t
    have hs : |z s| ≤ Mz := by
      have h := hMz s (Set.mem_univ _)
      rwa [Real.norm_eq_abs] at h
    have ht : |z t| ≤ Mz := by
      have h := hMz t (Set.mem_univ _)
      rwa [Real.norm_eq_abs] at h
    calc
      |z s - z t| ≤ |z s| + |z t| := abs_sub _ _
      _ ≤ Mz + Mz := add_le_add hs ht
      _ = 2 * Mz := by ring
  let K1 : ℝ := (2 * Cb + 1) * (2 : ℝ) ^ b
  let K2 : ℝ := (2 * Mz) / (r k0) ^ b
  let K : ℝ := max K1 K2
  have hK1_nonneg : 0 ≤ K1 := by
    dsimp [K1]
    positivity
  have hK2_nonneg : 0 ≤ K2 := by
    dsimp [K2]
    positivity
  refine ⟨K, ?_⟩
  intro i j
  let s := denseTime i
  let t := denseTime j
  have hρ_nonneg : 0 ≤ pathLoopDist a f s t := pathLoopDist_nonneg_of_noNegJump ha hf s t
  by_cases hbig : r k0 < pathLoopDist a f s t
  · have hrk0pow_pos : 0 < (r k0) ^ b := Real.rpow_pos_of_pos (hrpos k0) b
    have hratio_nonneg : 0 ≤ (2 * Mz) / (r k0) ^ b :=
      div_nonneg (by positivity) hrk0pow_pos.le
    have hfactor : 2 * Mz ≤ K2 * pathLoopDist a f s t ^ b := by
      dsimp [K2]
      calc
        2 * Mz = ((2 * Mz) / (r k0) ^ b) * (r k0) ^ b := by
          field_simp [hrk0pow_pos.ne']
        _ ≤ ((2 * Mz) / (r k0) ^ b) * pathLoopDist a f s t ^ b :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (hrpos k0).le hbig.le hb0.le) hratio_nonneg
    have hK2_le : K2 * pathLoopDist a f s t ^ b ≤ K * pathLoopDist a f s t ^ b :=
      mul_le_mul_of_nonneg_right (le_max_right K1 K2) (Real.rpow_nonneg hρ_nonneg b)
    exact (hz_bound s t).trans (hfactor.trans hK2_le)
  · have hρ_le_k0 : pathLoopDist a f s t ≤ r k0 := le_of_not_gt hbig
    by_cases hzero : pathLoopDist a f s t = 0
    · have hlim_zero : Tendsto (fun k : ℕ => (2 * Cb + 1) * (r k) ^ b) atTop (𝓝 0) := by
        have hqlim : Tendsto (fun k : ℕ => q ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
        have hfun : (fun k : ℕ => (2 * Cb + 1) * (r k) ^ b) =
            fun k : ℕ => (2 * Cb + 1) * q ^ k := by
          funext k
          rw [hrpow_eq k]
        rw [hfun]
        simpa using hqlim.const_mul (2 * Cb + 1)
      have hle_zero : |z s - z t| ≤ 0 := by
        refine le_of_tendsto_of_tendsto (tendsto_const_nhds (x := |z s - z t|)) hlim_zero ?_
        filter_upwards [Filter.eventually_ge_atTop k0] with k hk
        exact hscale_bound i j k hk (by rw [hzero]; exact (hrpos k).le)
      have hrhs : K * pathLoopDist a f s t ^ b = 0 := by
        rw [hzero, Real.zero_rpow hb0.ne']
        ring
      rw [hrhs]
      exact hle_zero
    · have hρ_pos : 0 < pathLoopDist a f s t := lt_of_le_of_ne hρ_nonneg (Ne.symm hzero)
      have hr_tendsto : Tendsto (fun k : ℕ => r k) atTop (𝓝 0) := by
        dsimp [r]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hr_shift_tendsto : Tendsto (fun k : ℕ => r (k + 1)) atTop (𝓝 0) :=
        hr_tendsto.comp (tendsto_add_atTop_nat 1)
      obtain ⟨N0, hN0⟩ :=
        Filter.eventually_atTop.mp (hr_shift_tendsto.eventually (Iio_mem_nhds hρ_pos))
      have hP : ∃ k : ℕ, k0 ≤ k ∧ r (k + 1) < pathLoopDist a f s t :=
        ⟨max k0 N0, le_max_left _ _, hN0 (max k0 N0) (le_max_right _ _)⟩
      let k := Nat.find hP
      have hkP : k0 ≤ k ∧ r (k + 1) < pathLoopDist a f s t := Nat.find_spec hP
      have hk_ge : k0 ≤ k := hkP.1
      have hrk1_lt : r (k + 1) < pathLoopDist a f s t := hkP.2
      have hρ_le_rk : pathLoopDist a f s t ≤ r k := by
        by_cases hk_eq : k = k0
        · rw [hk_eq]
          exact hρ_le_k0
        · have hk_gt : k0 < k := lt_of_le_of_ne hk_ge (Ne.symm hk_eq)
          have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le k0) hk_gt
          have hnotP : ¬ (k0 ≤ k - 1 ∧ r ((k - 1) + 1) < pathLoopDist a f s t) :=
            Nat.find_min hP (by omega)
          have hk0_le_pred : k0 ≤ k - 1 := by omega
          have hpred : ¬ r k < pathLoopDist a f s t := by
            have hpred_succ : (k - 1) + 1 = k := Nat.sub_add_cancel hkpos
            rw [hpred_succ] at hnotP
            exact fun h => hnotP ⟨hk0_le_pred, h⟩
          exact le_of_not_gt hpred
      have hscale := hscale_bound i j k hk_ge hρ_le_rk
      have hrk_lt_two : r k < 2 * pathLoopDist a f s t := by
        have hr_succ : r (k + 1) = (1 / 2) * r k := by
          dsimp [r]
          rw [pow_succ]
          ring
        linarith
      have hrk_pow_le : (r k) ^ b ≤ (2 * pathLoopDist a f s t) ^ b :=
        Real.rpow_le_rpow (hrpos k).le hrk_lt_two.le hb0.le
      have htwo_mul : (2 * pathLoopDist a f s t) ^ b =
          2 ^ b * pathLoopDist a f s t ^ b :=
        Real.mul_rpow (by norm_num) hρ_nonneg
      have hscale2 : |z s - z t| ≤ K1 * pathLoopDist a f s t ^ b := by
        calc
          |z s - z t| ≤ (2 * Cb + 1) * (r k) ^ b := hscale
          _ ≤ (2 * Cb + 1) * (2 * pathLoopDist a f s t) ^ b :=
              mul_le_mul_of_nonneg_left hrk_pow_le (by positivity)
          _ = K1 * pathLoopDist a f s t ^ b := by
              rw [htwo_mul]
              dsimp [K1]
              ring
      have hK1_le : K1 * pathLoopDist a f s t ^ b ≤ K * pathLoopDist a f s t ^ b :=
        mul_le_mul_of_nonneg_right (le_max_left K1 K2) (Real.rpow_nonneg hρ_nonneg b)
      exact hscale2.trans hK1_le

private lemma holder_all_of_dense_seq {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f)
    {z : C(I, ℝ)} {b : ℝ} (hb0 : 0 < b) {K : ℝ}
    (h : ∀ i j : ℕ, |z (denseTime i) - z (denseTime j)| ≤
      K * pathLoopDist a f (denseTime i) (denseTime j) ^ b) :
    ∀ s t : I, |z s - z t| ≤ K * pathLoopDist a f s t ^ b := by
  let F : I × I → ℝ := fun p => |z p.1 - z p.2| -
    K * pathLoopDist a f p.1 p.2 ^ b
  have hcont : Continuous F := by
    have hz : Continuous (fun p : I × I => |z p.1 - z p.2|) :=
      continuous_abs.comp ((z.continuous.comp continuous_fst).sub
        (z.continuous.comp continuous_snd))
    have hρ : Continuous (fun p : I × I => pathLoopDist a f p.1 p.2) :=
      continuous_pathLoopDist ha hf
    have hrpow : Continuous (fun p : I × I => pathLoopDist a f p.1 p.2 ^ b) :=
      (Real.continuous_rpow_const hb0.le).comp hρ
    exact hz.sub (continuous_const.mul hrpow)
  have hclosed : IsClosed {p : I × I | F p ≤ 0} := isClosed_le hcont continuous_const
  have hdense_range : Dense (Set.range denseTime) :=
    dense_iff_closure_eq.mpr (DenseRange.closure_range denseRange_denseTime)
  have hdense : Dense (Set.range denseTime ×ˢ Set.range denseTime) :=
    Dense.prod hdense_range hdense_range
  have hsub : Set.range denseTime ×ˢ Set.range denseTime ⊆ {p : I × I | F p ≤ 0} := by
    rintro ⟨s, t⟩ ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    dsimp [F]
    have hb := h i j
    linarith
  have huniv : (Set.univ : Set (I × I)) ⊆ {p : I × I | F p ≤ 0} := by
    rw [← dense_iff_closure_eq.mp hdense]
    exact closure_minimal hsub hclosed
  intro s t
  have hmem := huniv (Set.mem_univ (s, t))
  dsimp [F] at hmem
  linarith

private lemma ae_holder_fixed_b_of_nets
    {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f)
    {A : ℝ} {m : ℕ → ℕ} {N : ℕ → Finset I}
    (hAm : ∀ k, (m k : ℝ) ≤ A * 8 ^ k)
    (hNcard : ∀ k, (N k).card ≤ m k + 1)
    {near : ℕ → I → I}
    (hnear_mem : ∀ k s, near k s ∈ N k)
    (hnear_dist : ∀ k s, pathLoopDist a f s (near k s) ≤ 4 * max 1 a * (2 : ℝ)⁻¹ ^ k)
    {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ)
    (hmean : ∀ t, ∫ z, z t ∂μ = 0)
    (hcov : ∀ s t, ∫ z, z s * z t ∂μ = labelCovariance a f s t)
    {b : ℝ} (hb0 : 0 < b) {Mexp : ℕ} (hδ : 6 < (Mexp : ℝ) * (1 - 2 * b)) :
    ∀ᵐ z ∂μ, ∃ K : ℝ, ∀ s t : I, |z s - z t| ≤ K * pathLoopDist a f s t ^ b := by
  have hnet_ae := ae_eventually_net_good ha hf hAm hNcard hGP hmean hcov b Mexp hδ
  have hnear_ae : ∀ᵐ z ∂μ, ∀ j : ℕ, Tendsto (fun k : ℕ => z (near k (denseTime j)))
      atTop (𝓝 (z (denseTime j))) :=
    ae_all_iff.mpr fun j => ae_tendsto_near ha hf hnear_dist hGP hmean hcov (denseTime j)
  filter_upwards [hnet_ae, hnear_ae] with z hznet hznear
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hznet
  obtain ⟨K, hK⟩ := holder_on_dense_of_net_good ha hf hnear_mem hnear_dist hb0 hk0 hznear
  exact ⟨K, holder_all_of_dense_seq ha hf hb0 hK⟩

private lemma rpow_le_of_le_rpow_le_mul {x M b b' : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M)
    (hb0 : 0 < b) (hbb : b < b') :
    x ^ b' ≤ M ^ (b' - b) * x ^ b := by
  rcases eq_or_lt_of_le hx0 with hx | hx
  · have hb'pos : 0 < b' := lt_trans hb0 hbb
    rw [← hx, Real.zero_rpow hb'pos.ne', Real.zero_rpow hb0.ne']
    simp
  · have hsplit : x ^ b' = x ^ (b' - b) * x ^ b := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    rw [hsplit]
    have hle : x ^ (b' - b) ≤ M ^ (b' - b) :=
      Real.rpow_le_rpow hx.le hxM (sub_nonneg.mpr hbb.le)
    exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hx.le b)

private lemma ae_holder_all_b_of_nets
    {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f)
    {A : ℝ} {m : ℕ → ℕ} {N : ℕ → Finset I}
    (hAm : ∀ k, (m k : ℝ) ≤ A * 8 ^ k)
    (hNcard : ∀ k, (N k).card ≤ m k + 1)
    {near : ℕ → I → I}
    (hnear_mem : ∀ k s, near k s ∈ N k)
    (hnear_dist : ∀ k s, pathLoopDist a f s (near k s) ≤ 4 * max 1 a * (2 : ℝ)⁻¹ ^ k)
    {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ)
    (hmean : ∀ t, ∫ z, z t ∂μ = 0)
    (hcov : ∀ s t, ∫ z, z s * z t ∂μ = labelCovariance a f s t) :
    ∀ᵐ z ∂μ, ∀ b : ℝ, 0 < b → b < 1 / 2 →
      ∃ K : ℝ, ∀ s t : I, |z s - z t| ≤ K * pathLoopDist a f s t ^ b := by
  have hδ : ∀ n : ℕ, 6 < (holderM n : ℝ) * (1 - 2 * holderB n) := by
    intro n
    have hcalc : (holderM n : ℝ) * (1 - 2 * holderB n) = 16 := by
      dsimp [holderM, holderB]
      have hn : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hn]
      ring
    linarith
  have hfixed : ∀ᵐ z ∂μ, ∀ n : ℕ, ∃ K : ℝ, ∀ s t : I,
      |z s - z t| ≤ K * pathLoopDist a f s t ^ (holderB n) := by
    refine ae_all_iff.mpr fun n => ?_
    exact ae_holder_fixed_b_of_nets ha hf hAm hNcard hnear_mem hnear_dist hGP hmean hcov
      (b := holderB n) (holderB_pos n) (Mexp := holderM n) (hδ n)
  filter_upwards [hfixed] with z hz b hb0 hb1
  obtain ⟨n, hbn_gt⟩ := exists_holderB_gt hb1
  obtain ⟨Kn, hKn⟩ := hz n
  obtain ⟨M, hM1, hM⟩ := pathLoopDist_bdd ha hf
  let Kpos : ℝ := max Kn 0
  refine ⟨Kpos * M ^ (holderB n - b), ?_⟩
  intro s t
  have hρ_nonneg : 0 ≤ pathLoopDist a f s t := pathLoopDist_nonneg_of_noNegJump ha hf s t
  have hpow := rpow_le_of_le_rpow_le_mul hρ_nonneg (hM s t) hb0 hbn_gt
  have hKn_le : Kn ≤ Kpos := le_max_left _ _
  have hKpos_nonneg : 0 ≤ Kpos := le_max_right _ _
  calc
    |z s - z t| ≤ Kn * pathLoopDist a f s t ^ (holderB n) := hKn s t
    _ ≤ Kpos * pathLoopDist a f s t ^ (holderB n) :=
        mul_le_mul_of_nonneg_right hKn_le (Real.rpow_nonneg hρ_nonneg _)
    _ ≤ Kpos * (M ^ (holderB n - b) * pathLoopDist a f s t ^ b) :=
        mul_le_mul_of_nonneg_left hpow hKpos_nonneg
    _ = Kpos * M ^ (holderB n - b) * pathLoopDist a f s t ^ b := by ring

/-- If for every `k` almost every path has at most `A 8^k` pieces with oscillation at most `2 · 2⁻ᵏ`, where
`A` depends on the path, then almost surely the labels are Hölder continuous of every order `b < 1/2` for the
looptree distance. -/
theorem IsLabelledLaw.ae_exists_holder {a : ℝ} (ha : 0 ≤ a) {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw a Q L) (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    (hcov : ∀ᵐ f ∂Q, ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧ OscCover f ((2 : ℝ)⁻¹ ^ k) m) :
    ∀ᵐ p ∂L, ∀ b : ℝ, 0 < b → b < 1 / 2 →
      ∃ K : ℝ, ∀ s t : I, |p.2 s - p.2 t| ≤ K * pathLoopDist a p.1 s t ^ b := by
  classical
  obtain ⟨κ, _hκ_markov, hL_eq, hκ_ae⟩ := hL
  have hQ_good : ∀ᵐ f ∂Q,
      NoNegJump f ∧
      (∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧ OscCover f ((2 : ℝ)⁻¹ ^ k) m) ∧
      (IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (κ f) ∧
        (∀ t, ∫ z, z t ∂κ f = 0) ∧
        ∀ s t, ∫ z, z s * z t ∂κ f = labelCovariance a f s t) := by
    filter_upwards [hjump, hcov, hκ_ae] with f hf hc hκf
    exact ⟨hf, hc, hκf⟩
  have h_ae_ae : ∀ᵐ f ∂Q, ∀ᵐ z ∂κ f, holderMeasProp a (f, z) := by
    filter_upwards [hQ_good] with f hf
    rcases hf with ⟨hfno, hc, hκf⟩
    obtain ⟨A, hA⟩ := hc
    obtain ⟨hGP, hmean, hcovf⟩ := hκf
    obtain ⟨m, N, hAm, hNcard, hNcover⟩ := exists_nets ha hfno hA
    let near : ℕ → I → I := fun k s => Classical.choose (hNcover k s)
    have hnear_mem : ∀ k s, near k s ∈ N k := by
      intro k s
      exact (Classical.choose_spec (hNcover k s)).1
    have hnear_dist : ∀ k s, pathLoopDist a f s (near k s) ≤ 4 * max 1 a * (2 : ℝ)⁻¹ ^ k := by
      intro k s
      exact (Classical.choose_spec (hNcover k s)).2
    have hholder := ae_holder_all_b_of_nets ha hfno hAm hNcard hnear_mem hnear_dist
      hGP hmean hcovf
    filter_upwards [hholder] with z hz
    intro n
    obtain ⟨K, hK⟩ := hz (holderB n) (holderB_pos n) (holderB_lt_half n)
    obtain ⟨K', hK'⟩ := exists_nat_ge (max K 0)
    refine ⟨K', ?_⟩
    intro i j
    have hle := hK (denseTime i) (denseTime j)
    have hKle : K ≤ (K' : ℝ) := (le_max_left K 0).trans hK'
    have hpow_nonneg : 0 ≤ pathLoopDist a f (denseTime i) (denseTime j) ^ (holderB n) :=
      Real.rpow_nonneg (pathLoopDist_nonneg_of_noNegJump ha hfno _ _) _
    have hstep : |z (denseTime i) - z (denseTime j)| ≤
        (K' : ℝ) * pathLoopDist a f (denseTime i) (denseTime j) ^ (holderB n) :=
      hle.trans (mul_le_mul_of_nonneg_right hKle hpow_nonneg)
    rw [pathLoopDistMeas_eq a (s := denseTime i) (t := denseTime j) hfno]
    exact hstep
  have h_meas_ae : ∀ᵐ p ∂(Q ⊗ₘ κ), holderMeasProp a p :=
    Measure.ae_compProd_of_ae_ae (holderMeasProp_measurable a) h_ae_ae
  have hL_meas : ∀ᵐ p ∂L, holderMeasProp a p := by
    rwa [hL_eq]
  have hL_noNeg : ∀ᵐ p ∂L, NoNegJump p.1 := by
    have h := Measure.ae_compProd_of_ae_fst κ measurableSet_noNegJump hjump
    rwa [hL_eq]
  filter_upwards [hL_meas, hL_noNeg] with p hp_meas hp_noNeg
  have hp_dense : ∀ n : ℕ, ∃ K : ℕ, ∀ i j : ℕ,
      |p.2 (denseTime i) - p.2 (denseTime j)| ≤
        (K : ℝ) * pathLoopDist a p.1 (denseTime i) (denseTime j) ^ (holderB n) := by
    intro n
    obtain ⟨K, hK⟩ := hp_meas n
    refine ⟨K, fun i j => ?_⟩
    have h := hK i j
    rwa [pathLoopDistMeas_eq a (s := denseTime i) (t := denseTime j) hp_noNeg] at h
  intro b hb0 hb1
  obtain ⟨n, hbn_gt⟩ := exists_holderB_gt hb1
  obtain ⟨Kn, hKn⟩ := hp_dense n
  have hKn_all : ∀ s t : I, |p.2 s - p.2 t| ≤
      (Kn : ℝ) * pathLoopDist a p.1 s t ^ (holderB n) :=
    holder_all_of_dense_seq ha hp_noNeg (holderB_pos n) hKn
  obtain ⟨M, _hM1, hM⟩ := pathLoopDist_bdd ha hp_noNeg
  let Kpos : ℝ := max (Kn : ℝ) 0
  refine ⟨Kpos * M ^ (holderB n - b), ?_⟩
  intro s t
  have hρ_nonneg : 0 ≤ pathLoopDist a p.1 s t := pathLoopDist_nonneg_of_noNegJump ha hp_noNeg s t
  have hpow := rpow_le_of_le_rpow_le_mul hρ_nonneg (hM s t) hb0 hbn_gt
  have hKn_le : (Kn : ℝ) ≤ Kpos := le_max_left _ _
  have hKpos_nonneg : 0 ≤ Kpos := le_max_right _ _
  calc
    |p.2 s - p.2 t| ≤ (Kn : ℝ) * pathLoopDist a p.1 s t ^ (holderB n) := hKn_all s t
    _ ≤ Kpos * pathLoopDist a p.1 s t ^ (holderB n) :=
        mul_le_mul_of_nonneg_right hKn_le (Real.rpow_nonneg hρ_nonneg _)
    _ ≤ Kpos * (M ^ (holderB n - b) * pathLoopDist a p.1 s t ^ b) :=
        mul_le_mul_of_nonneg_left hpow hKpos_nonneg
    _ = Kpos * M ^ (holderB n - b) * pathLoopDist a p.1 s t ^ b := by ring

end LevyMaps
