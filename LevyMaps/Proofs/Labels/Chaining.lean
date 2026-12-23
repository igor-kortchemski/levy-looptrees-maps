module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Order.Lattice
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Chaining for Gaussian processes

A Gaussian process whose increments have variance at most a pseudo-distance with polynomial covering
numbers has a uniform modulus of continuity, with constants depending only on the covering numbers.
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u v


private lemma rpow_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ ω, f ω ∂P) ^ r ≤ (P Set.univ) ^ (r - 1) * ∫⁻ ω, (f ω) ^ r ∂P := by
  calc
    (∫⁻ ω, f ω ∂P) ^ r
      = (eLpNorm' f 1 P) ^ r := by simp [eLpNorm']
    _ ≤ (P Set.univ) ^ (r - 1) * ∫⁻ ω, (f ω) ^ r ∂P := by
      grw [mul_comm, eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (by simp) hr
        hf.aestronglyMeasurable, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
        eLpNorm', one_div, ENNReal.rpow_inv_rpow (by linarith)]
      field_simp
      simp

private lemma measurable_finset_sup {ι Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω => s.sup fun i => f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfun : (fun ω => (insert a s).sup fun i => f i ω) =
          fun ω => f a ω ⊔ s.sup (fun i => f i ω) := by
        funext ω
        rw [Finset.sup_insert]
      rw [hfun]
      exact (hf a (by simp)).sup (ih (fun i hi => hf i (by simp [hi])))

private lemma lintegral_finset_sup_rpow_le {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Finset ι) {f : ι → Ω → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ ω, s.sup (fun i => f i ω) ∂P ≤
      (∑ i ∈ s, ∫⁻ ω, (f i ω) ^ (24 : ℝ) ∂P) ^ (1 / 24 : ℝ) := by
  have hF : Measurable (fun ω => s.sup fun i => f i ω) := measurable_finset_sup s hf
  have hpow : ∀ ω, (s.sup fun i => f i ω) ^ (24 : ℝ) ≤
      ∑ i ∈ s, (f i ω) ^ (24 : ℝ) := by
    intro ω
    set Ssum : ℝ≥0∞ := ∑ i ∈ s, (f i ω) ^ (24 : ℝ)
    have hsup_le : s.sup (fun i => f i ω) ≤ Ssum ^ (1 / 24 : ℝ) := by
      refine Finset.sup_le fun i hi => ?_
      have hterm : (f i ω) ^ (24 : ℝ) ≤ Ssum := by
        exact Finset.single_le_sum (s := s) (f := fun j => (f j ω) ^ (24 : ℝ))
          (fun j _ => by positivity) hi
      have hroot := ENNReal.rpow_le_rpow hterm (by norm_num : (0 : ℝ) ≤ 1 / 24)
      rw [one_div, ENNReal.rpow_rpow_inv (by norm_num : (24 : ℝ) ≠ 0)] at hroot
      simpa [one_div] using hroot
    have hraise := ENNReal.rpow_le_rpow hsup_le (by norm_num : (0 : ℝ) ≤ 24)
    rw [one_div, ENNReal.rpow_inv_rpow (by norm_num : (24 : ℝ) ≠ 0)] at hraise
    simpa [one_div] using hraise
  have h24 : (∫⁻ ω, s.sup (fun i => f i ω) ∂P) ^ (24 : ℝ) ≤
      ∫⁻ ω, (s.sup fun i => f i ω) ^ (24 : ℝ) ∂P := by
    have h := rpow_lintegral_le P hF.aemeasurable (by norm_num : (1 : ℝ) ≤ 24)
    simpa [measure_univ] using h
  have hsum : ∫⁻ ω, (s.sup fun i => f i ω) ^ (24 : ℝ) ∂P ≤
      ∑ i ∈ s, ∫⁻ ω, (f i ω) ^ (24 : ℝ) ∂P := by
    calc
      ∫⁻ ω, (s.sup fun i => f i ω) ^ (24 : ℝ) ∂P
        ≤ ∫⁻ ω, ∑ i ∈ s, (f i ω) ^ (24 : ℝ) ∂P :=
          lintegral_mono fun ω => hpow ω
      _ = ∑ i ∈ s, ∫⁻ ω, (f i ω) ^ (24 : ℝ) ∂P :=
          lintegral_finsetSum' s (fun i hi => (hf i hi).aemeasurable.pow_const _)
  calc
    ∫⁻ ω, s.sup (fun i => f i ω) ∂P
      = ((∫⁻ ω, s.sup (fun i => f i ω) ∂P) ^ (24 : ℝ)) ^ (1 / 24 : ℝ) := by
        simpa [one_div] using (ENNReal.pow_rpow_inv_natCast (x := ∫⁻ ω, s.sup fun i => f i ω ∂P)
          (n := 24) (by norm_num)).symm
    _ ≤ (∑ i ∈ s, ∫⁻ ω, (f i ω) ^ (24 : ℝ) ∂P) ^ (1 / 24 : ℝ) :=
      ENNReal.rpow_le_rpow (h24.trans hsum) (by norm_num)

private noncomputable def chainingMomentConst : ℝ :=
  (Nat.factorial 24 : ℝ) * 2 * Real.exp (1 / 2)

private lemma lintegral_abs_rpow_24_gaussianReal_le (w : ℝ≥0) :
    ∫⁻ x, (ENNReal.ofReal |x|) ^ (24 : ℝ) ∂gaussianReal 0 w ≤
      ENNReal.ofReal (chainingMomentConst * (w : ℝ) ^ 12) := by
  by_cases hw : w = 0
  · subst w
    simp [gaussianReal_zero_var]
  · have hwR : (0 : ℝ) < (w : ℝ) := by
      exact_mod_cast (pos_iff_ne_zero.mpr hw)
    let s : ℝ := Real.sqrt (w : ℝ)
    have hs : 0 < s := Real.sqrt_pos.mpr hwR
    have hs_sq : s ^ 2 = (w : ℝ) := Real.sq_sqrt hwR.le
    let t : ℝ := 1 / s
    have hpoint : ∀ x : ℝ, |x| ^ 24 ≤
        (Nat.factorial 24 : ℝ) * s ^ 24 * Real.exp (|x| / s) := by
      intro x
      have hx : 0 ≤ |x| / s := div_nonneg (abs_nonneg x) hs.le
      have hfac : (0 : ℝ) < Nat.factorial 24 := by positivity
      have h1 : (|x| / s) ^ 24 / (Nat.factorial 24 : ℝ) ≤ Real.exp (|x| / s) :=
        Real.pow_div_factorial_le_exp (|x| / s) hx 24
      have h2 : (|x| / s) ^ 24 ≤ (Nat.factorial 24 : ℝ) * Real.exp (|x| / s) := by
        simpa [mul_comm] using (div_le_iff₀ hfac).mp h1
      calc
        |x| ^ 24 = s ^ 24 * (|x| / s) ^ 24 := by
          field_simp [hs.ne']
        _ ≤ s ^ 24 * ((Nat.factorial 24 : ℝ) * Real.exp (|x| / s)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hs.le 24)
        _ = (Nat.factorial 24 : ℝ) * s ^ 24 * Real.exp (|x| / s) := by ring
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
      refine hsum_int.mono' (Real.continuous_exp.comp (continuous_abs.div_const s)).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hexp_le x
    have hdom : Integrable (fun x : ℝ =>
        (Nat.factorial 24 : ℝ) * s ^ 24 * Real.exp (|x| / s)) (gaussianReal 0 w) :=
      hint_abs.const_mul _
    have hint_pow : Integrable (fun x : ℝ => |x| ^ 24) (gaussianReal 0 w) := by
      refine hdom.mono' (by fun_prop) ?_
      exact Filter.Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg x) 24)] using hpoint x
    have hint_bound : ∫ x : ℝ, |x| ^ 24 ∂gaussianReal 0 w ≤
        (Nat.factorial 24 : ℝ) * s ^ 24 *
          ∫ x : ℝ, Real.exp (|x| / s) ∂gaussianReal 0 w := by
      calc
        ∫ x : ℝ, |x| ^ 24 ∂gaussianReal 0 w
          ≤ ∫ x : ℝ, (Nat.factorial 24 : ℝ) * s ^ 24 * Real.exp (|x| / s)
              ∂gaussianReal 0 w :=
            integral_mono hint_pow hdom (fun x => hpoint x)
        _ = (Nat.factorial 24 : ℝ) * s ^ 24 *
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
    have hint_bound2 : ∫ x : ℝ, |x| ^ 24 ∂gaussianReal 0 w ≤
        chainingMomentConst * (w : ℝ) ^ 12 := by
      calc
        ∫ x : ℝ, |x| ^ 24 ∂gaussianReal 0 w
          ≤ (Nat.factorial 24 : ℝ) * s ^ 24 *
              ∫ x : ℝ, Real.exp (|x| / s) ∂gaussianReal 0 w := hint_bound
        _ ≤ (Nat.factorial 24 : ℝ) * s ^ 24 * (2 * Real.exp (1 / 2)) :=
          mul_le_mul_of_nonneg_left hexp_int_le (by positivity)
        _ = chainingMomentConst * (w : ℝ) ^ 12 := by
          unfold chainingMomentConst
          have hspow : s ^ 24 = (w : ℝ) ^ 12 := by
            calc
              s ^ 24 = (s ^ 2) ^ 12 := by
                rw [← pow_mul]
              _ = (w : ℝ) ^ 12 := by rw [hs_sq]
          rw [hspow]
          ring
    have hlin_eq : ENNReal.ofReal (∫ x : ℝ, |x| ^ 24 ∂gaussianReal 0 w) =
        ∫⁻ x, ENNReal.ofReal (|x| ^ 24) ∂gaussianReal 0 w :=
      ofReal_integral_eq_lintegral_ofReal hint_pow
        (Filter.Eventually.of_forall fun x => pow_nonneg (abs_nonneg x) 24)
    have hrewrite : ∫⁻ x, (ENNReal.ofReal |x|) ^ (24 : ℝ) ∂gaussianReal 0 w =
        ∫⁻ x, ENNReal.ofReal (|x| ^ 24) ∂gaussianReal 0 w := by
      congr with x
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) (by norm_num : (0 : ℝ) ≤ 24)]
      congr 1
      simp
    calc
      ∫⁻ x, (ENNReal.ofReal |x|) ^ (24 : ℝ) ∂gaussianReal 0 w
        = ENNReal.ofReal (∫ x : ℝ, |x| ^ 24 ∂gaussianReal 0 w) := by
          rw [hrewrite, hlin_eq]
      _ ≤ ENNReal.ofReal (chainingMomentConst * (w : ℝ) ^ 12) :=
        ENNReal.ofReal_le_ofReal hint_bound2

private lemma lintegral_abs_sq_gaussianReal_map_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (w : ℝ≥0)
    (hmap : P.map X = gaussianReal 0 w) :
    ∫⁻ ω, (ENNReal.ofReal |X ω|) ^ (2 : ℕ) ∂P ≤ ENNReal.ofReal (w : ℝ) := by
  have hsq : ∀ ω, (ENNReal.ofReal |X ω|) ^ (2 : ℕ) = ENNReal.ofReal ((X ω) ^ 2) := by
    intro ω
    rw [← ENNReal.ofReal_pow (abs_nonneg (X ω)), sq_abs]
  have hint : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 w) := by
    have hmem : MemLp id (2 : ℝ≥0∞) (gaussianReal 0 w) := by
      simpa using (memLp_id_gaussianReal (μ := 0) (v := w) (2 : ℝ≥0))
    simpa using hmem.integrable_sq
  have hint_eq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 w = (w : ℝ) := by
    have hv := variance_eq_integral (μ := gaussianReal 0 w) (X := id) measurable_id'.aemeasurable
    have hmean : ∫ x : ℝ, id x ∂gaussianReal 0 w = 0 := by
      simp
    rw [variance_id_gaussianReal, hmean] at hv
    simpa using hv.symm
  refine le_of_eq ?_
  calc
    ∫⁻ ω, (ENNReal.ofReal |X ω|) ^ (2 : ℕ) ∂P
      = ∫⁻ ω, ENNReal.ofReal ((X ω) ^ 2) ∂P := by
        congr with ω
        exact hsq ω
    _ = ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(P.map X) :=
      (lintegral_map (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)) hX).symm
    _ = ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂gaussianReal 0 w := by rw [hmap]
    _ = ENNReal.ofReal (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 w) :=
      (ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun x => sq_nonneg x)).symm
    _ = ENNReal.ofReal (w : ℝ) := by rw [hint_eq]



private lemma root24_bound (N M V v : ℝ) (j : ℕ) (hN0 : 0 ≤ N) (hM0 : 0 ≤ M) (_hV0 : 0 ≤ V)
    (hv0 : 0 ≤ v) (hN : N ≤ M * (2 : ℝ) ^ ((6 : ℝ) * (j : ℝ)))
    (hv : v ≤ V * (2 : ℝ) ^ (-(j : ℝ))) :
    (N * chainingMomentConst * v ^ 12) ^ (1 / 24 : ℝ) ≤
      (chainingMomentConst * M * V ^ 12) ^ (1 / 24 : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 4) := by
  have hC : 0 ≤ chainingMomentConst := by
    unfold chainingMomentConst
    positivity
  have hpow2_12 : ((2 : ℝ) ^ (-(j : ℝ))) ^ 12 = (2 : ℝ) ^ (-(12 : ℝ) * (j : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hpow2_24 : ((2 : ℝ) ^ (-(j : ℝ) / 4)) ^ 24 = (2 : ℝ) ^ (-(6 : ℝ) * (j : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hv12 : v ^ 12 ≤ V ^ 12 * (2 : ℝ) ^ (-(12 : ℝ) * (j : ℝ)) := by
    calc
      v ^ 12 ≤ (V * (2 : ℝ) ^ (-(j : ℝ))) ^ 12 := pow_le_pow_left₀ hv0 hv 12
      _ = V ^ 12 * ((2 : ℝ) ^ (-(j : ℝ))) ^ 12 := mul_pow _ _ _
      _ = V ^ 12 * (2 : ℝ) ^ (-(12 : ℝ) * (j : ℝ)) := by rw [hpow2_12]
  have hprod : N * chainingMomentConst * v ^ 12 ≤
      (chainingMomentConst * M * V ^ 12) * (2 : ℝ) ^ (-(6 : ℝ) * (j : ℝ)) := by
    calc
      N * chainingMomentConst * v ^ 12
        ≤ (M * (2 : ℝ) ^ ((6 : ℝ) * (j : ℝ))) * chainingMomentConst *
            (V ^ 12 * (2 : ℝ) ^ (-(12 : ℝ) * (j : ℝ))) := by
          gcongr
      _ = (chainingMomentConst * M * V ^ 12) *
            ((2 : ℝ) ^ ((6 : ℝ) * (j : ℝ)) * (2 : ℝ) ^ (-(12 : ℝ) * (j : ℝ))) := by ring
      _ = (chainingMomentConst * M * V ^ 12) * (2 : ℝ) ^ (-(6 : ℝ) * (j : ℝ)) := by
          congr 1
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
  let L : ℝ := N * chainingMomentConst * v ^ 12
  let R : ℝ := chainingMomentConst * M * V ^ 12
  let e : ℝ := (2 : ℝ) ^ (-(j : ℝ) / 4)
  have hL0 : 0 ≤ L := by
    dsimp [L]
    positivity
  have hR0 : 0 ≤ R := by
    dsimp [R]
    positivity
  have he0 : 0 ≤ e := by
    dsimp [e]
    positivity
  have hRHS24 : (R ^ ((24 : ℝ)⁻¹) * e) ^ 24 = R * (2 : ℝ) ^ (-(6 : ℝ) * (j : ℝ)) := by
    rw [mul_pow, hpow2_24]
    have hRroot : (R ^ ((24 : ℝ)⁻¹)) ^ 24 = R := by
      simpa using Real.rpow_inv_natCast_pow hR0 (n := 24) (by norm_num)
    rw [hRroot]
  have hRHS0 : 0 ≤ R ^ ((24 : ℝ)⁻¹) * e := by positivity
  have hL_le : L ≤ (R ^ ((24 : ℝ)⁻¹) * e) ^ 24 := by
    simpa [L, R, e, hRHS24] using hprod
  have hstep := Real.rpow_le_rpow hL0 hL_le (by norm_num : (0 : ℝ) ≤ (24 : ℝ)⁻¹)
  have hrootR : ((R ^ ((24 : ℝ)⁻¹) * e) ^ 24) ^ ((24 : ℝ)⁻¹) =
      R ^ ((24 : ℝ)⁻¹) * e := by
    simpa using Real.pow_rpow_inv_natCast hRHS0 (n := 24) (by norm_num)
  simpa [L, R, e, hrootR, one_div] using hstep

private lemma ae_tendsto_zero_of_gaussian_map {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (w : ℕ → ℝ≥0)
    (hX : ∀ j, Measurable (X j))
    (hmap : ∀ j, P.map (X j) = gaussianReal 0 (w j))
    (hw : Summable (fun j => (w j : ℝ))) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun j => X j ω) Filter.atTop (nhds 0) := by
  have hsq : ∀ j : ℕ,
      ∫⁻ ω, (ENNReal.ofReal |X j ω|) ^ (2 : ℕ) ∂P ≤ ENNReal.ofReal (w j : ℝ) :=
    fun j => lintegral_abs_sq_gaussianReal_map_le P (hX j) (w j) (hmap j)
  have hbound (m : ℕ) :
      (∑' j : ℕ, P {ω | ENNReal.ofReal ((1 / ((m : ℝ) + 1)) ^ 2) ≤
          (ENNReal.ofReal |X j ω|) ^ (2 : ℕ)}) ≠ ∞ := by
    have hmeasF (j : ℕ) : AEMeasurable
        (fun ω => (ENNReal.ofReal |X j ω|) ^ (2 : ℕ)) P :=
      ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hX j))).pow_const 2).aemeasurable
    have hdiv (j : ℕ) :
        ENNReal.ofReal (w j : ℝ) / ENNReal.ofReal ((1 / ((m : ℝ) + 1)) ^ 2) =
          ENNReal.ofReal (w j : ℝ) *
            ENNReal.ofReal ((((m : ℝ) + 1)) ^ 2) := by
      rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (1 / ((m : ℝ) + 1)) ^ 2)]
      congr 1
      congr 1
      field_simp
    have hle : ∀ j : ℕ,
        P {ω | ENNReal.ofReal ((1 / ((m : ℝ) + 1)) ^ 2) ≤
            (ENNReal.ofReal |X j ω|) ^ (2 : ℕ)} ≤
          ENNReal.ofReal (w j : ℝ) *
            ENNReal.ofReal ((((m : ℝ) + 1)) ^ 2) := by
      intro j
      calc
        P {ω | ENNReal.ofReal ((1 / ((m : ℝ) + 1)) ^ 2) ≤
            (ENNReal.ofReal |X j ω|) ^ (2 : ℕ)}
          ≤ (∫⁻ ω, (ENNReal.ofReal |X j ω|) ^ (2 : ℕ) ∂P) /
              ENNReal.ofReal ((1 / ((m : ℝ) + 1)) ^ 2) :=
            meas_ge_le_lintegral_div (hmeasF j) (by positivity) ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (w j : ℝ) /
              ENNReal.ofReal ((1 / ((m : ℝ) + 1)) ^ 2) :=
            ENNReal.div_le_div_right (hsq j) _
        _ = ENNReal.ofReal (w j : ℝ) *
              ENNReal.ofReal ((((m : ℝ) + 1)) ^ 2) := hdiv j
    have htsum_le :
        (∑' j : ℕ, P {ω | ENNReal.ofReal ((1 / ((m : ℝ) + 1)) ^ 2) ≤
            (ENNReal.ofReal |X j ω|) ^ (2 : ℕ)}) ≤
          ∑' j : ℕ, ENNReal.ofReal (w j : ℝ) *
            ENNReal.ofReal ((((m : ℝ) + 1)) ^ 2) :=
      ENNReal.tsum_le_tsum hle
    have htsum_eq :
        (∑' j : ℕ, ENNReal.ofReal (w j : ℝ) *
            ENNReal.ofReal ((((m : ℝ) + 1)) ^ 2)) =
          ENNReal.ofReal ((((m : ℝ) + 1)) ^ 2) *
            ∑' j : ℕ, ENNReal.ofReal (w j : ℝ) := by
      rw [ENNReal.tsum_mul_right, mul_comm]
    have hfinite : ENNReal.ofReal ((((m : ℝ) + 1)) ^ 2) *
        ∑' j : ℕ, ENNReal.ofReal (w j : ℝ) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw.tsum_ofReal_ne_top
    exact ne_top_of_le_ne_top hfinite (htsum_le.trans_eq htsum_eq)
  have hBC (m : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ j in Filter.atTop,
      ENNReal.ofReal |X j ω| < ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    filter_upwards [ae_eventually_notMem (hbound m)] with ω hω
    filter_upwards [hω] with j hj
    have hnot : ¬ ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ ENNReal.ofReal |X j ω| := by
      intro hle
      apply hj
      have hmem : ENNReal.ofReal ((1 / ((m : ℝ) + 1)) ^ 2) ≤
          (ENNReal.ofReal |X j ω|) ^ (2 : ℕ) := by
        rw [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1))]
        exact ENNReal.pow_le_pow_left hle
      exact hmem
    exact lt_of_not_ge hnot
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ j in Filter.atTop,
      ENNReal.ofReal |X j ω| < ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
    rw [eventually_countable_forall]
    exact hBC
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω m)
  refine ⟨N, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hj' : |X j ω| < 1 / ((m : ℝ) + 1) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))).mp
      (hN j hj)
  exact hj'.trans hm

private lemma lintegral_finset_sup_increment_le {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Finset ι) (X : ι → Ω → ℝ) (v : ℝ)
    (_hv : 0 ≤ v) (hmeas : ∀ i ∈ s, Measurable (X i))
    (hvar : ∀ i ∈ s, ∃ w : ℝ≥0, (w : ℝ) ≤ v ∧ P.map (X i) = gaussianReal 0 w) :
    ∫⁻ ω, s.sup (fun i => ENNReal.ofReal |X i ω|) ∂P ≤
      ENNReal.ofReal (((s.card : ℝ) * chainingMomentConst * v ^ 12) ^ (1 / 24 : ℝ)) := by
  have hC : 0 ≤ chainingMomentConst := by
    unfold chainingMomentConst
    positivity
  have hfmeas : ∀ i ∈ s, Measurable (fun ω => ENNReal.ofReal |X i ω|) := by
    intro i hi
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hmeas i hi))
  have hterm_le : ∀ i ∈ s,
      ∫⁻ ω, (ENNReal.ofReal |X i ω|) ^ (24 : ℝ) ∂P ≤
        ENNReal.ofReal (chainingMomentConst * v ^ 12) := by
    intro i hi
    obtain ⟨w, hwv, hmap⟩ := hvar i hi
    have hf24meas : Measurable (fun x : ℝ => (ENNReal.ofReal |x|) ^ (24 : ℝ)) :=
      (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp continuous_abs)).measurable
    have hpow : (w : ℝ) ^ 12 ≤ v ^ 12 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (w : ℝ)) hwv 12
    have hmul : chainingMomentConst * (w : ℝ) ^ 12 ≤ chainingMomentConst * v ^ 12 :=
      mul_le_mul_of_nonneg_left hpow hC
    calc
      ∫⁻ ω, (ENNReal.ofReal |X i ω|) ^ (24 : ℝ) ∂P
        = ∫⁻ x : ℝ, (ENNReal.ofReal |x|) ^ (24 : ℝ) ∂(P.map (X i)) :=
          (lintegral_map hf24meas (hmeas i hi)).symm
      _ = ∫⁻ x : ℝ, (ENNReal.ofReal |x|) ^ (24 : ℝ) ∂gaussianReal 0 w := by rw [hmap]
      _ ≤ ENNReal.ofReal (chainingMomentConst * (w : ℝ) ^ 12) :=
        lintegral_abs_rpow_24_gaussianReal_le w
      _ ≤ ENNReal.ofReal (chainingMomentConst * v ^ 12) :=
        ENNReal.ofReal_le_ofReal hmul
  have hsup := lintegral_finset_sup_rpow_le P s hfmeas
  refine hsup.trans ?_
  have hsum_le : (∑ i ∈ s, ∫⁻ ω, (ENNReal.ofReal |X i ω|) ^ (24 : ℝ) ∂P) ≤
      ∑ i ∈ s, ENNReal.ofReal (chainingMomentConst * v ^ 12) :=
    Finset.sum_le_sum fun i hi => hterm_le i hi
  have hsum_eq : (∑ i ∈ s, ENNReal.ofReal (chainingMomentConst * v ^ 12)) =
      ENNReal.ofReal ((s.card : ℝ) * chainingMomentConst * v ^ 12) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (s.card : ℝ))]
    congr 1
    ring
  have hsum_le' : (∑ i ∈ s, ∫⁻ ω, (ENNReal.ofReal |X i ω|) ^ (24 : ℝ) ∂P) ≤
      ENNReal.ofReal ((s.card : ℝ) * chainingMomentConst * v ^ 12) := by
    simpa [hsum_eq] using hsum_le
  calc
    (∑ i ∈ s, ∫⁻ ω, (ENNReal.ofReal |X i ω|) ^ (24 : ℝ) ∂P) ^ (1 / 24 : ℝ)
      ≤ (ENNReal.ofReal ((s.card : ℝ) * chainingMomentConst * v ^ 12)) ^ (1 / 24 : ℝ) :=
        ENNReal.rpow_le_rpow hsum_le' (by norm_num)
    _ = ENNReal.ofReal (((s.card : ℝ) * chainingMomentConst * v ^ 12) ^ (1 / 24 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)


private lemma pow_two_neg_quarter_shift_eq (k n : ℕ) :
    (2 : ℝ) ^ (-(((k + n : ℕ) : ℝ)) / 4) =
      (2 : ℝ) ^ (-(k : ℝ) / 4) * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ n := by
  have hexp : (-(((k + n : ℕ) : ℝ)) / 4) =
      (-(k : ℝ) / 4) + (-(1 : ℝ) / 4) * (n : ℝ) := by
    push_cast
    ring
  calc
    (2 : ℝ) ^ (-(((k + n : ℕ) : ℝ)) / 4)
      = (2 : ℝ) ^ ((-(k : ℝ) / 4) + (-(1 : ℝ) / 4) * (n : ℝ)) := by rw [hexp]
    _ = (2 : ℝ) ^ (-(k : ℝ) / 4) * (2 : ℝ) ^ ((-(1 : ℝ) / 4) * (n : ℝ)) :=
      Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _
    _ = (2 : ℝ) ^ (-(k : ℝ) / 4) * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ n := by
      congr 1
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp

private lemma summable_pow_two_neg_quarter_shift (k : ℕ) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (-(((k + n : ℕ) : ℝ)) / 4)) := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 4) :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hr1 : (2 : ℝ) ^ (-(1 : ℝ) / 4) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have hsum := (summable_geometric_of_lt_one hr0 hr1).mul_left ((2 : ℝ) ^ (-(k : ℝ) / 4))
  refine hsum.congr ?_
  intro n
  exact (pow_two_neg_quarter_shift_eq k n).symm

private lemma tsum_pow_two_neg_quarter_shift (k : ℕ) :
    (∑' n : ℕ, (2 : ℝ) ^ (-(((k + n : ℕ) : ℝ)) / 4)) =
      (2 : ℝ) ^ (-(k : ℝ) / 4) * (1 - (2 : ℝ) ^ (-(1 : ℝ) / 4))⁻¹ := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 4) :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hr1 : (2 : ℝ) ^ (-(1 : ℝ) / 4) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by norm_num)
  simp_rw [pow_two_neg_quarter_shift_eq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

/-- Let `ρ` be a pseudo-distance on a countable set covered, for every `k`, by at most `A 8^k` sets of
diameter at most `B 2^{-k}`. If the increments of `Z` are centred Gaussian with variance at most `ρ`, the
expected supremum of `|Z_s - Z_t|` over `ρ(s,t) ≤ 2^{-k}` is at most `K 2^{-k/4}`, where `K` depends only on
`A` and `B`. -/
theorem exists_lintegral_iSup_increment_le (A B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {S : Type u} [Countable S] (ρ : S → S → ℝ), (∀ s, ρ s s = 0) →
      (∀ s t, ρ s t = ρ t s) → (∀ s t w, ρ s w ≤ ρ s t + ρ t w) →
      (∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧ ∃ c : Fin m → Set S, (⋃ i, c i) = univ ∧
        ∀ i, ∀ s ∈ c i, ∀ t ∈ c i, ρ s t ≤ B * (2 : ℝ)⁻¹ ^ k) →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : S → Ω → ℝ),
        (∀ s, Measurable (Z s)) →
        (∀ s t, ∃ w : ℝ≥0, (w : ℝ) ≤ ρ s t ∧ P.map (fun ω => Z s ω - Z t ω) = gaussianReal 0 w) →
        ∀ k : ℕ, ∫⁻ ω, ⨆ (s : S) (t : S) (_ : ρ s t ≤ (2 : ℝ)⁻¹ ^ k), ENNReal.ofReal |Z s ω - Z t ω| ∂P ≤
          ENNReal.ofReal (K * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
  let A0 : ℝ := max A 1
  let B0 : ℝ := max B 1
  let C1 : ℝ := (chainingMomentConst * A0 ^ 2 * 8 * (2 * B0) ^ 12) ^ (1 / 24 : ℝ)
  let C2 : ℝ := (chainingMomentConst * A0 ^ 2 * (3 * B0) ^ 12) ^ (1 / 24 : ℝ)
  let r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 4)
  let K : ℝ := C2 + 2 * C1 / (1 - r)
  have hA0pos : 0 < A0 := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have hB0pos : 0 < B0 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hr0 : 0 ≤ r := le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
  have hr1 : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have hCpos : 0 < chainingMomentConst := by
    unfold chainingMomentConst
    positivity
  have hC1pos : 0 < C1 := by
    dsimp [C1]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hC2pos : 0 < C2 := by
    dsimp [C2]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hKpos : 0 < K := by
    dsimp [K]
    exact add_pos hC2pos (div_pos (by positivity) (by linarith))
  refine ⟨K, hKpos, ?_⟩
  intro S _ ρ hρ0 hρsym hρtri hcov Ω _ P _ Z hZ hlaw k
  rcases isEmpty_or_nonempty S with hEmpty | hS
  · have hsup_zero : ∀ ω : Ω,
        (⨆ (s : S) (t : S) (_ : ρ s t ≤ (2 : ℝ)⁻¹ ^ k),
          ENNReal.ofReal |Z s ω - Z t ω|) = 0 := by
      intro ω
      refine iSup_eq_bot.mpr ?_
      intro s
      exact (hEmpty.false s).elim
    have hzero : (∫⁻ ω, ⨆ (s : S) (t : S) (_ : ρ s t ≤ (2 : ℝ)⁻¹ ^ k),
        ENNReal.ofReal |Z s ω - Z t ω| ∂P) = 0 := by
      have hfun : (fun ω : Ω => ⨆ (s : S) (t : S) (_ : ρ s t ≤ (2 : ℝ)⁻¹ ^ k),
          ENNReal.ofReal |Z s ω - Z t ω|) = fun _ => 0 := funext hsup_zero
      rw [hfun]
      simp
    rw [hzero]
    exact zero_le
  classical
  let s0 : S := hS.some
  obtain ⟨m0, hm0, c0, hc0univ, hc0diam⟩ := hcov 0
  have hs00 : s0 ∈ (⋃ i : Fin m0, c0 i) := by simp [hc0univ]
  obtain ⟨i0, hi0⟩ := Set.mem_iUnion.mp hs00
  have hm0pos : 0 < m0 := lt_of_le_of_lt (Nat.zero_le _) i0.isLt
  have hApos : 0 < A := by
    have hm0real : (0 : ℝ) < (m0 : ℝ) := by exact_mod_cast hm0pos
    have hm0le : (m0 : ℝ) ≤ A := by simpa using hm0
    exact lt_of_lt_of_le hm0real hm0le
  have hBnonneg : 0 ≤ B := by
    have h := hc0diam i0 s0 hi0 s0 hi0
    simpa [hρ0 s0] using h
  have hAle : A ≤ A0 := le_max_left A 1
  have hBle : B ≤ B0 := le_max_left B 1
  have hB0one : 1 ≤ B0 := le_max_right B 1
  have hA0nonneg : 0 ≤ A0 := hA0pos.le
  have hB0nonneg : 0 ≤ B0 := hB0pos.le
  let m : ℕ → ℕ := fun j => (hcov j).choose
  have hm_bound : ∀ j, (m j : ℝ) ≤ A * 8 ^ j := fun j => (hcov j).choose_spec.1
  let c : ∀ j, Fin (m j) → Set S := fun j => (hcov j).choose_spec.2.choose
  have hc_cover : ∀ j, (⋃ i, c j i) = univ := fun j => (hcov j).choose_spec.2.choose_spec.1
  have hc_diam : ∀ j i s t, s ∈ c j i → t ∈ c j i → ρ s t ≤ B * (2 : ℝ)⁻¹ ^ j :=
    fun j i s t hs ht => (hcov j).choose_spec.2.choose_spec.2 i s hs t ht
  let rep : ∀ j, Fin (m j) → S := fun j i =>
    if h : (c j i).Nonempty then h.choose else s0
  have hrep_mem : ∀ j i s, s ∈ c j i → rep j i ∈ c j i := by
    intro j i s hs
    have hne : (c j i).Nonempty := ⟨s, hs⟩
    change (if h : (c j i).Nonempty then h.choose else s0) ∈ c j i
    rw [dite_eq_left hne]
    exact hne.choose_spec
  let idx : ∀ j, S → Fin (m j) := fun j s =>
    Classical.choose (Set.mem_iUnion.mp (by
      rw [hc_cover j]
      exact mem_univ s))
  have hidx_mem : ∀ j s, s ∈ c j (idx j s) := by
    intro j s
    have hmem : s ∈ (⋃ i : Fin (m j), c j i) := by
      rw [hc_cover j]
      exact mem_univ s
    exact Classical.choose_spec (Set.mem_iUnion.mp hmem)
  let pi : ∀ j, S → S := fun j s => rep j (idx j s)
  have hpi_mem : ∀ j s, pi j s ∈ c j (idx j s) :=
    fun j s => hrep_mem j (idx j s) s (hidx_mem j s)
  have hpi_dist : ∀ j s, ρ s (pi j s) ≤ B * (2 : ℝ)⁻¹ ^ j :=
    fun j s => hc_diam j (idx j s) s (pi j s) (hidx_mem j s) (hpi_mem j s)
  let linkPairs : ∀ j : ℕ, Finset (Fin (m j) × Fin (m (j + 1))) := fun j =>
    Finset.univ.filter (fun p => ρ (rep j p.1) (rep (j + 1) p.2) ≤ 2 * B * (2 : ℝ)⁻¹ ^ j)
  let levelPairs : ∀ j : ℕ, Finset (Fin (m j) × Fin (m j)) := fun j =>
    Finset.univ.filter (fun p => ρ (rep j p.1) (rep j p.2) ≤ (2 * B + 1) * (2 : ℝ)⁻¹ ^ j)
  have hpow_step : ∀ j : ℕ, (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ j := by
    intro j
    exact pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) (Nat.le_succ j)
  have hlink_mem : ∀ j s, (idx j s, idx (j + 1) s) ∈ linkPairs j := by
    intro j s
    simp only [linkPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    calc
      ρ (rep j (idx j s)) (rep (j + 1) (idx (j + 1) s))
        ≤ ρ (rep j (idx j s)) s + ρ s (rep (j + 1) (idx (j + 1) s)) := hρtri _ _ _
      _ ≤ ρ s (pi j s) + ρ s (pi (j + 1) s) := by
        simp [pi, hρsym (rep j (idx j s)) s]
      _ ≤ B * (2 : ℝ)⁻¹ ^ j + B * (2 : ℝ)⁻¹ ^ j := by
        exact add_le_add (hpi_dist j s)
          ((hpi_dist (j + 1) s).trans (mul_le_mul_of_nonneg_left (hpow_step j) hBnonneg))
      _ = 2 * B * (2 : ℝ)⁻¹ ^ j := by ring
  have hlevel_mem : ∀ j s t, ρ s t ≤ (2 : ℝ)⁻¹ ^ j →
      (idx j s, idx j t) ∈ levelPairs j := by
    intro j s t hst
    simp only [levelPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    calc
      ρ (rep j (idx j s)) (rep j (idx j t))
        ≤ ρ (rep j (idx j s)) s + ρ s (rep j (idx j t)) := hρtri _ _ _
      _ ≤ ρ (rep j (idx j s)) s + (ρ s t + ρ t (rep j (idx j t))) := by
        gcongr
        exact hρtri s t _
      _ ≤ B * (2 : ℝ)⁻¹ ^ j + ((2 : ℝ)⁻¹ ^ j + B * (2 : ℝ)⁻¹ ^ j) := by
        rw [hρsym (rep j (idx j s)) s]
        exact add_le_add (hpi_dist j s) (add_le_add hst (hpi_dist j t))
      _ = (2 * B + 1) * (2 : ℝ)⁻¹ ^ j := by ring
  have h64 : ∀ j : ℕ, (64 : ℝ) ^ j = (2 : ℝ) ^ ((6 : ℝ) * (j : ℝ)) := by
    intro j
    have h1 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    calc
      (64 : ℝ) ^ j = ((2 : ℝ) ^ (6 : ℕ)) ^ j := by rw [h1]
      _ = (2 : ℝ) ^ (6 * j : ℕ) := by rw [pow_mul]
      _ = (2 : ℝ) ^ ((6 * j : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((6 : ℝ) * (j : ℝ)) := by
        congr 1
        push_cast
        ring
  have h8sq : ∀ j : ℕ, ((8 : ℝ) ^ j) ^ 2 = (64 : ℝ) ^ j := by
    intro j
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul]
    norm_num
  have hlink_card : ∀ j : ℕ, ((linkPairs j).card : ℝ) ≤
      (A0 ^ 2 * 8) * (2 : ℝ) ^ ((6 : ℝ) * (j : ℝ)) := by
    intro j
    have hcard_nat : (linkPairs j).card ≤ (m j) * (m (j + 1)) := by
      calc
        (linkPairs j).card ≤ Fintype.card (Fin (m j) × Fin (m (j + 1))) :=
          Finset.card_filter_le _ _
        _ = (m j) * (m (j + 1)) := by simp
    have hcardR : ((linkPairs j).card : ℝ) ≤ (m j : ℝ) * (m (j + 1) : ℝ) := by
      exact_mod_cast hcard_nat
    have hprod_le : (m j : ℝ) * (m (j + 1) : ℝ) ≤ (A * 8 ^ j) * (A * 8 ^ (j + 1)) := by
      calc
        (m j : ℝ) * (m (j + 1) : ℝ) ≤ (A * 8 ^ j) * (m (j + 1) : ℝ) :=
          mul_le_mul_of_nonneg_right (hm_bound j) (Nat.cast_nonneg _)
        _ ≤ (A * 8 ^ j) * (A * 8 ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left (hm_bound (j + 1))
            (mul_nonneg hApos.le (pow_nonneg (by norm_num) j))
    have hA8j0 : 0 ≤ A * 8 ^ j := mul_nonneg hApos.le (pow_nonneg (by norm_num) j)
    have hprod_le0 : (A * 8 ^ j) * (A * 8 ^ (j + 1)) ≤ (A * 8 ^ j) * (A0 * 8 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hAle (pow_nonneg (by norm_num) (j + 1))) hA8j0
    have hprod_le1 : (A * 8 ^ j) * (A0 * 8 ^ (j + 1)) ≤ (A0 * 8 ^ j) * (A0 * 8 ^ (j + 1)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAle (pow_nonneg (by norm_num) j))
        (mul_nonneg hA0nonneg (pow_nonneg (by norm_num) (j + 1)))
    have hprod_le2 : (A0 * 8 ^ j) * (A0 * 8 ^ (j + 1)) =
        (A0 ^ 2 * 8) * (64 : ℝ) ^ j := by
      rw [pow_succ]
      calc
        (A0 * 8 ^ j) * (A0 * (8 ^ j * 8)) =
            (A0 ^ 2 * 8) * ((8 : ℝ) ^ j) ^ 2 := by ring
        _ = (A0 ^ 2 * 8) * (64 : ℝ) ^ j := by rw [h8sq]
    calc
      ((linkPairs j).card : ℝ) ≤ (m j : ℝ) * (m (j + 1) : ℝ) := hcardR
      _ ≤ (A0 * 8 ^ j) * (A0 * 8 ^ (j + 1)) := (hprod_le.trans (hprod_le0.trans hprod_le1))
      _ = (A0 ^ 2 * 8) * (64 : ℝ) ^ j := hprod_le2
      _ = (A0 ^ 2 * 8) * (2 : ℝ) ^ ((6 : ℝ) * (j : ℝ)) := by rw [h64]
  have hlevel_card : ∀ j : ℕ, ((levelPairs j).card : ℝ) ≤
      A0 ^ 2 * (2 : ℝ) ^ ((6 : ℝ) * (j : ℝ)) := by
    intro j
    have hcard_nat : (levelPairs j).card ≤ (m j) * (m j) := by
      calc
        (levelPairs j).card ≤ Fintype.card (Fin (m j) × Fin (m j)) :=
          Finset.card_filter_le _ _
        _ = (m j) * (m j) := by simp
    have hcardR : ((levelPairs j).card : ℝ) ≤ (m j : ℝ) * (m j : ℝ) := by
      exact_mod_cast hcard_nat
    have hsq_le : (m j : ℝ) ^ 2 ≤ (A0 * 8 ^ j) ^ 2 := by
      have hbase_le : (m j : ℝ) ≤ A0 * 8 ^ j :=
        (hm_bound j).trans (mul_le_mul_of_nonneg_right hAle (pow_nonneg (by norm_num) j))
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hbase_le 2
    calc
      ((levelPairs j).card : ℝ) ≤ (m j : ℝ) * (m j : ℝ) := hcardR
      _ = (m j : ℝ) ^ 2 := by ring
      _ ≤ (A0 * 8 ^ j) ^ 2 := hsq_le
      _ = A0 ^ 2 * ((8 : ℝ) ^ j) ^ 2 := by rw [mul_pow]
      _ = A0 ^ 2 * (64 : ℝ) ^ j := by rw [h8sq]
      _ = A0 ^ 2 * (2 : ℝ) ^ ((6 : ℝ) * (j : ℝ)) := by rw [h64]
  let linkSup : ℕ → Ω → ℝ≥0∞ := fun j ω =>
    (linkPairs j).sup (fun p =>
      ENNReal.ofReal |Z (rep j p.1) ω - Z (rep (j + 1) p.2) ω|)
  let levelSup : ℕ → Ω → ℝ≥0∞ := fun j ω =>
    (levelPairs j).sup (fun p =>
      ENNReal.ofReal |Z (rep j p.1) ω - Z (rep j p.2) ω|)
  have hlinkMeas : ∀ j, Measurable (linkSup j) := by
    intro j
    exact measurable_finset_sup _ (fun p _ =>
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((hZ (rep j p.1)).sub (hZ (rep (j + 1) p.2)))))
  have hlevelMeas : ∀ j, Measurable (levelSup j) := by
    intro j
    exact measurable_finset_sup _ (fun p _ =>
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((hZ (rep j p.1)).sub (hZ (rep j p.2)))))
  have hlink_int : ∀ j : ℕ, ∫⁻ ω, linkSup j ω ∂P ≤
      ENNReal.ofReal (C1 * (2 : ℝ) ^ (-(j : ℝ) / 4)) := by
    intro j
    have hv0 : 0 ≤ 2 * B0 * (2 : ℝ) ^ (-(j : ℝ)) := by positivity
    have hbase := lintegral_finset_sup_increment_le P (linkPairs j)
      (fun p ω => Z (rep j p.1) ω - Z (rep (j + 1) p.2) ω)
      (2 * B0 * (2 : ℝ) ^ (-(j : ℝ))) hv0
      (fun p _ => (hZ (rep j p.1)).sub (hZ (rep (j + 1) p.2)))
      (fun p hp => by
        obtain ⟨w, hwρ, hmap⟩ := hlaw (rep j p.1) (rep (j + 1) p.2)
        have hp_le : ρ (rep j p.1) (rep (j + 1) p.2) ≤ 2 * B * (2 : ℝ)⁻¹ ^ j :=
          (Finset.mem_filter.mp hp).2
        have hpow_eq : (2 : ℝ)⁻¹ ^ j = (2 : ℝ) ^ (-(j : ℝ)) := by
          symm
          rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]
        refine ⟨w, ?_, hmap⟩
        calc
          (w : ℝ) ≤ ρ (rep j p.1) (rep (j + 1) p.2) := hwρ
          _ ≤ 2 * B * (2 : ℝ)⁻¹ ^ j := hp_le
          _ = 2 * B * (2 : ℝ) ^ (-(j : ℝ)) := by rw [hpow_eq]
          _ ≤ 2 * B0 * (2 : ℝ) ^ (-(j : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith : 2 * B ≤ 2 * B0) (by positivity))
    refine hbase.trans ?_
    have hroot := root24_bound ((linkPairs j).card : ℝ) (A0 ^ 2 * 8) (2 * B0)
      (2 * B0 * (2 : ℝ) ^ (-(j : ℝ))) j (Nat.cast_nonneg _) (by positivity) (by positivity)
      (by positivity) (hlink_card j) le_rfl
    have hC1 : (chainingMomentConst * (A0 ^ 2 * 8) * (2 * B0) ^ 12) ^ ((24 : ℝ)⁻¹) = C1 := by
      dsimp [C1]
      rw [one_div]
      congr 1
      ring
    simpa [hC1] using ENNReal.ofReal_le_ofReal hroot
  have hlevel_int : ∀ j : ℕ, ∫⁻ ω, levelSup j ω ∂P ≤
      ENNReal.ofReal (C2 * (2 : ℝ) ^ (-(j : ℝ) / 4)) := by
    intro j
    have hbase := lintegral_finset_sup_increment_le P (levelPairs j)
      (fun p ω => Z (rep j p.1) ω - Z (rep j p.2) ω)
      (3 * B0 * (2 : ℝ) ^ (-(j : ℝ))) (by positivity)
      (fun p _ => (hZ (rep j p.1)).sub (hZ (rep j p.2)))
      (fun p hp => by
        obtain ⟨w, hwρ, hmap⟩ := hlaw (rep j p.1) (rep j p.2)
        have hp_le : ρ (rep j p.1) (rep j p.2) ≤ (2 * B + 1) * (2 : ℝ)⁻¹ ^ j :=
          (Finset.mem_filter.mp hp).2
        have hpow_eq : (2 : ℝ)⁻¹ ^ j = (2 : ℝ) ^ (-(j : ℝ)) := by
          symm
          rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]
        refine ⟨w, ?_, hmap⟩
        calc
          (w : ℝ) ≤ ρ (rep j p.1) (rep j p.2) := hwρ
          _ ≤ (2 * B + 1) * (2 : ℝ)⁻¹ ^ j := hp_le
          _ = (2 * B + 1) * (2 : ℝ) ^ (-(j : ℝ)) := by rw [hpow_eq]
          _ ≤ 3 * B0 * (2 : ℝ) ^ (-(j : ℝ)) := by
            have hcoef : 2 * B + 1 ≤ 3 * B0 := by nlinarith [hBle, hB0one]
            exact mul_le_mul_of_nonneg_right hcoef (by positivity))
    refine hbase.trans ?_
    have hroot := root24_bound ((levelPairs j).card : ℝ) (A0 ^ 2) (3 * B0)
      (3 * B0 * (2 : ℝ) ^ (-(j : ℝ))) j (Nat.cast_nonneg _) (by positivity) (by positivity)
      (by positivity) (hlevel_card j) le_rfl
    have hC2 : (chainingMomentConst * A0 ^ 2 * (3 * B0) ^ 12) ^ ((24 : ℝ)⁻¹) = C2 := by
      dsimp [C2]
      rw [one_div]
    simpa [hC2] using ENNReal.ofReal_le_ofReal hroot
  have hconv_s : ∀ s : S, ∀ᵐ ω ∂P,
      Filter.Tendsto (fun j => Z (pi j s) ω) Filter.atTop (nhds (Z s ω)) := by
    intro s
    let Y : ℕ → Ω → ℝ := fun j ω => Z (pi j s) ω - Z s ω
    let w : ℕ → ℝ≥0 := fun j => Classical.choose (hlaw (pi j s) s)
    have hw_spec : ∀ j, (w j : ℝ) ≤ ρ (pi j s) s ∧
        P.map (Y j) = gaussianReal 0 (w j) :=
      fun j => Classical.choose_spec (hlaw (pi j s) s)
    have hYmeas : ∀ j, Measurable (Y j) := fun j => (hZ (pi j s)).sub (hZ s)
    have hYmap : ∀ j, P.map (Y j) = gaussianReal 0 (w j) := fun j => (hw_spec j).2
    have hw_sum : Summable (fun j => (w j : ℝ)) := by
      have hgeo : Summable (fun j : ℕ => (2 : ℝ) ^ (-(j : ℝ))) := by
        have hbase : Summable (fun j : ℕ => ((2 : ℝ)⁻¹) ^ j) :=
          summable_geometric_of_lt_one (by positivity) (by norm_num)
        refine hbase.congr ?_
        intro j
        symm
        rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]
      have hbound : ∀ j, (w j : ℝ) ≤ B0 * (2 : ℝ) ^ (-(j : ℝ)) := by
        intro j
        have h1 : (w j : ℝ) ≤ ρ (pi j s) s := (hw_spec j).1
        have h2 : ρ (pi j s) s = ρ s (pi j s) := hρsym _ _
        have h3 : ρ s (pi j s) ≤ B * (2 : ℝ)⁻¹ ^ j := hpi_dist j s
        have hpow_eq : (2 : ℝ)⁻¹ ^ j = (2 : ℝ) ^ (-(j : ℝ)) := by
          symm
          rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]
        calc
          (w j : ℝ) ≤ B * (2 : ℝ)⁻¹ ^ j := h1.trans (h2.trans_le h3)
          _ = B * (2 : ℝ) ^ (-(j : ℝ)) := by rw [hpow_eq]
          _ ≤ B0 * (2 : ℝ) ^ (-(j : ℝ)) :=
            mul_le_mul_of_nonneg_right hBle (by positivity)
      exact Summable.of_nonneg_of_le (fun j => (w j).coe_nonneg) hbound (hgeo.mul_left B0)
    have hlim := ae_tendsto_zero_of_gaussian_map P Y w hYmeas hYmap hw_sum
    filter_upwards [hlim] with ω hω
    have h' : Filter.Tendsto (fun j => (Z (pi j s) ω - Z s ω) + Z s ω) Filter.atTop
        (nhds (0 + Z s ω)) := hω.add (tendsto_const_nhds)
    simpa [Y] using h'
  have hconv_all : ∀ᵐ ω ∂P, ∀ s : S,
      Filter.Tendsto (fun j => Z (pi j s) ω) Filter.atTop (nhds (Z s ω)) := by
    rw [eventually_countable_forall]
    exact hconv_s
  have hpoint_ae : ∀ᵐ ω ∂P, ∀ (s t : S), ρ s t ≤ (2 : ℝ)⁻¹ ^ k →
      ENNReal.ofReal |Z s ω - Z t ω| ≤
        levelSup k ω + 2 * (∑' n : ℕ, linkSup (k + n) ω) := by
    filter_upwards [hconv_all] with ω hconv
    intro s t hst
    have hside : ∀ u : S,
        ENNReal.ofReal |Z (pi k u) ω - Z u ω| ≤ ∑' n : ℕ, linkSup (k + n) ω := by
      intro u
      let a : ℕ → ℝ := fun j => Z (pi j u) ω
      have hlim : Filter.Tendsto (fun m : ℕ => ENNReal.ofReal |a k - a m|) Filter.atTop
          (nhds (ENNReal.ofReal |a k - Z u ω|)) := by
        have hcont : Continuous (fun y : ℝ => ENNReal.ofReal |a k - y|) :=
          ENNReal.continuous_ofReal.comp (continuous_abs.comp (continuous_const.sub continuous_id))
        exact hcont.continuousAt.tendsto.comp (hconv u)
      refine le_of_tendsto hlim ?_
      filter_upwards [Filter.eventually_ge_atTop k] with mm hmm
      have htel : a k - a mm = ∑ i ∈ Finset.range (mm - k), (a (k + i) - a (k + i + 1)) := by
        have h := Finset.sum_range_sub' (fun i : ℕ => a (k + i)) (mm - k)
        have h' : (∑ i ∈ Finset.range (mm - k), (a (k + i) - a (k + i + 1))) = a k - a mm := by
          simpa [Nat.add_sub_of_le hmm, Nat.add_assoc] using h
        exact h'.symm
      have habs : |a k - a mm| ≤
          ∑ i ∈ Finset.range (mm - k), |a (k + i) - a (k + i + 1)| := by
        rw [htel]
        exact Finset.abs_sum_le_sum_abs _ _
      have hfinite : ENNReal.ofReal |a k - a mm| ≤
          ∑ i ∈ Finset.range (mm - k), linkSup (k + i) ω := by
        calc
          ENNReal.ofReal |a k - a mm|
            ≤ ENNReal.ofReal (∑ i ∈ Finset.range (mm - k),
                |a (k + i) - a (k + i + 1)|) := ENNReal.ofReal_le_ofReal habs
          _ = ∑ i ∈ Finset.range (mm - k), ENNReal.ofReal |a (k + i) - a (k + i + 1)| :=
            ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)
          _ ≤ ∑ i ∈ Finset.range (mm - k), linkSup (k + i) ω := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hmem := hlink_mem (k + i) u
            have hle := Finset.le_sup (s := linkPairs (k + i))
              (f := fun p : Fin (m (k + i)) × Fin (m (k + i + 1)) =>
                ENNReal.ofReal |Z (rep (k + i) p.1) ω - Z (rep (k + i + 1) p.2) ω|) hmem
            simpa [linkSup, a, pi] using hle
      exact hfinite.trans
        (ENNReal.sum_le_tsum (s := Finset.range (mm - k))
          (f := fun i : ℕ => linkSup (k + i) ω))
    have hside_s := hside s
    have hside_t := hside t
    have hmid : ENNReal.ofReal |Z (pi k s) ω - Z (pi k t) ω| ≤ levelSup k ω := by
      have hmem := hlevel_mem k s t hst
      have hle := Finset.le_sup (s := levelPairs k)
        (f := fun p : Fin (m k) × Fin (m k) =>
          ENNReal.ofReal |Z (rep k p.1) ω - Z (rep k p.2) ω|) hmem
      simpa [levelSup, pi] using hle
    have htri : ENNReal.ofReal |Z s ω - Z t ω| ≤
        ENNReal.ofReal |Z s ω - Z (pi k s) ω| +
          ENNReal.ofReal |Z (pi k s) ω - Z (pi k t) ω| +
            ENNReal.ofReal |Z (pi k t) ω - Z t ω| := by
      have hreal := abs_sub_le (Z s ω) (Z (pi k s) ω) (Z t ω)
      have hreal2 := abs_sub_le (Z (pi k s) ω) (Z (pi k t) ω) (Z t ω)
      have hreal3 : |Z s ω - Z t ω| ≤
          |Z s ω - Z (pi k s) ω| + |Z (pi k s) ω - Z (pi k t) ω| +
            |Z (pi k t) ω - Z t ω| := by
        calc
          |Z s ω - Z t ω|
            ≤ |Z s ω - Z (pi k s) ω| + |Z (pi k s) ω - Z t ω| := hreal
          _ ≤ |Z s ω - Z (pi k s) ω| +
                (|Z (pi k s) ω - Z (pi k t) ω| + |Z (pi k t) ω - Z t ω|) :=
              add_le_add le_rfl hreal2
          _ = |Z s ω - Z (pi k s) ω| + |Z (pi k s) ω - Z (pi k t) ω| +
                |Z (pi k t) ω - Z t ω| := by rw [add_assoc]
      have hnonneg1 : 0 ≤ |Z s ω - Z (pi k s) ω| := abs_nonneg _
      have hnonneg2 : 0 ≤ |Z (pi k s) ω - Z (pi k t) ω| := abs_nonneg _
      have hnonneg3 : 0 ≤ |Z (pi k t) ω - Z t ω| := abs_nonneg _
      calc
        ENNReal.ofReal |Z s ω - Z t ω|
          ≤ ENNReal.ofReal (|Z s ω - Z (pi k s) ω| + |Z (pi k s) ω - Z (pi k t) ω| +
              |Z (pi k t) ω - Z t ω|) := ENNReal.ofReal_le_ofReal hreal3
        _ = ENNReal.ofReal |Z s ω - Z (pi k s) ω| +
              ENNReal.ofReal |Z (pi k s) ω - Z (pi k t) ω| +
                ENNReal.ofReal |Z (pi k t) ω - Z t ω| := by
          rw [ENNReal.ofReal_add (add_nonneg hnonneg1 hnonneg2) hnonneg3,
            ENNReal.ofReal_add hnonneg1 hnonneg2]
    have hside_s' : ENNReal.ofReal |Z s ω - Z (pi k s) ω| ≤
        ∑' n : ℕ, linkSup (k + n) ω := by
      rw [abs_sub_comm]
      exact hside_s
    have hcomb := add_le_add (add_le_add hside_s' hmid) hside_t
    calc
      ENNReal.ofReal |Z s ω - Z t ω|
        ≤ ENNReal.ofReal |Z s ω - Z (pi k s) ω| +
            ENNReal.ofReal |Z (pi k s) ω - Z (pi k t) ω| +
              ENNReal.ofReal |Z (pi k t) ω - Z t ω| := htri
      _ ≤ (∑' n : ℕ, linkSup (k + n) ω) + levelSup k ω +
            ∑' n : ℕ, linkSup (k + n) ω := hcomb
      _ = levelSup k ω + 2 * (∑' n : ℕ, linkSup (k + n) ω) := by
        rw [two_mul]
        ac_rfl
  have hlin_le : ∫⁻ ω, ⨆ (s : S) (t : S) (_ : ρ s t ≤ (2 : ℝ)⁻¹ ^ k),
      ENNReal.ofReal |Z s ω - Z t ω| ∂P ≤
      ∫⁻ ω, levelSup k ω + 2 * (∑' n : ℕ, linkSup (k + n) ω) ∂P := by
    refine lintegral_mono_ae ?_
    filter_upwards [hpoint_ae] with ω hω
    exact iSup_le fun s => iSup_le fun t => iSup_le fun hst => hω s t hst
  have htsum_eq :
      (∑' n : ℕ, ENNReal.ofReal (C1 * (2 : ℝ) ^ (-(((k + n : ℕ) : ℝ)) / 4))) =
        ENNReal.ofReal (C1 * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (1 - r)⁻¹)) := by
    have hsum_r : Summable (fun n : ℕ => C1 * (2 : ℝ) ^ (-(((k + n : ℕ) : ℝ)) / 4)) :=
      (summable_pow_two_neg_quarter_shift k).mul_left C1
    have hnonneg : ∀ n : ℕ, 0 ≤ C1 * (2 : ℝ) ^ (-(((k + n : ℕ) : ℝ)) / 4) := by
      intro n
      exact mul_nonneg hC1pos.le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_r]
    congr 1
    rw [tsum_mul_left, tsum_pow_two_neg_quarter_shift k]
  have htsum_le :
      (∑' n : ℕ, ∫⁻ ω, linkSup (k + n) ω ∂P) ≤
        ENNReal.ofReal (C1 * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (1 - r)⁻¹)) := by
    calc
      (∑' n : ℕ, ∫⁻ ω, linkSup (k + n) ω ∂P)
        ≤ ∑' n : ℕ, ENNReal.ofReal (C1 * (2 : ℝ) ^ (-(((k + n : ℕ) : ℝ)) / 4)) :=
          ENNReal.tsum_le_tsum fun n => hlink_int (k + n)
      _ = ENNReal.ofReal (C1 * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (1 - r)⁻¹)) := htsum_eq
  have hfinal_eq :
      ENNReal.ofReal (C2 * (2 : ℝ) ^ (-(k : ℝ) / 4)) +
          2 * ENNReal.ofReal (C1 * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (1 - r)⁻¹)) =
        ENNReal.ofReal (K * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
    have hx0 : 0 ≤ (2 : ℝ) ^ (-(k : ℝ) / 4) :=
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
    have hden : 0 < 1 - r := by linarith
    have h1 : 0 ≤ C2 * (2 : ℝ) ^ (-(k : ℝ) / 4) := mul_nonneg hC2pos.le hx0
    have h2 : 0 ≤ 2 * (C1 * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (1 - r)⁻¹)) := by positivity
    calc
      ENNReal.ofReal (C2 * (2 : ℝ) ^ (-(k : ℝ) / 4)) +
          2 * ENNReal.ofReal (C1 * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (1 - r)⁻¹))
        = ENNReal.ofReal (C2 * (2 : ℝ) ^ (-(k : ℝ) / 4)) +
            ENNReal.ofReal (2 * (C1 * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (1 - r)⁻¹))) := by
          congr 1
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = ENNReal.ofReal (C2 * (2 : ℝ) ^ (-(k : ℝ) / 4) +
            2 * (C1 * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (1 - r)⁻¹))) := by
          rw [ENNReal.ofReal_add h1 h2]
      _ = ENNReal.ofReal (K * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
          congr 1
          dsimp [K]
          field_simp [hden.ne']
  calc
    ∫⁻ ω, ⨆ (s : S) (t : S) (_ : ρ s t ≤ (2 : ℝ)⁻¹ ^ k),
        ENNReal.ofReal |Z s ω - Z t ω| ∂P
      ≤ ∫⁻ ω, levelSup k ω + 2 * (∑' n : ℕ, linkSup (k + n) ω) ∂P := hlin_le
    _ = (∫⁻ ω, levelSup k ω ∂P) +
          ∫⁻ ω, 2 * (∑' n : ℕ, linkSup (k + n) ω) ∂P :=
        lintegral_add_left (hlevelMeas k) _
    _ = (∫⁻ ω, levelSup k ω ∂P) +
          2 * ∫⁻ ω, (∑' n : ℕ, linkSup (k + n) ω) ∂P := by
        rw [lintegral_const_mul' 2 _ (by norm_num)]
    _ = (∫⁻ ω, levelSup k ω ∂P) +
          2 * ∑' n : ℕ, ∫⁻ ω, linkSup (k + n) ω ∂P := by
        congr 1
        rw [lintegral_tsum (fun n => (hlinkMeas (k + n)).aemeasurable)]
    _ ≤ ENNReal.ofReal (C2 * (2 : ℝ) ^ (-(k : ℝ) / 4)) +
          2 * ENNReal.ofReal (C1 * ((2 : ℝ) ^ (-(k : ℝ) / 4) * (1 - r)⁻¹)) := by
        refine add_le_add (hlevel_int k) ?_
        exact mul_le_mul_of_nonneg_left htsum_le (by norm_num : (0 : ℝ≥0∞) ≤ 2)
    _ = ENNReal.ofReal (K * (2 : ℝ) ^ (-(k : ℝ) / 4)) := hfinal_eq

end LevyMaps
