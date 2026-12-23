module

public import LevyMaps.Probability.BrownianExit
public import LevyMaps.Probability.DyadicWindows
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Ruin estimates for Brownian motion at dyadic scales
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private def ruinR (n : ℕ) : ℝ := ((2 : ℝ)⁻¹) ^ n

private def ruinL (n : ℕ) : ℝ := Real.log (1 / ruinR n)

private def ruinEll (n : ℕ) : ℝ := Real.log (ruinL n)

private def ruinK (n : ℕ) : ℕ := ⌊ruinL n / (ruinEll n) ^ (3 : ℕ)⌋₊

private def ruinA (n k : ℕ) : ℝ := ruinR n * ruinL n ^ (10 * k)

private def ruinH (n : ℕ) : ℝ := ruinR n ^ (2 * (1 - 1 / ruinEll n))

private lemma ruinR_pos (n : ℕ) : 0 < ruinR n := by
  dsimp only [ruinR]
  positivity

private lemma ruinH_pos (n : ℕ) : 0 < ruinH n := by
  dsimp only [ruinH]
  exact Real.rpow_pos_of_pos (ruinR_pos n) _

private def ruinHN (n : ℕ) : ℝ≥0 := ⟨ruinH n / 2, by
  have h := ruinH_pos n
  positivity⟩

private lemma ruinHN_pos (n : ℕ) : 0 < ruinHN n := by
  dsimp only [ruinHN]
  exact div_pos (ruinH_pos n) two_pos

private lemma ruinL_eq (n : ℕ) : ruinL n = (n : ℝ) * Real.log 2 := by
  dsimp only [ruinL, ruinR]
  have h : (1 : ℝ) / ((2 : ℝ)⁻¹) ^ n = (2 : ℝ) ^ n := by
    rw [one_div, inv_pow, inv_inv]
  rw [h, Real.log_pow]

private lemma ruinL_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ruinL n := by
  rw [ruinL_eq]
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact mul_pos hn' (Real.log_pos (by norm_num))

private lemma ruinA_pos (n k : ℕ) (hL : 0 < ruinL n) : 0 < ruinA n k := by
  dsimp only [ruinA]
  exact mul_pos (ruinR_pos n) (pow_pos hL _)

private lemma ruin_sqrt_H (n : ℕ) :
    Real.sqrt (ruinH n / 2) = ruinR n ^ (1 - 1 / ruinEll n) / Real.sqrt 2 := by
  dsimp only [ruinH]
  rw [Real.sqrt_div (Real.rpow_nonneg (ruinR_pos n).le _) 2]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (ruinR_pos n).le]
  congr 1
  ring

private lemma ruin_rpow_one_div (n : ℕ) :
    ruinR n ^ (1 / ruinEll n) = Real.exp (-ruinL n / ruinEll n) := by
  rw [Real.rpow_def_of_pos (ruinR_pos n)]
  congr 1
  have hlog : Real.log (ruinR n) = -ruinL n := by
    dsimp only [ruinL]
    rw [Real.log_div one_ne_zero (ruinR_pos n).ne', Real.log_one, zero_sub, neg_neg]
  rw [hlog]
  ring

private lemma ruin_ratio_remove_r (n : ℕ) :
    ruinR n / ruinR n ^ (1 - 1 / ruinEll n) = ruinR n ^ (1 / ruinEll n) := by
  calc
    ruinR n / ruinR n ^ (1 - 1 / ruinEll n)
        = ruinR n ^ (1 : ℝ) / ruinR n ^ (1 - 1 / ruinEll n) := by rw [Real.rpow_one]
      _ = ruinR n ^ ((1 : ℝ) - (1 - 1 / ruinEll n)) :=
            (Real.rpow_sub (ruinR_pos n) 1 (1 - 1 / ruinEll n)).symm
      _ = ruinR n ^ (1 / ruinEll n) := by
            congr 1
            ring

private lemma ruin_L_pow_exp (n : ℕ) (hL : 0 < ruinL n) :
    ruinL n ^ (10 * ruinK n) = Real.exp (ruinEll n * (10 * (ruinK n : ℝ))) := by
  rw [← Real.rpow_natCast (ruinL n) (10 * ruinK n), Real.rpow_def_of_pos hL]
  congr 1
  dsimp only [ruinEll]
  push_cast
  ring

private lemma ruin_exp_arg_le (n : ℕ) (hn2 : 2 ≤ n) (hLpos : 0 < ruinL n)
    (hellpos : 0 < ruinEll n) :
    Real.log 2 / 8 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤ ruinL n / (2 * ruinEll n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_le_n : ruinL n ≤ (n : ℝ) := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc ruinL n = (n : ℝ) * Real.log 2 := ruinL_eq n
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg n)
      _ = (n : ℝ) := by ring
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hell_le : ruinEll n ≤ Real.log (n : ℝ) := Real.log_le_log hLpos hL_le_n
  have h1 : ruinL n / (2 * Real.log (n : ℝ)) ≤ ruinL n / (2 * ruinEll n) := by
    apply div_le_div_of_nonneg_left hLpos.le
    · positivity
    · linarith
  have hlog_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg n) (show (0 : ℝ) < 1 / 4 by norm_num)
    calc Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) / (1 / 4) := h
      _ = 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by ring
  have hpow_mul : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) := by
    rw [← Real.rpow_add hnpos]
    have h : (3 : ℝ) / 4 + 1 / 4 = 1 := by norm_num
    rw [h, Real.rpow_one]
  have h31 : (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ) ≤ 4 * (n : ℝ) := by
    calc (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)
        ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
      _ = 4 * ((n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4)) := by ring
      _ = 4 * (n : ℝ) := by rw [hpow_mul]
  have hdiv : (n : ℝ) ^ ((3 : ℝ) / 4) / 8 ≤ (n : ℝ) / (2 * Real.log (n : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) (by positivity : 0 < 2 * Real.log (n : ℝ))]
    nlinarith [h31]
  calc Real.log 2 / 8 * (n : ℝ) ^ ((3 : ℝ) / 4)
      = Real.log 2 * ((n : ℝ) ^ ((3 : ℝ) / 4) / 8) := by ring
    _ ≤ Real.log 2 * ((n : ℝ) / (2 * Real.log (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hdiv hlog2_pos.le
    _ = (n : ℝ) * Real.log 2 / (2 * Real.log (n : ℝ)) := by ring
    _ = ruinL n / (2 * Real.log (n : ℝ)) := by rw [ruinL_eq]
    _ ≤ ruinL n / (2 * ruinEll n) := h1

private lemma ruin_bound_one (n : ℕ) (hn2 : 2 ≤ n) (hL1 : 1 ≤ ruinL n)
    (hell20 : 20 ≤ ruinEll n) :
    ruinA n (ruinK n) / Real.sqrt (ruinH n / 2) ≤
      Real.sqrt 2 * Real.exp (-(Real.log 2 / 8) * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hLpos : 0 < ruinL n := lt_of_lt_of_le zero_lt_one hL1
  have hellpos : 0 < ruinEll n := by linarith
  have hK_le : (ruinK n : ℝ) ≤ ruinL n / ruinEll n ^ (3 : ℕ) := by
    dsimp only [ruinK]
    exact Nat.floor_le (by positivity)
  have hK_bound : ruinEll n * (10 * (ruinK n : ℝ)) ≤ ruinL n / (2 * ruinEll n) := by
    calc
      ruinEll n * (10 * (ruinK n : ℝ))
          ≤ ruinEll n * (10 * (ruinL n / ruinEll n ^ (3 : ℕ))) := by
            gcongr
      _ = 10 * ruinL n / ruinEll n ^ 2 := by
            field_simp [hellpos.ne']
      _ ≤ ruinL n / (2 * ruinEll n) := by
            rw [div_le_div_iff₀ (by positivity : 0 < ruinEll n ^ 2)
              (by positivity : 0 < 2 * ruinEll n)]
            have hnonneg : 0 ≤ ruinL n * ruinEll n * (ruinEll n - 20) := by
              apply mul_nonneg (mul_nonneg hLpos.le hellpos.le)
              linarith
            nlinarith [hnonneg]
  have hedge : ruinA n (ruinK n) / Real.sqrt (ruinH n / 2)
      = Real.sqrt 2 * (ruinL n) ^ (10 * ruinK n) * Real.exp (-ruinL n / ruinEll n) := by
    rw [ruin_sqrt_H]
    have hstep : (ruinR n * (ruinL n) ^ (10 * ruinK n)) /
        (ruinR n ^ (1 - 1 / ruinEll n) / Real.sqrt 2)
        = Real.sqrt 2 * (ruinL n) ^ (10 * ruinK n) *
            (ruinR n / ruinR n ^ (1 - 1 / ruinEll n)) := by
      have hpow_ne : ruinR n ^ (1 - 1 / ruinEll n) ≠ 0 :=
        (Real.rpow_pos_of_pos (ruinR_pos n) _).ne'
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    dsimp only [ruinA]
    rw [hstep, ruin_ratio_remove_r, ruin_rpow_one_div]
  calc
    ruinA n (ruinK n) / Real.sqrt (ruinH n / 2)
        = Real.sqrt 2 * (ruinL n) ^ (10 * ruinK n) * Real.exp (-ruinL n / ruinEll n) := hedge
    _ = Real.sqrt 2 * (Real.exp (ruinEll n * (10 * (ruinK n : ℝ))) *
          Real.exp (-ruinL n / ruinEll n)) := by
          rw [ruin_L_pow_exp n hLpos]; ring
    _ = Real.sqrt 2 * Real.exp (ruinEll n * (10 * (ruinK n : ℝ)) - ruinL n / ruinEll n) := by
          rw [← Real.exp_add]; ring_nf
    _ ≤ Real.sqrt 2 * Real.exp (-ruinL n / (2 * ruinEll n)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
          apply Real.exp_le_exp.mpr
          have hsub : ruinL n / (2 * ruinEll n) - ruinL n / ruinEll n =
              - ruinL n / (2 * ruinEll n) := by ring
          linarith
    _ ≤ Real.sqrt 2 * Real.exp (-(Real.log 2 / 8) * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
          apply Real.exp_le_exp.mpr
          have h := ruin_exp_arg_le n hn2 hLpos hellpos
          calc -ruinL n / (2 * ruinEll n)
              = -(ruinL n / (2 * ruinEll n)) := by ring
            _ ≤ -(Real.log 2 / 8 * (n : ℝ) ^ ((3 : ℝ) / 4)) := neg_le_neg h
            _ = -(Real.log 2 / 8) * (n : ℝ) ^ ((3 : ℝ) / 4) := by ring

private lemma ruin_bound_two (n : ℕ) (hL1 : 1 ≤ ruinL n) (hell20 : 20 ≤ ruinEll n) :
    ((ruinK n : ℝ) + 1) / (1 + (ruinL n) ^ (3 : ℕ)) ≤
      (2 / (Real.log 2) ^ 2) * ((n : ℝ) ^ 2)⁻¹ := by
  have hLpos : 0 < ruinL n := lt_of_lt_of_le zero_lt_one hL1
  have hellpos : 0 < ruinEll n := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_le : (ruinK n : ℝ) ≤ ruinL n / ruinEll n ^ (3 : ℕ) := by
    dsimp only [ruinK]
    exact Nat.floor_le (by positivity)
  have hell3_ge1 : 1 ≤ ruinEll n ^ (3 : ℕ) := by
    have h : (20 : ℝ) ^ (3 : ℕ) ≤ ruinEll n ^ (3 : ℕ) := by gcongr
    norm_num at h
    linarith
  have hK_le_L : (ruinK n : ℝ) ≤ ruinL n := by
    calc (ruinK n : ℝ) ≤ ruinL n / ruinEll n ^ (3 : ℕ) := hK_le
      _ ≤ ruinL n / 1 := div_le_div_of_nonneg_left hLpos.le one_pos hell3_ge1
      _ = ruinL n := div_one _
  have hnum_le : (ruinK n : ℝ) + 1 ≤ 2 * ruinL n := by linarith
  have hnum_nonneg : 0 ≤ (ruinK n : ℝ) + 1 := by positivity
  calc
    ((ruinK n : ℝ) + 1) / (1 + (ruinL n) ^ (3 : ℕ))
        ≤ ((ruinK n : ℝ) + 1) / (ruinL n) ^ (3 : ℕ) := by
          apply div_le_div_of_nonneg_left hnum_nonneg (pow_pos hLpos 3)
          linarith
    _ ≤ (2 * ruinL n) / (ruinL n) ^ (3 : ℕ) := by
          apply div_le_div_of_nonneg_right hnum_le (pow_nonneg hLpos.le 3)
    _ = 2 / (ruinL n) ^ 2 := by
          field_simp [hLpos.ne']
    _ = (2 / (Real.log 2) ^ 2) * ((n : ℝ) ^ 2)⁻¹ := by
          rw [ruinL_eq]
          field_simp [hlog2_pos.ne']

private lemma summable_exp_neg_rpow_three_quarters {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ ((3 : ℝ) / 4))) := by
  let g : ℕ → ℝ := fun n => if n = 0 then 1 else (27 / c ^ 3) * ((n : ℝ) ^ 2)⁻¹
  have hg : Summable g := by
    have h0 : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) := by
      refine summable_of_ne_finset_zero (s := {0}) ?_
      intro n hn
      have hn0 : n ≠ 0 := by simpa using hn
      simp [hn0]
    have h1 : Summable (fun n : ℕ => (27 / c ^ 3) * ((n : ℝ) ^ 2)⁻¹) :=
      ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)).mul_left _
    have hsum := h0.add h1
    refine hsum.congr fun n => ?_
    dsimp only [g]
    split_ifs with hn0
    · simp [hn0]
    · simp
  refine hg.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => ?_
  dsimp only [g]
  by_cases hn0 : n = 0
  · simp [hn0, Real.zero_rpow (show ((3 : ℝ) / 4) ≠ 0 by norm_num)]
  · have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    simp only [hn0, ite_false]
    have hrpow_pos : 0 < (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hnpos _
    have hxpos : 0 < c * (n : ℝ) ^ ((3 : ℝ) / 4) := mul_pos hc hrpow_pos
    have hcube : (1 + c * (n : ℝ) ^ ((3 : ℝ) / 4) / 3) ^ 3 ≤
        Real.exp (c * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
      have hle : 1 + (c * (n : ℝ) ^ ((3 : ℝ) / 4)) / 3 ≤
          Real.exp ((c * (n : ℝ) ^ ((3 : ℝ) / 4)) / 3) := by
        simpa [add_comm] using Real.add_one_le_exp ((c * (n : ℝ) ^ ((3 : ℝ) / 4)) / 3)
      have hpow := pow_le_pow_left₀ (by positivity) hle 3
      calc (1 + c * (n : ℝ) ^ ((3 : ℝ) / 4) / 3) ^ 3
          ≤ (Real.exp ((c * (n : ℝ) ^ ((3 : ℝ) / 4)) / 3)) ^ 3 := hpow
        _ = Real.exp (((3 : ℕ) : ℝ) * ((c * (n : ℝ) ^ ((3 : ℝ) / 4)) / 3)) := by
              rw [Real.exp_nat_mul]
        _ = Real.exp (c * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
              congr 1; ring
    have hcube' : (c * (n : ℝ) ^ ((3 : ℝ) / 4) / 3) ^ 3 ≤
        Real.exp (c * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
      have hle1 : c * (n : ℝ) ^ ((3 : ℝ) / 4) / 3 ≤
          1 + c * (n : ℝ) ^ ((3 : ℝ) / 4) / 3 := by linarith
      exact (pow_le_pow_left₀ (by positivity) hle1 3).trans hcube
    have hexp_le : Real.exp (-c * (n : ℝ) ^ ((3 : ℝ) / 4)) ≤
        ((c * (n : ℝ) ^ ((3 : ℝ) / 4) / 3) ^ 3)⁻¹ := by
      have harg : -c * (n : ℝ) ^ ((3 : ℝ) / 4) = -(c * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
        ring
      rw [harg, Real.exp_neg]
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hcube'
    have hcube_eq : ((c * (n : ℝ) ^ ((3 : ℝ) / 4) / 3) ^ 3)⁻¹ =
        (27 / c ^ 3) * ((n : ℝ) ^ ((9 : ℝ) / 4))⁻¹ := by
      have hnp : ((n : ℝ) ^ ((3 : ℝ) / 4)) ^ (3 : ℕ) = (n : ℝ) ^ ((9 : ℝ) / 4) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 4)) 3,
          ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1
        norm_num
      have hx_eq : (c * (n : ℝ) ^ ((3 : ℝ) / 4)) ^ 3 = c ^ 3 * (n : ℝ) ^ ((9 : ℝ) / 4) := by
        rw [mul_pow, hnp]
      have hx_ne : c * (n : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := hxpos.ne'
      calc ((c * (n : ℝ) ^ ((3 : ℝ) / 4) / 3) ^ 3)⁻¹
          = 27 / (c * (n : ℝ) ^ ((3 : ℝ) / 4)) ^ 3 := by
              field_simp [hx_ne]
              ring
        _ = 27 / (c ^ 3 * (n : ℝ) ^ ((9 : ℝ) / 4)) := by rw [hx_eq]
        _ = (27 / c ^ 3) * ((n : ℝ) ^ ((9 : ℝ) / 4))⁻¹ := by
              field_simp [hc.ne']
    have hnpow_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((9 : ℝ) / 4) := by
      have h := Real.rpow_le_rpow_of_exponent_le hn1 (show (2 : ℝ) ≤ (9 : ℝ) / 4 by norm_num)
      simpa [Real.rpow_natCast] using h
    calc Real.exp (-c * (n : ℝ) ^ ((3 : ℝ) / 4))
        ≤ ((c * (n : ℝ) ^ ((3 : ℝ) / 4) / 3) ^ 3)⁻¹ := hexp_le
      _ = (27 / c ^ 3) * ((n : ℝ) ^ ((9 : ℝ) / 4))⁻¹ := hcube_eq
      _ ≤ (27 / c ^ 3) * ((n : ℝ) ^ 2)⁻¹ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hnpow_le

private lemma summable_bound_one :
    Summable (fun n : ℕ => Real.sqrt 2 * Real.exp (-(Real.log 2 / 8) * (n : ℝ) ^ ((3 : ℝ) / 4))) := by
  have hc : 0 < Real.log 2 / 8 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  exact (summable_exp_neg_rpow_three_quarters hc).mul_left (Real.sqrt 2)

private lemma summable_bound_two :
    Summable (fun n : ℕ => (2 / (Real.log 2) ^ 2) * ((n : ℝ) ^ 2)⁻¹) := by
  exact ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)).mul_left _

private lemma measure_forall_gt_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {h : ℝ} (hh : 0 < h) :
    P {ω | ∀ s : ℝ≥0, -h < W s ω} = 0 := by
  have hle : ∀ m : ℕ, P {ω | ∀ s : ℝ≥0, -h < W s ω} ≤
      ENNReal.ofReal (h / Real.sqrt (((m + 1 : ℕ) : ℝ))) := by
    intro m
    have hH : (0 : ℝ≥0) < ((m + 1 : ℕ) : ℝ≥0) := by positivity
    refine (measure_mono ?_).trans (brownian_measure_forall_gt_le hW hh hH)
    intro ω hω s hs
    exact hω s
  have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (h / Real.sqrt (((m + 1 : ℕ) : ℝ))))
      atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun m : ℕ => Real.sqrt (((m + 1 : ℕ) : ℝ))) atTop atTop := by
      have h1 : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ))) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun x : ℝ => Real.sqrt x) atTop atTop := by
        simpa [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
      exact h2.comp h1
    have hinv : Tendsto (fun m : ℕ => (Real.sqrt (((m + 1 : ℕ) : ℝ)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    have hinner : Tendsto (fun m : ℕ => h / Real.sqrt (((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
    simpa using ENNReal.tendsto_ofReal hinner
  have hle0 : P {ω | ∀ s : ℝ≥0, -h < W s ω} ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle)
  exact le_antisymm hle0 bot_le

private lemma ae_exists_isLeast_hit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ ω ∂P, ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -h} t := by
  have hAzero : P {ω | ∀ s : ℝ≥0, -h < W s ω} = 0 := measure_forall_gt_eq_zero hW hh
  have hA_ae : ∀ᵐ ω ∂P, ¬ ∀ s : ℝ≥0, -h < W s ω := by
    rw [ae_iff]
    simpa using hAzero
  filter_upwards [hA_ae, hW.cont, hW.eval_zero_ae_eq_zero] with ω hnot hcont h0
  have hex : ∃ s : ℝ≥0, W s ω ≤ -h := by
    by_contra hcon
    push Not at hcon
    exact hnot hcon
  obtain ⟨s, hs⟩ := hex
  have hmem : ∃ t : ℝ≥0, W t ω = -h := by
    have hbetween : -h ∈ Set.Icc (W s ω) (W 0 ω) := by
      refine ⟨hs, ?_⟩
      rw [h0]
      linarith
    obtain ⟨t, _ht, hWt⟩ := intermediate_value_Icc' bot_le hcont.continuousOn hbetween
    exact ⟨t, hWt⟩
  obtain ⟨t, ht⟩ := hmem
  have hclosed : IsClosed {s : ℝ≥0 | W s ω = -h} := by
    convert (isClosed_singleton (x := (-h : ℝ))).preimage hcont using 1
    ext s
    simp
  refine ⟨sInf {s : ℝ≥0 | W s ω = -h},
    hclosed.isLeast_csInf ⟨t, ht⟩ (OrderBot.bddBelow _)⟩

private def bad1 {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (n : ℕ) : Prop :=
  ¬ ∃ t : ℝ≥0, W t ω = -ruinA n (ruinK n) ∧ (t : ℝ) < ruinH n

private def good2 {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (n k : ℕ) : Prop :=
  ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -ruinA n k} t ∧
    ∀ s : ℝ≥0, s ≤ t → W s ω < ruinA n k * (ruinL n) ^ (3 : ℕ)

private def bad2 {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (n : ℕ) : Prop :=
  ¬ ∀ k : ℕ, k ≤ ruinK n → good2 W ω n k

private lemma bad1_subset_of_continuous {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {n : ℕ} (hcont : Continuous (fun s : ℝ≥0 => W s ω)) (h0 : W 0 ω = 0)
    (ha : 0 < ruinA n (ruinK n)) :
    bad1 W ω n → ∀ s : ℝ≥0, s ≤ ruinHN n → -ruinA n (ruinK n) < W s ω := by
  intro hbad s hs
  by_contra hle
  have hle' : W s ω ≤ -ruinA n (ruinK n) := le_of_not_gt hle
  have hbetween : -ruinA n (ruinK n) ∈ Set.Icc (W s ω) (W 0 ω) := by
    refine ⟨hle', ?_⟩
    rw [h0]
    linarith
  obtain ⟨u, hu, hWu⟩ := intermediate_value_Icc' bot_le hcont.continuousOn hbetween
  have hlt : (u : ℝ) < ruinH n := by
    have hu_le : (u : ℝ) ≤ (s : ℝ) := by exact_mod_cast hu.2
    have hs_le : (s : ℝ) ≤ (ruinHN n : ℝ) := by exact_mod_cast hs
    have hHN : (ruinHN n : ℝ) = ruinH n / 2 := rfl
    have hHpos : 0 < ruinH n := ruinH_pos n
    linarith
  exact hbad ⟨u, hWu, hlt⟩

private lemma bad2_subset_of_continuous {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {n : ℕ} (hcont : Continuous (fun s : ℝ≥0 => W s ω)) (h0 : W 0 ω = 0)
    (hhit : ∀ k : ℕ, k ≤ ruinK n → ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -ruinA n k} t)
    (ha : ∀ k : ℕ, 0 < ruinA n k) (hL : 0 < ruinL n) :
    bad2 W ω n → ∃ k : ℕ, k ≤ ruinK n ∧
      ∃ s : ℝ≥0, ruinA n k * ruinL n ^ (3 : ℕ) ≤ W s ω ∧
        ∀ u : ℝ≥0, u ≤ s → -ruinA n k < W u ω := by
  intro hbad
  dsimp only [bad2] at hbad
  rw [not_forall] at hbad
  obtain ⟨k, hk⟩ := hbad
  rw [not_imp] at hk
  obtain ⟨hkK, hknot⟩ := hk
  have hpos : 0 < ruinA n k := ha k
  have hbpos : 0 < ruinA n k * ruinL n ^ (3 : ℕ) := by positivity
  obtain ⟨t, ht⟩ := hhit k hkK
  have hfail : ∃ s : ℝ≥0, s ≤ t ∧ ruinA n k * ruinL n ^ (3 : ℕ) ≤ W s ω := by
    by_contra hcon
    apply hknot
    refine ⟨t, ht, fun s hs => ?_⟩
    by_contra hle
    exact hcon ⟨s, hs, le_of_not_gt hle⟩
  obtain ⟨s, hst, hsW⟩ := hfail
  have hstlt : s < t := by
    refine lt_of_le_of_ne hst ?_
    intro hst_eq
    have hWt : W t ω = -ruinA n k := ht.1
    rw [hst_eq, hWt] at hsW
    linarith
  refine ⟨k, hkK, s, hsW, ?_⟩
  intro u hu
  by_contra hle
  have hle' : W u ω ≤ -ruinA n k := le_of_not_gt hle
  have hbetween : -ruinA n k ∈ Set.Icc (W u ω) (W 0 ω) := by
    refine ⟨hle', ?_⟩
    rw [h0]
    linarith
  obtain ⟨v, hv, hWv⟩ := intermediate_value_Icc' bot_le hcont.continuousOn hbetween
  have htv : t ≤ v := ht.2 hWv
  have hvu : v ≤ u := hv.2
  have : t ≤ s := le_trans htv (le_trans hvu hu)
  exact (not_lt_of_ge this) hstlt

/-- The three almost sure properties of the first passages of Brownian motion at dyadic scales. -/
theorem exists_brownian_ae_dyadic_ruin :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}, IsBrownianReal W P →
        ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
          let r : ℝ := ((2 : ℝ)⁻¹) ^ n
          let L := Real.log (1 / r)
          let K : ℕ := ⌊L / (Real.log L) ^ (3 : ℕ)⌋₊
          let a := fun k : ℕ => r * L ^ (10 * k)
          (∃ t : ℝ≥0, W t ω = -a K ∧ (t : ℝ) < r ^ (2 * (1 - 1 / Real.log L))) ∧
          (∀ k : ℕ, k ≤ K →
            ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -a k} t ∧
              ∀ s : ℝ≥0, s ≤ t → W s ω < a k * L ^ (3 : ℕ)) ∧
          ∃ good : Finset ℕ, c * (K : ℝ) ≤ (good.card : ℝ) ∧
            ∀ k ∈ good, 1 ≤ k ∧ k ≤ K ∧
              ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -a k} t ∧
                (a k) ^ (2 : ℕ) ≤ (t : ℝ) ∧
                (∀ s : ℝ≥0, s ≤ t → (t : ℝ) - (a k) ^ (2 : ℕ) < (s : ℝ) → W s ω < -r) ∧
                (∀ s : ℝ≥0, s ≤ t → W s ω < a k) := by
  obtain ⟨c, hc, hwin⟩ := exists_brownian_ae_dyadic_windows
  refine ⟨c, hc, ?_⟩
  intro Ω _ P _ W hW
  have hL_tendsto : Tendsto ruinL atTop atTop := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h' : Tendsto (fun n : ℕ => (n : ℝ) * Real.log 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hlog2
    refine h'.congr fun n => ?_
    rw [ruinL_eq]
  have hell_tendsto : Tendsto ruinEll atTop atTop :=
    Real.tendsto_log_atTop.comp hL_tendsto
  have hparam_eventually : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 ≤ ruinL n ∧ 20 ≤ ruinEll n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hL_tendsto.eventually_ge_atTop 1,
      hell_tendsto.eventually_ge_atTop 20] with n hn hL hell
    exact ⟨hn, hL, hell⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hparam_eventually
  have hHit_ae : ∀ᵐ ω ∂P, ∀ p : {p : ℕ × ℕ // N0 ≤ p.1},
      ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -ruinA p.1.1 p.1.2} t := by
    rw [ae_all_iff]
    intro p
    have hL1 : 1 ≤ ruinL p.1.1 := (hN0 p.1.1 p.2).2.1
    have hLpos : 0 < ruinL p.1.1 := lt_of_lt_of_le zero_lt_one hL1
    exact ae_exists_isLeast_hit hW (ruinA_pos p.1.1 p.1.2 hLpos)
  let nullHit : Set Ω := {ω | ¬ ∀ p : {p : ℕ × ℕ // N0 ≤ p.1},
      ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -ruinA p.1.1 p.1.2} t}
  have hnullHit_zero : P nullHit = 0 := by
    simpa [nullHit] using (ae_iff.mp hHit_ae)
  let nullW : Set Ω := {ω | ¬ Continuous (fun s : ℝ≥0 => W s ω)} ∪ {ω | W 0 ω ≠ 0}
  have hnullW_zero : P nullW = 0 := by
    have h1 : P {ω | ¬ Continuous (fun s : ℝ≥0 => W s ω)} = 0 := by
      simpa using (ae_iff.mp hW.cont)
    have h2 : P {ω | W 0 ω ≠ 0} = 0 := by
      simpa using (ae_iff.mp hW.eval_zero_ae_eq_zero)
    have hle : P nullW ≤ 0 := by
      calc P nullW ≤ P {ω | ¬ Continuous (fun s : ℝ≥0 => W s ω)} + P {ω | W 0 ω ≠ 0} :=
            measure_union_le _ _
        _ = 0 := by rw [h1, h2, add_zero]
    exact le_antisymm hle bot_le
  let nullAll : Set Ω := nullW ∪ nullHit
  have hnullAll_zero : P nullAll = 0 := by
    have hle : P nullAll ≤ 0 := by
      calc P nullAll ≤ P nullW + P nullHit := measure_union_le _ _
        _ = 0 := by rw [hnullW_zero, hnullHit_zero, add_zero]
    exact le_antisymm hle bot_le
  let G1 : ℕ → Set Ω := fun n =>
    {ω | ∀ s : ℝ≥0, s ≤ ruinHN n → -ruinA n (ruinK n) < W s ω}
  let B1 : ℕ → Set Ω := fun n => if N0 ≤ n then {ω | bad1 W ω n} else ∅
  have hB1_bound : ∀ n, P (B1 n) ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(Real.log 2 / 8) * (n : ℝ) ^ ((3 : ℝ) / 4))) := by
    intro n
    by_cases hn : N0 ≤ n
    · simp only [B1, hn, ite_true]
      obtain ⟨hn2, hL1, hell20⟩ := hN0 n hn
      have hLpos : 0 < ruinL n := lt_of_lt_of_le zero_lt_one hL1
      have hapos : 0 < ruinA n (ruinK n) := ruinA_pos n (ruinK n) hLpos
      have hsub : {ω | bad1 W ω n} ⊆ nullAll ∪ G1 n := by
        intro ω hω
        by_cases hnull : ω ∈ nullAll
        · exact Or.inl hnull
        · right
          have hcont : Continuous (fun s : ℝ≥0 => W s ω) := by
            by_contra hc
            apply hnull
            exact Or.inl (Or.inl hc)
          have h0 : W 0 ω = 0 := by
            by_contra hc
            apply hnull
            exact Or.inl (Or.inr hc)
          exact bad1_subset_of_continuous hcont h0 hapos hω
      have hmeas : P {ω | bad1 W ω n} ≤ P (G1 n) := by
        calc P {ω | bad1 W ω n} ≤ P (nullAll ∪ G1 n) := measure_mono hsub
          _ ≤ P nullAll + P (G1 n) := measure_union_le _ _
          _ = P (G1 n) := by rw [hnullAll_zero, zero_add]
      have hG1 : P (G1 n) ≤ ENNReal.ofReal (ruinA n (ruinK n) / Real.sqrt ((ruinHN n : ℝ))) := by
        simpa [G1] using brownian_measure_forall_gt_le hW hapos (ruinHN_pos n)
      have hratio : ruinA n (ruinK n) / Real.sqrt ((ruinHN n : ℝ)) ≤
          Real.sqrt 2 * Real.exp (-(Real.log 2 / 8) * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
        have hHN : (ruinHN n : ℝ) = ruinH n / 2 := rfl
        simpa [hHN] using ruin_bound_one n hn2 hL1 hell20
      exact hmeas.trans (hG1.trans (ENNReal.ofReal_le_ofReal hratio))
    · simp [B1, hn]
  let G2 : ℕ → ℕ → Set Ω := fun n k =>
    {ω | ∃ s : ℝ≥0, ruinA n k * (ruinL n) ^ (3 : ℕ) ≤ W s ω ∧
      ∀ u : ℝ≥0, u ≤ s → -ruinA n k < W u ω}
  let B2 : ℕ → Set Ω := fun n => if N0 ≤ n then {ω | bad2 W ω n} else ∅
  have hB2_bound : ∀ n, P (B2 n) ≤
      ENNReal.ofReal ((2 / (Real.log 2) ^ 2) * ((n : ℝ) ^ 2)⁻¹) := by
    intro n
    by_cases hn : N0 ≤ n
    · simp only [B2, hn, ite_true]
      obtain ⟨hn2, hL1, hell20⟩ := hN0 n hn
      have hLpos : 0 < ruinL n := lt_of_lt_of_le zero_lt_one hL1
      have hellpos : 0 < ruinEll n := by linarith
      have hsub : {ω | bad2 W ω n} ⊆ nullAll ∪
          ⋃ k ∈ Finset.range (ruinK n + 1), G2 n k := by
        intro ω hω
        by_cases hnull : ω ∈ nullAll
        · exact Or.inl hnull
        · right
          have hcont : Continuous (fun s : ℝ≥0 => W s ω) := by
            by_contra hc
            apply hnull
            exact Or.inl (Or.inl hc)
          have h0 : W 0 ω = 0 := by
            by_contra hc
            apply hnull
            exact Or.inl (Or.inr hc)
          have hhit : ∀ p : {p : ℕ × ℕ // N0 ≤ p.1},
              ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -ruinA p.1.1 p.1.2} t := by
            by_contra hc
            apply hnull
            exact Or.inr hc
          have hhitn : ∀ k : ℕ, k ≤ ruinK n →
              ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -ruinA n k} t := by
            intro k _hk
            exact hhit ⟨(n, k), hn⟩
          have ha : ∀ k : ℕ, 0 < ruinA n k := fun k => ruinA_pos n k hLpos
          obtain ⟨k, hkK, s, hsW, hsall⟩ :=
            bad2_subset_of_continuous hcont h0 hhitn ha hLpos hω
          simp only [Set.mem_iUnion, G2, Set.mem_ofPred_eq]
          exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkK), s, hsW, hsall⟩
      have hmeas1 : P {ω | bad2 W ω n} ≤
          P (⋃ k ∈ Finset.range (ruinK n + 1), G2 n k) := by
        calc P {ω | bad2 W ω n} ≤
              P (nullAll ∪ ⋃ k ∈ Finset.range (ruinK n + 1), G2 n k) := measure_mono hsub
          _ ≤ P nullAll + P (⋃ k ∈ Finset.range (ruinK n + 1), G2 n k) := measure_union_le _ _
          _ = P (⋃ k ∈ Finset.range (ruinK n + 1), G2 n k) := by
                rw [hnullAll_zero, zero_add]
      have hmeas2 : P (⋃ k ∈ Finset.range (ruinK n + 1), G2 n k) ≤
          ∑ k ∈ Finset.range (ruinK n + 1), P (G2 n k) :=
        measure_biUnion_finset_le _ _
      have hterm : ∀ k ∈ Finset.range (ruinK n + 1),
          P (G2 n k) ≤ ENNReal.ofReal (1 / (1 + (ruinL n) ^ (3 : ℕ))) := by
        intro k _hk
        have hapos : 0 < ruinA n k := ruinA_pos n k hLpos
        have hbpos : 0 < ruinA n k * (ruinL n) ^ (3 : ℕ) := by positivity
        have h := brownian_measure_exit_above_le hW hapos hbpos
        have heq : ruinA n k / (ruinA n k + ruinA n k * (ruinL n) ^ (3 : ℕ)) =
            1 / (1 + (ruinL n) ^ (3 : ℕ)) := by
          field_simp [hapos.ne']
        simpa [G2, heq] using h
      have hsum_bound : ∑ k ∈ Finset.range (ruinK n + 1), P (G2 n k) ≤
          ∑ _k ∈ Finset.range (ruinK n + 1),
            ENNReal.ofReal (1 / (1 + (ruinL n) ^ (3 : ℕ))) :=
        Finset.sum_le_sum hterm
      have hsum_const : ∑ _k ∈ Finset.range (ruinK n + 1),
          ENNReal.ofReal (1 / (1 + (ruinL n) ^ (3 : ℕ))) =
          ENNReal.ofReal (((ruinK n : ℝ) + 1) / (1 + (ruinL n) ^ (3 : ℕ))) := by
        rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul]
        congr 1
        rw [nsmul_eq_mul]
        push_cast
        ring
      have hstep : ((ruinK n : ℝ) + 1) / (1 + (ruinL n) ^ (3 : ℕ)) ≤
          (2 / (Real.log 2) ^ 2) * ((n : ℝ) ^ 2)⁻¹ :=
        ruin_bound_two n hL1 hell20
      calc P {ω | bad2 W ω n}
          ≤ P (⋃ k ∈ Finset.range (ruinK n + 1), G2 n k) := hmeas1
        _ ≤ ∑ k ∈ Finset.range (ruinK n + 1), P (G2 n k) := hmeas2
        _ ≤ ∑ _k ∈ Finset.range (ruinK n + 1),
              ENNReal.ofReal (1 / (1 + (ruinL n) ^ (3 : ℕ))) := hsum_bound
        _ = ENNReal.ofReal (((ruinK n : ℝ) + 1) / (1 + (ruinL n) ^ (3 : ℕ))) := hsum_const
        _ ≤ ENNReal.ofReal ((2 / (Real.log 2) ^ 2) * ((n : ℝ) ^ 2)⁻¹) :=
            ENNReal.ofReal_le_ofReal hstep
    · simp [B2, hn]
  have hBC1 : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ¬ bad1 W ω n := by
    have hsum : (∑' n, P (B1 n)) ≠ ∞ :=
      ne_top_of_le_ne_top summable_bound_one.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hB1_bound)
    have hbc := MeasureTheory.ae_eventually_notMem hsum
    filter_upwards [hbc] with ω hω
    filter_upwards [hω, eventually_ge_atTop N0] with n hn hnN
    have hn' : ω ∉ B1 n := hn
    simpa [B1, hnN] using hn'
  have hBC2 : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ¬ bad2 W ω n := by
    have hsum : (∑' n, P (B2 n)) ≠ ∞ :=
      ne_top_of_le_ne_top summable_bound_two.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hB2_bound)
    have hbc := MeasureTheory.ae_eventually_notMem hsum
    filter_upwards [hbc] with ω hω
    filter_upwards [hω, eventually_ge_atTop N0] with n hn hnN
    have hn' : ω ∉ B2 n := hn
    simpa [B2, hnN] using hn'
  have hP12 : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      let r : ℝ := ((2 : ℝ)⁻¹) ^ n
      let L := Real.log (1 / r)
      let K : ℕ := ⌊L / (Real.log L) ^ (3 : ℕ)⌋₊
      let a := fun k : ℕ => r * L ^ (10 * k)
      (∃ t : ℝ≥0, W t ω = -a K ∧ (t : ℝ) < r ^ (2 * (1 - 1 / Real.log L))) ∧
      (∀ k : ℕ, k ≤ K →
        ∃ t : ℝ≥0, IsLeast {s : ℝ≥0 | W s ω = -a k} t ∧
          ∀ s : ℝ≥0, s ≤ t → W s ω < a k * L ^ (3 : ℕ)) := by
    filter_upwards [hBC1, hBC2] with ω h1 h2
    filter_upwards [h1, h2] with n hn1 hn2
    dsimp only
    have hn1' : ∃ t : ℝ≥0, W t ω = -ruinA n (ruinK n) ∧ (t : ℝ) < ruinH n := by
      simpa only [bad1, not_not] using hn1
    have hn2' : ∀ k : ℕ, k ≤ ruinK n → good2 W ω n k := by
      simpa only [bad2, not_not] using hn2
    refine ⟨?_, ?_⟩
    · simpa only [ruinA, ruinK, ruinL, ruinR, ruinH, ruinEll] using hn1'
    · intro k hk
      have hk' := hn2' k hk
      simpa only [good2, ruinA, ruinK, ruinL, ruinR, ruinEll] using hk'
  have hP3 := hwin hW
  filter_upwards [hP3, hP12] with ω h3 h12
  filter_upwards [h3, h12] with n hn3 hn12
  dsimp only at hn3 hn12 ⊢
  exact ⟨hn12.1, ⟨hn12.2, hn3⟩⟩

end LevyMaps
