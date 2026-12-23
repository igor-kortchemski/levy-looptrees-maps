module

public import LevyMaps.Statements.Definitions
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.EReal.Inv

/-! # Upper bounds for the Minkowski dimensions from covering numbers -/

@[expose] public section

namespace LevyMaps

open Set Filter BlumenthalGetoor
open scoped NNReal ENNReal Topology

private lemma eps_nat_coe (n : ℕ) :
    ((4 * (2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ) = 4 * (1 / 2 : ℝ) ^ n := by
  rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv]
  norm_num

private lemma log_one_div_two_pow_mul_half_pow (k n : ℕ) :
    Real.log (1 / ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ n)) =
      ((n : ℝ) - (k : ℝ)) * Real.log 2 := by
  have h2pow : ∀ m : ℕ, (2 : ℝ) ^ m ≠ 0 := fun m => pow_ne_zero m (by norm_num)
  have hhalf : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    rw [one_div, inv_pow]
  have heq : 1 / ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ n) =
      (2 : ℝ) ^ n / (2 : ℝ) ^ k := by
    rw [hhalf]
    field_simp [h2pow n, h2pow k]
  rw [heq, Real.log_div (h2pow n) (h2pow k), Real.log_pow, Real.log_pow]
  ring

private lemma log_one_div_four_mul_half_pow (n : ℕ) :
    Real.log (1 / (4 * (1 / 2 : ℝ) ^ n)) = ((n : ℝ) - 2) * Real.log 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
  rw [h4]
  exact log_one_div_two_pow_mul_half_pow 2 n

private lemma log_one_div_eight_mul_half_pow (n : ℕ) :
    Real.log (1 / (8 * (1 / 2 : ℝ) ^ n)) = ((n : ℝ) - 3) * Real.log 2 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
  rw [h8]
  exact log_one_div_two_pow_mul_half_pow 3 n

private lemma exists_dyadic_interval {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 4) :
    ∃ n : ℕ, 4 * (1 / 2 : ℝ) ^ n ≤ ε ∧ ε < 8 * (1 / 2 : ℝ) ^ n := by
  have htend : Tendsto (fun n : ℕ => 4 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    simpa using h.const_mul 4
  have hex : ∃ n : ℕ, 4 * (1 / 2 : ℝ) ^ n ≤ ε := by
    obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hε0)).exists
    exact ⟨n, hn.le⟩
  classical
  let n := Nat.find hex
  have hspec : 4 * (1 / 2 : ℝ) ^ n ≤ ε := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0] at hspec
    norm_num at hspec
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hmin : ¬ (4 * (1 / 2 : ℝ) ^ k ≤ ε) := by
    have hklt : k < Nat.find hex := by
      have hn_eq : n = Nat.find hex := rfl
      rw [← hn_eq, hk]
      exact Nat.lt_succ_self k
    exact Nat.find_min hex hklt
  have hεup : ε < 4 * (1 / 2 : ℝ) ^ k := lt_of_not_ge hmin
  refine ⟨n, hspec, ?_⟩
  have hpow : 8 * (1 / 2 : ℝ) ^ n = 4 * (1 / 2 : ℝ) ^ k := by
    rw [hk, pow_succ]
    ring
  rw [hpow]
  exact hεup

private lemma log_one_div_ge_of_lt_eight_mul_half_pow (n : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < 8 * (1 / 2 : ℝ) ^ n) :
    ((n : ℝ) - 3) * Real.log 2 ≤ Real.log (1 / ε) := by
  have hbpos : 0 < 8 * (1 / 2 : ℝ) ^ n := by positivity
  have hinv : 1 / (8 * (1 / 2 : ℝ) ^ n) < 1 / ε :=
    one_div_lt_one_div_of_lt hε0 hε
  have hlog := Real.log_le_log (by positivity : 0 < 1 / (8 * (1 / 2 : ℝ) ^ n)) hinv.le
  rwa [log_one_div_eight_mul_half_pow n] at hlog

private lemma eventually_linear_le {A B : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, B ≤ (n : ℝ) * A := by
  obtain ⟨N, hN⟩ := exists_nat_gt (B / A)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : B / A < (n : ℝ) := lt_of_lt_of_le hN hNn
  have hmul : B < (n : ℝ) * A := (div_lt_iff₀ hA).mp hlt
  exact hmul.le

private lemma log_lower_C (M c δ : ℝ) (hM : 0 < M) (n : ℕ) :
    Real.log (M * (2 : ℝ) ^ ((n : ℝ) * δ) * ((2 : ℝ) ^ (n + 1)) ^ c) =
      Real.log M + (((n : ℝ) * δ + ((n : ℝ) + 1) * c) * Real.log 2) := by
  have h2δ_ne : (2 : ℝ) ^ ((n : ℝ) * δ) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  have h2pow_pos : 0 < (2 : ℝ) ^ (n + 1) := pow_pos (by norm_num) _
  have h2pow_c_ne : ((2 : ℝ) ^ (n + 1)) ^ c ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos h2pow_pos _)
  rw [Real.log_mul (mul_ne_zero (ne_of_gt hM) h2δ_ne) h2pow_c_ne,
    Real.log_mul (ne_of_gt hM) h2δ_ne, Real.log_rpow h2pow_pos c,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2) ((n : ℝ) * δ), Real.log_pow]
  push_cast
  ring

private lemma eventually_log_lower_C_le (M c δ η : ℝ) (hM : 0 < M) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (M * (2 : ℝ) ^ ((n : ℝ) * δ) * ((2 : ℝ) ^ (n + 1)) ^ c) ≤
        ((n : ℝ) - 2) * Real.log 2 * (c + δ + η) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < η * Real.log 2 := mul_pos hη hL
  have hlin : ∀ᶠ n : ℕ in atTop,
      Real.log M + (2 * (c + δ + η) + c) * Real.log 2 ≤
        (n : ℝ) * (η * Real.log 2) := eventually_linear_le hA
  filter_upwards [hlin] with n hn
  rw [log_lower_C M c δ hM n]
  have harith :
      ((n : ℝ) - 2) * Real.log 2 * (c + δ + η) -
        (Real.log M + (((n : ℝ) * δ + ((n : ℝ) + 1) * c) * Real.log 2)) =
      (n : ℝ) * (η * Real.log 2) -
        (Real.log M + (2 * (c + δ + η) + c) * Real.log 2) := by
    ring
  have hgoal : 0 ≤ ((n : ℝ) - 2) * Real.log 2 * (c + δ + η) -
        (Real.log M + (((n : ℝ) * δ + ((n : ℝ) + 1) * c) * Real.log 2)) := by
    rw [harith]
    linarith
  exact sub_nonneg.mp hgoal

private lemma eventually_log_upper_C_le (c δ η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      Real.log ((2 : ℝ) ^ ((n : ℝ) * (c + δ))) ≤
        ((n : ℝ) - 3) * Real.log 2 * (c + δ + η) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < η * Real.log 2 := mul_pos hη hL
  have hlin : ∀ᶠ n : ℕ in atTop,
      3 * (c + δ + η) * Real.log 2 ≤ (n : ℝ) * (η * Real.log 2) :=
    eventually_linear_le hA
  filter_upwards [hlin] with n hn
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have harith :
      ((n : ℝ) - 3) * Real.log 2 * (c + δ + η) -
        (((n : ℝ) * (c + δ)) * Real.log 2) =
      (n : ℝ) * (η * Real.log 2) -
        3 * (c + δ + η) * Real.log 2 := by
    ring
  have hgoal : 0 ≤ ((n : ℝ) - 3) * Real.log 2 * (c + δ + η) -
        (((n : ℝ) * (c + δ)) * Real.log 2) := by
    rw [harith]
    linarith
  exact sub_nonneg.mp hgoal

private lemma boxRatio_le_of_coveringNumber_le_log_ge {E : Type*}
    [PseudoEMetricSpace E] (A : Set E) {ε : ℝ≥0} {C D a : ℝ}
    (hC : 0 < C) (hD : 0 < D) (ha : 0 ≤ a)
    (hlog : D ≤ Real.log (1 / (ε : ℝ)))
    (hN : (Metric.coveringNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal C)
    (hC_le : Real.log C ≤ D * a) :
    boxRatio A ε ≤ (a : EReal) := by
  have hdenpos : 0 < Real.log (1 / (ε : ℝ)) := lt_of_lt_of_le hD hlog
  have hnum : ENNReal.log (Metric.coveringNumber ε A : ℝ≥0∞) ≤ (Real.log C : EReal) := by
    calc
      ENNReal.log (Metric.coveringNumber ε A : ℝ≥0∞)
          ≤ ENNReal.log (ENNReal.ofReal C) := ENNReal.log_le_log hN
      _ = (Real.log C : EReal) := ENNReal.log_ofReal_of_pos hC
  have hquot : boxRatio A ε ≤
      (Real.log C : EReal) / (Real.log (1 / (ε : ℝ)) : EReal) := by
    unfold boxRatio
    exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hdenpos.le) hnum
  have hright : (Real.log C : EReal) /
      (Real.log (1 / (ε : ℝ)) : EReal) ≤ (a : EReal) := by
    rw [EReal.div_le_iff_le_mul (EReal.coe_pos.mpr hdenpos) (EReal.coe_ne_top _)]
    have hreal : Real.log C ≤ Real.log (1 / (ε : ℝ)) * a := by
      calc
        Real.log C ≤ D * a := hC_le
        _ ≤ Real.log (1 / (ε : ℝ)) * a := mul_le_mul_of_nonneg_right hlog ha
    calc
      (Real.log C : EReal)
          ≤ (Real.log (1 / (ε : ℝ)) * a : ℝ) := EReal.coe_le_coe_iff.mpr hreal
      _ = (Real.log (1 / (ε : ℝ)) : EReal) * (a : EReal) := by rw [EReal.coe_mul]
  exact hquot.trans hright

theorem minkowskiDim_le_of_coveringNumber_le {E : Type*} [PseudoEMetricSpace E] (A : Set E)
    {psi : ℝ → ℝ} {L : ℝ} (hmono : MonotoneOn psi (Ici L)) (hpos : ∀ᶠ l in atTop, 0 < psi l)
    (hupper : (upperExponents psi).Nonempty) (hlower : BddAbove (lowerExponents psi))
    (hcover : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) A : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (n * δ) * psi ((2 : ℝ) ^ n))) :
    lowerMinkowskiDim A ≤ (lowerIndex psi : EReal) ∧
      upperMinkowskiDim A ≤ (upperIndex psi : EReal) := by
  have lower_aux : ∀ c : ℝ, lowerIndex psi < c →
      ∀ z : ℝ, c < z → lowerMinkowskiDim A ≤ (z : EReal) := by
    intro c hc z hz
    have h0le_lowerIndex : 0 ≤ lowerIndex psi := by
      by_cases hne : (lowerExponents psi).Nonempty
      · obtain ⟨a, ha⟩ := hne
        exact ha.1.trans (le_csSup hlower ha)
      · rw [lowerIndex, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    have hc0 : 0 < c := lt_of_le_of_lt h0le_lowerIndex hc
    let δ : ℝ := (z - c) / 4
    let η : ℝ := (z - c) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hη : 0 < η := by dsimp [η]; linarith
    have ha_nonneg : 0 ≤ c + δ + η := by dsimp [δ, η]; linarith [hc0.le]
    have ha_le : c + δ + η ≤ z := by dsimp [δ, η]; linarith
    have hc_notin : c ∉ lowerExponents psi := notMem_of_csSup_lt hc hlower
    have hnotT : ¬ Tendsto (fun x : ℝ => x ^ (-c) * psi x) atTop atTop := by
      intro hT
      exact hc_notin ⟨hc0.le, hT⟩
    rw [Filter.tendsto_atTop, not_forall] at hnotT
    obtain ⟨B, hBfreq⟩ := hnotT
    rw [not_eventually] at hBfreq
    have hBlt : ∃ᶠ x : ℝ in atTop, x ^ (-c) * psi x < B :=
      hBfreq.mono fun x hx => not_le.mp hx
    let M : ℝ := max B 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hMgeB : B ≤ M := le_max_left B 1
    let T : ℝ := max 1 (2 * max L 1)
    have hψ_freq : ∃ᶠ x : ℝ in atTop, T ≤ x ∧ psi x ≤ M * x ^ c := by
      have hev : ∀ᶠ x : ℝ in atTop, T ≤ x ∧ 0 < x :=
        (eventually_ge_atTop T).and (eventually_gt_atTop 0)
      refine (hBlt.and_eventually hev).mono ?_
      rintro x ⟨hfx, hTx, hxpos⟩
      have hxcpos : 0 < x ^ c := Real.rpow_pos_of_pos hxpos c
      have hmul : (x ^ (-c) * psi x) * x ^ c < B * x ^ c :=
        mul_lt_mul_of_pos_right hfx hxcpos
      have hxprod : x ^ (-c) * x ^ c = 1 := by
        rw [← Real.rpow_add hxpos, neg_add_cancel, Real.rpow_zero]
      have hleft : (x ^ (-c) * psi x) * x ^ c = psi x := by
        calc
          (x ^ (-c) * psi x) * x ^ c = (x ^ (-c) * x ^ c) * psi x := by ring
          _ = psi x := by rw [hxprod, one_mul]
      have hpsi_lt : psi x < B * x ^ c := by rwa [hleft] at hmul
      have hBMmul : B * x ^ c ≤ M * x ^ c :=
        mul_le_mul_of_nonneg_right hMgeB hxcpos.le
      exact ⟨hTx, hpsi_lt.le.trans hBMmul⟩
    have hψ_n_freq : ∃ᶠ n : ℕ in atTop,
        psi ((2 : ℝ) ^ n) ≤ M * ((2 : ℝ) ^ (n + 1)) ^ c := by
      rw [frequently_atTop]
      intro N
      have hNev : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ^ N ≤ x :=
        eventually_ge_atTop _
      obtain ⟨x, hψx, h2N_le_x⟩ := (hψ_freq.and_eventually hNev).exists
      have hT1 : (1 : ℝ) ≤ T := le_max_left _ _
      have hT21 : 2 * max L 1 ≤ T := le_max_right _ _
      have hx1 : (1 : ℝ) ≤ x := le_trans hT1 hψx.1
      have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have hlognonneg : 0 ≤ Real.logb 2 x :=
        Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx1
      let n : ℕ := Nat.floor (Real.logb 2 x)
      have hlog_ge : (n : ℝ) ≤ Real.logb 2 x := Nat.floor_le hlognonneg
      have h2n_le_x : (2 : ℝ) ^ n ≤ x := by
        have h := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hxpos).mp hlog_ge
        simpa only [Real.rpow_natCast] using h
      have hlog_lt : Real.logb 2 x < (n : ℝ) + 1 := by
        simpa only [n] using Nat.lt_floor_add_one (Real.logb 2 x)
      have h2n_succ_gt : x < (2 : ℝ) ^ (n + 1) := by
        have h := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hxpos).mp hlog_lt
        have hexp : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rwa [hexp, Real.rpow_natCast] at h
      have hpow_succ : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by
        rw [pow_succ]
        ring
      have hmaxL_lt : max L 1 < (2 : ℝ) ^ n := by
        have hTx21 : 2 * max L 1 ≤ x := le_trans hT21 hψx.1
        linarith [hTx21, h2n_succ_gt, hpow_succ]
      have hL2n : L ≤ (2 : ℝ) ^ n :=
        le_of_lt (lt_of_le_of_lt (le_max_left L 1) hmaxL_lt)
      have hLx : L ≤ x := le_trans hL2n h2n_le_x
      have hpsi2n_le_x : psi ((2 : ℝ) ^ n) ≤ psi x := hmono hL2n hLx h2n_le_x
      have hx_pow_le : x ^ c ≤ ((2 : ℝ) ^ (n + 1)) ^ c :=
        Real.rpow_le_rpow hxpos.le h2n_succ_gt.le hc0.le
      have hpsi_bound : psi ((2 : ℝ) ^ n) ≤ M * ((2 : ℝ) ^ (n + 1)) ^ c := by
        calc
          psi ((2 : ℝ) ^ n) ≤ psi x := hpsi2n_le_x
          _ ≤ M * x ^ c := hψx.2
          _ ≤ M * ((2 : ℝ) ^ (n + 1)) ^ c :=
            mul_le_mul_of_nonneg_left hx_pow_le hMpos.le
      have hNlog : (N : ℝ) ≤ Real.logb 2 x := by
        have h2N_cast : (2 : ℝ) ^ N = (2 : ℝ) ^ (N : ℝ) :=
          (Real.rpow_natCast 2 N).symm
        rw [h2N_cast] at h2N_le_x
        exact (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hxpos).mpr h2N_le_x
      have hn_ge_N : N ≤ n := by
        simpa only [n] using Nat.le_floor hNlog
      exact ⟨n, hn_ge_N, hpsi_bound⟩
    have hbound_freq : ∃ᶠ n : ℕ in atTop,
        (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) A : ℝ≥0∞) ≤
          ENNReal.ofReal (M * (2 : ℝ) ^ ((n : ℝ) * δ) * ((2 : ℝ) ^ (n + 1)) ^ c) := by
      refine (hψ_n_freq.and_eventually (hcover δ hδ)).mono ?_
      rintro n ⟨hpsi, hN⟩
      calc
        (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) A : ℝ≥0∞)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * δ) * psi ((2 : ℝ) ^ n)) := hN
        _ ≤ ENNReal.ofReal
              (M * (2 : ℝ) ^ ((n : ℝ) * δ) * ((2 : ℝ) ^ (n + 1)) ^ c) := by
              apply ENNReal.ofReal_le_ofReal
              calc
                (2 : ℝ) ^ ((n : ℝ) * δ) * psi ((2 : ℝ) ^ n)
                    ≤ (2 : ℝ) ^ ((n : ℝ) * δ) *
                        (M * ((2 : ℝ) ^ (n + 1)) ^ c) :=
                      mul_le_mul_of_nonneg_left hpsi
                        (Real.rpow_pos_of_pos (by norm_num) _).le
                _ = M * (2 : ℝ) ^ ((n : ℝ) * δ) * ((2 : ℝ) ^ (n + 1)) ^ c := by ring
    let D : ℕ → ℝ := fun n => ((n : ℝ) - 2) * Real.log 2
    have hDpos_ev : ∀ᶠ n : ℕ in atTop, 0 < D n := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      dsimp only [D]
      have : 0 < (n : ℝ) - 2 := by linarith
      exact mul_pos this hlog2
    have hCpos : ∀ n : ℕ, 0 < M * (2 : ℝ) ^ ((n : ℝ) * δ) * ((2 : ℝ) ^ (n + 1)) ^ c := by
      intro n
      exact mul_pos (mul_pos hMpos (Real.rpow_pos_of_pos (by norm_num) _))
        (Real.rpow_pos_of_pos (pow_pos (by norm_num) _) _)
    have hall_freq : ∃ᶠ n : ℕ in atTop,
        0 < D n ∧
          Real.log (M * (2 : ℝ) ^ ((n : ℝ) * δ) * ((2 : ℝ) ^ (n + 1)) ^ c) ≤
            D n * (c + δ + η) ∧
          (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) A : ℝ≥0∞) ≤
            ENNReal.ofReal (M * (2 : ℝ) ^ ((n : ℝ) * δ) * ((2 : ℝ) ^ (n + 1)) ^ c) := by
      refine (hbound_freq.and_eventually
        (hDpos_ev.and (eventually_log_lower_C_le M c δ η hMpos hη))).mono ?_
      rintro n ⟨hN, hD, hlogC⟩
      exact ⟨hD, hlogC, hN⟩
    have hratio_n_freq : ∃ᶠ n : ℕ in atTop,
        boxRatio A (4 * (2 : ℝ≥0)⁻¹ ^ n) ≤ ((c + δ + η : ℝ) : EReal) := by
      refine hall_freq.mono ?_
      rintro n ⟨hDposn, hlogCn, hNεn⟩
      have hCposn : 0 < M * (2 : ℝ) ^ ((n : ℝ) * δ) * ((2 : ℝ) ^ (n + 1)) ^ c :=
        hCpos n
      have hlog_ge : D n ≤
          Real.log (1 / (((4 * (2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ))) := by
        dsimp only [D]
        rw [eps_nat_coe n]
        exact (log_one_div_four_mul_half_pow n).ge
      exact boxRatio_le_of_coveringNumber_le_log_ge A (hC := hCposn) (hD := hDposn)
        (ha := ha_nonneg) hlog_ge hNεn hlogCn
    have hε_tendsto : Tendsto (fun n : ℕ => (4 * (2 : ℝ≥0)⁻¹ ^ n : ℝ≥0)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hpow : Tendsto (fun n : ℕ => (2 : ℝ≥0)⁻¹ ^ n) atTop (𝓝 0) :=
          NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        simpa using hpow.const_mul (4 : ℝ≥0)
      · exact Eventually.of_forall fun n => by
          change (0 : ℝ≥0) < 4 * (2 : ℝ≥0)⁻¹ ^ n
          positivity
    have hfreq_ε : ∃ᶠ ε : ℝ≥0 in 𝓝[>] (0 : ℝ≥0),
        boxRatio A ε ≤ ((c + δ + η : ℝ) : EReal) :=
      hε_tendsto.frequently hratio_n_freq
    have hliminf : lowerMinkowskiDim A ≤ ((c + δ + η : ℝ) : EReal) :=
      liminf_le_of_frequently_le' hfreq_ε
    exact hliminf.trans (EReal.coe_le_coe_iff.mpr ha_le)
  have upper_aux : ∀ c : ℝ, upperIndex psi < c →
      ∀ z : ℝ, c < z → upperMinkowskiDim A ≤ (z : EReal) := by
    intro c hc z hz
    have h0le_upperIndex : 0 ≤ upperIndex psi :=
      le_csInf hupper fun a ha => ha.1
    have hc0 : 0 < c := lt_of_le_of_lt h0le_upperIndex hc
    let δ : ℝ := (z - c) / 4
    let η : ℝ := (z - c) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hη : 0 < η := by dsimp [η]; linarith
    have ha_nonneg : 0 ≤ c + δ + η := by dsimp [δ, η]; linarith [hc0.le]
    have ha_le : c + δ + η ≤ z := by dsimp [δ, η]; linarith
    obtain ⟨s, hs_mem, hsc⟩ := exists_lt_of_csInf_lt hupper hc
    obtain ⟨_, hlim⟩ := hs_mem
    have hlim1 : ∀ᶠ x : ℝ in atTop, x ^ (-s) * psi x < 1 :=
      hlim.eventually (Iio_mem_nhds zero_lt_one)
    have hpsi_le : ∀ᶠ x : ℝ in atTop, psi x ≤ x ^ c := by
      filter_upwards [hlim1, hpos, eventually_ge_atTop (1 : ℝ)] with x hfx hposx hx1
      have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
      have hxs_pos : 0 < x ^ s := Real.rpow_pos_of_pos hxpos s
      have hmul : (x ^ (-s) * psi x) * x ^ s < 1 * x ^ s :=
        mul_lt_mul_of_pos_right hfx hxs_pos
      have hxprod : x ^ (-s) * x ^ s = 1 := by
        rw [← Real.rpow_add hxpos, neg_add_cancel, Real.rpow_zero]
      have hleft : (x ^ (-s) * psi x) * x ^ s = psi x := by
        calc
          (x ^ (-s) * psi x) * x ^ s = (x ^ (-s) * x ^ s) * psi x := by ring
          _ = psi x := by rw [hxprod, one_mul]
      have hpsi_lt : psi x < x ^ s := by
        rw [hleft] at hmul
        simpa using hmul
      exact hpsi_lt.le.trans (Real.rpow_le_rpow_of_exponent_le hx1 hsc.le)
    have hpowTend : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    have hN_ev : ∀ᶠ n : ℕ in atTop,
        (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) A : ℝ≥0∞) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * (c + δ))) := by
      filter_upwards [hcover δ hδ, hpowTend.eventually hpsi_le] with n hN hpsi
      have hprod_eq : (2 : ℝ) ^ ((n : ℝ) * δ) * ((2 : ℝ) ^ n) ^ c =
          (2 : ℝ) ^ ((n : ℝ) * (c + δ)) := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) n c,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      calc
        (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) A : ℝ≥0∞)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * δ) * psi ((2 : ℝ) ^ n)) := hN
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * δ) * ((2 : ℝ) ^ n) ^ c) := by
              apply ENNReal.ofReal_le_ofReal
              exact mul_le_mul_of_nonneg_left hpsi
                (Real.rpow_pos_of_pos (by norm_num) _).le
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * (c + δ))) := by rw [hprod_eq]
    let C : ℕ → ℝ := fun n => (2 : ℝ) ^ ((n : ℝ) * (c + δ))
    let D : ℕ → ℝ := fun n => ((n : ℝ) - 3) * Real.log 2
    have hDpos_ev : ∀ᶠ n : ℕ in atTop, 0 < D n := by
      filter_upwards [eventually_ge_atTop 4] with n hn
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      dsimp only [D]
      have : 0 < (n : ℝ) - 3 := by linarith
      exact mul_pos this hlog2
    have hall_ev : ∀ᶠ n : ℕ in atTop,
        0 < D n ∧ Real.log (C n) ≤ D n * (c + δ + η) ∧
          (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) A : ℝ≥0∞) ≤ ENNReal.ofReal (C n) := by
      filter_upwards [hDpos_ev, eventually_log_upper_C_le c δ η hη, hN_ev] with n hD hlogC hN
      exact ⟨hD, hlogC, hN⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hall_ev
    have hε_ev : ∀ᶠ ε : ℝ≥0 in 𝓝[>] (0 : ℝ≥0),
        boxRatio A ε ≤ ((c + δ + η : ℝ) : EReal) := by
      let T : ℝ≥0 := 4 * (2 : ℝ≥0)⁻¹ ^ N
      have hTpos : 0 < T := by dsimp [T]; positivity
      have hsmall : ∀ᶠ ε : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), ε < min 1 T :=
        nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one hTpos))
      have hpos_ev : ∀ᶠ ε : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), (0 : ℝ≥0) < ε := self_mem_nhdsWithin
      filter_upwards [hsmall, hpos_ev] with ε hεsmall hεpos_nn
      have hεpos : 0 < (ε : ℝ) := by exact_mod_cast hεpos_nn
      have hε4 : (ε : ℝ) < 4 := by
        have hlt1 : ε < 1 := lt_of_lt_of_le hεsmall (min_le_left _ _)
        have hlt1r : (ε : ℝ) < 1 := by exact_mod_cast hlt1
        linarith
      obtain ⟨n, h4n, h8n⟩ := exists_dyadic_interval hεpos hε4
      have hltT : ε < T := lt_of_lt_of_le hεsmall (min_le_right _ _)
      have hε_lt_thresh : (ε : ℝ) < 4 * (1 / 2 : ℝ) ^ N := by
        rw [← eps_nat_coe N]
        exact_mod_cast hltT
      have hn_gt_N : N < n := by
        have hleft : (1 / 2 : ℝ) ^ n ≤ (ε : ℝ) / 4 := by linarith
        have hright : (ε : ℝ) / 4 < (1 / 2 : ℝ) ^ N := by linarith
        exact (pow_lt_pow_iff_right_of_lt_one₀
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mp
          (lt_of_le_of_lt hleft hright)
      have hn_ge_N : N ≤ n := hn_gt_N.le
      have hDpos : 0 < D n := (hN n hn_ge_N).1
      have hC_le : Real.log (C n) ≤ D n * (c + δ + η) := (hN n hn_ge_N).2.1
      have hNεn : (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) A : ℝ≥0∞) ≤
          ENNReal.ofReal (C n) := (hN n hn_ge_N).2.2
      have hεn_le_ε : (4 * (2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) ≤ ε := by
        rw [← NNReal.coe_le_coe]
        rw [eps_nat_coe n]
        exact h4n
      have hNmono : Metric.coveringNumber ε A ≤
          Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) A :=
        Metric.coveringNumber_anti hεn_le_ε
      have hNε : (Metric.coveringNumber ε A : ℝ≥0∞) ≤ ENNReal.ofReal (C n) := by
        have hmono' : (Metric.coveringNumber ε A : ℝ≥0∞) ≤
            (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) A : ℝ≥0∞) := by
          exact_mod_cast hNmono
        exact hmono'.trans hNεn
      have hlog_ge : D n ≤ Real.log (1 / (ε : ℝ)) := by
        dsimp only [D]
        exact log_one_div_ge_of_lt_eight_mul_half_pow n hεpos h8n
      have hCpos : 0 < C n := Real.rpow_pos_of_pos (by norm_num) _
      exact boxRatio_le_of_coveringNumber_le_log_ge A (hC := hCpos) (hD := hDpos)
        (ha := ha_nonneg) hlog_ge hNε hC_le
    have hlimsup : upperMinkowskiDim A ≤ ((c + δ + η : ℝ) : EReal) :=
      limsup_le_of_le (by isBoundedDefault) hε_ev
    exact hlimsup.trans (EReal.coe_le_coe_iff.mpr ha_le)
  constructor
  · apply EReal.le_of_forall_lt_iff_le.mp
    intro c hc
    have hc' : lowerIndex psi < c := EReal.coe_lt_coe_iff.mp hc
    apply EReal.le_of_forall_lt_iff_le.mp
    intro z hz
    exact lower_aux c hc' z (EReal.coe_lt_coe_iff.mp hz)
  · apply EReal.le_of_forall_lt_iff_le.mp
    intro c hc
    have hc' : upperIndex psi < c := EReal.coe_lt_coe_iff.mp hc
    apply EReal.le_of_forall_lt_iff_le.mp
    intro z hz
    exact upper_aux c hc' z (EReal.coe_lt_coe_iff.mp hz)

end LevyMaps
