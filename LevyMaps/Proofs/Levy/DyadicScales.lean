module

public import LevyMaps.Proofs.Levy.ExponentGrowth
public import LevyMaps.Proofs.Levy.Record

/-! # Widths of records and passage times at all small dyadic scales -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod Set Filter
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}

private lemma tendsto_two_rpow_nat_mul_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * a)) atTop atTop := by
  have hbase : (1 : ℝ) < (2 : ℝ) ^ a := Real.one_lt_rpow (by norm_num) ha
  have hlim := tendsto_pow_atTop_atTop_of_one_lt hbase
  refine hlim.congr' ?_
  filter_upwards with n
  rw [show (n : ℝ) * a = a * (n : ℝ) by ring]
  rw [Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

private lemma summable_two_rpow_neg_nat_mul {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (-((n : ℝ) * a))) := by
  let r : ℝ := (2 : ℝ) ^ (-a)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt_one : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos ha)
  have hgeom : Summable fun n : ℕ => r ^ n :=
    summable_geometric_of_lt_one hr_pos.le hr_lt_one
  refine hgeom.congr fun n => ?_
  dsimp only [r]
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Almost surely, for all large `n`, the records have width at least `2^{-n}` once the running
supremum exceeds `2^{-n(1-δ/2)}`, and this happens before time `K`. The hypothesis `hkey` is the
estimate on the width of records. -/
theorem ae_eventually_le_recordWidth
    (hsup : ∀ K : ℝ≥0, 0 < K → ∀ᵐ ω ∂P, 0 < runSup (X ω) K) {C x₀ : ℝ} (hx₀ : 0 < x₀)
    (hkey : ∀ (K : ℝ≥0) (x κ : ℝ), 0 < x → x ≤ x₀ → 0 < κ → κ ≤ 1 / 16 →
      P {ω | ∃ s ≤ K, x < runSup (X ω) s ∧ recordWidth (X ω) s ≤ κ * x} ≤
        ENNReal.ofReal (C * Real.sqrt κ))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {K : ℝ≥0} (hK : 0 < K) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(n * (1 - δ / 2))) < runSup (X ω) K ∧
        ∀ s ≤ K, (2 : ℝ) ^ (-(n * (1 - δ / 2))) < runSup (X ω) s →
          (2 : ℝ) ^ (-(n : ℝ)) ≤ recordWidth (X ω) s := by
  let x : ℕ → ℝ := fun n => (2 : ℝ) ^ (-((n : ℝ) * (1 - δ / 2)))
  let κ : ℕ → ℝ := fun n => (2 : ℝ) ^ (-((n : ℝ) * (δ / 2)))
  let q : ℕ → ℝ := fun n => (2 : ℝ) ^ (-((n : ℝ) * (δ / 4)))
  have hx_pos (n : ℕ) : 0 < x n := by dsimp only [x]; positivity
  have hκ_pos (n : ℕ) : 0 < κ n := by dsimp only [κ]; positivity
  have hκx (n : ℕ) : κ n * x n = (2 : ℝ) ^ (-(n : ℝ)) := by
    dsimp only [κ, x]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hsqrt (n : ℕ) : Real.sqrt (κ n) = q n := by
    dsimp only [κ, q]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hxlim : Tendsto x atTop (nhds 0) := by
    have ha : 0 < 1 - δ / 2 := by linarith
    have hsum : Summable (fun n : ℕ => (2 : ℝ) ^ (-((n : ℝ) * (1 - δ / 2)))) :=
      summable_two_rpow_neg_nat_mul ha
    exact hsum.tendsto_atTop_zero
  have hκlim : Tendsto κ atTop (nhds 0) := by
    have ha : 0 < δ / 2 := by linarith
    have hsum : Summable (fun n : ℕ => (2 : ℝ) ^ (-((n : ℝ) * (δ / 2)))) :=
      summable_two_rpow_neg_nat_mul ha
    exact hsum.tendsto_atTop_zero
  have hx_event : ∀ᶠ n in atTop, x n ≤ x₀ :=
    ((tendsto_order.1 hxlim).2 x₀ hx₀).mono fun _ h => h.le
  have hκ_event : ∀ᶠ n in atTop, κ n ≤ 1 / 16 :=
    ((tendsto_order.1 hκlim).2 (1 / 16) (by norm_num)).mono fun _ h => h.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_event.and hκ_event)
  let E : ℕ → Set Ω := fun n => if N ≤ n then
    {ω | ∃ s ≤ K, x n < runSup (X ω) s ∧ recordWidth (X ω) s ≤ κ n * x n} else ∅
  have hE_bound (n : ℕ) : P (E n) ≤ ENNReal.ofReal (max C 0 * q n) := by
    dsimp only [E]
    split_ifs with hn
    · calc
        P {ω | ∃ s ≤ K, x n < runSup (X ω) s ∧ recordWidth (X ω) s ≤ κ n * x n}
            ≤ ENNReal.ofReal (C * Real.sqrt (κ n)) :=
          hkey K (x n) (κ n) (hx_pos n) (hN n hn).1 (hκ_pos n) (hN n hn).2
        _ = ENNReal.ofReal (C * q n) := by rw [hsqrt]
        _ ≤ ENNReal.ofReal (max C 0 * q n) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by dsimp only [q]; positivity)
    · simp
  have hE (n : ℕ) : P (E n) ≤ ENNReal.ofReal (max C 0 * q n) :=
    (le_min prob_le_one (hE_bound n)).trans (min_le_right _ _)
  have hq_sum : Summable q := summable_two_rpow_neg_nat_mul (by linarith)
  have hsum : (∑' n, P (E n)) ≠ ∞ :=
    ne_top_of_le_ne_top (hq_sum.mul_left (max C 0)).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum hE)
  change ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
    x n < runSup (X ω) K ∧ ∀ s ≤ K, x n < runSup (X ω) s →
      (2 : ℝ) ^ (-(n : ℝ)) ≤ recordWidth (X ω) s
  filter_upwards [ae_eventually_notMem hsum, hsup K hK] with ω hω hSK
  have hxK : ∀ᶠ n in atTop, x n < runSup (X ω) K := (tendsto_order.1 hxlim).2 _ hSK
  filter_upwards [hω, hxK, eventually_ge_atTop N] with n hn hxnK hnN
  refine ⟨hxnK, ?_⟩
  intro s hsK hxs
  by_contra! h
  apply hn
  simp only [E, hnN, ↓reduceIte, Set.mem_ofPred_eq]
  exact ⟨s, hsK, hxs, by simpa only [hκx] using h.le⟩

/-- Almost surely, for all large `n`, the path goes below `-2 · 2^{-n(1-δ/2)}` before time
`1 / ψ(2^{n(1-δ)})`. The hypothesis `hpass` is the bound on passage times. -/
theorem ae_eventually_exists_lt (hT : T.Admissible)
    (hpass : ∀ l x : ℝ, 0 < l → 0 < T.psi l → 0 < x → ∀ v : ℝ≥0,
      P {ω | ∀ s ≤ v, -x ≤ DLoc.eval s (X ω)} ≤
        ENNReal.ofReal (1 - Real.exp (-l * x) + Real.exp (-T.psi l * v)))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∃ s : ℝ≥0,
      (s : ℝ) ≤ (T.psi ((2 : ℝ) ^ (n * (1 - δ))))⁻¹ ∧
        DLoc.eval s (X ω) < -(2 * (2 : ℝ) ^ (-(n * (1 - δ / 2)))) := by
  let x : ℕ → ℝ := fun n => (2 : ℝ) ^ (-((n : ℝ) * (1 - δ / 2)))
  let a : ℕ → ℝ := fun n => (2 : ℝ) ^ ((n : ℝ) * (1 - δ))
  let l : ℕ → ℝ := fun n => (2 : ℝ) ^ ((n : ℝ) * (1 - 3 * δ / 4)) / 2
  let c : ℕ → ℝ := fun n => (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) / 2
  let q : ℕ → ℝ := fun n => (2 : ℝ) ^ (-((n : ℝ) * (δ / 4)))
  let v : ℕ → ℝ≥0 := fun n => Real.toNNReal (T.psi (a n))⁻¹
  have hlx (n : ℕ) : l n * (2 * x n) = q n := by
    dsimp only [l, x, q]
    calc
      (2 : ℝ) ^ ((n : ℝ) * (1 - 3 * δ / 4)) / 2 *
          (2 * (2 : ℝ) ^ (-((n : ℝ) * (1 - δ / 2)))) =
          (2 : ℝ) ^ ((n : ℝ) * (1 - 3 * δ / 4)) *
            (2 : ℝ) ^ (-((n : ℝ) * (1 - δ / 2))) := by ring
      _ = (2 : ℝ) ^ ((n : ℝ) * (1 - 3 * δ / 4) +
            -((n : ℝ) * (1 - δ / 2))) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = (2 : ℝ) ^ (-((n : ℝ) * (δ / 4))) := by congr 1; ring
  have hca (n : ℕ) : c n * a n = l n := by
    dsimp only [c, a, l]
    calc
      (2 : ℝ) ^ ((n : ℝ) * (δ / 4)) / 2 * (2 : ℝ) ^ ((n : ℝ) * (1 - δ)) =
          ((2 : ℝ) ^ ((n : ℝ) * (δ / 4)) * (2 : ℝ) ^ ((n : ℝ) * (1 - δ))) / 2 := by ring
      _ = (2 : ℝ) ^ ((n : ℝ) * (δ / 4) + (n : ℝ) * (1 - δ)) / 2 := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = (2 : ℝ) ^ ((n : ℝ) * (1 - 3 * δ / 4)) / 2 := by congr 2; ring
  obtain ⟨L, hL, hψ_pos, hψ_mono⟩ := exists_psi_pos_strictMonoOn hT
  have ha_lim : Tendsto a atTop atTop := tendsto_two_rpow_nat_mul_atTop (by linarith)
  have hc_lim : Tendsto c atTop atTop := by
    exact (tendsto_two_rpow_nat_mul_atTop (a := δ / 4) (by linarith)).atTop_div_const (by norm_num)
  have hr : (1 : ℝ) < (2 : ℝ) ^ (δ / 4) := Real.one_lt_rpow (by norm_num) (by linarith)
  have hc_event : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ c n := by
    have hsmall := (isLittleO_coe_const_pow_of_one_lt (R := ℝ) hr).bound
      (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hsmall] with n hn
    have hpow_nonneg : 0 ≤ ((2 : ℝ) ^ (δ / 4)) ^ n :=
      pow_nonneg (Real.rpow_nonneg (by norm_num) _) _
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity), abs_of_nonneg hpow_nonneg] at hn
    dsimp only [c]
    rw [show (n : ℝ) * (δ / 4) = (δ / 4) * (n : ℝ) by ring,
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hparams : ∀ᶠ n in atTop, L ≤ a n ∧ 1 ≤ c n ∧ (n : ℝ) ≤ c n := by
    filter_upwards [ha_lim.eventually_ge_atTop L, hc_lim.eventually_ge_atTop 1,
      hc_event] with n hnL hn1 hnn
    exact ⟨hnL, hn1, hnn⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hparams
  have hq_sum : Summable q := summable_two_rpow_neg_nat_mul (by linarith)
  have hexp_sum : Summable (fun n : ℕ => Real.exp (-c n)) := by
    let f : ℕ → ℝ := fun n => if N ≤ n then Real.exp (-c n) else Real.exp (-(n : ℝ))
    have hf : Summable f := by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) Real.summable_exp_neg_nat
      · dsimp only [f]
        positivity
      · dsimp only [f]
        split_ifs with hn
        · exact Real.exp_le_exp.mpr (neg_le_neg (hN n hn).2.2)
        · exact le_rfl
    refine hf.congr_atTop ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [f, hn, ↓reduceIte]
  let E : ℕ → Set Ω := fun n => if N ≤ n then
    {ω | ∀ s ≤ v n, -(2 * x n) ≤ DLoc.eval s (X ω)} else ∅
  have hE_bound (n : ℕ) : P (E n) ≤ ENNReal.ofReal (q n + Real.exp (-c n)) := by
    dsimp only [E]
    split_ifs with hn
    · have hψa : 0 < T.psi (a n) := hψ_pos (a n) (hN n hn).1
      have hmul : c n * T.psi (a n) ≤ T.psi (l n) := by
        have h := mul_psi_le_psi_mul hT (c := c n) (l := a n) (hN n hn).2.1
          (Real.rpow_nonneg (by norm_num) _)
        rwa [hca] at h
      have hψl : 0 < T.psi (l n) :=
        lt_of_lt_of_le (mul_pos (lt_of_lt_of_le zero_lt_one (hN n hn).2.1) hψa) hmul
      have hv_coe : (v n : ℝ) = (T.psi (a n))⁻¹ := by
        dsimp only [v]
        exact Real.coe_toNNReal _ (inv_nonneg.mpr hψa.le)
      have hψlv : c n ≤ T.psi (l n) * (v n : ℝ) := by
        rw [hv_coe]
        calc
          c n = (c n * T.psi (a n)) * (T.psi (a n))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hψa.ne', mul_one]
          _ ≤ T.psi (l n) * (T.psi (a n))⁻¹ :=
            mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hψa.le)
      have hone : 1 - Real.exp (-l n * (2 * x n)) ≤ q n := by
        have hadd := Real.add_one_le_exp (-(l n * (2 * x n)))
        rw [hlx] at hadd
        have harg : -l n * (2 * x n) = -(l n * (2 * x n)) := by ring
        rw [harg, hlx]
        linarith
      have hexp : Real.exp (-T.psi (l n) * (v n : ℝ)) ≤ Real.exp (-c n) := by
        simpa only [neg_mul] using Real.exp_le_exp.mpr (neg_le_neg hψlv)
      exact (hpass (l n) (2 * x n) (by dsimp only [l]; positivity) hψl
        (by dsimp only [x]; positivity) (v n)).trans
          (ENNReal.ofReal_le_ofReal (add_le_add hone hexp))
    · simp
  have hE (n : ℕ) : P (E n) ≤ ENNReal.ofReal (q n + Real.exp (-c n)) :=
    (le_min prob_le_one (hE_bound n)).trans (min_le_right _ _)
  have hsum : (∑' n, P (E n)) ≠ ∞ :=
    ne_top_of_le_ne_top (hq_sum.add hexp_sum).tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hE)
  change ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∃ s : ℝ≥0,
    (s : ℝ) ≤ (T.psi (a n))⁻¹ ∧ DLoc.eval s (X ω) < -(2 * x n)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop N] with n hn hnN
  have hn' : ¬∀ s ≤ v n, -(2 * x n) ≤ DLoc.eval s (X ω) := by
    simpa only [E, hnN, ↓reduceIte, Set.mem_ofPred_eq] using hn
  push Not at hn'
  obtain ⟨s, hs, hslt⟩ := hn'
  refine ⟨s, ?_, hslt⟩
  have hψa : 0 < T.psi (a n) := hψ_pos (a n) (hN n hnN).1
  have hv_coe : (v n : ℝ) = (T.psi (a n))⁻¹ := by
    dsimp only [v]
    exact Real.coe_toNNReal _ (inv_nonneg.mpr hψa.le)
  have hs' : (s : ℝ) ≤ (v n : ℝ) := by exact_mod_cast hs
  rwa [hv_coe] at hs'

end LevyMaps
