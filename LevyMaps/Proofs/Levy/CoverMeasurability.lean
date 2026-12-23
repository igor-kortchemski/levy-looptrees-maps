module

public import LevyMaps.Proofs.Levy.Oscillation
public import BGW.Skorokhod.Measurable

/-!
# Measurability of the oscillation covers
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod
open Set Filter Topology

/-! ## Grid description of oscillation covers -/

private noncomputable def oscCoverGridPoint {b : ℝ} (hb : 0 < b) (N j : ℕ) :
    Set.Icc (0 : ℝ) b :=
  ⟨min ((j : ℝ) * b / (2 : ℝ) ^ N) b,
    le_min (div_nonneg (mul_nonneg (Nat.cast_nonneg j) hb.le) (by positivity)) hb.le,
    min_le_right _ _⟩

private lemma oscCoverGridPoint_coe {b : ℝ} (hb : 0 < b) {N j : ℕ} (hj : j ≤ 2 ^ N) :
    (oscCoverGridPoint hb N j : ℝ) = (j : ℝ) * b / (2 : ℝ) ^ N := by
  show min ((j : ℝ) * b / (2 : ℝ) ^ N) b = (j : ℝ) * b / (2 : ℝ) ^ N
  rw [min_eq_left]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
  have hj' : (j : ℝ) ≤ (2 : ℝ) ^ N := by
    have hcast : (j : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := Nat.cast_le.mpr hj
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hmul := mul_le_mul_of_nonneg_right hj' hb.le
  rw [mul_comm b ((2 : ℝ) ^ N)]
  exact hmul

private def oscCoverDyadicSet (b x : ℝ) : Prop :=
  ∃ k p : ℕ, p ≤ 2 ^ k ∧ x = (p : ℝ) * b / (2 ^ k : ℝ)

private lemma oscCoverDyadicGridPow {b x : ℝ} {k p n : ℕ} (hkn : k ≤ n) (hp : p ≤ 2 ^ k)
    (hx : x = (p : ℝ) * b / (2 ^ k : ℝ)) :
    ∃ q : ℕ, q ≤ 2 ^ n ∧ x = (q : ℝ) * b / (2 ^ n : ℝ) := by
  refine ⟨p * 2 ^ (n - k), ?_, ?_⟩
  · have hpow : (2 : ℕ) ^ k * 2 ^ (n - k) = 2 ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [← hpow]
    exact Nat.mul_le_mul_right _ hp
  · rw [hx]
    push_cast
    have hpowR : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [hpowR]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2nk : (2 : ℝ) ^ (n - k) ≠ 0 := by positivity
    field_simp [h2k, h2nk]

private lemma oscCoverExistsDyadicBetween {b α β : ℝ} (hb : 0 < b) (hα0 : 0 ≤ α)
    (hαβ : α < β) (hβb : β ≤ b) :
    ∃ k p : ℕ, p ≤ 2 ^ k ∧ α < (p : ℝ) * b / (2 ^ k : ℝ) ∧
      (p : ℝ) * b / (2 ^ k : ℝ) < β := by
  have hβdiff : 0 < β - α := sub_pos.mpr hαβ
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hev := hpow.eventually (eventually_gt_atTop (b / (β - α)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  let k : ℕ := K + 1
  have hk : b / (β - α) < (2 : ℝ) ^ k := hK k (by omega)
  let step : ℝ := b / (2 : ℝ) ^ k
  have hpowpos : 0 < (2 : ℝ) ^ k := by positivity
  have hsteppos : 0 < step := div_pos hb hpowpos
  have hsteplt : step < β - α := by
    dsimp [step]
    rw [div_lt_iff₀ hpowpos]
    have htmp := (div_lt_iff₀ hβdiff).mp hk
    nlinarith
  let q : ℝ := α / step
  have hq_nonneg : 0 ≤ q := div_nonneg hα0 hsteppos.le
  let p : ℕ := Nat.floor q + 1
  have hq_lt_p : q < (p : ℝ) := by
    dsimp [p]
    exact_mod_cast Nat.lt_floor_add_one q
  have hp_le : (p : ℝ) ≤ q + 1 := by
    dsimp [p]
    have hf : ((Nat.floor q : ℕ) : ℝ) ≤ q := Nat.floor_le hq_nonneg
    push_cast
    linarith
  have hx_gt : α < (p : ℝ) * b / (2 : ℝ) ^ k := by
    have hqmul : q * step = α := by
      dsimp [q]
      field_simp [ne_of_gt hsteppos]
    have hlt := mul_lt_mul_of_pos_right hq_lt_p hsteppos
    rw [hqmul] at hlt
    dsimp [step] at hlt
    have hrew : (p : ℝ) * b / (2 : ℝ) ^ k = (p : ℝ) * (b / (2 : ℝ) ^ k) := by ring
    rw [hrew]
    exact hlt
  have hx_lt : (p : ℝ) * b / (2 : ℝ) ^ k < β := by
    have hrew : (p : ℝ) * b / (2 : ℝ) ^ k = (p : ℝ) * step := by
      dsimp [step]
      ring
    rw [hrew]
    have hle : (p : ℝ) * step ≤ (q + 1) * step :=
      mul_le_mul_of_nonneg_right hp_le hsteppos.le
    have hqmul : q * step = α := by
      dsimp [q]
      field_simp [ne_of_gt hsteppos]
    have hq1 : (q + 1) * step = α + step := by
      rw [add_mul, one_mul, hqmul]
    have hfinal : α + step < β := by linarith
    exact hle.trans_lt (hq1 ▸ hfinal)
  have hp_le_pow : p ≤ 2 ^ k := by
    have hltb : (p : ℝ) * b / (2 : ℝ) ^ k < b := hx_lt.trans_le hβb
    have hrew : (p : ℝ) * b / (2 : ℝ) ^ k = (p : ℝ) / (2 : ℝ) ^ k * b := by ring
    rw [hrew] at hltb
    have hltb' : (p : ℝ) / (2 : ℝ) ^ k * b < 1 * b := by simpa using hltb
    have hratio : (p : ℝ) / (2 : ℝ) ^ k < 1 := (mul_lt_mul_iff_left₀ hb).mp hltb'
    have hplt : (p : ℝ) < (2 : ℝ) ^ k := by
      have := (div_lt_one hpowpos).mp hratio
      exact this
    exact_mod_cast le_of_lt hplt
  refine ⟨k, p, hp_le_pow, hx_gt, hx_lt⟩

private lemma oscCoverOfGridBreaks {b : ℝ} (hb : 0 < b)
    (g : D b ℝ) (r : ℝ) (hr : 0 ≤ r) (m : ℕ)
    {τ : ℕ → ℝ} (hτ_mono : Monotone τ) (hτ0 : τ 0 = 0) (hτm : τ m = b)
    (hdyad : ∀ i < m, ∀ s t : Icc (0 : ℝ) b,
      τ i < (s : ℝ) → (s : ℝ) < τ (i + 1) → oscCoverDyadicSet b (s : ℝ) →
      τ i < (t : ℝ) → (t : ℝ) < τ (i + 1) → oscCoverDyadicSet b (t : ℝ) →
      |g s - g t| ≤ 2 * r) :
    OscCover g r m := by
  classical
  refine ⟨τ, hτ_mono, hτ0, hτm, ?_⟩
  intro i hi s t hsi hti
  have hτ_le_b : τ (i + 1) ≤ b := by
    rw [← hτm]
    exact hτ_mono (by omega : i + 1 ≤ m)
  have hτ_nonneg : 0 ≤ τ i := by
    rw [← hτ0]
    exact hτ_mono (Nat.zero_le i)
  have approximate : ∀ (x : Icc (0 : ℝ) b),
      τ i ≤ (x : ℝ) → (x : ℝ) < τ (i + 1) →
      ∃ q : ℕ → Icc (0 : ℝ) b,
        (∀ k, τ i < (q k : ℝ) ∧ (q k : ℝ) < τ (i + 1) ∧
          oscCoverDyadicSet b (q k : ℝ) ∧ (x : ℝ) < (q k : ℝ)) ∧
        Tendsto (fun k => g (q k)) atTop (𝓝 (g x)) := by
    intro x hxlo hxhi
    have hchoice : ∀ k : ℕ, ∃ y : ℝ,
        (x : ℝ) < y ∧ y < τ (i + 1) ∧ oscCoverDyadicSet b y ∧
          y < (x : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹ := by
      intro k
      let β : ℝ := min ((x : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹) (((x : ℝ) + τ (i + 1)) / 2)
      have hmid_gt : (x : ℝ) < ((x : ℝ) + τ (i + 1)) / 2 := by linarith
      have hmid_lt : ((x : ℝ) + τ (i + 1)) / 2 < τ (i + 1) := by linarith
      have hinvpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have hβ_gt : (x : ℝ) < β := lt_min (by linarith) hmid_gt
      have hβ_le_b : β ≤ b :=
        (min_le_right _ _).trans (le_of_lt (lt_of_lt_of_le hmid_lt hτ_le_b))
      obtain ⟨k', p, hp, hgt, hlt⟩ :=
        oscCoverExistsDyadicBetween hb x.2.1 hβ_gt hβ_le_b
      refine ⟨(p : ℝ) * b / (2 ^ k' : ℝ), hgt, ?_, ⟨k', p, hp, rfl⟩, ?_⟩
      · exact lt_of_lt_of_le hlt ((min_le_right _ _).trans (le_of_lt hmid_lt))
      · exact lt_of_lt_of_le hlt (min_le_left _ _)
    let qval : ℕ → ℝ := fun k => Classical.choose (hchoice k)
    have hqval_spec : ∀ k, (x : ℝ) < qval k ∧ qval k < τ (i + 1) ∧
        oscCoverDyadicSet b (qval k) ∧ qval k < (x : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹ :=
      fun k => Classical.choose_spec (hchoice k)
    let q : ℕ → Icc (0 : ℝ) b := fun k =>
      ⟨qval k, le_of_lt (lt_of_le_of_lt x.2.1 (hqval_spec k).1),
        le_of_lt (lt_of_lt_of_le (hqval_spec k).2.1 hτ_le_b)⟩
    have hq_tend : Tendsto qval atTop (𝓝 (x : ℝ)) := by
      have hnat : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop := by
        simpa [Nat.cast_add, Nat.cast_one] using
          tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hnat
      have hupper : Tendsto (fun k : ℕ => (x : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹) atTop
          (𝓝 ((x : ℝ) + 0)) := tendsto_const_nhds.add hinv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hupper)
        (fun k => le_of_lt (hqval_spec k).1)
        (fun k => le_of_lt (hqval_spec k).2.2.2)
    have hq_sub_tend : Tendsto q atTop (𝓝 x) := tendsto_subtype_rng.mpr hq_tend
    have hq_within : Tendsto q atTop (𝓝[Ioi x] x) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hq_sub_tend, Eventually.of_forall fun k => ?_⟩
      exact (hqval_spec k).1
    have hg_tend : Tendsto (fun k => g (q k)) atTop (𝓝 (g x)) :=
      ((isCadlag g).isRightContinuous x).tendsto.comp hq_within
    refine ⟨q, ?_, hg_tend⟩
    intro k
    exact ⟨lt_of_le_of_lt hxlo (hqval_spec k).1,
      (hqval_spec k).2.1, (hqval_spec k).2.2.1, (hqval_spec k).1⟩
  by_cases hst : (s : ℝ) = (t : ℝ)
  · have hsub : g s = g t := congrArg g (Subtype.ext hst)
    rw [hsub, sub_self, abs_zero]
    linarith
  obtain ⟨qs, hqs, hqs_tend⟩ := approximate s hsi.1 hsi.2
  obtain ⟨qt, hqt, hqt_tend⟩ := approximate t hti.1 hti.2
  have hbound : ∀ k, |g (qs k) - g (qt k)| ≤ 2 * r := by
    intro k
    exact hdyad i hi (qs k) (qt k)
      (hqs k).1 (hqs k).2.1 (hqs k).2.2.1
      (hqt k).1 (hqt k).2.1 (hqt k).2.2.1
  have hlim : Tendsto (fun k => |g (qs k) - g (qt k)|) atTop (𝓝 |g s - g t|) :=
    (hqs_tend.sub hqt_tend).abs
  exact le_of_tendsto hlim (Eventually.of_forall hbound)

private def oscCoverGridGood {b : ℝ} (hb : 0 < b) (g : D b ℝ) (r : ℝ) (m N : ℕ) : Prop :=
  ∃ j : Fin (m + 1) → ℕ,
    j ⟨0, Nat.succ_pos m⟩ = 0 ∧ Monotone j ∧
    j ⟨m, Nat.lt_succ_self m⟩ = 2 ^ N ∧
    ∀ (i : Fin m) (u v : ℕ),
      j i.castSucc ≤ u → u < j i.succ →
      j i.castSucc ≤ v → v < j i.succ →
      |g (oscCoverGridPoint hb N u) - g (oscCoverGridPoint hb N v)| ≤ 2 * r

private lemma fin_le_last' {m : ℕ} (i : Fin (m + 1)) :
    i ≤ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) :=
  Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ i.isLt)

private lemma le_gridTime_of_ceil_le {b : ℝ} (hb : 0 < b) {N : ℕ} {x : ℝ} {u : ℕ}
    (h : ⌈x * (2 : ℝ) ^ N / b⌉₊ ≤ u) :
    x ≤ (u : ℝ) * b / (2 : ℝ) ^ N := by
  have hx : x * (2 : ℝ) ^ N / b ≤ (u : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast h)
  have hbpos : (0 : ℝ) < b := hb
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [le_div_iff₀ hpow]
  rwa [div_le_iff₀ hbpos] at hx

private lemma gridTime_lt_of_lt_ceil {b : ℝ} (hb : 0 < b) {N : ℕ} {x : ℝ} {u : ℕ}
    (h : u < ⌈x * (2 : ℝ) ^ N / b⌉₊) :
    (u : ℝ) * b / (2 : ℝ) ^ N < x := by
  have hx : (u : ℝ) < x * (2 : ℝ) ^ N / b := Nat.lt_ceil.mp h
  have hbpos : (0 : ℝ) < b := hb
  have hpow : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [div_lt_iff₀ hpow]
  rwa [lt_div_iff₀ hbpos] at hx

private lemma gridIndex_lt_of_div_lt {b : ℝ} (hb : 0 < b) {N u v : ℕ}
    (h : (u : ℝ) * b / (2 : ℝ) ^ N < (v : ℝ) * b / (2 : ℝ) ^ N) : u < v := by
  have hbdiv : (0 : ℝ) < b / (2 : ℝ) ^ N := div_pos hb (by positivity)
  have h' : (u : ℝ) * (b / (2 : ℝ) ^ N) < (v : ℝ) * (b / (2 : ℝ) ^ N) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact h
  have hleft : (b / (2 : ℝ) ^ N) * (u : ℝ) < (b / (2 : ℝ) ^ N) * (v : ℝ) := by
    calc
      (b / (2 : ℝ) ^ N) * (u : ℝ) = (u : ℝ) * (b / (2 : ℝ) ^ N) := mul_comm _ _
      _ < (v : ℝ) * (b / (2 : ℝ) ^ N) := h'
      _ = (b / (2 : ℝ) ^ N) * (v : ℝ) := mul_comm _ _
  have hreal : (u : ℝ) < (v : ℝ) := (mul_lt_mul_iff_right₀ hbdiv).mp hleft
  exact_mod_cast hreal

private lemma oscCover_iff_gridGood {b : ℝ} (hb : 0 < b) (g : D b ℝ) (r : ℝ) (m : ℕ) :
    OscCover g r m ↔ ∀ N : ℕ, oscCoverGridGood hb g r m N := by
  constructor
  · intro h N
    by_cases hm : m = 0
    · subst hm
      obtain ⟨τ, -, hτ0, hτm, -⟩ := h
      exfalso
      have : b = 0 := by rw [← hτm, hτ0]
      linarith
    · obtain ⟨τ, hτ_mono, hτ0, hτm, hτ⟩ := h
      let j : Fin (m + 1) → ℕ := fun i =>
        ⌈τ i.1 * (2 : ℝ) ^ N / b⌉₊
      have hj0 : j ⟨0, Nat.succ_pos m⟩ = 0 := by
        dsimp [j]
        rw [hτ0]
        simp
      have hjm : j ⟨m, Nat.lt_succ_self m⟩ = 2 ^ N := by
        dsimp [j]
        rw [hτm]
        have harg : b * (2 : ℝ) ^ N / b = ((2 ^ N : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat]
          field_simp [ne_of_gt hb]
        rw [harg, Nat.ceil_natCast]
      have hjmono : Monotone j := by
        intro i j' hij
        dsimp [j]
        apply Nat.ceil_mono
        have hle : τ i.1 ≤ τ j'.1 :=
          hτ_mono (Fin.le_iff_val_le_val.mp hij)
        have hmul : τ i.1 * (2 : ℝ) ^ N ≤ τ j'.1 * (2 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_right hle (by positivity)
        exact div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ b)
      have hbound : ∀ (i : Fin m) (u v : ℕ),
          j i.castSucc ≤ u → u < j i.succ →
          j i.castSucc ≤ v → v < j i.succ →
          |g (oscCoverGridPoint hb N u) - g (oscCoverGridPoint hb N v)| ≤ 2 * r := by
        intro i u v hju hu hjv hv
        have hsucc_le : j i.succ ≤ j ⟨m, Nat.lt_succ_self m⟩ :=
          hjmono (fin_le_last' i.succ)
        have hu_le : u ≤ 2 ^ N := by
          have : u < 2 ^ N := by
            have h := lt_of_lt_of_le hu hsucc_le
            simpa [hjm] using h
          omega
        have hv_le : v ≤ 2 ^ N := by
          have : v < 2 ^ N := by
            have h := lt_of_lt_of_le hv hsucc_le
            simpa [hjm] using h
          omega
        have hsu : (oscCoverGridPoint hb N u : ℝ) = (u : ℝ) * b / (2 : ℝ) ^ N :=
          oscCoverGridPoint_coe hb hu_le
        have hsv : (oscCoverGridPoint hb N v : ℝ) = (v : ℝ) * b / (2 : ℝ) ^ N :=
          oscCoverGridPoint_coe hb hv_le
        have htau_i_le_u : τ i.1 ≤ (u : ℝ) * b / (2 : ℝ) ^ N := by
          apply le_gridTime_of_ceil_le hb
          simpa [j] using hju
        have htau_i_le_v : τ i.1 ≤ (v : ℝ) * b / (2 : ℝ) ^ N := by
          apply le_gridTime_of_ceil_le hb
          simpa [j] using hjv
        have hceil_succ : j i.succ = ⌈τ (i.1 + 1) * (2 : ℝ) ^ N / b⌉₊ := by
          dsimp [j]
        have hu_lt_tau : (u : ℝ) * b / (2 : ℝ) ^ N < τ (i.1 + 1) := by
          apply gridTime_lt_of_lt_ceil hb
          have h := lt_of_lt_of_le hu (le_refl (j i.succ))
          rwa [hceil_succ] at h
        have hv_lt_tau : (v : ℝ) * b / (2 : ℝ) ^ N < τ (i.1 + 1) := by
          apply gridTime_lt_of_lt_ceil hb
          have h := lt_of_lt_of_le hv (le_refl (j i.succ))
          rwa [hceil_succ] at h
        have hmem_s : (oscCoverGridPoint hb N u : ℝ) ∈ Ico (τ i.1) (τ (i.1 + 1)) := by
          rw [Set.mem_Ico, hsu]
          exact ⟨htau_i_le_u, hu_lt_tau⟩
        have hmem_t : (oscCoverGridPoint hb N v : ℝ) ∈ Ico (τ i.1) (τ (i.1 + 1)) := by
          rw [Set.mem_Ico, hsv]
          exact ⟨htau_i_le_v, hv_lt_tau⟩
        exact hτ i.1 i.2 (oscCoverGridPoint hb N u) (oscCoverGridPoint hb N v)
          hmem_s hmem_t
      exact ⟨j, hj0, hjmono, hjm, hbound⟩
  · intro hGrid
    by_cases hm : m = 0
    · subst hm
      obtain ⟨j, h0, -, hlast, -⟩ := hGrid 0
      have hlast' : j ⟨0, Nat.succ_pos 0⟩ = 1 := by
        simpa using hlast
      omega
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      have hr : 0 ≤ r := by
        obtain ⟨j, h0, hmono, hlast, hbound⟩ := hGrid 0
        have hex : ∃ i : Fin m, j i.castSucc < j i.succ := by
          by_contra hno
          have hno_le : ∀ i : Fin m, j i.succ ≤ j i.castSucc := fun i =>
            le_of_not_gt (fun h => hno ⟨i, h⟩)
          have hstep : ∀ i : Fin m, j i.castSucc = j i.succ := fun i =>
            le_antisymm (hmono Fin.castSucc_lt_succ.le) (hno_le i)
          have heq0 : ∀ k (hk : k ≤ m), j ⟨k, Nat.lt_succ_of_le hk⟩ = 0 := by
            intro k
            induction k with
            | zero =>
                intro hk
                simpa using h0
            | succ k ih =>
                intro hk
                have hkm : k < m := by omega
                have hk' : k ≤ m := by omega
                have h := hstep ⟨k, hkm⟩
                have hval : j ⟨k, by omega⟩ = j ⟨k + 1, by omega⟩ := h
                rw [← hval]
                exact ih hk'
          have hlast0 : j ⟨m, Nat.lt_succ_self m⟩ = 0 := by
            simpa using heq0 m le_rfl
          have hlast1 : j ⟨m, Nat.lt_succ_self m⟩ = 2 ^ 0 := hlast
          rw [hlast1] at hlast0
          omega
        obtain ⟨i, hi⟩ := hex
        have hbnd := hbound i (j i.castSucc) (j i.castSucc) le_rfl hi le_rfl hi
        simp only [sub_self, abs_zero] at hbnd
        linarith
      let jseq : ℕ → Fin (m + 1) → ℕ := fun N => Classical.choose (hGrid N)
      have hspec : ∀ N, jseq N ⟨0, Nat.succ_pos m⟩ = 0 ∧
          Monotone (jseq N) ∧
          jseq N ⟨m, Nat.lt_succ_self m⟩ = 2 ^ N ∧
          ∀ (i : Fin m) (u v : ℕ),
            jseq N i.castSucc ≤ u → u < jseq N i.succ →
            jseq N i.castSucc ≤ v → v < jseq N i.succ →
            |g (oscCoverGridPoint hb N u) - g (oscCoverGridPoint hb N v)| ≤ 2 * r :=
        fun N => Classical.choose_spec (hGrid N)
      let v : ℕ → Fin (m + 1) → ℝ := fun N i =>
        (jseq N i : ℝ) * b / (2 : ℝ) ^ N
      have hv_mono : ∀ N, Monotone (v N) := by
        intro N i j' hij
        dsimp [v]
        have hle : jseq N i ≤ jseq N j' := (hspec N).2.1 hij
        have hcast : (jseq N i : ℝ) ≤ (jseq N j' : ℝ) := by exact_mod_cast hle
        have hmul : (jseq N i : ℝ) * b ≤ (jseq N j' : ℝ) * b :=
          mul_le_mul_of_nonneg_right hcast hb.le
        exact div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N)
      have hv_nonneg : ∀ N i, 0 ≤ v N i := by
        intro N i
        dsimp [v]
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hb.le) (by positivity)
      have hv_le_b : ∀ N i, v N i ≤ b := by
        intro N i
        have hle_j : jseq N i ≤ 2 ^ N := by
          have hmono := (hspec N).2.1
          have hlast := (hspec N).2.2.1
          simpa [hlast] using hmono (fin_le_last' i)
        have hcast : (jseq N i : ℝ) ≤ (2 : ℝ) ^ N := by
          have hcast' : (jseq N i : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := Nat.cast_le.mpr hle_j
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast'

        dsimp [v]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
        calc
          (jseq N i : ℝ) * b ≤ (2 : ℝ) ^ N * b :=
            mul_le_mul_of_nonneg_right hcast hb.le
          _ = b * (2 : ℝ) ^ N := mul_comm _ _
      let cube : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) b)
      have hcube : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
      have hv_cube : ∀ N, v N ∈ cube := by
        intro N i _
        exact ⟨hv_nonneg N i, hv_le_b N i⟩
      obtain ⟨a, _ha_cube, ψ, hψ_mono, hψ_tend⟩ := hcube.tendsto_subseq hv_cube
      have hcoord_tend : ∀ i : Fin (m + 1),
          Tendsto (fun k => v (ψ k) i) atTop (𝓝 (a i)) := by
        intro i
        exact ((continuous_apply i).tendsto a).comp hψ_tend
      have ha_mono : Monotone a := by
        intro i j' hij
        exact le_of_tendsto_of_tendsto (hcoord_tend i) (hcoord_tend j')
          (Eventually.of_forall fun k => hv_mono (ψ k) hij)
      have ha_le_b : ∀ i, a i ≤ b := by
        intro i
        exact le_of_tendsto_of_tendsto' (hcoord_tend i) tendsto_const_nhds
          (fun k => hv_le_b (ψ k) i)
      have ha0 : a ⟨0, Nat.succ_pos m⟩ = 0 := by
        have h := hcoord_tend ⟨0, Nat.succ_pos m⟩
        have hfun : (fun k => v (ψ k) ⟨0, Nat.succ_pos m⟩) = fun _ => (0 : ℝ) := by
          funext k
          dsimp [v]
          have hzero : jseq (ψ k) 0 = 0 := by simpa using (hspec (ψ k)).1
          rw [hzero]
          simp
        rw [hfun] at h
        exact tendsto_nhds_unique h tendsto_const_nhds
      have ham : a ⟨m, Nat.lt_succ_self m⟩ = b := by
        have h := hcoord_tend ⟨m, Nat.lt_succ_self m⟩
        have hfun : (fun k => v (ψ k) ⟨m, Nat.lt_succ_self m⟩) = fun _ => b := by
          funext k
          dsimp [v]
          rw [(hspec (ψ k)).2.2.1]
          rw [Nat.cast_pow, Nat.cast_ofNat]
          have hpow : (2 : ℝ) ^ (ψ k) ≠ 0 := by positivity
          field_simp [hpow]
        rw [hfun] at h
        exact tendsto_nhds_unique h tendsto_const_nhds
      let τ : ℕ → ℝ := fun i =>
        if hi : i ≤ m then a ⟨i, Nat.lt_succ_of_le hi⟩ else b
      have hτ_mono : Monotone τ := by
        intro i j' hij
        by_cases hi : i ≤ m
        · by_cases hj' : j' ≤ m
          · simp only [τ, hi, hj', dite_true]
            exact ha_mono (show (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1)) ≤
              ⟨j', Nat.lt_succ_of_le hj'⟩ from hij)
          · simp only [τ, hi, hj', dite_true, dite_false]
            exact ha_le_b ⟨i, Nat.lt_succ_of_le hi⟩
        · have hj' : ¬ j' ≤ m := fun hj => hi (le_trans hij hj)
          simp only [τ, hi, hj', dite_false]
          exact le_rfl
      have hτ0 : τ 0 = 0 := by
        have h0le : 0 ≤ m := Nat.zero_le m
        simp only [τ, h0le, dite_true]
        exact ha0
      have hτm : τ m = b := by
        simp only [τ, le_refl, dite_true]
        exact ham
      have hdyad : ∀ i < m, ∀ s t : Icc (0 : ℝ) b,
          τ i < (s : ℝ) → (s : ℝ) < τ (i + 1) → oscCoverDyadicSet b (s : ℝ) →
          τ i < (t : ℝ) → (t : ℝ) < τ (i + 1) → oscCoverDyadicSet b (t : ℝ) →
          |g s - g t| ≤ 2 * r := by
        intro i hi s t hsi hsi' hsd hti hti' htd
        obtain ⟨ks, ps, hps, hxs⟩ := hsd
        obtain ⟨kt, pt, hpt, hxt⟩ := htd
        let K0 : ℕ := max ks kt
        let iFin : Fin m := ⟨i, hi⟩
        have hi_le_m : i ≤ m := le_of_lt hi
        have hip1_le_m : i + 1 ≤ m := hi
        have h_tend_i : Tendsto (fun k => v (ψ k) iFin.castSucc) atTop (𝓝 (τ i)) := by
          have h := hcoord_tend iFin.castSucc
          simpa [τ, hi_le_m, iFin] using h
        have h_tend_ip1 : Tendsto (fun k => v (ψ k) iFin.succ) atTop (𝓝 (τ (i + 1))) := by
          have h := hcoord_tend iFin.succ
          simpa [τ, hip1_le_m, iFin] using h
        have hev_seq : ∀ᶠ k in atTop, K0 ≤ ψ k :=
          hψ_mono.tendsto_atTop.eventually (eventually_ge_atTop K0)
        have hev_s_left : ∀ᶠ k in atTop, v (ψ k) iFin.castSucc < (s : ℝ) :=
          h_tend_i.eventually (Iio_mem_nhds hsi)
        have hev_s_right : ∀ᶠ k in atTop, (s : ℝ) < v (ψ k) iFin.succ :=
          h_tend_ip1.eventually (Ioi_mem_nhds hsi')
        have hev_t_left : ∀ᶠ k in atTop, v (ψ k) iFin.castSucc < (t : ℝ) :=
          h_tend_i.eventually (Iio_mem_nhds hti)
        have hev_t_right : ∀ᶠ k in atTop, (t : ℝ) < v (ψ k) iFin.succ :=
          h_tend_ip1.eventually (Ioi_mem_nhds hti')
        have hev_all : ∀ᶠ k in atTop,
            K0 ≤ ψ k ∧ v (ψ k) iFin.castSucc < (s : ℝ) ∧
              (s : ℝ) < v (ψ k) iFin.succ ∧ v (ψ k) iFin.castSucc < (t : ℝ) ∧
              (t : ℝ) < v (ψ k) iFin.succ := by
          filter_upwards [hev_seq, hev_s_left, hev_s_right, hev_t_left, hev_t_right]
            with k h1 h2 h3 h4 h5
          exact ⟨h1, h2, h3, h4, h5⟩
        obtain ⟨k, hk0, hsk_l, hsk_r, htk_l, htk_r⟩ := hev_all.exists
        let n : ℕ := ψ k
        have hks_n : ks ≤ n := le_trans (le_max_left ks kt) hk0
        have hkt_n : kt ≤ n := le_trans (le_max_right ks kt) hk0
        obtain ⟨qs, hqs_le, hqs_eq⟩ := oscCoverDyadicGridPow hks_n hps hxs
        obtain ⟨qt, hqt_le, hqt_eq⟩ := oscCoverDyadicGridPow hkt_n hpt hxt
        have hj_le_qs : jseq n iFin.castSucc ≤ qs := by
          have h := hsk_l
          dsimp [v] at h
          rw [hqs_eq] at h
          exact (gridIndex_lt_of_div_lt hb h).le
        have hqs_lt_j : qs < jseq n iFin.succ := by
          have h := hsk_r
          dsimp [v] at h
          rw [hqs_eq] at h
          exact gridIndex_lt_of_div_lt hb h
        have hj_le_qt : jseq n iFin.castSucc ≤ qt := by
          have h := htk_l
          dsimp [v] at h
          rw [hqt_eq] at h
          exact (gridIndex_lt_of_div_lt hb h).le
        have hqt_lt_j : qt < jseq n iFin.succ := by
          have h := htk_r
          dsimp [v] at h
          rw [hqt_eq] at h
          exact gridIndex_lt_of_div_lt hb h
        have hbound := (hspec n).2.2.2 iFin qs qt
          hj_le_qs hqs_lt_j hj_le_qt hqt_lt_j
        have hgrid_s : oscCoverGridPoint hb n qs = s := by
          apply Subtype.ext
          rw [oscCoverGridPoint_coe hb hqs_le, hqs_eq]
        have hgrid_t : oscCoverGridPoint hb n qt = t := by
          apply Subtype.ext
          rw [oscCoverGridPoint_coe hb hqt_le, hqt_eq]
        simpa [hgrid_s, hgrid_t] using hbound
      exact oscCoverOfGridBreaks hb g r hr m hτ_mono hτ0 hτm hdyad

private lemma measurableSet_oscCoverGridGood {b : ℝ} (hb : 0 < b) (r : ℝ) (m N : ℕ) :
    MeasurableSet {g : D b ℝ | oscCoverGridGood hb g r m N} := by
  classical
  have hset : {g : D b ℝ | oscCoverGridGood hb g r m N} =
      ⋃ j : Fin (m + 1) → Fin (2 ^ N + 1),
        {g : D b ℝ |
          (j ⟨0, Nat.succ_pos m⟩ : ℕ) = 0 ∧
          Monotone (fun i : Fin (m + 1) => (j i : ℕ)) ∧
          (j ⟨m, Nat.lt_succ_self m⟩ : ℕ) = 2 ^ N ∧
          ∀ (i : Fin m) (u v : Fin (2 ^ N + 1)),
            (j i.castSucc : ℕ) ≤ u.1 → u.1 < (j i.succ : ℕ) →
            (j i.castSucc : ℕ) ≤ v.1 → v.1 < (j i.succ : ℕ) →
            |g (oscCoverGridPoint hb N u.1) - g (oscCoverGridPoint hb N v.1)| ≤ 2 * r} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨j, h0, hmono, hlast, hbound⟩ := h
      have hle : ∀ i : Fin (m + 1), j i ≤ 2 ^ N := by
        intro i
        simpa [hlast] using hmono (fin_le_last' i)
      let jfin : Fin (m + 1) → Fin (2 ^ N + 1) := fun i =>
        ⟨j i, Nat.lt_succ_of_le (hle i)⟩
      refine ⟨jfin, ?_, ?_, ?_, ?_⟩
      · simpa [jfin] using h0
      · exact fun i j' hij => by simpa [jfin] using hmono hij
      · simpa [jfin] using hlast
      · intro i u v hui hui' hvi hvi'
        have hbnd := hbound i u.1 v.1 (by simpa [jfin] using hui)
          (by simpa [jfin] using hui') (by simpa [jfin] using hvi)
          (by simpa [jfin] using hvi')
        simpa using hbnd
    · rintro ⟨j, h0, hmono, hlast, hbound⟩
      refine ⟨fun i => (j i : ℕ), ?_, ?_, ?_, ?_⟩
      · simpa using h0
      · exact hmono
      · simpa using hlast
      · intro i u v hui hui' hvi hvi'
        have hle_j : (j i.succ : ℕ) ≤ 2 ^ N := by
          have := hmono (fin_le_last' i.succ)
          simpa [hlast] using this
        have hu_lt : u < 2 ^ N := lt_of_lt_of_le hui' hle_j
        have hv_lt : v < 2 ^ N := lt_of_lt_of_le hvi' hle_j
        have hbnd := hbound i ⟨u, Nat.lt_succ_of_lt hu_lt⟩ ⟨v, Nat.lt_succ_of_lt hv_lt⟩
          (by simpa using hui) (by simpa using hui')
          (by simpa using hvi) (by simpa using hvi')
        simpa using hbnd
  rw [hset]
  apply MeasurableSet.iUnion
  intro j
  have hPmeas : MeasurableSet {g : D b ℝ |
      (j ⟨0, Nat.succ_pos m⟩ : ℕ) = 0 ∧
      Monotone (fun i : Fin (m + 1) => (j i : ℕ)) ∧
      (j ⟨m, Nat.lt_succ_self m⟩ : ℕ) = 2 ^ N} := by
    by_cases hP : ((j ⟨0, Nat.succ_pos m⟩ : ℕ) = 0 ∧
        Monotone (fun i : Fin (m + 1) => (j i : ℕ)) ∧
        (j ⟨m, Nat.lt_succ_self m⟩ : ℕ) = 2 ^ N)
    · have : {g : D b ℝ |
          (j ⟨0, Nat.succ_pos m⟩ : ℕ) = 0 ∧
          Monotone (fun i : Fin (m + 1) => (j i : ℕ)) ∧
          (j ⟨m, Nat.lt_succ_self m⟩ : ℕ) = 2 ^ N} = Set.univ := by
        ext g
        exact ⟨fun _ => trivial, fun _ => hP⟩
      rw [this]
      exact MeasurableSet.univ
    · have : {g : D b ℝ |
          (j ⟨0, Nat.succ_pos m⟩ : ℕ) = 0 ∧
          Monotone (fun i : Fin (m + 1) => (j i : ℕ)) ∧
          (j ⟨m, Nat.lt_succ_self m⟩ : ℕ) = 2 ^ N} = ∅ := by
        ext g
        exact ⟨fun h => (hP h).elim, fun h => h.elim⟩
      rw [this]
      exact MeasurableSet.empty
  have hInner : MeasurableSet {g : D b ℝ |
      ∀ (i : Fin m) (u v : Fin (2 ^ N + 1)),
        (j i.castSucc : ℕ) ≤ u.1 → u.1 < (j i.succ : ℕ) →
        (j i.castSucc : ℕ) ≤ v.1 → v.1 < (j i.succ : ℕ) →
        |g (oscCoverGridPoint hb N u.1) - g (oscCoverGridPoint hb N v.1)| ≤ 2 * r} := by
    have hinner_eq : {g : D b ℝ |
        ∀ (i : Fin m) (u v : Fin (2 ^ N + 1)),
          (j i.castSucc : ℕ) ≤ u.1 → u.1 < (j i.succ : ℕ) →
          (j i.castSucc : ℕ) ≤ v.1 → v.1 < (j i.succ : ℕ) →
          |g (oscCoverGridPoint hb N u.1) - g (oscCoverGridPoint hb N v.1)| ≤ 2 * r} =
        ⋂ i : Fin m, ⋂ u : Fin (2 ^ N + 1), ⋂ v : Fin (2 ^ N + 1),
          {g : D b ℝ |
            (j i.castSucc : ℕ) ≤ u.1 → u.1 < (j i.succ : ℕ) →
            (j i.castSucc : ℕ) ≤ v.1 → v.1 < (j i.succ : ℕ) →
            |g (oscCoverGridPoint hb N u.1) - g (oscCoverGridPoint hb N v.1)| ≤ 2 * r} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [hinner_eq]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro u
    apply MeasurableSet.iInter
    intro v
    by_cases hpre : (j i.castSucc : ℕ) ≤ u.1 ∧ u.1 < (j i.succ : ℕ) ∧
        (j i.castSucc : ℕ) ≤ v.1 ∧ v.1 < (j i.succ : ℕ)
    · have hsetB : {g : D b ℝ |
          (j i.castSucc : ℕ) ≤ u.1 → u.1 < (j i.succ : ℕ) →
          (j i.castSucc : ℕ) ≤ v.1 → v.1 < (j i.succ : ℕ) →
          |g (oscCoverGridPoint hb N u.1) - g (oscCoverGridPoint hb N v.1)| ≤ 2 * r} =
          {g : D b ℝ |
            |g (oscCoverGridPoint hb N u.1) - g (oscCoverGridPoint hb N v.1)| ≤ 2 * r} := by
        ext g
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro h
          exact h hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2
        · intro h _ _ _ _
          exact h
      rw [hsetB]
      exact measurableSet_le (by
        exact continuous_abs.measurable.comp
          ((measurable_eval (T := b) (E := ℝ) (oscCoverGridPoint hb N u.1)).sub
            (measurable_eval (T := b) (E := ℝ) (oscCoverGridPoint hb N v.1))))
        measurable_const
    · have hsetB : {g : D b ℝ |
          (j i.castSucc : ℕ) ≤ u.1 → u.1 < (j i.succ : ℕ) →
          (j i.castSucc : ℕ) ≤ v.1 → v.1 < (j i.succ : ℕ) →
          |g (oscCoverGridPoint hb N u.1) - g (oscCoverGridPoint hb N v.1)| ≤ 2 * r} =
          Set.univ := by
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro h1 h2 h3 h4
        exact (hpre ⟨h1, h2, h3, h4⟩).elim
      rw [hsetB]
      exact MeasurableSet.univ
  have hpiece : {g : D b ℝ |
      (j ⟨0, Nat.succ_pos m⟩ : ℕ) = 0 ∧
      Monotone (fun i : Fin (m + 1) => (j i : ℕ)) ∧
      (j ⟨m, Nat.lt_succ_self m⟩ : ℕ) = 2 ^ N ∧
      ∀ (i : Fin m) (u v : Fin (2 ^ N + 1)),
        (j i.castSucc : ℕ) ≤ u.1 → u.1 < (j i.succ : ℕ) →
        (j i.castSucc : ℕ) ≤ v.1 → v.1 < (j i.succ : ℕ) →
        |g (oscCoverGridPoint hb N u.1) - g (oscCoverGridPoint hb N v.1)| ≤ 2 * r} =
      {g : D b ℝ |
        (j ⟨0, Nat.succ_pos m⟩ : ℕ) = 0 ∧
        Monotone (fun i : Fin (m + 1) => (j i : ℕ)) ∧
        (j ⟨m, Nat.lt_succ_self m⟩ : ℕ) = 2 ^ N} ∩
      {g : D b ℝ |
        ∀ (i : Fin m) (u v : Fin (2 ^ N + 1)),
          (j i.castSucc : ℕ) ≤ u.1 → u.1 < (j i.succ : ℕ) →
          (j i.castSucc : ℕ) ≤ v.1 → v.1 < (j i.succ : ℕ) →
          |g (oscCoverGridPoint hb N u.1) - g (oscCoverGridPoint hb N v.1)| ≤ 2 * r} := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩
    · intro h
      exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩
  rw [hpiece]
  exact hPmeas.inter hInner

/-- The set of paths on `[0,b]` with a cover by `m` intervals of oscillation at most `2 r` is measurable. -/
theorem measurableSet_oscCover {b : ℝ} (hb : 0 < b) (r : ℝ) (m : ℕ) :
    MeasurableSet {g : D b ℝ | OscCover g r m} := by
  have hset : {g : D b ℝ | OscCover g r m} =
      ⋂ N : ℕ, {g : D b ℝ | oscCoverGridGood hb g r m N} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact oscCover_iff_gridGood hb g r m
  rw [hset]
  apply MeasurableSet.iInter
  intro N
  exact measurableSet_oscCoverGridGood hb r m N

/-- The set of paths with, for some `A` and every `k`, a cover by at most `A 8^k` intervals of oscillation at
most `2 · 2^{-k}` is measurable. -/
theorem measurableSet_exists_dyadic_oscCover :
    MeasurableSet {f : D 1 ℝ | ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
      OscCover f ((2 : ℝ)⁻¹ ^ k) m} := by
  have hset : {f : D 1 ℝ | ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
      OscCover f ((2 : ℝ)⁻¹ ^ k) m} =
      ⋃ n : ℕ, ⋂ k : ℕ, ⋃ m : ℕ,
        {f : D 1 ℝ | (m : ℝ) ≤ (n : ℝ) * 8 ^ k ∧
          OscCover f ((2 : ℝ)⁻¹ ^ k) m} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨A, hA⟩
      obtain ⟨n, hn⟩ := exists_nat_ge A
      refine ⟨n, fun k => ?_⟩
      obtain ⟨m, hm1, hm2⟩ := hA k
      refine ⟨m, ?_, hm2⟩
      exact le_trans hm1 (mul_le_mul_of_nonneg_right hn (by positivity))
    · rintro ⟨n, hn⟩
      exact ⟨(n : ℝ), hn⟩
  rw [hset]
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro m
  by_cases h : (m : ℝ) ≤ (n : ℝ) * 8 ^ k
  · have hsetm : {f : D 1 ℝ | (m : ℝ) ≤ (n : ℝ) * 8 ^ k ∧
        OscCover f ((2 : ℝ)⁻¹ ^ k) m} =
        {f : D 1 ℝ | OscCover f ((2 : ℝ)⁻¹ ^ k) m} := by
      ext f
      simp [h]
    rw [hsetm]
    exact measurableSet_oscCover (by norm_num : (0 : ℝ) < 1) ((2 : ℝ)⁻¹ ^ k) m
  · have hsetm : {f : D 1 ℝ | (m : ℝ) ≤ (n : ℝ) * 8 ^ k ∧
        OscCover f ((2 : ℝ)⁻¹ ^ k) m} = ∅ := by
      ext f
      simp [h]
    rw [hsetm]
    exact MeasurableSet.empty

end LevyMaps
