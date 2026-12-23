module

public import LevyMaps.Proofs.Corollary31.WordDefinitions
public import BGW.Analysis.StableKernel.Power

/-!
# Asymptotics of the scale and of the parameters
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

namespace Cor31

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open BGW.Probability.BridgeConvergence (prefixLaw endValue)

private lemma cor31Scale_pos {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c) {n : ℕ}
    (hn : n ≠ 0) : 0 < cor31Scale α c n := by
  unfold cor31Scale
  exact Real.rpow_pos_of_pos
    (mul_pos (mul_pos hc (BGW.Analysis.StableKernel.Gamma_neg_pos hα.1 hα.2))
      (by exact_mod_cast Nat.pos_of_ne_zero hn)) _

private lemma scale_monotone {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c) :
    Monotone (cor31Scale α c) := by
  intro m n hmn
  dsimp only [cor31Scale]
  have hA : 0 ≤ c * Real.Gamma (-α) :=
    mul_nonneg hc.le (BGW.Analysis.StableKernel.Gamma_neg_pos hα.1 hα.2).le
  exact Real.rpow_le_rpow (mul_nonneg hA (Nat.cast_nonneg m))
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) hA)
    (div_nonneg zero_le_one (by linarith [hα.1] : (0 : ℝ) ≤ α))

private lemma scale_tendsto_atTop {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c) :
    Tendsto (cor31Scale α c) atTop atTop := by
  have hA : 0 < c * Real.Gamma (-α) :=
    mul_pos hc (BGW.Analysis.StableKernel.Gamma_neg_pos hα.1 hα.2)
  have hlin : Tendsto (fun n : ℕ => (c * Real.Gamma (-α)) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hA
  have hpow : Tendsto (fun n : ℕ => ((c * Real.Gamma (-α)) * (n : ℝ)) ^ (1 / α))
      atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr (by linarith [hα.1] : (0 : ℝ) < α))).comp hlin
  exact hpow

private lemma scale_div_sq {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n : ℝ) / (cor31Scale α c n) ^ 2) atTop (𝓝 0) := by
  have hA : 0 < c * Real.Gamma (-α) :=
    mul_pos hc (BGW.Analysis.StableKernel.Gamma_neg_pos hα.1 hα.2)
  have hα0 : 0 < α := by linarith [hα.1]
  have hexp : 0 < 2 / α - 1 := by
    have hlt : 1 < 2 / α := by
      rw [lt_div_iff₀ hα0]
      linarith [hα.2]
    linarith
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 / α - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => ((c * Real.Gamma (-α)) ^ (2 / α))⁻¹ *
      (n : ℝ) ^ (-(2 / α - 1))) atTop (𝓝 0) := by
    simpa using hbase.const_mul (((c * Real.Gamma (-α)) ^ (2 / α))⁻¹)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hAn : 0 < (c * Real.Gamma (-α)) * (n : ℝ) := mul_pos hA hnR
  have hBpos : 0 < (c * Real.Gamma (-α)) ^ (2 / α) := Real.rpow_pos_of_pos hA _
  have hnpow : 0 < (n : ℝ) ^ (2 / α) := Real.rpow_pos_of_pos hnR _
  dsimp only [cor31Scale]
  have hpow2 : ((c * Real.Gamma (-α) * (n : ℝ)) ^ (1 / α)) ^ 2 =
      ((c * Real.Gamma (-α)) * (n : ℝ)) ^ (2 / α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hAn.le]
    congr 1
    ring
  rw [hpow2, Real.mul_rpow hA.le hnR.le]
  have hsplit : (n : ℝ) / ((c * Real.Gamma (-α)) ^ (2 / α) * (n : ℝ) ^ (2 / α)) =
      ((c * Real.Gamma (-α)) ^ (2 / α))⁻¹ * ((n : ℝ) / (n : ℝ) ^ (2 / α)) := by
    field_simp [hBpos.ne', hnpow.ne']
  rw [hsplit]
  congr 1
  have hsub : (n : ℝ) / (n : ℝ) ^ (2 / α) = (n : ℝ) ^ (1 - 2 / α) := by
    have h := Real.rpow_sub hnR 1 (2 / α)
    rw [Real.rpow_one] at h
    exact h.symm
  rw [hsub]
  have hring : -(2 / α - 1) = 1 - 2 / α := by ring
  rw [hring]

private lemma scale_div_linear {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c) :
    Tendsto (fun n : ℕ => cor31Scale α c n / (n : ℝ)) atTop (𝓝 0) := by
  have hA : 0 < c * Real.Gamma (-α) :=
    mul_pos hc (BGW.Analysis.StableKernel.Gamma_neg_pos hα.1 hα.2)
  have hα0 : 0 < α := by linarith [hα.1]
  have hexp : 0 < 1 - 1 / α := by
    have hlt : 1 / α < 1 := by
      rw [div_lt_one hα0]
      linarith [hα.1]
    linarith
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - 1 / α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => (c * Real.Gamma (-α)) ^ (1 / α) *
      (n : ℝ) ^ (-(1 - 1 / α))) atTop (𝓝 0) := by
    simpa using hbase.const_mul ((c * Real.Gamma (-α)) ^ (1 / α))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  dsimp only [cor31Scale]
  rw [Real.mul_rpow hA.le hnR.le]
  have hpow : (n : ℝ) ^ (1 / α) / (n : ℝ) = (n : ℝ) ^ (-(1 - 1 / α)) := by
    have h := Real.rpow_sub hnR (1 / α) 1
    rw [Real.rpow_one, show 1 / α - 1 = -(1 - 1 / α) by ring] at h
    exact h.symm
  rw [mul_div_assoc, hpow]

/-- The stable normalization diverges with `n`, dominates `√n`, and is sublinear. -/
theorem scale_asymptotics {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c) :
    Monotone (cor31Scale α c) ∧ Tendsto (cor31Scale α c) atTop atTop ∧
    Tendsto (fun n : ℕ => (n : ℝ) / (cor31Scale α c n) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => cor31Scale α c n / (n : ℝ)) atTop (𝓝 0) := by
  exact ⟨scale_monotone hα hc, scale_tendsto_atTop hα hc, scale_div_sq hα hc,
    scale_div_linear hα hc⟩

/-- Equation (3.2) fixes the retained sample size, its scale, its real-centered
endpoint, and the compensating drift of the inserted steps. -/
theorem retained_parameters {α c p ϑ : ℝ} (hα : 1 < α ∧ α < 2)
    (hc : 0 < c) (hp : p ∈ Ioo (0 : ℝ) 1) {N K : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hcounts : ∀ᶠ k in atTop, 2 ≤ K k ∧ K k ≤ N k + 1)
    (hK : Tendsto (fun k => ((K k : ℝ) - p * N k) /
      (cor31Scale α c (N k) * (1 - p))) atTop (𝓝 ϑ)) :
    let m := fun k => N k + 1 - (K k - 1)
    let b := fun k => (K k : ℤ) - 2
    let μ := p / (1 - p)
    let r := fun k => cor31Scale α c (N k)
    let a := fun k => cor31Scale α (c / (1 - p)) (m k)
    Tendsto (fun k => (m k : ℝ) / (N k + 1)) atTop (𝓝 (1 - p)) ∧
    Tendsto m atTop atTop ∧
    Tendsto (fun k => a k / r k) atTop (𝓝 1) ∧
    Tendsto (fun k => ((b k : ℝ) - m k * μ) / a k) atTop (𝓝 ϑ) ∧
    Tendsto (fun k => ((1 + μ) * m k - (N k + 1)) / r k) atTop (𝓝 (-ϑ)) := by
  let m : ℕ → ℕ := fun k => N k + 1 - (K k - 1)
  let b : ℕ → ℤ := fun k => (K k : ℤ) - 2
  let μ : ℝ := p / (1 - p)
  let r : ℕ → ℝ := fun k => cor31Scale α c (N k)
  let a : ℕ → ℝ := fun k => cor31Scale α (c / (1 - p)) (m k)
  change Tendsto (fun k => (m k : ℝ) / (N k + 1)) atTop (𝓝 (1 - p)) ∧
    Tendsto m atTop atTop ∧
    Tendsto (fun k => a k / r k) atTop (𝓝 1) ∧
    Tendsto (fun k => ((b k : ℝ) - m k * μ) / a k) atTop (𝓝 ϑ) ∧
    Tendsto (fun k => ((1 + μ) * m k - (N k + 1)) / r k) atTop (𝓝 (-ϑ))
  have hqpos : 0 < 1 - p := by linarith [hp.2]
  have hA : 0 < c * Real.Gamma (-α) :=
    mul_pos hc (BGW.Analysis.StableKernel.Gamma_neg_pos hα.1 hα.2)
  have hB : 0 < (c / (1 - p)) * Real.Gamma (-α) :=
    mul_pos (div_pos hc hqpos) (BGW.Analysis.StableKernel.Gamma_neg_pos hα.1 hα.2)
  have hΓ : Real.Gamma (-α) ≠ 0 :=
    (BGW.Analysis.StableKernel.Gamma_neg_pos hα.1 hα.2).ne'
  obtain ⟨_, hscale_top, _, hscale_lin⟩ := scale_asymptotics hα hc
  have hNreal : Tendsto (fun k => (N k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hr_top : Tendsto r atTop atTop := hscale_top.comp hN
  have hr_div_N : Tendsto (fun k : ℕ => r k / (N k : ℝ)) atTop (𝓝 0) :=
    hscale_lin.comp hN
  have hr_inv : Tendsto (fun k => 1 / r k) atTop (𝓝 0) := hr_top.const_div_atTop 1
  have hKerr : Tendsto (fun k => ((K k : ℝ) - p * (N k : ℝ)) / r k) atTop
      (𝓝 (ϑ * (1 - p))) := by
    have h := hK.mul_const (1 - p)
    refine h.congr' ?_
    filter_upwards with k
    dsimp only [r]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hqpos.ne']
  have hKerr_N : Tendsto (fun k => ((K k : ℝ) - p * (N k : ℝ)) / (N k : ℝ)) atTop
      (𝓝 0) := by
    have h := hKerr.mul hr_div_N
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0),
      hr_top.eventually (eventually_gt_atTop 0)] with k hNk hrk
    have hNpos : (N k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNk)
    have hrpos : r k ≠ 0 := ne_of_gt hrk
    field_simp [hNpos, hrpos]
  have hKN : Tendsto (fun k => (K k : ℝ) / (N k : ℝ)) atTop (𝓝 p) := by
    have h := hKerr_N.const_add p
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hNk
    have hNpos : (N k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNk)
    field_simp [hNpos]; ring
  have hN1_top : Tendsto (fun k => (N k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) hNreal
  have hinvN1 : Tendsto (fun k => 1 / ((N k : ℝ) + 1)) atTop (𝓝 0) :=
    hN1_top.const_div_atTop 1
  have hfrac : Tendsto (fun k => (N k : ℝ) / ((N k : ℝ) + 1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hinvN1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards with k
    have hne : (N k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hKN1 : Tendsto (fun k => (K k : ℝ) / ((N k : ℝ) + 1)) atTop (𝓝 p) := by
    have h := hKN.mul hfrac
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hNk
    have hNpos : (N k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNk)
    have hN1ne : (N k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hNpos, hN1ne]
  have hK1 : Tendsto (fun k => ((K k : ℝ) - 1) / ((N k : ℝ) + 1)) atTop (𝓝 p) := by
    have h := hKN1.sub hinvN1
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards with k
    rw [sub_div]
  have h1 : Tendsto (fun k => (m k : ℝ) / ((N k : ℝ) + 1)) atTop (𝓝 (1 - p)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hK1
    refine h.congr' ?_
    filter_upwards [hcounts] with k hk
    have hle : K k - 1 ≤ N k + 1 := by omega
    have h1K : 1 ≤ K k := by omega
    have hcast : (m k : ℝ) = (N k : ℝ) + 1 - ((K k : ℝ) - 1) := by
      dsimp only [m]
      rw [Nat.cast_sub hle, Nat.cast_sub h1K]
      push_cast
      ring
    have hne : (N k : ℝ) + 1 ≠ 0 := by positivity
    rw [hcast]
    field_simp [hne]
  have hfrac_inv : Tendsto (fun k => ((N k : ℝ) + 1) / (N k : ℝ)) atTop (𝓝 1) := by
    have hinvN : Tendsto (fun k => 1 / (N k : ℝ)) atTop (𝓝 0) :=
      hNreal.const_div_atTop 1
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinvN
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hNk
    have hNpos : (N k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNk)
    field_simp [hNpos]
  have hm_over_N : Tendsto (fun k => (m k : ℝ) / (N k : ℝ)) atTop (𝓝 (1 - p)) := by
    have h := h1.mul hfrac_inv
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hNk
    have hNpos : (N k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNk)
    have hN1ne : (N k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hNpos, hN1ne]
  have hmtop : Tendsto m atTop atTop := by
    have h := Tendsto.pos_mul_atTop hqpos hm_over_N hNreal
    have h' : Tendsto (fun k => (m k : ℝ)) atTop atTop := by
      refine h.congr' ?_
      filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hNk
      have hNpos : (N k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNk)
      field_simp [hNpos]
    exact tendsto_natCast_atTop_iff.mp h'
  have ha_over_r : Tendsto (fun k => a k / r k) atTop (𝓝 1) := by
    have hbase : Tendsto (fun k => (m k : ℝ) / ((1 - p) * (N k : ℝ))) atTop (𝓝 1) := by
      have h := hm_over_N.div_const (1 - p)
      rw [div_self hqpos.ne'] at h
      refine h.congr' ?_
      filter_upwards with k
      field_simp [hqpos.ne']
    have hcont : ContinuousAt (fun x : ℝ => x ^ (1 / α)) 1 :=
      Real.continuousAt_rpow_const 1 (1 / α) (Or.inl one_ne_zero)
    have hpow : Tendsto (fun k => ((m k : ℝ) / ((1 - p) * (N k : ℝ))) ^ (1 / α))
        atTop (𝓝 1) := by
      have h := hcont.tendsto.comp hbase
      simpa [Function.comp_def, Real.one_rpow] using h
    refine hpow.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hNk
    have hNpos : (N k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNk)
    have hAN : 0 ≤ (c * Real.Gamma (-α)) * (N k : ℝ) :=
      mul_nonneg hA.le (Nat.cast_nonneg _)
    have hBM : 0 ≤ ((c / (1 - p)) * Real.Gamma (-α)) * (m k : ℝ) :=
      mul_nonneg hB.le (Nat.cast_nonneg _)
    dsimp only [a, r, cor31Scale]
    rw [← Real.div_rpow hBM hAN]
    congr 1
    field_simp [hqpos.ne', hc.ne', hΓ, hNpos]
  have hr_over_a : Tendsto (fun k => r k / a k) atTop (𝓝 1) := by
    have h := ha_over_r.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr' ?_
    filter_upwards with k
    rw [inv_div]
  have hq_r_top : Tendsto (fun k => r k * (1 - p)) atTop atTop :=
    hr_top.atTop_mul_const hqpos
  have h2r : Tendsto (fun k => 2 / (r k * (1 - p))) atTop (𝓝 0) :=
    hq_r_top.const_div_atTop 2
  have hinner : Tendsto (fun k => ((K k : ℝ) - p * (N k : ℝ)) / (r k * (1 - p)) -
      2 / (r k * (1 - p))) atTop (𝓝 ϑ) := by
    have h := hK.sub h2r
    rw [sub_zero] at h
    simpa only [r] using h
  have hpart4 : Tendsto (fun k => ((b k : ℝ) - m k * μ) / a k) atTop (𝓝 ϑ) := by
    have h := hinner.mul hr_over_a
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hcounts, hN.eventually (eventually_gt_atTop 0)] with k hk hNk
    have hle : K k - 1 ≤ N k + 1 := by omega
    have h1K : 1 ≤ K k := by omega
    have hcast_m : (m k : ℝ) = (N k : ℝ) + 2 - (K k : ℝ) := by
      dsimp only [m]
      rw [Nat.cast_sub hle, Nat.cast_sub h1K]
      push_cast
      ring
    have hcast_b : (b k : ℝ) = (K k : ℝ) - 2 := by
      dsimp only [b]
      push_cast
      ring
    have hNpos : (N k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hNk)
    have hmpos : 0 < m k := by
      dsimp only [m]
      omega
    have hscale : r k ≠ 0 := by
      dsimp only [r]
      exact (cor31Scale_pos hα hc (by exact_mod_cast (ne_of_gt hNk))).ne'
    have ha_ne : a k ≠ 0 := by
      dsimp only [a]
      exact (cor31Scale_pos hα (div_pos hc hqpos)
        (Nat.pos_iff_ne_zero.mp hmpos)).ne'
    have hq_r_ne : r k * (1 - p) ≠ 0 := mul_ne_zero hscale hqpos.ne'
    rw [hcast_b, hcast_m]
    dsimp only [μ]
    field_simp [hqpos.ne', hscale, ha_ne, hq_r_ne]; ring
  have hpart5 : Tendsto (fun k => ((1 + μ) * m k - (N k + 1)) / r k) atTop (𝓝 (-ϑ)) := by
    have h := hinner.neg.sub hr_inv
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hcounts, hN.eventually (eventually_gt_atTop 0)] with k hk hNk
    have hle : K k - 1 ≤ N k + 1 := by omega
    have h1K : 1 ≤ K k := by omega
    have hcast_m : (m k : ℝ) = (N k : ℝ) + 2 - (K k : ℝ) := by
      dsimp only [m]
      rw [Nat.cast_sub hle, Nat.cast_sub h1K]
      push_cast
      ring
    have hscale : r k ≠ 0 := by
      dsimp only [r]
      exact (cor31Scale_pos hα hc (by exact_mod_cast (ne_of_gt hNk))).ne'
    have hq_r_ne : r k * (1 - p) ≠ 0 := mul_ne_zero hscale hqpos.ne'
    rw [hcast_m]
    dsimp only [μ]
    field_simp [hqpos.ne', hscale, hq_r_ne]; ring
  have h1_goal : Tendsto (fun k => (m k : ℝ) / (N k + 1)) atTop (𝓝 (1 - p)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using h1
  exact ⟨h1_goal, hmtop, ha_over_r, hpart4, hpart5⟩

end Cor31

end LevyMaps
