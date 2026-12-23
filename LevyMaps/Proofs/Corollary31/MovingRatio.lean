module

public import LevyMaps.Proofs.Corollary31.WordDefinitions
public import LevyMaps.Proofs.Corollary31.RetainedLaw
public import BGW.Analysis.RegularVariation.Consequences
public import BGW.StableTrees.Attraction.TransformConvergence
public import BGW.StableTrees.Scalar.DensityPositive

/-!
# Limit of the prefix densities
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

private lemma floor_mul_le_self {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    ⌊s * n⌋₊ ≤ n := by
  have hnn : 0 ≤ s * (n : ℝ) := mul_nonneg hs0 (Nat.cast_nonneg n)
  have hle : (⌊s * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) :=
    (Nat.floor_le hnn).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  exact_mod_cast hle

private lemma tendsto_remaining_div {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Tendsto (fun n : ℕ => ((n - ⌊s * n⌋₊ : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 - s)) := by
  have hfloor : Tendsto (fun n : ℕ => (⌊s * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) hs0).comp tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hfloor
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (n : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub (floor_mul_le_self hs0 hs1 n)]
  field_simp

private lemma tendsto_remaining_atTop {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => n - ⌊s * n⌋₊) atTop atTop := by
  have hκ : 0 < 1 - s := sub_pos.mpr hs.2
  have hratio := tendsto_remaining_div hs.1.le hs.2.le
  have h1 : Tendsto (fun n : ℕ => (((n - ⌊s * n⌋₊ : ℕ) : ℝ) / (n : ℝ)) * (n : ℝ))
      atTop atTop :=
    Tendsto.pos_mul_atTop hκ hratio tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => ((n - ⌊s * n⌋₊ : ℕ) : ℝ)) atTop atTop := by
    refine h1.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  exact tendsto_natCast_atTop_iff.mp h2

private lemma tendsto_a_atTop (ν : Measure ℤ) [IsProbabilityMeasure ν] {α : ℝ}
    {a : ℕ → ℝ} (ha : Monotone a) (h : IsStableAttracted ν α (mean ν) a) :
    Tendsto a atTop atTop := by
  obtain ⟨N, hN⟩ := h.pos
  let N' := max N 1
  have hN' : 0 < a N' := hN N' (le_max_left _ _)
  let b : ℕ → ℝ := fun n => if n ≤ N' then a N' else a n
  have hb_mono : Monotone b := by
    intro i j hij
    dsimp only [b]
    by_cases hi : i ≤ N'
    · by_cases hj : j ≤ N'
      · simp [hi, hj]
      · simp only [hi, hj, ite_true, ite_false]
        exact ha (by omega)
    · have hj : ¬ j ≤ N' := fun hj => hi (hij.trans hj)
      simp only [hi, hj, ite_false]
      exact ha hij
  have hb_pos : ∀ n : ℕ, 1 ≤ n → 0 < b n := by
    intro n hn
    dsimp only [b]
    split_ifs with hnN
    · exact hN'
    · exact hN n (le_trans (le_max_left _ _) (le_of_lt (not_le.mp hnN)))
  have hrv_b : BGW.Analysis.RegularVariation.RegularlyVaryingSeq (1 / α) b := by
    intro c hc
    refine (BGW.StableTrees.Attraction.TransformConvergence.regularlyVaryingSeq ν h c hc).congr' ?_
    have hfloor_top : Tendsto (fun n : ℕ => ⌊c * (n : ℝ)⌋₊) atTop atTop :=
      tendsto_nat_floor_mul_atTop c hc
    filter_upwards [eventually_ge_atTop N',
      hfloor_top.eventually (eventually_ge_atTop N')] with n hn hfn
    have hbn : b n = a n := by
      dsimp only [b]
      by_cases hle : n ≤ N'
      · have : n = N' := le_antisymm hle hn
        subst n
        simp
      · simp [hle]
    have hbf : b ⌊c * (n : ℝ)⌋₊ = a ⌊c * (n : ℝ)⌋₊ := by
      dsimp only [b]
      by_cases hle : ⌊c * (n : ℝ)⌋₊ ≤ N'
      · have : ⌊c * (n : ℝ)⌋₊ = N' := le_antisymm hle hfn
        rw [this]
        simp
      · simp [hle]
    rw [hbn, hbf]
  have hb_top : Tendsto b atTop atTop :=
    hrv_b.tendsto_atTop hb_mono hb_pos (one_div_pos.mpr (by linarith [h.alpha_mem.1]))
  refine hb_top.congr' ?_
  filter_upwards [eventually_ge_atTop N'] with n hn
  dsimp only [b]
  by_cases hle : n ≤ N'
  · have : n = N' := le_antisymm hle hn
    subst n
    simp
  · simp [hle]

private lemma tendsto_norming_mul_intWalkProb (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {α : ℝ} {a : ℕ → ℝ} (ha : Monotone a)
    (hint : Integrable (fun j : ℤ => (j : ℝ)) ν) (hspan : ¬ IsLatticeLaw ν)
    (h : IsStableAttracted ν α (mean ν) a)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {b : ℕ → ℤ} {z : ℝ}
    (hz : Tendsto (fun k => ((b k : ℝ) - m k * mean ν) / a (m k)) atTop (𝓝 z)) :
    Tendsto (fun k => a (m k) * intWalkProb ν (m k) (b k)) atTop
      (𝓝 (Scalar.stableDensity α z)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Scalar.AbstractLaw.llt_abstract ν hint hspan ha h (half_pos hε)
  have hcont := ((Scalar.continuous_stableDensity h.alpha_mem).tendsto z).comp hz
  obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp hcont (ε / 2) (half_pos hε)
  obtain ⟨K2, hK2⟩ := eventually_atTop.mp (hm.eventually (eventually_ge_atTop N))
  refine ⟨max K1 K2, fun k hk => ?_⟩
  have hk1 : K1 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : K2 ≤ k := le_trans (le_max_right _ _) hk
  have hllt := hN (m k) (hK2 k hk2) (b k)
  have hdist : |Scalar.stableDensity α (((b k : ℝ) - m k * mean ν) / a (m k)) -
      Scalar.stableDensity α z| < ε / 2 := by
    have h := hK1 k hk1
    rw [Real.dist_eq] at h
    simpa only [Function.comp_apply] using h
  rw [Real.dist_eq]
  have htri : |a (m k) * intWalkProb ν (m k) (b k) - Scalar.stableDensity α z| ≤
      |a (m k) * intWalkProb ν (m k) (b k) -
        Scalar.stableDensity α (((b k : ℝ) - m k * mean ν) / a (m k))| +
      |Scalar.stableDensity α (((b k : ℝ) - m k * mean ν) / a (m k)) -
        Scalar.stableDensity α z| := by
    rw [← sub_add_sub_cancel]
    exact abs_add_le _ _
  exact htri.trans_lt (by linarith)

private lemma tendsto_norming_ratio_remaining (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {α : ℝ} {a : ℕ → ℝ} (h : IsStableAttracted ν α (mean ν) a)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun k => a (m k) / a (m k - ⌊s * m k⌋₊)) atTop
      (𝓝 ((1 - s) ^ (-1 / α))) := by
  let R : ℕ → ℕ := fun n => n - ⌊s * n⌋₊
  have hR_ratio : Tendsto (fun n : ℕ => (R n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - s)) :=
    tendsto_remaining_div hs.1.le hs.2.le
  have hκ : 0 < 1 - s := sub_pos.mpr hs.2
  have h1 : Tendsto (fun n : ℕ => a (R n) / a n) atTop (𝓝 ((1 - s) ^ (1 / α))) :=
    BGW.StableTrees.Attraction.TransformConvergence.tendsto_div_of_tendsto_div' ν h h hκ hR_ratio
  have h2 : Tendsto (fun k : ℕ => a (R (m k)) / a (m k)) atTop
      (𝓝 ((1 - s) ^ (1 / α))) := h1.comp hm
  have h3 := h2.inv₀ (Real.rpow_pos_of_pos hκ (1 / α)).ne'
  have hpow : ((1 - s) ^ (1 / α))⁻¹ = (1 - s) ^ (-1 / α) := by
    rw [← Real.rpow_neg hκ.le]
    congr 1
    ring
  rw [hpow] at h3
  refine h3.congr ?_
  intro k
  dsimp only [R]
  rw [inv_div]

/-- The lattice-uniform local limit yields a uniform bound for the discrete prefix
ratios and their convergence along every convergent sequence of prefix endpoints.
The real centering is used in both the numerator and denominator. -/
theorem movingRatio_limit (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {α : ℝ} {a : ℕ → ℝ} (ha : Monotone a)
    (hint : Integrable (fun j : ℤ => (j : ℝ)) ν) (hspan : ¬ IsLatticeLaw ν)
    (h : IsStableAttracted ν α (mean ν) a)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {b : ℕ → ℤ} {z : ℝ}
    (hz : Tendsto (fun k => ((b k : ℝ) - m k * mean ν) / a (m k)) atTop (𝓝 z))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∃ C : ℝ, ∀ᶠ k in atTop, ∀ x : ℝ, 0 ≤ movingRatio ν (m k) (b k) (a (m k)) s x ∧
      movingRatio ν (m k) (b k) (a (m k)) s x ≤ C) ∧
    ∀ {x : ℕ → ℝ} {y : ℝ}, Tendsto x atTop (𝓝 y) →
      Tendsto (fun k => movingRatio ν (m k) (b k) (a (m k)) s (x k)) atTop
        (𝓝 (stableDensityAt α (1 - s) (z - y) / Scalar.stableDensity α z)) := by
  have hα := h.alpha_mem
  have hκ : 0 < 1 - s := sub_pos.mpr hs.2
  let L : ℝ := (1 - s) ^ (-1 / α)
  have hLpos : 0 < L := Real.rpow_pos_of_pos hκ _
  have ha_top : Tendsto a atTop atTop := tendsto_a_atTop ν ha h
  have hntop : Tendsto (fun k => m k - ⌊s * m k⌋₊) atTop atTop :=
    (tendsto_remaining_atTop hs).comp hm
  have h_a_n_top : Tendsto (fun k => a (m k - ⌊s * m k⌋₊)) atTop atTop :=
    ha_top.comp hntop
  have hden_lim : Tendsto (fun k => a (m k) * intWalkProb ν (m k) (b k)) atTop
      (𝓝 (Scalar.stableDensity α z)) :=
    tendsto_norming_mul_intWalkProb ν ha hint hspan h hm hz
  have hp_pos : 0 < Scalar.stableDensity α z := stableDensity_pos hα z
  have hratio_lim : Tendsto (fun k => a (m k) / a (m k - ⌊s * m k⌋₊)) atTop (𝓝 L) :=
    tendsto_norming_ratio_remaining ν h hm hs
  have hm_pos : ∀ᶠ k in atTop, 0 < a (m k) := by
    obtain ⟨N, hN⟩ := h.pos
    exact (hm.eventually (eventually_ge_atTop N)).mono fun k hk => hN (m k) hk
  have hn_pos : ∀ᶠ k in atTop, 0 < a (m k - ⌊s * m k⌋₊) := by
    obtain ⟨N, hN⟩ := h.pos
    exact (hntop.eventually (eventually_ge_atTop N)).mono fun k hk => hN _ hk
  obtain ⟨Krat, hKrat⟩ := Metric.tendsto_atTop.mp hratio_lim (1 : ℝ) one_pos
  constructor
  · obtain ⟨Nllt, hNllt⟩ := Scalar.AbstractLaw.llt_abstract ν hint hspan ha h one_pos
    obtain ⟨M, hM0, hM⟩ := Scalar.exists_stableDensity_le (α := α)
    refine ⟨(L + 1) * (1 + M) / (Scalar.stableDensity α z / 2), ?_⟩
    filter_upwards [hden_lim.eventually (lt_mem_nhds (half_lt_self hp_pos)), hm_pos, hn_pos,
      eventually_ge_atTop Krat, hntop.eventually (eventually_ge_atTop Nllt)] with k hden_gt ham han
      hkrat hkllt x
    have hden_pos : 0 < intWalkProb ν (m k) (b k) :=
      pos_of_mul_pos_right (lt_trans (half_pos hp_pos) hden_gt) ham.le
    let j : ℕ := ⌊s * m k⌋₊
    let q : ℤ := ⌊a (m k) * x + (j : ℝ) * mean ν + 1 / 2⌋
    have hj_le : j ≤ m k := floor_mul_le_self hs.1.le hs.2.le (m k)
    have hdist := hKrat k hkrat
    rw [Real.dist_eq] at hdist
    have hrat_lt : a (m k) / a (m k - j) < L + 1 := by
      have h := (abs_lt.mp hdist).2
      dsimp only [j]
      linarith
    have hllt := hNllt (m k - j) hkllt (b k - q)
    have hnum_nonneg : 0 ≤ intWalkProb ν (m k - j) (b k - q) := by
      simp [intWalkProb]
    have hnum_bound : a (m k - j) * intWalkProb ν (m k - j) (b k - q) ≤ 1 + M := by
      have hdens_le : Scalar.stableDensity α
          ((((b k - q : ℤ) : ℝ) - ((m k - j : ℕ) : ℝ) * mean ν) / a (m k - j)) ≤ M :=
        (le_abs_self _).trans (hM _)
      have hle := (abs_le.mp hllt).2
      linarith
    have hamE : a (m k) ≠ 0 := ham.ne'
    have hanE : a (m k - j) ≠ 0 := han.ne'
    constructor
    · change 0 ≤ intWalkProb ν (m k - ⌊s * m k⌋₊)
        (b k - ⌊a (m k) * x + (⌊s * m k⌋₊ : ℝ) * mean ν + 1 / 2⌋) /
        intWalkProb ν (m k) (b k)
      exact div_nonneg hnum_nonneg hden_pos.le
    · have hratio_eq : movingRatio ν (m k) (b k) (a (m k)) s x =
          (a (m k) * intWalkProb ν (m k - j) (b k - q)) /
            (a (m k) * intWalkProb ν (m k) (b k)) := by
        dsimp only [movingRatio]
        exact (mul_div_mul_left (intWalkProb ν (m k - j) (b k - q))
          (intWalkProb ν (m k) (b k)) hamE).symm
      rw [hratio_eq]
      have ham_num_le : a (m k) * intWalkProb ν (m k - j) (b k - q) ≤
          (L + 1) * (1 + M) := by
        have hfact : a (m k) * intWalkProb ν (m k - j) (b k - q) =
            (a (m k) / a (m k - j)) *
              (a (m k - j) * intWalkProb ν (m k - j) (b k - q)) := by
          field_simp [hanE]
        rw [hfact]
        exact mul_le_mul hrat_lt.le hnum_bound (mul_nonneg han.le hnum_nonneg)
          (by linarith)
      have hA_nonneg : 0 ≤ (L + 1) * (1 + M) := mul_nonneg (by linarith) (by linarith)
      have h1 : (a (m k) * intWalkProb ν (m k - j) (b k - q)) /
            (a (m k) * intWalkProb ν (m k) (b k)) ≤
          ((L + 1) * (1 + M)) / (a (m k) * intWalkProb ν (m k) (b k)) :=
        div_le_div_of_nonneg_right ham_num_le (lt_trans (half_pos hp_pos) hden_gt).le
      have h2 : ((L + 1) * (1 + M)) / (a (m k) * intWalkProb ν (m k) (b k)) ≤
          ((L + 1) * (1 + M)) / (Scalar.stableDensity α z / 2) :=
        div_le_div_of_nonneg_left hA_nonneg (half_pos hp_pos) hden_gt.le
      exact h1.trans h2
  · intro x y hx
    let j : ℕ → ℕ := fun k => ⌊s * (m k)⌋₊
    let n : ℕ → ℕ := fun k => m k - j k
    let q : ℕ → ℤ := fun k => ⌊a (m k) * x k + (j k : ℝ) * mean ν + 1 / 2⌋
    let c : ℕ → ℤ := fun k => b k - q k
    let err : ℕ → ℝ := fun k =>
      (q k : ℝ) - (a (m k) * x k + (j k : ℝ) * mean ν + 1 / 2)
    have hntop' : Tendsto n atTop atTop := hntop
    have hratio_lim' : Tendsto (fun k => a (m k) / a (n k)) atTop (𝓝 L) := hratio_lim
    have herr_bound : ∀ k, |err k| ≤ 1 := by
      intro k
      let t : ℝ := a (m k) * x k + (j k : ℝ) * mean ν + 1 / 2
      have hq_eq : (q k : ℝ) = (⌊t⌋ : ℝ) := by
        dsimp only [q, t]
      have h1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
      have h2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
      have herr_nonpos : err k ≤ 0 := by
        dsimp only [err, t]
        rw [hq_eq]
        change (⌊t⌋ : ℝ) - t ≤ 0
        exact sub_nonpos.mpr h1
      have herr_gt : -1 < err k := by
        dsimp only [err, t]
        rw [hq_eq]
        change -1 < (⌊t⌋ : ℝ) - t
        linarith
      rw [abs_of_nonpos herr_nonpos]
      linarith
    have herr_div : Tendsto (fun k => err k / a (n k)) atTop (𝓝 0) :=
      tendsto_bdd_div_atTop_nhds_zero
        (Eventually.of_forall fun k => (abs_le.mp (herr_bound k)).1)
        (Eventually.of_forall fun k => (abs_le.mp (herr_bound k)).2)
        h_a_n_top
    have hhalf_div : Tendsto (fun k => (1 / 2 : ℝ) / a (n k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h_a_n_top
    have hfirst : Tendsto (fun k =>
        (((b k : ℝ) - (m k : ℝ) * mean ν) / a (m k)) *
          (a (m k) / a (n k))) atTop (𝓝 (z * L)) := hz.mul hratio_lim'
    have hsecond : Tendsto (fun k => ((j k : ℝ) * mean ν - (q k : ℝ)) / a (n k)) atTop
        (𝓝 (-(L * y))) := by
      have hcomb := (((hratio_lim'.mul hx).neg.sub hhalf_div).sub herr_div)
      have hcomb' : Tendsto (fun k => -((a (m k) / a (n k)) * x k) -
          (1 / 2 : ℝ) / a (n k) - err k / a (n k)) atTop (𝓝 (-(L * y))) := by
        simpa only [sub_zero] using hcomb
      refine hcomb'.congr' ?_
      filter_upwards [hm_pos, hn_pos] with k ham han
      have hanE : a (n k) ≠ 0 := han.ne'
      dsimp only [err, q, j, n]
      field_simp [hanE]
      ring
    have harg : Tendsto (fun k => ((c k : ℝ) - (n k : ℝ) * mean ν) / a (n k)) atTop
        (𝓝 ((z - y) * L)) := by
      have hsum := hfirst.add hsecond
      have hlim : z * L + -(L * y) = (z - y) * L := by ring
      rw [hlim] at hsum
      refine hsum.congr' ?_
      filter_upwards [hm_pos, hn_pos] with k ham han
      have hanE : a (n k) ≠ 0 := han.ne'
      have hamE : a (m k) ≠ 0 := ham.ne'
      have hj_le : j k ≤ m k := floor_mul_le_self hs.1.le hs.2.le (m k)
      dsimp only [c, n, j]
      rw [Int.cast_sub, Nat.cast_sub hj_le]
      have hjk : (j k : ℝ) = (⌊s * (m k : ℝ)⌋₊ : ℝ) := rfl
      rw [hjk]
      field_simp [hanE, hamE]
      rw [show ⌊(m k : ℝ) * s⌋₊ = ⌊s * (m k : ℝ)⌋₊ by rw [mul_comm]]
      ring
    have hnum_lim : Tendsto (fun k => a (n k) * intWalkProb ν (n k) (c k)) atTop
        (𝓝 (Scalar.stableDensity α ((z - y) * L))) :=
      tendsto_norming_mul_intWalkProb ν ha hint hspan h hntop' harg
    have hnum_scaled : Tendsto (fun k => a (m k) * intWalkProb ν (n k) (c k)) atTop
        (𝓝 (L * Scalar.stableDensity α ((z - y) * L))) := by
      have hprod := hratio_lim'.mul hnum_lim
      refine hprod.congr' ?_
      filter_upwards [hn_pos] with k han
      have hanE : a (n k) ≠ 0 := han.ne'
      dsimp only [n, j]
      field_simp [hanE]
    have hnum_target : Tendsto (fun k => a (m k) * intWalkProb ν (n k) (c k)) atTop
        (𝓝 (stableDensityAt α (1 - s) (z - y))) := by
      have heq : stableDensityAt α (1 - s) (z - y) =
          L * Scalar.stableDensity α ((z - y) * L) := by
        dsimp only [L]
        unfold stableDensityAt
        rw [mul_comm (z - y) ((1 - s) ^ (-1 / α))]
      rw [heq]
      exact hnum_scaled
    have hdiv := hnum_target.div hden_lim hp_pos.ne'
    refine hdiv.congr' ?_
    filter_upwards [hm_pos] with k ham
    have hamE : a (m k) ≠ 0 := ham.ne'
    dsimp only [movingRatio, n, j, c, q]
    exact mul_div_mul_left
      (intWalkProb ν (m k - ⌊s * m k⌋₊)
        (b k - ⌊a (m k) * x k + (⌊s * m k⌋₊ : ℝ) * mean ν + 1 / 2⌋))
      (intWalkProb ν (m k) (b k)) hamE

end Cor31

end LevyMaps
