module

public import LevyMaps.Proofs.Levy.BridgePrefix
public import BGW.StableTrees.BridgeProjectiveClose
public import BGW.StableTrees.BridgeProjective
public import BGW.Skorokhod.MeasurableExtrema
public import BGW.Skorokhod.MeasurableLaws
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Proof of the bridge law
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod BGW.StableTrees Filter Topology
open scoped NNReal ENNReal unitInterval Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

/-! ### Auxiliary constructions for the bridge limit -/

/-- The increment path after `1/2`: `t ↦ f (1/2 + t) - f (1/2)` on `[0, r]`. -/
private noncomputable def incrementAtHalf (r : ℝ) (hr : 0 ≤ r) (f : D (1 / 2 + r) ℝ) : D r ℝ where
  toFun t := f ⟨1 / 2 + t, by linarith [t.2.1], by linarith [t.2.2]⟩ -
    f ⟨1 / 2, by norm_num, by linarith [hr]⟩
  isCadlag' := by
    let inc : Set.Icc (0 : ℝ) r → Set.Icc (0 : ℝ) (1 / 2 + r) := fun t =>
      ⟨1 / 2 + t, by linarith [t.2.1], by linarith [t.2.2]⟩
    have hinc : Continuous inc :=
      Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _
    have hcad : IsCadlag (f ∘ inc) := by
      constructor
      · intro x
        have hmap : Set.MapsTo inc (Set.Ioi x) (Set.Ioi (inc x)) := by
          intro y hy
          change (y : ℝ) > (x : ℝ) at hy
          change 1 / 2 + (y : ℝ) > 1 / 2 + (x : ℝ)
          linarith
        exact (isCadlag f).isRightContinuous (inc x) |>.comp
          (hinc.continuousAt.continuousWithinAt) hmap
      · intro x
        obtain ⟨l, hl⟩ := (isCadlag f).tendsto_nhdsLT (inc x)
        have hmem : ∀ᶠ y in 𝓝[<] x, inc y ∈ Set.Iio (inc x) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          change (y : ℝ) < (x : ℝ) at hy
          change 1 / 2 + (y : ℝ) < 1 / 2 + (x : ℝ)
          linarith
        have hincLeft : Tendsto inc (𝓝[<] x) (𝓝[<] (inc x)) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨tendsto_nhdsWithin_of_tendsto_nhds hinc.continuousAt, hmem⟩
        exact ⟨l, hl.comp hincLeft⟩
    exact hcad.continuous_comp (g := fun y : ℝ => y - f ⟨1 / 2, by norm_num, by linarith [hr]⟩)
      (by fun_prop)

/-- `incrementAtHalf` is Borel measurable. -/
private lemma measurable_incrementAtHalf {r : ℝ} (hr : 0 ≤ r) :
    Measurable (incrementAtHalf r hr) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (incrementAtHalf r hr)
      (inferInstance : MeasurableSpace (D r ℝ)) ≤
    (inferInstance : MeasurableSpace (D (1 / 2 + r) ℝ))
  rw [measurableSpace_eq_iSup_comap_eval (T := r) (E := ℝ) (S := Set.univ)
    dense_univ hr (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  have h0 : 0 ≤ 1 / 2 + (t : ℝ) := by linarith [t.property.1]
  have h1 : 1 / 2 + (t : ℝ) ≤ 1 / 2 + r := by linarith [t.property.2]
  have hdiff : Measurable (fun f : D (1 / 2 + r) ℝ =>
      f ⟨1 / 2 + (t : ℝ), h0, h1⟩ - f ⟨1 / 2, by norm_num, by linarith [hr]⟩) :=
    (measurable_eval _).sub (measurable_eval _)
  simpa only [incrementAtHalf, coe_mk] using hdiff.comap_le

/-- Oscillation of a càdlàg path over an order-connected set of times. -/
private noncomputable def oscOn {T : ℝ} (J : Set (Set.Icc (0 : ℝ) T)) (g : D T ℝ) : ℝ :=
  (⨆ t : J, g t.1) - (⨅ t : J, g t.1)

/-- Oscillation over an order-connected time set is measurable. -/
private lemma measurable_oscOn {T : ℝ} {J : Set (Set.Icc (0 : ℝ) T)}
    (hJ : J.OrdConnected) : Measurable (oscOn J) := by
  have h1 : Measurable (fun g : D T ℝ => ⨆ t : J, g t.1) := measurable_iSup_eval hJ
  have h2 : Measurable (fun g : D T ℝ => ⨅ t : J, g t.1) := measurable_iInf_eval hJ
  exact h1.sub h2

private lemma bddAbove_range_comp {T : ℝ} {J : Set (Set.Icc (0 : ℝ) T)} (g : D T ℝ) :
    BddAbove (Set.range (fun t : J => g t.1)) :=
  (isBounded_range g).bddAbove.mono (by
    rintro _ ⟨t, rfl⟩
    exact ⟨t.1, rfl⟩)

private lemma bddBelow_range_comp {T : ℝ} {J : Set (Set.Icc (0 : ℝ) T)} (g : D T ℝ) :
    BddBelow (Set.range (fun t : J => g t.1)) :=
  (isBounded_range g).bddBelow.mono (by
    rintro _ ⟨t, rfl⟩
    exact ⟨t.1, rfl⟩)

/-- Two values in an interval differ by at most its oscillation. -/
private lemma abs_sub_le_oscOn {T : ℝ} {J : Set (Set.Icc (0 : ℝ) T)} (g : D T ℝ)
    (u v : J) : |g u.1 - g v.1| ≤ oscOn J g := by
  have hu : g u.1 ≤ ⨆ t : J, g t.1 := le_ciSup (bddAbove_range_comp g) u
  have hv : ⨅ t : J, g t.1 ≤ g v.1 := ciInf_le (bddBelow_range_comp g) v
  have hvu : g v.1 ≤ ⨆ t : J, g t.1 := le_ciSup (bddAbove_range_comp g) v
  have hu' : ⨅ t : J, g t.1 ≤ g u.1 := ciInf_le (bddBelow_range_comp g) u
  rw [oscOn, abs_le]
  constructor <;> linarith

/-- Oscillation is nonnegative. -/
private lemma oscOn_nonneg {T : ℝ} {J : Set (Set.Icc (0 : ℝ) T)} (g : D T ℝ) :
    0 ≤ oscOn J g := by
  by_cases hJ : J.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hJ
    have : Nonempty J := ⟨⟨t₀, ht₀⟩⟩
    have hu : g t₀ ≤ ⨆ t : J, g t.1 := le_ciSup (bddAbove_range_comp g) ⟨t₀, ht₀⟩
    have hv : ⨅ t : J, g t.1 ≤ g t₀ := ciInf_le (bddBelow_range_comp g) ⟨t₀, ht₀⟩
    rw [oscOn]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hJ
    simp [oscOn, hJ]

/-- A path staying within `ε` of `L` on a nonempty time set has oscillation at most `2ε`. -/
private lemma oscOn_le_of_abs_sub_le {T : ℝ} {J : Set (Set.Icc (0 : ℝ) T)}
    (hJ : J.Nonempty) (g : D T ℝ) {L ε : ℝ} (h : ∀ t : J, |g t.1 - L| ≤ ε) :
    oscOn J g ≤ 2 * ε := by
  obtain ⟨t₀, ht₀⟩ := hJ
  have : Nonempty J := ⟨⟨t₀, ht₀⟩⟩
  have hsup : (⨆ t : J, g t.1) ≤ L + ε := by
    apply ciSup_le
    intro t
    have := (abs_le.mp (h t)).2
    linarith
  have hinf : L - ε ≤ ⨅ t : J, g t.1 := by
    apply le_ciInf
    intro t
    have := (abs_le.mp (h t)).1
    linarith
  rw [oscOn]
  linarith

/-- Oscillation is monotone under inclusion of time sets. -/
private lemma oscOn_subset_le {T : ℝ} {J₁ J₂ : Set (Set.Icc (0 : ℝ) T)}
    (hsub : J₁ ⊆ J₂) (g : D T ℝ) : oscOn J₁ g ≤ oscOn J₂ g := by
  by_cases hne : J₁.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have : Nonempty J₁ := ⟨⟨t₀, ht₀⟩⟩
    have hsup : (⨆ t : J₁, g t.1) ≤ ⨆ t : J₂, g t.1 := by
      apply ciSup_le
      intro t
      have ht : t.1 ∈ J₂ := hsub t.2
      exact le_ciSup (bddAbove_range_comp g) ⟨t.1, ht⟩
    have hinf : (⨅ t : J₂, g t.1) ≤ ⨅ t : J₁, g t.1 := by
      apply le_ciInf
      intro t
      have ht : t.1 ∈ J₂ := hsub t.2
      exact ciInf_le (bddBelow_range_comp g) ⟨t.1, ht⟩
    rw [oscOn, oscOn]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hzero : oscOn J₁ g = 0 := by simp [oscOn, hne]
    rw [hzero]
    exact oscOn_nonneg g

/-- If `x < oscOn J g` (with `x ≥ 0`), two values in `J` differ by more than `x`. -/
private lemma exists_sub_gt_of_oscOn_lt {T : ℝ} {J : Set (Set.Icc (0 : ℝ) T)}
    (g : D T ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < oscOn J g) :
    ∃ u v : J, x < g u.1 - g v.1 := by
  by_cases hne : J.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have : Nonempty J := ⟨⟨t₀, ht₀⟩⟩
    have h : (⨅ t : J, g t.1) + x < ⨆ t : J, g t.1 := by
      rw [oscOn] at hx
      linarith
    obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup h
    have h2 : (⨅ t : J, g t.1) < g u.1 - x := by linarith
    obtain ⟨v, hv⟩ := exists_lt_of_ciInf_lt h2
    exact ⟨u, v, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : oscOn J g = 0 := by simp [oscOn, hne]
    linarith

/-- The times in `[0, r]` that are at least `1/2 - δ`. -/
private def Jshift (δ r : ℝ) : Set (Set.Icc (0 : ℝ) r) :=
  {t | (1 / 2 - δ : ℝ) ≤ (t : ℝ)}

private lemma ordConnected_Jshift (δ r : ℝ) : (Jshift δ r).OrdConnected := by
  constructor
  intro x hx y _ z hz
  change 1 / 2 - δ ≤ (x : ℝ) at hx
  change 1 / 2 - δ ≤ (z : ℝ)
  exact hx.trans hz.1

/-- The times in `[0, 1/2]` lying in `[1/2 - δ, 1/2)`. -/
private def Jhalf (δ : ℝ) : Set (Set.Icc (0 : ℝ) (1 / 2)) :=
  {t | (1 / 2 - δ : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) < 1 / 2}

private lemma ordConnected_Jhalf (δ : ℝ) : (Jhalf δ).OrdConnected := by
  constructor
  intro x hx y hy z hz
  change 1 / 2 - δ ≤ (x : ℝ) ∧ (x : ℝ) < 1 / 2 at hx
  change 1 / 2 - δ ≤ (z : ℝ) ∧ (z : ℝ) < 1 / 2
  exact ⟨hx.1.trans hz.1, lt_of_le_of_lt hz.2 hy.2⟩

/-- Oscillation on the interval `[1/2 - δ, 1/2)` for a path on `[0, 1/2]`. -/
private noncomputable def oscHalf (δ : ℝ) : D (1 / 2) ℝ → ℝ := oscOn (Jhalf δ)

private lemma measurable_oscHalf (δ : ℝ) : Measurable (oscHalf δ) :=
  measurable_oscOn (ordConnected_Jhalf δ)

private lemma Jhalf_nonempty {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    (Jhalf δ).Nonempty := by
  refine ⟨⟨1 / 2 - δ / 2, by linarith, by linarith⟩, ?_⟩
  constructor <;> linarith

/-- Restricting a path to a shorter horizon decreases its oscillation. -/
private lemma oscOn_restrict_le {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {J₁ : Set (Set.Icc (0 : ℝ) T₁)} {J₂ : Set (Set.Icc (0 : ℝ) T₂)}
    (hJ : ∀ t : J₁, (⟨(t.1 : ℝ), t.1.2.1, t.1.2.2.trans hT⟩ : Set.Icc (0 : ℝ) T₂) ∈ J₂)
    (g : D T₂ ℝ) :
    oscOn J₁ (BGW.Skorokhod.restrict hT g) ≤ oscOn J₂ g := by
  classical
  by_cases hne : J₁.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    have : Nonempty J₁ := ⟨⟨t₀, ht₀⟩⟩
    let φ : J₁ → J₂ := fun t =>
      ⟨⟨(t.1 : ℝ), t.1.2.1, t.1.2.2.trans hT⟩, hJ t⟩
    have hval : ∀ t : J₁, BGW.Skorokhod.restrict hT g t.1 = g (φ t).1 := fun t => rfl
    have hsup : (⨆ t : J₁, BGW.Skorokhod.restrict hT g t.1) ≤ ⨆ t : J₂, g t.1 := by
      apply ciSup_le
      intro t
      rw [hval t]
      exact le_ciSup (bddAbove_range_comp g) (φ t)
    have hinf : (⨅ t : J₂, g t.1) ≤ ⨅ t : J₁, BGW.Skorokhod.restrict hT g t.1 := by
      apply le_ciInf
      intro t
      rw [hval t]
      exact ciInf_le (bddBelow_range_comp g) (φ t)
    rw [oscOn, oscOn]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hzero : oscOn J₁ (BGW.Skorokhod.restrict hT g) = 0 := by simp [oscOn, hne]
    rw [hzero]
    exact oscOn_nonneg g

/-- The open-bridge increment map on `[1/2, 1/2 + r]`, read from a suitable coordinate. -/
private noncomputable def openIncrement (r : ℝ≥0) (hr : (1 / 2 : ℝ) + r < 1)
    (f : BridgeOpen) : D (r : ℝ) ℝ :=
  incrementAtHalf (r : ℝ) r.coe_nonneg
    (BGW.Skorokhod.restrict (Nat.find_spec (exists_bridgeHorizon_ge hr))
      (f.1 (Nat.find (exists_bridgeHorizon_ge hr))))

private lemma measurable_openIncrement (r : ℝ≥0) (hr : (1 / 2 : ℝ) + r < 1) :
    Measurable (openIncrement r hr) := by
  unfold openIncrement
  exact (measurable_incrementAtHalf r.coe_nonneg).comp
    ((BGW.Skorokhod.measurable_restrict _).comp
      (CompatiblePaths.measurable_coord bridgeHorizon strictMono_bridgeHorizon _))

private lemma openIncrement_apply (r : ℝ≥0) (hr : (1 / 2 : ℝ) + r < 1) (f : BridgeOpen)
    (t : Set.Icc (0 : ℝ) (r : ℝ)) :
    openIncrement r hr f t = f.eval (1 / 2 + t) - f.eval (1 / 2) := by
  classical
  have hspec : (1 / 2 : ℝ) + r ≤ bridgeHorizon (Nat.find (exists_bridgeHorizon_ge hr)) :=
    Nat.find_spec (exists_bridgeHorizon_ge hr)
  let n := Nat.find (exists_bridgeHorizon_ge hr)
  have e1 : f.eval (1 / 2 + (t : ℝ)) =
      f.1 n ⟨1 / 2 + (t : ℝ), by linarith [t.2.1], by linarith [t.2.2]⟩ :=
    BridgeOpen.eval_eq_coord f n ⟨1 / 2 + (t : ℝ), by linarith [t.2.1], by linarith [t.2.2]⟩
  have e2 : f.eval (1 / 2) =
      f.1 n ⟨1 / 2, by norm_num, by linarith [hspec, r.coe_nonneg]⟩ :=
    BridgeOpen.eval_eq_coord f n ⟨1 / 2, by norm_num, by linarith [hspec, r.coe_nonneg]⟩
  simp only [openIncrement, incrementAtHalf, BGW.Skorokhod.restrict, BGW.Skorokhod.coe_mk]
  rw [← e1, ← e2]

/-- Shorter increments are restrictions of longer increments. -/
private lemma openIncrement_restrict {r₁ r₂ : ℝ≥0} (h : r₁ ≤ r₂)
    (hr₁ : (1 / 2 : ℝ) + r₁ < 1) (hr₂ : (1 / 2 : ℝ) + r₂ < 1) (f : BridgeOpen) :
    openIncrement r₁ hr₁ f =
      BGW.Skorokhod.restrict (NNReal.coe_le_coe.mp h) (openIncrement r₂ hr₂ f) := by
  ext t
  change openIncrement r₁ hr₁ f t =
    (openIncrement r₂ hr₂ f) ⟨(t : ℝ), t.2.1, t.2.2.trans (NNReal.coe_le_coe.mp h)⟩
  rw [openIncrement_apply r₁ hr₁ f t]
  rw [openIncrement_apply r₂ hr₂ f ⟨(t : ℝ), t.2.1, t.2.2.trans (NNReal.coe_le_coe.mp h)⟩]

/-- The open-bridge oscillation events increase with `r`. -/
private lemma osc_openIncrement_mono {δ : ℝ} {r₁ r₂ : ℝ≥0} (h : r₁ ≤ r₂)
    (hr₁ : (1 / 2 : ℝ) + r₁ < 1) (hr₂ : (1 / 2 : ℝ) + r₂ < 1) (f : BridgeOpen) :
    oscOn (Jshift δ (r₁ : ℝ)) (openIncrement r₁ hr₁ f) ≤
      oscOn (Jshift δ (r₂ : ℝ)) (openIncrement r₂ hr₂ f) := by
  rw [openIncrement_restrict h hr₁ hr₂ f]
  exact oscOn_restrict_le (NNReal.coe_le_coe.mp h)
    (fun t => t.2)
    (openIncrement r₂ hr₂ f)

/-- The half-horizon sequence `r_m = bridgeHorizon m / 2`, increasing to `1/2`. -/
private noncomputable def horizonHalf (m : ℕ) : ℝ≥0 :=
  NNReal.mk (bridgeHorizon m / 2) (by
    have := bridgeHorizon_pos m
    positivity)

private lemma horizonHalf_coe (m : ℕ) : (horizonHalf m : ℝ) = bridgeHorizon m / 2 := rfl

private lemma horizonHalf_lt_half (m : ℕ) : (1 / 2 : ℝ) + (horizonHalf m : ℝ) < 1 := by
  rw [horizonHalf_coe]
  have := bridgeHorizon_lt_one m
  linarith

private lemma monotone_horizonHalf : Monotone horizonHalf := by
  intro m n hmn
  apply NNReal.coe_le_coe.mp
  rw [horizonHalf_coe, horizonHalf_coe]
  have := strictMono_bridgeHorizon.monotone hmn
  linarith

private lemma tendsto_horizonHalf :
    Tendsto (fun m : ℕ => (horizonHalf m : ℝ)) atTop (𝓝 (1 / 2)) := by
  have hp : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m : ℕ => (1 - (1 / 2 : ℝ) ^ (m + 1)) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
    (tendsto_const_nhds.sub hp).div_const 2
  convert h2 using 1
  · ext m
    rw [horizonHalf_coe, bridgeHorizon]
  · norm_num

/-- `δ_n = 1 / (n + 3)` tends to zero. -/
private noncomputable def deltaSeq (n : ℕ) : ℝ := 1 / (n + 3 : ℝ)

private lemma deltaSeq_pos (n : ℕ) : 0 < deltaSeq n := by
  unfold deltaSeq
  positivity

private lemma deltaSeq_lt_half (n : ℕ) : deltaSeq n < 1 / 2 := by
  unfold deltaSeq
  have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by exact_mod_cast Nat.le_add_left 3 n
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private lemma tendsto_deltaSeq : Tendsto deltaSeq atTop (𝓝 0) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 3)
  unfold deltaSeq
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h

private lemma deltaSeq_antitone : Antitone deltaSeq := by
  intro n m hnm
  unfold deltaSeq
  apply one_div_le_one_div_of_le
  · positivity
  · exact_mod_cast Nat.add_le_add_right hnm 3

/-- For a càdlàg path, the oscillations `oscHalf (deltaSeq n)` tend to zero. -/
private lemma tendsto_oscHalf_deltaSeq (g : D (1 / 2) ℝ) :
    Tendsto (fun n : ℕ => oscHalf (deltaSeq n) g) atTop (𝓝 0) := by
  let top : Set.Icc (0 : ℝ) (1 / 2) := ⟨1 / 2, by norm_num, le_rfl⟩
  obtain ⟨L, hL⟩ := (isCadlag g).tendsto_nhdsLT top
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hball : ∀ᶠ x in 𝓝[<] top, dist (g x) L < ε / 4 :=
    (Metric.tendsto_nhds.mp hL) (ε / 4) (by positivity)
  let bot : Set.Icc (0 : ℝ) (1 / 2) := ⟨0, by norm_num, by norm_num⟩
  have hbot : bot < top := by
    change (0 : ℝ) < 1 / 2
    norm_num
  obtain ⟨u, hu_lt, hu_sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hbot).mp hball
  let δ0 : ℝ := 1 / 2 - (u : ℝ)
  have hδ0 : 0 < δ0 := by
    have : (u : ℝ) < 1 / 2 := hu_lt
    dsimp [δ0]
    linarith
  have hev : ∀ᶠ n in atTop, deltaSeq n < δ0 :=
    tendsto_deltaSeq.eventually (Iio_mem_nhds hδ0)
  filter_upwards [hev] with n hn
  have hpos : 0 < deltaSeq n := deltaSeq_pos n
  have hlt : deltaSeq n < 1 / 2 := deltaSeq_lt_half n
  have hsub : ∀ t : Jhalf (deltaSeq n), |g t.1 - L| ≤ ε / 4 := by
    intro t
    have ht1 : 1 / 2 - deltaSeq n ≤ (t.1 : ℝ) := t.2.1
    have ht2 : (t.1 : ℝ) < 1 / 2 := t.2.2
    have hmem : t.1 ∈ Set.Ioo u top := by
      constructor
      · change (u : ℝ) < (t.1 : ℝ)
        dsimp [δ0] at hn
        linarith
      · change (t.1 : ℝ) < 1 / 2
        exact ht2
    have hval : dist (g t.1) L < ε / 4 := hu_sub hmem
    rw [Real.dist_eq] at hval
    exact hval.le
  have hosc := oscOn_le_of_abs_sub_le (Jhalf_nonempty hpos hlt) g hsub
  have hnonneg : 0 ≤ oscHalf (deltaSeq n) g := oscOn_nonneg g
  have hdist : dist (oscHalf (deltaSeq n) g) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    dsimp [oscHalf] at hosc ⊢
    linarith
  exact hdist


/-- A named copy of `1/2` in `ℝ≥0`. -/
private noncomputable abbrev halfNN : ℝ≥0 := NNReal.mk (1 / 2) (by norm_num)


/-- The horizon `bridgeHorizon n` as an element of `ℝ≥0`. -/
private noncomputable abbrev horizonNN (n : ℕ) : ℝ≥0 :=
  NNReal.mk (bridgeHorizon n) (bridgeHorizon_pos n).le

private lemma horizonNN_pos (n : ℕ) : (0 : ℝ≥0) < horizonNN n := bridgeHorizon_pos n

private lemma horizonNN_lt_one (n : ℕ) : horizonNN n < 1 := bridgeHorizon_lt_one n

/-- The tilted prefix laws as probability measures on the bridge horizons. -/
private noncomputable def prefixProb (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hpos : 0 < transitionDensity X P 1 0) (n : ℕ) :
    ProbabilityMeasure (D (bridgeHorizon n) ℝ) :=
  ⟨bridgePrefixLaw X P (horizonNN n),
    isProbabilityMeasure_bridgePrefixLaw hX hint hpos (horizonNN_pos n) (horizonNN_lt_one n)⟩

private lemma prefixProb_compatible (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hpos : 0 < transitionDensity X P 1 0) (n : ℕ) :
    (prefixProb hX hint hpos (n + 1)).map
        (restrict (strictMono_bridgeHorizon.monotone (Nat.le_succ n))) =
      prefixProb hX hint hpos n := by
  apply Subtype.ext
  change (bridgePrefixLaw X P (horizonNN (n + 1))).map
      (BGW.Skorokhod.restrict (strictMono_bridgeHorizon.monotone (Nat.le_succ n))) =
    bridgePrefixLaw X P (horizonNN n)
  exact map_restrict_bridgePrefixLaw hX hint (a := horizonNN n) (b := horizonNN (n + 1))
    (horizonNN_pos n) (strictMono_bridgeHorizon.monotone (Nat.le_succ n)) (horizonNN_lt_one (n + 1))

private lemma exists_bridgeOpenLaw (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hpos : 0 < transitionDensity X P 1 0) :
    ∃! R : ProbabilityMeasure BridgeOpen,
      ∀ n, (R : Measure BridgeOpen).map (CompatiblePaths.coord n) =
        (prefixProb hX hint hpos n : Measure (D (bridgeHorizon n) ℝ)) :=
  exists_unique_compatiblePathLaw bridgeHorizon strictMono_bridgeHorizon bridgeHorizon_pos
    (prefixProb hX hint hpos) (prefixProb_compatible hX hint hpos)

/-- The open bridge law with the tilted bridge prefixes. -/
private noncomputable def openBridgeLaw (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0) :
    ProbabilityMeasure BridgeOpen :=
  Classical.choose (exists_bridgeOpenLaw hX hint hpos).exists

private lemma openBridgeLaw_coord (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hpos : 0 < transitionDensity X P 1 0) (n : ℕ) :
    ((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen).map
        (CompatiblePaths.coord n) = bridgePrefixLaw X P (horizonNN n) :=
  (Classical.choose_spec (exists_bridgeOpenLaw hX hint hpos).exists) n

private lemma eq_openBridgeLaw (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hpos : 0 < transitionDensity X P 1 0) {R : ProbabilityMeasure BridgeOpen}
    (hR : ∀ n, (R : Measure BridgeOpen).map (CompatiblePaths.coord n) =
      (prefixProb hX hint hpos n : Measure (D (bridgeHorizon n) ℝ))) :
    R = openBridgeLaw hX hint hpos :=
  (exists_bridgeOpenLaw hX hint hpos).unique hR (openBridgeLaw_coord hX hint hpos)

/-- The law of the increment path of the open bridge on `[1/2, 1/2 + r]`. -/
private lemma map_openIncrement_eq (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hpos : 0 < transitionDensity X P 1 0) (r : ℝ≥0) (hr : (1 / 2 : ℝ) + r < 1) :
    ((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen).map
        (openIncrement r hr) =
      (P.withDensity (bridgeWeight X P (NNReal.mk (1 / 2 + (r : ℝ)) (by positivity)))).map
        (fun ω => DLoc.restrict r (DLoc.shift halfNN (X ω))) := by
  classical
  let n := Nat.find (exists_bridgeHorizon_ge hr)
  have hspec : (1 / 2 : ℝ) + r ≤ bridgeHorizon n := Nat.find_spec (exists_bridgeHorizon_ge hr)
  have hpos_shift : (0 : ℝ≥0) < (NNReal.mk (1 / 2 + (r : ℝ)) (by positivity)) := by
    change (0 : ℝ) < (1 / 2 : ℝ) + (r : ℝ)
    positivity
  calc
    ((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen).map
        (openIncrement r hr)
        = (((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen).map
              (CompatiblePaths.coord n)).map
            ((incrementAtHalf (r : ℝ) r.coe_nonneg) ∘ (BGW.Skorokhod.restrict hspec)) := by
          have heq : openIncrement r hr =
              ((incrementAtHalf (r : ℝ) r.coe_nonneg) ∘ (BGW.Skorokhod.restrict hspec)) ∘
                (CompatiblePaths.coord (b := bridgeHorizon) (hb := strictMono_bridgeHorizon) n) := by
            funext f
            rfl
          rw [heq]
          exact (Measure.map_map
            ((measurable_incrementAtHalf r.coe_nonneg).comp (BGW.Skorokhod.measurable_restrict hspec))
            (CompatiblePaths.measurable_coord bridgeHorizon strictMono_bridgeHorizon n)).symm
    _ = (bridgePrefixLaw X P (horizonNN n)).map
          ((incrementAtHalf (r : ℝ) r.coe_nonneg) ∘ (BGW.Skorokhod.restrict hspec)) := by
          rw [openBridgeLaw_coord hX hint hpos n]
          rfl
    _ = ((bridgePrefixLaw X P (horizonNN n)).map (BGW.Skorokhod.restrict hspec)).map
          (incrementAtHalf (r : ℝ) r.coe_nonneg) := by
          exact (Measure.map_map (measurable_incrementAtHalf r.coe_nonneg) (BGW.Skorokhod.measurable_restrict hspec)).symm
    _ = (bridgePrefixLaw X P (NNReal.mk (1 / 2 + (r : ℝ)) (by positivity))).map (incrementAtHalf (r : ℝ) r.coe_nonneg) := by
          exact congrArg (fun μ => μ.map (incrementAtHalf (r : ℝ) r.coe_nonneg))
            (map_restrict_bridgePrefixLaw hX hint
              (a := NNReal.mk (1 / 2 + (r : ℝ)) (by positivity)) (b := horizonNN n)
              hpos_shift hspec (horizonNN_lt_one n))
    _ = (P.withDensity (bridgeWeight X P (NNReal.mk (1 / 2 + (r : ℝ)) (by positivity)))).map
          (fun ω => DLoc.restrict r (DLoc.shift halfNN (X ω))) := by
          unfold bridgePrefixLaw
          let aNN : ℝ≥0 := NNReal.mk (1 / 2 + (r : ℝ)) (by positivity)
          change Measure.map (incrementAtHalf (r : ℝ) r.coe_nonneg)
              (Measure.map (DLoc.restrict aNN ∘ X) (P.withDensity (bridgeWeight X P aNN))) =
            Measure.map (fun ω => DLoc.restrict r (DLoc.shift halfNN (X ω)))
              (P.withDensity (bridgeWeight X P aNN))
          refine ((Measure.map_map (measurable_incrementAtHalf r.coe_nonneg)
            ((DLoc.measurable_restrict aNN).comp hX.measurable))).trans ?_
          apply Measure.map_congr
          filter_upwards with ω
          ext t
          change (X ω).1 ⟨1 / 2 + (t : ℝ), _⟩ - (X ω).1 ⟨1 / 2, _⟩ =
            (X ω).1 ⟨(halfNN : ℝ) + (t : ℝ), _⟩ - (X ω).1 ⟨(halfNN : ℝ), _⟩
          rfl

/-- Domination of the open-bridge increment law by that of `X`. -/
private lemma exists_map_openIncrement_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0) :
    ∃ M : ℝ≥0, ∀ (r : ℝ≥0) (hr : (1 / 2 : ℝ) + r < 1),
      ((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen).map
          (openIncrement r hr) ≤
        (M : ℝ≥0∞) • P.map (fun ω => DLoc.restrict r (X ω)) := by
  have hhalf_pos : (0 : ℝ≥0) < halfNN := by
    change (0 : ℝ) < (1 / 2 : ℝ)
    norm_num
  obtain ⟨M, hM⟩ := exists_map_shift_bridgeWeight_le hT hX hint hpos (s := halfNN) hhalf_pos
  refine ⟨M, fun r hr => ?_⟩
  have hsum : halfNN + r = (NNReal.mk (1 / 2 + (r : ℝ)) (by positivity)) := by
    apply NNReal.coe_injective
    simp [halfNN]
  rw [map_openIncrement_eq hX hint hpos r hr]
  simpa only [hsum] using hM r hr

/-- Bound on open-bridge oscillation events before time `1`. -/
private lemma exists_osc_bridge_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0) :
    ∃ M : ℝ≥0, ∀ (δ : ℝ) (x : ℝ), 0 ≤ x → ∀ (r : ℝ≥0) (hr : (1 / 2 : ℝ) + r < 1),
      ((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen)
          {f | x < oscOn (Jshift δ (r : ℝ)) (openIncrement r hr f)} ≤
        (M : ℝ≥0∞) *
          P {ω | x < oscHalf δ (DLoc.restrict halfNN (X ω))} := by
  obtain ⟨M, hM⟩ := exists_map_openIncrement_le hT hX hint hpos
  refine ⟨M, fun δ x hx0 r hr => ?_⟩
  classical
  have hC_meas : MeasurableSet {g : D (r : ℝ) ℝ | x < oscOn (Jshift δ (r : ℝ)) g} :=
    measurableSet_lt measurable_const (measurable_oscOn (ordConnected_Jshift δ (r : ℝ)))
  have hcomp_meas : Measurable (fun ω => DLoc.restrict r (X ω)) :=
    (DLoc.measurable_restrict r).comp hX.measurable
  have hopen_meas : Measurable (openIncrement r hr) := measurable_openIncrement r hr
  calc
    ((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen)
        {f | x < oscOn (Jshift δ (r : ℝ)) (openIncrement r hr f)}
        = (((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen).map
            (openIncrement r hr)) {g : D (r : ℝ) ℝ | x < oscOn (Jshift δ (r : ℝ)) g} := by
          rw [Measure.map_apply hopen_meas hC_meas]
          rfl
    _ ≤ ((M : ℝ≥0∞) • P.map (fun ω => DLoc.restrict r (X ω)))
          {g : D (r : ℝ) ℝ | x < oscOn (Jshift δ (r : ℝ)) g} :=
          (Measure.le_iff.mp (hM r hr)) _ hC_meas
    _ = (M : ℝ≥0∞) * P {ω | x < oscOn (Jshift δ (r : ℝ)) (DLoc.restrict r (X ω))} := by
          rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hcomp_meas hC_meas]
          rfl
    _ ≤ (M : ℝ≥0∞) * P {ω | x < oscHalf δ (DLoc.restrict halfNN (X ω))} := by
          apply mul_le_mul' le_rfl
          apply measure_mono
          intro ω hω
          have hr2 : (r : ℝ) < 1 / 2 := by linarith
          obtain ⟨u, v, huv⟩ :=
            exists_sub_gt_of_oscOn_lt (DLoc.restrict r (X ω)) hx0 hω
          let toHalf : Jshift δ (r : ℝ) → Jhalf δ := fun t =>
            ⟨⟨(t.1 : ℝ), t.1.2.1, by linarith [t.1.2.2, hr2]⟩,
              ⟨t.2, by linarith [t.1.2.2, hr2]⟩⟩
          have hu_val : (DLoc.restrict halfNN (X ω)) (toHalf u).1 =
              (DLoc.restrict r (X ω)) u.1 := rfl
          have hv_val : (DLoc.restrict halfNN (X ω)) (toHalf v).1 =
              (DLoc.restrict r (X ω)) v.1 := rfl
          have hle := abs_sub_le_oscOn (DLoc.restrict halfNN (X ω)) (toHalf u) (toHalf v)
          calc
            x < (DLoc.restrict r (X ω)) u.1 - (DLoc.restrict r (X ω)) v.1 := huv
            _ ≤ |(DLoc.restrict r (X ω)) u.1 - (DLoc.restrict r (X ω)) v.1| := le_abs_self _
            _ = |(DLoc.restrict halfNN (X ω)) (toHalf u).1 -
                  (DLoc.restrict halfNN (X ω)) (toHalf v).1| := by rw [hu_val, hv_val]
            _ ≤ oscHalf δ (DLoc.restrict halfNN (X ω)) := hle

/-- The marginal of the open-bridge evaluation at a strict time. -/
private lemma map_eval_openBridgeLaw (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hpos : 0 < transitionDensity X P 1 0) {a : ℝ≥0} (ha0 : 0 < a) (ha1 : a < 1) :
    ((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen).map
        (fun f => f.eval (a : ℝ)) =
      (bridgePrefixLaw X P a).map (fun g : D (a : ℝ) ℝ => g ⟨a, a.coe_nonneg, le_rfl⟩) := by
  obtain ⟨n, hn⟩ := exists_bridgeHorizon_ge (show (a : ℝ) < 1 from ha1)
  have hnNN : (a : ℝ) ≤ (horizonNN n : ℝ) := hn
  have hfun : (fun f : BridgeOpen => f.eval (a : ℝ)) =
      (fun g : D (bridgeHorizon n) ℝ => g ⟨(a : ℝ), a.coe_nonneg, hnNN⟩) ∘
        (CompatiblePaths.coord (b := bridgeHorizon) (hb := strictMono_bridgeHorizon) n) := by
    funext f
    exact BridgeOpen.eval_eq_coord f n ⟨(a : ℝ), a.coe_nonneg, hnNN⟩
  calc
    ((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen).map
        (fun f => f.eval (a : ℝ))
        = (((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen).map
              (CompatiblePaths.coord n)).map
            (fun g : D (bridgeHorizon n) ℝ => g ⟨(a : ℝ), a.coe_nonneg, hnNN⟩) := by
          rw [hfun]
          exact (Measure.map_map (BGW.Skorokhod.measurable_eval _)
            (CompatiblePaths.measurable_coord bridgeHorizon strictMono_bridgeHorizon n)).symm
    _ = (bridgePrefixLaw X P (horizonNN n)).map
          (fun g : D (bridgeHorizon n) ℝ => g ⟨(a : ℝ), a.coe_nonneg, hnNN⟩) := by
          rw [openBridgeLaw_coord hX hint hpos n]
          rfl
    _ = ((bridgePrefixLaw X P (horizonNN n)).map (BGW.Skorokhod.restrict hnNN)).map
          (fun f : D (a : ℝ) ℝ => f ⟨a, a.coe_nonneg, le_rfl⟩) := by
          have hfun2 : (fun g : D (bridgeHorizon n) ℝ => g ⟨(a : ℝ), a.coe_nonneg, hnNN⟩) =
              (fun f : D (a : ℝ) ℝ => f ⟨a, a.coe_nonneg, le_rfl⟩) ∘
                (BGW.Skorokhod.restrict hnNN) := by
            funext g
            rfl
          rw [hfun2]
          exact (Measure.map_map (BGW.Skorokhod.measurable_eval _)
            (BGW.Skorokhod.measurable_restrict hnNN)).symm
    _ = (bridgePrefixLaw X P a).map (fun f : D (a : ℝ) ℝ => f ⟨a, a.coe_nonneg, le_rfl⟩) := by
          rw [map_restrict_bridgePrefixLaw hX hint (a := a) (b := horizonNN n)
            ha0 hnNN (horizonNN_lt_one n)]

/-- Tail domination of the open bridge at a late time `a ≥ 1/2`. -/
private lemma exists_tail_bridge_le (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0) :
    ∃ M : ℝ≥0, ∀ (a : ℝ≥0), (1 / 2 : ℝ≥0) ≤ a → a < 1 → ∀ x : ℝ,
      ((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen)
          {f | x < |f.eval (a : ℝ)|} ≤
        (M : ℝ≥0∞) * P {ω | x < |DLoc.eval (1 - a) (X ω)|} := by
  obtain ⟨M, hM⟩ := exists_bridgeWeight_tail_le hX hint hpos
  refine ⟨M, fun a ha2 ha1 x => ?_⟩
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num : (0 : ℝ≥0) < 1 / 2) ha2
  let S : Set ℝ := {y : ℝ | x < |y|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have h1 : ((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen)
      {f | x < |f.eval (a : ℝ)|} =
      ((bridgePrefixLaw X P a).map (fun g : D (a : ℝ) ℝ => g ⟨a, a.coe_nonneg, le_rfl⟩)) S := by
    rw [← map_eval_openBridgeLaw hX hint hpos ha0 ha1]
    rw [Measure.map_apply (BridgeOpen.measurable_eval (a : ℝ)) hS]
    rfl
  have h2 : ((bridgePrefixLaw X P a).map (fun g : D (a : ℝ) ℝ => g ⟨a, a.coe_nonneg, le_rfl⟩)) S =
      P.withDensity (bridgeWeight X P a) {ω | x < |DLoc.eval a (X ω)|} := by
    rw [bridgePrefixLaw]
    rw [Measure.map_apply (BGW.Skorokhod.measurable_eval (⟨a, a.coe_nonneg, le_rfl⟩ : Set.Icc (0 : ℝ) (a : ℝ))) hS]
    have hpre_meas : MeasurableSet
        ((fun g : D (a : ℝ) ℝ => g ⟨a, a.coe_nonneg, le_rfl⟩) ⁻¹' S) :=
      (BGW.Skorokhod.measurable_eval (⟨a, a.coe_nonneg, le_rfl⟩ : Set.Icc (0 : ℝ) (a : ℝ))) hS
    rw [Measure.map_apply (f := fun ω => DLoc.restrict a (X ω))
      ((DLoc.measurable_restrict a).comp hX.measurable) hpre_meas]
    apply congrArg (P.withDensity (bridgeWeight X P a))
    ext ω
    simp only [Set.mem_preimage, S, Set.mem_ofPred_eq]
    change x < |(DLoc.restrict a (X ω)) ⟨a, a.coe_nonneg, le_rfl⟩| ↔ x < |(X ω).1 a|
    rfl
  calc
    ((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen)
        {f | x < |f.eval (a : ℝ)|}
        = ((bridgePrefixLaw X P a).map (fun g : D (a : ℝ) ℝ => g ⟨a, a.coe_nonneg, le_rfl⟩)) S := h1
    _ = P.withDensity (bridgeWeight X P a) {ω | x < |DLoc.eval a (X ω)|} := h2
    _ ≤ (M : ℝ≥0∞) * P {ω | x < |DLoc.eval (1 - a) (X ω)|} := hM a ha2 ha1 x



/-- A useful form of `horizonNN` in `ℝ`. -/
private lemma horizonNN_coe_eq (n : ℕ) : (horizonNN n : ℝ) = bridgeHorizon n := by
  simp [horizonNN]

private lemma halfNN_eq_half : (1 / 2 : ℝ≥0) = halfNN := by
  apply NNReal.coe_injective
  simp [halfNN]

private lemma half_le_horizonNN (n : ℕ) : (1 / 2 : ℝ≥0) ≤ horizonNN n := by
  rw [halfNN_eq_half]
  apply NNReal.coe_le_coe.mp
  have h1 : (halfNN : ℝ) = 1 / 2 := by simp [halfNN]
  rw [h1, horizonNN_coe_eq]
  unfold bridgeHorizon
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 := by
          apply pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
      _ = 1 / 2 := pow_one _
  linarith

/-- The bridge horizon sequence tends to `1` from below. -/
private lemma tendsto_bridgeHorizon_nhdsLT :
    Tendsto bridgeHorizon atTop (𝓝[<] (1 : ℝ)) := by
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have h1 : Tendsto bridgeHorizon atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hp
    have hsub' : Tendsto (fun n : ℕ => (1 : ℝ) - (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 1) := by
      simpa using hsub
    change Tendsto (fun n : ℕ => (1 : ℝ) - (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 1)
    exact hsub'
  exact tendsto_nhdsWithin_iff.mpr ⟨h1, Eventually.of_forall bridgeHorizon_lt_one⟩

omit [IsProbabilityMeasure P] in
/-- The event that the bridge oscillation on `[1/2 - δ, 1/2)` is large. -/
private lemma measurableSet_halfOscEvent (hX : IsLevyProcess T X P) (δ x : ℝ) :
    MeasurableSet {ω : Ω | x < oscHalf δ (DLoc.restrict halfNN (X ω))} :=
  measurableSet_lt measurable_const
    ((measurable_oscHalf δ).comp ((DLoc.measurable_restrict halfNN).comp hX.measurable))

/-- As `δ ↓ 0`, the probability of a large oscillation below `1/2` tends to zero. -/
private lemma tendsto_halfOscEvent_zero (hX : IsLevyProcess T X P) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ =>
        P {ω : Ω | x < oscHalf (deltaSeq n) (DLoc.restrict halfNN (X ω))})
      atTop (𝓝 0) := by
  have hmeas (n : ℕ) : MeasurableSet
      {ω : Ω | x < oscHalf (deltaSeq n) (DLoc.restrict halfNN (X ω))} :=
    measurableSet_halfOscEvent hX (deltaSeq n) x
  have hanti : Antitone (fun n : ℕ =>
      {ω : Ω | x < oscHalf (deltaSeq n) (DLoc.restrict halfNN (X ω))}) := by
    intro n m hnm ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hδ : deltaSeq m ≤ deltaSeq n := deltaSeq_antitone hnm
    have hle : oscHalf (deltaSeq m) (DLoc.restrict halfNN (X ω)) ≤
        oscHalf (deltaSeq n) (DLoc.restrict halfNN (X ω)) := by
      apply oscOn_subset_le _ (DLoc.restrict halfNN (X ω))
      intro t ht
      exact ⟨by linarith [hδ, ht.1], ht.2⟩
    exact lt_of_lt_of_le hω hle
  have hempty : (⋂ n : ℕ,
      {ω : Ω | x < oscHalf (deltaSeq n) (DLoc.restrict halfNN (X ω))}) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    constructor
    · intro hω
      have hlim := tendsto_oscHalf_deltaSeq (DLoc.restrict halfNN (X ω))
      have hev := hlim.eventually (Iio_mem_nhds hx)
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      exact absurd (hω N) (not_lt_of_ge (hN N le_rfl).le)
    · intro h
      exact h.elim
  have hcont := tendsto_measure_iInter_atTop (μ := P)
    (s := fun n : ℕ => {ω : Ω | x < oscHalf (deltaSeq n) (DLoc.restrict halfNN (X ω))})
    (fun n => (hmeas n).nullMeasurableSet) hanti ⟨0, measure_ne_top P _⟩
  simpa [Function.comp_def, hempty] using hcont

/-- The oscillation event on the open bridge at horizon `horizonHalf m`. -/
private def oscBigAt (k n m : ℕ) : Set BridgeOpen :=
  {f : BridgeOpen | (1 / (k + 1 : ℝ)) <
    oscOn (Jshift (deltaSeq n) (horizonHalf m : ℝ))
      (openIncrement (horizonHalf m) (horizonHalf_lt_half m) f)}

private lemma oscBigAt_mono (k n : ℕ) : Monotone (oscBigAt k n) := by
  intro m m' hmm f hf
  simp only [oscBigAt, Set.mem_ofPred_eq] at hf ⊢
  exact lt_of_lt_of_le hf (osc_openIncrement_mono (monotone_horizonHalf hmm)
    (horizonHalf_lt_half m) (horizonHalf_lt_half m') f)

private lemma exists_union_oscBigAt_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0) :
    ∃ M : ℝ≥0, ∀ (k n : ℕ),
      ((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen)
          (⋃ m : ℕ, oscBigAt k n m) ≤
        (M : ℝ≥0∞) * P {ω : Ω | (1 / (k + 1 : ℝ)) <
          oscHalf (deltaSeq n) (DLoc.restrict halfNN (X ω))} := by
  obtain ⟨M, hM⟩ := exists_osc_bridge_le hT hX hint hpos
  refine ⟨M, fun k n => ?_⟩
  have hmono := oscBigAt_mono k n
  change ((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen)
      (⋃ m : ℕ, oscBigAt k n m) ≤ _
  rw [hmono.measure_iUnion]
  apply iSup_le
  intro m
  exact hM (deltaSeq n) (1 / (k + 1 : ℝ)) (by positivity)
    (horizonHalf m) (horizonHalf_lt_half m)

/-- The Cauchy criterion at time `1`, expressed along `deltaSeq`. -/
private def CauchyAtOne (f : BridgeOpen) : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, ∀ u v : Set.Icc (0 : ℝ) 1,
    (u : ℝ) < 1 → (v : ℝ) < 1 →
    1 - deltaSeq n ≤ (u : ℝ) → 1 - deltaSeq n ≤ (v : ℝ) →
    |f.eval (u : ℝ) - f.eval (v : ℝ)| ≤ 1 / (k + 1 : ℝ)

private lemma cauchyAtOne_of_mem_good (f : BridgeOpen)
    (hf : f ∈ ⋂ k : ℕ, ⋃ n : ℕ, (⋃ m : ℕ, oscBigAt k n m)ᶜ) :
    CauchyAtOne f := by
  intro k
  have hk : f ∈ ⋃ n : ℕ, (⋃ m : ℕ, oscBigAt k n m)ᶜ := Set.mem_iInter.mp hf k
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hk
  refine ⟨n, fun u v hu_lt hv_lt hu hv => ?_⟩
  have hnot : f ∉ ⋃ m : ℕ, oscBigAt k n m := hn
  have hsmall : ∀ m : ℕ,
      oscOn (Jshift (deltaSeq n) (horizonHalf m : ℝ))
        (openIncrement (horizonHalf m) (horizonHalf_lt_half m) f) ≤ 1 / (k + 1 : ℝ) := by
    intro m
    have hmem : f ∉ oscBigAt k n m := fun h => hnot (Set.mem_iUnion.mpr ⟨m, h⟩)
    simpa only [oscBigAt, Set.mem_ofPred_eq, not_lt] using hmem
  have hc : max ((u : ℝ) - 1 / 2) ((v : ℝ) - 1 / 2) < 1 / 2 := by
    rw [max_lt_iff]
    constructor <;> linarith
  have hev : ∀ᶠ m : ℕ in atTop,
      max ((u : ℝ) - 1 / 2) ((v : ℝ) - 1 / 2) < (horizonHalf m : ℝ) :=
    tendsto_horizonHalf.eventually (lt_mem_nhds hc)
  obtain ⟨m, hm⟩ := eventually_atTop.mp hev
  have hm' : max ((u : ℝ) - 1 / 2) ((v : ℝ) - 1 / 2) < (horizonHalf m : ℝ) := hm m le_rfl
  have hδ := deltaSeq_lt_half n
  let u' : Set.Icc (0 : ℝ) (horizonHalf m : ℝ) :=
    ⟨(u : ℝ) - 1 / 2, by linarith [hu, hδ], by linarith [hm', le_max_left ((u : ℝ) - 1 / 2) ((v : ℝ) - 1 / 2)]⟩
  let v' : Set.Icc (0 : ℝ) (horizonHalf m : ℝ) :=
    ⟨(v : ℝ) - 1 / 2, by linarith [hv, hδ], by linarith [hm', le_max_right ((u : ℝ) - 1 / 2) ((v : ℝ) - 1 / 2)]⟩
  have huJ : u' ∈ Jshift (deltaSeq n) (horizonHalf m : ℝ) := by
    change 1 / 2 - deltaSeq n ≤ (u' : ℝ)
    dsimp [u']
    linarith
  have hvJ : v' ∈ Jshift (deltaSeq n) (horizonHalf m : ℝ) := by
    change 1 / 2 - deltaSeq n ≤ (v' : ℝ)
    dsimp [v']
    linarith
  have hle := abs_sub_le_oscOn
    (openIncrement (horizonHalf m) (horizonHalf_lt_half m) f) ⟨u', huJ⟩ ⟨v', hvJ⟩
  have hsmallm := hsmall m
  have hgu : (openIncrement (horizonHalf m) (horizonHalf_lt_half m) f) u' =
      f.eval (u : ℝ) - f.eval (1 / 2) := by
    have harg : (1 / 2 : ℝ) + (u' : ℝ) = (u : ℝ) := by
      dsimp [u']
      ring
    rw [openIncrement_apply, harg]
  have hgv : (openIncrement (horizonHalf m) (horizonHalf_lt_half m) f) v' =
      f.eval (v : ℝ) - f.eval (1 / 2) := by
    have harg : (1 / 2 : ℝ) + (v' : ℝ) = (v : ℝ) := by
      dsimp [v']
      ring
    rw [openIncrement_apply, harg]
  have hAbs : |f.eval (u : ℝ) - f.eval (v : ℝ)| = |(openIncrement (horizonHalf m)
      (horizonHalf_lt_half m) f) u' -
      (openIncrement (horizonHalf m) (horizonHalf_lt_half m) f) v'| := by
    rw [hgu, hgv]
    congr 1
    ring
  rw [hAbs]
  exact hle.trans hsmallm

/-- Cauchy at `1` gives a finite left limit. -/
private lemma cauchyAtOne_tendsto {f : BridgeOpen} (h : CauchyAtOne f) :
    ∃ L, Tendsto f.eval (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  let v : ℕ → ℝ := fun n => f.eval (bridgeHorizon n)
  have hbh : Tendsto bridgeHorizon atTop (𝓝 1) :=
    tendsto_bridgeHorizon_nhdsLT.mono_right nhdsWithin_le_nhds
  have hcauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨n0, hn0⟩ := h k
    have hev : ∀ᶠ N : ℕ in atTop, 1 - deltaSeq n0 < bridgeHorizon N :=
      hbh.eventually (Ioi_mem_nhds (by linarith [deltaSeq_pos n0]))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun m hm' n hn' => ?_⟩
    have hbm : 1 - deltaSeq n0 ≤ bridgeHorizon m := le_of_lt (hN m hm')
    have hbn : 1 - deltaSeq n0 ≤ bridgeHorizon n := le_of_lt (hN n hn')
    have hle := hn0
      ⟨bridgeHorizon m, (bridgeHorizon_pos m).le, (bridgeHorizon_lt_one m).le⟩
      ⟨bridgeHorizon n, (bridgeHorizon_pos n).le, (bridgeHorizon_lt_one n).le⟩
      (bridgeHorizon_lt_one m) (bridgeHorizon_lt_one n) hbm hbn
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (by simpa [v] using hle) hk
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨n0, hn0⟩ := h k
  have h1 : ∀ᶠ N : ℕ in atTop, 1 - deltaSeq n0 < bridgeHorizon N :=
    hbh.eventually (Ioi_mem_nhds (by linarith [deltaSeq_pos n0]))
  have h2 : ∀ᶠ N : ℕ in atTop, dist (v N) L < ε / 2 :=
    (Metric.tendsto_nhds.mp hL) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
  have hN1 : 1 - deltaSeq n0 < bridgeHorizon N := (hN N le_rfl).1
  have hN2 : dist (v N) L < ε / 2 := (hN N le_rfl).2
  have hδlt : 1 - deltaSeq n0 < 1 := by linarith [deltaSeq_pos n0]
  filter_upwards [Ioo_mem_nhdsLT hδlt] with t ht
  have ht0 : 0 ≤ t := by linarith [ht.1, deltaSeq_lt_half n0]
  have ht1 : t ≤ 1 := ht.2.le
  have htv : |f.eval t - v N| ≤ 1 / (k + 1 : ℝ) := by
    have := hn0 ⟨t, ht0, ht1⟩
      ⟨bridgeHorizon N, (bridgeHorizon_pos N).le, (bridgeHorizon_lt_one N).le⟩
      ht.2 (bridgeHorizon_lt_one N) (le_of_lt ht.1) (le_of_lt hN1)
    simpa [v] using this
  have hdist1 : |f.eval t - v N| < ε / 2 := lt_of_le_of_lt htv hk
  have hdist2 : |v N - L| < ε / 2 := by simpa [Real.dist_eq] using hN2
  rw [Real.dist_eq]
  have heq : f.eval t - L = (f.eval t - v N) + (v N - L) := by ring
  rw [heq]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

/-- The a.e. limit of the open bridge at time `1`, as a total function. -/
private noncomputable def limitAtOne (f : BridgeOpen) : ℝ :=
  if h : ∃ L, Tendsto f.eval (𝓝[<] (1 : ℝ)) (𝓝 L) then Classical.choose h else 0

/-- If a sequence of measurable functions converges a.e. to zero, its exceedance probabilities
tend to zero. -/
private lemma tendsto_measure_abs_gt_zero {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω' → ℝ} {x : ℝ} (hx : 0 < x)
    (hmeas : ∀ n, Measurable (Y n))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 0)) :
    Tendsto (fun n => μ {ω | x < |Y n ω|}) atTop (𝓝 0) := by
  let F : ℕ → Ω' → ℝ≥0∞ := fun n ω => ({ω | x < |Y n ω|}).indicator (fun _ => 1) ω
  have hF_meas : ∀ n, Measurable (F n) := fun n =>
    measurable_const.indicator
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmeas n)))
  have hbound : ∀ n, F n ≤ᵐ[μ] fun _ => (1 : ℝ≥0∞) := fun n =>
    Eventually.of_forall fun ω => by
      dsimp [F]
      by_cases h : x < |Y n ω| <;> simp [Set.indicator, h]
  have hfin : ∫⁻ ω, (1 : Ω' → ℝ≥0∞) ω ∂μ ≠ ∞ := by simp
  have hlimit : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 0) := by
    filter_upwards [hlim] with ω hω
    have hev : ∀ᶠ n in atTop, ¬ x < |Y n ω| := by
      have hωabs : Tendsto (fun n => |Y n ω|) atTop (𝓝 0) := by
        simpa using hω.abs
      have hlt := hωabs.eventually (Iio_mem_nhds hx)
      filter_upwards [hlt] with n hn
      exact not_lt.mpr hn.le
    have heq : ∀ᶠ n in atTop, (0 : ℝ≥0∞) = F n ω := by
      filter_upwards [hev] with n hn
      simp [F, Set.indicator, hn]
    exact tendsto_const_nhds.congr' heq
  have h := tendsto_lintegral_of_dominated_convergence (fun _ : Ω' => (1 : ℝ≥0∞))
    hF_meas hbound hfin hlimit
  have hzero : ∫⁻ ω, (0 : ℝ≥0∞) ∂μ = 0 := by simp
  rw [hzero] at h
  have hval : ∀ n, ∫⁻ ω, F n ω ∂μ = μ {ω | x < |Y n ω|} := fun n => by
    dsimp [F]
    exact lintegral_indicator_one
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmeas n)))
  simpa only [hval] using h

/-- The tail time `1 - horizonNN n` tends to zero from above. -/
private lemma tendsto_tailNN_nhdsGT :
    Tendsto (fun n : ℕ => (1 : ℝ≥0) - horizonNN n) atTop (𝓝[>] (0 : ℝ≥0)) := by
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hreal : Tendsto (fun n : ℕ => (((1 : ℝ≥0) - horizonNN n : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    refine hpow.congr' ?_
    filter_upwards with n
    rw [NNReal.coe_sub (horizonNN_lt_one n).le, horizonNN_coe_eq, NNReal.coe_one]
    unfold bridgeHorizon
    ring
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ≥0) - horizonNN n) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simpa using hreal
  exact tendsto_nhdsWithin_iff.mpr
    ⟨hzero, Eventually.of_forall fun n => tsub_pos_of_lt (horizonNN_lt_one n)⟩

/-- The open bridge converges to zero at time `1` almost surely. -/
private lemma ae_terminalLimit (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0) :
    ∀ᵐ f ∂((openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen) : Measure BridgeOpen),
      f ∈ BridgeOpen.terminalLimit := by
  let R0 : Measure BridgeOpen := (openBridgeLaw hX hint hpos : ProbabilityMeasure BridgeOpen)
  obtain ⟨M, hM⟩ := exists_union_oscBigAt_le hT hX hint hpos
  have hzero_each (k : ℕ) : R0 (⋂ n : ℕ, (⋃ m : ℕ, oscBigAt k n m)) = 0 := by
    have hlimP := tendsto_halfOscEvent_zero hX (x := 1 / (k + 1 : ℝ)) (by positivity)
    have hlimM : Tendsto (fun n : ℕ => (M : ℝ≥0∞) * P {ω : Ω | (1 / (k + 1 : ℝ)) <
        oscHalf (deltaSeq n) (DLoc.restrict halfNN (X ω))}) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul hlimP (Or.inr (ENNReal.coe_ne_top (r := M)))
      simpa using this
    have hle : ∀ n : ℕ, R0 (⋂ n : ℕ, (⋃ m : ℕ, oscBigAt k n m)) ≤
        (M : ℝ≥0∞) * P {ω : Ω | (1 / (k + 1 : ℝ)) <
          oscHalf (deltaSeq n) (DLoc.restrict halfNN (X ω))} := fun n => by
      calc R0 (⋂ n : ℕ, (⋃ m : ℕ, oscBigAt k n m))
          ≤ R0 (⋃ m : ℕ, oscBigAt k n m) := measure_mono (Set.iInter_subset _ n)
        _ ≤ _ := hM k n
    exact le_antisymm (ge_of_tendsto' hlimM hle) zero_le
  have hgood (k : ℕ) : ∀ᵐ f ∂R0, f ∈ ⋃ n : ℕ, (⋃ m : ℕ, oscBigAt k n m)ᶜ := by
    rw [ae_iff]
    have hset : {f : BridgeOpen | f ∉ ⋃ n : ℕ, (⋃ m : ℕ, oscBigAt k n m)ᶜ} =
        ⋂ n : ℕ, (⋃ m : ℕ, oscBigAt k n m) := by
      ext f
      simp
    rw [hset]
    exact hzero_each k
  have hgood_ae : ∀ᵐ f ∂R0,
      f ∈ ⋂ k : ℕ, ⋃ n : ℕ, (⋃ m : ℕ, oscBigAt k n m)ᶜ := by
    filter_upwards [ae_all_iff.mpr hgood] with f hf
    exact Set.mem_iInter.mpr hf
  have hcauchy_ae : ∀ᵐ f ∂R0, CauchyAtOne f := by
    filter_upwards [hgood_ae] with f hf
    exact cauchyAtOne_of_mem_good f hf
  have hlim_ae : ∀ᵐ f ∂R0,
      Tendsto f.eval (𝓝[<] (1 : ℝ)) (𝓝 (limitAtOne f)) := by
    filter_upwards [hcauchy_ae] with f hf
    have hex : ∃ L, Tendsto f.eval (𝓝[<] (1 : ℝ)) (𝓝 L) := cauchyAtOne_tendsto hf
    have hchoose : Tendsto f.eval (𝓝[<] (1 : ℝ)) (𝓝 (Classical.choose hex)) :=
      Classical.choose_spec hex
    unfold limitAtOne
    rw [dite_eq_left hex]
    exact hchoose
  obtain ⟨Mtail, hMtail⟩ := exists_tail_bridge_le hX hint hpos
  have htail_measure (x : ℝ) (hx : 0 < x) :
      Tendsto (fun n : ℕ => R0 {f : BridgeOpen | x < |f.eval (bridgeHorizon n)|})
        atTop (𝓝 0) := by
    have hP : Tendsto (fun n : ℕ =>
        P {ω : Ω | x < |DLoc.eval (1 - horizonNN n) (X ω)|}) atTop (𝓝 0) := by
      have hseq : ∀ᵐ ω ∂P,
          Tendsto (fun n : ℕ => DLoc.eval (1 - horizonNN n) (X ω)) atTop (𝓝 0) := by
        filter_upwards [hX.start] with ω hstart
        have hright : Tendsto (fun t : ℝ≥0 => DLoc.eval t (X ω))
            (𝓝[>] (0 : ℝ≥0)) (𝓝 (DLoc.eval 0 (X ω))) :=
          (X ω).2.isRightContinuous 0
        have := hright.comp tendsto_tailNN_nhdsGT
        simpa [Function.comp_def, hstart] using this
      exact tendsto_measure_abs_gt_zero hx
        (fun n => (DLoc.measurable_eval _).comp hX.measurable) hseq
    have hMlim : Tendsto (fun n : ℕ => (Mtail : ℝ≥0∞) *
        P {ω : Ω | x < |DLoc.eval (1 - horizonNN n) (X ω)|}) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul hP (Or.inr (ENNReal.coe_ne_top (r := Mtail)))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMlim
      (fun _ => zero_le) (fun n => ?_)
    have hset : {f : BridgeOpen | x < |f.eval (bridgeHorizon n)|} =
        {f : BridgeOpen | x < |f.eval ((horizonNN n : ℝ))|} := by
      rw [horizonNN_coe_eq]
    rw [hset]
    exact hMtail (horizonNN n) (half_le_horizonNN n) (horizonNN_lt_one n) x
  have hIM0 : TendstoInMeasure R0 (fun (n : ℕ) (f : BridgeOpen) => f.eval (bridgeHorizon n))
      atTop (fun _ => 0) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hpoint : ∀ n : ℕ, {f : BridgeOpen | ε ≤ dist (f.eval (bridgeHorizon n)) 0} ⊆
        {f : BridgeOpen | ε / 2 < |f.eval (bridgeHorizon n)|} := by
      intro n f hf
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hf ⊢
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (htail_measure (ε / 2) (half_pos hε)) (fun _ => zero_le)
      (fun n => measure_mono (hpoint n))
  have hIMlim : TendstoInMeasure R0 (fun (n : ℕ) (f : BridgeOpen) => f.eval (bridgeHorizon n))
      atTop (limitAtOne) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact (BridgeOpen.measurable_eval (bridgeHorizon n)).aestronglyMeasurable
    · filter_upwards [hlim_ae] with f hf
      exact hf.comp tendsto_bridgeHorizon_nhdsLT
  have haeq : limitAtOne =ᵐ[R0] (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_ae_unique hIMlim hIM0
  filter_upwards [hlim_ae, haeq] with f hf hzero
  rw [hzero] at hf
  exact hf


/-- The bridge law on `D 1 ℝ`, as the image of the open bridge under `closeBridge`. -/
private noncomputable def bridgeCandidate (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0) :
    ProbabilityMeasure (D 1 ℝ) :=
  (openBridgeLaw hX hint hpos).map closeBridge

private lemma bridgeCandidate_terminal (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0) :
    ∀ᵐ f : D 1 ℝ ∂(bridgeCandidate hX hint hpos : Measure (D 1 ℝ)),
      f ⟨1, zero_le_one, le_rfl⟩ = 0 := by
  have hset : MeasurableSet {f : D 1 ℝ | f ⟨1, zero_le_one, le_rfl⟩ = 0} :=
    (BGW.Skorokhod.measurable_eval (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1))
      (measurableSet_singleton 0)
  change ∀ᵐ f ∂((openBridgeLaw hX hint hpos : Measure BridgeOpen).map closeBridge),
    f ⟨1, zero_le_one, le_rfl⟩ = 0
  rw [ae_map_iff measurable_closeBridge.aemeasurable hset]
  exact Eventually.of_forall fun g => closeBridge_one g

private lemma bridgeCandidate_prefix_law (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0)
    (a : ℝ≥0) (ha1 : (a : ℝ) < 1) (ha0 : 0 < a) :
    (bridgeCandidate hX hint hpos : Measure (D 1 ℝ)).map
        (BGW.Skorokhod.restrict ha1.le) =
      bridgePrefixLaw X P a := by
  obtain ⟨n, hn⟩ := exists_bridgeHorizon_ge ha1
  have hprefix := ae_terminalLimit hT hX hint hpos
  have hcomp : (BGW.Skorokhod.restrict ha1.le ∘ closeBridge) =ᵐ[
      (openBridgeLaw hX hint hpos : Measure BridgeOpen)]
      (BGW.Skorokhod.restrict hn) ∘
        (CompatiblePaths.coord (b := bridgeHorizon) (hb := strictMono_bridgeHorizon) n) := by
    filter_upwards [hprefix] with f hf
    rw [Function.comp_apply, Function.comp_apply]
    change BGW.Skorokhod.restrict ha1.le (closeBridge f) =
      BGW.Skorokhod.restrict hn (f.1 n)
    rw [← restrict_closeBridge hf n]
    ext t
    rfl
  calc
    (bridgeCandidate hX hint hpos : Measure (D 1 ℝ)).map (BGW.Skorokhod.restrict ha1.le)
        = (((openBridgeLaw hX hint hpos : Measure BridgeOpen).map closeBridge)).map
            (BGW.Skorokhod.restrict ha1.le) := rfl
    _ = (openBridgeLaw hX hint hpos : Measure BridgeOpen).map
          (BGW.Skorokhod.restrict ha1.le ∘ closeBridge) :=
          Measure.map_map (BGW.Skorokhod.measurable_restrict ha1.le) measurable_closeBridge
    _ = (openBridgeLaw hX hint hpos : Measure BridgeOpen).map
          ((BGW.Skorokhod.restrict hn) ∘
            (CompatiblePaths.coord (b := bridgeHorizon) (hb := strictMono_bridgeHorizon) n)) := by
          rw [Measure.map_congr hcomp]
    _ = ((openBridgeLaw hX hint hpos : Measure BridgeOpen).map
            (CompatiblePaths.coord (b := bridgeHorizon) (hb := strictMono_bridgeHorizon) n)).map
          (BGW.Skorokhod.restrict hn) :=
          (Measure.map_map (BGW.Skorokhod.measurable_restrict hn)
            (CompatiblePaths.measurable_coord bridgeHorizon strictMono_bridgeHorizon n)).symm
    _ = (bridgePrefixLaw X P (horizonNN n)).map (BGW.Skorokhod.restrict hn) :=
          congrArg (fun μ => μ.map (BGW.Skorokhod.restrict hn))
            (openBridgeLaw_coord hX hint hpos n)
    _ = bridgePrefixLaw X P a := by
          have hnNN : (a : ℝ) ≤ (horizonNN n : ℝ) := by rwa [horizonNN_coe_eq]
          exact map_restrict_bridgePrefixLaw hX hint (a := a) (b := horizonNN n)
            ha0 hnNN (horizonNN_lt_one n)

private lemma isBridgeLaw_bridgeCandidate (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0) :
    IsBridgeLaw X P (bridgeCandidate hX hint hpos : Measure (D 1 ℝ)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · filter_upwards [bridgeCandidate_terminal hX hint hpos] with f hf
    have hone : (1 : Set.Icc (0 : ℝ) 1) = ⟨1, zero_le_one, le_rfl⟩ := rfl
    rwa [hone]
  · intro a ha1 ha0
    exact bridgeCandidate_prefix_law hT hX hint hpos a ha1 ha0

/-- Every bridge law agrees with the constructed law on all finite-dimensional distributions. -/
private lemma eq_bridgeCandidate (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0)
    {Q : Measure (D 1 ℝ)} (hQ : IsBridgeLaw X P Q) :
    Q = (bridgeCandidate hX hint hpos : Measure (D 1 ℝ)) := by
  let Q1 : ProbabilityMeasure (D 1 ℝ) := ⟨Q, hQ.isProbabilityMeasure⟩
  let Q0 : ProbabilityMeasure (D 1 ℝ) := bridgeCandidate hX hint hpos
  have hQ0_law : IsBridgeLaw X P (Q0 : Measure (D 1 ℝ)) :=
    isBridgeLaw_bridgeCandidate hT hX hint hpos
  have heq : Q1 = Q0 := by
    apply BGW.Skorokhod.ext_of_finiteDimensional (T := (1 : ℝ)) (E := ℝ) (S := Set.univ)
      dense_univ zero_le_one (by simp)
    intro s _
    let G : D 1 ℝ → (s → ℝ) := fun f (t : s) => f t.1
    apply Subtype.ext
    change (Q1 : Measure (D 1 ℝ)).map G = (Q0 : Measure (D 1 ℝ)).map G
    let top : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    let s' : Finset (Set.Icc (0 : ℝ) 1) := s.erase top
    obtain ⟨a, ha0, ha1, hle_a⟩ : ∃ a : ℝ≥0, 0 < a ∧ (a : ℝ) < 1 ∧
        ∀ t ∈ s', (t : ℝ) ≤ (a : ℝ) := by
      by_cases hne : s'.Nonempty
      · have hne_img : (s'.image (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ))).Nonempty :=
          hne.image _
        let M : ℝ := (s'.image (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ))).max' hne_img
        have hMmem : M ∈ s'.image (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ)) :=
          Finset.max'_mem _ _
        obtain ⟨tM, htM_s', hval⟩ := Finset.mem_image.mp hMmem
        have htM_ne : tM ≠ top := (Finset.mem_erase.mp htM_s').1
        have hM_lt : (tM : ℝ) < 1 := by
          rcases lt_or_eq_of_le tM.property.2 with hlt | heq
          · exact hlt
          · exact absurd (Subtype.ext heq) htM_ne
        refine ⟨NNReal.mk (max (1 / 2) (tM : ℝ))
            (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_max_left _ _)), ?_, ?_, ?_⟩
        · change (0 : ℝ) < max (1 / 2) (tM : ℝ)
          exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
        · change max (1 / 2) (tM : ℝ) < 1
          rw [max_lt_iff]
          exact ⟨by norm_num, hM_lt⟩
        · intro t ht
          have ht_img : (t : ℝ) ∈ s'.image (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ)) :=
            Finset.mem_image.mpr ⟨t, ht, rfl⟩
          have hleM : (t : ℝ) ≤ M := Finset.le_max' _ _ ht_img
          have hM_eq : M = (tM : ℝ) := hval.symm
          have hleMax : (tM : ℝ) ≤ max (1 / 2) (tM : ℝ) := le_max_right _ _
          exact hleM.trans (hM_eq ▸ hleMax)
      · refine ⟨halfNN, ?_, ?_, ?_⟩
        · change (0 : ℝ) < (1 / 2 : ℝ)
          norm_num
        · have : (halfNN : ℝ) = 1 / 2 := by simp [halfNN]
          rw [this]
          norm_num
        · intro t ht
          exact absurd ⟨t, ht⟩ hne
    let H0 : D (a : ℝ) ℝ → (s → ℝ) := fun g t =>
      if h : (t.1 : ℝ) < 1 then
        g ⟨(t.1 : ℝ), (Set.mem_Icc.mp t.1.2).1,
          hle_a t.1 (Finset.mem_erase.mpr ⟨by
            intro heq
            rw [heq] at h
            dsimp [top] at h
            exact (lt_irrefl (1 : ℝ)) h, t.2⟩)⟩
      else 0
    let H : D 1 ℝ → (s → ℝ) := H0 ∘ BGW.Skorokhod.restrict ha1.le
    have hH0_meas : Measurable H0 := by
      apply Measurable.of_eval
      intro t
      dsimp only [H0]
      split_ifs with ht
      · exact BGW.Skorokhod.measurable_eval _
      · exact measurable_const
    have hH_meas : Measurable H := hH0_meas.comp (BGW.Skorokhod.measurable_restrict ha1.le)
    have hG_meas : Measurable G := by
      apply Measurable.of_eval
      intro t
      exact BGW.Skorokhod.measurable_eval t.1
    have hQ1_restrict : (Q1 : Measure (D 1 ℝ)).map (BGW.Skorokhod.restrict ha1.le) =
        bridgePrefixLaw X P a := hQ.prefix_law a ha1 ha0
    have hQ0_restrict : (Q0 : Measure (D 1 ℝ)).map (BGW.Skorokhod.restrict ha1.le) =
        bridgePrefixLaw X P a := hQ0_law.prefix_law a ha1 ha0
    have hQ1_H : (Q1 : Measure (D 1 ℝ)).map G = (Q1 : Measure (D 1 ℝ)).map H := by
      apply Measure.map_congr
      filter_upwards [hQ.terminal] with f hf
      funext t
      change f t.1 = H0 (BGW.Skorokhod.restrict ha1.le f) t
      dsimp only [H0]
      by_cases ht : (t.1 : ℝ) < 1
      · rw [dite_eq_left ht]
        rfl
      · rw [dite_eq_right ht]
        have ht1 : (t.1 : ℝ) = 1 :=
          le_antisymm (Set.mem_Icc.mp t.1.2).2 (le_of_not_gt ht)
        have htop : t.1 = top := Subtype.ext ht1
        rw [htop]
        exact hf
    have hQ0_H : (Q0 : Measure (D 1 ℝ)).map G = (Q0 : Measure (D 1 ℝ)).map H := by
      apply Measure.map_congr
      filter_upwards [bridgeCandidate_terminal hX hint hpos] with f hf
      funext t
      change f t.1 = H0 (BGW.Skorokhod.restrict ha1.le f) t
      dsimp only [H0]
      by_cases ht : (t.1 : ℝ) < 1
      · rw [dite_eq_left ht]
        rfl
      · rw [dite_eq_right ht]
        have ht1 : (t.1 : ℝ) = 1 :=
          le_antisymm (Set.mem_Icc.mp t.1.2).2 (le_of_not_gt ht)
        have htop : t.1 = top := Subtype.ext ht1
        rw [htop]
        exact hf
    have hQ1_fact : (Q1 : Measure (D 1 ℝ)).map H =
        ((Q1 : Measure (D 1 ℝ)).map (BGW.Skorokhod.restrict ha1.le)).map H0 :=
      (Measure.map_map hH0_meas (BGW.Skorokhod.measurable_restrict ha1.le)).symm
    have hQ0_fact : (Q0 : Measure (D 1 ℝ)).map H =
        ((Q0 : Measure (D 1 ℝ)).map (BGW.Skorokhod.restrict ha1.le)).map H0 :=
      (Measure.map_map hH0_meas (BGW.Skorokhod.measurable_restrict ha1.le)).symm
    have h1 : (Q1 : Measure (D 1 ℝ)).map G = (bridgePrefixLaw X P a).map H0 := by
      rw [hQ1_H, hQ1_fact, hQ1_restrict]
    have h2 : (Q0 : Measure (D 1 ℝ)).map G = (bridgePrefixLaw X P a).map H0 := by
      rw [hQ0_H, hQ0_fact, hQ0_restrict]
    exact h1.trans h2.symm
  have hval : (Q1 : Measure (D 1 ℝ)) = (Q0 : Measure (D 1 ℝ)) := congrArg Subtype.val heq
  dsimp only [Q1, Q0] at hval
  exact hval


/-- The bridge law exists and is unique, given `p_1(0) > 0`. -/
theorem existsUnique_isBridgeLaw_aux (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0) :
    ∃! Q : Measure (D 1 ℝ), IsBridgeLaw X P Q := by
  refine ⟨(bridgeCandidate hX hint hpos : Measure (D 1 ℝ)),
    isBridgeLaw_bridgeCandidate hT hX hint hpos, ?_⟩
  intro R hR
  exact eq_bridgeCandidate hT hX hint hpos hR

/-- The bridge starts at `0`. -/
theorem IsBridgeLaw.ae_zero (hX : IsLevyProcess T X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, f 0 = 0 := by
  have hhalf_lt : (halfNN : ℝ) < 1 := by
    have : (halfNN : ℝ) = 1 / 2 := by simp [halfNN]
    rw [this]
    norm_num
  have hhalf_pos : (0 : ℝ≥0) < halfNN := by
    change (0 : ℝ) < (1 / 2 : ℝ)
    norm_num
  have hprob : P Set.univ = 1 := measure_univ
  have hmap : Q.map (BGW.Skorokhod.restrict hhalf_lt.le) =
      (P.withDensity (bridgeWeight X P halfNN)).map
        (fun ω => DLoc.restrict halfNN (X ω)) := by
    exact hQ.prefix_law halfNN hhalf_lt hhalf_pos
  let zeroT : Set.Icc (0 : ℝ) (halfNN : ℝ) := ⟨0, le_rfl, halfNN.coe_nonneg⟩
  have hset : MeasurableSet {g : D (halfNN : ℝ) ℝ | g zeroT = 0} :=
    (BGW.Skorokhod.measurable_eval zeroT) (measurableSet_singleton 0)
  have hμ : ∀ᵐ g : D (halfNN : ℝ) ℝ ∂
      (P.withDensity (bridgeWeight X P halfNN)).map
        (fun ω => DLoc.restrict halfNN (X ω)), g zeroT = 0 := by
    change ∀ᵐ g : D (halfNN : ℝ) ℝ ∂
      (P.withDensity (bridgeWeight X P halfNN)).map (DLoc.restrict halfNN ∘ X), g zeroT = 0
    rw [ae_map_iff ((DLoc.measurable_restrict halfNN).comp hX.measurable).aemeasurable hset]
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [hX.start] with ω hω
    change (X ω).1 (0 : ℝ≥0) = 0
    exact hω
  rw [← hmap] at hμ
  rw [ae_map_iff (BGW.Skorokhod.measurable_restrict hhalf_lt.le).aemeasurable hset] at hμ
  filter_upwards [hμ] with f hf
  have hzeroIcc : (0 : Set.Icc (0 : ℝ) 1) = ⟨0, le_rfl, zero_le_one⟩ := rfl
  rw [hzeroIcc]
  change f ⟨0, le_rfl, zero_le_one⟩ = 0
  exact hf

/-- The bridge is continuous at time `1`. -/
theorem IsBridgeLaw.ae_leftLim_one (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0)
    (hQ : IsBridgeLaw X P Q) : ∀ᵐ f : D 1 ℝ ∂Q, Function.leftLim f 1 = 0 := by
  have huniq := existsUnique_isBridgeLaw_aux hT hX hint hpos
  have hQeq : Q = (bridgeCandidate hX hint hpos : Measure (D 1 ℝ)) :=
    huniq.unique hQ (isBridgeLaw_bridgeCandidate hT hX hint hpos)
  rw [hQeq]
  change ∀ᵐ f : D 1 ℝ ∂((openBridgeLaw hX hint hpos : Measure BridgeOpen).map closeBridge),
    Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = 0
  have hset : MeasurableSet
      {f : D 1 ℝ | Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = 0} :=
    (BGW.Skorokhod.measurable_leftLim_eval (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1))
      (measurableSet_singleton 0)
  rw [ae_map_iff measurable_closeBridge.aemeasurable hset]
  exact Eventually.of_forall fun g => closeBridge_leftLim_one g

end LevyMaps
