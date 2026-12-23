module

public import LevyMaps.Proofs.Levy.BridgeExchange
public import LevyMaps.Proofs.Levy.ProcessConvergence
public import LevyMaps.Proofs.Levy.TightnessConcatenation
public import LevyMaps.Proofs.Levy.UniformBridge

/-!
# Convergence in law of the bridges
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory Filter BGW.Skorokhod
open scoped NNReal Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
  {X' : Ω' → DLoc}

private lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (hf : Measurable f) (g : β → ENNReal) (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hf hs), ← lintegral_indicator hs]
  rw [lintegral_map (hg.indicator hs) hf]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ s
  · simp [hx]
  · simp [hx]

private lemma isTightMeasureSet_range_of_tendsto_prob {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] [CompleteSpace E] [BorelSpace E]
    {ν : ℕ → ProbabilityMeasure E} {νlim : ProbabilityMeasure E}
    (h : Tendsto ν atTop (𝓝 νlim)) :
    IsTightMeasureSet (Set.range fun n => (ν n : Measure E)) := by
  have hcomp : IsCompact (insert νlim (Set.range ν)) := h.isCompact_insert_range
  have hsub : closure (Set.range ν) ⊆ insert νlim (Set.range ν) :=
    closure_minimal (Set.subset_insert _ _) hcomp.isClosed
  have hcl : IsCompact (closure (Set.range ν)) :=
    hcomp.of_isClosed_subset isClosed_closure hsub
  have htight := isTightMeasureSet_of_isCompact_closure (S := Set.range ν) hcl
  have hset : {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ Set.range ν} =
      Set.range fun n => (ν n : Measure E) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨μ, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨ν n, ⟨n, rfl⟩, rfl⟩
  rwa [hset] at htight

private lemma exists_forall_transitionDensity_mul_le
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop) (x : ℝ) (hpos : ∀ n, 0 < transitionDensity (X n) (P n) 1 x)
    (hpos' : 0 < transitionDensity X' P' 1 x) {t : ℝ≥0} (ht : 0 < t) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (y : ℝ),
      transitionDensity (X n) (P n) t y ≤ M * transitionDensity (X n) (P n) 1 x := by
  obtain ⟨A, hA⟩ := exists_transitionDensity_le hX' hint' ht
  have hA_nonneg : 0 ≤ A :=
    (transitionDensity_nonneg hX' hint' ht 0).trans (hA t le_rfl 0)
  have hunif_t : ∀ᶠ n in atTop, ∀ y,
      transitionDensity (X n) (P n) t y < A + 1 := by
    have h := (Metric.tendstoUniformly_iff.mp (hconv t ht)) 1 zero_lt_one
    filter_upwards [h] with n hn y
    have hb := hn y
    rw [Real.dist_eq] at hb
    have hlt : transitionDensity (X n) (P n) t y < transitionDensity X' P' t y + 1 := by
      have := (abs_lt.mp hb).1
      linarith
    exact hlt.trans_le (by linarith [hA t le_rfl y])
  have hunif_one : ∀ᶠ n in atTop,
      transitionDensity X' P' 1 x / 2 < transitionDensity (X n) (P n) 1 x := by
    have h := (Metric.tendstoUniformly_iff.mp (hconv 1 (by norm_num : (0 : ℝ≥0) < 1)))
      (transitionDensity X' P' 1 x / 2) (half_pos hpos')
    filter_upwards [h] with n hn
    have hb := hn x
    rw [Real.dist_eq] at hb
    linarith [(abs_lt.mp hb).2]
  have hev : ∀ᶠ n in atTop,
      (∀ y, transitionDensity (X n) (P n) t y ≤ A + 1) ∧
        transitionDensity X' P' 1 x / 2 < transitionDensity (X n) (P n) 1 x := by
    filter_upwards [hunif_t, hunif_one] with n hn1 hn2
    exact ⟨fun y => (hn1 y).le, hn2⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hBex : ∀ n : ℕ, ∃ B : ℝ,
      ∀ s ≥ t, ∀ y, transitionDensity (X n) (P n) s y ≤ B :=
    fun n => exists_transitionDensity_le (hX n) (hint n) ht
  let B : ℕ → ℝ := fun n => Classical.choose (hBex n)
  have hB : ∀ n : ℕ, ∀ s ≥ t, ∀ y,
      transitionDensity (X n) (P n) s y ≤ B n :=
    fun n => Classical.choose_spec (hBex n)
  let Mfin : ℝ := 1 + ∑ n ∈ Finset.range N,
    |B n / transitionDensity (X n) (P n) 1 x|
  let M : ℝ := max Mfin ((A + 1) / (transitionDensity X' P' 1 x / 2))
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range N,
      |B n / transitionDensity (X n) (P n) 1 x| :=
    Finset.sum_nonneg fun n _ => abs_nonneg _
  have hMfin_pos : 0 < Mfin := by dsimp [Mfin]; linarith
  have hM_pos : 0 < M := lt_of_lt_of_le hMfin_pos (le_max_left _ _)
  refine ⟨M, hM_pos, ?_⟩
  intro n y
  by_cases hn : n < N
  · have hps_pos : 0 < transitionDensity (X n) (P n) 1 x := hpos n
    have hterm_le : |B n / transitionDensity (X n) (P n) 1 x| ≤
        ∑ k ∈ Finset.range N, |B k / transitionDensity (X k) (P k) 1 x| :=
      Finset.single_le_sum
        (f := fun k => |B k / transitionDensity (X k) (P k) 1 x|)
        (a := n) (fun k _ => abs_nonneg _) (Finset.mem_range.mpr hn)
    have hratio : B n / transitionDensity (X n) (P n) 1 x ≤ M := by
      calc
        B n / transitionDensity (X n) (P n) 1 x ≤
            |B n / transitionDensity (X n) (P n) 1 x| := le_abs_self _
        _ ≤ ∑ k ∈ Finset.range N, |B k / transitionDensity (X k) (P k) 1 x| := hterm_le
        _ ≤ Mfin := by dsimp [Mfin]; linarith
        _ ≤ M := le_max_left _ _
    exact (hB n t le_rfl y).trans ((div_le_iff₀ hps_pos).mp hratio)
  · have hnle : N ≤ n := le_of_not_gt hn
    have hlarge := hN n hnle
    have hcpos : 0 < transitionDensity X' P' 1 x / 2 := half_pos hpos'
    have hM_ge : (A + 1) / (transitionDensity X' P' 1 x / 2) ≤ M := le_max_right _ _
    have hRight : A + 1 ≤ M * transitionDensity (X n) (P n) 1 x := by
      calc
        A + 1 = ((A + 1) / (transitionDensity X' P' 1 x / 2)) *
              (transitionDensity X' P' 1 x / 2) := by
                field_simp [ne_of_gt hcpos]
        _ ≤ M * (transitionDensity X' P' 1 x / 2) :=
              mul_le_mul_of_nonneg_right hM_ge hcpos.le
        _ ≤ M * transitionDensity (X n) (P n) 1 x :=
              mul_le_mul_of_nonneg_left (hlarge.2.le) hM_pos.le
    exact (hlarge.1 y).trans hRight

private lemma tendsto_integral_mul_sub_of_tendstoUniformly
    {α : Type*} [MeasurableSpace α] [PseudoMetricSpace α] [OpensMeasurableSpace α]
    {μ : ℕ → Measure α} [∀ n, IsProbabilityMeasure (μ n)]
    {Fn : ℕ → α → ℝ} {F : α → ℝ}
    (hF_cont : Continuous F) (hF_bound : ∃ C : ℝ, ∀ x, |F x| ≤ C)
    (hFn_cont : ∀ n, Continuous (Fn n)) (hFn_bound : ∀ n, ∃ B : ℝ, ∀ x, |Fn n x| ≤ B)
    {f : BoundedContinuousFunction α ℝ} (hFn_uniform : TendstoUniformly Fn F atTop) :
    Tendsto (fun n => ∫ x, f x * Fn n x ∂(μ n) - ∫ x, f x * F x ∂(μ n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let Bf : ℝ := ‖f‖
  have hBf_nonneg : 0 ≤ Bf := norm_nonneg f
  let η : ℝ := δ / (2 * (Bf + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hBfη_lt : Bf * η < δ := by
    dsimp [η]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 2 * (Bf + 1))]
    nlinarith [hBf_nonneg]
  have hunif := (Metric.tendstoUniformly_iff.mp hFn_uniform) η hη
  filter_upwards [hunif] with n hn
  obtain ⟨C, hC⟩ := hF_bound
  obtain ⟨B, hB⟩ := hFn_bound n
  let C' : ℝ := max C 0
  let B' : ℝ := max B 0
  have hC' : ∀ x, |F x| ≤ C' := fun x => (hC x).trans (le_max_left _ _)
  have hB' : ∀ x, |Fn n x| ≤ B' := fun x => (hB x).trans (le_max_left _ _)
  have hF_int : Integrable (fun x => f x * F x) (μ n) := by
    refine Integrable.of_bound (f.continuous.mul hF_cont).aestronglyMeasurable (Bf * C') ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul
      (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
      (hC' x) (abs_nonneg _) hBf_nonneg
  have hFn_int : Integrable (fun x => f x * Fn n x) (μ n) := by
    refine Integrable.of_bound (f.continuous.mul (hFn_cont n)).aestronglyMeasurable
      (Bf * B') ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul
      (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
      (hB' x) (abs_nonneg _) hBf_nonneg
  have hbound : ∀ x, ‖f x * Fn n x - f x * F x‖ ≤ Bf * η := by
    intro x
    have hclose : |Fn n x - F x| < η := by
      have hd := hn x
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact hd
    calc
      ‖f x * Fn n x - f x * F x‖ = ‖f x * (Fn n x - F x)‖ := by ring_nf
      _ = ‖f x‖ * ‖Fn n x - F x‖ := norm_mul _ _
      _ ≤ Bf * η := by
        rw [Real.norm_eq_abs] at *
        gcongr
        · exact f.norm_coe_le_norm x
        · exact le_of_lt (by simpa [Real.norm_eq_abs] using hclose)
  have hsub_int : Integrable (fun x => f x * Fn n x - f x * F x) (μ n) := hFn_int.sub hF_int
  have hnorm_int : Integrable (fun x => ‖f x * Fn n x - f x * F x‖) (μ n) := hsub_int.norm
  have hconst_int : Integrable (fun _ : α => Bf * η) (μ n) := integrable_const _
  calc
    dist (∫ x, f x * Fn n x ∂(μ n) - ∫ x, f x * F x ∂(μ n)) 0
        = ‖∫ x, f x * Fn n x ∂(μ n) - ∫ x, f x * F x ∂(μ n)‖ := by
          simp
    _ = ‖∫ x, (f x * Fn n x - f x * F x) ∂(μ n)‖ := by rw [integral_sub hFn_int hF_int]
    _ ≤ ∫ x, ‖f x * Fn n x - f x * F x‖ ∂(μ n) := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (Bf * η) ∂(μ n) := integral_mono hnorm_int hconst_int hbound
    _ = Bf * η := by
      rw [integral_const]
      simp [Measure.real_def]
    _ < δ := hBfη_lt

private lemma tendsto_map_restrict_bridge
    (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop) (x : ℝ)
    {Q : ℕ → Measure (D 1 ℝ)} [∀ n, IsProbabilityMeasure (Q n)] {Q' : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q'] (hQ : ∀ n, IsBridgeLawTo (X n) (P n) x (Q n))
    (hQ' : IsBridgeLawTo X' P' x Q') (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun n => ((Q n).map (restrict ha1.le)).toProbabilityMeasure) atTop
      (𝓝 ((Q'.map (restrict ha1.le)).toProbabilityMeasure)) := by
  classical
  obtain ⟨aN, haN_coe, haN_pos, haN_lt1⟩ :
      ∃ aN : ℝ≥0, (aN : ℝ) = a ∧ 0 < aN ∧ aN < 1 := by
    refine ⟨Real.toNNReal a, Real.coe_toNNReal a ha0.le, ?_, ?_⟩
    · exact NNReal.coe_pos.mp (by rw [Real.coe_toNNReal a ha0.le]; exact ha0)
    · exact NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal a ha0.le]; exact ha1)
  subst a
  have h1apos : (0 : ℝ≥0) < 1 - aN := tsub_pos_of_lt haN_lt1
  have hpos : ∀ n, 0 < transitionDensity (X n) (P n) 1 x := fun n =>
    transitionDensity_one_pos (hT n) (hX n) (hint n) x
  have hpos' : 0 < transitionDensity X' P' 1 x :=
    transitionDensity_one_pos hT' hX' hint' x
  let b : ℝ := transitionDensity X' P' 1 x
  have hb : 0 < b := hpos'
  let μn : ℕ → Measure (D (aN : ℝ) ℝ) := fun n =>
    (P n).map (fun ω => DLoc.restrict aN (X n ω))
  let μ' : Measure (D (aN : ℝ) ℝ) := P'.map (fun ω => DLoc.restrict aN (X' ω))
  have hμn_prob : ∀ n, IsProbabilityMeasure (μn n) := fun n => by
    rw [isProbabilityMeasure_iff]
    dsimp [μn]
    change (Measure.map ((DLoc.restrict aN) ∘ (X n)) (P n)) Set.univ = 1
    rw [Measure.map_apply ((DLoc.measurable_restrict aN).comp (hX n).measurable)
      MeasurableSet.univ]
    simp
  have hμ_prob : IsProbabilityMeasure μ' := by
    rw [isProbabilityMeasure_iff]
    dsimp [μ']
    change (Measure.map ((DLoc.restrict aN) ∘ X') P') Set.univ = 1
    rw [Measure.map_apply ((DLoc.measurable_restrict aN).comp hX'.measurable)
      MeasurableSet.univ]
    simp
  let F : D (aN : ℝ) ℝ → ℝ := fun g =>
    transitionDensity X' P' (1 - aN) (x - g ⟨(aN : ℝ), ha0.le, le_rfl⟩) / b
  let Fn : ℕ → D (aN : ℝ) ℝ → ℝ := fun n g =>
    transitionDensity (X n) (P n) (1 - aN) (x - g ⟨(aN : ℝ), ha0.le, le_rfl⟩) /
      transitionDensity (X n) (P n) 1 x
  have hterminal_eval : Continuous (fun g : D (aN : ℝ) ℝ => g ⟨(aN : ℝ), ha0.le, le_rfl⟩) :=
    (lipschitzWith_one_eval_right ha0.le).continuous
  have hF_cont : Continuous F := by
    dsimp [F, b]
    exact ((continuous_transitionDensity hint' h1apos).comp
      (continuous_const.sub hterminal_eval)).div_const _
  have hFn_cont : ∀ n, Continuous (Fn n) := by
    intro n
    dsimp [Fn]
    exact ((continuous_transitionDensity (hint n) h1apos).comp
      (continuous_const.sub hterminal_eval)).div_const _
  obtain ⟨C, hC⟩ := exists_transitionDensity_le hX' hint' h1apos
  have hC_nonneg : 0 ≤ C :=
    (transitionDensity_nonneg hX' hint' h1apos 0).trans (hC (1 - aN) le_rfl 0)
  have hC1 : 0 < C + 1 := by linarith
  have hF_abs : ∀ g : D (aN : ℝ) ℝ, |F g| ≤ C / b := by
    intro g
    have hnum_nonneg : 0 ≤ transitionDensity X' P' (1 - aN) (x - g ⟨(aN : ℝ), ha0.le, le_rfl⟩) :=
      transitionDensity_nonneg hX' hint' h1apos _
    rw [abs_of_nonneg (div_nonneg hnum_nonneg hb.le)]
    exact div_le_div_of_nonneg_right (hC (1 - aN) le_rfl _) hb.le
  have hFn_bound : ∀ n, ∃ B : ℝ, ∀ g, |Fn n g| ≤ B := by
    obtain ⟨M, -, hM⟩ :=
      exists_forall_transitionDensity_mul_le hX hint hX' hint' hconv x hpos hpos' h1apos
    refine fun n => ⟨M, fun g => ?_⟩
    have hnum_nonneg : 0 ≤ transitionDensity (X n) (P n) (1 - aN) (x - g ⟨(aN : ℝ), ha0.le, le_rfl⟩) :=
      transitionDensity_nonneg (hX n) (hint n) h1apos _
    rw [abs_of_nonneg (div_nonneg hnum_nonneg (hpos n).le)]
    exact (div_le_iff₀ (hpos n)).mpr (hM n _)
  have hFn_uniform : TendstoUniformly Fn F atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hnum := (Metric.tendstoUniformly_iff.mp (hconv (1 - aN) h1apos))
      (ε * b / 8) (by positivity)
    have hden_pos : 0 < min (b / 2) (ε * b ^ 2 / (8 * (C + 1))) := by
      apply lt_min (half_pos hb)
      exact div_pos (mul_pos hε (pow_pos hb 2)) (mul_pos (by norm_num) hC1)
    have hden := (Metric.tendstoUniformly_iff.mp (hconv 1 (by norm_num : (0 : ℝ≥0) < 1)))
      (min (b / 2) (ε * b ^ 2 / (8 * (C + 1)))) hden_pos
    filter_upwards [hnum, hden] with n hnum_n hden_n
    intro g
    let a' : ℝ := transitionDensity X' P' (1 - aN) (x - g ⟨(aN : ℝ), ha0.le, le_rfl⟩)
    let an : ℝ := transitionDensity (X n) (P n) (1 - aN) (x - g ⟨(aN : ℝ), ha0.le, le_rfl⟩)
    let bn : ℝ := transitionDensity (X n) (P n) 1 x
    have hbn_pos : 0 < bn := hpos n
    have hden_dist : |bn - b| < min (b / 2) (ε * b ^ 2 / (8 * (C + 1))) := by
      have hd := hden_n x
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact hd
    have hbn_ge : b / 2 ≤ bn := by
      have h1 := (abs_lt.mp hden_dist).1
      have h2 : min (b / 2) (ε * b ^ 2 / (8 * (C + 1))) ≤ b / 2 := min_le_left _ _
      linarith
    have hbn_close : |bn - b| < ε * b ^ 2 / (8 * (C + 1)) :=
      lt_of_lt_of_le hden_dist (min_le_right _ _)
    have hnum_dist : |a' - an| < ε * b / 8 := by
      have hd := hnum_n (x - g ⟨(aN : ℝ), ha0.le, le_rfl⟩)
      rw [Real.dist_eq] at hd
      exact hd
    have ha'_abs : |a'| ≤ C := by
      have hnn : 0 ≤ a' := transitionDensity_nonneg hX' hint' h1apos _
      rw [abs_of_nonneg hnn]
      exact hC (1 - aN) le_rfl _
    have hterm1 : |a' - an| / bn ≤ ε / 4 := by
      have hb2 : 0 < b / 2 := half_pos hb
      calc
        |a' - an| / bn ≤ |a' - an| / (b / 2) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hb2 hbn_ge
        _ ≤ (ε * b / 8) / (b / 2) :=
          div_le_div_of_nonneg_right (le_of_lt hnum_dist) hb2.le
        _ = ε / 4 := by field_simp [hb.ne']; ring
    have hterm2 : |a'| * |bn - b| / (b * bn) ≤ ε / 4 := by
      have hden_le : b * (b / 2) ≤ b * bn :=
        mul_le_mul_of_nonneg_left hbn_ge hb.le
      have hden2pos : 0 < b * (b / 2) := mul_pos hb (half_pos hb)
      calc
        |a'| * |bn - b| / (b * bn)
            ≤ C * |bn - b| / (b * bn) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ha'_abs (abs_nonneg _))
            (mul_pos hb hbn_pos).le
        _ ≤ C * |bn - b| / (b * (b / 2)) :=
          div_le_div_of_nonneg_left (mul_nonneg hC_nonneg (abs_nonneg _)) hden2pos hden_le
        _ ≤ C * (ε * b ^ 2 / (8 * (C + 1))) / (b * (b / 2)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_of_lt hbn_close) hC_nonneg) hden2pos.le
        _ = (C / (C + 1)) * (ε / 4) := by
          field_simp [hb.ne', (by linarith : C + 1 ≠ 0)]
          ring
        _ ≤ ε / 4 := by
          have hcoef : C / (C + 1) ≤ 1 := by
            rw [div_le_one (by linarith : 0 < C + 1)]
            linarith
          exact mul_le_of_le_one_left (by positivity : 0 ≤ ε / 4) hcoef
    have hident : F g - Fn n g = (a' - an) / bn + a' * (bn - b) / (b * bn) := by
      change a' / b - an / bn = (a' - an) / bn + a' * (bn - b) / (b * bn)
      field_simp [hb.ne', hbn_pos.ne']
      ring
    have htri : |F g - Fn n g| ≤ |a' - an| / bn + |a'| * |bn - b| / (b * bn) := by
      rw [hident]
      calc
        |(a' - an) / bn + a' * (bn - b) / (b * bn)|
            ≤ |(a' - an) / bn| + |a' * (bn - b) / (b * bn)| := abs_add_le _ _
        _ = |a' - an| / bn + |a'| * |bn - b| / (b * bn) := by
          rw [abs_div, abs_of_pos hbn_pos, abs_div, abs_mul,
            abs_of_pos (mul_pos hb hbn_pos)]
    rw [Real.dist_eq]
    calc
      |F g - Fn n g| ≤ |a' - an| / bn + |a'| * |bn - b| / (b * bn) := htri
      _ ≤ ε / 4 + ε / 4 := add_le_add hterm1 hterm2
      _ = ε / 2 := by ring
      _ < ε := half_lt_self hε
  have hQpref (n : ℕ) :
      (Q n).map (restrict ha1.le) =
        ((P n).withDensity (fun ω => ENNReal.ofReal
          (transitionDensity (X n) (P n) (1 - aN) (x - DLoc.eval aN (X n ω)) /
            transitionDensity (X n) (P n) 1 x))).map
          (fun ω => DLoc.restrict aN (X n ω)) :=
    (hQ n).prefix_law aN ha1 haN_pos
  have hQ'pref :
      Q'.map (restrict ha1.le) =
        (P'.withDensity (fun ω => ENNReal.ofReal
          (transitionDensity X' P' (1 - aN) (x - DLoc.eval aN (X' ω)) /
            transitionDensity X' P' 1 x))).map
          (fun ω => DLoc.restrict aN (X' ω)) :=
    hQ'.prefix_law aN ha1 haN_pos
  have hFn_restrict (n : ℕ) :
      (fun ω => Fn n (DLoc.restrict aN (X n ω))) =
        (fun ω => transitionDensity (X n) (P n) (1 - aN) (x - DLoc.eval aN (X n ω)) /
          transitionDensity (X n) (P n) 1 x) := by
    funext ω
    rfl
  have hF_restrict :
      (fun ω => F (DLoc.restrict aN (X' ω))) =
        (fun ω => transitionDensity X' P' (1 - aN) (x - DLoc.eval aN (X' ω)) /
          transitionDensity X' P' 1 x) := by
    funext ω
    rfl
  have hmapden (n : ℕ) :
      (Q n).map (restrict ha1.le) =
        (μn n).withDensity (fun g : D (aN : ℝ) ℝ => ENNReal.ofReal (Fn n g)) := by
    rw [hQpref n]
    have hcomp : (fun ω => ENNReal.ofReal
          (transitionDensity (X n) (P n) (1 - aN) (x - DLoc.eval aN (X n ω)) /
            transitionDensity (X n) (P n) 1 x)) =
        (fun g : D (aN : ℝ) ℝ => ENNReal.ofReal (Fn n g)) ∘
          (fun ω => DLoc.restrict aN (X n ω)) := by
      funext ω
      rfl
    rw [hcomp]
    exact map_withDensity_comp (P n) (fun ω => DLoc.restrict aN (X n ω))
      ((DLoc.measurable_restrict aN).comp (hX n).measurable)
      (fun g : D (aN : ℝ) ℝ => ENNReal.ofReal (Fn n g))
      (ENNReal.measurable_ofReal.comp (hFn_cont n).measurable)
  have hmapden' :
      Q'.map (restrict ha1.le) =
        μ'.withDensity (fun g : D (aN : ℝ) ℝ => ENNReal.ofReal (F g)) := by
    rw [hQ'pref]
    have hcomp : (fun ω => ENNReal.ofReal
          (transitionDensity X' P' (1 - aN) (x - DLoc.eval aN (X' ω)) /
            transitionDensity X' P' 1 x)) =
        (fun g : D (aN : ℝ) ℝ => ENNReal.ofReal (F g)) ∘
          (fun ω => DLoc.restrict aN (X' ω)) := by
      funext ω
      rfl
    rw [hcomp]
    exact map_withDensity_comp P' (fun ω => DLoc.restrict aN (X' ω))
      ((DLoc.measurable_restrict aN).comp hX'.measurable)
      (fun g : D (aN : ℝ) ℝ => ENNReal.ofReal (F g))
      (ENNReal.measurable_ofReal.comp hF_cont.measurable)
  have hweakTD := tendstoInDistribution_restrict hT hX hint hT' hX' hint' hconv aN haN_pos
  have hweak : Tendsto (fun n => (μn n).toProbabilityMeasure) atTop (𝓝 μ'.toProbabilityMeasure) := by
    simpa only [μn, μ', Measure.toProbabilityMeasure] using hweakTD.tendsto
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto).mpr
  intro f
  have hInt_n (n : ℕ) :
      ∫ g, f g ∂((Q n).map (restrict ha1.le)) =
        ∫ g, f g * Fn n g ∂(μn n) := by
    rw [hmapden n]
    have hFn_nonneg : ∀ g : D (aN : ℝ) ℝ, 0 ≤ Fn n g := fun g =>
      div_nonneg (transitionDensity_nonneg (hX n) (hint n) h1apos _) (hpos n).le
    have hmeas_ofReal : Measurable (fun g : D (aN : ℝ) ℝ => ENNReal.ofReal (Fn n g)) :=
      ENNReal.measurable_ofReal.comp (hFn_cont n).measurable
    have hlt_top : ∀ᵐ g ∂(μn n), ENNReal.ofReal (Fn n g) < (⊤ : ENNReal) :=
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_ofReal hlt_top]
    apply integral_congr_ae
    filter_upwards with g
    rw [ENNReal.toReal_ofReal (hFn_nonneg g), smul_eq_mul, mul_comm]
  have hInt' :
      ∫ g, f g ∂(Q'.map (restrict ha1.le)) =
        ∫ g, f g * F g ∂μ' := by
    rw [hmapden']
    have hF_nonneg : ∀ g : D (aN : ℝ) ℝ, 0 ≤ F g := fun g =>
      div_nonneg (transitionDensity_nonneg hX' hint' h1apos _) hb.le
    have hmeas_ofReal : Measurable (fun g : D (aN : ℝ) ℝ => ENNReal.ofReal (F g)) :=
      ENNReal.measurable_ofReal.comp hF_cont.measurable
    have hlt_top : ∀ᵐ g ∂μ', ENNReal.ofReal (F g) < (⊤ : ENNReal) :=
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_ofReal hlt_top]
    apply integral_congr_ae
    filter_upwards with g
    rw [ENNReal.toReal_ofReal (hF_nonneg g), smul_eq_mul, mul_comm]
  have hlim1 : Tendsto (fun n => ∫ g, f g * F g ∂(μn n)) atTop
      (𝓝 (∫ g, f g * F g ∂μ')) := by
    let Fb : BoundedContinuousFunction (D (aN : ℝ) ℝ) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨F, hF_cont⟩ (2 * (C / b)) fun g h => by
        rw [Real.dist_eq]
        have hg : |F g| ≤ C / b := hF_abs g
        have hh : |F h| ≤ C / b := hF_abs h
        calc
          |F g - F h| ≤ |F g| + |F h| := by
            simpa [Real.dist_eq] using dist_triangle (F g) 0 (F h)
          _ ≤ C / b + C / b := add_le_add hg hh
          _ = 2 * (C / b) := by ring
    have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) (f * Fb)
    simpa [Fb, F, BoundedContinuousFunction.mul_apply] using h
  have hlim2 : Tendsto (fun n => ∫ g, f g * Fn n g ∂(μn n)) atTop
      (𝓝 (∫ g, f g * F g ∂μ')) := by
    have hdiff := tendsto_integral_mul_sub_of_tendstoUniformly
      (μ := μn) hF_cont ⟨C / b, hF_abs⟩ hFn_cont hFn_bound hFn_uniform (f := f)
    have hsum := hdiff.add hlim1
    simpa [sub_add_cancel, zero_add] using hsum
  have hlimQ : Tendsto (fun n => ∫ g, f g ∂((Q n).map (restrict ha1.le))) atTop
      (𝓝 (∫ g, f g ∂(Q'.map (restrict ha1.le)))) := by
    have hfun : (fun n => ∫ g, f g ∂((Q n).map (restrict ha1.le))) =
        fun n => ∫ g, f g * Fn n g ∂(μn n) := funext hInt_n
    rw [hfun, hInt']
    exact hlim2
  simpa only [Measure.coe_toProbabilityMeasure] using hlimQ


private lemma isTightMeasureSet_range_of_tendsto_prob_D {T : ℝ}
    {ν : ℕ → ProbabilityMeasure (D T ℝ)} {νlim : ProbabilityMeasure (D T ℝ)}
    (h : Tendsto ν atTop (𝓝 νlim)) :
    IsTightMeasureSet (Set.range fun n => (ν n : Measure (D T ℝ))) := by
  let : MetricSpace (D T ℝ) := TopologicalSpace.completelyMetrizableMetric _
  let : CompleteSpace (D T ℝ) := TopologicalSpace.complete_completelyMetrizableMetric _
  exact isTightMeasureSet_range_of_tendsto_prob h

omit [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure P'] in
private lemma bridge_subseq_limit_eq
    {Q : ℕ → Measure (D 1 ℝ)} [∀ n, IsProbabilityMeasure (Q n)] {Q' : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q'] (x : ℝ) (hQ : ∀ n, IsBridgeLawTo (X n) (P n) x (Q n))
    (hQ' : IsBridgeLawTo X' P' x Q')
    (hpref : ∀ (a : ℝ) (_ha0 : 0 < a) (ha1 : a < 1),
      Tendsto (fun n => ((Q n).map (restrict ha1.le)).toProbabilityMeasure) atTop
        (𝓝 ((Q'.map (restrict ha1.le)).toProbabilityMeasure)))
    (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (ν : ℕ → ProbabilityMeasure (D 1 ℝ))
    (hν : ∀ k, (ν k : Measure (D 1 ℝ)) = Q (u k))
    (R : ProbabilityMeasure (D 1 ℝ))
    (hR : Tendsto ν atTop (𝓝 R)) :
    R = ⟨Q', inferInstance⟩ := by
  classical
  let Q'p : ProbabilityMeasure (D 1 ℝ) := ⟨Q', inferInstance⟩
  have hRν : Tendsto ν atTop (𝓝 R) := hR
  let top : Set.Icc (0 : ℝ) 1 := (1 : Set.Icc (0 : ℝ) 1)
  let A : Set (D 1 ℝ) := {f | f top = x}
  have hA_closed : IsClosed A := by
    have hcont : Continuous (fun f : D 1 ℝ => f 1) :=
      (lipschitzWith_one_eval_right (by norm_num : (0 : ℝ) ≤ 1)).continuous
    have hset : A = {f : D 1 ℝ | f 1 = x} := by
      ext f
      simp [A, top]
    rw [hset]
    exact isClosed_eq hcont continuous_const
  have hA_meas : MeasurableSet A := hA_closed.measurableSet
  have hQterm : ∀ k : ℕ, Q (u k) A = 1 := by
    intro k
    have hae : ∀ᵐ f ∂(Q (u k)), f ∈ A := by
      filter_upwards [(hQ (u k)).terminal] with f hf
      simpa [A, top] using hf
    exact (mem_ae_iff_prob_eq_one hA_meas).mp hae
  have hRA : (R : Measure (D 1 ℝ)) A = 1 := by
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hRν hA_closed
    have heq : (atTop.limsup fun k => (ν k : Measure (D 1 ℝ)) A) = 1 := by
      have heq' : (fun k => (ν k : Measure (D 1 ℝ)) A) =ᶠ[atTop] fun _ => (1 : ENNReal) :=
        Filter.Eventually.of_forall fun k => by
          change (ν k : Measure (D 1 ℝ)) A = 1
          rw [hν k]
          exact hQterm k
      rw [Filter.limsup_congr heq', Filter.limsup_const]
    rw [heq] at hlim
    exact le_antisymm (prob_le_one (s := A)) hlim
  have hRterm : ∀ᵐ f ∂(R : Measure (D 1 ℝ)), f top = x := by
    have hae : ∀ᵐ f ∂(R : Measure (D 1 ℝ)), f ∈ A :=
      (mem_ae_iff_prob_eq_one hA_meas).mpr hRA
    filter_upwards [hae] with f hf
    simpa [A] using hf
  have hQ'term : ∀ᵐ f ∂(Q' : Measure (D 1 ℝ)), f top = x := by
    filter_upwards [hQ'.terminal] with f hf
    simpa [top] using hf
  obtain ⟨S, hSdense, hStem, hScont⟩ :=
    BGW.Probability.Feller.exists_dense_terminal_times_without_fixed_jumps
      (by norm_num : (0 : ℝ) ≤ 1) R
  have htop_eq : top = (⟨1, by norm_num, le_rfl⟩ : Set.Icc (0 : ℝ) 1) := by
    apply Subtype.ext
    rfl
  have hStem' : top ∈ S := by
    rw [htop_eq]
    exact hStem
  have hae_leftLim : ∀ t ∈ S, t.1 < 1 →
      ∀ᵐ p : D 1 ℝ ∂(R : Measure (D 1 ℝ)), Function.leftLim p t = p t := by
    intro t htS ht1
    have h0 := (measure_eq_zero_iff_ae_notMem.mp (hScont t htS ht1))
    filter_upwards [h0] with p hp
    simpa using hp
  have hcont_restrict : ∀ (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1),
      (⟨a, ha0.le, ha1.le⟩ : Set.Icc (0 : ℝ) 1) ∈ S →
      ∀ᵐ p : D 1 ℝ ∂(R : Measure (D 1 ℝ)), ContinuousAt (restrict ha1.le) p := by
    intro a ha0 ha1 haS
    have hleft := hae_leftLim ⟨a, ha0.le, ha1.le⟩ haS ha1
    filter_upwards [hleft] with p hp
    apply continuousAt_restrict ha0.le ha1.le
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · change Tendsto p (𝓝[<] (⟨a, ha0.le, ha1.le⟩ : Set.Icc (0 : ℝ) 1))
        (𝓝 (p ⟨a, ha0.le, ha1.le⟩))
      simpa [hp] using (isCadlag p).tendsto_nhdsLT_leftLim
        (⟨a, ha0.le, ha1.le⟩ : Set.Icc (0 : ℝ) 1)
    · exact (isCadlag p).isRightContinuous _
  have hrestrict_eq_A : ∀ (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1),
      (⟨a, ha0.le, ha1.le⟩ : Set.Icc (0 : ℝ) 1) ∈ S →
      (R : Measure (D 1 ℝ)).map (restrict ha1.le) =
        (Q'p : Measure (D 1 ℝ)).map (restrict ha1.le) := by
    intro a ha0 ha1 haS
    have hconvQ : Tendsto (fun k => (ν k).map (restrict ha1.le)) atTop
        (𝓝 (Q'p.map (restrict ha1.le))) := by
      have hfunc : (fun k => (ν k).map (restrict ha1.le)) =
          fun k => ((Q (u k)).map (restrict ha1.le)).toProbabilityMeasure := by
        funext k
        apply ProbabilityMeasure.toMeasure_injective
        simp [hν k]
      have hlim : Q'p.map (restrict ha1.le) =
          ((Q'.map (restrict ha1.le)).toProbabilityMeasure) := by
        apply ProbabilityMeasure.toMeasure_injective
        change (Q' : Measure (D 1 ℝ)).map (restrict ha1.le) =
          Measure.map (restrict ha1.le) Q'
        rfl
      rw [hfunc, hlim]
      have h := (hpref a ha0 ha1).comp hu
      simpa only [Function.comp_def] using h
    have hmapR : Tendsto (fun k => (ν k).map (restrict ha1.le)) atTop
        (𝓝 (R.map (restrict ha1.le))) :=
      BGW.Probability.tendsto_map_of_ae_continuousAt hRν
        (fun k => (measurable_restrict ha1.le).aemeasurable)
        (hcont_restrict a ha0 ha1 haS)
    have hEqP : R.map (restrict ha1.le) = Q'p.map (restrict ha1.le) :=
      tendsto_nhds_unique hmapR hconvQ
    exact congrArg (fun μ : ProbabilityMeasure (D a ℝ) => (μ : Measure (D a ℝ))) hEqP
  have exists_above : ∀ (s : Finset (Set.Icc (0 : ℝ) 1)), (∀ t ∈ s, t.1 < 1) →
      ∃ a : Set.Icc (0 : ℝ) 1, a ∈ S ∧ 0 < a.1 ∧ a.1 < 1 ∧ ∀ t ∈ s, t.1 < a.1 := by
    intro s hs
    by_cases hne : s.Nonempty
    · let tmax : Set.Icc (0 : ℝ) 1 := s.max' hne
      have htmax_mem : tmax ∈ s := Finset.max'_mem s hne
      have htmax_lt1 : tmax.1 < 1 := hs tmax htmax_mem
      let tmid : Set.Icc (0 : ℝ) 1 :=
        ⟨(tmax.1 + 1) / 2, by linarith [tmax.2.1, tmax.2.2], by linarith [tmax.2.2]⟩
      have hr : 0 < (1 - tmax.1) / 2 := by linarith
      obtain ⟨a, ha_ball, haS⟩ := Metric.dense_iff.mp hSdense tmid ((1 - tmax.1) / 2) hr
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at ha_ball
      have ha_gt : tmax.1 < a.1 := by
        have h := ha_ball.1
        dsimp [tmid] at h
        linarith
      have ha_lt : a.1 < 1 := by
        have h := ha_ball.2
        dsimp [tmid] at h
        linarith
      refine ⟨a, haS, lt_of_le_of_lt tmax.2.1 ha_gt, ha_lt, fun t ht => ?_⟩
      have ht_le : t ≤ tmax := s.le_max' t ht
      exact lt_of_le_of_lt (show (t : ℝ) ≤ (tmax : ℝ) from ht_le) ha_gt
    · have hemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      let tmid : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
      have hr : 0 < (1 : ℝ) / 2 := by norm_num
      obtain ⟨a, ha_ball, haS⟩ := Metric.dense_iff.mp hSdense tmid ((1 : ℝ) / 2) hr
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at ha_ball
      have ha_gt : 0 < a.1 := by
        have h := ha_ball.1
        dsimp [tmid] at h
        linarith
      have ha_lt : a.1 < 1 := by
        have h := ha_ball.2
        dsimp [tmid] at h
        linarith
      refine ⟨a, haS, ha_gt, ha_lt, fun t ht => ?_⟩
      rw [hemp] at ht
      simp at ht
  have hjoint_eq : ∀ (s : Finset (Set.Icc (0 : ℝ) 1)),
      (↑s : Set (Set.Icc (0 : ℝ) 1)) ⊆ S →
      R.map (fun p : D 1 ℝ => fun t : s => p t.1) =
        Q'p.map (fun p : D 1 ℝ => fun t : s => p t.1) := by
    intro s hs
    apply ProbabilityMeasure.toMeasure_injective
    let s' : Finset (Set.Icc (0 : ℝ) 1) := s.erase top
    let evalS : D 1 ℝ → (s → ℝ) := fun p t => p t.1
    let evalS' : D 1 ℝ → (s' → ℝ) := fun p t => p t.1
    have hs'_lt1 : ∀ t ∈ s', t.1 < 1 := by
      intro t ht
      have htne : t ≠ top := (Finset.mem_erase.mp ht).1
      refine lt_of_le_of_ne t.2.2 ?_
      intro h1
      exact htne (Subtype.ext h1)
    obtain ⟨a, haS, ha0, ha1, habove⟩ := exists_above s' hs'_lt1
    have haS' : (⟨a.1, ha0.le, ha1.le⟩ : Set.Icc (0 : ℝ) 1) ∈ S := by
      simpa using haS
    have hrestrict_a := hrestrict_eq_A a.1 ha0 ha1 haS'
    let evalD : D a.1 ℝ → (s' → ℝ) := fun g t =>
      g ⟨t.1.1, t.1.2.1, (habove t.1 t.2).le⟩
    have hevalD_meas : Measurable evalD := by
      apply Measurable.of_eval
      intro t
      exact measurable_eval ⟨t.1.1, t.1.2.1, (habove t.1 t.2).le⟩
    have hevalS'_meas : Measurable evalS' := by
      apply Measurable.of_eval
      intro t
      exact measurable_eval t.1
    have hcompD : evalS' = evalD ∘ restrict ha1.le := by
      funext p t
      rfl
    have h_s' : (R : Measure (D 1 ℝ)).map evalS' =
        (Q'p : Measure (D 1 ℝ)).map evalS' := by
      calc
        (R : Measure (D 1 ℝ)).map evalS'
            = (R : Measure (D 1 ℝ)).map (evalD ∘ restrict ha1.le) := by rw [hcompD]
        _ = ((R : Measure (D 1 ℝ)).map (restrict ha1.le)).map evalD :=
            (Measure.map_map hevalD_meas (measurable_restrict ha1.le)).symm
        _ = ((Q'p : Measure (D 1 ℝ)).map (restrict ha1.le)).map evalD := by
            rw [hrestrict_a]
        _ = (Q'p : Measure (D 1 ℝ)).map (evalD ∘ restrict ha1.le) :=
            Measure.map_map hevalD_meas (measurable_restrict ha1.le)
        _ = (Q'p : Measure (D 1 ℝ)).map evalS' := by rw [hcompD]
    let extend : (s' → ℝ) → (s → ℝ) := fun y t =>
      if h : t.1 = top then x else y ⟨t.1, Finset.mem_erase.mpr ⟨h, t.2⟩⟩
    have hextend_meas : Measurable extend := by
      refine measurable_pi_iff.mpr fun t => ?_
      by_cases h : t.1 = top
      · have hconst : (fun y : s' → ℝ => extend y t) = fun _ => x := by
          funext y
          simp [extend, h]
        rw [hconst]
        exact measurable_const
      · have happly : (fun y : s' → ℝ => extend y t) =
            fun y : s' → ℝ => y ⟨t.1, Finset.mem_erase.mpr ⟨h, t.2⟩⟩ := by
          funext y
          simp [extend, h]
        rw [happly]
        exact measurable_pi_apply _
    have hR_ae : evalS =ᵐ[(R : Measure (D 1 ℝ))] extend ∘ evalS' := by
      filter_upwards [hRterm] with p hp
      funext t
      dsimp [extend]
      by_cases h : t.1 = top
      · rw [dite_eq_left h]
        change p t.1 = x
        rw [h]
        exact hp
      · rw [dite_eq_right h]
    have hQ'_ae : evalS =ᵐ[(Q'p : Measure (D 1 ℝ))] extend ∘ evalS' := by
      filter_upwards [hQ'term] with p hp
      funext t
      dsimp [extend]
      by_cases h : t.1 = top
      · rw [dite_eq_left h]
        change p t.1 = x
        rw [h]
        exact hp
      · rw [dite_eq_right h]
    have hRmap : (R : Measure (D 1 ℝ)).map evalS =
        ((R : Measure (D 1 ℝ)).map evalS').map extend := by
      calc
        (R : Measure (D 1 ℝ)).map evalS
            = (R : Measure (D 1 ℝ)).map (extend ∘ evalS') :=
              Measure.map_congr hR_ae
        _ = ((R : Measure (D 1 ℝ)).map evalS').map extend :=
              (Measure.map_map hextend_meas hevalS'_meas).symm
    have hQ'map : (Q'p : Measure (D 1 ℝ)).map evalS =
        ((Q'p : Measure (D 1 ℝ)).map evalS').map extend := by
      calc
        (Q'p : Measure (D 1 ℝ)).map evalS
            = (Q'p : Measure (D 1 ℝ)).map (extend ∘ evalS') :=
              Measure.map_congr hQ'_ae
        _ = ((Q'p : Measure (D 1 ℝ)).map evalS').map extend :=
              (Measure.map_map hextend_meas hevalS'_meas).symm
    calc
      (R : Measure (D 1 ℝ)).map evalS
          = ((R : Measure (D 1 ℝ)).map evalS').map extend := hRmap
      _ = ((Q'p : Measure (D 1 ℝ)).map evalS').map extend := by rw [h_s']
      _ = (Q'p : Measure (D 1 ℝ)).map evalS := hQ'map.symm
  have hmarginals : ∀ s : Finset (Set.Icc (0 : ℝ) 1),
      (↑s : Set (Set.Icc (0 : ℝ) 1)) ⊆ S →
      Tendsto (fun k => (ν k).map (fun p : D 1 ℝ => fun t : s => p t.1)) atTop
        (𝓝 (Q'p.map (fun p : D 1 ℝ => fun t : s => p t.1))) := by
    intro s hs
    let evalS : D 1 ℝ → (s → ℝ) := fun p t => p t.1
    have hevalS_meas : Measurable evalS := by
      apply Measurable.of_eval
      intro t
      exact measurable_eval t.1
    have hcont_eval : ∀ᵐ p : D 1 ℝ ∂(R : Measure (D 1 ℝ)), ContinuousAt evalS p := by
      have heach : ∀ t : s, ∀ᵐ p : D 1 ℝ ∂(R : Measure (D 1 ℝ)),
          ContinuousAt (fun q : D 1 ℝ => q t.1) p := by
        intro t
        by_cases ht : t.1.1 < 1
        · have hleft := hae_leftLim t.1 (hs t.2) ht
          filter_upwards [hleft] with p hp
          apply continuousAt_eval
          rw [continuousAt_iff_continuous_left'_right']
          constructor
          · change Tendsto p (𝓝[<] t.1) (𝓝 (p t.1))
            simpa [hp] using (isCadlag p).tendsto_nhdsLT_leftLim t.1
          · exact (isCadlag p).isRightContinuous t.1
        · have hEq : t.1.1 = 1 := le_antisymm t.1.2.2 (not_lt.mp ht)
          have htop : t.1 = top := Subtype.ext hEq
          rw [htop]
          filter_upwards with p
          exact (lipschitzWith_one_eval_right (by norm_num : (0 : ℝ) ≤ 1)).continuous.continuousAt
      filter_upwards [ae_all_iff.mpr heach] with p hp
      exact continuousAt_pi.mpr hp
    have hconv_eval : Tendsto (fun k => (ν k).map evalS) atTop (𝓝 (R.map evalS)) := by
      apply BGW.Probability.tendsto_map_of_ae_continuousAt hRν
      · intro k
        exact hevalS_meas.aemeasurable
      · exact hcont_eval
    have hjoint := hjoint_eq s hs
    rwa [hjoint] at hconv_eval
  exact BGW.Probability.Feller.eq_pathLaw_of_tendsto_finiteDimensional_on_dense
    (by norm_num : (0 : ℝ) ≤ 1) ν R Q'p hRν S hSdense hStem' hScont hmarginals
/-- If the transition densities converge uniformly at every positive time, the bridges to `x` converge in
law for the Skorokhod topology. -/
theorem tendstoInDistribution_bridgeTo (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop) (x : ℝ)
    {Q : ℕ → Measure (D 1 ℝ)} [∀ n, IsProbabilityMeasure (Q n)] {Q' : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q'] (hQ : ∀ n, IsBridgeLawTo (X n) (P n) x (Q n))
    (hQ' : IsBridgeLawTo X' P' x Q') :
    TendstoInDistribution (fun _ f => f) atTop (fun f => f) Q Q' := by
  classical
  have hpos : ∀ n, 0 < transitionDensity (X n) (P n) 1 x := fun n =>
    transitionDensity_one_pos (hT n) (hX n) (hint n) x
  have hpos' : 0 < transitionDensity X' P' 1 x :=
    transitionDensity_one_pos hT' hX' hint' x
  have hpref : ∀ (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1),
      Tendsto (fun n => ((Q n).map (restrict ha1.le)).toProbabilityMeasure) atTop
        (𝓝 ((Q'.map (restrict ha1.le)).toProbabilityMeasure)) := fun a ha0 ha1 =>
    tendsto_map_restrict_bridge hT hX hint hT' hX' hint' hconv x hQ hQ' a ha0 ha1
  have htight_restrict : IsTightMeasureSet
      (Set.range fun n => (Q n).map (restrict (show (1 / 2 : ℝ) ≤ 1 by norm_num))) := by
    let ν : ℕ → ProbabilityMeasure (D (1 / 2 : ℝ) ℝ) := fun n =>
      ((Q n).map (restrict (show (1 / 2 : ℝ) ≤ 1 by norm_num))).toProbabilityMeasure
    have hνlim : Tendsto ν atTop
        (𝓝 ((Q'.map (restrict (show (1 / 2 : ℝ) ≤ 1 by norm_num))).toProbabilityMeasure)) :=
      hpref (1 / 2) (by norm_num) (by norm_num)
    have htight := isTightMeasureSet_range_of_tendsto_prob_D hνlim
    simpa only [ν, Measure.coe_toProbabilityMeasure] using htight
  have htight_shift : IsTightMeasureSet
      (Set.range fun n => (Q n).map
        (shiftIncrement (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (show (1 / 2 : ℝ) ≤ 1 by norm_num))) := by
    have hmap : (fun n => (Q n).map
        (shiftIncrement (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (show (1 / 2 : ℝ) ≤ 1 by norm_num))) =
        fun n => (Q n).map (restrict (show 1 - (1 / 2 : ℝ) ≤ 1 by norm_num)) := by
      funext n
      exact IsBridgeLawTo.map_shiftIncrement (hT n) (hX n) (hint n) (hQ n)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    rw [hmap]
    let ν : ℕ → ProbabilityMeasure (D (1 - 1 / 2 : ℝ) ℝ) := fun n =>
      ((Q n).map (restrict (show 1 - (1 / 2 : ℝ) ≤ 1 by norm_num))).toProbabilityMeasure
    have hνlim : Tendsto ν atTop
        (𝓝 ((Q'.map (restrict (show 1 - (1 / 2 : ℝ) ≤ 1 by norm_num))).toProbabilityMeasure)) :=
      hpref (1 - 1 / 2) (by norm_num) (by norm_num)
    have htight := isTightMeasureSet_range_of_tendsto_prob_D hνlim
    simpa only [ν, Measure.coe_toProbabilityMeasure] using htight
  have htight : IsTightMeasureSet (Set.range Q) :=
    isTightMeasureSet_range_of_restrict_shiftIncrement
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      Q htight_restrict htight_shift
  let Pseq : ℕ → ProbabilityMeasure (D 1 ℝ) := fun n => ⟨Q n, inferInstance⟩
  have htightP : IsTightMeasureSet
      {((μ : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) | μ ∈ Set.range Pseq} := by
    have hset : {((μ : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) | μ ∈ Set.range Pseq}
        = Set.range Q := by
      ext μ
      constructor
      · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨Pseq n, ⟨n, rfl⟩, rfl⟩
    rw [hset]
    exact htight
  have hKcompact : IsCompact (closure (Set.range Pseq)) :=
    isCompact_closure_of_isTightMeasureSet htightP
  have hconvP : Tendsto Pseq atTop (𝓝 (⟨Q', inferInstance⟩ : ProbabilityMeasure (D 1 ℝ))) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro φ hφ
    obtain ⟨R, hRmem, ψ, hψ, hR⟩ := hKcompact.tendsto_subseq
      (x := fun n => Pseq (φ n)) (fun n => subset_closure ⟨φ n, rfl⟩)
    let u : ℕ → ℕ := fun k => φ (ψ k)
    have hu : Tendsto u atTop atTop := hφ.comp hψ.tendsto_atTop
    let νu : ℕ → ProbabilityMeasure (D 1 ℝ) := fun k => Pseq (u k)
    have hνu : Tendsto νu atTop (𝓝 R) := by
      simpa only [νu, u, Function.comp_def] using hR
    have hνu' : ∀ k, (νu k : Measure (D 1 ℝ)) = Q (u k) := fun k => rfl
    have hR_eq : R = ⟨Q', inferInstance⟩ :=
      bridge_subseq_limit_eq x hQ hQ' hpref u hu νu hνu' R hνu
    refine ⟨ψ, ?_⟩
    have hRq := hR
    rw [hR_eq] at hRq
    simpa only [Function.comp_def] using hRq
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact measurable_id.aemeasurable
  · exact measurable_id.aemeasurable
  · simpa [Pseq, Measure.map_id] using hconvP

end LevyMaps
