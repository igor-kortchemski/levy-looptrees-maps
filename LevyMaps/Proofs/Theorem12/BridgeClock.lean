module

public import LevyMaps.Proofs.Theorem12.WordCutoff
public import LevyMaps.Statements.MapDefinitions
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import BGW.Skorokhod.Continuous
public import BGW.Skorokhod.Separable

/-!
# The coding bridge and the path of its word
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal

variable {N : ℕ → ℕ} {r : ℕ → ℝ} {ν : ∀ j, Measure (Fin (N j + 1) → ℕ)} [∀ j, IsProbabilityMeasure (arrangedLaw (ν j))]

private lemma wordWalk_succ_add (s : ℕ → ℕ) (i : ℕ) :
    wordWalk s (i + 1) = wordWalk s i + ((s i : ℤ) - 1) := by
  unfold wordWalk
  rw [Finset.sum_range_succ]

private lemma sum_fin_filter_lt_eq_sum_range_int {m k : ℕ} (hk : k ≤ m) (F : ℕ → ℤ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), F i) =
      ∑ j ∈ Finset.range k, F j := by
  classical
  calc
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), F i)
        = ∑ j ∈ Finset.range m,
            if hj : j < m then (if j < k then F j else 0) else 0 := by
          rw [Finset.sum_filter]
          rw [Finset.sum_fin_eq_sum_range (fun i : Fin m =>
            if (i : ℕ) < k then F i else 0)]
    _ = ∑ j ∈ Finset.range k, F j := by
          have hEq : (∑ j ∈ Finset.range k, F j) =
              ∑ j ∈ Finset.range k,
                if hj : j < m then (if j < k then F j else 0) else 0 := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjk : j < k := Finset.mem_range.mp hj
            have hjm : j < m := lt_of_lt_of_le hjk hk
            simp [hjm, hjk]
          rw [hEq]
          symm
          apply Finset.sum_subset (Finset.range_subset_range.mpr hk)
          intro j hjrange hjnot
          have hjm : j < m := Finset.mem_range.mp hjrange
          have hjk : ¬ j < k := by
            intro h
            exact hjnot (Finset.mem_range.mpr h)
          simp [hjm, hjk]

private lemma bridgePath_arrangedWord_apply {n : ℕ} (r : ℝ)
    (ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) (t : Set.Icc (0 : ℝ) 1) :
    bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1) t =
      (wordWalk (arrangedWord ω.1 ω.2) ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r := by
  let k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hk : k ≤ n := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hle : (n : ℝ) * (t : ℝ) ≤ n := by
      calc
        (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left t.2.2 hn0
        _ = n := mul_one _
    have hfloor := Nat.floor_mono hle
    simpa [k] using hfloor
  have hInt :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < k),
        ((arrangedWord ω.1 ω.2 i : ℤ) - 1)) =
        wordWalk (arrangedWord ω.1 ω.2) k := by
    rw [wordWalk]
    exact sum_fin_filter_lt_eq_sum_range_int (m := n + 1) (Nat.le_succ_of_le hk) (fun j =>
      ((arrangedWord ω.1 ω.2 j : ℤ) - 1))
  change ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < k),
      ((arrangedWord ω.1 ω.2 i : ℤ) - 1) : ℤ) : ℝ) / r =
    (wordWalk (arrangedWord ω.1 ω.2) k : ℝ) / r
  rw [hInt]

private lemma wordWalk_arrangedWord {m : ℕ} (x : Fin m → ℕ) (p : Equiv.Perm (Fin m)) :
    wordWalk (arrangedWord x p) m =
      (∑ i : Fin m, (x i : ℤ)) - (m : ℤ) := by
  unfold wordWalk
  have hrange :
      (∑ j ∈ Finset.range m, ((arrangedWord x p j : ℤ) - 1)) =
        ∑ i : Fin m, ((x (p i) : ℤ) - 1) := by
    symm
    rw [Finset.sum_fin_eq_sum_range (fun i : Fin m => ((x (p i) : ℤ) - 1))]
    apply Finset.sum_congr rfl
    intro j hj
    have hjm := Finset.mem_range.mp hj
    simp [arrangedWord, hjm]
  rw [hrange, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp p (fun i : Fin m => (x i : ℤ))]
  simp

/-- Convergence in distribution to a constant gives convergence in probability to that constant,
stated directly as convergence of tail measures. -/
private lemma tendsto_measure_dist_ge_of_tendstoInDistribution_const
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {l : Filter ι} {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {c : ℝ}
    (h : TendstoInDistribution X l Z μ Q)
    (hZ : ∀ᵐ ω ∂Q, Z ω = c) :
    ∀ ε > 0, Tendsto (fun i => μ i {ω | ε ≤ dist (X i ω) c}) l (𝓝 0) := by
  intro ε hε
  let F : Set ℝ := {x | ε ≤ dist x c}
  have hFclosed : IsClosed F := by
    have hEq : F = (Metric.ball c ε)ᶜ := by
      ext x
      simp [F, Metric.mem_ball, not_lt]
    rw [hEq]
    exact isClosed_compl_iff.mpr Metric.isOpen_ball
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (L := l) h.tendsto hFclosed
  have hmap : ∀ i,
      ((⟨(μ i).map (X i), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) F =
        μ i {ω | ε ≤ dist (X i ω) c} := by
    intro i
    change (μ i).map (X i) F = _
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) hFclosed.measurableSet]
    rfl
  have hQF : ((⟨Q.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) F = 0 := by
    change Q.map Z F = 0
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hFclosed.measurableSet]
    apply measure_mono_null ?_ (ae_iff.mp hZ)
    intro ω hω
    simp only [Set.mem_preimage, F, Set.mem_ofPred_eq, Real.dist_eq] at hω
    intro hZc
    rw [hZc, sub_self, abs_zero] at hω
    exact (not_le_of_gt hε) hω
  have hlimsup' :
      l.limsup (fun i => μ i {ω | ε ≤ dist (X i ω) c}) ≤ 0 := by
    change l.limsup (fun i =>
        ((⟨(μ i).map (X i), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) F) ≤
      ((⟨Q.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) F at hlimsup
    simpa only [hmap, hQF] using hlimsup
  exact tendsto_of_le_liminf_of_limsup_le
    (bot_le : (0 : ℝ≥0∞) ≤ l.liminf (fun i => μ i {ω | ε ≤ dist (X i ω) c})) hlimsup'

/-- A metric version of Slutsky's theorem for sequences on varying probability spaces. -/
private lemma tendstoInDistribution_of_tendsto_measure_dist
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} [l.IsCountablyGenerated]
    {X Y : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z μ Q)
    (hdist : ∀ ε > 0, Tendsto (fun i => μ i {ω | ε ≤ dist (Y i ω) (X i ω)}) l (𝓝 0))
    (hY : ∀ i, AEMeasurable (Y i) (μ i)) :
    TendstoInDistribution Y l Z μ Q := by
  have hZ : AEMeasurable Z Q := hXZ.aemeasurable_limit
  have hX : ∀ i, AEMeasurable (X i) (μ i) := hXZ.forall_aemeasurable
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  let x₀ : E := hE.some
  have hIntProb : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ] (a : ℝ),
      ∫ _ : E, a ∂ρ = a := by
    intro ρ _ a
    rw [integral_const]
    simp [Measure.real]
  refine ⟨hY, hZ, ?_⟩
  have hF_tendsto : ∀ (F : E → ℝ),
      (∃ C : ℝ, ∀ x y, dist (F x) (F y) ≤ C) →
      (∃ L : ℝ≥0, LipschitzWith L F) →
      Tendsto (fun i => ∫ x, F x ∂(μ i).map (Y i)) l
        (𝓝 (∫ x, F x ∂Q.map Z)) := by
    intro F hF_bounded hF_lip
    obtain ⟨C, hFC⟩ := hF_bounded
    obtain ⟨L, hFL⟩ := hF_lip
    let M : ℝ := max C 0
    have hM : 0 ≤ M := le_max_right _ _
    have hFb : ∀ x y, dist (F x) (F y) ≤ M := fun x y =>
      (hFC x y).trans (le_max_left _ _)
    have hF_cont : Continuous F := hFL.continuous
    obtain rfl | hL := eq_zero_or_pos L
    · have hconst : ∀ x, F x = F x₀ := by
        intro x
        have hle := hFL.dist_le_mul x x₀
        have hzero : dist (F x) (F x₀) = 0 := by
          apply le_antisymm _ dist_nonneg
          simpa using hle
        exact eq_of_dist_eq_zero hzero
      have hIY : ∀ i, ∫ x, F x ∂(μ i).map (Y i) = F x₀ := by
        intro i
        rw [show F = fun _ => F x₀ from funext hconst]
        exact hIntProb _ _
      have hIZ : ∫ x, F x ∂Q.map Z = F x₀ := by
        rw [show F = fun _ => F x₀ from funext hconst]
        exact hIntProb _ _
      simp_rw [hIY, hIZ]
      exact tendsto_const_nhds
    · let IY : ι → ℝ := fun i => ∫ x, F x ∂(μ i).map (Y i)
      let IX : ι → ℝ := fun i => ∫ x, F x ∂(μ i).map (X i)
      let IZ : ℝ := ∫ x, F x ∂Q.map Z
      have hIX_tendsto : Tendsto IX l (𝓝 IZ) := by
        have hx := (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := E)).mp hXZ.tendsto
        simpa [IX, IZ] using hx F ⟨C, hFC⟩ ⟨L, hFL⟩
      have hIY_tendsto : Tendsto IY l (𝓝 IZ) := by
        simp_rw [Metric.tendsto_nhds, Real.dist_eq]
        suffices ∀ ε > 0, ∀ᶠ i in l, |IY i - IZ| < (L : ℝ) * ε by
          intro ε hε
          have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
          convert! this (ε / (L : ℝ)) (by positivity)
          field_simp
        intro ε hε
        let δ : ℝ := ε / 2
        have hδ : 0 < δ := by dsimp [δ]; positivity
        have hDistReal : Tendsto
            (fun i => (μ i).real {ω | δ ≤ dist (Y i ω) (X i ω)}) l (𝓝 0) := by
          simpa only [Measure.real] using
            (ENNReal.tendsto_toReal_zero_iff
              (fun i => measure_ne_top (μ i) _)).mpr (hdist δ hδ)
        have hIXdiff : Tendsto (fun i => |IX i - IZ|) l (𝓝 0) := by
          simpa using (hIX_tendsto.sub_const IZ).abs
        have hRHS : Tendsto
            (fun i => (L : ℝ) * δ +
              M * (μ i).real {ω | δ ≤ dist (Y i ω) (X i ω)} + |IX i - IZ|)
            l (𝓝 ((L : ℝ) * δ)) := by
          have h := ((tendsto_const_nhds (x := (L : ℝ) * δ)).add
            (hDistReal.const_mul M)).add hIXdiff
          simpa using h
        have hlimlt : (L : ℝ) * δ < (L : ℝ) * ε := by
          have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
          have hδε : δ < ε := by dsimp [δ]; linarith
          exact mul_lt_mul_of_pos_left hδε hLpos
        have hlev := hRHS.eventually_lt_const hlimlt
        have hle (i) : |IY i - IZ| ≤
            (L : ℝ) * δ + M * (μ i).real {ω | δ ≤ dist (Y i ω) (X i ω)} +
              |IX i - IZ| := by
          have hstep : |IY i - IX i| ≤
              (L : ℝ) * δ + M * (μ i).real {ω | δ ≤ dist (Y i ω) (X i ω)} := by
            dsimp only [IY, IX]
            rw [integral_map (hY i) hF_cont.measurable.aestronglyMeasurable,
              integral_map (hX i) hF_cont.measurable.aestronglyMeasurable]
            let A : Set (Ω i) := {ω | δ ≤ dist (Y i ω) (X i ω)}
            have hIntY : Integrable (fun ω => F (Y i ω)) (μ i) := by
              refine Integrable.of_bound
                (hF_cont.measurable.comp_aemeasurable (hY i)).aestronglyMeasurable
                (‖F x₀‖ + M) (ae_of_all _ fun ω => ?_)
              have hb : |F (Y i ω) - F x₀| ≤ M := by
                simpa [Real.dist_eq] using hFb (Y i ω) x₀
              have htri := abs_add_le (F (Y i ω) - F x₀) (F x₀)
              have heq : (F (Y i ω) - F x₀) + F x₀ = F (Y i ω) := by ring
              rw [heq] at htri
              calc
                ‖F (Y i ω)‖ = |F (Y i ω)| := Real.norm_eq_abs _
                _ ≤ |F (Y i ω) - F x₀| + |F x₀| := htri
                _ ≤ M + |F x₀| := add_le_add hb le_rfl
                _ = ‖F x₀‖ + M := by rw [Real.norm_eq_abs]; ring
            have hIntX : Integrable (fun ω => F (X i ω)) (μ i) := by
              refine Integrable.of_bound
                (hF_cont.measurable.comp_aemeasurable (hX i)).aestronglyMeasurable
                (‖F x₀‖ + M) (ae_of_all _ fun ω => ?_)
              have hb : |F (X i ω) - F x₀| ≤ M := by
                simpa [Real.dist_eq] using hFb (X i ω) x₀
              have htri := abs_add_le (F (X i ω) - F x₀) (F x₀)
              have heq : (F (X i ω) - F x₀) + F x₀ = F (X i ω) := by ring
              rw [heq] at htri
              calc
                ‖F (X i ω)‖ = |F (X i ω)| := Real.norm_eq_abs _
                _ ≤ |F (X i ω) - F x₀| + |F x₀| := htri
                _ ≤ M + |F x₀| := add_le_add hb le_rfl
                _ = ‖F x₀‖ + M := by rw [Real.norm_eq_abs]; ring
            have hIntDiff : Integrable (fun ω => F (Y i ω) - F (X i ω)) (μ i) :=
              hIntY.sub hIntX
            have hdist_ae : AEMeasurable (fun ω => dist (Y i ω) (X i ω)) (μ i) :=
              (hY i).dist (hX i)
            have hA_null : NullMeasurableSet A (μ i) :=
              hdist_ae.nullMeasurableSet_preimage
                (measurableSet_le measurable_const measurable_id)
            have hpt : ∀ ω, ‖F (Y i ω) - F (X i ω)‖ ≤
                (L : ℝ) * δ + A.indicator (fun _ => M) ω := by
              intro ω
              by_cases hω : ω ∈ A
              · rw [Set.indicator_of_mem hω]
                have hnorm : ‖F (Y i ω) - F (X i ω)‖ =
                    dist (F (Y i ω)) (F (X i ω)) := by
                  rw [Real.norm_eq_abs, Real.dist_eq]
                rw [hnorm]
                have hnonneg : 0 ≤ (L : ℝ) * δ :=
                  mul_nonneg (by exact_mod_cast hL.le) hδ.le
                have hb := hFb (Y i ω) (X i ω)
                linarith
              · rw [Set.indicator_of_notMem hω, add_zero]
                have hlt : dist (Y i ω) (X i ω) < δ := lt_of_not_ge hω
                have hnorm : ‖F (Y i ω) - F (X i ω)‖ =
                    dist (F (Y i ω)) (F (X i ω)) := by
                  rw [Real.norm_eq_abs, Real.dist_eq]
                rw [hnorm]
                calc
                  dist (F (Y i ω)) (F (X i ω))
                      ≤ (L : ℝ) * dist (Y i ω) (X i ω) := hFL.dist_le_mul _ _
                  _ ≤ (L : ℝ) * δ :=
                        mul_le_mul_of_nonneg_left hlt.le (by exact_mod_cast hL.le)
            have hRHSInt : Integrable (fun ω =>
                (L : ℝ) * δ + A.indicator (fun _ => M) ω) (μ i) :=
              (integrable_const _).add ((integrable_const M).indicator₀ hA_null)
            have hrealuniv : (μ i).real Set.univ = 1 := by simp [Measure.real]
            calc
              |∫ ω, F (Y i ω) ∂μ i - ∫ ω, F (X i ω) ∂μ i|
                  = ‖∫ ω, (F (Y i ω) - F (X i ω)) ∂μ i‖ := by
                    rw [Real.norm_eq_abs, ← integral_sub hIntY hIntX]
              _ ≤ ∫ ω, ‖F (Y i ω) - F (X i ω)‖ ∂μ i :=
                    norm_integral_le_integral_norm _
              _ ≤ ∫ ω, ((L : ℝ) * δ + A.indicator (fun _ => M) ω) ∂μ i :=
                    integral_mono hIntDiff.norm hRHSInt hpt
              _ = (L : ℝ) * δ + M * (μ i).real A := by
                    rw [integral_add (integrable_const _)
                          ((integrable_const M).indicator₀ hA_null),
                      integral_const, integral_indicator₀ hA_null, setIntegral_const]
                    simp only [smul_eq_mul, hrealuniv, one_mul]
                    ring
          exact (abs_sub_le (IY i) (IX i) (IZ)).trans (add_le_add hstep le_rfl)
        filter_upwards [hlev] with i hi
        exact (hle i).trans_lt hi
      exact hIY_tendsto
  apply (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := E)).mpr
  intro F hb hl
  exact hF_tendsto F hb hl

private noncomputable def bridgeClockReal (n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ ((n : ℝ) - 1) / (n : ℝ) then
    (n : ℝ) / ((n : ℝ) + 1) * t
  else
    (2 * (n : ℝ) * t - ((n : ℝ) - 1)) / ((n : ℝ) + 1)

private lemma bridgeClockReal_mem_Icc {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bridgeClockReal n t ∧ bridgeClockReal n t ≤ 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold bridgeClockReal
  by_cases h : t ≤ ((n : ℝ) - 1) / (n : ℝ)
  · rw [ite_eq_left h]
    constructor
    · positivity
    · have hcoef : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hden]
        linarith
      calc
        (n : ℝ) / ((n : ℝ) + 1) * t
            ≤ (n : ℝ) / ((n : ℝ) + 1) * 1 :=
              mul_le_mul_of_nonneg_left ht1 (by positivity)
        _ ≤ 1 := by simpa using hcoef
  · rw [ite_eq_right h]
    have hgt : ((n : ℝ) - 1) / (n : ℝ) < t := lt_of_not_ge h
    constructor
    · apply div_nonneg _ hden.le
      have hmul := mul_lt_mul_of_pos_left hgt hnR
      have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
        field_simp [hnR.ne']
      rw [hc] at hmul
      have hnonneg : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      nlinarith
    · rw [div_le_one hden]
      have hnum : 2 * (n : ℝ) * t - ((n : ℝ) - 1) ≤ (n : ℝ) + 1 := by
        have hmul := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 2 * (n : ℝ))
        nlinarith
      exact hnum

private lemma bridgeClockReal_strictMono {n : ℕ} (hn : 0 < n) :
    StrictMono (bridgeClockReal n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  intro s t hst
  unfold bridgeClockReal
  by_cases hs : s ≤ ((n : ℝ) - 1) / (n : ℝ)
  · by_cases ht : t ≤ ((n : ℝ) - 1) / (n : ℝ)
    · rw [ite_eq_left hs, ite_eq_left ht]
      exact mul_lt_mul_of_pos_left hst (by positivity)
    · rw [ite_eq_left hs, ite_eq_right ht]
      have hs_le : (n : ℝ) / ((n : ℝ) + 1) * s ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
        calc
          (n : ℝ) / ((n : ℝ) + 1) * s
              ≤ (n : ℝ) / ((n : ℝ) + 1) * (((n : ℝ) - 1) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hs (by positivity)
          _ = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
                field_simp [hnR.ne']
      have ht_gt : ((n : ℝ) - 1) / ((n : ℝ) + 1) <
          (2 * (n : ℝ) * t - ((n : ℝ) - 1)) / ((n : ℝ) + 1) := by
        apply div_lt_div_of_pos_right _ hden
        have htgt : ((n : ℝ) - 1) / (n : ℝ) < t := lt_of_not_ge ht
        have hmul := mul_lt_mul_of_pos_left htgt hnR
        have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
          field_simp [hnR.ne']
        rw [hc] at hmul
        nlinarith
      exact lt_of_le_of_lt hs_le ht_gt
  · have ht : ¬ t ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      intro htt
      exact hs (le_trans hst.le htt)
    rw [ite_eq_right hs, ite_eq_right ht]
    apply div_lt_div_of_pos_right _ hden
    have := mul_lt_mul_of_pos_left hst (by positivity : 0 < 2 * (n : ℝ))
    nlinarith

private lemma bridgeClockReal_surj {n : ℕ} (hn : 0 < n) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, bridgeClockReal n t = y := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  intro y hy
  by_cases hyc : y ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1)
  · refine ⟨((n : ℝ) + 1) / (n : ℝ) * y, ?_, ?_⟩
    · constructor
      · exact mul_nonneg (by positivity) hy.1
      · have ht_le : ((n : ℝ) + 1) / (n : ℝ) * y ≤ ((n : ℝ) - 1) / (n : ℝ) := by
          calc
            ((n : ℝ) + 1) / (n : ℝ) * y
                ≤ ((n : ℝ) + 1) / (n : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left hyc (by positivity)
            _ = ((n : ℝ) - 1) / (n : ℝ) := by
                  field_simp [hnR.ne']
        have hle1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hnR]
          linarith
        exact ht_le.trans hle1
    · unfold bridgeClockReal
      have ht_le : ((n : ℝ) + 1) / (n : ℝ) * y ≤ ((n : ℝ) - 1) / (n : ℝ) := by
        calc
          ((n : ℝ) + 1) / (n : ℝ) * y
              ≤ ((n : ℝ) + 1) / (n : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left hyc (by positivity)
          _ = ((n : ℝ) - 1) / (n : ℝ) := by
                field_simp [hnR.ne']
      rw [ite_eq_left ht_le]
      field_simp [hnR.ne']
  · have hyc' : ((n : ℝ) - 1) / ((n : ℝ) + 1) < y := lt_of_not_ge hyc
    let t : ℝ := (((n : ℝ) + 1) * y + ((n : ℝ) - 1)) / (2 * (n : ℝ))
    have hnum_nonneg : 0 ≤ ((n : ℝ) + 1) * y + ((n : ℝ) - 1) := by
      have hnm1 : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact add_nonneg (mul_nonneg (by positivity) hy.1) hnm1
    have ht0 : 0 ≤ t := div_nonneg hnum_nonneg (by positivity)
    have ht1 : t ≤ 1 := by
      rw [div_le_one (by positivity : 0 < 2 * (n : ℝ))]
      have hy1 := mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ (n : ℝ) + 1)
      nlinarith
    have ht_gt_thr : ((n : ℝ) - 1) / (n : ℝ) < t := by
      have hnum : 0 < ((n : ℝ) + 1) * y - ((n : ℝ) - 1) := by
        have hmul := mul_lt_mul_of_pos_left hyc' hden
        have hc : ((n : ℝ) + 1) * (((n : ℝ) - 1) / ((n : ℝ) + 1)) = (n : ℝ) - 1 := by
          field_simp [hden.ne']
        rw [hc] at hmul
        linarith
      have hdiff : t - ((n : ℝ) - 1) / (n : ℝ) =
          (((n : ℝ) + 1) * y - ((n : ℝ) - 1)) / (2 * (n : ℝ)) := by
        dsimp [t]
        field_simp [hnR.ne']
        ring
      have hpos : 0 < (((n : ℝ) + 1) * y - ((n : ℝ) - 1)) / (2 * (n : ℝ)) :=
        div_pos hnum (by positivity)
      linarith
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    unfold bridgeClockReal
    rw [ite_eq_right (not_le.mpr ht_gt_thr)]
    dsimp [t]
    field_simp [hnR.ne', hden.ne']
    ring

private noncomputable def bridgeClock (n : ℕ) (hn : 0 < n) : TimeChange 1 :=
  let φ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨bridgeClockReal n (t : ℝ),
      bridgeClockReal_mem_Icc hn t.2.1 t.2.2⟩
  StrictMono.orderIsoOfSurjective φ
    (fun s t hst => bridgeClockReal_strictMono hn hst)
    (by
      intro y
      obtain ⟨t, ht, hval⟩ := bridgeClockReal_surj hn (y : ℝ) y.2
      exact ⟨⟨t, ht⟩, Subtype.ext hval⟩)

private lemma bridgeClock_apply_of_le {n : ℕ} (hn : 0 < n) {t : Set.Icc (0 : ℝ) 1}
    (h : (t : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ)) :
    ((bridgeClock n hn t : Set.Icc (0 : ℝ) 1) : ℝ) =
      (n : ℝ) / ((n : ℝ) + 1) * (t : ℝ) := by
  change bridgeClockReal n (t : ℝ) = _
  unfold bridgeClockReal
  rw [ite_eq_left h]

private lemma bridgeClock_apply_of_gt {n : ℕ} (hn : 0 < n) {t : Set.Icc (0 : ℝ) 1}
    (h : ((n : ℝ) - 1) / (n : ℝ) < (t : ℝ)) :
    ((bridgeClock n hn t : Set.Icc (0 : ℝ) 1) : ℝ) =
      (2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1)) / ((n : ℝ) + 1) := by
  change bridgeClockReal n (t : ℝ) = _
  unfold bridgeClockReal
  rw [ite_eq_right (not_le.mpr h)]

private lemma bridgeClock_abs_sub_le {n : ℕ} (hn : 0 < n) (t : Set.Icc (0 : ℝ) 1) :
    |(((bridgeClock n hn t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ))| ≤
      2 / ((n : ℝ) + 1) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases h : (t : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ)
  · rw [bridgeClock_apply_of_le hn h]
    have hval : (n : ℝ) / ((n : ℝ) + 1) * (t : ℝ) - (t : ℝ) =
        -((t : ℝ) / ((n : ℝ) + 1)) := by
      field_simp [hden.ne']
      ring
    rw [hval, abs_neg, abs_of_nonneg (div_nonneg t.2.1 hden.le)]
    have hle : (t : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right t.2.2 hden.le
    have hle2 : 1 / ((n : ℝ) + 1) ≤ 2 / ((n : ℝ) + 1) := by
      gcongr
      norm_num
    linarith
  · have hgt : ((n : ℝ) - 1) / (n : ℝ) < (t : ℝ) := lt_of_not_ge h
    rw [bridgeClock_apply_of_gt hn hgt]
    have hval : (2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1)) / ((n : ℝ) + 1) - (t : ℝ) =
        -((((n : ℝ) - 1) * (1 - (t : ℝ))) / ((n : ℝ) + 1)) := by
      field_simp [hden.ne']
      ring
    rw [hval, abs_neg]
    have hnum_nonneg : 0 ≤ ((n : ℝ) - 1) * (1 - (t : ℝ)) := by
      have hnm1 : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact mul_nonneg hnm1 (by linarith [t.2.2])
    rw [abs_of_nonneg (div_nonneg hnum_nonneg hden.le)]
    apply div_le_div_of_nonneg_right _ hden.le
    have h1t : 1 - (t : ℝ) ≤ 1 / (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hgt hnR
      have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
        field_simp [hnR.ne']
      rw [hc] at hmul
      have hle : 1 - 1 / (n : ℝ) ≤ (t : ℝ) := by
        have hthr : ((n : ℝ) - 1) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
          field_simp [hnR.ne']
        exact (hthr ▸ hgt).le
      linarith
    have hprod : ((n : ℝ) - 1) * (1 - (t : ℝ)) ≤ 1 := by
      calc
        ((n : ℝ) - 1) * (1 - (t : ℝ)) ≤ (n : ℝ) * (1 - (t : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [t.2.2])
        _ ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left h1t hnR.le
        _ = 1 := by field_simp [hnR.ne']
    linarith

private lemma abs_wordWalk_sub_adjacent {n : ℕ} (hn : 0 < n) (s : ℕ → ℕ)
    {i j : ℕ} (hi1 : n - 1 ≤ i) (hi2 : i ≤ n)
    (hj1 : n - 1 ≤ j) (hj2 : j ≤ n + 1) :
    |(wordWalk s i : ℝ) - (wordWalk s j : ℝ)| ≤
      |(((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)| + |(((s n : ℤ) - 1 : ℤ) : ℝ)| := by
  have hWn : wordWalk s n = wordWalk s (n - 1) + ((s (n - 1) : ℤ) - 1) := by
    have h := wordWalk_succ_add s (n - 1)
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    simpa [hn1] using h
  have hWn1 : wordWalk s (n + 1) = wordWalk s n + ((s n : ℤ) - 1) :=
    wordWalk_succ_add s n
  let A : ℝ := (((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)
  let B : ℝ := (((s n : ℤ) - 1 : ℤ) : ℝ)
  have hcastWn : (wordWalk s n : ℝ) = (wordWalk s (n - 1) : ℝ) + A := by
    rw [hWn]
    push_cast
    simp [A]
  have hcastWn1 : (wordWalk s (n + 1) : ℝ) = (wordWalk s n : ℝ) + B := by
    rw [hWn1]
    push_cast
    simp [B]
  have hcastWn1' : (wordWalk s (n + 1) : ℝ) =
      (wordWalk s (n - 1) : ℝ) + A + B := by
    rw [hcastWn1, hcastWn]
  have hA : |A| ≤ |A| + |B| := le_add_of_nonneg_right (abs_nonneg B)
  have hB : |B| ≤ |A| + |B| := le_add_of_nonneg_left (abs_nonneg A)
  have hAB : |A + B| ≤ |A| + |B| := abs_add_le A B
  have hi_cases : i = n - 1 ∨ i = n := by omega
  have hj_cases : j = n - 1 ∨ j = n ∨ j = n + 1 := by omega
  rcases hi_cases with hi | hi <;> rcases hj_cases with hj | hj | hj
  · rw [hi, hj, sub_self, abs_zero]
    positivity
  · rw [hi, hj, hcastWn]
    rw [show (wordWalk s (n - 1) : ℝ) - ((wordWalk s (n - 1) : ℝ) + A) = -A by ring]
    rw [abs_neg]
    exact hA
  · rw [hi, hj, hcastWn1']
    rw [show (wordWalk s (n - 1) : ℝ) - ((wordWalk s (n - 1) : ℝ) + A + B) = -(A + B) by ring]
    rw [abs_neg]
    exact hAB
  · rw [hi, hj, hcastWn]
    rw [show (wordWalk s (n - 1) : ℝ) + A - (wordWalk s (n - 1) : ℝ) = A by ring]
    exact hA
  · rw [hi, hj, hcastWn]
    rw [show (wordWalk s (n - 1) : ℝ) + A - ((wordWalk s (n - 1) : ℝ) + A) = 0 by ring,
      abs_zero]
    positivity
  · rw [hi, hj, hcastWn1, hcastWn]
    rw [show (wordWalk s (n - 1) : ℝ) + A - ((wordWalk s (n - 1) : ℝ) + A + B) = -B by ring]
    rw [abs_neg]
    exact hB

private lemma dist_bridgePath_arrangedPath_le {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) :
    dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1))
      (arrangedPath r ω) ≤
      2 / ((n : ℝ) + 1) +
        (|(((arrangedWord ω.1 ω.2 (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
          |(((arrangedWord ω.1 ω.2 n : ℤ) - 1 : ℤ) : ℝ)|) / r := by
  let s : ℕ → ℕ := arrangedWord ω.1 ω.2
  let σ : TimeChange 1 := bridgeClock n hn
  have hdisp : (⨆ t : Set.Icc (0 : ℝ) 1,
      |((σ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|) ≤ 2 / ((n : ℝ) + 1) :=
    ciSup_le fun t => bridgeClock_abs_sub_le hn t
  have hpath : (⨆ t : Set.Icc (0 : ℝ) 1,
      dist (bridgePath n r (fun i : Fin (n + 1) => (s i : ℤ) - 1) t)
        (arrangedPath r ω (σ t))) ≤
      (|(((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
        |(((s n : ℤ) - 1 : ℤ) : ℝ)|) / r := by
    refine ciSup_le fun t => ?_
    let k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
    let k' : ℕ := ⌊((n + 1 : ℕ) : ℝ) * ((σ t : Set.Icc (0 : ℝ) 1) : ℝ)⌋₊
    have hBP : bridgePath n r (fun i : Fin (n + 1) => (s i : ℤ) - 1) t =
        (wordWalk s k : ℝ) / r := by
      have hb := bridgePath_arrangedWord_apply r ω t
      change bridgePath n r (fun i : Fin (n + 1) => (s i : ℤ) - 1) t = _
      simpa [s, k] using hb
    have hAP : arrangedPath r ω (σ t) = (wordWalk s k' : ℝ) / r := by
      change (wordWalk s ⌊((n + 1 : ℕ) : ℝ) * ((σ t : Set.Icc (0 : ℝ) 1) : ℝ)⌋₊ : ℝ) / r = _
      rfl
    have hdist_eq : dist ((wordWalk s k : ℝ) / r) ((wordWalk s k' : ℝ) / r) =
        |(wordWalk s k : ℝ) - (wordWalk s k' : ℝ)| / r := by
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hr]
    rw [hBP, hAP, hdist_eq]
    by_cases hle : (t : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ)
    · have hmul : ((n + 1 : ℕ) : ℝ) * ((σ t : Set.Icc (0 : ℝ) 1) : ℝ) =
          (n : ℝ) * (t : ℝ) := by
        rw [bridgeClock_apply_of_le hn hle]
        push_cast
        field_simp
      have hk'eq : k' = k := by
        dsimp [k', k]
        rw [hmul]
      rw [hk'eq, sub_self, abs_zero, zero_div]
      positivity
    · have hgt : ((n : ℝ) - 1) / (n : ℝ) < (t : ℝ) := lt_of_not_ge hle
      have hmul : ((n + 1 : ℕ) : ℝ) * ((σ t : Set.Icc (0 : ℝ) 1) : ℝ) =
          2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) := by
        rw [bridgeClock_apply_of_gt hn hgt]
        have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        push_cast
        field_simp [hden.ne']
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hk1 : n - 1 ≤ k := by
        rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n) t.2.1)]
        have hm := mul_lt_mul_of_pos_left hgt hnR
        have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
          field_simp [hnR.ne']
        rw [hc] at hm
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn]
          norm_num
        rw [hcast]
        exact hm.le
      have hk2 : k ≤ n := by
        have hle1 : (n : ℝ) * (t : ℝ) ≤ n := by
          calc
            (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n)
            _ = n := mul_one _
        have := Nat.floor_mono hle1
        simpa [k] using this
      have hk'1 : n - 1 ≤ k' := by
        have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have hm := mul_lt_mul_of_pos_left hgt hnR
        have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
          field_simp [hnR.ne']
        rw [hc] at hm
        have hu_gt : (n : ℝ) - 1 < 2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) := by
          nlinarith
        dsimp [k']
        rw [hmul, Nat.le_floor_iff (le_trans hn1 hu_gt.le)]
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn]
          norm_num
        rw [hcast]
        exact hu_gt.le
      have hk'2 : k' ≤ n + 1 := by
        have ht1' : 2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) ≤ ((n + 1 : ℕ) : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left t.2.2 (by positivity : 0 ≤ 2 * (n : ℝ))
          push_cast
          nlinarith
        have hu_le : 2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) ≤ ((n + 1 : ℕ) : ℝ) := ht1'
        have hfloor := Nat.floor_mono hu_le
        dsimp [k']
        rw [hmul]
        have hnat : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
          have hfloor_eq : ⌊(n : ℝ) + ((1 : ℕ) : ℝ)⌋₊ = ⌊(n : ℝ)⌋₊ + 1 :=
            Nat.floor_add_natCast (by positivity : (0 : ℝ) ≤ (n : ℝ)) 1
          simpa using hfloor_eq
        simpa [hnat] using hfloor
      have hnum := abs_wordWalk_sub_adjacent hn s hk1 hk2 hk'1 hk'2
      exact div_le_div_of_nonneg_right hnum hr.le
  have hA_nonneg : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
  have hB_nonneg : 0 ≤
      (|(((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
        |(((s n : ℤ) - 1 : ℤ) : ℝ)|) / r := by positivity
  have hdist : dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1))
      (arrangedPath r ω) ≤
      max (⨆ t : Set.Icc (0 : ℝ) 1, |((σ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|)
        (⨆ t : Set.Icc (0 : ℝ) 1,
          dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1) t)
            (arrangedPath r ω (σ t))) := by
    rw [dist_eq_j1Dist]
    exact j1Dist_le_timeChange_cost zero_le_one _ _ σ
  calc
    dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1))
        (arrangedPath r ω)
        ≤ max (⨆ t : Set.Icc (0 : ℝ) 1, |((σ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|)
            (⨆ t : Set.Icc (0 : ℝ) 1,
              dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1) t)
                (arrangedPath r ω (σ t))) := hdist
    _ ≤ 2 / ((n : ℝ) + 1) +
          (|(((arrangedWord ω.1 ω.2 (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
            |(((arrangedWord ω.1 ω.2 n : ℤ) - 1 : ℤ) : ℝ)|) / r := by
          apply max_le
          · exact hdisp.trans (le_add_of_nonneg_right hB_nonneg)
          · have hpath' : (⨆ t : Set.Icc (0 : ℝ) 1,
                dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1) t)
                  (arrangedPath r ω (σ t))) ≤
                (|(((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
                  |(((s n : ℤ) - 1 : ℤ) : ℝ)|) / r := hpath
            exact hpath'.trans (le_add_of_nonneg_left hA_nonneg)

private lemma map_uniformOn_perm_mul {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    ((uniformOn (Set.univ : Set (Equiv.Perm (Fin m)))).map (fun p => p * τ)) =
      (uniformOn (Set.univ : Set (Equiv.Perm (Fin m)))) := by
  classical
  apply Measure.ext_of_singleton
  intro q
  have hmeas : Measurable (fun p : Equiv.Perm (Fin m) => p * τ) := Measurable.of_discrete
  rw [Measure.map_apply hmeas (measurableSet_singleton q)]
  have hpre : (fun p : Equiv.Perm (Fin m) => p * τ) ⁻¹' {q} = {q * τ⁻¹} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hp
      calc
        p = p * τ * τ⁻¹ := by simp
        _ = q * τ⁻¹ := by rw [hp]
    · intro hp
      subst p
      simp
  rw [hpre, uniformOn_univ, uniformOn_univ]
  simp

private lemma arrangedWord_mul_swap_prev {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℕ) (p : Equiv.Perm (Fin (n + 1))) :
    arrangedWord x (p * Equiv.swap (⟨n - 1, by omega⟩ : Fin (n + 1))
        ⟨n, Nat.lt_succ_self n⟩) (n - 1) = arrangedWord x p n := by
  have hprev : n - 1 < n + 1 := by omega
  have hlast : n < n + 1 := Nat.lt_succ_self n
  simp only [arrangedWord, dite_eq_left hprev, dite_eq_left hlast]
  congr 1
  simp only [Equiv.Perm.mul_apply]
  congr 1
  exact Equiv.swap_apply_left _ _

private lemma measure_arrangedStep_prev_eq_last {n : ℕ}
    (ν : Measure (Fin (n + 1) → ℕ)) (r : ℝ) {ε : ℝ} :
    arrangedLaw ν {ω | ε ≤
        |(((arrangedWord ω.1 ω.2 (n - 1) : ℤ) - 1 : ℤ) : ℝ) / r|} =
    arrangedLaw ν {ω | ε ≤
        |(((arrangedWord ω.1 ω.2 n : ℤ) - 1 : ℤ) : ℝ) / r|} := by
  by_cases hn0 : n = 0
  · subst n
    simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let prev : Fin (n + 1) := ⟨n - 1, by omega⟩
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap prev last
    let T : ((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) →
        ((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) :=
      fun ω => (ω.1, ω.2 * τ)
    let Sprev : Set ((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) :=
      {ω | ε ≤ |(((arrangedWord ω.1 ω.2 (n - 1) : ℤ) - 1 : ℤ) : ℝ) / r|}
    let Slast : Set ((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) :=
      {ω | ε ≤ |(((arrangedWord ω.1 ω.2 n : ℤ) - 1 : ℤ) : ℝ) / r|}
    have hTmeas : Measurable T := measurable_of_countable T
    have hSmeas : MeasurableSet Sprev :=
      measurableSet_le measurable_const
        (measurable_of_countable (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
          |(((arrangedWord ω.1 ω.2 (n - 1) : ℤ) - 1 : ℤ) : ℝ) / r|))
    have hpres : (arrangedLaw ν).map T = arrangedLaw ν := by
      dsimp [arrangedLaw]
      have hU : (uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1))))).map
          (fun p => p * τ) =
            uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1)))) :=
        map_uniformOn_perm_mul τ
      rw [show T = Prod.map id (fun p : Equiv.Perm (Fin (n + 1)) => p * τ) from rfl]
      rw [← Measure.map_prod_map ν (uniformOn (Set.univ : Set (Equiv.Perm (Fin (n + 1)))))
        measurable_id (measurable_of_countable (fun p : Equiv.Perm (Fin (n + 1)) => p * τ))]
      simp [hU]
    have hpre : T ⁻¹' Sprev = Slast := by
      ext ω
      simp only [Set.mem_preimage, Sprev, Slast, Set.mem_ofPred_eq, T]
      rw [arrangedWord_mul_swap_prev hn1 ω.1 ω.2]
    calc
      arrangedLaw ν Sprev = ((arrangedLaw ν).map T) Sprev := by rw [hpres]
      _ = arrangedLaw ν (T ⁻¹' Sprev) := Measure.map_apply hTmeas hSmeas
      _ = arrangedLaw ν Slast := by rw [hpre]

/-- The coding bridge uses the clock `⌊n t⌋` for `n + 1` steps, and the path of a word the clock
`⌊(n + 1) t⌋`. When the limit vanishes at time `1` this makes no difference. -/
theorem tendstoInDistribution_arrangedPath_of_bridgePath (hN : Tendsto N atTop atTop) (hrpos : ∀ j, 0 < r j)
    (hr : Tendsto r atTop atTop) (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j + 1) {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q] (h1 : ∀ᵐ f ∂Q, f 1 = 0)
    (h : TendstoInDistribution
      (fun j ω => bridgePath (N j) (r j) fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) atTop (fun f => f)
      (fun j => arrangedLaw (ν j)) Q) :
    TendstoInDistribution (fun j ω => arrangedPath (r j) ω) atTop (fun f => f)
      (fun j => arrangedLaw (ν j)) Q := by
  classical
  let Ω : ℕ → Type _ := fun j => (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))
  let μ : ∀ j, Measure (Ω j) := fun j => arrangedLaw (ν j)
  let X : (j : ℕ) → Ω j → D 1 ℝ := fun j ω =>
    bridgePath (N j) (r j) (fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)
  let Y : (j : ℕ) → Ω j → D 1 ℝ := fun j ω => arrangedPath (r j) ω
  have hXZ : TendstoInDistribution X atTop (fun f => f) μ Q := by
    simpa [X, μ, Ω] using h
  have hYmeas : ∀ j, AEMeasurable (Y j) (μ j) := by
    intro j
    exact (measurable_of_countable (fun ω : Ω j => Y j ω)).aemeasurable
  let evalTop : D 1 ℝ → ℝ := fun f => f (1 : Set.Icc (0 : ℝ) 1)
  have hcont_eval : Continuous evalTop := by
    have hlip : LipschitzWith (1 : ℝ≥0) evalTop := by
      refine LipschitzWith.of_dist_le_mul fun f g => ?_
      have htop : (1 : Set.Icc (0 : ℝ) 1) = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext rfl
      have h := BGW.Skorokhod.dist_eval_top_le (T := (1 : ℝ)) (E := ℝ) zero_le_one f g
      rw [← htop] at h
      simpa [evalTop] using h
    exact hlip.continuous
  have hZdist : TendstoInDistribution (fun j ω => evalTop (X j ω)) atTop
      (fun f : D 1 ℝ => evalTop f) μ Q := by
    simpa [Function.comp_def] using hXZ.continuous_comp hcont_eval
  have hEndpoint_tail : ∀ ε > 0, Tendsto
      (fun j => μ j {ω | ε ≤ dist (evalTop (X j ω)) 0}) atTop (𝓝 0) :=
    tendsto_measure_dist_ge_of_tendstoInDistribution_const hZdist (by simpa [evalTop] using h1)
  let W : (j : ℕ) → Ω j → ℤ := fun j ω =>
    wordWalk (arrangedWord ω.1 ω.2) (N j)
  have hBridgeTop : ∀ j ω, evalTop (X j ω) = (W j ω : ℝ) / r j := by
    intro j ω
    change bridgePath (N j) (r j) (fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)
      (1 : Set.Icc (0 : ℝ) 1) = _
    rw [bridgePath_arrangedWord_apply]
    have hfloor : ⌊((N j : ℝ) * ((1 : Set.Icc (0 : ℝ) 1) : ℝ))⌋₊ = N j := by simp
    rw [hfloor]
  have hW_tail : ∀ ε > 0, Tendsto
      (fun j => μ j {ω | ε ≤ |(W j ω : ℝ) / r j|}) atTop (𝓝 0) := by
    intro ε hε
    refine (hEndpoint_tail ε hε).congr' (Eventually.of_forall fun j => ?_)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, hBridgeTop]
  have hInv_tendsto : Tendsto (fun j => 1 / r j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  have hInv_abs : Tendsto (fun j => |1 / r j|) atTop (𝓝 0) := by
    simpa using hInv_tendsto.abs
  have hsum_mu : ∀ j, ∀ᵐ ω ∂μ j, ((∑ i, ω.1 i) + 1) = N j + 1 := by
    intro j
    dsimp [μ, arrangedLaw]
    exact Measure.quasiMeasurePreserving_fst.ae (hsum j)
  let aPrev : (j : ℕ) → Ω j → ℝ := fun j ω =>
    (((arrangedWord ω.1 ω.2 (N j - 1) : ℤ) - 1 : ℤ) : ℝ)
  let aLast : (j : ℕ) → Ω j → ℝ := fun j ω =>
    (((arrangedWord ω.1 ω.2 (N j) : ℤ) - 1 : ℤ) : ℝ)
  have hLast_tail : ∀ ε > 0, Tendsto
      (fun j => μ j {ω | ε ≤ |aLast j ω / r j|}) atTop (𝓝 0) := by
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hW := hW_tail δ hδ
    have hInv_small : ∀ᶠ j in atTop, |1 / r j| < δ :=
      hInv_abs.eventually (eventually_lt_nhds hδ)
    have hInv_empty : ∀ᶠ j in atTop, μ j {ω | δ ≤ |1 / r j|} = 0 := by
      filter_upwards [hInv_small] with j hj
      have hset : {ω : Ω j | δ ≤ |1 / r j|} = ∅ := by
        ext ω
        exact iff_false_intro (not_le.mpr hj)
      rw [hset, measure_empty]
    have hInv_tail : Tendsto (fun j => μ j {ω | δ ≤ |1 / r j|}) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hInv_empty.mono fun j hj => hj.symm)
    have hbound (j) :
        μ j {ω | ε ≤ |aLast j ω / r j|} ≤
          μ j {ω | δ ≤ |1 / r j|} +
            μ j {ω | δ ≤ |(W j ω : ℝ) / r j|} := by
      let S : Set (Ω j) := {ω | ε ≤ |aLast j ω / r j|}
      let A1 : Set (Ω j) := {ω | δ ≤ |1 / r j|}
      let A2 : Set (Ω j) := {ω | δ ≤ |(W j ω : ℝ) / r j|}
      let E : Set (Ω j) := {ω | ¬ ((∑ i, ω.1 i) + 1 = N j + 1)}
      have hsub : S ⊆ (A1 ∪ A2) ∪ E := by
        intro ω hω
        by_contra hnot
        have hωE : ¬ ω ∈ E := fun hE => hnot (Or.inr hE)
        have hωA : ¬ ω ∈ A1 ∪ A2 := fun hA => hnot (Or.inl hA)
        have hsumω : ((∑ i, ω.1 i) + 1) = N j + 1 := by simpa [E] using hωE
        have hA1 : |1 / r j| < δ := by
          exact lt_of_not_ge (fun h => hωA (Or.inl h))
        have hA2 : |(W j ω : ℝ) / r j| < δ := by
          exact lt_of_not_ge (fun h => hωA (Or.inr h))
        have hx : ∑ i : Fin (N j + 1), ω.1 i = N j := by omega
        have hxcast : (∑ i : Fin (N j + 1), (ω.1 i : ℤ)) = (N j : ℤ) := by
          exact_mod_cast hx
        have hWn1 : wordWalk (arrangedWord ω.1 ω.2) (N j + 1) = -1 := by
          rw [wordWalk_arrangedWord, hxcast]
          push_cast
          ring
        have hlast_int : ((arrangedWord ω.1 ω.2 (N j) : ℤ) - 1) =
            -1 - wordWalk (arrangedWord ω.1 ω.2) (N j) := by
          have hsucc := wordWalk_succ_add (arrangedWord ω.1 ω.2) (N j)
          rw [hWn1] at hsucc
          omega
        have hlast_div : aLast j ω / r j =
            -(1 / r j) - (W j ω : ℝ) / r j := by
          dsimp [aLast, W]
          rw [hlast_int]
          push_cast
          ring
        have htri : |aLast j ω / r j| ≤
            |1 / r j| + |(W j ω : ℝ) / r j| := by
          rw [hlast_div]
          calc
            |-(1 / r j) - (W j ω : ℝ) / r j|
                = |(-(1 / r j)) + (-((W j ω : ℝ) / r j))| := by ring_nf
            _ ≤ |-(1 / r j)| + |(-((W j ω : ℝ) / r j))| := abs_add_le _ _
            _ = |1 / r j| + |(W j ω : ℝ) / r j| := by rw [abs_neg, abs_neg]
        have hωval : ε ≤ |aLast j ω / r j| := hω
        have hlt : |aLast j ω / r j| < δ + δ := by linarith
        have hεδ : δ + δ = ε := by dsimp [δ]; ring
        linarith
      have hEzero : μ j E = 0 := by
        simpa [E] using ae_iff.mp (hsum_mu j)
      calc
        μ j S ≤ μ j ((A1 ∪ A2) ∪ E) := measure_mono hsub
        _ ≤ μ j (A1 ∪ A2) + μ j E := measure_union_le _ _
        _ = μ j (A1 ∪ A2) := by rw [hEzero, add_zero]
        _ ≤ μ j A1 + μ j A2 := measure_union_le _ _
    have hsum_tail : Tendsto
        (fun j => μ j {ω | δ ≤ |1 / r j|} +
          μ j {ω | δ ≤ |(W j ω : ℝ) / r j|}) atTop (𝓝 0) := by
      simpa using hInv_tail.add hW
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tail
      (fun _ => bot_le) hbound
  have hPrev_tail : ∀ ε > 0, Tendsto
      (fun j => μ j {ω | ε ≤ |aPrev j ω / r j|}) atTop (𝓝 0) := by
    intro ε hε
    refine (hLast_tail ε hε).congr' (Eventually.of_forall fun j => ?_)
    dsimp [μ, aPrev, aLast]
    exact (measure_arrangedStep_prev_eq_last (ν j) (r j) (ε := ε)).symm
  have hNreal : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hN1 : Tendsto (fun j => (N j : ℝ) + 1) atTop atTop :=
    hNreal.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hGeom_tendsto : Tendsto (fun j => 2 / ((N j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN1
  have hGeom_tail : ∀ ε > 0, Tendsto
      (fun j => μ j {ω | ε ≤ 2 / ((N j : ℝ) + 1)}) atTop (𝓝 0) := by
    intro ε hε
    have hsmall : ∀ᶠ j in atTop, 2 / ((N j : ℝ) + 1) < ε :=
      hGeom_tendsto.eventually (eventually_lt_nhds hε)
    have hempty : ∀ᶠ j in atTop, μ j {ω | ε ≤ 2 / ((N j : ℝ) + 1)} = 0 := by
      filter_upwards [hsmall] with j hj
      have hset : {ω : Ω j | ε ≤ 2 / ((N j : ℝ) + 1)} = ∅ := by
        ext ω
        exact iff_false_intro (not_le.mpr hj)
      rw [hset, measure_empty]
    exact tendsto_const_nhds.congr' (hempty.mono fun j hj => hj.symm)
  have hDist_tail : ∀ ε > 0, Tendsto
      (fun j => μ j {ω | ε ≤ dist (Y j ω) (X j ω)}) atTop (𝓝 0) := by
    intro ε hε
    let δ : ℝ := ε / 3
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hA := hGeom_tail δ hδ
    have hB := hPrev_tail δ hδ
    have hC := hLast_tail δ hδ
    have hsum : Tendsto
        (fun j => μ j {ω | δ ≤ 2 / ((N j : ℝ) + 1)} +
          (μ j {ω | δ ≤ |aPrev j ω / r j|} +
            μ j {ω | δ ≤ |aLast j ω / r j|})) atTop (𝓝 0) := by
      have h := (hA.add hB).add hC
      simpa [add_assoc] using h
    have hNge : ∀ᶠ j in atTop, 1 ≤ N j :=
      hN.eventually (eventually_ge_atTop 1)
    have hbound : ∀ᶠ j in atTop,
        μ j {ω | ε ≤ dist (Y j ω) (X j ω)} ≤
          μ j {ω | δ ≤ 2 / ((N j : ℝ) + 1)} +
            (μ j {ω | δ ≤ |aPrev j ω / r j|} +
              μ j {ω | δ ≤ |aLast j ω / r j|}) := by
      filter_upwards [hNge] with j hj
      have hsub : {ω : Ω j | ε ≤ dist (Y j ω) (X j ω)} ⊆
          {ω | δ ≤ 2 / ((N j : ℝ) + 1)} ∪
            ({ω | δ ≤ |aPrev j ω / r j|} ∪
              {ω | δ ≤ |aLast j ω / r j|}) := by
        intro ω hω
        by_contra hnot
        have h1 : 2 / ((N j : ℝ) + 1) < δ := by
          exact lt_of_not_ge (fun h => hnot (Or.inl h))
        have h2 : |aPrev j ω / r j| < δ := by
          exact lt_of_not_ge (fun h => hnot (Or.inr (Or.inl h)))
        have h3 : |aLast j ω / r j| < δ := by
          exact lt_of_not_ge (fun h => hnot (Or.inr (Or.inr h)))
        rw [abs_div, abs_of_pos (hrpos j)] at h2
        rw [abs_div, abs_of_pos (hrpos j)] at h3
        have hle := dist_bridgePath_arrangedPath_le (n := N j) hj (hrpos j) ω
        have hle' : dist (Y j ω) (X j ω) ≤
            2 / ((N j : ℝ) + 1) +
              (|aPrev j ω| + |aLast j ω|) / r j := by
          rw [dist_comm]
          exact hle
        have hdecomp : (|aPrev j ω| + |aLast j ω|) / r j =
            |aPrev j ω| / r j + |aLast j ω| / r j := by
          rw [add_div]
        have hlin : dist (Y j ω) (X j ω) < δ + δ + δ := by
          calc
            dist (Y j ω) (X j ω)
                ≤ 2 / ((N j : ℝ) + 1) + (|aPrev j ω| + |aLast j ω|) / r j := hle'
            _ = 2 / ((N j : ℝ) + 1) + |aPrev j ω| / r j + |aLast j ω| / r j := by
                  rw [hdecomp, ← add_assoc]
            _ < δ + δ + δ := add_lt_add (add_lt_add h1 h2) h3
        have hωval : ε ≤ dist (Y j ω) (X j ω) := hω
        have h3δ : δ + δ + δ = ε := by dsimp [δ]; ring
        linarith
      calc
        μ j {ω | ε ≤ dist (Y j ω) (X j ω)}
            ≤ μ j ({ω | δ ≤ 2 / ((N j : ℝ) + 1)} ∪
                ({ω | δ ≤ |aPrev j ω / r j|} ∪
                  {ω | δ ≤ |aLast j ω / r j|})) := measure_mono hsub
        _ ≤ μ j {ω | δ ≤ 2 / ((N j : ℝ) + 1)} +
              μ j ({ω | δ ≤ |aPrev j ω / r j|} ∪
                {ω | δ ≤ |aLast j ω / r j|}) := measure_union_le _ _
        _ ≤ μ j {ω | δ ≤ 2 / ((N j : ℝ) + 1)} +
              (μ j {ω | δ ≤ |aPrev j ω / r j|} +
                μ j {ω | δ ≤ |aLast j ω / r j|}) :=
            add_le_add (le_refl _) (measure_union_le (μ := μ j) _ _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) hbound
  exact tendstoInDistribution_of_tendsto_measure_dist hXZ hDist_tail hYmeas

end LevyMaps
