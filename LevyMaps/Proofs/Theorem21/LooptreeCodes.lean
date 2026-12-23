module

public import LevyMaps.Proofs.Theorem21.LabelledBridge
public import LevyMaps.Proofs.Theorem21.ParityBias
public import LevyMaps.Proofs.Theorem21.ParityCutoff
public import LevyMaps.Proofs.Theorem21.ParityCodesLimit
public import LevyMaps.Proofs.Theorem21.VisitClock
public import LevyMaps.Proofs.Labels.Measurability
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Limit of the distance matrix of the looptree
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
  {N : ℕ → ℕ} {ν : ∀ j : ℕ, ProbabilityMeasure (Fin (N j + 1) → ℕ)} {r : ℕ → ℝ}


/-! ### Auxiliary lemmas -/

private lemma lc_tendstoInDistribution_of_tendsto_measure_dist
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

private lemma lc_isTightMeasureSet_range_of_tendsto
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.IsCompletelyMetrizableSpace E] [SecondCountableTopology E]
    {P : ℕ → ProbabilityMeasure E} {P' : ProbabilityMeasure E}
    (h : Tendsto P atTop (𝓝 P')) :
    IsTightMeasureSet {μ : Measure E | μ ∈ Set.range fun n => (P n : Measure E)} := by
  let _ : MetricSpace E := TopologicalSpace.completelyMetrizableMetric E
  let _ : CompleteSpace E := TopologicalSpace.complete_completelyMetrizableMetric E
  have hK : IsCompact (insert P' (Set.range P)) := h.isCompact_insert_range
  have hc : IsCompact (closure (insert P' (Set.range P))) := by
    rw [hK.isClosed.closure_eq]
    exact hK
  have htight := isTightMeasureSet_of_isCompact_closure (𝓧 := E) (S := insert P' (Set.range P)) hc
  refine htight.subset ?_
  rintro μ ⟨n, rfl⟩
  exact ⟨P n, mem_insert_of_mem _ (mem_range_self n), rfl⟩

private lemma lc_isTightMeasureSet_prod {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β]
    [T2Space α] [T2Space β] [MeasurableSpace α] [MeasurableSpace β]
    [OpensMeasurableSpace α] [OpensMeasurableSpace β]
    {ι : Type*} {P : ι → Measure (α × β)} [∀ i, IsProbabilityMeasure (P i)]
    (hα : IsTightMeasureSet (Set.range fun i => (P i).map Prod.fst))
    (hβ : IsTightMeasureSet (Set.range fun i => (P i).map Prod.snd)) :
    IsTightMeasureSet (Set.range P) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hα hβ ⊢
  intro ε hε
  obtain ⟨Kα, hKα, hKαm⟩ := hα (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨Kβ, hKβ, hKβm⟩ := hβ (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨Kα ×ˢ Kβ, hKα.prod hKβ, ?_⟩
  intro μ hμ
  obtain ⟨i, rfl⟩ := hμ
  have hsub : (Kα ×ˢ Kβ)ᶜ ⊆ (Prod.fst ⁻¹' Kαᶜ) ∪ (Prod.snd ⁻¹' Kβᶜ) := by
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
    rcases hp with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hmeasα : MeasurableSet (Kαᶜ) := hKα.isClosed.measurableSet.compl
  have hmeasβ : MeasurableSet (Kβᶜ) := hKβ.isClosed.measurableSet.compl
  have hmα : P i (Prod.fst ⁻¹' Kαᶜ) = ((P i).map Prod.fst) Kαᶜ :=
    (Measure.map_apply measurable_fst hmeasα).symm
  have hmβ : P i (Prod.snd ⁻¹' Kβᶜ) = ((P i).map Prod.snd) Kβᶜ :=
    (Measure.map_apply measurable_snd hmeasβ).symm
  calc
    P i (Kα ×ˢ Kβ)ᶜ ≤ P i ((Prod.fst ⁻¹' Kαᶜ) ∪ (Prod.snd ⁻¹' Kβᶜ)) :=
      measure_mono hsub
    _ ≤ P i (Prod.fst ⁻¹' Kαᶜ) + P i (Prod.snd ⁻¹' Kβᶜ) := measure_union_le _ _
    _ = ((P i).map Prod.fst) Kαᶜ + ((P i).map Prod.snd) Kβᶜ := by rw [hmα, hmβ]
    _ ≤ ε / 2 + ε / 2 := add_le_add
      (hKαm ((P i).map Prod.fst) ⟨i, rfl⟩) (hKβm ((P i).map Prod.snd) ⟨i, rfl⟩)
    _ = ε := ENNReal.add_halves ε

private lemma lc_exists_modulus_of_isCompact_continuousMap
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {K : Set C(X, ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f ∈ K, ∀ x y : X, dist x y ≤ δ → |f x - f y| ≤ ε := by
  have hKc : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous fun p : K × X => p.1.1 p.2 := by
    have h1 : Continuous fun p : K × X => p.1.1 := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : K × X => p.2 := continuous_snd
    exact (ContinuousEval.continuous_eval (F := C(X, ℝ)) (X := X) (Y := ℝ)).comp
      (h1.prodMk h2)
  have hunif : UniformContinuous fun p : K × X => p.1.1 p.2 :=
    CompactSpace.uniformContinuous_of_continuous hcont
  rw [Metric.uniformContinuous_iff_le] at hunif
  obtain ⟨δ, hδ, hmod⟩ := hunif ε hε
  refine ⟨δ, hδ, fun f hf x y hxy => ?_⟩
  have h : dist ((⟨f, hf⟩ : K), x) ((⟨f, hf⟩ : K), y) ≤ δ := by
    rw [Prod.dist_eq]
    simpa using hxy
  simpa [Real.dist_eq] using hmod h

private lemma lc_exists_isCompact_anchored_moduli (δ : ℕ → ℝ) (hδ : ∀ p, 0 < δ p) :
    ∃ K : Set C(I × I, ℝ), IsCompact K ∧
      ∀ f : C(I × I, ℝ), f ((0 : I), (0 : I)) = 0 →
        (∀ p : ℕ, ∀ x y : I × I, dist x y ≤ δ p → |f x - f y| ≤ 1 / (p + 1 : ℝ)) →
        f ∈ K := by
  let X := I × I
  let z : X := ((0 : I), (0 : I))
  let A : Set (BoundedContinuousFunction X ℝ) := {f | f z = 0 ∧ ∀ p : ℕ, ∀ x y : X,
    dist x y ≤ δ p → |f x - f y| ≤ 1 / (p + 1 : ℝ)}
  have heval (x : X) : Continuous fun f : BoundedContinuousFunction X ℝ => f x :=
    (continuous_apply x).comp BoundedContinuousFunction.continuous_coe
  have hcond : IsClosed {f : BoundedContinuousFunction X ℝ | ∀ p : ℕ, ∀ x y : X,
      dist x y ≤ δ p → |f x - f y| ≤ 1 / (p + 1 : ℝ)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le ((heval x).sub (heval y)).abs continuous_const
  have hclosed : IsClosed A := (isClosed_eq (heval z) continuous_const).inter hcond
  let N : ℕ := ⌈(1 : ℝ) / δ 0⌉₊
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (Nat.ceil_pos.mpr (div_pos one_pos (hδ 0)))
  have hNstep : (1 : ℝ) / (N : ℝ) ≤ δ 0 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) * δ 0 :=
      (div_le_iff₀ (hδ 0)).mp (Nat.le_ceil ((1 : ℝ) / δ 0))
    rw [div_le_iff₀ hNpos, mul_comm (δ 0) (N : ℝ)]
    exact h1
  let c : ℕ → I := fun k =>
    ⟨min 1 ((k : ℝ) / (N : ℝ)),
      le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) hNpos.le),
      min_le_left _ _⟩
  have hc_eq (k : ℕ) (hk : k ≤ N) : (c k : ℝ) = (k : ℝ) / (N : ℝ) := by
    have hkR : (k : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast hk
    simpa [c] using min_eq_right hkR
  have hc0 : c 0 = 0 := by
    apply Subtype.ext
    simp [c]
  have hcN : c N = 1 := by
    apply Subtype.ext
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    simp [c, hNne]
  have hbound (f : BoundedContinuousFunction X ℝ) (t : X) (hf : f ∈ A) :
      f t ∈ Set.Icc (-(N : ℝ)) (N : ℝ) := by
    let u : ℕ → X := fun k => (c k * t.1, c k * t.2)
    have hu0 : u 0 = z := by
      simp [u, z, hc0]
    have huN : u N = t := by
      simp [u, hcN]
    have hstep (k : ℕ) (hk : k < N) : dist (u (k + 1)) (u k) ≤ δ 0 := by
      have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
      have hdiff : (c (k + 1) : ℝ) - (c k : ℝ) = 1 / (N : ℝ) := by
        rw [hc_eq (k + 1) hk1, hc_eq k (Nat.le_of_lt hk)]
        push_cast
        field_simp [hNpos.ne']
        ring
      have hcoord (a : I) : dist ((c (k + 1) * a : I)) (c k * a) ≤ δ 0 := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hcoec : ((c (k + 1) * a : I) : ℝ) - ((c k * a : I) : ℝ) =
            ((c (k + 1) : ℝ) - (c k : ℝ)) * (a : ℝ) := by
          simp only [Set.Icc.coe_mul]
          ring
        rw [hcoec, hdiff, abs_mul, abs_of_nonneg (one_div_pos.mpr hNpos).le,
          abs_of_nonneg a.2.1]
        calc (1 / (N : ℝ)) * (a : ℝ) ≤ (1 / (N : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left a.2.2 (by positivity)
          _ = 1 / (N : ℝ) := by ring
          _ ≤ δ 0 := hNstep
      rw [Prod.dist_eq]
      exact max_le (hcoord t.1) (hcoord t.2)
    have hbound_u : ∀ k ≤ N, |f (u k)| ≤ (k : ℝ) := by
      intro k hk
      induction k with
      | zero =>
          rw [hu0, hf.1]
          simp
      | succ k ih =>
          have hklt : k < N := Nat.lt_of_succ_le hk
          have hih := ih (Nat.le_of_succ_le hk)
          have hmod := hf.2 0 (u (k + 1)) (u k) (hstep k hklt)
          have hmod1 : |f (u (k + 1)) - f (u k)| ≤ 1 := by simpa using hmod
          have habs : |f (u (k + 1))| ≤ |f (u (k + 1)) - f (u k)| + |f (u k)| := by
            have h := abs_add_le (f (u (k + 1)) - f (u k)) (f (u k))
            simpa [sub_add_cancel] using h
          push_cast
          linarith
    have hNle : |f t| ≤ (N : ℝ) := by
      have h := hbound_u N le_rfl
      rwa [huN] at h
    exact abs_le.mp hNle
  have heq : Equicontinuous ((↑) : A → X → ℝ) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt hε
    refine ⟨δ p, hδ p, ?_⟩
    intro y hy f
    change |f.1 x - f.1 y| < ε
    have hd : dist x y ≤ δ p := by
      rw [dist_comm]
      exact hy.le
    exact (f.2.2 p x y hd).trans_lt hp
  have hA : IsCompact A := BoundedContinuousFunction.arzela_ascoli₂
    (Set.Icc (-(N : ℝ)) (N : ℝ)) isCompact_Icc A hclosed hbound heq
  let e := ContinuousMap.isometryEquivBoundedOfCompact X ℝ
  refine ⟨e.symm '' A, hA.image e.symm.continuous, ?_⟩
  intro f hf0 hf
  refine ⟨e f, ⟨?_, ?_⟩, e.symm_apply_apply f⟩
  · simpa [e] using hf0
  · intro p x y hxy
    simpa [e] using hf p x y hxy

private lemma lc_exists_modulus_of_probabilityMeasure_C
    {μ : Measure C(I × I, ℝ)} [IsProbabilityMeasure μ]
    {b : ENNReal} (hb : 0 < b) {B : ℝ} (hB : 0 < B) :
    ∃ δ > 0, μ {f : C(I × I, ℝ) | ∃ x y : I × I, dist x y ≤ δ ∧ B < |f x - f y|} ≤ b := by
  have htight : IsTightMeasureSet ({μ} : Set (Measure C(I × I, ℝ))) :=
    isTightMeasureSet_singleton
  obtain ⟨K, hK, hKμ⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight b hb
  obtain ⟨δ, hδ, hmod⟩ := lc_exists_modulus_of_isCompact_continuousMap hK hB
  refine ⟨δ, hδ, ?_⟩
  have hsub : {f : C(I × I, ℝ) | ∃ x y : I × I, dist x y ≤ δ ∧ B < |f x - f y|} ⊆ Kᶜ := by
    intro f hf hfK
    obtain ⟨x, y, hxy, hgt⟩ := hf
    have hle := hmod f hfK x y hxy
    linarith
  exact (measure_mono hsub).trans (by simpa using hKμ μ (by simp))

private lemma lc_IsLabelledLaw_fst_eq {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw a Q L) :
    L.map Prod.fst = Q := by
  obtain ⟨κ, hκ, hEq, -⟩ := hL
  have : IsMarkovKernel κ := hκ
  rw [hEq]
  exact Measure.fst_compProd Q κ

private lemma lc_IsLabelledLaw_ae_noNegJump {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw a Q L)
    (hjump : ∀ᵐ f ∂Q, NoNegJump f) :
    ∀ᵐ p ∂L, NoNegJump p.1 := by
  have hfst : L.map Prod.fst = Q := lc_IsLabelledLaw_fst_eq hL
  have hqmp : QuasiMeasurePreserving Prod.fst L Q := by
    refine ⟨measurable_fst, ?_⟩
    change L.fst ≪ Q
    rw [show L.fst = L.map Prod.fst from rfl, hfst]
  exact hqmp.ae hjump

private lemma lc_labelledWordLaw_preimage_fst {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν]
    (S : Set ((Fin n → ℕ) × Equiv.Perm (Fin n))) (hS : MeasurableSet S) :
    labelledWordLaw ν minIndex (Prod.fst ⁻¹' S) = arrangedLaw ν S := by
  have hmap : labelledWordLaw ν minIndex (Prod.fst ⁻¹' S) =
      ((labelledWordLaw ν minIndex).map Prod.fst) S :=
    (Measure.map_apply measurable_fst hS).symm
  rw [hmap, labelledWordLaw]
  exact congrArg (fun μ => μ S) (Measure.fst_compProd (arrangedLaw ν) (labelKernel minIndex))

private lemma lc_goodLabelledBridgeLaw_map_fst {n : ℕ}
    (ν : ProbabilityMeasure (Fin (n + 1) → ℕ))
    (hexch : ∀ p : Equiv.Perm (Fin (n + 1)),
      (ν : Measure (Fin (n + 1) → ℕ)).map (fun x => x ∘ p) = (ν : Measure (Fin (n + 1) → ℕ)))
    (hsum : ∀ᵐ x ∂(ν : Measure (Fin (n + 1) → ℕ)), ∑ i, x i = n) :
    ((goodLabelledBridgeLaw ν :
      Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ))).map Prod.fst) =
      (ν : Measure (Fin (n + 1) → ℕ)) := by
  let μ : Measure (Fin (n + 1) → ℕ) := (ν : Measure (Fin (n + 1) → ℕ))
  let g : (((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) × (ℕ → ℤ)) →
      ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ)) :=
    fun w => (w.1.1 ∘ w.1.2, fun i => w.2 i)
  let h : ((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) →
      (Fin (n + 1) → ℕ) := fun ω => ω.1 ∘ ω.2
  let W := ((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) × (ℕ → ℤ)
  have hg : Measurable g := by
    have hfirst : Measurable (fun w : W => w.1.1 ∘ w.1.2) :=
      (measurable_of_countable (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
        ω.1 ∘ ω.2)).comp measurable_fst
    have hsecond : Measurable (fun w : W => fun i : Fin (n + 1) => w.2 i) := by
      apply measurable_pi_iff.mpr
      intro i
      exact (measurable_pi_apply (i : ℕ)).comp measurable_snd
    exact hfirst.prodMk hsecond
  have hh : Measurable h := measurable_of_countable h
  have h1 : (goodLabelledBridgeLaw ν :
      Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ))) =
      (labelledWordLaw μ minIndex).map g := by
    simpa [μ, g] using goodLabelledBridgeLaw_eq_map ν hexch hsum
  calc
    (goodLabelledBridgeLaw ν :
      Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ))).map Prod.fst
        = (labelledWordLaw μ minIndex).map (Prod.fst ∘ g) := by
          rw [h1, Measure.map_map measurable_fst hg]
    _ = (labelledWordLaw μ minIndex).map (h ∘ Prod.fst) := by
          congr 1
    _ = ((labelledWordLaw μ minIndex).map Prod.fst).map h :=
          (Measure.map_map hh measurable_fst).symm
    _ = (arrangedLaw μ).map h := by
          have hfst : (labelledWordLaw μ minIndex).map Prod.fst = arrangedLaw μ := by
            rw [labelledWordLaw]
            exact Measure.fst_compProd (arrangedLaw μ) (labelKernel minIndex)
          rw [hfst]
    _ = μ := by simpa [μ, h, Function.comp_def] using map_arrangedLaw_of_exchangeable ν hexch

private lemma lc_mapLimit_finRotate_val {n : ℕ} (i : Fin n) :
    ((finRotate n i : Fin n) : ℕ) = ((i : ℕ) + 1) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    rcases i with ⟨k, hk⟩
    by_cases h : k < n
    · rw [finRotate_of_lt h]
      exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ h)).symm
    · have hk' : k = n := by omega
      have hi : (⟨k, hk⟩ : Fin (n + 1)) = Fin.last n := by
        apply Fin.ext; simp [Fin.last, hk']
      rw [hi, finRotate_last]
      simp [Fin.last]

private lemma lc_mapLimit_finRotate_pow_val (n m : ℕ) (i : Fin n) :
    ((finRotate n ^ m) i : ℕ) = ((i : ℕ) + m) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, lc_mapLimit_finRotate_val, ih]
      rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma lc_mapLimit_rotate_ofFn_sub_one {M : ℕ} (x : Fin M → ℕ) (p : Equiv.Perm (Fin M))
    (m : ℕ) :
    (List.ofFn fun i : Fin M => (x (p i) : ℤ) - 1).rotate m =
      List.ofFn fun i : Fin M =>
        (arrangedWord x (rotatePerm p m) i : ℤ) - 1 := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    rw [List.getElem_rotate]
    simp only [List.length_ofFn, List.getElem_ofFn]
    have hkM : k < M := by simpa using hk'
    have hM : 0 < M := by omega
    have hfin : ((finRotate M ^ m) ⟨k, hkM⟩ : Fin M) =
        ⟨(k + m) % M, Nat.mod_lt _ hM⟩ := by
      apply Fin.ext
      simp only [lc_mapLimit_finRotate_pow_val]
    simp only [rotatePerm, Equiv.Perm.mul_apply, hfin, arrangedWord, hkM, dite_eq_left]


private lemma lc_wordWalk_succ_add (s : ℕ → ℕ) (i : ℕ) :
    wordWalk s (i + 1) = wordWalk s i + ((s i : ℤ) - 1) := by
  unfold wordWalk
  rw [Finset.sum_range_succ]

private noncomputable def lc_bridgeClockReal (n : ℕ) (t : ℝ) : ℝ :=
  if t ≤ ((n : ℝ) - 1) / (n : ℝ) then
    (n : ℝ) / ((n : ℝ) + 1) * t
  else
    (2 * (n : ℝ) * t - ((n : ℝ) - 1)) / ((n : ℝ) + 1)

private lemma lc_bridgeClockReal_mem_Icc {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ lc_bridgeClockReal n t ∧ lc_bridgeClockReal n t ≤ 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold lc_bridgeClockReal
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

private lemma lc_bridgeClockReal_strictMono {n : ℕ} (hn : 0 < n) :
    StrictMono (lc_bridgeClockReal n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  intro s t hst
  unfold lc_bridgeClockReal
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

private lemma lc_bridgeClockReal_surj {n : ℕ} (hn : 0 < n) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, lc_bridgeClockReal n t = y := by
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
    · unfold lc_bridgeClockReal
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
    unfold lc_bridgeClockReal
    rw [ite_eq_right (not_le.mpr ht_gt_thr)]
    dsimp [t]
    field_simp [hnR.ne', hden.ne']
    ring

private noncomputable def lc_bridgeClock (n : ℕ) (hn : 0 < n) : TimeChange (1 : ℝ) :=
  let φ : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨lc_bridgeClockReal n (t : ℝ),
      lc_bridgeClockReal_mem_Icc hn t.2.1 t.2.2⟩
  StrictMono.orderIsoOfSurjective φ
    (fun s t hst => lc_bridgeClockReal_strictMono hn hst)
    (by
      intro y
      obtain ⟨t, ht, hval⟩ := lc_bridgeClockReal_surj hn (y : ℝ) y.2
      exact ⟨⟨t, ht⟩, Subtype.ext hval⟩)

private lemma lc_bridgeClock_apply_of_le {n : ℕ} (hn : 0 < n) {t : Set.Icc (0 : ℝ) 1}
    (h : (t : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ)) :
    ((lc_bridgeClock n hn t : Set.Icc (0 : ℝ) 1) : ℝ) =
      (n : ℝ) / ((n : ℝ) + 1) * (t : ℝ) := by
  change lc_bridgeClockReal n (t : ℝ) = _
  unfold lc_bridgeClockReal
  rw [ite_eq_left h]

private lemma lc_bridgeClock_apply_of_gt {n : ℕ} (hn : 0 < n) {t : Set.Icc (0 : ℝ) 1}
    (h : ((n : ℝ) - 1) / (n : ℝ) < (t : ℝ)) :
    ((lc_bridgeClock n hn t : Set.Icc (0 : ℝ) 1) : ℝ) =
      (2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1)) / ((n : ℝ) + 1) := by
  change lc_bridgeClockReal n (t : ℝ) = _
  unfold lc_bridgeClockReal
  rw [ite_eq_right (not_le.mpr h)]

private lemma lc_bridgeClock_abs_sub_le {n : ℕ} (hn : 0 < n) (t : Set.Icc (0 : ℝ) 1) :
    |(((lc_bridgeClock n hn t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ))| ≤
      2 / ((n : ℝ) + 1) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases h : (t : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ)
  · rw [lc_bridgeClock_apply_of_le hn h]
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
    rw [lc_bridgeClock_apply_of_gt hn hgt]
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


private lemma lc_abs_wordWalk_sub_adjacent {n : ℕ} (hn : 0 < n) (s : ℕ → ℕ)
    {i j : ℕ} (hi1 : n - 1 ≤ i) (hi2 : i ≤ n)
    (hj1 : n - 1 ≤ j) (hj2 : j ≤ n + 1) :
    |(wordWalk s i : ℝ) - (wordWalk s j : ℝ)| ≤
      |(((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)| + |(((s n : ℤ) - 1 : ℤ) : ℝ)| := by
  have hWn : wordWalk s n = wordWalk s (n - 1) + ((s (n - 1) : ℤ) - 1) := by
    have h := lc_wordWalk_succ_add s (n - 1)
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    simpa [hn1] using h
  have hWn1 : wordWalk s (n + 1) = wordWalk s n + ((s n : ℤ) - 1) :=
    lc_wordWalk_succ_add s n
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


private lemma lc_isTreeExcursion_rotatedWord_steps {M : ℕ} (x : Fin M → ℕ)
    (p : Equiv.Perm (Fin M)) (hx : ∑ i, x i + 1 = M) :
    BGW.IsTreeExcursion
      (List.ofFn fun i : Fin M => (rotatedWord minIndex (x, p) i : ℤ) - 1) := by
  let X : List ℤ := BGW.stepWord fun i : Fin M => x (p i)
  have hX : X ∈ BGW.bridgeWords M := by
    apply (BGW.stepWord_mem_bridgeWords_iff (fun i : Fin M => x (p i))).mpr
    change (∑ i : Fin M, x (p i)) + 1 = M
    rw [Equiv.sum_comp p (fun i : Fin M => x i)]
    exact hx
  have his : BGW.IsTreeExcursion (X.rotate (vervaatIndex X)) :=
    BGW.Skorokhod.isTreeExcursion_rotate_vervaatIndex hX
  have hrot := lc_mapLimit_rotate_ofFn_sub_one x p (vervaatIndex X)
  have his' : BGW.IsTreeExcursion
      (List.ofFn fun i : Fin M =>
        (arrangedWord x (rotatePerm p (vervaatIndex X)) i : ℤ) - 1) := by
    rw [← hrot]
    exact his
  simpa only [rotatedWord, minIndex, X, BGW.stepWord] using his'


private lemma lc_dist_wordPath_rotated_succ_le {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (x : Fin (n + 1) → ℕ) (p : Equiv.Perm (Fin (n + 1)))
    (hx : ∑ i, x i + 1 = n + 1) :
    dist (wordPath n r (rotatedWord minIndex (x, p)))
      (wordPath (n + 1) r (rotatedWord minIndex (x, p))) ≤
      2 / ((n : ℝ) + 1) + 2 / r := by
  let s : ℕ → ℕ := rotatedWord minIndex (x, p)
  let τ : TimeChange (1 : ℝ) := lc_bridgeClock n hn
  have hdisp : (⨆ t : Set.Icc (0 : ℝ) 1,
      |((τ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|) ≤ 2 / ((n : ℝ) + 1) :=
    ciSup_le fun t => lc_bridgeClock_abs_sub_le hn t
  have htree : BGW.IsTreeExcursion
      (List.ofFn fun i : Fin (n + 1) => (s i : ℤ) - 1) :=
    lc_isTreeExcursion_rotatedWord_steps x p hx
  let L := List.ofFn fun i : Fin (n + 1) => (s i : ℤ) - 1
  have hLlen : L.length = n + 1 := by simp [L]
  have htreeL : BGW.IsTreeExcursion L := by simpa [L] using htree
  have hltLast : n < L.length := by omega
  have hltPen : n - 1 < L.length := by omega
  have hsumLast := List.sum_take_succ L n hltLast
  have hsumPen := List.sum_take_succ L (n - 1) hltPen
  have htakeAll : L.take (n + 1) = L := List.take_of_length_le (by omega)
  rw [htakeAll] at hsumLast
  have htotal : L.sum = -1 := htreeL.2.1
  have hnonnegN : 0 ≤ (L.take n).sum := htreeL.2.2 n (by omega)
  have hnonnegPen : 0 ≤ (L.take (n - 1)).sum := htreeL.2.2 (n - 1) (by omega)
  have hlastGe : -1 ≤ L[n]'hltLast := htreeL.1 _ (List.getElem_mem hltLast)
  have hpenGe : -1 ≤ L[n - 1]'hltPen := htreeL.1 _ (List.getElem_mem hltPen)
  have hlastInt : L[n]'hltLast = -1 := by
    rw [hsumLast] at htotal
    omega
  have hprefixN : (L.take n).sum = 0 := by
    rw [hlastInt] at hsumLast
    omega
  have hpenLe : L[n - 1]'hltPen ≤ 1 := by
    have hsp := hsumPen
    have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hidx, hprefixN] at hsp
    omega
  have hlastAbs : |L[n]'hltLast| ≤ 1 := by
    rw [hlastInt]
    norm_num
  have hpenAbs : |L[n - 1]'hltPen| ≤ 1 := abs_le.mpr ⟨by omega, hpenLe⟩
  have hlastVal : L[n]'hltLast = ((s n : ℤ) - 1) := by
    simp only [L, List.getElem_ofFn]
  have hpenVal : L[n - 1]'hltPen = ((s (n - 1) : ℤ) - 1) := by
    simp only [L, List.getElem_ofFn]
  have hlastReal : |(((s n : ℤ) - 1 : ℤ) : ℝ)| ≤ 1 := by
    rw [← hlastVal, ← Int.cast_abs]
    exact_mod_cast hlastAbs
  have hpenReal : |(((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)| ≤ 1 := by
    rw [← hpenVal, ← Int.cast_abs]
    exact_mod_cast hpenAbs
  have hpath : (⨆ t : Set.Icc (0 : ℝ) 1,
      dist (wordPath n r s t) (wordPath (n + 1) r s (τ t))) ≤ 2 / r := by
    refine ciSup_le fun t => ?_
    let k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
    let k' : ℕ := ⌊((n + 1 : ℕ) : ℝ) * ((τ t : Set.Icc (0 : ℝ) 1) : ℝ)⌋₊
    have hWP : wordPath n r s t = (wordWalk s k : ℝ) / r := rfl
    have hWP' : wordPath (n + 1) r s (τ t) = (wordWalk s k' : ℝ) / r := rfl
    have hdist_eq : dist ((wordWalk s k : ℝ) / r) ((wordWalk s k' : ℝ) / r) =
        |(wordWalk s k : ℝ) - (wordWalk s k' : ℝ)| / r := by
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hr]
    rw [hWP, hWP', hdist_eq]
    by_cases hle : (t : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ)
    · have hmul : ((n + 1 : ℕ) : ℝ) * ((τ t : Set.Icc (0 : ℝ) 1) : ℝ) =
          (n : ℝ) * (t : ℝ) := by
        rw [lc_bridgeClock_apply_of_le hn hle]
        have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        push_cast
        field_simp [hnR.ne']
      have hk'eq : k' = k := by
        dsimp [k', k]
        rw [hmul]
      rw [hk'eq, sub_self, abs_zero, zero_div]
      positivity
    · have hgt : ((n : ℝ) - 1) / (n : ℝ) < (t : ℝ) := lt_of_not_ge hle
      have hmul : ((n + 1 : ℕ) : ℝ) * ((τ t : Set.Icc (0 : ℝ) 1) : ℝ) =
          2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) := by
        rw [lc_bridgeClock_apply_of_gt hn hgt]
        have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        push_cast
        field_simp [hden.ne']
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn]
        norm_num
      have hc : (n : ℝ) * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ) - 1 := by
        field_simp [hnR.ne']
      have hk_low : n - 1 ≤ k := by
        rw [Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n) t.2.1)]
        have hm := mul_lt_mul_of_pos_left hgt hnR
        rw [hc] at hm
        rw [hcast]
        exact hm.le
      have hk_high : k ≤ n := by
        have hle1 : (n : ℝ) * (t : ℝ) ≤ n := by
          calc (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n)
            _ = n := mul_one _
        have := Nat.floor_mono hle1
        simpa [k] using this
      have hval_nonneg : 0 ≤ 2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) := by
        have h := mul_lt_mul_of_pos_left hgt (by positivity : 0 < 2 * (n : ℝ))
        nlinarith [hc]
      have hk'_low : n - 1 ≤ k' := by
        dsimp [k']
        rw [hmul, Nat.le_floor_iff hval_nonneg, hcast]
        have h := mul_lt_mul_of_pos_left hgt (by positivity : 0 < 2 * (n : ℝ))
        nlinarith [hc]
      have hk'_high : k' ≤ n + 1 := by
        have ht1' : 2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1) ≤ ((n + 1 : ℕ) : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left t.2.2 (by positivity : 0 ≤ 2 * (n : ℝ))
          push_cast
          nlinarith
        have hfloor : ⌊2 * (n : ℝ) * (t : ℝ) - ((n : ℝ) - 1)⌋₊ ≤ ⌊((n + 1 : ℕ) : ℝ)⌋₊ :=
          Nat.floor_mono ht1'
        dsimp [k']
        rw [hmul]
        have hnat : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]
        simpa [hnat] using hfloor
      have hnum := lc_abs_wordWalk_sub_adjacent hn s hk_low hk_high hk'_low hk'_high
      have hnum2 : |(wordWalk s k : ℝ) - (wordWalk s k' : ℝ)| ≤ 2 := by
        linarith
      exact div_le_div_of_nonneg_right hnum2 hr.le
  calc
    dist (wordPath n r s) (wordPath (n + 1) r s)
        = j1Dist (wordPath n r s) (wordPath (n + 1) r s) := dist_eq_j1Dist _ _
    _ ≤ max (⨆ t : Set.Icc (0 : ℝ) 1, |((τ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|)
          (⨆ t : Set.Icc (0 : ℝ) 1,
            dist (wordPath n r s t) (wordPath (n + 1) r s (τ t))) :=
          j1Dist_le_timeChange_cost zero_le_one _ _ τ
    _ ≤ 2 / ((n : ℝ) + 1) + 2 / r := by
          apply max_le
          · exact hdisp.trans (le_add_of_nonneg_right (by positivity))
          · exact hpath.trans (le_add_of_nonneg_left (by positivity))

private lemma lc_tendsto_measure_dist_wordPath_rotated_succ_zero
    {N : ℕ → ℕ} {ν : ∀ j, Measure (Fin (N j + 1) → ℕ)}
    [∀ j, IsProbabilityMeasure (ν j)] {r : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hrpos : ∀ j, 0 < r j) (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i = N j) :
    ∀ ε > 0, Tendsto
      (fun j => arrangedLaw (ν j)
        {ω | ε ≤ dist (wordPath (N j) (r j) (rotatedWord minIndex ω))
          (wordPath (N j + 1) (r j) (rotatedWord minIndex ω))})
      atTop (𝓝 0) := by
  intro ε hε
  have hN1nat : Tendsto (fun j => N j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hN
  have hN1real : Tendsto (fun j : ℕ => ((N j + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN1nat
  have h1 : Tendsto (fun j : ℕ => 2 / ((N j + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hN1real
  have h2 : Tendsto (fun j : ℕ => 2 / r j) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hr
  have hsum_tendsto : Tendsto (fun j : ℕ =>
      2 / ((N j + 1 : ℕ) : ℝ) + 2 / r j) atTop (𝓝 0) := by
    simpa using h1.add h2
  have hbound_ev : ∀ᶠ j in atTop, 2 / ((N j + 1 : ℕ) : ℝ) + 2 / r j < ε :=
    hsum_tendsto.eventually (gt_mem_nhds hε)
  have hzero_ev : ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ε ≤ dist (wordPath (N j) (r j) (rotatedWord minIndex ω))
          (wordPath (N j + 1) (r j) (rotatedWord minIndex ω))} = 0 := by
    filter_upwards [hbound_ev, hN.eventually (eventually_gt_atTop 0)] with j hb hjpos
    have hgood_ae : ∀ᵐ ω ∂arrangedLaw (ν j), ∑ i, ω.1 i = N j := by
      dsimp [arrangedLaw]
      exact Measure.quasiMeasurePreserving_fst.ae (hsum j)
    have hbadmeas :
        arrangedLaw (ν j) {ω | ¬ (∑ i, ω.1 i = N j)} = 0 :=
      ae_iff.mp hgood_ae
    let W := (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))
    have hsub : {ω : W | ε ≤ dist (wordPath (N j) (r j) (rotatedWord minIndex ω))
          (wordPath (N j + 1) (r j) (rotatedWord minIndex ω))} ⊆
        {ω : W | ¬ (∑ i, ω.1 i = N j)} := by
      intro ω hω hsumw
      have hx : ∑ i, ω.1 i + 1 = N j + 1 := by omega
      have hboundw := lc_dist_wordPath_rotated_succ_le hjpos (hrpos j) ω.1 ω.2 hx
      have hb' : 2 / ((N j : ℝ) + 1) + 2 / r j < ε := by
        simpa [Nat.cast_add, Nat.cast_one] using hb
      have hlt : dist (wordPath (N j) (r j) (rotatedWord minIndex ω))
          (wordPath (N j + 1) (r j) (rotatedWord minIndex ω)) < ε :=
        lt_of_le_of_lt hboundw hb'
      exact not_lt_of_ge hω hlt
    exact measure_mono_null hsub hbadmeas
  exact (tendsto_const_nhds (x := (0 : ENNReal))).congr' (hzero_ev.mono fun j hj => hj.symm)



private lemma lc_gridMatrix_zero_zero (Z : ℕ) (x : ℕ → ℕ → ℝ) (hx : x 0 0 = 0) :
    gridMatrix Z x ((0 : I), (0 : I)) = 0 := by
  have hw0 : ∀ i : ℕ, gridWeight Z i (0 : I) = if i = 0 then 1 else 0 := by
    intro i
    rw [gridWeight]
    simp only [Set.Icc.coe_zero, mul_zero, zero_sub]
    by_cases hi : i = 0
    · subst hi
      simp
    · have hi' : (1 : ℝ) ≤ i := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
      have habs : |-(i : ℝ)| = (i : ℝ) := by
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg i)]
      rw [habs, ite_eq_right hi]
      have : 1 - (i : ℝ) ≤ 0 := by linarith
      exact max_eq_left this
  change (∑ i ∈ Finset.range (Z + 1), ∑ l ∈ Finset.range (Z + 1),
      gridWeight Z i (0 : I) * gridWeight Z l (0 : I) * x i l) = 0
  have houter : (∑ i ∈ Finset.range (Z + 1), ∑ l ∈ Finset.range (Z + 1),
      gridWeight Z i (0 : I) * gridWeight Z l (0 : I) * x i l) =
      ∑ l ∈ Finset.range (Z + 1),
        gridWeight Z 0 (0 : I) * gridWeight Z l (0 : I) * x 0 l := by
    apply Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos Z))
    intro i _ hi
    simp [hw0 i, hi]
  rw [houter]
  have hinner : (∑ l ∈ Finset.range (Z + 1),
      gridWeight Z 0 (0 : I) * gridWeight Z l (0 : I) * x 0 l) = 0 := by
    have hsum : (∑ l ∈ Finset.range (Z + 1),
        gridWeight Z 0 (0 : I) * gridWeight Z l (0 : I) * x 0 l) =
        gridWeight Z 0 (0 : I) * gridWeight Z 0 (0 : I) * x 0 0 := by
      apply Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos Z))
      intro l _ hl
      simp [hw0 l, hl]
    rw [hsum]
    simp [hw0 0, hx]
  exact hinner

private lemma lc_wordLooptreeMatrix_zero_zero (n : ℕ) (r : ℝ) (w : ℕ → ℕ) :
    wordLooptreeMatrix n r w ((0 : I), (0 : I)) = 0 := by
  classical
  unfold wordLooptreeMatrix
  dsimp only
  apply lc_gridMatrix_zero_zero
  simp [wordLoopDist_self]

private lemma lc_abs_natCast_floor_sub_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |((⌊a⌋₊ : ℕ) : ℝ) - (⌊b⌋₊ : ℕ)| ≤ 2 + |a - b| := by
  have h1 : |((⌊a⌋₊ : ℕ) : ℝ) - a| ≤ 1 := by
    rw [abs_le]
    constructor
    · have := Nat.lt_floor_add_one a
      linarith
    · have := Nat.floor_le ha
      linarith
  have h2 : |((⌊b⌋₊ : ℕ) : ℝ) - b| ≤ 1 := by
    rw [abs_le]
    constructor
    · have := Nat.lt_floor_add_one b
      linarith
    · have := Nat.floor_le hb
      linarith
  have h2' : |b - ((⌊b⌋₊ : ℕ) : ℝ)| ≤ 1 := by
    rwa [abs_sub_comm]
  have hsum : ((⌊a⌋₊ : ℕ) : ℝ) - (⌊b⌋₊ : ℕ) =
      (((⌊a⌋₊ : ℕ) : ℝ) - a) + (a - b) + (b - ((⌊b⌋₊ : ℕ) : ℝ)) := by ring
  rw [hsum]
  have h3 := abs_add_le ((((⌊a⌋₊ : ℕ) : ℝ) - a) + (a - b)) (b - ((⌊b⌋₊ : ℕ) : ℝ))
  have h4 := abs_add_le (((⌊a⌋₊ : ℕ) : ℝ) - a) (a - b)
  linarith

private lemma lc_abs_wordLoopDist_minmax_sub_le (w : ℕ → ℕ) (a b a' b' : ℕ) :
    |wordLoopDist w (min a b) (max a b) - wordLoopDist w (min a' b') (max a' b')| ≤
      wordLoopDist w (min a a') (max a a') + wordLoopDist w (min b b') (max b b') := by
  let dab := wordLoopDist w (min a b) (max a b)
  let da'b' := wordLoopDist w (min a' b') (max a' b')
  let daa' := wordLoopDist w (min a a') (max a a')
  let dbb' := wordLoopDist w (min b b') (max b b')
  have htri1 := wordLoopDist_triangle w a a' b
  have htri2 := wordLoopDist_triangle w a' b' b
  have htri3 := wordLoopDist_triangle w a' a b'
  have htri4 := wordLoopDist_triangle w a b b'
  have hmin1 : min b' b = min b b' := min_comm b' b
  have hmax1 : max b' b = max b b' := max_comm b' b
  have hmin2 : min a' a = min a a' := min_comm a' a
  have hmax2 : max a' a = max a a' := max_comm a' a
  have hup : dab ≤ da'b' + daa' + dbb' := by
    have h1 : wordLoopDist w (min a' b) (max a' b) ≤ da'b' + dbb' := by
      calc wordLoopDist w (min a' b) (max a' b)
          ≤ da'b' + wordLoopDist w (min b' b) (max b' b) := htri2
        _ = da'b' + dbb' := by rw [hmin1, hmax1]
    calc dab ≤ daa' + wordLoopDist w (min a' b) (max a' b) := htri1
      _ ≤ daa' + (da'b' + dbb') := by linarith
      _ = da'b' + daa' + dbb' := by ring
  have hlo : da'b' ≤ dab + daa' + dbb' := by
    have h2 : wordLoopDist w (min a' a) (max a' a) ≤ daa' := by
      rw [hmin2, hmax2]
    have h3 : wordLoopDist w (min a b') (max a b') ≤ dab + dbb' := by
      calc wordLoopDist w (min a b') (max a b')
          ≤ wordLoopDist w (min a b) (max a b) + wordLoopDist w (min b b') (max b b') := htri4
        _ = dab + dbb' := rfl
    calc da'b' ≤ wordLoopDist w (min a' a) (max a' a) +
        wordLoopDist w (min a b') (max a b') := htri3
      _ ≤ daa' + (dab + dbb') := by linarith
      _ = dab + daa' + dbb' := by ring
  change |dab - da'b'| ≤ daa' + dbb'
  rw [abs_le]
  constructor <;> linarith

private lemma lc_wordLooptreeMatrix_modulus {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (w : ℕ → ℕ) {δw ε0 ε1 : ℝ} (hδw : 0 < δw)
    (hbig : 2 ≤ ((n + 1 : ℕ) : ℝ) * (δw / 4))
    (hclose : ∀ z : I × I,
      |wordLooptreeMatrix n r w z - wordCode (n + 1) r w 0 z| ≤ ε0)
    (hmod : ∀ s t : ℕ, s ≤ t → t ≤ n + 1 → (t : ℝ) - s ≤ δw * ((n + 1 : ℕ) : ℝ) →
      wordLoopDist w s t ≤ ε1 * r) :
    ∀ z z' : I × I, dist z z' ≤ δw / 4 →
      |wordLooptreeMatrix n r w z - wordLooptreeMatrix n r w z'| ≤ 2 * ε0 + 2 * ε1 := by
  intro z z' hzz
  let M : ℝ := ((n + 1 : ℕ) : ℝ)
  have hMpos : 0 < M := by dsimp [M]; positivity
  let a : ℕ := ⌊M * ((min z.1 z.2 : I) : ℝ)⌋₊
  let b : ℕ := ⌊M * ((max z.1 z.2 : I) : ℝ)⌋₊
  let a' : ℕ := ⌊M * ((min z'.1 z'.2 : I) : ℝ)⌋₊
  let b' : ℕ := ⌊M * ((max z'.1 z'.2 : I) : ℝ)⌋₊
  have hz1 : |(z.1 : ℝ) - (z'.1 : ℝ)| ≤ dist z z' := by
    have h1 : dist z.1 z'.1 ≤ dist z z' := by
      simp [Prod.dist_eq]
    simpa [Subtype.dist_eq, Real.dist_eq] using h1
  have hz2 : |(z.2 : ℝ) - (z'.2 : ℝ)| ≤ dist z z' := by
    have h1 : dist z.2 z'.2 ≤ dist z z' := by
      simp [Prod.dist_eq]
    simpa [Subtype.dist_eq, Real.dist_eq] using h1
  have hmin : |((min z.1 z.2 : I) : ℝ) - ((min z'.1 z'.2 : I) : ℝ)| ≤ dist z z' := by
    have hm := abs_min_sub_min_le_max (z.1 : ℝ) (z.2 : ℝ) (z'.1 : ℝ) (z'.2 : ℝ)
    have hmaxle : max |(z.1 : ℝ) - (z'.1 : ℝ)| |(z.2 : ℝ) - (z'.2 : ℝ)| ≤ dist z z' :=
      max_le hz1 hz2
    exact hm.trans hmaxle
  have hmax : |((max z.1 z.2 : I) : ℝ) - ((max z'.1 z'.2 : I) : ℝ)| ≤ dist z z' := by
    have hm := abs_max_sub_max_le_max (z.1 : ℝ) (z.2 : ℝ) (z'.1 : ℝ) (z'.2 : ℝ)
    have hmaxle : max |(z.1 : ℝ) - (z'.1 : ℝ)| |(z.2 : ℝ) - (z'.2 : ℝ)| ≤ dist z z' :=
      max_le hz1 hz2
    exact hm.trans hmaxle
  have hMa : |M * ((min z.1 z.2 : I) : ℝ) - M * ((min z'.1 z'.2 : I) : ℝ)| ≤
      M * (δw / 4) := by
    rw [← mul_sub, abs_mul, abs_of_pos hMpos]
    exact mul_le_mul_of_nonneg_left (hmin.trans hzz) hMpos.le
  have hMb : |M * ((max z.1 z.2 : I) : ℝ) - M * ((max z'.1 z'.2 : I) : ℝ)| ≤
      M * (δw / 4) := by
    rw [← mul_sub, abs_mul, abs_of_pos hMpos]
    exact mul_le_mul_of_nonneg_left (hmax.trans hzz) hMpos.le
  have ha_nonneg : 0 ≤ M * ((min z.1 z.2 : I) : ℝ) :=
    mul_nonneg hMpos.le (min z.1 z.2).2.1
  have ha'_nonneg : 0 ≤ M * ((min z'.1 z'.2 : I) : ℝ) :=
    mul_nonneg hMpos.le (min z'.1 z'.2).2.1
  have hb_nonneg : 0 ≤ M * ((max z.1 z.2 : I) : ℝ) :=
    mul_nonneg hMpos.le (max z.1 z.2).2.1
  have hb'_nonneg : 0 ≤ M * ((max z'.1 z'.2 : I) : ℝ) :=
    mul_nonneg hMpos.le (max z'.1 z'.2).2.1
  have hfloor_a : |(a : ℝ) - (a' : ℝ)| ≤ 2 + M * (δw / 4) := by
    have := lc_abs_natCast_floor_sub_le (M * ((min z.1 z.2 : I) : ℝ))
      (M * ((min z'.1 z'.2 : I) : ℝ)) ha_nonneg ha'_nonneg
    exact this.trans (by gcongr)
  have hfloor_b : |(b : ℝ) - (b' : ℝ)| ≤ 2 + M * (δw / 4) := by
    have := lc_abs_natCast_floor_sub_le (M * ((max z.1 z.2 : I) : ℝ))
      (M * ((max z'.1 z'.2 : I) : ℝ)) hb_nonneg hb'_nonneg
    exact this.trans (by gcongr)
  have hfloor_a' : |(a : ℝ) - (a' : ℝ)| ≤ M * δw := by
    calc |(a : ℝ) - (a' : ℝ)| ≤ 2 + M * (δw / 4) := hfloor_a
      _ ≤ M * (δw / 4) + M * (δw / 4) := by linarith
      _ = M * (δw / 2) := by ring
      _ ≤ M * δw := by
            have hδ : 0 ≤ δw := hδw.le
            nlinarith [hMpos]
  have hfloor_b' : |(b : ℝ) - (b' : ℝ)| ≤ M * δw := by
    calc |(b : ℝ) - (b' : ℝ)| ≤ 2 + M * (δw / 4) := hfloor_b
      _ ≤ M * (δw / 4) + M * (δw / 4) := by linarith
      _ = M * (δw / 2) := by ring
      _ ≤ M * δw := by
            have hδ : 0 ≤ δw := hδw.le
            nlinarith [hMpos]
  have ha_le : a ≤ n + 1 := by
    dsimp [a]
    apply Nat.floor_le_of_le
    calc M * ((min z.1 z.2 : I) : ℝ) ≤ M * 1 :=
          mul_le_mul_of_nonneg_left (min z.1 z.2).2.2 hMpos.le
      _ = ((n + 1 : ℕ) : ℝ) := by simp [M]
  have hb_le : b ≤ n + 1 := by
    dsimp [b]
    apply Nat.floor_le_of_le
    calc M * ((max z.1 z.2 : I) : ℝ) ≤ M * 1 :=
          mul_le_mul_of_nonneg_left (max z.1 z.2).2.2 hMpos.le
      _ = ((n + 1 : ℕ) : ℝ) := by simp [M]
  have ha'_le : a' ≤ n + 1 := by
    dsimp [a']
    apply Nat.floor_le_of_le
    calc M * ((min z'.1 z'.2 : I) : ℝ) ≤ M * 1 :=
          mul_le_mul_of_nonneg_left (min z'.1 z'.2).2.2 hMpos.le
      _ = ((n + 1 : ℕ) : ℝ) := by simp [M]
  have hb'_le : b' ≤ n + 1 := by
    dsimp [b']
    apply Nat.floor_le_of_le
    calc M * ((max z'.1 z'.2 : I) : ℝ) ≤ M * 1 :=
          mul_le_mul_of_nonneg_left (max z'.1 z'.2).2.2 hMpos.le
      _ = ((n + 1 : ℕ) : ℝ) := by simp [M]
  have hdiff_aa : ((max a a' : ℕ) : ℝ) - (min a a' : ℕ) ≤ δw * ((n + 1 : ℕ) : ℝ) := by
    have hcast : ((max a a' : ℕ) : ℝ) - (min a a' : ℕ) = |(a : ℝ) - (a' : ℝ)| := by
      rw [Nat.cast_max, Nat.cast_min, max_sub_min_eq_abs, abs_sub_comm]
    rw [hcast]
    calc |(a : ℝ) - (a' : ℝ)| ≤ M * δw := hfloor_a'
      _ = δw * ((n + 1 : ℕ) : ℝ) := by dsimp [M]; ring
  have hdiff_bb : ((max b b' : ℕ) : ℝ) - (min b b' : ℕ) ≤ δw * ((n + 1 : ℕ) : ℝ) := by
    have hcast : ((max b b' : ℕ) : ℝ) - (min b b' : ℕ) = |(b : ℝ) - (b' : ℝ)| := by
      rw [Nat.cast_max, Nat.cast_min, max_sub_min_eq_abs, abs_sub_comm]
    rw [hcast]
    calc |(b : ℝ) - (b' : ℝ)| ≤ M * δw := hfloor_b'
      _ = δw * ((n + 1 : ℕ) : ℝ) := by dsimp [M]; ring
  have hmod_aa : wordLoopDist w (min a a') (max a a') ≤ ε1 * r :=
    hmod (min a a') (max a a') (min_le_max) (max_le ha_le ha'_le) hdiff_aa
  have hmod_bb : wordLoopDist w (min b b') (max b b') ≤ ε1 * r :=
    hmod (min b b') (max b b') (min_le_max) (max_le hb_le hb'_le) hdiff_bb
  have ha_le_b : a ≤ b := by
    dsimp [a, b]
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left (min_le_max) hMpos.le
  have ha'_le_b' : a' ≤ b' := by
    dsimp [a', b']
    apply Nat.floor_mono
    exact mul_le_mul_of_nonneg_left (min_le_max) hMpos.le
  have hd_abs : |wordLoopDist w a b - wordLoopDist w a' b'| ≤
      wordLoopDist w (min a a') (max a a') + wordLoopDist w (min b b') (max b b') := by
    have h := lc_abs_wordLoopDist_minmax_sub_le w a b a' b'
    simpa [min_eq_left ha_le_b, max_eq_right ha_le_b,
      min_eq_left ha'_le_b', max_eq_right ha'_le_b'] using h
  have hCdiff : |wordCode (n + 1) r w 0 z - wordCode (n + 1) r w 0 z'| ≤ 2 * ε1 := by
    have hCz : wordCode (n + 1) r w 0 z = wordLoopDist w a b / r := by
      simp [wordCode, a, b, M]
    have hCz' : wordCode (n + 1) r w 0 z' = wordLoopDist w a' b' / r := by
      simp [wordCode, a', b', M]
    rw [hCz, hCz', ← sub_div, abs_div, abs_of_pos hr]
    have hnum : |wordLoopDist w a b - wordLoopDist w a' b'| ≤ 2 * (ε1 * r) := by
      linarith
    calc |wordLoopDist w a b - wordLoopDist w a' b'| / r
        ≤ (2 * (ε1 * r)) / r := div_le_div_of_nonneg_right hnum hr.le
      _ = 2 * ε1 := by field_simp [hr.ne']
  have hAz := abs_le.mp (hclose z)
  have hAz' := abs_le.mp (hclose z')
  have htri := abs_sub_le (wordLooptreeMatrix n r w z) (wordCode (n + 1) r w 0 z)
    (wordLooptreeMatrix n r w z')
  have htri2 : |wordLooptreeMatrix n r w z - wordLooptreeMatrix n r w z'| ≤
      |wordLooptreeMatrix n r w z - wordCode (n + 1) r w 0 z| +
        |wordCode (n + 1) r w 0 z - wordCode (n + 1) r w 0 z'| +
        |wordCode (n + 1) r w 0 z' - wordLooptreeMatrix n r w z'| := by
    have h1 := abs_sub_le (wordLooptreeMatrix n r w z) (wordCode (n + 1) r w 0 z)
      (wordLooptreeMatrix n r w z')
    have h2 := abs_sub_le (wordCode (n + 1) r w 0 z) (wordCode (n + 1) r w 0 z')
      (wordLooptreeMatrix n r w z')
    have h3 := abs_sub_comm (wordCode (n + 1) r w 0 z') (wordLooptreeMatrix n r w z')
    rw [h3] at h2
    linarith
  calc |wordLooptreeMatrix n r w z - wordLooptreeMatrix n r w z'|
      ≤ |wordLooptreeMatrix n r w z - wordCode (n + 1) r w 0 z| +
        |wordCode (n + 1) r w 0 z - wordCode (n + 1) r w 0 z'| +
        |wordCode (n + 1) r w 0 z' - wordLooptreeMatrix n r w z'| := htri2
    _ ≤ ε0 + 2 * ε1 + ε0 := by
          have hfirst : |wordLooptreeMatrix n r w z - wordCode (n + 1) r w 0 z| ≤ ε0 :=
            hclose z
          have hlast : |wordCode (n + 1) r w 0 z' - wordLooptreeMatrix n r w z'| ≤ ε0 := by
            rw [abs_sub_comm]
            exact hclose z'
          exact add_le_add (add_le_add hfirst hCdiff) hlast
    _ = 2 * ε0 + 2 * ε1 := by ring


private lemma lc_loopCode_eq_pathLoopDist {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ}
    (hf : NoNegJump f) (s t : I) :
    loopCode a f (s, t) = pathLoopDist a f s t := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (a := a) hf ha
  have hdist : (pathLoopPseudometric a f).distance = pathLoopDist a f := by
    unfold pathLoopPseudometric
    split_ifs with h
    · exact h.choose_spec
    · exact absurd ⟨d, hd⟩ h
  change (pathLoopPseudometric a f).distance s t = pathLoopDist a f s t
  rw [hdist]

private lemma lc_exists_interpolation {K : Type*} [MetricSpace K] [CompactSpace K]
    {Z : Set K} (hZ : Dense Z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : ℕ) (z : Fin q → K) (φ : Fin q → C(K, ℝ)),
      (∀ j, z j ∈ Z) ∧
      (∀ x, ∃ j, dist x (z j) < δ) ∧
      (∀ j x, 0 ≤ φ j x) ∧
      (∀ x, ∑ j, φ j x = 1) ∧
      (∀ j x, δ ≤ dist x (z j) → φ j x = 0) := by
  have hcover : (Set.univ : Set K) ⊆ ⋃ z : Z, Metric.ball (z : K) δ := by
    intro x _
    obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.mp (hZ x) δ hδ
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, by simpa [Metric.mem_ball] using hxz⟩
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set K)).elim_finite_subcover
    (fun z : Z => Metric.ball (z : K) δ) (fun _ => Metric.isOpen_ball) hcover
  let e := t.equivFin
  let zZ : Fin t.card → Z := fun j => (e.symm j : Z)
  let z : Fin t.card → K := fun j => (zZ j : K)
  have hzZ : ∀ j, z j ∈ Z := fun j => (zZ j).2
  have hzcover : ∀ x : K, ∃ j, dist x (z j) < δ := by
    intro x
    have hx := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨i, hit, hxball⟩ := hx
    let j : Fin t.card := e ⟨i, hit⟩
    refine ⟨j, ?_⟩
    have hzj : z j = (i : K) := by
      simp [z, zZ, j, e]
    simpa [hzj, Metric.mem_ball] using hxball
  let ψ : Fin t.card → C(K, ℝ) := fun j =>
    ⟨fun x => max 0 (δ - dist x (z j)), by fun_prop⟩
  have hψ_nonneg : ∀ j x, 0 ≤ ψ j x := fun j x => le_max_left _ _
  let S : C(K, ℝ) := ∑ j, ψ j
  have hSpos : ∀ x, 0 < S x := by
    intro x
    obtain ⟨j0, hj0⟩ := hzcover x
    have hψpos : 0 < ψ j0 x := by
      simp [ψ, max_eq_right (sub_pos.mpr hj0).le, sub_pos.mpr hj0]
    have hsum_eq : S x = ∑ j, ψ j x := by simp [S]
    rw [hsum_eq]
    exact lt_of_lt_of_le hψpos
      (Finset.single_le_sum (fun j _ => hψ_nonneg j x) (Finset.mem_univ j0))
  let φ : Fin t.card → C(K, ℝ) := fun j =>
    ⟨fun x => ψ j x / S x, by
      exact (ψ j).continuous.div S.continuous (fun x => (hSpos x).ne')⟩
  refine ⟨t.card, z, φ, hzZ, hzcover, ?_, ?_, ?_⟩
  · intro j x
    exact div_nonneg (hψ_nonneg j x) (hSpos x).le
  · intro x
    change ∑ j, ψ j x / S x = 1
    rw [← Finset.sum_div]
    have hSx : S x = ∑ j, ψ j x := by simp [S]
    rw [← hSx, div_self (hSpos x).ne']
  · intro j x hdist
    change ψ j x / S x = 0
    have hle : δ - dist x (z j) ≤ 0 := sub_nonpos.mpr hdist
    have hψzero : ψ j x = 0 := by simp [ψ, max_eq_left hle]
    simp [hψzero]

private lemma lc_continuous_finset_sum_smul_continuousMap {K : Type*}
    [MetricSpace K] [CompactSpace K] {q : ℕ} (φ : Fin q → C(K, ℝ))
    (hφ_nonneg : ∀ j x, 0 ≤ φ j x) (hφ_sum : ∀ x, ∑ j, φ j x = 1) :
    Continuous (fun v : Fin q → ℝ => ∑ j, v j • φ j) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨ε / ((q : ℝ) + 1), by positivity, fun w hw => ?_⟩
  rw [dist_comm w v] at hw
  have hnorm : ‖(∑ j, w j • φ j) - (∑ j, v j • φ j)‖ ≤ (q : ℝ) * dist v w := by
    rw [ContinuousMap.norm_le _ (mul_nonneg (Nat.cast_nonneg q) dist_nonneg)]
    intro x
    change ‖(∑ j, w j • φ j) x - (∑ j, v j • φ j) x‖ ≤ (q : ℝ) * dist v w
    have hval : ((∑ j, w j • φ j) x - (∑ j, v j • φ j) x)
        = ∑ j, (w j - v j) * φ j x := by
      simp [Finset.sum_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hval, Real.norm_eq_abs]
    calc
      |∑ j, (w j - v j) * φ j x| ≤ ∑ j, |(w j - v j) * φ j x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin q, dist v w := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have hvj : |w j - v j| ≤ dist v w := by
          have hd := dist_le_pi_dist v w j
          simpa [Real.dist_eq, abs_sub_comm] using hd
        have hφle : |φ j x| ≤ 1 := by
          rw [abs_of_nonneg (hφ_nonneg j x)]
          exact (Finset.single_le_sum (fun i _ => hφ_nonneg i x)
            (Finset.mem_univ j)).trans_eq (hφ_sum x)
        calc
          |w j - v j| * |φ j x| ≤ dist v w * 1 := by gcongr
          _ = dist v w := mul_one _
      _ = (q : ℝ) * dist v w := by simp
  have hlt : (q : ℝ) * dist v w < ε := by
    have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hmain : (q : ℝ) * (ε / ((q : ℝ) + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ hq1]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hw.le (Nat.cast_nonneg q)).trans_lt hmain
  rw [dist_eq_norm]
  exact hnorm.trans_lt hlt

private lemma lc_norm_interpolation_approx {K : Type*}
    [MetricSpace K] [CompactSpace K] {q : ℕ} {z : Fin q → K} {φ : Fin q → C(K, ℝ)}
    {δ ε : ℝ} (hε : 0 ≤ ε)
    (hφ_nonneg : ∀ j x, 0 ≤ φ j x) (hφ_sum : ∀ x, ∑ j, φ j x = 1)
    (hφ_zero : ∀ j x, δ ≤ dist x (z j) → φ j x = 0)
    {f : C(K, ℝ)} (hf : ∀ x y, dist x y ≤ δ → |f x - f y| ≤ ε) :
    ‖(∑ j, f (z j) • φ j) - f‖ ≤ ε := by
  rw [ContinuousMap.norm_le _ hε]
  intro x
  have hval : (∑ j, f (z j) • φ j) x - f x
      = ∑ j, φ j x * (f (z j) - f x) := by
    have h1 : (∑ j, f (z j) • φ j) x = ∑ j, f (z j) * φ j x := by
      simp [Finset.sum_apply]
    have h2 : f x = ∑ j, φ j x * f x := by
      calc
        f x = (∑ j, φ j x) * f x := by rw [hφ_sum x, one_mul]
        _ = ∑ j, φ j x * f x := by rw [Finset.sum_mul]
    calc
      (∑ j, f (z j) • φ j) x - f x
          = (∑ j, f (z j) * φ j x) - f x := by rw [h1]
      _ = (∑ j, f (z j) * φ j x) - ∑ j, φ j x * f x := by rw [← h2]
      _ = ∑ j, (f (z j) * φ j x - φ j x * f x) := by rw [Finset.sum_sub_distrib]
      _ = ∑ j, φ j x * (f (z j) - f x) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
  change ‖(∑ j, f (z j) • φ j) x - f x‖ ≤ ε
  rw [hval, Real.norm_eq_abs]
  calc
    |∑ j, φ j x * (f (z j) - f x)| ≤ ∑ j, |φ j x * (f (z j) - f x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, φ j x * ε := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hd : dist x (z j) ≤ δ
      · rw [abs_mul, abs_of_nonneg (hφ_nonneg j x)]
        exact mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using hf x (z j) hd)
          (hφ_nonneg j x)
      · have hge : δ ≤ dist x (z j) := le_of_not_ge hd
        have h0 : φ j x = 0 := hφ_zero j x hge
        simp [h0]
    _ = (∑ j, φ j x) * ε := by rw [Finset.sum_mul]
    _ = ε := by rw [hφ_sum x, one_mul]

private lemma lc_aemeasurable_loopCode_of_ae_noNegJump {a : ℝ} (ha : 0 ≤ a)
    {Q : Measure (D 1 ℝ)} (hjump : ∀ᵐ f ∂Q, NoNegJump f) :
    AEMeasurable (fun f : D 1 ℝ => loopCode a f) Q := by
  classical
  let δk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδk_pos : ∀ k, 0 < δk k := fun k => by dsimp [δk]; positivity
  have hδk_tendsto : Tendsto δk atTop (𝓝 0) := by
    dsimp [δk]
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose q z φ hq using fun k : ℕ =>
    lc_exists_interpolation (K := I × I) (Z := Set.univ) dense_univ (hδk_pos k)
  have hφ_nonneg : ∀ k j x, 0 ≤ φ k j x := fun k j x => (hq k).2.2.1 j x
  have hφ_sum : ∀ k x, ∑ j, φ k j x = 1 := fun k x => (hq k).2.2.2.1 x
  have hφ_zero : ∀ k j x, δk k ≤ dist x (z k j) → φ k j x = 0 :=
    fun k j x => (hq k).2.2.2.2 j x
  let T : ∀ k, (Fin (q k) → ℝ) → C(I × I, ℝ) := fun k v => ∑ j, v j • φ k j
  have hT_cont : ∀ k, Continuous (T k) := fun k =>
    lc_continuous_finset_sum_smul_continuousMap (φ k) (hφ_nonneg k) (hφ_sum k)
  have hloop_coord_ae : ∀ x : I × I,
      ∀ᵐ f ∂Q, loopCode a f x =
        (exists_measurable_pathLoopDist a x.1 x.2).choose f := by
    intro x
    filter_upwards [hjump] with f hf
    rw [lc_loopCode_eq_pathLoopDist ha hf x.1 x.2]
    exact (exists_measurable_pathLoopDist a x.1 x.2).choose_spec.2 f hf
  have hloop_coord : ∀ x : I × I,
      AEMeasurable (fun f : D 1 ℝ => loopCode a f x) Q := by
    intro x
    have hGmeas : Measurable
        ((exists_measurable_pathLoopDist a x.1 x.2).choose : D 1 ℝ → ℝ) :=
      (exists_measurable_pathLoopDist a x.1 x.2).choose_spec.1
    have hsymm : ∀ᵐ f ∂Q, (exists_measurable_pathLoopDist a x.1 x.2).choose f =
        loopCode a f x := by
      filter_upwards [hloop_coord_ae x] with f hf
      exact hf.symm
    exact hGmeas.aemeasurable.congr hsymm
  let F : ℕ → D 1 ℝ → C(I × I, ℝ) := fun k f =>
    T k (fun j : Fin (q k) => loopCode a f (z k j))
  have hF_meas : ∀ k, AEMeasurable (F k) Q := by
    intro k
    have hv : AEMeasurable
        (fun f : D 1 ℝ => fun j : Fin (q k) => loopCode a f (z k j)) Q := by
      rw [aemeasurable_pi_iff]
      intro j
      exact hloop_coord (z k j)
    exact (hT_cont k).measurable.comp_aemeasurable hv
  have hF_tendsto : ∀ f : D 1 ℝ,
      Tendsto (fun k => F k f) atTop (𝓝 (loopCode a f)) := by
    intro f
    have huc : UniformContinuous (loopCode a f) :=
      CompactSpace.uniformContinuous_of_continuous (loopCode a f).continuous
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δu, hδu, hmod⟩ :=
      Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity)
    filter_upwards [hδk_tendsto.eventually (Iio_mem_nhds hδu)] with k hk
    have hosc : ∀ x y : I × I, dist x y ≤ δk k →
        |(loopCode a f) x - (loopCode a f) y| ≤ ε / 2 := by
      intro x y hxy
      have hd := hmod (hxy.trans_lt hk)
      rw [Real.dist_eq] at hd
      exact hd.le
    have hnorm := lc_norm_interpolation_approx
      (K := I × I) (q := q k) (z := z k) (φ := φ k) (δ := δk k) (ε := ε / 2)
      (by positivity) (hφ_nonneg k) (hφ_sum k) (hφ_zero k) hosc
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hnorm (half_lt_self hε)
  exact aemeasurable_of_tendsto_metrizable_ae'
    (f := F) (g := fun f : D 1 ℝ => loopCode a f) hF_meas
    (Filter.Eventually.of_forall hF_tendsto)

private lemma reduction_IsLabelledLaw_fst_eq {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw a Q L) : L.fst = Q := by
  obtain ⟨κ, hκ, hEq, -⟩ := hL
  have : IsMarkovKernel κ := hκ
  rw [hEq]
  exact Measure.fst_compProd Q κ

private lemma reduction_IsLabelledLaw_quasiMeasurePreserving_fst {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw a Q L) :
    QuasiMeasurePreserving Prod.fst L Q := by
  refine ⟨measurable_fst, ?_⟩
  change L.fst ≪ Q
  rw [reduction_IsLabelledLaw_fst_eq hL]

private lemma reduction_IsLabelledLaw_ae_noNegJump {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw a Q L)
    (hjump : ∀ᵐ f ∂Q, NoNegJump f) :
    ∀ᵐ p ∂L, NoNegJump p.1 :=
  (reduction_IsLabelledLaw_quasiMeasurePreserving_fst hL).ae hjump

private lemma lc_measure_pi_finOne_map_eval :
    (Measure.pi fun _ : Fin 1 => (volume : Measure (I × I))).map
      (fun t : Fin 1 → I × I => t 0) = (volume : Measure (I × I)) := by
  have h := Measure.pi_map_eval (μ := fun _ : Fin 1 => (volume : Measure (I × I)))
    (i := (0 : Fin 1))
  simpa using h

private lemma lc_volume_map_finOne_pi :
    (volume : Measure (I × I)).map (fun z : I × I => fun _ : Fin 1 => z) =
      Measure.pi (fun _ : Fin 1 => (volume : Measure (I × I))) := by
  symm
  refine Measure.pi_eq ?_
  intro s hs
  have hpre : (fun z : I × I => fun _ : Fin 1 => z) ⁻¹' (Set.univ.pi s) = s 0 := by
    ext z
    simp
  have hE : Measurable (fun z : I × I => fun _ : Fin 1 => z) := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_id
  have hmap := Measure.map_apply (μ := (volume : Measure (I × I))) hE
    (MeasurableSet.univ_pi hs)
  rw [hmap, hpre]
  simp

private lemma lc_ext_restrict_rotatedWord {M : ℕ} (x : Fin M → ℕ) (p : Equiv.Perm (Fin M)) :
    (fun i : ℕ => if h : i < M then
      (fun j : Fin M => rotatedWord minIndex (x, p) j) ⟨i, h⟩ else 0) =
      rotatedWord minIndex (x, p) := by
  funext i
  by_cases h : i < M
  · simp [h]
  · simp [h, rotatedWord, arrangedWord]

private lemma lc_labelledWordLaw_measure_eq_nu {n : ℕ}
    (ν : ProbabilityMeasure (Fin (n + 1) → ℕ))
    (hexch : ∀ p : Equiv.Perm (Fin (n + 1)),
      (ν : Measure (Fin (n + 1) → ℕ)).map (fun x => x ∘ p) = (ν : Measure (Fin (n + 1) → ℕ)))
    (A : Set (Fin (n + 1) → ℕ)) :
    labelledWordLaw (ν : Measure (Fin (n + 1) → ℕ)) minIndex
        {w | (fun i : Fin (n + 1) => rotatedWord minIndex w.1 i) ∈ A} =
      (ν : Measure (Fin (n + 1) → ℕ))
        {x | (fun i : Fin (n + 1) => bridgeExcursionWord x i) ∈ A} := by
  let Ω := (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))
  let S : Set Ω := {ω | (fun i : Fin (n + 1) => rotatedWord minIndex ω i) ∈ A}
  have hS : MeasurableSet S := (Set.countable_univ.mono (Set.subset_univ S)).measurableSet
  have hleft : {w : (Ω × (ℕ → ℤ)) |
      (fun i : Fin (n + 1) => rotatedWord minIndex w.1 i) ∈ A} = Prod.fst ⁻¹' S := rfl
  rw [hleft, lc_labelledWordLaw_preimage_fst (ν : Measure (Fin (n + 1) → ℕ)) S hS]
  let c : Ω → (Fin (n + 1) → ℕ) := fun ω => ω.1 ∘ ω.2
  let A' : Set (Fin (n + 1) → ℕ) :=
    {x | (fun i : Fin (n + 1) => bridgeExcursionWord x i) ∈ A}
  have hS' : S = c ⁻¹' A' := by
    ext ω
    simp only [S, A', Set.mem_ofPred_eq, Set.mem_preimage]
    have hrot := rotatedWord_minIndex_eq (ω := ω)
    have hfun : (fun i : Fin (n + 1) => rotatedWord minIndex ω i) =
        (fun i : Fin (n + 1) => bridgeExcursionWord (c ω) i) := by
      funext i
      simpa [c] using congrFun hrot i
    rw [hfun]
  have hA' : MeasurableSet A' := (Set.countable_univ.mono (Set.subset_univ A')).measurableSet
  have hc : Measurable c := measurable_of_countable c
  rw [hS', ← Measure.map_apply hc hA']
  congr 1
  simpa [c, Function.comp_def] using map_arrangedLaw_of_exchangeable ν hexch

private lemma lc_measurable_wordLooptreeMatrix
    {n : ℕ} {r : ℝ} {W : Type*} [MeasurableSpace W]
    (f : W → (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) (hf : Measurable f) :
    Measurable (fun w : W => wordLooptreeMatrix n r (rotatedWord minIndex (f w))) :=
  (measurable_of_countable (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
    wordLooptreeMatrix n r (rotatedWord minIndex ω))).comp hf




private lemma lc_bridgePath_arrangedWord_eq {n : ℕ} {r : ℝ}
    (ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) :
    bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1) =
      bridgePath n r (fun i : Fin (n + 1) =>
        (((ω.1 ∘ ω.2) i : ℕ) : ℤ) - 1) := by
  apply BGW.Skorokhod.ext
  intro t
  change (((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
      (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊), ((arrangedWord ω.1 ω.2 i : ℤ) - 1)) : ℤ) : ℝ) / r =
    (((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
      (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊),
        ((((ω.1 ∘ ω.2) i : ℕ) : ℤ) - 1)) : ℤ) : ℝ) / r
  have hsumEq : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
      (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊), ((arrangedWord ω.1 ω.2 i : ℤ) - 1)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
        (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊),
          ((((ω.1 ∘ ω.2) i : ℕ) : ℤ) - 1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : (i : ℕ) < n + 1 := i.2
    simp [arrangedWord, hlt]
  rw [hsumEq]

private lemma lc_bridgePath_converges_arrangedLaw
    (_hN : Tendsto N atTop atTop)
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) = (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _)) :
    TendstoInDistribution
      (fun j (ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) =>
        bridgePath (N j) (r j) fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)
      atTop id (fun j => arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _) := by
  classical
  refine ⟨?_, hB.aemeasurable_limit, ?_⟩
  · intro j
    exact (measurable_of_countable (fun ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) =>
      bridgePath (N j) (r j) fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)).aemeasurable
  · have hmap_bridge : ∀ j,
        (arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ))).map
          (fun ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) =>
            bridgePath (N j) (r j) fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) =
        (ν j : Measure (Fin (N j + 1) → ℕ)).map
          (fun x : Fin (N j + 1) → ℕ => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1) := by
      intro j
      have hfun : (fun ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) =>
            bridgePath (N j) (r j) fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) =
          (fun x : Fin (N j + 1) → ℕ => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1) ∘
            (fun ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) => ω.1 ∘ ω.2) := by
        funext ω
        rw [Function.comp_apply, lc_bridgePath_arrangedWord_eq]
      rw [hfun, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
      congr 1
      simpa [Function.comp_def] using map_arrangedLaw_of_exchangeable (ν j) (hexch j)
    refine hB.tendsto.congr' ?_
    filter_upwards with j
    apply Subtype.ext
    exact (hmap_bridge j).symm

private theorem lc_matrix_isTightMeasureSet
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : Tendsto N atTop atTop)
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) = (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hsum : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)), ∑ i, x i = N j)
    (hr : ∀ j, 0 < r j) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _)) :
    IsTightMeasureSet (Set.range fun j =>
      (labelledWordLaw (ν j : Measure (Fin (N j + 1) → ℕ)) minIndex).map
        (fun w : (((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)) =>
          wordLooptreeMatrix (N j) (r j) (rotatedWord minIndex w.1))) := by
  classical
  have hN1 : Tendsto (fun j => N j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hN
  have hsum1 : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)), ∑ i, x i + 1 = N j + 1 := by
    intro j
    filter_upwards [hsum j] with x hx
    omega
  have hB_arr := lc_bridgePath_converges_arrangedLaw (N := N) (r := r) (ν := ν)
    hN hexch hB
  have hrot := IsBridgeLaw.tendstoInDistribution_rotatedPaths
    (N := N) (r := r) (ν := fun j => (ν j : Measure (Fin (N j + 1) → ℕ)))
    hT hX hint hQ hN hr hr' hsum1 hB_arr
  let Qlim : Measure (D 1 ℝ) := (Q : Measure (D 1 ℝ)).map vervaatD
  have : IsProbabilityMeasure Qlim := inferInstance
  let μ : ∀ j, Measure (((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)) :=
    fun j => labelledWordLaw (ν j : Measure (Fin (N j + 1) → ℕ)) minIndex
  let Mf : ∀ j, (((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)) → C(I × I, ℝ) :=
    fun j w => wordLooptreeMatrix (N j) (r j) (rotatedWord minIndex w.1)
  change IsTightMeasureSet (Set.range fun j => (μ j).map (Mf j))
  have hMf_meas : ∀ j, Measurable (Mf j) := fun j =>
    lc_measurable_wordLooptreeMatrix (f := Prod.fst) measurable_fst
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨b, hbpos, hbsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  have h_exists_p : ∀ p : ℕ, ∃ δ > 0, ∃ J : ℕ, ∀ j ≥ J,
      μ j {w | ∃ z z' : I × I, dist z z' ≤ δ ∧
        (1 / (p + 1 : ℝ)) < |Mf j w z - Mf j w z'|} ≤ b p := by
    intro p
    let B : ℝ := 1 / (p + 1 : ℝ)
    have hBpos : 0 < B := by dsimp [B]; positivity
    let ε0 : ℝ := B / 8
    let ε1 : ℝ := B / 8
    have hε0pos : 0 < ε0 := by dsimp [ε0]; positivity
    have hε1pos : 0 < ε1 := by dsimp [ε1]; positivity
    have hb_lt_top : b p < ⊤ :=
      lt_of_le_of_lt (ENNReal.le_tsum p) (lt_of_lt_of_le hbsum le_top)
    let ηp : ℝ := (b p).toReal / 2
    have hηp_pos : 0 < ηp := by
      have hbposR : 0 < (b p).toReal := ENNReal.toReal_pos (hbpos p).ne' hb_lt_top.ne
      dsimp [ηp]
      positivity
    have hηp_ofReal : ENNReal.ofReal ηp = b p / 2 := by
      dsimp [ηp]
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_toReal hb_lt_top.ne]
      norm_num
    have hclose_nu := eventually_measure_wordLooptreeMatrix_sub_le
      (N := N) (ν := ν) hT hX hint hQ hN hexch hsum hr hr' hB hε0pos hηp_pos
    have hclose_mu : ∀ᶠ j in atTop,
        μ j {w | ∃ s t : I, ε0 < |Mf j w (s, t) -
          wordCode (N j + 1) (r j) (rotatedWord minIndex w.1) 0 (s, t)|} ≤ b p / 2 := by
      filter_upwards [hclose_nu] with j hj
      let ext : (Fin (N j + 1) → ℕ) → (ℕ → ℕ) := fun y i =>
        if h : i < N j + 1 then y ⟨i, h⟩ else 0
      let A : Set (Fin (N j + 1) → ℕ) := {y | ∃ s t : I, ε0 <
        |wordLooptreeMatrix (N j) (r j) (ext y) (s, t) -
          wordCode (N j + 1) (r j) (ext y) 0 (s, t)|}
      have heq := lc_labelledWordLaw_measure_eq_nu (ν j) (hexch j) A
      let setB : Set (((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)) :=
        {w | ∃ s t : I, ε0 < |Mf j w (s, t) -
          wordCode (N j + 1) (r j) (rotatedWord minIndex w.1) 0 (s, t)|}
      have hL : {w : (((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)) |
          (fun i : Fin (N j + 1) => rotatedWord minIndex w.1 i) ∈ A} = setB := by
        ext w
        have hrotw : ext (fun i : Fin (N j + 1) => rotatedWord minIndex w.1 i) =
            rotatedWord minIndex w.1 := by
          simpa [ext] using lc_ext_restrict_rotatedWord w.1.1 w.1.2
        change (∃ s t : I, ε0 < |wordLooptreeMatrix (N j) (r j)
          (ext (fun i : Fin (N j + 1) => rotatedWord minIndex w.1 i)) (s, t) -
          wordCode (N j + 1) (r j)
            (ext (fun i : Fin (N j + 1) => rotatedWord minIndex w.1 i)) 0 (s, t)|) ↔
          w ∈ setB
        rw [hrotw]
        rfl
      let setR : Set (Fin (N j + 1) → ℕ) :=
        {x | ∃ s t : I, ε0 < |wordLooptreeMatrix (N j) (r j) (bridgeExcursionWord x) (s, t) -
          wordCode (N j + 1) (r j) (bridgeExcursionWord x) 0 (s, t)|}
      have hR : {x : Fin (N j + 1) → ℕ |
          (fun i : Fin (N j + 1) => bridgeExcursionWord x i) ∈ A} = setR := by
        ext x
        change (∃ s t : I, ε0 < |wordLooptreeMatrix (N j) (r j)
          (ext (fun i : Fin (N j + 1) => bridgeExcursionWord x i)) (s, t) -
          wordCode (N j + 1) (r j)
            (ext (fun i : Fin (N j + 1) => bridgeExcursionWord x i)) 0 (s, t)|) ↔ _
        have hx : ext (fun i : Fin (N j + 1) => bridgeExcursionWord x i) = bridgeExcursionWord x := by
          simpa [ext, bridgeExcursionWord] using
            lc_ext_restrict_rotatedWord x (1 : Equiv.Perm (Fin (N j + 1)))
        rw [hx]
        rfl
      calc
        μ j setB = labelledWordLaw (ν j : Measure (Fin (N j + 1) → ℕ)) minIndex setB := rfl
        _ = labelledWordLaw (ν j : Measure (Fin (N j + 1) → ℕ)) minIndex
            {w | (fun i : Fin (N j + 1) => rotatedWord minIndex w.1 i) ∈ A} := by rw [hL]
        _ = (ν j : Measure (Fin (N j + 1) → ℕ))
            {x | (fun i : Fin (N j + 1) => bridgeExcursionWord x i) ∈ A} := heq
        _ = (ν j : Measure (Fin (N j + 1) → ℕ)) setR := by rw [hR]
        _ ≤ b p / 2 := by simpa [setR, hηp_ofReal] using hj
    obtain ⟨δw, hδw, hmod_arr⟩ := exists_eventually_measure_wordLoopDist_le
      (N := fun j => N j + 1) (r := r)
      (μ := fun j => arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ)))
      (k := fun j ω => rotatedWord minIndex ω) (Q := Qlim) hN1 hr' hrot.2.2 hε1pos hηp_pos
    have hmod_mu : ∀ᶠ j in atTop,
        μ j {w | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j + 1 ∧
          (t : ℝ) - s ≤ δw * ((N j + 1 : ℕ) : ℝ) ∧
          ε1 * r j < wordLoopDist (rotatedWord minIndex w.1) s t} ≤ b p / 2 := by
      filter_upwards [hmod_arr] with j hj
      let Ωj := (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))
      let S : Set Ωj := {ω | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j + 1 ∧
        (t : ℝ) - s ≤ δw * ((N j + 1 : ℕ) : ℝ) ∧
        ε1 * r j < wordLoopDist (rotatedWord minIndex ω) s t}
      have hS : MeasurableSet S := (Set.countable_univ.mono (Set.subset_univ S)).measurableSet
      have heq : μ j {w | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j + 1 ∧
          (t : ℝ) - s ≤ δw * ((N j + 1 : ℕ) : ℝ) ∧
          ε1 * r j < wordLoopDist (rotatedWord minIndex w.1) s t} =
          arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ)) S := by
        let P : Ωj → Prop := fun ω => ∃ s t : ℕ, s ≤ t ∧ t ≤ N j + 1 ∧
          (t : ℝ) - s ≤ δw * ((N j + 1 : ℕ) : ℝ) ∧
          ε1 * r j < wordLoopDist (rotatedWord minIndex ω) s t
        have hpre : {w : (Ωj × (ℕ → ℤ)) | P w.1} = Prod.fst ⁻¹' S := rfl
        rw [hpre]
        exact lc_labelledWordLaw_preimage_fst (ν j : Measure (Fin (N j + 1) → ℕ)) S hS
      rw [heq]
      simpa [S, hηp_ofReal] using hj
    have hNreal : Tendsto (fun j => ((N j + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hN1
    have hbig_ev : ∀ᶠ j in atTop, 2 ≤ ((N j + 1 : ℕ) : ℝ) * (δw / 4) := by
      have hthr : 0 < 8 / δw := div_pos (by norm_num) hδw
      filter_upwards [hNreal.eventually (eventually_ge_atTop (8 / δw))] with j hj
      have hmul := mul_le_mul_of_nonneg_right hj (show 0 ≤ δw / 4 by positivity)
      have heq : (8 / δw) * (δw / 4) = 2 := by
        field_simp [hδw.ne']
        ring
      linarith
    have hposN_ev : ∀ᶠ j in atTop, 0 < N j := hN.eventually (eventually_gt_atTop 0)
    have hev : ∀ᶠ j in atTop,
        μ j {w | ∃ s t : I, ε0 < |Mf j w (s, t) -
          wordCode (N j + 1) (r j) (rotatedWord minIndex w.1) 0 (s, t)|} ≤ b p / 2 ∧
        (μ j {w | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j + 1 ∧
          (t : ℝ) - s ≤ δw * ((N j + 1 : ℕ) : ℝ) ∧
          ε1 * r j < wordLoopDist (rotatedWord minIndex w.1) s t} ≤ b p / 2 ∧
        (2 ≤ ((N j + 1 : ℕ) : ℝ) * (δw / 4) ∧ (0 < r j ∧ 0 < N j))) := by
      filter_upwards [hclose_mu, hmod_mu, hbig_ev, hposN_ev] with j hc hm hb hp
      exact ⟨hc, hm, hb, hr j, hp⟩
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp hev
    refine ⟨δw / 4, by positivity, J, ?_⟩
    intro j hj
    obtain ⟨hc, hm, hb, hrj, hNj⟩ := hJ j hj
    let Sclose : Set (((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)) :=
      {w | ∃ s t : I, ε0 < |Mf j w (s, t) -
        wordCode (N j + 1) (r j) (rotatedWord minIndex w.1) 0 (s, t)|}
    let Sdist : Set (((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)) :=
      {w | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j + 1 ∧
        (t : ℝ) - s ≤ δw * ((N j + 1 : ℕ) : ℝ) ∧
        ε1 * r j < wordLoopDist (rotatedWord minIndex w.1) s t}
    have hsub : {w : (((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)) |
        ∃ z z' : I × I, dist z z' ≤ δw / 4 ∧ B < |Mf j w z - Mf j w z'|} ⊆
        Sclose ∪ Sdist := by
      intro w hw
      by_contra hnot
      have hw' : w ∉ Sclose ∧ w ∉ Sdist := by
        simpa [Set.mem_union] using hnot
      obtain ⟨z, z', hzz, hBig⟩ := hw
      have hclose : ∀ zz : I × I, |Mf j w zz -
          wordCode (N j + 1) (r j) (rotatedWord minIndex w.1) 0 zz| ≤ ε0 := by
        intro zz
        by_contra hlt
        exact hw'.1 ⟨zz.1, zz.2, lt_of_not_ge hlt⟩
      have hmod : ∀ s t : ℕ, s ≤ t → t ≤ N j + 1 →
          (t : ℝ) - s ≤ δw * ((N j + 1 : ℕ) : ℝ) →
          wordLoopDist (rotatedWord minIndex w.1) s t ≤ ε1 * r j := by
        intro s t hst ht hdiff
        by_contra hlt
        exact hw'.2 ⟨s, t, hst, ht, hdiff, lt_of_not_ge hlt⟩
      have hmodulus := lc_wordLooptreeMatrix_modulus (n := N j) hNj hrj
        (w := rotatedWord minIndex w.1) hδw hb hclose hmod z z' hzz
      have hltB : 2 * ε0 + 2 * ε1 < B := by
        dsimp [ε0, ε1, B]
        field_simp
        norm_num
      linarith [hmodulus, hltB, hBig]
    calc
      μ j {w | ∃ z z' : I × I, dist z z' ≤ δw / 4 ∧ B < |Mf j w z - Mf j w z'|}
          ≤ μ j (Sclose ∪ Sdist) := measure_mono hsub
      _ ≤ μ j Sclose + μ j Sdist := measure_union_le _ _
      _ ≤ b p / 2 + b p / 2 := add_le_add hc hm
      _ = b p := ENNReal.add_halves (b p)
  choose δp hδp_pos Jp hJp_bound using h_exists_p
  have hsing_exists : ∀ (p : ℕ) (j : ℕ), ∃ δ > 0,
      μ j {w | ∃ z z' : I × I, dist z z' ≤ δ ∧
        (1 / (p + 1 : ℝ)) < |Mf j w z - Mf j w z'|} ≤ b p := by
    intro p j
    have hBpos : 0 < (1 / (p + 1 : ℝ)) := by positivity
    obtain ⟨δ, hδ, hδbound⟩ := lc_exists_modulus_of_probabilityMeasure_C
      (μ := (μ j).map (Mf j)) (b := b p) (hbpos p) hBpos
    refine ⟨δ, hδ, ?_⟩
    calc
      μ j {w | ∃ z z' : I × I, dist z z' ≤ δ ∧
          (1 / (p + 1 : ℝ)) < |Mf j w z - Mf j w z'|}
          = μ j (Mf j ⁻¹' {f : C(I × I, ℝ) | ∃ x y : I × I, dist x y ≤ δ ∧
              (1 / (p + 1 : ℝ)) < |f x - f y|}) := rfl
      _ ≤ ((μ j).map (Mf j)) {f : C(I × I, ℝ) | ∃ x y : I × I, dist x y ≤ δ ∧
              (1 / (p + 1 : ℝ)) < |f x - f y|} :=
            Measure.le_map_apply (hMf_meas j).aemeasurable _
      _ ≤ b p := hδbound
  choose δpj hδpj_pos hδpj_bound using hsing_exists
  let scale : ℕ → ℕ → ℝ := fun p j => if j < Jp p then δpj p j else δp p
  have hscale_pos : ∀ p j, 0 < scale p j := by
    intro p j
    dsimp [scale]
    split_ifs
    · exact hδpj_pos p j
    · exact hδp_pos p
  let δ' : ℕ → ℝ := fun p =>
    (Finset.range (Jp p + 1)).inf'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (Jp p))) (scale p)
  have hδ'_pos (p : ℕ) : 0 < δ' p := by
    dsimp only [δ']
    rw [Finset.lt_inf'_iff]
    intro j _
    exact hscale_pos p j
  have hδ'_le_scale (p j : ℕ) : δ' p ≤ scale p j := by
    dsimp only [δ']
    by_cases hj : j < Jp p
    · have hmem : j ∈ Finset.range (Jp p + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_lt hj)
      exact Finset.inf'_le (scale p) hmem
    · have hmem : Jp p ∈ Finset.range (Jp p + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_self _)
      have hle : (Finset.range (Jp p + 1)).inf'
          (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (Jp p))) (scale p) ≤
          scale p (Jp p) := Finset.inf'_le (scale p) hmem
      have hscaleJ : scale p (Jp p) = δp p := by dsimp [scale]; simp
      have hscalej : scale p j = δp p := by dsimp [scale]; simp [hj]
      rw [hscalej]
      rwa [hscaleJ] at hle
  obtain ⟨K, hK_compact, hK_cov⟩ := lc_exists_isCompact_anchored_moduli δ' hδ'_pos
  refine ⟨K, hK_compact, ?_⟩
  rintro m ⟨j, rfl⟩
  rw [Measure.map_apply (hMf_meas j) hK_compact.isClosed.measurableSet.compl]
  let badp : ℕ → Set (((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)) :=
    fun p => {w | ∃ z z' : I × I, dist z z' ≤ scale p j ∧
      (1 / (p + 1 : ℝ)) < |Mf j w z - Mf j w z'|}
  have hsub : Mf j ⁻¹' Kᶜ ⊆ ⋃ p : ℕ, badp p := by
    intro w hw
    by_contra hnot
    have hmodall : ∀ p : ℕ, ∀ x y : I × I, dist x y ≤ δ' p →
        |Mf j w x - Mf j w y| ≤ 1 / (p + 1 : ℝ) := by
      intro p x y hxy
      have hxy' : dist x y ≤ scale p j := hxy.trans (hδ'_le_scale p j)
      by_contra hgt
      have hmem : w ∈ ⋃ p : ℕ, badp p := by
        apply Set.mem_iUnion.mpr
        refine ⟨p, x, y, hxy', lt_of_not_ge hgt⟩
      exact hnot hmem
    have hmemK : Mf j w ∈ K := hK_cov (Mf j w)
      (lc_wordLooptreeMatrix_zero_zero (N j) (r j) (rotatedWord minIndex w.1)) hmodall
    exact hw hmemK
  have hbound_p : ∀ p : ℕ, μ j (badp p) ≤ b p := by
    intro p
    by_cases hj : j < Jp p
    · have h := hδpj_bound p j
      simpa [badp, scale, hj] using h
    · have h := hJp_bound p j (le_of_not_gt hj)
      simpa [badp, scale, hj] using h
  calc
    μ j (Mf j ⁻¹' Kᶜ) ≤ μ j (⋃ p : ℕ, badp p) := measure_mono hsub
    _ ≤ ∑' p : ℕ, μ j (badp p) := measure_iUnion_le _
    _ ≤ ∑' p : ℕ, b p := ENNReal.tsum_le_tsum hbound_p
    _ ≤ ε := hbsum.le



private lemma lc_measurable_wordCode_zero_fixed (n : ℕ) (r : ℝ) (k : ℕ → ℕ) :
    Measurable (fun z : I × I => wordCode n r k 0 z) := by
  classical
  let Φ : ℕ × ℕ → ℝ := fun p => wordLoopDist k p.1 p.2 / r
  have hΦ : Measurable Φ := measurable_of_countable Φ
  let ψ : I × I → ℕ × ℕ := fun z =>
    (⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊, ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊)
  have hmin : Continuous (fun z : I × I => (min z.1 z.2 : I)) :=
    continuous_fst.min continuous_snd
  have hmax : Continuous (fun z : I × I => (max z.1 z.2 : I)) :=
    continuous_fst.max continuous_snd
  have hψ : Measurable ψ := by
    refine Measurable.prodMk ?_ ?_
    · exact Nat.measurable_floor.comp
        (continuous_const.mul (continuous_subtype_val.comp hmin)).measurable
    · exact Nat.measurable_floor.comp
        (continuous_const.mul (continuous_subtype_val.comp hmax)).measurable
  have hEq : (fun z : I × I => wordCode n r k 0 z) = Φ ∘ ψ := by
    funext z
    simp [wordCode, ψ, Φ]
  rw [hEq]
  exact hΦ.comp hψ

private theorem lc_tendstoInDistribution_wordParityCode_scaled
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : Tendsto N atTop atTop)
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) = (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hsum : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)), ∑ i, x i = N j)
    (hr : ∀ j, 0 < r j) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _))
    {a : ℝ} (ha : 0 ≤ a) (ha0 : T.β = 0 → a = 0)
    (hodd : ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
      (ν j : Measure (Fin (N j + 1) → ℕ)) {x | ε < |((Finset.univ.filter fun i => Even (x i)).card : ℝ) /
        (r j) ^ 2 - 2 * a * T.β|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun j (w : ((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (I × I)) =>
        ((wordPath (N j) (r j) (rotatedWord minIndex w.1), w.2),
          wordCode (N j + 1) (r j) (rotatedWord minIndex w.1) 0 w.2))
      atTop
      (fun y : D 1 ℝ × (I × I) =>
        ((y.1, y.2), pathLoopDist ((a + 1) / 2) y.1 (min y.2.1 y.2.2) (max y.2.1 y.2.2)))
      (fun j => (arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ))).prod (volume : Measure (I × I)))
      (((Q : Measure (D 1 ℝ)).map vervaatD).prod (volume : Measure (I × I))) := by
  classical
  let N' : ℕ → ℕ := fun j => N j + 1
  let ν' : ∀ j, Measure (Fin (N' j) → ℕ) := fun j => (ν j : Measure (Fin (N j + 1) → ℕ))
  have : ∀ j, IsProbabilityMeasure (ν' j) := fun j => inferInstance
  have hN' : Tendsto N' atTop atTop := (tendsto_add_atTop_nat 1).comp hN
  have hsum' : ∀ j, ∀ᵐ x ∂ν' j, ∑ i, x i + 1 = N' j := by
    intro j
    filter_upwards [hsum j] with x hx
    change ∑ i, x i + 1 = N j + 1
    rw [hx]
  let Qlim : Measure (D 1 ℝ) := (Q : Measure (D 1 ℝ)).map vervaatD
  have : IsProbabilityMeasure Qlim := inferInstance
  have hB_arr := lc_bridgePath_converges_arrangedLaw (N := N) (r := r) (ν := ν)
    hN hexch hB
  have hrot := IsBridgeLaw.tendstoInDistribution_rotatedPaths
    (N := N) (r := r) (ν := ν') hT hX hint hQ hN hr hr' hsum' hB_arr
  have hbdd := hrot.2.1
  have hpath := hrot.2.2
  have hjumpQ : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), NoNegJump (vervaatD f) :=
    hQ.ae_noNegJump_vervaatD hT hX hint
  have hjump : ∀ᵐ f ∂Qlim, NoNegJump f :=
    (ae_map_iff measurable_vervaatD.aemeasurable measurableSet_noNegJump).mpr hjumpQ
  have hloc := exists_measure_energy_localized hT hX hint hQ hN hexch hsum hr hr' hB
  have hbias := exists_measure_slotBias_le hT hX hint hQ hN hexch hsum hr hr' hB ha ha0 hodd
  have hcut : ∀ l η : ℝ, 0 < l → 0 < η → ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ᶠ j in atTop,
      (arrangedLaw (ν' j)).prod (volume : Measure (I × I))
        {w | l < |wordCode (N' j) (r j) (rotatedWord minIndex w.1) 0 w.2 -
          cutoffCode distCost ((a + 1) / 2) ε (wordPath (N' j) (r j) (rotatedWord minIndex w.1))
            (min w.2.1 w.2.2) (max w.2.1 w.2.2)|} ≤ ENNReal.ofReal η := by
    intro l η hl hη
    exact exists_eventually_measure_wordCode_sub_parityCutoff_le
      (N := N') (ν := ν') (r := r) hr' hsum' ha hloc hbias (fun _ => minIndex) hl hη
  have hparM := tendstoInDistribution_wordParityCode
    (N := N') (ν := ν') (r := r) hr' hsum' hbdd (fun _ => minIndex) hjump hpath ha hcut 1
  let timePi : Measure (Fin 1 → I × I) := Measure.pi fun _ : Fin 1 => (volume : Measure (I × I))
  have : IsProbabilityMeasure timePi := by dsimp [timePi]; infer_instance
  let μpi : ∀ j, Measure (((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) × (Fin 1 → I × I)) :=
    fun j => (arrangedLaw (ν' j)).prod timePi
  let X1 : (j : ℕ) → (((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) × (Fin 1 → I × I)) →
      D 1 ℝ × (Fin 1 → I × I) × (Fin 1 → ℝ) := fun j w =>
    (wordPath (N' j) (r j) (rotatedWord minIndex w.1), w.2,
      fun i : Fin 1 => wordCode (N' j) (r j) (rotatedWord minIndex w.1) 0 (w.2 i))
  have hparM' : TendstoInDistribution X1 atTop
      (fun y : D 1 ℝ × (Fin 1 → I × I) =>
        (y.1, y.2, fun i : Fin 1 => pathLoopDist ((a + 1) / 2) y.1
          (min (y.2 i).1 (y.2 i).2) (max (y.2 i).1 (y.2 i).2)))
      μpi (Qlim.prod timePi) := by
    simpa [X1, μpi, timePi, N', ν', Qlim] using hparM
  let proj : (D 1 ℝ × (Fin 1 → I × I) × (Fin 1 → ℝ)) → ((D 1 ℝ × (I × I)) × ℝ) :=
    fun x => ((x.1, x.2.1 0), x.2.2 0)
  have hproj : Continuous proj := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.prodMk continuous_fst ?_
      exact (continuous_apply (0 : Fin 1)).comp (continuous_fst.comp continuous_snd)
    · exact (continuous_apply (0 : Fin 1)).comp (continuous_snd.comp continuous_snd)
  let Z2 : D 1 ℝ × (Fin 1 → I × I) → (D 1 ℝ × (I × I)) × ℝ := fun y =>
    ((y.1, y.2 0), pathLoopDist ((a + 1) / 2) y.1 (min (y.2 0).1 (y.2 0).2)
      (max (y.2 0).1 (y.2 0).2))
  have hparM2 : TendstoInDistribution (fun j w => proj (X1 j w)) atTop Z2
      μpi (Qlim.prod timePi) := by
    have h := hparM'.continuous_comp hproj
    simpa [Z2, Function.comp_def, proj] using h
  let X2 : (j : ℕ) → (((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) × (Fin 1 → I × I)) →
      (D 1 ℝ × (I × I)) × ℝ := fun j w =>
    ((wordPath (N' j) (r j) (rotatedWord minIndex w.1), w.2 0),
      wordCode (N' j) (r j) (rotatedWord minIndex w.1) 0 (w.2 0))
  let Y2 : (j : ℕ) → (((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) × (Fin 1 → I × I)) →
      (D 1 ℝ × (I × I)) × ℝ := fun j w =>
    ((wordPath (N j) (r j) (rotatedWord minIndex w.1), w.2 0),
      wordCode (N' j) (r j) (rotatedWord minIndex w.1) 0 (w.2 0))
  have hX2_eq : (fun j w => proj (X1 j w)) = X2 := by
    funext j w
    rfl
  have hparX2 : TendstoInDistribution X2 atTop Z2 μpi (Qlim.prod timePi) := by
    rw [← hX2_eq]
    exact hparM2
  have hdist : ∀ ε > 0, Tendsto (fun j => μpi j {w | ε ≤ dist (Y2 j w) (X2 j w)})
      atTop (𝓝 0) := by
    intro ε hε
    have hpathmeas := lc_tendsto_measure_dist_wordPath_rotated_succ_zero
      (N := N) (ν := ν') (r := r) hN hr hr' hsum ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpathmeas
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards with j
    let Bset : Set ((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) :=
      {ω | ε ≤ dist (wordPath (N j) (r j) (rotatedWord minIndex ω))
        (wordPath (N j + 1) (r j) (rotatedWord minIndex ω))}
    have hsub : {w : (((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) × (Fin 1 → I × I)) |
        ε ≤ dist (Y2 j w) (X2 j w)} ⊆ Prod.fst ⁻¹' Bset := by
      intro w hw
      have hdle : dist (Y2 j w) (X2 j w) ≤
          dist (wordPath (N j) (r j) (rotatedWord minIndex w.1))
            (wordPath (N j + 1) (r j) (rotatedWord minIndex w.1)) := by
        dsimp only [Y2, X2]
        simp [Prod.dist_eq, N']
      exact le_trans hw hdle
    calc
      μpi j {w | ε ≤ dist (Y2 j w) (X2 j w)} ≤ μpi j (Prod.fst ⁻¹' Bset) := measure_mono hsub
      _ = arrangedLaw (ν' j) Bset := by
            change ((arrangedLaw (ν' j)).prod timePi)
              ((fun x : ((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) × (Fin 1 → I × I) => x.1) ⁻¹' Bset) = _
            have hpre : (fun x : ((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) × (Fin 1 → I × I) => x.1) ⁻¹' Bset =
                Bset ×ˢ Set.univ := by
              ext x; simp
            rw [hpre, Measure.prod_prod]
            simp
  have hY2_measurable : ∀ j, Measurable (Y2 j) := by
    intro j
    let W := ((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) × (Fin 1 → I × I)
    have hpath : Measurable (fun w : W => wordPath (N j) (r j) (rotatedWord minIndex w.1)) :=
      (measurable_of_countable (fun ω : (Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j)) =>
        wordPath (N j) (r j) (rotatedWord minIndex ω))).comp measurable_fst
    have hz0 : Measurable (fun w : W => w.2 (0 : Fin 1)) :=
      (measurable_pi_apply (0 : Fin 1)).comp measurable_snd
    have hcode : Measurable (fun w : W =>
        wordCode (N' j) (r j) (rotatedWord minIndex w.1) 0 (w.2 (0 : Fin 1))) := by
      apply measurable_from_prod_countable_right
      intro ω
      exact (lc_measurable_wordCode_zero_fixed (N' j) (r j) (rotatedWord minIndex ω)).comp
        (measurable_pi_apply (0 : Fin 1))
    exact (hpath.prodMk hz0).prodMk hcode
  have hY2 : TendstoInDistribution Y2 atTop Z2 μpi (Qlim.prod timePi) :=
    lc_tendstoInDistribution_of_tendsto_measure_dist hparX2 hdist
      (fun j => (hY2_measurable j).aemeasurable)
  let e : (I × I) → (Fin 1 → I × I) := fun z _ => z
  have he_meas : Measurable e := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_id
  have he_source : ∀ j, (μpi j) = ((arrangedLaw (ν' j)).prod (volume : Measure (I × I))).map
      (fun x : ((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) × (I × I) => (x.1, e x.2)) := by
    intro j
    have hprod := Measure.map_prod_map (arrangedLaw (ν' j)) (volume : Measure (I × I))
      (measurable_id (α := ((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))))) he_meas
    rw [Measure.map_id] at hprod
    dsimp only [μpi, timePi]
    rw [← lc_volume_map_finOne_pi]
    exact hprod
  have he_target : (Qlim.prod timePi) = ((Qlim.prod (volume : Measure (I × I))).map
      (fun x : D 1 ℝ × (I × I) => (x.1, e x.2))) := by
    have hprod := Measure.map_prod_map Qlim (volume : Measure (I × I))
      (measurable_id (α := D 1 ℝ)) he_meas
    rw [Measure.map_id] at hprod
    dsimp only [timePi]
    rw [← lc_volume_map_finOne_pi]
    exact hprod
  let Y0 : (j : ℕ) → (((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) × (I × I)) →
      (D 1 ℝ × (I × I)) × ℝ := fun j x =>
    ((wordPath (N j) (r j) (rotatedWord minIndex x.1), x.2),
      wordCode (N' j) (r j) (rotatedWord minIndex x.1) 0 x.2)
  let Z0 : D 1 ℝ × (I × I) → (D 1 ℝ × (I × I)) × ℝ := fun y =>
    ((y.1, y.2), pathLoopDist ((a + 1) / 2) y.1 (min y.2.1 y.2.2) (max y.2.1 y.2.2))
  have hY0_eq : ∀ j x, Y0 j x = Y2 j (x.1, e x.2) := by
    intro j x; rfl
  have hZ0_eq : ∀ y, Z0 y = Z2 (y.1, e y.2) := by
    intro y; rfl
  have hspec := labelledLooptree_spec hT hX hint
    (Q := Qlim) (Or.inr (Or.inr ⟨(Q : Measure (D 1 ℝ)), hQ, rfl⟩))
  have hloopQ : AEMeasurable (fun f : D 1 ℝ => loopCode ((a + 1) / 2) f) Qlim :=
    lc_aemeasurable_loopCode_of_ae_noNegJump (by linarith [ha])
      (hspec.1.mono fun f hf => hf.1)
  have hfst_qmp : QuasiMeasurePreserving Prod.fst (Qlim.prod timePi) Qlim := by
    refine ⟨measurable_fst, ?_⟩
    have hmap : (Qlim.prod timePi).map Prod.fst = Qlim := by
      rw [Measure.map_fst_prod]
      simp
    rw [hmap]
  let gl : D 1 ℝ × (Fin 1 → I × I) → (D 1 ℝ × (I × I)) × ℝ := fun y =>
    ((y.1, y.2 0),
      (loopCode ((a + 1) / 2) y.1) (min (y.2 0).1 (y.2 0).2, max (y.2 0).1 (y.2 0).2))
  have hgl_ae_meas : AEMeasurable gl (Qlim.prod timePi) := by
    have hloop_prod : AEMeasurable (fun y : D 1 ℝ × (Fin 1 → I × I) =>
        loopCode ((a + 1) / 2) y.1) (Qlim.prod timePi) :=
      hloopQ.comp_quasiMeasurePreserving hfst_qmp
    have hzmax : Continuous (fun y : Fin 1 → I × I =>
        (min (y 0).1 (y 0).2, max (y 0).1 (y 0).2)) := by
      refine Continuous.prodMk ?_ ?_
      · exact (continuous_fst.comp (continuous_apply 0)).min
          (continuous_snd.comp (continuous_apply 0))
      · exact (continuous_fst.comp (continuous_apply 0)).max
          (continuous_snd.comp (continuous_apply 0))
    have hzmax' : AEMeasurable (fun y : D 1 ℝ × (Fin 1 → I × I) =>
        (min (y.2 0).1 (y.2 0).2, max (y.2 0).1 (y.2 0).2)) (Qlim.prod timePi) :=
      (hzmax.comp continuous_snd).measurable.aemeasurable
    have hpair : AEMeasurable (fun y : D 1 ℝ × (Fin 1 → I × I) =>
        ((loopCode ((a + 1) / 2) y.1),
          (min (y.2 0).1 (y.2 0).2, max (y.2 0).1 (y.2 0).2))) (Qlim.prod timePi) :=
      hloop_prod.prodMk hzmax'
    have heval : Continuous (fun p : C(I × I, ℝ) × (I × I) => p.1 p.2) :=
      ContinuousEval.continuous_eval
    have hval : AEMeasurable (fun y : D 1 ℝ × (Fin 1 → I × I) =>
        (loopCode ((a + 1) / 2) y.1)
          (min (y.2 0).1 (y.2 0).2, max (y.2 0).1 (y.2 0).2)) (Qlim.prod timePi) :=
      heval.measurable.aemeasurable.comp_aemeasurable hpair
    have hfirst : AEMeasurable (fun y : D 1 ℝ × (Fin 1 → I × I) => (y.1, y.2 0))
        (Qlim.prod timePi) :=
      measurable_fst.aemeasurable.prodMk
        (((continuous_apply (0 : Fin 1)).comp continuous_snd).measurable.aemeasurable)
    exact hfirst.prodMk hval
  have hae_spec_prod : ∀ᵐ y ∂(Qlim.prod timePi),
      (pathLoopPseudometric ((a + 1) / 2) y.1).distance =
        pathLoopDist ((a + 1) / 2) y.1 := by
    filter_upwards [hfst_qmp.ae hspec.1] with y hy
    exact hy.2 ((a + 1) / 2) (by linarith [ha])
  have hgl_eq_Z2 : gl =ᵐ[Qlim.prod timePi] Z2 := by
    filter_upwards [hae_spec_prod] with y hy
    change ((y.1, y.2 0),
      (pathLoopPseudometric ((a + 1) / 2) y.1).distance
        (min (y.2 0).1 (y.2 0).2) (max (y.2 0).1 (y.2 0).2)) =
      ((y.1, y.2 0), pathLoopDist ((a + 1) / 2) y.1
        (min (y.2 0).1 (y.2 0).2) (max (y.2 0).1 (y.2 0).2))
    rw [hy]
  have hZ2_ae : AEMeasurable Z2 (Qlim.prod timePi) :=
    hgl_ae_meas.congr hgl_eq_Z2
  have hTargetEq : (⟨(Qlim.prod timePi).map Z2, inferInstance⟩ :
        ProbabilityMeasure ((D 1 ℝ × (I × I)) × ℝ)) =
      (⟨(Qlim.prod (volume : Measure (I × I))).map Z0, inferInstance⟩ :
        ProbabilityMeasure ((D 1 ℝ × (I × I)) × ℝ)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (Qlim.prod timePi).map Z2 =
      (Qlim.prod (volume : Measure (I × I))).map Z0
    have hZ0 : Z0 = Z2 ∘ (fun x : D 1 ℝ × (I × I) => (x.1, e x.2)) := by
      funext y
      exact hZ0_eq y
    rw [hZ0]
    have hZ2_ae' : AEMeasurable Z2 ((Qlim.prod (volume : Measure (I × I))).map
        (fun x : D 1 ℝ × (I × I) => (x.1, e x.2))) := by
      rwa [← he_target]
    have heQ_meas : Measurable (fun x : D 1 ℝ × (I × I) => (x.1, e x.2)) :=
      measurable_fst.prodMk (he_meas.comp measurable_snd)
    have hmap := AEMeasurable.map_map_of_aemeasurable hZ2_ae' heQ_meas.aemeasurable
    rw [he_target]
    exact hmap
  have he_qmp_j : ∀ j, QuasiMeasurePreserving
      (fun x : ((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) × (I × I) => (x.1, e x.2))
      (((arrangedLaw (ν' j)).prod (volume : Measure (I × I)))) (μpi j) := by
    intro j
    refine ⟨measurable_fst.prodMk (he_meas.comp measurable_snd), ?_⟩
    rw [he_source j]
  have he_qmp_Q : QuasiMeasurePreserving
      (fun x : D 1 ℝ × (I × I) => (x.1, e x.2))
      (Qlim.prod (volume : Measure (I × I))) (Qlim.prod timePi) := by
    refine ⟨measurable_fst.prodMk (he_meas.comp measurable_snd), ?_⟩
    rw [he_target]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have hmeas := (hY2_measurable j).aemeasurable.comp_quasiMeasurePreserving (he_qmp_j j)
    refine hmeas.congr ?_
    filter_upwards with x
    exact (hY0_eq j x)
  · have hlim := hY2.aemeasurable_limit.comp_quasiMeasurePreserving he_qmp_Q
    refine hlim.congr ?_
    filter_upwards with y
    exact (hZ0_eq y).symm
  · have h := hY2.tendsto
    rw [hTargetEq] at h
    refine h.congr' ?_
    filter_upwards with j
    have hmap1 : ((arrangedLaw (ν' j)).prod (volume : Measure (I × I))).map (Y0 j) =
        (μpi j).map (Y2 j) := by
      let eQ : ((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) × (I × I) →
          ((Fin (N' j) → ℕ) × Equiv.Perm (Fin (N' j))) × (Fin 1 → I × I) :=
        fun x => (x.1, e x.2)
      have heQ_meas : Measurable eQ := measurable_fst.prodMk (he_meas.comp measurable_snd)
      have hY0 : Y0 j = Y2 j ∘ eQ := by funext x; exact hY0_eq j x
      calc
        ((arrangedLaw (ν' j)).prod (volume : Measure (I × I))).map (Y0 j)
            = ((arrangedLaw (ν' j)).prod (volume : Measure (I × I))).map (Y2 j ∘ eQ) := by rw [hY0]
        _ = (((arrangedLaw (ν' j)).prod (volume : Measure (I × I))).map eQ).map (Y2 j) :=
              (Measure.map_map (hY2_measurable j) heQ_meas).symm
        _ = (μpi j).map (Y2 j) := by rw [← he_source j]
    apply Subtype.ext
    exact hmap1.symm



private lemma lc_sum_fin_filter_lt_eq_sum_range_int {m k : ℕ} (hk : k ≤ m) (F : ℕ → ℤ) :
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

private lemma lc_bridgePath_eq_wordPath (n : ℕ) (r : ℝ) (k : ℕ → ℕ) :
    bridgePath n r (fun i : Fin (n + 1) => (k i : ℤ) - 1) = wordPath n r k := by
  apply BGW.Skorokhod.ext
  intro t
  have hk : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n := by
    have hle : (n : ℝ) * (t : ℝ) ≤ n := by
      calc
        (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg n)
        _ = n := mul_one _
    simpa using Nat.floor_mono hle
  change (((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
      (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊), ((k (i : ℕ) : ℤ) - 1)) : ℤ) : ℝ) / r =
    (wordWalk k ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
      (i : ℕ) < ⌊(n : ℝ) * (t : ℝ)⌋₊), ((k (i : ℕ) : ℤ) - 1)) =
      wordWalk k ⌊(n : ℝ) * (t : ℝ)⌋₊ := by
    rw [wordWalk]
    exact lc_sum_fin_filter_lt_eq_sum_range_int (m := n + 1) (Nat.le_succ_of_le hk)
      (fun j => ((k j : ℤ) - 1))
  rw [hsum]

private lemma lc_gridPath_congr_lt {n : ℕ} (f g : ℕ → ℝ) (h : ∀ i ≤ n, f i = g i) :
    gridPath n f = gridPath n g := by
  apply ContinuousMap.ext
  intro t
  change (∑ i ∈ Finset.range (n + 1), gridWeight n i t * f i) =
    ∑ i ∈ Finset.range (n + 1), gridWeight n i t * g i
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

private lemma lc_tendsto_probabilityMeasure_prod_right
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {α β : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [PseudoMetricSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    [SecondCountableTopologyEither α β]
    {P : ι → ProbabilityMeasure α} {P₀ : ProbabilityMeasure α}
    (R : Measure β) [IsProbabilityMeasure R]
    (hP : Tendsto P l (𝓝 P₀)) :
    Tendsto (fun i => (⟨(P i : Measure α).prod R, inferInstance⟩ : ProbabilityMeasure (α × β)))
      l (@nhds (ProbabilityMeasure (α × β)) ProbabilityMeasure.instTopologicalSpace
        ⟨(P₀ : Measure α).prod R, inferInstance⟩) := by
  classical
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro H hH_bounded hH_lip
  obtain ⟨C, hC⟩ := hH_bounded
  obtain ⟨L, hL⟩ := hH_lip
  let a : α × β := ((nonempty_of_isProbabilityMeasure (P₀ : Measure α)).some,
    (nonempty_of_isProbabilityMeasure R).some)
  let B : ℝ := max (|H a| + C) 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hH_bound : ∀ z : α × β, ‖H z‖ ≤ B := by
    intro z
    have h1 : |H z| ≤ |H a| + C := by
      have hdist : dist (H z) (H a) ≤ C := hC z a
      rw [Real.dist_eq] at hdist
      have htri := abs_sub_abs_le_abs_sub (H z) (H a)
      linarith
    have h2 : |H z| ≤ B := le_trans h1 (le_max_left _ _)
    simpa [Real.norm_eq_abs] using h2
  have hH_integrable_prod : ∀ i, Integrable H ((P i : Measure α).prod R) := by
    intro i
    refine Integrable.mono' (integrable_const B) hL.continuous.aestronglyMeasurable ?_
    filter_upwards with z
    simpa [hB_nonneg] using hH_bound z
  have hH_integrable_slice : ∀ x : α, Integrable (fun y => H (x, y)) R := by
    intro x
    refine Integrable.mono' (integrable_const B) (hL.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
    filter_upwards with y
    simpa [hB_nonneg] using hH_bound (x, y)
  let g : α → ℝ := fun x => ∫ y, H (x, y) ∂R
  have hg_bound : ∃ C : ℝ, ∀ x x', dist (g x) (g x') ≤ C := by
    refine ⟨max C 0, fun x x' => ?_⟩
    have hdiff : g x - g x' = ∫ y, (H (x, y) - H (x', y)) ∂R := by
      simp only [g]
      rw [integral_sub (hH_integrable_slice x) (hH_integrable_slice x')]
    have h1 : |g x - g x'| ≤ ∫ y, |H (x, y) - H (x', y)| ∂R := by
      rw [hdiff]
      simpa using abs_integral_le_integral_abs
    have h2 : (∫ y, |H (x, y) - H (x', y)| ∂R) ≤ C := by
      calc
        (∫ y, |H (x, y) - H (x', y)| ∂R)
            ≤ ∫ _ : β, C ∂R := by
              refine integral_mono ?_ (integrable_const C) ?_
              · exact (hH_integrable_slice x).sub (hH_integrable_slice x') |>.abs
              · intro y
                have hd := hC (x, y) (x', y)
                rwa [Real.dist_eq] at hd
        _ = C := by simp
    have h3 : |g x - g x'| ≤ max C 0 := le_trans h1 (le_trans h2 (le_max_left _ _))
    simpa [Real.dist_eq] using h3
  have hg_lip : LipschitzWith L g := by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    have hdiff : g x - g x' = ∫ y, (H (x, y) - H (x', y)) ∂R := by
      simp only [g]
      rw [integral_sub (hH_integrable_slice x) (hH_integrable_slice x')]
    have h1 : |g x - g x'| ≤ ∫ y, |H (x, y) - H (x', y)| ∂R := by
      rw [hdiff]
      simpa using abs_integral_le_integral_abs
    have h2 : (∫ y, |H (x, y) - H (x', y)| ∂R) ≤ (L : ℝ) * dist x x' := by
      calc
        (∫ y, |H (x, y) - H (x', y)| ∂R)
            ≤ ∫ _ : β, ((L : ℝ) * dist x x') ∂R := by
              refine integral_mono ?_ (integrable_const _) ?_
              · exact (hH_integrable_slice x).sub (hH_integrable_slice x') |>.abs
              · intro y
                have hd := hL.dist_le_mul (x, y) (x', y)
                have hdist : dist (x, y) (x', y) = dist x x' := by simp
                rw [hdist] at hd
                rwa [Real.dist_eq] at hd
        _ = (L : ℝ) * dist x x' := by simp
    simpa [Real.dist_eq] using h1.trans h2
  have hlim := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hP) g hg_bound ⟨L, hg_lip⟩
  have hprod_eq : ∀ i,
      (∫ z, H z ∂(⟨(P i : Measure α).prod R, inferInstance⟩ : ProbabilityMeasure (α × β)))
        = ∫ x, g x ∂(P i : Measure α) := by
    intro i
    change ∫ z, H z ∂((P i : Measure α).prod R) = ∫ x, g x ∂(P i : Measure α)
    exact integral_prod H (hH_integrable_prod i)
  have hprod_eq₀ :
      (∫ z, H z ∂(⟨(P₀ : Measure α).prod R, inferInstance⟩ : ProbabilityMeasure (α × β)))
        = ∫ x, g x ∂(P₀ : Measure α) := by
    change ∫ z, H z ∂((P₀ : Measure α).prod R) = ∫ x, g x ∂(P₀ : Measure α)
    exact integral_prod H (by
      refine Integrable.mono' (integrable_const B) hL.continuous.aestronglyMeasurable ?_
      filter_upwards with z
      simpa [hB_nonneg] using hH_bound z)
  simpa [hprod_eq, hprod_eq₀] using hlim


private lemma lc_measure_eq_graph_of_fst_ae
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure (α × β)} [IsProbabilityMeasure μ]
    {ν : Measure α} [IsProbabilityMeasure ν] {h : α → β} (hh : Measurable h)
    (hfst : μ.map Prod.fst = ν) (hae : ∀ᵐ p ∂μ, p.2 = h p.1) :
    μ = ν.map (fun a => (a, h a)) := by
  have hnull : μ {p | p.2 ≠ h p.1} = 0 := by
    have h := ae_iff.mp hae
    simpa using h
  let C : Set (Set (α × β)) :=
    Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t}
  refine ext_of_generate_finite C generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · intro s hs
    rcases hs with ⟨A, hA, B, hB, rfl⟩
    have hpre : (fun a : α => (a, h a)) ⁻¹' (A ×ˢ B) = A ∩ h ⁻¹' B := by
      ext a
      simp
    have hgraph_meas : Measurable (fun a : α => (a, h a)) := measurable_id.prodMk hh
    have hmap_apply : (ν.map (fun a : α => (a, h a))) (A ×ˢ B) = ν (A ∩ h ⁻¹' B) := by
      rw [Measure.map_apply hgraph_meas (MeasurableSet.prod hA hB), hpre]
    rw [hmap_apply]
    have hfst_apply : ν (A ∩ h ⁻¹' B) = μ (Prod.fst ⁻¹' (A ∩ h ⁻¹' B)) := by
      rw [← hfst, Measure.map_apply measurable_fst (hA.inter (hh hB))]
    rw [hfst_apply]
    let S : Set (α × β) := Prod.fst ⁻¹' (A ∩ h ⁻¹' B)
    have hsub1 : A ×ˢ B ⊆ S ∪ {p | p.2 ≠ h p.1} := by
      intro p hp
      by_contra hnot
      have hpS : p ∉ S := fun h => hnot (Or.inl h)
      have hpeq : p.2 = h p.1 := by
        by_contra hne
        exact hnot (Or.inr hne)
      have hp1 : p.1 ∈ A := hp.1
      have hp2 : p.2 ∈ B := hp.2
      exact hpS ⟨hp1, by simpa [Set.mem_preimage] using (hpeq ▸ hp2)⟩
    have hsub2 : S ⊆ (A ×ˢ B) ∪ {p | p.2 ≠ h p.1} := by
      intro p hp
      by_contra hnot
      have hpAB : p ∉ A ×ˢ B := fun h => hnot (Or.inl h)
      have hpeq : p.2 = h p.1 := by
        by_contra hne
        exact hnot (Or.inr hne)
      have hp1 : p.1 ∈ A := hp.1
      have hp2 : h p.1 ∈ B := hp.2
      exact hpAB ⟨hp1, by simpa [Set.mem_preimage] using (hpeq.symm ▸ hp2)⟩
    have hle1 : μ (A ×ˢ B) ≤ μ S := by
      calc μ (A ×ˢ B) ≤ μ (S ∪ {p | p.2 ≠ h p.1}) := measure_mono hsub1
        _ ≤ μ S + μ {p | p.2 ≠ h p.1} := measure_union_le _ _
        _ = μ S := by rw [hnull, add_zero]
    have hle2 : μ S ≤ μ (A ×ˢ B) := by
      calc μ S ≤ μ ((A ×ˢ B) ∪ {p | p.2 ≠ h p.1}) := measure_mono hsub2
        _ ≤ μ (A ×ˢ B) + μ {p | p.2 ≠ h p.1} := measure_union_le _ _
        _ = μ (A ×ˢ B) := by rw [hnull, add_zero]
    exact le_antisymm hle1 hle2
  · simp

private lemma lc_ae_eq_of_map_prod_eq_graph
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ]
    {π : α → β} (hπ : Measurable π) {G : α → ℝ} (hG : Measurable G)
    {h : β → ℝ} (hh : Measurable h)
    (heq : μ.map (fun x => (π x, G x)) = (μ.map π).map (fun y => (y, h y))) :
    ∀ᵐ x ∂μ, G x = h (π x) := by
  let S : Set (β × ℝ) := {p | p.2 = h p.1}
  have hS : MeasurableSet S := measurableSet_graph hh
  have hgraph_meas : Measurable (fun y : β => (y, h y)) := measurable_id.prodMk hh
  have hR : ((μ.map π).map (fun y => (y, h y))) S = 1 := by
    rw [Measure.map_apply hgraph_meas hS]
    have hpre : (fun y : β => (y, h y)) ⁻¹' S = Set.univ := by
      ext y
      simp [S]
    rw [hpre, measure_univ]
  have hL : (μ.map (fun x => (π x, G x))) S = 1 := by rw [heq, hR]
  have hmapmeas : Measurable (fun x => (π x, G x)) := hπ.prodMk hG
  rw [Measure.map_apply hmapmeas hS] at hL
  have hpre : (fun x => (π x, G x)) ⁻¹' S = {x | G x = h (π x)} := by
    ext x
    simp [S]
  rw [hpre] at hL
  have hmeas : MeasurableSet {x | G x = h (π x)} := by
    rw [← hpre]
    exact hmapmeas hS
  rw [ae_iff]
  have hcompl := measure_compl hmeas (measure_ne_top μ _)
  rw [hL] at hcompl
  have hseteq : {x : α | ¬ G x = h (π x)} = {x | G x = h (π x)}ᶜ := by
    ext x
    simp
  rw [hseteq]
  simpa using hcompl

private lemma lc_eventually_matrix_code_close
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : Tendsto N atTop atTop)
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) = (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hsum : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)), ∑ i, x i = N j)
    (hr : ∀ j, 0 < r j) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _)) :
    ∀ ε > 0, ∀ η > 0, ∀ᶠ j in atTop,
      (labelledWordLaw (ν j : Measure (Fin (N j + 1) → ℕ)) minIndex)
        {w | ∃ z : I × I, ε < |wordLooptreeMatrix (N j) (r j) (rotatedWord minIndex w.1) z -
          wordCode (N j + 1) (r j) (rotatedWord minIndex w.1) 0 z|} ≤ ENNReal.ofReal η := by
  intro ε hε η hη
  have hclose_nu := eventually_measure_wordLooptreeMatrix_sub_le
    (N := N) (ν := ν) hT hX hint hQ hN hexch hsum hr hr' hB hε hη
  filter_upwards [hclose_nu] with j hj
  let ext : (Fin (N j + 1) → ℕ) → (ℕ → ℕ) := fun y i =>
    if h : i < N j + 1 then y ⟨i, h⟩ else 0
  let A : Set (Fin (N j + 1) → ℕ) := {y | ∃ z : I × I, ε <
    |wordLooptreeMatrix (N j) (r j) (ext y) z -
      wordCode (N j + 1) (r j) (ext y) 0 z|}
  have heq := lc_labelledWordLaw_measure_eq_nu (ν j) (hexch j) A
  let setB : Set (((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)) :=
    {w | ∃ z : I × I, ε <
      |wordLooptreeMatrix (N j) (r j) (rotatedWord minIndex w.1) z -
        wordCode (N j + 1) (r j) (rotatedWord minIndex w.1) 0 z|}
  have hL : {w : (((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)) |
      (fun i : Fin (N j + 1) => rotatedWord minIndex w.1 i) ∈ A} = setB := by
    ext w
    have hrotw : ext (fun i : Fin (N j + 1) => rotatedWord minIndex w.1 i) =
        rotatedWord minIndex w.1 := by
      simpa [ext] using lc_ext_restrict_rotatedWord w.1.1 w.1.2
    change (∃ z : I × I, ε < |wordLooptreeMatrix (N j) (r j)
      (ext (fun i : Fin (N j + 1) => rotatedWord minIndex w.1 i)) z -
      wordCode (N j + 1) (r j)
        (ext (fun i : Fin (N j + 1) => rotatedWord minIndex w.1 i)) 0 z|) ↔ w ∈ setB
    rw [hrotw]
    rfl
  let setR : Set (Fin (N j + 1) → ℕ) :=
    {x | ∃ z : I × I, ε < |wordLooptreeMatrix (N j) (r j) (bridgeExcursionWord x) z -
      wordCode (N j + 1) (r j) (bridgeExcursionWord x) 0 z|}
  have hR : {x : Fin (N j + 1) → ℕ |
      (fun i : Fin (N j + 1) => bridgeExcursionWord x i) ∈ A} = setR := by
    ext x
    have hx : ext (fun i : Fin (N j + 1) => bridgeExcursionWord x i) = bridgeExcursionWord x := by
      simpa [ext, bridgeExcursionWord] using
        lc_ext_restrict_rotatedWord x (1 : Equiv.Perm (Fin (N j + 1)))
    change (∃ z : I × I, ε < |wordLooptreeMatrix (N j) (r j)
      (ext (fun i : Fin (N j + 1) => bridgeExcursionWord x i)) z -
      wordCode (N j + 1) (r j)
        (ext (fun i : Fin (N j + 1) => bridgeExcursionWord x i)) 0 z|) ↔ x ∈ setR
    rw [hx]
    rfl
  calc
    (labelledWordLaw (ν j : Measure (Fin (N j + 1) → ℕ)) minIndex) setB
        = (labelledWordLaw (ν j : Measure (Fin (N j + 1) → ℕ)) minIndex)
            {w | (fun i : Fin (N j + 1) => rotatedWord minIndex w.1 i) ∈ A} := by rw [hL]
    _ = (ν j : Measure (Fin (N j + 1) → ℕ))
          {x | (fun i : Fin (N j + 1) => bridgeExcursionWord x i) ∈ A} := heq
    _ = (ν j : Measure (Fin (N j + 1) → ℕ)) setR := by rw [hR]
    _ ≤ ENNReal.ofReal η := by simpa [setR] using hj



private lemma lc_isOpenPosMeasure_volume_I : Measure.IsOpenPosMeasure (volume : Measure I) := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨x, hxU⟩ := hne
  rw [Metric.isOpen_iff] at hU
  obtain ⟨r, hr, hball⟩ := hU x hxU
  let a : I := ⟨max 0 ((x : ℝ) - r / 2),
    le_max_left _ _,
    max_le (by norm_num) (by linarith [(x : I).2.2, hr])⟩
  let b : I := ⟨min 1 ((x : ℝ) + r / 2),
    by
      rw [min_def]
      split_ifs with h
      · norm_num
      · linarith [(x : I).2.1, hr],
    min_le_left _ _⟩
  have hab : a < b := by
    change max 0 ((x : ℝ) - r / 2) < min 1 ((x : ℝ) + r / 2)
    apply lt_min
    · apply max_lt
      · norm_num
      · linarith [(x : I).2.2, hr]
    · apply max_lt
      · linarith [(x : I).2.1, hr]
      · linarith
  have hsub : Set.Ico a b ⊆ U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor
    · have hy1 : (a : ℝ) ≤ (y : ℝ) := hy.1
      have ha1 : (x : ℝ) - r / 2 ≤ (a : ℝ) := le_max_right _ _
      linarith
    · have hy2 : (y : ℝ) < (b : ℝ) := hy.2
      have hb2 : (b : ℝ) ≤ (x : ℝ) + r / 2 := min_le_right _ _
      linarith
  have hpos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (by exact_mod_cast hab)
  have hvol : volume (Set.Ico a b) = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) :=
    unitInterval.volume_Ico a b
  have hle : volume (Set.Ico a b) ≤ volume U := measure_mono hsub
  rw [hvol] at hle
  exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos) hle)

private lemma lc_isOpenPosMeasure_volume_Iprod :
    Measure.IsOpenPosMeasure (volume : Measure (I × I)) := by
  have : Measure.IsOpenPosMeasure (volume : Measure I) := lc_isOpenPosMeasure_volume_I
  change ((volume : Measure I).prod (volume : Measure I)).IsOpenPosMeasure
  infer_instance

/-- The path, the labels and the distance matrix along the last visits converge jointly. -/
theorem labelledBridge_matrix_converges (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hN : Tendsto N atTop atTop)
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) = (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hsum : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)), ∑ i, x i = N j)
    (hr : ∀ j, 0 < r j) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _))
    {a : ℝ} (ha : 0 ≤ a) (ha0 : T.β = 0 → a = 0)
    (hodd : ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
      (ν j : Measure (Fin (N j + 1) → ℕ)) {x | ε < |((Finset.univ.filter fun i => Even (x i)).card : ℝ) /
        (r j) ^ 2 - 2 * a * T.β|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun j (p : (Fin (N j + 1) → ℕ) × (Fin (N j + 1) → ℤ)) =>
        ((bridgePath (N j) (r j) (fun i => (bridgeExcursionWord p.1 i : ℤ) - 1),
          gridPath (N j) fun i => if hi : i < N j + 1 then (p.2 ⟨i, hi⟩ : ℝ) / √(2 * r j) else 0),
          wordLooptreeMatrix (N j) (r j) (bridgeExcursionWord p.1)))
      atTop (fun p => (p, loopCode ((a + 1) / 2) p.1))
      (fun j => (goodLabelledBridgeLaw (ν j) : Measure _)) (L : Measure _) := by
  classical
  have lc_volume_open_Iprod : Measure.IsOpenPosMeasure (volume : Measure (I × I)) :=
    lc_isOpenPosMeasure_volume_Iprod
  let Wj : ∀ j : ℕ, Type _ := fun j =>
    ((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)
  let LW : ∀ j, Measure (Wj j) := fun j =>
    labelledWordLaw (ν j : Measure (Fin (N j + 1) → ℕ)) minIndex
  let g : ∀ j, Wj j → ((Fin (N j + 1) → ℕ) × (Fin (N j + 1) → ℤ)) := fun j w =>
    (w.1.1 ∘ w.1.2, fun i => w.2 i)
  let Mf : ∀ j, Wj j → C(I × I, ℝ) := fun j w =>
    wordLooptreeMatrix (N j) (r j) (rotatedWord minIndex w.1)
  let Y : ∀ j, Wj j → ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) := fun j w =>
    ((wordPath (N j) (r j) (rotatedWord minIndex w.1),
      gridPath (N j) fun i => (w.2 i : ℝ) / √(2 * r j)), Mf j w)
  let Ψ : ∀ j, ((Fin (N j + 1) → ℕ) × (Fin (N j + 1) → ℤ)) → D 1 ℝ × C(I, ℝ) := fun j p =>
    (bridgePath (N j) (r j) (fun i => (bridgeExcursionWord p.1 i : ℤ) - 1),
     gridPath (N j) fun i =>
       if hi : i < N j + 1 then (p.2 ⟨i, hi⟩ : ℝ) / √(2 * r j) else 0)
  let Φ : ∀ j, ((Fin (N j + 1) → ℕ) × (Fin (N j + 1) → ℤ)) → ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) := fun j p =>
    (Ψ j p, wordLooptreeMatrix (N j) (r j) (bridgeExcursionWord p.1))
  have hg_meas : ∀ j, Measurable (g j) := by
    intro j
    have hfirst : Measurable (fun w : Wj j => w.1.1 ∘ w.1.2) :=
      (measurable_of_countable (fun ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) =>
        ω.1 ∘ ω.2)).comp measurable_fst
    have hsecond : Measurable (fun w : Wj j => fun i : Fin (N j + 1) => w.2 i) := by
      apply measurable_pi_iff.mpr
      intro i
      exact (measurable_pi_apply (i : ℕ)).comp measurable_snd
    exact hfirst.prodMk hsecond
  have hY_measurable : ∀ j, Measurable (Y j) := by
    intro j
    have hpath : Measurable (fun w : Wj j =>
        wordPath (N j) (r j) (rotatedWord minIndex w.1)) :=
      (measurable_of_countable (fun ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) =>
        wordPath (N j) (r j) (rotatedWord minIndex ω))).comp measurable_fst
    have hlabels : Measurable (fun w : Wj j =>
        gridPath (N j) (fun i => (w.2 i : ℝ) / √(2 * r j))) := by
      refine (measurable_gridPath (N j)).comp ?_
      apply measurable_pi_iff.mpr
      intro i
      exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        ((measurable_pi_apply i).comp measurable_snd)).div_const _
    have hmat : Measurable (Mf j) :=
      lc_measurable_wordLooptreeMatrix (f := Prod.fst) measurable_fst
    simpa [Y] using (hpath.prodMk hlabels).prodMk hmat
  have hYg : ∀ j w, Y j w = (Ψ j (g j w), Mf j w) := by
    intro j w
    have hrotw := rotatedWord_minIndex_eq (ω := w.1)
    have hpath : wordPath (N j) (r j) (rotatedWord minIndex w.1) =
        bridgePath (N j) (r j) (fun i : Fin (N j + 1) =>
          (bridgeExcursionWord (w.1.1 ∘ w.1.2) i : ℤ) - 1) := by
      rw [hrotw, lc_bridgePath_eq_wordPath]
    have hgrid : gridPath (N j) (fun i => (w.2 i : ℝ) / √(2 * r j)) =
        gridPath (N j) (fun i =>
          if hi : i < N j + 1 then
            (((fun k : Fin (N j + 1) => w.2 k) ⟨i, hi⟩ : ℤ) : ℝ) / √(2 * r j) else 0) := by
      refine lc_gridPath_congr_lt (n := N j) _ _ ?_
      intro i hi
      have hi' : i < N j + 1 := by omega
      simp [hi']
    simp only [Y, Ψ, Mf, g]
    rw [hpath, hgrid]
  have hΦg : ∀ j w, Φ j (g j w) = Y j w := by
    intro j w
    have hrotw := rotatedWord_minIndex_eq (ω := w.1)
    have hmat : wordLooptreeMatrix (N j) (r j) (bridgeExcursionWord (w.1.1 ∘ w.1.2)) = Mf j w := by
      dsimp [Mf]
      rw [← hrotw]
    simp only [Φ, g]
    rw [hmat, hYg j w]
  have h_good_eq : ∀ j, (goodLabelledBridgeLaw (ν j) :
      Measure ((Fin (N j + 1) → ℕ) × (Fin (N j + 1) → ℤ))) = (LW j).map (g j) := by
    intro j
    simpa [LW, g] using goodLabelledBridgeLaw_eq_map (ν j) (hexch j) (hsum j)
  have h_pair_good := labelledBridge_converges_array
    hT hX hint hQ hL hN hexch hsum hr hr' hB
  have hL_id : (⟨(L : Measure (D 1 ℝ × C(I, ℝ))).map id, inferInstance⟩ :
      ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) = L := by
    apply Subtype.ext
    exact Measure.map_id
  have h_pair_LW : TendstoInDistribution (fun j w => (Y j w).1) atTop id
      (fun j => LW j) (L : Measure (D 1 ℝ × C(I, ℝ))) := by
    refine ⟨?_, aemeasurable_id, ?_⟩
    · intro j
      exact (measurable_fst.comp (hY_measurable j)).aemeasurable
    · have h := h_pair_good.tendsto
      refine h.congr' ?_
      filter_upwards with j
      apply Subtype.ext
      change ((goodLabelledBridgeLaw (ν j) :
        Measure ((Fin (N j + 1) → ℕ) × (Fin (N j + 1) → ℤ))).map (Ψ j)) =
          (LW j).map (fun w => (Y j w).1)
      rw [h_good_eq j, Measure.map_map (measurable_of_countable (Ψ j)) (hg_meas j)]
      congr 1
      funext w
      rw [hYg j w]
      rfl
  let Ppair : ℕ → ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) := fun j =>
    ⟨(LW j).map (fun w => (Y j w).1), inferInstance⟩
  have hpair_tend : Tendsto Ppair atTop (𝓝 L) := by
    have h := h_pair_LW.tendsto
    rw [hL_id] at h
    refine h.congr' ?_
    filter_upwards with j
    apply Subtype.ext
    rfl
  have hpair_tight := lc_isTightMeasureSet_range_of_tendsto hpair_tend
  have hmat_tight : IsTightMeasureSet (Set.range fun j => (LW j).map (Mf j)) := by
    simpa [LW, Mf] using lc_matrix_isTightMeasureSet
      (hT := hT) (hX := hX) (hint := hint) (hQ := hQ)
      (hN := hN) (hexch := hexch) (hsum := hsum) (hr := hr) (hr' := hr')
      (hB := hB)
  let Pj : ℕ → Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) := fun j => (LW j).map (Y j)
  have hfst_eq : (fun j => (Pj j).map Prod.fst) =
      fun j => (LW j).map (fun w => (Y j w).1) := by
    funext j
    dsimp [Pj]
    rw [Measure.map_map measurable_fst (hY_measurable j)]
    rfl
  have hsnd_eq : (fun j => (Pj j).map Prod.snd) = fun j => (LW j).map (Mf j) := by
    funext j
    dsimp [Pj]
    rw [Measure.map_map measurable_snd (hY_measurable j)]
    rfl
  have hprod_tight : IsTightMeasureSet (Set.range Pj) := by
    have hα : IsTightMeasureSet (Set.range fun j => (Pj j).map Prod.fst) := by
      rw [hfst_eq]
      exact hpair_tight
    have hβ : IsTightMeasureSet (Set.range fun j => (Pj j).map Prod.snd) := by
      rw [hsnd_eq]
      exact hmat_tight
    exact lc_isTightMeasureSet_prod hα hβ
  let Qseq : ℕ → ProbabilityMeasure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) := fun j => ⟨Pj j, inferInstance⟩
  have htight_prob : IsTightMeasureSet
      {x : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) |
        ∃ μ ∈ Set.range Qseq, (μ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))) = x} := by
    have hset0 : {x : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) |
        ∃ μ ∈ Set.range Qseq, (μ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))) = x} =
        Set.range (fun j => (Qseq j : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)))) := by
      ext x
      constructor
      · rintro ⟨μ, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨Qseq j, ⟨j, rfl⟩, rfl⟩
    rw [hset0]
    have hset : Set.range (fun j => (Qseq j : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)))) =
        Set.range Pj := by
      congr 1
    rw [hset]
    exact hprod_tight
  have hKcompact : IsCompact (closure (Set.range Qseq)) :=
    isCompact_closure_of_isTightMeasureSet htight_prob
  let Qlim : Measure (D 1 ℝ) := (Q : Measure (D 1 ℝ)).map vervaatD
  have : IsProbabilityMeasure Qlim := inferInstance
  have hpar_arr : TendstoInDistribution
      (fun j (x : ((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (I × I)) =>
        ((wordPath (N j) (r j) (rotatedWord minIndex x.1), x.2),
          wordCode (N j + 1) (r j) (rotatedWord minIndex x.1) 0 x.2))
      atTop
      (fun y : D 1 ℝ × (I × I) =>
        ((y.1, y.2), pathLoopDist ((a + 1) / 2) y.1 (min y.2.1 y.2.2) (max y.2.1 y.2.2)))
      (fun j => (arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ))).prod (volume : Measure (I × I)))
      (Qlim.prod (volume : Measure (I × I))) := by
    simpa [Qlim] using lc_tendstoInDistribution_wordParityCode_scaled
      hT hX hint hQ hN hexch hsum hr hr' hB ha ha0 hodd
  have hcode_close := lc_eventually_matrix_code_close hT hX hint hQ hN hexch hsum hr hr' hB
  let CodeVar : ∀ j, Wj j × (I × I) → (D 1 ℝ × (I × I)) × ℝ := fun j x =>
    ((wordPath (N j) (r j) (rotatedWord minIndex x.1.1), x.2),
      wordCode (N j + 1) (r j) (rotatedWord minIndex x.1.1) 0 x.2)
  let MatVar : ∀ j, Wj j × (I × I) → (D 1 ℝ × (I × I)) × ℝ := fun j x =>
    ((wordPath (N j) (r j) (rotatedWord minIndex x.1.1), x.2), (Mf j x.1) x.2)
  let Zpar : D 1 ℝ × (I × I) → (D 1 ℝ × (I × I)) × ℝ := fun y =>
    ((y.1, y.2), pathLoopDist ((a + 1) / 2) y.1 (min y.2.1 y.2.2) (max y.2.1 y.2.2))
  have hpar_meas : ∀ j, Measurable (fun x : ((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (I × I) =>
      ((wordPath (N j) (r j) (rotatedWord minIndex x.1), x.2),
        wordCode (N j + 1) (r j) (rotatedWord minIndex x.1) 0 x.2)) := by
    intro j
    let Ω := (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))
    have hpath : Measurable (fun x : Ω × (I × I) =>
        wordPath (N j) (r j) (rotatedWord minIndex x.1)) :=
      (measurable_of_countable (fun ω : Ω => wordPath (N j) (r j) (rotatedWord minIndex ω))).comp measurable_fst
    have hcode : Measurable (fun x : Ω × (I × I) =>
        wordCode (N j + 1) (r j) (rotatedWord minIndex x.1) 0 x.2) := by
      apply measurable_from_prod_countable_right
      intro ω
      exact lc_measurable_wordCode_zero_fixed (N j + 1) (r j) (rotatedWord minIndex ω)
    exact (hpath.prodMk measurable_snd).prodMk hcode
  have hCodeVar_tend : TendstoInDistribution CodeVar atTop Zpar
      (fun j => (LW j).prod (volume : Measure (I × I))) (Qlim.prod (volume : Measure (I × I))) := by
    refine ⟨?_, hpar_arr.aemeasurable_limit, ?_⟩
    · intro j
      have hcomp_meas : Measurable (fun x : Wj j × (I × I) => (x.1.1, x.2)) :=
        (measurable_fst.comp measurable_fst).prodMk measurable_snd
      exact ((hpar_meas j).comp hcomp_meas).aemeasurable
    · refine hpar_arr.tendsto.congr' ?_
      filter_upwards with j
      apply Subtype.ext
      let e1 : Wj j × (I × I) → ((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (I × I) :=
        fun x => (x.1.1, x.2)
      have he1_meas : Measurable e1 := (measurable_fst.comp measurable_fst).prodMk measurable_snd
      have hpush : ((LW j).prod (volume : Measure (I × I))).map e1 =
          (arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ))).prod (volume : Measure (I × I)) := by
        have hprod := (Measure.map_prod_map (LW j) (volume : Measure (I × I))
          (measurable_fst (α := ((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))))
            (β := (ℕ → ℤ))) measurable_id).symm
        have hfst : (LW j).map Prod.fst =
            arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ)) := by
          dsimp [LW]
          rw [labelledWordLaw]
          exact Measure.fst_compProd (arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ))) (labelKernel minIndex)
        rw [Measure.map_id, hfst] at hprod
        change Measure.map e1 ((LW j).prod (volume : Measure (I × I))) =
          (arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ))).prod (volume : Measure (I × I)) at hprod
        exact hprod
      let parMap : ((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (I × I) →
          (D 1 ℝ × (I × I)) × ℝ := fun y =>
        ((wordPath (N j) (r j) (rotatedWord minIndex y.1), y.2),
          wordCode (N j + 1) (r j) (rotatedWord minIndex y.1) 0 y.2)
      have hfun : parMap ∘ e1 = fun x : Wj j × (I × I) => CodeVar j x := by
        funext x
        rfl
      change ((arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ))).prod (volume : Measure (I × I))).map parMap =
        ((LW j).prod (volume : Measure (I × I))).map (fun x : Wj j × (I × I) => CodeVar j x)
      rw [← hfun, ← Measure.map_map (hpar_meas j) he1_meas, hpush]
  have hdist_mat : ∀ ε > 0, Tendsto (fun j => ((LW j).prod (volume : Measure (I × I)))
      {x | ε ≤ dist (MatVar j x) (CodeVar j x)}) atTop (𝓝 0) := by
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    by_cases htop : η = ⊤
    · filter_upwards with j
      simp [htop]
    have hηreal : 0 < η.toReal := ENNReal.toReal_pos hη.ne' htop
    have hηeq : ENNReal.ofReal η.toReal = η := ENNReal.ofReal_toReal htop
    have hclose := hcode_close (ε / 2) (by positivity) η.toReal hηreal
    filter_upwards [hclose] with j hj
    have hsub : {x : Wj j × (I × I) | ε ≤ dist (MatVar j x) (CodeVar j x)} ⊆
        {w : Wj j | ∃ z : I × I, ε / 2 < |Mf j w z -
          wordCode (N j + 1) (r j) (rotatedWord minIndex w.1) 0 z|} ×ˢ Set.univ := by
      intro x hx
      refine ⟨?_, trivial⟩
      have hdist_eq : dist (MatVar j x) (CodeVar j x) =
          |(Mf j x.1) x.2 - wordCode (N j + 1) (r j) (rotatedWord minIndex x.1.1) 0 x.2| := by
        dsimp [MatVar, CodeVar]
        simp [Prod.dist_eq, Real.dist_eq]
      refine ⟨x.2, ?_⟩
      have hx' : ε ≤ dist (MatVar j x) (CodeVar j x) := hx
      rw [← hdist_eq]
      linarith [hx', hε]
    calc
      ((LW j).prod (volume : Measure (I × I))) {x | ε ≤ dist (MatVar j x) (CodeVar j x)}
          ≤ ((LW j).prod (volume : Measure (I × I)))
              ({w : Wj j | ∃ z : I × I, ε / 2 < |Mf j w z -
                wordCode (N j + 1) (r j) (rotatedWord minIndex w.1) 0 z|} ×ˢ Set.univ) :=
            measure_mono hsub
      _ = (LW j) {w : Wj j | ∃ z : I × I, ε / 2 < |Mf j w z -
            wordCode (N j + 1) (r j) (rotatedWord minIndex w.1) 0 z|} := by
            rw [Measure.prod_prod]; simp
      _ ≤ ENNReal.ofReal η.toReal := by
            simpa [LW, Mf] using hj
      _ = η := hηeq
  have hMatVar_meas : ∀ j, Measurable (MatVar j) := by
    intro j
    have hpath : Measurable (fun x : Wj j × (I × I) =>
        wordPath (N j) (r j) (rotatedWord minIndex x.1.1)) :=
      (measurable_of_countable (fun ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) =>
        wordPath (N j) (r j) (rotatedWord minIndex ω))).comp (measurable_fst.comp measurable_fst)
    have hval : Measurable (fun x : Wj j × (I × I) => (Mf j x.1) x.2) := by
      have hMf' : Measurable (Mf j) :=
        lc_measurable_wordLooptreeMatrix (f := Prod.fst) measurable_fst
      have hpair : Measurable (fun x : Wj j × (I × I) => (Mf j x.1, x.2)) :=
        (hMf'.comp measurable_fst).prodMk measurable_snd
      exact (ContinuousEval.continuous_eval (F := C(I × I, ℝ)) (X := I × I) (Y := ℝ)).measurable.comp hpair
    exact (hpath.prodMk measurable_snd).prodMk hval
  have hMatVar_tend : TendstoInDistribution MatVar atTop Zpar
      (fun j => (LW j).prod (volume : Measure (I × I))) (Qlim.prod (volume : Measure (I × I))) :=
    lc_tendstoInDistribution_of_tendsto_measure_dist hCodeVar_tend hdist_mat
      (fun j => (hMatVar_meas j).aemeasurable)
  let Lgraph : ProbabilityMeasure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) :=
    ⟨(L : Measure (D 1 ℝ × C(I, ℝ))).map
      (fun p => (p, loopCode ((a + 1) / 2) p.1)), inferInstance⟩
  have htend : Tendsto Qseq atTop (𝓝 Lgraph) := by
    refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
    have hsubseq := hKcompact.tendsto_subseq
      (x := fun n => Qseq (ns n))
      (fun n => subset_closure ⟨ns n, rfl⟩)
    obtain ⟨M, -, χ, hχ, hlim⟩ := hsubseq
    refine ⟨χ, ?_⟩
    let mm : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) := M
    have : IsProbabilityMeasure mm := by
      change IsProbabilityMeasure (M : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)))
      infer_instance
    let Lm : Measure (D 1 ℝ × C(I, ℝ)) := L
    have hlim_fst_tend : Tendsto (fun j => (Qseq (ns (χ j))).map Prod.fst)
        atTop (𝓝 (M.map Prod.fst)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        (fun j => Qseq (ns (χ j))) M hlim continuous_fst
    have hmap_fst_Q : ∀ j, (Qseq j).map Prod.fst = Ppair j := by
      intro j
      apply ProbabilityMeasure.toMeasure_injective
      change (((LW j).map (Y j)).map Prod.fst) = (LW j).map (fun w => (Y j w).1)
      rw [Measure.map_map measurable_fst (hY_measurable j)]
      rfl
    have hpair_sub_tend : Tendsto (fun j => Ppair (ns (χ j))) atTop (𝓝 L) :=
      hpair_tend.comp (hns.comp hχ.tendsto_atTop)
    have hlim_fst_P : Tendsto (fun j => Ppair (ns (χ j))) atTop (𝓝 (M.map Prod.fst)) := by
      refine hlim_fst_tend.congr' ?_
      filter_upwards with j
      exact hmap_fst_Q (ns (χ j))
    have hMfst_prob : M.map Prod.fst = L := tendsto_nhds_unique hlim_fst_P hpair_sub_tend
    have hMfst : mm.map Prod.fst = (L : Measure (D 1 ℝ × C(I, ℝ))) := by
      simpa [mm] using congrArg (fun P : ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) => (P : Measure (D 1 ℝ × C(I, ℝ))))
        hMfst_prob
    have hLfst : (L : Measure (D 1 ℝ × C(I, ℝ))).map Prod.fst = Qlim :=
      lc_IsLabelledLaw_fst_eq hL
    have hpath_marg : mm.map (fun q : ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) => q.1.1) = Qlim := by
      calc
        mm.map (fun q : ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) => q.1.1) = (mm.map Prod.fst).map Prod.fst := by
            rw [Measure.map_map measurable_fst measurable_fst]
            rfl
        _ = (L : Measure (D 1 ℝ × C(I, ℝ))).map Prod.fst := by rw [hMfst]
        _ = Qlim := hLfst
    let F_eval : ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) × (I × I) → (D 1 ℝ × (I × I)) × ℝ := fun x =>
      ((x.1.1.1, x.2), x.1.2 x.2)
    have hF_eval_cont : Continuous F_eval := by
      refine Continuous.prodMk ?_ ?_
      · exact (continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd
      · exact (ContinuousEval.continuous_eval (F := C(I × I, ℝ)) (X := I × I) (Y := ℝ)).comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    have hQeval_eq : ∀ j, ((Qseq j : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))).prod (volume : Measure (I × I))).map F_eval =
        ((LW j).prod (volume : Measure (I × I))).map (MatVar j) := by
      intro j
      have hQ : (Qseq j : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))) = (LW j).map (Y j) := rfl
      rw [hQ]
      have hpair_meas : Measurable (fun x : Wj j × (I × I) => (Y j x.1, x.2)) :=
        ((hY_measurable j).comp measurable_fst).prodMk measurable_snd
      have hprod := Measure.map_prod_map (LW j) (volume : Measure (I × I))
        (hY_measurable j) measurable_id
      rw [Measure.map_id] at hprod
      have hprod' : ((LW j).map (Y j)).prod (volume : Measure (I × I)) =
          ((LW j).prod (volume : Measure (I × I))).map
            (fun x : Wj j × (I × I) => (Y j x.1, x.2)) := hprod
      calc
        (((LW j).map (Y j)).prod (volume : Measure (I × I))).map F_eval
            = ((((LW j).prod (volume : Measure (I × I))).map
                (fun x : Wj j × (I × I) => (Y j x.1, x.2)))).map F_eval := by
                rw [hprod']
        _ = ((LW j).prod (volume : Measure (I × I))).map
              (F_eval ∘ (fun x : Wj j × (I × I) => (Y j x.1, x.2))) := by
                rw [Measure.map_map hF_eval_cont.measurable hpair_meas]
        _ = ((LW j).prod (volume : Measure (I × I))).map (MatVar j) := by
                congr 1
    let sub : ℕ → ℕ := fun j => ns (χ j)
    let Qprod : ℕ → ProbabilityMeasure (((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) × (I × I)) := fun j =>
      ⟨(Qseq (sub j) : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))).prod (volume : Measure (I × I)), inferInstance⟩
    let Mprod : ProbabilityMeasure (((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) × (I × I)) :=
      ⟨(mm.prod (volume : Measure (I × I))), inferInstance⟩
    have hQprod_tend : Tendsto Qprod atTop (𝓝 Mprod) := by
      exact lc_tendsto_probabilityMeasure_prod_right (volume : Measure (I × I)) hlim
    let Qprob : ℕ → ProbabilityMeasure ((D 1 ℝ × (I × I)) × ℝ) := fun j =>
      (Qprod j).map F_eval
    let MprodEval : ProbabilityMeasure ((D 1 ℝ × (I × I)) × ℝ) :=
      Mprod.map F_eval
    have hLHS_tend : Tendsto Qprob atTop (𝓝 MprodEval) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Qprod Mprod hQprod_tend hF_eval_cont
    let MatProb : ℕ → ProbabilityMeasure ((D 1 ℝ × (I × I)) × ℝ) := fun j =>
      ⟨((LW (sub j)).prod (volume : Measure (I × I))).map (MatVar (sub j)), inferInstance⟩
    let Tprob : ProbabilityMeasure ((D 1 ℝ × (I × I)) × ℝ) :=
      ⟨(Qlim.prod (volume : Measure (I × I))).map Zpar, inferInstance⟩
    have hRHS_tend0 : Tendsto MatProb atTop (𝓝 Tprob) := by
      have h := hMatVar_tend.tendsto.comp (hns.comp hχ.tendsto_atTop)
      have htarget : (⟨(Qlim.prod (volume : Measure (I × I))).map Zpar, inferInstance⟩ :
          ProbabilityMeasure ((D 1 ℝ × (I × I)) × ℝ)) = Tprob := by
        apply Subtype.ext
        rfl
      rw [htarget] at h
      refine h.congr' ?_
      filter_upwards with j
      apply Subtype.ext
      rfl
    have hQeval_eq_prob : ∀ j, Qprob j = MatProb j := by
      intro j
      apply ProbabilityMeasure.toMeasure_injective
      exact hQeval_eq (sub j)
    have hRHS_tend : Tendsto Qprob atTop (𝓝 Tprob) := by
      refine hRHS_tend0.congr' ?_
      filter_upwards with j
      exact (hQeval_eq_prob j).symm
    have hMprod_eq : MprodEval = Tprob := tendsto_nhds_unique hLHS_tend hRHS_tend
    have h_graph_eq : (mm.prod (volume : Measure (I × I))).map F_eval =
        (Qlim.prod (volume : Measure (I × I))).map Zpar := by
      have h1 : (MprodEval : Measure ((D 1 ℝ × (I × I)) × ℝ)) =
          (Tprob : Measure ((D 1 ℝ × (I × I)) × ℝ)) :=
        congrArg (fun P : ProbabilityMeasure ((D 1 ℝ × (I × I)) × ℝ) =>
          (P : Measure ((D 1 ℝ × (I × I)) × ℝ))) hMprod_eq
      dsimp [MprodEval, Mprod, Tprob, ProbabilityMeasure.map] at h1
      exact h1
    let πE : ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) × (I × I) → D 1 ℝ × (I × I) := fun x => (x.1.1.1, x.2)
    let G : ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) × (I × I) → ℝ := fun x => x.1.2 x.2
    have hF_eval_eq : F_eval = fun x => (πE x, G x) := by
      funext x; rfl
    have hπE_meas : Measurable πE := by
      dsimp [πE]
      exact (continuous_fst.comp (continuous_fst.comp continuous_fst)).measurable.prodMk
        continuous_snd.measurable
    have hG_meas : Measurable G := by
      dsimp [G]
      exact (ContinuousEval.continuous_eval (F := C(I × I, ℝ)) (X := I × I) (Y := ℝ)).measurable.comp
        (((continuous_snd.comp continuous_fst).prodMk continuous_snd).measurable)
    have hπ_prod : (mm.prod (volume : Measure (I × I))).map πE =
        Qlim.prod (volume : Measure (I × I)) := by
      have hpath_meas : Measurable (fun q : ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) => q.1.1) :=
        (continuous_fst.comp continuous_fst).measurable
      have hprod := Measure.map_prod_map mm (volume : Measure (I × I))
        hpath_meas measurable_id
      rw [Measure.map_id] at hprod
      rw [hpath_marg] at hprod
      have hmapfun : Prod.map (fun q : ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) => q.1.1)
            (id : (I × I) → (I × I)) = πE := by
        funext x
        rfl
      rw [hmapfun] at hprod
      exact hprod.symm
    have hloopQ : AEMeasurable (fun f : D 1 ℝ => loopCode ((a + 1) / 2) f) Qlim := by
      have hspec := labelledLooptree_spec hT hX hint
        (Q := Qlim) (Or.inr (Or.inr ⟨(Q : Measure (D 1 ℝ)), hQ, rfl⟩))
      exact lc_aemeasurable_loopCode_of_ae_noNegJump (by linarith [ha])
        (hspec.1.mono fun f hf => hf.1)
    let L' : D 1 ℝ → C(I × I, ℝ) := hloopQ.mk (fun f => loopCode ((a + 1) / 2) f)
    have hL'_meas : Measurable L' := hloopQ.measurable_mk
    have hL'_ae : (fun f => loopCode ((a + 1) / 2) f) =ᵐ[Qlim] L' := hloopQ.ae_eq_mk
    let h' : D 1 ℝ × (I × I) → ℝ := fun y =>
      (L' y.1) (min y.2.1 y.2.2, max y.2.1 y.2.2)
    have h'_meas : Measurable h' := by
      have hminmax : Continuous (fun y : D 1 ℝ × (I × I) =>
          (min y.2.1 y.2.2, max y.2.1 y.2.2)) := by
        refine Continuous.prodMk ?_ ?_
        · exact (continuous_fst.comp continuous_snd).min (continuous_snd.comp continuous_snd)
        · exact (continuous_fst.comp continuous_snd).max (continuous_snd.comp continuous_snd)
      have hpair : Measurable (fun y : D 1 ℝ × (I × I) =>
          (L' y.1, (min y.2.1 y.2.2, max y.2.1 y.2.2))) :=
        (hL'_meas.comp measurable_fst).prodMk hminmax.measurable
      exact (ContinuousEval.continuous_eval (F := C(I × I, ℝ)) (X := I × I) (Y := ℝ)).measurable.comp hpair
    have hZpar_graph : (Qlim.prod (volume : Measure (I × I))).map Zpar =
        (Qlim.prod (volume : Measure (I × I))).map (fun y => (y, h' y)) := by
      apply Measure.map_congr
      have hspec := labelledLooptree_spec hT hX hint
        (Q := Qlim) (Or.inr (Or.inr ⟨(Q : Measure (D 1 ℝ)), hQ, rfl⟩))
      have hfst_qmp : QuasiMeasurePreserving Prod.fst
          (Qlim.prod (volume : Measure (I × I))) Qlim := by
        refine ⟨measurable_fst, ?_⟩
        have hmap : (Qlim.prod (volume : Measure (I × I))).map Prod.fst = Qlim := by
          rw [Measure.map_fst_prod]
          simp
        rw [hmap]
      filter_upwards [hfst_qmp.ae hspec.1, hfst_qmp.ae hL'_ae] with y hy hL'y
      have hloop_eq : (L' y.1) = loopCode ((a + 1) / 2) y.1 := hL'y.symm
      have hdist_eq : (pathLoopPseudometric ((a + 1) / 2) y.1).distance =
          pathLoopDist ((a + 1) / 2) y.1 := hy.2 ((a + 1) / 2) (by linarith [ha])
      change ((y.1, y.2), pathLoopDist ((a + 1) / 2) y.1
          (min y.2.1 y.2.2) (max y.2.1 y.2.2)) =
        (y, (L' y.1) (min y.2.1 y.2.2, max y.2.1 y.2.2))
      rw [hloop_eq]
      change ((y.1, y.2), pathLoopDist ((a + 1) / 2) y.1
          (min y.2.1 y.2.2) (max y.2.1 y.2.2)) =
        (y, (pathLoopPseudometric ((a + 1) / 2) y.1).distance
          (min y.2.1 y.2.2) (max y.2.1 y.2.2))
      rw [hdist_eq]
    have hgraph_eq :
        (mm.prod (volume : Measure (I × I))).map (fun x => (πE x, G x)) =
        (Qlim.prod (volume : Measure (I × I))).map (fun y => (y, h' y)) := by
      rw [← hF_eval_eq, h_graph_eq, hZpar_graph]
    have hgraph_eq' : (mm.prod (volume : Measure (I × I))).map (fun x => (πE x, G x)) =
        ((mm.prod (volume : Measure (I × I))).map πE).map (fun y => (y, h' y)) := by
      rw [hπ_prod]
      exact hgraph_eq
    have hae_G : ∀ᵐ x ∂(mm.prod (volume : Measure (I × I))), G x = h' (πE x) :=
      lc_ae_eq_of_map_prod_eq_graph hπE_meas hG_meas h'_meas hgraph_eq'
    have hae_prod : ∀ᵐ q ∂mm, ∀ᵐ z ∂(volume : Measure (I × I)),
        q.2 z = h' (q.1.1, z) := by
      refine (Measure.ae_ae_of_ae_prod hae_G).mono ?_
      intro q hq
      exact hq
    have hae_matrix : ∀ᵐ q ∂mm, q.2 =
        loopCode ((a + 1) / 2) q.1.1 := by
      have hspec := labelledLooptree_spec hT hX hint
        (Q := Qlim) (Or.inr (Or.inr ⟨(Q : Measure (D 1 ℝ)), hQ, rfl⟩))
      have hpath_qmp : QuasiMeasurePreserving (fun q : ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)) => q.1.1) mm Qlim := by
        refine ⟨(continuous_fst.comp continuous_fst).measurable, ?_⟩
        rw [hpath_marg]
      have hL'_q : ∀ᵐ q ∂mm, L' q.1.1 = loopCode ((a + 1) / 2) q.1.1 := by
        filter_upwards [hpath_qmp.ae hL'_ae] with q hq
        exact hq.symm
      have hspec_q : ∀ᵐ q ∂mm, (pathLoopPseudometric ((a + 1) / 2) q.1.1).distance =
          pathLoopDist ((a + 1) / 2) q.1.1 := by
        filter_upwards [hpath_qmp.ae hspec.1] with q hq
        exact hq.2 ((a + 1) / 2) (by linarith [ha])
      filter_upwards [hae_prod, hL'_q, hspec_q] with q hq hLq hspecq
      apply ContinuousMap.ext
      intro z
      have hcont1 : Continuous (fun z : I × I => q.2 z) := q.2.continuous
      have hcont2 : Continuous (fun z : I × I => h' (q.1.1, z)) := by
        have hminmax : Continuous (fun z : I × I =>
            (min z.1 z.2, max z.1 z.2)) :=
          (continuous_fst.min continuous_snd).prodMk (continuous_fst.max continuous_snd)
        exact (L' q.1.1).continuous.comp hminmax
      have hfun_eq : (fun z : I × I => q.2 z) =
          (fun z : I × I => h' (q.1.1, z)) :=
        Measure.eq_of_ae_eq hq hcont1 hcont2
      have hval := congrFun hfun_eq z
      rw [hval]
      change (L' q.1.1) (min z.1 z.2, max z.1 z.2) =
        (loopCode ((a + 1) / 2) q.1.1) z
      rw [hLq]
      change (pathLoopPseudometric ((a + 1) / 2) q.1.1).distance
          (min z.1 z.2) (max z.1 z.2) =
        (pathLoopPseudometric ((a + 1) / 2) q.1.1).distance z.1 z.2
      have hc := (pathLoopPseudometric ((a + 1) / 2) q.1.1).comm z.1 z.2
      rcases le_total z.1 z.2 with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, hc]
    have hfst_L_Q : QuasiMeasurePreserving Prod.fst (L : Measure (D 1 ℝ × C(I, ℝ))) Qlim := by
      refine ⟨measurable_fst, ?_⟩
      rw [hLfst]
    have hloop_L : AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) =>
        loopCode ((a + 1) / 2) p.1) (L : Measure (D 1 ℝ × C(I, ℝ))) :=
      hloopQ.comp_quasiMeasurePreserving hfst_L_Q
    let h'' : D 1 ℝ × C(I, ℝ) → C(I × I, ℝ) :=
      hloop_L.mk (fun p => loopCode ((a + 1) / 2) p.1)
    have h''_meas : Measurable h'' := hloop_L.measurable_mk
    have h''_ae : (fun p : D 1 ℝ × C(I, ℝ) => loopCode ((a + 1) / 2) p.1) =ᵐ[Lm] h'' :=
      hloop_L.ae_eq_mk
    have hqmp_fst_L : QuasiMeasurePreserving Prod.fst (mm : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)))
        (L : Measure (D 1 ℝ × C(I, ℝ))) := by
      refine ⟨measurable_fst, ?_⟩
      rw [hMfst]
    have hae_h'' : ∀ᵐ q ∂mm, q.2 = h'' q.1 := by
      filter_upwards [hae_matrix, hqmp_fst_L.ae h''_ae] with q hq hhq
      have hhq' : loopCode ((a + 1) / 2) q.1.1 = h'' q.1 := hhq
      rw [hq, hhq']
    have h_mm_graph : mm = (L : Measure (D 1 ℝ × C(I, ℝ))).map (fun p => (p, h'' p)) :=
      lc_measure_eq_graph_of_fst_ae h''_meas hMfst hae_h''
    have h_graph_congr : (L : Measure (D 1 ℝ × C(I, ℝ))).map (fun p => (p, h'' p)) =
        (L : Measure (D 1 ℝ × C(I, ℝ))).map
          (fun p => (p, loopCode ((a + 1) / 2) p.1)) := by
      apply Measure.map_congr
      filter_upwards [h''_ae] with p hp
      rw [hp]
    have hM_measure : (M : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))) = (Lgraph : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))) := by
      simpa [mm, Lgraph] using h_mm_graph.trans h_graph_congr
    have hM_eq : M = Lgraph := ProbabilityMeasure.toMeasure_injective hM_measure
    rw [hM_eq] at hlim
    exact hlim
  have hloopQ_final : AEMeasurable (fun f : D 1 ℝ => loopCode ((a + 1) / 2) f) Qlim := by
    have hspec := labelledLooptree_spec hT hX hint
      (Q := Qlim) (Or.inr (Or.inr ⟨(Q : Measure (D 1 ℝ)), hQ, rfl⟩))
    exact lc_aemeasurable_loopCode_of_ae_noNegJump (by linarith [ha])
      (hspec.1.mono fun f hf => hf.1)
  have hfst_L_Q_final : QuasiMeasurePreserving Prod.fst
      (L : Measure (D 1 ℝ × C(I, ℝ))) Qlim := by
    refine ⟨measurable_fst, ?_⟩
    rw [lc_IsLabelledLaw_fst_eq hL]
  have hloop_L_final : AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) =>
      loopCode ((a + 1) / 2) p.1) (L : Measure (D 1 ℝ × C(I, ℝ))) :=
    hloopQ_final.comp_quasiMeasurePreserving hfst_L_Q_final
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact (measurable_of_countable (Φ j)).aemeasurable
  · exact aemeasurable_id.prodMk hloop_L_final
  · refine htend.congr' ?_
    filter_upwards with j
    apply Subtype.ext
    change (LW j).map (Y j) =
      ((goodLabelledBridgeLaw (ν j) :
        Measure ((Fin (N j + 1) → ℕ) × (Fin (N j + 1) → ℤ))).map (Φ j))
    rw [h_good_eq j, Measure.map_map (measurable_of_countable (Φ j)) (hg_meas j)]
    congr 1
    funext w
    exact (hΦg j w).symm


end LevyMaps
