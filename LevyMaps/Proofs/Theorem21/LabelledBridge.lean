module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Proofs.Theorem21.GoodLabellings

/-!
# The labelled excursion of an exchangeable bridge
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical BGW.RandomMaps.LabelBridge

private lemma compProd_singleton_apply {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure α} [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ] (a : α) (b : β) :
    (μ ⊗ₘ κ) {(a, b)} = κ a {b} * μ {a} := by
  have hset : ({(a, b)} : Set (α × β)) = {a} ×ˢ {b} := by
    ext x
    simp
  rw [hset, Measure.compProd_apply_prod (measurableSet_singleton a)
    (measurableSet_singleton b), lintegral_singleton]

/-- The rotated word of an arranged row is the excursion word of the row in its new order. -/
theorem rotatedWord_minIndex_eq {n : ℕ} (ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) :
    rotatedWord minIndex ω = bridgeExcursionWord (ω.1 ∘ ω.2) := by
  funext i
  by_cases hi : i < n + 1
  · simp [rotatedWord, bridgeExcursionWord, arrangedWord, rotatePerm, minIndex, hi,
      Equiv.Perm.mul_apply]
  · simp [rotatedWord, bridgeExcursionWord, arrangedWord, hi]

/-- A row with a uniform good labelling is an arranged row with the labels of its bridges. -/
theorem goodLabelledBridgeLaw_eq_map {n : ℕ} (ν : ProbabilityMeasure (Fin (n + 1) → ℕ))
    (hexch : ∀ p : Equiv.Perm (Fin (n + 1)),
      (ν : Measure (Fin (n + 1) → ℕ)).map (fun x => x ∘ p) = (ν : Measure (Fin (n + 1) → ℕ)))
    (hsum : ∀ᵐ x ∂(ν : Measure (Fin (n + 1) → ℕ)), ∑ i, x i = n) :
    (goodLabelledBridgeLaw ν : Measure _) =
      (labelledWordLaw (ν : Measure (Fin (n + 1) → ℕ)) minIndex).map
        (fun w => (w.1.1 ∘ w.1.2, fun i : Fin (n + 1) => w.2 i)) := by
  classical
  let μ : Measure (Fin (n + 1) → ℕ) := (ν : Measure (Fin (n + 1) → ℕ))
  let Kgood : Kernel (Fin (n + 1) → ℕ) (Fin (n + 1) → ℤ) :=
    Kernel.ofFunOfCountable fun x => Measure.uniformOfFinset (goodLabellings n (bridgeExcursionWord x))
  have labelledBridgeKgoodMarkov : IsMarkovKernel Kgood := by
    constructor
    intro x
    constructor
    change Measure.uniformOfFinset (goodLabellings n (bridgeExcursionWord x)) univ = 1
    have h : (0 : Fin (n + 1) → ℤ) ∈ goodLabellings n (bridgeExcursionWord x) := by
      simp [goodLabellings, Finset.mem_Icc, Pi.le_def]
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by exact_mod_cast (Finset.card_ne_zero.mpr ⟨_, h⟩)) (by simp)
  have hgood : (goodLabelledBridgeLaw ν : Measure _) = μ ⊗ₘ Kgood := by
    change (ν : Measure (Fin (n + 1) → ℕ)) ⊗ₘ Kgood = μ ⊗ₘ Kgood
    rfl
  let F : ((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) → (Fin (n + 1) → ℕ) :=
    fun ω => ω.1 ∘ ω.2
  let res : (ℕ → ℤ) → (Fin (n + 1) → ℤ) := fun ℓ i => ℓ i
  let g : (((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) × (ℕ → ℤ)) →
      (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ) :=
    fun w => (F w.1, res w.2)
  have hFmeas : Measurable F := measurable_of_countable F
  have hresmeas : Measurable res := by
    apply measurable_pi_iff.mpr
    intro i
    exact measurable_pi_apply (i : ℕ)
  have hgmeas : Measurable g := (hFmeas.comp measurable_fst).prodMk
    (hresmeas.comp measurable_snd)
  have hexch' : (arrangedLaw μ).map F = (ν : Measure (Fin (n + 1) → ℕ)) := by
    simpa only [μ, F, arrangedLaw, Function.comp_def] using map_arrangedLaw_of_exchangeable ν hexch
  rw [hgood]
  refine Measure.ext_of_singleton ?_
  rintro ⟨y, z⟩
  let s : Set ((Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) := {ω | F ω = y}
  let t : Set (ℕ → ℤ) := res ⁻¹' {z}
  have hsm : MeasurableSet s := hFmeas (measurableSet_singleton y)
  have htm : MeasurableSet t := hresmeas (measurableSet_singleton z)
  have hmap_apply : (labelledWordLaw (ν : Measure (Fin (n + 1) → ℕ)) minIndex).map g {(y, z)} =
      (arrangedLaw μ ⊗ₘ labelKernel minIndex) (s ×ˢ t) := by
    rw [labelledWordLaw, Measure.map_apply hgmeas (measurableSet_singleton (y, z))]
    congr 1
    ext w
    simp [g, s, t, F, res, Set.mem_prod]
  rw [hmap_apply, Measure.compProd_apply_prod hsm htm]
  have hs_eq : arrangedLaw μ s = (ν : Measure (Fin (n + 1) → ℕ)) {y} := by
    have h := congrArg (fun η : Measure (Fin (n + 1) → ℕ) => η {y}) hexch'
    change (arrangedLaw μ).map F {y} = (ν : Measure (Fin (n + 1) → ℕ)) {y} at h
    rw [Measure.map_apply hFmeas (measurableSet_singleton y)] at h
    exact h
  by_cases hy : (∑ i, y i) = n
  · let c : ℝ≥0∞ := Measure.uniformOfFinset (goodLabellings n (bridgeExcursionWord y)) {z}
    have hK : Kgood y {z} = c := by
      change Measure.uniformOfFinset (goodLabellings n (bridgeExcursionWord y)) {z} = c
      rfl
    have hconst : Set.EqOn
        (fun ω => labelKernel minIndex ω t) (fun _ => c) s := by
      intro ω hω
      change labelLaw (rotatedWord minIndex ω) t = c
      rw [rotatedWord_minIndex_eq]
      have hωy : ω.1 ∘ ω.2 = y := hω
      rw [hωy]
      change labelLaw (bridgeExcursionWord y) (res ⁻¹' {z}) = c
      rw [← Measure.map_apply hresmeas (measurableSet_singleton z)]
      exact congrArg (fun η => η {z}) (map_labelLaw_eq_uniform_goodLabellings y hy)
    have hint : (∫⁻ ω in s, labelKernel minIndex ω t ∂arrangedLaw μ) =
        ∫⁻ _ in s, c ∂arrangedLaw μ := setLIntegral_congr_fun hsm hconst
    rw [hint, setLIntegral_const, hs_eq, compProd_singleton_apply, hK, mul_comm]
  · have hnullν : (ν : Measure (Fin (n + 1) → ℕ)) {y} = 0 := by
      have hbad : {y} ⊆ {x : Fin (n + 1) → ℕ | ¬ (∑ i, x i = n)} := by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        simpa using hy
      exact measure_mono_null hbad (ae_iff.mp hsum)
    have hs0 : arrangedLaw μ s = 0 := by rw [hs_eq, hnullν]
    rw [setLIntegral_measure_zero s _ hs0, compProd_singleton_apply]
    have hμy : μ {y} = 0 := hnullν
    rw [hμy, mul_zero]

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


private lemma mapLimit_sum_take_ofFn_sub_one {M : ℕ} (k : ℕ → ℕ) {i : ℕ} (hi : i ≤ M) :
    ((List.ofFn fun j : Fin M => (k j : ℤ) - 1).take i).sum = wordWalk k i := by
  induction i with
  | zero => simp [wordWalk]
  | succ i ih =>
      have hiM : i < M := Nat.lt_of_succ_le hi
      have hprev := ih (Nat.le_of_succ_le hi)
      have hget : (List.ofFn fun j : Fin M => (k j : ℤ) - 1)[i]? =
          some ((k i : ℤ) - 1) := by
        rw [List.getElem?_eq_getElem (by simpa using hiM)]
        simp
      calc
        ((List.ofFn fun j : Fin M => (k j : ℤ) - 1).take (i + 1)).sum
            = ((List.ofFn fun j : Fin M => (k j : ℤ) - 1).take i).sum +
                ((k i : ℤ) - 1) := by
              rw [List.take_add_one, hget, Option.toList_some, List.sum_append,
                List.sum_singleton]
        _ = wordWalk k i + ((k i : ℤ) - 1) := by rw [hprev]
        _ = wordWalk k (i + 1) := by
              rw [wordWalk, wordWalk, Finset.sum_range_succ]

private lemma mapLimit_wordLabel_at_size_eq_zero {M : ℕ} {k : ℕ → ℕ}
    (hk : BGW.IsTreeExcursion (List.ofFn fun i : Fin M => (k i : ℤ) - 1))
    (β : ∀ i, LabelBridge (k i)) : wordLabel k β M = 0 := by
  have hwalkM : wordWalk k M = -1 := by
    rw [← mapLimit_sum_take_ofFn_sub_one (M := M) k (le_refl M)]
    have htake : (List.ofFn fun i : Fin M => (k i : ℤ) - 1).take M =
        List.ofFn fun i : Fin M => (k i : ℤ) - 1 := by
      apply List.take_of_length_le
      simp
    rw [htake]
    exact hk.2.1
  have hres : ∀ i < M, wordResidual k i M = 0 := by
    intro i hi
    apply wordResidual_eq_zero
    intro hcon
    have hinf : wordInf k (i + 1) M ≤ wordWalk k M := by
      rw [wordInf]
      exact Finset.inf'_le (wordWalk k) (Finset.mem_insert_self M (Finset.Icc (i + 1) M))
    have hnonneg : 0 ≤ wordWalk k i := by
      rw [← mapLimit_sum_take_ofFn_sub_one (M := M) k hi.le]
      exact hk.2.2 i (by simpa using hi)
    have hle := hcon.2
    omega
  unfold wordLabel
  apply Finset.sum_eq_zero
  intro i hi
  have hiM : i < M := Finset.mem_range.mp hi
  have hri := hres i hiM
  have hidx : (⟨k i - wordResidual k i M, by
      have := wordResidual_le k i M; omega⟩ : Fin (k i + 1)) = Fin.last (k i) := by
    ext
    simp [hri]
  change ((β i).value ⟨k i - wordResidual k i M, _⟩ : ℤ) = 0
  rw [hidx]
  exact (β i).finish

private lemma mapLimit_finRotate_val {n : ℕ} (i : Fin n) :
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

private lemma mapLimit_finRotate_pow_val (n m : ℕ) (i : Fin n) :
    ((finRotate n ^ m) i : ℕ) = ((i : ℕ) + m) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, mapLimit_finRotate_val, ih]
      rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma mapLimit_rotate_ofFn_sub_one {M : ℕ} (x : Fin M → ℕ) (p : Equiv.Perm (Fin M))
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
      simp only [mapLimit_finRotate_pow_val]
    simp only [rotatePerm, Equiv.Perm.mul_apply, hfin, arrangedWord, hkM, dite_eq_left]

private lemma mapLimit_wordLabel_last_eq_zero {M : ℕ} (x : Fin M → ℕ)
    (p : Equiv.Perm (Fin M)) (hx : ∑ i, x i + 1 = M)
    (β : ∀ i, LabelBridge (arrangedWord x (rotatePerm p (minIndex x p)) i)) :
    wordLabel (arrangedWord x (rotatePerm p (minIndex x p))) β M = 0 := by
  let X : List ℤ := BGW.stepWord fun i : Fin M => x (p i)
  have hX : X ∈ BGW.bridgeWords M := by
    apply (BGW.stepWord_mem_bridgeWords_iff (fun i : Fin M => x (p i))).mpr
    change (∑ i : Fin M, x (p i)) + 1 = M
    rw [Equiv.sum_comp p (fun i : Fin M => x i)]
    exact hx
  have his : BGW.IsTreeExcursion (X.rotate (vervaatIndex X)) :=
    BGW.Skorokhod.isTreeExcursion_rotate_vervaatIndex hX
  have hrot := mapLimit_rotate_ofFn_sub_one x p (vervaatIndex X)
  have his' : BGW.IsTreeExcursion
      (List.ofFn fun i : Fin M =>
        (arrangedWord x (rotatePerm p (vervaatIndex X)) i : ℤ) - 1) := by
    rw [← hrot]
    exact his
  have hk' : BGW.IsTreeExcursion
      (List.ofFn fun i : Fin M =>
        (arrangedWord x (rotatePerm p (minIndex x p)) i : ℤ) - 1) := by
    simpa only [minIndex, X, BGW.stepWord] using his'
  exact mapLimit_wordLabel_at_size_eq_zero hk' β


private lemma mapLimit_ae_labelLaw_last_eq_zero {M : ℕ} (x : Fin M → ℕ)
    (p : Equiv.Perm (Fin M)) (hx : ∑ i, x i + 1 = M) :
    ∀ᵐ y ∂labelLaw (rotatedWord minIndex (x, p)), y M = 0 := by
  unfold labelLaw
  rw [ae_map_iff (measurable_wordLabel _).aemeasurable
    (by
      change MeasurableSet ((fun y : ℕ → ℤ => y M) ⁻¹' ({0} : Set ℤ))
      exact (measurableSet_singleton (0 : ℤ)).preimage (measurable_pi_apply M))]
  exact Filter.Eventually.of_forall fun β => mapLimit_wordLabel_last_eq_zero x p hx β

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

private noncomputable def bridgeClock (n : ℕ) (hn : 0 < n) : TimeChange (1 : ℝ) :=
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
  let τ : TimeChange (1 : ℝ) := bridgeClock n hn
  have hdisp : (⨆ t : Set.Icc (0 : ℝ) 1,
      |((τ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|) ≤ 2 / ((n : ℝ) + 1) :=
    ciSup_le fun t => bridgeClock_abs_sub_le hn t
  have hpath : (⨆ t : Set.Icc (0 : ℝ) 1,
      dist (bridgePath n r (fun i : Fin (n + 1) => (s i : ℤ) - 1) t)
        (arrangedPath r ω (τ t))) ≤
      (|(((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
        |(((s n : ℤ) - 1 : ℤ) : ℝ)|) / r := by
    refine ciSup_le fun t => ?_
    let k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
    let k' : ℕ := ⌊((n + 1 : ℕ) : ℝ) * ((τ t : Set.Icc (0 : ℝ) 1) : ℝ)⌋₊
    have hBP : bridgePath n r (fun i : Fin (n + 1) => (s i : ℤ) - 1) t =
        (wordWalk s k : ℝ) / r := by
      have hb := bridgePath_arrangedWord_apply r ω t
      change bridgePath n r (fun i : Fin (n + 1) => (s i : ℤ) - 1) t = _
      simpa [s, k] using hb
    have hAP : arrangedPath r ω (τ t) = (wordWalk s k' : ℝ) / r := by
      change (wordWalk s ⌊((n + 1 : ℕ) : ℝ) * ((τ t : Set.Icc (0 : ℝ) 1) : ℝ)⌋₊ : ℝ) / r = _
      rfl
    have hdist_eq : dist ((wordWalk s k : ℝ) / r) ((wordWalk s k' : ℝ) / r) =
        |(wordWalk s k : ℝ) - (wordWalk s k' : ℝ)| / r := by
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hr]
    rw [hBP, hAP, hdist_eq]
    by_cases hle : (t : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ)
    · have hmul : ((n + 1 : ℕ) : ℝ) * ((τ t : Set.Icc (0 : ℝ) 1) : ℝ) =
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
      have hmul : ((n + 1 : ℕ) : ℝ) * ((τ t : Set.Icc (0 : ℝ) 1) : ℝ) =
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
      max (⨆ t : Set.Icc (0 : ℝ) 1, |((τ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|)
        (⨆ t : Set.Icc (0 : ℝ) 1,
          dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1) t)
            (arrangedPath r ω (τ t))) := by
    rw [dist_eq_j1Dist]
    exact j1Dist_le_timeChange_cost zero_le_one _ _ τ
  calc
    dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1))
        (arrangedPath r ω)
        ≤ max (⨆ t : Set.Icc (0 : ℝ) 1, |((τ t : Set.Icc (0 : ℝ) 1) : ℝ) - (t : ℝ)|)
            (⨆ t : Set.Icc (0 : ℝ) 1,
              dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1) t)
                (arrangedPath r ω (τ t))) := hdist
    _ ≤ 2 / ((n : ℝ) + 1) +
          (|(((arrangedWord ω.1 ω.2 (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
            |(((arrangedWord ω.1 ω.2 n : ℤ) - 1 : ℤ) : ℝ)|) / r := by
          apply max_le
          · exact hdisp.trans (le_add_of_nonneg_right hB_nonneg)
          · have hpath' : (⨆ t : Set.Icc (0 : ℝ) 1,
                dist (bridgePath n r (fun i : Fin (n + 1) => (arrangedWord ω.1 ω.2 i : ℤ) - 1) t)
                  (arrangedPath r ω (τ t))) ≤
                (|(((s (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
                  |(((s n : ℤ) - 1 : ℤ) : ℝ)|) / r := hpath
            exact hpath'.trans (le_add_of_nonneg_left hA_nonneg)


private lemma bridgePath_eq_wordPath (n : ℕ) (r : ℝ) (k : ℕ → ℕ) :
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
    exact sum_fin_filter_lt_eq_sum_range_int (m := n + 1) (Nat.le_succ_of_le hk)
      (fun j => ((k j : ℤ) - 1))
  rw [hsum]

private lemma isTreeExcursion_rotatedWord_steps {M : ℕ} (x : Fin M → ℕ)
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
  have hrot := mapLimit_rotate_ofFn_sub_one x p (vervaatIndex X)
  have his' : BGW.IsTreeExcursion
      (List.ofFn fun i : Fin M =>
        (arrangedWord x (rotatePerm p (vervaatIndex X)) i : ℤ) - 1) := by
    rw [← hrot]
    exact his
  simpa only [rotatedWord, minIndex, X, BGW.stepWord] using his'

private lemma dist_wordPath_rotated_succ_le {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (x : Fin (n + 1) → ℕ) (p : Equiv.Perm (Fin (n + 1)))
    (hx : ∑ i, x i + 1 = n + 1) :
    dist (wordPath n r (rotatedWord minIndex (x, p)))
      (wordPath (n + 1) r (rotatedWord minIndex (x, p))) ≤
      2 / ((n : ℝ) + 1) + 2 / r := by
  let q : Equiv.Perm (Fin (n + 1)) := rotatePerm p (minIndex x p)
  have harr : arrangedWord x q = rotatedWord minIndex (x, p) := rfl
  have htree : BGW.IsTreeExcursion
      (List.ofFn fun i : Fin (n + 1) => (rotatedWord minIndex (x, p) i : ℤ) - 1) :=
    isTreeExcursion_rotatedWord_steps x p hx
  have hbound := dist_bridgePath_arrangedPath_le hn hr (ω := (x, q))
  have hbridge : bridgePath n r (fun i : Fin (n + 1) =>
      (arrangedWord x q i : ℤ) - 1) = wordPath n r (rotatedWord minIndex (x, p)) := by
    rw [harr, bridgePath_eq_wordPath]
  have hpath : arrangedPath r (x, q) = wordPath (n + 1) r (rotatedWord minIndex (x, p)) := by
    change wordPath (n + 1) r (arrangedWord x q) = _
    rw [harr]
  rw [hbridge, hpath] at hbound
  let L := List.ofFn fun i : Fin (n + 1) =>
    (rotatedWord minIndex (x, p) i : ℤ) - 1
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
  have hpenAbs : |L[n - 1]'hltPen| ≤ 1 := by
    exact abs_le.mpr ⟨by omega, hpenLe⟩
  have hlastVal : L[n]'hltLast =
      ((rotatedWord minIndex (x, p) n : ℤ) - 1) := by
    simp only [L, List.getElem_ofFn]
  have hpenVal : L[n - 1]'hltPen =
      ((rotatedWord minIndex (x, p) (n - 1) : ℤ) - 1) := by
    simp only [L, List.getElem_ofFn]
  have hlastReal : |(((rotatedWord minIndex (x, p) n : ℤ) - 1 : ℤ) : ℝ)| ≤ 1 := by
    rw [← hlastVal, ← Int.cast_abs]
    exact_mod_cast hlastAbs
  have hpenReal : |(((rotatedWord minIndex (x, p) (n - 1) : ℤ) - 1 : ℤ) : ℝ)| ≤ 1 := by
    rw [← hpenVal, ← Int.cast_abs]
    exact_mod_cast hpenAbs
  refine hbound.trans ?_
  have hnum : |(((rotatedWord minIndex (x, p) (n - 1) : ℤ) - 1 : ℤ) : ℝ)| +
      |(((rotatedWord minIndex (x, p) n : ℤ) - 1 : ℤ) : ℝ)| ≤ 2 := by
    linarith
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hnum hr.le)

private lemma gridPath_succ_sub_gridPath_le {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) {ω δ : ℝ}
    (hω : 0 ≤ ω) (hδ : 2 / ((n : ℝ) + 1) ≤ δ)
    (hmod : ∀ s t : I, dist s t ≤ δ →
      |gridPath (n + 1) x s - gridPath (n + 1) x t| ≤ ω) :
    ∀ t : I, |gridPath (n + 1) x t - gridPath n x t| ≤ 3 * ω := by
  intro t
  let m : ℕ := n + 1
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let pt : (i : ℕ) → i ≤ m → I := fun i hi =>
    ⟨(i : ℝ) / (m : ℝ), div_nonneg (Nat.cast_nonneg i) hmR.le,
      (div_le_one hmR).mpr (by exact_mod_cast hi)⟩
  have hstep : ∀ i < m, |x (i + 1) - x i| ≤ ω := by
    intro i hi
    have hA1 := gridPath_div hm x (pt i (by omega)) rfl
    have hA2 := gridPath_div hm x (pt (i + 1) (by omega)) rfl
    have hdist : dist (pt i (by omega)) (pt (i + 1) (by omega)) ≤ δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hval : (pt i (by omega) : ℝ) - (pt (i + 1) (by omega) : ℝ) =
          -1 / (m : ℝ) := by
        dsimp [pt]
        field_simp [hmR.ne']
        push_cast
        ring
      rw [hval]
      have hposm : (0 : ℝ) < 1 / (m : ℝ) := by positivity
      have habs : |-1 / (m : ℝ)| = 1 / (m : ℝ) := by
        rw [show (-1 / (m : ℝ)) = -(1 / (m : ℝ)) by ring, abs_neg, abs_of_pos hposm]
      rw [habs]
      have h1 : 1 / (m : ℝ) ≤ 2 / (m : ℝ) := by
        gcongr
        norm_num
      have hδ' : 2 / (m : ℝ) ≤ δ := by simpa [m] using hδ
      exact h1.trans hδ'
    have h := hmod (pt i (by omega)) (pt (i + 1) (by omega)) hdist
    rw [hA1, hA2] at h
    simpa [abs_sub_comm] using h
  have floor_mem : ∀ z : I, ⌊(m : ℝ) * (z : ℝ)⌋₊ ≤ m := by
    intro z
    have h1 : (m : ℝ) * (z : ℝ) ≤ (m : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left z.2.2 hmR.le
    have hfl := Nat.floor_mono h1
    simpa using hfl
  let l : ℕ := ⌊(m : ℝ) * (t : ℝ)⌋₊
  let k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl_le : l ≤ m := floor_mem t
  have hk_le : k ≤ n := by
    have h1 : (n : ℝ) * (t : ℝ) ≤ n := by
      calc
        (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left t.2.2 hnR.le
        _ = n := mul_one _
    simpa [k] using Nat.floor_mono h1
  have hk_le_real : (k : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
    Nat.floor_le (mul_nonneg hnR.le t.2.1)
  have hk_lt_real : (n : ℝ) * (t : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl_le_real : (l : ℝ) ≤ (m : ℝ) * (t : ℝ) :=
    Nat.floor_le (mul_nonneg hmR.le t.2.1)
  have hl_lt_real : (m : ℝ) * (t : ℝ) < (l : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_le_l : k ≤ l := by
    have h : (k : ℝ) < (l : ℝ) + 1 := by
      have hmval : (m : ℝ) * (t : ℝ) = (n : ℝ) * (t : ℝ) + (t : ℝ) := by
        dsimp [m]
        push_cast
        ring
      nlinarith [t.2.1]
    have h' : k < l + 1 := by exact_mod_cast h
    omega
  have hl_le_k1 : l ≤ k + 1 := by
    have h : (l : ℝ) < (k : ℝ) + 2 := by
      have hmval : (m : ℝ) * (t : ℝ) = (n : ℝ) * (t : ℝ) + (t : ℝ) := by
        dsimp [m]
        push_cast
        ring
      nlinarith [t.2.2]
    have h' : l < k + 2 := by exact_mod_cast h
    omega
  have hxlk : |x l - x k| ≤ ω := by
    have hcases : l = k ∨ l = k + 1 := by omega
    rcases hcases with hlk | hlk
    · rw [hlk]
      simpa using hω
    · have hst := hstep k (by omega)
      simpa [hlk, abs_sub_comm] using hst
  have hA_bound : |gridPath m x t - x l| ≤ ω := by
    refine abs_gridPath_sub_le hm x t (x l) ?_
    intro i hi hclose
    have hih : i = l ∨ i = l + 1 := by
      rw [abs_lt] at hclose
      have hlt2 : (i : ℝ) < (l : ℝ) + 2 := by linarith [hl_le_real, hclose.2]
      have hge : l ≤ i := by
        have : (l : ℝ) < (i : ℝ) + 1 := by linarith [hl_le_real, hclose.1]
        have h' : l < i + 1 := by exact_mod_cast this
        omega
      have hlt : i < l + 2 := by exact_mod_cast hlt2
      omega
    rcases hih with hil | hil
    · rw [hil, sub_self, abs_zero]
      exact hω
    · have hst := hstep l (by omega)
      rw [hil]
      exact hst
  have hB_bound : |gridPath n x t - x k| ≤ ω := by
    refine abs_gridPath_sub_le hn x t (x k) ?_
    intro i hi hclose
    have hkl_le_real : (k : ℝ) ≤ (n : ℝ) * (t : ℝ) := hk_le_real
    have hkl_lt_real : (n : ℝ) * (t : ℝ) < (k : ℝ) + 1 := hk_lt_real
    have hih : i = k ∨ i = k + 1 := by
      rw [abs_lt] at hclose
      have hlt2 : (i : ℝ) < (k : ℝ) + 2 := by linarith [hkl_le_real, hclose.2]
      have hge : k ≤ i := by
        have : (k : ℝ) < (i : ℝ) + 1 := by linarith [hkl_le_real, hclose.1]
        have h' : k < i + 1 := by exact_mod_cast this
        omega
      have hlt : i < k + 2 := by exact_mod_cast hlt2
      omega
    rcases hih with hik | hik
    · rw [hik, sub_self, abs_zero]
      exact hω
    · have hst := hstep k (by omega)
      rw [hik]
      exact hst
  have htri : |gridPath m x t - gridPath n x t| ≤
      |gridPath m x t - x l| + |x l - x k| + |x k - gridPath n x t| := by
    calc
      |gridPath m x t - gridPath n x t|
          = |(gridPath m x t - x l) + (x l - x k) + (x k - gridPath n x t)| := by
            congr 1
            ring
      _ ≤ |(gridPath m x t - x l) + (x l - x k)| + |x k - gridPath n x t| :=
            abs_add_le _ _
      _ ≤ |gridPath m x t - x l| + |x l - x k| + |x k - gridPath n x t| := by
            gcongr
            exact abs_add_le _ _
  have hB' : |x k - gridPath n x t| ≤ ω := by
    simpa [abs_sub_comm] using hB_bound
  change |gridPath m x t - gridPath n x t| ≤ 3 * ω
  linarith

private lemma labelLaw_rotated_last_zero {M : ℕ} (x : Fin M → ℕ)
    (p : Equiv.Perm (Fin M)) (hx : ∑ i, x i + 1 = M) :
    labelLaw (rotatedWord minIndex (x, p)) {z : ℕ → ℤ | z M = 0} = 1 := by
  have hmeas : MeasurableSet {z : ℕ → ℤ | z M = 0} :=
    (measurableSet_singleton (0 : ℤ)).preimage (measurable_pi_apply M)
  unfold labelLaw
  rw [Measure.map_apply (measurable_wordLabel _) hmeas]
  have hpre : (fun (β : ∀ i, LabelBridge (rotatedWord minIndex (x, p) i))
      (b : ℕ) => wordLabel (rotatedWord minIndex (x, p)) β b) ⁻¹'
      {z : ℕ → ℤ | z M = 0} = Set.univ := by
    ext β
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    simpa only [rotatedWord] using mapLimit_wordLabel_last_eq_zero x p hx β
  rw [hpre, measure_univ]

private lemma labelledWordLaw_last_zero_ae {M : ℕ} (ν : Measure (Fin M → ℕ))
    [IsProbabilityMeasure ν]
    (hsum : ∀ᵐ x ∂ν, ∑ i, x i + 1 = M) :
    ∀ᵐ w ∂labelledWordLaw ν minIndex, w.2 M = 0 := by
  have hmeas : MeasurableSet {z : ℕ → ℤ | z M = 0} :=
    (measurableSet_singleton (0 : ℤ)).preimage (measurable_pi_apply M)
  have hmeasBad : MeasurableSet
      {w : ((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ) | w.2 M ≠ 0} :=
    (hmeas.compl).preimage measurable_snd
  rw [ae_iff, labelledWordLaw, Measure.compProd_apply hmeasBad]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsum] with a ha
  change labelLaw (rotatedWord minIndex a) {z : ℕ → ℤ | z M ≠ 0} = 0
  have hgood := labelLaw_rotated_last_zero a.1 a.2 ha
  have hcomp := measure_compl hmeas (measure_ne_top (labelLaw (rotatedWord minIndex a)) _)
  rw [hgood, measure_univ, tsub_self] at hcomp
  have hset : {z : ℕ → ℤ | z M ≠ 0} = {z : ℕ → ℤ | z M = 0}ᶜ := by
    ext z
    simp
  rw [hset]
  exact hcomp


private lemma bridgePath_arrangedWord_eq {n : ℕ} {r : ℝ}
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
    refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : (i : ℕ) < n + 1 := i.2
    simp [arrangedWord, hlt]
  rw [hsumEq]

private lemma gridPath_congr_lt {n : ℕ} (f g : ℕ → ℝ) (h : ∀ i ≤ n, f i = g i) :
    gridPath n f = gridPath n g := by
  apply ContinuousMap.ext
  intro t
  change (∑ i ∈ Finset.range (n + 1), gridWeight n i t * f i) =
    ∑ i ∈ Finset.range (n + 1), gridWeight n i t * g i
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

private lemma tendsto_measure_dist_wordPath_rotated_succ_zero
    {N : ℕ → ℕ} {ν : ∀ j, Measure (Fin (N j + 1) → ℕ)}
    [∀ j, IsProbabilityMeasure (ν j)] {r : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hrpos : ∀ j, 0 < r j) (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i = N j) :
    ∀ ε > 0, Tendsto
      (fun j => labelledWordLaw (ν j) minIndex
        {w | ε ≤ dist (wordPath (N j) (r j) (rotatedWord minIndex w.1))
          (wordPath (N j + 1) (r j) (rotatedWord minIndex w.1))})
      atTop (𝓝 0) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_cases htop : η = ⊤
  · exact Eventually.of_forall fun j => by simp [htop]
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
  filter_upwards [hbound_ev, hN.eventually (eventually_gt_atTop 0)] with j hb hjpos
  have hgood_ae : ∀ᵐ w ∂labelledWordLaw (ν j) minIndex, ∑ i, w.1.1 i = N j := by
    have harr : ∀ᵐ ω ∂arrangedLaw (ν j), ∑ i, ω.1 i = N j := by
      dsimp [arrangedLaw]
      exact Measure.quasiMeasurePreserving_fst.ae (hsum j)
    have hmp : MeasurePreserving Prod.fst (labelledWordLaw (ν j) minIndex)
        (arrangedLaw (ν j)) := by
      refine ⟨measurable_fst, ?_⟩
      rw [labelledWordLaw]
      exact Measure.fst_compProd _ _
    exact hmp.quasiMeasurePreserving.ae harr
  have hbadmeas :
      labelledWordLaw (ν j) minIndex {w | ¬ (∑ i, w.1.1 i = N j)} = 0 :=
    ae_iff.mp hgood_ae
  let W := ((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)
  have hsub : {w : W | ε ≤ dist (wordPath (N j) (r j) (rotatedWord minIndex w.1))
        (wordPath (N j + 1) (r j) (rotatedWord minIndex w.1))} ⊆
      {w : W | ¬ (∑ i, w.1.1 i = N j)} := by
    intro w hw hsumw
    have hx : ∑ i, w.1.1 i + 1 = N j + 1 := by omega
    have hboundw := dist_wordPath_rotated_succ_le hjpos (hrpos j) w.1.1 w.1.2 hx
    have hb' : 2 / ((N j : ℝ) + 1) + 2 / r j < ε := by
      simpa [Nat.cast_add, Nat.cast_one] using hb
    have hlt : dist (wordPath (N j) (r j) (rotatedWord minIndex w.1))
        (wordPath (N j + 1) (r j) (rotatedWord minIndex w.1)) < ε :=
      lt_of_le_of_lt hboundw hb' 
    exact not_lt_of_ge hw hlt
  have hzero : labelledWordLaw (ν j) minIndex
      {w : W | ε ≤ dist (wordPath (N j) (r j) (rotatedWord minIndex w.1))
        (wordPath (N j + 1) (r j) (rotatedWord minIndex w.1))} = 0 :=
    measure_mono_null hsub hbadmeas
  rw [hzero]
  exact bot_le

private lemma tendsto_measure_dist_gridPath_succ_zero
    {N : ℕ → ℕ} {ν : ∀ j, Measure (Fin (N j + 1) → ℕ)}
    [∀ j, IsProbabilityMeasure (ν j)] {r : ℕ → ℝ}
    {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (hpath : TendstoInDistribution
      (fun j (ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) =>
        wordPath (N j + 1) (r j) (rotatedWord minIndex ω))
      atTop (fun f : D 1 ℝ => f) (fun j => arrangedLaw (ν j)) Q) :
    ∀ ε > 0, Tendsto
      (fun j => labelledWordLaw (ν j) minIndex
        {w | ε ≤ dist
          (gridPath (N j) fun i => (w.2 i : ℝ) / √(2 * r j))
          (gridPath (N j + 1) fun i => (w.2 i : ℝ) / √(2 * r j))})
      atTop (𝓝 0) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_cases htop : η = ⊤
  · exact Eventually.of_forall fun j => by simp [htop]
  let e := η.toReal
  have hepos : 0 < e := ENNReal.toReal_pos hη.ne' htop
  have hM : Tendsto (fun j => N j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hN
  have hsumM : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j + 1 := by
    intro j
    filter_upwards [hsum j] with x hx
    omega
  obtain ⟨δ, hδpos, hδev⟩ := exists_eventually_measure_gridPath_modulus
    (N := fun j => N j + 1) (r := r) (ν := ν) hM hr hsumM hbdd
    (fun j => minIndex) hpath (ε := ε / 6) (by positivity) (η := e) hepos
  have hN1real : Tendsto (fun j : ℕ => ((N j + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  have htwo : Tendsto (fun j : ℕ => 2 / ((N j + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hN1real
  have hδevent : ∀ᶠ j in atTop, 2 / ((N j + 1 : ℕ) : ℝ) ≤ δ := by
    filter_upwards [htwo.eventually (gt_mem_nhds hδpos)] with j hj
    exact hj.le
  filter_upwards [hδev, hδevent, hN.eventually (eventually_gt_atTop 0)] with j hmodj hδj hjpos
  let W := ((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) × (ℕ → ℤ)
  let x : (ℕ → ℤ) → ℕ → ℝ := fun ℓ i => (ℓ i : ℝ) / √(2 * r j)
  have hsub : {w : W | ε ≤ dist (gridPath (N j) (x w.2))
        (gridPath (N j + 1) (x w.2))} ⊆
      {w : W | ∃ s t : I, dist s t ≤ δ ∧
        ε / 6 < |gridPath (N j + 1) (x w.2) s - gridPath (N j + 1) (x w.2) t|} := by
    intro w hw
    by_contra hnot
    have hmodw : ∀ s t : I, dist s t ≤ δ →
        |gridPath (N j + 1) (x w.2) s - gridPath (N j + 1) (x w.2) t| ≤ ε / 6 := by
      intro s t hst
      exact le_of_not_gt fun hgt => hnot ⟨s, t, hst, hgt⟩
    have hδj' : 2 / ((N j : ℝ) + 1) ≤ δ := by
      simpa [Nat.cast_add, Nat.cast_one] using hδj
    have hpw := gridPath_succ_sub_gridPath_le hjpos (x w.2)
      (by positivity : 0 ≤ ε / 6) hδj' hmodw
    have hdistlt : dist (gridPath (N j) (x w.2)) (gridPath (N j + 1) (x w.2)) < ε := by
      rw [ContinuousMap.dist_lt_iff_of_nonempty]
      intro t
      rw [Real.dist_eq]
      have hpt := hpw t
      have hswap : |gridPath (N j) (x w.2) t - gridPath (N j + 1) (x w.2) t| ≤ ε / 2 := by
        rw [abs_sub_comm]
        calc
          |gridPath (N j + 1) (x w.2) t - gridPath (N j) (x w.2) t|
              ≤ 3 * (ε / 6) := hpt
          _ = ε / 2 := by ring
      linarith
    exact not_lt_of_ge hw hdistlt
  have hmeasure : labelledWordLaw (ν j) minIndex
      {w : W | ε ≤ dist (gridPath (N j) (x w.2)) (gridPath (N j + 1) (x w.2))} ≤ η := by
    calc
      labelledWordLaw (ν j) minIndex
          {w : W | ε ≤ dist (gridPath (N j) (x w.2)) (gridPath (N j + 1) (x w.2))}
          ≤ labelledWordLaw (ν j) minIndex
              {w : W | ∃ s t : I, dist s t ≤ δ ∧
                ε / 6 < |gridPath (N j + 1) (x w.2) s - gridPath (N j + 1) (x w.2) t|} :=
            measure_mono hsub
      _ ≤ ENNReal.ofReal e := hmodj
      _ = η := by simp [e, ENNReal.ofReal_toReal htop]
  simpa [x] using hmeasure

section Arrays

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
  {N : ℕ → ℕ} {ν : ∀ j : ℕ, ProbabilityMeasure (Fin (N j + 1) → ℕ)} {r : ℕ → ℝ}

/-- Theorem 2.1(1) along any sizes that tend to infinity. -/
theorem labelledBridge_converges_array (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hN : Tendsto N atTop atTop)
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) = (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hsum : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)), ∑ i, x i = N j)
    (hr : ∀ j, 0 < r j) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _)) :
    TendstoInDistribution
      (fun j (p : (Fin (N j + 1) → ℕ) × (Fin (N j + 1) → ℤ)) =>
        (bridgePath (N j) (r j) (fun i => (bridgeExcursionWord p.1 i : ℤ) - 1),
          gridPath (N j) fun i => if hi : i < N j + 1 then (p.2 ⟨i, hi⟩ : ℝ) / √(2 * r j) else 0))
      atTop id (fun j => (goodLabelledBridgeLaw (ν j) : Measure _)) (L : Measure _) := by
  classical
  let M : ℕ → ℕ := fun j => N j + 1
  let row : ∀ j, Measure (Fin (M j) → ℕ) := fun j =>
    (ν j : Measure (Fin (N j + 1) → ℕ))
  have hM : Tendsto M atTop atTop := by
    simpa [M, Function.comp_def] using (tendsto_add_atTop_nat 1).comp hN
  have hsumM : ∀ j, ∀ᵐ x ∂row j, ∑ i, x i + 1 = M j := by
    intro j
    filter_upwards [hsum j] with x hx
    simpa [M] using congrArg (fun k : ℕ => k + 1) hx
  have hB' : TendstoInDistribution
      (fun j (ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) =>
        bridgePath (N j) (r j) fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)
      atTop id (fun j => arrangedLaw (row j)) (Q : Measure _) := by
    refine ⟨?_, hB.aemeasurable_limit, ?_⟩
    · intro j
      exact (measurable_of_countable (fun ω : (Fin (N j + 1) → ℕ) ×
        Equiv.Perm (Fin (N j + 1)) =>
          bridgePath (N j) (r j) fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)).aemeasurable
    · have hmap_bridge : ∀ j,
          (arrangedLaw (row j)).map (fun ω : (Fin (N j + 1) → ℕ) ×
            Equiv.Perm (Fin (N j + 1)) =>
              bridgePath (N j) (r j) fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) =
          (row j).map (fun x : Fin (N j + 1) → ℕ =>
            bridgePath (N j) (r j) fun i => (x i : ℤ) - 1) := by
        intro j
        have hfun : (fun ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) =>
            bridgePath (N j) (r j) fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) =
            (fun x : Fin (N j + 1) → ℕ =>
              bridgePath (N j) (r j) fun i => (x i : ℤ) - 1) ∘
              (fun ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) =>
                ω.1 ∘ ω.2) := by
          funext ω
          rw [Function.comp_apply, bridgePath_arrangedWord_eq]
        rw [hfun, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
        congr 1
        simpa only [row, Function.comp_def] using map_arrangedLaw_of_exchangeable (ν j) (hexch j)
      refine hB.tendsto.congr' ?_
      filter_upwards with j
      apply Subtype.ext
      exact (hmap_bridge j).symm
  have hrot := IsBridgeLaw.tendstoInDistribution_rotatedPaths
    (N := N) (r := r) (ν := row) hT hX hint hQ hN hr hr' hsumM hB' 
  have hbdd := hrot.2.1
  have hpathRot := hrot.2.2
  have hjumpQ : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), NoNegJump (vervaatD f) :=
    hQ.ae_noNegJump_vervaatD hT hX hint
  have hjump : ∀ᵐ f ∂((Q : Measure (D 1 ℝ)).map vervaatD), NoNegJump f :=
    (ae_map_iff measurable_vervaatD.aemeasurable measurableSet_noNegJump).mpr hjumpQ
  have hwords := tendstoInDistribution_wordLabels
    (N := M) (r := r) (ν := row) hM hr' hsumM hbdd
    (fun j => minIndex) hjump hpathRot hL
  let μ : ∀ j, Measure (((Fin (M j) → ℕ) × Equiv.Perm (Fin (M j))) × (ℕ → ℤ)) :=
    fun j => labelledWordLaw (row j) minIndex
  let X : (j : ℕ) →
      (((Fin (M j) → ℕ) × Equiv.Perm (Fin (M j))) × (ℕ → ℤ)) → D 1 ℝ × C(I, ℝ) :=
    fun j w =>
      (wordPath (M j) (r j) (rotatedWord minIndex w.1),
        gridPath (M j) fun i => (w.2 i : ℝ) / √(2 * r j))
  let Y : (j : ℕ) →
      (((Fin (M j) → ℕ) × Equiv.Perm (Fin (M j))) × (ℕ → ℤ)) → D 1 ℝ × C(I, ℝ) :=
    fun j w =>
      (wordPath (N j) (r j) (rotatedWord minIndex w.1),
        gridPath (N j) fun i => (w.2 i : ℝ) / √(2 * r j))
  have hXZ : TendstoInDistribution X atTop (fun p => p) μ (L : Measure _) := by
    simpa [X, μ, row, M] using hwords
  have hpathTail := tendsto_measure_dist_wordPath_rotated_succ_zero
    (N := N) (ν := row) (r := r) hN hr hr' hsum
  have hlabelTail := tendsto_measure_dist_gridPath_succ_zero
    (N := N) (ν := row) (r := r) (Q := (Q : Measure (D 1 ℝ)).map vervaatD)
    hN hr' hsum hbdd hpathRot
  have hdist : ∀ ε > 0, Tendsto
      (fun j => μ j {w | ε ≤ dist (Y j w) (X j w)}) atTop (𝓝 0) := by
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    have hηhalf : 0 < η / 2 := ENNReal.half_pos hη.ne'
    have hp := (ENNReal.tendsto_nhds_zero.mp (hpathTail ε hε)) (η / 2) hηhalf
    have hl := (ENNReal.tendsto_nhds_zero.mp (hlabelTail ε hε)) (η / 2) hηhalf
    have hle_all : ∀ j,
        μ j {w | ε ≤ dist (Y j w) (X j w)} ≤
        μ j {w | ε ≤ dist (wordPath (N j) (r j) (rotatedWord minIndex w.1))
          (wordPath (M j) (r j) (rotatedWord minIndex w.1))} +
        μ j {w | ε ≤ dist
          (gridPath (N j) fun i => (w.2 i : ℝ) / √(2 * r j))
          (gridPath (M j) fun i => (w.2 i : ℝ) / √(2 * r j))} := by
      intro j
      let W := (((Fin (M j) → ℕ) × Equiv.Perm (Fin (M j))) × (ℕ → ℤ))
      let A : Set W := {w | ε ≤ dist (wordPath (N j) (r j) (rotatedWord minIndex w.1))
        (wordPath (M j) (r j) (rotatedWord minIndex w.1))}
      let B : Set W := {w | ε ≤ dist
        (gridPath (N j) fun i => (w.2 i : ℝ) / √(2 * r j))
        (gridPath (M j) fun i => (w.2 i : ℝ) / √(2 * r j))}
      have hsub : {w : W | ε ≤ dist (Y j w) (X j w)} ⊆ A ∪ B := by
        intro w hw
        have hw' : ε ≤ max
            (dist (wordPath (N j) (r j) (rotatedWord minIndex w.1))
              (wordPath (M j) (r j) (rotatedWord minIndex w.1)))
            (dist (gridPath (N j) fun i => (w.2 i : ℝ) / √(2 * r j))
              (gridPath (M j) fun i => (w.2 i : ℝ) / √(2 * r j))) := by
          simpa [Y, X, Prod.dist_eq] using hw
        rcases le_max_iff.mp hw' with h | h
        · exact Or.inl h
        · exact Or.inr h
      calc
        μ j {w : W | ε ≤ dist (Y j w) (X j w)}
            ≤ μ j (A ∪ B) := measure_mono hsub
        _ ≤ μ j A + μ j B := measure_union_le A B
    filter_upwards [hp, hl] with j hjp hjl
    refine (hle_all j).trans ?_
    calc
      μ j {w | ε ≤ dist (wordPath (N j) (r j) (rotatedWord minIndex w.1))
          (wordPath (M j) (r j) (rotatedWord minIndex w.1))} +
          μ j {w | ε ≤ dist
            (gridPath (N j) fun i => (w.2 i : ℝ) / √(2 * r j))
            (gridPath (M j) fun i => (w.2 i : ℝ) / √(2 * r j))}
          ≤ η / 2 + η / 2 := add_le_add hjp hjl
      _ = η := ENNReal.add_halves η
  have hYmeas : ∀ j, AEMeasurable (Y j) (μ j) := by
    intro j
    let Ωω := (Fin (M j) → ℕ) × Equiv.Perm (Fin (M j))
    let W := Ωω × (ℕ → ℤ)
    have h1 : Measurable (fun w : W =>
        wordPath (N j) (r j) (rotatedWord minIndex w.1)) :=
      (measurable_of_countable (fun ω : Ωω =>
        wordPath (N j) (r j) (rotatedWord minIndex ω))).comp measurable_fst
    have hlabels : Measurable (fun w : W =>
        fun i : ℕ => (w.2 i : ℝ) / √(2 * r j)) := by
      apply measurable_pi_iff.mpr
      intro i
      exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        ((measurable_pi_apply i).comp measurable_snd)).div_const _
    have h2 : Measurable (fun w : W =>
        gridPath (N j) (fun i => (w.2 i : ℝ) / √(2 * r j))) :=
      (measurable_gridPath (N j)).comp hlabels
    exact (show Measurable (Y j) from h1.prodMk h2).aemeasurable
  have hred : TendstoInDistribution Y atTop (fun p => p) μ (L : Measure _) :=
    tendstoInDistribution_of_tendsto_measure_dist (X := X) (Y := Y) (Z := fun p => p)
      (μ := μ) (Q := (L : Measure _)) hXZ hdist hYmeas
  let Tgt : (j : ℕ) →
      ((Fin (M j) → ℕ) × (Fin (M j) → ℤ)) → D 1 ℝ × C(I, ℝ) :=
    fun j p =>
      (bridgePath (N j) (r j) (fun i => (bridgeExcursionWord p.1 i : ℤ) - 1),
        gridPath (N j) fun i =>
          if hi : i < N j + 1 then (p.2 ⟨i, hi⟩ : ℝ) / √(2 * r j) else 0)
  have hmapEq : ∀ j, (goodLabelledBridgeLaw (ν j) : Measure _) =
      (μ j).map (fun w : (((Fin (M j) → ℕ) × Equiv.Perm (Fin (M j))) × (ℕ → ℤ)) =>
        (w.1.1 ∘ w.1.2, fun i : Fin (M j) => w.2 i)) := by
    intro j
    simpa [μ, row, M] using goodLabelledBridgeLaw_eq_map (ν j) (hexch j) (hsum j)
  have hpg : ∀ j w, Tgt j ((w.1.1 ∘ w.1.2, fun i : Fin (M j) => w.2 i)) = Y j w := by
    intro j w
    have hbridge :
        bridgePath (N j) (r j) (fun i =>
            (bridgeExcursionWord (w.1.1 ∘ w.1.2) i : ℤ) - 1) =
          wordPath (N j) (r j) (rotatedWord minIndex w.1) := by
      rw [rotatedWord_minIndex_eq (ω := w.1), bridgePath_eq_wordPath]
    have hgrid : gridPath (N j) (fun i =>
          if hi : i < N j + 1 then
            (((fun k : Fin (M j) => w.2 k) ⟨i, hi⟩ : ℤ) : ℝ) / √(2 * r j) else 0) =
        gridPath (N j) (fun i => (w.2 i : ℝ) / √(2 * r j)) := by
      refine gridPath_congr_lt (n := N j) _ _ ?_
      intro i hi
      have hi' : i < N j + 1 := by omega
      simp [hi', M]
    exact Prod.ext hbridge (by simpa [Tgt, Y, M] using hgrid)
  have hgmeas : ∀ j, Measurable
      (fun w : (((Fin (M j) → ℕ) × Equiv.Perm (Fin (M j))) × (ℕ → ℤ)) =>
        (w.1.1 ∘ w.1.2, fun i : Fin (M j) => w.2 i)) := by
    intro j
    let Ωω := (Fin (M j) → ℕ) × Equiv.Perm (Fin (M j))
    let W := Ωω × (ℕ → ℤ)
    have hfirst : Measurable (fun w : W => w.1.1 ∘ w.1.2) :=
      (measurable_of_countable (fun ω : Ωω => ω.1 ∘ ω.2)).comp measurable_fst
    have hsecond : Measurable (fun w : W => fun i : Fin (M j) => w.2 i) := by
      apply measurable_pi_iff.mpr
      intro i
      exact (measurable_pi_apply (i : ℕ)).comp measurable_snd
    exact hfirst.prodMk hsecond
  have hTgtmeas : ∀ j, Measurable (Tgt j) := fun j =>
    measurable_of_countable (Tgt j)
  refine ⟨?_, aemeasurable_id, ?_⟩
  · intro j
    exact (hTgtmeas j).aemeasurable
  · refine hred.tendsto.congr' ?_
    filter_upwards with j
    apply Subtype.ext
    change (μ j).map (Y j) = ((goodLabelledBridgeLaw (ν j) : Measure _)).map (Tgt j)
    rw [hmapEq j, Measure.map_map (hTgtmeas j) (hgmeas j)]
    congr 1
    funext w
    exact (hpg j w).symm

end Arrays

section DiscreteLooptrees

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
  {ν : ∀ n : ℕ, ProbabilityMeasure (Fin (n + 1) → ℕ)} {r : ℕ → ℝ}

/-- Theorem 2.1(1). -/
theorem reduction_labelledBridge_converges (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hexch : ∀ n (p : Equiv.Perm (Fin (n + 1))),
      (ν n : Measure (Fin (n + 1) → ℕ)).map (fun x => x ∘ p) = (ν n : Measure (Fin (n + 1) → ℕ)))
    (hsum : ∀ n, ∀ᵐ x ∂(ν n : Measure (Fin (n + 1) → ℕ)), ∑ i, x i = n)
    (hr : ∀ n, 0 < r n) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun n (x : Fin (n + 1) → ℕ) => bridgePath n (r n) fun i => (x i : ℤ) - 1)
      atTop id (fun n => (ν n : Measure (Fin (n + 1) → ℕ))) (Q : Measure _)) :
    TendstoInDistribution
      (fun n (p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ)) =>
        (bridgePath n (r n) (fun i => (bridgeExcursionWord p.1 i : ℤ) - 1),
          gridPath n fun i => if hi : i < n + 1 then (p.2 ⟨i, hi⟩ : ℝ) / √(2 * r n) else 0))
      atTop id (fun n => (goodLabelledBridgeLaw (ν n) : Measure _)) (L : Measure _) := by
  simpa using labelledBridge_converges_array
    (N := id) (ν := ν) (r := r) hT hX hint hQ hL tendsto_id hexch hsum hr hr' hB

end DiscreteLooptrees

end LevyMaps
