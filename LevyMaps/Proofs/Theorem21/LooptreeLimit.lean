module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Proofs.Theorem21.LabelledBridge
public import LevyMaps.Proofs.Theorem21.BridgeEnergy
public import LevyMaps.Proofs.Theorem21.SlotEstimate
public import LevyMaps.Proofs.Theorem21.ParityError
public import LevyMaps.Proofs.Theorem12.LeafClock
public import LevyMaps.Proofs.Theorem21.LooptreeCodes
public import LevyMaps.Proofs.Theorem21.LooptreeSpace
public import BGW.Probability.SkorokhodLift
public import BGW.Looptrees.ExcursionGH
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# The looptree of an exchangeable bridge
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical


private abbrev looptreeLimitCode := (D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)

private abbrev looptreeLimitTarget :=
  (D 1 ℝ × C(I, ℝ)) × (C(I × I, ℝ) × MeasuredGHSpace.{0})

private abbrev looptreeLimitState (n : ℕ) :=
  (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ)

local instance looptreeLimitListMeasurableSpace : MeasurableSpace (List (ℕ × ℤ)) := ⊤

local instance looptreeLimitListMeasurableSingleton : MeasurableSingletonClass (List (ℕ × ℤ)) :=
  ⟨fun _ => trivial⟩

private noncomputable def looptreeLimitEncode {n : ℕ}
    (p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ)) : List (ℕ × ℤ) :=
  List.ofFn fun i : Fin (n + 1) => (p.1 i, p.2 i)

private noncomputable def looptreeLimitDecode {n : ℕ} (c : List (ℕ × ℤ)) :
    (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ) :=
  (fun i : Fin (n + 1) => (c.getD i.1 ((0 : ℕ), (0 : ℤ))).1,
    fun i : Fin (n + 1) => (c.getD i.1 ((0 : ℕ), (0 : ℤ))).2)

private lemma looptreeLimitDecode_encode {n : ℕ}
    (p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ)) :
    looptreeLimitDecode (n := n) (looptreeLimitEncode p) = p := by
  ext i
  · change (List.getD (List.ofFn fun j : Fin (n + 1) => (p.1 j, p.2 j))
      i.1 ((0 : ℕ), (0 : ℤ))).1 = p.1 i
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt])]
    simp only [List.getElem_ofFn]
  · change (List.getD (List.ofFn fun j : Fin (n + 1) => (p.1 j, p.2 j))
      i.1 ((0 : ℕ), (0 : ℤ))).2 = p.2 i
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt])]
    simp only [List.getElem_ofFn]

private lemma looptreeLimitEncode_measurable (n : ℕ) :
    Measurable (looptreeLimitEncode (n := n)) :=
  measurable_of_countable _

private lemma looptreeLimitDecode_measurable (n : ℕ) :
    Measurable (looptreeLimitDecode (n := n)) :=
  measurable_of_countable _

private noncomputable def looptreeLimitTriple {n : ℕ} (r : ℝ)
    (p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ)) : looptreeLimitCode :=
  ((bridgePath n r (fun i => (bridgeExcursionWord p.1 i : ℤ) - 1),
    gridPath n fun i => if hi : i < n + 1 then (p.2 ⟨i, hi⟩ : ℝ) / √(2 * r) else 0),
   wordLooptreeMatrix n r (bridgeExcursionWord p.1))

private noncomputable def looptreeLimitTargetFun {n : ℕ} (r : ℝ) (hr : 0 < r)
    (p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ)) : looptreeLimitTarget :=
  ((bridgePath n r (fun i => (bridgeExcursionWord p.1 i : ℤ) - 1),
    gridPath n fun i => if hi : i < n + 1 then (p.2 ⟨i, hi⟩ : ℝ) / √(2 * r) else 0),
   wordLooptreeMatrix n r (bridgeExcursionWord p.1),
   rescaledWordLooptree n r hr (bridgeExcursionWord p.1))

private noncomputable def looptreeLimitReassoc
    (q : looptreeLimitCode × MeasuredGHSpace.{0}) : looptreeLimitTarget :=
  (q.1.1, (q.1.2, q.2))

private lemma looptreeLimitReassoc_continuous : Continuous looptreeLimitReassoc := by
  unfold looptreeLimitReassoc
  exact (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

private noncomputable def looptreeLimitCodeToTarget (z : looptreeLimitCode) :
    looptreeLimitTarget :=
  (z.1, (z.2, codeSpace z.2))

private lemma looptreeLimitCodeToTarget_measurable : Measurable looptreeLimitCodeToTarget := by
  unfold looptreeLimitCodeToTarget
  exact measurable_fst.prodMk
    (measurable_snd.prodMk (measurable_codeSpace.comp measurable_snd))

private noncomputable def looptreeLimitLimitCode (a : ℝ) (p : D 1 ℝ × C(I, ℝ)) :
    looptreeLimitCode :=
  (p, loopCode a p.1)

private noncomputable def looptreeLimitLimitTarget (a : ℝ) (p : D 1 ℝ × C(I, ℝ)) :
    looptreeLimitTarget :=
  (p, (loopCode a p.1, measuredPathLooptree a p.1))

private lemma looptreeLimit_loopCode_eq_pathLoopDist {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ}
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

private lemma looptreeLimit_loopCode_eq_looptreeDist {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ}
    (hf : BGW.Looptrees.IsLoopExcursion f) (s t : I) :
    loopCode a f (s, t) = looptreeDist a f s t := by
  have h0 : ∀ t : I, f 0 ≤ f t := fun t => by
    rw [hf.1]
    exact hf.2.2.1 t
  rw [looptreeLimit_loopCode_eq_pathLoopDist ha hf.2.2.2 s t]
  exact NoNegJump.pathLoopDist_eq_looptreeDist hf.2.2.2 h0 a s t

private lemma looptreeLimit_loopCode_mem (a : ℝ) (f : D 1 ℝ) :
    loopCode a f ∈ pseudometricCodes := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact (pathLoopPseudometric a f).self s
  · intro s t
    exact (pathLoopPseudometric a f).comm s t
  · intro s t u
    exact (pathLoopPseudometric a f).triangle s t u

private lemma looptreeLimit_codeSpace_loopCode (a : ℝ) (f : D 1 ℝ) :
    codeSpace (loopCode a f) = measuredPathLooptree a f := by
  have hmem : loopCode a f ∈ pseudometricCodes := looptreeLimit_loopCode_mem a f
  have hcp : codePseudometric (loopCode a f) hmem = pathLoopPseudometric a f := by
    have hdist : ∀ s t : I,
        (codePseudometric (loopCode a f) hmem).distance s t =
          (pathLoopPseudometric a f).distance s t := fun _ _ => rfl
    rcases h1 : codePseudometric (loopCode a f) hmem with ⟨d1, s1, c1, t1, cont1⟩
    rcases h2 : pathLoopPseudometric a f with ⟨d2, s2, c2, t2, cont2⟩
    have hd : d1 = d2 := by
      funext s t
      have hst := hdist s t
      rwa [h1, h2] at hst
    subst hd
    rfl
  simp only [codeSpace, measuredPathLooptree, quotientSpace]
  rw [dite_eq_left hmem, hcp]

private lemma looptreeLimit_IsLabelledLaw_fst_eq {a : ℝ} {μ : Measure (D 1 ℝ)}
    [IsProbabilityMeasure μ] {L : Measure (D 1 ℝ × C(I, ℝ))}
    (hL : IsLabelledLaw a μ L) : L.map Prod.fst = μ := by
  obtain ⟨κ, hκ, hEq, -⟩ := hL
  have : IsMarkovKernel κ := hκ
  rw [hEq]
  exact Measure.fst_compProd μ κ

private lemma looptreeLimit_IsLabelledLaw_quasiMeasurePreserving_fst {a : ℝ}
    {μ : Measure (D 1 ℝ)} [IsProbabilityMeasure μ] {L : Measure (D 1 ℝ × C(I, ℝ))}
    (hL : IsLabelledLaw a μ L) : QuasiMeasurePreserving Prod.fst L μ := by
  refine ⟨measurable_fst, ?_⟩
  have hmap := looptreeLimit_IsLabelledLaw_fst_eq hL
  rw [hmap]

private lemma looptreeLimit_goodLabelledBridgeLaw_apply_fst {n : ℕ}
    (ν : ProbabilityMeasure (Fin (n + 1) → ℕ)) {S : Set (Fin (n + 1) → ℕ)}
    (hS : MeasurableSet S) :
    (goodLabelledBridgeLaw ν : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ)))
      (Prod.fst ⁻¹' S) = (ν : Measure (Fin (n + 1) → ℕ)) S := by
  classical
  let K : Kernel (Fin (n + 1) → ℕ) (Fin (n + 1) → ℤ) :=
    Kernel.ofFunOfCountable fun x =>
      Measure.uniformOfFinset (goodLabellings n (bridgeExcursionWord x))
  have hK : IsMarkovKernel K := by
    constructor
    intro x
    constructor
    change Measure.uniformOfFinset (goodLabellings n (bridgeExcursionWord x)) univ = 1
    have h0 : (0 : Fin (n + 1) → ℤ) ∈ goodLabellings n (bridgeExcursionWord x) := by
      simp [goodLabellings, Finset.mem_Icc, Pi.le_def]
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by exact_mod_cast (Finset.card_ne_zero.mpr ⟨_, h0⟩)) (by simp)
  have hgood : (goodLabelledBridgeLaw ν : Measure _) =
      (ν : Measure (Fin (n + 1) → ℕ)) ⊗ₘ K := by
    change (ν : Measure _) ⊗ₘ K = (ν : Measure _) ⊗ₘ K
    rfl
  rw [hgood]
  have hpre : Prod.fst ⁻¹' S = S ×ˢ (Set.univ : Set (Fin (n + 1) → ℤ)) := by
    ext x; simp
  have huniv : MeasurableSet (Set.univ : Set (Fin (n + 1) → ℤ)) := MeasurableSet.univ
  rw [hpre, Measure.compProd_apply_prod hS huniv]
  have hKuniv : ∀ x, K x Set.univ = 1 := fun x => by
    have : IsProbabilityMeasure (K x) := hK.isProbabilityMeasure x
    exact measure_univ
  simp_rw [hKuniv]
  rw [setLIntegral_const, one_mul]

private lemma looptreeLimit_goodLabelledBridgeLaw_quasiMeasurePreserving_fst {n : ℕ}
    (ν : ProbabilityMeasure (Fin (n + 1) → ℕ)) :
    QuasiMeasurePreserving Prod.fst
      (goodLabelledBridgeLaw ν : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ)))
      (ν : Measure (Fin (n + 1) → ℕ)) := by
  refine ⟨measurable_fst, ?_⟩
  have hmap : (goodLabelledBridgeLaw ν :
      Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ))).map Prod.fst =
      (ν : Measure (Fin (n + 1) → ℕ)) := by
    ext S hS
    rw [Measure.map_apply measurable_fst hS]
    exact looptreeLimit_goodLabelledBridgeLaw_apply_fst ν hS
  rw [hmap]

private lemma looptreeLimit_pseudometric_modulus {d : C(I × I, ℝ)}
    (hd : d ∈ pseudometricCodes) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t : I, |(s : ℝ) - t| ≤ δ → d (s, t) ≤ ε := by
  have huc : UniformContinuous d :=
    CompactSpace.uniformContinuous_of_continuous d.continuous
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity)
  refine ⟨δ₀ / 2, half_pos hδ₀pos, fun s t hst => ?_⟩
  have hdist : dist (s, s) (s, t) = |(s : ℝ) - t| := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
  have hclose : dist (d (s, s)) (d (s, t)) < ε / 2 := by
    apply hδ₀
    rw [hdist]
    linarith
  have hself : d (s, s) = 0 := hd.1 s
  rw [hself, Real.dist_eq, zero_sub, abs_neg] at hclose
  have hpos : d (s, t) < ε / 2 := (abs_lt.mp hclose).2
  linarith

private lemma looptreeLimit_tendsto_inDistribution_of_tendsto_measure_dist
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

private lemma looptreeLimit_tendsto_zero_of_eventually_le {α : Type*} {l : Filter α}
    {u : α → ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ x in l, u x ≤ ENNReal.ofReal η) :
    Tendsto u l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases htop : ε = ⊤
  · subst htop
    exact Filter.Eventually.of_forall (fun _ => le_top)
  · have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    have hηpos : 0 < min (1 : ℝ) (ε.toReal / 2) := by positivity
    refine (h (min (1 : ℝ) (ε.toReal / 2)) hηpos).mono fun x hx => hx.trans ?_
    have hle : min (1 : ℝ) (ε.toReal / 2) ≤ ε.toReal := by
      calc
        min (1 : ℝ) (ε.toReal / 2) ≤ ε.toReal / 2 := min_le_right _ _
        _ ≤ ε.toReal := by linarith
    calc
      ENNReal.ofReal (min (1 : ℝ) (ε.toReal / 2)) ≤ ENNReal.ofReal ε.toReal :=
        ENNReal.ofReal_le_ofReal hle
      _ = ε := ENNReal.ofReal_toReal htop

section Arrays

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
  {N : ℕ → ℕ} {ν : ∀ j : ℕ, ProbabilityMeasure (Fin (N j + 1) → ℕ)} {r : ℕ → ℝ}

/-- Theorem 2.1(2) along any sizes that tend to infinity. -/
theorem labelledBridge_looptree_converges_array (hT : T.Admissible) (hX : IsLevyProcess T X P)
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
    (∀ᵐ p ∂(L : Measure (D 1 ℝ × C(I, ℝ))), ∀ s t : I,
      loopCode ((a + 1) / 2) p.1 (s, t) = looptreeDist ((a + 1) / 2) p.1 s t) ∧
    TendstoInDistribution
      (fun j (p : (Fin (N j + 1) → ℕ) × (Fin (N j + 1) → ℤ)) =>
        ((bridgePath (N j) (r j) (fun i => (bridgeExcursionWord p.1 i : ℤ) - 1),
          gridPath (N j) fun i => if hi : i < N j + 1 then (p.2 ⟨i, hi⟩ : ℝ) / √(2 * r j) else 0),
          wordLooptreeMatrix (N j) (r j) (bridgeExcursionWord p.1),
          rescaledWordLooptree (N j) (r j) (hr j) (bridgeExcursionWord p.1)))
      atTop (fun p => (p, loopCode ((a + 1) / 2) p.1, measuredPathLooptree ((a + 1) / 2) p.1))
      (fun j => (goodLabelledBridgeLaw (ν j) : Measure _)) (L : Measure _) := by
  classical
  let c : ℝ := (a + 1) / 2
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    linarith
  have hpos : 0 < transitionDensity X P 1 0 :=
    transitionDensity_one_zero_pos hT hX hint fun t _ hl => laplace_eval hX t hl
  have hloopQ : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), BGW.Looptrees.IsLoopExcursion (vervaatD f) :=
    hQ.ae_isLoopExcursion hT hX hint hpos (ae_runSup_pos hT hX)
  have hloopR : ∀ᵐ f ∂((Q : Measure (D 1 ℝ)).map vervaatD),
      BGW.Looptrees.IsLoopExcursion f :=
    (ae_map_iff measurable_vervaatD.aemeasurable BGW.Looptrees.measurableSet_isLoopExcursion).mpr hloopQ
  have hLfst : (L : Measure (D 1 ℝ × C(I, ℝ))).map Prod.fst =
      ((Q : Measure (D 1 ℝ)).map vervaatD) :=
    looptreeLimit_IsLabelledLaw_fst_eq hL
  have hloopL : ∀ᵐ p ∂(L : Measure (D 1 ℝ × C(I, ℝ))),
      BGW.Looptrees.IsLoopExcursion p.1 := by
    rw [ae_iff]
    have hpre : {p : D 1 ℝ × C(I, ℝ) | ¬ BGW.Looptrees.IsLoopExcursion p.1} =
        Prod.fst ⁻¹' ({f : D 1 ℝ | BGW.Looptrees.IsLoopExcursion f}ᶜ) := rfl
    rw [hpre, ← Measure.map_apply measurable_fst BGW.Looptrees.measurableSet_isLoopExcursion.compl, hLfst]
    exact ae_iff.mp hloopR
  have hfirst : ∀ᵐ p ∂(L : Measure (D 1 ℝ × C(I, ℝ))), ∀ s t : I,
      loopCode c p.1 (s, t) = looptreeDist c p.1 s t := by
    filter_upwards [hloopL] with p hp s t
    exact looptreeLimit_loopCode_eq_looptreeDist hc_nonneg hp s t
  refine ⟨hfirst, ?_⟩
  let Qlim : ProbabilityMeasure looptreeLimitCode := L.map (looptreeLimitLimitCode c)
  have hMat := labelledBridge_matrix_converges (N := N) (ν := ν) (r := r)
    hT hX hint hQ hL hN hexch hsum hr hr' hB ha ha0 hodd
  let P : ℕ → ProbabilityMeasure (List (ℕ × ℤ)) := fun n =>
    (goodLabelledBridgeLaw (ν n)).map (looptreeLimitEncode (n := N n))
  let g : ℕ → List (ℕ × ℤ) → looptreeLimitCode := fun n cc =>
    looptreeLimitTriple (r n) (looptreeLimitDecode (n := N n) cc)
  have hg_meas : ∀ n, Measurable (g n) := fun n => measurable_of_countable (g n)
  have hLawPg : ∀ n, (P n).map (g n) =
      (goodLabelledBridgeLaw (ν n)).map (looptreeLimitTriple (r n)) := by
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    change ((goodLabelledBridgeLaw (ν n) : Measure (looptreeLimitState (N n))).map
        (looptreeLimitEncode (n := N n))).map (g n) =
      (goodLabelledBridgeLaw (ν n) : Measure (looptreeLimitState (N n))).map
        (looptreeLimitTriple (r n))
    rw [Measure.map_map (hg_meas n) (looptreeLimitEncode_measurable (N n))]
    congr 1
    funext p
    change looptreeLimitTriple (r n)
        (looptreeLimitDecode (n := N n) (looptreeLimitEncode (n := N n) p)) =
      looptreeLimitTriple (r n) p
    rw [looptreeLimitDecode_encode]
  have hPmap : Tendsto (fun n => (P n).map (g n)) atTop (𝓝 Qlim) := by
    have hEq : (fun n => (P n).map (g n)) =
        fun n => (goodLabelledBridgeLaw (ν n)).map (looptreeLimitTriple (r n)) :=
      funext hLawPg
    have hfun_eq : (fun n => (goodLabelledBridgeLaw (ν n)).map (looptreeLimitTriple (r n))) =
        fun n => (⟨Measure.map
          (fun p : looptreeLimitState (N n) =>
            ((bridgePath (N n) (r n) (fun i => (bridgeExcursionWord p.1 i : ℤ) - 1),
              gridPath (N n) fun i => if hi : i < N n + 1 then
                (p.2 ⟨i, hi⟩ : ℝ) / √(2 * r n) else 0),
             wordLooptreeMatrix (N n) (r n) (bridgeExcursionWord p.1)))
          (goodLabelledBridgeLaw (ν n) : Measure (looptreeLimitState (N n))),
          inferInstance⟩ : ProbabilityMeasure looptreeLimitCode) := by
      funext n
      apply ProbabilityMeasure.toMeasure_injective
      rfl
    have hlim_eq : Qlim =
        (⟨Measure.map (fun p : D 1 ℝ × C(I, ℝ) =>
            (p, loopCode ((a + 1) / 2) p.1)) (L : Measure _),
          inferInstance⟩ : ProbabilityMeasure looptreeLimitCode) := by
      apply ProbabilityMeasure.toMeasure_injective
      rfl
    rw [hEq, hfun_eq, hlim_eq]
    exact hMat.tendsto
  have : PolishSpace (D 1 ℝ) := BGW.Skorokhod.polishSpace_D
  have : PolishSpace (C(I, ℝ)) := inferInstance
  have : PolishSpace (C(I × I, ℝ)) := inferInstance
  have : PolishSpace looptreeLimitCode := inferInstance
  obtain ⟨K, Xunit, Yunit, hKmeas, hXmeas, hYmeas, hLawKX, hYlaw, hconv⟩ :=
    BGW.Probability.exists_tendsto_ae_observed_lift
      (P := P) (g := g) (hg := hg_meas) (Q := Qlim) (h := hPmap)
  let pfin : (n : ℕ) → unitInterval → looptreeLimitState (N n) := fun n ω =>
    looptreeLimitDecode (n := N n) (K n ω)
  have hpfin_meas : ∀ n, Measurable (pfin n) := fun n =>
    (looptreeLimitDecode_measurable (N n)).comp (hKmeas n)
  let Mmat : (n : ℕ) → unitInterval → C(I × I, ℝ) := fun n ω =>
    wordLooptreeMatrix (N n) (r n) (bridgeExcursionWord (pfin n ω).1)
  have hMmat_meas : ∀ n, Measurable (Mmat n) := fun n =>
    (measurable_of_countable (fun p : looptreeLimitState (N n) =>
      wordLooptreeMatrix (N n) (r n) (bridgeExcursionWord p.1))).comp (hpfin_meas n)
  let W : (n : ℕ) → unitInterval → MeasuredGHSpace.{0} := fun n ω =>
    rescaledWordLooptree (N n) (r n) (hr n) (bridgeExcursionWord (pfin n ω).1)
  have hW_meas : ∀ n, Measurable (W n) := fun n =>
    (measurable_of_countable (fun p : looptreeLimitState (N n) =>
      rescaledWordLooptree (N n) (r n) (hr n) (bridgeExcursionWord p.1))).comp (hpfin_meas n)
  let Rlim : unitInterval → MeasuredGHSpace.{0} := fun ω => codeSpace (Yunit ω).2
  have hRlim_meas : Measurable Rlim :=
    measurable_codeSpace.comp (measurable_snd.comp hYmeas)
  have hKlaw : ∀ n, Measure.map (K n) (volume : Measure unitInterval) =
      (P n : Measure (List (ℕ × ℤ))) := by
    intro n
    have hpair_eq := hLawKX n
    have hleft : Measure.map (K n) (volume : Measure unitInterval) =
        Measure.map Prod.fst
          (Measure.map (fun ω => (K n ω, Xunit n ω)) (volume : Measure unitInterval)) := by
      rw [Measure.map_map measurable_fst ((hKmeas n).prodMk (hXmeas n))]
      rfl
    have hright : Measure.map Prod.fst
        (Measure.map (fun c : List (ℕ × ℤ) => (c, g n c)) (P n : Measure _)) =
        (P n : Measure (List (ℕ × ℤ))) := by
      rw [Measure.map_map measurable_fst
        (measurable_of_countable (fun c : List (ℕ × ℤ) => (c, g n c)))]
      rw [show (Prod.fst ∘ fun c : List (ℕ × ℤ) => (c, g n c)) = id from rfl,
        Measure.map_id]
    rw [hleft, hpair_eq, hright]
  have hLawP : ∀ n, Measure.map (pfin n) (volume : Measure unitInterval) =
      (goodLabelledBridgeLaw (ν n) : Measure (looptreeLimitState (N n))) := by
    intro n
    calc
      Measure.map (pfin n) (volume : Measure unitInterval)
          = Measure.map (looptreeLimitDecode (n := N n))
              (Measure.map (K n) (volume : Measure unitInterval)) := by
              rw [Measure.map_map (looptreeLimitDecode_measurable (N n)) (hKmeas n)]
              rfl
      _ = Measure.map (looptreeLimitDecode (n := N n)) (P n : Measure (List (ℕ × ℤ))) := by
              rw [hKlaw n]
      _ = Measure.map (looptreeLimitDecode (n := N n))
            (Measure.map (looptreeLimitEncode (n := N n))
              (goodLabelledBridgeLaw (ν n) : Measure (looptreeLimitState (N n)))) := rfl
      _ = Measure.map (fun p : looptreeLimitState (N n) =>
            looptreeLimitDecode (n := N n) (looptreeLimitEncode (n := N n) p))
            (goodLabelledBridgeLaw (ν n) : Measure (looptreeLimitState (N n))) := by
              rw [Measure.map_map (looptreeLimitDecode_measurable (N n))
                (looptreeLimitEncode_measurable (N n))]
              rfl
      _ = (goodLabelledBridgeLaw (ν n) : Measure (looptreeLimitState (N n))) := by
              have hcomp : (fun p : looptreeLimitState (N n) =>
                  looptreeLimitDecode (n := N n) (looptreeLimitEncode (n := N n) p)) = id :=
                funext (looptreeLimitDecode_encode (n := N n))
              rw [hcomp, Measure.map_id]
  have hSum_pfin : ∀ n, ∀ᵐ ω ∂(volume : Measure unitInterval),
      ∑ i, (pfin n ω).1 i = N n := by
    intro n
    have hgood : ∀ᵐ p ∂(goodLabelledBridgeLaw (ν n) : Measure (looptreeLimitState (N n))),
        ∑ i, p.1 i = N n :=
      (looptreeLimit_goodLabelledBridgeLaw_quasiMeasurePreserving_fst (ν n)).ae (hsum n)
    have hgood' : ∀ᵐ p ∂Measure.map (pfin n) (volume : Measure unitInterval),
        ∑ i, p.1 i = N n := by
      rwa [hLawP n]
    exact ae_of_ae_map (hpfin_meas n).aemeasurable hgood'
  have hzero_good : ∀ n (K0 : ℕ),
      (goodLabelledBridgeLaw (ν n) : Measure (looptreeLimitState (N n)))
        {p | zeroCount (bridgeExcursionWord p.1) (N n + 1) ≤ K0} =
      (ν n : Measure (Fin (N n + 1) → ℕ))
        {x | zeroCount (bridgeExcursionWord x) (N n + 1) ≤ K0} := by
    intro n K0
    have hS : MeasurableSet {x : Fin (N n + 1) → ℕ |
        zeroCount (bridgeExcursionWord x) (N n + 1) ≤ K0} := MeasurableSet.of_discrete
    exact looptreeLimit_goodLabelledBridgeLaw_apply_fst (ν n) hS
  have hzero_unit : ∀ n (K0 : ℕ),
      (volume : Measure unitInterval)
        {ω | zeroCount (bridgeExcursionWord (pfin n ω).1) (N n + 1) ≤ K0} =
      (ν n : Measure (Fin (N n + 1) → ℕ))
        {x | zeroCount (bridgeExcursionWord x) (N n + 1) ≤ K0} := by
    intro n K0
    let A : Set (looptreeLimitState (N n)) :=
      {p | zeroCount (bridgeExcursionWord p.1) (N n + 1) ≤ K0}
    have hA : MeasurableSet A := MeasurableSet.of_discrete
    have hpre : {ω : unitInterval |
        zeroCount (bridgeExcursionWord (pfin n ω).1) (N n + 1) ≤ K0} =
        (pfin n) ⁻¹' A := rfl
    rw [hpre, ← Measure.map_apply (hpfin_meas n) hA, hLawP n]
    exact hzero_good n K0
  have hZ_vis : ∀ (K0 : ℕ) {η : ℝ}, 0 < η → ∀ᶠ n in atTop,
      (volume : Measure unitInterval)
        {ω | zeroCount (bridgeExcursionWord (pfin n ω).1) (N n + 1) ≤ K0} ≤
        ENNReal.ofReal η := by
    intro K0 η hη
    have hvis := eventually_measure_visits_le (N := N) (ν := ν) (r := r)
      hT hX hint hQ hN hexch hsum hr hr' hB K0 hη
    filter_upwards [hvis] with n hn
    rw [hzero_unit n K0]
    exact hn
  have hYpm : ∀ᵐ ω ∂(volume : Measure unitInterval),
      (Yunit ω).2 ∈ pseudometricCodes := by
    let F0 : D 1 ℝ × C(I, ℝ) → looptreeLimitCode := looptreeLimitLimitCode c
    have hQpm : ∀ᵐ z ∂(Qlim : Measure looptreeLimitCode),
        z.2 ∈ pseudometricCodes := by
      have hset : MeasurableSet {z : looptreeLimitCode | z.2 ∈ pseudometricCodes} :=
        isClosed_pseudometricCodes.measurableSet.preimage continuous_snd.measurable
      have hmap : (Qlim : Measure looptreeLimitCode) =
          (L : Measure (D 1 ℝ × C(I, ℝ))).map F0 := rfl
      rw [hmap]
      exact (ae_map_iff hMat.aemeasurable_limit hset).mpr
        (Eventually.of_forall fun p => looptreeLimit_loopCode_mem c p.1)
    have h := hQpm
    rw [← hYlaw] at h
    exact ae_of_ae_map hYmeas.aemeasurable h
  have hMconv : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun n => Mmat n ω) atTop (𝓝 ((Yunit ω).2)) := by
    filter_upwards [hconv] with ω hω
    have hsecond : Tendsto (fun n => (Xunit n ω).2) atTop (𝓝 ((Yunit ω).2)) :=
      (continuous_snd.continuousAt.tendsto).comp hω.2
    have hfun : (fun n => Mmat n ω) = (fun n => (Xunit n ω).2) := by
      funext n
      rw [hω.1 n]
      rfl
    rw [hfun]
    exact hsecond
  have hdist : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (volume : Measure unitInterval) {ω | ε ≤ dist (W n ω) (Rlim ω)}) atTop (𝓝 0) := by
    intro ε hε
    apply looptreeLimit_tendsto_zero_of_eventually_le
    intro η hη
    have hη4 : (0 : ℝ) < η / 4 := by positivity
    let B : ℕ → Set unitInterval := fun m =>
      {ω | ∃ s t : I, |(s : ℝ) - t| ≤ 1 / ((m : ℝ) + 1) ∧
        ε / 16 < (Yunit ω).2 (s, t)}
    have hOpenB : ∀ m : ℕ, IsOpen {d : C(I × I, ℝ) | ∃ s t : I,
        |(s : ℝ) - t| ≤ 1 / ((m : ℝ) + 1) ∧ ε / 16 < d (s, t)} := by
      intro m
      rw [Metric.isOpen_iff]
      intro d hd
      rcases hd with ⟨s, t, hst, hlt⟩
      refine ⟨(d (s, t) - ε / 16) / 2, by positivity, ?_⟩
      intro d' hd'
      have hdist_lt : dist (d' (s, t)) (d (s, t)) < (d (s, t) - ε / 16) / 2 :=
        (ContinuousMap.dist_apply_le_dist (f := d') (g := d) (s, t)).trans_lt hd'
      rw [Real.dist_eq] at hdist_lt
      refine ⟨s, t, hst, ?_⟩
      have := (abs_lt.mp hdist_lt).1
      linarith
    have hB_meas : ∀ m, MeasurableSet (B m) := by
      intro m
      have hYcont : Measurable (fun ω : unitInterval => (Yunit ω).2) :=
        measurable_snd.comp hYmeas
      exact hYcont (hOpenB m).measurableSet
    have hB_lim : ∀ᵐ ω ∂(volume : Measure unitInterval),
        ∀ᶠ m : ℕ in atTop, (ω ∈ B m ↔ ω ∈ (∅ : Set unitInterval)) := by
      filter_upwards [hYpm] with ω hd
      obtain ⟨δ, hδpos, hδmod⟩ :=
        looptreeLimit_pseudometric_modulus hd (by positivity : 0 < ε / 16)
      have hlim : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hev : ∀ᶠ m : ℕ in atTop, (1 : ℝ) / ((m : ℝ) + 1) < δ :=
        hlim.eventually (Iio_mem_nhds hδpos)
      filter_upwards [hev] with m hm
      constructor
      · intro hωB
        rcases hωB with ⟨s, t, hst, hlt⟩
        exact not_lt_of_ge (hδmod s t (by linarith)) hlt
      · intro h; exact h.elim
    have hB_tendsto : Tendsto (fun m => (volume : Measure unitInterval) (B m))
        atTop (𝓝 0) := by
      have h := MeasureTheory.tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
        (L := atTop) (μ := (volume : Measure unitInterval))
        (A := (∅ : Set unitInterval)) MeasurableSet.empty hB_meas hB_lim
      simpa using h
    have hB_small : ∀ᶠ m in atTop,
        (volume : Measure unitInterval) (B m) ≤ ENNReal.ofReal (η / 4) := by
      rw [ENNReal.tendsto_nhds_zero] at hB_tendsto
      exact hB_tendsto (ENNReal.ofReal (η / 4)) (ENNReal.ofReal_pos.mpr hη4)
    rw [Filter.eventually_atTop] at hB_small
    obtain ⟨M, hM⟩ := hB_small
    have hBM : (volume : Measure unitInterval) (B M) ≤ ENNReal.ofReal (η / 4) :=
      hM M le_rfl
    let A : ℕ → Set unitInterval := fun n =>
      {ω | ε / 16 < dist (Mmat n ω) ((Yunit ω).2)}
    have hA_meas : ∀ n, MeasurableSet (A n) := by
      intro n
      have hcont : Measurable (fun ω : unitInterval => dist (Mmat n ω) ((Yunit ω).2)) :=
        (hMmat_meas n).dist (measurable_snd.comp hYmeas)
      exact measurableSet_lt measurable_const hcont
    have hA_lim : ∀ᵐ ω ∂(volume : Measure unitInterval),
        ∀ᶠ n in atTop, (ω ∈ A n ↔ ω ∈ (∅ : Set unitInterval)) := by
      filter_upwards [hMconv] with ω hω
      have hev : ∀ᶠ n in atTop, dist (Mmat n ω) ((Yunit ω).2) < ε / 16 :=
        (Metric.tendsto_nhds.mp hω) (ε / 16) (by positivity)
      filter_upwards [hev] with n hn
      constructor
      · intro hAin
        exact (not_lt_of_ge hn.le) hAin
      · intro h; exact h.elim
    have hA_tendsto : Tendsto (fun n => (volume : Measure unitInterval) (A n))
        atTop (𝓝 0) := by
      have h := MeasureTheory.tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
        (L := atTop) (μ := (volume : Measure unitInterval))
        (A := (∅ : Set unitInterval)) MeasurableSet.empty hA_meas hA_lim
      simpa using h
    have hA_small : ∀ᶠ n in atTop,
        (volume : Measure unitInterval) (A n) ≤ ENNReal.ofReal (η / 4) := by
      rw [ENNReal.tendsto_nhds_zero] at hA_tendsto
      exact hA_tendsto (ENNReal.ofReal (η / 4)) (ENNReal.ofReal_pos.mpr hη4)
    have hZ_small : ∀ᶠ n in atTop,
        (volume : Measure unitInterval)
          {ω | zeroCount (bridgeExcursionWord (pfin n ω).1) (N n + 1) ≤ M} ≤
          ENNReal.ofReal (η / 4) :=
      hZ_vis M hη4
    filter_upwards [hA_small, hZ_small] with n hAn hZn
    let Zset : Set unitInterval :=
      {ω | zeroCount (bridgeExcursionWord (pfin n ω).1) (N n + 1) ≤ M}
    let Esum : Set unitInterval := {ω | ∑ i, (pfin n ω).1 i ≠ N n}
    let Epm : Set unitInterval := {ω | (Yunit ω).2 ∉ pseudometricCodes}
    let Sbad : Set unitInterval := {ω | ε ≤ dist (W n ω) (Rlim ω)}
    have hSub : Sbad ⊆ A n ∪ Zset ∪ B M ∪ Esum ∪ Epm := by
      intro ω hωS
      change ε ≤ dist (W n ω) (Rlim ω) at hωS
      by_contra hmem
      have hnotA : ω ∉ A n := fun h => hmem (by simp [h])
      have hnotZ : ω ∉ Zset := fun h => hmem (by simp [h])
      have hnotB : ω ∉ B M := fun h => hmem (by simp [h])
      have hnotEsum : ω ∉ Esum := fun h => hmem (by simp [h])
      have hnotEpm : ω ∉ Epm := fun h => hmem (by simp [h])
      have hsum_eq : ∑ i, (pfin n ω).1 i = N n := by
        simpa [Esum] using hnotEsum
      have hd : (Yunit ω).2 ∈ pseudometricCodes := by
        simpa [Epm] using hnotEpm
      have hdistMat : dist (Mmat n ω) ((Yunit ω).2) ≤ ε / 16 := by
        have : ¬ ε / 16 < dist (Mmat n ω) ((Yunit ω).2) := by
          simpa [A] using hnotA
        exact le_of_not_gt this
      have hmod : ∀ s t : I, |(s : ℝ) - t| ≤ 1 / ((M : ℝ) + 1) →
          (Yunit ω).2 (s, t) ≤ ε / 16 := by
        intro s t hst
        have : ¬ ε / 16 < (Yunit ω).2 (s, t) := by
          intro hlt
          exact hnotB ⟨s, t, hst, hlt⟩
        exact le_of_not_gt this
      have hzc_gt : M < zeroCount (bridgeExcursionWord (pfin n ω).1) (N n + 1) := by
        have hnotle : ¬ zeroCount (bridgeExcursionWord (pfin n ω).1) (N n + 1) ≤ M := by
          simpa [Zset] using hnotZ
        omega
      have hbound := dist_rescaledWordLooptree_codeSpace_le
        (n := N n) (x := (pfin n ω).1) (hx := hsum_eq) (r := r n) (hr := hr n)
        (d := (Yunit ω).2) (hd := hd) (δ := ε / 16) (ε := ε / 16)
        (hδ := by
          intro z
          have hz := ContinuousMap.dist_apply_le_dist (f := Mmat n ω) (g := (Yunit ω).2) z
          rw [Real.dist_eq] at hz
          exact hz.trans hdistMat)
        (hε := by
          intro s t hst
          have hzc_le : (1 : ℝ) /
              (zeroCount (bridgeExcursionWord (pfin n ω).1) (N n + 1) : ℝ) ≤
              1 / ((M : ℝ) + 1) := by
            have hden : (0 : ℝ) < (M : ℝ) + 1 := by positivity
            have hle : ((M : ℝ) + 1) ≤
                (zeroCount (bridgeExcursionWord (pfin n ω).1) (N n + 1) : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hzc_gt
            exact one_div_le_one_div_of_le hden hle
          exact hmod s t (hst.trans hzc_le))
      have hleW : dist (W n ω) (Rlim ω) ≤ 4 * (ε / 16 + ε / 16) := by
        simpa [W, Rlim] using hbound
      have hltε : dist (W n ω) (Rlim ω) < ε := by
        nlinarith
      exact (not_lt_of_ge hωS) hltε
    have hEsum0 : (volume : Measure unitInterval) Esum = 0 := by
      have h := ae_iff.mp (hSum_pfin n)
      simpa [Esum] using h
    have hEpm0 : (volume : Measure unitInterval) Epm = 0 := by
      have h := ae_iff.mp hYpm
      simpa [Epm] using h
    calc
      (volume : Measure unitInterval) Sbad
          ≤ (volume : Measure unitInterval) (A n ∪ Zset ∪ B M ∪ Esum ∪ Epm) :=
            measure_mono hSub
      _ ≤ (volume : Measure unitInterval) (A n) + (volume : Measure unitInterval) (Zset) +
            (volume : Measure unitInterval) (B M) + (volume : Measure unitInterval) (Esum) +
            (volume : Measure unitInterval) (Epm) := by
            calc
              _ ≤ (volume : Measure unitInterval) (A n ∪ Zset ∪ B M ∪ Esum) +
                    (volume : Measure unitInterval) (Epm) := measure_union_le _ _
              _ ≤ ((volume : Measure unitInterval) (A n ∪ Zset ∪ B M) +
                    (volume : Measure unitInterval) (Esum)) +
                    (volume : Measure unitInterval) (Epm) := by
                    gcongr
                    exact measure_union_le _ _
              _ ≤ (((volume : Measure unitInterval) (A n ∪ Zset) +
                    (volume : Measure unitInterval) (B M)) +
                    (volume : Measure unitInterval) (Esum)) +
                    (volume : Measure unitInterval) (Epm) := by
                    gcongr
                    exact measure_union_le _ _
              _ ≤ ((((volume : Measure unitInterval) (A n) +
                    (volume : Measure unitInterval) (Zset)) +
                    (volume : Measure unitInterval) (B M)) +
                    (volume : Measure unitInterval) (Esum)) +
                    (volume : Measure unitInterval) (Epm) := by
                    gcongr
                    exact measure_union_le _ _
      _ = (volume : Measure unitInterval) (A n) + (volume : Measure unitInterval) (Zset) +
            (volume : Measure unitInterval) (B M) := by
            rw [hEsum0, hEpm0]
            simp
      _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) :=
            add_le_add (add_le_add hAn hZn) hBM
      _ = ENNReal.ofReal (3 * η / 4) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by linarith)
  have hXZ_pair : TendstoInDistribution
      (fun n ω => (Xunit n ω, Rlim ω)) atTop (fun ω => (Yunit ω, Rlim ω))
      (fun _ => (volume : Measure unitInterval)) (volume : Measure unitInterval) := by
    refine tendstoInDistribution_of_ae_tendsto (l := atTop)
      (μ' := (volume : Measure unitInterval))
      (X := fun n ω => (Xunit n ω, Rlim ω))
      (Z := fun ω => (Yunit ω, Rlim ω))
      (fun n => ((hXmeas n).aemeasurable.prodMk hRlim_meas.aemeasurable))
      (hYmeas.aemeasurable.prodMk hRlim_meas.aemeasurable) ?_
    filter_upwards [hconv] with ω hω
    exact hω.2.prodMk_nhds (tendsto_const_nhds (x := Rlim ω))
  have hdist_pair : ∀ ε > 0, Tendsto (fun n =>
      (volume : Measure unitInterval)
        {ω | ε ≤ dist ((Xunit n ω, W n ω)) ((Xunit n ω, Rlim ω))}) atTop (𝓝 0) := by
    intro ε hε
    simpa only [dist_prod_same_left] using hdist ε hε
  have hPair : TendstoInDistribution
      (fun n ω => (Xunit n ω, W n ω)) atTop
      (fun ω => (Yunit ω, Rlim ω))
      (fun _ => (volume : Measure unitInterval)) (volume : Measure unitInterval) :=
    looptreeLimit_tendsto_inDistribution_of_tendsto_measure_dist
      (X := fun n ω => (Xunit n ω, Rlim ω))
      (Y := fun n ω => (Xunit n ω, W n ω))
      (Z := fun ω => (Yunit ω, Rlim ω))
      (μ := fun _ => (volume : Measure unitInterval))
      (Q := (volume : Measure unitInterval))
      hXZ_pair hdist_pair
      (fun n => (hXmeas n).aemeasurable.prodMk (hW_meas n).aemeasurable)
  have hTargetUnit := hPair.continuous_comp looptreeLimitReassoc_continuous
  let F : (n : ℕ) → looptreeLimitState (N n) → looptreeLimitTarget := fun n =>
    looptreeLimitTargetFun (r n) (hr n)
  have hLawF_unit : ∀ n, Measure.map
      (fun ω => looptreeLimitReassoc (Xunit n ω, W n ω))
      (volume : Measure unitInterval) =
      (goodLabelledBridgeLaw (ν n) : Measure (looptreeLimitState (N n))).map (F n) := by
    intro n
    have hae : (fun ω => looptreeLimitReassoc (Xunit n ω, W n ω)) =ᵐ[volume]
        fun ω => F n (pfin n ω) := by
      filter_upwards [hconv.mono (fun ω hω => hω.1 n)] with ω hω
      rw [hω]
      rfl
    rw [Measure.map_congr hae]
    calc
      Measure.map (fun ω => F n (pfin n ω)) (volume : Measure unitInterval)
          = Measure.map (F n) (Measure.map (pfin n) (volume : Measure unitInterval)) := by
              rw [Measure.map_map (measurable_of_countable (F n)) (hpfin_meas n)]
              rfl
      _ = Measure.map (F n)
            (goodLabelledBridgeLaw (ν n) : Measure (looptreeLimitState (N n))) := by
              rw [hLawP n]
  let G : D 1 ℝ × C(I, ℝ) → looptreeLimitTarget := looptreeLimitLimitTarget c
  have hLawLim_unit : Measure.map
      (fun ω => looptreeLimitReassoc (Yunit ω, Rlim ω))
      (volume : Measure unitInterval) =
      (L : Measure (D 1 ℝ × C(I, ℝ))).map G := by
    let H : looptreeLimitCode → looptreeLimitTarget := looptreeLimitCodeToTarget
    have hH_meas : Measurable H := looptreeLimitCodeToTarget_measurable
    have hmap1 : Measure.map
        (fun ω => looptreeLimitReassoc (Yunit ω, Rlim ω))
        (volume : Measure unitInterval) = (Measure.map Yunit (volume : Measure unitInterval)).map H := by
      rw [show (fun ω => looptreeLimitReassoc (Yunit ω, Rlim ω)) = H ∘ Yunit from rfl]
      rw [Measure.map_map hH_meas hYmeas]
    rw [hmap1, hYlaw]
    let F0 : D 1 ℝ × C(I, ℝ) → looptreeLimitCode := looptreeLimitLimitCode c
    have hmap2 : (Qlim : Measure looptreeLimitCode).map H =
        (L : Measure (D 1 ℝ × C(I, ℝ))).map (H ∘ F0) := by
      change ((L : Measure (D 1 ℝ × C(I, ℝ))).map F0).map H = _
      refine AEMeasurable.map_map_of_aemeasurable ?_ ?_
      · exact hH_meas.aemeasurable
      · change AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) =>
            (p, loopCode ((a + 1) / 2) p.1)) L
        exact hMat.aemeasurable_limit
    have hcomp_eq : H ∘ F0 = G := by
      funext p
      change looptreeLimitCodeToTarget (looptreeLimitLimitCode c p) = looptreeLimitLimitTarget c p
      simp only [looptreeLimitCodeToTarget, looptreeLimitLimitCode, looptreeLimitLimitTarget]
      rw [looptreeLimit_codeSpace_loopCode]
    rw [hmap2, hcomp_eq]
  change TendstoInDistribution
    (fun j (p : looptreeLimitState (N j)) => looptreeLimitTargetFun (r j) (hr j) p)
    atTop (fun p : D 1 ℝ × C(I, ℝ) => looptreeLimitLimitTarget c p)
    (fun j => (goodLabelledBridgeLaw (ν j) : Measure _)) (L : Measure _)
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact (measurable_of_countable (looptreeLimitTargetFun (r j) (hr j))).aemeasurable
  · have hLoopAe : AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) => loopCode c p.1) L :=
      measurable_snd.comp_aemeasurable hMat.aemeasurable_limit
    have hCodeAe : AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) =>
        codeSpace (loopCode c p.1)) L :=
      measurable_codeSpace.comp_aemeasurable hLoopAe
    have hMeasAe : AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) =>
        measuredPathLooptree c p.1) L :=
      hCodeAe.congr (Eventually.of_forall fun p => looptreeLimit_codeSpace_loopCode c p.1)
    have hSecondAe : AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) =>
        (loopCode c p.1, measuredPathLooptree c p.1)) L :=
      hLoopAe.prodMk hMeasAe
    have hIdAe : AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) => p) L := aemeasurable_id
    exact hIdAe.prodMk hSecondAe
  · have h0 := hTargetUnit.tendsto
    have hGoalFun : (fun n => (⟨Measure.map
          (fun p : looptreeLimitState (N n) =>
            looptreeLimitTargetFun (r n) (hr n) p)
          (goodLabelledBridgeLaw (ν n) : Measure _), inferInstance⟩ :
            ProbabilityMeasure looptreeLimitTarget)) =
        fun n => (⟨Measure.map
          (fun ω => looptreeLimitReassoc (Xunit n ω, W n ω))
          (volume : Measure unitInterval), inferInstance⟩ : ProbabilityMeasure looptreeLimitTarget) := by
      funext n
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map (looptreeLimitTargetFun (r n) (hr n))
          (goodLabelledBridgeLaw (ν n) : Measure (looptreeLimitState (N n))) =
        Measure.map (fun ω => looptreeLimitReassoc (Xunit n ω, W n ω))
          (volume : Measure unitInterval)
      exact (hLawF_unit n).symm
    have hGoalLim : (⟨Measure.map
          (fun p : D 1 ℝ × C(I, ℝ) => looptreeLimitLimitTarget c p)
          (L : Measure _), inferInstance⟩ : ProbabilityMeasure looptreeLimitTarget) =
        (⟨Measure.map
          (fun ω => looptreeLimitReassoc (Yunit ω, Rlim ω))
          (volume : Measure unitInterval), inferInstance⟩ : ProbabilityMeasure looptreeLimitTarget) := by
      apply ProbabilityMeasure.toMeasure_injective
      change Measure.map (looptreeLimitLimitTarget c)
          (L : Measure (D 1 ℝ × C(I, ℝ))) =
        Measure.map (fun ω => looptreeLimitReassoc (Yunit ω, Rlim ω))
          (volume : Measure unitInterval)
      exact (hLawLim_unit).symm
    rw [hGoalFun, hGoalLim]
    exact h0

end Arrays

section DiscreteLooptrees

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
  {ν : ∀ n : ℕ, ProbabilityMeasure (Fin (n + 1) → ℕ)} {r : ℕ → ℝ}

/-- Theorem 2.1(2). -/
theorem reduction_labelledBridge_looptree_converges (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hexch : ∀ n (p : Equiv.Perm (Fin (n + 1))),
      (ν n : Measure (Fin (n + 1) → ℕ)).map (fun x => x ∘ p) = (ν n : Measure (Fin (n + 1) → ℕ)))
    (hsum : ∀ n, ∀ᵐ x ∂(ν n : Measure (Fin (n + 1) → ℕ)), ∑ i, x i = n)
    (hr : ∀ n, 0 < r n) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun n (x : Fin (n + 1) → ℕ) => bridgePath n (r n) fun i => (x i : ℤ) - 1)
      atTop id (fun n => (ν n : Measure (Fin (n + 1) → ℕ))) (Q : Measure _))
    {a : ℝ} (ha : 0 ≤ a) (ha0 : T.β = 0 → a = 0)
    (hodd : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (ν n : Measure (Fin (n + 1) → ℕ)) {x | ε < |((Finset.univ.filter fun i => Even (x i)).card : ℝ) /
        (r n) ^ 2 - 2 * a * T.β|}) atTop (𝓝 0)) :
    (∀ᵐ p ∂(L : Measure (D 1 ℝ × C(I, ℝ))), ∀ s t : I,
      loopCode ((a + 1) / 2) p.1 (s, t) = looptreeDist ((a + 1) / 2) p.1 s t) ∧
    TendstoInDistribution
      (fun n (p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ)) =>
        let w := bridgeExcursionWord p.1
        ((bridgePath n (r n) (fun i => (w i : ℤ) - 1),
          gridPath n fun i => if hi : i < n + 1 then (p.2 ⟨i, hi⟩ : ℝ) / √(2 * r n) else 0),
          wordLooptreeMatrix n (r n) w, rescaledWordLooptree n (r n) (hr n) w))
      atTop (fun p => (p, loopCode ((a + 1) / 2) p.1, measuredPathLooptree ((a + 1) / 2) p.1))
      (fun n => (goodLabelledBridgeLaw (ν n) : Measure _)) (L : Measure _) := by
  simpa using labelledBridge_looptree_converges_array (N := id) (ν := ν) (r := r)
    hT hX hint hQ hL tendsto_id hexch hsum hr hr' hB ha ha0 hodd

end DiscreteLooptrees

end LevyMaps
