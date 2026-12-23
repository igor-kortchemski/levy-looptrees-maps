module

public import LevyMaps.Proofs.Corollary31.WordDefinitions
public import LevyMaps.Proofs.Corollary31.PrefixDensity
public import LevyMaps.Proofs.Corollary31.MovingRatio
public import LevyMaps.Proofs.Corollary31.Terminal
public import BGW.Skorokhod.Postcomp

/-!
# Walk bridges with a moving endpoint
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

namespace Cor31

open BGW.Probability.RandomWalk BGW.Probability.RealWalk BGW.StableTrees.Attraction
open BGW.Probability.BridgeConvergence (prefixLaw endValue windowExceed measurableSet_windowExceed)

private lemma floor_mul_le_self' {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) :
    ⌊s * n⌋₊ ≤ n := by
  have hnn : 0 ≤ s * (n : ℝ) := mul_nonneg hs0 (Nat.cast_nonneg n)
  have hle : (⌊s * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) :=
    (Nat.floor_le hnn).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  exact_mod_cast hle

private lemma measurable_centeredIncrements (m : ℕ) (μ : ℝ) :
    Measurable (fun y : Fin m → ℤ => centeredIncrements μ y) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j < m
  · have hcomp : Measurable (fun y : Fin m → ℤ => ((y ⟨j, hj⟩ : ℤ) : ℝ) - μ) :=
      ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        (measurable_pi_apply (⟨j, hj⟩ : Fin m))).sub_const μ
    simpa [centeredIncrements, hj] using hcomp
  · have hconst : Measurable (fun _ : Fin m → ℤ => (0 : ℝ)) := measurable_const
    simp [centeredIncrements, hj]

private lemma measurable_centeredPath (m : ℕ) (μ r : ℝ) :
    Measurable (fun y : Fin m → ℤ => centeredPath μ r y) :=
  (measurable_realStepPath 1 m r).comp (measurable_centeredIncrements m μ)

private lemma measurable_movingRatio (ν : Measure ℤ) (m : ℕ) (b : ℤ) (r s : ℝ) :
    Measurable (fun x : ℝ => movingRatio ν m b r s x) := by
  change Measurable (fun x : ℝ =>
    intWalkProb ν (m - ⌊s * m⌋₊)
        (b - ⌊r * x + (⌊s * m⌋₊ : ℝ) * mean ν + 1 / 2⌋) /
      intWalkProb ν m b)
  exact (measurable_of_countable (fun q : ℤ =>
      intWalkProb ν (m - ⌊s * m⌋₊) (b - q) / intWalkProb ν m b)).comp
    (Int.measurable_floor.comp (by fun_prop))

private noncomputable def centeredStepLaw (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨ν, inferInstance⟩ : ProbabilityMeasure ℤ)
    (fun j : ℤ => (j : ℝ) - mean ν)

private def extPrefix (m : ℕ) (x : Fin m → ℝ) : ℕ → ℝ :=
  fun i => if h : i < m then x ⟨i, h⟩ else 0

private lemma realStepPath_prefixVec {m : ℕ} (r : ℝ) (ω : ℕ → ℝ) :
    realStepPath 1 m r ω =
      realStepPath 1 m r (extPrefix m (prefixVec m ω)) := by
  ext t
  simp only [realStepPath_apply]
  congr 1
  unfold partialSum
  apply Finset.sum_congr rfl
  intro i hi
  have hk : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) (by
    rw [mul_comm]
    exact floor_mul_le_self' t.2.1 (by simpa using t.2.2) m)
  simp [extPrefix, prefixVec, hk]

private lemma stepPathLaw_centered_eq (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (m : ℕ) (B : ℕ → ℝ) :
    stepPathLaw (centeredStepLaw ν) 1 B m =
      (ProbabilityMeasure.map (⟨intIncrementLaw ν m, inferInstance⟩ :
          ProbabilityMeasure (Fin m → ℤ)) (fun y => centeredPath (mean ν) (B m) y)) := by
  apply ProbabilityMeasure.toMeasure_injective
  let pathMap : (Fin m → ℝ) → D 1 ℝ := fun x => realStepPath 1 m (B m) (extPrefix m x)
  have hpathMap : Measurable pathMap :=
    (measurable_realStepPath 1 m (B m)).comp (measurable_pi_iff.mpr fun j => by
      by_cases hj : j < m
      · have hcomp : Measurable (fun x : Fin m → ℝ => x ⟨j, hj⟩) :=
          measurable_pi_apply (⟨j, hj⟩ : Fin m)
        simpa [extPrefix, hj] using hcomp
      · simp [extPrefix, hj])
  have hfun : (realStepPath 1 m (B m) : (ℕ → ℝ) → D 1 ℝ) = pathMap ∘ prefixVec m := by
    funext ω
    exact realStepPath_prefixVec (B m) ω
  have hctr_meas : Measurable
      (fun y : Fin m → ℤ => fun i : Fin m => ((y i : ℤ) : ℝ) - mean ν) := by
    apply measurable_pi_iff.mpr
    intro i
    exact ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (measurable_pi_apply i)).sub_const (mean ν)
  have hpi : Measure.pi (fun _ : Fin m => (centeredStepLaw ν : Measure ℝ)) =
      (intIncrementLaw ν m).map
        (fun y : Fin m → ℤ => fun i : Fin m => ((y i : ℤ) : ℝ) - mean ν) := by
    have hν : (centeredStepLaw ν : Measure ℝ) =
        ν.map (fun z : ℤ => (z : ℝ) - mean ν) := rfl
    rw [intIncrementLaw]
    rw [hν]
    exact (Measure.pi_map_pi (μ := fun _ : Fin m => ν)
      (f := fun _ (z : ℤ) => (z : ℝ) - mean ν)
      (fun _ => (measurable_of_countable _).aemeasurable)).symm
  have hcomp : pathMap ∘ (fun y : Fin m → ℤ => fun i : Fin m => ((y i : ℤ) : ℝ) - mean ν) =
      (fun y : Fin m → ℤ => centeredPath (mean ν) (B m) y) := by
    funext y
    apply congrArg (realStepPath 1 m (B m))
    funext j
    by_cases hj : j < m
    · simp [extPrefix, centeredIncrements, hj]
    · simp [extPrefix, centeredIncrements, hj]
  calc
    (stepPathLaw (centeredStepLaw ν) 1 B m : Measure (D 1 ℝ))
        = Measure.map (realStepPath 1 m (B m))
            (iidLaw (centeredStepLaw ν) : Measure (ℕ → ℝ)) := by
          rw [coe_stepPathLaw]
    _ = Measure.map pathMap
          (Measure.map (prefixVec m) (iidLaw (centeredStepLaw ν) : Measure (ℕ → ℝ))) := by
          rw [Measure.map_map hpathMap (measurable_prefixVec m)]
          rw [hfun]
    _ = Measure.map pathMap
          (Measure.pi (fun _ : Fin m => (centeredStepLaw ν : Measure ℝ))) := by
          rw [iidLaw_map_prefix]
    _ = Measure.map pathMap
          ((intIncrementLaw ν m).map
            (fun y : Fin m → ℤ => fun i : Fin m => ((y i : ℤ) : ℝ) - mean ν)) := by
          rw [hpi]
    _ = Measure.map (pathMap ∘
          (fun y : Fin m → ℤ => fun i : Fin m => ((y i : ℤ) : ℝ) - mean ν))
            (intIncrementLaw ν m) := by
          rw [Measure.map_map hpathMap hctr_meas]
    _ = (Measure.pi (fun _ : Fin m => ν)).map
          (fun y : Fin m → ℤ => centeredPath (mean ν) (B m) y) := by
          rw [hcomp, intIncrementLaw]

private def shiftPath (T c : ℝ) : D T ℝ → D T ℝ :=
  BGW.Skorokhod.D.postcomp (T := T)
    ⟨fun y : ℝ => y + c, continuous_id.add continuous_const⟩

private lemma shiftPath_apply {T c : ℝ} (f : D T ℝ) (t : Set.Icc (0 : ℝ) T) :
    shiftPath T c f t = f t + c := rfl

private lemma shiftPath_measurable (T c : ℝ) : Measurable (shiftPath T c) :=
  BGW.Skorokhod.D.measurable_postcomp _

private lemma shiftPath_continuous (T c : ℝ) : Continuous (shiftPath T c) :=
  BGW.Skorokhod.D.continuous_postcomp _

private lemma shiftPath_restrict {T a : ℝ} (h : a ≤ T) (c : ℝ) (f : D T ℝ) :
    BGW.Skorokhod.restrict h (shiftPath T c f) =
      shiftPath a c (BGW.Skorokhod.restrict h f) := by
  ext t
  rfl

private lemma shiftPath_add (T c₁ c₂ : ℝ) (f : D T ℝ) :
    shiftPath T c₁ (shiftPath T c₂ f) = shiftPath T (c₁ + c₂) f := by
  ext t
  rw [shiftPath_apply, shiftPath_apply, shiftPath_apply]
  ring

private lemma shiftPath_zero (T : ℝ) (f : D T ℝ) : shiftPath T 0 f = f := by
  ext t
  simp [shiftPath_apply]

private lemma shiftPath_comp_neg (T c : ℝ) (f : D T ℝ) :
    shiftPath T c (shiftPath T (-c) f) = f := by
  rw [shiftPath_add, add_neg_cancel, shiftPath_zero]

private lemma prefixLaw_map_shiftPath (P : ProbabilityMeasure (D 1 ℝ))
    (s : ℝ≥0) (hs : s ≤ 1) (c : ℝ) :
    prefixLaw (P.map (shiftPath 1 c)) s hs = (prefixLaw P s hs).map (shiftPath (s : ℝ) c) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((P : Measure (D 1 ℝ)).map (shiftPath 1 c)).map
      (BGW.Skorokhod.restrict (show (s : ℝ) ≤ 1 by exact_mod_cast hs)) =
    (((P : Measure (D 1 ℝ)).map
        (BGW.Skorokhod.restrict (show (s : ℝ) ≤ 1 by exact_mod_cast hs))).map
      (shiftPath (s : ℝ) c))
  rw [Measure.map_map (BGW.Skorokhod.measurable_restrict _) (shiftPath_measurable 1 c),
    Measure.map_map (shiftPath_measurable (s : ℝ) c) (BGW.Skorokhod.measurable_restrict _)]
  apply congrArg (fun g : D 1 ℝ → D (s : ℝ) ℝ => Measure.map g (P : Measure (D 1 ℝ)))
  funext f
  exact shiftPath_restrict (show (s : ℝ) ≤ 1 by exact_mod_cast hs) c f

private lemma preimage_windowExceed_shiftPath (z : ℝ) {δ ε : ℝ} :
    shiftPath 1 (-z) ⁻¹' windowExceed (T := 1) (1 - δ) ε =
      {f : D 1 ℝ | ∃ t : Set.Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧ ε < |f t - z|} := by
  ext f
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by simpa [shiftPath_apply, sub_eq_add_neg] using h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, by simpa [shiftPath_apply, sub_eq_add_neg] using h⟩

private lemma stableBridgeAtLaw_terminalWindow {α z : ℝ} (hα : 1 < α ∧ α ≤ 2)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, (stableBridgeAtLaw α z : Measure (D 1 ℝ))
      {f | ∃ t : Set.Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧ ε < |f t - z|} < ENNReal.ofReal η := by
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  have hδ (m : ℕ) : δ m ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  let A : ℕ → Set (D 1 ℝ) := fun m =>
    {f | ∃ t : Set.Icc (0 : ℝ) 1, 1 - δ m ≤ (t : ℝ) ∧ ε < |f t - z|}
  have hA (m : ℕ) : MeasurableSet (A m) := by
    have hw : MeasurableSet (windowExceed (T := 1) (1 - δ m) ε) :=
      measurableSet_windowExceed (by linarith [(hδ m).2]) (by linarith [(hδ m).1])
    have hpre : A m = shiftPath 1 (-z) ⁻¹' windowExceed (T := 1) (1 - δ m) ε :=
      (preimage_windowExceed_shiftPath z).symm
    rw [hpre]
    exact hw.preimage (shiftPath_continuous 1 (-z)).measurable
  have hanti : Antitone A := by
    intro m m' hmm' f hf
    obtain ⟨t, ht, hεf⟩ := hf
    have hm : (m : ℝ) ≤ m' := by exact_mod_cast hmm'
    have hle : δ m' ≤ δ m := one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨t, by linarith, hεf⟩
  have hnull : (stableBridgeAtLaw α z : Measure (D 1 ℝ)) (⋂ m, A m) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [stableBridgeAtLaw_endpoints hα z] with f hf hmem
    have hlim : Tendsto f (𝓝[<] (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1)) (𝓝 z) := by
      rw [← hf.2.2]
      exact (isCadlag f).tendsto_nhdsLT_leftLim _
    have hev : ∀ᶠ t in 𝓝[<] (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1),
        |f t - z| < ε := by
      have hdist := Metric.tendsto_nhds.mp hlim ε hε
      filter_upwards [hdist] with t ht
      rwa [Real.dist_eq] at ht
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (K := ℝ) hr
    have hδm : δ m < r := by
      have hle : δ m ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    obtain ⟨t, ht, hεf⟩ := mem_iInter.mp hmem m
    by_cases ht1 : (t : ℝ) = 1
    · have ht_eq : t = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext ht1
      have hz : f t - z = 0 := by rw [ht_eq]; exact sub_eq_zero.mpr hf.2.1
      rw [hz, abs_zero] at hεf
      linarith
    · have ht_ne : t ≠ ⟨1, zero_le_one, le_rfl⟩ := fun h => ht1 (by simpa using congrArg Subtype.val h)
      have htlt : t < ⟨1, zero_le_one, le_rfl⟩ := lt_of_le_of_ne t.2.2 ht_ne
      have hdist : dist t (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) < r := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [t.2.2, ht, hδm]
      have hclose := hball hdist htlt
      linarith
  have hlim := tendsto_measure_iInter_atTop (fun m => (hA m).nullMeasurableSet) hanti
    ⟨0, measure_ne_top (stableBridgeAtLaw α z : Measure (D 1 ℝ)) _⟩
  rw [hnull] at hlim
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  exact ⟨δ m, hδ m, hm⟩

/-- Full (J_1) convergence of the walk bridge with a moving integer endpoint and
real centering. The endpoint of the limit can be any real number. -/
theorem centeredBridge_tendsto (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {α : ℝ} {a : ℕ → ℝ} (ha : Monotone a)
    (hint : Integrable (fun j : ℤ => (j : ℝ)) ν) (hspan : ¬ IsLatticeLaw ν)
    (h : IsStableAttracted ν α (mean ν) a)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {b : ℕ → ℤ} {z : ℝ}
    (hz : Tendsto (fun k => ((b k : ℝ) - m k * mean ν) / a (m k)) atTop (𝓝 z))
    (hb : ∀ k, intIncrementLaw ν (m k) (endpointEvent (m k) (b k)) ≠ 0) :
    Tendsto (fun k => centeredBridgeLaw ν (m k) (b k) (a (m k)) (hb k)) atTop
      (𝓝 (stableBridgeAtLaw α z)) := by
  have hα : 1 < α ∧ α ≤ 2 := h.alpha_mem
  let B : ℕ → ProbabilityMeasure (D 1 ℝ) := fun k =>
    centeredBridgeLaw ν (m k) (b k) (a (m k)) (hb k)
  let Q : ProbabilityMeasure (D 1 ℝ) := stableProcessLaw α 1
  let Qbr : ProbabilityMeasure (D 1 ℝ) := stableBridgeAtLaw α z
  let U : ℕ → ProbabilityMeasure (D 1 ℝ) := fun k =>
    ProbabilityMeasure.map
      (⟨intIncrementLaw ν (m k), inferInstance⟩ : ProbabilityMeasure (Fin (m k) → ℤ))
      (fun y => centeredPath (mean ν) (a (m k)) y)
  have hprefix : ∀ (s : ℝ≥0) (hs : s ∈ Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => prefixLaw (B k) s hs.2.le) atTop
        (𝓝 (prefixLaw Qbr s hs.2.le)) := by
    intro s hs
    let ρ : ℕ → D (s : ℝ) ℝ → ℝ := fun k f =>
      movingRatio ν (m k) (b k) (a (m k)) s (endValue s f)
    let rhoLimit : D (s : ℝ) ℝ → ℝ := fun f =>
      stableDensityAt α (1 - (s : ℝ)) (z - endValue s f) / Scalar.stableDensity α z
    have hs0 : 0 < (s : ℝ) := by exact_mod_cast hs.1
    have hs1 : (s : ℝ) < 1 := by exact_mod_cast hs.2
    have hsle : (s : ℝ) ≤ 1 := hs1.le
    have hreal : IsRealStableAttracted (centeredStepLaw ν) α a := by
      simpa only [centeredStepLaw] using isRealStableAttracted_centered ν h
    have hU : Tendsto U atTop (𝓝 Q) := by
      have hstep := hreal.tendsto_stepPathLaw (T := 1) one_pos
      have hcomp := hstep.comp hm
      refine hcomp.congr' ?_
      filter_upwards with k
      exact stepPathLaw_centered_eq ν (m k) a
    have hQa : ∀ᵐ x : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
        ContinuousAt x ⟨(s : ℝ), s.coe_nonneg, by exact_mod_cast hs.2.le⟩ :=
      ae_continuousAt_stableProcessLaw hα one_pos
        ⟨(s : ℝ), s.coe_nonneg, by exact_mod_cast hs.2.le⟩
    obtain ⟨N, hN⟩ := h.pos
    have ha_pos : ∀ᶠ k in atTop, 0 < a (m k) :=
      (hm.eventually (eventually_ge_atTop N)).mono fun k hk => hN (m k) hk
    have hBden : ∀ᶠ k in atTop,
        ((prefixLaw (B k) s hs.2.le : ProbabilityMeasure (D (s : ℝ) ℝ)) :
          Measure (D (s : ℝ) ℝ)) =
          ((prefixLaw (U k) s hs.2.le : ProbabilityMeasure (D (s : ℝ) ℝ)) :
            Measure (D (s : ℝ) ℝ)).withDensity
              (fun x => ENNReal.ofReal (ρ k x)) := by
      filter_upwards [ha_pos] with k hr
      have hdens := centeredBridge_prefix_density ν hr (hb k) s hs
      have hdens' : ((prefixLaw (B k) s hs.2.le : ProbabilityMeasure (D (s : ℝ) ℝ)) :
            Measure (D (s : ℝ) ℝ)) =
          ((intIncrementLaw ν (m k)).map (fun y =>
            BGW.Skorokhod.restrict (show (s : ℝ) ≤ 1 by exact_mod_cast hs.2.le)
              (centeredPath (mean ν) (a (m k)) y))).withDensity
              (fun x => ENNReal.ofReal (ρ k x)) := by
        simpa only [B, ρ] using hdens
      have hUa : ((prefixLaw (U k) s hs.2.le : ProbabilityMeasure (D (s : ℝ) ℝ)) :
            Measure (D (s : ℝ) ℝ)) =
          (intIncrementLaw ν (m k)).map (fun y =>
            BGW.Skorokhod.restrict (show (s : ℝ) ≤ 1 by exact_mod_cast hs.2.le)
              (centeredPath (mean ν) (a (m k)) y)) := by
        change ((intIncrementLaw ν (m k)).map
            (fun y => centeredPath (mean ν) (a (m k)) y)).map
            (BGW.Skorokhod.restrict (show (s : ℝ) ≤ 1 by exact_mod_cast hs.2.le)) = _
        rw [Measure.map_map (BGW.Skorokhod.measurable_restrict _)
          (measurable_centeredPath (m k) (mean ν) (a (m k)))]
        rfl
      rw [hdens', hUa]
    have hQden : ((prefixLaw Qbr s hs.2.le : ProbabilityMeasure (D (s : ℝ) ℝ)) :
          Measure (D (s : ℝ) ℝ)) =
        ((prefixLaw Q s hs.2.le : ProbabilityMeasure (D (s : ℝ) ℝ)) :
          Measure (D (s : ℝ) ℝ)).withDensity (fun x => ENNReal.ofReal (rhoLimit x)) := by
      have hBpref : ((prefixLaw Qbr s hs.2.le : ProbabilityMeasure (D (s : ℝ) ℝ)) :
            Measure (D (s : ℝ) ℝ)) =
          bridgePrefixLawAt α z (s : ℝ) s.coe_nonneg
            (stableProcessLaw α (s : ℝ) : Measure (D (s : ℝ) ℝ)) := by
        change (stableBridgeAtLaw α z : Measure (D 1 ℝ)).map
            (BGW.Skorokhod.restrict hs1.le) = _
        exact map_restrict_stableBridgeAtLaw hα z hs0 hs1
      have hQpref : ((prefixLaw Q s hs.2.le : ProbabilityMeasure (D (s : ℝ) ℝ)) :
            Measure (D (s : ℝ) ℝ)) =
          (stableProcessLaw α (s : ℝ) : Measure (D (s : ℝ) ℝ)) := by
        change (stableProcessLaw α 1 : Measure (D 1 ℝ)).map
            (BGW.Skorokhod.restrict hsle) = _
        exact congrArg (fun P : ProbabilityMeasure (D (s : ℝ) ℝ) =>
            (P : Measure (D (s : ℝ) ℝ)))
          (map_restrict_stableProcessLaw (T := 1) (a := (s : ℝ)) hα hs0 hsle)
      rw [hBpref, hQpref]
      simp only [bridgePrefixLawAt, bridgePrefixWeightAt, rhoLimit, endValue]
    have hρm : ∀ k, Measurable (ρ k) := by
      intro k
      exact (measurable_movingRatio ν (m k) (b k) (a (m k)) (s : ℝ)).comp
        (measurable_eval (T := (s : ℝ)) (E := ℝ) ⟨(s : ℝ), s.coe_nonneg, le_rfl⟩)
    have hrhoLimit_cont : Continuous rhoLimit := by
      have hstable_cont : Continuous (fun x : ℝ => stableDensityAt α (1 - (s : ℝ)) x) := by
        unfold stableDensityAt
        exact continuous_const.mul
          ((Scalar.continuous_stableDensity hα).comp (continuous_const.mul continuous_id))
      have hend_cont : Continuous (fun f : D (s : ℝ) ℝ => endValue s f) :=
        (lipschitzWith_one_eval_right (E := ℝ) (T := (s : ℝ)) s.coe_nonneg).continuous
      exact (hstable_cont.comp (continuous_const.sub hend_cont)).div_const _
    have hmrat := movingRatio_limit ν ha hint hspan h hm hz
      (s := (s : ℝ)) (show (s : ℝ) ∈ Ioo (0 : ℝ) 1 from ⟨hs0, hs1⟩)
    have hρ : ∀ {x : ℕ → D (s : ℝ) ℝ} {y : D (s : ℝ) ℝ},
        Tendsto x atTop (𝓝 y) → Tendsto (fun k => ρ k (x k)) atTop (𝓝 (rhoLimit y)) := by
      intro x y hx
      have hend : Tendsto (fun k => endValue s (x k)) atTop (𝓝 (endValue s y)) :=
        ((lipschitzWith_one_eval_right (E := ℝ) (T := (s : ℝ)) s.coe_nonneg).continuous.tendsto y).comp hx
      change Tendsto (fun k => movingRatio ν (m k) (b k) (a (m k)) (s : ℝ) (endValue s (x k)))
        atTop (𝓝 (stableDensityAt α (1 - (s : ℝ)) (z - endValue s y) / Scalar.stableDensity α z))
      exact hmrat.2 hend
    have hbound : ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x : D (s : ℝ) ℝ,
        0 ≤ ρ k x ∧ ρ k x ≤ C := by
      obtain ⟨C, hC⟩ := hmrat.1
      refine ⟨C, ?_⟩
      filter_upwards [hC] with k hk x
      exact hk (endValue s x)
    exact BGW.Probability.BridgeConvergence.tendsto_prefixLaw_of_withDensity
      U B Q Qbr hs ρ rhoLimit hU hQa hBden hQden hρm hrhoLimit_cont.measurable hρ hbound
  let B' : ℕ → ProbabilityMeasure (D 1 ℝ) := fun k => (B k).map (shiftPath 1 (-z))
  let Q' : ProbabilityMeasure (D 1 ℝ) := Qbr.map (shiftPath 1 (-z))
  have hprefix' : ∀ (s : ℝ≥0) (hs : s ∈ Ioo (0 : ℝ≥0) 1),
      Tendsto (fun k => prefixLaw (B' k) s (by exact hs.2.le)) atTop
        (𝓝 (prefixLaw Q' s (by exact hs.2.le))) := by
    intro s hs
    have hps := hprefix s hs
    have h1 : ∀ k, prefixLaw (B' k) s hs.2.le =
        (prefixLaw (B k) s hs.2.le).map (shiftPath (s : ℝ) (-z)) :=
      fun k => prefixLaw_map_shiftPath (B k) s hs.2.le (-z)
    have h2 : prefixLaw Q' s hs.2.le =
        (prefixLaw Qbr s hs.2.le).map (shiftPath (s : ℝ) (-z)) :=
      prefixLaw_map_shiftPath Qbr s hs.2.le (-z)
    have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun k => prefixLaw (B k) s hs.2.le) (prefixLaw Qbr s hs.2.le) hps
      (shiftPath_continuous (s : ℝ) (-z))
    rw [show prefixLaw Q' s (by exact hs.2.le) =
        (prefixLaw Qbr s hs.2.le).map (shiftPath (s : ℝ) (-z)) from h2]
    refine hmap.congr' ?_
    filter_upwards with k
    exact (h1 k).symm
  have hBterminal' : ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ k in atTop,
        (B' k : Measure (D 1 ℝ)) (windowExceed (T := 1) (1 - δ) ε) < ENNReal.ofReal η := by
    intro ε η hε hη
    obtain ⟨δ, hδ, hk⟩ := centeredBridge_terminal ν ha hint hspan h hm hz hb ε η hε hη
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hk] with k hk
    have hwin_meas : MeasurableSet (windowExceed (T := 1) (1 - δ) ε) :=
      measurableSet_windowExceed (by linarith [hδ.2]) (by linarith [hδ.1])
    have hpre : shiftPath 1 (-z) ⁻¹' windowExceed (T := 1) (1 - δ) ε =
        {f : D 1 ℝ | ∃ t : Set.Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧ ε < |f t - z|} :=
      preimage_windowExceed_shiftPath z
    calc
      (B' k : Measure (D 1 ℝ)) (windowExceed (T := 1) (1 - δ) ε)
          = (B k : Measure (D 1 ℝ)) (shiftPath 1 (-z) ⁻¹' windowExceed (T := 1) (1 - δ) ε) := by
            change (((B k : Measure (D 1 ℝ)).map (shiftPath 1 (-z)))
                (windowExceed (T := 1) (1 - δ) ε)) = _
            rw [Measure.map_apply (shiftPath_measurable 1 (-z)) hwin_meas]
      _ = (B k : Measure (D 1 ℝ))
            {f | ∃ t : Set.Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧ ε < |f t - z|} := by
            rw [hpre]
      _ < ENNReal.ofReal η := hk
  have hQterminal' : ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1,
        (Q' : Measure (D 1 ℝ)) (windowExceed (T := 1) (1 - δ) ε) < ENNReal.ofReal η := by
    intro ε η hε hη
    obtain ⟨δ, hδ, hQ⟩ := stableBridgeAtLaw_terminalWindow (z := z) hα hε hη
    refine ⟨δ, hδ, ?_⟩
    have hwin_meas : MeasurableSet (windowExceed (T := 1) (1 - δ) ε) :=
      measurableSet_windowExceed (by linarith [hδ.2]) (by linarith [hδ.1])
    have hpre : shiftPath 1 (-z) ⁻¹' windowExceed (T := 1) (1 - δ) ε =
        {f : D 1 ℝ | ∃ t : Set.Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧ ε < |f t - z|} :=
      preimage_windowExceed_shiftPath z
    calc
      (Q' : Measure (D 1 ℝ)) (windowExceed (T := 1) (1 - δ) ε)
          = (Qbr : Measure (D 1 ℝ)) (shiftPath 1 (-z) ⁻¹' windowExceed (T := 1) (1 - δ) ε) := by
            change (((Qbr : Measure (D 1 ℝ)).map (shiftPath 1 (-z)))
                (windowExceed (T := 1) (1 - δ) ε)) = _
            rw [Measure.map_apply (shiftPath_measurable 1 (-z)) hwin_meas]
      _ = (Qbr : Measure (D 1 ℝ))
            {f | ∃ t : Set.Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧ ε < |f t - z|} := by
            rw [hpre]
      _ < ENNReal.ofReal η := hQ
  have hB' : Tendsto B' atTop (𝓝 Q') :=
    BGW.Probability.BridgeConvergence.tendsto_of_prefixLaw_tendsto
      B' Q' hprefix' hBterminal' hQterminal'
  have hBback : ∀ k, B k = (B' k).map (shiftPath 1 z) := by
    intro k
    apply ProbabilityMeasure.toMeasure_injective
    change (B k : Measure (D 1 ℝ)) =
      (((B k : Measure (D 1 ℝ)).map (shiftPath 1 (-z))).map (shiftPath 1 z))
    rw [Measure.map_map (shiftPath_measurable 1 z) (shiftPath_measurable 1 (-z))]
    have hcomp : (shiftPath 1 z) ∘ (shiftPath 1 (-z)) = id := by
      funext f
      exact shiftPath_comp_neg 1 z f
    rw [hcomp, Measure.map_id]
  have hQback : Qbr = Q'.map (shiftPath 1 z) := by
    apply ProbabilityMeasure.toMeasure_injective
    change (Qbr : Measure (D 1 ℝ)) =
      (((Qbr : Measure (D 1 ℝ)).map (shiftPath 1 (-z))).map (shiftPath 1 z))
    rw [Measure.map_map (shiftPath_measurable 1 z) (shiftPath_measurable 1 (-z))]
    have hcomp : (shiftPath 1 z) ∘ (shiftPath 1 (-z)) = id := by
      funext f
      exact shiftPath_comp_neg 1 z f
    rw [hcomp, Measure.map_id]
  have hmapback := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous B' Q' hB'
    (shiftPath_continuous 1 z)
  change Tendsto B atTop (𝓝 Qbr)
  rw [hQback]
  refine hmapback.congr' ?_
  filter_upwards with k
  exact (hBback k).symm

end Cor31

end LevyMaps
