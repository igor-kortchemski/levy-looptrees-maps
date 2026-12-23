module

public import LevyMaps.Proofs.Levy.ExcursionConvergence
public import LevyMaps.Proofs.Levy.ProcessConvergence
public import LevyMaps.Proofs.Levy.BridgeConvergence

/-!
# Convergence of processes, bridges and excursions along a filter
-/

set_option autoImplicit false

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
open scoped NNReal ENNReal unitInterval

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {T : ι → LevyTriple} {X : ∀ i, Ω i → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
  {X' : Ω' → DLoc}

omit [l.IsCountablyGenerated] in
/-- Transition densities along a sequence tending to the filter converge uniformly. -/
private theorem tendstoUniformly_transitionDensity_comp
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → DLoc} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {X' : Ω' → DLoc}
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun i => transitionDensity (X i) (P i) t)
      (transitionDensity X' P' t) l)
    {u : ℕ → ι} (hu : Tendsto u atTop l) :
    ∀ t : ℝ≥0, 0 < t → TendstoUniformly
      (fun n => transitionDensity (X (u n)) (P (u n)) t) (transitionDensity X' P' t) atTop := by
  intro t ht v hv
  exact (hu.eventually ((hconv t ht) v hv)).mono fun _ hn x => hn x

/-- Uniform convergence of the transition densities at every positive time gives the convergence in law of the processes,
of the bridges and of the excursions, along a countably generated filter. -/
theorem tendsto_processes_of_density (hT : ∀ i, (T i).Admissible)
    (hX : ∀ i, IsLevyProcess (T i) (X i) (P i)) (hint : ∀ i, HasIntegrableCharFun (X i) (P i))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun i => transitionDensity (X i) (P i) t)
      (transitionDensity X' P' t) l) :
    (∀ b : ℝ≥0, 0 < b → TendstoInDistribution (fun i ω => DLoc.restrict b (X i ω)) l
      (fun ω => DLoc.restrict b (X' ω)) P P') ∧
    (∀ (x : ℝ) (Q : ι → ProbabilityMeasure (D 1 ℝ)) (Q' : ProbabilityMeasure (D 1 ℝ)),
      (∀ i, IsBridgeLawTo (X i) (P i) x (Q i)) → IsBridgeLawTo X' P' x Q' → Tendsto Q l (𝓝 Q')) ∧
    ∀ (Q : ι → ProbabilityMeasure (D 1 ℝ)) (Q' : ProbabilityMeasure (D 1 ℝ)),
      (∀ i, IsBridgeLaw (X i) (P i) (Q i)) → IsBridgeLaw X' P' Q' →
        Tendsto (fun i => (Q i).map vervaatD) l (𝓝 (Q'.map vervaatD)) := by
  have hproc : ∀ b : ℝ≥0, 0 < b → TendstoInDistribution
      (fun i ω => DLoc.restrict b (X i ω)) l (fun ω => DLoc.restrict b (X' ω)) P P' := by
    intro b hb
    refine ⟨fun i => ((DLoc.measurable_restrict b).comp (hX i).measurable).aemeasurable,
      ((DLoc.measurable_restrict b).comp hX'.measurable).aemeasurable, ?_⟩
    apply tendsto_iff_seq_tendsto.mpr
    intro u hu
    exact (tendstoInDistribution_restrict
      (Ω := fun n => Ω (u n)) (P := fun n => P (u n))
      (T := fun n => T (u n)) (X := fun n => X (u n))
      (fun n => hT (u n)) (fun n => hX (u n)) (fun n => hint (u n))
      hT' hX' hint' (tendstoUniformly_transitionDensity_comp hconv hu) b hb).tendsto
  have hbridge : ∀ (x : ℝ) (Q : ι → ProbabilityMeasure (D 1 ℝ)) (Q' : ProbabilityMeasure (D 1 ℝ)),
      (∀ i, IsBridgeLawTo (X i) (P i) x (Q i)) → IsBridgeLawTo X' P' x Q' →
        Tendsto Q l (𝓝 Q') := by
    intro x Q Q' hQ hQ'
    apply tendsto_iff_seq_tendsto.mpr
    intro u hu
    have h := (tendstoInDistribution_bridgeTo
      (Ω := fun n => Ω (u n)) (P := fun n => P (u n))
      (T := fun n => T (u n)) (X := fun n => X (u n))
      (fun n => hT (u n)) (fun n => hX (u n)) (fun n => hint (u n))
      hT' hX' hint' (tendstoUniformly_transitionDensity_comp hconv hu) x
      (Q := fun n => (Q (u n) : Measure (D 1 ℝ))) (Q' := (Q' : Measure (D 1 ℝ)))
      (fun n => hQ (u n)) hQ').tendsto
    simp only [Measure.map_id'] at h
    change Tendsto (fun n => ((Q (u n) : Measure (D 1 ℝ)).toProbabilityMeasure)) atTop
      (𝓝 ((Q' : Measure (D 1 ℝ)).toProbabilityMeasure)) at h
    simpa only [ProbabilityMeasure.toProbabilityMeasure_coe, Function.comp_def] using h
  have hexcursion : ∀ (Q : ι → ProbabilityMeasure (D 1 ℝ)) (Q' : ProbabilityMeasure (D 1 ℝ)),
      (∀ i, IsBridgeLaw (X i) (P i) (Q i)) → IsBridgeLaw X' P' Q' →
        Tendsto (fun i => (Q i).map vervaatD) l (𝓝 (Q'.map vervaatD)) := by
    intro Q Q' hQ hQ'
    have h0 : Tendsto Q l (𝓝 Q') :=
      hbridge 0 Q Q' (fun i => (hQ i).isBridgeLawTo) hQ'.isBridgeLawTo
    exact BGW.Probability.tendsto_map_of_ae_continuousAt h0
      (fun _ => measurable_vervaatD.aemeasurable)
      (hQ'.ae_continuousAt_vervaatD hT' hX' hint')
  exact ⟨hproc, hbridge, hexcursion⟩

end LevyMaps
