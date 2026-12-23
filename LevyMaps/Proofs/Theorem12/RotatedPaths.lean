module

public import LevyMaps.Proofs.Theorem12.BridgeClock
public import LevyMaps.Proofs.Theorem12.PairCodes
public import LevyMaps.Proofs.Theorem12.WordCodesLimit
public import LevyMaps.Proofs.Theorem12.VervaatWord
public import LevyMaps.Proofs.Levy.BridgeMinimum
public import LevyMaps.Proofs.Levy.NoNegJump
public import BGW.Skorokhod.VervaatMeasurable

/-!
# Convergence of the paths of random words read from their first minimum
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}

private lemma mapLimit_isTightMeasureSet_range_of_tendsto_prob {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] [CompleteSpace E] [BorelSpace E]
    {ν : ℕ → ProbabilityMeasure E} {νlim : ProbabilityMeasure E}
    (h : Tendsto ν atTop (𝓝 νlim)) :
    IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ Set.range ν} := by
  have hcomp : IsCompact (insert νlim (Set.range ν)) := h.isCompact_insert_range
  have hsub : closure (Set.range ν) ⊆ insert νlim (Set.range ν) :=
    closure_minimal (Set.subset_insert _ _) hcomp.isClosed
  have hcl : IsCompact (closure (Set.range ν)) :=
    hcomp.of_isClosed_subset isClosed_closure hsub
  exact isTightMeasureSet_of_isCompact_closure (S := Set.range ν) hcl

private lemma mapLimit_hbdd_of_tendstoInDistribution {N : ℕ → ℕ} {r : ℕ → ℝ}
    {ν : ∀ j, Measure (Fin (N j + 1) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)]
    {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hpath : TendstoInDistribution (fun j (ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) =>
      arrangedPath (r j) ω) atTop (fun f : D 1 ℝ => f) (fun j => arrangedLaw (ν j)) Q) :
    ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η := by
  intro η hη
  let Qprob : ProbabilityMeasure (D 1 ℝ) := ⟨Q, inferInstance⟩
  let Pseq : ℕ → ProbabilityMeasure (D 1 ℝ) := fun j =>
    ⟨(arrangedLaw (ν j)).map (arrangedPath (r j)), inferInstance⟩
  have hP : Tendsto Pseq atTop (𝓝 Qprob) := by
    convert hpath.tendsto using 1
    ext x
    simp [Qprob]
  let mapLimitSecondCountable : SecondCountableTopology (D 1 ℝ) := inferInstance
  let mapLimitMetricSpace : MetricSpace (D 1 ℝ) := TopologicalSpace.completelyMetrizableMetric _
  let mapLimitCompleteSpace : CompleteSpace (D 1 ℝ) :=
    TopologicalSpace.complete_completelyMetrizableMetric _
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) | μ ∈ Set.range Pseq} :=
    mapLimit_isTightMeasureSet_range_of_tendsto_prob hP
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  obtain ⟨C, hC, hCmeas⟩ := htight (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  have hCclosed : IsCompact (closure C) := by rwa [hC.isClosed.closure_eq]
  obtain ⟨⟨K, hKbdd, hKval⟩, -⟩ :=
    bounded_and_modulus_of_isCompact_closure (T := (1 : ℝ)) zero_lt_one hCclosed
  have hKvalC : ∀ f ∈ C, ∀ t : I, f t ∈ K := fun f hf => hKval f hf
  obtain ⟨A, hA⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hKbdd
  refine ⟨A, ?_⟩
  filter_upwards with j
  have hsub : {ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) |
      ∃ u : I, A < |arrangedPath (r j) ω u|} ⊆ (arrangedPath (r j)) ⁻¹' (Cᶜ) := by
    intro ω hω hmem
    obtain ⟨u, hu⟩ := hω
    have hx : arrangedPath (r j) ω u ∈ K := hKvalC _ hmem u
    have hball : arrangedPath (r j) ω u ∈ Metric.closedBall (0 : ℝ) A := hA hx
    have habs : |arrangedPath (r j) ω u| ≤ A := by
      simpa [Real.dist_eq] using Metric.mem_closedBall.mp hball
    linarith
  have hmeas : MeasurableSet (Cᶜ) := hC.isClosed.measurableSet.compl
  have hpath_meas : Measurable (arrangedPath (n := N j + 1) (r j)) :=
    measurable_of_countable (arrangedPath (n := N j + 1) (r j))
  have hmap_apply : arrangedLaw (ν j) ((arrangedPath (r j)) ⁻¹' Cᶜ) =
      ((Pseq j : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) Cᶜ := by
    change arrangedLaw (ν j) ((arrangedPath (r j)) ⁻¹' Cᶜ) =
      (arrangedLaw (ν j)).map (arrangedPath (r j)) Cᶜ
    exact (Measure.map_apply hpath_meas hmeas).symm
  exact (measure_mono hsub).trans (hmap_apply.le.trans (hCmeas (Pseq j) ⟨Pseq j, ⟨j, rfl⟩, rfl⟩))

private lemma vervaatD_arrangedPath_eq_wordPath {N : ℕ} {r : ℝ} (hr : 0 < r)
    (ω : (Fin (N + 1) → ℕ) × Equiv.Perm (Fin (N + 1)))
    (hx : ∑ i, ω.1 i + 1 = N + 1) :
    vervaatD (arrangedPath (n := N + 1) r ω) =
      wordPath (N + 1) r (rotatedWord minIndex ω) := by
  simpa only [arrangedPath, rotatedWord] using vervaatD_wordPath ω.1 hx ω.2 hr

private lemma arrangedLaw_map_vervaatD_eq {N : ℕ} {r : ℝ} (hr : 0 < r)
    {ν : Measure (Fin (N + 1) → ℕ)} [IsProbabilityMeasure ν]
    (hsum : ∀ᵐ x ∂ν, ∑ i, x i + 1 = N + 1) :
    (arrangedLaw ν).map (fun ω => vervaatD (arrangedPath (n := N + 1) r ω)) =
      (arrangedLaw ν).map (fun ω => wordPath (N + 1) r (rotatedWord minIndex ω)) := by
  apply Measure.map_congr
  have hae : ∀ᵐ ω ∂arrangedLaw ν, ∑ i, ω.1 i + 1 = N + 1 :=
    Measure.quasiMeasurePreserving_fst.ae hsum
  filter_upwards [hae] with ω hω
  exact vervaatD_arrangedPath_eq_wordPath hr ω hω

/-- If the coding bridges of random words converge in law to the bridge of `X`, then so do their paths, which are
bounded in probability, and the paths read from their first minimum converge in law to the excursion of `X`. -/
theorem IsBridgeLaw.tendstoInDistribution_rotatedPaths (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) {N : ℕ → ℕ} {r : ℕ → ℝ}
    {ν : ∀ j, Measure (Fin (N j + 1) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)] (hN : Tendsto N atTop atTop)
    (hrpos : ∀ j, 0 < r j) (hr : Tendsto r atTop atTop) (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j + 1)
    (hB : TendstoInDistribution
      (fun j ω => bridgePath (N j) (r j) fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) atTop (fun f => f)
      (fun j => arrangedLaw (ν j)) (Q : Measure (D 1 ℝ))) :
    TendstoInDistribution (fun j ω => arrangedPath (r j) ω) atTop (fun f => f)
        (fun j => arrangedLaw (ν j)) (Q : Measure (D 1 ℝ)) ∧
      (∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
        arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η) ∧
      TendstoInDistribution (fun j ω => wordPath (N j + 1) (r j) (rotatedWord minIndex ω)) atTop (fun f => f)
        (fun j => arrangedLaw (ν j)) ((Q : Measure (D 1 ℝ)).map vervaatD) := by
  have hpath : TendstoInDistribution (fun j ω => arrangedPath (r j) ω) atTop (fun f => f)
      (fun j => arrangedLaw (ν j)) (Q : Measure (D 1 ℝ)) :=
    tendstoInDistribution_arrangedPath_of_bridgePath hN hrpos hr hsum hQ.terminal hB
  have hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η :=
    mapLimit_hbdd_of_tendstoInDistribution hpath
  refine ⟨hpath, hbdd, ?_⟩
  let Pseq : ℕ → ProbabilityMeasure (D 1 ℝ) := fun j =>
    ⟨(arrangedLaw (ν j)).map (arrangedPath (r j)), inferInstance⟩
  let Qid : ProbabilityMeasure (D 1 ℝ) := ⟨(Q : Measure (D 1 ℝ)).map id, inferInstance⟩
  have hQid : Qid = Q := by
    apply Subtype.ext
    simp [Qid]
  have hP : Tendsto Pseq atTop (𝓝 Q) := by
    have h : Tendsto Pseq atTop (𝓝 Qid) := hpath.tendsto
    rwa [hQid] at h
  have hcont : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ContinuousAt vervaatD f :=
    IsBridgeLaw.ae_continuousAt_vervaatD (Q := (Q : Measure (D 1 ℝ))) hT hX hint hQ
  let Qrot : ProbabilityMeasure (D 1 ℝ) := Q.map vervaatD
  have hmap : Tendsto (fun j => (Pseq j).map vervaatD) atTop (𝓝 Qrot) :=
    BGW.Probability.tendsto_map_of_ae_continuousAt hP
      (fun _ => measurable_vervaatD.aemeasurable) hcont
  let PseqRot : ℕ → ProbabilityMeasure (D 1 ℝ) := fun j =>
    ⟨(arrangedLaw (ν j)).map
      (fun ω => wordPath (N j + 1) (r j) (rotatedWord minIndex ω)), inferInstance⟩
  have hmap_eq : ∀ j, (Pseq j).map vervaatD = PseqRot j := by
    intro j
    apply Subtype.ext
    change ((arrangedLaw (ν j)).map (arrangedPath (r j))).map vervaatD =
      (arrangedLaw (ν j)).map (fun ω => wordPath (N j + 1) (r j) (rotatedWord minIndex ω))
    rw [Measure.map_map measurable_vervaatD
      (measurable_of_countable (arrangedPath (n := N j + 1) (r j)))]
    simpa only [Function.comp_def, PseqRot] using
      arrangedLaw_map_vervaatD_eq (N := N j) (r := r j) (hrpos j) (hsum j)
  let Qlim : ProbabilityMeasure (D 1 ℝ) :=
    ⟨((Q : Measure (D 1 ℝ)).map vervaatD).map id, inferInstance⟩
  have hrot_tendsto : Tendsto PseqRot atTop (𝓝 Qlim) := by
    have hmap' : Tendsto PseqRot atTop (𝓝 Qrot) := by
      have hEq : (fun j => (Pseq j).map vervaatD) = PseqRot := funext hmap_eq
      rwa [hEq] at hmap
    have hlim : Qrot = Qlim := by
      apply Subtype.ext
      simp [Qrot, Qlim]
    rwa [hlim] at hmap'
  refine ⟨?_, ?_, hrot_tendsto⟩
  · intro j
    exact (measurable_of_countable _).aemeasurable
  · exact aemeasurable_id

end LevyMaps
