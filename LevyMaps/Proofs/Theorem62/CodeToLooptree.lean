module

public import LevyMaps.Statements.LabelledLooptree
public import BGW.MetricMeasure.RootedCommonSource
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# From the looptree distance as a continuous function to the looptree as a measured metric space
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Filter Topology MeasureTheory BGW.Skorokhod BGW.MetricMeasure
open scoped unitInterval

/-- The looptree distance as an element of the space of continuous functions on `[0,1] × [0,1]`. -/
def loopCode (a : ℝ) (f : D 1 ℝ) : C(I × I, ℝ) where
  toFun p := (pathLoopPseudometric a f).distance p.1 p.2
  continuous_toFun := (pathLoopPseudometric a f).continuous_distance


private def IsPseudometricCode (c : C(I × I, ℝ)) : Prop :=
  (∀ s : I, c (s, s) = 0) ∧
  (∀ s t : I, c (s, t) = c (t, s)) ∧
  (∀ s t u : I, c (s, u) ≤ c (s, t) + c (t, u))

private abbrev PseudometricCode := {c : C(I × I, ℝ) // IsPseudometricCode c}

private abbrev CodeSpace := D 1 ℝ × PseudometricCode × C(I, ℝ)

private abbrev AmbientCodeSpace := D 1 ℝ × C(I × I, ℝ) × C(I, ℝ)

private lemma loopCode_mem (a : ℝ) (f : D 1 ℝ) : IsPseudometricCode (loopCode a f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact (pathLoopPseudometric a f).self s
  · intro s t
    exact (pathLoopPseudometric a f).comm s t
  · intro s t u
    exact (pathLoopPseudometric a f).triangle s t u

private lemma continuousPseudometric_eq_of_distance_eq
    (d e : CodedMetricMeasure.ContinuousPseudometric I)
    (h : ∀ s t : I, d.distance s t = e.distance s t) : d = e := by
  cases d with
  | mk dDist dSelf dComm dTri dCont =>
    cases e with
    | mk eDist eSelf eComm eTri eCont =>
      have hd : dDist = eDist := by
        funext s t
        exact h s t
      simp only [hd]

private def toContinuousPseudometric (c : PseudometricCode) :
    CodedMetricMeasure.ContinuousPseudometric I where
  distance s t := c.1 (s, t)
  self := c.2.1
  comm := c.2.2.1
  triangle := c.2.2.2
  continuous_distance := by
    simpa using c.1.continuous

private def measuredGHSpaceOf (d : CodedMetricMeasure.ContinuousPseudometric I) :
    MeasuredGHSpace.{0} :=
  haveI : Nonempty (CodedMetricMeasure.Space d) := ⟨CodedMetricMeasure.project d 0⟩
  toMeasuredGHSpace <| CompactMeasuredSpace.of (CodedMetricMeasure.Space d)
    ⟨CodedMetricMeasure.volumeMeasure d, inferInstance⟩

private def codeGHSpace (c : PseudometricCode) : MeasuredGHSpace.{0} :=
  measuredGHSpaceOf (toContinuousPseudometric c)

private lemma toContinuousPseudometric_loopCode (a : ℝ) (f : D 1 ℝ) :
    toContinuousPseudometric ⟨loopCode a f, loopCode_mem a f⟩ =
      pathLoopPseudometric a f := by
  apply continuousPseudometric_eq_of_distance_eq
  intro s t
  rfl

private lemma codeGHSpace_loopCode (a : ℝ) (f : D 1 ℝ) :
    codeGHSpace ⟨loopCode a f, loopCode_mem a f⟩ = measuredPathLooptree a f := by
  change measuredGHSpaceOf (toContinuousPseudometric ⟨loopCode a f, loopCode_mem a f⟩) =
    measuredGHSpaceOf (pathLoopPseudometric a f)
  rw [toContinuousPseudometric_loopCode]

private lemma continuous_codeGHSpace : Continuous codeGHSpace := by
  rw [Metric.continuous_iff]
  intro c ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  intro c' hc'
  have hpoint : ∀ s t : I, |c'.1 (s, t) - c.1 (s, t)| ≤ dist c' c := by
    intro s t
    have h := ContinuousMap.dist_apply_le_dist (f := c'.1) (g := c.1) (s, t)
    simpa [Real.dist_eq, Subtype.dist_eq] using h
  have hdist_eq :
      dist (codeGHSpace c') (codeGHSpace c) =
        ghpDistance
          ((volume : Measure I).map
            (CodedMetricMeasure.project (toContinuousPseudometric c')))
          ((volume : Measure I).map
            (CodedMetricMeasure.project (toContinuousPseudometric c))) := by
    change dist (measuredGHSpaceOf (toContinuousPseudometric c'))
      (measuredGHSpaceOf (toContinuousPseudometric c)) = _
    unfold measuredGHSpaceOf
    rw [MeasuredGHSpace.dist_toMeasuredGHSpace]
    simp only [CompactMeasuredSpace.distance, CompactMeasuredSpace.of,
      CodedMetricMeasure.volumeMeasure, CodedMetricMeasure.codingMeasure,
      ProbabilityMeasure.toMeasure]
  have hη : (0 : ℝ) < ε / 4 := by positivity
  have hdis : ∀ s t : I,
      |dist (CodedMetricMeasure.project (toContinuousPseudometric c') s)
          (CodedMetricMeasure.project (toContinuousPseudometric c') t) -
        dist (CodedMetricMeasure.project (toContinuousPseudometric c) s)
          (CodedMetricMeasure.project (toContinuousPseudometric c) t)| ≤
        2 * (ε / 4) := by
    intro s t
    change |c'.1 (s, t) - c.1 (s, t)| ≤ 2 * (ε / 4)
    have hlt : |c'.1 (s, t) - c.1 (s, t)| < ε / 2 :=
      lt_of_le_of_lt (hpoint s t) hc'
    linarith
  have hghp := BGW.MetricMeasure.ghpDistance_map_le_of_distortion
    (volume : Measure I)
    (CodedMetricMeasure.project (toContinuousPseudometric c'))
    (CodedMetricMeasure.project (toContinuousPseudometric c))
    (CodedMetricMeasure.measurable_project _)
    (CodedMetricMeasure.measurable_project _)
    (CodedMetricMeasure.project_surjective _)
    (CodedMetricMeasure.project_surjective _)
    hη hdis
  rw [hdist_eq]
  linarith

private lemma isClosed_pseudometricCode :
    IsClosed {c : C(I × I, ℝ) | IsPseudometricCode c} := by
  have hself : IsClosed {c : C(I × I, ℝ) | ∀ s : I, c (s, s) = 0} := by
    have hset : {c : C(I × I, ℝ) | ∀ s : I, c (s, s) = 0} =
        ⋂ s : I, {c : C(I × I, ℝ) | c (s, s) = 0} := by
      ext c
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    exact isClosed_iInter fun s =>
      isClosed_eq (continuous_eval_const (s, s)) continuous_const
  have hsymm : IsClosed {c : C(I × I, ℝ) | ∀ s t : I, c (s, t) = c (t, s)} := by
    have hset : {c : C(I × I, ℝ) | ∀ s t : I, c (s, t) = c (t, s)} =
        ⋂ s : I, ⋂ t : I, {c : C(I × I, ℝ) | c (s, t) = c (t, s)} := by
      ext c
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_eq (continuous_eval_const (s, t)) (continuous_eval_const (t, s))
  have htri : IsClosed
      {c : C(I × I, ℝ) | ∀ s t u : I, c (s, u) ≤ c (s, t) + c (t, u)} := by
    have hset : {c : C(I × I, ℝ) | ∀ s t u : I, c (s, u) ≤ c (s, t) + c (t, u)} =
        ⋂ s : I, ⋂ t : I, ⋂ u : I,
          {c : C(I × I, ℝ) | c (s, u) ≤ c (s, t) + c (t, u)} := by
      ext c
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun u =>
      isClosed_le (continuous_eval_const (s, u))
        ((continuous_eval_const (s, t)).add (continuous_eval_const (t, u)))
  exact hself.inter (hsymm.inter htri)

private def codeIncl : CodeSpace → AmbientCodeSpace :=
  Prod.map id (Prod.map Subtype.val id)

private lemma isClosedEmbedding_codeIncl : Topology.IsClosedEmbedding codeIncl := by
  have hsub : Topology.IsClosedEmbedding (Subtype.val : PseudometricCode → C(I × I, ℝ)) :=
    isClosed_pseudometricCode.isClosedEmbedding_subtypeVal
  simpa only [codeIncl] using
    (Topology.IsClosedEmbedding.id.prodMap
      (hsub.prodMap Topology.IsClosedEmbedding.id))

private def codeTriple (p : D 1 ℝ × C(I, ℝ)) : CodeSpace :=
  (p.1, ⟨loopCode (1 / 2) p.1, loopCode_mem (1 / 2) p.1⟩, p.2)

private def ambientCodeTriple (p : D 1 ℝ × C(I, ℝ)) : AmbientCodeSpace :=
  (p.1, loopCode (1 / 2) p.1, p.2)

private lemma probabilityMeasure_map_incl_codeTriple
    (Q : Measure (D 1 ℝ × C(I, ℝ))) [IsProbabilityMeasure Q]
    (hQ : AEMeasurable codeTriple Q) :
    (Q.toProbabilityMeasure.map codeTriple).map codeIncl =
      Q.toProbabilityMeasure.map ambientCodeTriple := by
  apply Subtype.ext
  change (Q.map codeTriple).map codeIncl = Q.map ambientCodeTriple
  rw [AEMeasurable.map_map_of_aemeasurable isClosedEmbedding_codeIncl.continuous.measurable.aemeasurable hQ]
  rfl

private lemma codeTriple_incl (p : D 1 ℝ × C(I, ℝ)) :
    codeIncl (codeTriple p) = ambientCodeTriple p := rfl

private theorem tendsto_probabilityMeasure_of_isClosedEmbedding
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [HasOuterApproxClosed Y]
    {i : X → Y} (hi : Topology.IsClosedEmbedding i)
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : Tendsto (fun n => (μs n).map i) atTop (𝓝 (μ.map i))) :
    Tendsto μs atTop (𝓝 μ) := by
  apply MeasureTheory.tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  have hF' : IsClosed (i '' F) := hi.isClosedMap F hF
  have hlim :=
    MeasureTheory.ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF'
  have hmap (ν : ProbabilityMeasure X) :
      ((ν.map i : ProbabilityMeasure Y) : Measure Y) (i '' F) = (ν : Measure X) F := by
    rw [ProbabilityMeasure.map_apply' ν
      hi.continuous.measurable.aemeasurable hF'.measurableSet]
    congr 1
    exact hi.injective.preimage_image F
  simp_rw [hmap] at hlim
  exact hlim

private def codeToLooptree :
    CodeSpace → D 1 ℝ × MeasuredGHSpace.{0} × C(I, ℝ) :=
  fun q => (q.1, codeGHSpace q.2.1, q.2.2)

private lemma continuous_codeToLooptree : Continuous codeToLooptree := by
  exact continuous_fst.prodMk
    ((continuous_codeGHSpace.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

private lemma codeToLooptree_codeTriple (p : D 1 ℝ × C(I, ℝ)) :
    codeToLooptree (codeTriple p) = labelledLooptree p := by
  simp only [codeToLooptree, codeTriple, labelledLooptree]
  rw [codeGHSpace_loopCode]

/-- If the path, its looptree distance for the uniform topology and its labels converge jointly in law, then
so do the path, its looptree for the Gromov–Hausdorff–Prokhorov topology and its labels. -/
theorem tendstoInDistribution_labelledLooptree {L : ℕ → Measure (D 1 ℝ × C(I, ℝ))}
    {L' : Measure (D 1 ℝ × C(I, ℝ))} [∀ n, IsProbabilityMeasure (L n)] [IsProbabilityMeasure L']
    (h : TendstoInDistribution (fun _ p => (p.1, loopCode (1 / 2) p.1, p.2)) atTop
      (fun p => (p.1, loopCode (1 / 2) p.1, p.2)) L L') :
    TendstoInDistribution (fun _ => labelledLooptree) atTop labelledLooptree L L' := by
  let μs : ℕ → ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) :=
    fun n => (L n).toProbabilityMeasure
  let μ : ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) := L'.toProbabilityMeasure
  let νs : ℕ → ProbabilityMeasure CodeSpace :=
    fun n => (μs n).map codeTriple
  let ν : ProbabilityMeasure CodeSpace := μ.map codeTriple
  have hψ (n : ℕ) : AEMeasurable codeTriple (L n) := by
    have hX : AEMeasurable (codeIncl ∘ codeTriple) (L n) := by
      change AEMeasurable (fun p => (p.1, loopCode (1 / 2) p.1, p.2)) (L n)
      exact h.forall_aemeasurable n
    exact (isClosedEmbedding_codeIncl.measurableEmbedding.aemeasurable_comp_iff
      (f := codeTriple)).mp hX
  have hψ' : AEMeasurable codeTriple L' := by
    have hX : AEMeasurable (codeIncl ∘ codeTriple) L' := by
      change AEMeasurable (fun p => (p.1, loopCode (1 / 2) p.1, p.2)) L'
      exact h.aemeasurable_limit
    exact (isClosedEmbedding_codeIncl.measurableEmbedding.aemeasurable_comp_iff
      (f := codeTriple)).mp hX
  have hAmbient :
      Tendsto (fun n => (νs n).map codeIncl) atTop (𝓝 (ν.map codeIncl)) := by
    have hEqs (n : ℕ) :
        (νs n).map codeIncl = (L n).toProbabilityMeasure.map ambientCodeTriple :=
      probabilityMeasure_map_incl_codeTriple (L n) (hψ n)
    have hEq : ν.map codeIncl = L'.toProbabilityMeasure.map ambientCodeTriple :=
      probabilityMeasure_map_incl_codeTriple L' hψ'
    rw [hEq]
    simp_rw [hEqs]
    have h0 := h.tendsto
    change Tendsto (fun n => (L n).toProbabilityMeasure.map ambientCodeTriple) atTop
      (𝓝 (L'.toProbabilityMeasure.map ambientCodeTriple)) at h0
    exact h0
  have hν : Tendsto νs atTop (𝓝 ν) :=
    tendsto_probabilityMeasure_of_isClosedEmbedding isClosedEmbedding_codeIncl hAmbient
  have hTarget :
      Tendsto (fun n => (νs n).map codeToLooptree) atTop
        (𝓝 (ν.map codeToLooptree)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      νs ν hν continuous_codeToLooptree
  have hmapTarget (n : ℕ) :
      (νs n).map codeToLooptree = (L n).toProbabilityMeasure.map labelledLooptree := by
    apply Subtype.ext
    change ((L n).map codeTriple).map codeToLooptree = (L n).map labelledLooptree
    rw [AEMeasurable.map_map_of_aemeasurable continuous_codeToLooptree.measurable.aemeasurable (hψ n)]
    congr 1
  have hmapTarget' :
      ν.map codeToLooptree = L'.toProbabilityMeasure.map labelledLooptree := by
    apply Subtype.ext
    change (L'.map codeTriple).map codeToLooptree = L'.map labelledLooptree
    rw [AEMeasurable.map_map_of_aemeasurable continuous_codeToLooptree.measurable.aemeasurable hψ']
    congr 1
  refine ⟨?_, ?_, ?_⟩
  · intro n
    have hcomp : AEMeasurable (codeToLooptree ∘ codeTriple) (L n) :=
      continuous_codeToLooptree.measurable.comp_aemeasurable (hψ n)
    have hfun : labelledLooptree = codeToLooptree ∘ codeTriple := by
      funext p
      exact (codeToLooptree_codeTriple p).symm
    rw [hfun]
    exact hcomp
  · have hcomp : AEMeasurable (codeToLooptree ∘ codeTriple) L' :=
      continuous_codeToLooptree.measurable.comp_aemeasurable hψ'
    have hfun : labelledLooptree = codeToLooptree ∘ codeTriple := by
      funext p
      exact (codeToLooptree_codeTriple p).symm
    rw [hfun]
    exact hcomp
  · change Tendsto (fun n => (L n).toProbabilityMeasure.map labelledLooptree) atTop
      (𝓝 (L'.toProbabilityMeasure.map labelledLooptree))
    simp_rw [← hmapTarget]
    rw [← hmapTarget']
    exact hTarget

end LevyMaps
