module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Metric quotients and coding measures

The quotients and volume measures of looptrees. A continuous pseudometric on the original coding
topology produces a metric quotient, and the projection pushes a probability
measure to that quotient. The original coding topology and the pseudometric
topology live on distinct types.
-/

@[expose] public section

universe u

namespace LevyMaps.CodedMetricMeasure

/-- A pseudometric jointly continuous in the original coding topology. -/
structure ContinuousPseudometric (α : Type u) [TopologicalSpace α] where
  distance : α → α → ℝ
  self : ∀ x, distance x x = 0
  comm : ∀ x y, distance x y = distance y x
  triangle : ∀ x y z, distance x z ≤ distance x y + distance y z
  continuous_distance : Continuous (fun p : α × α => distance p.1 p.2)

variable {α : Type u} [TopologicalSpace α]

/-- A fresh carrier for the topology induced by the coding pseudometric. -/
@[ext]
structure Point (d : ContinuousPseudometric α) where
  val : α

noncomputable instance instPseudoMetricSpacePoint (d : ContinuousPseudometric α) :
    PseudoMetricSpace (Point d) where
  dist p q := d.distance p.val q.val
  dist_self p := d.self p.val
  dist_comm p q := d.comm p.val q.val
  dist_triangle p q r := d.triangle p.val q.val r.val

/-- The metric space obtained by identifying zero pseudodistance. -/
abbrev Space (d : ContinuousPseudometric α) := SeparationQuotient (Point d)

/-- Projection from the original coding carrier to the metric quotient. -/
noncomputable def project (d : ContinuousPseudometric α) (x : α) : Space d :=
  SeparationQuotient.mk ⟨x⟩

@[simp]
theorem dist_project (d : ContinuousPseudometric α) (x y : α) :
    dist (project d x) (project d y) = d.distance x y := rfl

/-- The quotient relation is exactly zero coding distance. -/
theorem project_eq_project_iff (d : ContinuousPseudometric α) (x y : α) :
    project d x = project d y ↔ d.distance x y = 0 := by
  rw [← dist_eq_zero, dist_project]

/-- Every quotient point has a coding representative. -/
theorem project_surjective (d : ContinuousPseudometric α) : Function.Surjective (project d) := by
  intro q
  obtain ⟨p, rfl⟩ := SeparationQuotient.surjective_mk q
  exact ⟨p.val, rfl⟩

/-- Continuity is from the original coding topology, not the fresh carrier's topology. -/
theorem continuous_project (d : ContinuousPseudometric α) : Continuous (project d) := by
  apply continuous_iff_continuous_dist.2
  exact d.continuous_distance

/-- Compactness transfers from the original coding space through the continuous projection. -/
instance instCompactSpaceSpace [CompactSpace α] (d : ContinuousPseudometric α) :
    CompactSpace (Space d) :=
  Function.Surjective.compactSpace (continuous_project d) (project_surjective d)

/-- The quotient carries its metric Borel sigma-algebra. -/
noncomputable instance instMeasurableSpaceSpace (d : ContinuousPseudometric α) :
    MeasurableSpace (Space d) := borel (Space d)

instance instBorelSpaceSpace (d : ContinuousPseudometric α) : BorelSpace (Space d) := ⟨rfl⟩

theorem measurable_project [MeasurableSpace α] [OpensMeasurableSpace α]
    (d : ContinuousPseudometric α) : Measurable (project d) :=
  (continuous_project d).measurable

/-- The coding measure pushed to the metric quotient. The measurable structure on
the original carrier must contain its open sets. -/
noncomputable def codingMeasure (d : ContinuousPseudometric α)
    [MeasurableSpace α] [OpensMeasurableSpace α] (μ : MeasureTheory.Measure α) :
    MeasureTheory.Measure (Space d) := μ.map (project d)

instance instIsProbabilityMeasureCodingMeasure (d : ContinuousPseudometric α)
    [MeasurableSpace α] [OpensMeasurableSpace α] (μ : MeasureTheory.Measure α)
    [MeasureTheory.IsProbabilityMeasure μ] :
    MeasureTheory.IsProbabilityMeasure (codingMeasure d μ) := by
  unfold codingMeasure
  infer_instance

/-- The pushforward identity on every measurable quotient set. -/
theorem codingMeasure_apply (d : ContinuousPseudometric α)
    [MeasurableSpace α] [OpensMeasurableSpace α] (μ : MeasureTheory.Measure α)
    {s : Set (Space d)} (hs : MeasurableSet s) :
    codingMeasure d μ s = μ ((project d) ⁻¹' s) :=
  MeasureTheory.Measure.map_apply (measurable_project d) hs

/-- Open-ball volume is exactly the measure of coding points at distance less than the radius. -/
theorem codingMeasure_ball (d : ContinuousPseudometric α)
    [MeasurableSpace α] [OpensMeasurableSpace α] (μ : MeasureTheory.Measure α)
    (x : α) (r : ℝ) :
    codingMeasure d μ (Metric.ball (project d x) r) =
      μ {y | d.distance y x < r} := by
  rw [codingMeasure_apply d μ Metric.isOpen_ball.measurableSet]
  rfl

/-- Closed-ball volume uses a non-strict inequality, as in the paper's volume estimates. -/
theorem codingMeasure_closedBall (d : ContinuousPseudometric α)
    [MeasurableSpace α] [OpensMeasurableSpace α] (μ : MeasureTheory.Measure α)
    (x : α) (r : ℝ) :
    codingMeasure d μ (Metric.closedBall (project d x) r) =
      μ {y | d.distance y x ≤ r} := by
  rw [codingMeasure_apply d μ Metric.isClosed_closedBall.measurableSet]
  rfl

open scoped unitInterval

/-- For unit-interval coding, use the actual Lebesgue probability from Mathlib. -/
noncomputable def volumeMeasure (d : ContinuousPseudometric I) :
    MeasureTheory.Measure (Space d) := codingMeasure d MeasureTheory.volume

instance instIsProbabilityMeasureVolumeMeasure (d : ContinuousPseudometric I) :
    MeasureTheory.IsProbabilityMeasure (volumeMeasure d) := by
  unfold volumeMeasure
  infer_instance

theorem volumeMeasure_ball (d : ContinuousPseudometric I) (x : I) (r : ℝ) :
    volumeMeasure d (Metric.ball (project d x) r) =
      MeasureTheory.volume {y | d.distance y x < r} :=
  codingMeasure_ball d MeasureTheory.volume x r

theorem volumeMeasure_closedBall (d : ContinuousPseudometric I) (x : I) (r : ℝ) :
    volumeMeasure d (Metric.closedBall (project d x) r) =
      MeasureTheory.volume {y | d.distance y x ≤ r} :=
  codingMeasure_closedBall d MeasureTheory.volume x r

end LevyMaps.CodedMetricMeasure
