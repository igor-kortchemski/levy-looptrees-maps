module

public import LevyMaps.Palomar.Definitions62
public import BGW.MetricMeasure.MeasuredGHMetric

/-!
# The measured spaces of the Mathlib-only statement and those of the library
-/

@[expose] public section

noncomputable section

namespace LevyMaps.Challenge62

open Set Filter Topology MeasureTheory BGW.MetricMeasure

/-- The same space, for the library. -/
def MeasuredSpace.toLib (E : MeasuredSpace) : CompactMeasuredSpace.{0} :=
  letI : MeasurableSpace E.carrier := borel _
  { carrier := E.carrier
    metric := E.metric
    nonempty := haveI := E.isProbabilityMeasure; E.law.nonempty_of_neZero
    compact := E.compact
    measurable := borel _
    borel := ⟨rfl⟩
    law := ⟨E.law, E.isProbabilityMeasure⟩ }

/-- A space of the library as a space of the statement. -/
def MeasuredSpace.ofLib (X : CompactMeasuredSpace.{0}) : MeasuredSpace where
  carrier := X.carrier
  metric := X.metric
  compact := X.compact
  law := @Measure.map _ _ X.measurable (borel _) id X.law
  isProbabilityMeasure := by
    let _ : MeasurableSpace X.carrier := X.measurable
    have _ : BorelSpace X.carrier := X.borel
    refine @IsProbabilityMeasure.mk _ (borel _) _ ?_
    rw [@Measure.map_apply _ _ X.measurable (borel _) _ _ (by
      rw [← X.borel.measurable_eq]; exact measurable_id) _ (@MeasurableSet.univ _ (borel _))]
    exact measure_univ

/-- The class of a space, up to isometry preserving the measure. -/
def MeasuredSpace.toClass (E : MeasuredSpace) : MeasuredGHSpace.{0} := toMeasuredGHSpace E.toLib

theorem MeasuredSpace.toClass_ofLib (X : CompactMeasuredSpace.{0}) :
    (ofLib X).toClass = toMeasuredGHSpace X := by
  obtain ⟨C, d, hn, hc, m, hb, μ⟩ := X
  obtain rfl : m = borel C := hb.measurable_eq
  refine (MeasuredGHSpace.toMeasuredGHSpace_eq_iff _ _).2 ⟨IsometryEquiv.refl _, ?_⟩
  change @Measure.map _ _ (borel C) (borel C) id (@Measure.map _ _ (borel C) (borel C) id μ) = _
  rw [@Measure.map_id _ (borel C), @Measure.map_id _ (borel C)]

theorem ghpDist_eq (E F : MeasuredSpace) : ghpDist E F = dist E.toClass F.toClass := by
  change _ = ghpDistance _ _
  unfold ghpDist ghpDistance ghpCosts
  rfl

theorem ghpConv_iff {E : ℕ → MeasuredSpace} {F : MeasuredSpace} :
    GHPConv E F ↔ Tendsto (fun k => (E k).toClass) atTop (𝓝 F.toClass) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [GHPConv, ghpDist_eq]

end LevyMaps.Challenge62
