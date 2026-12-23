module

public import LevyMaps.Palomar.MeasuredSpace62

/-!
# The measured looptrees of the Mathlib-only statement and those of the library
-/

@[expose] public section

noncomputable section

namespace LevyMaps.Challenge62

open Set MeasureTheory BGW.Skorokhod BGW.MetricMeasure
open scoped unitInterval Classical

private lemma pathLoopDist_eq_looptreeDist (a : ℝ) (f : D 1 ℝ) :
    pathLoopDist a f = looptreeDist a (f : I → ℝ) := by
  funext s t
  rfl

/-- A looptree of a path has the class of the library's looptree. -/
theorem IsLooptree.toClass_eq {a : ℝ} {f : D 1 ℝ} {E : MeasuredSpace} (hE : IsLooptree a f E)
    (hd : (pathLoopPseudometric a f).distance = pathLoopDist a f) :
    E.toClass = measuredPathLooptree a f := by
  obtain ⟨p, hp_surj, hp_cont, hp_dist, hp_law⟩ := hE
  let d := pathLoopPseudometric a f
  have hdist : ∀ s t : I, d.distance s t = looptreeDist a f s t := by
    intro s t
    exact (congrFun (congrFun hd s) t).trans
      (congrFun (congrFun (pathLoopDist_eq_looptreeDist a f) s) t)
  have : Nonempty (CodedMetricMeasure.Space d) :=
    ⟨CodedMetricMeasure.project d 0⟩
  let X : CompactMeasuredSpace.{0} := CompactMeasuredSpace.of (CodedMetricMeasure.Space d)
    ⟨CodedMetricMeasure.volumeMeasure d, inferInstance⟩
  change toMeasuredGHSpace E.toLib =
    toMeasuredGHSpace X
  refine (MeasuredGHSpace.toMeasuredGHSpace_eq_iff E.toLib X).2 ?_
  let ψ : E.carrier → CodedMetricMeasure.Space d :=
    fun x => CodedMetricMeasure.project d (Function.invFun p x)
  have hp_inv : Function.RightInverse (Function.invFun p) p :=
    Function.rightInverse_invFun hp_surj
  have hψ_dist : ∀ x y : E.carrier, dist (ψ x) (ψ y) = dist x y := by
    intro x y
    calc
      dist (ψ x) (ψ y) = d.distance (Function.invFun p x) (Function.invFun p y) :=
        CodedMetricMeasure.dist_project d _ _
      _ = looptreeDist a f (Function.invFun p x) (Function.invFun p y) := hdist _ _
      _ = dist (p (Function.invFun p x)) (p (Function.invFun p y)) :=
        (hp_dist _ _).symm
      _ = dist x y := by rw [hp_inv x, hp_inv y]
  have hψ_isom : Isometry ψ := Isometry.of_dist_eq hψ_dist
  have hψ_surj : Function.Surjective ψ := by
    intro q
    obtain ⟨s, rfl⟩ := CodedMetricMeasure.project_surjective d q
    refine ⟨p s, ?_⟩
    have hzero : d.distance (Function.invFun p (p s)) s = 0 := by
      have h1 := hdist (Function.invFun p (p s)) s
      rw [h1, ← hp_dist (Function.invFun p (p s)) s, hp_inv (p s)]
      exact dist_self (p s)
    exact (CodedMetricMeasure.project_eq_project_iff d _ _).2 hzero
  let e : E.toLib ≃ᵢ X :=
    { toEquiv := Equiv.ofBijective ψ ⟨hψ_isom.injective, hψ_surj⟩
      isometry_toFun := hψ_isom }
  refine ⟨e, ?_⟩
  have hcomp : (e : E.toLib → X) ∘ p = CodedMetricMeasure.project d := by
    funext s
    change ψ (p s) = CodedMetricMeasure.project d s
    apply (CodedMetricMeasure.project_eq_project_iff d _ _).2
    have h1 := hdist (Function.invFun p (p s)) s
    rw [h1, ← hp_dist (Function.invFun p (p s)) s, hp_inv (p s)]
    exact dist_self (p s)
  let nodeMeasurableSpace : MeasurableSpace E.carrier := borel E.carrier
  let nodeBorelSpace : BorelSpace E.carrier := ⟨rfl⟩
  have hmeas_e : Measurable (e : E.toLib → X) := e.continuous.measurable
  have hp_meas : Measurable p := hp_cont.measurable
  have hmap : (volume.map p).map (e : E.toLib → X) =
      volume.map ((e : E.toLib → X) ∘ p) :=
    Measure.map_map hmeas_e hp_meas
  change (E.toLib.law : Measure E.toLib).map e = (X.law : Measure X)
  rw [show (E.toLib.law : Measure E.toLib) = E.law from rfl]
  rw [hp_law]
  have hcomp_map : Measure.map ((e : E.toLib → X) ∘ p) volume =
      Measure.map (CodedMetricMeasure.project d) volume :=
    congrArg (fun g : I → CodedMetricMeasure.Space d => Measure.map g volume) hcomp
  have hXlaw : (X.law : Measure X) =
      Measure.map (CodedMetricMeasure.project d) volume := rfl
  exact hmap.trans (hcomp_map.trans hXlaw.symm)

/-- The looptree of a path exists when the looptree distance is a continuous pseudo-distance. -/
theorem exists_isLooptree {a : ℝ} {f : D 1 ℝ}
    (hd : (pathLoopPseudometric a f).distance = pathLoopDist a f) : ∃ E, IsLooptree a f E := by
  let d := pathLoopPseudometric a f
  have hdist : ∀ s t : I, d.distance s t = looptreeDist a f s t := by
    intro s t
    exact (congrFun (congrFun hd s) t).trans
      (congrFun (congrFun (pathLoopDist_eq_looptreeDist a f) s) t)
  have : Nonempty (CodedMetricMeasure.Space d) :=
    ⟨CodedMetricMeasure.project d 0⟩
  let X : CompactMeasuredSpace.{0} := CompactMeasuredSpace.of (CodedMetricMeasure.Space d)
    ⟨CodedMetricMeasure.volumeMeasure d, inferInstance⟩
  let E : MeasuredSpace := MeasuredSpace.ofLib X
  refine ⟨E, CodedMetricMeasure.project d, CodedMetricMeasure.project_surjective d,
    CodedMetricMeasure.continuous_project d, ?_, ?_⟩
  · intro s t
    exact (CodedMetricMeasure.dist_project d s t).trans (hdist s t)
  · change (X.law : Measure X).map id =
      @Measure.map _ _ _ (borel _) (CodedMetricMeasure.project d) volume
    rw [Measure.map_id]
    rfl

end LevyMaps.Challenge62
