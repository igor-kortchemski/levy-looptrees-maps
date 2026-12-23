module

public import LevyMaps.Statements.PathLooptree
public import BGW.MetricMeasure.GHPCompleteness
public import BGW.Skorokhod.PolishTightness
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Definitions for Theorem 6.2

Bridges with any endpoint, the measured looptree of a path and its Gaussian labels.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
open scoped NNReal unitInterval Classical

/-- `Q` is the law of the bridge of `X` from `0` to `x` with unit duration: the path is at `x` at time
`1`, and for `0 < a < 1` its restriction to `[0, a]` has density `p_{1-a}(x - X_a) / p_1(x)` with
respect to that of `X`. -/
structure IsBridgeLawTo {Ω : Type*} [MeasurableSpace Ω] (X : Ω → DLoc) (P : Measure Ω) (x : ℝ)
    (Q : Measure (D 1 ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure Q
  terminal : ∀ᵐ f ∂Q, f 1 = x
  prefix_law : ∀ (a : ℝ≥0) (ha : (a : ℝ) < 1), 0 < a →
    Q.map (restrict ha.le) =
      (P.withDensity fun ω => ENNReal.ofReal
        (transitionDensity X P (1 - a) (x - DLoc.eval a (X ω)) / transitionDensity X P 1 x)).map
          fun ω => DLoc.restrict a (X ω)

/-- The looptree distance of an arbitrary path as a continuous pseudo-distance on `[0,1]`. If
`pathLoopDist a f` is not one, the zero pseudo-distance is used. -/
def pathLoopPseudometric (a : ℝ) (f : D 1 ℝ) : CodedMetricMeasure.ContinuousPseudometric I :=
  if h : ∃ d : CodedMetricMeasure.ContinuousPseudometric I, d.distance = pathLoopDist a f then
    h.choose
  else ⟨fun _ _ => 0, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => by simp, continuous_const⟩

/-- The looptree `Loop^a(f)` with the image of Lebesgue measure on `[0,1]`, up to isometry preserving
the measure. It uses `pathLoopPseudometric`, hence the one-point space if `pathLoopDist a f` is not a
continuous pseudo-distance. -/
def measuredPathLooptree (a : ℝ) (f : D 1 ℝ) : MeasuredGHSpace.{0} :=
  haveI : Nonempty (CodedMetricMeasure.Space (pathLoopPseudometric a f)) :=
    ⟨CodedMetricMeasure.project _ 0⟩
  toMeasuredGHSpace <| CompactMeasuredSpace.of (CodedMetricMeasure.Space (pathLoopPseudometric a f))
    ⟨CodedMetricMeasure.volumeMeasure (pathLoopPseudometric a f), inferInstance⟩

/-- The covariance of the labels `Z^a_s`, `Z^a_t` given a path without negative jumps, for `a ≥ 0`:
`a` times the infimum of `C` between `s` and `t`, plus, for each jump
`Δ_r = f(r) - f(r-)`, the covariance `min(R_r^s, R_r^t) - R_r^s R_r^t / Δ_r` of a Brownian bridge
of length `Δ_r`. -/
def labelCovariance (a : ℝ) (f : D 1 ℝ) (s t : I) : ℝ :=
  a * sInf (continuousPart f '' uIcc s t) +
    ∑' r : I, (min (residual f r s) (residual f r t) -
      residual f r s * residual f r t / (f r - Function.leftLim f r))

/-- `L` is the joint law of a path with law `Q` and of its Gaussian labels `Z^a`: given the path `f`, the
labels are a continuous centred Gaussian process with covariance `labelCovariance a f`. -/
def IsLabelledLaw (a : ℝ) (Q : Measure (D 1 ℝ)) (L : Measure (D 1 ℝ × C(I, ℝ))) : Prop :=
  ∃ κ : Kernel (D 1 ℝ) C(I, ℝ), IsMarkovKernel κ ∧ L = Q ⊗ₘ κ ∧
    ∀ᵐ f ∂Q, IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (κ f) ∧
      (∀ t, ∫ z, z t ∂κ f = 0) ∧ ∀ s t, ∫ z, z s * z t ∂κ f = labelCovariance a f s t

/-- The path, its looptree `Loop^{1/2}` and its labels. -/
def labelledLooptree (p : D 1 ℝ × C(I, ℝ)) : D 1 ℝ × MeasuredGHSpace.{0} × C(I, ℝ) :=
  (p.1, measuredPathLooptree (1 / 2) p.1, p.2)

/-- The path, its looptree `Loop^{1/2}` and its labels `Z^{1/3}` converge jointly in law, when the paths
have laws `Q i` and `Q'`, for all joint laws of the paths and their labels. These exist and are unique in
Theorem 6.2, by `labelledLooptree_spec`. -/
def LabelledLooptreesConverge {ι : Type*} (l : Filter ι) (Q : ι → Measure (D 1 ℝ))
    (Q' : Measure (D 1 ℝ)) : Prop :=
  ∀ (L : ι → Measure (D 1 ℝ × C(I, ℝ))) (L' : Measure (D 1 ℝ × C(I, ℝ)))
    [∀ i, IsProbabilityMeasure (L i)] [IsProbabilityMeasure L'],
    (∀ i, IsLabelledLaw (1 / 3) (Q i) (L i)) → IsLabelledLaw (1 / 3) Q' L' →
      TendstoInDistribution (fun _ => labelledLooptree) l labelledLooptree L L'

end LevyMaps
