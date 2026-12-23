module

public import LevyMaps.Analysis.BlumenthalGetoor
public import LevyMaps.Analysis.LaplaceExponent
public import LevyMaps.Geometry.CodedMetricMeasure
public import BGW.Skorokhod.DLocBasic
public import BGW.Skorokhod.Restrict
public import BGW.Skorokhod.VervaatRotate
public import BGW.Skorokhod.Measurable
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Definitions for Theorem 1.1

Lévy processes without negative jumps, their bridge and excursion, the looptree coded by a path,
and Minkowski and packing dimensions, as in Sections 1.2 and 2.2 of the paper.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Skorokhod
open scoped NNReal ENNReal unitInterval Classical

/-! ## Lévy processes -/

/-- The characteristics of a Lévy process without negative jumps: drift coefficient `d`,
Gaussian parameter `β` and Lévy measure `π`. -/
structure LevyTriple where
  /-- The drift coefficient. -/
  d : ℝ
  /-- The Gaussian parameter. -/
  β : ℝ
  /-- The Lévy measure. -/
  π : Measure ℝ

/-- The Laplace exponent `ψ(λ) = -d λ + β λ² + ∫ (e^{-λ r} - 1 + λ r) π(dr)`. -/
def LevyTriple.psi (T : LevyTriple) : ℝ → ℝ :=
  LaplaceExponent.tripletExponent T.π T.d T.β

/-- The standing assumptions of the paper: `β ≥ 0`, `π` is carried by `(0, ∞)`,
`∫ (r ∧ r²) π(dr) < ∞`, and infinite variation, in its analytic form
`β > 0` or `∫_{(0,1)} r π(dr) = ∞`. -/
structure LevyTriple.Admissible (T : LevyTriple) : Prop where
  beta_nonneg : 0 ≤ T.β
  measure_Iic_zero : T.π (Iic 0) = 0
  integrable_min : Integrable (fun r : ℝ => min r (r ^ 2)) T.π
  infinite_variation : 0 < T.β ∨ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r ∂T.π = ∞

/-- The characteristics of the `α`-stable process: `d = β = 0` and
`π(dr) = α (α - 1) Γ(2 - α)⁻¹ r^{-α-1} dr` on `(0, ∞)`. -/
def stableTriple (α : ℝ) : LevyTriple where
  d := 0
  β := 0
  π := (volume.restrict (Ioi 0)).withDensity fun r =>
    ENNReal.ofReal (α * (α - 1) / Real.Gamma (2 - α) * r ^ (-α - 1))

/-- `X` is a càdlàg Lévy process started at `0` with `E[e^{-λ X_1}] = e^{ψ(λ)}` for `λ ≥ 0`. -/
structure IsLevyProcess {Ω : Type*} [MeasurableSpace Ω] (T : LevyTriple) (X : Ω → DLoc)
    (P : Measure Ω) : Prop where
  measurable : Measurable X
  start : ∀ᵐ ω ∂P, DLoc.eval 0 (X ω) = 0
  indep : HasIndepIncrements (fun (t : ℝ≥0) ω => DLoc.eval t (X ω)) P
  stationary : ∀ s t : ℝ≥0, IdentDistrib
    (fun ω => DLoc.eval (s + t) (X ω) - DLoc.eval s (X ω)) (fun ω => DLoc.eval t (X ω)) P P
  laplace : ∀ l : ℝ, 0 ≤ l →
    Integrable (fun ω => Real.exp (-l * DLoc.eval 1 (X ω))) P ∧
      ∫ ω, Real.exp (-l * DLoc.eval 1 (X ω)) ∂P = Real.exp (T.psi l)

/-- The integrability condition of the paper: for every `t > 0`, the characteristic function of
`X_t` is integrable. -/
def HasIntegrableCharFun {Ω : Type*} [MeasurableSpace Ω] (X : Ω → DLoc) (P : Measure Ω) : Prop :=
  ∀ t : ℝ≥0, 0 < t → Integrable (charFun (P.map fun ω => DLoc.eval t (X ω)))

/-- The transition density `p_t(x) = (2π)⁻¹ ∫ e^{-iux} E[e^{iu X_t}] du`. -/
def transitionDensity {Ω : Type*} [MeasurableSpace Ω] (X : Ω → DLoc) (P : Measure Ω)
    (t : ℝ≥0) (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ u : ℝ, Complex.exp (-(u * x * Complex.I)) *
      charFun (P.map fun ω => DLoc.eval t (X ω)) u).re

/-- `Q` is the law of the bridge of `X` from `0` to `0` with unit duration: the path is at `0` at
time `1`, and for `0 < a < 1` its restriction to `[0, a]` has density
`p_{1-a}(-X_a) / p_1(0)` with respect to that of `X`. -/
structure IsBridgeLaw {Ω : Type*} [MeasurableSpace Ω] (X : Ω → DLoc) (P : Measure Ω)
    (Q : Measure (D 1 ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure Q
  terminal : ∀ᵐ f ∂Q, f 1 = 0
  prefix_law : ∀ (a : ℝ≥0) (ha : (a : ℝ) < 1), 0 < a →
    Q.map (restrict ha.le) =
      (P.withDensity fun ω => ENNReal.ofReal
        (transitionDensity X P (1 - a) (-DLoc.eval a (X ω)) / transitionDensity X P 1 0)).map
          fun ω => DLoc.restrict a (X ω)

/-! ## The looptree coded by a path -/

/-- `inf_{[s,t]} f`. -/
def pathInf (f : D 1 ℝ) (s t : I) : ℝ := sInf (f '' Icc s t)

/-- The genealogical order `s ≺ t`: `s < t` and `f(s-) ≤ inf_{[s,t]} f`. -/
def Prec (f : D 1 ℝ) (s t : I) : Prop := s < t ∧ Function.leftLim f s ≤ pathInf f s t

/-- The last common ancestor `s ∧ t = sup {r : r ≺ s and r ≺ t}` (`0` if there is none). -/
def lastCommonAncestor (f : D 1 ℝ) (s t : I) : I := sSup {r | Prec f r s ∧ Prec f r t}

/-- `R^t_s = inf_{[s,t]} f - f(s-)` if `s ≺ t` or `s = t`, and `0` otherwise. -/
def residual (f : D 1 ℝ) (s t : I) : ℝ :=
  if Prec f s t ∨ s = t then pathInf f s t - Function.leftLim f s else 0

/-- The distance `min (|a - b|, Δ_r - |a - b|)` on the cycle of length `Δ_r = f(r) - f(r-)`. -/
def cycleDist (f : D 1 ℝ) (r : I) (a b : ℝ) : ℝ :=
  min |a - b| (f r - Function.leftLim f r - |a - b|)

/-- The continuous part `C_t`: the Lebesgue measure of `{inf_{[s,t]} f : s ∈ [0,t]}`. -/
def continuousPart (f : D 1 ℝ) (t : I) : ℝ := volume.real ((fun s => pathInf f s t) '' Iic t)

/-- The tree distance `d_C(s,t) = C_s + C_t - 2 min_{[s ∧ t, s ∨ t]} C`. -/
def continuousPartDist (f : D 1 ℝ) (s t : I) : ℝ :=
  continuousPart f s + continuousPart f t - 2 * sInf (continuousPart f '' uIcc s t)

/-- The sum of the distances across the cycles met strictly between `a` and `t`. -/
def branchLength (f : D 1 ℝ) (a t : I) : ℝ :=
  ∑' r : I, if Prec f a r ∧ Prec f r t then cycleDist f r 0 (residual f r t) else 0

/-- The looptree distance `d^a_{Loop(f)}(s,t)` with parameter `a`. -/
def looptreeDist (a : ℝ) (f : D 1 ℝ) (s t : I) : ℝ :=
  branchLength f (lastCommonAncestor f s t) s + branchLength f (lastCommonAncestor f s t) t +
    cycleDist f (lastCommonAncestor f s t)
      (residual f (lastCommonAncestor f s t) s) (residual f (lastCommonAncestor f s t) t) +
    a * continuousPartDist f s t

/-- The looptree distance as a continuous pseudo-distance on `[0,1]`. It is defined for every path:
if `looptreeDist a f` is not a continuous pseudo-distance, the zero pseudo-distance is used. -/
def looptreePseudometric (a : ℝ) (f : D 1 ℝ) : CodedMetricMeasure.ContinuousPseudometric I :=
  if h : ∃ d : CodedMetricMeasure.ContinuousPseudometric I, d.distance = looptreeDist a f then
    h.choose
  else ⟨fun _ _ => 0, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => by simp, continuous_const⟩

/-- The looptree `Loop(f)`: the quotient of `[0,1]` by the pseudo-distance with parameter `1`. -/
abbrev Looptree (f : D 1 ℝ) : Type := CodedMetricMeasure.Space (looptreePseudometric 1 f)

/-! ## Dimensions -/

section Dimensions

variable {E : Type*} [PseudoEMetricSpace E]

/-- `log N(ε) / log (1/ε)`, where `N(ε)` is the least number of closed balls of radius `ε`,
centred in `A`, that cover `A`. -/
def boxRatio (A : Set E) (ε : ℝ≥0) : EReal :=
  ENNReal.log (Metric.coveringNumber ε A : ℝ≥0∞) / (Real.log (1 / (ε : ℝ)) : EReal)

/-- The lower Minkowski dimension. -/
def lowerMinkowskiDim (A : Set E) : EReal := liminf (boxRatio A) (𝓝[>] 0)

/-- The upper Minkowski dimension. -/
def upperMinkowskiDim (A : Set E) : EReal := limsup (boxRatio A) (𝓝[>] 0)

/-- The packing dimension: the infimum of `sup_i (upper Minkowski dimension of A_i)` over the
countable covers `(A_i)` of `A`. -/
def packingDim (A : Set E) : EReal :=
  ⨅ (s : ℕ → Set E) (_ : A ⊆ ⋃ i, s i), ⨆ i, upperMinkowskiDim (s i)

end Dimensions

end LevyMaps
