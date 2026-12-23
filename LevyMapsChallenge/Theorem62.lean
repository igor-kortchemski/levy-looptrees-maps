module

public import Mathlib

/-!
# Random Lévy looptrees and Lévy maps: Theorem 6.2

Joint convergence in law of Lévy processes without negative jumps, their looptrees and their Gaussian
labels, also for the bridges and the excursions. Everything is stated with Mathlib only.
-/

@[expose] public section

noncomputable section

namespace LevyMaps.Challenge62

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval Classical

/-! ## Lévy processes and their bridges -/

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
def LevyTriple.psi (T : LevyTriple) (l : ℝ) : ℝ :=
  -T.d * l + T.β * l ^ 2 + ∫ r, (Real.exp (-(l * r)) - 1 + l * r) ∂T.π

/-- The standing assumptions: `β ≥ 0`, `π` is carried by `(0, ∞)`, `∫ (r ∧ r²) π(dr) < ∞`, and
infinite variation, that is `β > 0` or `∫_{(0,1)} r π(dr) = ∞`. -/
structure LevyTriple.Admissible (T : LevyTriple) : Prop where
  beta_nonneg : 0 ≤ T.β
  measure_Iic_zero : T.π (Iic 0) = 0
  integrable_min : Integrable (fun r : ℝ => min r (r ^ 2)) T.π
  infinite_variation : 0 < T.β ∨ ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r ∂T.π = ∞

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `X` is a càdlàg Lévy process started at `0` with `E[e^{-λ X_1}] = e^{ψ(λ)}` for `λ ≥ 0`. -/
structure IsLevyProcess (T : LevyTriple) (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (X t)
  cadlag : ∀ ω, IsCadlag fun t => X t ω
  start : ∀ᵐ ω ∂P, X 0 ω = 0
  indep : HasIndepIncrements X P
  stationary : ∀ s t : ℝ≥0, IdentDistrib (fun ω => X (s + t) ω - X s ω) (X t) P P
  laplace : ∀ l : ℝ, 0 ≤ l →
    Integrable (fun ω => Real.exp (-l * X 1 ω)) P ∧
      ∫ ω, Real.exp (-l * X 1 ω) ∂P = Real.exp (T.psi l)

/-- For every `t > 0`, the characteristic function of `X_t` is integrable. -/
def HasIntegrableCharFun (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ t : ℝ≥0, 0 < t → Integrable (charFun (P.map (X t)))

/-- For `t > 0` and under `HasIntegrableCharFun`, the transition density
`p_t(x) = (2π)⁻¹ ∫ e^{-iux} E[e^{iu X_t}] du` (this integral is real; the real part only makes it an
element of `ℝ`). -/
def transitionDensity (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) (x : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ u : ℝ, Complex.exp (-(u * x * Complex.I)) * charFun (P.map (X t)) u).re

/-- `b` is, under `Q`, a càdlàg bridge of `X` from `0` to `x` with unit duration: `b_1 = x`, and
for `0 < a < 1` the law of `(b_t)_{t ≤ a}` has density `p_{1-a}(x - X_a) / p_1(x)` with respect to
that of `(X_t)_{t ≤ a}`. That `b_0 = 0` almost surely follows from `prefix_law`, since `X_0 = 0`
almost surely. -/
structure IsBridge {Ω' : Type*} [MeasurableSpace Ω'] (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x : ℝ)
    (b : I → Ω' → ℝ) (Q : Measure Ω') : Prop where
  measurable : ∀ t, Measurable (b t)
  cadlag : ∀ ω, IsCadlag fun t => b t ω
  terminal : ∀ᵐ ω ∂Q, b 1 ω = x
  prefix_law : ∀ a : I, 0 < a → a < 1 →
    Q.map (fun ω (t : Iic a) => b t ω) =
      (P.withDensity fun ω => ENNReal.ofReal
        (transitionDensity X P (1 - unitInterval.toNNReal a) (x - X (unitInterval.toNNReal a) ω) /
          transitionDensity X P 1 x)).map
        fun ω (t : Iic a) => X (unitInterval.toNNReal t) ω

/-! ## The excursion -/

/-- For a càdlàg path `f`, the first time at which `f` attains its infimum, as a value or as a left
limit. -/
def minTime (f : I → ℝ) : I := sInf {t | min (Function.leftLim f t) (f t) = ⨅ s, f s}

/-- The Vervaat transform of a bridge: `t ↦ f(g + t mod 1) - inf f`, where `g` is the first time
at which `f` attains its infimum. The normalized excursion of `X` is the transform of its bridge,
for which `f(0) = f(1) = 0` almost surely, so the value chosen at `g + t = 1` does not matter.
(`projIcc` only turns a real number of `[0,1]` into an element of the unit interval.) -/
def vervaat (f : I → ℝ) (t : I) : ℝ :=
  if (minTime f : ℝ) + t ≤ 1 then f (projIcc 0 1 zero_le_one ((minTime f : ℝ) + t)) - ⨅ s, f s
  else f (projIcc 0 1 zero_le_one ((minTime f : ℝ) + t - 1)) - ⨅ s, f s

/-! ## Convergence in law

A notion of convergence of sequences in a set `S`, given by a metric, determines the continuous functions on
`S`: those which preserve the convergent sequences. Convergence in law is the convergence of the expectations
of the bounded continuous functions. -/

/-- `Φ` is bounded and continuous for the convergence `Conv` of sequences. -/
def IsBoundedContinuous {S : Type*} (Conv : (ℕ → S) → S → Prop) (Φ : S → ℝ) : Prop :=
  (∃ C, ∀ x, |Φ x| ≤ C) ∧ ∀ x y, Conv x y → Tendsto (fun k => Φ (x k)) atTop (𝓝 (Φ y))

/-- The random elements `Y k` of `S`, on the probability spaces `(Ω k, P k)`, converge in law to the random
element `Y'` on `(Ω', P')`, for the convergence `Conv` on `S`. It is part of the definition that the
`Y k` and `Y'` are measurable up to null sets, as far as continuous functions can see. -/
structure ConvergesInLaw {S : Type*} (Conv : (ℕ → S) → S → Prop) {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) (Y : ∀ k, Ω k → S) {Ω' : Type*}
    [MeasurableSpace Ω'] (P' : Measure Ω') (Y' : Ω' → S) : Prop where
  aemeasurable : ∀ Φ, IsBoundedContinuous Conv Φ → ∀ k, AEMeasurable (fun ω => Φ (Y k ω)) (P k)
  aemeasurable_limit : ∀ Φ, IsBoundedContinuous Conv Φ → AEMeasurable (fun ω => Φ (Y' ω)) P'
  tendsto : ∀ Φ, IsBoundedContinuous Conv Φ →
    Tendsto (fun k => ∫ ω, Φ (Y k ω) ∂P k) atTop (𝓝 (∫ ω, Φ (Y' ω) ∂P'))

/-- Convergence of càdlàg paths for the Skorokhod `J1` topology: there are increasing bijections `τ k` of
`[0,1]` such that `τ k t → t` and `f k (τ k t) → g t`, uniformly in `t`. -/
def SkorokhodConv (f : ℕ → I → ℝ) (g : I → ℝ) : Prop :=
  (∀ k, IsCadlag (f k)) ∧ IsCadlag g ∧ ∃ τ : ℕ → I ≃o I,
    TendstoUniformly (fun k t => (τ k t : ℝ)) (fun t => (t : ℝ)) atTop ∧
      TendstoUniformly (fun k t => f k (τ k t)) g atTop

/-! ## Compact metric spaces with a probability measure -/

/-- A compact metric space with a Borel probability measure. It is not empty, because of the measure. -/
structure MeasuredSpace where
  /-- The points. -/
  carrier : Type
  /-- The distance. -/
  metric : MetricSpace carrier
  compact : CompactSpace carrier
  /-- The probability measure, on the Borel sets. -/
  law : @Measure carrier (borel carrier)
  isProbabilityMeasure : @IsProbabilityMeasure carrier (borel carrier) law

attribute [instance] MeasuredSpace.metric MeasuredSpace.compact

/-- The Gromov–Hausdorff–Prokhorov distance: the infimum, over the isometric embeddings of `E` and `F` in a
common metric space, of the Lévy–Prokhorov distance of the image measures plus the Hausdorff distance
of the images. -/
def ghpDist (E F : MeasuredSpace) : ℝ :=
  sInf {ρ | ∃ (Z : Type) (_ : MetricSpace Z) (i : E.carrier → Z) (j : F.carrier → Z),
    Isometry i ∧ Isometry j ∧
      ρ = @levyProkhorovDist Z (borel Z) _ (@Measure.map _ _ (borel _) (borel Z) i E.law)
          (@Measure.map _ _ (borel _) (borel Z) j F.law) +
        Metric.hausdorffDist (range i) (range j)}

/-- Convergence for the Gromov–Hausdorff–Prokhorov topology. -/
def GHPConv (E : ℕ → MeasuredSpace) (F : MeasuredSpace) : Prop :=
  Tendsto (fun k => ghpDist (E k) F) atTop (𝓝 0)

/-! ## The looptree coded by a path -/

/-- `inf_{[s,t]} f`. -/
def pathInf (f : I → ℝ) (s t : I) : ℝ := sInf (f '' Icc s t)

/-- The genealogical order `s ≺ t`: `s < t` and `f(s-) ≤ inf_{[s,t]} f`. -/
def Prec (f : I → ℝ) (s t : I) : Prop := s < t ∧ Function.leftLim f s ≤ pathInf f s t

/-- `R^t_s = inf_{[s,t]} f - f(s-)` if `s ≺ t` or `s = t`, and `0` otherwise. -/
def residual (f : I → ℝ) (s t : I) : ℝ :=
  if Prec f s t ∨ s = t then pathInf f s t - Function.leftLim f s else 0

/-- The distance `min (|a - b|, Δ_r - |a - b|)` on the cycle of length `Δ_r = f(r) - f(r-)`,
for `a` and `b` in `[0, Δ_r]`. -/
def cycleDist (f : I → ℝ) (r : I) (a b : ℝ) : ℝ :=
  min |a - b| (f r - Function.leftLim f r - |a - b|)

/-- The continuous part `C_t`: the Lebesgue measure of `{inf_{[s,t]} f : s ∈ [0,t]}`. -/
def continuousPart (f : I → ℝ) (t : I) : ℝ := volume.real ((fun s => pathInf f s t) '' Iic t)

/-- The tree distance `d_C(s,t) = C_s + C_t - 2 min C`, the minimum being taken between `s`
and `t`. For `s < t` the paper writes `C_{t-}` instead of `C_t`,
which is the same when `C` is continuous. -/
def continuousPartDist (f : I → ℝ) (s t : I) : ℝ :=
  continuousPart f s + continuousPart f t - 2 * sInf (continuousPart f '' uIcc s t)

/-- The looptree distance `d^a(s,t)` with parameter `a`: the sum over all times `r` of the distance, on the
cycle of length `Δ_r`, between the positions of `s` and `t`, plus `a d_C(s,t)`. It agrees with the distance
(2.6) for an excursion, and is also a distance for a path without negative jumps that goes
below its starting point. -/
def looptreeDist (a : ℝ) (f : I → ℝ) (s t : I) : ℝ :=
  (∑' r : I, cycleDist f r (residual f r s) (residual f r t)) + a * continuousPartDist f s t

/-- `E` is the looptree `Loop^a(f)`: the quotient of `[0,1]` by the looptree distance, with the image of
Lebesgue measure. This determines `E` up to an isometry that preserves the measure. -/
def IsLooptree (a : ℝ) (f : I → ℝ) (E : MeasuredSpace) : Prop :=
  ∃ p : I → E.carrier, Function.Surjective p ∧ Continuous p ∧
    (∀ s t, dist (p s) (p t) = looptreeDist a f s t) ∧
      E.law = @Measure.map _ _ _ (borel _) p volume

/-! ## The labels -/

/-- The covariance of the labels `Z^a_s`, `Z^a_t` given the path `f`: `a` times the infimum of `C` between
`s` and `t`, plus, for each jump `Δ_r = f(r) - f(r-)`, the covariance
`min(R_r^s, R_r^t) - R_r^s R_r^t / Δ_r` of a Brownian bridge of length `Δ_r`. -/
def labelCovariance (a : ℝ) (f : I → ℝ) (s t : I) : ℝ :=
  a * sInf (continuousPart f '' uIcc s t) +
    ∑' r : I, (min (residual f r s) (residual f r t) -
      residual f r s * residual f r t / (f r - Function.leftLim f r))

/-- `z` is the process of the labels `Z^a` of the random path `Y`: it is continuous and, given `Y`, it is a
centred Gaussian process with covariance `labelCovariance a Y`. The conditional law is given by its
characteristic functions `E[exp(i ∑_j u_j z_{t_j}) | Y] = exp(-(1/2) ∑_{j,l} u_j u_l Cov(t_j, t_l))`. -/
structure IsLabelProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a : ℝ) (Y z : Ω → I → ℝ) :
    Prop where
  measurable : ∀ t, Measurable fun ω => z ω t
  continuous : ∀ ω, Continuous (z ω)
  condExp_eq : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I),
    P[fun ω => Complex.exp ((∑ j, u j * z ω (t j) : ℝ) * Complex.I) |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω => Complex.exp (-(1 / 2) * (∑ j, ∑ l, u j * u l * labelCovariance a (Y ω) (t j) (t l) : ℝ))

/-- `W = (Y₁, E, z)` is, under `P₁`, the random path `Y` with its measured looptree and its labels: `Y₁` is a
càdlàg path with the same law as `Y` under `P`, for the product σ-algebra, almost surely
`E = Loop^{1/2}(Y₁)`, and `z = Z^{1/3}` is the process of the labels of `Y₁`. The path is copied because the
space on which `Y` is defined need not carry the randomness of the labels. This determines the law of
the path and of its labels, and `E` up to an isometry that preserves the measure. -/
def IsLabelledLooptree {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → I → ℝ)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) (W : Ω₁ → (I → ℝ) × MeasuredSpace × (I → ℝ)) :
    Prop :=
  (∀ ω, IsCadlag (W ω).1) ∧ IdentDistrib (fun ω => (W ω).1) Y P₁ P ∧
    (∀ᵐ ω ∂P₁, IsLooptree (1 / 2) (W ω).1 (W ω).2.1) ∧
      IsLabelProcess P₁ (1 / 3) (fun ω => (W ω).1) fun ω => (W ω).2.2

/-- Convergence of triples (path, measured metric space, labels), for the Skorokhod,
Gromov–Hausdorff–Prokhorov and uniform topologies. -/
def TripleConv (w : ℕ → (I → ℝ) × MeasuredSpace × (I → ℝ)) (w' : (I → ℝ) × MeasuredSpace × (I → ℝ)) :
    Prop :=
  SkorokhodConv (fun k => (w k).1) w'.1 ∧ GHPConv (fun k => (w k).2.1) w'.2.1 ∧
    (∀ k, Continuous (w k).2.2) ∧ TendstoUniformly (fun k => (w k).2.2) w'.2.2 atTop

/-- The random path `Y`, under `P`, has a looptree and labels, on some probability space. -/
def HasLabelledLooptree {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → I → ℝ) : Prop :=
  ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (W : Ω₁ → (I → ℝ) × MeasuredSpace × (I → ℝ)),
    IsProbabilityMeasure P₁ ∧ IsLabelledLooptree P Y P₁ W

/-- The random paths `Y k`, with their looptrees `Loop^{1/2}` and their labels `Z^{1/3}`, which exist,
converge jointly in law to `Y'` with its looptree and its labels. -/
def LabelledLooptreesConverge {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    (Y : ∀ k, Ω k → I → ℝ) {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') (Y' : Ω' → I → ℝ) :
    Prop :=
  (∀ k, HasLabelledLooptree (P k) (Y k)) ∧ HasLabelledLooptree P' Y' ∧
    ∀ {Ω₁ : ℕ → Type} [∀ k, MeasurableSpace (Ω₁ k)] (P₁ : ∀ k, Measure (Ω₁ k))
      [∀ k, IsProbabilityMeasure (P₁ k)] (W : ∀ k, Ω₁ k → (I → ℝ) × MeasuredSpace × (I → ℝ))
      {Ω₁' : Type} [MeasurableSpace Ω₁'] (P₁' : Measure Ω₁') [IsProbabilityMeasure P₁']
      (W' : Ω₁' → (I → ℝ) × MeasuredSpace × (I → ℝ)),
      (∀ k, IsLabelledLooptree (P k) (Y k) (P₁ k) (W k)) → IsLabelledLooptree P' Y' P₁' W' →
        ConvergesInLaw TripleConv P₁ W P₁' W'

/-! ## The theorem -/

/-- **Theorem 6.2.** Suppose that for every `t > 0` the transition densities of the Lévy processes `X k` at
time `t` converge uniformly to that of `X'`. Then the path, its looptree `Loop^{1/2}` and its labels `Z^{1/3}`
converge jointly in law, for the Skorokhod, Gromov–Hausdorff–Prokhorov and uniform topologies: for the
processes on `[0,1]`, for their bridges from `0` to any fixed `x`, and for their excursions, the Vervaat
transforms of their bridges from `0` to `0`. The bridges are given, on arbitrary probability spaces. The
processes satisfy the standing assumptions `Admissible` and `HasIntegrableCharFun`. -/
theorem labelledLooptrees_converge {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {T : ℕ → LevyTriple}
    {X : ∀ k, ℝ≥0 → Ω k → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {T' : LevyTriple} {X' : ℝ≥0 → Ω' → ℝ}
    (hT : ∀ k, (T k).Admissible) (hX : ∀ k, IsLevyProcess (T k) (X k) (P k))
    (hint : ∀ k, HasIntegrableCharFun (X k) (P k)) (hT' : T'.Admissible)
    (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t →
      TendstoUniformly (fun k => transitionDensity (X k) (P k) t) (transitionDensity X' P' t) atTop) :
    LabelledLooptreesConverge P (fun k ω t => X k (unitInterval.toNNReal t) ω)
      P' (fun ω t => X' (unitInterval.toNNReal t) ω) ∧
    ∀ {Ω₁ : ℕ → Type*} [∀ k, MeasurableSpace (Ω₁ k)] (Q : ∀ k, Measure (Ω₁ k))
      [∀ k, IsProbabilityMeasure (Q k)] (b : ∀ k, I → Ω₁ k → ℝ) {Ω₁' : Type*} [MeasurableSpace Ω₁']
      (Q' : Measure Ω₁') [IsProbabilityMeasure Q'] (b' : I → Ω₁' → ℝ) (x : ℝ),
      (∀ k, IsBridge (X k) (P k) x (b k) (Q k)) → IsBridge X' P' x b' Q' →
        LabelledLooptreesConverge Q (fun k ω t => b k t ω) Q' (fun ω t => b' t ω) ∧
        (x = 0 → LabelledLooptreesConverge Q (fun k ω => vervaat fun t => b k t ω)
          Q' (fun ω => vervaat fun t => b' t ω)) := by
  sorry

end LevyMaps.Challenge62
