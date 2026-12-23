module

public import LevyMaps.Statements.Theorem11
-- For the same instance of `SupSet` on the unit interval as in `LevyMapsChallenge`.
public import Mathlib.Order.CompletePartialOrder
-- For the same instance on the complex numbers as in `LevyMapsChallenge`.
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Random Lévy looptrees and Lévy maps: Theorem 1.1

The dimensions of the looptree coded by the normalized excursion of a Lévy process without negative
jumps. Everything is stated with Mathlib only: the processes are families of real random variables
with càdlàg paths, and laws of paths are taken for the product σ-algebra.

The statement and its definitions are those of `LevyMapsChallenge`, repeated word for word; the proof
deduces them from the library.
-/

@[expose] public section

noncomputable section

namespace LevyMaps.Challenge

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

/-- The lower exponent `γ = sup {c ≥ 0 : λ^{-c} ψ(λ) → ∞ as λ → ∞}`. -/
def lowerIndex (psi : ℝ → ℝ) : ℝ :=
  sSup {c | 0 ≤ c ∧ Tendsto (fun l : ℝ => l ^ (-c) * psi l) atTop atTop}

/-- The upper exponent `η = inf {c ≥ 0 : λ^{-c} ψ(λ) → 0 as λ → ∞}`. -/
def upperIndex (psi : ℝ → ℝ) : ℝ :=
  sInf {c | 0 ≤ c ∧ Tendsto (fun l : ℝ => l ^ (-c) * psi l) atTop (𝓝 0)}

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

/-- `b` is, under `Q`, a càdlàg bridge of `X` from `0` to `0` with unit duration: `b_1 = 0`, and
for `0 < a < 1` the law of `(b_t)_{t ≤ a}` has density `p_{1-a}(-X_a) / p_1(0)` with respect to
that of `(X_t)_{t ≤ a}`. That `b_0 = 0` almost surely follows from `prefix_law`, since `X_0 = 0`
almost surely. -/
structure IsBridge {Ω' : Type*} [MeasurableSpace Ω'] (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (b : I → Ω' → ℝ) (Q : Measure Ω') : Prop where
  measurable : ∀ t, Measurable (b t)
  cadlag : ∀ ω, IsCadlag fun t => b t ω
  terminal : ∀ᵐ ω ∂Q, b 1 ω = 0
  prefix_law : ∀ a : I, 0 < a → a < 1 →
    Q.map (fun ω (t : Iic a) => b t ω) =
      (P.withDensity fun ω => ENNReal.ofReal
        (transitionDensity X P (1 - unitInterval.toNNReal a) (-X (unitInterval.toNNReal a) ω) /
          transitionDensity X P 1 0)).map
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

/-! ## The looptree coded by a path -/

/-- `inf_{[s,t]} f`. -/
def pathInf (f : I → ℝ) (s t : I) : ℝ := sInf (f '' Icc s t)

/-- The genealogical order `s ≺ t`: `s < t` and `f(s-) ≤ inf_{[s,t]} f`. -/
def Prec (f : I → ℝ) (s t : I) : Prop := s < t ∧ Function.leftLim f s ≤ pathInf f s t

/-- The last common ancestor `s ∧ t = sup {r : r ≺ s and r ≺ t}` (`0` if there is none). -/
def lastCommonAncestor (f : I → ℝ) (s t : I) : I := sSup {r | Prec f r s ∧ Prec f r t}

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

/-- The distances across the cycles met strictly between `a` and `t`, in the genealogical order. -/
def branchTerm (f : I → ℝ) (a t r : I) : ℝ :=
  if Prec f a r ∧ Prec f r t then cycleDist f r 0 (residual f r t) else 0

/-- The sum of the distances across the cycles met strictly between `a` and `t`. The theorem
states that this sum converges. -/
def branchLength (f : I → ℝ) (a t : I) : ℝ :=
  ∑' r : I, branchTerm f a t r

/-- The looptree distance `d_{Loop(f)}(s,t)`. -/
def looptreeDist (f : I → ℝ) (s t : I) : ℝ :=
  branchLength f (lastCommonAncestor f s t) s + branchLength f (lastCommonAncestor f s t) t +
    cycleDist f (lastCommonAncestor f s t)
      (residual f (lastCommonAncestor f s t) s) (residual f (lastCommonAncestor f s t) t) +
    continuousPartDist f s t

/-- The metric space `E`, with the projection `p`, is the looptree coded by `f`: the quotient of
`[0,1]` by the looptree distance. This determines `(E, p)` up to isometry, and `E` is
compact, as the image of `[0,1]` under a continuous map. -/
structure IsLooptree (f : I → ℝ) (E : Type*) [MetricSpace E] (p : I → E) : Prop where
  surjective : Function.Surjective p
  continuous : Continuous p
  dist_eq : ∀ s t, dist (p s) (p t) = looptreeDist f s t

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
countable covers `(A_i)` of `A`. This classical characterization is taken as the definition. -/
def packingDim (A : Set E) : EReal :=
  ⨅ (s : ℕ → Set E) (_ : A ⊆ ⋃ i, s i), ⨆ i, upperMinkowskiDim (s i)

end Dimensions

/-! ## Deduction from the library

The library states Theorem 1.1 on the Skorokhod spaces `DLoc` and `D 1 ℝ`. The processes above are
bundled as random elements of these spaces. -/

section Transfer

open BGW.Skorokhod

/-- The same characteristics, for the library. -/
def LevyTriple.toLib (T : LevyTriple) : LevyMaps.LevyTriple := ⟨T.d, T.β, T.π⟩

theorem LevyTriple.psi_toLib (T : LevyTriple) : T.toLib.psi = T.psi := rfl

theorem lowerIndex_eq (psi : ℝ → ℝ) :
    BlumenthalGetoor.lowerIndex psi = lowerIndex psi := rfl

theorem upperIndex_eq (psi : ℝ → ℝ) :
    BlumenthalGetoor.upperIndex psi = upperIndex psi := rfl

theorem LevyTriple.Admissible.toLib {T : LevyTriple} (hT : T.Admissible) :
    T.toLib.Admissible :=
  ⟨hT.beta_nonneg, hT.measure_Iic_zero, hT.integrable_min, hT.infinite_variation⟩

variable {P : Measure Ω} {T : LevyTriple} {X : ℝ≥0 → Ω → ℝ}

/-- The process as a random element of `DLoc`. -/
def IsLevyProcess.path (hX : IsLevyProcess T X P) (ω : Ω) : DLoc :=
  ⟨fun t => X t ω, hX.cadlag ω⟩

theorem IsLevyProcess.measurable_path (hX : IsLevyProcess T X P) : Measurable hX.path := by
  refine Measurable.of_comap_le ?_
  change MeasurableSpace.comap hX.path (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) _) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp]
  exact (hX.measurable t).comap_le

theorem IsLevyProcess.toLib (hX : IsLevyProcess T X P) :
    LevyMaps.IsLevyProcess T.toLib hX.path P :=
  ⟨hX.measurable_path, hX.start, hX.indep, hX.stationary, hX.laplace⟩

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {b : I → Ω' → ℝ}

/-- The bridge as a random element of `D 1 ℝ`. -/
def IsBridge.path (hb : IsBridge X P b Q) (ω : Ω') : D 1 ℝ := ⟨fun t => b t ω, hb.cadlag ω⟩

/-- A map into `D a ℝ` is measurable when its evaluations are. -/
theorem measurable_of_eval {S : Type*} [MeasurableSpace S] {a : ℝ} (ha : 0 ≤ a) {F : S → D a ℝ}
    (hF : ∀ t, Measurable fun x => F x t) : Measurable F := by
  have hgen := measurableSpace_eq_iSup_comap_eval (T := a) (E := ℝ) (S := Set.univ) dense_univ ha
    (mem_univ _)
  refine Measurable.of_comap_le ((MeasurableSpace.comap_mono hgen.le).trans ?_)
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, mem_univ, iSup_true]
  exact iSup_le fun t => (hF t).comap_le

/-- Two laws on `D a ℝ` with the same image in the product space are equal. -/
theorem ext_of_map_eval {a : ℝ} (ha : 0 ≤ a) {J : Type*} (e : Set.Icc (0 : ℝ) a → J)
    {F : D a ℝ → J → ℝ} (hF : Measurable F) (he : ∀ f t, F f (e t) = f t) {μ ν : Measure (D a ℝ)}
    (h : μ.map F = ν.map F) : μ = ν := by
  have hle : (inferInstance : MeasurableSpace (D a ℝ)) ≤ MeasurableSpace.comap F inferInstance := by
    rw [measurableSpace_eq_iSup_comap_eval (T := a) (E := ℝ) (S := Set.univ) dense_univ ha
      (mem_univ _)]
    refine iSup₂_le fun t _ => ?_
    have : (fun f : D a ℝ => f t) = (fun x : J → ℝ => x (e t)) ∘ F := by
      funext f
      exact (he f t).symm
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (e t)).comap_le
  ext s hs
  obtain ⟨u, hu, rfl⟩ := hle s hs
  rw [← Measure.map_apply hF hu, ← Measure.map_apply hF hu, h]

theorem IsBridge.measurable_path (hb : IsBridge X P b Q) : Measurable hb.path :=
  measurable_of_eval zero_le_one hb.measurable

theorem IsBridge.toLib [IsProbabilityMeasure Q] (hX : IsLevyProcess T X P)
    (hb : IsBridge X P b Q) : LevyMaps.IsBridgeLaw hX.path P (Q.map hb.path) where
  isProbabilityMeasure := inferInstance
  terminal := by
    rw [ae_map_iff hb.measurable_path.aemeasurable
      (measurableSet_eq_fun (BGW.Skorokhod.measurable_eval _) measurable_const)]
    exact hb.terminal
  prefix_law := by
    intro a ha ha0
    let a' : I := ⟨a, a.2, ha.le⟩
    let e : Set.Icc (0 : ℝ) (a : ℝ) → Iic a' := fun t => ⟨⟨t, t.2.1, t.2.2.trans ha.le⟩, t.2.2⟩
    let F : D (a : ℝ) ℝ → Iic a' → ℝ := fun f t => f ⟨t.1, t.1.2.1, t.2⟩
    have hF : Measurable F := Measurable.of_eval fun t => BGW.Skorokhod.measurable_eval _
    have hR : Measurable (fun ω => DLoc.restrict a (hX.path ω)) :=
      (DLoc.measurable_restrict a).comp hX.measurable_path
    have hr : Measurable (restrict (E := ℝ) ha.le) :=
      measurable_of_eval a.coe_nonneg fun t => BGW.Skorokhod.measurable_eval _
    refine ext_of_map_eval a.coe_nonneg e hF (fun f t => rfl) ?_
    rw [Measure.map_map hr hb.measurable_path]
    exact (Measure.map_map hF (hr.comp hb.measurable_path)).trans
      ((hb.prefix_law a' ha0 ha).trans (Measure.map_map hF hR).symm)

theorem minTime_coe (g : D 1 ℝ) : minTime g = vervaatTime g := by
  have h : IsLeast {t | min (Function.leftLim g t) (g t) = ⨅ s, g s} (vervaatTime g) :=
    ⟨min_leftLim_vervaatTime g, fun _ ht => vervaatTime_le g ht⟩
  exact h.csInf_eq

theorem vervaat_coe (g : D 1 ℝ) (h0 : g 0 = 0) (h1 : g 1 = 0) :
    vervaat g = vervaatD g := by
  funext t
  change _ = if (vervaatTime g : ℝ) + t ≤ 1 then _ else _ + g 1 - _ - g 0
  rw [vervaat, minTime_coe, h0, h1, add_zero, sub_zero]

end Transfer

/-- **Theorem 1.1.** The exponents satisfy `1 ≤ γ ≤ η ≤ 2`. Almost surely, the sums in the looptree
distance of the normalized excursion of `X` converge, this distance defines a metric quotient of
`[0,1]`, the looptree, and the looptree has Hausdorff and lower Minkowski dimension `γ`, and packing
and upper Minkowski dimension `η`. -/
theorem looptree_dimensions {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : ℝ≥0 → Ω → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {b : I → Ω' → ℝ} (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hb : IsBridge X P b Q) :
    (1 ≤ lowerIndex T.psi ∧ lowerIndex T.psi ≤ upperIndex T.psi ∧ upperIndex T.psi ≤ 2) ∧
    ∀ᵐ ω ∂Q, (∀ a t : I, Summable (branchTerm (vervaat fun t => b t ω) a t)) ∧
      ∃ (E : Type) (_ : MetricSpace E) (p : I → E),
      IsLooptree (vervaat fun t => b t ω) E p ∧
      (dimH (univ : Set E) : EReal) = (lowerIndex T.psi : EReal) ∧
      lowerMinkowskiDim (univ : Set E) = (lowerIndex T.psi : EReal) ∧
      packingDim (univ : Set E) = (upperIndex T.psi : EReal) ∧
      upperMinkowskiDim (univ : Set E) = (upperIndex T.psi : EReal) := by
  have hX' := hX.toLib
  have hb' := hb.toLib hX
  have hindex := LevyMaps.index_bounds hT.toLib
  rw [LevyTriple.psi_toLib, lowerIndex_eq, upperIndex_eq] at hindex
  refine ⟨hindex, ?_⟩
  have hdim := ae_of_ae_map hb.measurable_path.aemeasurable
    (LevyMaps.looptree_dimensions hT.toLib hX' hint hb')
  rw [LevyTriple.psi_toLib, lowerIndex_eq, upperIndex_eq] at hdim
  have hdist := ae_of_ae_map hb.measurable_path.aemeasurable
    (LevyMaps.looptree_distance_spec hT.toLib hX' hint hb')
  have h0 := ae_of_ae_map hb.measurable_path.aemeasurable (hb'.ae_zero hX')
  filter_upwards [hdim, hdist, h0, hb.terminal] with ω hdim hdist h0 h1
  have hv : (vervaat fun t => b t ω) = BGW.Skorokhod.vervaatD (hb.path ω) :=
    vervaat_coe (hb.path ω) h0 h1
  rw [hv]
  refine ⟨hdist.2.1, LevyMaps.Looptree (BGW.Skorokhod.vervaatD (hb.path ω)), inferInstance,
    CodedMetricMeasure.project _, ⟨CodedMetricMeasure.project_surjective _,
      CodedMetricMeasure.continuous_project _, fun s t => ?_⟩, hdim⟩
  rw [CodedMetricMeasure.dist_project, hdist.2.2 1 zero_le_one]
  change _ + 1 * _ = _
  rw [one_mul]
  rfl

end LevyMaps.Challenge
