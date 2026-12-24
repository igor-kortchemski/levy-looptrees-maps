module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Statements.BrownianSphere
public import LevyMaps.Proofs.Brownian.TwoPoint
public import LevyMaps.Proofs.Brownian.LimitSpace
public import LevyMaps.Proofs.Theorem63.Limits

/-!
# Theorem 6.3: convergence of Lévy maps
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

section VaryingMaps

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {T : ι → LevyTriple} {X : ∀ i, Ω i → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {T' : LevyTriple} {X' : Ω' → DLoc}
  {Q : ι → ProbabilityMeasure (D 1 ℝ)} {Q' : ProbabilityMeasure (D 1 ℝ)}

/-- **Theorem 6.3.** Suppose the densities converge as in Theorem 6.2 and
each code law is a joint limit of finite maps whose bridges converge to
the corresponding Lévy bridge. Every sequence approaching the limit
filter has a convergent subsequence of code laws. Every such limit is
itself a joint limit of finite maps for the target bridge. It has the
two-point law, factors through the excursion looptree, and gives joint
convergence of the labelled looptree, the distance and the measured map.

Densities are used at positive times, the zero-distance clause concerns
the excursion, and the two-point law replaces the process identity.
In the Brownian case the limit of the measured maps is the Brownian sphere with
distances multiplied by (2 β)^(1/4) / √3, for the parameter β of the limit process.
The stable case assumes the stable two-point identity. As in the paper, the stable case is a condition on
the excursion of the limit process and not on its exponent. As in Theorem 6.2 the convergence parameter
can range over a countably generated filter. -/
theorem jointMapLimits_converge (hT : ∀ i, (T i).Admissible)
    (hX : ∀ i, IsLevyProcess (T i) (X i) (P i)) (hint : ∀ i, HasIntegrableCharFun (X i) (P i))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun i => transitionDensity (X i) (P i) t)
      (transitionDensity X' P' t) l)
    (hQ : ∀ i, IsBridgeLaw (X i) (P i) (Q i)) (hQ' : IsBridgeLaw X' P' Q')
    (Λ : ι → ProbabilityMeasure MapCode) (hΛ : ∀ i, HasJointMapApproximation (Q i) (Λ i)) :
    (∀ seq : ℕ → ι, Tendsto seq atTop l →
      ∃ (χ : ℕ → ℕ) (Λ' : ProbabilityMeasure MapCode),
        StrictMono χ ∧ Tendsto (Λ ∘ seq ∘ χ) atTop (𝓝 Λ')) ∧
    (∀ (seq : ℕ → ι) (Λ' : ProbabilityMeasure MapCode), Tendsto seq atTop l →
      Tendsto (Λ ∘ seq) atTop (𝓝 Λ') →
      HasJointMapApproximation Q' Λ' ∧
      IsLabelledLaw (1 / 3) ((Q' : Measure (D 1 ℝ)).map vervaatD) ((Λ' : Measure MapCode).map Prod.fst) ∧
      (∀ᵐ p ∂(Λ' : Measure MapCode), p.2 ∈ pseudometricCodes ∧
        ∀ s t : I, looptreeDist 1 p.1.1 s t = 0 → p.2 (s, t) = 0) ∧
      MapTwoPointIdentity Λ' ∧
      TendstoInDistribution (fun _ => mapAndLooptree) atTop mapAndLooptree
        (fun j => (Λ (seq j) : Measure MapCode)) (Λ' : Measure MapCode)) ∧
    ∀ (L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))),
      IsLabelledLaw (1 / 3) ((Q' : Measure (D 1 ℝ)).map vervaatD) L →
      ((∀ (hBrownian : T'.π = 0) (B : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))),
        BrownianMap.IsLabelledExcursionLaw B →
        ∃ Λ' : ProbabilityMeasure MapCode, IsMapStarLaw L Λ' ∧ Tendsto Λ l (𝓝 Λ') ∧
          TendstoInDistribution (fun _ => mapAndLooptree) l mapAndLooptree
            (fun i => (Λ i : Measure MapCode)) (Λ' : Measure MapCode) ∧
          (Λ'.map fun p => codeSpace p.2) = scaledSphereLaw T'.β (beta_pos hT' hBrownian) B) ∧
      ∀ (α c : ℝ), 1 < α → α < 2 → 0 < c →
        IsStableExcursionLaw α c ((Q' : Measure (D 1 ℝ)).map vervaatD) → StableTwoPointIdentity L →
        ∃ Λ' : ProbabilityMeasure MapCode, IsMapStarLaw L Λ' ∧ Tendsto Λ l (𝓝 Λ') ∧
          TendstoInDistribution (fun _ => mapAndLooptree) l mapAndLooptree
            (fun i => (Λ i : Measure MapCode)) (Λ' : Measure MapCode)) := by
  obtain ⟨hsub, hlim, huniq⟩ :=
    reduction_jointMapLimits_converge hT hX hint hT' hX' hint' hconv hQ hQ' Λ hΛ
  refine ⟨hsub, hlim, fun L hL => ⟨fun hBrownian B hSphere => ?_, (huniq L hL).2⟩⟩
  obtain ⟨Λ', hstar, htendsto, hjoint⟩ := (huniq L hL).1 hBrownian
    (reduction_brownianTwoPointIdentity hT' hX' hint' hQ' hBrownian hL)
  exact ⟨Λ', hstar, htendsto, hjoint,
    map_codeSpace_eq_scaledSphereLaw hT' hX' hint' hQ' hBrownian hL hSphere hstar⟩

end VaryingMaps

end LevyMaps
