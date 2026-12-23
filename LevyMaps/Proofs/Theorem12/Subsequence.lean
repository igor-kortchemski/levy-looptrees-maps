module

public import LevyMaps.Proofs.Theorem12.Dimensions

/-!
# Existence of convergent subsequences
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory BGW.Skorokhod BGW.MetricMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}

theorem exists_subseq_tendsto_rescaledMapLaw_aux (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, DependsOnFaceDegrees (μ k)) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (χ : ℕ → ℕ) (ν : ProbabilityMeasure MeasuredGHSpace.{0}), StrictMono χ ∧
      Tendsto (fun j => rescaledMapLaw (μ (φ (χ j))) (r (φ (χ j))) (hr (φ (χ j)))) atTop (𝓝 ν) := by
  obtain ⟨L, hLp, hL⟩ := exists_isLabelledLaw_excursion hT hX hint hQ
  obtain ⟨χ, Λ, hχ, -, -, hlim⟩ := exists_subseq_tendsto_codeSpace hT hX hint hQ hL (hN.comp hφ)
    (fun k => μ (φ k)) (fun k => hμ (φ k)) (fun k => hr (φ k)) (hr'.comp hφ.tendsto_atTop)
    (hB.comp hφ.tendsto_atTop)
  exact ⟨χ, _, hχ, hlim⟩

end LevyMaps
