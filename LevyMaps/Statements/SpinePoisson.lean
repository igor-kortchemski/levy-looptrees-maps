module

public import LevyMaps.Statements.SpineProcesses
public import BGW.Probability.PoissonRandomMeasure
public import Mathlib.Topology.Order.LeftRightLim
public import LevyMaps.Probability.PoissonExponential
public import LevyMaps.Proofs.Looptree.SpineExponents
public import LevyMaps.Proofs.Looptree.SpineLaplace
public import LevyMaps.Proofs.Looptree.SpinePassage

/-!
# The Poisson model of the spine

Lemmas 4.5 and 4.6 for the Poisson model, without the identification with the spine of the excursion.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Probability
open scoped ENNReal NNReal

/-! ## Lemma 4.5 -/

/-- Existence of the Poisson model used in Lemmas 4.5 and 4.6. This makes the
paper's choice of a Poisson measure explicit for the sigma-finite intensity above. -/
theorem exists_spinePoissonRandomMeasure {T : LevyTriple} (hT : T.Admissible) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → Measure (ℝ × ℝ × ℝ)), IsPoissonRandomMeasure P N (spinePoissonIntensity T) := by
  have : SigmaFinite (spinePoissonIntensity T) := sigmaFinite_spinePoissonIntensity hT
  exact exists_isPoissonRandomMeasure_sigmaFinite (spinePoissonIntensity T)

/-- **Lemma 4.5, Poisson model.** The four processes
start at zero, have jointly independent and stationary increments, and have the
listed marginal Laplace transforms at every nonnegative time and positive parameter.
The common total-size jump integral is simultaneously finite at all finite times
almost surely. The first three printed exponents each need `+d` to cancel the
contribution of the linear term in `ψ`, since the Poisson model uses only `β` and `π`.
The identification with the spine of the excursion is omitted. -/
theorem spinePoisson_laplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T)) :
    let X := fun (t : ℝ≥0) (ω : Ω) => spinePoissonProcesses T (N ω) t
    (∀ᵐ ω ∂P, X 0 ω = 0 ∧ ∀ t : ℝ≥0,
      (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}, ENNReal.ofReal p.2.1 ∂N ω) < ⊤) ∧
    HasIndepIncrements X P ∧
    (∀ s t : ℝ≥0, IdentDistrib (fun ω => X (s + t) ω - X s ω) (X t) P P) ∧
    ∀ (t : ℝ≥0) (q : ℝ), 0 < q →
      (∫ ω, Real.exp (-q * (X t ω).1) ∂P) =
        Real.exp (-(t : ℝ) * (deriv T.psi q + T.d - T.β * q)) ∧
      (∫ ω, Real.exp (-q * (X t ω).2.1) ∂P) =
        Real.exp (-(t : ℝ) * (T.psi q / q + T.d)) ∧
      (∫ ω, Real.exp (-q * (X t ω).2.2.1) ∂P) =
        Real.exp (-(t : ℝ) * (T.psi (q / 2) / (q / 2) + T.d + T.β * q / 2)) ∧
      (∫ ω, Real.exp (-q * (X t ω).2.2.2) ∂P) =
        Real.exp (-(t : ℝ) * (spineLabelLaplaceIntegral T q + T.β * q)) := by
  exact spinePoissonProcesses_laplace hT hN

/-! ## Lemma 4.6 -/

/-- **Lemma 4.6, Poisson model.**
The first passage above each positive level by `X̃` is finite and positive.
Almost surely, for every `0 < δ < 1` and every sufficiently small positive `ε`,
the left limits at the passage time satisfy `X^R ≤ X' ≤ ε^(1-δ)`.
The common almost sure event and the existence of the passage infima are explicit.
The model is the one of Lemma 4.5, without an identification with the excursion spine. -/
theorem spinePoisson_ae_prepassage_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T)) :
    ∀ᵐ ω ∂P,
      let X := fun (t : ℝ≥0) => spinePoissonProcesses T (N ω) t
      let crossing := fun ε : ℝ => {t : ℝ≥0 | ε < (X t).2.2.1}
      let τ := fun ε : ℝ => sInf (crossing ε)
      (∀ ε : ℝ, 0 < ε → (crossing ε).Nonempty ∧ 0 < τ ε) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ ε : ℝ in 𝓝[>] 0,
        Function.leftLim (fun t => (X t).2.1) (τ ε) ≤
          Function.leftLim (fun t => (X t).1) (τ ε) ∧
        Function.leftLim (fun t => (X t).1) (τ ε) ≤ ε ^ (1 - δ) := by
  exact spinePoissonProcesses_ae_prepassage_le hT hN

end LevyMaps
