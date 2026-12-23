module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Proofs.Theorem21.LabelledBridge
public import LevyMaps.Proofs.Theorem21.LooptreeLimit

/-!
# Theorem 2.1: labelled looptrees of exchangeable bridges
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

section DiscreteLooptrees

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
  {ν : ∀ n : ℕ, ProbabilityMeasure (Fin (n + 1) → ℕ)} {r : ℕ → ℝ}

/-- **Theorem 2.1(1).** Assume that exchangeable bridges with n + 1 steps, each at least -1,
and total -1 converge on the n clock to the bridge of the given Lévy process.
The rotation uses all n + 1 steps. The rescaled excursion is read at the prefix
of length floor (n t), and the labels are interpolated at positions i / n.
They converge jointly to the Lévy excursion and its Gaussian labels of parameter 1/3.
For the continuous label coordinate the uniform topology agrees with convergence
in Skorokhod topology to a continuous limit. Indexing starts at n = 0, which
has just the step -1 and has no effect on convergence. -/
theorem labelledBridge_converges (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hexch : ∀ n (p : Equiv.Perm (Fin (n + 1))),
      (ν n : Measure (Fin (n + 1) → ℕ)).map (fun x => x ∘ p) = (ν n : Measure (Fin (n + 1) → ℕ)))
    (hsum : ∀ n, ∀ᵐ x ∂(ν n : Measure (Fin (n + 1) → ℕ)), ∑ i, x i = n)
    (hr : ∀ n, 0 < r n) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun n (x : Fin (n + 1) → ℕ) => bridgePath n (r n) fun i => (x i : ℤ) - 1)
      atTop id (fun n => (ν n : Measure (Fin (n + 1) → ℕ))) (Q : Measure _)) :
    TendstoInDistribution
      (fun n (p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ)) =>
        (bridgePath n (r n) (fun i => (bridgeExcursionWord p.1 i : ℤ) - 1),
          gridPath n fun i => if hi : i < n + 1 then (p.2 ⟨i, hi⟩ : ℝ) / √(2 * r n) else 0))
      atTop id (fun n => (goodLabelledBridgeLaw (ν n) : Measure _)) (L : Measure _) := by
  exact reduction_labelledBridge_converges hT hX hint hQ hL hexch hsum hr hr' hB

/-- **Theorem 2.1(2).** With the same bridges and labels, assume also that the real count of odd
steps divided by the squared scale converges in probability to 2 * a * β. Then the limiting
looptree distance has coefficient (a + 1) / 2, and the finite looptrees with
uniform vertex measure converge in Gromov–Hausdorff–Prokhorov law, jointly with
the path, labels and distance matrix. The variance coefficient of the Brownian
part is 2 * β, which corrects (2.11). As in the paper take a = 0 when β = 0.
When β > 0 the hypotheses imply a ≤ 1. -/
theorem labelledBridge_looptree_converges (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hexch : ∀ n (p : Equiv.Perm (Fin (n + 1))),
      (ν n : Measure (Fin (n + 1) → ℕ)).map (fun x => x ∘ p) = (ν n : Measure (Fin (n + 1) → ℕ)))
    (hsum : ∀ n, ∀ᵐ x ∂(ν n : Measure (Fin (n + 1) → ℕ)), ∑ i, x i = n)
    (hr : ∀ n, 0 < r n) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun n (x : Fin (n + 1) → ℕ) => bridgePath n (r n) fun i => (x i : ℤ) - 1)
      atTop id (fun n => (ν n : Measure (Fin (n + 1) → ℕ))) (Q : Measure _))
    {a : ℝ} (ha : 0 ≤ a) (ha0 : T.β = 0 → a = 0)
    (hodd : ∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
      (ν n : Measure (Fin (n + 1) → ℕ)) {x | ε < |((Finset.univ.filter fun i => Even (x i)).card : ℝ) /
        (r n) ^ 2 - 2 * a * T.β|}) atTop (𝓝 0)) :
    (∀ᵐ p ∂(L : Measure (D 1 ℝ × C(I, ℝ))), ∀ s t : I,
      loopCode ((a + 1) / 2) p.1 (s, t) = looptreeDist ((a + 1) / 2) p.1 s t) ∧
    TendstoInDistribution
      (fun n (p : (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ)) =>
        let w := bridgeExcursionWord p.1
        ((bridgePath n (r n) (fun i => (w i : ℤ) - 1),
          gridPath n fun i => if hi : i < n + 1 then (p.2 ⟨i, hi⟩ : ℝ) / √(2 * r n) else 0),
          wordLooptreeMatrix n (r n) w, rescaledWordLooptree n (r n) (hr n) w))
      atTop (fun p => (p, loopCode ((a + 1) / 2) p.1, measuredPathLooptree ((a + 1) / 2) p.1))
      (fun n => (goodLabelledBridgeLaw (ν n) : Measure _)) (L : Measure _) := by
  exact reduction_labelledBridge_looptree_converges hT hX hint hQ hL hexch hsum hr hr' hB ha ha0
    hodd

end DiscreteLooptrees

end LevyMaps
