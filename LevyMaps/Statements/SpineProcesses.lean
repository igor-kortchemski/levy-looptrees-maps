module

public import LevyMaps.Statements.Definitions

/-!
# The Poisson model of the spine of a looptree
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set MeasureTheory
open scoped ENNReal NNReal

/-- The intensity `dt ⊗ x π(dx) ⊗ du` of the Poisson model of Lemma 4.5. We use
ambient real coordinates and restrict Lebesgue measure to the paper's time and mark domains.
The Lévy measure is carried by positive sizes. -/
def spinePoissonIntensity (T : LevyTriple) : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Ici (0 : ℝ))).prod
    ((T.π.withDensity ENNReal.ofReal).prod (volume.restrict (Icc (0 : ℝ) 1)))

/-- The four processes of Lemma 4.5 in order `(X', X^R, X̃, σ)`. Each jump sum
is a nonnegative integral over points of time at most `t`, with multiplicity.
We take real values using `toReal`. The lemma gives simultaneous finiteness of
the jump integrals almost surely. -/
def spinePoissonProcesses (T : LevyTriple) (N : Measure (ℝ × ℝ × ℝ)) (t : ℝ≥0) :
    ℝ × ℝ × ℝ × ℝ :=
  let total (w : ℝ × ℝ × ℝ → ℝ) : ℝ :=
    T.β * (t : ℝ) + (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)},
      ENNReal.ofReal (w p) ∂N).toReal
  (total (fun p => p.2.1), total (fun p => p.2.2 * p.2.1),
    total (fun p => min p.2.2 (1 - p.2.2) * p.2.1),
    total (fun p => p.2.2 * (1 - p.2.2) * p.2.1))

/-- The integral part `φ(λ)` of the fourth Laplace exponent in Lemma 4.5.
The size weight `x` is written inside the outer real integral. -/
def spineLabelLaplaceIntegral (T : LevyTriple) (q : ℝ) : ℝ :=
  ∫ x, x * (∫ u in Icc (0 : ℝ) 1, (1 - Real.exp (-q * u * (1 - u) * x))) ∂T.π

end LevyMaps
