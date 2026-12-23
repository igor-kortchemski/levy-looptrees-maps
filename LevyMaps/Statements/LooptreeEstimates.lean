module

public import LevyMaps.Statements.LooptreeLemmas
public import LevyMaps.Statements.LabelledLooptree
public import LevyMaps.Statements.LargeJumps
public import LevyMaps.Analysis.BlumenthalGetoor
public import LevyMaps.Proofs.Looptree.BallVolume
public import LevyMaps.Proofs.Looptree.PieceDistance
public import LevyMaps.Proofs.Levy.BridgePieceHolder
public import LevyMaps.Proofs.Levy.TruncatedMaximal
public import LevyMaps.Proofs.Theorem12.LabelHolderTime

/-!
# Continuity and volume estimates for the looptree and its labels

Propositions 4.1 and 5.1 and Corollaries 5.3 and 5.5.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BlumenthalGetoor
open scoped NNReal ENNReal unitInterval

universe u

/-! ### The looptree and its labels -/

section Looptree

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
  {Q : ProbabilityMeasure (D 1 ℝ)}

/-- **Proposition 4.1.** Almost surely, for almost every `u`, for every `0 < δ < 1` and all large `n`, the ball of radius
`2^{-n}` around `u` in the looptree coded by the excursion has volume less than `1 / ψ(2^{n(1-δ)})`.

In the paper `u` is a uniform variable independent of the excursion, which is the same as almost every `u`. The
condition `δ < 1` is added: for `δ ≥ 1` the exponent `ψ` is evaluated near `0` or `1`, where it can be negative. -/
theorem looptree_ae_volume_ball_lt (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ∀ᵐ u : I, ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ n : ℕ in atTop,
      volume {t : I | looptreeDist 1 (vervaatD f) u t ≤ (2 : ℝ) ^ (-(n : ℝ))} <
        ENNReal.ofReal (T.psi ((2 : ℝ) ^ ((n : ℝ) * (1 - δ))))⁻¹ := by
  exact IsBridgeLaw.ae_volume_looptree_ball_lt hT hX hint hQ

/-- **Proposition 5.1.** Almost surely, for every `0 < a < 1 / η`, where `η` is the upper index of `ψ`, the looptree
distance `d` of the excursion satisfies `d(s,t) ≤ C |t - s|^a` for all `s, t`, with a random constant `C`. The condition
on `a` is written `a η < 1`. -/
theorem looptree_ae_exists_holder (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ∀ a : ℝ, 0 < a → a * upperIndex T.psi < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ s t : I, looptreeDist 1 (vervaatD f) s t ≤ C * |(t : ℝ) - s| ^ a := by
  filter_upwards [IsBridgeLaw.ae_pieceHolder_vervaatD hT hX hint hQ, IsBridgeLaw.ae_regularExcursion hT hX hint hQ]
    with f hf hreg a ha hη
  obtain ⟨C, hC, h⟩ := PieceHolder.exists_pathLoopDist_le hreg.leftLim_le ha (hf a ha hη)
  exact ⟨C, hC, fun s t => by
    rw [← NoNegJump.pathLoopDist_eq_looptreeDist hreg.leftLim_le hreg.apply_zero_le 1 s t]; exact h s t⟩

/-- **Corollary 5.5.** Almost surely, for every `0 < a < 1 / (2 η)`, where `η` is the upper index of `ψ`, the Gaussian
labels `Z` of the excursion satisfy `|Z_s - Z_t| ≤ C |s - t|^a` for all `s, t`, with a random constant `C`. The condition
on `a` is written `a (2 η) < 1`. The labels are those of `IsLabelledLaw`, which are continuous, so the paper's passage
to a modification is not needed. -/
theorem labels_ae_exists_holder (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) {L : Measure (D 1 ℝ × C(I, ℝ))}
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L) :
    ∀ᵐ p ∂L, ∀ a : ℝ, 0 < a → a * (2 * upperIndex T.psi) < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ s t : I, |p.2 s - p.2 t| ≤ C * |(s : ℝ) - t| ^ a := by
  exact IsLabelledLaw.ae_exists_holder_time hT hX hint hQ hL

end Looptree

/-! ### Large jumps of the Lévy process -/

/-- **Corollary 5.3.** Let `N ≥ 1` be an integer. There is a constant `C`, which depends only on `N`, such that for every
admissible triple and every `δ > 0`, for all `κ` larger than a threshold that depends only on the triple and on `δ`, and
for every `t ≥ 0`,
`P(sup_{s ≤ t} |X'_s| > 2 N / κ) + P(at least N jumps larger than 1 / κ before t) ≤ C t^N κ^{N (η + δ)}`,
where `X'` is `X` without its jumps larger than `1 / κ`, and `η` is the upper index of `ψ`.

The jumps are deleted without compensation, as in the paper; this lowers the drift. The threshold depends neither on
`t` nor on the process with the given triple. The assumption that the triple is admissible gives `η ≥ 1`, which is used
to bound the drift term. The assumption on the characteristic function is not needed. -/
theorem levy_small_jumps_maximal_inequality {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : LevyTriple, T.Admissible → ∀ δ : ℝ, 0 < δ → ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → DLoc},
        IsLevyProcess T X P → ∀ κ : ℝ, κ₀ ≤ κ → ∀ t : ℝ≥0,
          P {ω | ∃ s ≤ t, 2 * N * κ⁻¹ < |removeJumps κ⁻¹ (X ω) s|} +
              P {ω | (N : ℕ∞) ≤ (bigJumpTimes κ⁻¹ (X ω) t).encard} ≤
            ENNReal.ofReal (C * (t : ℝ) ^ N * κ ^ (N * (upperIndex T.psi + δ))) := by
  exact exists_truncated_maximal_const hN

end LevyMaps
