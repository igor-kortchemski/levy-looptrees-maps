module

public import LevyMaps.Proofs.Dimension.General
public import LevyMaps.Proofs.Dimension.LowerBounds
public import LevyMaps.Proofs.Dimension.UpperBounds
public import LevyMaps.Proofs.Levy.Oscillation
public import LevyMaps.Proofs.Looptree.Covering
public import LevyMaps.Proofs.Theorem11.Indices

/-! # Theorem 1.1 for one path, from a covering and a ball estimate -/

@[expose] public section

namespace LevyMaps

open Set Filter MeasureTheory BlumenthalGetoor BGW.Skorokhod BGW.Looptrees
open scoped NNReal ENNReal unitInterval

theorem coveringNumber_le_of_oscCover {T : LevyTriple} {f : D 1 ℝ}
    (hf : IsLoopExcursion (vervaatD f)) (h0 : f 0 = 0) (h1 : f 1 = 0) {δ : ℝ}
    (hcov : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      (m : ℝ) + 2 ≤ (2 : ℝ) ^ (n * δ) * T.psi ((2 : ℝ) ^ n) ∧ OscCover f ((2 : ℝ)⁻¹ ^ n) m) :
    ∀ᶠ n : ℕ in atTop,
      (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) (univ : Set (Looptree (vervaatD f))) : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (n * δ) * T.psi ((2 : ℝ) ^ n)) := by
  filter_upwards [hcov] with n hn
  obtain ⟨m, hm, τ, hτ, hτ0, hτm, hosc⟩ := hn
  have h := coveringNumber_looptree_vervaatD_le (r := (2 : ℝ≥0)⁻¹ ^ n) hf h0 h1 hτ hτ0 hτm
    (by simpa using hosc)
  calc (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) (univ : Set (Looptree (vervaatD f))) : ℝ≥0∞)
      ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast h
    _ = ENNReal.ofReal ((m : ℝ) + 2) := by
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal hm

/-- The four dimensions of the looptree coded by the Vervaat transform of `f`, from a covering
estimate for `f` and an estimate of the balls to the right of almost every point. -/
theorem looptree_dimensions_of_estimates {T : LevyTriple} (hT : T.Admissible) {f : D 1 ℝ}
    (hf : IsLoopExcursion (vervaatD f)) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hcov : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      (m : ℝ) + 2 ≤ (2 : ℝ) ^ (n * δ) * T.psi ((2 : ℝ) ^ n) ∧ OscCover f ((2 : ℝ)⁻¹ ^ n) m)
    (hball : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop,
      volume (rightBall (looptreePseudometric 1 (vervaatD f)) n u) ≤
        ENNReal.ofReal (T.psi ((2 : ℝ) ^ (n * (1 - δ))))⁻¹) :
    (dimH (univ : Set (Looptree (vervaatD f))) : EReal) = (lowerIndex T.psi : EReal) ∧
      lowerMinkowskiDim (univ : Set (Looptree (vervaatD f))) = (lowerIndex T.psi : EReal) ∧
      packingDim (univ : Set (Looptree (vervaatD f))) = (upperIndex T.psi : EReal) ∧
      upperMinkowskiDim (univ : Set (Looptree (vervaatD f))) = (upperIndex T.psi : EReal) := by
  obtain ⟨L, _, hpos, hmono⟩ := exists_psi_pos_strictMonoOn hT
  have hpos' : ∀ᶠ l in atTop, 0 < T.psi l := (eventually_ge_atTop L).mono hpos
  have hupper : (upperExponents T.psi).Nonempty :=
    ⟨3, _root_.LevyMaps.BlumenthalGetoorBounds.mem_upperExponents_of_quadratic_limit
      (LaplaceAsymptotics.tendsto_tripletExponent_div_sq (hT.ae_pos.mono fun _ h => h.le)
        hT.integrable_min T.d T.β) (by norm_num)⟩
  have hlower : BddAbove (lowerExponents T.psi) :=
    _root_.LevyMaps.BlumenthalGetoorBounds.lowerExponents_bddAbove hupper
  obtain ⟨hl, hu⟩ := index_le_dim_of_volume_rightBall_le _ hmono.monotoneOn hpos' hball
  obtain ⟨hl', hu'⟩ := minkowskiDim_le_of_coveringNumber_le
    (univ : Set (Looptree (vervaatD f))) hmono.monotoneOn hpos' hupper hlower
    fun δ hδ => coveringNumber_le_of_oscCover hf h0 h1 (hcov δ hδ)
  have : Nonempty (Looptree (vervaatD f)) := ⟨CodedMetricMeasure.project _ 0⟩
  have hd := dimH_le_lowerMinkowskiDim (E := Looptree (vervaatD f))
  have hp := packingDim_le_upperMinkowskiDim (univ : Set (Looptree (vervaatD f)))
  exact ⟨le_antisymm (hd.trans hl') hl, le_antisymm hl' (hl.trans hd),
    le_antisymm (hp.trans hu') hu, le_antisymm hu' (hu.trans hp)⟩

end LevyMaps
