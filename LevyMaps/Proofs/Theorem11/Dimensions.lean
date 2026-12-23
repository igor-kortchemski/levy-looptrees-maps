module

public import LevyMaps.Proofs.Levy.BridgeOscillation
public import LevyMaps.Proofs.Levy.DyadicScales
public import LevyMaps.Proofs.Levy.KeyEstimate
public import LevyMaps.Proofs.Levy.Occupation
public import LevyMaps.Proofs.Theorem11.BallEstimate
public import LevyMaps.Proofs.Theorem11.Density
public import LevyMaps.Proofs.Theorem11.Excursion
public import LevyMaps.Proofs.Theorem11.LocalPaths
public import LevyMaps.Proofs.Theorem11.Reduction

/-!
# Proof of Theorem 1.1
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory Filter BlumenthalGetoor BGW.Skorokhod BGW.Looptrees
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

/-- The paths whose records have width at least `2⁻ⁿ` once above the level `2^{-n(1-δ/2)}`, and
that go below `-2 · 2^{-n(1-δ/2)}` before time `1 / ψ(2^{n(1-δ)})`, for all large `n`. -/
def localGoodSet (T : LevyTriple) (δ : ℝ) (K : ℝ≥0) : Set DLoc :=
  {g | (∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (-(n * (1 - δ / 2))) < runSup g K ∧
      ∀ s ≤ K, (2 : ℝ) ^ (-(n * (1 - δ / 2))) < runSup g s →
        (2 : ℝ) ^ (-(n : ℝ)) ≤ recordWidth g s) ∧
    ∀ᶠ n : ℕ in atTop, ∃ s : ℝ≥0, (s : ℝ) ≤ (T.psi ((2 : ℝ) ^ (n * (1 - δ))))⁻¹ ∧
      DLoc.eval s g < -(2 * (2 : ℝ) ^ (-(n * (1 - δ / 2))))}

/-- Almost every path of the Lévy process is a good path. -/
theorem ae_mem_localGoodSet (hT : T.Admissible) (hX : IsLevyProcess T X P) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) {K : ℝ≥0} (hK : 0 < K) : ∀ᵐ g ∂P.map X, g ∈ localGoodSet T δ K := by
  have : IsProbabilityMeasure (P.map X) := inferInstance
  have hY := hX.id_map
  obtain ⟨C₀, x₁, -, hx₁, hocc⟩ := exists_lintegral_volume_runSup_le hT hY
  obtain ⟨C, x₀, -, hx₀, hkey⟩ := exists_measure_recordWidth_le hT hY hx₁ hocc
  filter_upwards [ae_eventually_le_recordWidth (ae_runSup_pos hT hY) hx₀ hkey hδ hδ1 hK,
    ae_eventually_exists_lt hT (fun _ _ hl hψ hx v => measure_forall_ge_le hT hY hl hψ hx v)
      hδ hδ1] with g h₁ h₂
  exact ⟨h₁, h₂⟩

private lemma exists_inv_lt {a : ℝ} (ha : 0 < a) : ∃ j : ℕ, ((j : ℝ) + 2)⁻¹ < a := by
  obtain ⟨j, hj⟩ := exists_nat_gt a⁻¹
  exact ⟨j, inv_lt_of_inv_lt₀ ha (by linarith)⟩

private lemma tendsto_psi_two_rpow (hT : T.Admissible) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * b)) atTop atTop ∧
      Tendsto (fun n : ℕ => T.psi ((2 : ℝ) ^ (n * b))) atTop atTop := by
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * b)) atTop atTop := by
    have h := tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hb)
    refine h.congr fun n => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  refine ⟨h2, Tendsto.comp (g := T.psi) ?_ h2⟩
  refine ((tendsto_psi_div_atTop hT).atTop_mul_atTop₀ tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact div_mul_cancel₀ _ hl.ne'

/-- Almost surely, for almost every point `u` of the looptree and all `δ`, the right ball of radius
`2⁻ⁿ` around `u` has volume at most `1 / ψ(2^{n(1-δ)})` for all large `n`. -/
theorem IsBridgeLaw.ae_volume_rightBall_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0)
    (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop,
      volume (rightBall (looptreePseudometric 1 (vervaatD f)) n u) ≤
        ENNReal.ofReal (T.psi ((2 : ℝ) ^ (n * (1 - δ))))⁻¹ := by
  have hloc : ∀ᵐ f : D 1 ℝ ∂Q, ∀ k j : ℕ, ∀ᵐ v : I,
      ((((j : ℝ≥0) + 2)⁻¹ : ℝ≥0) : ℝ) < v → (v : ℝ) + (((j : ℝ≥0) + 2)⁻¹ : ℝ≥0) < 1 →
      (∃ Y ∈ localGoodSet T ((k : ℝ) + 2)⁻¹ ((j : ℝ≥0) + 2)⁻¹,
        ∀ r ≤ ((j : ℝ≥0) + 2)⁻¹, ∀ q : I, (q : ℝ) = v - r →
          DLoc.eval r Y = f v - Function.leftLim f q) ∧
      ∃ Y ∈ localGoodSet T ((k : ℝ) + 2)⁻¹ ((j : ℝ≥0) + 2)⁻¹,
        ∀ r ≤ ((j : ℝ≥0) + 2)⁻¹, ∀ q : I, (q : ℝ) = v + r → DLoc.eval r Y = f q - f v := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun j => ?_
    have hK : (0 : ℝ≥0) < ((j : ℝ≥0) + 2)⁻¹ := by positivity
    exact hQ.ae_ae_exists_local hT hX hint hpos (ae_mem_localGoodSet hT hX (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith [k.cast_nonneg (α := ℝ)])) hK) hK
  obtain ⟨L, _, hψpos, hmono⟩ := exists_psi_pos_strictMonoOn hT
  filter_upwards [hloc, hQ.ae_isLoopExcursion hT hX hint hpos (ae_runSup_pos hT hX),
    hQ.ae_zero hX, hQ.terminal] with f hf hexc h0 h1 δ hδ hδ1
  set m := vervaatTime f
  have hne (a : I) : ∀ᵐ v : I, v ≠ a := by simp [ae_iff]
  have hv : ∀ᵐ v : I, _ := (ae_all_iff.2 fun k => ae_all_iff.2 (hf k)).and
    ((ae_leftLim_eq f).and ((hne 0).and ((hne 1).and (hne m))))
  filter_upwards [ae_forall_rotate hv m] with u hu
  obtain ⟨v, huv⟩ : ∃ v : I, (v : ℝ) = m + u ∨ (v : ℝ) = m + u - 1 := by
    rcases le_total ((m : ℝ) + u) 1 with h | h
    · exact ⟨⟨m + u, add_nonneg m.2.1 u.2.1, h⟩, .inl rfl⟩
    · exact ⟨⟨m + u - 1, by linarith, by linarith [m.2.2, u.2.2]⟩, .inr rfl⟩
  obtain ⟨hgood, hcont, hv0, hv1, hvm⟩ := hu v huv
  have hv0' : (0 : ℝ) < v := unitInterval.pos_iff_ne_zero.2 hv0
  have hv1' : (v : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hv1
  have hvm' : 0 < |(v : ℝ) - m| := abs_pos.2 (sub_ne_zero.2 fun h => hvm (Subtype.ext h))
  obtain ⟨j, hj⟩ := exists_inv_lt (lt_min hv0' (lt_min (sub_pos.2 hv1') hvm'))
  obtain ⟨k, hk⟩ := exists_inv_lt hδ
  have hKj : ((((j : ℝ≥0) + 2)⁻¹ : ℝ≥0) : ℝ) = ((j : ℝ) + 2)⁻¹ := by push_cast; rfl
  rw [← hKj, lt_min_iff, lt_min_iff] at hj
  have hK : (0 : ℝ≥0) < ((j : ℝ≥0) + 2)⁻¹ := by positivity
  obtain ⟨⟨Y, hYA, hY⟩, Y', hYA', hY'⟩ := hgood k j hj.1 (by linarith [hj.2.1])
  generalize ((j : ℝ≥0) + 2)⁻¹ = K at hj hK hYA hY hYA' hY'
  have hb : 0 < 1 - ((k : ℝ) + 2)⁻¹ := by linarith
  have hk0 : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
  generalize ((k : ℝ) + 2)⁻¹ = ε at hk hb hk0 hYA hYA'
  have hvK := (tendsto_inv_atTop_zero.comp (tendsto_psi_two_rpow hT hb).2).eventually
    (ge_mem_nhds (show (0 : ℝ) < K from hK))
  filter_upwards [hYA.1, hYA'.2, hvK,
    (tendsto_psi_two_rpow hT (sub_pos.2 hδ1)).1.eventually_ge_atTop L] with n hn hn' hnK hnL
  have hle : (2 : ℝ) ^ (n * (1 - δ)) ≤ (2 : ℝ) ^ (n * (1 - ε)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  refine (volume_rightBall_le_of_local hexc h0 h1 huv hcont hK hj.1 (by linarith [hj.2.1]) hj.2.2
    hY hY' (by positivity) ?_ hn.1 hn.2 hnK hn').trans (ENNReal.ofReal_le_ofReal ?_)
  · refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
    exact mul_le_of_le_one_right n.cast_nonneg (by linarith)
  · exact inv_anti₀ (hψpos _ hnL) (hmono.monotoneOn hnL (hnL.trans hle) hle)

/-- **Theorem 1.1.** -/
theorem looptree_dimensions_aux (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂Q,
      (dimH (univ : Set (Looptree (vervaatD f))) : EReal) = (lowerIndex T.psi : EReal) ∧
      lowerMinkowskiDim (univ : Set (Looptree (vervaatD f))) = (lowerIndex T.psi : EReal) ∧
      packingDim (univ : Set (Looptree (vervaatD f))) = (upperIndex T.psi : EReal) ∧
      upperMinkowskiDim (univ : Set (Looptree (vervaatD f))) = (upperIndex T.psi : EReal) := by
  have hpos : 0 < transitionDensity X P 1 0 :=
    transitionDensity_one_zero_pos hT hX hint fun t _ hl => laplace_eval hX t hl
  have hcov : ∀ᵐ f : D 1 ℝ ∂Q, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      (m : ℝ) + 2 ≤ (2 : ℝ) ^ (n * ((k : ℝ) + 2)⁻¹) * T.psi ((2 : ℝ) ^ n) ∧
        OscCover f ((2 : ℝ)⁻¹ ^ n) m :=
    ae_all_iff.2 fun k => hQ.ae_eventually_oscCover hT hX hint hpos (by positivity)
  obtain ⟨L, _, hψpos, _⟩ := exists_psi_pos_strictMonoOn hT
  filter_upwards [hcov, hQ.ae_isLoopExcursion hT hX hint hpos (ae_runSup_pos hT hX),
    hQ.ae_zero hX, hQ.terminal, hQ.ae_volume_rightBall_le hT hX hint hpos] with f hf hexc h0 h1 hball
  refine looptree_dimensions_of_estimates hT hexc h0 h1 (fun δ hδ => ?_) hball
  obtain ⟨k, hk⟩ := exists_inv_lt hδ
  filter_upwards [hf k, (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop L] with n hn hnL
  obtain ⟨m, hm, hosc⟩ := hn
  refine ⟨m, hm.trans (mul_le_mul_of_nonneg_right ?_ (hψpos _ hnL).le), hosc⟩
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)

end LevyMaps
