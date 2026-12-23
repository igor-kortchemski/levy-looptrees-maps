module

public import LevyMaps.Proofs.Levy.BridgePieceHolder
public import LevyMaps.Proofs.Looptree.PieceDistance
public import LevyMaps.Proofs.Theorem12.LabelHolder
public import LevyMaps.Proofs.Theorem12.RegularExcursion
public import LevyMaps.Proofs.Levy.DyadicCover
public import LevyMaps.Proofs.Levy.CoverMeasurability
public import LevyMaps.Proofs.Theorem12.AnalyticMeasurable
public import LevyMaps.Proofs.Theorem11.Indices
public import BGW.Skorokhod.VervaatMeasurable

/-!
# The labels are Hölder in time
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BlumenthalGetoor
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
  {Q : ProbabilityMeasure (D 1 ℝ)}

private lemma pathLoopDist_continuousPartDist_nonneg (f : D 1 ℝ) (s t : I) :
    0 ≤ continuousPartDist f s t := by
  unfold continuousPartDist
  have hbdd : BddBelow (continuousPart f '' uIcc s t) := ⟨0, by
    rintro y ⟨q, _, rfl⟩
    exact measureReal_nonneg⟩
  have hs : sInf (continuousPart f '' uIcc s t) ≤ continuousPart f s :=
    csInf_le hbdd ⟨s, left_mem_uIcc, rfl⟩
  have ht : sInf (continuousPart f '' uIcc s t) ≤ continuousPart f t :=
    csInf_le hbdd ⟨t, right_mem_uIcc, rfl⟩
  linarith

private lemma pathLoopDist_third_le_one (f : D 1 ℝ) (s t : I) :
    pathLoopDist (1 / 3) f s t ≤ pathLoopDist 1 f s t := by
  unfold pathLoopDist
  have hc : 0 ≤ continuousPartDist f s t := pathLoopDist_continuousPartDist_nonneg f s t
  have hle : (1 / 3 : ℝ) * continuousPartDist f s t ≤ 1 * continuousPartDist f s t :=
    mul_le_mul_of_nonneg_right (by norm_num) hc
  linarith

private lemma pathLoopDist_nonneg_of_noNegJump {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ}
    (hf : NoNegJump f) (s t : I) : 0 ≤ pathLoopDist a f s t := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := f) (a := a) hf ha
  rw [← hd, ← CodedMetricMeasure.dist_project]
  exact dist_nonneg

/-- If a property holds almost surely for the Vervaat transform of the bridge, then it holds almost
surely for the path coordinate of any labelled law with first marginal the law of the Vervaat
transform. -/
private lemma ae_of_ae_vervaatD_map {μ : Measure (D 1 ℝ)} [IsProbabilityMeasure μ]
    {L : Measure (D 1 ℝ × C(I, ℝ))} {c : ℝ}
    (hL : IsLabelledLaw c (μ.map vervaatD) L)
    {prop : D 1 ℝ → Prop} (h : ∀ᵐ f ∂μ, prop (vervaatD f)) :
    ∀ᵐ p ∂L, prop p.1 := by
  let Bad : Set (D 1 ℝ) := {f | ¬ prop (vervaatD f)}
  let G : Set (D 1 ℝ) := (toMeasurable μ Bad)ᶜ
  have hGsub : ∀ f ∈ G, prop (vervaatD f) := by
    intro f hf
    by_contra hbad
    exact hf (subset_toMeasurable μ Bad hbad)
  have hGmeas : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hG0 : μ Gᶜ = 0 := by
    have hEq : Gᶜ = toMeasurable μ Bad := by simp [G]
    rw [hEq, measure_toMeasurable]
    exact ae_iff.mp h
  let R : Measure (D 1 ℝ) := μ.map vervaatD
  let S : Set (D 1 ℝ) := vervaatD '' G
  have hSana : AnalyticSet S := hGmeas.analyticSet_image measurable_vervaatD
  have hSnm : NullMeasurableSet S R := nullMeasurableSet_of_analyticSet hSana R
  have hR0 : R Sᶜ = 0 := by
    rw [Measure.map_apply₀ measurable_vervaatD.aemeasurable hSnm.compl]
    apply measure_mono_null ?_ hG0
    intro f hf hG
    exact hf (mem_image_of_mem vervaatD hG)
  obtain ⟨κ, hκ, hL_eq, -⟩ := hL
  have hfst : L.map Prod.fst = R := by
    rw [hL_eq]
    exact Measure.fst_compProd _ _
  have hL0 : L (Prod.fst ⁻¹' Sᶜ) = 0 := by
    have hSnmL : NullMeasurableSet Sᶜ (L.map Prod.fst) := by
      rw [hfst]
      exact hSnm.compl
    calc
      L (Prod.fst ⁻¹' Sᶜ) = (L.map Prod.fst) Sᶜ :=
        (Measure.map_apply₀ measurable_fst.aemeasurable hSnmL).symm
      _ = R Sᶜ := by rw [hfst]
      _ = 0 := hR0
  rw [ae_iff]
  have hsub : {p : D 1 ℝ × C(I, ℝ) | ¬ prop p.1} ⊆ Prod.fst ⁻¹' Sᶜ := by
    intro p hp hmem
    obtain ⟨f, hfG, hfeq⟩ := hmem
    exact hp (hfeq ▸ hGsub f hfG)
  exact measure_mono_null hsub hL0

/-- Almost surely the labels of the excursion are Hölder of every order `a < 1 / (2 η)`. -/
theorem IsLabelledLaw.ae_exists_holder_time (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) {L : Measure (D 1 ℝ × C(I, ℝ))}
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L) :
    ∀ᵐ p ∂L, ∀ a : ℝ, 0 < a → a * (2 * upperIndex T.psi) < 1 →
      ∃ C : ℝ, 0 < C ∧ ∀ s t : I, |p.2 s - p.2 t| ≤ C * |(s : ℝ) - t| ^ a := by
  classical
  have : IsProbabilityMeasure (Q : Measure (D 1 ℝ)) := hQ.isProbabilityMeasure
  let R : Measure (D 1 ℝ) := (Q : Measure (D 1 ℝ)).map vervaatD
  have hno_Q : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), NoNegJump (vervaatD f) :=
    hQ.ae_noNegJump_vervaatD hT hX hint
  have hdyad_Q : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ,
      (m : ℝ) ≤ A * 8 ^ k ∧ OscCover (vervaatD f) ((2 : ℝ)⁻¹ ^ k) m :=
    hQ.ae_exists_dyadic_oscCover_vervaatD hT hX hint
  have hno_R : ∀ᵐ e ∂R, NoNegJump e :=
    (ae_map_iff measurable_vervaatD.aemeasurable measurableSet_noNegJump).mpr hno_Q
  have hdyad_R : ∀ᵐ e ∂R, ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ,
      (m : ℝ) ≤ A * 8 ^ k ∧ OscCover e ((2 : ℝ)⁻¹ ^ k) m :=
    (ae_map_iff measurable_vervaatD.aemeasurable measurableSet_exists_dyadic_oscCover).mpr hdyad_Q
  have hholder : ∀ᵐ p ∂L, ∀ b : ℝ, 0 < b → b < 1 / 2 →
      ∃ K : ℝ, ∀ s t : I, |p.2 s - p.2 t| ≤ K * pathLoopDist (1 / 3) p.1 s t ^ b :=
    hL.ae_exists_holder (a := (1 / 3 : ℝ)) (by norm_num) hno_R hdyad_R
  have hpiece : ∀ᵐ p ∂L, ∀ a : ℝ, 0 < a → a * upperIndex T.psi < 1 →
      PieceHolder p.1 a :=
    ae_of_ae_vervaatD_map (prop := fun e : D 1 ℝ => ∀ a : ℝ, 0 < a →
      a * upperIndex T.psi < 1 → PieceHolder e a) hL
      (hQ.ae_pieceHolder_vervaatD hT hX hint)
  have hno_L : ∀ᵐ p ∂L, NoNegJump p.1 :=
    ae_of_ae_vervaatD_map (prop := fun e : D 1 ℝ => NoNegJump e) hL hno_Q
  filter_upwards [hholder, hpiece, hno_L] with p hholder hp_piece hp_no
  intro a ha0 haη
  have hindices := index_bounds_aux hT
  have hη1 : 1 ≤ upperIndex T.psi := hindices.1.trans hindices.2.1
  have hη_pos : 0 < upperIndex T.psi := by linarith
  have h2a_lt_inv : 2 * a < (upperIndex T.psi)⁻¹ := by
    have hlt : 2 * a < 1 / upperIndex T.psi := by
      rw [lt_div_iff₀ hη_pos]
      have hmul : 2 * a * upperIndex T.psi < 1 := by
        have h : a * (2 * upperIndex T.psi) = 2 * a * upperIndex T.psi := by ring
        rw [← h]
        exact haη
      exact hmul
    rwa [one_div] at hlt
  let q : ℝ := (2 * a + (upperIndex T.psi)⁻¹) / 2
  have hq_gt : 2 * a < q := by
    dsimp [q]
    rw [left_lt_add_div_two]
    exact h2a_lt_inv
  have hq_lt : q < (upperIndex T.psi)⁻¹ := by
    dsimp [q]
    rw [add_div_two_lt_right]
    exact h2a_lt_inv
  have hq_pos : 0 < q := (mul_pos zero_lt_two ha0).trans hq_gt
  have hqη : q * upperIndex T.psi < 1 := by
    have hlt : q < 1 / upperIndex T.psi := by
      rwa [one_div]
    exact (lt_div_iff₀ hη_pos).mp hlt
  let b : ℝ := a / q
  have hb_pos : 0 < b := div_pos ha0 hq_pos
  have hb_lt_half : b < 1 / 2 := by
    dsimp [b]
    rw [div_lt_iff₀ hq_pos]
    rw [show (1 / 2 : ℝ) * q = q / 2 by ring, lt_div_iff₀ zero_lt_two]
    simpa [mul_comm] using hq_gt
  obtain ⟨K, hK⟩ := hholder b hb_pos hb_lt_half
  obtain ⟨C, hCpos, hC⟩ :=
    PieceHolder.exists_pathLoopDist_le hp_no hq_pos (hp_piece q hq_pos hqη)
  let Kpos : ℝ := max K 1
  have hKpos_pos : 0 < Kpos := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  let Cf : ℝ := Kpos * C ^ b
  have hCf_pos : 0 < Cf := mul_pos hKpos_pos (Real.rpow_pos_of_pos hCpos b)
  refine ⟨Cf, hCf_pos, ?_⟩
  intro s t
  have hρ_nonneg : 0 ≤ pathLoopDist (1 / 3) p.1 s t :=
    pathLoopDist_nonneg_of_noNegJump (by norm_num : (0 : ℝ) ≤ 1 / 3) hp_no s t
  have hK_le : K ≤ Kpos := le_max_left K 1
  have hρ_pow_nonneg : 0 ≤ pathLoopDist (1 / 3) p.1 s t ^ b :=
    Real.rpow_nonneg hρ_nonneg b
  have h1 : |p.2 s - p.2 t| ≤ Kpos * pathLoopDist (1 / 3) p.1 s t ^ b :=
    (hK s t).trans (mul_le_mul_of_nonneg_right hK_le hρ_pow_nonneg)
  have hmono : pathLoopDist (1 / 3) p.1 s t ≤ pathLoopDist 1 p.1 s t :=
    pathLoopDist_third_le_one p.1 s t
  have hpow_le : pathLoopDist (1 / 3) p.1 s t ^ b ≤ pathLoopDist 1 p.1 s t ^ b :=
    Real.rpow_le_rpow hρ_nonneg hmono hb_pos.le
  have h2 : |p.2 s - p.2 t| ≤ Kpos * pathLoopDist 1 p.1 s t ^ b :=
    h1.trans (mul_le_mul_of_nonneg_left hpow_le hKpos_pos.le)
  have hρ1_nonneg : 0 ≤ pathLoopDist 1 p.1 s t :=
    pathLoopDist_nonneg_of_noNegJump (by norm_num : (0 : ℝ) ≤ 1) hp_no s t
  have hC_bound : pathLoopDist 1 p.1 s t ≤ C * |(t : ℝ) - s| ^ q := hC s t
  have hCpow : pathLoopDist 1 p.1 s t ^ b ≤ (C * |(t : ℝ) - s| ^ q) ^ b :=
    Real.rpow_le_rpow hρ1_nonneg hC_bound hb_pos.le
  have hC_nonneg : 0 ≤ C := hCpos.le
  have hpowq_nonneg : 0 ≤ |(t : ℝ) - s| ^ q := Real.rpow_nonneg (abs_nonneg _) q
  have hRHS : (C * |(t : ℝ) - s| ^ q) ^ b = C ^ b * |(t : ℝ) - s| ^ a := by
    rw [Real.mul_rpow hC_nonneg hpowq_nonneg]
    congr 1
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp [b]
    field_simp [hq_pos.ne']
  calc
    |p.2 s - p.2 t| ≤ Kpos * pathLoopDist 1 p.1 s t ^ b := h2
    _ ≤ Kpos * (C * |(t : ℝ) - s| ^ q) ^ b :=
        mul_le_mul_of_nonneg_left hCpow hKpos_pos.le
    _ = Kpos * (C ^ b * |(t : ℝ) - s| ^ a) := by rw [hRHS]
    _ = Cf * |(s : ℝ) - t| ^ a := by
        dsimp [Cf]
        rw [abs_sub_comm (s : ℝ) (t : ℝ)]
        ring

end LevyMaps
