module

public import LevyMaps.Proofs.Levy.UniformCover
public import LevyMaps.Proofs.Theorem62.BridgeLaw

/-!
# Oscillation covers at all dyadic scales

Uniform covers for bridges with any endpoint, and almost sure covers at all dyadic scales for the
process, its bridges and its excursion.
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory Filter BGW.Skorokhod
open scoped NNReal Topology

private lemma oscCover_mono_nat {b : ℝ} {g : D b ℝ} {r : ℝ} {m n : ℕ}
    (hmn : m ≤ n) (h : OscCover g r m) : OscCover g r n := by
  obtain ⟨τ, hτ, hτ0, hτm, hosc⟩ := h
  let τ' : ℕ → ℝ := fun i => if i ≤ m then τ i else b
  have h0 : τ' 0 = 0 := by simp [τ', hτ0]
  have hmono : Monotone τ' := by
    intro i j hij
    by_cases hj : j ≤ m
    · have hi : i ≤ m := hij.trans hj
      simp [τ', hi, hj, hτ hij]
    · simp only [τ', hj, ite_false]
      by_cases hi : i ≤ m
      · simp only [hi, ite_true]
        exact (hτ hi).trans_eq hτm
      · simp [hi]
  have hn : τ' n = b := by
    by_cases hnm : n ≤ m
    · have hen : n = m := le_antisymm hnm hmn
      subst n
      simp [τ', hτm]
    · simp [τ', hnm]
  refine ⟨τ', hmono, h0, hn, ?_⟩
  intro i hi s t hs ht
  by_cases him : i < m
  · have hi1 : i + 1 ≤ m := by omega
    have hs' : (s : ℝ) ∈ Set.Ico (τ i) (τ (i + 1)) := by
      simpa only [τ', him.le, ite_true, hi1, ite_true] using hs
    have ht' : (t : ℝ) ∈ Set.Ico (τ i) (τ (i + 1)) := by
      simpa only [τ', him.le, ite_true, hi1, ite_true] using ht
    exact hosc i him s t hs' ht'
  · have him' : m ≤ i := le_of_not_gt him
    have htle : τ' (i + 1) = b := by
      have := le_trans him' (Nat.le_succ i)
      simp [τ', show ¬ i + 1 ≤ m by omega]
    have hile : τ' i = b := by
      by_cases hie : i = m
      · subst i; simp [τ', hτm]
      · have : ¬ i ≤ m := by omega
        simp [τ', this]
    rw [hile, htle] at hs
    exact (not_lt_of_ge hs.1 hs.2).elim

private lemma tendstoUniformly_const_self {α β ι : Type*} [UniformSpace β] {f : α → β}
    (p : Filter ι) : TendstoUniformly (fun _ : ι => f) f p := by
  intro u hu
  exact Filter.Eventually.of_forall fun _ _ => refl_mem_uniformity hu

private lemma ae_exists_dyadic_oscCover_of_uniform_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → D 1 ℝ} {K : ℝ}
    (hK : ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ m : ℕ, 0 < m →
      P {ω | ¬ OscCover (Y ω) r (2 * m + 4)} ≤ ENNReal.ofReal (K / (m * r ^ 2))) :
    ∀ᵐ ω ∂P, ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
      OscCover (Y ω) ((2 : ℝ)⁻¹ ^ k) m := by
  rw [MeasureTheory.ae_iff]
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hεreal : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨A, _hApos, hA⟩ :=
    exists_forall_measure_not_dyadic_oscCover_le (fun _ : Unit => P) (fun _ : Unit => Y)
      (fun _ r hr hr1 m hm => hK r hr hr1 m hm) hεreal
  have hsubset :
      {ω | ¬ ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
          OscCover (Y ω) ((2 : ℝ)⁻¹ ^ k) m} ⊆
        {ω | ¬ ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
          OscCover (Y ω) ((2 : ℝ)⁻¹ ^ k) m} := by
    intro ω hω hpred
    exact hω ⟨A, hpred⟩
  calc
    P {ω | ¬ ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
        OscCover (Y ω) ((2 : ℝ)⁻¹ ^ k) m}
        ≤ P {ω | ¬ ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
          OscCover (Y ω) ((2 : ℝ)⁻¹ ^ k) m} := measure_mono hsubset
    _ ≤ ENNReal.ofReal (ε : ℝ) := hA ()
    _ = 0 + (ε : ENNReal) := by simp

section Uniform

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
  {X' : Ω' → DLoc}

/-- Uniform covers for the bridges to `x`. -/
theorem exists_forall_measure_not_oscCover_bridgeTo_le (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop) (x : ℝ)
    {Q : ℕ → Measure (D 1 ℝ)} (hQ : ∀ n, IsBridgeLawTo (X n) (P n) x (Q n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ 1 → ∀ m : ℕ, 0 < m →
      Q n {f | ¬ OscCover f r (2 * m + 4)} ≤ ENNReal.ofReal (K / (m * r ^ 2)) := by
  classical
  obtain ⟨C, _, hC⟩ :=
    exists_forall_norm_charExponent_le hT hX hint hT' hX' hint' hconv
  have hpos : ∀ n : ℕ, 0 < transitionDensity (X n) (P n) 1 x := fun n =>
    transitionDensity_one_pos (hT n) (hX n) (hint n) x
  have hpos' : 0 < transitionDensity X' P' 1 x :=
    transitionDensity_one_pos hT' hX' hint' x
  obtain ⟨M, _, hM⟩ :=
    exists_forall_transitionDensity_half_le hX hint hX' hint' hconv x hpos hpos'
  obtain ⟨K, hKpos, hK⟩ := exists_measure_not_oscCover_bridge_le C M
  refine ⟨K, hKpos, ?_⟩
  intro n r hr hr1 m hm
  have hbridge :=
    @hK (Ω n) _ (P n) _ (T n) (X n) (hT n) (hX n) (hint n) (hC n) x (hpos n) (hM n)
      (Q n) (hQ n).isProbabilityMeasure (hQ n).prefix_law r hr hr1 m hm
  calc
    Q n {f | ¬ OscCover f r (2 * m + 4)}
        ≤ Q n {f | ¬ OscCover f r (2 * m + 3)} :=
          measure_mono (fun f hf hcov => hf (oscCover_mono_nat (by omega) hcov))
    _ ≤ ENNReal.ofReal (K / (m * r ^ 2)) := hbridge

end Uniform

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

/-- Almost surely, for some `A` and every `k`, `[0,1)` is a union of at most `A 8^k` intervals on which
the oscillation of the process is at most `2 · 2^{-k}`. -/
theorem IsLevyProcess.ae_exists_dyadic_oscCover (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) :
    ∀ᵐ ω ∂P, ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
      OscCover (DLoc.restrict 1 (X ω)) ((2 : ℝ)⁻¹ ^ k) m := by
  obtain ⟨K, _, hK⟩ :=
    exists_forall_measure_not_oscCover_process_le
      (Ω := fun _ : ℕ => Ω) (P := fun _ : ℕ => P)
      (T := fun _ : ℕ => T) (X := fun _ : ℕ => X)
      (Ω' := Ω) (P' := P) (T' := T) (X' := X)
      (fun _ => hT) (fun _ => hX) (fun _ => hint) hT hX hint
      (fun _ _ => tendstoUniformly_const_self atTop)
  exact ae_exists_dyadic_oscCover_of_uniform_le (K := K) (Y := fun ω => DLoc.restrict 1 (X ω))
    (fun r hr hr1 m hm => hK 0 r hr hr1 m hm)

/-- The same for the bridge to `x`. -/
theorem IsBridgeLawTo.ae_exists_dyadic_oscCover (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {x : ℝ} (hQ : IsBridgeLawTo X P x Q) :
    ∀ᵐ f ∂Q, ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧ OscCover f ((2 : ℝ)⁻¹ ^ k) m := by
  obtain ⟨K, _, hK⟩ :=
    exists_forall_measure_not_oscCover_bridgeTo_le
      (Ω := fun _ : ℕ => Ω) (P := fun _ : ℕ => P)
      (T := fun _ : ℕ => T) (X := fun _ : ℕ => X)
      (Ω' := Ω) (P' := P) (T' := T) (X' := X)
      (fun _ => hT) (fun _ => hX) (fun _ => hint) hT hX hint
      (fun _ _ => tendstoUniformly_const_self atTop) x
      (Q := fun _ : ℕ => Q) (hQ := fun _ => hQ)
  exact ae_exists_dyadic_oscCover_of_uniform_le (K := K) (Y := fun f : D 1 ℝ => f)
    (fun r hr hr1 m hm => hK 0 r hr hr1 m hm)

/-- The same for the excursion. -/
theorem IsBridgeLaw.ae_exists_dyadic_oscCover_vervaatD (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂Q, ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
      OscCover (vervaatD f) ((2 : ℝ)⁻¹ ^ k) m := by
  obtain ⟨K, _, hK⟩ :=
    exists_forall_measure_not_oscCover_excursion_le
      (Ω := fun _ : ℕ => Ω) (P := fun _ : ℕ => P)
      (T := fun _ : ℕ => T) (X := fun _ : ℕ => X)
      (Ω' := Ω) (P' := P) (T' := T) (X' := X)
      (fun _ => hT) (fun _ => hX) (fun _ => hint) hT hX hint
      (fun _ _ => tendstoUniformly_const_self atTop)
      (Q := fun _ : ℕ => Q) (hQ := fun _ => hQ)
  exact ae_exists_dyadic_oscCover_of_uniform_le (K := K) (Y := fun f => vervaatD f)
    (fun r hr hr1 m hm => hK 0 r hr hr1 m hm)

end LevyMaps
