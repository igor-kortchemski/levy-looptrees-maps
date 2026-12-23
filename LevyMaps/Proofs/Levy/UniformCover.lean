module

public import LevyMaps.Proofs.Levy.UniformBridge
public import LevyMaps.Proofs.Levy.UniformExponent
public import LevyMaps.Proofs.Levy.VervaatCover
public import LevyMaps.Proofs.Theorem11.Bridge
public import LevyMaps.Proofs.Theorem11.Density

/-!
# Uniform oscillation covers for a converging sequence of Lévy processes

The bounds for the processes on `[0,1]` and for the excursions, and the passage from one scale to all
dyadic scales.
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

private lemma eight_pow_mul_half_pow_cube (k : ℕ) :
    (8 : ℝ) ^ k * (((2 : ℝ)⁻¹) ^ k) ^ 3 = 1 := by
  have hr3 : (((2 : ℝ)⁻¹) ^ k) ^ 3 = ((8 : ℝ)⁻¹) ^ k := by
    rw [← pow_mul, mul_comm k 3, pow_mul]
    norm_num
  rw [hr3, ← mul_pow]
  norm_num

/-- If the paths `Y i` have covers by `2 m + 4` intervals of oscillation at most `2 r` outside events of
probability at most `K / (m r²)`, then outside an event of probability at most `ε`, uniform in `i`, they
have for every `k` a cover by at most `A 8^k` intervals of oscillation at most `2 · 2^{-k}`. -/
theorem exists_forall_measure_not_dyadic_oscCover_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) (Y : ∀ i, Ω i → D 1 ℝ) {K : ℝ}
    (hK : ∀ (i : ι) (r : ℝ), 0 < r → r ≤ 1 → ∀ m : ℕ, 0 < m →
      μ i {ω | ¬ OscCover (Y i ω) r (2 * m + 4)} ≤ ENNReal.ofReal (K / (m * r ^ 2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ i : ι,
      μ i {ω | ¬ ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧ OscCover (Y i ω) ((2 : ℝ)⁻¹ ^ k) m} ≤
        ENNReal.ofReal ε := by
  classical
  let B : ℝ := max 1 (2 * max K 0 / ε)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  let A : ℝ := 2 * B + 6
  have hApos : 0 < A := by positivity
  refine ⟨A, hApos, ?_⟩
  intro i
  let mk : ℕ → ℕ := fun k => ⌈B * 8 ^ k⌉₊
  have hmk_pos : ∀ k, 0 < mk k := fun k =>
    Nat.ceil_pos.mpr (by positivity)
  let S : ℕ → Set (Ω i) := fun k =>
    {ω | ¬ OscCover (Y i ω) ((2 : ℝ)⁻¹ ^ k) (2 * mk k + 4)}
  have hsubset :
      {ω | ¬ ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
        OscCover (Y i ω) ((2 : ℝ)⁻¹ ^ k) m} ⊆ ⋃ k, S k := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    push Not at hω
    obtain ⟨k, hk⟩ := hω
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    intro hcov
    apply hk (2 * mk k + 4)
    have hceil : (mk k : ℝ) < B * 8 ^ k + 1 :=
      Nat.ceil_lt_add_one (by positivity : 0 ≤ B * 8 ^ k)
    have h8ge : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
    dsimp [A]
    push_cast
    nlinarith [hceil, h8ge]
    exact hcov
  have hMnonneg : 0 ≤ max K 0 := le_max_right K 0
  have hr0 : ∀ k : ℕ, 0 < ((2 : ℝ)⁻¹) ^ k := fun _ => by positivity
  have hr1 : ∀ k : ℕ, ((2 : ℝ)⁻¹) ^ k ≤ 1 := fun _ =>
    pow_le_one₀ (by norm_num) (by norm_num)
  have hterm : ∀ k : ℕ, μ i (S k) ≤
      ENNReal.ofReal (max K 0 * ((2 : ℝ)⁻¹) ^ k / B) := by
    intro k
    have hbase := hK i _ (hr0 k) (hr1 k) (mk k) (hmk_pos k)
    refine hbase.trans ?_
    apply ENNReal.ofReal_le_ofReal
    let r : ℝ := ((2 : ℝ)⁻¹) ^ k
    have hden_pos : 0 < (mk k : ℝ) * r ^ 2 :=
      mul_pos (by exact_mod_cast hmk_pos k) (pow_pos (hr0 k) 2)
    have hrhs_nonneg : 0 ≤ max K 0 * r / B :=
      div_nonneg (mul_nonneg hMnonneg (hr0 k).le) hBpos.le
    by_cases hKnonneg : 0 ≤ K
    · have hmaxeq : max K 0 = K := max_eq_left hKnonneg
      rw [hmaxeq]
      have hceil_ge : B * 8 ^ k ≤ (mk k : ℝ) := Nat.le_ceil _
      have hden_ge : B ≤ (mk k : ℝ) * r ^ 3 := by
        calc
          B = B * ((8 : ℝ) ^ k * r ^ 3) := by
              rw [show (8 : ℝ) ^ k * r ^ 3 = 1 from eight_pow_mul_half_pow_cube k,
                mul_one]
          _ = (B * 8 ^ k) * r ^ 3 := by ring
          _ ≤ (mk k : ℝ) * r ^ 3 :=
              mul_le_mul_of_nonneg_right hceil_ge (pow_nonneg (hr0 k).le 3)
      have hrec : ((mk k : ℝ) * r ^ 2)⁻¹ ≤ r / B := by
        rw [inv_eq_one_div, div_le_div_iff₀ hden_pos hBpos]
        have hmul : r * ((mk k : ℝ) * r ^ 2) = (mk k : ℝ) * r ^ 3 := by ring
        rw [one_mul, hmul]
        exact hden_ge
      calc
        K / ((mk k : ℝ) * r ^ 2) = K * ((mk k : ℝ) * r ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]
        _ ≤ K * (r / B) := mul_le_mul_of_nonneg_left hrec hKnonneg
        _ = K * r / B := by ring
    · have hKneg : K < 0 := lt_of_not_ge hKnonneg
      have hleft_nonpos : K / ((mk k : ℝ) * r ^ 2) ≤ 0 :=
        (div_neg_of_neg_of_pos hKneg hden_pos).le
      exact hleft_nonpos.trans hrhs_nonneg
  have hsumm : Summable (fun k : ℕ => max K 0 * ((2 : ℝ)⁻¹) ^ k / B) := by
    have hgeom : Summable (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hmul := hgeom.mul_left (max K 0 / B)
    convert hmul using 1
    ext k
    ring
  have htsum :
      (∑' k : ℕ, ENNReal.ofReal (max K 0 * ((2 : ℝ)⁻¹) ^ k / B)) =
        ENNReal.ofReal (2 * max K 0 / B) := by
    have hf_nonneg : ∀ k : ℕ, 0 ≤ max K 0 * ((2 : ℝ)⁻¹) ^ k / B := fun k =>
      div_nonneg (mul_nonneg hMnonneg (pow_nonneg (by norm_num) k)) hBpos.le
    rw [← ENNReal.ofReal_tsum_of_nonneg hf_nonneg hsumm]
    congr 1
    have hfun : (fun k : ℕ => max K 0 * ((2 : ℝ)⁻¹) ^ k / B) =
        fun k : ℕ => (max K 0 / B) * ((2 : ℝ)⁻¹) ^ k := by
      ext k
      ring
    rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    have hgeomval : (1 - (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
    rw [hgeomval]
    ring
  have hB_ge : 2 * max K 0 / ε ≤ B := le_max_right _ _
  have hBε : 2 * max K 0 ≤ ε * B := by
    have htmp := mul_le_mul_of_nonneg_right hB_ge hε.le
    have htmp' : 2 * max K 0 ≤ B * ε := by
      rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at htmp
    simpa only [mul_comm] using htmp' 
  have hsmall : 2 * max K 0 / B ≤ ε := by
    rw [div_le_iff₀ hBpos]
    linarith [hBε]
  calc
    μ i {ω | ¬ ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
        OscCover (Y i ω) ((2 : ℝ)⁻¹ ^ k) m}
        ≤ μ i (⋃ k, S k) := measure_mono hsubset
    _ ≤ ∑' k : ℕ, μ i (S k) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (max K 0 * ((2 : ℝ)⁻¹) ^ k / B) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (2 * max K 0 / B) := htsum
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hsmall

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
  {X' : Ω' → DLoc}

/-- Uniform covers for the processes on `[0,1]`. -/
theorem exists_forall_measure_not_oscCover_process_le (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ 1 → ∀ m : ℕ, 0 < m →
      P n {ω | ¬ OscCover (DLoc.restrict 1 (X n ω)) r (2 * m + 4)} ≤
        ENNReal.ofReal (K / (m * r ^ 2)) := by
  classical
  obtain ⟨C, hCpos, hC⟩ :=
    exists_forall_norm_charExponent_le hT hX hint hT' hX' hint' hconv
  obtain ⟨K, hKpos, hK⟩ := exists_measure_not_oscCover_le_of_charExponent_le C
  refine ⟨K, hKpos, ?_⟩
  intro n r hr hr1 m hm
  obtain ⟨B, _hBmeas, hBprob, hBcover⟩ :=
    hK (P n) (hT n) (hX n) (hC n) r hr hr1 (1 : ℝ≥0) (by norm_num) (by norm_num) m hm
  have hsub :
      {ω | ¬ OscCover (DLoc.restrict 1 (X n ω)) r (2 * m + 4)} ⊆
        {ω | DLoc.restrict 1 (X n ω) ∈ B} := by
    intro ω hω
    by_contra hnotB
    exact hω (oscCover_mono_nat (by omega : m ≤ 2 * m + 4) (hBcover _ hnotB))
  calc
    P n {ω | ¬ OscCover (DLoc.restrict 1 (X n ω)) r (2 * m + 4)}
        ≤ P n {ω | DLoc.restrict 1 (X n ω) ∈ B} := measure_mono hsub
    _ ≤ ENNReal.ofReal (K / (m * r ^ 2)) := hBprob

/-- Uniform covers for the excursions, written on the bridges. -/
theorem exists_forall_measure_not_oscCover_excursion_le (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    {Q : ℕ → Measure (D 1 ℝ)} (hQ : ∀ n, IsBridgeLaw (X n) (P n) (Q n)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ 1 → ∀ m : ℕ, 0 < m →
      Q n {f | ¬ OscCover (vervaatD f) r (2 * m + 4)} ≤ ENNReal.ofReal (K / (m * r ^ 2)) := by
  classical
  obtain ⟨C, hCpos, hC⟩ :=
    exists_forall_norm_charExponent_le hT hX hint hT' hX' hint' hconv
  have hpos : ∀ n : ℕ, 0 < transitionDensity (X n) (P n) 1 0 := fun n =>
    transitionDensity_one_zero_pos (hT n) (hX n) (hint n)
      (fun t _ hl => laplace_eval (hX n) t hl)
  have hpos' : 0 < transitionDensity X' P' 1 0 :=
    transitionDensity_one_zero_pos hT' hX' hint'
      (fun t _ hl => laplace_eval hX' t hl)
  obtain ⟨M, hMpos, hM⟩ :=
    exists_forall_transitionDensity_half_le hX hint hX' hint' hconv 0 hpos hpos'
  obtain ⟨K, hKpos, hK⟩ := exists_measure_not_oscCover_bridge_le C M
  refine ⟨K, hKpos, ?_⟩
  intro n r hr hr1 m hm
  have hLaw : ∀ (a : ℝ≥0) (ha : (a : ℝ) < 1), 0 < a →
      (Q n).map (restrict ha.le) =
        ((P n).withDensity fun ω => ENNReal.ofReal
          (transitionDensity (X n) (P n) (1 - a)
              (0 - DLoc.eval a (X n ω)) /
            transitionDensity (X n) (P n) 1 0)).map
          fun ω => DLoc.restrict a (X n ω) := by
    intro a ha hapos
    simpa only [zero_sub] using (hQ n).prefix_law a ha hapos
  have hbridge :=
    @hK (Ω n) _ (P n) _ (T n) (X n) (hT n) (hX n) (hint n) (hC n) 0 (hpos n) (hM n)
      (Q n) (hQ n).isProbabilityMeasure hLaw r hr hr1 m hm
  have hae0 : ∀ᵐ f : D 1 ℝ ∂Q n, f 0 = 0 := IsBridgeLaw.ae_zero (hX n) (hQ n)
  have hae1 : ∀ᵐ f : D 1 ℝ ∂Q n, f 1 = 0 := (hQ n).terminal
  have hnull0 : Q n {f : D 1 ℝ | f 0 ≠ 0} = 0 := by
    simpa only [ne_eq] using ae_iff.mp hae0
  have hnull1 : Q n {f : D 1 ℝ | f 1 ≠ 0} = 0 := by
    simpa only [ne_eq] using ae_iff.mp hae1
  let E : Set (D 1 ℝ) := {f | ¬ OscCover f r (2 * m + 3)}
  have hsub :
      {f : D 1 ℝ | ¬ OscCover (vervaatD f) r (2 * m + 4)} ⊆
        E ∪ {f | f 0 ≠ 0} ∪ {f | f 1 ≠ 0} := by
    intro f hf
    by_cases h0 : f 0 = 0
    · by_cases h1 : f 1 = 0
      · apply Or.inl
        apply Or.inl
        intro hcov
        have hvcov := OscCover.vervaatD h0 h1 hcov
        have hfour : 2 * m + 3 + 1 = 2 * m + 4 := by omega
        rw [hfour] at hvcov
        exact hf hvcov
      · exact Or.inr h1
    · exact Or.inl (Or.inr h0)
  have hnull :
      Q n (E ∪ {f : D 1 ℝ | f 0 ≠ 0} ∪ {f | f 1 ≠ 0}) ≤ Q n E := by
    calc
      Q n (E ∪ {f : D 1 ℝ | f 0 ≠ 0} ∪ {f | f 1 ≠ 0})
          ≤ Q n (E ∪ {f : D 1 ℝ | f 0 ≠ 0}) + Q n {f | f 1 ≠ 0} :=
            measure_union_le _ _
      _ ≤ (Q n E + Q n {f : D 1 ℝ | f 0 ≠ 0}) + Q n {f | f 1 ≠ 0} :=
            add_le_add (measure_union_le _ _) le_rfl
      _ = Q n E := by rw [hnull0, hnull1, add_zero, add_zero]
  calc
    Q n {f | ¬ OscCover (vervaatD f) r (2 * m + 4)}
        ≤ Q n (E ∪ {f : D 1 ℝ | f 0 ≠ 0} ∪ {f | f 1 ≠ 0}) :=
          measure_mono hsub
    _ ≤ Q n E := hnull
    _ ≤ ENNReal.ofReal (K / (m * r ^ 2)) := hbridge

end LevyMaps
