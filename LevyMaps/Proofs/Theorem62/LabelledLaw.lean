module

public import LevyMaps.Statements.LabelledLooptree
public import LevyMaps.Proofs.Labels.Covariance
public import LevyMaps.Proofs.Labels.ContinuousExtension
public import LevyMaps.Proofs.Labels.GaussianSequence
public import LevyMaps.Proofs.Labels.Measurability
public import LevyMaps.Proofs.Labels.Uniqueness
public import LevyMaps.Proofs.Levy.DyadicCover
public import LevyMaps.Proofs.Levy.CoverMeasurability
public import LevyMaps.Proofs.Levy.NoNegJump
public import LevyMaps.Proofs.Looptree.PathCover
public import BGW.Skorokhod.VervaatMeasurable

/-!
# Existence and uniqueness of the Gaussian labels
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
open scoped NNReal unitInterval


private lemma sum_image_kernel {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (w : α → ℝ) (K : β → β → ℝ) :
    (∑ s ∈ S.image f, ∑ t ∈ S.image f,
      (∑ i ∈ S, if f i = s then w i else 0) *
      (∑ j ∈ S, if f j = t then w j else 0) * K s t) =
    ∑ i ∈ S, ∑ j ∈ S, w i * w j * K (f i) (f j) := by
  classical
  let T : Finset β := S.image f
  let w' : β → ℝ := fun s => ∑ i ∈ S, if f i = s then w i else 0
  have hsum_ite : ∀ g : β → ℝ, ∑ s ∈ T, w' s * g s = ∑ i ∈ S, w i * g (f i) := by
    intro g
    calc
      ∑ s ∈ T, w' s * g s
          = ∑ s ∈ T, ∑ i ∈ S, (if f i = s then w i else 0) * g s := by
              refine Finset.sum_congr rfl ?_
              intro s _
              simp only [w', Finset.sum_mul]
      _ = ∑ i ∈ S, ∑ s ∈ T, (if f i = s then w i else 0) * g s := Finset.sum_comm
      _ = ∑ i ∈ S, w i * g (f i) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              have hmem : f i ∈ T := Finset.mem_image_of_mem f hi
              rw [Finset.sum_eq_single (f i)]
              · simp
              · intro s _ hsf
                have hne : f i ≠ s := fun h => hsf h.symm
                simp [hne]
              · intro hnot
                exact (hnot hmem).elim
  change ∑ s ∈ T, ∑ t ∈ T, w' s * w' t * K s t = _
  calc
    ∑ s ∈ T, ∑ t ∈ T, w' s * w' t * K s t
        = ∑ s ∈ T, w' s * (∑ t ∈ T, w' t * K s t) := by
            refine Finset.sum_congr rfl ?_
            intro s _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro t _
            ring
    _ = ∑ s ∈ T, w' s * (∑ j ∈ S, w j * K s (f j)) := by
            refine Finset.sum_congr rfl ?_
            intro s _
            rw [hsum_ite (fun t => K s t)]
    _ = ∑ i ∈ S, w i * (∑ j ∈ S, w j * K (f i) (f j)) := by
            rw [hsum_ite (fun s => ∑ j ∈ S, w j * K s (f j))]
    _ = ∑ i ∈ S, ∑ j ∈ S, w i * w j * K (f i) (f j) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro j _
            ring

/-- The labels exist for every law on paths without negative jumps which have, for some `A` and every `k`,
a cover by at most `A 8^k` intervals of oscillation at most `2 · 2^{-k}`. -/
theorem exists_isLabelledLaw {a : ℝ} (ha : 0 ≤ a) {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ f ∂Q, NoNegJump f)
    (hcover : ∀ᵐ f ∂Q, ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
      OscCover f ((2 : ℝ)⁻¹ ^ k) m) :
    ∃ L : Measure (D 1 ℝ × C(I, ℝ)), IsLabelledLaw a Q L := by
  classical
  let u : ℕ → I := TopologicalSpace.denseSeq I
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq I
  let G : ℕ → ℕ → D 1 ℝ → ℝ := fun i j =>
    (exists_measurable_labelCovariance a (u i) (u j)).choose
  have hG_meas : ∀ i j, Measurable (G i j) := by
    intro i j
    exact (exists_measurable_labelCovariance a (u i) (u j)).choose_spec.1
  have hG_spec : ∀ i j f, NoNegJump f →
      labelCovariance a f (u i) (u j) = G i j f := by
    intro i j f hf
    exact (exists_measurable_labelCovariance a (u i) (u j)).choose_spec.2 f hf
  let c : D 1 ℝ → ℕ → ℕ → ℝ := fun f i j => if NoNegJump f then G i j f else 0
  have hc_meas : ∀ i j, Measurable fun f => c f i j := by
    intro i j
    dsimp [c]
    exact Measurable.ite measurableSet_noNegJump (hG_meas i j) measurable_const
  have hc_symm : ∀ f i j, c f i j = c f j i := by
    intro f i j
    by_cases hf : NoNegJump f
    · have hij : c f i j = G i j f := by simp [c, hf]
      have hji : c f j i = G j i f := by simp [c, hf]
      rw [hij, hji, ← hG_spec i j f hf, ← hG_spec j i f hf,
        labelCovariance_comm a f (u i) (u j)]
    · simp [c, hf]
  have hc_pos : ∀ (f : D 1 ℝ) (S : Finset ℕ) (w : ℕ → ℝ),
      0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * c f i j := by
    intro f S w
    by_cases hf : NoNegJump f
    · have hc_eq : ∀ i j, c f i j = labelCovariance a f (u i) (u j) := by
        intro i j
        simp only [c, hf, ↓reduceIte]
        exact (hG_spec i j f hf).symm
      have h := NoNegJump.sum_labelCovariance_nonneg hf ha (S.image u)
        (fun s => ∑ i ∈ S, if u i = s then w i else 0)
      rw [sum_image_kernel S u w (fun s t => labelCovariance a f s t)] at h
      simpa [hc_eq] using h
    · simp [c, hf]
  obtain ⟨κ₀, hκ₀_markov, hκ₀_spec⟩ :=
    exists_kernel_gaussianSequence c hc_meas hc_symm hc_pos
  obtain ⟨e, he_meas, he_spec⟩ := exists_measurable_continuousExtension u hu
  have : IsMarkovKernel κ₀ := hκ₀_markov
  let κ : Kernel (D 1 ℝ) C(I, ℝ) := κ₀.map e
  have hκ_markov : IsMarkovKernel κ := ProbabilityTheory.Kernel.IsMarkovKernel.map κ₀ he_meas
  refine ⟨Q ⊗ₘ κ, ?_⟩
  refine ⟨κ, hκ_markov, rfl, ?_⟩
  filter_upwards [hQ, hcover] with f hf hcovA
  rcases hcovA with ⟨A, hA⟩
  have hc_eq : ∀ i j, c f i j = labelCovariance a f (u i) (u j) := by
    intro i j
    simp only [c, hf, ↓reduceIte]
    exact (hG_spec i j f hf).symm
  let c_fun : I → I → ℝ := fun s t => labelCovariance a f s t
  let ρ : I → I → ℝ := pathLoopDist a f
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist hf ha
  have hρ_cont : Continuous (Function.uncurry ρ) := by
    have hρ_eq : Function.uncurry ρ = fun p : I × I => d.distance p.1 p.2 := by
      funext p
      exact (congrFun (congrFun hd p.1) p.2).symm
    rw [hρ_eq]
    exact d.continuous_distance
  have hρ_diag : ∀ s, ρ s s = 0 := by
    intro s
    simpa [ρ, hd] using d.self s
  have hρ_symm : ∀ s t, ρ s t = ρ t s := by
    intro s t
    simpa [ρ, hd] using d.comm s t
  have hρ_tri : ∀ s t r, ρ s r ≤ ρ s t + ρ t r := by
    intro s t r
    simpa [ρ, hd] using d.triangle s t r
  have hc_symm_fun : ∀ s t, c_fun s t = c_fun t s := by
    intro s t
    exact labelCovariance_comm a f s t
  have hc_pos_fun : ∀ (S : Finset I) (w : I → ℝ),
      0 ≤ ∑ s ∈ S, ∑ t ∈ S, w s * w t * c_fun s t := by
    intro S w
    exact NoNegJump.sum_labelCovariance_nonneg hf ha S w
  have hcover_fun : ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ (A + 1) * 8 ^ k ∧
      ∃ C : Fin m → Set I, (⋃ i, C i) = univ ∧
        ∀ i, ∀ s ∈ C i, ∀ t ∈ C i, ρ s t ≤ (4 * max 1 a) * (2 : ℝ)⁻¹ ^ k := by
    intro k
    obtain ⟨m, hmA, hosc⟩ := hA k
    obtain ⟨C, hCuniv, hCdiam⟩ := OscCover.exists_pathLoopDist_cover hf ha hosc
    refine ⟨m + 1, ?_, C, hCuniv, ?_⟩
    · have hpow : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8)
      calc
        ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        _ ≤ A * 8 ^ k + 8 ^ k := add_le_add hmA hpow
        _ = (A + 1) * 8 ^ k := by ring
    · intro i s hs t ht
      simpa [ρ] using hCdiam i s hs t ht
  have hc_inc : ∀ s t : I,
      c_fun s s + c_fun t t - 2 * c_fun s t ≤ ρ s t := by
    intro s t
    rw [show c_fun s s + c_fun t t - 2 * c_fun s t = pathLabelVar a f s t from
      NoNegJump.labelCovariance_increment hf a s t]
    exact NoNegJump.pathLabelVar_le_pathLoopDist hf a s t
  have hcov_int : ∀ i j, ∫ z, z i * z j ∂κ₀ f = c_fun (u i) (u j) := by
    intro i j
    rw [show c_fun (u i) (u j) = c f i j from (hc_eq i j).symm]
    exact (hκ₀_spec f).2.2 i j
  have hext := he_spec c_fun ρ (A + 1) (4 * max 1 a) hc_symm_fun hc_pos_fun
    hρ_cont hρ_diag hρ_symm hρ_tri hcover_fun hc_inc (κ₀ f)
    (hκ₀_spec f).1 (hκ₀_spec f).2.1 hcov_int
  rw [show κ f = (κ₀ f).map e from Kernel.map_apply κ₀ he_meas f]
  exact hext

private lemma ae_pathLoopPseudometric_and_existsUnique_isLabelledLaw
    {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ f ∂Q, NoNegJump f)
    (hcover : ∀ᵐ f ∂Q, ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
      OscCover f ((2 : ℝ)⁻¹ ^ k) m) :
    (∀ᵐ f ∂Q, NoNegJump f ∧
      ∀ a : ℝ, 0 ≤ a → (pathLoopPseudometric a f).distance = pathLoopDist a f) ∧
    ∃! L : Measure (D 1 ℝ × C(I, ℝ)), IsLabelledLaw (1 / 3) Q L := by
  have hdist : ∀ᵐ f ∂Q, ∀ a : ℝ, 0 ≤ a →
      (pathLoopPseudometric a f).distance = pathLoopDist a f := by
    filter_upwards [hQ] with f hf a ha
    let hex : ∃ d : CodedMetricMeasure.ContinuousPseudometric I,
        d.distance = pathLoopDist a f :=
      NoNegJump.exists_pathLoopDist hf ha
    unfold pathLoopPseudometric
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hae : ∀ᵐ f ∂Q, NoNegJump f ∧
      ∀ a : ℝ, 0 ≤ a → (pathLoopPseudometric a f).distance = pathLoopDist a f := by
    filter_upwards [hQ, hdist] with f hf hd
    exact ⟨hf, hd⟩
  obtain ⟨L, hL⟩ := exists_isLabelledLaw (a := (1 / 3 : ℝ)) (by norm_num) hQ hcover
  refine ⟨hae, ?_⟩
  refine ⟨L, hL, ?_⟩
  intro L' hL'
  exact IsLabelledLaw.unique hL' hL


variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {T₀ : LevyTriple} {X₀ : Ω₀ → DLoc}

/-- For the process on `[0,1]`, its bridges and its excursion, the looptree distance is almost surely a
continuous pseudo-distance and the joint law of the path and its labels exists and is unique. -/
theorem labelledLooptree_spec_aux (hT : T₀.Admissible) (hX : IsLevyProcess T₀ X₀ P₀)
    (hint : HasIntegrableCharFun X₀ P₀) {Q : Measure (D 1 ℝ)}
    (hQ : Q = P₀.map (fun ω => DLoc.restrict 1 (X₀ ω)) ∨ (∃ x, IsBridgeLawTo X₀ P₀ x Q) ∨
      ∃ Q₀, IsBridgeLaw X₀ P₀ Q₀ ∧ Q = Q₀.map vervaatD) :
    (∀ᵐ f ∂Q, NoNegJump f ∧
      ∀ a : ℝ, 0 ≤ a → (pathLoopPseudometric a f).distance = pathLoopDist a f) ∧
    ∃! L : Measure (D 1 ℝ × C(I, ℝ)), IsLabelledLaw (1 / 3) Q L := by
  rcases hQ with hQ | ⟨x, hQ⟩ | ⟨Q₀, hQ₀, hQ⟩
  · let Y : Ω₀ → D 1 ℝ := fun ω => DLoc.restrict 1 (X₀ ω)
    have hQY : Q = P₀.map Y := hQ
    have hY_meas : Measurable Y := (DLoc.measurable_restrict 1).comp hX.measurable
    have hprob_map : IsProbabilityMeasure (P₀.map Y) := inferInstance
    have : IsProbabilityMeasure Q := hQY.symm ▸ hprob_map
    have hNoNeg_map : ∀ᵐ f ∂P₀.map Y, NoNegJump f := by
      rw [ae_map_iff hY_meas.aemeasurable measurableSet_noNegJump]
      exact IsLevyProcess.ae_noNegJump hT hX
    have hCover_map : ∀ᵐ f ∂P₀.map Y, ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ,
        (m : ℝ) ≤ A * 8 ^ k ∧ OscCover f ((2 : ℝ)⁻¹ ^ k) m := by
      rw [ae_map_iff hY_meas.aemeasurable measurableSet_exists_dyadic_oscCover]
      exact IsLevyProcess.ae_exists_dyadic_oscCover hT hX hint
    have hNoNeg : ∀ᵐ f ∂Q, NoNegJump f := hQY.symm ▸ hNoNeg_map
    have hCover : ∀ᵐ f ∂Q, ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ,
        (m : ℝ) ≤ A * 8 ^ k ∧ OscCover f ((2 : ℝ)⁻¹ ^ k) m :=
      hQY.symm ▸ hCover_map
    exact ae_pathLoopPseudometric_and_existsUnique_isLabelledLaw hNoNeg hCover
  · have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
    have hNoNeg : ∀ᵐ f ∂Q, NoNegJump f := hQ.ae_noNegJump hT hX hint
    have hCover : ∀ᵐ f ∂Q, ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ,
        (m : ℝ) ≤ A * 8 ^ k ∧ OscCover f ((2 : ℝ)⁻¹ ^ k) m :=
      hQ.ae_exists_dyadic_oscCover hT hX hint
    exact ae_pathLoopPseudometric_and_existsUnique_isLabelledLaw hNoNeg hCover
  · have : IsProbabilityMeasure Q₀ := hQ₀.isProbabilityMeasure
    have hprob_map : IsProbabilityMeasure (Q₀.map vervaatD) := inferInstance
    have : IsProbabilityMeasure Q := hQ.symm ▸ hprob_map
    have hNoNeg_map : ∀ᵐ f ∂Q₀.map vervaatD, NoNegJump f := by
      rw [ae_map_iff measurable_vervaatD.aemeasurable measurableSet_noNegJump]
      exact IsBridgeLaw.ae_noNegJump_vervaatD hT hX hint hQ₀
    have hCover_map : ∀ᵐ f ∂Q₀.map vervaatD, ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ,
        (m : ℝ) ≤ A * 8 ^ k ∧ OscCover f ((2 : ℝ)⁻¹ ^ k) m := by
      rw [ae_map_iff measurable_vervaatD.aemeasurable measurableSet_exists_dyadic_oscCover]
      exact IsBridgeLaw.ae_exists_dyadic_oscCover_vervaatD hT hX hint hQ₀
    have hNoNeg : ∀ᵐ f ∂Q, NoNegJump f := hQ.symm ▸ hNoNeg_map
    have hCover : ∀ᵐ f ∂Q, ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ,
        (m : ℝ) ≤ A * 8 ^ k ∧ OscCover f ((2 : ℝ)⁻¹ ^ k) m :=
      hQ.symm ▸ hCover_map
    exact ae_pathLoopPseudometric_and_existsUnique_isLabelledLaw hNoNeg hCover

end LevyMaps
