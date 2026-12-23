module

public import LevyMaps.Proofs.Theorem12.LabelTight
public import LevyMaps.Proofs.Theorem12.LabelFourier
public import LevyMaps.Proofs.Theorem12.LabelDetermined

/-!
# Joint convergence of the path and of the labels of a random word
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval BoundedContinuousFunction

variable {N : ℕ → ℕ} {r : ℕ → ℝ} {ν : ∀ j, Measure (Fin (N j) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)]

private lemma labelLimit_isTight_range {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [PolishSpace E] [BorelSpace E] {ρ : ℕ → ProbabilityMeasure E} {ρ' : ProbabilityMeasure E}
    (h : Tendsto ρ atTop (𝓝 ρ')) : IsTightMeasureSet (range fun j => (ρ j : Measure E)) := by
  let labelLimitMetric : MetricSpace E := TopologicalSpace.completelyMetrizableMetric E
  have labelLimitComplete : CompleteSpace E := TopologicalSpace.complete_completelyMetrizableMetric E
  have hcl : IsCompact (closure (range ρ)) :=
    h.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert _ _) h.isCompact_insert_range.isClosed)
  refine (isTightMeasureSet_of_isCompact_closure (S := range ρ) hcl).subset ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨ρ j, ⟨j, rfl⟩, rfl⟩

private lemma labelLimit_isTight_prod {E F : Type*} [MeasurableSpace E] [TopologicalSpace E] [T2Space E]
    [BorelSpace E] [MeasurableSpace F] [TopologicalSpace F] [T2Space F] [BorelSpace F]
    {ρ : ℕ → Measure (E × F)}
    (h1 : IsTightMeasureSet (range fun j => (ρ j).map Prod.fst))
    (h2 : IsTightMeasureSet (range fun j => (ρ j).map Prod.snd)) : IsTightMeasureSet (range ρ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at *
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K, hK, hK'⟩ := h1 (ε / 2) hε2
  obtain ⟨C, hC, hC'⟩ := h2 (ε / 2) hε2
  refine ⟨K ×ˢ C, hK.prod hC, ?_⟩
  rintro _ ⟨j, rfl⟩
  have e1 := hK' _ ⟨j, rfl⟩
  have e2 := hC' _ ⟨j, rfl⟩
  rw [Measure.map_apply measurable_fst hK.measurableSet.compl] at e1
  rw [Measure.map_apply measurable_snd hC.measurableSet.compl] at e2
  calc ρ j (K ×ˢ C)ᶜ ≤ ρ j (Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Cᶜ) := by
        refine measure_mono fun p hp => ?_
        by_contra hcon
        simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at hcon
        exact hp ⟨hcon.1, hcon.2⟩
    _ ≤ ε / 2 + ε / 2 := (measure_union_le _ _).trans (add_le_add e1 e2)
    _ = ε := ENNReal.add_halves ε

/-- The function of the path and of the labels obtained by integration over the uniform times. -/
private lemma labelLimit_exists_test {q : ℕ} (u : Fin q → ℝ) (H : (D 1 ℝ × (Fin q → I)) →ᵇ ℂ) :
    ∃ Ψ : (D 1 ℝ × C(I, ℝ)) →ᵇ ℂ, ∀ (P : Measure (D 1 ℝ × C(I, ℝ))) [IsProbabilityMeasure P],
      ∫ p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I),
        H (p.1.1, p.2) * Complex.exp (((∑ a, u a * p.1.2 (p.2 a) : ℝ) : ℂ) * Complex.I)
          ∂(P.prod (labelLimitTimeLaw q)) = ∫ p, Ψ p ∂P := by
  let G : (D 1 ℝ × C(I, ℝ)) → (Fin q → I) → ℂ := fun p V =>
    H (p.1, V) * Complex.exp (((∑ a, u a * p.2 (V a) : ℝ) : ℂ) * Complex.I)
  have hG : Continuous fun p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I) => G p.1 p.2 := by
    have h1 : Continuous fun p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I) => H (p.1.1, p.2) :=
      H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h2 : ∀ a, Continuous fun p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I) => p.1.2 (p.2 a) := fun a =>
      continuous_eval.comp
        ((continuous_snd.comp continuous_fst).prodMk ((continuous_apply a).comp continuous_snd))
    have h3 : Continuous fun p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I) => ∑ a, u a * p.1.2 (p.2 a) :=
      continuous_finsetSum _ fun a _ => continuous_const.mul (h2 a)
    exact h1.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h3).mul continuous_const))
  have hbound : ∀ p V, ‖G p V‖ ≤ ‖H‖ := fun p V => by
    simp only [G, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact H.norm_coe_le_norm _
  have hcont : Continuous fun p => ∫ V, G p V ∂labelLimitTimeLaw q := by
    refine continuous_of_dominated (bound := fun _ => ‖H‖)
      (fun p => (hG.comp (Continuous.prodMk_right p)).aestronglyMeasurable)
      (fun p => Eventually.of_forall (hbound p)) (integrable_const _)
      (Eventually.of_forall fun V => hG.comp (Continuous.prodMk_left V))
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont ‖H‖ fun p => ?_, fun P _ => ?_⟩
  · simpa using norm_integral_le_of_norm_le_const (μ := labelLimitTimeLaw q)
      (Eventually.of_forall (hbound p))
  · have hint : Integrable (fun p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I) => G p.1 p.2)
        (P.prod (labelLimitTimeLaw q)) :=
      (integrable_const ‖H‖).mono' hG.aestronglyMeasurable (Eventually.of_forall fun p => hbound _ _)
    exact integral_prod _ hint

/-- **Theorem 2.1(1), for words.** If the rescaled paths of random words, arranged uniformly and read from an
arbitrary position, converge in law, then they converge jointly with their labels, divided by `√(2 r)` and
interpolated linearly, to the limiting path and its Gaussian labels `Z^{1/3}`. -/
theorem tendstoInDistribution_wordLabels (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q)
    {L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure L] (hL : IsLabelledLaw (1 / 3) Q L) :
    TendstoInDistribution
      (fun j w => (wordPath (N j) (r j) (rotatedWord (m j) w.1),
        gridPath (N j) fun i => (w.2 i : ℝ) / √(2 * r j))) atTop
      (fun p : D 1 ℝ × C(I, ℝ) => p) (fun j => labelledWordLaw (ν j) (m j)) L := by
  let X : ∀ j, ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ) → D 1 ℝ × C(I, ℝ) := fun j w =>
    (wordPath (N j) (r j) (rotatedWord (m j) w.1), gridPath (N j) fun i => (w.2 i : ℝ) / √(2 * r j))
  have hX2 : ∀ j, Measurable fun w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ) =>
      gridPath (N j) fun i => (w.2 i : ℝ) / √(2 * r j) := fun j =>
    (measurable_gridPath (N j)).comp (measurable_pi_iff.2 fun i =>
      ((measurable_of_countable fun z : ℤ => (z : ℝ)).comp
        ((measurable_pi_apply i).comp measurable_snd)).div_const _)
  have hX1 : ∀ j, Measurable fun w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ) =>
      wordPath (N j) (r j) (rotatedWord (m j) w.1) := fun j =>
    (measurable_of_countable fun ω => wordPath (N j) (r j) (rotatedWord (m j) ω)).comp measurable_fst
  have hX : ∀ j, Measurable (X j) := fun j => (hX1 j).prodMk (hX2 j)
  let ρ : ℕ → ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) := fun j =>
    ⟨(labelledWordLaw (ν j) (m j)).map (X j), inferInstance⟩
  -- tightness
  have ht1 : IsTightMeasureSet (range fun j => ((ρ j : Measure (D 1 ℝ × C(I, ℝ)))).map Prod.fst) := by
    convert labelLimit_isTight_range hpath.tendsto using 3 with j
    change ((labelledWordLaw (ν j) (m j)).map (X j)).map Prod.fst = _
    rw [Measure.map_map measurable_fst (hX j)]
    change (labelledWordLaw (ν j) (m j)).map
      ((fun ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_of_countable _) measurable_fst]
    congr 1
    exact Measure.fst_compProd _ _
  have ht2 : IsTightMeasureSet (range fun j => ((ρ j : Measure (D 1 ℝ × C(I, ℝ)))).map Prod.snd) := by
    convert isTightMeasureSet_gridPath_labels hN hr hsum hbdd m hpath using 3 with j
    change ((labelledWordLaw (ν j) (m j)).map (X j)).map Prod.snd = _
    rw [Measure.map_map measurable_snd (hX j)]
    rfl
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) : Measure (D 1 ℝ × C(I, ℝ))) | μ ∈ range ρ} := by
    refine (labelLimit_isTight_prod ht1 ht2).subset ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  have hcompact := isCompact_closure_of_isTightMeasureSet htight
  -- the labels vanish at `0`
  have hzero : ∀ j, 0 < N j → ∀ᵐ p ∂(ρ j : Measure (D 1 ℝ × C(I, ℝ))), p.2 0 = 0 := by
    intro j hj
    have hms : MeasurableSet {p : D 1 ℝ × C(I, ℝ) | p.2 0 = 0} :=
      (isClosed_eq ((continuous_eval_const (0 : I)).comp continuous_snd) continuous_const).measurableSet
    refine (ae_map_iff (hX j).aemeasurable hms).2 ?_
    have h0 : ∀ᵐ w ∂labelledWordLaw (ν j) (m j), w.2 0 = 0 := labelledWordLaw_ne_zero_zero (ν j) (m j)
    filter_upwards [h0] with w hw
    change gridPath (N j) (fun i => (w.2 i : ℝ) / √(2 * r j)) 0 = 0
    rw [gridPath_div hj _ (i := 0) 0 (by simp), hw]
    simp
  refine ⟨fun j => (hX j).aemeasurable, aemeasurable_id, ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨P, -, φ, hφ, hlim⟩ := hcompact.tendsto_subseq (x := fun n => ρ (ns n))
    fun n => subset_closure (mem_range_self _)
  refine ⟨φ, ?_⟩
  have hns' : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hP0 : ∀ᵐ p ∂(P : Measure (D 1 ℝ × C(I, ℝ))), p.2 0 = 0 := by
    let g : (D 1 ℝ × C(I, ℝ)) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => min |p.2 0| 1)
      (((continuous_eval_const (0 : I)).comp continuous_snd).abs.min continuous_const) 1 fun p => by
        rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
        exact min_le_right _ _
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) g
    have h2 : Tendsto (fun n => ∫ p, g p ∂(ρ (ns (φ n)) : Measure (D 1 ℝ × C(I, ℝ)))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(hN.comp hns').eventually (eventually_gt_atTop 0)] with n hn
      refine (integral_eq_zero_of_ae ?_).symm
      filter_upwards [hzero _ hn] with p hp
      simp [g, hp]
    have h3 : ∫ p, g p ∂(P : Measure (D 1 ℝ × C(I, ℝ))) = 0 := tendsto_nhds_unique h1 h2
    have h4 := (integral_eq_zero_iff_of_nonneg (fun p => le_min (abs_nonneg _) zero_le_one)
      (g.integrable _)).1 h3
    filter_upwards [h4] with p hp
    have hp' : min |p.2 0| 1 = 0 := hp
    rcases min_choice |p.2 0| 1 with h | h
    · exact abs_eq_zero.1 (h ▸ hp')
    · rw [h] at hp'
      exact absurd hp' one_ne_zero
  have hPL : (P : Measure (D 1 ℝ × C(I, ℝ))) = L := by
    refine eq_of_integral_exp_labels hP0 (hL.ae_eval_zero_eq_zero hjump) fun q u hu H => ?_
    obtain ⟨Ψ, hΨ⟩ := labelLimit_exists_test u H
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hlim Ψ
    have h2 := (tendsto_integral_exp_labels hN hr hsum hbdd m hjump hpath hL u hu H).comp hns'
    rw [hΨ]
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    change _ = ∫ p, Ψ p ∂(ρ (ns (φ n)) : Measure (D 1 ℝ × C(I, ℝ)))
    set j := ns (φ n)
    rw [← hΨ]
    have hmap : (ρ j : Measure (D 1 ℝ × C(I, ℝ))).prod (labelLimitTimeLaw q) =
        ((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q)).map (Prod.map (X j) id) := by
      rw [← Measure.map_prod_map _ _ (hX j) measurable_id, Measure.map_id]
      rfl
    rw [hmap, integral_map ((hX j).prodMap measurable_id).aemeasurable]
    · rfl
    · have h1 : Continuous fun p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I) => H (p.1.1, p.2) :=
        H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have h2 : ∀ a, Continuous fun p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I) => p.1.2 (p.2 a) := fun a =>
        continuous_eval.comp
          ((continuous_snd.comp continuous_fst).prodMk ((continuous_apply a).comp continuous_snd))
      have h3 : Continuous fun p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I) => ∑ a, u a * p.1.2 (p.2 a) :=
        continuous_finsetSum _ fun a _ => continuous_const.mul (h2 a)
      exact (h1.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp h3).mul continuous_const))).aestronglyMeasurable
  have hPe : P = ⟨L.map fun p => p, inferInstance⟩ :=
    Subtype.ext (hPL.trans Measure.map_id.symm)
  rw [← hPe]
  exact hlim

end LevyMaps
