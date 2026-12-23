module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# Analytic sets are measurable for every finite measure
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory

private lemma isCompact_cube (k : ℕ → ℕ) :
    IsCompact {x : ℕ → ℕ | ∀ i, x i ≤ k i} := by
  have h_eq : {x : ℕ → ℕ | ∀ i, x i ≤ k i} = Set.univ.pi (fun i => {y : ℕ | y ≤ k i}) := by
    ext x
    simp [Set.mem_pi]
  rw [h_eq]
  exact isCompact_univ_pi fun i => (Set.finite_le_nat (k i)).isCompact

private lemma exists_tendsto_subseq_of_forall_lt_le {k : ℕ → ℕ} {x : ℕ → (ℕ → ℕ)}
    (hx : ∀ n i, i < n → x n i ≤ k i) :
    ∃ (a : ℕ → ℕ) (φ : ℕ → ℕ), (∀ i, a i ≤ k i) ∧ StrictMono φ ∧
      Filter.Tendsto (x ∘ φ) Filter.atTop (nhds a) := by
  let y : ℕ → (ℕ → ℕ) := fun n i => min (x n i) (k i)
  have hy : ∀ n, y n ∈ {a : ℕ → ℕ | ∀ i, a i ≤ k i} := by
    intro n i
    exact min_le_right _ _
  let metricSpaceNatNat : MetricSpace (ℕ → ℕ) := PiNat.metricSpaceNatNat
  obtain ⟨a, ha, φ, hφ, htendsto⟩ := (isCompact_cube k).tendsto_subseq hy
  refine ⟨a, φ, ha, hφ, ?_⟩
  rw [tendsto_pi_nhds] at htendsto ⊢
  intro i
  have h_eq : ∀ᶠ n in Filter.atTop, y (φ n) i = x (φ n) i := by
    filter_upwards [Filter.eventually_gt_atTop i] with n hn
    have hle : i < φ n := lt_of_lt_of_le hn (hφ.id_le n)
    exact min_eq_left (hx (φ n) i hle)
  exact Filter.Tendsto.congr' h_eq (htendsto i)

private lemma image_cube_eq_iInter_closure {α : Type*} [TopologicalSpace α] [T2Space α]
    {g : (ℕ → ℕ) → α} (hg : Continuous g) (k : ℕ → ℕ) :
    g '' {x : ℕ → ℕ | ∀ i, x i ≤ k i} =
      ⋂ n, closure (g '' {x : ℕ → ℕ | ∀ i < n, x i ≤ k i}) := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact mem_iInter.2 fun n => subset_closure ⟨x, fun i hi => hx i, rfl⟩
  · intro y hy
    by_contra hyK
    have hKc : IsCompact {x : ℕ → ℕ | ∀ i, x i ≤ k i} := isCompact_cube k
    have hdisj : Disjoint ({y} : Set α) (g '' {x : ℕ → ℕ | ∀ i, x i ≤ k i}) := by
      rw [Set.disjoint_singleton_left]
      exact hyK
    obtain ⟨U, V, hUo, hVo, hyU, hKV, hUV⟩ :=
      SeparatedNhds.of_isCompact_isCompact isCompact_singleton (hKc.image hg) hdisj
    have hU : y ∈ U := hyU rfl
    have hex : ∀ n, ∃ x : ℕ → ℕ, (∀ i < n, x i ≤ k i) ∧ g x ∈ U := by
      intro n
      have hmem : y ∈ closure (g '' {x : ℕ → ℕ | ∀ i < n, x i ≤ k i}) :=
        mem_iInter.1 hy n
      obtain ⟨z, hzU, x, hxC, rfl⟩ := mem_closure_iff.1 hmem U hUo hU
      exact ⟨x, hxC, hzU⟩
    choose x hxC hxU using hex
    obtain ⟨a, φ, haK, hφ, htendsto⟩ :=
      exists_tendsto_subseq_of_forall_lt_le (k := k) (x := x) hxC
    have hgaV : g a ∈ V := hKV ⟨a, haK, rfl⟩
    have htendV : Filter.Tendsto (fun n => g (x (φ n))) Filter.atTop (nhds (g a)) :=
      (hg.tendsto a).comp htendsto
    have hevV : ∀ᶠ n in Filter.atTop, g (x (φ n)) ∈ V :=
      htendV.eventually (hVo.mem_nhds hgaV)
    obtain ⟨n, hnV⟩ := hevV.exists
    exact (Set.disjoint_left.1 hUV) (hxU (φ n)) hnV

private lemma exists_update_measure_ge {α : Type*} [MeasurableSpace α]
    (g : (ℕ → ℕ) → α) (μ : Measure α) [IsFiniteMeasure μ]
    (k : ℕ → ℕ) (n : ℕ) {δ : ENNReal} (hδ : 0 < δ) :
    ∃ K : ℕ,
      μ (g '' {x : ℕ → ℕ | ∀ i < n + 1, x i ≤ Function.update k n K i}) + δ ≥
        μ (g '' {x : ℕ → ℕ | ∀ i < n, x i ≤ k i}) := by
  let C : ℕ → Set (ℕ → ℕ) := fun K =>
    {x : ℕ → ℕ | ∀ i < n + 1, x i ≤ Function.update k n K i}
  have h_union : {x : ℕ → ℕ | ∀ i < n, x i ≤ k i} = ⋃ K : ℕ, C K := by
    ext x
    constructor
    · intro hx
      refine mem_iUnion.2 ⟨x n, ?_⟩
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
      · rw [Function.update_of_ne (Nat.ne_of_lt hi')]
        exact hx i hi'
      · simp
    · rintro hx
      rcases mem_iUnion.1 hx with ⟨K, hK⟩
      intro i hi
      have h := hK i (Nat.lt_succ_of_lt hi)
      rwa [Function.update_of_ne (Nat.ne_of_lt hi)] at h
  have h_mono : Monotone (fun K : ℕ => g '' C K) := by
    intro K₁ K₂ hK
    apply image_mono
    intro x hx i hi
    have hxi := hx i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · rw [Function.update_of_ne (Nat.ne_of_lt hi')] at hxi ⊢
      exact hxi
    · simp only [Function.update_self] at hxi ⊢
      exact hxi.trans hK
  have h_eq : μ (g '' {x : ℕ → ℕ | ∀ i < n, x i ≤ k i}) = ⨆ K : ℕ, μ (g '' C K) := by
    rw [h_union, image_iUnion]
    exact h_mono.measure_iUnion
  let a := μ (g '' {x : ℕ → ℕ | ∀ i < n, x i ≤ k i})
  have ha_ne_top : a ≠ ⊤ := measure_ne_top μ _
  by_cases hle : a ≤ δ
  · refine ⟨0, ?_⟩
    exact le_trans hle (le_add_of_nonneg_left zero_le)
  · have hle' : δ < a := not_le.mp hle
    have ha_ne_zero : a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hle')
    have hlt : a - δ < ⨆ K : ℕ, μ (g '' C K) := by
      rw [← h_eq]
      exact ENNReal.sub_lt_self ha_ne_top ha_ne_zero hδ.ne'
    obtain ⟨K, hK⟩ := lt_iSup_iff.1 hlt
    refine ⟨K, ?_⟩
    have hKlt : a < δ + μ (g '' C K) := ENNReal.lt_add_of_sub_lt_left (Or.inl ha_ne_top) hK
    rw [add_comm] at hKlt
    exact hKlt.le

private lemma exists_compact_subset_measure_ge {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {g : (ℕ → ℕ) → α} (hg : Continuous g)
    (μ : Measure α) [IsFiniteMeasure μ] {η : ENNReal} (hη : 0 < η) :
    ∃ M : Set α, M ⊆ range g ∧ IsCompact M ∧ μ (range g) ≤ μ M + η := by
  let ε : ENNReal := η * 2⁻¹
  let δ : ℕ → ENNReal := fun n => ε * (2⁻¹) ^ n
  have hhalf_pos : (0 : ENNReal) < 2⁻¹ := ENNReal.inv_pos.2 (by simp)
  have hε : 0 < ε := ENNReal.mul_pos hη.ne' hhalf_pos.ne'
  have hδ : ∀ n, 0 < δ n := fun n => ENNReal.mul_pos hε.ne' (ENNReal.pow_ne_zero hhalf_pos.ne' n)
  have h_tsum : (∑' n : ℕ, δ n) = η := by
    dsimp [δ, ε]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    rw [mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have hstep : ∀ (n : ℕ) (k : ℕ → ℕ), ∃ K : ℕ,
      μ (g '' {x : ℕ → ℕ | ∀ i < n + 1, x i ≤ Function.update k n K i}) + δ n ≥
        μ (g '' {x : ℕ → ℕ | ∀ i < n, x i ≤ k i}) :=
    fun n k => exists_update_measure_ge g μ k n (hδ n)
  choose K hK using hstep
  let kseq : ℕ → (ℕ → ℕ) :=
    fun n => Nat.rec (fun _ => 0) (fun m k => Function.update k m (K m k)) n
  have hkseq_succ : ∀ m : ℕ, kseq (m + 1) = Function.update (kseq m) m (K m (kseq m)) :=
    fun m => rfl
  have hstable : ∀ m n : ℕ, n ≤ m → ∀ i < n, kseq m i = kseq n i := by
    intro m
    induction m with
    | zero =>
      intro n hn i hi
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0
      exact (Nat.not_lt_zero i hi).elim
    | succ m ih =>
      intro n hn i hi
      rcases Nat.eq_or_lt_of_le hn with rfl | hlt
      · rfl
      · have hnm : n ≤ m := Nat.lt_succ_iff.1 hlt
        have hi_m : i < m := lt_of_lt_of_le hi hnm
        have hstep_eq : kseq (m + 1) i = kseq m i := by
          rw [hkseq_succ m, Function.update_of_ne (Nat.ne_of_lt hi_m)]
        rw [hstep_eq, ih n hnm i hi]
  have h_ind : ∀ n : ℕ,
      μ (g '' {x : ℕ → ℕ | ∀ i < n, x i ≤ kseq n i}) + ∑ i ∈ Finset.range n, δ i ≥
        μ (range g) := by
    intro n
    induction n with
    | zero =>
      have hset : {x : ℕ → ℕ | ∀ i < 0, x i ≤ kseq 0 i} = univ := by
        ext x
        simp
      rw [hset, image_univ]
      simp
    | succ n ih =>
      have hstep_n : μ (g '' {x : ℕ → ℕ | ∀ i < n + 1, x i ≤ kseq (n + 1) i}) + δ n ≥
          μ (g '' {x : ℕ → ℕ | ∀ i < n, x i ≤ kseq n i}) := by
        rw [hkseq_succ n]
        exact hK n (kseq n)
      have hsum : ∑ i ∈ Finset.range (n + 1), δ i = δ n + ∑ i ∈ Finset.range n, δ i := by
        rw [Finset.sum_range_succ, add_comm]
      rw [hsum]
      calc
        μ (g '' {x : ℕ → ℕ | ∀ i < n + 1, x i ≤ kseq (n + 1) i}) +
            (δ n + ∑ i ∈ Finset.range n, δ i)
            = (μ (g '' {x : ℕ → ℕ | ∀ i < n + 1, x i ≤ kseq (n + 1) i}) + δ n) +
              ∑ i ∈ Finset.range n, δ i := by rw [add_assoc]
        _ ≥ μ (g '' {x : ℕ → ℕ | ∀ i < n, x i ≤ kseq n i}) +
              ∑ i ∈ Finset.range n, δ i := add_le_add_left hstep_n _
        _ ≥ μ (range g) := ih
  let k : ℕ → ℕ := fun i => kseq (i + 1) i
  have hk_eq : ∀ n, ∀ i < n, k i = kseq n i := by
    intro n i hi
    have hle : i + 1 ≤ n := Nat.succ_le_of_lt hi
    exact (hstable n (i + 1) hle i (Nat.lt_succ_self i)).symm
  have hcube_final : ∀ n : ℕ, {x : ℕ → ℕ | ∀ i < n, x i ≤ k i} =
      {x : ℕ → ℕ | ∀ i < n, x i ≤ kseq n i} := by
    intro n
    ext x
    constructor
    · intro h i hi
      rw [← hk_eq n i hi]
      exact h i hi
    · intro h i hi
      rw [hk_eq n i hi]
      exact h i hi
  have h_final : ∀ n : ℕ,
      μ (range g) ≤ μ (g '' {x : ℕ → ℕ | ∀ i < n, x i ≤ k i}) + η := by
    intro n
    have h1 := h_ind n
    have h2 : (∑ i ∈ Finset.range n, δ i) ≤ η :=
      (ENNReal.sum_le_tsum _).trans h_tsum.le
    have h3 : μ (range g) ≤ μ (g '' {x : ℕ → ℕ | ∀ i < n, x i ≤ kseq n i}) + η :=
      h1.trans (add_le_add_right h2 _)
    rwa [← hcube_final n] at h3
  let B : ℕ → Set α := fun n => closure (g '' {x : ℕ → ℕ | ∀ i < n, x i ≤ k i})
  have hB_anti : Antitone B := by
    intro m n hmn
    apply closure_mono
    apply image_mono
    intro x hx i hi
    exact hx i (lt_of_lt_of_le hi hmn)
  have hB_meas : ∀ n, NullMeasurableSet (B n) μ :=
    fun n => isClosed_closure.measurableSet.nullMeasurableSet
  have hB_fin : ∃ n, μ (B n) ≠ ⊤ := ⟨0, measure_ne_top μ _⟩
  have hB_inter : μ (⋂ n, B n) = ⨅ n, μ (B n) :=
    hB_anti.measure_iInter hB_meas hB_fin
  have h_inter_eq : (⋂ n, B n) = g '' {x : ℕ → ℕ | ∀ i, x i ≤ k i} := by
    simpa [B] using (image_cube_eq_iInter_closure hg k).symm
  have hμK : μ (range g) ≤ μ (g '' {x : ℕ → ℕ | ∀ i, x i ≤ k i}) + η := by
    have h1 : μ (range g) ≤ (⨅ n, μ (B n)) + η := by
      rw [ENNReal.iInf_add]
      exact le_iInf fun n =>
        (h_final n).trans (add_le_add_left (measure_mono subset_closure) η)
    calc
      μ (range g) ≤ (⨅ n, μ (B n)) + η := h1
      _ = μ (⋂ n, B n) + η := by rw [hB_inter]
      _ = μ (g '' {x : ℕ → ℕ | ∀ i, x i ≤ k i}) + η := by rw [h_inter_eq]
  refine ⟨g '' {x : ℕ → ℕ | ∀ i, x i ≤ k i}, ?_, ?_, hμK⟩
  · exact image_subset_range _ _
  · exact (isCompact_cube k).image hg

/-- An analytic set is measurable for the completion of every finite Borel measure. -/
theorem nullMeasurableSet_of_analyticSet {α : Type*} [TopologicalSpace α] [T2Space α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {s : Set α} (hs : AnalyticSet s) (μ : Measure α) [IsFiniteMeasure μ] :
    NullMeasurableSet s μ := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨g, hg, rfl⟩
  · exact nullMeasurableSet_empty
  have hhalf_pos : (0 : ENNReal) < 2⁻¹ := ENNReal.inv_pos.2 (by simp)
  have hηpos : ∀ m : ℕ, 0 < (2⁻¹ : ENNReal) ^ m := fun m =>
    ENNReal.pow_pos hhalf_pos m
  choose M hM_sub hM_comp hM_meas using fun m : ℕ =>
    exists_compact_subset_measure_ge hg μ (hηpos m)
  let T : Set α := ⋃ m : ℕ, M m
  have hT_sub : T ⊆ range g := iUnion_subset hM_sub
  have hT_meas : MeasurableSet T := MeasurableSet.iUnion fun m => (hM_comp m).measurableSet
  have h_anti : Antitone (fun m : ℕ => (2⁻¹ : ENNReal) ^ m) := by
    intro m n hmn
    exact pow_le_pow_of_le_one zero_le ENNReal.one_half_lt_one.le hmn
  have h_inf_zero : (⨅ m : ℕ, (2⁻¹ : ENNReal) ^ m) = 0 :=
    iInf_eq_of_tendsto h_anti
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one)
  have h_le : μ (range g) ≤ μ T := by
    have h1 : ∀ m : ℕ, μ (range g) ≤ μ T + (2⁻¹ : ENNReal) ^ m := by
      intro m
      have hMT : μ (M m) ≤ μ T := measure_mono (subset_iUnion M m)
      calc
        μ (range g) ≤ μ (M m) + (2⁻¹ : ENNReal) ^ m := hM_meas m
        _ ≤ μ T + (2⁻¹ : ENNReal) ^ m := add_le_add_left hMT _
    calc
      μ (range g) ≤ ⨅ m : ℕ, (μ T + (2⁻¹ : ENNReal) ^ m) := le_iInf h1
      _ = μ T + ⨅ m : ℕ, (2⁻¹ : ENNReal) ^ m := (ENNReal.add_iInf).symm
      _ = μ T + 0 := by rw [h_inf_zero]
      _ = μ T := add_zero _
  have hT_eq : μ T = μ (range g) := le_antisymm (measure_mono hT_sub) h_le
  have h_diff_zero : μ (range g \ T) = 0 := by
    rw [measure_sdiff hT_sub hT_meas.nullMeasurableSet (measure_ne_top μ T), hT_eq]
    simp
  have hae : T =ᵐ[μ] range g := by
    rw [ae_eq_set]
    constructor
    · rw [Set.sdiff_eq_empty.2 hT_sub, measure_empty]
    · exact h_diff_zero
  exact hT_meas.nullMeasurableSet.congr hae

/-- A property that is measurable for the completion holds almost surely for a composition-product as soon as it
holds almost surely in each fibre. -/
theorem ae_compProd_of_ae_ae_of_nullMeasurableSet {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ] {p : α × β → Prop}
    (hp : NullMeasurableSet {x | p x} (μ ⊗ₘ κ)) (h : ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, p (a, b)) :
    ∀ᵐ x ∂μ ⊗ₘ κ, p x := by
  obtain ⟨t, h_sub, h_meas, h_ae⟩ := hp.exists_measurable_superset_ae_eq
  have h' : ∀ᵐ a ∂μ, ∀ᵐ b ∂κ a, (a, b) ∈ t := by
    filter_upwards [h] with a ha
    filter_upwards [ha] with b hb
    exact h_sub hb
  have h_t : ∀ᵐ x ∂μ ⊗ₘ κ, x ∈ t :=
    Measure.ae_compProd_of_ae_ae h_meas h'
  have h_mem : ∀ᵐ x ∂μ ⊗ₘ κ, x ∈ t ↔ p x := Filter.eventuallyEqSet_iff.1 h_ae
  filter_upwards [h_t, h_mem] with x hx hiff
  exact hiff.mp hx

end LevyMaps
