module

public import LevyMaps.Proofs.Theorem12.MapCodeDist
public import LevyMaps.Proofs.Theorem12.MapCodeLaw
public import LevyMaps.Proofs.Theorem12.MapLimit
public import LevyMaps.Proofs.Theorem12.Dimensions
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Order.Compact
public import BGW.Probability.WeakConvergence

/-!
# Properties of the joint limits
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure BGW.RandomMaps
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
  {Q : ProbabilityMeasure (D 1 ℝ)}

/-! ### Auxiliary lemmas -/

private lemma jointLimit_pi_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] :
    (μ.prod ν).map Prod.fst = μ := by
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma jointLimit_labelledWord_fst {M : ℕ} (ν : Measure (Fin M → ℕ)) [IsProbabilityMeasure ν] :
    (labelledWordLaw ν minIndex).map Prod.fst = arrangedLaw ν := by
  change (((arrangedLaw ν) ⊗ₘ labelKernel minIndex)).map Prod.fst = arrangedLaw ν
  exact Measure.fst_compProd _ _

private lemma jointLimit_isTightMeasureSet_range_of_tendsto_prob {E : Type*}
    [MeasurableSpace E] [PseudoMetricSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] [CompleteSpace E] [BorelSpace E]
    {ν : ℕ → ProbabilityMeasure E} {νlim : ProbabilityMeasure E}
    (h : Tendsto ν atTop (𝓝 νlim)) :
    IsTightMeasureSet (range fun j => (ν j : Measure E)) := by
  have hset : {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ Set.range ν} =
      range fun j => (ν j : Measure E) := by
    ext x
    constructor
    · rintro ⟨μ, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨ν j, ⟨j, rfl⟩, rfl⟩
  rw [← hset]
  have hcomp : IsCompact (insert νlim (Set.range ν)) := h.isCompact_insert_range
  have hsub : closure (Set.range ν) ⊆ insert νlim (Set.range ν) :=
    closure_minimal (Set.subset_insert _ _) hcomp.isClosed
  have hcl : IsCompact (closure (Set.range ν)) :=
    hcomp.of_isClosed_subset isClosed_closure hsub
  exact isTightMeasureSet_of_isCompact_closure (S := Set.range ν) hcl

private lemma jointLimit_isTightMeasureSet_prod {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β]
    [T2Space α] [T2Space β] [MeasurableSpace α] [MeasurableSpace β]
    [OpensMeasurableSpace α] [OpensMeasurableSpace β]
    {ι : Type*} {P : ι → Measure (α × β)} [∀ i, IsProbabilityMeasure (P i)]
    (hα : IsTightMeasureSet (Set.range fun i => (P i).map Prod.fst))
    (hβ : IsTightMeasureSet (Set.range fun i => (P i).map Prod.snd)) :
    IsTightMeasureSet (Set.range P) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hα hβ ⊢
  intro ε hε
  obtain ⟨Kα, hKα, hKαm⟩ := hα (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨Kβ, hKβ, hKβm⟩ := hβ (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨Kα ×ˢ Kβ, hKα.prod hKβ, ?_⟩
  intro μ hμ
  obtain ⟨i, rfl⟩ := hμ
  have hsub : (Kα ×ˢ Kβ)ᶜ ⊆ (Prod.fst ⁻¹' Kαᶜ) ∪ (Prod.snd ⁻¹' Kβᶜ) := by
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
    rcases hp with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hmeasα : MeasurableSet (Kαᶜ) := hKα.isClosed.measurableSet.compl
  have hmeasβ : MeasurableSet (Kβᶜ) := hKβ.isClosed.measurableSet.compl
  have hmα : P i (Prod.fst ⁻¹' Kαᶜ) = ((P i).map Prod.fst) Kαᶜ :=
    (Measure.map_apply measurable_fst hmeasα).symm
  have hmβ : P i (Prod.snd ⁻¹' Kβᶜ) = ((P i).map Prod.snd) Kβᶜ :=
    (Measure.map_apply measurable_snd hmeasβ).symm
  calc
    P i (Kα ×ˢ Kβ)ᶜ ≤ P i ((Prod.fst ⁻¹' Kαᶜ) ∪ (Prod.snd ⁻¹' Kβᶜ)) :=
      measure_mono hsub
    _ ≤ P i (Prod.fst ⁻¹' Kαᶜ) + P i (Prod.snd ⁻¹' Kβᶜ) := measure_union_le _ _
    _ = ((P i).map Prod.fst) Kαᶜ + ((P i).map Prod.snd) Kβᶜ := by rw [hmα, hmβ]
    _ ≤ ε / 2 + ε / 2 := add_le_add
      (hKαm ((P i).map Prod.fst) ⟨i, rfl⟩) (hKβm ((P i).map Prod.snd) ⟨i, rfl⟩)
    _ = ε := ENNReal.add_halves ε

private lemma jointLimit_ae_of_ae_map {α β : Type*} [TopologicalSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → β} (hf : Measurable f)
    {p : β → Prop} (hp : ∀ᵐ x ∂μ, p (f x)) :
    ∀ᵐ y ∂μ.map f, p y := by
  obtain ⟨G, hGp, hGmeas, hG0⟩ : ∃ G : Set α, G ⊆ {x | p (f x)} ∧ MeasurableSet G ∧ μ Gᶜ = 0 := by
    refine ⟨(toMeasurable μ {x | ¬ p (f x)})ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · intro x hx
      by_contra hbad
      exact hx (subset_toMeasurable μ {x | ¬ p (f x)} hbad)
    · rw [compl_compl, measure_toMeasurable]
      exact hp
  have hSana : AnalyticSet (f '' G) := hGmeas.analyticSet_image hf
  have hSnm : NullMeasurableSet (f '' G) (μ.map f) :=
    nullMeasurableSet_of_analyticSet hSana _
  have h0 : (μ.map f) (f '' G)ᶜ = 0 := by
    rw [Measure.map_apply₀ hf.aemeasurable hSnm.compl]
    exact measure_mono_null (fun x hx hxG => hx (mem_image_of_mem f hxG)) hG0
  rw [ae_iff]
  apply le_antisymm _ zero_le
  calc
    (μ.map f) {y | ¬ p y} ≤ (μ.map f) (f '' G)ᶜ := by
      apply measure_mono
      intro y hy
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and] at hy ⊢
      intro x hx hxy
      have hpy : p (f x) := hGp hx
      rw [hxy] at hpy
      exact hy hpy
    _ = 0 := h0

private lemma jointLimit_ae_of_ae_map_target {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace β] [OpensMeasurableSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → β} (hf : Measurable f)
    {p : β → Prop} (h : ∀ᵐ y ∂μ.map f, p y) :
    ∀ᵐ x ∂μ, p (f x) := by
  obtain ⟨G, hGp, hGmeas, hG0⟩ : ∃ G : Set β, G ⊆ {y | p y} ∧ MeasurableSet G ∧ (μ.map f) Gᶜ = 0 := by
    refine ⟨(toMeasurable (μ.map f) {y | ¬ p y})ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · intro y hy
      by_contra hbad
      exact hy (subset_toMeasurable (μ.map f) {y | ¬ p y} hbad)
    · rw [compl_compl, measure_toMeasurable]
      exact h
  have hpre : μ (f ⁻¹' Gᶜ) = 0 := by
    rw [← Measure.map_apply hf hGmeas.compl]
    exact hG0
  rw [ae_iff]
  refine measure_mono_null ?_ hpre
  intro x hx hxG
  exact hx (hGp hxG)

private lemma jointLimit_one_le_pointedMap {n : ℕ} (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] : 1 ≤ n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  have hempty : (Set.univ : Set (PointedMap 0)) = ∅ := by
    ext m
    exact ⟨fun _ => by have := m.one_le_edges; omega, fun h => h.elim⟩
  have h1 : μ (Set.univ : Set (PointedMap 0)) = 1 := measure_univ
  rw [hempty, measure_empty] at h1
  exact zero_ne_one h1

private lemma jointLimit_polishSpace_MapCode : PolishSpace MapCode :=
  letI : TopologicalSpace.SeparableSpace MapCode := inferInstance
  letI : TopologicalSpace.IsCompletelyMetrizableSpace MapCode := inferInstance
  inferInstance

private lemma jointLimit_polishSpace_MapCodeProdReal : PolishSpace (MapCode × ℝ) :=
  letI : PolishSpace MapCode := jointLimit_polishSpace_MapCode
  letI : TopologicalSpace.SeparableSpace (MapCode × ℝ) := inferInstance
  letI : TopologicalSpace.IsCompletelyMetrizableSpace (MapCode × ℝ) := inferInstance
  inferInstance

private noncomputable def jointLimitCornerD : TreeCode → ℕ → ℕ → ℕ :=
  Classical.choose exists_cornerDist_treeCode

private lemma jointLimitCornerD_spec (t : TreeCode) (ht : 2 ≤ t.size) :
    t.IsCornerDist (jointLimitCornerD t) :=
  (Classical.choose_spec exists_cornerDist_treeCode).1 t ht

private lemma jointLimitCornerD_map (n : ℕ) (m : PointedMap n) :
    jointLimitCornerD m.treeCode = m.cornerDist :=
  (Classical.choose_spec exists_cornerDist_treeCode).2 n m

private noncomputable def jointTreeObs1 (M : ℕ) (r : ℝ) (t : TreeCode) : D 1 ℝ × C(I, ℝ) :=
  (wordPath M r t.word, gridPath M fun i => (t.label i : ℝ) / √(2 * r))

private noncomputable def jointTreeObs (M : ℕ) (r : ℝ) (t : TreeCode) : MapCode :=
  (jointTreeObs1 M r t,
    gridMatrix M fun i l => (jointLimitCornerD t i l : ℝ) / √(2 * r))

private lemma jointTreeObs_treeCode {n : ℕ} (r : ℝ) (m : PointedMap n) :
    jointTreeObs (n + 1) r m.treeCode = PointedMap.code r m := by
  unfold jointTreeObs jointTreeObs1 PointedMap.code
  rw [jointLimitCornerD_map]

private lemma jointMapCodeLaw_eq_map_treeObs {n : ℕ} (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] (r : ℝ) :
    mapCodeLaw μ r =
      ProbabilityMeasure.map
        (⟨μ.map PointedMap.treeCode, inferInstance⟩ : ProbabilityMeasure TreeCode)
        (jointTreeObs (n + 1) r) := by
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map (PointedMap.code r) =
    (μ.map PointedMap.treeCode).map (jointTreeObs (n + 1) r)
  rw [Measure.map_map (measurable_of_countable _) Measurable.of_discrete]
  congr 1
  funext m
  exact (jointTreeObs_treeCode r m).symm

/-! ### Measurability and clock auxiliaries -/

private lemma jointLimit_measurable_eval_wordPath (n : ℕ) (r : ℝ) (t : I) :
    Measurable (fun k : ℕ → ℕ => wordPath n r k t) := by
  change Measurable (fun k : ℕ → ℕ =>
    (wordWalk k ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r)
  have hwalk : Measurable (fun k : ℕ → ℕ => wordWalk k ⌊(n : ℝ) * (t : ℝ)⌋₊) := by
    unfold wordWalk
    apply Finset.measurable_fun_sum
    intro j _
    exact (measurable_of_countable (fun z : ℕ => (z : ℤ) - 1)).comp (measurable_pi_apply j)
  exact (Continuous.measurable
    (continuous_of_discreteTopology : Continuous (fun z : ℤ => (z : ℝ)))).comp hwalk |>.div_const r

private lemma jointLimit_measurable_wordPath (n : ℕ) (r : ℝ) :
    Measurable (fun k : ℕ → ℕ => wordPath n r k) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (fun k : ℕ → ℕ => wordPath n r k)
      (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ (inferInstance : MeasurableSpace (ℕ → ℕ))
  have hspace : (instMeasurableSpace : MeasurableSpace (D 1 ℝ)) =
      ⨆ t : I, MeasurableSpace.comap (fun f : D 1 ℝ => f t)
        (inferInstance : MeasurableSpace ℝ) := by
    simpa only [mem_univ, iSup_pos] using
      (BGW.Skorokhod.measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := univ)
        dense_univ zero_le_one (mem_univ _))
  conv_lhs => rw [hspace]
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  simpa only [MeasurableSpace.comap_comp, Function.comp_def, inferInstance] using
    (jointLimit_measurable_eval_wordPath n r t).comap_le

private noncomputable def jointLimitPathLabelObs (M : ℕ) (r : ℝ)
    (p : (ℕ → ℕ) × (ℕ → ℤ)) : D 1 ℝ × C(I, ℝ) :=
  (wordPath M r p.1, gridPath M fun i => (p.2 i : ℝ) / √(2 * r))

private lemma jointLimit_measurable_pathLabelObs (M : ℕ) (r : ℝ) :
    Measurable (jointLimitPathLabelObs M r) := by
  have hw : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℤ) => wordPath M r p.1) :=
    (jointLimit_measurable_wordPath M r).comp measurable_fst
  have hlab : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℤ) =>
      gridPath M (fun i => (p.2 i : ℝ) / √(2 * r))) := by
    have h1 : Measurable (fun L : ℕ → ℤ => fun i : ℕ => (L i : ℝ) / √(2 * r)) := by
      apply measurable_pi_iff.mpr
      intro i
      exact (Measurable.of_discrete (f := fun z : ℤ => (z : ℝ) / √(2 * r))).comp
        (measurable_pi_apply i)
    exact (measurable_gridPath M).comp (h1.comp measurable_snd)
  exact hw.prodMk hlab

private abbrev jointLimitTrunc (M : ℕ) : (ℕ → ℤ) → (ℕ → ℤ) := fun L i => if i < M then L i else 0

private lemma jointLimit_measurable_trunc (M : ℕ) :
    Measurable (jointLimitTrunc M) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i < M
  · simp only [jointLimitTrunc, hi, ite_true]
    exact measurable_pi_apply i
  · simp only [jointLimitTrunc, hi, ite_false]
    exact measurable_const

private lemma jointLimit_measurable_rotatedWord (M : ℕ) :
    Measurable (fun q : (Fin M → ℕ) × Equiv.Perm (Fin M) => rotatedWord minIndex q) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_of_countable (fun q : (Fin M → ℕ) × Equiv.Perm (Fin M) =>
    rotatedWord minIndex q i)

private lemma jointLimit_measurable_pi (M : ℕ) :
    Measurable (fun w : (((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) =>
      (rotatedWord minIndex w.1, jointLimitTrunc M w.2)) := by
  have hrot : Measurable (fun w : (((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) =>
      rotatedWord minIndex w.1) :=
    (jointLimit_measurable_rotatedWord M).comp measurable_fst
  have htr : Measurable (fun w : (((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) =>
      jointLimitTrunc M w.2) :=
    (jointLimit_measurable_trunc M).comp measurable_snd
  exact hrot.prodMk htr

private noncomputable def jointLimitClock (M : ℕ) (k : ℕ → ℕ) : ℝ :=
  if zeroCount k M = 0 then 0
  else (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one fun b =>
    |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|

private noncomputable def jointLimitInvZero (M : ℕ) (k : ℕ → ℕ) : ℝ :=
  1 / (1 + (zeroCount k M : ℝ))

private lemma jointLimit_measurable_zeroCount (b : ℕ) :
    Measurable (fun k : ℕ → ℕ => zeroCount k b) := by
  have hsum : (fun k : ℕ → ℕ => zeroCount k b) =
      fun k => ∑ i ∈ Finset.range b, if k i = 0 then (1 : ℕ) else 0 := by
    funext k
    unfold zeroCount
    rw [Finset.card_filter]
  rw [hsum]
  apply Finset.measurable_fun_sum
  intro i _
  exact (Measurable.of_discrete (f := fun z : ℕ => if z = 0 then (1 : ℕ) else 0)).comp
    (measurable_pi_apply i)

private def jointLimitBadWordSet (M K : ℕ) (ε : ℝ) : Set (ℕ → ℕ) :=
  {k | zeroCount k M ≤ K ∨ ∃ b ≤ M,
    ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|}

private lemma jointLimit_measurable_badWordSet (M K : ℕ) (ε : ℝ) :
    MeasurableSet {k : ℕ → ℕ | zeroCount k M ≤ K ∨
      ∃ b ≤ M, ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
  have hzM : Measurable (fun k : ℕ → ℕ => (zeroCount k M : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp (jointLimit_measurable_zeroCount M)
  have h1 : MeasurableSet {k : ℕ → ℕ | zeroCount k M ≤ K} := by
    change MeasurableSet ((fun k : ℕ → ℕ => zeroCount k M) ⁻¹' {n : ℕ | n ≤ K})
    exact (jointLimit_measurable_zeroCount M) MeasurableSet.of_discrete
  have h2 : MeasurableSet {k : ℕ → ℕ | ∃ b ≤ M,
      ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
    have hfin : ∀ b : ℕ, MeasurableSet {k : ℕ → ℕ |
        ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
      intro b
      have hb : Measurable (fun k : ℕ → ℕ => (zeroCount k b : ℝ)) :=
        (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp (jointLimit_measurable_zeroCount b)
      have hfun : Measurable (fun k : ℕ → ℕ =>
          (zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)) :=
        (hb.div hzM).sub measurable_const
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp hfun)
    have hset : {k : ℕ → ℕ | ∃ b ≤ M,
        ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} =
        ⋃ b ∈ Finset.range (M + 1), {k : ℕ → ℕ |
          ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨b, hb, h⟩
        exact ⟨b, Finset.mem_range.mpr (Nat.lt_succ_of_le hb), h⟩
      · rintro ⟨b, hb, h⟩
        exact ⟨b, Nat.le_of_lt_succ (Finset.mem_range.mp hb), h⟩
    rw [hset]
    exact Finset.measurableSet_biUnion _ (fun b _ => hfin b)
  have hset : {k : ℕ → ℕ | zeroCount k M ≤ K ∨
      ∃ b ≤ M, ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} =
      {k : ℕ → ℕ | zeroCount k M ≤ K} ∪ {k : ℕ → ℕ | ∃ b ≤ M,
        ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
    ext k; simp
  rw [hset]
  exact h1.union h2

private lemma jointLimit_zeroCount_mono (k : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    zeroCount k a ≤ zeroCount k b := by
  unfold zeroCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 h, hi.2⟩

private lemma jointLimit_clock_mem_Icc (M : ℕ) (hM : 0 < M) (k : ℕ → ℕ) :
    0 ≤ jointLimitClock M k ∧ jointLimitClock M k ≤ 1 := by
  unfold jointLimitClock
  by_cases hz : zeroCount k M = 0
  · simp [hz]
  · simp only [ite_eq_right hz]
    have hzpos : (0 : ℝ) < (zeroCount k M : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hz
    constructor
    · have hmem : (0 : ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
      have hle := Finset.le_sup' (f := fun b =>
          |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|) hmem
      have h0 : |(zeroCount k 0 : ℝ) / (zeroCount k M : ℝ) - ((0 : ℕ) : ℝ) / (M : ℝ)| = 0 := by
        simp [zeroCount]
      rw [h0] at hle
      exact hle
    · rw [Finset.sup'_le_iff]
      intro b hb
      have hbM : b ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have h1 : (zeroCount k b : ℝ) / (zeroCount k M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_le_one hzpos]
          exact_mod_cast jointLimit_zeroCount_mono k hbM
      have h2 : (b : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_le_one hMpos]
          exact_mod_cast hbM
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma jointLimit_invZero_mem_Icc (M : ℕ) (k : ℕ → ℕ) :
    0 ≤ jointLimitInvZero M k ∧ jointLimitInvZero M k ≤ 1 := by
  unfold jointLimitInvZero
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (zeroCount k M : ℝ) := Nat.cast_nonneg _
    linarith

private lemma jointLimit_clock_gt_subset_badTree {M : ℕ} {ε : ℝ} (hε : 0 < ε) :
    {t : TreeCode | ε < jointLimitClock M t.word} ⊆
      {t : TreeCode | zeroCount t.word M ≤ 0 ∨
        ∃ b ≤ M, ε < |(zeroCount t.word b : ℝ) / (zeroCount t.word M : ℝ) -
          (b : ℝ) / (M : ℝ)|} := by
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  by_cases hz : zeroCount t.word M = 0
  · have hclock : jointLimitClock M t.word = 0 := by simp [jointLimitClock, hz]
    rw [hclock] at ht
    linarith
  · right
    unfold jointLimitClock at ht
    rw [ite_eq_right hz] at ht
    by_contra h
    push Not at h
    have hle : (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
        (fun b => |(zeroCount t.word b : ℝ) / (zeroCount t.word M : ℝ) -
          (b : ℝ) / (M : ℝ)|) ≤ ε := by
      rw [Finset.sup'_le_iff]
      intro b hb
      exact h b (Nat.le_of_lt_succ (Finset.mem_range.mp hb))
    linarith

private lemma jointLimit_invZero_gt_subset_badTree {M : ℕ} {ε : ℝ} (hε : 0 < ε) :
    {t : TreeCode | ε < jointLimitInvZero M t.word} ⊆
      {t : TreeCode | zeroCount t.word M ≤ ⌈1 / ε⌉₊ ∨
        ∃ b ≤ M, ε < |(zeroCount t.word b : ℝ) / (zeroCount t.word M : ℝ) -
          (b : ℝ) / (M : ℝ)|} := by
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  left
  unfold jointLimitInvZero at ht
  have hpos : (0 : ℝ) < 1 + (zeroCount t.word M : ℝ) := by positivity
  have hlt : ε < 1 / (1 + (zeroCount t.word M : ℝ)) := ht
  have hmul : ε * (1 + (zeroCount t.word M : ℝ)) < 1 := by
    rwa [lt_div_iff₀ hpos] at hlt
  have hlt2 : 1 + (zeroCount t.word M : ℝ) < 1 / ε := by
    rw [lt_div_iff₀ hε]
    nlinarith [hε, hmul]
  have hlt3 : (zeroCount t.word M : ℝ) < 1 / ε := by linarith
  have hceil : (1 / ε) ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hlt4 : (zeroCount t.word M : ℝ) < (⌈1 / ε⌉₊ : ℝ) := lt_of_lt_of_le hlt3 hceil
  exact_mod_cast le_of_lt hlt4

private lemma jointLimit_tendsto_nat_of_tendsto_one_div_add {a : ℕ → ℕ}
    (h : Tendsto (fun n => (1 : ℝ) / (1 + (a n : ℝ))) atTop (𝓝 0)) :
    Tendsto a atTop atTop := by
  rw [tendsto_atTop]
  intro K
  have hK : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) (1 / ((K : ℝ) + 1)) hK
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero] at hlt
  have hpos : (0 : ℝ) < 1 + (a n : ℝ) := by positivity
  have hposK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hlt' : (1 : ℝ) / (1 + (a n : ℝ)) < 1 / ((K : ℝ) + 1) := by
    rwa [abs_of_pos (div_pos one_pos hpos)] at hlt
  have hlt2 : (K : ℝ) + 1 < 1 + (a n : ℝ) := by
    rw [one_div_lt_one_div hpos hposK] at hlt'
    simpa using hlt'
  have : (K : ℝ) < (a n : ℝ) := by linarith
  exact_mod_cast le_of_lt this

private abbrev jointTreeLaw {N : ℕ → ℕ} (μ : ∀ k, Measure (PointedMap (N k)))
    (k : ℕ) : Measure TreeCode :=
  (μ k).map PointedMap.treeCode

private lemma jointLimit_setup
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q)
    {L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure L]
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)] (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    ∃ (ν : ∀ k, Measure (Fin (N k + 1) → ℕ)),
      (∀ k, IsProbabilityMeasure (ν k)) ∧
      (∀ k, ∀ᵐ x ∂ν k, ∑ i, x i + 1 = N k + 1) ∧
      (∀ k (rr : ℝ), (bridgePathLaw (μ k) rr : Measure _) =
        (arrangedLaw (ν k)).map fun ω => bridgePath (N k) rr fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) ∧
      (∀ k (rr : ℝ) (hrr : 0 < rr), (rescaledMapLaw (μ k) rr hrr : Measure _) =
        (μ k).map fun m => TreeCode.space rr m.treeCode) ∧
      (∀ k, (μ k).map (fun m => (m.treeCode.word, m.treeCode.label)) =
        (labelledWordLaw (ν k) minIndex).map
          (fun w => (rotatedWord minIndex w.1, fun i => if i < N k + 1 then w.2 i else 0))) ∧
      (∀ k, ∀ᵐ w ∂labelledWordLaw (ν k) minIndex, w.2 (N k + 1) = 0) ∧
      (∀ k, ∀ᵐ t ∂jointTreeLaw μ k, t.size = N k + 1) ∧
      (Tendsto (fun k => (⟨(jointTreeLaw μ k).map (jointTreeObs1 (N k + 1) (r k)),
        inferInstance⟩ : ProbabilityMeasure (D 1 ℝ × C(I, ℝ)))) atTop
          (@nhds (ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) inferInstance
            (⟨L, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))))) ∧
      (∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ k in atTop,
        (jointTreeLaw μ k) {t : TreeCode | ε < jointLimitClock (N k + 1) t.word} ≤
          ENNReal.ofReal η) ∧
      (∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ k in atTop,
        (jointTreeLaw μ k) {t : TreeCode | ε < jointLimitInvZero (N k + 1) t.word} ≤
          ENNReal.ofReal η) ∧
      IsTightMeasureSet (range fun k => (mapCodeLaw (μ k) (r k) : Measure MapCode)) := by
  classical
  have hNge1 : ∀ k, 1 ≤ N k := fun k => jointLimit_one_le_pointedMap (μ k)
  have hNtop : Tendsto N atTop atTop := hN.tendsto_atTop
  have hMtop : Tendsto (fun k => N k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ (N k)) hNtop
  have htree : ∀ k : ℕ, ∃ ν : Measure (Fin (N k + 1) → ℕ),
      IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂ν, ∑ i, x i + 1 = N k + 1) ∧
      (∀ rr : ℝ, (bridgePathLaw (μ k) rr : Measure _) =
        (arrangedLaw ν).map fun ω => bridgePath (N k) rr fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) ∧
      (∀ (rr : ℝ) (hrr : 0 < rr),
        (rescaledMapLaw (μ k) rr hrr : Measure _) = (μ k).map fun m => TreeCode.space rr m.treeCode) ∧
      ((μ k).map (fun m => (m.treeCode.word, m.treeCode.label)) =
        (labelledWordLaw ν minIndex).map
          (fun w => (rotatedWord minIndex w.1, fun i => if i < N k + 1 then w.2 i else 0))) ∧
      ∀ᵐ w ∂labelledWordLaw ν minIndex, w.2 (N k + 1) = 0 := by
    intro k
    exact DependsOnFaceDegrees.exists_law_treeCode (hNge1 k) (μ k) (hμ k)
  choose ν hνprob hsum hbridge hrescaled hjoint hzero using htree
  refine (letI : ∀ k, IsProbabilityMeasure (ν k) := hνprob
    ?_)
  have hsize : ∀ k, ∀ᵐ t ∂jointTreeLaw μ k, t.size = N k + 1 := by
    intro k
    have hmeas : MeasurableSet {t : TreeCode | ¬ t.size = N k + 1} := trivial
    change (jointTreeLaw μ k) {t : TreeCode | ¬ t.size = N k + 1} = 0
    change ((μ k).map PointedMap.treeCode) {t : TreeCode | ¬ t.size = N k + 1} = 0
    rw [Measure.map_apply Measurable.of_discrete hmeas]
    have hempty : (fun m : PointedMap (N k) => m.treeCode) ⁻¹'
        {t : TreeCode | ¬ t.size = N k + 1} = ∅ := by
      ext m
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact m.size_treeCode
    rw [hempty, measure_empty]
  have hjoint' (k : ℕ) : (jointTreeLaw μ k).map (fun t : TreeCode => (t.word, t.label)) =
      (labelledWordLaw (ν k) minIndex).map
        (fun w => (rotatedWord minIndex w.1, jointLimitTrunc (N k + 1) w.2)) := by
    have h1 : (jointTreeLaw μ k).map (fun t : TreeCode => (t.word, t.label)) =
        (μ k).map (fun m => (m.treeCode.word, m.treeCode.label)) := by
      change ((μ k).map PointedMap.treeCode).map (fun t : TreeCode => (t.word, t.label)) = _
      rw [Measure.map_map (fun _ _ => MeasurableSpace.measurableSet_top) Measurable.of_discrete]
      rfl
    rw [h1, hjoint k]
  have hdist_bridge : TendstoInDistribution
      (fun k (ω : (Fin (N k + 1) → ℕ) × Equiv.Perm (Fin (N k + 1))) =>
        bridgePath (N k) (r k) (fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1))
      atTop (fun f : D 1 ℝ => f) (fun k => arrangedLaw (ν k)) (Q : Measure (D 1 ℝ)) := by
    refine ⟨fun k => (measurable_of_countable _).aemeasurable, measurable_id.aemeasurable, ?_⟩
    have hcongr : (fun k => bridgePathLaw (μ k) (r k)) = fun k =>
        (⟨(arrangedLaw (ν k)).map (fun ω => bridgePath (N k) (r k)
          (fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)), inferInstance⟩ :
          ProbabilityMeasure (D 1 ℝ)) := by
      funext k
      apply ProbabilityMeasure.toMeasure_injective
      simpa only [ProbabilityMeasure.coe_mk] using hbridge k (r k)
    rw [hcongr] at hB
    have hQmap : (⟨(Q : Measure (D 1 ℝ)).map (fun f : D 1 ℝ => f), inferInstance⟩ :
        ProbabilityMeasure (D 1 ℝ)) = Q := by
      apply ProbabilityMeasure.toMeasure_injective
      simp
    rw [hQmap]
    exact hB
  obtain ⟨h_arr, h_bdd, h_rot⟩ :=
    IsBridgeLaw.tendstoInDistribution_rotatedPaths hT hX hint hQ hNtop hr hr' hsum hdist_bridge
  have hQne : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ∃ t : I, f t ≠ 0 := by
    filter_upwards [IsBridgeLaw.ae_unique_minimum hT hX hint hQ] with f hf
    obtain ⟨huniq, ⟨hpos, -⟩, -⟩ := hf
    by_contra h
    have hz : ∀ t : I, f t = 0 := by
      intro t
      exact not_not.mp (not_exists.mp h t)
    have hinf : (⨅ s : I, f s) = 0 := by
      have hzero' : (fun s : I => f s) = fun _ => (0 : ℝ) := funext hz
      rw [hzero']
      simp
    let t0 : I := ⟨0, le_rfl, zero_le_one⟩
    have hleft0 : Function.leftLim f t0 = f t0 := by
      apply leftLim_eq_of_isBot
      intro u
      change (t0 : ℝ) ≤ (u : ℝ)
      exact u.2.1
    have hmin0 : min (Function.leftLim f t0) (f t0) = ⨅ s, f s := by
      rw [hleft0, hinf]
      simp [hz t0]
    have ht0 := huniq t0 hmin0
    have hval : (vervaatTime f : ℝ) = 0 := by
      have := congrArg (fun x : I => (x : ℝ)) ht0
      simpa [t0] using this.symm
    linarith
  have h_labels_dist : TendstoInDistribution
      (fun k (w : (((Fin (N k + 1) → ℕ) × Equiv.Perm (Fin (N k + 1))) × (ℕ → ℤ))) =>
        (wordPath (N k + 1) (r k) (rotatedWord minIndex w.1),
         gridPath (N k + 1) fun i => (w.2 i : ℝ) / √(2 * r k)))
      atTop (fun p : D 1 ℝ × C(I, ℝ) => p)
      (fun k => labelledWordLaw (ν k) minIndex) L := by
    apply tendstoInDistribution_wordLabels (N := fun k => N k + 1) (r := r) (ν := ν)
      (Q := (Q : Measure (D 1 ℝ)).map vervaatD) hMtop hr' hsum h_bdd
      (fun k => @minIndex (N k + 1))
    · rw [ae_map_iff measurable_vervaatD.aemeasurable measurableSet_noNegJump]
      exact IsBridgeLaw.ae_noNegJump_vervaatD hT hX hint hQ
    · simpa only using h_rot
    · exact hL
  have h_trunc_eq (k : ℕ) :
      ∀ᵐ w ∂labelledWordLaw (ν k) minIndex,
        jointLimitPathLabelObs (N k + 1) (r k)
          (rotatedWord minIndex w.1, jointLimitTrunc (N k + 1) w.2) =
        jointLimitPathLabelObs (N k + 1) (r k) (rotatedWord minIndex w.1, w.2) := by
    filter_upwards [hzero k] with w hw
    have hgrid : gridPath (N k + 1) (fun i =>
          ((jointLimitTrunc (N k + 1) w.2 i : ℤ) : ℝ) / √(2 * r k)) =
        gridPath (N k + 1) (fun i => (w.2 i : ℝ) / √(2 * r k)) := by
      apply ContinuousMap.ext
      intro t
      change (∑ i ∈ Finset.range (N k + 1 + 1),
          gridWeight (N k + 1) i t * (((jointLimitTrunc (N k + 1) w.2 i : ℤ) : ℝ) / √(2 * r k))) =
        (∑ i ∈ Finset.range (N k + 1 + 1),
          gridWeight (N k + 1) i t * ((w.2 i : ℝ) / √(2 * r k)))
      apply Finset.sum_congr rfl
      intro i hi
      have hval : jointLimitTrunc (N k + 1) w.2 i = w.2 i := by
        by_cases hlt : i < N k + 1
        · simp [jointLimitTrunc, hlt]
        · have hiM : i < N k + 1 + 1 := Finset.mem_range.mp hi
          have hieq : i = N k + 1 := by omega
          subst hieq
          simp [jointLimitTrunc, hw]
      rw [hval]
    exact Prod.ext rfl hgrid
  have h_obs1_eq (k : ℕ) :
      (jointTreeLaw μ k).map (jointTreeObs1 (N k + 1) (r k)) =
      (labelledWordLaw (ν k) minIndex).map
        (fun w => jointLimitPathLabelObs (N k + 1) (r k) (rotatedWord minIndex w.1, w.2)) := by
    calc
      (jointTreeLaw μ k).map (jointTreeObs1 (N k + 1) (r k))
          = ((jointTreeLaw μ k).map (fun t : TreeCode => (t.word, t.label))).map
              (jointLimitPathLabelObs (N k + 1) (r k)) := by
            rw [Measure.map_map (jointLimit_measurable_pathLabelObs (N k + 1) (r k))
              (measurable_of_countable _)]
            rfl
      _ = ((labelledWordLaw (ν k) minIndex).map
              (fun w => (rotatedWord minIndex w.1, jointLimitTrunc (N k + 1) w.2))).map
              (jointLimitPathLabelObs (N k + 1) (r k)) := by rw [hjoint' k]
      _ = (labelledWordLaw (ν k) minIndex).map
              (fun w => jointLimitPathLabelObs (N k + 1) (r k)
                (rotatedWord minIndex w.1, jointLimitTrunc (N k + 1) w.2)) := by
            rw [Measure.map_map (jointLimit_measurable_pathLabelObs (N k + 1) (r k))
              (jointLimit_measurable_pi (N k + 1))]
            rfl
      _ = (labelledWordLaw (ν k) minIndex).map
              (fun w => jointLimitPathLabelObs (N k + 1) (r k)
                (rotatedWord minIndex w.1, w.2)) :=
            Measure.map_congr (h_trunc_eq k)
  have h_obs1_dist : TendstoInDistribution
      (fun k (t : TreeCode) => jointTreeObs1 (N k + 1) (r k) t) atTop
      (fun p : D 1 ℝ × C(I, ℝ) => p) (fun k => jointTreeLaw μ k) L := by
    refine ⟨fun k => (measurable_of_countable _).aemeasurable, measurable_id.aemeasurable, ?_⟩
    have hlaw (k : ℕ) : (⟨(labelledWordLaw (ν k) minIndex).map
        (fun w => (wordPath (N k + 1) (r k) (rotatedWord minIndex w.1),
          gridPath (N k + 1) fun i => (w.2 i : ℝ) / √(2 * r k))), inferInstance⟩ :
        ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) =
        ⟨(jointTreeLaw μ k).map (jointTreeObs1 (N k + 1) (r k)), inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      exact (h_obs1_eq k).symm
    have ht := h_labels_dist.tendsto
    exact Filter.Tendsto.congr (fun k => hlaw k) ht
  let Lp : ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) := ⟨L, inferInstance⟩
  have h_obs1_conv : Tendsto
      (fun k => (⟨(jointTreeLaw μ k).map (jointTreeObs1 (N k + 1) (r k)), inferInstance⟩ :
        ProbabilityMeasure (D 1 ℝ × C(I, ℝ)))) atTop
      (@nhds (ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) inferInstance Lp) := by
    have ht := h_obs1_dist.tendsto
    have hlim : (⟨(L : Measure (D 1 ℝ × C(I, ℝ))).map (fun p => p), inferInstance⟩ :
        ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) = Lp := by
      apply ProbabilityMeasure.toMeasure_injective
      simp [Lp, ProbabilityMeasure.coe_mk]
    rwa [hlim] at ht
  have htight_obs1 : IsTightMeasureSet
      (range fun k => (jointTreeLaw μ k).map (jointTreeObs1 (N k + 1) (r k))) := by
    let : MetricSpace (D 1 ℝ) := TopologicalSpace.completelyMetrizableMetric _
    let : CompleteSpace (D 1 ℝ) := TopologicalSpace.complete_completelyMetrizableMetric _
    have h := jointLimit_isTightMeasureSet_range_of_tendsto_prob h_obs1_conv
    simpa only [ProbabilityMeasure.coe_mk] using h
  have htight_labels : IsTightMeasureSet
      (range fun k => (jointTreeLaw μ k).map fun t =>
        gridPath (N k + 1) fun i => (t.label i : ℝ) / √(2 * r k)) := by
    have himg := IsTightMeasureSet.map htight_obs1 (f := Prod.snd) continuous_snd
    have hset : range (fun k => (jointTreeLaw μ k).map fun t =>
          gridPath (N k + 1) fun i => (t.label i : ℝ) / √(2 * r k)) =
        Measure.map Prod.snd '' range
          (fun k => (jointTreeLaw μ k).map (jointTreeObs1 (N k + 1) (r k))) := by
      ext μ'
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨(jointTreeLaw μ k).map (jointTreeObs1 (N k + 1) (r k)), ⟨k, rfl⟩, ?_⟩
        rw [Measure.map_map continuous_snd.measurable (measurable_of_countable _)]
        rfl
      · rintro ⟨μ', ⟨k, rfl⟩, rfl⟩
        refine ⟨k, ?_⟩
        rw [Measure.map_map continuous_snd.measurable (measurable_of_countable _)]
        rfl
    rw [hset]
    exact himg
  have htight_C : IsTightMeasureSet
      (range fun k => (jointTreeLaw μ k).map fun t =>
        gridMatrix (N k + 1) fun i l => (jointLimitCornerD t i l : ℝ) / √(2 * r k)) :=
    TreeCode.isTightMeasureSet_cornerDist hMtop hr' hsize
      (fun t ht => jointLimitCornerD_spec t ht) htight_labels
  let Pmap : ℕ → Measure MapCode := fun k => mapCodeLaw (μ k) (r k)
  have hP_fst (k : ℕ) : (Pmap k).map Prod.fst =
      (jointTreeLaw μ k).map (jointTreeObs1 (N k + 1) (r k)) := by
    change ((mapCodeLaw (μ k) (r k) : ProbabilityMeasure MapCode) : Measure MapCode).map Prod.fst = _
    rw [jointMapCodeLaw_eq_map_treeObs]
    change ((jointTreeLaw μ k).map (jointTreeObs (N k + 1) (r k))).map Prod.fst =
      (jointTreeLaw μ k).map (jointTreeObs1 (N k + 1) (r k))
    rw [Measure.map_map measurable_fst (measurable_of_countable _)]
    rfl
  have hP_snd (k : ℕ) : (Pmap k).map Prod.snd =
      (jointTreeLaw μ k).map fun t =>
        gridMatrix (N k + 1) fun i l => (jointLimitCornerD t i l : ℝ) / √(2 * r k) := by
    change ((mapCodeLaw (μ k) (r k) : ProbabilityMeasure MapCode) : Measure MapCode).map Prod.snd = _
    rw [jointMapCodeLaw_eq_map_treeObs]
    change ((jointTreeLaw μ k).map (jointTreeObs (N k + 1) (r k))).map Prod.snd = _
    rw [Measure.map_map measurable_snd (measurable_of_countable _)]
    rfl
  have htight_mapCode : IsTightMeasureSet (range Pmap) := by
    apply jointLimit_isTightMeasureSet_prod
    · simpa only [hP_fst] using htight_obs1
    · simpa only [hP_snd] using htight_C
  have badTree_eq (k K : ℕ) (ε : ℝ) :
      (jointTreeLaw μ k) {t : TreeCode | t.word ∈ jointLimitBadWordSet (N k + 1) K ε} =
      (arrangedLaw (ν k)) {ω | rotatedWord minIndex ω ∈ jointLimitBadWordSet (N k + 1) K ε} := by
    have hmeas : MeasurableSet (jointLimitBadWordSet (N k + 1) K ε) :=
      jointLimit_measurable_badWordSet (N k + 1) K ε
    have hwordlaw : (jointTreeLaw μ k).map TreeCode.word =
        (arrangedLaw (ν k)).map (fun ω => rotatedWord minIndex ω) := by
      have h1 : (jointTreeLaw μ k).map TreeCode.word =
          ((jointTreeLaw μ k).map (fun t : TreeCode => (t.word, t.label))).map Prod.fst := by
        rw [Measure.map_map measurable_fst (measurable_of_countable _)]
        rfl
      have h2 : ((labelledWordLaw (ν k) minIndex).map
          (fun w => (rotatedWord minIndex w.1, jointLimitTrunc (N k + 1) w.2))).map Prod.fst =
          (arrangedLaw (ν k)).map (fun ω => rotatedWord minIndex ω) := by
        rw [Measure.map_map measurable_fst (jointLimit_measurable_pi (N k + 1))]
        have hcomp := Measure.map_map (μ := labelledWordLaw (ν k) minIndex)
          (jointLimit_measurable_rotatedWord (N k + 1)) measurable_fst
        rw [jointLimit_labelledWord_fst] at hcomp
        exact hcomp.symm
      calc
        (jointTreeLaw μ k).map TreeCode.word =
            ((jointTreeLaw μ k).map (fun t : TreeCode => (t.word, t.label))).map Prod.fst := h1
        _ = ((labelledWordLaw (ν k) minIndex).map
              (fun w => (rotatedWord minIndex w.1, jointLimitTrunc (N k + 1) w.2))).map Prod.fst := by
              rw [hjoint' k]
        _ = (arrangedLaw (ν k)).map (fun ω => rotatedWord minIndex ω) := h2
    have hpre1 : (jointTreeLaw μ k) (TreeCode.word ⁻¹' jointLimitBadWordSet (N k + 1) K ε) =
        ((jointTreeLaw μ k).map TreeCode.word) (jointLimitBadWordSet (N k + 1) K ε) :=
      (Measure.map_apply (measurable_of_countable _) hmeas).symm
    have hpre2 : (arrangedLaw (ν k))
          ((fun ω : (Fin (N k + 1) → ℕ) × Equiv.Perm (Fin (N k + 1)) =>
            rotatedWord minIndex ω) ⁻¹' jointLimitBadWordSet (N k + 1) K ε) =
        ((arrangedLaw (ν k)).map (fun ω => rotatedWord minIndex ω))
          (jointLimitBadWordSet (N k + 1) K ε) :=
      (Measure.map_apply (jointLimit_measurable_rotatedWord (N k + 1)) hmeas).symm
    calc
      (jointTreeLaw μ k) {t : TreeCode | t.word ∈ jointLimitBadWordSet (N k + 1) K ε}
          = (jointTreeLaw μ k) (TreeCode.word ⁻¹' jointLimitBadWordSet (N k + 1) K ε) := rfl
      _ = ((jointTreeLaw μ k).map TreeCode.word) (jointLimitBadWordSet (N k + 1) K ε) := hpre1
      _ = ((arrangedLaw (ν k)).map (fun ω => rotatedWord minIndex ω))
            (jointLimitBadWordSet (N k + 1) K ε) := by rw [hwordlaw]
      _ = (arrangedLaw (ν k))
            ((fun ω : (Fin (N k + 1) → ℕ) × Equiv.Perm (Fin (N k + 1)) =>
              rotatedWord minIndex ω) ⁻¹' jointLimitBadWordSet (N k + 1) K ε) := hpre2.symm
      _ = (arrangedLaw (ν k)) {ω | rotatedWord minIndex ω ∈ jointLimitBadWordSet (N k + 1) K ε} := rfl
  have h_clock_prob : ∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ k in atTop,
      (jointTreeLaw μ k) {t : TreeCode | ε < jointLimitClock (N k + 1) t.word} ≤
        ENNReal.ofReal η := by
    intro ε η hε hη
    have hbad := eventually_measure_zeroCount_le (N := fun k => N k + 1) (r := r) (ν := ν)
      hr' hsum hQne h_arr (fun k => @minIndex (N k + 1)) 0 hε hη
    filter_upwards [hbad] with k hk
    have hk' : (arrangedLaw (ν k)) {ω | rotatedWord minIndex ω ∈
        jointLimitBadWordSet (N k + 1) 0 ε} ≤ ENNReal.ofReal η := by
      simpa only [jointLimitBadWordSet, Set.mem_ofPred_eq] using hk
    calc
      (jointTreeLaw μ k) {t : TreeCode | ε < jointLimitClock (N k + 1) t.word}
          ≤ (jointTreeLaw μ k) {t : TreeCode | t.word ∈ jointLimitBadWordSet (N k + 1) 0 ε} :=
            measure_mono (fun t ht => jointLimit_clock_gt_subset_badTree hε ht)
      _ = (arrangedLaw (ν k)) {ω | rotatedWord minIndex ω ∈
            jointLimitBadWordSet (N k + 1) 0 ε} := badTree_eq k 0 ε
      _ ≤ ENNReal.ofReal η := hk'
  have h_inv_prob : ∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ k in atTop,
      (jointTreeLaw μ k) {t : TreeCode | ε < jointLimitInvZero (N k + 1) t.word} ≤
        ENNReal.ofReal η := by
    intro ε η hε hη
    have hbad := eventually_measure_zeroCount_le (N := fun k => N k + 1) (r := r) (ν := ν)
      hr' hsum hQne h_arr (fun k => @minIndex (N k + 1)) ⌈1 / ε⌉₊ hε hη
    filter_upwards [hbad] with k hk
    have hk' : (arrangedLaw (ν k)) {ω | rotatedWord minIndex ω ∈
        jointLimitBadWordSet (N k + 1) ⌈1 / ε⌉₊ ε} ≤ ENNReal.ofReal η := by
      simpa only [jointLimitBadWordSet, Set.mem_ofPred_eq] using hk
    calc
      (jointTreeLaw μ k) {t : TreeCode | ε < jointLimitInvZero (N k + 1) t.word}
          ≤ (jointTreeLaw μ k) {t : TreeCode | t.word ∈
              jointLimitBadWordSet (N k + 1) ⌈1 / ε⌉₊ ε} :=
            measure_mono (fun t ht => jointLimit_invZero_gt_subset_badTree hε ht)
      _ = (arrangedLaw (ν k)) {ω | rotatedWord minIndex ω ∈
            jointLimitBadWordSet (N k + 1) ⌈1 / ε⌉₊ ε} := badTree_eq k ⌈1 / ε⌉₊ ε
      _ ≤ ENNReal.ofReal η := hk'
  exact ⟨ν, hνprob, hsum, hbridge, hrescaled, hjoint, hzero, hsize, h_obs1_conv,
    h_clock_prob, h_inv_prob, htight_mapCode⟩

/-! ### Grid and outer-arc helpers -/

private lemma jointLimit_dist_I_eq (s t : I) : dist s t = |(s : ℝ) - (t : ℝ)| := by
  rw [Subtype.dist_eq, Real.dist_eq]

private lemma jointLimit_gridMatrix_eq_gridPath (n : ℕ) (x : ℕ → ℕ → ℝ) (s t : I) :
    gridMatrix n x (s, t) = gridPath n (fun i => gridPath n (x i) t) s := by
  change (∑ i ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
    gridWeight n i s * gridWeight n l t * x i l) =
    ∑ i ∈ Finset.range (n + 1),
      gridWeight n i s * ∑ l ∈ Finset.range (n + 1), gridWeight n l t * x i l
  simp only [Finset.mul_sum, mul_assoc]

private lemma jointLimit_gridMatrix_div {n : ℕ} (hn : 0 < n) (x : ℕ → ℕ → ℝ) {i l : ℕ}
    (s t : I) (hs : (s : ℝ) = i / n) (ht : (t : ℝ) = l / n) :
    gridMatrix n x (s, t) = x i l := by
  rw [jointLimit_gridMatrix_eq_gridPath, gridPath_div hn _ s hs, gridPath_div hn _ t ht]

private lemma jointLimit_continuousMap_tendsto_apply
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {F : ℕ → C(X, ℝ)} {g : C(X, ℝ)}
    (hF : Tendsto F atTop (𝓝 g)) {x : ℕ → X} {y : X}
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun j => F j (x j)) atTop (𝓝 (g y)) := by
  have hdist : Tendsto (fun j => dist (F j) g) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hF
  have hgx : Tendsto (fun j => g (x j)) atTop (𝓝 (g y)) :=
    (g.continuous.tendsto y).comp hx
  have h2 : Tendsto (fun j => dist (g (x j)) (g y)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hgx
  have hsum : Tendsto (fun j => dist (F j) g + dist (g (x j)) (g y)) atTop (𝓝 0) := by
    simpa using hdist.add h2
  have hle : ∀ j, dist (F j (x j)) (g y) ≤ dist (F j) g + dist (g (x j)) (g y) := by
    intro j
    calc dist (F j (x j)) (g y)
        ≤ dist (F j (x j)) (g (x j)) + dist (g (x j)) (g y) := dist_triangle _ _ _
      _ ≤ dist (F j) g + dist (g (x j)) (g y) := by
          gcongr
          exact ContinuousMap.dist_apply_le_dist (f := F j) (g := g) (x j)
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hle hsum)

private noncomputable def jointLimit_gridPt (M i : ℕ) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((i : ℝ) / (M : ℝ))

private lemma jointLimit_gridPt_coe {M i : ℕ} (hM : 0 < M) (hi : i ≤ M) :
    (jointLimit_gridPt M i : ℝ) = (i : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hmem : (i : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg i) hMpos.le, ?_⟩
    exact (div_le_one hMpos).mpr (by exact_mod_cast hi)
  rw [jointLimit_gridPt, Set.coe_projIcc, min_eq_right hmem.2, max_eq_right hmem.1]

private lemma jointLimit_tendsto_gridPt {M i : ℕ → ℕ} {s : I}
    (his : Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun j => jointLimit_gridPt (M j) (i j)) atTop (𝓝 s) := by
  have hproj : Tendsto (fun j => Set.projIcc (0 : ℝ) 1 zero_le_one ((i j : ℝ) / (M j : ℝ)))
      atTop (𝓝 (Set.projIcc (0 : ℝ) 1 zero_le_one (s : ℝ))) :=
    ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).tendsto (s : ℝ)).comp his
  have hseq : Set.projIcc (0 : ℝ) 1 zero_le_one (s : ℝ) = s := by
    rw [Set.projIcc_of_mem zero_le_one s.2]
  rw [hseq] at hproj
  simpa [jointLimit_gridPt] using hproj

private lemma jointLimit_tendsto_gridPath_apply
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {x : ℕ → ℕ → ℝ} {Z : C(I, ℝ)}
    (hZ : Tendsto (fun j => gridPath (M j) (x j)) atTop (𝓝 Z))
    {i : ℕ → ℕ} {s : I} (hi : ∀ᶠ j in atTop, i j ≤ M j)
    (his : Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun j => x j (i j)) atTop (𝓝 (Z s)) := by
  have hMpos : ∀ᶠ j in atTop, 0 < M j := hM.eventually_gt_atTop 0
  have hp : Tendsto (fun j => jointLimit_gridPt (M j) (i j)) atTop (𝓝 s) :=
    jointLimit_tendsto_gridPt his
  have hval : Tendsto (fun j => gridPath (M j) (x j) (jointLimit_gridPt (M j) (i j)))
      atTop (𝓝 (Z s)) :=
    jointLimit_continuousMap_tendsto_apply hZ hp
  have hcongr : (fun j => gridPath (M j) (x j) (jointLimit_gridPt (M j) (i j)))
      =ᶠ[atTop] (fun j => x j (i j)) := by
    filter_upwards [hMpos, hi] with j hMj hij
    exact gridPath_div hMj (x j) (jointLimit_gridPt (M j) (i j))
      (jointLimit_gridPt_coe hMj hij)
  exact hval.congr' hcongr

private lemma jointLimit_tendsto_gridMatrix_apply
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {x : ℕ → ℕ → ℕ → ℝ} {C : C(I × I, ℝ)}
    (hC : Tendsto (fun j => gridMatrix (M j) (x j)) atTop (𝓝 C))
    {i l : ℕ → ℕ} {s u : I} (hi : ∀ᶠ j in atTop, i j ≤ M j) (hl : ∀ᶠ j in atTop, l j ≤ M j)
    (his : Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ)))
    (hlu : Tendsto (fun j => (l j : ℝ) / (M j : ℝ)) atTop (𝓝 (u : ℝ))) :
    Tendsto (fun j => x j (i j) (l j)) atTop (𝓝 (C (s, u))) := by
  have hMpos : ∀ᶠ j in atTop, 0 < M j := hM.eventually_gt_atTop 0
  have hp : Tendsto (fun j => jointLimit_gridPt (M j) (i j)) atTop (𝓝 s) :=
    jointLimit_tendsto_gridPt his
  have hq : Tendsto (fun j => jointLimit_gridPt (M j) (l j)) atTop (𝓝 u) :=
    jointLimit_tendsto_gridPt hlu
  have hpair : Tendsto (fun j => (jointLimit_gridPt (M j) (i j),
      jointLimit_gridPt (M j) (l j))) atTop (𝓝 (s, u)) := hp.prodMk_nhds hq
  have hval : Tendsto (fun j => gridMatrix (M j) (x j)
      (jointLimit_gridPt (M j) (i j), jointLimit_gridPt (M j) (l j)))
      atTop (𝓝 (C (s, u))) :=
    jointLimit_continuousMap_tendsto_apply hC hpair
  have hcongr : (fun j => gridMatrix (M j) (x j)
      (jointLimit_gridPt (M j) (i j), jointLimit_gridPt (M j) (l j)))
      =ᶠ[atTop] (fun j => x j (i j) (l j)) := by
    filter_upwards [hMpos, hi, hl] with j hMj hij hlj
    exact jointLimit_gridMatrix_div hMj (x j)
      (jointLimit_gridPt (M j) (i j)) (jointLimit_gridPt (M j) (l j))
      (jointLimit_gridPt_coe hMj hij) (jointLimit_gridPt_coe hMj hlj)
  exact hval.congr' hcongr

private lemma jointLimit_floor_mul_le {M : ℕ → ℕ} (s : I) (j : ℕ) :
    ⌊(M j : ℝ) * (s : ℝ)⌋₊ ≤ M j := by
  have h0 : 0 ≤ (M j : ℝ) * (s : ℝ) := mul_nonneg (Nat.cast_nonneg _) s.2.1
  have h1 : (⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ (M j : ℝ) * (s : ℝ) := Nat.floor_le h0
  have h2 : (M j : ℝ) * (s : ℝ) ≤ (M j : ℝ) := by
    calc (M j : ℝ) * (s : ℝ) ≤ (M j : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg _)
      _ = (M j : ℝ) := mul_one _
  have h3 : (⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ (M j : ℝ) := le_trans h1 h2
  exact_mod_cast h3

private lemma jointLimit_floor_mul_mono {M : ℕ → ℕ} {s u : I} (hsu : s ≤ u) (j : ℕ) :
    ⌊(M j : ℝ) * (s : ℝ)⌋₊ ≤ ⌊(M j : ℝ) * (u : ℝ)⌋₊ := by
  have hsuR : (s : ℝ) ≤ (u : ℝ) := hsu
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hsuR (Nat.cast_nonneg _))

private lemma jointLimit_tendsto_floor_div {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (s : I) :
    Tendsto (fun j => ((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) / (M j : ℝ)) atTop
      (𝓝 (s : ℝ)) := by
  have hMpos : ∀ᶠ j in atTop, 0 < M j := hM.eventually_gt_atTop 0
  have hMcast : Tendsto (fun j => (M j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  have hinv : Tendsto (fun j => ((M j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hMcast
  have herr : ∀ᶠ j in atTop,
      dist (((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) / (M j : ℝ)) (s : ℝ) ≤ ((M j : ℝ))⁻¹ := by
    filter_upwards [hMpos] with j hMj
    have hMjR : (0 : ℝ) < (M j : ℝ) := by exact_mod_cast hMj
    have hx0 : 0 ≤ (M j : ℝ) * (s : ℝ) := mul_nonneg hMjR.le s.2.1
    have hfl1 : ((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) ≤ (M j : ℝ) * (s : ℝ) := Nat.floor_le hx0
    have hfl2 : (M j : ℝ) * (s : ℝ) - 1 < ((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one ((M j : ℝ) * (s : ℝ))
      linarith
    have hnum : |((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) - (M j : ℝ) * (s : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [Real.dist_eq]
    have hsub : ((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) / (M j : ℝ) - (s : ℝ) =
        (((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) - (M j : ℝ) * (s : ℝ)) / (M j : ℝ) := by
      rw [sub_div]
      congr 1
      rw [mul_comm, mul_div_cancel_right₀ _ hMjR.ne']
    rw [hsub, abs_div, abs_of_pos hMjR]
    calc |((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) - (M j : ℝ) * (s : ℝ)| / (M j : ℝ)
        ≤ 1 / (M j : ℝ) := div_le_div_of_nonneg_right hnum hMjR.le
      _ = ((M j : ℝ))⁻¹ := one_div _
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) herr hinv)

private lemma jointLimit_tendsto_floor_mul_inv {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (c : ℝ) :
    Tendsto (fun j => ((⌊c * R j⌋ : ℤ) : ℝ) / R j) atTop (𝓝 c) := by
  have hRpos : ∀ᶠ j in atTop, 0 < R j := hR.eventually_gt_atTop 0
  have hinv : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  have herr : ∀ᶠ j in atTop,
      dist (((⌊c * R j⌋ : ℤ) : ℝ) / R j) c ≤ (R j)⁻¹ := by
    filter_upwards [hRpos] with j hRj
    rw [Real.dist_eq]
    have hsub : ((⌊c * R j⌋ : ℤ) : ℝ) / R j - c =
        (((⌊c * R j⌋ : ℤ) : ℝ) - c * R j) / R j := by
      rw [sub_div, mul_div_cancel_right₀ c hRj.ne']
    rw [hsub, abs_div, abs_of_pos hRj]
    have hnum : |((⌊c * R j⌋ : ℤ) : ℝ) - c * R j| ≤ 1 := by
      rw [abs_le]
      constructor
      · have := Int.sub_one_lt_floor (c * R j)
        linarith
      · have := Int.floor_le (c * R j)
        linarith
    calc |((⌊c * R j⌋ : ℤ) : ℝ) - c * R j| / R j
        ≤ 1 / R j := div_le_div_of_nonneg_right hnum hRj.le
      _ = (R j)⁻¹ := one_div _
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) herr hinv)

private lemma jointLimit_outer_bound
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {t : ℕ → TreeCode} {d : TreeCode → ℕ → ℕ → ℕ} {m : ∀ j, PointedMap (N j)}
    (ht : ∀ j, (m j).treeCode = t j)
    (hd : ∀ j, d (t j) = (m j).cornerDist)
    {z : C(I, ℝ)} {c : C(I × I, ℝ)}
    (hz : Tendsto (fun j => gridPath (N j + 1) fun i => ((t j).label i : ℝ) / √(2 * r j)) atTop (𝓝 z))
    (hc : Tendsto (fun j => gridMatrix (N j + 1) fun i l => (d (t j) i l : ℝ) / √(2 * r j)) atTop (𝓝 c)) :
    ∀ s u : I, s ≤ u → ∀ m₀ : ℝ, (∀ v ∈ Iic s ∪ Ici u, m₀ ≤ z v) → c (s, u) ≤ z s + z u - 2 * m₀ := by
  classical
  have hM : Tendsto (fun j => N j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ (N j)) hN
  let R : ℕ → ℝ := fun j => √(2 * r j)
  have h2r : Tendsto (fun j => 2 * r j) atTop atTop :=
    hr.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hR : Tendsto R atTop atTop := Real.tendsto_sqrt_atTop.comp h2r
  have hRpos : ∀ᶠ j in atTop, 0 < R j := hR.eventually_gt_atTop 0
  have hRinv : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hR
  have hMpos : ∀ᶠ j in atTop, 0 < N j + 1 := hM.eventually_gt_atTop 0
  have hMcast : Tendsto (fun j => ((N j + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  have hMinv : Tendsto (fun j => (((N j + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hMcast
  have hzseq : ∀ (i : ℕ → ℕ) (s : I), (∀ᶠ j in atTop, i j ≤ N j + 1) →
      Tendsto (fun j => (i j : ℝ) / ((N j + 1 : ℕ) : ℝ)) atTop (𝓝 (s : ℝ)) →
      Tendsto (fun j => ((t j).label (i j) : ℝ) / √(2 * r j)) atTop (𝓝 (z s)) := by
    intro i s hi his
    exact jointLimit_tendsto_gridPath_apply hM hz hi his
  have hDseq : ∀ (i l : ℕ → ℕ) (s u : I), (∀ᶠ j in atTop, i j ≤ N j + 1) →
      (∀ᶠ j in atTop, l j ≤ N j + 1) →
      Tendsto (fun j => (i j : ℝ) / ((N j + 1 : ℕ) : ℝ)) atTop (𝓝 (s : ℝ)) →
      Tendsto (fun j => (l j : ℝ) / ((N j + 1 : ℕ) : ℝ)) atTop (𝓝 (u : ℝ)) →
      Tendsto (fun j => (d (t j) (i j) (l j) : ℝ) / √(2 * r j)) atTop (𝓝 (c (s, u))) := by
    intro i l s u hi hl his hlu
    exact jointLimit_tendsto_gridMatrix_apply hM hc hi hl his hlu
  intro s u hsu m₀ hm
  have hcalc : ∀ ε > 0, c (s, u) ≤ z s + z u - 2 * m₀ + 2 * ε := by
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous z.continuous) (ε / 2) (by positivity)
    let is : ℕ → ℕ := fun j => ⌊((N j + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊
    let iu : ℕ → ℕ := fun j => ⌊((N j + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊
    have his_le : ∀ j, is j ≤ N j + 1 :=
      fun j => jointLimit_floor_mul_le (M := fun j => N j + 1) s j
    have hiu_le : ∀ j, iu j ≤ N j + 1 :=
      fun j => jointLimit_floor_mul_le (M := fun j => N j + 1) u j
    have his_lim : Tendsto (fun j => (is j : ℝ) / ((N j + 1 : ℕ) : ℝ)) atTop (𝓝 (s : ℝ)) :=
      jointLimit_tendsto_floor_div (M := fun j => N j + 1) hM s
    have hiu_lim : Tendsto (fun j => (iu j : ℝ) / ((N j + 1 : ℕ) : ℝ)) atTop (𝓝 (u : ℝ)) :=
      jointLimit_tendsto_floor_div (M := fun j => N j + 1) hM u
    have hisu : ∀ j, is j ≤ iu j :=
      fun j => jointLimit_floor_mul_mono (M := fun j => N j + 1) hsu j
    let mj : ℕ → ℤ := fun j => ⌊(m₀ - ε) * R j⌋
    have hdist_err : ∀ᶠ j in atTop,
        dist (gridPath (N j + 1) (fun i => ((t j).label i : ℝ) / √(2 * r j))) z < ε / 2 := by
      have h := (tendsto_iff_dist_tendsto_zero.mp hz).eventually
        (eventually_lt_nhds (by positivity : (0 : ℝ) < ε / 2))
      simpa using h
    have hMinv_small : ∀ᶠ j in atTop, (((N j + 1 : ℕ) : ℝ))⁻¹ < δ :=
      hMinv.eventually (eventually_lt_nhds hδpos)
    have hgood : ∀ᶠ j in atTop, 0 < N j + 1 ∧ 0 < R j ∧ (((N j + 1 : ℕ) : ℝ))⁻¹ < δ ∧
        dist (gridPath (N j + 1) (fun i => ((t j).label i : ℝ) / √(2 * r j))) z < ε / 2 := by
      filter_upwards [hMpos, hRpos, hMinv_small, hdist_err] with j h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    have hle_ev : ∀ᶠ j in atTop,
        (d (t j) (is j) (iu j) : ℝ) / √(2 * r j) ≤
          ((t j).label (is j) : ℝ) / √(2 * r j) +
            ((t j).label (iu j) : ℝ) / √(2 * r j) -
            2 * ((mj j : ℝ) / √(2 * r j)) + 2 / √(2 * r j) := by
      filter_upwards [hgood] with j hgoodj
      obtain ⟨hMj, hRj, hMinvj, hZdist⟩ := hgoodj
      have hMjR : (0 : ℝ) < ((N j + 1 : ℕ) : ℝ) := by exact_mod_cast hMj
      have hRj' : (0 : ℝ) < √(2 * r j) := by simpa [R] using hRj
      have hlabels : ∀ l, l ≤ N j + 1 → (l ≤ is j ∨ iu j ≤ l) → mj j ≤ (t j).label l := by
        intro l hlM hout
        let tl : I := jointLimit_gridPt (N j + 1) l
        have htl : (tl : ℝ) = (l : ℝ) / ((N j + 1 : ℕ) : ℝ) := jointLimit_gridPt_coe hMj hlM
        have hz_tl : m₀ - ε / 2 ≤ z tl := by
          rcases hout with hli | hul
          · have hl_le_s : (l : ℝ) / ((N j + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by
              have hfl : (is j : ℝ) ≤ ((N j + 1 : ℕ) : ℝ) * (s : ℝ) :=
                Nat.floor_le (mul_nonneg hMjR.le s.2.1)
              have h1 : (l : ℝ) ≤ (is j : ℝ) := by exact_mod_cast hli
              have h2 : (l : ℝ) / ((N j + 1 : ℕ) : ℝ) ≤
                  (is j : ℝ) / ((N j + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right h1 hMjR.le
              have h3 : (is j : ℝ) / ((N j + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by
                rw [div_le_iff₀ hMjR]
                simpa [mul_comm] using hfl
              exact h2.trans h3
            have hmem : tl ∈ Iic s := by
              rw [Set.mem_Iic, ← Subtype.coe_le_coe]
              simpa [htl] using hl_le_s
            have := hm tl (Or.inl hmem)
            linarith
          · by_cases hule : (l : ℝ) / ((N j + 1 : ℕ) : ℝ) < (u : ℝ)
            · have hnum : ((N j + 1 : ℕ) : ℝ) * (u : ℝ) - (l : ℝ) < 1 := by
                have hfl_gt : ((N j + 1 : ℕ) : ℝ) * (u : ℝ) - 1 < (iu j : ℝ) := by
                  have hfl := Nat.lt_floor_add_one (((N j + 1 : ℕ) : ℝ) * (u : ℝ))
                  have hcast : (iu j : ℝ) = ⌊((N j + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ := rfl
                  linarith
                have h1 : (iu j : ℝ) ≤ (l : ℝ) := by exact_mod_cast hul
                linarith
              have hgap : (u : ℝ) - (l : ℝ) / ((N j + 1 : ℕ) : ℝ) <
                  (((N j + 1 : ℕ) : ℝ))⁻¹ := by
                have heq : (u : ℝ) - (l : ℝ) / ((N j + 1 : ℕ) : ℝ) =
                    (((N j + 1 : ℕ) : ℝ) * (u : ℝ) - (l : ℝ)) / ((N j + 1 : ℕ) : ℝ) := by
                  field_simp [hMjR.ne']
                rw [heq, div_lt_iff₀ hMjR]
                rw [inv_mul_cancel₀ hMjR.ne']
                exact hnum
              have hdist_lt : dist tl u < δ := by
                rw [jointLimit_dist_I_eq, htl]
                have hnonneg : 0 ≤ (u : ℝ) - (l : ℝ) / ((N j + 1 : ℕ) : ℝ) := by
                  linarith
                rw [abs_sub_comm, abs_of_nonneg hnonneg]
                linarith
              have hz_close : dist (z tl) (z u) < ε / 2 := hδ hdist_lt
              rw [Real.dist_eq] at hz_close
              have hzu : m₀ ≤ z u := hm u (Or.inr (Set.mem_Ici.mpr le_rfl))
              have := (abs_lt.mp hz_close).1
              linarith
            · have hle_u : (u : ℝ) ≤ (l : ℝ) / ((N j + 1 : ℕ) : ℝ) := le_of_not_gt hule
              have hmem : tl ∈ Ici u := by
                rw [Set.mem_Ici, ← Subtype.coe_le_coe]
                simpa [htl] using hle_u
              have := hm tl (Or.inr hmem)
              linarith
        have hZ_tl_dist : dist (gridPath (N j + 1)
            (fun i => ((t j).label i : ℝ) / √(2 * r j)) tl) (z tl) < ε / 2 :=
          lt_of_le_of_lt
            (ContinuousMap.dist_apply_le_dist
              (f := gridPath (N j + 1) (fun i => ((t j).label i : ℝ) / √(2 * r j))) (g := z) tl)
            hZdist
        have hZ_eq : gridPath (N j + 1) (fun i => ((t j).label i : ℝ) / √(2 * r j)) tl =
            ((t j).label l : ℝ) / √(2 * r j) :=
          gridPath_div hMj (fun i => ((t j).label i : ℝ) / √(2 * r j)) tl htl
        rw [hZ_eq, Real.dist_eq] at hZ_tl_dist
        have hzjl : m₀ - ε ≤ ((t j).label l : ℝ) / √(2 * r j) := by
          have := (abs_lt.mp hZ_tl_dist).1
          linarith
        have hgt : (m₀ - ε) * R j ≤ ((t j).label l : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_right hzjl hRj'.le
          rw [div_mul_cancel₀ _ hRj'.ne'] at hmul
          simpa [R] using hmul
        have hfl : ((mj j : ℤ) : ℝ) ≤ ((t j).label l : ℝ) := by
          have hfloor : ((mj j : ℤ) : ℝ) ≤ (m₀ - ε) * R j := by
            simpa [mj] using Int.floor_le ((m₀ - ε) * R j)
          exact le_trans hfloor hgt
        exact_mod_cast hfl
      have hle_label : (d (t j) (is j) (iu j) : ℤ) ≤
          (t j).label (is j) + (t j).label (iu j) - 2 * (mj j) + 2 := by
        have hmap := PointedMap.cornerDist_le_outer (m := m j) (i := is j) (j := iu j)
          (hisu j) (hiu_le j) (l₀ := mj j)
          (by
            intro l hlM hout
            have h1 := hlabels l hlM hout
            rw [ht j]
            exact h1)
        rw [← hd j, ht j] at hmap
        exact hmap
      have hcast : (d (t j) (is j) (iu j) : ℝ) ≤
          ((t j).label (is j) : ℝ) + ((t j).label (iu j) : ℝ) - 2 * (mj j : ℝ) + 2 := by
        exact_mod_cast hle_label
      have hdiv := div_le_div_of_nonneg_right hcast hRj'.le
      have hrw : (((t j).label (is j) : ℝ) + ((t j).label (iu j) : ℝ) - 2 * (mj j : ℝ) + 2) /
          √(2 * r j) =
          ((t j).label (is j) : ℝ) / √(2 * r j) +
            ((t j).label (iu j) : ℝ) / √(2 * r j) -
            2 * ((mj j : ℝ) / √(2 * r j)) + 2 / √(2 * r j) := by
        field_simp [hRj'.ne']
      rw [hrw] at hdiv
      exact hdiv
    have hDlim : Tendsto (fun j => (d (t j) (is j) (iu j) : ℝ) / √(2 * r j)) atTop
        (𝓝 (c (s, u))) :=
      hDseq is iu s u (Eventually.of_forall his_le) (Eventually.of_forall hiu_le) his_lim hiu_lim
    have hzs_lim : Tendsto (fun j => ((t j).label (is j) : ℝ) / √(2 * r j)) atTop
        (𝓝 (z s)) :=
      hzseq is s (Eventually.of_forall his_le) his_lim
    have hzu_lim : Tendsto (fun j => ((t j).label (iu j) : ℝ) / √(2 * r j)) atTop
        (𝓝 (z u)) :=
      hzseq iu u (Eventually.of_forall hiu_le) hiu_lim
    have hmj_lim : Tendsto (fun j => (mj j : ℝ) / √(2 * r j)) atTop (𝓝 (m₀ - ε)) := by
      have h := jointLimit_tendsto_floor_mul_inv hR (m₀ - ε)
      simpa [mj, R] using h
    have h2lim : Tendsto (fun j => 2 / √(2 * r j)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hRinv
      simpa [R, div_eq_mul_inv] using h
    have htwolim : Tendsto (fun j => 2 * ((mj j : ℝ) / √(2 * r j))) atTop
        (𝓝 (2 * (m₀ - ε))) := by
      have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hmj_lim
      simpa using h
    have hRHSlim : Tendsto (fun j =>
        ((t j).label (is j) : ℝ) / √(2 * r j) +
          ((t j).label (iu j) : ℝ) / √(2 * r j) -
          2 * ((mj j : ℝ) / √(2 * r j)) + 2 / √(2 * r j)) atTop
        (𝓝 (z s + z u - 2 * (m₀ - ε))) := by
      have h := ((hzs_lim.add hzu_lim).sub htwolim).add h2lim
      simpa using h
    have hle_final : c (s, u) ≤ z s + z u - 2 * (m₀ - ε) :=
      le_of_tendsto_of_tendsto hDlim hRHSlim hle_ev
    linarith
  by_contra hcon
  have hgt : z s + z u - 2 * m₀ < c (s, u) := lt_of_not_ge hcon
  have hpos : 0 < (c (s, u) - (z s + z u - 2 * m₀)) / 4 := by linarith
  have h := hcalc _ hpos
  linarith

/-! ### Marginal and lifting auxiliaries -/

private lemma jointLimit_mapCodeLaw_fst {N : ℕ → ℕ} (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)] (r : ℕ → ℝ) (k : ℕ) :
    (mapCodeLaw (μ k) (r k) : Measure MapCode).map Prod.fst =
      (jointTreeLaw μ k).map (jointTreeObs1 (N k + 1) (r k)) := by
  rw [jointMapCodeLaw_eq_map_treeObs]
  change ((jointTreeLaw μ k).map (jointTreeObs (N k + 1) (r k))).map Prod.fst =
    (jointTreeLaw μ k).map (jointTreeObs1 (N k + 1) (r k))
  rw [Measure.map_map measurable_fst (measurable_of_countable _)]
  rfl

private lemma jointLimit_mapCodeLaw_snd {N : ℕ → ℕ} (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)] (r : ℕ → ℝ) (k : ℕ) :
    (mapCodeLaw (μ k) (r k) : Measure MapCode).map Prod.snd =
      (jointTreeLaw μ k).map fun t =>
        gridMatrix (N k + 1) fun i l => (jointLimitCornerD t i l : ℝ) / √(2 * r k) := by
  rw [jointMapCodeLaw_eq_map_treeObs]
  change ((jointTreeLaw μ k).map (jointTreeObs (N k + 1) (r k))).map Prod.snd = _
  rw [Measure.map_map measurable_snd (measurable_of_countable _)]
  rfl

private lemma jointLimit_tendstoInMeasure_add {f g : ℕ → unitInterval → ℝ}
    (hf0 : ∀ k ω, 0 ≤ f k ω) (hg0 : ∀ k ω, 0 ≤ g k ω)
    (hf : ∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ k in atTop,
      (volume : Measure unitInterval) {ω | ε < f k ω} ≤ ENNReal.ofReal η)
    (hg : ∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ k in atTop,
      (volume : Measure unitInterval) {ω | ε < g k ω} ≤ ENNReal.ofReal η) :
    TendstoInMeasure (volume : Measure unitInterval) (fun k ω => f k ω + g k ω)
      atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδtop : δ = ∞
  · rw [hδtop]
    filter_upwards with k
    exact le_top
  · have hδR : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
    have hη : 0 < δ.toReal / 2 := by positivity
    have hquarter : 0 < ε / 4 := by positivity
    filter_upwards [hf (ε / 4) (δ.toReal / 2) hquarter hη,
      hg (ε / 4) (δ.toReal / 2) hquarter hη] with k hkf hkg
    have hsub : {ω : unitInterval | ε ≤ dist (f k ω + g k ω) 0} ⊆
        {ω | ε / 4 < f k ω} ∪ {ω | ε / 4 < g k ω} := by
      intro ω hω
      have hdist : dist (f k ω + g k ω) (0 : ℝ) = f k ω + g k ω := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hf0 k ω, hg0 k ω])]
      have hω' : ε ≤ f k ω + g k ω := by
        simpa only [Set.mem_ofPred_eq, hdist] using hω
      by_cases h1 : ε / 4 < f k ω
      · exact Or.inl h1
      · right
        have h2 : f k ω ≤ ε / 4 := le_of_not_gt h1
        show ε / 4 < g k ω
        linarith
    calc
      volume {ω : unitInterval | ε ≤ dist (f k ω + g k ω) 0}
          ≤ volume ({ω | ε / 4 < f k ω} ∪ {ω | ε / 4 < g k ω}) := measure_mono hsub
      _ ≤ volume {ω | ε / 4 < f k ω} + volume {ω | ε / 4 < g k ω} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ.toReal / 2) + ENNReal.ofReal (δ.toReal / 2) := add_le_add hkf hkg
      _ = ENNReal.ofReal δ.toReal := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
      _ = δ := ENNReal.ofReal_toReal hδtop

private lemma jointLimit_lift_fst_law {C S : Type*} [MeasurableSpace C] [MeasurableSpace S]
    {P : ℕ → ProbabilityMeasure C} {g : ℕ → C → S}
    (hg : ∀ k, Measurable (g k))
    (K : ℕ → unitInterval → C) (X : ℕ → unitInterval → S)
    (hKmeas : ∀ k, Measurable (K k)) (hXmeas : ∀ k, Measurable (X k))
    (hLaw : ∀ k, Measure.map (fun ω => (K k ω, X k ω)) (volume : Measure unitInterval) =
        Measure.map (fun c => (c, g k c)) (P k : Measure C)) :
    ∀ k, Measure.map (K k) (volume : Measure unitInterval) = (P k : Measure C) := by
  intro k
  have h := congrArg (fun μ : Measure (C × S) => μ.map Prod.fst) (hLaw k)
  have hleft : (Measure.map (fun ω => (K k ω, X k ω)) (volume : Measure unitInterval)).map Prod.fst =
      Measure.map (K k) (volume : Measure unitInterval) := by
    rw [Measure.map_map measurable_fst ((hKmeas k).prodMk (hXmeas k))]
    rfl
  have hright : (Measure.map (fun c : C => (c, g k c)) (P k : Measure C) :
        Measure (C × S)).map Prod.fst = (P k : Measure C) := by
    have hf : Measurable (fun c : C => (c, g k c)) := measurable_id.prodMk (hg k)
    rw [Measure.map_map measurable_fst hf]
    have hid : (Prod.fst ∘ fun c : C => (c, g k c)) = id := by funext c; rfl
    rw [hid, Measure.map_id]
  exact hleft.symm.trans (h.trans hright)

private lemma jointMapLimit_exists_subseq
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q)
    {L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure L]
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)] (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode),
      StrictMono χ ∧ Tendsto (fun j => mapCodeLaw (μ (χ j)) (r (χ j))) atTop (𝓝 Λ) := by
  obtain ⟨ν, hνprob, hsum, hbridge, hrescaled, hjoint, hzero, hsize, hobs1, hclock, hinv,
    htight⟩ :=
    jointLimit_setup hT hX hint hQ hL hN μ hμ hr hr' hB
  let Pmap : ℕ → ProbabilityMeasure MapCode := fun k => mapCodeLaw (μ k) (r k)
  have htight_prob : IsTightMeasureSet
      {((m : ProbabilityMeasure MapCode) : Measure MapCode) | m ∈ Set.range Pmap} := by
    have hset : {((m : ProbabilityMeasure MapCode) : Measure MapCode) | m ∈ Set.range Pmap} =
        Set.range fun k => (mapCodeLaw (μ k) (r k) : Measure MapCode) := by
      ext x
      constructor
      · rintro ⟨m, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨Pmap k, ⟨k, rfl⟩, rfl⟩
    rw [hset]
    exact htight
  have hKcompact : IsCompact (closure (Set.range Pmap)) :=
    isCompact_closure_of_isTightMeasureSet htight_prob
  obtain ⟨Λ, -, χ, hχ, hlim⟩ := hKcompact.tendsto_subseq
    (fun k => subset_closure (Set.mem_range_self k))
  exact ⟨χ, Λ, hχ, hlim⟩

private lemma jointMapLimit_of_tendsto
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q)
    {L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure L]
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)] (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {Λ : ProbabilityMeasure MapCode}
    (hlim : Tendsto (fun k => mapCodeLaw (μ k) (r k)) atTop (𝓝 Λ)) :
    (Λ : Measure MapCode).map Prod.fst = L ∧
      (∀ᵐ x ∂(Λ : Measure MapCode), x.2 ∈ pseudometricCodes ∧
        (∀ s t : I, s ≤ t → x.2 (s, t) ≤ x.1.2 s + x.1.2 t -
          2 * max (sInf (x.1.2 '' Icc s t)) (sInf (x.1.2 '' (Iic s ∪ Ici t)))) ∧
        Separates x.1.1 x.1.2 fun s t => x.2 (s, t)) ∧
      Tendsto (fun k => rescaledMapLaw (μ k) (r k) (hr k)) atTop
        (𝓝 (Λ.map fun x => codeSpace x.2)) := by
  classical
  obtain ⟨ν, hνprob, hsum, hbridge, hrescaled, hjoint, hzero, hsize, hobs1_conv,
    hclock_prob, hinv_prob, htight⟩ :=
    jointLimit_setup hT hX hint hQ hL hN μ hμ hr hr' hB
  refine (letI : ∀ k, IsProbabilityMeasure (ν k) := hνprob
    ?_)
  have hNtop : Tendsto N atTop atTop := hN.tendsto_atTop
  have hMtop : Tendsto (fun k => N k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ (N k)) hNtop
  have hNge1 : ∀ k, 1 ≤ N k := fun k => jointLimit_one_le_pointedMap (μ k)

  -- The first marginal of the limit.
  have hobs1_conv' : Tendsto
      (fun k => (⟨(jointTreeLaw μ k).map (jointTreeObs1 (N k + 1) (r k)), inferInstance⟩ :
        ProbabilityMeasure (D 1 ℝ × C(I, ℝ)))) atTop
      (@nhds (ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) inferInstance
        (⟨L, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ × C(I, ℝ)))) :=
    hobs1_conv
  have hΛmap : (ProbabilityMeasure.map Λ (Prod.fst : MapCode → D 1 ℝ × C(I, ℝ))) =
      (⟨L, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) := by
    have h1 : Tendsto
        (fun k => (mapCodeLaw (μ k) (r k)).map (Prod.fst : MapCode → D 1 ℝ × C(I, ℝ))) atTop
        (𝓝 (ProbabilityMeasure.map Λ (Prod.fst : MapCode → D 1 ℝ × C(I, ℝ)))) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        (fun k => mapCodeLaw (μ k) (r k)) Λ hlim
        (continuous_fst : Continuous (Prod.fst : MapCode → D 1 ℝ × C(I, ℝ)))
    have h1' : Tendsto
        (fun k => (mapCodeLaw (μ k) (r k)).map (Prod.fst : MapCode → D 1 ℝ × C(I, ℝ))) atTop
        (@nhds (ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) inferInstance
          (⟨L, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ × C(I, ℝ)))) := by
      refine hobs1_conv'.congr (fun k => ?_)
      apply ProbabilityMeasure.toMeasure_injective
      exact (jointLimit_mapCodeLaw_fst μ r k).symm
    exact tendsto_nhds_unique h1 h1'
  have hΛfst : (Λ : Measure MapCode).map Prod.fst = L := by
    have h := congrArg (fun m : ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) =>
      (m : Measure (D 1 ℝ × C(I, ℝ)))) hΛmap
    simpa only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk] using h

  -- Coupling with random trees and the clock.
  let : PolishSpace MapCode := jointLimit_polishSpace_MapCode
  let : SecondCountableTopology MapCode := jointLimit_polishSpace_MapCode.toSecondCountableTopology
  let : PolishSpace (MapCode × ℝ) := jointLimit_polishSpace_MapCodeProdReal
  have h_lift := BGW.Probability.exists_tendsto_ae_observed_lift
    (C := TreeCode) (S := MapCode)
    (fun k => (⟨jointTreeLaw μ k, inferInstance⟩ : ProbabilityMeasure TreeCode))
    (fun k => jointTreeObs (N k + 1) (r k))
    (fun k => measurable_of_countable _)
    Λ
    (by
      have hfun : (fun k => ProbabilityMeasure.map
          (⟨jointTreeLaw μ k, inferInstance⟩ : ProbabilityMeasure TreeCode)
          (jointTreeObs (N k + 1) (r k))) = fun k => mapCodeLaw (μ k) (r k) := by
        funext k
        apply ProbabilityMeasure.toMeasure_injective
        exact congrArg (fun m : ProbabilityMeasure MapCode => (m : Measure MapCode))
          (jointMapCodeLaw_eq_map_treeObs (μ k) (r k)).symm
      rw [hfun]
      exact hlim)
  obtain ⟨K, X, Y, hKmeas, hXmeas, hYmeas, hLaw, hYlaw, hconv_ae⟩ := h_lift
  have hg_meas (k : ℕ) : Measurable (jointTreeObs (N k + 1) (r k)) := measurable_of_countable _
  have hKlaw : ∀ k, Measure.map (K k) (volume : Measure unitInterval) = jointTreeLaw μ k :=
    jointLimit_lift_fst_law (P := fun k => ⟨jointTreeLaw μ k, inferInstance⟩)
      (g := fun k => jointTreeObs (N k + 1) (r k)) hg_meas K X hKmeas hXmeas hLaw
  have hclock_prob' : ∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ k in atTop,
      (volume : Measure unitInterval) {ω | ε < jointLimitClock (N k + 1) (K k ω).word} ≤
        ENNReal.ofReal η := by
    intro ε η hε hη
    filter_upwards [hclock_prob ε η hε hη] with k hk
    have hset : MeasurableSet {t : TreeCode | ε < jointLimitClock (N k + 1) t.word} := trivial
    have hpre : (volume : Measure unitInterval) {ω | ε < jointLimitClock (N k + 1) (K k ω).word} =
        (volume.map (K k)) {t : TreeCode | ε < jointLimitClock (N k + 1) t.word} :=
      (Measure.map_apply (hKmeas k) hset).symm
    rw [hpre, hKlaw k]
    exact hk
  have hinv_prob' : ∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ k in atTop,
      (volume : Measure unitInterval) {ω | ε < jointLimitInvZero (N k + 1) (K k ω).word} ≤
        ENNReal.ofReal η := by
    intro ε η hε hη
    filter_upwards [hinv_prob ε η hε hη] with k hk
    have hset : MeasurableSet {t : TreeCode | ε < jointLimitInvZero (N k + 1) t.word} := trivial
    have hpre : (volume : Measure unitInterval) {ω | ε < jointLimitInvZero (N k + 1) (K k ω).word} =
        (volume.map (K k)) {t : TreeCode | ε < jointLimitInvZero (N k + 1) t.word} :=
      (Measure.map_apply (hKmeas k) hset).symm
    rw [hpre, hKlaw k]
    exact hk
  let C : ℕ → unitInterval → ℝ := fun k ω =>
    jointLimitClock (N k + 1) (K k ω).word + jointLimitInvZero (N k + 1) (K k ω).word
  have hCmeas (k : ℕ) : Measurable (C k) := by
    have h1 : Measurable (fun t : TreeCode => jointLimitClock (N k + 1) t.word) :=
      measurable_of_countable _
    have h2 : Measurable (fun t : TreeCode => jointLimitInvZero (N k + 1) t.word) :=
      measurable_of_countable _
    exact ((h1.comp (hKmeas k)).add (h2.comp (hKmeas k)))
  have hC_lim : TendstoInMeasure (volume : Measure unitInterval) C atTop (fun _ => 0) := by
    have hf0 : ∀ k ω, 0 ≤ jointLimitClock (N k + 1) (K k ω).word := fun k ω =>
      (jointLimit_clock_mem_Icc (N k + 1) (Nat.succ_pos (N k)) _).1
    have hg0 : ∀ k ω, 0 ≤ jointLimitInvZero (N k + 1) (K k ω).word := fun k ω =>
      (jointLimit_invZero_mem_Icc (N k + 1) _).1
    exact jointLimit_tendstoInMeasure_add hf0 hg0 hclock_prob' hinv_prob'
  let g : ℕ → TreeCode → MapCode × ℝ := fun k t =>
    (jointTreeObs (N k + 1) (r k) t,
      jointLimitClock (N k + 1) t.word + jointLimitInvZero (N k + 1) t.word)
  have hg_meas' (k : ℕ) : Measurable (g k) := measurable_of_countable _
  let volProb : ProbabilityMeasure unitInterval := ⟨(volume : Measure unitInterval), inferInstance⟩
  let P0 : ProbabilityMeasure MapCode :=
    ⟨(volume : Measure unitInterval).map Y, inferInstance⟩
  let QS : ProbabilityMeasure (MapCode × ℝ) :=
    P0.map (fun x : MapCode => (x, (0 : ℝ)))
  have hQSm : (QS : Measure (MapCode × ℝ)) =
      (volume : Measure unitInterval).map (fun ω => (Y ω, (0 : ℝ))) := by
    change ((volume : Measure unitInterval).map Y).map (fun x : MapCode => (x, (0 : ℝ))) = _
    have hprod : Measurable (fun x : MapCode => (x, (0 : ℝ))) :=
      measurable_id.prodMk measurable_const
    rw [Measure.map_map hprod hYmeas]
    rfl
  have hX_dist : TendstoInDistribution X atTop Y
      (fun _ => (volume : Measure unitInterval)) volume :=
    tendstoInDistribution_of_ae_tendsto (l := atTop)
      (μ' := (volume : Measure unitInterval))
      (fun k => (hXmeas k).aemeasurable) hYmeas.aemeasurable
      (hconv_ae.mono (fun ω hω => hω.2))
  have herr : ∀ ε > 0, Tendsto (fun k => (volume : Measure unitInterval).real
      {ω | ε < dist (C k ω) 0}) atTop (𝓝 0) := by
    intro ε hε
    have h0 := (tendstoInMeasure_iff_measureReal_dist.mp hC_lim) (ε / 2) (by positivity)
    refine squeeze_zero (fun k => measureReal_nonneg) ?_ h0
    intro k
    refine measureReal_mono (h₂ := measure_ne_top _ _) ?_
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  have hpair_tendsto : Tendsto
      (fun k => volProb.map (fun ω => (X k ω, C k ω))) atTop
      (𝓝 (P0.map (fun x : MapCode => (x, (0 : ℝ))))) :=
    BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error
      (Ω := fun _ : ℕ => unitInterval)
      (S := MapCode) (S' := ℝ)
      (μ := fun _ : ℕ => volProb)
      (X := X) (Y := C) hXmeas hCmeas hX_dist.tendsto herr
  have hQS_tendsto : Tendsto
      (fun k => (⟨(jointTreeLaw μ k).map (g k), inferInstance⟩ :
        ProbabilityMeasure (MapCode × ℝ))) atTop
      (@nhds (ProbabilityMeasure (MapCode × ℝ)) inferInstance QS) := by
    refine hpair_tendsto.congr (fun k => ?_)
    apply ProbabilityMeasure.toMeasure_injective
    change (volume : Measure unitInterval).map (fun ω => (X k ω, C k ω)) =
      (jointTreeLaw μ k).map (g k)
    have hfun : (fun ω => (X k ω, C k ω)) =ᵐ[volume] (fun ω => g k (K k ω)) := by
      filter_upwards [hconv_ae] with ω hω
      simp only [g, C]
      rw [hω.1 k]
    rw [Measure.map_congr hfun]
    change Measure.map (g k ∘ K k) (volume : Measure unitInterval) =
      Measure.map (g k) (jointTreeLaw μ k)
    rw [← Measure.map_map (hg_meas' k) (hKmeas k), hKlaw k]
  obtain ⟨K', X', Y', hK'meas, hX'meas, hY'meas, hLaw', hY'law, hconv'_ae⟩ :=
    BGW.Probability.exists_tendsto_ae_observed_lift
      (C := TreeCode) (S := MapCode × ℝ)
      (fun k => (⟨jointTreeLaw μ k, inferInstance⟩ : ProbabilityMeasure TreeCode))
      g hg_meas' QS hQS_tendsto
  have hK'law : ∀ k, Measure.map (K' k) (volume : Measure unitInterval) = jointTreeLaw μ k :=
    jointLimit_lift_fst_law (P := fun k => ⟨jointTreeLaw μ k, inferInstance⟩)
      (g := g) hg_meas' K' X' hK'meas hX'meas hLaw'
  have hsizeK' : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ k, (K' k ω).size = N k + 1 := by
    rw [ae_all_iff]
    intro k
    have hmem : (jointTreeLaw μ k) {t : TreeCode | t.size ≠ N k + 1} = 0 := ae_iff.mp (hsize k)
    have hmeas : MeasurableSet {t : TreeCode | t.size ≠ N k + 1} := trivial
    rw [ae_iff]
    change (volume : Measure unitInterval) ((K' k) ⁻¹' {t : TreeCode | t.size ≠ N k + 1}) = 0
    rw [← Measure.map_apply (hK'meas k) hmeas, hK'law k]
    exact hmem
  have hpre : ∀ᵐ ω ∂(volume : Measure unitInterval),
      ∀ k, ∃ m : PointedMap (N k), m.treeCode = K' k ω := by
    rw [ae_all_iff]
    intro k
    have hrange : ∀ᵐ t ∂jointTreeLaw μ k, ∃ m : PointedMap (N k), m.treeCode = t := by
      have hmeas : MeasurableSet {t : TreeCode | ¬ ∃ m : PointedMap (N k), m.treeCode = t} := trivial
      rw [ae_iff]
      change ((μ k).map PointedMap.treeCode)
        {t : TreeCode | ¬ ∃ m : PointedMap (N k), m.treeCode = t} = 0
      rw [Measure.map_apply Measurable.of_discrete hmeas]
      have hempty : (fun m : PointedMap (N k) => m.treeCode) ⁻¹'
          {t : TreeCode | ¬ ∃ m : PointedMap (N k), m.treeCode = t} = ∅ := by
        ext m
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
        exact ⟨m, rfl⟩
      rw [hempty, measure_empty]
    have hmeas : MeasurableSet {t : TreeCode | ¬ ∃ m : PointedMap (N k), m.treeCode = t} := trivial
    rw [ae_iff]
    change (volume : Measure unitInterval) ((K' k) ⁻¹' {t : TreeCode |
      ¬ ∃ m : PointedMap (N k), m.treeCode = t}) = 0
    rw [← Measure.map_apply (hK'meas k) hmeas, hK'law k]
    rw [ae_iff] at hrange
    exact hrange
  have hY'2 : ∀ᵐ ω ∂(volume : Measure unitInterval), (Y' ω).2 = 0 := by
    have hmeas : MeasurableSet {p : MapCode × ℝ | p.2 ≠ 0} :=
      ((measurableSet_singleton (0 : ℝ)).preimage measurable_snd).compl
    have h0 : (QS : Measure (MapCode × ℝ)) {p | p.2 ≠ 0} = 0 := by
      rw [hQSm, Measure.map_apply (hYmeas.prodMk measurable_const) hmeas]
      have hempty : (fun ω : unitInterval => (Y ω, (0 : ℝ))) ⁻¹' {p : MapCode × ℝ | p.2 ≠ 0} = ∅ := by
        ext ω; simp
      rw [hempty, measure_empty]
    rw [ae_iff]
    change (volume : Measure unitInterval) ((Y') ⁻¹' {p : MapCode × ℝ | p.2 ≠ 0}) = 0
    rw [← Measure.map_apply hY'meas hmeas, hY'law]
    exact h0
  have hY'fst : Measure.map (fun ω : unitInterval => (Y' ω).1) (volume : Measure unitInterval) =
      (Λ : Measure MapCode) := by
    change Measure.map (Prod.fst ∘ Y') (volume : Measure unitInterval) = (Λ : Measure MapCode)
    rw [← Measure.map_map measurable_fst hY'meas, hY'law]
    change Measure.map Prod.fst
      (((volume : Measure unitInterval).map Y).map (fun x : MapCode => (x, (0 : ℝ)))) =
        (Λ : Measure MapCode)
    have hprod : Measurable (fun x : MapCode => (x, (0 : ℝ))) :=
      measurable_id.prodMk measurable_const
    rw [Measure.map_map measurable_fst hprod]
    have hid : (Prod.fst ∘ fun x : MapCode => (x, (0 : ℝ))) = id := by
      funext x; rfl
    rw [hid, Measure.map_id]
    exact hYlaw
  -- Regularity of the excursion.
  have hLreg : ∀ᵐ p ∂L, RegularExcursion p.1 :=
    mapLimit_ae_regularExcursion_L hT hX hint hQ hL
  have hΛreg : ∀ᵐ x ∂(Λ : Measure MapCode), RegularExcursion x.1.1 := by
    have h1 : ∀ᵐ p ∂((Λ : Measure MapCode).map Prod.fst), RegularExcursion p.1 := by
      rwa [hΛfst]
    have h2 := jointLimit_ae_of_ae_map_target (μ := (Λ : Measure MapCode))
      (f := (Prod.fst : MapCode → D 1 ℝ × C(I, ℝ))) measurable_fst
      (p := fun p : D 1 ℝ × C(I, ℝ) => RegularExcursion p.1) h1
    filter_upwards [h2] with x hx
    simpa only [Prod.fst] using hx
  have hYreg : ∀ᵐ ω ∂(volume : Measure unitInterval), RegularExcursion (Y ω).1.1 := by
    have h1 : ∀ᵐ x ∂(volume.map Y), RegularExcursion x.1.1 := by
      rw [hYlaw]
      exact hΛreg
    exact jointLimit_ae_of_ae_map_target (μ := volume) (f := Y) hYmeas
      (p := fun x : MapCode => RegularExcursion x.1.1) h1
  have hQSreg : ∀ᵐ p ∂(QS : Measure (MapCode × ℝ)), RegularExcursion p.1.1.1 := by
    rw [hQSm]
    have hf : Measurable (fun ω : unitInterval => (Y ω, (0 : ℝ))) :=
      hYmeas.prodMk measurable_const
    exact jointLimit_ae_of_ae_map (μ := volume)
      (f := fun ω : unitInterval => (Y ω, (0 : ℝ))) hf
      (p := fun p : MapCode × ℝ => RegularExcursion p.1.1.1)
      (by filter_upwards [hYreg] with ω hω; simpa only [Prod.fst] using hω)
  have hYregY' : ∀ᵐ ω ∂(volume : Measure unitInterval), RegularExcursion (Y' ω).1.1.1 := by
    have h1 : ∀ᵐ p ∂(volume.map Y'), RegularExcursion p.1.1.1 := by
      rw [hY'law]
      exact hQSreg
    exact jointLimit_ae_of_ae_map_target (μ := volume) (f := Y') hY'meas
      (p := fun p : MapCode × ℝ => RegularExcursion p.1.1.1) h1

  let good' : Set unitInterval :=
    {ω | (∀ k, (K' k ω).size = N k + 1) ∧
         (∀ k, X' k ω = g k (K' k ω)) ∧
         Tendsto (fun k => X' k ω) atTop (𝓝 (Y' ω)) ∧
         (Y' ω).2 = 0 ∧
         RegularExcursion (Y' ω).1.1.1 ∧
         ∀ k, ∃ m : PointedMap (N k), m.treeCode = K' k ω}
  have hgood'_ae : ∀ᵐ ω ∂(volume : Measure unitInterval), good' ω := by
    filter_upwards [hsizeK', hconv'_ae, hY'2, hYregY', hpre] with ω hs hc h2 hreg hpr
    exact ⟨hs, hc.1, hc.2, h2, hreg, hpr⟩

  let pE : MapCode → Prop := fun x =>
    x.2 ∈ pseudometricCodes ∧
      (∀ s t : I, s ≤ t → x.2 (s, t) ≤ x.1.2 s + x.1.2 t -
        2 * max (sInf (x.1.2 '' Icc s t)) (sInf (x.1.2 '' (Iic s ∪ Ici t)))) ∧
      Separates x.1.1 x.1.2 fun s t => x.2 (s, t)

  have hstep (ω : unitInterval) (hω : good' ω) :
      pE (Y' ω).1 ∧ Tendsto (fun k => (K' k ω).space (r k)) atTop
        (𝓝 (codeSpace (Y' ω).1.2)) := by
    obtain ⟨hKsize, hXeq, hX'lim, hY'2ω, hregω, hpreω⟩ := hω
    let m : ∀ k, PointedMap (N k) := fun k => Classical.choose (hpreω k)
    have hm : ∀ k, (m k).treeCode = K' k ω := fun k => Classical.choose_spec (hpreω k)
    have hd_m : ∀ k, jointLimitCornerD (K' k ω) = (m k).cornerDist := by
      intro k
      rw [← hm k]
      exact jointLimitCornerD_map (N k) (m k)
    let f : D 1 ℝ := (Y' ω).1.1.1
    let z : C(I, ℝ) := (Y' ω).1.1.2
    let c : C(I × I, ℝ) := (Y' ω).1.2
    have hpath : Tendsto (fun k => wordPath (N k + 1) (r k) (K' k ω).word) atTop
        (𝓝 f) := by
      have hproj : Tendsto (fun k => (X' k ω).1.1.1) atTop (𝓝 f) :=
        ((by fun_prop : Continuous (fun p : MapCode × ℝ => p.1.1.1)).tendsto (Y' ω)).comp hX'lim
      refine hproj.congr (fun k => ?_)
      rw [hXeq k]
      rfl
    have hz : Tendsto (fun k => gridPath (N k + 1) fun i =>
        ((K' k ω).label i : ℝ) / √(2 * r k)) atTop (𝓝 z) := by
      have hproj : Tendsto (fun k => (X' k ω).1.1.2) atTop (𝓝 z) :=
        ((by fun_prop : Continuous (fun p : MapCode × ℝ => p.1.1.2)).tendsto (Y' ω)).comp hX'lim
      refine hproj.congr (fun k => ?_)
      rw [hXeq k]
      rfl
    have hc : Tendsto (fun k => gridMatrix (N k + 1) fun i l =>
        (jointLimitCornerD (K' k ω) i l : ℝ) / √(2 * r k)) atTop (𝓝 c) := by
      have hproj : Tendsto (fun k => (X' k ω).1.2) atTop (𝓝 c) :=
        ((by fun_prop : Continuous (fun p : MapCode × ℝ => p.1.2)).tendsto (Y' ω)).comp hX'lim
      refine hproj.congr (fun k => ?_)
      rw [hXeq k]
      rfl
    have hC_lim : Tendsto (fun k => (X' k ω).2) atTop (𝓝 0) := by
      have hproj : Tendsto (fun k => (X' k ω).2) atTop (𝓝 ((Y' ω).2)) :=
        ((by fun_prop : Continuous (fun p : MapCode × ℝ => p.2)).tendsto (Y' ω)).comp hX'lim
      rwa [hY'2ω] at hproj
    have hCeq : (fun k => (X' k ω).2) = fun k =>
        jointLimitClock (N k + 1) (K' k ω).word +
          jointLimitInvZero (N k + 1) (K' k ω).word := by
      funext k
      rw [hXeq k]
    have hclock_lim : Tendsto (fun k => jointLimitClock (N k + 1) (K' k ω).word) atTop
        (𝓝 0) := by
      rw [hCeq] at hC_lim
      exact squeeze_zero
        (fun k => (jointLimit_clock_mem_Icc (N k + 1) (Nat.succ_pos (N k)) _).1)
        (fun k => le_add_of_nonneg_right (jointLimit_invZero_mem_Icc (N k + 1) _).1)
        hC_lim
    have hinv_lim : Tendsto (fun k => jointLimitInvZero (N k + 1) (K' k ω).word) atTop
        (𝓝 0) := by
      rw [hCeq] at hC_lim
      exact squeeze_zero
        (fun k => (jointLimit_invZero_mem_Icc (N k + 1) _).1)
        (fun k => le_add_of_nonneg_left
          (jointLimit_clock_mem_Icc (N k + 1) (Nat.succ_pos (N k)) _).1)
        hC_lim
    have hzero : Tendsto (fun k => zeroCount (K' k ω).word (N k + 1)) atTop atTop := by
      apply jointLimit_tendsto_nat_of_tendsto_one_div_add
        (a := fun k => zeroCount (K' k ω).word (N k + 1))
      simpa only [jointLimitInvZero] using hinv_lim
    have hclock : ∀ ε > 0, ∀ᶠ k in atTop, ∀ b ≤ N k + 1,
        |(zeroCount (K' k ω).word b : ℝ) / (zeroCount (K' k ω).word (N k + 1) : ℝ) -
          (b : ℝ) / ((N k + 1 : ℕ) : ℝ)| ≤ ε := by
      intro ε hε
      have hcl_abs : Tendsto (fun k => |jointLimitClock (N k + 1) (K' k ω).word|)
          atTop (𝓝 0) := by
        simpa only [abs_zero] using hclock_lim.abs
      have hcl : ∀ᶠ k in atTop, |jointLimitClock (N k + 1) (K' k ω).word| < ε :=
        hcl_abs.eventually (eventually_lt_nhds hε)
      have hzpos : ∀ᶠ k in atTop, 0 < zeroCount (K' k ω).word (N k + 1) :=
        hzero.eventually (eventually_gt_atTop 0)
      filter_upwards [hcl, hzpos] with k hck hzk
      intro b hb
      unfold jointLimitClock at hck
      rw [ite_eq_right (Nat.ne_of_gt hzk)] at hck
      have hsup := abs_lt.mp hck
      have hle : |(zeroCount (K' k ω).word b : ℝ) /
            (zeroCount (K' k ω).word (N k + 1) : ℝ) -
          (b : ℝ) / ((N k + 1 : ℕ) : ℝ)| ≤
          (Finset.range (N k + 1 + 1)).sup' Finset.nonempty_range_add_one
            (fun b => |(zeroCount (K' k ω).word b : ℝ) /
              (zeroCount (K' k ω).word (N k + 1) : ℝ) - (b : ℝ) / ((N k + 1 : ℕ) : ℝ)|) :=
        Finset.le_sup' (f := fun b => |(zeroCount (K' k ω).word b : ℝ) /
          (zeroCount (K' k ω).word (N k + 1) : ℝ) - (b : ℝ) / ((N k + 1 : ℕ) : ℝ)|)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))
      exact le_of_lt (lt_of_le_of_lt hle hsup.2)
    have hd : ∀ k, (K' k ω).IsCornerDist (jointLimitCornerD (K' k ω)) := by
      intro k
      apply jointLimitCornerD_spec
      rw [hKsize k]
      exact Nat.succ_le_succ (hNge1 k)
    obtain ⟨hps, hinner, hsep, hspace⟩ :=
      TreeCode.limit (f := f) (z := z) (c := c) hregω
        (M := fun k => N k + 1) (r := r) (t := fun k => K' k ω)
        (d := fun k => jointLimitCornerD (K' k ω)) hMtop hr' hKsize hd hpath hz hc hclock hzero
    have houter := jointLimit_outer_bound (N := N) hNtop (r := r) hr'
      (t := fun k => K' k ω) (d := jointLimitCornerD) (m := m) hm hd_m hz hc
    refine ⟨⟨?_, ?_, ?_⟩, hspace⟩
    · simpa only [pE, c] using hps
    · intro s t hst
      let m₁ : ℝ := sInf (z '' Icc s t)
      let m₂ : ℝ := sInf (z '' (Iic s ∪ Ici t))
      have hK1 : IsCompact (Icc s t) := isCompact_Icc
      have hne1 : (Icc s t).Nonempty := ⟨s, le_rfl, hst⟩
      obtain ⟨x₁, -, hx₁val, hx₁le⟩ := hK1.exists_sInf_image_eq_and_le hne1 z.continuous.continuousOn
      have h1 : c (s, t) ≤ z s + z t - 2 * m₁ :=
        hinner s t hst m₁ (by
          intro v hv
          rw [show m₁ = z x₁ from hx₁val]
          exact hx₁le v hv)
      have hK2 : IsCompact (Iic s ∪ Ici t) :=
        (isClosed_Iic.union isClosed_Ici).isCompact
      have hne2 : (Iic s ∪ Ici t).Nonempty := ⟨s, Or.inl le_rfl⟩
      obtain ⟨x₂, -, hx₂val, hx₂le⟩ := hK2.exists_sInf_image_eq_and_le hne2 z.continuous.continuousOn
      have h2 : c (s, t) ≤ z s + z t - 2 * m₂ :=
        houter s t hst m₂ (by
          intro v hv
          rw [show m₂ = z x₂ from hx₂val]
          exact hx₂le v hv)
      have hmin : min (z s + z t - 2 * m₁) (z s + z t - 2 * m₂) =
          z s + z t - 2 * max m₁ m₂ := by
        rcases le_total m₁ m₂ with h | h
        · rw [max_eq_right h, min_eq_right (by linarith)]
        · rw [max_eq_left h, min_eq_left (by linarith)]
      calc
        c (s, t) ≤ min (z s + z t - 2 * m₁) (z s + z t - 2 * m₂) := le_min h1 h2
        _ = z s + z t - 2 * max m₁ m₂ := hmin
    · simpa only [pE, f, z, c] using hsep

  have hYgood : ∀ᵐ ω ∂(volume : Measure unitInterval),
      pE (Y' ω).1 ∧ Tendsto (fun k => (K' k ω).space (r k)) atTop
        (𝓝 (codeSpace (Y' ω).1.2)) := by
    filter_upwards [hgood'_ae] with ω hω
    exact hstep ω hω
  have hΛp : ∀ᵐ x ∂(Λ : Measure MapCode), pE x := by
    have h1 : ∀ᵐ ω ∂(volume : Measure unitInterval), pE ((Y' ω).1) :=
      hYgood.mono (fun _ h => h.1)
    have h2 := jointLimit_ae_of_ae_map (μ := (volume : Measure unitInterval))
      (f := fun ω : unitInterval => (Y' ω).1) (measurable_fst.comp hY'meas) h1
    rwa [hY'fst] at h2
  have hYspace : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun k => (K' k ω).space (r k)) atTop (𝓝 (codeSpace (Y' ω).1.2)) :=
    hYgood.mono (fun _ h => h.2)

  -- Convergence of the rescaled maps.
  let Z : ℕ → unitInterval → MeasuredGHSpace.{0} := fun k ω => (K' k ω).space (r k)
  let Zlim : unitInterval → MeasuredGHSpace.{0} := fun ω => codeSpace ((Y' ω).1.2)
  have hZmeas : ∀ k, Measurable (Z k) := by
    intro k
    exact (measurable_of_countable (fun t : TreeCode => TreeCode.space (r k) t)).comp (hK'meas k)
  have hZlim_meas : Measurable Zlim := by
    have hproj : Measurable (fun ω : unitInterval => (Y' ω).1.2) :=
      measurable_snd.comp (measurable_fst.comp hY'meas)
    exact measurable_codeSpace.comp hproj
  have hdist_space := tendstoInDistribution_of_ae_tendsto
    (X := Z) (Z := Zlim) (μ' := (volume : Measure unitInterval)) (l := atTop)
    (fun k => (hZmeas k).aemeasurable) hZlim_meas.aemeasurable hYspace
  have hZlaw (k : ℕ) : (volume : Measure unitInterval).map (Z k) =
      (rescaledMapLaw (μ k) (r k) (hr k) : Measure MeasuredGHSpace.{0}) := by
    have h1 : (volume : Measure unitInterval).map (Z k) =
        ((volume : Measure unitInterval).map (K' k)).map (fun t : TreeCode => TreeCode.space (r k) t) := by
      rw [Measure.map_map (measurable_of_countable _) (hK'meas k)]
      rfl
    rw [h1, hK'law k]
    have h2 : (jointTreeLaw μ k).map (fun t : TreeCode => TreeCode.space (r k) t) =
        (μ k).map (fun m => TreeCode.space (r k) m.treeCode) := by
      change ((μ k).map PointedMap.treeCode).map (fun t : TreeCode => TreeCode.space (r k) t) = _
      rw [Measure.map_map (measurable_of_countable _) Measurable.of_discrete]
      rfl
    rw [h2, ← hrescaled k (r k) (hr k)]
  have hZlim_law : (volume : Measure unitInterval).map Zlim =
      (Λ : Measure MapCode).map (fun x => codeSpace x.2) := by
    have h1 : (volume : Measure unitInterval).map Zlim =
        ((volume : Measure unitInterval).map (fun ω : unitInterval => (Y' ω).1)).map
          (fun x : MapCode => codeSpace x.2) := by
      have hg : Measurable (fun x : MapCode => codeSpace x.2) :=
        measurable_codeSpace.comp measurable_snd
      have hmeas : Measurable (fun ω : unitInterval => (Y' ω).1) :=
        measurable_fst.comp hY'meas
      change Measure.map ((fun x : MapCode => codeSpace x.2) ∘
          (fun ω : unitInterval => (Y' ω).1)) (volume : Measure unitInterval) = _
      rw [← Measure.map_map hg hmeas]
    rw [h1, hY'fst]
  have hconv_rescaled : Tendsto
      (fun k => rescaledMapLaw (μ k) (r k) (hr k)) atTop
      (𝓝 (Λ.map fun x => codeSpace x.2)) := by
    have h := hdist_space.tendsto
    have hEqFun : (fun k => (⟨(volume : Measure unitInterval).map (Z k), inferInstance⟩ :
        ProbabilityMeasure MeasuredGHSpace.{0})) =
        fun k => rescaledMapLaw (μ k) (r k) (hr k) := by
      funext k
      apply ProbabilityMeasure.toMeasure_injective
      exact hZlaw k
    have hEqLim : (⟨(volume : Measure unitInterval).map Zlim, inferInstance⟩ :
        ProbabilityMeasure MeasuredGHSpace.{0}) =
        Λ.map (fun x : MapCode => codeSpace x.2) := by
      apply ProbabilityMeasure.toMeasure_injective
      exact hZlim_law
    rw [hEqFun, hEqLim] at h
    exact h
  refine ⟨hΛfst, hΛp, hconv_rescaled⟩

/-- Existence and properties of the joint limits of the rescaled path, labels and distances. -/
theorem jointMapLimit_properties (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)] (hμ : ∀ k, DependsOnFaceDegrees (μ k)) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hr' : Tendsto r atTop atTop) (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode),
      StrictMono χ ∧ IsJointMapLimit μ r (φ ∘ χ) Λ) ∧
    ∀ (φ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode), IsJointMapLimit μ r φ Λ →
      IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) ((Λ : Measure MapCode).map Prod.fst) ∧
      (∀ᵐ x ∂(Λ : Measure MapCode), x.2 ∈ pseudometricCodes ∧
        (∀ s t : I, s ≤ t → x.2 (s, t) ≤ x.1.2 s + x.1.2 t -
          2 * max (sInf (x.1.2 '' Icc s t)) (sInf (x.1.2 '' (Iic s ∪ Ici t)))) ∧
        Separates x.1.1 x.1.2 fun s t => x.2 (s, t)) ∧
      Tendsto (fun j => rescaledMapLaw (μ (φ j)) (r (φ j)) (hr (φ j))) atTop
        (𝓝 (Λ.map fun x => codeSpace x.2)) := by
  obtain ⟨L, hLp, hL⟩ := exists_isLabelledLaw_excursion hT hX hint hQ
  refine (letI : IsProbabilityMeasure L := hLp
    ?_)
  have hsubseq : ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode), StrictMono χ ∧
        IsJointMapLimit μ r (φ ∘ χ) Λ := by
    intro φ hφ
    have hN' : StrictMono (N ∘ φ) := hN.comp hφ
    obtain ⟨χ, Λ, hχ, hlim⟩ := jointMapLimit_exists_subseq hT hX hint hQ hL hN'
      (fun j => μ (φ j)) (fun j => hμ (φ j)) (fun j => hr (φ j))
      (hr'.comp hφ.tendsto_atTop) (hB.comp hφ.tendsto_atTop)
    exact ⟨χ, Λ, hχ, hφ.comp hχ, hlim⟩
  refine ⟨hsubseq, ?_⟩
  intro φ Λ hΛ
  obtain ⟨hφ, hlim⟩ := hΛ
  have hN' : StrictMono (N ∘ φ) := hN.comp hφ
  obtain ⟨hΛfst, hΛp, hconv⟩ := jointMapLimit_of_tendsto hT hX hint hQ hL hN'
    (fun j => μ (φ j)) (fun j => hμ (φ j)) (fun j => hr (φ j))
    (hr'.comp hφ.tendsto_atTop) (hB.comp hφ.tendsto_atTop) hlim
  exact ⟨by rwa [hΛfst], hΛp, hconv⟩

end LevyMaps
