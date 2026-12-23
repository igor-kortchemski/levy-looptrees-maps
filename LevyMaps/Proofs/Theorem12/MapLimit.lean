module

public import LevyMaps.Proofs.Theorem12.CornerDist
public import LevyMaps.Proofs.Theorem12.TreeCodeLaw
public import LevyMaps.Proofs.Theorem12.TreeCodeLimit
public import LevyMaps.Proofs.Theorem12.TreeCodeTight
public import LevyMaps.Proofs.Theorem12.RotatedPaths
public import LevyMaps.Proofs.Theorem12.BridgeClock
public import LevyMaps.Proofs.Theorem12.CodeSpace
public import LevyMaps.Proofs.Theorem12.LabelLimit
public import LevyMaps.Proofs.Theorem12.MapCorners
public import LevyMaps.Proofs.Theorem12.MapWordLaw
public import LevyMaps.Proofs.Theorem12.Separation
public import LevyMaps.Proofs.Theorem12.AnalyticMeasurable
public import BGW.Skorokhod.PolishTightness
public import BGW.Probability.SkorokhodLift
public import BGW.Skorokhod.VervaatMeasurable
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Subsequential limits of random maps, with their coding
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
open scoped unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}



/-! ### General auxiliary lemmas -/

private lemma mapLimit_pi_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν] :
    (μ.prod ν).map Prod.fst = μ := by
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma mapLimit_labelledWord_fst {M : ℕ} (ν : Measure (Fin M → ℕ)) [IsProbabilityMeasure ν] :
    (labelledWordLaw ν minIndex).map Prod.fst = arrangedLaw ν := by
  change (((arrangedLaw ν) ⊗ₘ labelKernel minIndex)).map Prod.fst = arrangedLaw ν
  exact Measure.fst_compProd _ _

/-- A tightness consequence of weak convergence of probability measures. -/
private lemma mapLimit_isTightMeasureSet_range_of_tendsto_prob {E : Type*}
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

/-- Tightness of a family of product laws from tightness of their marginals. -/
private lemma mapLimit_isTightMeasureSet_prod {α β : Type*}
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

/-- Almost every point of the image of a law satisfies a property that holds almost surely on the
source, provided the target is a metrizable Borel space. -/
private lemma mapLimit_ae_of_ae_map {α β : Type*} [TopologicalSpace α] [PolishSpace α]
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

/-- A property that holds almost surely for the image of a law holds almost surely for the source. -/
private lemma mapLimit_ae_of_ae_map_target {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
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

/-- Portmanteau consequence: if a sequence of probability measures converges weakly and the measures
of a fixed open set tend to zero, then the limit measure gives the open set measure zero. -/
private lemma mapLimit_measure_open_eq_zero_of_tendsto_prob {S : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] [HasOuterApproxClosed S]
    {P : ℕ → ProbabilityMeasure S} {Q : ProbabilityMeasure S} {U : Set S}
    (hP : Tendsto P atTop (𝓝 Q)) (hU : IsOpen U)
    (h0 : ∀ η > 0, ∀ᶠ j in atTop, (P j : Measure S) U ≤ ENNReal.ofReal η) :
    (Q : Measure S) U = 0 := by
  have hlim : (Q : Measure S) U ≤ liminf (fun j => (P j : Measure S) U) atTop :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP hU
  have hle : ∀ η : ℝ, 0 < η → (Q : Measure S) U ≤ ENNReal.ofReal η := by
    intro η hη
    refine hlim.trans (liminf_le_of_frequently_le' ?_)
    exact (h0 η hη).frequently
  apply le_antisymm _ zero_le
  refine ENNReal.le_of_forall_pos_le_add ?_
  intro ε hε _
  simpa using hle (ε : ℝ) (by exact_mod_cast hε)

/-- Almost surely the limiting law of a labelled excursion is a regular excursion. -/
private lemma mapLimit_ae_regularExcursion_L (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure L]
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L) :
    ∀ᵐ p ∂L, RegularExcursion p.1 := by
  have hQreg : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), RegularExcursion (vervaatD f) :=
    IsBridgeLaw.ae_regularExcursion hT hX hint hQ
  let Bad : Set (D 1 ℝ) := {f | ¬ RegularExcursion (vervaatD f)}
  let G : Set (D 1 ℝ) := (toMeasurable (Q : Measure (D 1 ℝ)) Bad)ᶜ
  have hGsub : ∀ f ∈ G, RegularExcursion (vervaatD f) := by
    intro f hf
    by_contra hbad
    exact hf (subset_toMeasurable (Q : Measure (D 1 ℝ)) Bad hbad)
  have hGmeas : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hG0 : (Q : Measure (D 1 ℝ)) Gᶜ = 0 := by
    have hEq : Gᶜ = toMeasurable (Q : Measure (D 1 ℝ)) Bad := by simp [G]
    rw [hEq, measure_toMeasurable]
    exact ae_iff.mp hQreg
  let R : Measure (D 1 ℝ) := (Q : Measure (D 1 ℝ)).map vervaatD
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
  change L {p : D 1 ℝ × C(I, ℝ) | ¬ RegularExcursion p.1} = 0
  have hsub : {p : D 1 ℝ × C(I, ℝ) | ¬ RegularExcursion p.1} ⊆
      Prod.fst ⁻¹' Sᶜ := by
    intro p hp hmem
    obtain ⟨f, hfG, hfeq⟩ := hmem
    exact hp (hfeq ▸ hGsub f hfG)
  exact measure_mono_null hsub hL0


/-! ### The observation functions -/

/-- A choice of corner distances for a labelled tree. -/
private noncomputable def mapLimitCornerD (t : TreeCode) : ℕ → ℕ → ℕ :=
  if h : 2 ≤ t.size then Classical.choose (TreeCode.exists_isCornerDist t h) else fun _ _ => 0

private lemma mapLimitCornerD_spec (t : TreeCode) (ht : 2 ≤ t.size) :
    t.IsCornerDist (mapLimitCornerD t) := by
  simp only [mapLimitCornerD, dite_eq_left ht]
  exact Classical.choose_spec (TreeCode.exists_isCornerDist t ht)

/-- The path component of the observation of a tree. -/
private noncomputable def mapLimitObsPath (M : ℕ) (r : ℝ) (t : TreeCode) : D 1 ℝ :=
  wordPath M r t.word

/-- The label component of the observation of a tree. -/
private noncomputable def mapLimitObsLabel (M : ℕ) (r : ℝ) (t : TreeCode) : C(I, ℝ) :=
  gridPath M fun i => (t.label i : ℝ) / √(2 * r)

/-- The distance-matrix component of the observation of a tree. -/
private noncomputable def mapLimitObsMat (M : ℕ) (r : ℝ) (t : TreeCode) : C(I × I, ℝ) :=
  gridMatrix M fun i l => (mapLimitCornerD t i l : ℝ) / √(2 * r)

/-- The leaf-clock component, set to `0` when there is no leaf. -/
private noncomputable def mapLimitObsClock (M : ℕ) (k : ℕ → ℕ) : ℝ :=
  if zeroCount k M = 0 then 0
  else (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one fun b =>
    |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|

/-- The reciprocal of one plus the number of leaves. -/
private noncomputable def mapLimitObsInvZero (M : ℕ) (k : ℕ → ℕ) : ℝ :=
  1 / (1 + (zeroCount k M : ℝ))

private abbrev MapLimitE : Type := (D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)
private abbrev MapLimitS : Type := MapLimitE × (ℝ × ℝ)

private lemma mapLimit_polishSpace_E : PolishSpace MapLimitE :=
  letI : TopologicalSpace.SeparableSpace MapLimitE := inferInstance
  letI : TopologicalSpace.IsCompletelyMetrizableSpace MapLimitE := inferInstance
  inferInstance

private lemma mapLimit_polishSpace_S : PolishSpace MapLimitS :=
  letI : TopologicalSpace.SeparableSpace MapLimitS := inferInstance
  letI : TopologicalSpace.IsCompletelyMetrizableSpace MapLimitS := inferInstance
  inferInstance
private noncomputable def mapLimitObs1 (M : ℕ) (r : ℝ) (t : TreeCode) : D 1 ℝ × C(I, ℝ) :=
  (mapLimitObsPath M r t, mapLimitObsLabel M r t)

private noncomputable def mapLimitObsPair (M : ℕ) (r : ℝ) (t : TreeCode) : MapLimitE :=
  (mapLimitObs1 M r t, mapLimitObsMat M r t)

private noncomputable def mapLimitObs (M : ℕ) (r : ℝ) (t : TreeCode) : MapLimitS :=
  (mapLimitObsPair M r t, (mapLimitObsClock M t.word, mapLimitObsInvZero M t.word))

/-- The observation of a word together with its labels. -/
private noncomputable def mapLimitPathLabelObs (M : ℕ) (r : ℝ)
    (p : (ℕ → ℕ) × (ℕ → ℤ)) : D 1 ℝ × C(I, ℝ) :=
  (wordPath M r p.1, gridPath M fun i => (p.2 i : ℝ) / √(2 * r))

private abbrev mapLimitTrunc (M : ℕ) : (ℕ → ℤ) → (ℕ → ℤ) := fun L i => if i < M then L i else 0

private lemma mapLimit_measurable_eval_wordPath (n : ℕ) (r : ℝ) (t : I) :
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

private lemma mapLimit_measurable_wordPath (n : ℕ) (r : ℝ) :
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
    (mapLimit_measurable_eval_wordPath n r t).comap_le

private lemma mapLimit_measurable_pathLabelObs (M : ℕ) (r : ℝ) :
    Measurable (mapLimitPathLabelObs M r) := by
  have hw : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℤ) => wordPath M r p.1) :=
    (mapLimit_measurable_wordPath M r).comp measurable_fst
  have hlab : Measurable (fun p : (ℕ → ℕ) × (ℕ → ℤ) =>
      gridPath M (fun i => (p.2 i : ℝ) / √(2 * r))) := by
    have h1 : Measurable (fun L : ℕ → ℤ => fun i : ℕ => (L i : ℝ) / √(2 * r)) := by
      apply measurable_pi_iff.mpr
      intro i
      exact (Measurable.of_discrete (f := fun z : ℤ => (z : ℝ) / √(2 * r))).comp
        (measurable_pi_apply i)
    exact (measurable_gridPath M).comp (h1.comp measurable_snd)
  exact hw.prodMk hlab

private lemma mapLimit_measurable_trunc (M : ℕ) :
    Measurable (mapLimitTrunc M) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i < M
  · simp only [mapLimitTrunc, hi, ite_true]
    exact measurable_pi_apply i
  · simp only [mapLimitTrunc, hi, ite_false]
    exact measurable_const

private lemma mapLimit_measurable_rotatedWord (M : ℕ) :
    Measurable (fun q : (Fin M → ℕ) × Equiv.Perm (Fin M) => rotatedWord minIndex q) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_of_countable (fun q : (Fin M → ℕ) × Equiv.Perm (Fin M) =>
    rotatedWord minIndex q i)

private lemma mapLimit_measurable_pi (M : ℕ) :
    Measurable (fun w : (((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) =>
      (rotatedWord minIndex w.1, mapLimitTrunc M w.2)) := by
  have hrot : Measurable (fun w : (((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) =>
      rotatedWord minIndex w.1) :=
    (mapLimit_measurable_rotatedWord M).comp measurable_fst
  have htr : Measurable (fun w : (((Fin M → ℕ) × Equiv.Perm (Fin M)) × (ℕ → ℤ)) =>
      mapLimitTrunc M w.2) :=
    (mapLimit_measurable_trunc M).comp measurable_snd
  exact hrot.prodMk htr

private lemma mapLimit_measurable_zeroCount (b : ℕ) :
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

private def mapLimitBadWordSet (M K : ℕ) (ε : ℝ) : Set (ℕ → ℕ) :=
  {k | zeroCount k M ≤ K ∨ ∃ b ≤ M,
    ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|}

private lemma mapLimit_measurable_badWordSet (M K : ℕ) (ε : ℝ) :
    MeasurableSet {k : ℕ → ℕ | zeroCount k M ≤ K ∨
      ∃ b ≤ M, ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
  have hzM : Measurable (fun k : ℕ → ℕ => (zeroCount k M : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp (mapLimit_measurable_zeroCount M)
  have h1 : MeasurableSet {k : ℕ → ℕ | zeroCount k M ≤ K} := by
    change MeasurableSet ((fun k : ℕ → ℕ => zeroCount k M) ⁻¹' {n : ℕ | n ≤ K})
    exact (mapLimit_measurable_zeroCount M) MeasurableSet.of_discrete
  have h2 : MeasurableSet {k : ℕ → ℕ | ∃ b ≤ M,
      ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
    have hfin : ∀ b : ℕ, MeasurableSet {k : ℕ → ℕ |
        ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
      intro b
      have hb : Measurable (fun k : ℕ → ℕ => (zeroCount k b : ℝ)) :=
        (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp (mapLimit_measurable_zeroCount b)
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

private lemma mapLimit_zeroCount_mono (k : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    zeroCount k a ≤ zeroCount k b := by
  unfold zeroCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 h, hi.2⟩

private lemma mapLimit_clock_mem_Icc (M : ℕ) (hM : 0 < M) (k : ℕ → ℕ) :
    0 ≤ mapLimitObsClock M k ∧ mapLimitObsClock M k ≤ 1 := by
  unfold mapLimitObsClock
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
          exact_mod_cast mapLimit_zeroCount_mono k hbM
      have h2 : (b : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_le_one hMpos]
          exact_mod_cast hbM
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma mapLimit_invZero_mem_Icc (M : ℕ) (k : ℕ → ℕ) :
    0 ≤ mapLimitObsInvZero M k ∧ mapLimitObsInvZero M k ≤ 1 := by
  unfold mapLimitObsInvZero
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (zeroCount k M : ℝ) := Nat.cast_nonneg _
    linarith

private lemma mapLimit_clock_gt_subset_badTree {M : ℕ} {ε : ℝ} (hε : 0 < ε) :
    {t : TreeCode | ε < mapLimitObsClock M t.word} ⊆
      {t : TreeCode | zeroCount t.word M ≤ 0 ∨
        ∃ b ≤ M, ε < |(zeroCount t.word b : ℝ) / (zeroCount t.word M : ℝ) -
          (b : ℝ) / (M : ℝ)|} := by
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  by_cases hz : zeroCount t.word M = 0
  · have hclock : mapLimitObsClock M t.word = 0 := by simp [mapLimitObsClock, hz]
    rw [hclock] at ht
    linarith
  · right
    unfold mapLimitObsClock at ht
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

private lemma mapLimit_invZero_gt_subset_badTree {M : ℕ} {ε : ℝ} (hε : 0 < ε) :
    {t : TreeCode | ε < mapLimitObsInvZero M t.word} ⊆
      {t : TreeCode | zeroCount t.word M ≤ ⌈1 / ε⌉₊ ∨
        ∃ b ≤ M, ε < |(zeroCount t.word b : ℝ) / (zeroCount t.word M : ℝ) -
          (b : ℝ) / (M : ℝ)|} := by
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  left
  unfold mapLimitObsInvZero at ht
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

private lemma mapLimit_tendsto_nat_of_tendsto_one_div_add {a : ℕ → ℕ}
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

/-- From random maps as in Theorem 1.2, one can extract a subsequence that converges in law to a space coded by
a random function `c` on the square, defined jointly with the excursion `e` of `X` and its labels `z`, such that
almost surely `c` is a pseudo-distance, bounded by `z s + z t - 2 min z` over `[s,t]`, and satisfies the
separation property. -/
theorem exists_subseq_tendsto_codeSpace (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure L]
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, DependsOnFaceDegrees (μ k)) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))), StrictMono χ ∧
      (Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))).map Prod.fst = L ∧
      (∀ᵐ x ∂(Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))), x.2 ∈ pseudometricCodes ∧
        (∀ s t : I, s ≤ t → ∀ m : ℝ, (∀ u ∈ Icc s t, m ≤ x.1.2 u) → x.2 (s, t) ≤ x.1.2 s + x.1.2 t - 2 * m) ∧
        Separates x.1.1 x.1.2 fun s t => x.2 (s, t)) ∧
      Tendsto (fun j => rescaledMapLaw (μ (χ j)) (r (χ j)) (hr (χ j))) atTop
        (𝓝 (Λ.map fun x => codeSpace x.2)) := by
  classical
  -- Step 0: shift the subsequence index.
  let N' : ℕ → ℕ := fun j => N (j + 1)
  let μ' : ∀ j, Measure (PointedMap (N' j)) := fun j => μ (j + 1)
  let r' : ℕ → ℝ := fun j => r (j + 1)
  let M : ℕ → ℕ := fun j => N' j + 1
  have hN'ge1 : ∀ j, 1 ≤ N' j := by
    intro j
    change 1 ≤ N (j + 1)
    have hlt : N 0 < N (j + 1) := hN (Nat.succ_pos j)
    omega
  have hN'strict : StrictMono N' := fun i j hij => hN (Nat.succ_lt_succ hij)
  have hNtop : Tendsto N' atTop atTop := hN'strict.tendsto_atTop
  have hMtop : Tendsto M atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_succ (N' j)) hNtop
  have hμ' : ∀ j, DependsOnFaceDegrees (μ' j) := fun j => hμ (j + 1)
  have hrpos' : ∀ j, 0 < r' j := fun j => hr (j + 1)
  have hrtop' : Tendsto r' atTop atTop := hr'.comp (tendsto_add_atTop_nat 1)
  have hB' : Tendsto (fun j => bridgePathLaw (μ' j) (r' j)) atTop (𝓝 Q) :=
    hB.comp (tendsto_add_atTop_nat 1)

  -- Step 1: laws of the coding words and of the random trees.
  have htree : ∀ j : ℕ, ∃ (ν : Measure (Fin (M j) → ℕ)) (ρ : Measure TreeCode),
      IsProbabilityMeasure ν ∧ IsProbabilityMeasure ρ ∧
      (∀ᵐ x ∂ν, ∑ i, x i + 1 = M j) ∧
      (∀ rr : ℝ, (bridgePathLaw (μ' j) rr : Measure _) =
        (arrangedLaw ν).map fun ω =>
          bridgePath (N' j) rr fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) ∧
      (∀ᵐ t ∂ρ, t.size = M j) ∧
      (∀ (rr : ℝ) (hrr : 0 < rr),
        (rescaledMapLaw (μ' j) rr hrr : Measure _) = ρ.map (TreeCode.space rr)) ∧
      (ρ.map fun t => (t.word, t.label)) = (labelledWordLaw ν minIndex).map
        (fun w => (rotatedWord minIndex w.1, fun i => if i < M j then w.2 i else 0)) ∧
      ∀ᵐ w ∂labelledWordLaw ν minIndex, w.2 (M j) = 0 := by
    intro j
    have h := DependsOnFaceDegrees.exists_treeCodeLaw (hN'ge1 j) (μ' j) (hμ' j)
    simpa only [M, μ'] using h
  choose ν ρ hνprob hρprob hsum hbridge hsize hrescaled hjoint hzero using htree
  refine (letI : ∀ j, IsProbabilityMeasure (ν j) := hνprob
    letI : ∀ j, IsProbabilityMeasure (ρ j) := hρprob
    letI : PolishSpace MapLimitS := mapLimit_polishSpace_S
    letI : PolishSpace MapLimitE := mapLimit_polishSpace_E
    ?_)
  have hjoint' (j : ℕ) : (ρ j).map (fun t : TreeCode => (t.word, t.label)) =
      (labelledWordLaw (ν j) minIndex).map
        (fun w => (rotatedWord minIndex w.1, mapLimitTrunc (M j) w.2)) := by
    simpa only [mapLimitTrunc] using hjoint j

  have hdist_bridge : TendstoInDistribution
      (fun j (ω : (Fin (M j) → ℕ) × Equiv.Perm (Fin (M j))) =>
        bridgePath (N' j) (r' j) (fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1))
      atTop (fun f : D 1 ℝ => f) (fun j => arrangedLaw (ν j)) (Q : Measure (D 1 ℝ)) := by
    refine ⟨fun j => (measurable_of_countable _).aemeasurable, measurable_id.aemeasurable, ?_⟩
    have hcongr : (fun j => bridgePathLaw (μ' j) (r' j)) = fun j =>
        (⟨(arrangedLaw (ν j)).map (fun ω => bridgePath (N' j) (r' j)
          (fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)), inferInstance⟩ :
          ProbabilityMeasure (D 1 ℝ)) := by
      funext j
      apply ProbabilityMeasure.toMeasure_injective
      simpa only [ProbabilityMeasure.coe_mk] using hbridge j (r' j)
    rw [hcongr] at hB'
    have hQmap : (⟨(Q : Measure (D 1 ℝ)).map (fun f : D 1 ℝ => f), inferInstance⟩ :
        ProbabilityMeasure (D 1 ℝ)) = Q := by
      apply ProbabilityMeasure.toMeasure_injective
      simp
    rw [hQmap]
    exact hB'

  obtain ⟨h_arr, h_bdd, h_rot⟩ :=
    IsBridgeLaw.tendstoInDistribution_rotatedPaths hT hX hint hQ hNtop hrpos' hrtop'
      (by simpa only [M] using hsum) hdist_bridge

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
      (fun j (w : (((Fin (M j) → ℕ) × Equiv.Perm (Fin (M j))) × (ℕ → ℤ))) =>
        (wordPath (M j) (r' j) (rotatedWord minIndex w.1),
         gridPath (M j) fun i => (w.2 i : ℝ) / √(2 * r' j)))
      atTop (fun p : D 1 ℝ × C(I, ℝ) => p)
      (fun j => labelledWordLaw (ν j) minIndex) L := by
    apply tendstoInDistribution_wordLabels (N := M) (r := r') (ν := ν)
      (Q := (Q : Measure (D 1 ℝ)).map vervaatD) hMtop hrtop'
      (by simpa only [M] using hsum) h_bdd (fun j => @minIndex (M j))
    · rw [ae_map_iff measurable_vervaatD.aemeasurable measurableSet_noNegJump]
      exact IsBridgeLaw.ae_noNegJump_vervaatD hT hX hint hQ
    · simpa only [M] using h_rot
    · exact hL

  -- Transfer the joint law of the word and its labels to the law of the tree.
  have h_trunc_eq (j : ℕ) :
      ∀ᵐ w ∂labelledWordLaw (ν j) minIndex,
        mapLimitPathLabelObs (M j) (r' j)
          (rotatedWord minIndex w.1, mapLimitTrunc (M j) w.2) =
        mapLimitPathLabelObs (M j) (r' j) (rotatedWord minIndex w.1, w.2) := by
    filter_upwards [hzero j] with w hw
    have hgrid : gridPath (M j) (fun i =>
          ((mapLimitTrunc (M j) w.2 i : ℤ) : ℝ) / √(2 * r' j)) =
        gridPath (M j) (fun i => (w.2 i : ℝ) / √(2 * r' j)) := by
      apply ContinuousMap.ext
      intro t
      change (∑ i ∈ Finset.range (M j + 1),
          gridWeight (M j) i t * (((mapLimitTrunc (M j) w.2 i : ℤ) : ℝ) / √(2 * r' j))) =
        (∑ i ∈ Finset.range (M j + 1),
          gridWeight (M j) i t * ((w.2 i : ℝ) / √(2 * r' j)))
      apply Finset.sum_congr rfl
      intro i hi
      have hval : mapLimitTrunc (M j) w.2 i = w.2 i := by
        by_cases hlt : i < M j
        · simp [mapLimitTrunc, hlt]
        · have hiM : i < M j + 1 := Finset.mem_range.mp hi
          have hieq : i = M j := by omega
          subst hieq
          simp [mapLimitTrunc, hw]
      rw [hval]
    exact Prod.ext rfl hgrid

  have h_obs1_eq (j : ℕ) :
      (ρ j).map (mapLimitObs1 (M j) (r' j)) =
      (labelledWordLaw (ν j) minIndex).map
        (fun w => mapLimitPathLabelObs (M j) (r' j) (rotatedWord minIndex w.1, w.2)) := by
    calc
      (ρ j).map (mapLimitObs1 (M j) (r' j))
          = ((ρ j).map (fun t : TreeCode => (t.word, t.label))).map
              (mapLimitPathLabelObs (M j) (r' j)) := by
            rw [Measure.map_map (mapLimit_measurable_pathLabelObs (M j) (r' j))
              (measurable_of_countable _)]
            rfl
      _ = ((labelledWordLaw (ν j) minIndex).map
              (fun w => (rotatedWord minIndex w.1, mapLimitTrunc (M j) w.2))).map
              (mapLimitPathLabelObs (M j) (r' j)) := by rw [hjoint' j]
      _ = (labelledWordLaw (ν j) minIndex).map
              (fun w => mapLimitPathLabelObs (M j) (r' j)
                (rotatedWord minIndex w.1, mapLimitTrunc (M j) w.2)) := by
            rw [Measure.map_map (mapLimit_measurable_pathLabelObs (M j) (r' j))
              (mapLimit_measurable_pi (M j))]
            rfl
      _ = (labelledWordLaw (ν j) minIndex).map
              (fun w => mapLimitPathLabelObs (M j) (r' j)
                (rotatedWord minIndex w.1, w.2)) :=
            Measure.map_congr (h_trunc_eq j)

  have h_obs1_dist : TendstoInDistribution
      (fun j (t : TreeCode) => mapLimitObs1 (M j) (r' j) t) atTop
      (fun p : D 1 ℝ × C(I, ℝ) => p) (fun j => ρ j) L := by
    refine ⟨fun j => (measurable_of_countable _).aemeasurable, measurable_id.aemeasurable, ?_⟩
    have hlaw (j : ℕ) : (⟨(labelledWordLaw (ν j) minIndex).map
        (fun w => (wordPath (M j) (r' j) (rotatedWord minIndex w.1),
          gridPath (M j) fun i => (w.2 i : ℝ) / √(2 * r' j))), inferInstance⟩ :
        ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) =
        ⟨(ρ j).map (mapLimitObs1 (M j) (r' j)), inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      exact (h_obs1_eq j).symm
    have ht := h_labels_dist.tendsto
    exact Filter.Tendsto.congr (fun j => hlaw j) ht

  let Lp : ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) := ⟨L, inferInstance⟩
  have h_obs1_conv : Tendsto
      (fun j => (⟨(ρ j).map (mapLimitObs1 (M j) (r' j)), inferInstance⟩ :
        ProbabilityMeasure (D 1 ℝ × C(I, ℝ)))) atTop
      (@nhds (ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) inferInstance Lp) := by
    have ht := h_obs1_dist.tendsto
    have hlim : (⟨(L : Measure (D 1 ℝ × C(I, ℝ))).map (fun p => p), inferInstance⟩ :
        ProbabilityMeasure (D 1 ℝ × C(I, ℝ))) = Lp := by
      apply ProbabilityMeasure.toMeasure_injective
      simp [Lp, ProbabilityMeasure.coe_mk]
    rwa [hlim] at ht

  have htight_obs1 : IsTightMeasureSet
      (range fun j => (ρ j).map (mapLimitObs1 (M j) (r' j))) := by
    let : MetricSpace (D 1 ℝ) := TopologicalSpace.completelyMetrizableMetric _
    let : CompleteSpace (D 1 ℝ) := TopologicalSpace.complete_completelyMetrizableMetric _
    have h := mapLimit_isTightMeasureSet_range_of_tendsto_prob h_obs1_conv
    simpa only [ProbabilityMeasure.coe_mk] using h

  have htight_labels : IsTightMeasureSet
      (range fun j => (ρ j).map fun t =>
        gridPath (M j) fun i => (t.label i : ℝ) / √(2 * r' j)) := by
    have himg := IsTightMeasureSet.map htight_obs1 (f := Prod.snd) continuous_snd
    have hset : range (fun j => (ρ j).map fun t =>
          gridPath (M j) fun i => (t.label i : ℝ) / √(2 * r' j)) =
        Measure.map Prod.snd '' range (fun j => (ρ j).map (mapLimitObs1 (M j) (r' j))) := by
      ext μ
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨(ρ j).map (mapLimitObs1 (M j) (r' j)), ⟨j, rfl⟩, ?_⟩
        rw [Measure.map_map continuous_snd.measurable (measurable_of_countable _)]
        rfl
      · rintro ⟨ν, ⟨j, rfl⟩, rfl⟩
        refine ⟨j, ?_⟩
        rw [Measure.map_map continuous_snd.measurable (measurable_of_countable _)]
        rfl
    rw [hset]
    exact himg

  -- Step 2: tightness of the distance matrices.
  have htight_C : IsTightMeasureSet
      (range fun j => (ρ j).map fun t =>
        gridMatrix (M j) fun i l => (mapLimitCornerD t i l : ℝ) / √(2 * r' j)) :=
    TreeCode.isTightMeasureSet_cornerDist hMtop hrtop' hsize
      (fun t ht => mapLimitCornerD_spec t ht) htight_labels

  let Ppair : ℕ → Measure MapLimitE := fun j =>
    (ρ j).map (mapLimitObsPair (M j) (r' j))
  have hPpair_fst (j : ℕ) : (Ppair j).map Prod.fst =
      (ρ j).map (mapLimitObs1 (M j) (r' j)) := by
    change ((ρ j).map (mapLimitObsPair (M j) (r' j))).map Prod.fst = _
    rw [Measure.map_map measurable_fst (measurable_of_countable _)]
    rfl
  have hPpair_snd (j : ℕ) : (Ppair j).map Prod.snd =
      (ρ j).map (fun t => gridMatrix (M j) fun i l =>
        (mapLimitCornerD t i l : ℝ) / √(2 * r' j)) := by
    change ((ρ j).map (mapLimitObsPair (M j) (r' j))).map Prod.snd = _
    rw [Measure.map_map measurable_snd (measurable_of_countable _)]
    rfl
  have htight_pair : IsTightMeasureSet (range Ppair) := by
    apply mapLimit_isTightMeasureSet_prod
    · simpa only [hPpair_fst] using htight_obs1
    · simpa only [hPpair_snd] using htight_C

  let Pclock : ℕ → Measure (ℝ × ℝ) := fun j =>
    (ρ j).map (fun t : TreeCode =>
      (mapLimitObsClock (M j) t.word, mapLimitObsInvZero (M j) t.word))
  have htight_clock : IsTightMeasureSet (range Pclock) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, ?_, ?_⟩
    · exact isCompact_Icc.prod isCompact_Icc
    · rintro μ ⟨j, rfl⟩
      change ((ρ j).map (fun t : TreeCode =>
        (mapLimitObsClock (M j) t.word, mapLimitObsInvZero (M j) t.word)))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ ≤ ε
      have hmeasK : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        measurableSet_Icc.prod measurableSet_Icc
      rw [Measure.map_apply (measurable_of_countable _) hmeasK.compl]
      have hempty : (fun t : TreeCode =>
          (mapLimitObsClock (M j) t.word, mapLimitObsInvZero (M j) t.word)) ⁻¹'
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, Set.mem_Icc,
          Set.mem_empty_iff_false]
        constructor
        · intro ht
          exact ht ⟨mapLimit_clock_mem_Icc (M j) (Nat.succ_pos (N' j)) t.word,
            mapLimit_invZero_mem_Icc (M j) t.word⟩
        · intro ht
          exact ht.elim
      rw [hempty, measure_empty]
      exact zero_le

  let Pfull : ℕ → Measure MapLimitS := fun j =>
    (ρ j).map (mapLimitObs (M j) (r' j))
  have htight_full : IsTightMeasureSet (range Pfull) := by
    apply mapLimit_isTightMeasureSet_prod
    · have hfst (j : ℕ) : (Pfull j).map Prod.fst = Ppair j := by
        change ((ρ j).map (mapLimitObs (M j) (r' j))).map Prod.fst = _
        rw [Measure.map_map measurable_fst (measurable_of_countable _)]
        rfl
      simpa only [hfst] using htight_pair
    · have hsnd (j : ℕ) : (Pfull j).map Prod.snd = Pclock j := by
        change ((ρ j).map (mapLimitObs (M j) (r' j))).map Prod.snd = _
        rw [Measure.map_map measurable_snd (measurable_of_countable _)]
        rfl
      simpa only [hsnd] using htight_clock

  -- Step 3: leaf clocks tend to zero.
  have badTree_eq (j K : ℕ) (ε : ℝ) :
      (ρ j) {t : TreeCode | t.word ∈ mapLimitBadWordSet (M j) K ε} =
      (arrangedLaw (ν j)) {ω | rotatedWord minIndex ω ∈ mapLimitBadWordSet (M j) K ε} := by
    have hmeas : MeasurableSet (mapLimitBadWordSet (M j) K ε) :=
      mapLimit_measurable_badWordSet (M j) K ε
    have hwordlaw : (ρ j).map TreeCode.word =
        (arrangedLaw (ν j)).map (fun ω => rotatedWord minIndex ω) := by
      have h1 : (ρ j).map TreeCode.word =
          ((ρ j).map (fun t : TreeCode => (t.word, t.label))).map Prod.fst := by
        rw [Measure.map_map measurable_fst (measurable_of_countable _)]
        rfl
      have h2 : ((labelledWordLaw (ν j) minIndex).map
          (fun w => (rotatedWord minIndex w.1, mapLimitTrunc (M j) w.2))).map Prod.fst =
          (arrangedLaw (ν j)).map (fun ω => rotatedWord minIndex ω) := by
        rw [Measure.map_map measurable_fst (mapLimit_measurable_pi (M j))]
        have hcomp := Measure.map_map (μ := labelledWordLaw (ν j) minIndex)
          (mapLimit_measurable_rotatedWord (M j)) measurable_fst
        rw [mapLimit_labelledWord_fst] at hcomp
        exact hcomp.symm
      calc
        (ρ j).map TreeCode.word =
            ((ρ j).map (fun t : TreeCode => (t.word, t.label))).map Prod.fst := h1
        _ = ((labelledWordLaw (ν j) minIndex).map
              (fun w => (rotatedWord minIndex w.1, mapLimitTrunc (M j) w.2))).map Prod.fst := by
              rw [hjoint j]
        _ = (arrangedLaw (ν j)).map (fun ω => rotatedWord minIndex ω) := h2
    have hpre1 : (ρ j) (TreeCode.word ⁻¹' mapLimitBadWordSet (M j) K ε) =
        ((ρ j).map TreeCode.word) (mapLimitBadWordSet (M j) K ε) :=
      (Measure.map_apply (measurable_of_countable _) hmeas).symm
    have hpre2 : (arrangedLaw (ν j))
          ((fun ω : (Fin (M j) → ℕ) × Equiv.Perm (Fin (M j)) => rotatedWord minIndex ω) ⁻¹'
            mapLimitBadWordSet (M j) K ε) =
        ((arrangedLaw (ν j)).map (fun ω => rotatedWord minIndex ω))
          (mapLimitBadWordSet (M j) K ε) :=
      (Measure.map_apply (mapLimit_measurable_rotatedWord (M j)) hmeas).symm
    calc
      (ρ j) {t : TreeCode | t.word ∈ mapLimitBadWordSet (M j) K ε}
          = (ρ j) (TreeCode.word ⁻¹' mapLimitBadWordSet (M j) K ε) := rfl
      _ = ((ρ j).map TreeCode.word) (mapLimitBadWordSet (M j) K ε) := hpre1
      _ = ((arrangedLaw (ν j)).map (fun ω => rotatedWord minIndex ω))
            (mapLimitBadWordSet (M j) K ε) := by rw [hwordlaw]
      _ = (arrangedLaw (ν j))
            ((fun ω : (Fin (M j) → ℕ) × Equiv.Perm (Fin (M j)) =>
              rotatedWord minIndex ω) ⁻¹' mapLimitBadWordSet (M j) K ε) := hpre2.symm
      _ = (arrangedLaw (ν j)) {ω | rotatedWord minIndex ω ∈ mapLimitBadWordSet (M j) K ε} := rfl

  have h_clock_prob : ∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ j in atTop,
      (ρ j) {t : TreeCode | ε < mapLimitObsClock (M j) t.word} ≤ ENNReal.ofReal η := by
    intro ε η hε hη
    have hbad := eventually_measure_zeroCount_le (N := M) (r := r') (ν := ν)
      hrtop' (by simpa only [M] using hsum) hQne h_arr (fun j => @minIndex (M j)) 0 hε hη
    filter_upwards [hbad] with j hj
    have hj' : (arrangedLaw (ν j)) {ω | rotatedWord minIndex ω ∈
        mapLimitBadWordSet (M j) 0 ε} ≤ ENNReal.ofReal η := by
      simpa only [mapLimitBadWordSet, Set.mem_ofPred_eq] using hj
    calc
      (ρ j) {t : TreeCode | ε < mapLimitObsClock (M j) t.word}
          ≤ (ρ j) {t : TreeCode | t.word ∈ mapLimitBadWordSet (M j) 0 ε} :=
            measure_mono (fun t ht => mapLimit_clock_gt_subset_badTree hε ht)
      _ = (arrangedLaw (ν j)) {ω | rotatedWord minIndex ω ∈
            mapLimitBadWordSet (M j) 0 ε} := badTree_eq j 0 ε
      _ ≤ ENNReal.ofReal η := hj'

  have h_inv_prob : ∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ j in atTop,
      (ρ j) {t : TreeCode | ε < mapLimitObsInvZero (M j) t.word} ≤ ENNReal.ofReal η := by
    intro ε η hε hη
    have hbad := eventually_measure_zeroCount_le (N := M) (r := r') (ν := ν)
      hrtop' (by simpa only [M] using hsum) hQne h_arr (fun j => @minIndex (M j))
      ⌈1 / ε⌉₊ hε hη
    filter_upwards [hbad] with j hj
    have hj' : (arrangedLaw (ν j)) {ω | rotatedWord minIndex ω ∈
        mapLimitBadWordSet (M j) ⌈1 / ε⌉₊ ε} ≤ ENNReal.ofReal η := by
      simpa only [mapLimitBadWordSet, Set.mem_ofPred_eq] using hj
    calc
      (ρ j) {t : TreeCode | ε < mapLimitObsInvZero (M j) t.word}
          ≤ (ρ j) {t : TreeCode | t.word ∈ mapLimitBadWordSet (M j) ⌈1 / ε⌉₊ ε} :=
            measure_mono (fun t ht => mapLimit_invZero_gt_subset_badTree hε ht)
      _ = (arrangedLaw (ν j)) {ω | rotatedWord minIndex ω ∈
            mapLimitBadWordSet (M j) ⌈1 / ε⌉₊ ε} := badTree_eq j ⌈1 / ε⌉₊ ε
      _ ≤ ENNReal.ofReal η := hj'

  -- Step 4: extraction of a subsequence.
  let Pfull_prob : ℕ → ProbabilityMeasure MapLimitS := fun j =>
    ⟨Pfull j, inferInstance⟩
  have htight_full_prob : IsTightMeasureSet
      {((μ : ProbabilityMeasure MapLimitS) : Measure MapLimitS) | μ ∈ range Pfull_prob} := by
    have hset : {((μ : ProbabilityMeasure MapLimitS) : Measure MapLimitS) | μ ∈ range Pfull_prob} =
        range Pfull := by
      ext x
      constructor
      · rintro ⟨μ, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨Pfull_prob j, ⟨j, rfl⟩, rfl⟩
    rw [hset]
    exact htight_full
  have hKcompact : IsCompact (closure (range Pfull_prob)) :=
    isCompact_closure_of_isTightMeasureSet htight_full_prob
  obtain ⟨Qtilde, -, χ, hχ, hQlim⟩ := hKcompact.tendsto_subseq
    (fun j => subset_closure (Set.mem_range_self j))

  have hPfull_clock_apply (j : ℕ) (ε : ℝ) :
      (Pfull j) {s : MapLimitS | ε < s.2.1} =
      (ρ j) {t : TreeCode | ε < mapLimitObsClock (M j) t.word} := by
    have hmeasU : MeasurableSet {s : MapLimitS | ε < s.2.1} :=
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
    change ((ρ j).map (mapLimitObs (M j) (r' j))) {s : MapLimitS | ε < s.2.1} = _
    rw [Measure.map_apply (measurable_of_countable _) hmeasU]
    rfl

  have hPfull_inv_apply (j : ℕ) (ε : ℝ) :
      (Pfull j) {s : MapLimitS | ε < s.2.2} =
      (ρ j) {t : TreeCode | ε < mapLimitObsInvZero (M j) t.word} := by
    have hmeasU : MeasurableSet {s : MapLimitS | ε < s.2.2} :=
      (isOpen_lt continuous_const (by fun_prop)).measurableSet
    change ((ρ j).map (mapLimitObs (M j) (r' j))) {s : MapLimitS | ε < s.2.2} = _
    rw [Measure.map_apply (measurable_of_countable _) hmeasU]
    rfl

  have hQtilde_clock_pos : ∀ ε : ℝ, 0 < ε →
      (Qtilde : Measure MapLimitS) {s : MapLimitS | ε < s.2.1} = 0 := by
    intro ε hε
    apply mapLimit_measure_open_eq_zero_of_tendsto_prob hQlim
      (isOpen_lt continuous_const (by fun_prop))
    intro η hη
    have h := hχ.tendsto_atTop.eventually (h_clock_prob ε η hε hη)
    filter_upwards [h] with j hj
    change (Pfull (χ j)) {s : MapLimitS | ε < s.2.1} ≤ ENNReal.ofReal η
    rw [hPfull_clock_apply]
    exact hj

  have hPfull_clock_neg (j : ℕ) : (Pfull j) {s : MapLimitS | s.2.1 < 0} = 0 := by
    have hmeasU : MeasurableSet {s : MapLimitS | s.2.1 < 0} :=
      (isOpen_lt (by fun_prop) continuous_const).measurableSet
    change ((ρ j).map (mapLimitObs (M j) (r' j))) {s : MapLimitS | s.2.1 < 0} = 0
    rw [Measure.map_apply (measurable_of_countable _) hmeasU]
    have hempty : (mapLimitObs (M j) (r' j)) ⁻¹' {s : MapLimitS | s.2.1 < 0} = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hlt
      change mapLimitObsClock (M j) t.word < 0 at hlt
      have hc := mapLimit_clock_mem_Icc (M j) (Nat.succ_pos (N' j)) t.word
      linarith [hc.1]
    rw [hempty, measure_empty]

  have hQtilde_clock_neg : (Qtilde : Measure MapLimitS) {s : MapLimitS | s.2.1 < 0} = 0 := by
    apply mapLimit_measure_open_eq_zero_of_tendsto_prob hQlim
      (isOpen_lt (by fun_prop) continuous_const)
    intro η hη
    filter_upwards [] with j
    change (Pfull (χ j)) {s : MapLimitS | s.2.1 < 0} ≤ ENNReal.ofReal η
    rw [hPfull_clock_neg (χ j)]
    exact zero_le

  have hQtilde_clock0 : (Qtilde : Measure MapLimitS) {s : MapLimitS | s.2.1 ≠ 0} = 0 := by
    have hpos : (Qtilde : Measure MapLimitS) {s : MapLimitS | 0 < s.2.1} = 0 := by
      have hU0 : ∀ n : ℕ,
          (Qtilde : Measure MapLimitS) {s : MapLimitS | 1 / ((n : ℝ) + 1) < s.2.1} = 0 := by
        intro n
        have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact hQtilde_clock_pos _ hε
      have hset : {s : MapLimitS | 0 < s.2.1} =
          ⋃ n : ℕ, {s : MapLimitS | 1 / ((n : ℝ) + 1) < s.2.1} := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hs
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs
          exact ⟨n, by simpa only [Nat.cast_add, Nat.cast_one] using hn⟩
        · rintro ⟨n, hn⟩
          have hpos' : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      rw [hset]
      exact measure_iUnion_null hU0
    have hset : {s : MapLimitS | s.2.1 ≠ 0} =
        {s : MapLimitS | s.2.1 < 0} ∪ {s : MapLimitS | 0 < s.2.1} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro hs
        rcases lt_or_gt_of_ne hs with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h) <;> intro h0 <;> linarith
    rw [hset]
    exact measure_union_null hQtilde_clock_neg hpos

  have hQtilde_inv_pos : ∀ ε : ℝ, 0 < ε →
      (Qtilde : Measure MapLimitS) {s : MapLimitS | ε < s.2.2} = 0 := by
    intro ε hε
    apply mapLimit_measure_open_eq_zero_of_tendsto_prob hQlim
      (isOpen_lt continuous_const (by fun_prop))
    intro η hη
    have h := hχ.tendsto_atTop.eventually (h_inv_prob ε η hε hη)
    filter_upwards [h] with j hj
    change (Pfull (χ j)) {s : MapLimitS | ε < s.2.2} ≤ ENNReal.ofReal η
    rw [hPfull_inv_apply]
    exact hj

  have hPfull_inv_neg (j : ℕ) : (Pfull j) {s : MapLimitS | s.2.2 < 0} = 0 := by
    have hmeasU : MeasurableSet {s : MapLimitS | s.2.2 < 0} :=
      (isOpen_lt (by fun_prop) continuous_const).measurableSet
    change ((ρ j).map (mapLimitObs (M j) (r' j))) {s : MapLimitS | s.2.2 < 0} = 0
    rw [Measure.map_apply (measurable_of_countable _) hmeasU]
    have hempty : (mapLimitObs (M j) (r' j)) ⁻¹' {s : MapLimitS | s.2.2 < 0} = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hlt
      change mapLimitObsInvZero (M j) t.word < 0 at hlt
      have hi := mapLimit_invZero_mem_Icc (M j) t.word
      linarith [hi.1]
    rw [hempty, measure_empty]

  have hQtilde_inv_neg : (Qtilde : Measure MapLimitS) {s : MapLimitS | s.2.2 < 0} = 0 := by
    apply mapLimit_measure_open_eq_zero_of_tendsto_prob hQlim
      (isOpen_lt (by fun_prop) continuous_const)
    intro η hη
    filter_upwards [] with j
    change (Pfull (χ j)) {s : MapLimitS | s.2.2 < 0} ≤ ENNReal.ofReal η
    rw [hPfull_inv_neg (χ j)]
    exact zero_le

  have hQtilde_inv0 : (Qtilde : Measure MapLimitS) {s : MapLimitS | s.2.2 ≠ 0} = 0 := by
    have hpos : (Qtilde : Measure MapLimitS) {s : MapLimitS | 0 < s.2.2} = 0 := by
      have hU0 : ∀ n : ℕ,
          (Qtilde : Measure MapLimitS) {s : MapLimitS | 1 / ((n : ℝ) + 1) < s.2.2} = 0 := by
        intro n
        have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact hQtilde_inv_pos _ hε
      have hset : {s : MapLimitS | 0 < s.2.2} =
          ⋃ n : ℕ, {s : MapLimitS | 1 / ((n : ℝ) + 1) < s.2.2} := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro hs
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hs
          exact ⟨n, by simpa only [Nat.cast_add, Nat.cast_one] using hn⟩
        · rintro ⟨n, hn⟩
          have hpos' : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
      rw [hset]
      exact measure_iUnion_null hU0
    have hset : {s : MapLimitS | s.2.2 ≠ 0} =
        {s : MapLimitS | s.2.2 < 0} ∪ {s : MapLimitS | 0 < s.2.2} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro hs
        rcases lt_or_gt_of_ne hs with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h) <;> intro h0 <;> linarith
    rw [hset]
    exact measure_union_null hQtilde_inv_neg hpos

  have hQtilde_zero : ∀ᵐ s ∂(Qtilde : Measure MapLimitS), s.2 = (0, 0) := by
    rw [ae_iff]
    have hsub : {s : MapLimitS | ¬ s.2 = (0, 0)} ⊆
        {s : MapLimitS | s.2.1 ≠ 0} ∪ {s : MapLimitS | s.2.2 ≠ 0} := by
      intro s hs
      by_contra hmem
      apply hs
      apply Prod.ext
      · by_contra h1
        exact hmem (Or.inl h1)
      · by_contra h2
        exact hmem (Or.inr h2)
    exact measure_mono_null hsub (measure_union_null hQtilde_clock0 hQtilde_inv0)

  -- First marginal of the limit and the regularity of the excursion.
  have hπ0_cont : Continuous (fun s : MapLimitS => s.1.1) := by fun_prop
  have hπ0_meas : Measurable (fun s : MapLimitS => s.1.1) := hπ0_cont.measurable
  have hQtilde_fst : (Qtilde : Measure MapLimitS).map (fun s : MapLimitS => s.1.1) = L := by
    have h1 : Tendsto (fun j => (Pfull_prob (χ j)).map (fun s : MapLimitS => s.1.1)) atTop
        (𝓝 (Qtilde.map (fun s : MapLimitS => s.1.1))) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hQlim hπ0_cont
    have h2 : Tendsto (fun j => (Pfull_prob (χ j)).map (fun s : MapLimitS => s.1.1)) atTop
        (𝓝 Lp) := by
      have hconv := h_obs1_conv.comp hχ.tendsto_atTop
      refine Filter.Tendsto.congr (fun j => ?_) hconv
      apply ProbabilityMeasure.toMeasure_injective
      change (ρ (χ j)).map (mapLimitObs1 (M (χ j)) (r' (χ j))) =
        Measure.map (fun s : MapLimitS => s.1.1) (Pfull (χ j))
      change (ρ (χ j)).map (mapLimitObs1 (M (χ j)) (r' (χ j))) =
        Measure.map (fun s : MapLimitS => s.1.1)
          ((ρ (χ j)).map (mapLimitObs (M (χ j)) (r' (χ j))))
      rw [Measure.map_map hπ0_meas (measurable_of_countable _)]
      rfl
    have heq : Qtilde.map (fun s : MapLimitS => s.1.1) = Lp :=
      tendsto_nhds_unique h1 h2
    have := congrArg (fun μ : ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) =>
      (μ : Measure (D 1 ℝ × C(I, ℝ)))) heq
    simpa only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk, Lp] using this

  let Λ : ProbabilityMeasure MapLimitE := Qtilde.map (fun s : MapLimitS => s.1)
  have hΛfst : (Λ : Measure MapLimitE).map Prod.fst = L := by
    change ((Qtilde : Measure MapLimitS).map (fun s : MapLimitS => s.1)).map Prod.fst = L
    rw [Measure.map_map measurable_fst (by fun_prop : Measurable (fun s : MapLimitS => s.1))]
    simpa only [Function.comp_def] using hQtilde_fst

  have hLreg : ∀ᵐ p ∂L, RegularExcursion p.1 :=
    mapLimit_ae_regularExcursion_L hT hX hint hQ hL
  have hQreg : ∀ᵐ s ∂(Qtilde : Measure MapLimitS), RegularExcursion s.1.1.1 := by
    have hLreg' : ∀ᵐ p ∂((Qtilde : Measure MapLimitS).map (fun s : MapLimitS => s.1.1)),
        RegularExcursion p.1 := by
      rwa [hQtilde_fst]
    exact mapLimit_ae_of_ae_map_target hπ0_meas hLreg'

  -- Step 5: coupling with random trees.
  have h_lift := BGW.Probability.exists_tendsto_ae_observed_lift
    (C := TreeCode) (S := MapLimitS)
    (fun j => (⟨ρ (χ j), inferInstance⟩ : ProbabilityMeasure TreeCode))
    (fun j => mapLimitObs (M (χ j)) (r' (χ j)))
    (fun j => measurable_of_countable _)
    Qtilde
    (by
      have hfun : (fun n : ℕ => ProbabilityMeasure.map
          (⟨ρ (χ n), inferInstance⟩ : ProbabilityMeasure TreeCode)
          (mapLimitObs (M (χ n)) (r' (χ n)))) = Pfull_prob ∘ χ := by
        funext n
        apply ProbabilityMeasure.toMeasure_injective
        rfl
      rw [hfun]
      exact hQlim)
  obtain ⟨K, X, Y, hKmeas, hXmeas, hYmeas, hLaw, hYlaw, hconv_ae⟩ := h_lift

  have hKlaw (j : ℕ) : Measure.map (K j) (volume : Measure unitInterval) = ρ (χ j) := by
    have h := congrArg (fun μ : Measure (TreeCode × MapLimitS) => μ.map Prod.fst) (hLaw j)
    have hleft : (Measure.map (fun ω => (K j ω, X j ω)) (volume : Measure unitInterval)).map
          Prod.fst = Measure.map (K j) (volume : Measure unitInterval) := by
      rw [Measure.map_map measurable_fst ((hKmeas j).prodMk (hXmeas j))]
      rfl
    have hright : (Measure.map (fun c : TreeCode =>
          (c, mapLimitObs (M (χ j)) (r' (χ j)) c))
        (⟨ρ (χ j), inferInstance⟩ : ProbabilityMeasure TreeCode) :
          Measure (TreeCode × MapLimitS)).map Prod.fst = (ρ (χ j) : Measure TreeCode) := by
      change Measure.map Prod.fst (Measure.map (fun c : TreeCode =>
        (c, mapLimitObs (M (χ j)) (r' (χ j)) c)) (ρ (χ j))) =
          (ρ (χ j) : Measure TreeCode)
      have hf : Measurable (fun c : TreeCode =>
          (c, mapLimitObs (M (χ j)) (r' (χ j)) c)) := by
        simpa only [id_eq] using (measurable_id.prodMk
          (measurable_of_countable (f := fun t : TreeCode =>
            mapLimitObs (M (χ j)) (r' (χ j)) t)) :
          Measurable (fun c : TreeCode =>
            (id c, mapLimitObs (M (χ j)) (r' (χ j)) c)))
      rw [Measure.map_map measurable_fst hf]
      have hid : (Prod.fst ∘ fun c : TreeCode =>
          (c, mapLimitObs (M (χ j)) (r' (χ j)) c)) = id := by
        funext c
        rfl
      rw [hid, Measure.map_id]
    exact hleft.symm.trans (h.trans hright)

  have hsizeK : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ j, (K j ω).size = M (χ j) := by
    rw [ae_all_iff]
    intro j
    have hzero_set : (ρ (χ j)) {t : TreeCode | t.size ≠ M (χ j)} = 0 := by
      have h := hsize (χ j)
      rwa [ae_iff] at h
    have hmap : (Measure.map (K j) (volume : Measure unitInterval))
        {t : TreeCode | t.size ≠ M (χ j)} = 0 := by
      rw [hKlaw j]
      exact hzero_set
    have hmeas : MeasurableSet {t : TreeCode | t.size ≠ M (χ j)} := MeasurableSet.of_discrete
    rw [Measure.map_apply (hKmeas j) hmeas] at hmap
    exact hmap

  have hYzero : ∀ᵐ ω ∂(volume : Measure unitInterval), (Y ω).2 = (0, 0) := by
    have h := hQtilde_zero
    rw [← hYlaw] at h
    exact mapLimit_ae_of_ae_map_target hYmeas h

  have hYreg : ∀ᵐ ω ∂(volume : Measure unitInterval),
      RegularExcursion (Y ω).1.1.1 := by
    have h := hQreg
    rw [← hYlaw] at h
    exact mapLimit_ae_of_ae_map_target hYmeas h

  let good : Set unitInterval :=
    {ω | (∀ j, X j ω = mapLimitObs (M (χ j)) (r' (χ j)) (K j ω)) ∧
      Tendsto (fun j => X j ω) atTop (𝓝 (Y ω)) ∧
      (∀ j, (K j ω).size = M (χ j)) ∧
      (Y ω).2 = (0, 0) ∧ RegularExcursion (Y ω).1.1.1}
  have hgood_ae : ∀ᵐ ω ∂(volume : Measure unitInterval), good ω := by
    filter_upwards [hconv_ae, hsizeK, hYzero, hYreg] with ω hc hs hz hr
    exact ⟨hc.1, hc.2, hs, hz, hr⟩

  -- Step 6: pointwise application of the deterministic limit theorem.
  let pE : MapLimitE → Prop := fun x =>
    x.2 ∈ pseudometricCodes ∧
      (∀ s t : I, s ≤ t → ∀ m : ℝ, (∀ u ∈ Icc s t, m ≤ x.1.2 u) →
        x.2 (s, t) ≤ x.1.2 s + x.1.2 t - 2 * m) ∧
      Separates x.1.1 x.1.2 (fun s t => x.2 (s, t))

  have hstep (ω : unitInterval) (hω : good ω) :
      pE (Y ω).1 ∧ Tendsto (fun j => (K j ω).space (r' (χ j))) atTop
        (𝓝 (codeSpace (Y ω).1.2)) := by
    obtain ⟨hXeq, hXlim, hKsize, hY2, hYreg_ω⟩ := hω
    let f : D 1 ℝ := (Y ω).1.1.1
    let z : C(I, ℝ) := (Y ω).1.1.2
    let c : C(I × I, ℝ) := (Y ω).1.2
    have hpath : Tendsto (fun j => wordPath (M (χ j)) (r' (χ j)) (K j ω).word) atTop
        (𝓝 f) := by
      have hproj : Tendsto (fun j => (X j ω).1.1.1) atTop (𝓝 f) :=
        ((by fun_prop : Continuous (fun s : MapLimitS => s.1.1.1)).tendsto (Y ω)).comp hXlim
      refine hproj.congr (fun j => ?_)
      rw [hXeq j]
      rfl
    have hz : Tendsto (fun j => gridPath (M (χ j)) fun i =>
        ((K j ω).label i : ℝ) / √(2 * r' (χ j))) atTop (𝓝 z) := by
      have hproj : Tendsto (fun j => (X j ω).1.1.2) atTop (𝓝 z) :=
        ((by fun_prop : Continuous (fun s : MapLimitS => s.1.1.2)).tendsto (Y ω)).comp hXlim
      refine hproj.congr (fun j => ?_)
      rw [hXeq j]
      rfl
    have hc : Tendsto (fun j => gridMatrix (M (χ j)) fun i l =>
        (mapLimitCornerD (K j ω) i l : ℝ) / √(2 * r' (χ j))) atTop (𝓝 c) := by
      have hproj : Tendsto (fun j => (X j ω).1.2) atTop (𝓝 c) :=
        ((by fun_prop : Continuous (fun s : MapLimitS => s.1.2)).tendsto (Y ω)).comp hXlim
      refine hproj.congr (fun j => ?_)
      rw [hXeq j]
      rfl
    have hclock_lim : Tendsto (fun j => mapLimitObsClock (M (χ j)) (K j ω).word) atTop
        (𝓝 0) := by
      have hproj : Tendsto (fun j => (X j ω).2.1) atTop (𝓝 ((Y ω).2).1) :=
        ((by fun_prop : Continuous (fun s : MapLimitS => s.2.1)).tendsto (Y ω)).comp hXlim
      have hY21 : (Y ω).2.1 = 0 := by rw [hY2]
      rw [hY21] at hproj
      refine hproj.congr (fun j => ?_)
      rw [hXeq j]
      rfl
    have hinv_lim : Tendsto (fun j => mapLimitObsInvZero (M (χ j)) (K j ω).word) atTop
        (𝓝 0) := by
      have hproj : Tendsto (fun j => (X j ω).2.2) atTop (𝓝 ((Y ω).2).2) :=
        ((by fun_prop : Continuous (fun s : MapLimitS => s.2.2)).tendsto (Y ω)).comp hXlim
      have hY22 : (Y ω).2.2 = 0 := by rw [hY2]
      rw [hY22] at hproj
      refine hproj.congr (fun j => ?_)
      rw [hXeq j]
      rfl
    have hzero : Tendsto (fun j => zeroCount (K j ω).word (M (χ j))) atTop atTop := by
      apply mapLimit_tendsto_nat_of_tendsto_one_div_add
        (a := fun j => zeroCount (K j ω).word (M (χ j)))
      simpa only [mapLimitObsInvZero] using hinv_lim
    have hclock : ∀ ε > 0, ∀ᶠ j in atTop, ∀ b ≤ M (χ j),
        |(zeroCount (K j ω).word b : ℝ) / zeroCount (K j ω).word (M (χ j)) -
          b / M (χ j)| ≤ ε := by
      intro ε hε
      have hcl_abs : Tendsto (fun j =>
          |mapLimitObsClock (M (χ j)) (K j ω).word|) atTop (𝓝 0) := by
        simpa only [abs_zero] using hclock_lim.abs
      have hcl : ∀ᶠ j in atTop,
          |mapLimitObsClock (M (χ j)) (K j ω).word| < ε :=
        hcl_abs.eventually (eventually_lt_nhds hε)
      have hzpos : ∀ᶠ j in atTop, 0 < zeroCount (K j ω).word (M (χ j)) :=
        hzero.eventually (eventually_gt_atTop 0)
      filter_upwards [hcl, hzpos] with j hcj hzj
      intro b hb
      unfold mapLimitObsClock at hcj
      rw [ite_eq_right (Nat.ne_of_gt hzj)] at hcj
      have hsup := abs_lt.mp hcj
      have hle : |(zeroCount (K j ω).word b : ℝ) /
            (zeroCount (K j ω).word (M (χ j)) : ℝ) -
          (b : ℝ) / (M (χ j) : ℝ)| ≤
          (Finset.range (M (χ j) + 1)).sup' Finset.nonempty_range_add_one
            (fun b => |(zeroCount (K j ω).word b : ℝ) /
              (zeroCount (K j ω).word (M (χ j)) : ℝ) - (b : ℝ) / (M (χ j) : ℝ)|) :=
        Finset.le_sup' (f := fun b => |(zeroCount (K j ω).word b : ℝ) /
          (zeroCount (K j ω).word (M (χ j)) : ℝ) - (b : ℝ) / (M (χ j) : ℝ)|)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))
      have hbnd : |(zeroCount (K j ω).word b : ℝ) /
            (zeroCount (K j ω).word (M (χ j)) : ℝ) -
          (b : ℝ) / (M (χ j) : ℝ)| ≤ ε :=
        le_of_lt (lt_of_le_of_lt hle hsup.2)
      simpa using hbnd
    have hMsub : Tendsto (fun j => M (χ j)) atTop atTop := hMtop.comp hχ.tendsto_atTop
    have hrsub : Tendsto (fun j => r' (χ j)) atTop atTop := hrtop'.comp hχ.tendsto_atTop
    have hd : ∀ j, (K j ω).IsCornerDist (mapLimitCornerD (K j ω)) := by
      intro j
      apply mapLimitCornerD_spec
      have hsj := hKsize j
      have h2M : 2 ≤ M (χ j) := Nat.succ_le_succ (hN'ge1 (χ j))
      omega
    obtain ⟨hps, hbound, hsep, hspace⟩ :=
      TreeCode.limit (f := f) (z := z) (c := c) hYreg_ω
        (M := fun j => M (χ j)) (r := fun j => r' (χ j))
        (t := fun j => K j ω) (d := fun j => mapLimitCornerD (K j ω))
        hMsub hrsub hKsize hd hpath hz hc hclock hzero
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · simpa only [pE, c] using hps
      · intro s t hst m hm
        exact (by simpa only [pE, z, c] using hbound s t hst m hm)
      · simpa only [pE, f, z, c] using hsep
    · simpa only [c] using hspace

  have hYgood : ∀ᵐ ω ∂(volume : Measure unitInterval),
      pE (Y ω).1 ∧ Tendsto (fun j => (K j ω).space (r' (χ j))) atTop
        (𝓝 (codeSpace (Y ω).1.2)) := by
    filter_upwards [hgood_ae] with ω hω
    exact hstep ω hω
  have hYp : ∀ᵐ ω ∂(volume : Measure unitInterval), pE (Y ω).1 :=
    hYgood.mono (fun _ h => h.1)
  have hYspace : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun j => (K j ω).space (r' (χ j))) atTop
        (𝓝 (codeSpace (Y ω).1.2)) :=
    hYgood.mono (fun _ h => h.2)

  have hQpS : ∀ᵐ s ∂(Qtilde : Measure MapLimitS), pE s.1 := by
    have h := mapLimit_ae_of_ae_map (μ := (volume : Measure unitInterval)) hYmeas
      (p := fun s : MapLimitS => pE s.1) hYp
    rwa [hYlaw] at h

  have hΛp : ∀ᵐ x ∂(Λ : Measure MapLimitE), pE x := by
    have h := mapLimit_ae_of_ae_map (μ := (Qtilde : Measure MapLimitS))
      (f := fun s : MapLimitS => s.1) (by fun_prop) (p := pE)
      (by filter_upwards [hQpS] with s hs; exact hs)
    exact h

  -- Step 7: convergence of the rescaled maps in law.
  let Z : ℕ → unitInterval → MeasuredGHSpace.{0} :=
    fun j ω => (K j ω).space (r' (χ j))
  let Zlim : unitInterval → MeasuredGHSpace.{0} :=
    fun ω => codeSpace ((Y ω).1.2)
  have hZmeas : ∀ j, Measurable (Z j) := by
    intro j
    exact (measurable_of_countable (fun t : TreeCode => TreeCode.space (r' (χ j)) t)).comp
      (hKmeas j)
  have hZlim_meas : Measurable Zlim := by
    have hproj : Measurable (fun ω : unitInterval => (Y ω).1.2) :=
      (by fun_prop : Measurable (fun s : MapLimitS => s.1.2)).comp hYmeas
    exact measurable_codeSpace.comp hproj
  have hdist_space := tendstoInDistribution_of_ae_tendsto
    (X := Z) (Z := Zlim) (μ' := (volume : Measure unitInterval)) (l := atTop)
    (fun j => (hZmeas j).aemeasurable) hZlim_meas.aemeasurable hYspace

  have hZlaw (j : ℕ) : (volume : Measure unitInterval).map (Z j) =
      (rescaledMapLaw (μ (χ j + 1)) (r (χ j + 1)) (hr (χ j + 1)) :
        Measure MeasuredGHSpace.{0}) := by
    have h1 : (volume : Measure unitInterval).map (Z j) =
        ((volume : Measure unitInterval).map (K j)).map
          (fun t : TreeCode => TreeCode.space (r' (χ j)) t) := by
      rw [Measure.map_map (measurable_of_countable _) (hKmeas j)]
      rfl
    have h2 : (volume : Measure unitInterval).map (K j) = ρ (χ j) := hKlaw j
    have h3 : ((ρ (χ j)).map (fun t : TreeCode => TreeCode.space (r' (χ j)) t)) =
        (rescaledMapLaw (μ' (χ j)) (r' (χ j)) (hrpos' (χ j)) :
          Measure MeasuredGHSpace.{0}) :=
      (hrescaled (χ j) (r' (χ j)) (hrpos' (χ j))).symm
    calc
      (volume : Measure unitInterval).map (Z j) =
          ((volume : Measure unitInterval).map (K j)).map
            (fun t : TreeCode => TreeCode.space (r' (χ j)) t) := h1
      _ = ((ρ (χ j)).map (fun t : TreeCode => TreeCode.space (r' (χ j)) t)) := by rw [h2]
      _ = (rescaledMapLaw (μ (χ j + 1)) (r (χ j + 1)) (hr (χ j + 1)) :
            Measure MeasuredGHSpace.{0}) := by
            simpa only [μ', r'] using h3

  have hZlim_law : (volume : Measure unitInterval).map Zlim =
      (Λ.map (fun x : MapLimitE => codeSpace x.2) : Measure MeasuredGHSpace.{0}) := by
    have h1 : (volume : Measure unitInterval).map Zlim =
        ((volume : Measure unitInterval).map Y).map
          (fun s : MapLimitS => codeSpace s.1.2) := by
      have hg : Measurable (fun s : MapLimitS => codeSpace s.1.2) :=
        measurable_codeSpace.comp (by fun_prop : Measurable (fun s : MapLimitS => s.1.2))
      have hcomp := Measure.map_map (μ := (volume : Measure unitInterval)) hg hYmeas
      exact hcomp.symm
    have h2 : (volume : Measure unitInterval).map Y = Qtilde := hYlaw
    have h3 : (Qtilde : Measure MapLimitS).map (fun s : MapLimitS => codeSpace s.1.2) =
        ((Λ : Measure MapLimitE)).map (fun x : MapLimitE => codeSpace x.2) := by
      have hΛdef : (Λ : Measure MapLimitE) =
          (Qtilde : Measure MapLimitS).map (fun s : MapLimitS => s.1) := rfl
      rw [hΛdef]
      have hcomp := Measure.map_map (μ := (Qtilde : Measure MapLimitS))
        (measurable_codeSpace.comp measurable_snd)
        (by fun_prop : Measurable (fun s : MapLimitS => s.1))
      simpa only [Function.comp_def] using hcomp.symm
    calc
      (volume : Measure unitInterval).map Zlim =
          ((volume : Measure unitInterval).map Y).map
            (fun s : MapLimitS => codeSpace s.1.2) := h1
      _ = (Qtilde : Measure MapLimitS).map (fun s : MapLimitS => codeSpace s.1.2) := by rw [h2]
      _ = (Λ : Measure MapLimitE).map (fun x : MapLimitE => codeSpace x.2) := h3

  have hconv : Tendsto
      (fun j => rescaledMapLaw (μ (χ j + 1)) (r (χ j + 1)) (hr (χ j + 1))) atTop
      (𝓝 (Λ.map fun x => codeSpace x.2)) := by
    have h := hdist_space.tendsto
    have hEqFun : (fun j => (⟨(volume : Measure unitInterval).map (Z j), inferInstance⟩ :
        ProbabilityMeasure MeasuredGHSpace.{0})) =
        fun j => rescaledMapLaw (μ (χ j + 1)) (r (χ j + 1)) (hr (χ j + 1)) := by
      funext j
      apply ProbabilityMeasure.toMeasure_injective
      exact hZlaw j
    have hEqLim : (⟨(volume : Measure unitInterval).map Zlim, inferInstance⟩ :
        ProbabilityMeasure MeasuredGHSpace.{0}) =
        Λ.map (fun x : MapLimitE => codeSpace x.2) := by
      apply ProbabilityMeasure.toMeasure_injective
      exact hZlim_law
    rw [hEqFun, hEqLim] at h
    exact h

  refine ⟨fun j => χ j + 1, Λ, ?_, hΛfst, ?_, hconv⟩
  · exact fun i j hij => Nat.succ_lt_succ (hχ hij)
  · simpa only [pE] using hΛp

end LevyMaps
