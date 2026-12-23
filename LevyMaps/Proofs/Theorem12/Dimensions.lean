module

public import LevyMaps.Proofs.Theorem12.AnalyticMeasurable
public import LevyMaps.Proofs.Theorem12.IsometryDimension
public import LevyMaps.Proofs.Theorem12.LimitDimensions
public import LevyMaps.Proofs.Theorem12.MapLimit
public import LevyMaps.Proofs.Theorem62.LabelledLaw
public import BGW.Skorokhod.PolishTightness

/-!
# Proof of Theorem 1.2
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory BlumenthalGetoor BGW.Skorokhod BGW.MetricMeasure
open scoped NNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}

/-- Labels on the excursion exist. -/
theorem exists_isLabelledLaw_excursion (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∃ L : Measure (D 1 ℝ × C(I, ℝ)), IsProbabilityMeasure L ∧
      IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L := by
  obtain ⟨-, L, hL, -⟩ := labelledLooptree_spec_aux hT hX hint
    (Q := (Q : Measure (D 1 ℝ)).map vervaatD) (Or.inr (Or.inr ⟨Q, hQ, rfl⟩))
  refine ⟨L, ?_, hL⟩
  obtain ⟨κ, hκ, rfl, -⟩ := hL
  infer_instance

/-- An almost sure property of the points of a Polish space passes to the image of the law by a measurable map,
in the form: almost every point of the image has a good preimage. -/
theorem ae_map_exists_of_ae {α β : Type*} [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → β} (hf : Measurable f) {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ y ∂μ.map f, ∃ x, p x ∧ f x = y := by
  obtain ⟨G, hGp, hG, hGμ⟩ : ∃ G : Set α, G ⊆ {x | p x} ∧ MeasurableSet G ∧ μ Gᶜ = 0 := by
    refine ⟨(toMeasurable μ {x | ¬ p x})ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · intro x hx
      by_contra h
      exact hx (subset_toMeasurable _ _ h)
    · rw [compl_compl, measure_toMeasurable]
      exact hp
  have hnull : NullMeasurableSet (f '' G) (μ.map f) :=
    nullMeasurableSet_of_analyticSet (hG.analyticSet_image hf) _
  have h0 : (μ.map f) (f '' G)ᶜ = 0 := by
    rw [Measure.map_apply₀ hf.aemeasurable hnull.compl]
    refine measure_mono_null ?_ hGμ
    intro x hx hxG
    exact hx (mem_image_of_mem f hxG)
  have h1 : ∀ᵐ y ∂μ.map f, y ∈ f '' G := h0
  filter_upwards [h1] with y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, hGp hx, rfl⟩

theorem levyMap_dimensions_aux (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, DependsOnFaceDegrees (μ k)) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ν : ProbabilityMeasure MeasuredGHSpace.{0}}
    (hν : Tendsto (fun j => rescaledMapLaw (μ (φ j)) (r (φ j)) (hr (φ j))) atTop (𝓝 ν)) :
    ∀ᵐ M ∂(ν : Measure MeasuredGHSpace.{0}), ∀ E : CompactMeasuredSpace.{0},
      toMeasuredGHSpace E = M →
        (dimH (univ : Set E) : EReal) = (2 * lowerIndex T.psi : ℝ) ∧
        lowerMinkowskiDim (univ : Set E) = (2 * lowerIndex T.psi : ℝ) ∧
        packingDim (univ : Set E) = (2 * upperIndex T.psi : ℝ) ∧
        upperMinkowskiDim (univ : Set E) = (2 * upperIndex T.psi : ℝ) := by
  obtain ⟨L, hLp, hL⟩ := exists_isLabelledLaw_excursion hT hX hint hQ
  obtain ⟨χ, Λ, hχ, hΛ, hae, hlim⟩ := exists_subseq_tendsto_codeSpace hT hX hint hQ hL (hN.comp hφ)
    (fun k => μ (φ k)) (fun k => hμ (φ k)) (fun k => hr (φ k)) (hr'.comp hφ.tendsto_atTop)
    (hB.comp hφ.tendsto_atTop)
  have hνΛ : ν = Λ.map fun x => codeSpace x.2 :=
    tendsto_nhds_unique (hν.comp hχ.tendsto_atTop) hlim
  have hmeas : Measurable fun x : (D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ) => codeSpace x.2 :=
    measurable_codeSpace.comp measurable_snd
  have hdim := ae_of_ae_map measurable_fst.aemeasurable
    (hΛ.symm ▸ IsBridgeLaw.ae_dimensions_of_separates hT hX hint hQ hL)
  have hP1 : PolishSpace (D 1 ℝ × C(I, ℝ)) := inferInstance
  have hP2 : PolishSpace C(I × I, ℝ) := inferInstance
  have hgood := ae_map_exists_of_ae hmeas (hae.and hdim)
  rw [hνΛ]
  change ∀ᵐ M ∂((Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))).map fun x => codeSpace x.2), _
  filter_upwards [hgood] with M hM E hE
  obtain ⟨x, ⟨⟨hc, hbound, hsep⟩, hx⟩, hxM⟩ := hM
  have hd := hx (codePseudometric x.2 hc) hbound hsep
  rw [← hxM, codeSpace, dite_eq_left hc, MeasuredGHSpace.toMeasuredGHSpace_eq_iff] at hE
  obtain ⟨e, -⟩ := hE
  have hu : e.symm '' univ = univ := by rw [image_univ, e.symm.surjective.range_eq]
  rw [← hu, e.symm.dimH_image, lowerMinkowskiDim_image, packingDim_image, upperMinkowskiDim_image]
  exact hd

end LevyMaps
