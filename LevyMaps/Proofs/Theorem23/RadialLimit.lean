module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Statements.JointLimit
public import LevyMaps.Proofs.Theorem23.RadialCode
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Limit of the distances to the distinguished vertex
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical BoundedContinuousFunction

section DiscreteMaps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
  {N : ℕ → ℕ} {μ : ∀ k, Measure (PointedMap (N k))} [∀ k, IsProbabilityMeasure (μ k)]
  {r : ℕ → ℝ}

private noncomputable instance radialLimitPointedMapFinite (n : ℕ) :
    Finite (PointedMap n) :=
  BGW.RandomMaps.OrientedRootedPointedBipartiteMap.instFinite n

private noncomputable def radialCodeFstLaw {n : ℕ} (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] (r : ℝ) : ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) :=
  ⟨μ.map fun m => (m.code r).1, inferInstance⟩

private lemma radialLimit_sInf_range_sub_le_dist (z w : C(I, ℝ)) :
    sInf (Set.range z) - sInf (Set.range w) ≤ dist z w := by
  have hzmem : sInf (Set.range z) ∈ Set.range z :=
    (isCompact_range z.continuous).sInf_mem ⟨z 0, 0, rfl⟩
  have hwmem : sInf (Set.range w) ∈ Set.range w :=
    (isCompact_range w.continuous).sInf_mem ⟨w 0, 0, rfl⟩
  obtain ⟨tz, htz⟩ := hzmem
  obtain ⟨tw, htw⟩ := hwmem
  have hminz : z tz ≤ z tw := by
    rw [htz]
    exact csInf_le (isCompact_range z.continuous).bddBelow ⟨tw, rfl⟩
  calc
    sInf (Set.range z) - sInf (Set.range w) = z tz - w tw := by rw [htz, htw]
    _ ≤ z tw - w tw := by linarith
    _ ≤ |z tw - w tw| := le_abs_self _
    _ = dist (z tw) (w tw) := (Real.dist_eq _ _).symm
    _ ≤ dist z w := ContinuousMap.dist_apply_le_dist tw

private lemma radialLimit_abs_sInf_range_sub_le (z w : C(I, ℝ)) :
    |sInf (Set.range z) - sInf (Set.range w)| ≤ dist z w := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact radialLimit_sInf_range_sub_le_dist z w
  · simpa [dist_comm] using radialLimit_sInf_range_sub_le_dist w z

private lemma radialLimit_continuous_sInf_range :
    Continuous (fun z : C(I, ℝ) => sInf (Set.range z)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun z w => by
    simpa [Real.dist_eq] using radialLimit_abs_sInf_range_sub_le z w).continuous

private lemma radialLimit_dist_const_le (a b : ℝ) :
    dist (ContinuousMap.const I a) (ContinuousMap.const I b) ≤ |a - b| := by
  rw [ContinuousMap.dist_le (abs_nonneg _)]
  intro t
  simp [Real.dist_eq]

private lemma radialLimit_continuous_constContinuousMap :
    Continuous (fun a : ℝ => ContinuousMap.const I a) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
    simpa [Real.dist_eq] using radialLimit_dist_const_le a b).continuous

private lemma radialLimit_continuous_labelsAboveMin :
    Continuous (labelsAboveMin : C(I, ℝ) → C(I, ℝ)) := by
  unfold labelsAboveMin
  exact Continuous.sub continuous_id
    (radialLimit_continuous_constContinuousMap.comp radialLimit_continuous_sInf_range)

private lemma radialLimit_dist_add_const_le (z : C(I, ℝ)) (c : ℝ) :
    dist (z + ContinuousMap.const I c) z ≤ |c| := by
  rw [ContinuousMap.dist_le (abs_nonneg _)]
  intro t
  simp

/-- Theorem 2.3(1). -/
theorem reduction_pointDistCode_converges (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    TendstoInDistribution
      (fun k (m : PointedMap (N k)) => ((m.code (r k)).1, m.pointDistCode (r k)))
      atTop (fun p => (p, labelsAboveMin p.2)) μ (L : Measure _) := by
  classical
  let ν : ℕ → ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) :=
    fun k => radialCodeFstLaw (μ k) (r k)
  have hjoint := jointMapLimit_spec hT hX hint hQ hN μ hμ hr hr' hB
  have hfirst : Tendsto ν atTop (𝓝 L) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ψ, hψ, hnsψ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨χ, Λ, hχ, hΛ⟩ := hjoint.1 (ns ∘ ψ) hnsψ
    let φ : ℕ → ℕ := (ns ∘ ψ) ∘ χ
    have hcode : Tendsto (fun j => mapCodeLaw (μ (φ j)) (r (φ j))) atTop (𝓝 Λ) := hΛ.2
    have hproj : Tendsto
        (fun j => ProbabilityMeasure.map (mapCodeLaw (μ (φ j)) (r (φ j)))
          (Prod.fst : MapCode → D 1 ℝ × C(I, ℝ))) atTop
        (𝓝 (ProbabilityMeasure.map Λ (Prod.fst : MapCode → D 1 ℝ × C(I, ℝ)))) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        (fun j => mapCodeLaw (μ (φ j)) (r (φ j))) Λ hcode
        (continuous_fst : Continuous (Prod.fst : MapCode → D 1 ℝ × C(I, ℝ)))
    have hLab : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD)
        ((Λ : Measure MapCode).map Prod.fst) :=
      (hjoint.2 φ Λ hΛ).1
    have hEq := IsLabelledLaw.unique hLab hL
    have hTarget : ProbabilityMeasure.map Λ (Prod.fst : MapCode → D 1 ℝ × C(I, ℝ)) = L := by
      apply ProbabilityMeasure.toMeasure_injective
      simpa only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.coe_mk] using hEq
    rw [hTarget] at hproj
    have hsource_eq (j : ℕ) :
        ProbabilityMeasure.map (mapCodeLaw (μ (φ j)) (r (φ j)))
          (Prod.fst : MapCode → D 1 ℝ × C(I, ℝ)) = ν (φ j) := by
      apply ProbabilityMeasure.toMeasure_injective
      change (((μ (φ j)).map (PointedMap.code (r (φ j)))).map
          (Prod.fst : MapCode → D 1 ℝ × C(I, ℝ))) =
        (μ (φ j)).map (fun m => (m.code (r (φ j))).1)
      rw [Measure.map_map measurable_fst (measurable_of_countable _)]
      rfl
    have hproj' : Tendsto (fun j => ν (φ j)) atTop (𝓝 L) :=
      hproj.congr hsource_eq
    exact ⟨ψ ∘ χ, by simpa [φ, Function.comp_def] using hproj'⟩
  let out : ℕ → ProbabilityMeasure ((D 1 ℝ × C(I, ℝ)) × C(I, ℝ)) :=
    fun k => ⟨(μ k).map (fun m => ((m.code (r k)).1, m.pointDistCode (r k))), inferInstance⟩
  let outLim : ProbabilityMeasure ((D 1 ℝ × C(I, ℝ)) × C(I, ℝ)) :=
    ⟨(L : Measure (D 1 ℝ × C(I, ℝ))).map (fun p => (p, labelsAboveMin p.2)), inferInstance⟩
  have hZ_cont : Continuous (fun p : D 1 ℝ × C(I, ℝ) => (p, labelsAboveMin p.2)) :=
    continuous_id.prodMk (radialLimit_continuous_labelsAboveMin.comp continuous_snd)
  refine
    { forall_aemeasurable := ?_
      aemeasurable_limit := hZ_cont.measurable.aemeasurable
      tendsto := ?_ }
  · intro k
    exact (measurable_of_countable (fun m : PointedMap (N k) =>
      ((m.code (r k)).1, m.pointDistCode (r k)))).aemeasurable
  · change Tendsto out atTop (𝓝 outLim)
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    intro f hf_bounded hf_lipschitz
    obtain ⟨C, hC⟩ := hf_bounded
    obtain ⟨Lf, hLf⟩ := hf_lipschitz
    have hf_cont : Continuous f := hLf.continuous
    let c : ℕ → ℝ := fun k => 1 / √(2 * r k)
    have hc0 : Tendsto c atTop (𝓝 0) := by
      have h2r : Tendsto (fun k => 2 * r k) atTop atTop :=
        hr'.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      have hsqrt : Tendsto (fun k => √(2 * r k)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp h2r
      have hinv : Tendsto (fun k => (√(2 * r k))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsqrt
      simpa [c, one_div] using hinv
    let gBCF : (D 1 ℝ × C(I, ℝ)) →ᵇ ℝ :=
      { toFun := fun p => f (p, labelsAboveMin p.2)
        continuous_toFun := hf_cont.comp hZ_cont
        map_bounded' := ⟨C, fun x y => hC _ _⟩ }
    have hshift_cont (k : ℕ) :
        Continuous (fun p : D 1 ℝ × C(I, ℝ) =>
          labelsAboveMin p.2 + ContinuousMap.const I (c k)) :=
      (radialLimit_continuous_labelsAboveMin.comp continuous_snd).add continuous_const
    let gkBCF : ℕ → (D 1 ℝ × C(I, ℝ)) →ᵇ ℝ := fun k =>
      { toFun := fun p => f (p, labelsAboveMin p.2 + ContinuousMap.const I (c k))
        continuous_toFun := hf_cont.comp (continuous_id.prodMk (hshift_cont k))
        map_bounded' := ⟨C, fun x y => hC _ _⟩ }
    have hg_tend : Tendsto
        (fun k => ∫ p, gBCF p ∂(ν k : Measure (D 1 ℝ × C(I, ℝ)))) atTop
        (𝓝 (∫ p, gBCF p ∂(L : Measure (D 1 ℝ × C(I, ℝ))))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hfirst) gBCF
    have hpoint (k : ℕ) (p : D 1 ℝ × C(I, ℝ)) :
        |gkBCF k p - gBCF p| ≤ (Lf : ℝ) * |c k| := by
      have hdist : dist (p, labelsAboveMin p.2 + ContinuousMap.const I (c k))
          (p, labelsAboveMin p.2) ≤ |c k| := by
        rw [dist_prod_same_left]
        exact radialLimit_dist_add_const_le (labelsAboveMin p.2) (c k)
      have h := hLf.dist_le_mul
        (p, labelsAboveMin p.2 + ContinuousMap.const I (c k))
        (p, labelsAboveMin p.2)
      have h2 : dist (f (p, labelsAboveMin p.2 + ContinuousMap.const I (c k)))
          (f (p, labelsAboveMin p.2)) ≤ (Lf : ℝ) * |c k| :=
        h.trans (mul_le_mul_of_nonneg_left hdist Lf.coe_nonneg)
      simpa [gkBCF, gBCF, Real.dist_eq] using h2
    have hdiff_bound (k : ℕ) :
        |(∫ p, gkBCF k p ∂(ν k : Measure (D 1 ℝ × C(I, ℝ)))) -
            ∫ p, gBCF p ∂(ν k : Measure (D 1 ℝ × C(I, ℝ)))|
          ≤ (Lf : ℝ) * |c k| := by
      let μk : Measure (D 1 ℝ × C(I, ℝ)) := (ν k : Measure _)
      change |(∫ p, gkBCF k p ∂μk) - ∫ p, gBCF p ∂μk| ≤ (Lf : ℝ) * |c k|
      have hsub : (∫ p, (gkBCF k p - gBCF p) ∂μk) =
          (∫ p, gkBCF k p ∂μk) - ∫ p, gBCF p ∂μk :=
        integral_sub ((gkBCF k).integrable μk) (gBCF.integrable μk)
      have hint_abs : Integrable (fun p => |gkBCF k p - gBCF p|) μk :=
        (((gkBCF k).integrable μk).sub (gBCF.integrable μk)).abs
      have hint_const : Integrable (fun _ : D 1 ℝ × C(I, ℝ) => (Lf : ℝ) * |c k|) μk :=
        integrable_const _
      calc
        |(∫ p, gkBCF k p ∂μk) - ∫ p, gBCF p ∂μk|
            = |∫ p, (gkBCF k p - gBCF p) ∂μk| := by rw [hsub]
        _ ≤ ∫ p, |gkBCF k p - gBCF p| ∂μk := abs_integral_le_integral_abs
        _ ≤ ∫ _, (Lf : ℝ) * |c k| ∂μk := integral_mono hint_abs hint_const (hpoint k)
        _ = (Lf : ℝ) * |c k| := by simp [μk]
    have hdiff_tend : Tendsto
        (fun k => (∫ p, gkBCF k p ∂(ν k : Measure (D 1 ℝ × C(I, ℝ)))) -
          ∫ p, gBCF p ∂(ν k : Measure (D 1 ℝ × C(I, ℝ)))) atTop (𝓝 0) := by
      have habs : Tendsto
          (fun k => |(∫ p, gkBCF k p ∂(ν k : Measure (D 1 ℝ × C(I, ℝ)))) -
            ∫ p, gBCF p ∂(ν k : Measure (D 1 ℝ × C(I, ℝ)))|) atTop (𝓝 0) := by
        refine squeeze_zero (fun k => abs_nonneg _) hdiff_bound ?_
        have hMabs : Tendsto (fun k => (Lf : ℝ) * |c k|) atTop (𝓝 ((Lf : ℝ) * 0)) := by
          simpa only [abs_zero] using hc0.abs.const_mul (Lf : ℝ)
        simpa using hMabs
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Real.norm_eq_abs] using habs
    have hA_tend : Tendsto
        (fun k => ∫ p, gkBCF k p ∂(ν k : Measure (D 1 ℝ × C(I, ℝ)))) atTop
        (𝓝 (∫ p, gBCF p ∂(L : Measure (D 1 ℝ × C(I, ℝ))))) := by
      have hadd := hdiff_tend.add hg_tend
      simpa [sub_add_cancel] using hadd
    have houtIntegral (k : ℕ) :
        (∫ ω, f ω ∂(out k : Measure _)) =
          ∫ p, gkBCF k p ∂(ν k : Measure _) := by
      change (∫ ω, f ω ∂((μ k).map
        (fun m => ((m.code (r k)).1, m.pointDistCode (r k))))) = _
      rw [integral_map (measurable_of_countable _).aemeasurable hf_cont.aestronglyMeasurable]
      calc
        (∫ m, f ((m.code (r k)).1, m.pointDistCode (r k)) ∂μ k)
            = ∫ m, gkBCF k ((m.code (r k)).1) ∂μ k := by
              refine integral_congr_ae (Eventually.of_forall fun m => ?_)
              change f ((m.code (r k)).1, m.pointDistCode (r k)) =
                (gkBCF k) ((m.code (r k)).1)
              rw [PointedMap.pointDistCode_eq (r := r k) m (hr k)]
              simp [gkBCF, c]
        _ = ∫ p, gkBCF k p ∂((μ k).map (fun m => (m.code (r k)).1)) := by
              exact (integral_map (measurable_of_countable _).aemeasurable
                (gkBCF k).continuous.aestronglyMeasurable).symm
        _ = ∫ p, gkBCF k p ∂(ν k : Measure _) := by rfl
    have hlim_eq :
        (∫ ω, f ω ∂(outLim : Measure _)) =
          ∫ p, gBCF p ∂(L : Measure (D 1 ℝ × C(I, ℝ))) := by
      change (∫ ω, f ω ∂((L : Measure (D 1 ℝ × C(I, ℝ))).map
        (fun p => (p, labelsAboveMin p.2)))) = _
      rw [integral_map hZ_cont.measurable.aemeasurable hf_cont.aestronglyMeasurable]
      simp [gBCF]
    rw [hlim_eq]
    exact hA_tend.congr (fun k => (houtIntegral k).symm)

end DiscreteMaps

end LevyMaps
