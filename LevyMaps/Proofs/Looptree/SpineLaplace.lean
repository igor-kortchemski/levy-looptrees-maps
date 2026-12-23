module

public import LevyMaps.Probability.PoissonExponential
public import LevyMaps.Probability.PoissonIndependence
public import LevyMaps.Proofs.Looptree.SpineExponents
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-!
# Increments and Laplace transforms of the Poisson model of the spine
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Probability
open scoped ENNReal NNReal

private noncomputable def spineAuxListCount {X : Type*} (A : Set X) (points : List X) : ℕ := by
  classical
  exact (points.filter (fun x => decide (x ∈ A))).length

private lemma spineAuxListDiracMass {X : Type*} [MeasurableSpace X]
    (points : List X) {A : Set X} (hA : MeasurableSet A) :
    (points.map Measure.dirac).sum A = spineAuxListCount A points := by
  classical
  induction points with
  | nil => simp [spineAuxListCount]
  | cons a points ih =>
    by_cases ha : a ∈ A <;>
      simp [Measure.add_apply, Measure.dirac_apply' _ hA, ha, ih, spineAuxListCount, Nat.cast_add,
        add_comm]

private noncomputable def spineAuxPrmCount {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : Set X) : ℕ :=
  ⌊ENNReal.toNNReal (μ A)⌋₊

private lemma spineAuxPrmCountMeasurable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ξ : Ω → Measure X} (hξ : Measurable ξ) {A : Set X} (hA : MeasurableSet A) :
    Measurable (fun ω => spineAuxPrmCount (ξ ω) A) :=
  ((Measure.measurable_coe hA).comp hξ).ennreal_toNNReal.nat_floor

private lemma spineAuxAeNatCountCast {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {ξ : Ω → Measure X} {η : Measure X}
    (hξ : IsPoissonRandomMeasure P ξ η) {A : Set X} (hA : MeasurableSet A)
    (hfin : η A < ⊤) : ∀ᵐ ω ∂P, (spineAuxPrmCount (ξ ω) A : ℝ≥0∞) = ξ ω A := by
  filter_upwards [hξ.counting A hA hfin] with ω hω
  obtain ⟨points, hpoints⟩ := hω
  have hmass := congrArg (fun μ : Measure X => μ A) hpoints
  rw [Measure.restrict_apply hA, Set.inter_self, spineAuxListDiracMass _ hA] at hmass
  rw [spineAuxPrmCount, hmass]
  simp

private lemma spineAuxAeEqZero {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure X} {η : Measure X}
    (hξ : IsPoissonRandomMeasure P ξ η) {A : Set X} (hA : MeasurableSet A) (hη : η A = 0) :
    ∀ᵐ ω ∂P, ξ ω A = 0 := by
  let f : Ω → ℕ := fun ω => spineAuxPrmCount (ξ ω) A
  have hf : Measurable f := spineAuxPrmCountMeasurable hξ.measurable hA
  have hmap : P.map f = poissonMeasure (η A).toNNReal := hξ.poisson A hA (by simp [hη])
  have hpre : P (f ⁻¹' {0}) = 1 := by
    rw [← Measure.map_apply hf (measurableSet_singleton 0), hmap, hη]
    simp [poissonMeasure_singleton]
  let B : Set Ω := f ⁻¹' ({0} : Set ℕ)
  have hB : MeasurableSet B := hf (measurableSet_singleton 0)
  have hpre_compl : P Bᶜ = 0 := by
    rw [measure_compl hB (measure_ne_top _ _), hpre, measure_univ]
    simp
  have hae : ∀ᵐ ω ∂P, f ω = 0 := by
    rw [ae_iff]
    convert hpre_compl using 2
    ext ω
    simp [B]
  have hcast : ∀ᵐ ω ∂P, (spineAuxPrmCount (ξ ω) A : ℝ≥0∞) = ξ ω A :=
    spineAuxAeNatCountCast hξ hA (by simp [hη])
  filter_upwards [hae, hcast] with ω h0 hc
  dsimp [f] at h0
  rw [← hc, h0]
  simp

private def spineAuxSupport : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < 1}

private lemma measurableSet_spineAuxSupport : MeasurableSet spineAuxSupport := by
  have h1 : Measurable fun p : ℝ × ℝ × ℝ => p.2.1 := measurable_fst.comp measurable_snd
  have h2 : Measurable fun p : ℝ × ℝ × ℝ => p.2.2 := measurable_snd.comp measurable_snd
  exact (measurableSet_Ioi.preimage h1).inter
    ((measurableSet_Ioi.preimage h2).inter (measurableSet_Iio.preimage h2))

private lemma spineAuxProdProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [hν : SigmaFinite ν] (s : Set α) (t : Set β) :
    μ.prod ν (s ×ˢ t) = μ s * ν t :=
  Measure.prod_prod s t

private lemma spinePoissonIntensitySupportCompl_zero {T : LevyTriple} (hT : T.Admissible) :
    spinePoissonIntensity T spineAuxSupportᶜ = 0 := by
  let markBad : Set (ℝ × ℝ) := {q | ¬ (0 < q.1 ∧ 0 < q.2 ∧ q.2 < 1)}
  have hbad : spineMarkMeasure T markBad = 0 := (ae_iff.mp (ae_spineMarkMeasure hT))
  have hmarkMeas : MeasurableSet markBad := by
    have h1 : Measurable fun q : ℝ × ℝ => q.1 := measurable_fst
    have h2 : Measurable fun q : ℝ × ℝ => q.2 := measurable_snd
    exact ((measurableSet_Ioi.preimage h1).inter
      ((measurableSet_Ioi.preimage h2).inter (measurableSet_Iio.preimage h2))).compl
  have hsub : spineAuxSupportᶜ ⊆ (Set.univ : Set ℝ) ×ˢ markBad := by
    intro p hp
    refine ⟨Set.mem_univ _, ?_⟩
    simpa [spineAuxSupport, markBad] using hp
  refine le_antisymm ?_ bot_le
  calc
    spinePoissonIntensity T spineAuxSupportᶜ
      ≤ spinePoissonIntensity T (Set.univ ×ˢ markBad) := measure_mono hsub
    _ = ((volume.restrict (Ici (0 : ℝ))) Set.univ) * (spineMarkMeasure T markBad) := by
      rw [spinePoissonIntensity]
      change ((volume.restrict (Ici (0 : ℝ))).prod (spineMarkMeasure T)) (Set.univ ×ˢ markBad) = _
      exact spineAuxProdProd (μ := volume.restrict (Ici (0 : ℝ)))
        (ν := spineMarkMeasure T) (hν := sigmaFinite_spineMarkMeasure hT) _ _
    _ = 0 := by simp [hbad]

private lemma spinePoissonIntensityTimeZero_zero {T : LevyTriple} (hT : T.Admissible) :
    spinePoissonIntensity T {p : ℝ × ℝ × ℝ | p.1 ≤ 0} = 0 := by
  have hsub : {p : ℝ × ℝ × ℝ | p.1 ≤ 0} ⊆
      (Iic (0 : ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ))) := by
    intro p hp; exact ⟨hp, Set.mem_univ _⟩
  have hvol : (volume.restrict (Ici (0 : ℝ))) (Iic 0) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iic]
    refine measure_mono_null (t := ({0} : Set ℝ)) ?_ (by simp)
    intro s hs
    have hle : s ≤ 0 := hs.1
    have hge : 0 ≤ s := hs.2
    exact le_antisymm hle hge
  refine le_antisymm ?_ bot_le
  calc
    spinePoissonIntensity T {p : ℝ × ℝ × ℝ | p.1 ≤ 0}
      ≤ spinePoissonIntensity T (Iic (0 : ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ))) :=
        measure_mono hsub
    _ = ((volume.restrict (Ici (0 : ℝ))) (Iic 0)) *
        (spineMarkMeasure T Set.univ) := by
      rw [spinePoissonIntensity]
      change ((volume.restrict (Ici (0 : ℝ))).prod (spineMarkMeasure T))
          (Iic (0 : ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ))) = _
      exact spineAuxProdProd (μ := volume.restrict (Ici (0 : ℝ)))
        (ν := spineMarkMeasure T) (hν := sigmaFinite_spineMarkMeasure hT) _ _
    _ = 0 := by simp [hvol]

private lemma spineAeSupport_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T)) :
    ∀ᵐ ω ∂P, N ω spineAuxSupportᶜ = 0 := by
  apply spineAuxAeEqZero hN
  · exact measurableSet_spineAuxSupport.compl
  · exact spinePoissonIntensitySupportCompl_zero hT

private lemma spineAeTimeZero_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T)) :
    ∀ᵐ ω ∂P, N ω {p : ℝ × ℝ × ℝ | p.1 ≤ 0} = 0 := by
  apply spineAuxAeEqZero hN
  · exact measurableSet_le measurable_fst measurable_const
  · exact spinePoissonIntensityTimeZero_zero (T := T) hT

private noncomputable def spineAuxSizeNN (q : ℝ × ℝ) : ℝ≥0 := Real.toNNReal q.1

private lemma spineAuxSizeNN_coe (q : ℝ × ℝ) :
    ((spineAuxSizeNN q : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal q.1 := rfl

private lemma spineAuxMinSizeNN_coe (q : ℝ × ℝ) :
    ((min 1 (spineAuxSizeNN q) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (min 1 q.1) := by
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  rw [ENNReal.coe_min, spineAuxSizeNN_coe, show ((1 : ℝ≥0) : ℝ≥0∞) = 1 by simp, h1,
    ← ENNReal.ofReal_min]

private lemma measurable_spineAuxMarkMin :
    Measurable fun q : ℝ × ℝ => ((min 1 (spineAuxSizeNN q) : ℝ≥0) : ℝ≥0∞) := by
  have h : Measurable fun q : ℝ × ℝ => spineAuxSizeNN q :=
    measurable_real_toNNReal.comp measurable_fst
  exact measurable_coe_nnreal_ennreal.comp (measurable_const.min h)

private lemma spineAuxLintegralProdMul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [hν : SigmaFinite ν]
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    ∫⁻ p, f p.1 * g p.2 ∂(μ.prod ν) = (∫⁻ x, f x ∂μ) * ∫⁻ y, g y ∂ν :=
  lintegral_prod_mul hf hg

private lemma volumeRestrictIci_Iic_lt_top (m : ℕ) :
    (volume.restrict (Ici (0 : ℝ))) (Iic (m : ℝ)) < ⊤ := by
  rw [Measure.restrict_apply measurableSet_Iic]
  have hset : Iic (m : ℝ) ∩ Ici (0 : ℝ) = Icc (0 : ℝ) m := by
    ext x
    simp [and_comm]
  rw [hset, Real.volume_Icc]
  simp

private lemma spineAuxMinSizeIntegrableSlice {T : LevyTriple} (hT : T.Admissible) (m : ℕ) :
    ∫⁻ p, ((min 1 (spineAuxSizeNN p.2) : ℝ≥0) : ℝ≥0∞) ∂
        (spinePoissonIntensity T).restrict {p : ℝ × ℝ × ℝ | p.1 ≤ (m : ℝ)} < ⊤ := by
  let time : Measure ℝ := volume.restrict (Ici (0 : ℝ))
  let mark : Measure (ℝ × ℝ) := spineMarkMeasure T
  let A : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ (m : ℝ)}
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_const
  have hmark : ∫⁻ q, ((min 1 (spineAuxSizeNN q) : ℝ≥0) : ℝ≥0∞) ∂mark < ⊤ := by
    calc
      _ = ∫⁻ q, ENNReal.ofReal (min 1 q.1) ∂mark :=
        lintegral_congr fun q => spineAuxMinSizeNN_coe q
      _ < ⊤ := lintegral_min_spineMarkMeasure_lt_top hT
  have htime : ∫⁻ s, (Iic (m : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) s ∂time < ⊤ := by
    have hEq : ∫⁻ s, (Iic (m : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) s ∂time =
        time (Iic (m : ℝ)) := by
      rw [lintegral_indicator measurableSet_Iic]
      simp
    rw [hEq]
    exact volumeRestrictIci_Iic_lt_top m
  calc
    ∫⁻ p, ((min 1 (spineAuxSizeNN p.2) : ℝ≥0) : ℝ≥0∞) ∂
        (spinePoissonIntensity T).restrict A
      = ∫⁻ p in A, ((min 1 (spineAuxSizeNN p.2) : ℝ≥0) : ℝ≥0∞) ∂spinePoissonIntensity T := rfl
    _ = ∫⁻ p, A.indicator (fun p => ((min 1 (spineAuxSizeNN p.2) : ℝ≥0) : ℝ≥0∞)) p
        ∂spinePoissonIntensity T := (lintegral_indicator hA _).symm
    _ = ∫⁻ p, (Iic (m : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) p.1 *
          ((min 1 (spineAuxSizeNN p.2) : ℝ≥0) : ℝ≥0∞) ∂spinePoissonIntensity T := by
      apply lintegral_congr
      intro p
      by_cases hp : p.1 ≤ (m : ℝ) <;> simp [A, hp]
    _ = (∫⁻ s, (Iic (m : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) s ∂time) *
          ∫⁻ q, ((min 1 (spineAuxSizeNN q) : ℝ≥0) : ℝ≥0∞) ∂mark := by
      rw [spinePoissonIntensity]
      exact spineAuxLintegralProdMul (μ := time) (ν := mark)
        (hν := sigmaFinite_spineMarkMeasure hT)
        (measurable_const.indicator measurableSet_Iic).aemeasurable
        measurable_spineAuxMarkMin.aemeasurable
    _ < ⊤ := ENNReal.mul_lt_top htime hmark

private def spineAuxW1 (p : ℝ × ℝ × ℝ) : ℝ := p.2.1
private def spineAuxW2 (p : ℝ × ℝ × ℝ) : ℝ := p.2.2 * p.2.1
private def spineAuxW3 (p : ℝ × ℝ × ℝ) : ℝ := min p.2.2 (1 - p.2.2) * p.2.1
private def spineAuxW4 (p : ℝ × ℝ × ℝ) : ℝ := p.2.2 * (1 - p.2.2) * p.2.1

private lemma spineAuxW2_le_size_on_support {p : ℝ × ℝ × ℝ} (hp : p ∈ spineAuxSupport) :
    spineAuxW2 p ≤ p.2.1 := by
  have hx : 0 ≤ p.2.1 := le_of_lt hp.1
  have hu0 : 0 ≤ p.2.2 := le_of_lt hp.2.1
  have hu1 : p.2.2 ≤ 1 := le_of_lt hp.2.2
  calc
    spineAuxW2 p = p.2.2 * p.2.1 := rfl
    _ ≤ 1 * p.2.1 := mul_le_mul_of_nonneg_right hu1 hx
    _ = p.2.1 := one_mul _

private lemma spineAuxW3_le_size_on_support {p : ℝ × ℝ × ℝ} (hp : p ∈ spineAuxSupport) :
    spineAuxW3 p ≤ p.2.1 := by
  have hx : 0 ≤ p.2.1 := le_of_lt hp.1
  have hu0 : 0 ≤ p.2.2 := le_of_lt hp.2.1
  have hu1 : p.2.2 ≤ 1 := le_of_lt hp.2.2
  have h1u : 0 ≤ 1 - p.2.2 := sub_nonneg.mpr hu1
  have hmin1 : min p.2.2 (1 - p.2.2) ≤ 1 := (min_le_left _ _).trans hu1
  calc
    spineAuxW3 p = min p.2.2 (1 - p.2.2) * p.2.1 := rfl
    _ ≤ 1 * p.2.1 := mul_le_mul_of_nonneg_right hmin1 hx
    _ = p.2.1 := one_mul _

private lemma spineAuxW4_le_size_on_support {p : ℝ × ℝ × ℝ} (hp : p ∈ spineAuxSupport) :
    spineAuxW4 p ≤ p.2.1 := by
  have hx : 0 ≤ p.2.1 := le_of_lt hp.1
  have hu0 : 0 ≤ p.2.2 := le_of_lt hp.2.1
  have hu1 : p.2.2 ≤ 1 := le_of_lt hp.2.2
  have h1u : 1 - p.2.2 ≤ 1 := sub_le_self 1 hu0
  have hmul1 : p.2.2 * (1 - p.2.2) ≤ 1 := by
    calc
      p.2.2 * (1 - p.2.2) ≤ 1 * 1 :=
        mul_le_mul hu1 h1u (sub_nonneg.mpr hu1) zero_le_one
      _ = 1 := one_mul _
  calc
    spineAuxW4 p = p.2.2 * (1 - p.2.2) * p.2.1 := rfl
    _ ≤ 1 * p.2.1 := mul_le_mul_of_nonneg_right hmul1 hx
    _ = p.2.1 := one_mul _


private lemma measurable_spineAuxW1 : Measurable spineAuxW1 :=
  measurable_fst.comp measurable_snd

private lemma measurable_spineAuxW2 : Measurable spineAuxW2 :=
  (measurable_snd.comp measurable_snd).mul (measurable_fst.comp measurable_snd)

private lemma measurable_spineAuxW3 : Measurable spineAuxW3 :=
  ((measurable_snd.comp measurable_snd).min
    (measurable_const.sub (measurable_snd.comp measurable_snd))).mul
      (measurable_fst.comp measurable_snd)

private lemma measurable_spineAuxW4 : Measurable spineAuxW4 :=
  ((measurable_snd.comp measurable_snd).mul
    (measurable_const.sub (measurable_snd.comp measurable_snd))).mul
      (measurable_fst.comp measurable_snd)

private noncomputable def spineAuxVec (μ : Measure (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ :=
  ((∫⁻ p, ENNReal.ofReal (spineAuxW1 p) ∂μ).toReal,
    (∫⁻ p, ENNReal.ofReal (spineAuxW2 p) ∂μ).toReal,
    (∫⁻ p, ENNReal.ofReal (spineAuxW3 p) ∂μ).toReal,
    (∫⁻ p, ENNReal.ofReal (spineAuxW4 p) ∂μ).toReal)

private noncomputable def spineAuxTotal (d : ℝ) (μ : Measure (ℝ × ℝ × ℝ)) : ℝ × ℝ × ℝ × ℝ :=
  let v := spineAuxVec μ
  (d + v.1, d + v.2.1, d + v.2.2.1, d + v.2.2.2)

private lemma measurable_spineAuxVec :
    Measurable (spineAuxVec : Measure (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ × ℝ) := by
  unfold spineAuxVec
  have hcoord (w : ℝ × ℝ × ℝ → ℝ) (hw : Measurable w) :
      Measurable fun μ : Measure (ℝ × ℝ × ℝ) =>
        (∫⁻ p, ENNReal.ofReal (w p) ∂μ).toReal :=
    ENNReal.measurable_toReal.comp
      (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hw))
  exact Measurable.prodMk (hcoord _ measurable_spineAuxW1)
    (Measurable.prodMk (hcoord _ measurable_spineAuxW2)
      (Measurable.prodMk (hcoord _ measurable_spineAuxW3) (hcoord _ measurable_spineAuxW4)))

private lemma measurable_spineAuxTotal (d : ℝ) :
    Measurable fun μ : Measure (ℝ × ℝ × ℝ) => spineAuxTotal d μ := by
  unfold spineAuxTotal
  have h := measurable_spineAuxVec
  have h1 : Measurable fun μ : Measure (ℝ × ℝ × ℝ) => (spineAuxVec μ).1 :=
    measurable_fst.comp h
  have h2 : Measurable fun μ : Measure (ℝ × ℝ × ℝ) => (spineAuxVec μ).2.1 :=
    measurable_fst.comp (measurable_snd.comp h)
  have h3 : Measurable fun μ : Measure (ℝ × ℝ × ℝ) => (spineAuxVec μ).2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp h))
  have h4 : Measurable fun μ : Measure (ℝ × ℝ × ℝ) => (spineAuxVec μ).2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp h))
  exact Measurable.prodMk (measurable_const.add h1)
    (Measurable.prodMk (measurable_const.add h2)
      (Measurable.prodMk (measurable_const.add h3) (measurable_const.add h4)))

private lemma spinePoissonProcesses_eq_total {T : LevyTriple} (μ : Measure (ℝ × ℝ × ℝ))
    (t : ℝ≥0) :
    spinePoissonProcesses T μ t =
      spineAuxTotal (T.β * (t : ℝ)) (μ.restrict {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}) := by
  rfl

private lemma ae_spineSizeIntegral_nat_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T))
    (m : ℕ) :
    ∀ᵐ ω ∂P, ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (m : ℝ)}, ENNReal.ofReal p.2.1 ∂N ω < ⊤ := by
  let A : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ (m : ℝ)}
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_const
  have hres : IsPoissonRandomMeasure P (fun ω => (N ω).restrict A)
      ((spinePoissonIntensity T).restrict A) := hN.restrict hA
  have hg : Measurable fun p : ℝ × ℝ × ℝ => spineAuxSizeNN p.2 :=
    measurable_real_toNNReal.comp (measurable_fst.comp measurable_snd)
  have hfin : ∫⁻ p, ((min 1 (spineAuxSizeNN p.2) : ℝ≥0) : ℝ≥0∞) ∂
      (spinePoissonIntensity T).restrict A < ⊤ :=
    spineAuxMinSizeIntegrableSlice hT m
  filter_upwards [ae_lintegral_poisson_lt_top hres hg hfin] with ω hω
  have hint : (∫⁻ p in A, ENNReal.ofReal p.2.1 ∂N ω) =
      ∫⁻ p in A, ((spineAuxSizeNN p.2 : ℝ≥0) : ℝ≥0∞) ∂N ω := by
    apply lintegral_congr
    intro p
    exact (spineAuxSizeNN_coe p.2).symm
  rw [hint]
  exact hω

private lemma ae_spineSizeIntegral_all_nat_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T)) :
    ∀ᵐ ω ∂P, ∀ m : ℕ,
      ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (m : ℝ)}, ENNReal.ofReal p.2.1 ∂N ω < ⊤ :=
  ae_all_iff.2 fun m => ae_spineSizeIntegral_nat_lt_top hT hN m

private lemma ae_spineSizeIntegral_all_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}, ENNReal.ofReal p.2.1 ∂N ω < ⊤ := by
  filter_upwards [ae_spineSizeIntegral_all_nat_lt_top hT hN] with ω hω
  intro t
  let m : ℕ := Nat.ceil (t : ℝ)
  have hle : (t : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hsub : {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)} ⊆ {p : ℝ × ℝ × ℝ | p.1 ≤ (m : ℝ)} :=
    fun p hp => hp.trans hle
  exact (lintegral_mono' (Measure.restrict_mono hsub (le_refl (N ω))) le_rfl).trans_lt (hω m)

private lemma ae_spineAllIntegrals_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}, ENNReal.ofReal (spineAuxW1 p) ∂N ω) < ⊤ ∧
      (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}, ENNReal.ofReal (spineAuxW2 p) ∂N ω) < ⊤ ∧
      (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}, ENNReal.ofReal (spineAuxW3 p) ∂N ω) < ⊤ ∧
      (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}, ENNReal.ofReal (spineAuxW4 p) ∂N ω) < ⊤ := by
  filter_upwards [spineAeSupport_eq_zero hT hN, ae_spineSizeIntegral_all_lt_top hT hN] with ω hS hsize
  intro t
  let A : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ (t : ℝ)}
  have hSae : ∀ᵐ p ∂(N ω).restrict A, p ∈ spineAuxSupport := by
    apply ae_restrict_of_ae
    exact ae_iff.mpr hS
  refine ⟨hsize t, ?_, ?_, ?_⟩
  · have hb : ∀ᵐ p ∂(N ω).restrict A,
        ENNReal.ofReal (spineAuxW2 p) ≤ ENNReal.ofReal (spineAuxW1 p) := by
      filter_upwards [hSae] with p hp
      exact ENNReal.ofReal_le_ofReal (spineAuxW2_le_size_on_support hp)
    exact (lintegral_mono_ae hb).trans_lt (hsize t)
  · have hb : ∀ᵐ p ∂(N ω).restrict A,
        ENNReal.ofReal (spineAuxW3 p) ≤ ENNReal.ofReal (spineAuxW1 p) := by
      filter_upwards [hSae] with p hp
      exact ENNReal.ofReal_le_ofReal (spineAuxW3_le_size_on_support hp)
    exact (lintegral_mono_ae hb).trans_lt (hsize t)
  · have hb : ∀ᵐ p ∂(N ω).restrict A,
        ENNReal.ofReal (spineAuxW4 p) ≤ ENNReal.ofReal (spineAuxW1 p) := by
      filter_upwards [hSae] with p hp
      exact ENNReal.ofReal_le_ofReal (spineAuxW4_le_size_on_support hp)
    exact (lintegral_mono_ae hb).trans_lt (hsize t)

private lemma spineAuxTotal_zero_of_measure_zero {T : LevyTriple} {μ : Measure (ℝ × ℝ × ℝ)}
    (hμ : μ {p : ℝ × ℝ × ℝ | p.1 ≤ 0} = 0) :
    spineAuxTotal (T.β * 0) (μ.restrict {p : ℝ × ℝ × ℝ | p.1 ≤ 0}) = (0, 0, 0, 0) := by
  have hzero : μ.restrict {p : ℝ × ℝ × ℝ | p.1 ≤ 0} = 0 :=
    Measure.restrict_eq_zero.mpr hμ
  simp [spineAuxTotal, spineAuxVec, hzero]

private lemma toReal_lintegral_diff_slice {μ : Measure (ℝ × ℝ × ℝ)}
    (f : ℝ × ℝ × ℝ → ℝ≥0∞) {a b : ℝ} (hab : a ≤ b)
    (hA : ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ a}, f p ∂μ < ⊤)
    (hB : ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ b}, f p ∂μ < ⊤) :
    (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ b}, f p ∂μ).toReal -
        (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ a}, f p ∂μ).toReal =
      (∫⁻ p in {p : ℝ × ℝ × ℝ | a < p.1 ∧ p.1 ≤ b}, f p ∂μ).toReal := by
  let A : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ a}
  let B : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ b}
  let C : Set (ℝ × ℝ × ℝ) := {p | a < p.1 ∧ p.1 ≤ b}
  have hCmeas : MeasurableSet C :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hBset : B = A ∪ C := by
    ext p
    constructor
    · intro hp
      by_cases h : p.1 ≤ a
      · exact Or.inl h
      · exact Or.inr ⟨not_le.mp h, hp⟩
    · rintro (h | h)
      · exact h.trans hab
      · exact h.2
  have hdisj : Disjoint A C := Set.disjoint_left.mpr fun p hpA hpC => not_lt_of_ge hpA hpC.1
  have hB_eq : μ.restrict B = μ.restrict A + μ.restrict C := by
    rw [hBset]
    exact Measure.restrict_union hdisj hCmeas
  have hsplit : ∫⁻ p in B, f p ∂μ =
      (∫⁻ p in A, f p ∂μ) + (∫⁻ p in C, f p ∂μ) := by
    rw [hB_eq, lintegral_add_measure]
  have hC_top : ∫⁻ p in C, f p ∂μ < ⊤ := by
    have hle : ∫⁻ p in C, f p ∂μ ≤ ∫⁻ p in B, f p ∂μ :=
      lintegral_mono' (Measure.restrict_mono (fun p hp => hp.2) (le_refl μ)) le_rfl
    exact hle.trans_lt hB
  have hreal := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add (ne_of_lt hA) (ne_of_lt hC_top)] at hreal
  linarith

private lemma spineAuxTotal_sub_slice_eq {T : LevyTriple} {μ : Measure (ℝ × ℝ × ℝ)}
    {a b : ℝ≥0} (hab : a ≤ b)
    (hA1 : ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (a : ℝ)}, ENNReal.ofReal (spineAuxW1 p) ∂μ < ⊤)
    (hA2 : ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (a : ℝ)}, ENNReal.ofReal (spineAuxW2 p) ∂μ < ⊤)
    (hA3 : ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (a : ℝ)}, ENNReal.ofReal (spineAuxW3 p) ∂μ < ⊤)
    (hA4 : ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (a : ℝ)}, ENNReal.ofReal (spineAuxW4 p) ∂μ < ⊤)
    (hB1 : ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (b : ℝ)}, ENNReal.ofReal (spineAuxW1 p) ∂μ < ⊤)
    (hB2 : ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (b : ℝ)}, ENNReal.ofReal (spineAuxW2 p) ∂μ < ⊤)
    (hB3 : ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (b : ℝ)}, ENNReal.ofReal (spineAuxW3 p) ∂μ < ⊤)
    (hB4 : ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (b : ℝ)}, ENNReal.ofReal (spineAuxW4 p) ∂μ < ⊤) :
    spineAuxTotal (T.β * (b : ℝ)) (μ.restrict {p : ℝ × ℝ × ℝ | p.1 ≤ (b : ℝ)}) -
        spineAuxTotal (T.β * (a : ℝ)) (μ.restrict {p : ℝ × ℝ × ℝ | p.1 ≤ (a : ℝ)}) =
      spineAuxTotal (T.β * ((b : ℝ) - (a : ℝ)))
        (μ.restrict {p : ℝ × ℝ × ℝ | (a : ℝ) < p.1 ∧ p.1 ≤ (b : ℝ)}) := by
  have habr : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have h1 := toReal_lintegral_diff_slice (μ := μ)
    (f := fun p => ENNReal.ofReal (spineAuxW1 p)) habr hA1 hB1
  have h2 := toReal_lintegral_diff_slice (μ := μ)
    (f := fun p => ENNReal.ofReal (spineAuxW2 p)) habr hA2 hB2
  have h3 := toReal_lintegral_diff_slice (μ := μ)
    (f := fun p => ENNReal.ofReal (spineAuxW3 p)) habr hA3 hB3
  have h4 := toReal_lintegral_diff_slice (μ := μ)
    (f := fun p => ENNReal.ofReal (spineAuxW4 p)) habr hA4 hB4
  apply Prod.ext
  · simp only [spineAuxTotal, spineAuxVec, Prod.fst_sub]
    linarith
  · apply Prod.ext
    · simp only [spineAuxTotal, spineAuxVec, Prod.fst_sub, Prod.snd_sub]
      linarith
    · apply Prod.ext
      · simp only [spineAuxTotal, spineAuxVec, Prod.fst_sub, Prod.snd_sub]
        linarith
      · simp only [spineAuxTotal, spineAuxVec, Prod.snd_sub]
        linarith

private lemma spineAuxIIndepRestrict {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure X} {η : Measure X} [hη : SigmaFinite η]
    (hξ : IsPoissonRandomMeasure P ξ η) {k : ℕ} {A : Fin k → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    iIndepFun (fun i ω => (ξ ω).restrict (A i)) P :=
  iIndepFun_restrict_poisson hξ hA hd

private lemma spineAuxMeasurableRestrict {X : Type*} [MeasurableSpace X]
    {A : Set X} (hA : MeasurableSet A) :
    Measurable fun μ : Measure X => μ.restrict A := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [Measure.restrict_apply' hA]
  exact Measure.measurable_coe (hB.inter hA)

private noncomputable def spineAuxRealSub (c : ℝ) : ℝ ≃ᵐ ℝ where
  toFun x := x - c
  invFun x := x + c
  left_inv x := by simp
  right_inv x := by simp
  measurable_toFun := measurable_id.sub measurable_const
  measurable_invFun := measurable_id.add measurable_const

private noncomputable def spineAuxTranslate (c : ℝ) : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × ℝ × ℝ) where
  toFun p := (p.1 - c, p.2)
  invFun p := (p.1 + c, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := Measurable.prodMk (measurable_fst.sub measurable_const) measurable_snd
  measurable_invFun := Measurable.prodMk (measurable_fst.add measurable_const) measurable_snd

private lemma spineAuxRestrictProdEq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [hμ : SigmaFinite μ] [hν : SigmaFinite ν] (s : Set α) :
    (μ.restrict s).prod ν = (μ.prod ν).restrict (s ×ˢ (Set.univ : Set β)) :=
  Measure.restrict_prod_eq_prod_univ s

private lemma spineAuxMapProdMap {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure γ}
    [hν : SigmaFinite ν] {f : α → β} {g : γ → δ} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).prod (ν.map g) = (μ.prod ν).map (Prod.map f g) :=
  Measure.map_prod_map μ ν hf hg

private lemma spineAuxSigmaFiniteRestrict {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [hμ : SigmaFinite μ] (s : Set X) : SigmaFinite (μ.restrict s) :=
  inferInstance

private lemma spineAuxIdentDistribPoisson {Ω Ω' M : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace M] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ξ : Ω → Measure M} {ξ' : Ω' → Measure M}
    {η : Measure M} [hη : SigmaFinite η]
    (hξ : IsPoissonRandomMeasure P ξ η) (hξ' : IsPoissonRandomMeasure P' ξ' η) :
    IdentDistrib ξ ξ' P P' :=
  identDistrib_poisson hξ hξ'

private lemma spineAuxRestrict_Ioc_eq_Iic {μ : Measure (ℝ × ℝ × ℝ)} {t : ℝ}
    (ht : 0 ≤ t) (h0 : μ {p : ℝ × ℝ × ℝ | p.1 ≤ 0} = 0) :
    μ.restrict {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ t} =
      μ.restrict {p : ℝ × ℝ × ℝ | p.1 ≤ t} := by
  let B : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ≤ t}
  let D : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ 0}
  let C : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ t}
  have hC : C = B ∪ D := by
    ext p
    constructor
    · intro hp
      by_cases h : p.1 ≤ 0
      · exact Or.inr h
      · exact Or.inl ⟨not_le.mp h, hp⟩
    · rintro (h | h)
      · exact h.2
      · change p.1 ≤ 0 at h
        exact le_trans h ht
  have hdisj : Disjoint B D := Set.disjoint_left.mpr fun p hpB hpD => not_lt_of_ge hpD hpB.1
  have hDmeas : MeasurableSet D := measurableSet_le measurable_fst measurable_const
  have hDzero : μ.restrict D = 0 := Measure.restrict_eq_zero.mpr h0
  have hCB : μ.restrict C = μ.restrict B := by
    rw [hC, Measure.restrict_union hdisj hDmeas, hDzero, add_zero]
  exact hCB.symm

private lemma spinePoissonIntensity_translate_restrict {T : LevyTriple} (hT : T.Admissible)
    {s t : ℝ} (hs : 0 ≤ s) :
    ((spinePoissonIntensity T).restrict {p : ℝ × ℝ × ℝ | s < p.1 ∧ p.1 ≤ s + t}).map
        (spineAuxTranslate s) =
      (spinePoissonIntensity T).restrict {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ t} := by
  let mark : Measure (ℝ × ℝ) := spineMarkMeasure T
  have hmark : SigmaFinite mark := sigmaFinite_spineMarkMeasure hT
  have hA : (spinePoissonIntensity T).restrict {p : ℝ × ℝ × ℝ | s < p.1 ∧ p.1 ≤ s + t} =
      (volume.restrict (Ioc s (s + t))).prod mark := by
    rw [spinePoissonIntensity]
    let timeI : Measure ℝ := volume.restrict (Ici (0 : ℝ))
    have hAset : {p : ℝ × ℝ × ℝ | s < p.1 ∧ p.1 ≤ s + t} =
        Ioc s (s + t) ×ˢ (Set.univ : Set (ℝ × ℝ)) := by
      ext p
      simp
    rw [hAset]
    change ((timeI.prod mark).restrict (Ioc s (s + t) ×ˢ (Set.univ : Set (ℝ × ℝ)))) = _
    rw [← spineAuxRestrictProdEq (μ := timeI) (ν := mark) (hν := hmark) (Ioc s (s + t))]
    have hsub : Ioc s (s + t) ⊆ Ici (0 : ℝ) := by
      intro x hx
      exact le_trans hs (le_of_lt hx.1)
    change (timeI.restrict (Ioc s (s + t))).prod mark = _
    rw [show timeI.restrict (Ioc s (s + t)) = volume.restrict (Ioc s (s + t)) from
      Measure.restrict_restrict_of_subset hsub]
  have hB : (spinePoissonIntensity T).restrict {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ t} =
      (volume.restrict (Ioc (0 : ℝ) t)).prod mark := by
    rw [spinePoissonIntensity]
    let timeI : Measure ℝ := volume.restrict (Ici (0 : ℝ))
    have hBset : {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ t} =
        Ioc (0 : ℝ) t ×ˢ (Set.univ : Set (ℝ × ℝ)) := by
      ext p
      simp
    rw [hBset]
    change ((timeI.prod mark).restrict (Ioc (0 : ℝ) t ×ˢ (Set.univ : Set (ℝ × ℝ)))) = _
    rw [← spineAuxRestrictProdEq (μ := timeI) (ν := mark) (hν := hmark) (Ioc (0 : ℝ) t)]
    have hsub : Ioc (0 : ℝ) t ⊆ Ici (0 : ℝ) := by
      intro x hx
      exact le_of_lt hx.1
    change (timeI.restrict (Ioc (0 : ℝ) t)).prod mark = _
    rw [show timeI.restrict (Ioc (0 : ℝ) t) = volume.restrict (Ioc (0 : ℝ) t) from
      Measure.restrict_restrict_of_subset hsub]
  have hmap_vol : (volume.restrict (Ioc s (s + t))).map (fun x : ℝ => x - s) =
      volume.restrict (Ioc (0 : ℝ) t) := by
    let e := spineAuxRealSub s
    have hpres : MeasurePreserving (fun x : ℝ => x - s) volume volume :=
      measurePreserving_sub_right volume s
    have hres := e.measurableEmbedding.restrict_map volume (Ioc (0 : ℝ) t)
    have hmap_e : volume.map e = volume := by
      simpa [e, spineAuxRealSub] using hpres.map_eq
    rw [hmap_e] at hres
    have hpre : e ⁻¹' Ioc (0 : ℝ) t = Ioc s (s + t) := by
      ext x
      change (0 < x - s ∧ x - s ≤ t) ↔ (s < x ∧ x ≤ s + t)
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
    rw [hpre] at hres
    simpa [e, spineAuxRealSub] using hres.symm
  calc
    ((spinePoissonIntensity T).restrict {p : ℝ × ℝ × ℝ | s < p.1 ∧ p.1 ≤ s + t}).map
        (spineAuxTranslate s)
      = ((volume.restrict (Ioc s (s + t))).prod mark).map (spineAuxTranslate s) := by rw [hA]
    _ = ((volume.restrict (Ioc s (s + t))).map (fun x : ℝ => x - s)).prod (mark.map id) := by
      have he : (spineAuxTranslate s : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)) =
          Prod.map (fun x : ℝ => x - s) id := by
        funext p
        rfl
      rw [he, ← spineAuxMapProdMap (μ := volume.restrict (Ioc s (s + t)))
        (ν := mark) (hν := hmark) (f := fun x : ℝ => x - s) (g := id)
        (measurable_id.sub measurable_const) measurable_id]
    _ = (volume.restrict (Ioc (0 : ℝ) t)).prod mark := by
      rw [hmap_vol, Measure.map_id]
    _ = (spinePoissonIntensity T).restrict {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ t} := hB.symm

private lemma spineAuxVec_map_translate (μ : Measure (ℝ × ℝ × ℝ)) (c : ℝ) :
    spineAuxVec (μ.map (spineAuxTranslate c)) = spineAuxVec μ := by
  have hcoord (w : ℝ × ℝ × ℝ → ℝ)
      (hwt : ∀ p, w (spineAuxTranslate c p) = w p) :
      (∫⁻ p, ENNReal.ofReal (w p) ∂(μ.map (spineAuxTranslate c))).toReal =
        (∫⁻ p, ENNReal.ofReal (w p) ∂μ).toReal := by
    congr 1
    rw [lintegral_map_equiv]
    apply lintegral_congr
    intro p
    rw [hwt p]
  unfold spineAuxVec
  apply Prod.ext
  · exact hcoord (spineAuxW1) (fun p => rfl)
  · apply Prod.ext
    · exact hcoord (spineAuxW2) (fun p => rfl)
    · apply Prod.ext
      · exact hcoord (spineAuxW3) (fun p => rfl)
      · exact hcoord (spineAuxW4) (fun p => rfl)

private lemma spineAuxTotal_map_translate (d c : ℝ) (μ : Measure (ℝ × ℝ × ℝ)) :
    spineAuxTotal d (μ.map (spineAuxTranslate c)) = spineAuxTotal d μ := by
  simp only [spineAuxTotal, spineAuxVec_map_translate]

private lemma spineAuxTotal_restrict_eq {d : ℝ} {μ : Measure (ℝ × ℝ × ℝ)} {t : ℝ}
    (ht : 0 ≤ t) (h0 : μ {p : ℝ × ℝ × ℝ | p.1 ≤ 0} = 0) :
    spineAuxTotal d (μ.restrict {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ t}) =
      spineAuxTotal d (μ.restrict {p : ℝ × ℝ × ℝ | p.1 ≤ t}) := by
  rw [spineAuxRestrict_Ioc_eq_Iic ht h0]

private lemma spineAuxHasIndepIncrements {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T)) :
    HasIndepIncrements (fun (t : ℝ≥0) (ω : Ω) => spinePoissonProcesses T (N ω) t) P := by
  intro n t ht
  let A : Fin n → Set (ℝ × ℝ × ℝ) :=
    fun i => {p | (t i.castSucc : ℝ) < p.1 ∧ p.1 ≤ (t i.succ : ℝ)}
  have hA : ∀ i, MeasurableSet (A i) := fun i =>
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hdisj : Pairwise fun i j : Fin n => Disjoint (A i) (A j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : i.succ ≤ j.castSucc := by
        apply Fin.le_iff_val_le_val.mpr
        exact Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
      have hle_real : (t i.succ : ℝ) ≤ (t j.castSucc : ℝ) := by
        exact_mod_cast ht hle
      exact not_lt_of_ge hpi.2 (hle_real.trans_lt hpj.1)
    · have hle : j.succ ≤ i.castSucc := by
        apply Fin.le_iff_val_le_val.mpr
        exact Nat.succ_le_of_lt (Fin.lt_def.mp hgt)
      have hle_real : (t j.succ : ℝ) ≤ (t i.castSucc : ℝ) := by
        exact_mod_cast ht hle
      exact not_lt_of_ge hpj.2 (hle_real.trans_lt hpi.1)
  have hrest := spineAuxIIndepRestrict hN hA hdisj
    (hη := sigmaFinite_spinePoissonIntensity hT)
  have hind := hrest.comp
    (fun i (μ : Measure (ℝ × ℝ × ℝ)) =>
      spineAuxTotal (T.β * ((t i.succ : ℝ) - (t i.castSucc : ℝ))) μ)
    (fun i => measurable_spineAuxTotal
      (T.β * ((t i.succ : ℝ) - (t i.castSucc : ℝ))))
  refine hind.congr fun i => ?_
  filter_upwards [ae_spineAllIntegrals_lt_top hT hN] with ω hω
  have hle : t i.castSucc ≤ t i.succ := ht (by
    apply Fin.le_iff_val_le_val.mpr
    exact Nat.le_succ _)
  have hsub := spineAuxTotal_sub_slice_eq (T := T) (μ := N ω) hle
    (hω (t i.castSucc)).1 (hω (t i.castSucc)).2.1
    (hω (t i.castSucc)).2.2.1 (hω (t i.castSucc)).2.2.2
    (hω (t i.succ)).1 (hω (t i.succ)).2.1
    (hω (t i.succ)).2.2.1 (hω (t i.succ)).2.2.2
  rw [spinePoissonProcesses_eq_total (T := T) (N ω) (t i.succ),
    spinePoissonProcesses_eq_total (T := T) (N ω) (t i.castSucc)]
  dsimp only [Function.comp_apply, A]
  exact hsub.symm

private noncomputable def spineAuxWeight (f : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  f p.2.2 * p.2.1

private noncomputable def spineAuxLaplaceG (f : ℝ → ℝ) (q : ℝ) (t : ℝ≥0)
    (p : ℝ × ℝ × ℝ) : ℝ≥0 :=
  if p.1 ≤ (t : ℝ) then Real.toNNReal (q * spineAuxWeight f p) else 0

private lemma measurable_spineAuxWeight {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (spineAuxWeight f) :=
  (hf.comp (measurable_snd.comp measurable_snd)).mul (measurable_fst.comp measurable_snd)

private lemma measurable_spineAuxLaplaceG {f : ℝ → ℝ} (hf : Measurable f) (q : ℝ)
    (t : ℝ≥0) :
    Measurable (spineAuxLaplaceG f q t) := by
  unfold spineAuxLaplaceG
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (measurable_real_toNNReal.comp (measurable_const.mul (measurable_spineAuxWeight hf)))
    measurable_const

private lemma spineAuxMinNNReal_coe (x : ℝ) :
    ((min 1 (Real.toNNReal x) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (min 1 x) := by
  rw [ENNReal.coe_min, show ((1 : ℝ≥0) : ℝ≥0∞) = 1 by simp,
    show ((Real.toNNReal x : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal x from rfl,
    show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_min]

private lemma spineAuxWeight_support_bounds {f : ℝ → ℝ}
    (hf0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u) (hf1 : ∀ u ∈ Icc (0 : ℝ) 1, f u ≤ 1)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ spineAuxSupport) :
    0 ≤ spineAuxWeight f p ∧ spineAuxWeight f p ≤ p.2.1 := by
  have hx : 0 ≤ p.2.1 := le_of_lt hp.1
  have huI : p.2.2 ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hp.2.1, le_of_lt hp.2.2⟩
  have hfu0 : 0 ≤ f p.2.2 := hf0 p.2.2 huI
  have hfu1 : f p.2.2 ≤ 1 := hf1 p.2.2 huI
  constructor
  · exact mul_nonneg hfu0 hx
  · calc
      spineAuxWeight f p = f p.2.2 * p.2.1 := rfl
      _ ≤ 1 * p.2.1 := mul_le_mul_of_nonneg_right hfu1 hx
      _ = p.2.1 := one_mul _

private lemma spineAuxMinMulBound {q w x : ℝ} (hw0 : 0 ≤ w) (hwx : w ≤ x) :
    min 1 (q * w) ≤ max 1 q * min 1 x := by
  have hmax0 : 0 ≤ max 1 q := le_trans zero_le_one (le_max_left (1 : ℝ) q)
  by_cases hw : w ≤ 1
  · calc
      min 1 (q * w) ≤ q * w := min_le_right _ _
      _ ≤ max 1 q * w := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) q) hw0
      _ = max 1 q * min 1 w := by rw [min_eq_right hw]
      _ ≤ max 1 q * min 1 x :=
        mul_le_mul_of_nonneg_left (min_le_min (le_refl (1 : ℝ)) hwx) hmax0
  · have hw1 : 1 ≤ w := le_of_not_ge hw
    have hx1 : 1 ≤ x := hw1.trans hwx
    calc
      min 1 (q * w) ≤ 1 := min_le_left _ _
      _ ≤ max 1 q * 1 := by
        rw [mul_one]
        exact le_max_left (1 : ℝ) q
      _ = max 1 q * min 1 x := by rw [min_eq_left hx1]

private lemma spineAuxLaplaceFin {T : LevyTriple} (hT : T.Admissible) {f : ℝ → ℝ}
    (hf0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u)
    (hf1 : ∀ u ∈ Icc (0 : ℝ) 1, f u ≤ 1) {q : ℝ} (t : ℝ≥0) :
    ∫⁻ p, ((min 1 (spineAuxLaplaceG f q t p) : ℝ≥0) : ℝ≥0∞) ∂
      spinePoissonIntensity T < ⊤ := by
  let η : Measure (ℝ × ℝ × ℝ) := spinePoissonIntensity T
  let m : ℕ := Nat.ceil (t : ℝ)
  let Mset : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ (m : ℝ)}
  have hMmeas : MeasurableSet Mset := measurableSet_le measurable_fst measurable_const
  have htm : (t : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  let F : (ℝ × ℝ × ℝ) → ℝ≥0∞ :=
    fun p => ((min 1 (spineAuxLaplaceG f q t p) : ℝ≥0) : ℝ≥0∞)
  have hF_ind : F = Mset.indicator F := by
    funext p
    by_cases hp : p ∈ Mset
    · simp [hp]
    · have hpm : ¬ p.1 ≤ (m : ℝ) := hp
      have hpt : ¬ p.1 ≤ (t : ℝ) := fun h => hpm (h.trans htm)
      simp [F, spineAuxLaplaceG, hpt, hp]
  change ∫⁻ p, F p ∂η < ⊤
  rw [hF_ind, lintegral_indicator hMmeas]
  have hbound : F ≤ᵐ[η.restrict Mset]
      fun p => ENNReal.ofReal (max 1 q) *
        ((min 1 (spineAuxSizeNN p.2) : ℝ≥0) : ℝ≥0∞) := by
    filter_upwards [ae_restrict_of_ae (ae_iff.mpr (spinePoissonIntensitySupportCompl_zero hT))]
      with p hpS
    by_cases hpt : p.1 ≤ (t : ℝ)
    · have hb := spineAuxWeight_support_bounds hf0 hf1 hpS
      have hreal : min 1 (q * spineAuxWeight f p) ≤ max 1 q * min 1 p.2.1 :=
        spineAuxMinMulBound hb.1 hb.2
      have hFp : F p = ENNReal.ofReal (min 1 (q * spineAuxWeight f p)) := by
        simp only [F, spineAuxLaplaceG, hpt]
        exact spineAuxMinNNReal_coe (q * spineAuxWeight f p)
      rw [hFp]
      refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
      have hC0 : 0 ≤ max 1 q := le_trans zero_le_one (le_max_left (1 : ℝ) q)
      rw [ENNReal.ofReal_mul hC0, ← spineAuxMinSizeNN_coe p.2]
    · have hg0 : spineAuxLaplaceG f q t p = 0 := by
        simp [spineAuxLaplaceG, hpt]
      simp [F, hg0]
  calc
    ∫⁻ p, F p ∂(η.restrict Mset)
      ≤ ∫⁻ p, ENNReal.ofReal (max 1 q) *
          ((min 1 (spineAuxSizeNN p.2) : ℝ≥0) : ℝ≥0∞) ∂(η.restrict Mset) :=
        lintegral_mono_ae hbound
    _ = ENNReal.ofReal (max 1 q) *
          ∫⁻ p, ((min 1 (spineAuxSizeNN p.2) : ℝ≥0) : ℝ≥0∞) ∂(η.restrict Mset) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (spineAuxMinSizeIntegrableSlice hT m)

private lemma spineAuxLaplaceIntensityIntegral {T : LevyTriple} (hT : T.Admissible)
    {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u)
    (hf1 : ∀ u ∈ Icc (0 : ℝ) 1, f u ≤ 1) {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    ∫ p : ℝ × ℝ × ℝ, (1 - Real.exp (-(spineAuxLaplaceG f q t p : ℝ))) ∂
        spinePoissonIntensity T =
      (t : ℝ) * ∫ m : ℝ × ℝ, (1 - Real.exp (-(q * (f m.2 * m.1)))) ∂
        spineMarkMeasure T := by
  let η : Measure (ℝ × ℝ × ℝ) := spinePoissonIntensity T
  let time : Measure ℝ := volume.restrict (Ici (0 : ℝ))
  let mark : Measure (ℝ × ℝ) := spineMarkMeasure T
  let hM : ℝ × ℝ × ℝ → ℝ :=
    fun p => 1 - Real.exp (-(spineAuxLaplaceG f q t p : ℝ))
  let timeInd : ℝ → ℝ≥0∞ := (Iic (t : ℝ)).indicator (fun _ => 1)
  let markFun : ℝ × ℝ → ℝ := fun m => 1 - Real.exp (-(q * (f m.2 * m.1)))
  let markEnn : ℝ × ℝ → ℝ≥0∞ := fun m => ENNReal.ofReal (markFun m)
  have hgReal : Measurable fun p : ℝ × ℝ × ℝ => (spineAuxLaplaceG f q t p : ℝ) :=
    measurable_coe_nnreal_real.comp (measurable_spineAuxLaplaceG hf q t)
  have hM_meas : Measurable hM :=
    measurable_const.sub (Real.measurable_exp.comp hgReal.neg)
  have hM_nonneg : 0 ≤ᵐ[η] hM := by
    filter_upwards with p
    refine sub_nonneg.mpr ?_
    exact (Real.exp_le_exp.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _))).trans_eq Real.exp_zero
  have hmarkArgMeas : Measurable fun m : ℝ × ℝ => q * (f m.2 * m.1) :=
    measurable_const.mul ((hf.comp measurable_snd).mul measurable_fst)
  have hMarkFun_meas : Measurable markFun :=
    measurable_const.sub (Real.measurable_exp.comp hmarkArgMeas.neg)
  have hMarkEnn_meas : Measurable markEnn :=
    ENNReal.measurable_ofReal.comp hMarkFun_meas
  have hTimeInd_meas : Measurable timeInd :=
    measurable_const.indicator measurableSet_Iic
  have hpoint : ∀ᵐ p ∂η,
      ENNReal.ofReal (hM p) = timeInd p.1 * markEnn p.2 := by
    filter_upwards [ae_iff.mpr (spinePoissonIntensitySupportCompl_zero hT)] with p hpS
    by_cases hpt : p.1 ≤ (t : ℝ)
    · have hb := spineAuxWeight_support_bounds hf0 hf1 hpS
      have hw0 : 0 ≤ spineAuxWeight f p := hb.1
      have hgval : (spineAuxLaplaceG f q t p : ℝ) = q * spineAuxWeight f p := by
        simp only [spineAuxLaplaceG, hpt, ↓reduceIte]
        rw [Real.coe_toNNReal']
        exact max_eq_left (mul_nonneg hq.le hw0)
      have htime : timeInd p.1 = 1 := by
        simp [timeInd, hpt]
      have hmark : markEnn p.2 =
          ENNReal.ofReal (1 - Real.exp (-(q * spineAuxWeight f p))) := by
        simp [markEnn, markFun, spineAuxWeight]
      simp only [hM]
      rw [hgval, htime, hmark, one_mul]
    · have hg0 : spineAuxLaplaceG f q t p = 0 := by
        simp [spineAuxLaplaceG, hpt]
      have htime : timeInd p.1 = 0 := by simp [timeInd, hpt]
      simp [hM, hg0, htime]
  have hlintegral_eq : ∫⁻ p, ENNReal.ofReal (hM p) ∂η =
      ∫⁻ p, timeInd p.1 * markEnn p.2 ∂η :=
    lintegral_congr_ae hpoint
  have hprod : ∫⁻ p, timeInd p.1 * markEnn p.2 ∂η =
      (∫⁻ s, timeInd s ∂time) * ∫⁻ m, markEnn m ∂mark := by
    dsimp only [η]
    rw [spinePoissonIntensity]
    change ∫⁻ p, timeInd p.1 * markEnn p.2 ∂(time.prod mark) = _
    exact spineAuxLintegralProdMul (μ := time) (ν := mark)
      (hν := sigmaFinite_spineMarkMeasure hT)
      hTimeInd_meas.aemeasurable hMarkEnn_meas.aemeasurable
  have htimeInt : ∫⁻ s, timeInd s ∂time = ENNReal.ofReal (t : ℝ) := by
    dsimp [timeInd]
    rw [lintegral_indicator measurableSet_Iic]
    have hmeasure : time (Iic (t : ℝ)) = ENNReal.ofReal (t : ℝ) := by
      dsimp [time]
      rw [Measure.restrict_apply measurableSet_Iic]
      have hset : Iic (t : ℝ) ∩ Ici (0 : ℝ) = Icc (0 : ℝ) t := by
        ext x
        simp [and_comm]
      rw [hset, Real.volume_Icc, sub_zero]
    simp [hmeasure]
  have hmark_nonneg : 0 ≤ᵐ[mark] markFun := by
    filter_upwards [ae_spineMarkMeasure hT] with m hm
    have hx : 0 ≤ m.1 := le_of_lt hm.1
    have huI : m.2 ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hm.2.1, le_of_lt hm.2.2⟩
    refine sub_nonneg.mpr ?_
    exact (Real.exp_le_exp.mpr (neg_nonpos.mpr
      (mul_nonneg hq.le (mul_nonneg (hf0 m.2 huI) hx)))).trans_eq Real.exp_zero
  have hMarkReal : ∫ m, markFun m ∂mark = (∫⁻ m, markEnn m ∂mark).toReal :=
    integral_eq_lintegral_of_nonneg_ae hmark_nonneg hMarkFun_meas.aestronglyMeasurable
  have hMReal : ∫ p, hM p ∂η = (∫⁻ p, ENNReal.ofReal (hM p) ∂η).toReal :=
    integral_eq_lintegral_of_nonneg_ae hM_nonneg hM_meas.aestronglyMeasurable
  calc
    ∫ p, hM p ∂η = (∫⁻ p, ENNReal.ofReal (hM p) ∂η).toReal := hMReal
    _ = (∫⁻ p, timeInd p.1 * markEnn p.2 ∂η).toReal := by rw [hlintegral_eq]
    _ = ((∫⁻ s, timeInd s ∂time) * ∫⁻ m, markEnn m ∂mark).toReal := by rw [hprod]
    _ = ((ENNReal.ofReal (t : ℝ)) * ∫⁻ m, markEnn m ∂mark).toReal := by rw [htimeInt]
    _ = (ENNReal.ofReal (t : ℝ)).toReal * (∫⁻ m, markEnn m ∂mark).toReal := by
      rw [ENNReal.toReal_mul]
    _ = (t : ℝ) * ∫ m, markFun m ∂mark := by
      rw [ENNReal.toReal_ofReal t.coe_nonneg, ← hMarkReal]

private lemma spineAuxLaplaceWeight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T))
    {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u)
    (hf1 : ∀ u ∈ Icc (0 : ℝ) 1, f u ≤ 1) {q : ℝ} (hq : 0 < q) (t : ℝ≥0) :
    (∫ ω, Real.exp (-q * (T.β * (t : ℝ) +
      (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)},
        ENNReal.ofReal (spineAuxWeight f p) ∂N ω).toReal)) ∂P) =
      Real.exp (-(t : ℝ) * spineExponent T f q) := by
  let w : ℝ × ℝ × ℝ → ℝ := spineAuxWeight f
  let A : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ (t : ℝ)}
  let I : Ω → ℝ≥0∞ := fun ω =>
    ∫⁻ p in A, ENNReal.ofReal (w p) ∂N ω
  have hAmeas : MeasurableSet A := measurableSet_le measurable_fst measurable_const
  have hw_support : ∀ p ∈ spineAuxSupport, 0 ≤ w p ∧ w p ≤ p.2.1 :=
    fun p hp => spineAuxWeight_support_bounds hf0 hf1 hp
  have hfinW : ∀ᵐ ω ∂P, I ω < ⊤ := by
    filter_upwards [spineAeSupport_eq_zero hT hN,
      ae_spineSizeIntegral_all_lt_top hT hN] with ω hS hsize
    have hSae : ∀ᵐ p ∂(N ω).restrict A, p ∈ spineAuxSupport :=
      ae_restrict_of_ae (ae_iff.mpr hS)
    have hle : I ω ≤ ∫⁻ p in A, ENNReal.ofReal p.2.1 ∂N ω := by
      apply lintegral_mono_ae
      filter_upwards [hSae] with p hp
      exact ENNReal.ofReal_le_ofReal (hw_support p hp).2
    exact hle.trans_lt (hsize t)
  let g : ℝ × ℝ × ℝ → ℝ≥0 := spineAuxLaplaceG f q t
  have hg : Measurable g := measurable_spineAuxLaplaceG hf q t
  have hgfin : ∫⁻ p, ((min 1 (g p) : ℝ≥0) : ℝ≥0∞) ∂spinePoissonIntensity T < ⊤ :=
    spineAuxLaplaceFin hT hf0 hf1 (q := q) t
  have hExp := integral_exp_neg_lintegral_poisson hN hg hgfin
  let J : Ω → ℝ≥0∞ := fun ω => ∫⁻ p, (g p : ℝ≥0∞) ∂N ω
  have hJ_eq : ∀ ω, J ω = ENNReal.ofReal q * I ω := by
    intro ω
    let hfun : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p => (g p : ℝ≥0∞)
    have hgInd : hfun = A.indicator (fun p => ENNReal.ofReal (q * w p)) := by
      funext p
      by_cases hp : p.1 ≤ (t : ℝ)
      · have hmem : p ∈ A := hp
        simp only [hfun, g, spineAuxLaplaceG, hp, ↓reduceIte, Set.indicator_of_mem hmem]
        rfl
      · simp [hfun, g, A, spineAuxLaplaceG, hp]
    calc
      J ω = ∫⁻ p, hfun p ∂N ω := rfl
      _ = ∫⁻ p in A, ENNReal.ofReal (q * w p) ∂N ω := by
        rw [hgInd, lintegral_indicator hAmeas]
      _ = ∫⁻ p in A, ENNReal.ofReal q * ENNReal.ofReal (w p) ∂N ω := by
        apply lintegral_congr
        intro p
        exact ENNReal.ofReal_mul hq.le
      _ = ENNReal.ofReal q * I ω := by
        dsimp [I]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hLHS_eq : (∫ ω, Real.exp (-q * (T.β * (t : ℝ) + (I ω).toReal)) ∂P) =
      ∫ ω, Real.exp (-(T.β * q * (t : ℝ))) * Real.exp (-(J ω).toReal) ∂P := by
    apply integral_congr_ae
    filter_upwards [hfinW] with ω hI
    have hJto : (J ω).toReal = q * (I ω).toReal := by
      rw [hJ_eq ω, ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le]
    rw [hJto]
    have hExpAdd :
        -q * (T.β * (t : ℝ) + (I ω).toReal) =
          -(T.β * q * (t : ℝ)) + -(q * (I ω).toReal) := by ring
    rw [hExpAdd, Real.exp_add]
  have hIntM := spineAuxLaplaceIntensityIntegral hT hf hf0 hf1 hq t
  calc
    (∫ ω, Real.exp (-q * (T.β * (t : ℝ) + (I ω).toReal)) ∂P)
      = ∫ ω, Real.exp (-(T.β * q * (t : ℝ))) * Real.exp (-(J ω).toReal) ∂P := hLHS_eq
    _ = Real.exp (-(T.β * q * (t : ℝ))) *
          ∫ ω, Real.exp (-(J ω).toReal) ∂P := by
        rw [integral_const_mul]
    _ = Real.exp (-(T.β * q * (t : ℝ))) *
          Real.exp (-(∫ p : ℝ × ℝ × ℝ,
            1 - Real.exp (-(g p : ℝ)) ∂spinePoissonIntensity T)) := by
        rw [show (∫ ω, Real.exp (-(J ω).toReal) ∂P) =
            Real.exp (-(∫ p : ℝ × ℝ × ℝ,
              1 - Real.exp (-(g p : ℝ)) ∂spinePoissonIntensity T)) from hExp]
    _ = Real.exp (-(T.β * q * (t : ℝ))) *
          Real.exp (-((t : ℝ) * ∫ m : ℝ × ℝ,
            (1 - Real.exp (-(q * (f m.2 * m.1)))) ∂spineMarkMeasure T)) := by
        rw [hIntM]
    _ = Real.exp (-(t : ℝ) * spineExponent T f q) := by
        rw [← Real.exp_add]
        congr 1
        unfold spineExponent
        ring

private lemma measurable_spinePoissonProcesses {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple}
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T))
    (t : ℝ≥0) :
    Measurable fun ω => spinePoissonProcesses T (N ω) t := by
  let A : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ (t : ℝ)}
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_const
  have hrest : Measurable fun ω => (N ω).restrict A :=
    (spineAuxMeasurableRestrict hA).comp hN.measurable
  have htot : Measurable fun ω => spineAuxTotal (T.β * (t : ℝ)) ((N ω).restrict A) :=
    (measurable_spineAuxTotal _).comp hrest
  have hfun : (fun ω => spinePoissonProcesses T (N ω) t) =
      fun ω => spineAuxTotal (T.β * (t : ℝ)) ((N ω).restrict A) := by
    funext ω
    exact spinePoissonProcesses_eq_total (T := T) (N ω) t
  rw [hfun]
  exact htot

private lemma spineAuxStationary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T)) :
    ∀ s t : ℝ≥0,
      IdentDistrib
        (fun ω => spinePoissonProcesses T (N ω) (s + t) - spinePoissonProcesses T (N ω) s)
        (fun ω => spinePoissonProcesses T (N ω) t) P P := by
  intro s t
  let η : Measure (ℝ × ℝ × ℝ) := spinePoissonIntensity T
  let A : Set (ℝ × ℝ × ℝ) := {p | (s : ℝ) < p.1 ∧ p.1 ≤ (s : ℝ) + (t : ℝ)}
  let B : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ≤ (t : ℝ)}
  let d : ℝ := T.β * (t : ℝ)
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  have hN_A : IsPoissonRandomMeasure P (fun ω => (N ω).restrict A) (η.restrict A) :=
    hN.restrict hA
  have hN_B : IsPoissonRandomMeasure P (fun ω => (N ω).restrict B) (η.restrict B) :=
    hN.restrict hB
  have htrans : (η.restrict A).map (spineAuxTranslate (s : ℝ)) = η.restrict B :=
    spinePoissonIntensity_translate_restrict hT s.coe_nonneg
  have hN_A_map : IsPoissonRandomMeasure P
      (fun ω => ((N ω).restrict A).map (spineAuxTranslate (s : ℝ))) (η.restrict B) := by
    have hm := isPoissonRandomMeasure_map_equiv hN_A (spineAuxTranslate (s : ℝ))
    rwa [htrans] at hm
  have hηB : SigmaFinite (η.restrict B) :=
    spineAuxSigmaFiniteRestrict (μ := η)
      (hμ := sigmaFinite_spinePoissonIntensity hT) B
  have hident : IdentDistrib
      (fun ω => ((N ω).restrict A).map (spineAuxTranslate (s : ℝ)))
      (fun ω => (N ω).restrict B) P P :=
    spineAuxIdentDistribPoisson hN_A_map hN_B (hη := hηB)
  have hbase := hident.comp (measurable_spineAuxTotal d)
  have hInc_eq : (fun ω =>
        spinePoissonProcesses T (N ω) (s + t) - spinePoissonProcesses T (N ω) s) =ᵐ[P]
      fun ω => spineAuxTotal d (((N ω).restrict A).map (spineAuxTranslate (s : ℝ))) := by
    filter_upwards [ae_spineAllIntegrals_lt_top hT hN] with ω hω
    have hle : s ≤ s + t := le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ t from zero_le)
    have hsub := spineAuxTotal_sub_slice_eq (T := T) (μ := N ω) (a := s) (b := s + t) hle
      (hω s).1 (hω s).2.1 (hω s).2.2.1 (hω s).2.2.2
      (hω (s + t)).1 (hω (s + t)).2.1 (hω (s + t)).2.2.1 (hω (s + t)).2.2.2
    rw [spinePoissonProcesses_eq_total (T := T) (N ω) (s + t),
      spinePoissonProcesses_eq_total (T := T) (N ω) s]
    rw [hsub]
    rw [spineAuxTotal_map_translate]
    have hset : {p : ℝ × ℝ × ℝ | (s : ℝ) < p.1 ∧ p.1 ≤ ((s + t : ℝ≥0) : ℝ)} = A := by
      ext p
      simp [A, NNReal.coe_add]
    rw [hset]
    have hdrift : T.β * (((s + t : ℝ≥0) : ℝ) - (s : ℝ)) = d := by
      simp only [d, NNReal.coe_add]
      ring
    rw [hdrift]
  have hXt_eq : (fun ω => spinePoissonProcesses T (N ω) t) =ᵐ[P]
      fun ω => spineAuxTotal d ((N ω).restrict B) := by
    filter_upwards [spineAeTimeZero_eq_zero hT hN] with ω h0
    rw [spinePoissonProcesses_eq_total (T := T) (N ω) t]
    exact (spineAuxTotal_restrict_eq (d := d) (μ := N ω) (t := (t : ℝ))
      t.coe_nonneg h0).symm
  refine ⟨?_, ?_, ?_⟩
  · have hm : Measurable (fun ω =>
        spinePoissonProcesses T (N ω) (s + t) - spinePoissonProcesses T (N ω) s) :=
      (measurable_spinePoissonProcesses hN (s + t)).sub
        (measurable_spinePoissonProcesses hN s)
    exact hm.aemeasurable
  · exact (measurable_spinePoissonProcesses hN t).aemeasurable
  · have hmap1 : P.map (fun ω =>
        spinePoissonProcesses T (N ω) (s + t) - spinePoissonProcesses T (N ω) s) =
        P.map (fun ω => spineAuxTotal d (((N ω).restrict A).map (spineAuxTranslate (s : ℝ)))) :=
      Measure.map_congr hInc_eq
    have hmap2 : P.map (fun ω => spineAuxTotal d ((N ω).restrict B)) =
        P.map (fun ω => spinePoissonProcesses T (N ω) t) :=
      Measure.map_congr hXt_eq.symm
    exact hmap1.trans (hbase.map_eq.trans hmap2)

/-- The processes of the Poisson model have independent and stationary increments and explicit Laplace transforms. -/
theorem spinePoissonProcesses_laplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T)) :
    let X := fun (t : ℝ≥0) (ω : Ω) => spinePoissonProcesses T (N ω) t
    (∀ᵐ ω ∂P, X 0 ω = 0 ∧ ∀ t : ℝ≥0,
      (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}, ENNReal.ofReal p.2.1 ∂N ω) < ⊤) ∧
    HasIndepIncrements X P ∧
    (∀ s t : ℝ≥0, IdentDistrib (fun ω => X (s + t) ω - X s ω) (X t) P P) ∧
    ∀ (t : ℝ≥0) (q : ℝ), 0 < q →
      (∫ ω, Real.exp (-q * (X t ω).1) ∂P) =
        Real.exp (-(t : ℝ) * (deriv T.psi q + T.d - T.β * q)) ∧
      (∫ ω, Real.exp (-q * (X t ω).2.1) ∂P) =
        Real.exp (-(t : ℝ) * (T.psi q / q + T.d)) ∧
      (∫ ω, Real.exp (-q * (X t ω).2.2.1) ∂P) =
        Real.exp (-(t : ℝ) * (T.psi (q / 2) / (q / 2) + T.d + T.β * q / 2)) ∧
      (∫ ω, Real.exp (-q * (X t ω).2.2.2) ∂P) =
        Real.exp (-(t : ℝ) * (spineLabelLaplaceIntegral T q + T.β * q)) := by
  dsimp only
  have hfirst : ∀ᵐ ω ∂P,
      spinePoissonProcesses T (N ω) 0 = 0 ∧ ∀ t : ℝ≥0,
        (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}, ENNReal.ofReal p.2.1 ∂N ω) < ⊤ := by
    filter_upwards [spineAeTimeZero_eq_zero hT hN,
      ae_spineSizeIntegral_all_lt_top hT hN] with ω h0 hsize
    constructor
    · rw [spinePoissonProcesses_eq_total (T := T) (N ω) 0]
      exact spineAuxTotal_zero_of_measure_zero (T := T) (μ := N ω) h0
    · exact hsize
  refine ⟨hfirst, spineAuxHasIndepIncrements hT hN, spineAuxStationary hT hN, ?_⟩
  intro t q hq
  have hf1m : Measurable fun _ : ℝ => (1 : ℝ) := measurable_const
  have hf1_0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (1 : ℝ) := fun _ _ => zero_le_one
  have hf1_1 : ∀ u ∈ Icc (0 : ℝ) 1, (1 : ℝ) ≤ 1 := fun _ _ => le_rfl
  have hf2m : Measurable fun u : ℝ => u := measurable_id
  have hf2_0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ u := fun _ hu => hu.1
  have hf2_1 : ∀ u ∈ Icc (0 : ℝ) 1, u ≤ 1 := fun _ hu => hu.2
  have hf3m : Measurable fun u : ℝ => min u (1 - u) :=
    measurable_id.min (measurable_const.sub measurable_id)
  have hf3_0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ min u (1 - u) :=
    fun _ hu => le_min hu.1 (sub_nonneg.mpr hu.2)
  have hf3_1 : ∀ u ∈ Icc (0 : ℝ) 1, min u (1 - u) ≤ 1 :=
    fun _ hu => (min_le_left _ _).trans hu.2
  have hf4m : Measurable fun u : ℝ => u * (1 - u) :=
    measurable_id.mul (measurable_const.sub measurable_id)
  have hf4_0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ u * (1 - u) :=
    fun _ hu => mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
  have hf4_1 : ∀ u ∈ Icc (0 : ℝ) 1, u * (1 - u) ≤ 1 := by
    intro u hu
    calc
      u * (1 - u) ≤ 1 * 1 :=
        mul_le_mul hu.2 (by linarith [hu.1]) (sub_nonneg.mpr hu.2) zero_le_one
      _ = 1 := one_mul _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := spineAuxLaplaceWeight (T := T) hT hN (f := fun _ : ℝ => (1 : ℝ))
      hf1m hf1_0 hf1_1 hq t
    rw [spineExponent_one hT hq] at h
    simpa [spinePoissonProcesses, spineAuxWeight] using h
  · have h := spineAuxLaplaceWeight (T := T) hT hN (f := fun u : ℝ => u)
      hf2m hf2_0 hf2_1 hq t
    rw [spineExponent_id hT hq] at h
    simpa [spinePoissonProcesses, spineAuxWeight] using h
  · have h := spineAuxLaplaceWeight (T := T) hT hN (f := fun u : ℝ => min u (1 - u))
      hf3m hf3_0 hf3_1 hq t
    rw [spineExponent_min hT hq] at h
    simpa [spinePoissonProcesses, spineAuxWeight] using h
  · have h := spineAuxLaplaceWeight (T := T) hT hN (f := fun u : ℝ => u * (1 - u))
      hf4m hf4_0 hf4_1 hq t
    rw [spineExponent_mul hT hq] at h
    simpa [spinePoissonProcesses, spineAuxWeight] using h

end LevyMaps
