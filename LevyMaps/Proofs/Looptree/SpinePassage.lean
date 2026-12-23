module

public import LevyMaps.Proofs.Looptree.SpineLaplace
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Analysis.PSeries

/-!
# The sizes before the first passage of the shorter sides
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Probability
open scoped ENNReal NNReal

private lemma spinePoissonIntensity_eq_prod (T : LevyTriple) :
    spinePoissonIntensity T = (volume.restrict (Ici (0 : ℝ))).prod (spineMarkMeasure T) := rfl

private lemma spineMarkMeasure_prod_Iic_zero {T : LevyTriple} (hT : T.Admissible) :
    spineMarkMeasure T {p : ℝ × ℝ | p.1 ≤ 0} = 0 := by
  have h1 : (T.π.withDensity ENNReal.ofReal) (Iic (0 : ℝ)) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic]
    rw [Measure.restrict_eq_zero.mpr hT.measure_Iic_zero]
    exact lintegral_zero_measure _
  have hset : {p : ℝ × ℝ | p.1 ≤ 0} = Iic (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext p
    simp
  rw [spineMarkMeasure, hset, Measure.prod_prod, h1, zero_mul]

private lemma spineMarkMeasure_snd_Iic_zero {T : LevyTriple} (_hT : T.Admissible) :
    spineMarkMeasure T {p : ℝ × ℝ | p.2 ≤ 0} = 0 := by
  have h1 : (volume.restrict (Icc (0 : ℝ) 1)) (Iic (0 : ℝ)) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iic]
    have hset : Iic (0 : ℝ) ∩ Icc (0 : ℝ) 1 = {0} := by
      ext x
      simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨hx, h0, _⟩
        exact le_antisymm hx h0
      · rintro rfl
        norm_num
    rw [hset, Real.volume_singleton]
  have hset : {p : ℝ × ℝ | p.2 ≤ 0} = (univ : Set ℝ) ×ˢ Iic (0 : ℝ) := by
    ext p
    simp
  rw [spineMarkMeasure, hset, Measure.prod_prod, h1, mul_zero]

private lemma spineMarkMeasure_snd_Ici_one {T : LevyTriple} (_hT : T.Admissible) :
    spineMarkMeasure T {p : ℝ × ℝ | 1 ≤ p.2} = 0 := by
  have h1 : (volume.restrict (Icc (0 : ℝ) 1)) (Ici (1 : ℝ)) = 0 := by
    rw [Measure.restrict_apply measurableSet_Ici]
    have hset : Ici (1 : ℝ) ∩ Icc (0 : ℝ) 1 = {1} := by
      ext x
      simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_singleton_iff]
      constructor
      · rintro ⟨hx, _, h1⟩
        exact le_antisymm h1 hx
      · rintro rfl
        norm_num
    rw [hset, Real.volume_singleton]
  have hset : {p : ℝ × ℝ | 1 ≤ p.2} = (univ : Set ℝ) ×ˢ Ici (1 : ℝ) := by
    ext p
    simp
  rw [spineMarkMeasure, hset, Measure.prod_prod, h1, mul_zero]

private def spineBadSet : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ≤ 0 ∨ p.2.1 ≤ 0 ∨ p.2.2 ≤ 0 ∨ 1 ≤ p.2.2}

private lemma measurableSet_spineBadSet : MeasurableSet spineBadSet := by
  unfold spineBadSet
  measurability

private lemma spinePoissonIntensity_spineBadSet {T : LevyTriple} (hT : T.Admissible) :
    spinePoissonIntensity T spineBadSet = 0 := by
  have : SigmaFinite (spineMarkMeasure T) := sigmaFinite_spineMarkMeasure hT
  let B1 : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ 0}
  let B2 : Set (ℝ × ℝ × ℝ) := {p | p.2.1 ≤ 0}
  let B3 : Set (ℝ × ℝ × ℝ) := {p | p.2.2 ≤ 0}
  let B4 : Set (ℝ × ℝ × ℝ) := {p | 1 ≤ p.2.2}
  have hB1 : B1 = Iic (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ)) := by
    ext p; simp [B1]
  have hB2 : B2 = (univ : Set ℝ) ×ˢ {q : ℝ × ℝ | q.1 ≤ 0} := by
    ext p; simp [B2]
  have hB3 : B3 = (univ : Set ℝ) ×ˢ {q : ℝ × ℝ | q.2 ≤ 0} := by
    ext p; simp [B3]
  have hB4 : B4 = (univ : Set ℝ) ×ˢ {q : ℝ × ℝ | 1 ≤ q.2} := by
    ext p; simp [B4]
  have hm1 : spinePoissonIntensity T B1 = 0 := by
    rw [spinePoissonIntensity_eq_prod, hB1, Measure.prod_prod]
    have : (volume.restrict (Ici (0 : ℝ))) (Iic (0 : ℝ)) = 0 := by
      rw [Measure.restrict_apply measurableSet_Iic]
      have hset : Iic (0 : ℝ) ∩ Ici (0 : ℝ) = {0} := by
        ext x; simp [le_antisymm_iff]
      rw [hset, Real.volume_singleton]
    rw [this, zero_mul]
  have hm2 : spinePoissonIntensity T B2 = 0 := by
    rw [spinePoissonIntensity_eq_prod, hB2, Measure.prod_prod, spineMarkMeasure_prod_Iic_zero hT,
      mul_zero]
  have hm3 : spinePoissonIntensity T B3 = 0 := by
    rw [spinePoissonIntensity_eq_prod, hB3, Measure.prod_prod, spineMarkMeasure_snd_Iic_zero hT,
      mul_zero]
  have hm4 : spinePoissonIntensity T B4 = 0 := by
    rw [spinePoissonIntensity_eq_prod, hB4, Measure.prod_prod, spineMarkMeasure_snd_Ici_one hT,
      mul_zero]
  have hsub : spineBadSet ⊆ B1 ∪ B2 ∪ B3 ∪ B4 := by
    intro p hp
    simp only [spineBadSet, B1, B2, B3, B4, Set.mem_union, Set.mem_ofPred_eq] at hp ⊢
    tauto
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff]
  exact ⟨measure_union_null_iff.mpr ⟨measure_union_null_iff.mpr ⟨hm1, hm2⟩, hm3⟩, hm4⟩

private lemma poissonMeasure_zero_eq_dirac : poissonMeasure (0 : ℝ≥0) = Measure.dirac 0 := by
  rw [Measure.ext_iff_singleton]
  intro n
  rw [poissonMeasure_singleton]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hpow : (0 : ℝ≥0) ^ n = 0 := zero_pow hn
    simp [hn]

private lemma isPoissonRandomMeasure_ae_measure_eq_zero {Ω M : Type*} [MeasurableSpace Ω]
    [MeasurableSpace M] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure M}
    {η : Measure M} (hξ : IsPoissonRandomMeasure P ξ η) {A : Set M} (hA : MeasurableSet A)
    (hη : η A = 0) : ∀ᵐ ω ∂P, ξ ω A = 0 := by
  classical
  have hfin : η A < ⊤ := by rw [hη]; exact ENNReal.zero_lt_top
  have hpois := hξ.poisson A hA hfin
  rw [hη, ENNReal.toNNReal_zero, poissonMeasure_zero_eq_dirac] at hpois
  have hf_meas : Measurable (fun ω => ⌊ENNReal.toNNReal (ξ ω A)⌋₊) := by
    have h1 : Measurable (fun μ : Measure M => μ A) := Measure.measurable_coe hA
    exact Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp (h1.comp hξ.measurable))
  have hpre : P ((fun ω => ⌊ENNReal.toNNReal (ξ ω A)⌋₊) ⁻¹' {0}) = 1 := by
    have h := congrArg (fun μ : Measure ℕ => μ {0}) hpois
    rw [Measure.map_apply hf_meas (measurableSet_singleton 0)] at h
    simpa using h
  have hfloor : ∀ᵐ ω ∂P, ⌊ENNReal.toNNReal (ξ ω A)⌋₊ = 0 := by
    rw [ae_iff]
    have hcompl : {ω | ¬ ⌊ENNReal.toNNReal (ξ ω A)⌋₊ = 0} =
        ((fun ω => ⌊ENNReal.toNNReal (ξ ω A)⌋₊) ⁻¹' {0})ᶜ := by
      ext ω; simp [eq_comm]
    rw [hcompl, measure_compl (hf_meas (measurableSet_singleton 0)) (measure_ne_top P _)]
    simp [hpre]
  have hcount := hξ.counting A hA hfin
  filter_upwards [hfloor, hcount] with ω hf ⟨points, hpts⟩
  have hval : ξ ω A = ((points.countP (fun p => decide (p ∈ A)) : ℕ) : ℝ≥0∞) := by
    have hrest := congrArg (fun μ : Measure M => μ A) hpts
    simp only [Measure.restrict_apply hA, inter_self] at hrest
    rw [hrest]
    clear hrest hpts
    induction points with
    | nil => simp
    | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Measure.add_apply, List.countP_cons]
        have hdirac : Measure.dirac a A = if a ∈ A then (1 : ℝ≥0∞) else 0 := by
          rw [Measure.dirac_apply' a hA]
          by_cases ha : a ∈ A <;> simp [ha]
        rw [hdirac, ih]
        by_cases ha : a ∈ A <;> simp [ha, Nat.cast_add, add_comm]
  rw [hval] at hf ⊢
  have hfloor_nat : ⌊(points.countP (fun p => decide (p ∈ A)) : ℝ≥0)⌋₊ = 0 := by
    simpa using hf
  have hlt : (points.countP (fun p => decide (p ∈ A)) : ℝ≥0) < 1 :=
    Nat.floor_eq_zero.mp hfloor_nat
  have hnat : points.countP (fun p => decide (p ∈ A)) = 0 := by
    have hltNat : points.countP (fun p => decide (p ∈ A)) < 1 := by exact_mod_cast hlt
    omega
  rw [hnat]
  simp

private lemma ae_spinePoisson_bad {T : LevyTriple} (hT : T.Admissible) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure (ℝ × ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T)) :
    ∀ᵐ ω ∂P, N ω spineBadSet = 0 :=
  isPoissonRandomMeasure_ae_measure_eq_zero hN measurableSet_spineBadSet (spinePoissonIntensity_spineBadSet hT)

private def spineSizeInt (N : Measure (ℝ × ℝ × ℝ)) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}, ENNReal.ofReal p.2.1 ∂N

private def spineRightInt (N : Measure (ℝ × ℝ × ℝ)) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}, ENNReal.ofReal (p.2.2 * p.2.1) ∂N

private def spineMinInt (N : Measure (ℝ × ℝ × ℝ)) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)},
    ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂N

private lemma spinePoissonProcesses_fst (T : LevyTriple) (N : Measure (ℝ × ℝ × ℝ)) (t : ℝ≥0) :
    (spinePoissonProcesses T N t).1 = T.β * (t : ℝ) + (spineSizeInt N t).toReal := rfl

private lemma spinePoissonProcesses_snd_fst (T : LevyTriple) (N : Measure (ℝ × ℝ × ℝ)) (t : ℝ≥0) :
    (spinePoissonProcesses T N t).2.1 = T.β * (t : ℝ) + (spineRightInt N t).toReal := rfl

private lemma spinePoissonProcesses_snd_snd_fst (T : LevyTriple) (N : Measure (ℝ × ℝ × ℝ))
    (t : ℝ≥0) :
    (spinePoissonProcesses T N t).2.2.1 = T.β * (t : ℝ) + (spineMinInt N t).toReal := rfl

private lemma support_pos {p : ℝ × ℝ × ℝ} (hp : p ∉ spineBadSet) :
    0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < 1 := by
  simp only [spineBadSet, Set.mem_ofPred_eq, not_or] at hp
  exact ⟨lt_of_not_ge hp.1, lt_of_not_ge hp.2.1, lt_of_not_ge hp.2.2.1,
    lt_of_not_ge hp.2.2.2⟩

private lemma spineSizeInt_mono (N : Measure (ℝ × ℝ × ℝ)) {s t : ℝ≥0} (hst : s ≤ t) :
    spineSizeInt N s ≤ spineSizeInt N t := by
  unfold spineSizeInt
  exact lintegral_mono_set (fun p hp => by simpa using hp.trans (by exact_mod_cast hst))

private lemma spineRightInt_mono (N : Measure (ℝ × ℝ × ℝ)) {s t : ℝ≥0} (hst : s ≤ t) :
    spineRightInt N s ≤ spineRightInt N t := by
  unfold spineRightInt
  exact lintegral_mono_set (fun p hp => by simpa using hp.trans (by exact_mod_cast hst))

private lemma spineMinInt_mono (N : Measure (ℝ × ℝ × ℝ)) {s t : ℝ≥0} (hst : s ≤ t) :
    spineMinInt N s ≤ spineMinInt N t := by
  unfold spineMinInt
  exact lintegral_mono_set (fun p hp => by simpa using hp.trans (by exact_mod_cast hst))

private lemma spineRightInt_le_size (N : Measure (ℝ × ℝ × ℝ)) (hB : N spineBadSet = 0)
    (t : ℝ≥0) : spineRightInt N t ≤ spineSizeInt N t := by
  unfold spineRightInt spineSizeInt
  refine setLIntegral_mono_ae' (by measurability) ?_
  have hB_ae : ∀ᵐ p ∂N, p ∉ spineBadSet := measure_eq_zero_iff_ae_notMem.mp hB
  filter_upwards [hB_ae] with p hp _
  have hpos := support_pos hp
  have hx0 : 0 ≤ p.2.1 := hpos.2.1.le
  have hu1 : p.2.2 ≤ 1 := hpos.2.2.2.le
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hx0 hu1)

private lemma spineMinInt_le_size (N : Measure (ℝ × ℝ × ℝ)) (hB : N spineBadSet = 0)
    (t : ℝ≥0) : spineMinInt N t ≤ spineSizeInt N t := by
  unfold spineMinInt spineSizeInt
  refine setLIntegral_mono_ae' (by measurability) ?_
  have hB_ae : ∀ᵐ p ∂N, p ∉ spineBadSet := measure_eq_zero_iff_ae_notMem.mp hB
  filter_upwards [hB_ae] with p hp _
  have hpos := support_pos hp
  have hx0 : 0 ≤ p.2.1 := hpos.2.1.le
  have hv1 : min p.2.2 (1 - p.2.2) ≤ 1 :=
    (min_le_left p.2.2 (1 - p.2.2)).trans hpos.2.2.2.le
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hx0 hv1)

private lemma measurable_spineTotal {Ω : Type*} [MeasurableSpace Ω] {T : LevyTriple}
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : Measurable N) (t : ℝ≥0)
    {w : ℝ × ℝ × ℝ → ℝ} (hw : Measurable w) :
    Measurable fun ω => T.β * (t : ℝ) +
      (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}, ENNReal.ofReal (w p) ∂N ω).toReal := by
  have hset : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)} := by measurability
  have hf : Measurable (fun p : ℝ × ℝ × ℝ =>
      ({p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}).indicator (fun p => ENNReal.ofReal (w p)) p) :=
    (hw.ennreal_ofReal).indicator hset
  have hlin : Measurable fun ω => ∫⁻ p, ({p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}).indicator
      (fun p => ENNReal.ofReal (w p)) p ∂N ω :=
    (Measure.measurable_lintegral hf).comp hN
  have hlin' : Measurable fun ω => ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)},
      ENNReal.ofReal (w p) ∂N ω := by
    simpa only [lintegral_indicator hset] using hlin
  exact measurable_const.add hlin'.ennreal_toReal

private lemma measurable_spineProcess_fst {Ω : Type*} [MeasurableSpace Ω] {T : LevyTriple}
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : Measurable N) (t : ℝ≥0) :
    Measurable fun ω => (spinePoissonProcesses T (N ω) t).1 := by
  simpa [spinePoissonProcesses] using
    measurable_spineTotal (T := T) (N := N) hN t (w := fun p => p.2.1) (by measurability)

private lemma measurable_spineProcess_snd_fst {Ω : Type*} [MeasurableSpace Ω] {T : LevyTriple}
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : Measurable N) (t : ℝ≥0) :
    Measurable fun ω => (spinePoissonProcesses T (N ω) t).2.1 := by
  simpa [spinePoissonProcesses] using
    measurable_spineTotal (T := T) (N := N) hN t (w := fun p => p.2.2 * p.2.1) (by measurability)

private lemma measurable_spineProcess_snd_snd_fst {Ω : Type*} [MeasurableSpace Ω] {T : LevyTriple}
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : Measurable N) (t : ℝ≥0) :
    Measurable fun ω => (spinePoissonProcesses T (N ω) t).2.2.1 := by
  simpa [spinePoissonProcesses] using
    measurable_spineTotal (T := T) (N := N) hN t
      (w := fun p => min p.2.2 (1 - p.2.2) * p.2.1) (by measurability)

private lemma tendsto_spineIntegral_nhdsGT_zero (N : Measure (ℝ × ℝ × ℝ))
    (hB : N spineBadSet = 0) (hfin : spineSizeInt N 1 < ⊤)
    {w : ℝ × ℝ × ℝ → ℝ} (hw_meas : Measurable w)
    (hw : ∀ p, p ∉ spineBadSet → w p ≤ p.2.1) :
    Tendsto (fun s : ℝ≥0 => (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)},
      ENNReal.ofReal (w p) ∂N).toReal) (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ≥0 → ℝ × ℝ × ℝ → ℝ≥0∞ := fun s p =>
    ({p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)}).indicator (fun p => ENNReal.ofReal (w p)) p
  let Bnd : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p =>
    ({p : ℝ × ℝ × ℝ | p.1 ≤ ((1 : ℝ≥0) : ℝ)}).indicator (fun p => ENNReal.ofReal p.2.1) p
  have hset : ∀ s : ℝ≥0, MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)} := by
    intro s; measurability
  have hF_meas : ∀ s : ℝ≥0, Measurable (F s) := by
    intro s
    exact (hw_meas.ennreal_ofReal).indicator (hset s)
  have hB_ae : ∀ᵐ p ∂N, p ∉ spineBadSet := measure_eq_zero_iff_ae_notMem.mp hB
  have h_bound : ∀ᶠ s in 𝓝[>] (0 : ℝ≥0), ∀ᵐ p ∂N, F s p ≤ Bnd p := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < 1 by norm_num)] with s hs
    filter_upwards [hB_ae] with p hp
    by_cases hps : p.1 ≤ (s : ℝ)
    · have hp1 : p.1 ≤ ((1 : ℝ≥0) : ℝ) := by
        exact hps.trans (by exact_mod_cast hs.2.le)
      have hms : p ∈ ({p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)} : Set (ℝ × ℝ × ℝ)) := hps
      have hm1 : p ∈ ({p : ℝ × ℝ × ℝ | p.1 ≤ ((1 : ℝ≥0) : ℝ)} : Set (ℝ × ℝ × ℝ)) := by
        simpa using hp1
      simp only [F, Bnd, Set.indicator_of_mem hms, Set.indicator_of_mem hm1]
      exact ENNReal.ofReal_le_ofReal (hw p hp)
    · have hmem : p ∉ ({p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)} : Set (ℝ × ℝ × ℝ)) := by
        simpa using hps
      simp [F, hmem]
  have h_lim : ∀ᵐ p ∂N, Tendsto (fun s : ℝ≥0 => F s p) (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
    filter_upwards [hB_ae] with p hp
    have hp0 : 0 < p.1 := (support_pos hp).1
    let r : ℝ≥0 := (p.1 / 2).toNNReal
    have hrpos : (0 : ℝ≥0) < r := Real.toNNReal_pos.mpr (by linarith)
    have hEq : (fun s : ℝ≥0 => F s p) =ᶠ[𝓝[>] (0 : ℝ≥0)] fun _ => (0 : ℝ≥0∞) := by
      filter_upwards [Ioo_mem_nhdsGT hrpos] with s hs
      have hsr : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hs.2.le
      have hrlt : (r : ℝ) < p.1 := by
        have hp_half : 0 ≤ p.1 / 2 := by linarith
        rw [show (r : ℝ) = p.1 / 2 from Real.coe_toNNReal _ hp_half]
        linarith
      have hnot : ¬ p.1 ≤ (s : ℝ) := not_le.mpr (lt_of_le_of_lt hsr hrlt)
      have hmem : p ∉ ({p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)} : Set (ℝ × ℝ × ℝ)) := by
        simpa using hnot
      simp [F, hmem]
    exact tendsto_const_nhds.congr' hEq.symm
  have h_fin : ∫⁻ p, Bnd p ∂N ≠ ∞ := by
    have hEq : (∫⁻ p, Bnd p ∂N) = spineSizeInt N 1 := by
      simp only [Bnd]
      rw [lintegral_indicator (hset 1)]
      rfl
    rw [hEq]
    exact hfin.ne
  have htend : Tendsto (fun s : ℝ≥0 => ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)},
      ENNReal.ofReal (w p) ∂N) (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (l := 𝓝[>] (0 : ℝ≥0)) (F := F) (f := fun _ => (0 : ℝ≥0∞)) (μ := N) Bnd
      (Eventually.of_forall hF_meas) h_bound h_fin h_lim
    simpa only [F, lintegral_indicator (hset _), lintegral_zero] using h
  have hcont : ContinuousAt ENNReal.toReal (0 : ℝ≥0∞) := ENNReal.continuousAt_toReal (by simp)
  have hto := hcont.tendsto.comp htend
  simpa [Function.comp_def, ENNReal.toReal_zero] using hto

private lemma eventually_le_of_lt_coe {t : ℝ≥0} {a : ℝ} (h : a < (t : ℝ)) :
    ∀ᶠ (s : ℝ≥0) in 𝓝[<] t, a ≤ (s : ℝ) := by
  by_cases ha : a ≤ 0
  · exact Eventually.of_forall fun s => ha.trans s.coe_nonneg
  · have ha' : 0 < a := lt_of_not_ge ha
    obtain ⟨r, har, hrt⟩ := exists_between h
    let u : ℝ≥0 := r.toNNReal
    have hur : (u : ℝ) = r := Real.coe_toNNReal r (by linarith)
    have hult : u < t := by
      have hultR : (u : ℝ) < (t : ℝ) := by rw [hur]; exact hrt
      exact_mod_cast hultR
    filter_upwards [Ioo_mem_nhdsLT hult] with s hs
    have hsu : (u : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1.le
    linarith

private lemma tendsto_spineInt_leftLim (N : Measure (ℝ × ℝ × ℝ)) (t : ℝ≥0) (ht : 0 < t)
    {w : ℝ × ℝ × ℝ → ℝ} (hw_meas : Measurable w)
    (hfin : (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)},
      ENNReal.ofReal (w p) ∂N) < ⊤) :
    Tendsto (fun s : ℝ≥0 => (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)},
      ENNReal.ofReal (w p) ∂N).toReal) (𝓝[<] t)
      (𝓝 ((∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 < (t : ℝ)},
        ENNReal.ofReal (w p) ∂N).toReal)) := by
  let F : ℝ≥0 → ℝ × ℝ × ℝ → ℝ≥0∞ := fun s p =>
    ({p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)}).indicator (fun p => ENNReal.ofReal (w p)) p
  let Bnd : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p =>
    ({p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)}).indicator (fun p => ENNReal.ofReal (w p)) p
  let Lim : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p =>
    ({p : ℝ × ℝ × ℝ | p.1 < (t : ℝ)}).indicator (fun p => ENNReal.ofReal (w p)) p
  have hset : ∀ s : ℝ≥0, MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)} := by
    intro s; measurability
  have hset_lt : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 < (t : ℝ)} := by measurability
  have hF_meas : ∀ s : ℝ≥0, Measurable (F s) := fun s =>
    (hw_meas.ennreal_ofReal).indicator (hset s)
  have h_bound : ∀ᶠ s in 𝓝[<] t, ∀ᵐ p ∂N, F s p ≤ Bnd p := by
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    refine ae_of_all _ ?_
    intro p
    by_cases hps : p.1 ≤ (s : ℝ)
    · have hpt : p.1 ≤ (t : ℝ) := hps.trans (by exact_mod_cast hs.2.le)
      have hms : p ∈ ({p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)} : Set (ℝ × ℝ × ℝ)) := hps
      have hmt : p ∈ ({p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)} : Set (ℝ × ℝ × ℝ)) := hpt
      simp only [F, Bnd, Set.indicator_of_mem hms, Set.indicator_of_mem hmt]
      exact le_rfl
    · have hms : p ∉ ({p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)} : Set (ℝ × ℝ × ℝ)) := by
        simpa using hps
      simp [F, hms]
  have h_lim : ∀ᵐ p ∂N, Tendsto (fun s : ℝ≥0 => F s p) (𝓝[<] t) (𝓝 (Lim p)) := by
    refine ae_of_all _ ?_
    intro p
    by_cases hpt : p.1 < (t : ℝ)
    · have hmlim : p ∈ ({p : ℝ × ℝ × ℝ | p.1 < (t : ℝ)} : Set _) := hpt
      have hLim_eq : Lim p = ENNReal.ofReal (w p) := by
        simp [Lim, hmlim]
      rw [hLim_eq]
      have hEq : (fun s : ℝ≥0 => F s p) =ᶠ[𝓝[<] t] fun _ => ENNReal.ofReal (w p) := by
        filter_upwards [eventually_le_of_lt_coe hpt] with s hs
        have hms : p ∈ ({p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)} : Set _) := hs
        simp [F, hms]
      exact tendsto_const_nhds.congr' hEq.symm
    · have hnotlt : ¬ p.1 < (t : ℝ) := hpt
      have hLim0 : Lim p = 0 := by
        have hms : p ∉ ({p : ℝ × ℝ × ℝ | p.1 < (t : ℝ)} : Set _) := by
          simpa using hnotlt
        simp [Lim, hms]
      rw [hLim0]
      have hEq : (fun s : ℝ≥0 => F s p) =ᶠ[𝓝[<] t] fun _ => (0 : ℝ≥0∞) := by
        filter_upwards [Ioo_mem_nhdsLT ht] with s hs
        have hst : (s : ℝ) < (t : ℝ) := by exact_mod_cast hs.2
        have hnotle : ¬ p.1 ≤ (s : ℝ) := not_le.mpr (hst.trans_le (le_of_not_gt hpt))
        have hms : p ∉ ({p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)} : Set _) := by
          simpa using hnotle
        simp [F, hms]
      exact tendsto_const_nhds.congr' hEq.symm
  have h_fin : ∫⁻ p, Bnd p ∂N ≠ ∞ := by
    have hEq : (∫⁻ p, Bnd p ∂N) =
        (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)},
          ENNReal.ofReal (w p) ∂N) := by
      exact lintegral_indicator (hset t) _
    rw [hEq]
    exact hfin.ne
  have htend : Tendsto (fun s : ℝ≥0 => ∫⁻ p, F s p ∂N) (𝓝[<] t)
      (𝓝 (∫⁻ p, Lim p ∂N)) :=
    tendsto_lintegral_filter_of_dominated_convergence (l := 𝓝[<] t) (F := F) (f := Lim) (μ := N) Bnd
      (Eventually.of_forall hF_meas) h_bound h_fin h_lim
  have hfun : (fun s : ℝ≥0 => ∫⁻ p, F s p ∂N) =
      fun s : ℝ≥0 => ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)},
        ENNReal.ofReal (w p) ∂N := by
    funext s
    exact lintegral_indicator (hset s) _
  have hLimEq : (∫⁻ p, Lim p ∂N) =
      ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 < (t : ℝ)}, ENNReal.ofReal (w p) ∂N :=
    lintegral_indicator hset_lt _
  rw [hfun, hLimEq] at htend
  have hfin_lt : (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 < (t : ℝ)},
      ENNReal.ofReal (w p) ∂N) < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_set ?_) hfin
    intro p hp
    have hp' : p.1 < (t : ℝ) := hp
    exact hp'.le
  have hcont : ContinuousAt ENNReal.toReal
      (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 < (t : ℝ)}, ENNReal.ofReal (w p) ∂N) :=
    ENNReal.continuousAt_toReal hfin_lt.ne
  have hto := hcont.tendsto.comp htend
  simpa [Function.comp_def] using hto

private lemma volume_Icc_min_lt {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) :
    volume {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ min u (1 - u) < c} = ENNReal.ofReal (2 * c) := by
  have hdisj : Disjoint (Ico (0 : ℝ) c) (Ioc (1 - c) 1) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    have h1 : u < c := hu1.2
    have h2 : 1 - c < u := hu2.1
    linarith
  have hset : {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ min u (1 - u) < c} =
      Ico (0 : ℝ) c ∪ Ioc (1 - c) 1 := by
    ext u
    constructor
    · rintro ⟨⟨hu0, hu1⟩, hmin⟩
      rw [min_lt_iff] at hmin
      rcases hmin with h | h
      · exact Or.inl ⟨hu0, h⟩
      · exact Or.inr ⟨by linarith, hu1⟩
    · intro h
      rcases h with h | h
      · refine ⟨⟨h.1, ?_⟩, ?_⟩
        · have hc1 : c ≤ 1 := by linarith
          exact h.2.le.trans hc1
        · exact lt_of_le_of_lt (min_le_left _ _) h.2
      · refine ⟨⟨?_, h.2⟩, ?_⟩
        · linarith [h.1, hc]
        · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [h.1])
  rw [hset, measure_union hdisj measurableSet_Ioc]
  rw [Real.volume_Ico, Real.volume_Ioc]
  have h1 : c - 0 = c := by ring
  have h2 : 1 - (1 - c) = c := by ring
  rw [h1, h2, ← ENNReal.ofReal_add hc0 hc0]
  ring_nf

private lemma lintegral_spineMarkMeasure_fst {T : LevyTriple} {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ q : ℝ × ℝ, f q.1 ∂spineMarkMeasure T) =
      ∫⁻ x : ℝ, f x ∂(T.π.withDensity ENNReal.ofReal) := by
  rw [spineMarkMeasure]
  have hmeas : AEMeasurable (fun q : ℝ × ℝ => f q.1)
      ((T.π.withDensity ENNReal.ofReal).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    (hf.comp measurable_fst).aemeasurable
  rw [lintegral_prod _ hmeas]
  simp

private lemma lintegral_spineDensity {T : LevyTriple} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : ℝ, f x ∂(T.π.withDensity ENNReal.ofReal)) =
      ∫⁻ x : ℝ, ENNReal.ofReal x * f x ∂T.π := by
  rw [lintegral_withDensity_eq_lintegral_mul T.π ENNReal.measurable_ofReal hf]
  rfl

private lemma lintegral_mark_restrict_u {T : LevyTriple} {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q in {q : ℝ × ℝ | min q.2 (1 - q.2) < c}, f q.1 ∂spineMarkMeasure T)
      = ENNReal.ofReal (2 * c) * ∫⁻ q : ℝ × ℝ, f q.1 ∂spineMarkMeasure T := by
  let B : Set (ℝ × ℝ) := {q | min q.2 (1 - q.2) < c}
  let Bu : Set ℝ := {u | min u (1 - u) < c}
  have hB_meas : MeasurableSet B := by measurability
  have hBu_meas : MeasurableSet Bu := by measurability
  have hF_meas : Measurable (fun q : ℝ × ℝ => f q.1) := hf.comp measurable_fst
  have h1 : (∫⁻ q in B, f q.1 ∂spineMarkMeasure T)
      = ∫⁻ q : ℝ × ℝ, B.indicator (fun q => f q.1) q ∂spineMarkMeasure T := by
    rw [lintegral_indicator hB_meas]
  rw [h1, spineMarkMeasure]
  have hmeas : AEMeasurable (fun q : ℝ × ℝ =>
        B.indicator (fun q : ℝ × ℝ => f q.1) q)
      ((T.π.withDensity ENNReal.ofReal).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    (hF_meas.indicator hB_meas).aemeasurable
  rw [lintegral_prod _ hmeas]
  have hinner : ∀ x : ℝ, (∫⁻ u : ℝ, B.indicator (fun q : ℝ × ℝ => f q.1) (x, u)
        ∂(volume.restrict (Icc (0 : ℝ) 1)))
      = f x * ENNReal.ofReal (2 * c) := by
    intro x
    have hfun : (fun u : ℝ => B.indicator (fun q : ℝ × ℝ => f q.1) (x, u)) =
        Bu.indicator (fun _ => f x) := by
      funext u
      by_cases hu : u ∈ Bu
      · have hxu : (x, u) ∈ B := by simpa [B, Bu] using hu
        simp [Set.indicator_of_mem, hu, hxu]
      · have hxu : (x, u) ∉ B := by simpa [B, Bu] using hu
        simp [Set.indicator_of_notMem, hu, hxu]
    rw [hfun]
    rw [lintegral_indicator hBu_meas]
    rw [setLIntegral_const]
    congr 1
    rw [Measure.restrict_apply hBu_meas]
    have hset : Bu ∩ Icc (0 : ℝ) 1 = {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ min u (1 - u) < c} := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Bu]
      constructor
      · rintro ⟨hmin, hIcc⟩
        exact ⟨hIcc, hmin⟩
      · rintro ⟨hIcc, hmin⟩
        exact ⟨hmin, hIcc⟩
    rw [hset, volume_Icc_min_lt hc0 hc]
  simp_rw [hinner]
  rw [lintegral_mul_const _ hf]
  rw [mul_comm]
  congr 1
  exact (lintegral_spineMarkMeasure_fst (T := T) hf).symm

private lemma lintegral_thinned {T : LevyTriple} (hT : T.Admissible)
    {b c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c},
      f p.2.1 ∂spinePoissonIntensity T)
    = ENNReal.ofReal b * (ENNReal.ofReal (2 * c) *
        ∫⁻ q : ℝ × ℝ, f q.1 ∂spineMarkMeasure T) := by
  have : SigmaFinite (spineMarkMeasure T) := sigmaFinite_spineMarkMeasure hT
  let A : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c}
  let B : Set (ℝ × ℝ) := {q | min q.2 (1 - q.2) < c}
  have hA_meas : MeasurableSet A := by measurability
  have hB_meas : MeasurableSet B := by measurability
  have hF_meas : Measurable (fun p : ℝ × ℝ × ℝ => f p.2.1) :=
    hf.comp (measurable_fst.comp measurable_snd)
  let C : ℝ≥0∞ := ∫⁻ q in B, f q.1 ∂spineMarkMeasure T
  have hC : C = ENNReal.ofReal (2 * c) * ∫⁻ q : ℝ × ℝ, f q.1 ∂spineMarkMeasure T :=
    lintegral_mark_restrict_u hc0 hc hf
  have hinner : ∀ t : ℝ, (∫⁻ q : ℝ × ℝ,
        A.indicator (fun p : ℝ × ℝ × ℝ => f p.2.1) (t, q) ∂spineMarkMeasure T)
      = if t ≤ b then C else 0 := by
    intro t
    by_cases htb : t ≤ b
    · rw [ite_eq_left htb]
      have hEq : (fun q : ℝ × ℝ => A.indicator (fun p : ℝ × ℝ × ℝ => f p.2.1) (t, q)) =
          B.indicator (fun q : ℝ × ℝ => f q.1) := by
        funext q
        by_cases hBq : q ∈ B
        · have hAq : (t, q) ∈ A := ⟨htb, hBq⟩
          have hBq' : q ∈ B := hBq
          simp only [Set.indicator_of_mem, hAq, hBq']
        · have hAq : (t, q) ∉ A := fun h => hBq h.2
          have hBq' : q ∉ B := hBq
          simp [Set.indicator_of_notMem, hAq, hBq']
      rw [hEq]
      exact lintegral_indicator hB_meas _
    · rw [ite_eq_right htb]
      have hEq : (fun q : ℝ × ℝ => A.indicator (fun p : ℝ × ℝ × ℝ => f p.2.1) (t, q)) =
          fun _ => (0 : ℝ≥0∞) := by
        funext q
        have hAq : (t, q) ∉ A := fun h => htb h.1
        simp [Set.indicator_of_notMem, hAq]
      rw [hEq]
      simp
  have htime : (∫⁻ t in Ici (0 : ℝ), (if t ≤ b then C else 0) ∂volume)
      = ENNReal.ofReal b * C := by
    have hEq : (fun t : ℝ => if t ≤ b then C else 0) =
        (Iic b).indicator (fun _ => C) := by
      funext t
      by_cases ht : t ≤ b <;> simp [ht]
    rw [hEq, setLIntegral_indicator measurableSet_Iic]
    rw [setLIntegral_const]
    have hvol : volume (Iic b ∩ Ici (0 : ℝ)) = ENNReal.ofReal b := by
      have hset : Iic b ∩ Ici (0 : ℝ) = Icc (0 : ℝ) b := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
      rw [hset, Real.volume_Icc]
      simp
    rw [hvol, mul_comm]
  calc
    (∫⁻ p in A, f p.2.1 ∂spinePoissonIntensity T)
        = ∫⁻ p : ℝ × ℝ × ℝ, A.indicator (fun p => f p.2.1) p ∂spinePoissonIntensity T := by
          rw [lintegral_indicator hA_meas]
    _ = ∫⁻ t : ℝ, (∫⁻ q : ℝ × ℝ, A.indicator (fun p => f p.2.1) (t, q)
          ∂spineMarkMeasure T) ∂(volume.restrict (Ici (0 : ℝ))) := by
          rw [spinePoissonIntensity_eq_prod]
          exact lintegral_prod _ ((hF_meas.indicator hA_meas).aemeasurable)
    _ = ∫⁻ t in Ici (0 : ℝ), (if t ≤ b then C else 0) ∂volume := by
          exact setLIntegral_congr_fun measurableSet_Ici (fun t _ => hinner t)
    _ = ENNReal.ofReal b * C := htime
    _ = ENNReal.ofReal b * (ENNReal.ofReal (2 * c) *
        ∫⁻ q : ℝ × ℝ, f q.1 ∂spineMarkMeasure T) := by
          rw [hC]

private lemma lintegral_thinned_exponent_eq {T : LevyTriple} (hT : T.Admissible)
    {b c r : ℝ} (_hb : 0 ≤ b) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) :
    (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c},
      ENNReal.ofReal (1 - Real.exp (-(r * Real.toNNReal p.2.1))) ∂spinePoissonIntensity T)
    = ENNReal.ofReal b * (ENNReal.ofReal (2 * c) *
        ∫⁻ q : ℝ × ℝ,
          ENNReal.ofReal (1 - Real.exp (-(r * Real.toNNReal q.1))) ∂spineMarkMeasure T) := by
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (1 - Real.exp (-(r * Real.toNNReal x)))
  have hf : Measurable f := by
    have h1 : Measurable fun x : ℝ => 1 - Real.exp (-(r * Real.toNNReal x)) := by fun_prop
    exact h1.ennreal_ofReal
  exact lintegral_thinned hT hc0 hc hf


private lemma integrable_jumpMarkIntegrand {T : LevyTriple} (hT : T.Admissible)
    {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun q : ℝ × ℝ => 1 - Real.exp (-(r * q.1))) (spineMarkMeasure T) := by
  have hmeas : Measurable (fun q : ℝ × ℝ => 1 - Real.exp (-(r * q.1))) := by fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hmin_fin := lintegral_min_spineMarkMeasure_lt_top hT
  have hle : (∫⁻ q : ℝ × ℝ, ‖1 - Real.exp (-(r * q.1))‖ₑ ∂spineMarkMeasure T)
      ≤ ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (max 1 r) * ENNReal.ofReal (min 1 q.1)
          ∂spineMarkMeasure T := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_spineMarkMeasure hT] with q hq
    have hx0 : 0 < q.1 := hq.1
    have hnonneg : 0 ≤ 1 - Real.exp (-(r * q.1)) := by
      have hle1 : Real.exp (-(r * q.1)) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith)
      linarith
    rw [Real.enorm_eq_ofReal hnonneg]
    have hbound : 1 - Real.exp (-(r * q.1)) ≤ max 1 r * min 1 q.1 := by
      by_cases hx1 : q.1 ≤ 1
      · have ht : 1 - Real.exp (-(r * q.1)) ≤ r * q.1 := by
          have h := Real.one_sub_le_exp_neg (r * q.1)
          linarith
        have hmin : min 1 q.1 = q.1 := min_eq_right hx1
        rw [hmin]
        exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right 1 r) hx0.le)
      · have hmin : min 1 q.1 = 1 := min_eq_left (le_of_lt (lt_of_not_ge hx1))
        rw [hmin]
        have hb1 : 1 - Real.exp (-(r * q.1)) ≤ 1 := by
          linarith [Real.exp_nonneg (-(r * q.1))]
        calc
          1 - Real.exp (-(r * q.1)) ≤ 1 := hb1
          _ ≤ max 1 r := le_max_left 1 r
          _ = max 1 r * 1 := by ring
    calc
      ENNReal.ofReal (1 - Real.exp (-(r * q.1)))
          ≤ ENNReal.ofReal (max 1 r * min 1 q.1) := ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal (max 1 r) * ENNReal.ofReal (min 1 q.1) := by
            rw [ENNReal.ofReal_mul (by linarith [le_max_left 1 r])]
  have hmin_meas : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (min 1 q.1) := by fun_prop
  rw [lintegral_const_mul (ENNReal.ofReal (max 1 r)) hmin_meas] at hle
  refine lt_of_le_of_lt hle ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmin_fin

private lemma lintegral_fullJump_eq_spineExponent {T : LevyTriple} (hT : T.Admissible)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ q : ℝ × ℝ, ENNReal.ofReal (1 - Real.exp (-(r * q.1))) ∂spineMarkMeasure T)
      = ENNReal.ofReal (spineExponent T (fun _ => 1) r - T.β * r) := by
  have hint := integrable_jumpMarkIntegrand hT hr
  have hnn : 0 ≤ᵐ[spineMarkMeasure T] fun q : ℝ × ℝ => 1 - Real.exp (-(r * q.1)) := by
    filter_upwards [ae_spineMarkMeasure hT] with q hq
    have hle1 : Real.exp (-(r * q.1)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [hq.1])
    exact sub_nonneg.mpr hle1
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  simp only [spineExponent]
  ring_nf

private lemma lintegral_thinnedMark_eq_spineExponent {T : LevyTriple} (hT : T.Admissible)
    {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ q : ℝ × ℝ,
        ENNReal.ofReal (1 - Real.exp (-(r * Real.toNNReal q.1))) ∂spineMarkMeasure T)
      = ENNReal.ofReal (spineExponent T (fun _ => 1) r - T.β * r) := by
  rw [← lintegral_fullJump_eq_spineExponent hT hr]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_spineMarkMeasure hT] with q hq
  rw [Real.coe_toNNReal q.1 hq.1.le]

private lemma lintegral_mark_min_one_lt_top {T : LevyTriple} (hT : T.Admissible) (r : ℝ≥0) :
    (∫⁻ q : ℝ × ℝ, ((min 1 (r * Real.toNNReal q.1) : ℝ≥0) : ℝ≥0∞)
      ∂spineMarkMeasure T) < ⊤ := by
  have hmin_fin := lintegral_min_spineMarkMeasure_lt_top hT
  have hle : (∫⁻ q : ℝ × ℝ, ((min 1 (r * Real.toNNReal q.1) : ℝ≥0) : ℝ≥0∞)
        ∂spineMarkMeasure T)
      ≤ ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (max 1 (r : ℝ)) * ENNReal.ofReal (min 1 q.1)
          ∂spineMarkMeasure T := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_spineMarkMeasure hT] with q hq
    have hq0 : 0 < q.1 := hq.1
    rw [← ENNReal.ofReal_coe_nnreal]
    have hcast : (((min 1 (r * Real.toNNReal q.1) : ℝ≥0) : ℝ)) =
        min 1 ((r : ℝ) * q.1) := by
      have hqco : (Real.toNNReal q.1 : ℝ) = q.1 := Real.coe_toNNReal q.1 hq0.le
      simp [NNReal.coe_min, hqco]
    rw [hcast]
    have hbound : min 1 ((r : ℝ) * q.1) ≤ max 1 (r : ℝ) * min 1 q.1 := by
      by_cases hq1 : q.1 ≤ 1
      · have hmin : min 1 q.1 = q.1 := min_eq_right hq1
        rw [hmin]
        exact (min_le_right 1 ((r : ℝ) * q.1)).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 (r : ℝ)) hq0.le)
      · have hmin : min 1 q.1 = 1 := min_eq_left (le_of_lt (lt_of_not_ge hq1))
        rw [hmin]
        calc
          min 1 ((r : ℝ) * q.1) ≤ 1 := min_le_left 1 _
          _ ≤ max 1 (r : ℝ) := le_max_left 1 (r : ℝ)
          _ = max 1 (r : ℝ) * 1 := by ring
    calc
      ENNReal.ofReal (min 1 ((r : ℝ) * q.1))
          ≤ ENNReal.ofReal (max 1 (r : ℝ) * min 1 q.1) := ENNReal.ofReal_le_ofReal hbound
      _ = ENNReal.ofReal (max 1 (r : ℝ)) * ENNReal.ofReal (min 1 q.1) := by
            rw [ENNReal.ofReal_mul (by linarith [le_max_left 1 (r : ℝ)])]
  have hmin_meas : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (min 1 q.1) := by fun_prop
  rw [lintegral_const_mul (ENNReal.ofReal (max 1 (r : ℝ))) hmin_meas] at hle
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmin_fin)

private lemma integral_thinned_exponent_eq {T : LevyTriple} (hT : T.Admissible)
    {b c r : ℝ} (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) (hr : 0 ≤ r) :
    (∫ p : ℝ × ℝ × ℝ,
        (1 - Real.exp (-(if p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c then
          r * (Real.toNNReal p.2.1 : ℝ) else 0))) ∂spinePoissonIntensity T)
      = b * (2 * c) * (spineExponent T (fun _ => 1) r - T.β * r) := by
  let A : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c}
  let F : ℝ × ℝ × ℝ → ℝ := fun p =>
    1 - Real.exp (-(if p ∈ A then r * (Real.toNNReal p.2.1 : ℝ) else 0))
  have hF_nonneg : ∀ p, 0 ≤ F p := by
    intro p
    unfold F
    by_cases hp : p ∈ A
    · have harg : 0 ≤ r * (Real.toNNReal p.2.1 : ℝ) :=
        mul_nonneg hr (NNReal.coe_nonneg _)
      have hle1 : Real.exp (-(r * (Real.toNNReal p.2.1 : ℝ))) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith)
      simp only [ite_eq_left hp]
      exact sub_nonneg.mpr hle1
    · simp [hp]
  have hF_meas : Measurable F := by
    have harg : Measurable (fun p : ℝ × ℝ × ℝ =>
        if p ∈ A then r * (Real.toNNReal p.2.1 : ℝ) else 0) := by
      have hA_meas : MeasurableSet A := by measurability
      exact Measurable.ite hA_meas (by fun_prop) measurable_const
    exact (measurable_const.sub (Real.continuous_exp.measurable.comp (harg.neg)))
  have hlin_eq : (∫⁻ p : ℝ × ℝ × ℝ, ENNReal.ofReal (F p) ∂spinePoissonIntensity T)
      = ∫⁻ p in A, ENNReal.ofReal (1 - Real.exp (-(r * Real.toNNReal p.2.1)))
          ∂spinePoissonIntensity T := by
    have hA_meas : MeasurableSet A := by measurability
    have hpoint : ∀ p, ENNReal.ofReal (F p) =
        A.indicator (fun p => ENNReal.ofReal (1 - Real.exp (-(r * Real.toNNReal p.2.1)))) p := by
      intro p
      by_cases hp : p ∈ A
      · have hp' : p ∈ A := hp
        simp [F, hp']
      · have hp' : p ∉ A := hp
        simp [F, hp']
    simp_rw [hpoint]
    exact lintegral_indicator hA_meas _
  change (∫ p : ℝ × ℝ × ℝ, F p ∂spinePoissonIntensity T) = _
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF_nonneg) hF_meas.aestronglyMeasurable]
  rw [hlin_eq]
  rw [lintegral_thinned_exponent_eq hT hb hc0 hc]
  rw [lintegral_thinnedMark_eq_spineExponent hT hr]
  have hJ_nonneg : 0 ≤ spineExponent T (fun _ => 1) r - T.β * r := by
    have hnn : 0 ≤ᵐ[spineMarkMeasure T] fun q : ℝ × ℝ => 1 - Real.exp (-(r * q.1)) := by
      filter_upwards [ae_spineMarkMeasure hT] with q hq
      have hle1 : Real.exp (-(r * q.1)) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [hq.1])
      exact sub_nonneg.mpr hle1
    have hnonneg := integral_nonneg_of_ae hnn
    have hJ_eq : spineExponent T (fun _ => 1) r - T.β * r =
        ∫ q : ℝ × ℝ, (1 - Real.exp (-(r * q.1))) ∂spineMarkMeasure T := by
      simp only [spineExponent]
      ring_nf
    rw [hJ_eq]
    exact hnonneg
  have h2c : 0 ≤ 2 * c := by linarith
  have hprod : ENNReal.ofReal b * (ENNReal.ofReal (2 * c) *
        ENNReal.ofReal (spineExponent T (fun _ => 1) r - T.β * r))
      = ENNReal.ofReal (b * (2 * c) * (spineExponent T (fun _ => 1) r - T.β * r)) := by
    rw [← ENNReal.ofReal_mul h2c, ← ENNReal.ofReal_mul hb]
    ring_nf
  rw [hprod, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hb h2c) hJ_nonneg)]

private lemma ennreal_ofReal_eq_coe_toNNReal (x : ℝ) :
    ENNReal.ofReal x = (Real.toNNReal x : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal]
  by_cases hx : 0 ≤ x
  · rw [Real.coe_toNNReal x hx]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [Real.toNNReal_of_nonpos hx']
    simp [ENNReal.ofReal_of_nonpos hx']

private lemma thinned_laplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T))
    {b c r : ℝ} (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) (hr : 0 ≤ r) :
    (∫ ω, Real.exp (-(r * (∫⁻ p in
      {p : ℝ × ℝ × ℝ | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c},
        ENNReal.ofReal p.2.1 ∂N ω).toReal)) ∂P)
      = Real.exp (-(b * (2 * c) * (spineExponent T (fun _ => 1) r - T.β * r))) := by
  let A : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c}
  have hA_meas : MeasurableSet A := by measurability
  let g : ℝ × ℝ × ℝ → ℝ≥0 := fun p =>
    if p ∈ A then r.toNNReal * Real.toNNReal p.2.1 else 0
  have hg_meas : Measurable g := by
    have h1 : Measurable (fun p : ℝ × ℝ × ℝ => r.toNNReal * Real.toNNReal p.2.1) := by
      exact measurable_const.mul (measurable_real_toNNReal.comp (measurable_fst.comp measurable_snd))
    exact Measurable.ite hA_meas h1 measurable_const
  let fmin : ℝ → ℝ≥0∞ := fun x => ((min 1 (r.toNNReal * Real.toNNReal x) : ℝ≥0) : ℝ≥0∞)
  have hfmin_meas : Measurable fmin := by
    have h2 : Measurable (fun x : ℝ => min (1 : ℝ≥0) (r.toNNReal * Real.toNNReal x)) :=
      measurable_const.min (measurable_const.mul measurable_real_toNNReal)
    exact h2.coe_nnreal_ennreal
  have hpoint_min : ∀ p : ℝ × ℝ × ℝ, ((min 1 (g p) : ℝ≥0) : ℝ≥0∞) =
      A.indicator (fun p => fmin p.2.1) p := by
    intro p
    by_cases hp : p ∈ A
    · have hp' : p ∈ A := hp
      simp [g, fmin, hp']
    · have hp' : p ∉ A := hp
      simp [g, hp']
  have hfin : (∫⁻ p : ℝ × ℝ × ℝ, ((min 1 (g p) : ℝ≥0) : ℝ≥0∞)
      ∂spinePoissonIntensity T) < ⊤ := by
    have hEq : (∫⁻ p : ℝ × ℝ × ℝ, ((min 1 (g p) : ℝ≥0) : ℝ≥0∞)
        ∂spinePoissonIntensity T)
        = ∫⁻ p in A, fmin p.2.1 ∂spinePoissonIntensity T := by
      simp_rw [hpoint_min]
      exact lintegral_indicator hA_meas _
    rw [hEq]
    have hthin : (∫⁻ p in
        {p : ℝ × ℝ × ℝ | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c},
          fmin p.2.1 ∂spinePoissonIntensity T)
        = ENNReal.ofReal b * (ENNReal.ofReal (2 * c) *
            ∫⁻ q : ℝ × ℝ, fmin q.1 ∂spineMarkMeasure T) :=
      lintegral_thinned (T := T) (b := b) (c := c) hT hc0 hc (f := fmin) hfmin_meas
    calc
      (∫⁻ p in A, fmin p.2.1 ∂spinePoissonIntensity T)
          = ENNReal.ofReal b * (ENNReal.ofReal (2 * c) *
              ∫⁻ q : ℝ × ℝ, fmin q.1 ∂spineMarkMeasure T) := by simpa [A] using hthin
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_mark_min_one_lt_top hT r.toNNReal))
  have hg_lin : ∀ ω, (∫⁻ p, (g p : ℝ≥0∞) ∂N ω)
      = (r.toNNReal : ℝ≥0∞) * (∫⁻ p in A, ENNReal.ofReal p.2.1 ∂N ω) := by
    intro ω
    have hpoint : ∀ p : ℝ × ℝ × ℝ, (g p : ℝ≥0∞) =
        (r.toNNReal : ℝ≥0∞) * (A.indicator (fun p => ENNReal.ofReal p.2.1) p) := by
      intro p
      by_cases hp : p ∈ A
      · have hp' : p ∈ A := hp
        simp [g, hp', ennreal_ofReal_eq_coe_toNNReal]
      · have hp' : p ∉ A := hp
        simp [g, hp']
    simp_rw [hpoint]
    have hInd_meas : Measurable (A.indicator (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal p.2.1)) :=
      (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)).indicator hA_meas
    rw [lintegral_const_mul (r.toNNReal : ℝ≥0∞) hInd_meas]
    rw [lintegral_indicator hA_meas]
  have h_exp := integral_exp_neg_lintegral_poisson hN hg_meas hfin
  have hL : (∫ ω, Real.exp (-(r * (∫⁻ p in A, ENNReal.ofReal p.2.1 ∂N ω).toReal)) ∂P)
      = ∫ ω, Real.exp (-(∫⁻ p, (g p : ℝ≥0∞) ∂N ω).toReal) ∂P := by
    refine integral_congr_ae (ae_of_all _ ?_)
    intro ω
    change Real.exp (-(r * (∫⁻ p in A, ENNReal.ofReal p.2.1 ∂N ω).toReal)) =
      Real.exp (-(∫⁻ p, (g p : ℝ≥0∞) ∂N ω).toReal)
    rw [hg_lin ω]
    have hto : ((r.toNNReal : ℝ≥0∞) * (∫⁻ p in A, ENNReal.ofReal p.2.1 ∂N ω)).toReal
        = r * (∫⁻ p in A, ENNReal.ofReal p.2.1 ∂N ω).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal r hr]
    rw [hto]
  have h_arg : ∀ p : ℝ × ℝ × ℝ, (g p : ℝ) =
      if p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c then
        r * (Real.toNNReal p.2.1 : ℝ) else 0 := by
    intro p
    by_cases hp : p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c
    · have hpA : p ∈ A := by simpa [A] using hp
      have hg_eq : g p = r.toNNReal * Real.toNNReal p.2.1 := by simp [g, hpA]
      rw [hg_eq, ite_eq_left hp]
      push_cast
      rw [Real.coe_toNNReal r hr]
    · have hpA : p ∉ A := by simpa [A] using hp
      have hg_eq : g p = 0 := by simp [g, hpA]
      rw [hg_eq, ite_eq_right hp]
      simp
  have hfun : (fun p : ℝ × ℝ × ℝ => 1 - Real.exp (-(g p : ℝ))) =
      fun p => 1 - Real.exp (-(if p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c then
        r * (Real.toNNReal p.2.1 : ℝ) else 0)) := by
    funext p
    rw [h_arg p]
  have hset_eq : {p : ℝ × ℝ × ℝ | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c} = A := rfl
  rw [hset_eq, hL, h_exp]
  congr 1
  have hInt : (∫ p : ℝ × ℝ × ℝ, (1 - Real.exp (-(g p : ℝ)))
        ∂spinePoissonIntensity T)
      = b * (2 * c) * (spineExponent T (fun _ => 1) r - T.β * r) := by
    rw [hfun]
    exact integral_thinned_exponent_eq hT hb hc0 hc hr
  rw [hInt]

private lemma measurable_lintegral_restricted {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : Measurable N)
    {A : Set (ℝ × ℝ × ℝ)} (hA : MeasurableSet A) :
    Measurable fun ω => ∫⁻ p in A, ENNReal.ofReal p.2.1 ∂N ω := by
  have hf : Measurable (A.indicator (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal p.2.1)) :=
    (ENNReal.measurable_ofReal.comp (measurable_fst.comp measurable_snd)).indicator hA
  have h1 : Measurable fun ω =>
      ∫⁻ p, A.indicator (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal p.2.1) p ∂N ω :=
    (Measure.measurable_lintegral hf).comp hN
  simpa only [lintegral_indicator hA] using h1

private lemma spineMin_nonneg {T : LevyTriple} (hT : T.Admissible)
    (N : Measure (ℝ × ℝ × ℝ)) (t : ℝ≥0) :
    0 ≤ (spinePoissonProcesses T N t).2.2.1 := by
  rw [spinePoissonProcesses_snd_snd_fst]
  exact add_nonneg (mul_nonneg hT.beta_nonneg t.coe_nonneg) ENNReal.toReal_nonneg

private lemma monotone_spineComponents_of_good {T : LevyTriple} (hT : T.Admissible)
    {N : Measure (ℝ × ℝ × ℝ)} (hB : N spineBadSet = 0)
    (hfin : ∀ t, spineSizeInt N t < ⊤) :
    Monotone (fun t : ℝ≥0 => (spinePoissonProcesses T N t).2.2.1) ∧
    Monotone (fun t : ℝ≥0 => (spinePoissonProcesses T N t).1) ∧
    Monotone (fun t : ℝ≥0 => (spinePoissonProcesses T N t).2.1) ∧
    (∀ t, (spinePoissonProcesses T N t).2.1 ≤ (spinePoissonProcesses T N t).1) := by
  have hmin_fin : ∀ t, spineMinInt N t < ⊤ := fun t =>
    lt_of_le_of_lt (spineMinInt_le_size N hB t) (hfin t)
  have hright_fin : ∀ t, spineRightInt N t < ⊤ := fun t =>
    lt_of_le_of_lt (spineRightInt_le_size N hB t) (hfin t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hst
    dsimp only
    rw [spinePoissonProcesses_snd_snd_fst, spinePoissonProcesses_snd_snd_fst]
    have hβ : T.β * (s : ℝ) ≤ T.β * (t : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hT.beta_nonneg
    have hint : (spineMinInt N s).toReal ≤ (spineMinInt N t).toReal :=
      ENNReal.toReal_mono (hmin_fin t).ne (spineMinInt_mono N hst)
    linarith
  · intro s t hst
    dsimp only
    rw [spinePoissonProcesses_fst, spinePoissonProcesses_fst]
    have hβ : T.β * (s : ℝ) ≤ T.β * (t : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hT.beta_nonneg
    have hint : (spineSizeInt N s).toReal ≤ (spineSizeInt N t).toReal :=
      ENNReal.toReal_mono (hfin t).ne (spineSizeInt_mono N hst)
    linarith
  · intro s t hst
    dsimp only
    rw [spinePoissonProcesses_snd_fst, spinePoissonProcesses_snd_fst]
    have hβ : T.β * (s : ℝ) ≤ T.β * (t : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hst) hT.beta_nonneg
    have hint : (spineRightInt N s).toReal ≤ (spineRightInt N t).toReal :=
      ENNReal.toReal_mono (hright_fin t).ne (spineRightInt_mono N hst)
    linarith
  · intro t
    rw [spinePoissonProcesses_fst, spinePoissonProcesses_snd_fst]
    have hint : (spineRightInt N t).toReal ≤ (spineSizeInt N t).toReal :=
      ENNReal.toReal_mono (hfin t).ne (spineRightInt_le_size N hB t)
    linarith

private lemma spineMin_laplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T))
    (t : ℝ≥0) {q : ℝ} (hq : 0 < q) :
    (∫ ω, Real.exp (-q * (spinePoissonProcesses T (N ω) t).2.2.1) ∂P)
      = Real.exp (-(t : ℝ) * spineExponent T (fun u => min u (1 - u)) q) := by
  have h := ((spinePoissonProcesses_laplace hT hN).2.2.2 t q hq).2.2.1
  rw [← spineExponent_min hT hq] at h
  exact h

private lemma spineExponent_one_sub_drift_nonneg {T : LevyTriple} (hT : T.Admissible)
    {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ spineExponent T (fun _ => 1) r - T.β * r := by
  have hnn : 0 ≤ᵐ[spineMarkMeasure T] fun q : ℝ × ℝ => 1 - Real.exp (-(r * q.1)) := by
    filter_upwards [ae_spineMarkMeasure hT] with q hq
    have hle1 : Real.exp (-(r * q.1)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [hq.1])
    exact sub_nonneg.mpr hle1
  have hnonneg := integral_nonneg_of_ae hnn
  have hJ_eq : spineExponent T (fun _ => 1) r - T.β * r =
      ∫ q : ℝ × ℝ, (1 - Real.exp (-(r * q.1))) ∂spineMarkMeasure T := by
    simp only [spineExponent]
    ring_nf
  rw [hJ_eq]
  exact hnonneg

private lemma spineMin_small_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T))
    (s : ℝ≥0) {q : ℝ} (hq : 0 < q) :
    P {ω | (spinePoissonProcesses T (N ω) s).2.2.1 ≤ 1 / q}
      ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-(s : ℝ) *
          spineExponent T (fun u => min u (1 - u)) q)) := by
  let Z : Ω → ℝ := fun ω => (spinePoissonProcesses T (N ω) s).2.2.1
  have hZ_meas : Measurable Z := measurable_spineProcess_snd_snd_fst hN.measurable s
  have hZ_nonneg : ∀ ω, 0 ≤ Z ω := fun ω => spineMin_nonneg hT (N ω) s
  have hg_meas : Measurable fun ω => Real.exp (-q * Z ω) := by fun_prop
  have hg_nonneg : ∀ ω, 0 ≤ Real.exp (-q * Z ω) := fun ω => (Real.exp_pos _).le
  have hg_le1 : ∀ ω, Real.exp (-q * Z ω) ≤ 1 := by
    intro ω
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [hZ_nonneg ω, hq])
  have hg_int : Integrable (fun ω => Real.exp (-q * Z ω)) P := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg ω)]
    exact hg_le1 ω
  have hF_meas : Measurable fun ω => ENNReal.ofReal (Real.exp (-q * Z ω)) :=
    ENNReal.measurable_ofReal.comp hg_meas
  have hcpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hmark := mul_meas_ge_le_lintegral (μ := P) hF_meas (ENNReal.ofReal (Real.exp (-1)))
  have hsubset : {ω | Z ω ≤ 1 / q} ⊆ {ω | ENNReal.ofReal (Real.exp (-1)) ≤
      ENNReal.ofReal (Real.exp (-q * Z ω))} := by
    intro ω hω
    have hqZ : q * Z ω ≤ 1 := by
      have h := (le_div_iff₀ hq).mp hω
      simpa [mul_comm] using h
    have hle : Real.exp (-1) ≤ Real.exp (-q * Z ω) := by
      apply Real.exp_le_exp.mpr
      linarith
    exact ENNReal.ofReal_le_ofReal hle
  have hmain : ENNReal.ofReal (Real.exp (-1)) * P {ω | Z ω ≤ 1 / q}
      ≤ ENNReal.ofReal (Real.exp (-(s : ℝ) *
          spineExponent T (fun u => min u (1 - u)) q)) := by
    have h1 : ENNReal.ofReal (Real.exp (-1)) * P {ω | Z ω ≤ 1 / q}
        ≤ ENNReal.ofReal (Real.exp (-1)) * P {ω | ENNReal.ofReal (Real.exp (-1)) ≤
            ENNReal.ofReal (Real.exp (-q * Z ω))} := by
      gcongr
    have h3 : (∫⁻ ω, ENNReal.ofReal (Real.exp (-q * Z ω)) ∂P)
        = ENNReal.ofReal (Real.exp (-(s : ℝ) *
            spineExponent T (fun u => min u (1 - u)) q)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg)]
      congr 1
      exact spineMin_laplace hT hN s hq
    calc
      ENNReal.ofReal (Real.exp (-1)) * P {ω | Z ω ≤ 1 / q}
          ≤ ENNReal.ofReal (Real.exp (-1)) * P {ω | ENNReal.ofReal (Real.exp (-1)) ≤
              ENNReal.ofReal (Real.exp (-q * Z ω))} := h1
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-q * Z ω)) ∂P := hmark
      _ = ENNReal.ofReal (Real.exp (-(s : ℝ) *
          spineExponent T (fun u => min u (1 - u)) q)) := h3
  have hc0 : ENNReal.ofReal (Real.exp (-1)) ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
  have hct : ENNReal.ofReal (Real.exp (-1)) ≠ ⊤ := ENNReal.ofReal_lt_top.ne
  have hP_mul : P {ω | Z ω ≤ 1 / q} * ENNReal.ofReal (Real.exp (-1))
      ≤ ENNReal.ofReal (Real.exp (-(s : ℝ) *
          spineExponent T (fun u => min u (1 - u)) q)) := by
    rwa [mul_comm] at hmain
  calc
    P {ω | Z ω ≤ 1 / q}
        ≤ ENNReal.ofReal (Real.exp (-(s : ℝ) *
            spineExponent T (fun u => min u (1 - u)) q)) /
            ENNReal.ofReal (Real.exp (-1)) :=
          (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct)).mpr hP_mul
    _ = ENNReal.ofReal ((Real.exp (-(s : ℝ) *
            spineExponent T (fun u => min u (1 - u)) q)) / Real.exp (-1)) := by
          rw [← ENNReal.ofReal_div_of_pos hcpos]
    _ = ENNReal.ofReal (Real.exp 1 * Real.exp (-(s : ℝ) *
            spineExponent T (fun u => min u (1 - u)) q)) := by
          congr 1
          rw [div_eq_mul_inv, ← Real.exp_neg (-1)]
          ring_nf

private lemma thinned_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T))
    {b c : ℝ} (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε < (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c},
        ENNReal.ofReal p.2.1 ∂N ω).toReal}
      ≤ ENNReal.ofReal ((b * (2 * c) *
            (spineExponent T (fun _ => 1) (1 / ε) - T.β * (1 / ε))) /
          (1 - Real.exp (-1))) := by
  let A : Set (ℝ × ℝ × ℝ) := {p | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c}
  have hA_meas : MeasurableSet A := by measurability
  let Y : Ω → ℝ := fun ω =>
    (∫⁻ p in A, ENNReal.ofReal p.2.1 ∂N ω).toReal
  have hY_meas : Measurable Y :=
    (measurable_lintegral_restricted hN.measurable hA_meas).ennreal_toReal
  have hY_nonneg : ∀ ω, 0 ≤ Y ω := fun ω => ENNReal.toReal_nonneg
  let hfun : Ω → ℝ := fun ω => Real.exp (-((1 / ε) * Y ω))
  have hh_meas : Measurable hfun := by fun_prop
  have hfun_le1 : ∀ ω, hfun ω ≤ 1 := by
    intro ω
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have harg : 0 ≤ (1 / ε) * Y ω := mul_nonneg (one_div_pos.mpr hε).le (hY_nonneg ω)
    linarith
  have hfun_int : Integrable hfun P := by
    refine Integrable.of_bound hh_meas.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact hfun_le1 ω
  let g : Ω → ℝ := fun ω => 1 - hfun ω
  have hg_meas : Measurable g := by fun_prop
  have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω => sub_nonneg.mpr (hfun_le1 ω)
  have hg_le1 : ∀ ω, g ω ≤ 1 := fun ω => by
    linarith [Real.exp_nonneg (-((1 / ε) * Y ω))]
  have hg_int : Integrable g P := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg ω)]
    exact hg_le1 ω
  have hF_meas : Measurable fun ω => ENNReal.ofReal (g ω) :=
    ENNReal.measurable_ofReal.comp hg_meas
  let E : ℝ := b * (2 * c) *
    (spineExponent T (fun _ => 1) (1 / ε) - T.β * (1 / ε))
  have hJ_nonneg := spineExponent_one_sub_drift_nonneg hT
    (by positivity : 0 ≤ 1 / ε)
  have hE_nonneg : 0 ≤ E := by
    have h2c : 0 ≤ 2 * c := by linarith
    exact mul_nonneg (mul_nonneg hb h2c) hJ_nonneg
  have hcpos : 0 < 1 - Real.exp (-1) := by
    have h : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at h
    exact sub_pos.mpr h
  have hcpos0 : 0 < ENNReal.ofReal (1 - Real.exp (-1)) := ENNReal.ofReal_pos.mpr hcpos
  have hcne0 : ENNReal.ofReal (1 - Real.exp (-1)) ≠ 0 := hcpos0.ne'
  have hcnetop : ENNReal.ofReal (1 - Real.exp (-1)) ≠ ⊤ := ENNReal.ofReal_lt_top.ne
  have hsubset : {ω | ε < Y ω} ⊆
      {ω | ENNReal.ofReal (1 - Real.exp (-1)) ≤ ENNReal.ofReal (g ω)} := by
    intro ω hω
    have hdiv : 1 < (1 / ε) * Y ω := by
      have hdiv0 : 1 < Y ω / ε := (lt_div_iff₀ hε).mpr (by simpa using hω)
      calc
        1 < Y ω / ε := hdiv0
        _ = Y ω * ε⁻¹ := by rw [div_eq_mul_inv]
        _ = ε⁻¹ * Y ω := by ring
        _ = (1 / ε) * Y ω := by ring
    have hneg : -((1 / ε) * Y ω) < -1 := by linarith
    have hexp : Real.exp (-((1 / ε) * Y ω)) < Real.exp (-1) := Real.exp_lt_exp.mpr hneg
    have hreal : 1 - Real.exp (-1) ≤ 1 - Real.exp (-((1 / ε) * Y ω)) := by linarith
    exact ENNReal.ofReal_le_ofReal hreal
  have hmark := mul_meas_ge_le_lintegral (μ := P) hF_meas (ENNReal.ofReal (1 - Real.exp (-1)))
  have htl := thinned_laplace (T := T) (N := N) hT hN hb hc0 hc
    (r := 1 / ε) (by positivity : 0 ≤ 1 / ε)
  have hInt_g : (∫ ω, g ω ∂P) = 1 - Real.exp (-E) := by
    calc
      (∫ ω, g ω ∂P) = ∫ ω, (1 - hfun ω) ∂P := rfl
      _ = (∫ _ω : Ω, (1 : ℝ) ∂P) - ∫ ω, hfun ω ∂P :=
            integral_sub (integrable_const (1 : ℝ)) hfun_int
      _ = 1 - Real.exp (-E) := by
            rw [htl]
            simp [E]
  have hInt_eq : (∫⁻ ω, ENNReal.ofReal (g ω) ∂P) = ENNReal.ofReal (1 - Real.exp (-E)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg)]
    rw [hInt_g]
  have hmain : ENNReal.ofReal (1 - Real.exp (-1)) * P {ω | ε < Y ω}
      ≤ ENNReal.ofReal (1 - Real.exp (-E)) := by
    have h1 : ENNReal.ofReal (1 - Real.exp (-1)) * P {ω | ε < Y ω}
        ≤ ENNReal.ofReal (1 - Real.exp (-1)) *
            P {ω | ENNReal.ofReal (1 - Real.exp (-1)) ≤ ENNReal.ofReal (g ω)} := by
      gcongr
    calc
      ENNReal.ofReal (1 - Real.exp (-1)) * P {ω | ε < Y ω}
          ≤ ENNReal.ofReal (1 - Real.exp (-1)) *
              P {ω | ENNReal.ofReal (1 - Real.exp (-1)) ≤ ENNReal.ofReal (g ω)} := h1
      _ ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := hmark
      _ = ENNReal.ofReal (1 - Real.exp (-E)) := hInt_eq
  have hP_mul : P {ω | ε < Y ω} * ENNReal.ofReal (1 - Real.exp (-1))
      ≤ ENNReal.ofReal (1 - Real.exp (-E)) := by
    rwa [mul_comm] at hmain
  have hdiv : P {ω | ε < Y ω} ≤ ENNReal.ofReal (1 - Real.exp (-E)) /
      ENNReal.ofReal (1 - Real.exp (-1)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hcne0) (Or.inl hcnetop)).mpr hP_mul
  have hsubexp : 1 - Real.exp (-E) ≤ E := by
    have h := Real.one_sub_le_exp_neg E
    linarith
  calc
    P {ω | ε < Y ω}
        ≤ ENNReal.ofReal (1 - Real.exp (-E)) / ENNReal.ofReal (1 - Real.exp (-1)) := hdiv
    _ = ENNReal.ofReal ((1 - Real.exp (-E)) / (1 - Real.exp (-1))) := by
          rw [← ENNReal.ofReal_div_of_pos hcpos]
    _ ≤ ENNReal.ofReal (E / (1 - Real.exp (-1))) := by
          exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hsubexp (le_of_lt hcpos))

private lemma leftLim_spineComponent (T : LevyTriple) (N : Measure (ℝ × ℝ × ℝ)) (t : ℝ≥0)
    (ht : 0 < t) {w : ℝ × ℝ × ℝ → ℝ} (hw_meas : Measurable w)
    (hfin : (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (t : ℝ)},
      ENNReal.ofReal (w p) ∂N) < ⊤) :
    Function.leftLim (fun s : ℝ≥0 => T.β * (s : ℝ) +
      (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (s : ℝ)}, ENNReal.ofReal (w p) ∂N).toReal) t =
      T.β * (t : ℝ) +
        (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 < (t : ℝ)}, ENNReal.ofReal (w p) ∂N).toReal := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  refine leftLim_eq_of_tendsto ?_
  have hβ : Tendsto (fun s : ℝ≥0 => T.β * (s : ℝ)) (𝓝[<] t) (𝓝 (T.β * (t : ℝ))) :=
    (continuous_const.mul continuous_subtype_val).tendsto t |>.mono_left nhdsWithin_le_nhds
  exact hβ.add (tendsto_spineInt_leftLim N t ht hw_meas hfin)

private lemma spineMin_tendsto_zero_of_good {T : LevyTriple} (_hT : T.Admissible)
    {N : Measure (ℝ × ℝ × ℝ)} (hB : N spineBadSet = 0) (hfin : spineSizeInt N 1 < ⊤) :
    Tendsto (fun s : ℝ≥0 => (spinePoissonProcesses T N s).2.2.1) (𝓝[>] 0) (𝓝 0) := by
  have hw_meas : Measurable fun p : ℝ × ℝ × ℝ => min p.2.2 (1 - p.2.2) * p.2.1 := by
    fun_prop
  have hw_le : ∀ p, p ∉ spineBadSet → min p.2.2 (1 - p.2.2) * p.2.1 ≤ p.2.1 := by
    intro p hp
    have hpos := support_pos hp
    have hx0 : 0 ≤ p.2.1 := hpos.2.1.le
    have hv1 : min p.2.2 (1 - p.2.2) ≤ 1 :=
      (min_le_left p.2.2 (1 - p.2.2)).trans hpos.2.2.2.le
    exact mul_le_of_le_one_left hx0 hv1
  have hInt := tendsto_spineIntegral_nhdsGT_zero N hB hfin hw_meas hw_le
  have hβ : Tendsto (fun s : ℝ≥0 => T.β * (s : ℝ)) (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
    have hcont : Continuous fun s : ℝ≥0 => T.β * (s : ℝ) :=
      continuous_const.mul continuous_subtype_val
    simpa using (hcont.tendsto (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds
  have hsum := hβ.add hInt
  simpa [spineMinInt, spinePoissonProcesses_snd_snd_fst] using hsum

private lemma spineMin_pos_at_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T))
    {s : ℝ≥0} (hs : 0 < s) :
    ∀ᵐ ω ∂P, 0 < (spinePoissonProcesses T (N ω) s).2.2.1 := by
  let Z : Ω → ℝ := fun ω => (spinePoissonProcesses T (N ω) s).2.2.1
  have hZ_nonneg : ∀ ω, 0 ≤ Z ω := fun ω => spineMin_nonneg hT (N ω) s
  have hzero_subset : ∀ n : ℕ, {ω | Z ω = 0} ⊆ {ω | Z ω ≤ 1 / ((n + 1 : ℕ) : ℝ)} := by
    intro n ω hω
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := one_div_pos.mpr hpos
    change Z ω ≤ 1 / ((n + 1 : ℕ) : ℝ)
    rw [show Z ω = 0 from hω]
    exact le_of_lt h1
  have hbound : ∀ n : ℕ, P {ω | Z ω = 0} ≤ ENNReal.ofReal (Real.exp 1 *
      Real.exp (-(s : ℝ) *
        spineExponent T (fun u => min u (1 - u)) ((n + 1 : ℕ) : ℝ))) := by
    intro n
    have hq : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact (measure_mono (hzero_subset n)).trans (spineMin_small_prob_le hT hN s hq)
  have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp 1 *
      Real.exp (-(s : ℝ) *
        spineExponent T (fun u => min u (1 - u)) ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hA := (tendsto_spineExponent_min hT).comp hnat
    have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hmul : Tendsto (fun n : ℕ => ((s : ℝ) *
        spineExponent T (fun u => min u (1 - u)) ((n + 1 : ℕ) : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop
        (f := fun n : ℕ => spineExponent T (fun u => min u (1 - u)) ((n + 1 : ℕ) : ℝ)) hsR hA
    have hneg : Tendsto (fun n : ℕ => -((s : ℝ) *
        spineExponent T (fun u => min u (1 - u)) ((n + 1 : ℕ) : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hmul
    have hexp := Real.tendsto_exp_atBot.comp hneg
    have hmul2 : Tendsto (fun n : ℕ => Real.exp 1 *
        Real.exp (-((s : ℝ) *
          spineExponent T (fun u => min u (1 - u)) ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 (Real.exp 1 * 0)) :=
      tendsto_const_nhds.mul hexp
    have hzero : Real.exp 1 * (0 : ℝ) = 0 := by ring
    rw [hzero] at hmul2
    have hcont : Tendsto (fun x : ℝ => ENNReal.ofReal x) (𝓝 0) (𝓝 0) := by
      simpa using (ENNReal.continuous_ofReal.tendsto (0 : ℝ))
    simpa [Function.comp_def] using hcont.comp hmul2
  have hle0 : P {ω | Z ω = 0} ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hbound)
  have hzero_eq : P {ω | Z ω = 0} = 0 := le_antisymm hle0 bot_le
  rw [ae_iff]
  have hset : {ω | ¬ 0 < Z ω} = {ω | Z ω = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_lt]
    constructor
    · intro h; exact le_antisymm h (hZ_nonneg ω)
    · intro h; rw [h]
  rw [hset, hzero_eq]

private lemma spineMin_unbounded_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T))
    (hB_ae : ∀ᵐ ω ∂P, N ω spineBadSet = 0)
    (hfin_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, spineSizeInt (N ω) t < ⊤) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℝ≥0 => (spinePoissonProcesses T (N ω) t).2.2.1) atTop atTop := by
  let f : ℕ → Ω → ℝ := fun n ω =>
    Real.exp (-(spinePoissonProcesses T (N ω) (n : ℝ≥0)).2.2.1)
  have hf_int : ∀ n, Integrable (f n) P := by
    intro n
    have hmeas : Measurable (f n) := by
      have hZ : Measurable fun ω =>
          (spinePoissonProcesses T (N ω) (n : ℝ≥0)).2.2.1 :=
        measurable_spineProcess_snd_snd_fst hN.measurable _
      fun_prop
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, ← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hnn := spineMin_nonneg hT (N ω) (n : ℝ≥0)
    linarith
  have hf_anti : ∀ᵐ ω ∂P, Antitone fun n => f n ω := by
    filter_upwards [hB_ae, hfin_ae] with ω hB hfin
    have hmono := (monotone_spineComponents_of_good hT hB hfin).1
    intro m n hmn
    dsimp only [f]
    apply Real.exp_le_exp.mpr
    have hle : (spinePoissonProcesses T (N ω) (m : ℝ≥0)).2.2.1 ≤
        (spinePoissonProcesses T (N ω) (n : ℝ≥0)).2.2.1 :=
      hmono (by exact_mod_cast hmn)
    linarith
  have hf_tendsto_int : Tendsto (fun n : ℕ => ∫ ω, f n ω ∂P) atTop (𝓝 0) := by
    have hApos : 0 < spineExponent T (fun u => min u (1 - u)) 1 :=
      spineExponent_min_pos hT (by norm_num)
    have hA : Tendsto (fun n : ℕ => ((n : ℝ)) *
        spineExponent T (fun u => min u (1 - u)) 1) atTop atTop :=
      Tendsto.atTop_mul_const hApos tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun n : ℕ => -((n : ℝ) *
        spineExponent T (fun u => min u (1 - u)) 1)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hA
    have hexp : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) *
        spineExponent T (fun u => min u (1 - u)) 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    refine hexp.congr' ?_
    filter_upwards with n
    simpa [f] using (spineMin_laplace hT hN (n : ℝ≥0) (by norm_num : (0 : ℝ) < 1)).symm
  have hf_lim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
    have hint0 : Integrable (fun _ : Ω => (0 : ℝ)) P := integrable_zero _ _ _
    have h := tendsto_of_integral_tendsto_of_antitone hf_int hint0
      (by simpa using hf_tendsto_int) hf_anti (ae_of_all _ fun _ n => Real.exp_nonneg _)
    exact h
  filter_upwards [hB_ae, hfin_ae, hf_lim] with ω hB hfin hlim
  have hmono := (monotone_spineComponents_of_good hT hB hfin).1
  rw [tendsto_atTop_atTop_iff_of_monotone hmono]
  intro b
  have hev : ∀ᶠ n : ℕ in atTop, f n ω < Real.exp (-b) :=
    hlim.eventually (Iio_mem_nhds (Real.exp_pos (-b)))
  rcases hev.exists with ⟨n, hn⟩
  have hbX : b < (spinePoissonProcesses T (N ω) (n : ℝ≥0)).2.2.1 := by
    by_contra hle
    have hle' : (spinePoissonProcesses T (N ω) (n : ℝ≥0)).2.2.1 ≤ b := le_of_not_gt hle
    have : Real.exp (-b) ≤ f n ω := by
      dsimp only [f]
      apply Real.exp_le_exp.mpr
      linarith
    linarith
  exact ⟨(n : ℝ≥0), hbX.le⟩

private lemma eventually_poly_mul_dyadic_le_rpow {η : ℝ} (hη0 : 0 < η) (_hη1 : η < 1) :
    ∀ᶠ n : ℕ in atTop,
      (2 * ((n + 1 : ℕ) : ℝ) ^ 4 + 1) * (1 / 2 : ℝ) ^ (n + 1) ≤
        ((1 / 2 : ℝ) ^ (n + 1)) ^ (1 - η) := by
  have hxpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hpow : ∀ n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) ^ η = ((1 / 2 : ℝ) ^ η) ^ (n + 1) := by
    intro n
    rw [← Real.rpow_natCast ((1 / 2 : ℝ)) (n + 1), ← Real.rpow_natCast ((1 / 2 : ℝ) ^ η) (n + 1)]
    rw [← Real.rpow_mul hxpos.le ((n + 1 : ℕ) : ℝ) η,
      ← Real.rpow_mul hxpos.le η ((n + 1 : ℕ) : ℝ)]
    congr 1
    ring
  have hrpos : 0 < (1 / 2 : ℝ) ^ η := Real.rpow_pos_of_pos hxpos η
  have hrlt : (1 / 2 : ℝ) ^ η < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_gt hxpos (by norm_num : (1 / 2 : ℝ) < 1) hη0
    simpa using h
  have hrabs : |(1 / 2 : ℝ) ^ η| < 1 := by rwa [abs_of_pos hrpos]
  have hpoly : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 4) *
      ((1 / 2 : ℝ) ^ η) ^ (n + 1)) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 hrabs
    simpa only [Function.comp_def] using h0.comp (tendsto_add_atTop_nat 1)
  have hgeom : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ η) ^ (n + 1)) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hrabs
    simpa only [Function.comp_def] using h0.comp (tendsto_add_atTop_nat 1)
  have htot : Tendsto (fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ) ^ 4 + 1) *
      ((1 / 2 : ℝ) ^ η) ^ (n + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * ((((n + 1 : ℕ) : ℝ) ^ 4) *
        ((1 / 2 : ℝ) ^ η) ^ (n + 1))) atTop (𝓝 (2 * 0)) :=
      tendsto_const_nhds.mul hpoly
    have h2 : Tendsto (fun n : ℕ => 1 * ((1 / 2 : ℝ) ^ η) ^ (n + 1)) atTop (𝓝 (1 * 0)) :=
      tendsto_const_nhds.mul hgeom
    have hsum := h1.add h2
    have hfun : (fun n : ℕ => 2 * ((((n + 1 : ℕ) : ℝ) ^ 4) *
        ((1 / 2 : ℝ) ^ η) ^ (n + 1)) + 1 * ((1 / 2 : ℝ) ^ η) ^ (n + 1)) =
        fun n : ℕ => (2 * ((n + 1 : ℕ) : ℝ) ^ 4 + 1) * ((1 / 2 : ℝ) ^ η) ^ (n + 1) := by
      funext n
      ring
    rw [hfun] at hsum
    simpa using hsum
  filter_upwards [htot.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  have hεpos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hn' : (2 * ((n + 1 : ℕ) : ℝ) ^ 4 + 1) * (((1 / 2 : ℝ) ^ (n + 1)) ^ η) < 1 := by
    rw [hpow n]
    exact hn
  have hpospow : 0 < ((1 / 2 : ℝ) ^ (n + 1)) ^ η := Real.rpow_pos_of_pos hεpos η
  have hlt : 2 * ((n + 1 : ℕ) : ℝ) ^ 4 + 1 < ((1 / 2 : ℝ) ^ (n + 1)) ^ (-η) := by
    rw [Real.rpow_neg hεpos.le, ← one_div]
    exact (lt_div_iff₀ hpospow).mpr hn'
  have hmul : (2 * ((n + 1 : ℕ) : ℝ) ^ 4 + 1) * ((1 / 2 : ℝ) ^ (n + 1)) ≤
      ((1 / 2 : ℝ) ^ (n + 1)) ^ (-η) * ((1 / 2 : ℝ) ^ (n + 1)) :=
    mul_le_mul_of_nonneg_right hlt.le hεpos.le
  have hpow2 : ((1 / 2 : ℝ) ^ (n + 1)) * (((1 / 2 : ℝ) ^ (n + 1)) ^ (-η)) =
      ((1 / 2 : ℝ) ^ (n + 1)) ^ (1 - η) := by
    rw [show (1 : ℝ) - η = 1 + (-η) by ring, Real.rpow_add hεpos, Real.rpow_one]
  calc
    (2 * ((n + 1 : ℕ) : ℝ) ^ 4 + 1) * (1 / 2 : ℝ) ^ (n + 1)
        ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ (-η) * ((1 / 2 : ℝ) ^ (n + 1)) := hmul
    _ = ((1 / 2 : ℝ) ^ (n + 1)) * (((1 / 2 : ℝ) ^ (n + 1)) ^ (-η)) := mul_comm _ _
    _ = ((1 / 2 : ℝ) ^ (n + 1)) ^ (1 - η) := hpow2

/-- On the good event, if the passage time is at most `b` and the jumps before `b` with a short side
contribute at most `e`, then the sum of the sizes just before the passage is at most `2 K e + e`. -/
private lemma spine_prepassage_le_of_good {T : LevyTriple} (hT : T.Admissible)
    {μ : Measure (ℝ × ℝ × ℝ)} (hB : μ spineBadSet = 0) (hfin : ∀ t : ℝ≥0, spineSizeInt μ t < ⊤)
    (hX0 : (spinePoissonProcesses T μ 0).2.2.1 = 0)
    (hunb : Tendsto (fun t : ℝ≥0 => (spinePoissonProcesses T μ t).2.2.1) atTop atTop)
    (hcont0 : Tendsto (fun s : ℝ≥0 => (spinePoissonProcesses T μ s).2.2.1) (𝓝[>] 0) (𝓝 0))
    {e K b : ℝ} (hεpos : 0 < e) (hKge1 : 1 ≤ K) (hb : 0 ≤ b)
    (hτb : ((sInf {t : ℝ≥0 | e < (spinePoissonProcesses T μ t).2.2.1} : ℝ≥0) : ℝ) ≤ b)
    (hYle : (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < 1 / (2 * K)},
      ENNReal.ofReal p.2.1 ∂μ).toReal ≤ e) :
    Function.leftLim (fun t : ℝ≥0 => (spinePoissonProcesses T μ t).1)
      (sInf {t : ℝ≥0 | e < (spinePoissonProcesses T μ t).2.2.1}) ≤ 2 * K * e + e := by
  have hKpos : 0 < K := lt_of_lt_of_le one_pos hKge1
  let c : ℝ := 1 / (2 * K)
  let Y : ℝ := (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c},
    ENNReal.ofReal p.2.1 ∂μ).toReal
  let τ : ℝ≥0 := sInf {t : ℝ≥0 | e < (spinePoissonProcesses T μ t).2.2.1}
  change (τ : ℝ) ≤ b at hτb
  change Y ≤ e at hYle
  have hτnonempty : ({t : ℝ≥0 | e < (spinePoissonProcesses T μ t).2.2.1}).Nonempty := by
    have hlim := hunb
    rw [tendsto_atTop_atTop] at hlim
    obtain ⟨t, ht⟩ := hlim (e + 1)
    exact ⟨t, lt_of_lt_of_le (by linarith) (ht t le_rfl)⟩
  have hτpos : 0 < τ := by
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0),
        (spinePoissonProcesses T μ t).2.2.1 < e :=
      hcont0.eventually (Iio_mem_nhds (hεpos))
    rcases (mem_nhdsGT_iff_exists_Ioo_subset' (show (0 : ℝ≥0) < 1 by norm_num)).mp hev with
      ⟨η, hηpos, hηsub⟩
    have hηpos' : (0 : ℝ≥0) < η := hηpos
    have hlb : η ≤ τ := by
      refine le_csInf hτnonempty ?_
      intro t ht
      by_contra hlt
      have htlt : t < η := lt_of_not_ge hlt
      have ht0 : 0 < t := by
        by_contra ht0not
        have ht0le : (t : ℝ) ≤ 0 := le_of_not_gt ht0not
        have ht0eq : t = 0 := Subtype.ext (le_antisymm ht0le t.coe_nonneg)
        have ht' : e < (spinePoissonProcesses T μ t).2.2.1 := ht
        rw [ht0eq, hX0] at ht'
        linarith
      have hltε : (spinePoissonProcesses T μ t).2.2.1 < e := hηsub ⟨ht0, htlt⟩
      have htcross : e < (spinePoissonProcesses T μ t).2.2.1 := ht
      linarith
    exact lt_of_lt_of_le hηpos' hlb
  have hmono := monotone_spineComponents_of_good hT hB hfin
  let X1 : ℝ≥0 → ℝ := fun t => (spinePoissonProcesses T μ t).1
  let Xt : ℝ≥0 → ℝ := fun t => (spinePoissonProcesses T μ t).2.2.1
  have hXt_le : Function.leftLim Xt τ ≤ e := by
    have : (𝓝[<] τ).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, hτpos⟩
    refine le_of_tendsto (hmono.1.tendsto_leftLim τ) ?_
    filter_upwards [self_mem_nhdsWithin (s := Iio τ)] with t ht
    change Xt t ≤ e
    by_contra hle
    have hcross : t ∈ {t : ℝ≥0 | e < (spinePoissonProcesses T μ t).2.2.1} := by
      change e < Xt t
      exact lt_of_not_ge hle
    have hle_sInf : τ ≤ t := csInf_le' hcross
    exact not_lt_of_ge hle_sInf ht
  have hX1_formula : Function.leftLim X1 τ =
      T.β * (τ : ℝ) +
        (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 < (τ : ℝ)},
          ENNReal.ofReal p.2.1 ∂μ).toReal := by
    have hf := leftLim_spineComponent T μ τ hτpos
      (w := fun p : ℝ × ℝ × ℝ => p.2.1) (by fun_prop)
      (by simpa [spineSizeInt] using hfin τ)
    simpa [X1, spinePoissonProcesses_fst, spineSizeInt] using hf
  have hXt_formula : Function.leftLim Xt τ =
      T.β * (τ : ℝ) +
        (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 < (τ : ℝ)},
          ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂μ).toReal := by
    have hmin_fin : (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ (τ : ℝ)},
        ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂μ) < ⊤ :=
      lt_of_le_of_lt (spineMinInt_le_size μ hB τ) (hfin τ)
    have hf := leftLim_spineComponent T μ τ hτpos
      (w := fun p : ℝ × ℝ × ℝ => min p.2.2 (1 - p.2.2) * p.2.1) (by fun_prop)
      (by simpa [spineMinInt] using hmin_fin)
    simpa [Xt, spinePoissonProcesses_snd_snd_fst, spineMinInt] using hf
  let S : Set (ℝ × ℝ × ℝ) := {p | p.1 < (τ : ℝ)}
  let L : Set (ℝ × ℝ × ℝ) := {p | min p.2.2 (1 - p.2.2) < c}
  let Aint : ℝ≥0∞ := ∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c},
    ENNReal.ofReal p.2.1 ∂μ
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_fst measurable_const
  have hL_meas : MeasurableSet L :=
    measurableSet_lt (by fun_prop) measurable_const
  have hlin_le : (∫⁻ p in S, ENNReal.ofReal p.2.1 ∂μ)
      ≤ ENNReal.ofReal (2 * K) *
        (∫⁻ p in S, ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂μ) + Aint := by
    let g : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (2 * K) *
      ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1)
    let h : ℝ × ℝ × ℝ → ℝ≥0∞ := L.indicator (fun p => ENNReal.ofReal p.2.1)
    have hg_meas : Measurable g := by dsimp [g]; fun_prop
    have hpoint : ∀ᵐ p ∂μ, p ∈ S → ENNReal.ofReal p.2.1 ≤ g p + h p := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hB] with p hp _
      have hpos := support_pos hp
      have hx0 : 0 ≤ p.2.1 := hpos.2.1.le
      by_cases hv : c ≤ min p.2.2 (1 - p.2.2)
      · have hprod : 1 ≤ (2 * K) * min p.2.2 (1 - p.2.2) := by
          have hcval : (2 * K) * c = 1 := by
            dsimp [c]; field_simp [ne_of_gt (hKpos)]
          exact hcval.symm.le.trans (mul_le_mul_of_nonneg_left hv (by positivity))
        have hxle : p.2.1 ≤ 2 * K * (min p.2.2 (1 - p.2.2) * p.2.1) := by
          calc
            p.2.1 = 1 * p.2.1 := by ring
            _ ≤ ((2 * K) * min p.2.2 (1 - p.2.2)) * p.2.1 :=
                  mul_le_mul_of_nonneg_right hprod hx0
            _ = 2 * K * (min p.2.2 (1 - p.2.2) * p.2.1) := by ring
        have h1 : ENNReal.ofReal p.2.1 ≤ g p := by
          dsimp [g]
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * K)]
          exact ENNReal.ofReal_le_ofReal hxle
        exact h1.trans (le_add_right le_rfl)
      · have hvL : p ∈ L := by simpa [L] using lt_of_not_ge hv
        have h1 : h p = ENNReal.ofReal p.2.1 := by dsimp [h]; simp [hvL]
        rw [h1]
        exact le_add_left le_rfl
    have hle := setLIntegral_mono_ae' hS_meas hpoint
    have hS_h : (∫⁻ p in S, h p ∂μ) =
        ∫⁻ p in L ∩ S, ENNReal.ofReal p.2.1 ∂μ := by
      dsimp [h]
      exact setLIntegral_indicator hL_meas (fun p => ENNReal.ofReal p.2.1)
    have hLsub : L ∩ S ⊆ {p : ℝ × ℝ × ℝ | p.1 ≤ b ∧ min p.2.2 (1 - p.2.2) < c} := by
      intro p hp
      have hpL : p ∈ L := hp.1
      have hpS : p ∈ S := hp.2
      exact ⟨(le_of_lt hpS).trans hτb, hpL⟩
    have hsh_le : (∫⁻ p in S, h p ∂μ) ≤ Aint := by
      rw [hS_h]
      exact lintegral_mono_set hLsub
    have hmin_meas : Measurable (fun p : ℝ × ℝ × ℝ =>
        ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1)) := by fun_prop
    have hg_int : (∫⁻ p in S, g p ∂μ) = ENNReal.ofReal (2 * K) *
        (∫⁻ p in S, ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂μ) := by
      change (∫⁻ p, ENNReal.ofReal (2 * K) *
          ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂μ.restrict S) = _
      rw [lintegral_const_mul (ENNReal.ofReal (2 * K)) hmin_meas]
    calc
      (∫⁻ p in S, ENNReal.ofReal p.2.1 ∂μ)
          ≤ ∫⁻ p in S, (g p + h p) ∂μ := hle
      _ = (∫⁻ p in S, g p ∂μ) + (∫⁻ p in S, h p ∂μ) := by
            rw [lintegral_add_left hg_meas]
      _ = ENNReal.ofReal (2 * K) *
            (∫⁻ p in S, ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂μ) +
            ∫⁻ p in S, h p ∂μ := by rw [hg_int]
      _ ≤ ENNReal.ofReal (2 * K) *
            (∫⁻ p in S, ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂μ) + Aint :=
            add_le_add le_rfl hsh_le
  have hSmin_fin : (∫⁻ p in S, ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂μ) < ⊤ := by
    have hsub : S ⊆ {p : ℝ × ℝ × ℝ | p.1 ≤ (τ : ℝ)} := fun p hp => by
      have hp' : p.1 < (τ : ℝ) := hp
      exact hp'.le
    exact lt_of_le_of_lt ((lintegral_mono_set hsub).trans (spineMinInt_le_size μ hB τ)) (hfin τ)
  have hA_fin : Aint < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_set ?_)
      (by simpa [spineSizeInt] using hfin (⟨b, hb⟩ : ℝ≥0))
    intro p hp
    exact hp.1
  have hlin_real : (∫⁻ p in S, ENNReal.ofReal p.2.1 ∂μ).toReal
      ≤ 2 * K * (∫⁻ p in S, ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂μ).toReal
        + Y := by
    have hRHS_fin : (ENNReal.ofReal (2 * K) *
        (∫⁻ p in S, ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂μ) + Aint) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSmin_fin, hA_fin⟩
    have h := ENNReal.toReal_mono hRHS_fin.ne hlin_le
    rw [ENNReal.toReal_add (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSmin_fin).ne hA_fin.ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * K)] at h
    exact h
  have hYdef : Aint.toReal = Y := rfl
  have hmono_ineq : Function.leftLim X1 τ
      ≤ 2 * K * Function.leftLim Xt τ + Y := by
    rw [hX1_formula, hXt_formula]
    have hβτ_nonneg : 0 ≤ T.β * (τ : ℝ) :=
      mul_nonneg hT.beta_nonneg τ.coe_nonneg
    have hβτ_le : T.β * (τ : ℝ) ≤ 2 * K * (T.β * (τ : ℝ)) := by
      have h2K1 : 1 ≤ 2 * K := by linarith [hKge1]
      calc
        T.β * (τ : ℝ) = 1 * (T.β * (τ : ℝ)) := by ring
        _ ≤ (2 * K) * (T.β * (τ : ℝ)) :=
              mul_le_mul_of_nonneg_right h2K1 hβτ_nonneg
    calc
      T.β * (τ : ℝ) +
          (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 < (τ : ℝ)},
            ENNReal.ofReal p.2.1 ∂μ).toReal
          ≤ T.β * (τ : ℝ) +
              (2 * K * (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 < (τ : ℝ)},
                ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂μ).toReal + Y) := by
                linarith [hlin_real]
      _ ≤ 2 * K * (T.β * (τ : ℝ)) +
            2 * K * (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 < (τ : ℝ)},
              ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂μ).toReal + Y := by
              linarith [hβτ_le]
      _ = 2 * K * (T.β * (τ : ℝ) +
            (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 < (τ : ℝ)},
              ENNReal.ofReal (min p.2.2 (1 - p.2.2) * p.2.1) ∂μ).toReal) + Y := by ring
  have hfinal : Function.leftLim X1 τ
      ≤ 2 * K * e + e := by
    have h2Kpos : 0 ≤ 2 * K := by positivity
    calc
      Function.leftLim X1 τ
          ≤ 2 * K * Function.leftLim Xt τ + Y := hmono_ineq
      _ ≤ 2 * K * e + e := by
            have h1 := mul_le_mul_of_nonneg_left hXt_le h2Kpos
            linarith [h1, hYle]
  exact hfinal

private lemma spine_dyadic_bound_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T)) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      Function.leftLim (fun t : ℝ≥0 => (spinePoissonProcesses T (N ω) t).1)
        (sInf {t : ℝ≥0 | (1 / 2 : ℝ) ^ (n + 1) <
          (spinePoissonProcesses T (N ω) t).2.2.1})
      ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ 4 * (1 / 2 : ℝ) ^ (n + 1) +
        (1 / 2 : ℝ) ^ (n + 1) := by
  have hstart := (spinePoissonProcesses_laplace hT hN).1
  have hfin_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, spineSizeInt (N ω) t < ⊤ := by
    filter_upwards [hstart] with ω hω t
    simpa [spineSizeInt] using hω.2 t
  have hB_ae : ∀ᵐ ω ∂P, N ω spineBadSet = 0 := ae_spinePoisson_bad hT hN
  have hunb_ae := spineMin_unbounded_ae hT hN hB_ae hfin_ae
  have hcont0_ae : ∀ᵐ ω ∂P,
      Tendsto (fun s : ℝ≥0 => (spinePoissonProcesses T (N ω) s).2.2.1) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hB_ae, hfin_ae] with ω hB hfin
    exact spineMin_tendsto_zero_of_good hT hB (hfin 1)
  let ε : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  let K : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ 4
  let Aexp : ℝ → ℝ := fun q => spineExponent T (fun u => min u (1 - u)) q
  let b : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ 2 / Aexp (ε n)⁻¹
  let c : ℕ → ℝ := fun n => 1 / (2 * K n)
  let Y : ℕ → Ω → ℝ := fun n ω =>
    (∫⁻ p in {p : ℝ × ℝ × ℝ | p.1 ≤ b n ∧ min p.2.2 (1 - p.2.2) < c n},
      ENNReal.ofReal p.2.1 ∂N ω).toReal
  let τΩ : ℝ → Ω → ℝ≥0 := fun e ω =>
    sInf {t : ℝ≥0 | e < (spinePoissonProcesses T (N ω) t).2.2.1}
  let bad : ℕ → Set Ω := fun n =>
    {ω | b n < (τΩ (ε n) ω : ℝ)} ∪ {ω | ε n < Y n ω}
  have hεpos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hKpos : ∀ n, 0 < K n := fun n => by dsimp [K]; positivity
  have hKge1 : ∀ n, 1 ≤ K n := fun n => by
    dsimp [K]
    have hbase : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    simpa using pow_le_pow_left₀ zero_le_one hbase 4
  have hApos : ∀ n, 0 < Aexp (ε n)⁻¹ := fun n =>
    spineExponent_min_pos hT (inv_pos.mpr (hεpos n))
  have hbpos : ∀ n, 0 < b n := fun n => by
    dsimp [b]
    exact div_pos (by positivity) (hApos n)
  have hc0 : ∀ n, 0 ≤ c n := fun n => by
    dsimp [c]
    exact (div_pos one_pos (by positivity : (0 : ℝ) < 2 * K n)).le
  have hc_le : ∀ n, c n ≤ 1 / 2 := fun n => by
    dsimp [c]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K n) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hKge1 n]
  have hcden : 0 < 1 - Real.exp (-1) := by
    have h : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at h
    exact sub_pos.mpr h
  let bound1 : ℕ → ℝ := fun n => Real.exp (1 - ((n : ℝ) + 1) ^ 2)
  let bound2 : ℕ → ℝ := fun n => 8 / (((n : ℝ) + 1) ^ 2 * (1 - Real.exp (-1)))
  let bound : ℕ → ℝ := fun n => bound1 n + bound2 n
  have hbad1 : ∀ n, P {ω | b n < (τΩ (ε n) ω : ℝ)} ≤ ENNReal.ofReal (bound1 n) := by
    intro n
    have hsubset : {ω | b n < (τΩ (ε n) ω : ℝ)} ⊆
        {ω | (spinePoissonProcesses T (N ω) (⟨b n, (hbpos n).le⟩ : ℝ≥0)).2.2.1 ≤ ε n} := by
      intro ω hω
      change (spinePoissonProcesses T (N ω) (⟨b n, (hbpos n).le⟩ : ℝ≥0)).2.2.1 ≤ ε n
      by_contra hle
      have hcross : (⟨b n, (hbpos n).le⟩ : ℝ≥0) ∈
          {t : ℝ≥0 | ε n < (spinePoissonProcesses T (N ω) t).2.2.1} := by
        change ε n < (spinePoissonProcesses T (N ω) (⟨b n, (hbpos n).le⟩ : ℝ≥0)).2.2.1
        exact lt_of_not_ge hle
      have hle_sInf : τΩ (ε n) ω ≤ (⟨b n, (hbpos n).le⟩ : ℝ≥0) := csInf_le' hcross
      have hleR : (τΩ (ε n) ω : ℝ) ≤ b n := by exact_mod_cast hle_sInf
      have hω' : b n < (τΩ (ε n) ω : ℝ) := hω
      linarith
    refine (measure_mono hsubset).trans ?_
    have hq : 0 < (ε n)⁻¹ := inv_pos.mpr (hεpos n)
    have htemp := spineMin_small_prob_le hT hN (⟨b n, (hbpos n).le⟩ : ℝ≥0) hq
    have hthr : (1 : ℝ) / (ε n)⁻¹ = ε n := by rw [one_div, inv_inv]
    have hExp : (-(b n)) * spineExponent T (fun u => min u (1 - u)) (ε n)⁻¹ =
        -(((n : ℝ) + 1) ^ 2) := by
      have h1 : b n * Aexp (ε n)⁻¹ = ((n : ℝ) + 1) ^ 2 := by
        dsimp [b]
        exact div_mul_cancel₀ _ (ne_of_gt (hApos n))
      change (-(b n)) * Aexp (ε n)⁻¹ = -(((n : ℝ) + 1) ^ 2)
      rw [neg_mul, h1]
    have htemp' : P {ω | (spinePoissonProcesses T (N ω)
          (⟨b n, (hbpos n).le⟩ : ℝ≥0)).2.2.1 ≤ ε n}
        ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-(((n : ℝ) + 1) ^ 2))) := by
      simp only [hthr] at htemp
      have h2 : P {ω | (spinePoissonProcesses T (N ω)
            (⟨b n, (hbpos n).le⟩ : ℝ≥0)).2.2.1 ≤ ε n}
          ≤ ENNReal.ofReal (Real.exp 1 *
            Real.exp ((-(b n)) * spineExponent T (fun u => min u (1 - u)) (ε n)⁻¹)) := htemp
      rwa [hExp] at h2
    refine htemp'.trans ?_
    dsimp [bound1]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by
      rw [show (1 : ℝ) - ((n : ℝ) + 1) ^ 2 = 1 + -(((n : ℝ) + 1) ^ 2) by ring,
        Real.exp_add]))
  have hbad2 : ∀ n, P {ω | ε n < Y n ω} ≤ ENNReal.ofReal (bound2 n) := by
    intro n
    have hq : 0 < (ε n)⁻¹ := inv_pos.mpr (hεpos n)
    have htemp := thinned_prob_le (T := T) hT hN (hb := (hbpos n).le)
      (hc0 := hc0 n) (hc := hc_le n) (ε := ε n) (hεpos n)
    simp only [one_div] at htemp
    have hJle : spineExponent T (fun _ => 1) (ε n)⁻¹ - T.β * (ε n)⁻¹
        ≤ 8 * Aexp (ε n)⁻¹ := by
      have h1 : spineExponent T (fun _ => 1) (ε n)⁻¹ ≤ 8 * Aexp (ε n)⁻¹ := by
        simpa [Aexp] using spineExponent_one_le hT (le_of_lt hq)
      have hβ : 0 ≤ T.β * (ε n)⁻¹ := mul_nonneg hT.beta_nonneg (le_of_lt hq)
      linarith
    have hmain_le : b n * (2 * c n) *
        (spineExponent T (fun _ => 1) (ε n)⁻¹ - T.β * (ε n)⁻¹)
        ≤ 8 / ((n : ℝ) + 1) ^ 2 := by
      have h2c : 2 * c n = 1 / K n := by
        dsimp [c]
        field_simp [ne_of_gt (hKpos n)]
      have hEq : b n * (2 * c n) * (8 * Aexp (ε n)⁻¹) =
          8 / ((n : ℝ) + 1) ^ 2 := by
        have hK_eq : K n = ((n : ℝ) + 1) ^ 4 := by
          dsimp [K]
          push_cast
          ring
        rw [h2c, hK_eq]
        have hb_eq : b n * Aexp (ε n)⁻¹ = ((n : ℝ) + 1) ^ 2 := by
          dsimp [b]
          exact div_mul_cancel₀ _ (ne_of_gt (hApos n))
        have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        calc
          b n * (1 / ((n : ℝ) + 1) ^ 4) * (8 * Aexp (ε n)⁻¹)
              = (b n * Aexp (ε n)⁻¹) * (1 / ((n : ℝ) + 1) ^ 4) * 8 := by ring
          _ = ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1) ^ 4) * 8 := by rw [hb_eq]
          _ = 8 / ((n : ℝ) + 1) ^ 2 := by
                field_simp [ne_of_gt hpos1]
      calc
        b n * (2 * c n) * (spineExponent T (fun _ => 1) (ε n)⁻¹ - T.β * (ε n)⁻¹)
            ≤ b n * (2 * c n) * (8 * Aexp (ε n)⁻¹) := by
              exact mul_le_mul_of_nonneg_left hJle
                (mul_nonneg (hbpos n).le (mul_nonneg (by norm_num) (hc0 n)))
        _ = 8 / ((n : ℝ) + 1) ^ 2 := hEq
    have hdiv_le : (b n * (2 * c n) *
          (spineExponent T (fun _ => 1) (ε n)⁻¹ - T.β * (ε n)⁻¹)) /
          (1 - Real.exp (-1))
        ≤ 8 / (((n : ℝ) + 1) ^ 2 * (1 - Real.exp (-1))) := by
      calc
        _ ≤ (8 / ((n : ℝ) + 1) ^ 2) / (1 - Real.exp (-1)) :=
              div_le_div_of_nonneg_right hmain_le hcden.le
        _ = 8 / (((n : ℝ) + 1) ^ 2 * (1 - Real.exp (-1))) := by
              field_simp [ne_of_gt hcden,
                ne_of_gt (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
              try ring
    exact htemp.trans (ENNReal.ofReal_le_ofReal hdiv_le)
  have hbad : ∀ n, P (bad n) ≤ ENNReal.ofReal (bound n) := by
    intro n
    have h12 : P (bad n) ≤ ENNReal.ofReal (bound1 n) + ENNReal.ofReal (bound2 n) :=
      (measure_union_le _ _).trans (add_le_add (hbad1 n) (hbad2 n))
    have hb1nn : 0 ≤ bound1 n := (Real.exp_pos _).le
    have hb2nn : 0 ≤ bound2 n := by
      dsimp [bound2]
      exact div_nonneg (by norm_num) (mul_nonneg (by positivity) hcden.le)
    calc
      P (bad n) ≤ ENNReal.ofReal (bound1 n) + ENNReal.ofReal (bound2 n) := h12
      _ = ENNReal.ofReal (bound n) := by
            rw [← ENNReal.ofReal_add hb1nn hb2nn]
  have hsum1 : Summable bound1 := by
    have hr : ‖Real.exp (-1)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      rw [Real.exp_zero] at h
      exact h
    have hgeom : Summable (fun n : ℕ => Real.exp 1 * (Real.exp (-1)) ^ n) :=
      (summable_geometric_of_norm_lt_one hr).mul_left (Real.exp 1)
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) ?_ hgeom
    intro n
    dsimp [bound1]
    have hm : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [sq_nonneg ((n : ℝ) + 1)]
    have hexp_le : Real.exp (1 - ((n : ℝ) + 1) ^ 2) ≤ Real.exp (1 + -(n : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      Real.exp (1 - ((n : ℝ) + 1) ^ 2) ≤ Real.exp (1 + -(n : ℝ)) := hexp_le
      _ = Real.exp 1 * (Real.exp (-1)) ^ n := by
            rw [Real.exp_add, show -(n : ℝ) = (n : ℝ) * (-1) by ring, Real.exp_nat_mul]
  have hsum2 : Summable bound2 := by
    have hsum_base : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hsum_shift : Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr hsum_base
    have hmajor : Summable (fun n : ℕ =>
        (8 / (1 - Real.exp (-1))) * (1 / (((n : ℝ) + 1) ^ 2))) :=
      hsum_shift.mul_left (8 / (1 - Real.exp (-1)))
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmajor
    · dsimp [bound2]
      exact div_nonneg (by norm_num) (mul_nonneg (by positivity) hcden.le)
    · dsimp [bound2]
      have hm2pos : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
      have heq : 8 / (((n : ℝ) + 1) ^ 2 * (1 - Real.exp (-1))) =
          (8 / (1 - Real.exp (-1))) * (1 / (((n : ℝ) + 1) ^ 2)) := by
        field_simp [ne_of_gt hcden, ne_of_gt hm2pos]
        try ring
      exact le_of_eq heq
  have hsum_bound : Summable bound := hsum1.add hsum2
  have htsum_ne_top : (∑' n, P (bad n)) ≠ ∞ := by
    have hle : (∑' n, P (bad n)) ≤ ∑' n, ENNReal.ofReal (bound n) :=
      ENNReal.tsum_le_tsum hbad
    exact (hle.trans_lt hsum_bound.tsum_ofReal_lt_top).ne
  have hae_notbad : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ bad n :=
    MeasureTheory.ae_eventually_notMem htsum_ne_top
  filter_upwards [hstart, hB_ae, hfin_ae, hunb_ae, hcont0_ae, hae_notbad] with
    ω hst hB hfin hunb hcont0 hnotbad
  filter_upwards [hnotbad] with n hn
  have hτb : (τΩ (ε n) ω : ℝ) ≤ b n := by
    have hnot1 : ¬ b n < (τΩ (ε n) ω : ℝ) := fun h => hn (Or.inl h)
    exact le_of_not_gt hnot1
  have hYle : Y n ω ≤ ε n := by
    have hnot2 : ¬ ε n < Y n ω := fun h => hn (Or.inr h)
    exact le_of_not_gt hnot2
  have hX0 : (spinePoissonProcesses T (N ω) 0).2.2.1 = 0 := by
    have h0 : spinePoissonProcesses T (N ω) 0 = 0 := hst.1
    rw [h0]
    rfl
  exact spine_prepassage_le_of_good hT hB hfin hX0 hunb hcont0 (hεpos n) (hKge1 n) (hbpos n).le
    hτb hYle

/-- Before the first passage of the sum of the shorter sides above `ε`, the sum of the sizes is at most `ε^(1-δ)`. -/
theorem spinePoissonProcesses_ae_prepassage_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} (hT : T.Admissible)
    {N : Ω → Measure (ℝ × ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (spinePoissonIntensity T)) :
    ∀ᵐ ω ∂P,
      let X := fun (t : ℝ≥0) => spinePoissonProcesses T (N ω) t
      let crossing := fun ε : ℝ => {t : ℝ≥0 | ε < (X t).2.2.1}
      let τ := fun ε : ℝ => sInf (crossing ε)
      (∀ ε : ℝ, 0 < ε → (crossing ε).Nonempty ∧ 0 < τ ε) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ ε : ℝ in 𝓝[>] 0,
        Function.leftLim (fun t => (X t).2.1) (τ ε) ≤
          Function.leftLim (fun t => (X t).1) (τ ε) ∧
        Function.leftLim (fun t => (X t).1) (τ ε) ≤ ε ^ (1 - δ) := by
  have hdyad := spine_dyadic_bound_ae hT hN
  have hstart := (spinePoissonProcesses_laplace hT hN).1
  have hfin_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, spineSizeInt (N ω) t < ⊤ := by
    filter_upwards [hstart] with ω hω t
    simpa [spineSizeInt] using hω.2 t
  have hB_ae : ∀ᵐ ω ∂P, N ω spineBadSet = 0 := ae_spinePoisson_bad hT hN
  have hunb_ae := spineMin_unbounded_ae hT hN hB_ae hfin_ae
  have hcont0_ae : ∀ᵐ ω ∂P,
      Tendsto (fun s : ℝ≥0 => (spinePoissonProcesses T (N ω) s).2.2.1) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hB_ae, hfin_ae] with ω hB hfin
    exact spineMin_tendsto_zero_of_good hT hB (hfin 1)
  filter_upwards [hdyad, hstart, hB_ae, hfin_ae, hunb_ae, hcont0_ae] with
    ω hdyadω hst hB hfin hunb hcont0
  dsimp only
  let X1 : ℝ≥0 → ℝ := fun t => (spinePoissonProcesses T (N ω) t).1
  let XR : ℝ≥0 → ℝ := fun t => (spinePoissonProcesses T (N ω) t).2.1
  let Xt : ℝ≥0 → ℝ := fun t => (spinePoissonProcesses T (N ω) t).2.2.1
  let τ : ℝ → ℝ≥0 := fun e =>
    sInf {t : ℝ≥0 | e < (spinePoissonProcesses T (N ω) t).2.2.1}
  have hmono := monotone_spineComponents_of_good hT hB hfin
  have hX0full : spinePoissonProcesses T (N ω) 0 = 0 := by
    have := hst.1
    simpa using this
  have hcross_pos : ∀ e : ℝ, 0 < e → ({t : ℝ≥0 | e < Xt t}).Nonempty ∧ 0 < τ e := by
    intro e he
    have hnonempty : ({t : ℝ≥0 | e < Xt t}).Nonempty := by
      have hlim := hunb
      rw [tendsto_atTop_atTop] at hlim
      obtain ⟨t, ht⟩ := hlim (e + 1)
      exact ⟨t, by change e < Xt t; have := ht t le_rfl; linarith⟩
    refine ⟨hnonempty, ?_⟩
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ≥0), Xt t < e :=
      hcont0.eventually (Iio_mem_nhds he)
    rcases (mem_nhdsGT_iff_exists_Ioo_subset' (show (0 : ℝ≥0) < 1 by norm_num)).mp hev with
      ⟨η, hηpos, hηsub⟩
    have hηpos' : (0 : ℝ≥0) < η := hηpos
    have hlb : η ≤ τ e := by
      refine le_csInf hnonempty ?_
      intro t ht
      by_contra hlt
      have htlt : t < η := lt_of_not_ge hlt
      have ht0 : 0 < t := by
        by_contra ht0not
        have ht0le : (t : ℝ) ≤ 0 := le_of_not_gt ht0not
        have ht0eq : t = 0 := Subtype.ext (le_antisymm ht0le t.coe_nonneg)
        rw [ht0eq] at ht
        have ht' : e < Xt 0 := ht
        have hX0 : Xt 0 = 0 := by
          dsimp [Xt]
          rw [hX0full]
          rfl
        linarith
      have hltε : Xt t < e := hηsub ⟨ht0, htlt⟩
      have htcross : e < Xt t := ht
      linarith
    exact lt_of_lt_of_le hηpos' hlb
  change (∀ e : ℝ, 0 < e → ({t : ℝ≥0 | e < Xt t}).Nonempty ∧ 0 < τ e) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ e : ℝ in 𝓝[>] 0,
      Function.leftLim XR (τ e) ≤ Function.leftLim X1 (τ e) ∧
      Function.leftLim X1 (τ e) ≤ e ^ (1 - δ)
  constructor
  · exact hcross_pos
  · intro δ hδ0 hδ1
    have hRle : ∀ e, 0 < e → Function.leftLim XR (τ e) ≤ Function.leftLim X1 (τ e) := by
      intro e he
      have : (𝓝[<] (τ e)).NeBot :=
        nhdsLT_neBot_of_exists_lt ⟨0, (hcross_pos e he).2⟩
      exact le_of_tendsto_of_tendsto' (hmono.2.2.1.tendsto_leftLim (τ e))
        (hmono.2.1.tendsto_leftLim (τ e)) (fun t => hmono.2.2.2 t)
    have hηpos : 0 < δ / 2 := by linarith
    have hηlt : δ / 2 < 1 := by linarith
    have hdy1 : ∀ᶠ n : ℕ in atTop, Function.leftLim X1 (τ ((1 / 2 : ℝ) ^ (n + 1)))
        ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ (1 - δ / 2) := by
      filter_upwards [hdyadω, eventually_poly_mul_dyadic_le_rpow hηpos hηlt] with n hn hpoly
      have hn' := hn
      rw [show 2 * ((n + 1 : ℕ) : ℝ) ^ 4 * (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) =
          (2 * ((n + 1 : ℕ) : ℝ) ^ 4 + 1) * (1 / 2 : ℝ) ^ (n + 1) by ring] at hn'
      have := hn'.trans hpoly
      simpa [X1, τ] using this
    have hev1 : ∀ᶠ e : ℝ in 𝓝[>] 0, Function.leftLim X1 (τ e) ≤ e ^ (1 - δ) := by
      rcases eventually_atTop.1 hdy1 with ⟨N0, hN0⟩
      have hεN0_pos : 0 < (1 / 2 : ℝ) ^ (N0 + 1) := by positivity
      have hεN0_le_half : (1 / 2 : ℝ) ^ (N0 + 1) ≤ 1 / 2 :=
        pow_le_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.succ_ne_zero N0)
      have hpowlim : Tendsto (fun e : ℝ => e ^ (-(δ / 2))) (𝓝[>] 0) atTop :=
        tendsto_rpow_neg_nhdsGT_zero (by linarith : -(δ / 2) < 0)
      have hIio : (Iio ((1 / 2 : ℝ) ^ (N0 + 1))) ∈ 𝓝[>] (0 : ℝ) :=
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := (0 : ℝ))) (Iio_mem_nhds hεN0_pos)
      filter_upwards [hIio,
        hpowlim.eventually (eventually_ge_atTop 2),
        self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he_lt he_ge2 he_pos
      have he_le : e ≤ (1 / 2 : ℝ) ^ (N0 + 1) := le_of_lt he_lt
      have he_le_half : e ≤ 1 / 2 := he_le.trans hεN0_le_half
      have h2e_le_one : 2 * e ^ (δ / 2) ≤ 1 := by
        have hpospow : 0 < e ^ (δ / 2) := Real.rpow_pos_of_pos he_pos _
        have hmul := mul_le_mul_of_nonneg_right he_ge2 hpospow.le
        rw [Real.rpow_neg he_pos.le] at hmul
        rw [inv_mul_cancel₀ (ne_of_gt hpospow)] at hmul
        exact hmul
      have he1 : e ≤ 1 := he_le_half.trans (by norm_num)
      obtain ⟨n, hlt, hle⟩ := exists_nat_pow_near_of_lt_one he_pos he1
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have hn_ne0 : n ≠ 0 := by
        intro hn0
        subst hn0
        norm_num at hlt
        linarith
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [hm] at hlt hle
      have hmN : N0 ≤ m := by
        by_contra h
        have hleexp : m + 2 ≤ N0 + 1 := by omega
        have hpow_le : (1 / 2 : ℝ) ^ (N0 + 1) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hleexp
        linarith
      have hτmono : τ e ≤ τ ((1 / 2 : ℝ) ^ (m + 1)) := by
        refine csInf_le_csInf' (hcross_pos ((1 / 2 : ℝ) ^ (m + 1)) (by positivity)).1 ?_
        intro t ht
        exact lt_of_le_of_lt hle ht
      have hXe : Function.leftLim X1 (τ e) ≤
          Function.leftLim X1 (τ ((1 / 2 : ℝ) ^ (m + 1))) :=
        hmono.2.1.leftLim hτmono
      have hbound_m := hN0 m hmN
      have hεm_pos : 0 < (1 / 2 : ℝ) ^ (m + 1) := by positivity
      have hεm_le : (1 / 2 : ℝ) ^ (m + 1) ≤ 2 * e := by
        have hpow_succ : (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ (m + 1) * (1 / 2) := by
          rw [show m + 2 = m + 1 + 1 by omega, pow_succ]
        have h2 : (1 / 2 : ℝ) ^ (m + 1) = 2 * (1 / 2 : ℝ) ^ (m + 2) := by
          rw [hpow_succ]; ring
        nlinarith
      have hpow_le : ((1 / 2 : ℝ) ^ (m + 1)) ^ (1 - δ / 2) ≤
          (2 * e) ^ (1 - δ / 2) :=
        Real.rpow_le_rpow hεm_pos.le hεm_le (by linarith : 0 ≤ 1 - δ / 2)
      have h2rpow : (2 * e) ^ (1 - δ / 2) = (2 : ℝ) ^ (1 - δ / 2) * e ^ (1 - δ / 2) := by
        rw [Real.mul_rpow (by norm_num) (le_of_lt he_pos)]
      have h2le : (2 : ℝ) ^ (1 - δ / 2) ≤ (2 : ℝ) :=
        Real.rpow_le_self_of_one_le (x := (2 : ℝ)) (y := 1 - δ / 2)
          (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 - δ / 2 ≤ 1)
      have hfun_rpow : (2 : ℝ) * e ^ (1 - δ / 2) ≤ e ^ (1 - δ) := by
        have hpospow : 0 < e ^ (δ / 2) := Real.rpow_pos_of_pos he_pos _
        have h2leinv : 2 ≤ e ^ (-(δ / 2)) := by
          rw [Real.rpow_neg he_pos.le, ← one_div]
          exact (le_div_iff₀ hpospow).mpr h2e_le_one
        have hpoweq : e ^ (1 - δ) = e ^ (1 - δ / 2) * e ^ (-(δ / 2)) := by
          rw [show (1 : ℝ) - δ = (1 - δ / 2) + (-(δ / 2)) by ring, Real.rpow_add he_pos]
        calc
          (2 : ℝ) * e ^ (1 - δ / 2) = e ^ (1 - δ / 2) * 2 := by ring
          _ ≤ e ^ (1 - δ / 2) * e ^ (-(δ / 2)) :=
              mul_le_mul_of_nonneg_left h2leinv (Real.rpow_nonneg he_pos.le _)
          _ = e ^ (1 - δ) := by rw [← hpoweq]
      calc
        Function.leftLim X1 (τ e) ≤ Function.leftLim X1 (τ ((1 / 2 : ℝ) ^ (m + 1))) := hXe
        _ ≤ ((1 / 2 : ℝ) ^ (m + 1)) ^ (1 - δ / 2) := hbound_m
        _ ≤ (2 * e) ^ (1 - δ / 2) := hpow_le
        _ = (2 : ℝ) ^ (1 - δ / 2) * e ^ (1 - δ / 2) := h2rpow
        _ ≤ (2 : ℝ) * e ^ (1 - δ / 2) :=
            mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg he_pos.le _)
        _ ≤ e ^ (1 - δ) := hfun_rpow
    filter_upwards [hev1, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he hepos
    exact ⟨hRle e hepos, he⟩

end LevyMaps
