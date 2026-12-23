module

public import LevyMaps.Proofs.Corollary31.WordDefinitions
public import BGW.StableTrees.Attraction.CanonicalAttraction
public import BGW.StableTrees.Attraction.QuantileInversion
public import BGW.StableTrees.Attraction.LaplaceExpansion
public import BGW.StableTrees.Attraction.TransformConvergence
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The law of the retained steps
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

namespace Cor31

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open BGW.Probability.BridgeConvergence (prefixLaw endValue)


private lemma pmf_toMeasure_eq_zero_of_pointwise_zero {ν : PMF ℤ} {s : Set ℤ}
    (h : ∀ z ∈ s, ν z = 0) : ν.toMeasure s = 0 := by
  rw [PMF.toMeasure_apply_eq_tsum]
  rw [show (∑' x, s.indicator (ν : ℤ → ℝ≥0∞) x) = ∑' _ : ℤ, 0 by
    apply tsum_congr
    intro z
    by_cases hz : z ∈ s
    · simp [Set.indicator, hz, h z hz]
    · simp [Set.indicator, hz]]
  simp

private lemma pmf_toMeasure_Iio_zero {ν : PMF ℤ} (hskip : ∀ j < (-1 : ℤ), ν j = 0) :
    ν.toMeasure (Set.Iio (0 : ℤ)) = ν (-1) := by
  have hneg : ν.toMeasure {z : ℤ | z < -1} = 0 :=
    pmf_toMeasure_eq_zero_of_pointwise_zero fun z hz => hskip z hz
  have hae : Set.Iio (0 : ℤ) =ᵐ[ν.toMeasure] ({-1} : Set ℤ) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · have hset : Set.Iio (0 : ℤ) \ ({-1} : Set ℤ) = {z : ℤ | z < -1} := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        omega
      rw [hset]
      exact hneg
    · have hset : ({-1} : Set ℤ) \ Set.Iio (0 : ℤ) = ∅ := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_empty_iff_false]
        constructor
        · rintro ⟨hz, hlt⟩
          omega
        · intro h
          exact h.elim
      rw [hset]
      simp
  calc
    ν.toMeasure (Set.Iio (0 : ℤ)) = ν.toMeasure ({-1} : Set ℤ) := measure_congr hae
    _ = ν (-1) := PMF.toMeasure_apply_singleton ν (-1) MeasurableSet.of_discrete

private lemma pmf_toMeasure_Ici_zero_add {ν : PMF ℤ} (hskip : ∀ j < (-1 : ℤ), ν j = 0) :
    ν.toMeasure (Set.Ici (0 : ℤ)) + ν (-1) = 1 := by
  have h := measure_add_measure_compl (μ := ν.toMeasure) (s := Set.Ici (0 : ℤ))
    MeasurableSet.of_discrete
  rw [Set.compl_Ici] at h
  rw [pmf_toMeasure_Iio_zero hskip] at h
  simpa using h

private lemma cond_real_apply {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : Set α} (hs : MeasurableSet s) (t : Set α) :
    (ProbabilityTheory.cond μ s).real t = (μ.real s)⁻¹ * μ.real (s ∩ t) := by
  rw [Measure.real, ProbabilityTheory.cond_apply hs μ t, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

private lemma nonnegativeLaw_isProbability {ν : PMF ℤ}
    {J : ℕ} (hJ : ν (J : ℤ) ≠ 0) :
    IsProbabilityMeasure (nonnegativeLaw ν.toMeasure) := by
  have hpos : ν.toMeasure (Set.Ici (0 : ℤ)) ≠ 0 := by
    intro hzero
    have hle : ν.toMeasure ({(J : ℤ)} : Set ℤ) ≤ ν.toMeasure (Set.Ici (0 : ℤ)) := by
      apply measure_mono
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst z
      simp
    rw [PMF.toMeasure_apply_singleton ν (J : ℤ) MeasurableSet.of_discrete, hzero] at hle
    exact hJ (nonpos_iff_eq_zero.mp hle)
  exact ProbabilityTheory.cond_isProbabilityMeasure hpos

private lemma nonnegativeLaw_atom {ν : PMF ℤ} (hskip : ∀ j < (-1 : ℤ), ν j = 0)
    {k : ℕ} :
    (nonnegativeLaw ν.toMeasure).real {(k : ℤ)} =
      (ν (k : ℤ)).toReal / (1 - (ν (-1)).toReal) := by
  have hsum := congrArg ENNReal.toReal (pmf_toMeasure_Ici_zero_add hskip)
  have hfin1 : ν.toMeasure (Set.Ici (0 : ℤ)) ≠ ∞ := measure_ne_top _ _
  have hfin2 : ν (-1) ≠ ∞ := PMF.apply_ne_top ν (-1)
  rw [ENNReal.toReal_add hfin1 hfin2] at hsum
  simp only [ENNReal.toReal_one] at hsum
  have hq : (ν.toMeasure).real (Set.Ici (0 : ℤ)) = 1 - (ν (-1)).toReal := by
    rw [Measure.real]
    linarith
  have hk : (k : ℤ) ∈ Set.Ici (0 : ℤ) := by simp
  rw [nonnegativeLaw, cond_real_apply MeasurableSet.of_discrete, hq]
  have hinter : Set.Ici (0 : ℤ) ∩ ({(k : ℤ)} : Set ℤ) = {(k : ℤ)} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.2
    · intro hz
      subst z
      exact ⟨hk, rfl⟩
  rw [hinter, Measure.real, PMF.toMeasure_apply_singleton ν (k : ℤ) MeasurableSet.of_discrete]
  ring


private lemma integral_cond {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : Set α} (_hs : MeasurableSet s) (f : α → ℝ) :
    ∫ x, f x ∂(ProbabilityTheory.cond μ s) = (μ.real s)⁻¹ * ∫ x in s, f x ∂μ := by
  rw [ProbabilityTheory.cond, integral_smul_measure, Measure.real, ENNReal.toReal_inv]
  rfl

private lemma pmf_toMeasure_Ici_zero_pos {ν : PMF ℤ} {J : ℕ} (_hJ1 : 1 ≤ J)
    (hJ : 0 < (ν (J : ℤ)).toReal) :
    0 < (ν.toMeasure).real (Set.Ici (0 : ℤ)) := by
  have hJne : ν (J : ℤ) ≠ 0 := by
    intro h
    rw [h] at hJ
    simp at hJ
  have hle : ν.toMeasure ({(J : ℤ)} : Set ℤ) ≤ ν.toMeasure (Set.Ici (0 : ℤ)) := by
    apply measure_mono
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    subst z
    simp only [Set.mem_Ici]
    exact_mod_cast Nat.zero_le J
  have hpos : 0 < ν.toMeasure ({(J : ℤ)} : Set ℤ) := by
    rw [PMF.toMeasure_apply_singleton ν (J : ℤ) MeasurableSet.of_discrete]
    exact pos_iff_ne_zero.mpr hJne
  have hpos' : 0 < ν.toMeasure (Set.Ici (0 : ℤ)) := lt_of_lt_of_le hpos hle
  rw [Measure.real]
  exact ENNReal.toReal_pos hpos'.ne' (measure_ne_top _ _)

private lemma pmf_neg_one_mass_pos {ν : PMF ℤ} (hskip : ∀ j < (-1 : ℤ), ν j = 0)
    (hint : Integrable (fun j : ℤ => (j : ℝ)) ν.toMeasure) (hcrit : mean ν.toMeasure = 0)
    {J : ℕ} (hJ1 : 1 ≤ J) (hJ : 0 < (ν (J : ℤ)).toReal) :
    0 < (ν (-1)).toReal := by
  let μ := ν.toMeasure
  have hae : Set.Iio (0 : ℤ) =ᵐ[μ] ({-1} : Set ℤ) := by
    have hnegzero : μ {z : ℤ | z < -1} = 0 :=
      pmf_toMeasure_eq_zero_of_pointwise_zero fun z hz => hskip z hz
    rw [MeasureTheory.ae_eq_set]
    constructor
    · have hset : Set.Iio (0 : ℤ) \ ({-1} : Set ℤ) = {z : ℤ | z < -1} := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        omega
      rw [hset]
      exact hnegzero
    · have hset : ({-1} : Set ℤ) \ Set.Iio (0 : ℤ) = ∅ := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_empty_iff_false]
        constructor
        · rintro ⟨hz, hlt⟩
          omega
        · intro h
          exact h.elim
      rw [hset]
      simp
  have hIio : ∫ z in Set.Iio (0 : ℤ), (z : ℝ) ∂μ = -(ν (-1)).toReal := by
    rw [setIntegral_congr_set hae, integral_singleton]
    have hsing : μ ({-1} : Set ℤ) = ν (-1) := by
      simpa [μ] using PMF.toMeasure_apply_singleton ν (-1) MeasurableSet.of_discrete
    simp [Measure.real, hsing]
  have hsplit := integral_add_compl (μ := μ) (s := Set.Ici (0 : ℤ))
    MeasurableSet.of_discrete hint
  rw [Set.compl_Ici] at hsplit
  have hIci : ∫ z in Set.Ici (0 : ℤ), (z : ℝ) ∂μ = (ν (-1)).toReal := by
    rw [show (∫ z, (z : ℝ) ∂μ) = 0 from hcrit] at hsplit
    linarith
  have hpos : 0 < ∫ z in Set.Ici (0 : ℤ), (z : ℝ) ∂μ := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint.integrableOn).2
    · -- measure of support intersected with Ici 0
      have hle : μ ({(J : ℤ)} : Set ℤ) ≤ μ (Function.support (fun z : ℤ => (z : ℝ)) ∩ Set.Ici (0 : ℤ)) := by
        apply measure_mono
        intro z hz
        simp only [Set.mem_singleton_iff] at hz
        subst z
        simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, Int.cast_eq_zero,
          Set.mem_Ici]
        constructor
        · omega
        · exact_mod_cast Nat.zero_le J
      have hposJ : 0 < μ ({(J : ℤ)} : Set ℤ) := by
        have hJne : ν (J : ℤ) ≠ 0 := by
          intro h
          rw [h] at hJ
          simp at hJ
        rw [PMF.toMeasure_apply_singleton ν (J : ℤ) MeasurableSet.of_discrete]
        exact pos_iff_ne_zero.mpr hJne
      exact lt_of_lt_of_le hposJ hle
    · filter_upwards [ae_restrict_mem MeasurableSet.of_discrete] with z hz
      change (0 : ℤ) ≤ z at hz
      have hzR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      exact hzR
  rw [hIci] at hpos
  exact hpos

private lemma nonnegativeLaw_integrable {ν : PMF ℤ}
    (hint : Integrable (fun j : ℤ => (j : ℝ)) ν.toMeasure) :
    Integrable (fun j : ℤ => (j : ℝ)) (nonnegativeLaw ν.toMeasure) := by
  have hI := hint.integrableOn (s := Set.Ici (0 : ℤ))
  by_cases h0 : ν.toMeasure (Set.Ici (0 : ℤ)) = 0
  · have hc : (ν.toMeasure (Set.Ici (0 : ℤ)))⁻¹ •
        ν.toMeasure.restrict (Set.Ici (0 : ℤ)) = 0 := by simp [h0]
    rw [nonnegativeLaw, ProbabilityTheory.cond, hc]
    exact integrable_zero_measure
  · have hc : (ν.toMeasure (Set.Ici (0 : ℤ)))⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr h0
    have h := hI.smul_measure (c := (ν.toMeasure (Set.Ici (0 : ℤ)))⁻¹) hc
    simpa [nonnegativeLaw, ProbabilityTheory.cond] using h

private lemma nonnegativeLaw_mean {ν : PMF ℤ} (hskip : ∀ j < (-1 : ℤ), ν j = 0)
    (hint : Integrable (fun j : ℤ => (j : ℝ)) ν.toMeasure) (hcrit : mean ν.toMeasure = 0)
    {J : ℕ} (hJ1 : 1 ≤ J) (hJ : 0 < (ν (J : ℤ)).toReal) :
    mean (nonnegativeLaw ν.toMeasure) = (ν (-1)).toReal / (1 - (ν (-1)).toReal) := by
  let μ := ν.toMeasure
  have hsum := congrArg ENNReal.toReal (pmf_toMeasure_Ici_zero_add hskip)
  have hfin1 : μ (Set.Ici (0 : ℤ)) ≠ ∞ := measure_ne_top _ _
  have hfin2 : ν (-1) ≠ ∞ := PMF.apply_ne_top ν (-1)
  rw [ENNReal.toReal_add hfin1 hfin2] at hsum
  simp only [ENNReal.toReal_one] at hsum
  have hq : μ.real (Set.Ici (0 : ℤ)) = 1 - (ν (-1)).toReal := by
    rw [Measure.real]
    linarith
  have hae : Set.Iio (0 : ℤ) =ᵐ[μ] ({-1} : Set ℤ) := by
    have hnegzero : μ {z : ℤ | z < -1} = 0 :=
      pmf_toMeasure_eq_zero_of_pointwise_zero fun z hz => hskip z hz
    rw [MeasureTheory.ae_eq_set]
    constructor
    · have hset : Set.Iio (0 : ℤ) \ ({-1} : Set ℤ) = {z : ℤ | z < -1} := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        omega
      rw [hset]
      exact hnegzero
    · have hset : ({-1} : Set ℤ) \ Set.Iio (0 : ℤ) = ∅ := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_empty_iff_false]
        constructor
        · rintro ⟨hz, hlt⟩
          omega
        · intro h
          exact h.elim
      rw [hset]
      simp
  have hIio : ∫ z in Set.Iio (0 : ℤ), (z : ℝ) ∂μ = -(ν (-1)).toReal := by
    rw [setIntegral_congr_set hae, integral_singleton]
    have hsing : μ ({-1} : Set ℤ) = ν (-1) := by
      simpa [μ] using PMF.toMeasure_apply_singleton ν (-1) MeasurableSet.of_discrete
    simp [Measure.real, hsing]
  have hsplit := integral_add_compl (μ := μ) (s := Set.Ici (0 : ℤ))
    MeasurableSet.of_discrete hint
  rw [Set.compl_Ici] at hsplit
  have hIci : ∫ z in Set.Ici (0 : ℤ), (z : ℝ) ∂μ = (ν (-1)).toReal := by
    rw [show (∫ z, (z : ℝ) ∂μ) = 0 from hcrit] at hsplit
    linarith
  have hintcond := nonnegativeLaw_integrable (ν := ν) hint
  rw [mean, nonnegativeLaw, integral_cond MeasurableSet.of_discrete]
  rw [hIci, hq]
  field_simp [show (1 : ℝ) - (ν (-1)).toReal ≠ 0 by
    have hpos := pmf_toMeasure_Ici_zero_pos (ν := ν) hJ1 hJ
    linarith]


private lemma eventually_pmf_pos {ν : PMF ℤ} {α c : ℝ} (hc : 0 < c)
    (htail : Tendsto (fun j : ℕ => (ν (j : ℤ)).toReal * (j : ℝ) ^ (1 + α)) atTop (𝓝 c)) :
    ∀ᶠ j : ℕ in atTop, 0 < (ν (j : ℤ)).toReal := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    htail.eventually (Ioi_mem_nhds (show c / 2 < c by linarith))] with j hj hprod
  have hpow : 0 < (j : ℝ) ^ (1 + α) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hj) _
  exact pos_of_mul_pos_right (by linarith) hpow.le

private lemma nonnegativeLaw_not_lattice {ν : PMF ℤ} {α c : ℝ} (hskip : ∀ j < (-1 : ℤ), ν j = 0)
    (htail : Tendsto (fun j : ℕ => (ν (j : ℤ)).toReal * (j : ℝ) ^ (1 + α)) atTop (𝓝 c))
    (hc : 0 < c) (hq : 0 < 1 - (ν (-1)).toReal) :
    ¬ IsLatticeLaw (nonnegativeLaw ν.toMeasure) := by
  rintro ⟨b, d, hd, hae⟩
  have hev := eventually_pmf_pos (ν := ν) hc htail
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 hev
  let J := max J0 1
  have hJ1 : 1 ≤ J := le_max_right _ _
  have hJpos : 0 < (ν (J : ℤ)).toReal := hJ0 J (le_max_left _ _)
  have hJ1pos : 0 < (ν ((J + 1 : ℕ) : ℤ)).toReal :=
    hJ0 (J + 1) (le_trans (le_max_left _ _) (Nat.le_succ J))
  have hJne : ν (J : ℤ) ≠ 0 := by
    intro h; rw [h] at hJpos; simp at hJpos
  have hJ1ne : ν ((J + 1 : ℕ) : ℤ) ≠ 0 := by
    intro h; rw [h] at hJ1pos; simp at hJ1pos
  have hposAtom (k : ℕ) (hk : ν (k : ℤ) ≠ 0) :
      0 < (nonnegativeLaw ν.toMeasure).real {(k : ℤ)} := by
    rw [nonnegativeLaw_atom hskip]
    have hnum : 0 < (ν (k : ℤ)).toReal :=
      ENNReal.toReal_pos hk (PMF.apply_ne_top ν _)
    positivity
  have hdiv (k : ℕ) (hk : ν (k : ℤ) ≠ 0) :
      (d : ℤ) ∣ (k : ℤ) - b := by
    by_contra hnot
    have hcomp : (nonnegativeLaw ν.toMeasure) {z : ℤ | ¬ (d : ℤ) ∣ z - b} = 0 := by
      rw [MeasureTheory.ae_iff] at hae
      exact hae
    have hsub : ({(k : ℤ)} : Set ℤ) ⊆ {z : ℤ | ¬ (d : ℤ) ∣ z - b} := by
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst z
      exact hnot
    have hzero : (nonnegativeLaw ν.toMeasure).real {(k : ℤ)} = 0 := by
      have h0 := measure_mono_null hsub hcomp
      simp [Measure.real, h0]
    exact (hposAtom k hk).ne' hzero
  have hdvd1 := hdiv J hJne
  have hdvd2 := hdiv (J + 1) hJ1ne
  have hneg : (d : ℤ) ∣ -1 := by
    have hsub : (d : ℤ) ∣ ((J : ℤ) - b) - (((J + 1 : ℕ) : ℤ) - b) := dvd_sub hdvd1 hdvd2
    convert hsub using 1
    push_cast
    ring
  have hdvd : (d : ℤ) ∣ 1 := dvd_neg.mp hneg
  have hle : (d : ℤ).natAbs ≤ (1 : ℤ).natAbs :=
    Int.natAbs_le_of_dvd_ne_zero hdvd (by norm_num)
  norm_num at hle
  omega


private noncomputable def tailMass (V : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑' k : ℕ, V (k + N)

private lemma tailMass_pos {V : ℕ → ℝ} (hV : Summable V) (h0 : ∀ n, 0 ≤ V n)
    (hpos : ∀ n, 1 ≤ n → 0 < V n) {N : ℕ} (hN : 1 ≤ N) : 0 < tailMass V N := by
  have hshift : Summable (fun k : ℕ => V (k + N)) := (summable_nat_add_iff N).mpr hV
  have hle := hshift.sum_le_tsum {0} (fun k _ => by
    exact h0 (k + N))
  have hterm : 0 < V (0 + N) := by simpa using hpos N hN
  exact hterm.trans_le (by simpa [tailMass] using hle)

private lemma tsum_ite_ge_eq_tailMass {V : ℕ → ℝ} (hV : Summable V) (N : ℕ) :
    (∑' n : ℕ, if N ≤ n then V n else 0) = tailMass V N := by
  let g : ℕ → ℝ := fun n => if N ≤ n then V n else 0
  have hg : Summable g := (hV.norm).of_norm_bounded (fun n => by
    by_cases hn : N ≤ n <;> simp [g, hn])
  have h := hg.sum_add_tsum_nat_add N
  have hzero : (∑ n ∈ Finset.range N, g n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [g, not_le.mpr (Finset.mem_range.mp hn)]
  have htail : (∑' k : ℕ, g (k + N)) = tailMass V N := by
    apply tsum_congr
    intro k
    change (if N ≤ k + N then V (k + N) else 0) = V (k + N)
    rw [ite_eq_left (Nat.le_add_left N k)]
  rw [hzero, zero_add, htail] at h
  exact h.symm

private lemma tailMass_div_tendsto {V a : ℕ → ℝ} {c : ℝ}
    (hV : Summable V) (ha : Summable a)
    (hV0 : ∀ n, 0 ≤ V n) (hVpos : ∀ n, 1 ≤ n → 0 < V n)
    (hratio : Tendsto (fun n : ℕ => a n / V n) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => tailMass a N / tailMass V N) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  have hevent : ∀ᶠ k : ℕ in atTop, |a k / V k - c| < ε / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hratio (ε / 2) hδ)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hevent
  filter_upwards [eventually_ge_atTop (max N0 1)] with N hN
  have hNN0 : N0 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hVshift : Summable (fun k : ℕ => V (k + N)) := (summable_nat_add_iff N).mpr hV
  have hashift : Summable (fun k : ℕ => a (k + N)) := (summable_nat_add_iff N).mpr ha
  have hVtail : 0 < tailMass V N := tailMass_pos hV hV0 hVpos hN1
  have hlo : ∀ k : ℕ, (c - ε / 2) * V (k + N) ≤ a (k + N) := by
    intro k
    have hkN : N0 ≤ k + N := hNN0.trans (Nat.le_add_left N k)
    have hVposk : 0 < V (k + N) := hVpos (k + N) (hN1.trans (Nat.le_add_left N k))
    have hk := (abs_lt.mp (hN0 (k + N) hkN)).1
    have := (le_div_iff₀ hVposk).mp (le_of_lt (by linarith : c - ε / 2 < a (k + N) / V (k + N)))
    nlinarith
  have hhi : ∀ k : ℕ, a (k + N) ≤ (c + ε / 2) * V (k + N) := by
    intro k
    have hkN : N0 ≤ k + N := hNN0.trans (Nat.le_add_left N k)
    have hVposk : 0 < V (k + N) := hVpos (k + N) (hN1.trans (Nat.le_add_left N k))
    have hk := (abs_lt.mp (hN0 (k + N) hkN)).2
    have := (div_le_iff₀ hVposk).mp (le_of_lt (by linarith : a (k + N) / V (k + N) < c + ε / 2))
    nlinarith
  have hloSum : (c - ε / 2) * tailMass V N ≤ tailMass a N := by
    have h := (hVshift.mul_left (c - ε / 2)).tsum_le_tsum hlo hashift
    simpa only [tailMass, tsum_mul_left] using h
  have hhiSum : tailMass a N ≤ (c + ε / 2) * tailMass V N := by
    have h := hashift.tsum_le_tsum hhi (hVshift.mul_left (c + ε / 2))
    simpa only [tailMass, tsum_mul_left] using h
  have hloDiv : c - ε / 2 ≤ tailMass a N / tailMass V N :=
    (le_div_iff₀ hVtail).mpr hloSum
  have hhiDiv : tailMass a N / tailMass V N ≤ c + ε / 2 :=
    (div_le_iff₀ hVtail).mpr hhiSum
  rw [Real.dist_eq]
  rw [abs_lt]
  constructor <;> linarith

private lemma tailMass_rpow_bounds {α : ℝ} (hα : 0 < α) {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ (-α) / α ≤ tailMass (fun n : ℕ => (n : ℝ) ^ (-(1 + α))) N ∧
    tailMass (fun n : ℕ => (n : ℝ) ^ (-(1 + α))) N ≤
      ((N - 1 : ℕ) : ℝ) ^ (-α) / α := by
  let f : ℝ → ℝ := fun x => x ^ (-(1 + α))
  have hlt : -(1 + α) < -1 := by linarith
  have hNge1 : 1 ≤ N - 1 := by omega
  have hN1pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast hNge1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hanti1 : AntitoneOn f (Set.Ici ((N - 1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hN1pos.trans_le hx) hxy (by linarith [show -(1 + α) ≤ 0 by linarith])
  have hanti2 : AntitoneOn f (Set.Ici (N : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hNpos.trans_le hx) hxy (by linarith [show -(1 + α) ≤ 0 by linarith])
  have hint1 : IntegrableOn f (Set.Ioi ((N - 1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hlt hN1pos
  have hint2 : IntegrableOn f (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hlt hNpos
  have hnonneg1 : ∀ t ∈ Set.Ioi ((N - 1 : ℕ) : ℝ), 0 ≤ f t := by
    intro t ht
    exact Real.rpow_nonneg (le_of_lt (hN1pos.trans (Set.mem_Ioi.mp ht))) _
  have hnonneg2 : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ f t := by
    intro t ht
    exact Real.rpow_nonneg (le_of_lt (hNpos.trans (Set.mem_Ioi.mp ht))) _
  have hsumV : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + α))) :=
    Real.summable_nat_rpow.mpr (by linarith : -(1 + α) < -1)
  constructor
  · have hlow := hanti2.integral_le_tsum_comp_add N hsumV hnonneg2
    have hInt : ∫ x in Set.Ioi (N : ℝ), x ^ (-(1 + α)) = (N : ℝ) ^ (-α) / α := by
      rw [integral_Ioi_rpow_of_lt hlt hNpos]
      have : -(1 + α) + 1 = -α := by ring
      rw [this]
      field_simp
    have hEq : (∑' k : ℕ, f ((k + N : ℕ) : ℝ)) =
        tailMass (fun n : ℕ => (n : ℝ) ^ (-(1 + α))) N := by
      apply tsum_congr
      intro k
      simp [f]
    rw [hInt, hEq] at hlow
    exact hlow
  · have hup := hanti1.tsum_comp_add_le_integral (N - 1) hint1 hnonneg1
    have hInt : ∫ x in Set.Ioi (((N - 1 : ℕ) : ℝ)), x ^ (-(1 + α)) =
        ((N - 1 : ℕ) : ℝ) ^ (-α) / α := by
      rw [integral_Ioi_rpow_of_lt hlt hN1pos]
      have : -(1 + α) + 1 = -α := by ring
      rw [this]
      field_simp
    have hsumEq : (∑' k : ℕ, f ((k + (N - 1) + 1 : ℕ) : ℝ)) =
        tailMass (fun n : ℕ => (n : ℝ) ^ (-(1 + α))) N := by
      apply tsum_congr
      intro k
      have hidx : ((k + (N - 1) + 1 : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k + (N - 1) + 1 = k + N)
      simp only [f, hidx]
    rw [hInt, hsumEq] at hup
    exact hup

private lemma tailMass_rpow_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ α * tailMass (fun n : ℕ => (n : ℝ) ^ (-(1 + α))) N)
      atTop (𝓝 (1 / α)) := by
  have hratio : Tendsto (fun N : ℕ => ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ α) atTop (𝓝 1) := by
    have hsub : Tendsto (fun N : ℕ => N - 1) atTop atTop := tendsto_sub_atTop_nat 1
    have hdiv0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp hsub
    have hadd : Tendsto (fun N : ℕ => (1 : ℝ) + 1 / ((N - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv0
    have hEq : ∀ᶠ N : ℕ in atTop,
        (1 : ℝ) + 1 / ((N - 1 : ℕ) : ℝ) = (N : ℝ) / ((N - 1 : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hNsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      rw [hNsub]
      have hne : (N : ℝ) - 1 ≠ 0 := by
        have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      field_simp [hne]
      ring
    have hbase := hadd.congr' hEq
    have hcont : Tendsto (fun x : ℝ => x ^ α) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using (Real.continuousAt_rpow_const (1 : ℝ) α (Or.inr hα.le)).tendsto
    simpa [Function.comp_def] using hcont.comp hbase
  have hlim := hratio.const_mul (1 / α)
  rw [mul_one] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hb := (tailMass_rpow_bounds hα hN).1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNalpha : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos _
    have hlow := mul_le_mul_of_nonneg_left hb hNalpha.le
    have hleft : (N : ℝ) ^ α * ((N : ℝ) ^ (-α) / α) = 1 / α := by
      rw [Real.rpow_neg hNpos.le]
      field_simp [hNalpha.ne']
    rw [hleft] at hlow
    simpa [tailMass] using hlow
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hb := (tailMass_rpow_bounds hα hN).2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hNm1pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < N - 1 by omega)
    have hNalpha : 0 < (N : ℝ) ^ α := Real.rpow_pos_of_pos hNpos _
    have hNm1alpha : 0 < ((N - 1 : ℕ) : ℝ) ^ α := Real.rpow_pos_of_pos hNm1pos _
    have hup := mul_le_mul_of_nonneg_left hb hNalpha.le
    have hright : (N : ℝ) ^ α * (((N - 1 : ℕ) : ℝ) ^ (-α) / α) =
        (1 / α) * ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) ^ α := by
      rw [Real.div_rpow hNpos.le hNm1pos.le, Real.rpow_neg hNm1pos.le]
      field_simp [hNalpha.ne', hNm1alpha.ne']
    rw [hright] at hup
    simpa [tailMass] using hup


private lemma summable_atoms_nat (μ : Measure ℤ) [IsFiniteMeasure μ] :
    Summable (fun n : ℕ => μ.real {(n : ℤ)}) :=
  summable_measure_toReal (f := fun n : ℕ => ({(n : ℤ)} : Set ℤ))
    (fun _ => MeasurableSet.of_discrete) (fun i j hij => by
      simp only [Function.onFun, Set.disjoint_singleton]
      intro h
      exact hij (by exact_mod_cast h))

private lemma tailMass_atom_asymp (μ : Measure ℤ) [IsFiniteMeasure μ]
    {α c : ℝ} (hα : 0 < α) (_hc : 0 < c)
    (hratio : Tendsto (fun n : ℕ =>
      μ.real {(n : ℤ)} / (n : ℝ) ^ (-(1 + α))) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ α * tailMass (fun n : ℕ => μ.real {(n : ℤ)}) N)
      atTop (𝓝 (c / α)) := by
  let V : ℕ → ℝ := fun n => (n : ℝ) ^ (-(1 + α))
  let a : ℕ → ℝ := fun n => μ.real {(n : ℤ)}
  have hVsum : Summable V := Real.summable_nat_rpow.mpr (by linarith : -(1 + α) < -1)
  have hasum : Summable a := summable_atoms_nat μ
  have hV0 : ∀ n, 0 ≤ V n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hVpos : ∀ n, 1 ≤ n → 0 < V n := fun n hn =>
    Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hr := tailMass_div_tendsto hVsum hasum hV0 hVpos hratio
  have hVlim := tailMass_rpow_tendsto (α := α) hα
  have hprod := hr.mul hVlim
  have hlim : c * (1 / α) = c / α := by ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hVtailpos : 0 < tailMass V N := tailMass_pos hVsum hV0 hVpos hN
  dsimp only [Pi.mul_apply, a, V]
  field_simp [hVtailpos.ne']
  exact mul_div_cancel_right₀ _ hVtailpos.ne'

private lemma measureReal_strictTail_eq_tailMass (μ : Measure ℤ) [IsProbabilityMeasure μ]
    {x : ℝ} (hx : 0 ≤ x) :
    μ.real {z : ℤ | x < (z : ℝ)} =
      tailMass (fun n : ℕ => μ.real {(n : ℤ)}) (⌊x⌋₊ + 1) := by
  let N := ⌊x⌋₊ + 1
  let f : ℕ → Set ℤ := fun n => if N ≤ n then {(n : ℤ)} else ∅
  have hdis : Pairwise (fun i j => Disjoint (f i) (f j)) := by
    intro i j hij
    by_cases hi : N ≤ i
    · by_cases hj : N ≤ j
      · simp only [f, hi, hj, ↓reduceIte]
        exact Set.disjoint_singleton.mpr (by exact_mod_cast hij)
      · simp only [f, hi, hj, ↓reduceIte]
        exact Set.disjoint_empty _
    · simp only [f, hi, ↓reduceIte]
      exact Set.empty_disjoint _
  have hset : {z : ℤ | x < (z : ℝ)} = ⋃ n : ℕ, f n := by
    ext z
    constructor
    · intro hz
      have hz0 : 0 ≤ z := by
        have : (0 : ℝ) ≤ (z : ℝ) := le_trans hx (le_of_lt hz)
        exact_mod_cast this
      refine Set.mem_iUnion.mpr ⟨z.toNat, ?_⟩
      have hzn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
      have hxlt : x < ((z.toNat : ℕ) : ℝ) := by
        rw [show ((z.toNat : ℕ) : ℝ) = (z : ℝ) by exact_mod_cast hzn]
        exact hz
      have hNle : N ≤ z.toNat := by
        have hfl : ⌊x⌋₊ < z.toNat := (Nat.floor_lt hx).2 hxlt
        dsimp only [N]
        omega
      simp only [f, hNle, ↓reduceIte, Set.mem_singleton_iff]
      exact hzn.symm
    · intro hz
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hz
      dsimp only [f] at hn
      split_ifs at hn with hNn
      · have hzn : z = (n : ℤ) := hn
        subst z
        have hxN : x < ((N : ℕ) : ℝ) := by
          dsimp only [N]
          exact_mod_cast Nat.lt_floor_add_one x
        exact lt_of_lt_of_le hxN (by exact_mod_cast hNn)
      · exact hn.elim
  rw [Measure.real, hset, measure_iUnion hdis (fun _ => MeasurableSet.of_discrete),
    ENNReal.tsum_toReal_eq (fun n => measure_ne_top μ (f n))]
  have heq : (∑' n : ℕ, (μ (f n)).toReal) =
      ∑' n : ℕ, if N ≤ n then μ.real {(n : ℤ)} else 0 := by
    apply tsum_congr
    intro n
    by_cases hn : N ≤ n
    · simp [f, hn, Measure.real]
    · simp [f, hn]
  rw [heq, tsum_ite_ge_eq_tailMass (summable_atoms_nat μ) N]

private lemma tendsto_floor_add_one_div_atTop :
    Tendsto (fun x : ℝ => (((⌊x⌋₊ + 1 : ℕ) : ℝ)) / x) atTop (𝓝 1) := by
  have hfloor := tendsto_nat_floor_div_atTop (R := ℝ)
  have hinv : Tendsto (fun x : ℝ => (1 : ℝ) / x) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero
  have hadd := hfloor.add hinv
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hcast : (((⌊x⌋₊ + 1 : ℕ) : ℝ)) = (⌊x⌋₊ : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  field_simp [hx.ne']

private lemma tendsto_rpow_mul_strictTail (μ : Measure ℤ) [IsProbabilityMeasure μ]
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hatom : Tendsto (fun n : ℕ => μ.real {(n : ℤ)} * (n : ℝ) ^ (1 + α)) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => x ^ α * μ.real {z : ℤ | x < (z : ℝ)}) atTop (𝓝 (c / α)) := by
  have hratio : Tendsto (fun n : ℕ =>
      μ.real {(n : ℤ)} / (n : ℝ) ^ (-(1 + α))) atTop (𝓝 c) := by
    refine hatom.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpow : 0 < (n : ℝ) ^ (1 + α) := Real.rpow_pos_of_pos hpos _
    rw [Real.rpow_neg hpos.le]
    field_simp [hpow.ne']
  have htail := tailMass_atom_asymp μ hα hc hratio
  let N : ℝ → ℕ := fun x => ⌊x⌋₊ + 1
  have hNtop : Tendsto N atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ))
  have hcomp := htail.comp hNtop
  have hNdivx := tendsto_floor_add_one_div_atTop
  have hxN : Tendsto (fun x : ℝ => x / ((N x : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv := hNdivx.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hNpos : (0 : ℝ) < ((N x : ℕ) : ℝ) := by
      dsimp only [N]
      exact_mod_cast Nat.succ_pos ⌊x⌋₊
    dsimp only [N]
    field_simp [hx.ne', hNpos.ne']
  have hpowlim : Tendsto (fun x : ℝ => (x / ((N x : ℕ) : ℝ)) ^ α) atTop (𝓝 1) := by
    have hcont : Tendsto (fun y : ℝ => y ^ α) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using (Real.continuousAt_rpow_const (1 : ℝ) α (Or.inr hα.le)).tendsto
    simpa [Function.comp_def] using hcont.comp hxN
  have hprod := hpowlim.mul hcomp
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hNpos : (0 : ℝ) < ((N x : ℕ) : ℝ) := by
    dsimp only [N]
    exact_mod_cast Nat.succ_pos ⌊x⌋₊
  have hNα : 0 < (((N x : ℕ) : ℝ)) ^ α := Real.rpow_pos_of_pos hNpos _
  dsimp only [Function.comp_def, N]
  rw [measureReal_strictTail_eq_tailMass μ hx.le]
  have hdivpow : (x / (((⌊x⌋₊ + 1 : ℕ) : ℝ))) ^ α =
      x ^ α / ((((⌊x⌋₊ + 1 : ℕ) : ℝ))) ^ α := Real.div_rpow hx.le hNpos.le α
  rw [hdivpow]
  field_simp [hNα.ne']

private lemma isRegVaryAtTop_of_rpow_mul {T : ℝ → ℝ} {α c : ℝ}
    (hc : 0 < c)
    (h : Tendsto (fun x : ℝ => x ^ α * T x) atTop (𝓝 c)) :
    BGW.Analysis.RegularVariation.IsRegVaryAtTop T (-α) := by
  intro r hr
  have h1 : Tendsto (fun x : ℝ => (r * x) ^ α * T (r * x)) atTop (𝓝 c) :=
    h.comp (tendsto_id.const_mul_atTop hr)
  have hdiv : Tendsto (fun x : ℝ => ((r * x) ^ α * T (r * x)) / (x ^ α * T x))
      atTop (𝓝 1) := by
    have := h1.div h hc.ne'
    rwa [div_self hc.ne'] at this
  have hmul := hdiv.mul_const (r ^ (-α))
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually (Ioi_mem_nhds hc)] with x hx hprod
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx _
  have hTx : 0 < T x := pos_of_mul_pos_right hprod hxα.le
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  have hxy : (r * x) ^ α = r ^ α * x ^ α := Real.mul_rpow hr.le hx.le
  have hrneg : r ^ (-α) = (r ^ α)⁻¹ := by rw [Real.rpow_neg hr.le]
  rw [hxy, hrneg]
  field_simp [hxα.ne', hTx.ne', hrα.ne']


private lemma gamma_neg_alpha_pos {α : ℝ} (hα : 1 < α ∧ α < 2) :
    0 < Real.Gamma (-α) ∧ -Real.Gamma (1 - α) = α * Real.Gamma (-α) := by
  have h1 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show 2 - α = (1 - α) + 1 by ring,
      Real.Gamma_add_one (by linarith [hα.1] : 1 - α ≠ 0)]
  have h2 : Real.Gamma (1 - α) = (-α) * Real.Gamma (-α) := by
    rw [show 1 - α = (-α) + 1 by ring,
      Real.Gamma_add_one (by linarith [hα.1] : -α ≠ 0)]
  have hpos2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith [hα.2])
  have hApos : 0 < (1 - α) * (-α) := by nlinarith [hα.1, hα.2]
  have hg : 0 < Real.Gamma (-α) := by
    rw [h1, h2, ← mul_assoc] at hpos2
    exact pos_of_mul_pos_right hpos2 hApos.le
  refine ⟨hg, ?_⟩
  rw [h2]
  ring

private lemma cor31Scale_pos_of_ne_zero {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c)
    {n : ℕ} (hn : n ≠ 0) : 0 < cor31Scale α c n := by
  obtain ⟨hg, _⟩ := gamma_neg_alpha_pos hα
  unfold cor31Scale
  exact Real.rpow_pos_of_pos
    (mul_pos (mul_pos hc hg) (by exact_mod_cast Nat.pos_of_ne_zero hn)) _

private lemma tailNorming_equiv_cor31Scale {ν : Measure ℤ} [IsProbabilityMeasure ν]
    {α cplus : ℝ} (hα : 1 < α ∧ α < 2) (hcplus : 0 < cplus)
    (hatom : Tendsto (fun n : ℕ => ν.real {(n : ℤ)} * (n : ℝ) ^ (1 + α)) atTop (𝓝 cplus))
    (hT : BGW.Analysis.RegularVariation.IsRegVaryAtTop
      (fun x : ℝ => ν.real {z : ℤ | x < (z : ℝ)}) (-α)) :
    Tendsto (fun n : ℕ =>
      BGW.StableTrees.Attraction.LaplaceExpansion.tailNorming ν α n /
        cor31Scale α cplus n) atTop (𝓝 1) := by
  have hα0 : 0 < α := by linarith [hα.1]
  let T : ℝ → ℝ := fun x => ν.real {z : ℤ | x < (z : ℝ)}
  let q : ℕ → ℝ := tailQuantile ν
  let RN : ℕ → ℝ := fun n => ((cplus / α) * (n : ℝ)) ^ (1 / α)
  have hcα : 0 < cplus / α := div_pos hcplus hα0
  have hqtop : Tendsto q atTop atTop :=
    BGW.StableTrees.Attraction.QuantileInversion.tailQuantile_tendsto_atTop hα0 hT
  have hnTq : Tendsto (fun n : ℕ => (n : ℝ) * T (q n)) atTop (𝓝 1) :=
    BGW.StableTrees.Attraction.QuantileInversion.tailQuantile_mul_tail hα0 hT
  have hRNtop : Tendsto RN atTop atTop := by
    have hlin : Tendsto (fun n : ℕ => (cplus / α) * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hcα tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun x : ℝ => x ^ (1 / α)) atTop atTop :=
      tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / α)
    exact hpow.comp hlin
  have hTasym : Tendsto (fun x : ℝ => x ^ α * T x) atTop (𝓝 (cplus / α)) :=
    tendsto_rpow_mul_strictTail ν hα0 hcplus hatom
  have hRNasym := hTasym.comp hRNtop
  have hconst := hRNasym.const_mul (α / cplus)
  have hmul1 : (α / cplus) * (cplus / α) = 1 := by
    field_simp [hcplus.ne', hα0.ne']
  rw [hmul1] at hconst
  have hnTRN : Tendsto (fun n : ℕ => (n : ℝ) * T (RN n)) atTop (𝓝 1) := by
    refine hconst.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp only [Function.comp_def]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hA : 0 < (cplus / α) * (n : ℝ) := mul_pos hcα hnR
    have hRNα : RN n ^ α = (cplus / α) * (n : ℝ) := by
      dsimp only [RN]
      have he : (1 / α) * α = 1 := by field_simp [hα0.ne']
      rw [← Real.rpow_mul hA.le, he, Real.rpow_one]
    rw [hRNα]
    field_simp [hcplus.ne', hα0.ne']
  have hdata := BGW.StableTrees.Attraction.QuantileInversion.tailData_of_regVary ν hα0 hT
  have hTpos : ∀ x : ℝ, 0 < T x := fun x => hdata.pos x
  have hratio : Tendsto (fun n : ℕ => T (RN n) / T (q n)) atTop (𝓝 1) := by
    have h := hnTRN.div hnTq one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    dsimp only [Pi.div_apply]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp [hnR, (hTpos _).ne']
  have hRNdivq : Tendsto (fun n : ℕ => RN n / q n) atTop (𝓝 1) := by
    have h := hdata.ratio_tendsto hqtop one_pos hratio
    simpa using h
  have hqdivRN : Tendsto (fun n : ℕ => q n / RN n) atTop (𝓝 1) := by
    have hinv := hRNdivq.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [hqtop.eventually (eventually_gt_atTop 0),
      hRNtop.eventually (eventually_gt_atTop 0)] with n hqpos hRNpos
    field_simp [hqpos.ne', hRNpos.ne']
  obtain ⟨_, hgamrel⟩ := gamma_neg_alpha_pos hα
  have hCpos : 0 < -Real.Gamma (1 - α) := by rw [hgamrel]; positivity
  have hBpos : 0 < (-Real.Gamma (1 - α)) ^ (1 / α) := Real.rpow_pos_of_pos hCpos _
  have hscale (n : ℕ) :
      (-Real.Gamma (1 - α)) ^ (1 / α) * RN n = cor31Scale α cplus n := by
    have hA0 : 0 ≤ (cplus / α) * (n : ℝ) := mul_nonneg hcα.le (Nat.cast_nonneg n)
    have hpow : (-Real.Gamma (1 - α)) ^ (1 / α) *
        ((cplus / α) * (n : ℝ)) ^ (1 / α) =
        ((-Real.Gamma (1 - α)) * ((cplus / α) * (n : ℝ))) ^ (1 / α) :=
      (Real.mul_rpow hCpos.le hA0).symm
    dsimp only [RN, cor31Scale]
    rw [hpow, hgamrel]
    congr 1
    field_simp [hα0.ne']
  refine hqdivRN.congr' ?_
  filter_upwards [hRNtop.eventually (eventually_gt_atTop 0)] with n hRNpos
  rw [show BGW.StableTrees.Attraction.LaplaceExpansion.tailNorming ν α n =
      (-Real.Gamma (1 - α)) ^ (1 / α) * q n from rfl]
  rw [← hscale n]
  field_simp [hBpos.ne', hRNpos.ne']

private theorem stableAttracted_of_ratio {ν : Measure ℤ} [IsProbabilityMeasure ν]
    {α m : ℝ} {a b : ℕ → ℝ} (h : IsStableAttracted ν α m a)
    (hb : ∀ᶠ n in atTop, 0 < b n)
    (hr : Tendsto (fun n : ℕ => a n / b n) atTop (𝓝 1)) :
    IsStableAttracted ν α m b := by
  refine ⟨h.alpha_mem, eventually_atTop.1 hb, ?_⟩
  obtain ⟨X, hX, hL, _⟩ := h.converges
  refine ⟨X, hX, hL, ?_⟩
  let Q : ProbabilityMeasure ℝ := ⟨X, hX⟩
  have hweak : Tendsto
      (fun n => BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalkProb ν m b n)
      atTop (𝓝 Q) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro t
    obtain ⟨Na, hNa⟩ := h.pos
    have ha_ne : ∀ᶠ n in atTop, a n ≠ 0 := by
      filter_upwards [eventually_ge_atTop Na] with n hn
      exact (hNa n hn).ne'
    have hb_ne : ∀ᶠ n in atTop, b n ≠ 0 := by
      filter_upwards [hb] with n hn
      exact hn.ne'
    have hs : Tendsto (fun n : ℕ => t * (a n / b n)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.mul hr
    have hmov := h.tendsto_centeredScaledWalk_charFun_moving
      (s := fun n : ℕ => t * (a n / b n)) hs
    have hcf : Tendsto (fun n : ℕ =>
        charFun (BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk
          ν m (b n) n) t) atTop (𝓝 (charFun X t)) := by
      rw [BGW.StableTrees.Scalar.charFun_eq_stableCF (by linarith [h.alpha_mem.1]) hL t]
      refine hmov.congr' ?_
      filter_upwards [ha_ne, hb_ne] with n ha hbne
      exact (BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk_charFun_change_scale
        ν m (b n) (a n) n hbne ha t).symm
    simpa [Q, BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalkProb] using hcf
  have hint := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak
  intro f
  simpa [Q, BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalkProb,
    BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk_eq_map] using hint f

/-- The retained step law has real mean `p/(1-p)`, span one and tail-mass constant
`c/(1-p)`. Its stable attraction uses the scale with that constant. -/
theorem retained_attraction (ν : PMF ℤ)
    (hskip : ∀ j < (-1 : ℤ), ν j = 0)
    (hint : Integrable (fun j : ℤ => (j : ℝ)) ν.toMeasure) (hcrit : mean ν.toMeasure = 0)
    {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c)
    (htail : Tendsto (fun j : ℕ => (ν (j : ℤ)).toReal * (j : ℝ) ^ (1 + α)) atTop (𝓝 c)) :
    let p := (ν (-1)).toReal
    let nuPlus := nonnegativeLaw ν.toMeasure
    0 < p ∧ p < 1 ∧ IsProbabilityMeasure nuPlus ∧
    Integrable (fun j : ℤ => (j : ℝ)) nuPlus ∧ mean nuPlus = p / (1 - p) ∧
    ¬ IsLatticeLaw nuPlus ∧
    IsStableAttracted nuPlus α (mean nuPlus) (cor31Scale α (c / (1 - p))) := by
  let p := (ν (-1)).toReal
  let nuPlus := nonnegativeLaw ν.toMeasure
  change 0 < p ∧ p < 1 ∧ IsProbabilityMeasure nuPlus ∧
    Integrable (fun j : ℤ => (j : ℝ)) nuPlus ∧ mean nuPlus = p / (1 - p) ∧
    ¬ IsLatticeLaw nuPlus ∧
    IsStableAttracted nuPlus α (mean nuPlus) (cor31Scale α (c / (1 - p)))
  have hev := eventually_pmf_pos (ν := ν) hc htail
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 hev
  let J := max J0 1
  have hJ1 : 1 ≤ J := le_max_right _ _
  have hJ : 0 < (ν (J : ℤ)).toReal := hJ0 J (le_max_left _ _)
  have hJne : ν (J : ℤ) ≠ 0 := by
    intro hh; rw [hh] at hJ; simp at hJ
  have hp_pos : 0 < p := pmf_neg_one_mass_pos hskip hint hcrit hJ1 hJ
  have hsum := congrArg ENNReal.toReal (pmf_toMeasure_Ici_zero_add hskip)
  have hfin1 : ν.toMeasure (Set.Ici (0 : ℤ)) ≠ ∞ := measure_ne_top _ _
  have hfin2 : ν (-1) ≠ ∞ := PMF.apply_ne_top ν (-1)
  rw [ENNReal.toReal_add hfin1 hfin2] at hsum
  simp only [ENNReal.toReal_one] at hsum
  have hqpos : 0 < 1 - p := by
    have hq := pmf_toMeasure_Ici_zero_pos (ν := ν) hJ1 hJ
    dsimp only [p]
    rw [Measure.real] at hq
    linarith
  have hp_lt_one : p < 1 := by linarith
  have hprob : IsProbabilityMeasure nuPlus := nonnegativeLaw_isProbability hJne
  have hintPlus : Integrable (fun j : ℤ => (j : ℝ)) nuPlus := nonnegativeLaw_integrable hint
  have hmean : mean nuPlus = p / (1 - p) :=
    nonnegativeLaw_mean hskip hint hcrit hJ1 hJ
  have hlat : ¬ IsLatticeLaw nuPlus := nonnegativeLaw_not_lattice hskip htail hc hqpos
  have hcplus : 0 < c / (1 - p) := div_pos hc hqpos
  have hnuAt : ∀ n : ℕ, nuPlus.real {(n : ℤ)} = (ν (n : ℤ)).toReal / (1 - p) := by
    intro n
    dsimp only [nuPlus, p]
    exact nonnegativeLaw_atom hskip
  have hatom : Tendsto (fun n : ℕ =>
      nuPlus.real {(n : ℤ)} * (n : ℝ) ^ (1 + α)) atTop (𝓝 (c / (1 - p))) := by
    have h := htail.div_const (1 - p)
    refine h.congr' ?_
    filter_upwards with n
    rw [hnuAt n]
    ring
  have hα0 : 0 < α := by linarith [hα.1]
  have hStrict := tendsto_rpow_mul_strictTail nuPlus hα0 hcplus hatom
  have hTreg := isRegVaryAtTop_of_rpow_mul (div_pos hcplus hα0) hStrict
  have hstep : nuPlus {z : ℤ | z < -1} = 0 := by
    dsimp only [nuPlus, nonnegativeLaw]
    rw [ProbabilityTheory.cond_apply MeasurableSet.of_discrete]
    have hdisj : Set.Ici (0 : ℤ) ∩ {z : ℤ | z < -1} = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_ofPred_eq, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨h0, hneg⟩
        omega
      · intro hh
        exact hh.elim
    rw [hdisj, measure_empty, mul_zero]
  have hcan : IsStableAttracted nuPlus α (mean nuPlus) (norming nuPlus α) :=
    BGW.StableTrees.Attraction.CanonicalAttraction.isStableAttracted_of_regVary_tail
      hstep hintPlus hα.1 hα.2 hTreg
  have htailEq := tailNorming_equiv_cor31Scale (ν := nuPlus) hα hcplus hatom hTreg
  have hnormEq := BGW.StableTrees.Attraction.LaplaceExpansion.norming_eq_tailNorming
    hstep hα.1 hα.2 hTreg
  have hratioNorm : Tendsto
      (fun n : ℕ => norming nuPlus α n / cor31Scale α (c / (1 - p)) n) atTop (𝓝 1) := by
    refine htailEq.congr' ?_
    filter_upwards with n
    rw [hnormEq]
  have hscalePos : ∀ᶠ n : ℕ in atTop, 0 < cor31Scale α (c / (1 - p)) n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact cor31Scale_pos_of_ne_zero hα hcplus (by omega)
  have hatt := stableAttracted_of_ratio hcan hscalePos hratioNorm
  exact ⟨hp_pos, hp_lt_one, hprob, hintPlus, hmean, hlat, hatt⟩

/-- An integer-valued walk centered by its real mean satisfies the real attraction
interface. BGW's existing integer-to-real adapter uses centering zero. -/
theorem isRealStableAttracted_centered (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {α : ℝ} {a : ℕ → ℝ} (h : IsStableAttracted ν α (mean ν) a) :
    let P : ProbabilityMeasure ℤ := ⟨ν, inferInstance⟩
    IsRealStableAttracted (P.map fun j => (j : ℝ) - mean ν) α a := by
  let P : ProbabilityMeasure ℤ := ⟨ν, inferInstance⟩
  let η : ProbabilityMeasure ℝ := P.map fun j : ℤ => (j : ℝ) - mean ν
  let m := mean ν
  change IsRealStableAttracted η α a
  refine ⟨h.alpha_mem, eventually_atTop.2 h.pos, ?_⟩
  have hchar_eta : ∀ u : ℝ, charFun (η : Measure ℝ) u =
      Complex.exp (-(((u * m : ℝ)) : ℂ) * Complex.I) *
        BGW.StableTrees.Attraction.TransformConvergence.stepCharFun ν u := by
    intro u
    have hmap : (η : Measure ℝ) =
        (ν.map (fun z : ℤ => (z : ℝ))).map (fun x : ℝ => x + (-m)) := by
      change (ν.map (fun j : ℤ => (j : ℝ) - m)) =
        (ν.map (fun z : ℤ => (z : ℝ))).map (fun x : ℝ => x + (-m))
      rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
      apply congrArg (fun h : ℤ → ℝ => Measure.map h ν)
      funext z
      simp only [Function.comp_apply]
      ring
    rw [hmap, charFun_map_add_const]
    have hinner : inner ℝ (-m) u = -(u * m) := by
      rw [real_inner_comm]
      simp
      ring
    rw [hinner]
    rw [show charFun (ν.map (fun z : ℤ => (z : ℝ))) u =
      BGW.StableTrees.Attraction.TransformConvergence.stepCharFun ν u from rfl]
    rw [mul_comm]
    congr 1
    push_cast
    ring
  have hchar_scaled : ∀ (n : ℕ) (t : ℝ),
      charFun (BGW.Probability.RealWalk.scaledSumLaw η a n : Measure ℝ) t =
        charFun (BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk
          ν m (a n) n) t := by
    intro n t
    rw [BGW.Probability.RealWalk.charFun_scaledSumLaw, hchar_eta, mul_pow, ← Complex.exp_nat_mul,
      BGW.StableTrees.Attraction.TransformConvergence.centeredScaledWalk_charFun]
    congr 1
    push_cast
    ring_nf
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  rw [BGW.StableTrees.charFun_stableLaw h.alpha_mem t]
  have hmov := h.tendsto_centeredScaledWalk_charFun_moving
    (s := fun _ : ℕ => t) tendsto_const_nhds
  refine hmov.congr' ?_
  filter_upwards with n
  exact (hchar_scaled n t).symm

end Cor31

end LevyMaps
