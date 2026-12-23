module

public import LevyMaps.Statements.SpineProcesses
public import LevyMaps.Analysis.LaplaceExponent
public import LevyMaps.Analysis.LaplaceLinearGrowth
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Laplace exponents of the Poisson model of the spine
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-- The intensity `x π(dx) ⊗ du` of the sizes and of the marks. -/
def spineMarkMeasure (T : LevyTriple) : Measure (ℝ × ℝ) :=
  (T.π.withDensity ENNReal.ofReal).prod (volume.restrict (Icc (0 : ℝ) 1))

/-- The Laplace exponent of the subordinator with drift `β` whose jumps are the sizes multiplied by the weight `f` of
the marks. -/
def spineExponent (T : LevyTriple) (f : ℝ → ℝ) (q : ℝ) : ℝ :=
  T.β * q + ∫ p, (1 - Real.exp (-(q * (f p.2 * p.1)))) ∂spineMarkMeasure T

variable {T : LevyTriple}


private lemma ae_pos_of_measure_Iic_zero {μ : Measure ℝ} (h : μ (Iic (0 : ℝ)) = 0) :
    ∀ᵐ r ∂μ, 0 < r := by
  rw [ae_iff]
  have hset : {r : ℝ | ¬ 0 < r} = Iic (0 : ℝ) := by
    ext r
    simp
  rw [hset, h]

private lemma ae_pos_of_admissible (hT : T.Admissible) : ∀ᵐ r ∂T.π, 0 < r :=
  ae_pos_of_measure_Iic_zero hT.measure_Iic_zero

private lemma one_sub_exp_neg_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - Real.exp (-t) := by
  have h := Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)
  linarith

private lemma one_sub_exp_neg_le {t : ℝ} : 1 - Real.exp (-t) ≤ t := by
  have h := Real.add_one_le_exp (-t)
  linarith

private lemma measure_Icc_lt_top_of_admissible (hT : T.Admissible) {a b : ℝ}
    (ha : 0 < a) (_hab : a ≤ b) : T.π (Icc a b) < ∞ := by
  let c : ℝ := min a (a ^ 2)
  have hcpos : 0 < c := lt_min ha (sq_pos_of_pos ha)
  have hc_le : ∀ r ∈ Icc a b, c ≤ min r (r ^ 2) := by
    intro r hr
    have hr0 : 0 ≤ r := le_trans ha.le hr.1
    by_cases hr1 : r ≤ 1
    · have hmin_r : min r (r ^ 2) = r ^ 2 := min_eq_right (by nlinarith [hr0, hr1])
      rw [hmin_r]
      have ha1 : a ≤ 1 := le_trans hr.1 hr1
      have hmin_a : c = a ^ 2 := by
        dsimp [c]
        exact min_eq_right (by nlinarith [ha.le, ha1])
      rw [hmin_a]
      nlinarith [ha.le, hr.1]
    · push Not at hr1
      have hmin_r : min r (r ^ 2) = r := min_eq_left (by nlinarith [hr0, hr1])
      rw [hmin_r]
      have hca : c ≤ a := min_le_left _ _
      linarith [hr.1]
  have hlin : (∫⁻ r : ℝ, ENNReal.ofReal (min r (r ^ 2)) ∂T.π) < ∞ :=
    hT.integrable_min.lintegral_lt_top
  have hbound : ENNReal.ofReal c * T.π (Icc a b) =
      ∫⁻ r in Icc a b, ENNReal.ofReal c ∂T.π := by
    rw [setLIntegral_const, mul_comm]
  have hle : (∫⁻ r in Icc a b, ENNReal.ofReal c ∂T.π) ≤
      ∫⁻ r in Icc a b, ENNReal.ofReal (min r (r ^ 2)) ∂T.π := by
    apply setLIntegral_mono' measurableSet_Icc
    intro r hr
    exact ENNReal.ofReal_le_ofReal (hc_le r hr)
  have hle2 : (∫⁻ r in Icc a b, ENNReal.ofReal (min r (r ^ 2)) ∂T.π) ≤
      ∫⁻ r : ℝ, ENNReal.ofReal (min r (r ^ 2)) ∂T.π :=
    setLIntegral_le_lintegral _ _
  have hlt : ENNReal.ofReal c * T.π (Icc a b) < ∞ := by
    rw [hbound]
    exact lt_of_le_of_lt (le_trans hle hle2) hlin
  have htop : T.π (Icc a b) ≠ ∞ := by
    intro hpiTop
    have hc0 : ENNReal.ofReal c ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]
      exact hcpos
    have : ENNReal.ofReal c * T.π (Icc a b) = ∞ := by
      rw [hpiTop, ENNReal.mul_top hc0]
    rw [this] at hlt
    exact lt_irrefl ∞ hlt
  exact lt_top_iff_ne_top.mpr htop

private lemma sigmaFinite_pi (hT : T.Admissible) : SigmaFinite T.π := by
  rw [sigmaFinite_iff]
  let s : ℕ → Set ℝ := fun n =>
    if n = 0 then Iic (0 : ℝ) else Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hmeas : ∀ n, MeasurableSet (s n) := by
    intro n
    dsimp [s]
    split_ifs <;> measurability
  have hfinite : ∀ n, T.π (s n) < ∞ := by
    intro n
    dsimp [s]
    split_ifs with hn
    · rw [hT.measure_Iic_zero]
      exact ENNReal.zero_lt_top
    · apply measure_Icc_lt_top_of_admissible hT (by positivity) ?_
      have hnpos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := Nat.pos_of_ne_zero hn
        exact_mod_cast this
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      nlinarith [hnpos]
  have hspanning : (⋃ n, s n) = Set.univ := by
    ext r
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hr : r ≤ 0
    · refine ⟨0, ?_⟩
      dsimp [s]
      simp [hr]
    · push Not at hr
      obtain ⟨k, hk⟩ := exists_nat_ge (max r (1 / r))
      refine ⟨k + 1, ?_⟩
      have hk_r : r ≤ (k : ℝ) := le_trans (le_max_left _ _) hk
      have hk_inv : 1 / r ≤ (k : ℝ) := le_trans (le_max_right _ _) hk
      dsimp [s]
      have hk2 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
      rw [hk2, Set.mem_Icc]
      constructor
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        have h1 : 1 ≤ (k : ℝ) * r := (div_le_iff₀ hr).mp hk_inv
        nlinarith [hr]
      · linarith
  exact ⟨⟨s, fun _ => Set.mem_univ _, hfinite, hspanning⟩⟩

theorem sigmaFinite_spineMarkMeasure (hT : T.Admissible) : SigmaFinite (spineMarkMeasure T) := by
  have hPi : SigmaFinite T.π := sigmaFinite_pi hT
  have hMu : SigmaFinite (T.π.withDensity ENNReal.ofReal) :=
    SigmaFinite.withDensity_of_ne_top (μ := T.π) (f := ENNReal.ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  have hNu : SigmaFinite (volume.restrict (Icc (0 : ℝ) 1)) := inferInstance
  unfold spineMarkMeasure
  exact inferInstance

theorem sigmaFinite_spinePoissonIntensity (hT : T.Admissible) : SigmaFinite (spinePoissonIntensity T) := by
  have hMark : SigmaFinite (spineMarkMeasure T) := sigmaFinite_spineMarkMeasure hT
  have hTime : SigmaFinite (volume.restrict (Ici (0 : ℝ))) := inferInstance
  unfold spinePoissonIntensity
  change SigmaFinite ((volume.restrict (Ici (0 : ℝ))).prod (spineMarkMeasure T))
  exact inferInstance

/-- The sizes are positive and the marks are in `(0,1)`. -/
theorem ae_spineMarkMeasure (hT : T.Admissible) : ∀ᵐ p ∂spineMarkMeasure T, 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 := by
  have hMu : ∀ᵐ r ∂(T.π.withDensity ENNReal.ofReal), 0 < r :=
    (withDensity_absolutelyContinuous T.π ENNReal.ofReal).ae_le (ae_pos_of_admissible hT)
  have hVolZero : volume ({u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ ¬ (0 < u ∧ u < 1)}) = 0 := by
    have hset : {u : ℝ | u ∈ Icc (0 : ℝ) 1 ∧ ¬ (0 < u ∧ u < 1)} = ({0, 1} : Set ℝ) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h0, h1⟩, hnot⟩
        by_contra hne
        have hne0 : u ≠ 0 := fun h => hne (Or.inl h)
        have hne1 : u ≠ 1 := fun h => hne (Or.inr h)
        exact hnot ⟨lt_of_le_of_ne h0 (Ne.symm hne0), lt_of_le_of_ne h1 hne1⟩
      · rintro (rfl | rfl)
        · constructor <;> norm_num
        · constructor <;> norm_num
    rw [hset]
    have hpair : ({0, 1} : Set ℝ) = ({0} : Set ℝ) ∪ ({1} : Set ℝ) := by
      ext x
      simp [or_comm]
    rw [hpair, measure_union_null_iff]
    exact ⟨Real.volume_singleton, Real.volume_singleton⟩
  have hNu : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), 0 < u ∧ u < 1 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hVolZero] with u hu hmem
    by_contra hnot
    exact hu ⟨hmem, hnot⟩
  rw [spineMarkMeasure, MeasureTheory.Measure.ae_prod_iff_ae_ae (by measurability)]
  filter_upwards [hMu] with r hr
  filter_upwards [hNu] with u hu
  exact ⟨hr, hu.1, hu.2⟩

theorem lintegral_min_spineMarkMeasure_lt_top (hT : T.Admissible) :
    ∫⁻ p, ENNReal.ofReal (min 1 p.1) ∂spineMarkMeasure T < ∞ := by
  have hnu_univ : (volume.restrict (Icc (0 : ℝ) 1)) Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hf_meas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (min (1 : ℝ) p.1))
      ((T.π.withDensity ENNReal.ofReal).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.min measurable_fst)).aemeasurable
  rw [spineMarkMeasure]
  calc
    (∫⁻ p, ENNReal.ofReal (min 1 p.1)
        ∂((T.π.withDensity ENNReal.ofReal).prod (volume.restrict (Icc (0 : ℝ) 1))))
        = ∫⁻ r, ∫⁻ u, ENNReal.ofReal (min 1 r)
            ∂(volume.restrict (Icc (0 : ℝ) 1)) ∂(T.π.withDensity ENNReal.ofReal) := by
          rw [lintegral_prod _ hf_meas]
    _ = ∫⁻ r, ENNReal.ofReal (min 1 r) * (volume.restrict (Icc (0 : ℝ) 1)) Set.univ
          ∂(T.π.withDensity ENNReal.ofReal) := by
          apply lintegral_congr
          intro r
          rw [lintegral_const]
    _ = ∫⁻ r, ENNReal.ofReal (min 1 r)
          ∂(T.π.withDensity ENNReal.ofReal) := by
          simp [hnu_univ]
    _ = ∫⁻ r, ENNReal.ofReal (min 1 r) * ENNReal.ofReal r ∂T.π := by
          simpa only [Pi.mul_apply, mul_comm] using
            lintegral_withDensity_eq_lintegral_mul (μ := T.π)
              (f := fun x : ℝ => ENNReal.ofReal x)
              (g := fun r : ℝ => ENNReal.ofReal (min 1 r))
              ENNReal.measurable_ofReal
              (ENNReal.measurable_ofReal.comp (measurable_const.min measurable_id))
    _ = ∫⁻ r, ENNReal.ofReal (min r (r ^ 2)) ∂T.π := by
          apply lintegral_congr_ae
          filter_upwards [ae_pos_of_admissible hT] with r hr
          rw [mul_comm, ← ENNReal.ofReal_mul hr.le]
          congr 1
          by_cases hr1 : r ≤ 1
          · have hmin1 : min (1 : ℝ) r = r := min_eq_right hr1
            have hmin2 : min r (r ^ 2) = r ^ 2 := min_eq_right (by nlinarith [hr, hr1])
            rw [hmin1, hmin2]
            ring
          · push Not at hr1
            have hmin1 : min (1 : ℝ) r = 1 := min_eq_left hr1.le
            have hmin2 : min r (r ^ 2) = r := min_eq_left (by nlinarith [hr, hr1])
            rw [hmin1, hmin2]
            ring
    _ < ∞ := hT.integrable_min.lintegral_lt_top


private lemma integral_Icc_one_const (c : ℝ) :
    (∫ _u in Icc (0 : ℝ) 1, c) = c := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (μ := volume) zero_le_one]
  rw [intervalIntegral.integral_const]
  norm_num

private lemma integral_Icc_one_sub_exp_mul (a : ℝ) (ha : a ≠ 0) :
    (∫ u in Icc (0 : ℝ) 1, (1 - Real.exp (-(a * u)))) =
      1 - (1 - Real.exp (-a)) / a := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (μ := volume) zero_le_one]
  have hcont : Continuous fun u : ℝ => Real.exp (-(a * u)) := by fun_prop
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable 0 1)]
  have hcomp : (fun u : ℝ => Real.exp (-(a * u))) = (fun u : ℝ => Real.exp ((-a) * u)) := by
    ext u
    ring_nf
  rw [hcomp, intervalIntegral.integral_comp_mul_left (f := Real.exp)
    (a := (0 : ℝ)) (b := 1) (neg_ne_zero.mpr ha)]
  simp only [mul_zero, mul_one, intervalIntegral.integral_const, integral_exp, smul_eq_mul]
  rw [Real.exp_zero]
  field_simp [ha]
  ring

private lemma integrable_min_one_spineMarkMeasure (hT : T.Admissible) :
    Integrable (fun p : ℝ × ℝ => min 1 p.1) (spineMarkMeasure T) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => min 1 p.1) (spineMarkMeasure T) :=
    (continuous_const.min continuous_fst).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[spineMarkMeasure T] (fun p : ℝ × ℝ => min 1 p.1) :=
    (ae_spineMarkMeasure hT).mono fun p hp => le_min zero_le_one hp.1.le
  exact ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr
    (lintegral_min_spineMarkMeasure_lt_top hT)⟩

private lemma integrable_spine_exponent_integrand (hT : T.Admissible) {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf_range : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u ∧ f u ≤ 1) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun p : ℝ × ℝ => 1 - Real.exp (-(q * (f p.2 * p.1))))
      (spineMarkMeasure T) := by
  have hbound_int : Integrable (fun p : ℝ × ℝ => max 1 q * min 1 p.1)
      (spineMarkMeasure T) :=
    (integrable_min_one_spineMarkMeasure hT).const_mul (max 1 q)
  have hg_cont : Continuous (fun p : ℝ × ℝ => 1 - Real.exp (-(q * (f p.2 * p.1)))) := by
    have h1 : Continuous (fun p : ℝ × ℝ => f p.2 * p.1) :=
      (hf_cont.comp continuous_snd).mul continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ => q * (f p.2 * p.1)) := continuous_const.mul h1
    exact continuous_const.sub (Real.continuous_exp.comp h2.neg)
  refine hbound_int.mono' hg_cont.aestronglyMeasurable ?_
  filter_upwards [ae_spineMarkMeasure hT] with p hp
  have hx0 : 0 < p.1 := hp.1
  have hf0 : 0 ≤ f p.2 := (hf_range p.2 ⟨hp.2.1.le, hp.2.2.le⟩).1
  have hf1 : f p.2 ≤ 1 := (hf_range p.2 ⟨hp.2.1.le, hp.2.2.le⟩).2
  have hw0 : 0 ≤ q * (f p.2 * p.1) := mul_nonneg hq (mul_nonneg hf0 hx0.le)
  have hw_le : q * (f p.2 * p.1) ≤ q * p.1 := by
    have h : f p.2 * p.1 ≤ 1 * p.1 := mul_le_mul_of_nonneg_right hf1 hx0.le
    have h' := mul_le_mul_of_nonneg_left h hq
    simpa [mul_assoc] using h'
  have hg0 : 0 ≤ 1 - Real.exp (-(q * (f p.2 * p.1))) := one_sub_exp_neg_nonneg hw0
  have hg_le1 : 1 - Real.exp (-(q * (f p.2 * p.1))) ≤ 1 := by
    have h := Real.exp_pos (-(q * (f p.2 * p.1)))
    linarith
  have hg_le : 1 - Real.exp (-(q * (f p.2 * p.1))) ≤ min 1 (q * p.1) :=
    le_min hg_le1 (one_sub_exp_neg_le.trans hw_le)
  have hmin_le : min 1 (q * p.1) ≤ max 1 q * min 1 p.1 := by
    by_cases hx1 : p.1 ≤ 1
    · calc
        min 1 (q * p.1) ≤ q * p.1 := min_le_right _ _
        _ ≤ max 1 q * p.1 := mul_le_mul_of_nonneg_right (le_max_right 1 q) hx0.le
        _ = max 1 q * min 1 p.1 := by rw [min_eq_right hx1]
    · push Not at hx1
      calc
        min 1 (q * p.1) ≤ 1 := min_le_left _ _
        _ ≤ max 1 q * 1 := by
          have hmax : 1 ≤ max 1 q := le_max_left 1 q
          linarith
        _ = max 1 q * min 1 p.1 := by rw [min_eq_left hx1.le]
  rw [Real.norm_eq_abs, abs_of_nonneg hg0]
  exact hg_le.trans hmin_le

private lemma spineExponent_eq_integral (hT : T.Admissible) {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf_range : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u ∧ f u ≤ 1) {q : ℝ} (hq : 0 ≤ q) :
    spineExponent T f q =
      T.β * q + ∫ r, r * (∫ u in Icc (0 : ℝ) 1,
        (1 - Real.exp (-(q * (f u * r))))) ∂T.π := by
  have hPi : SigmaFinite T.π := sigmaFinite_pi hT
  let g : ℝ × ℝ → ℝ := fun p => 1 - Real.exp (-(q * (f p.2 * p.1)))
  have hg_int : Integrable g (spineMarkMeasure T) :=
    integrable_spine_exponent_integrand hT hf_cont hf_range hq
  have hmain : ∫ p, g p ∂spineMarkMeasure T =
      ∫ r, r * (∫ u in Icc (0 : ℝ) 1,
        (1 - Real.exp (-(q * (f u * r))))) ∂T.π := by
    have hg_int' : Integrable g
        ((T.π.withDensity ENNReal.ofReal).prod (volume.restrict (Icc (0 : ℝ) 1))) := hg_int
    rw [spineMarkMeasure]
    rw [integral_prod g hg_int']
    rw [integral_withDensity_eq_integral_toReal_smul (μ := T.π)
      (f := fun r : ℝ => ENNReal.ofReal r)
      (g := fun r : ℝ => ∫ u, g (r, u) ∂(volume.restrict (Icc (0 : ℝ) 1)))
      ENNReal.measurable_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_pos_of_admissible hT] with r hr
    rw [ENNReal.toReal_ofReal hr.le, smul_eq_mul]
  unfold spineExponent
  rw [hmain]

private lemma integrable_spine_outer (hT : T.Admissible) {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf_range : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u ∧ f u ≤ 1) {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun r : ℝ => r * (∫ u in Icc (0 : ℝ) 1,
      (1 - Real.exp (-(q * (f u * r)))))) T.π := by
  have hPi : SigmaFinite T.π := sigmaFinite_pi hT
  let g : ℝ × ℝ → ℝ := fun p => 1 - Real.exp (-(q * (f p.2 * p.1)))
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun p : ℝ × ℝ => f p.2 * p.1) :=
      (hf_cont.comp continuous_snd).mul continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ => q * (f p.2 * p.1)) := continuous_const.mul h1
    exact continuous_const.sub (Real.continuous_exp.comp h2.neg)
  have hinner_meas : AEStronglyMeasurable
      (fun r : ℝ => ∫ u, g (r, u) ∂(volume.restrict (Icc (0 : ℝ) 1))) T.π :=
    hg_cont.aestronglyMeasurable.integral_prod_right'
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ => r * (∫ u in Icc (0 : ℝ) 1,
        (1 - Real.exp (-(q * (f u * r)))))) T.π := by
    have h := (continuous_id : Continuous fun r : ℝ => r).aestronglyMeasurable.mul hinner_meas
    convert h using 1
    ext r
    rfl
  have hbound_int : Integrable (fun r : ℝ => max 1 q * min r (r ^ 2)) T.π :=
    hT.integrable_min.const_mul (max 1 q)
  refine hbound_int.mono' hmeas ?_
  filter_upwards [ae_pos_of_admissible hT] with r hr
  have hcont_u : Continuous (fun u : ℝ => 1 - Real.exp (-(q * (f u * r)))) := by
    have h1 : Continuous (fun u : ℝ => f u * r) := hf_cont.mul continuous_const
    have h2 : Continuous (fun u : ℝ => q * (f u * r)) := continuous_const.mul h1
    exact continuous_const.sub (Real.continuous_exp.comp h2.neg)
  have hH_nonneg : 0 ≤ ∫ u in Icc (0 : ℝ) 1, (1 - Real.exp (-(q * (f u * r)))) := by
    apply setIntegral_nonneg measurableSet_Icc
    intro u hu
    have hf0 : 0 ≤ f u := (hf_range u hu).1
    exact one_sub_exp_neg_nonneg (mul_nonneg hq (mul_nonneg hf0 hr.le))
  have hH_le : (∫ u in Icc (0 : ℝ) 1, (1 - Real.exp (-(q * (f u * r))))) ≤
      min 1 (q * r) := by
    calc
      (∫ u in Icc (0 : ℝ) 1, (1 - Real.exp (-(q * (f u * r)))))
          ≤ ∫ _u in Icc (0 : ℝ) 1, min 1 (q * r) := by
            apply setIntegral_mono_on
            · exact hcont_u.integrableOn_Icc
            · exact continuous_const.integrableOn_Icc
            · exact measurableSet_Icc
            · intro u hu
              have hf0 : 0 ≤ f u := (hf_range u hu).1
              have hf1 : f u ≤ 1 := (hf_range u hu).2
              have hw0 : 0 ≤ q * (f u * r) := mul_nonneg hq (mul_nonneg hf0 hr.le)
              have hw_le : q * (f u * r) ≤ q * r := by
                have h : f u * r ≤ 1 * r := mul_le_mul_of_nonneg_right hf1 hr.le
                have h' := mul_le_mul_of_nonneg_left h hq
                simpa [mul_assoc] using h'
              exact le_min (by linarith [Real.exp_pos (-(q * (f u * r)))])
                (one_sub_exp_neg_le.trans hw_le)
      _ = min 1 (q * r) := integral_Icc_one_const (min 1 (q * r))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.le hH_nonneg)]
  calc
    r * (∫ u in Icc (0 : ℝ) 1, (1 - Real.exp (-(q * (f u * r)))))
        ≤ r * min 1 (q * r) := mul_le_mul_of_nonneg_left hH_le hr.le
    _ ≤ max 1 q * min r (r ^ 2) := by
        by_cases hr1 : r ≤ 1
        · have hmin : min r (r ^ 2) = r ^ 2 := min_eq_right (by nlinarith [hr, hr1])
          rw [hmin]
          calc
            r * min 1 (q * r) ≤ r * (q * r) := by
              exact mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le
            _ = q * r ^ 2 := by ring
            _ ≤ max 1 q * r ^ 2 :=
              mul_le_mul_of_nonneg_right (le_max_right 1 q) (sq_nonneg r)
        · push Not at hr1
          have hmin : min r (r ^ 2) = r := min_eq_left (by nlinarith [hr, hr1])
          rw [hmin]
          calc
            r * min 1 (q * r) ≤ r * 1 := by
              exact mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le
            _ = r := mul_one r
            _ ≤ max 1 q * r := by
              have hmax : 1 ≤ max 1 q := le_max_left 1 q
              nlinarith [hr]

private lemma hasDerivAt_kernel (v : ℝ) :
    HasDerivAt LevyKernel.kernel (1 - Real.exp (-v)) v := by
  unfold LevyKernel.kernel
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-v)) v := by
    have h := (Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_id v).neg
    simpa only [Function.comp_def, mul_neg, mul_one] using h
  have h2 : HasDerivAt (fun y : ℝ => y) 1 v := hasDerivAt_id v
  have h := (h1.sub_const 1).add h2
  convert h using 1
  ring

private lemma hasDerivAt_psi (hT : T.Admissible) {q : ℝ} (hq : 0 < q) :
    HasDerivAt T.psi (-T.d + T.β * (2 * q) +
      ∫ r, r * (1 - Real.exp (-(q * r))) ∂T.π) q := by
  have hsupp : ∀ᵐ r ∂T.π, 0 ≤ r := (ae_pos_of_admissible hT).mono fun _ hr => hr.le
  have hker_int : Integrable (fun r : ℝ => LevyKernel.kernel (q * r)) T.π :=
    LevyKernel.integrable_kernel_mul hq.le hsupp hT.integrable_min
  let s : Set ℝ := Ioo (q / 2) (2 * q)
  have hs : s ∈ 𝓝 q := Ioo_mem_nhds (by linarith) (by linarith)
  let F : ℝ → ℝ → ℝ := fun lam r => LevyKernel.kernel (lam * r)
  let F' : ℝ → ℝ → ℝ := fun lam r => r * (1 - Real.exp (-(lam * r)))
  let bound : ℝ → ℝ := fun r => max 1 (2 * q) * min r (r ^ 2)
  have hF_meas : ∀ᶠ x in 𝓝 q, AEStronglyMeasurable (F x) T.π := by
    refine Eventually.of_forall fun x => ?_
    have hcont : Continuous (fun r : ℝ => LevyKernel.kernel (x * r)) :=
      LevyKernel.continuous_kernel.comp (continuous_const.mul continuous_id)
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F q) T.π := hker_int
  have hF'_meas : AEStronglyMeasurable (F' q) T.π := by
    have hcont : Continuous (fun r : ℝ => r * (1 - Real.exp (-(q * r)))) := by fun_prop
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ r ∂T.π, ∀ x ∈ s, ‖F' x r‖ ≤ bound r := by
    filter_upwards [ae_pos_of_admissible hT] with r hr
    intro x hx
    have hxpos : 0 < x := lt_trans (half_pos hq) hx.1
    have hxle : x ≤ 2 * q := hx.2.le
    have hxr : 0 ≤ x * r := mul_nonneg hxpos.le hr.le
    have hF'_nonneg : 0 ≤ r * (1 - Real.exp (-(x * r))) :=
      mul_nonneg hr.le (one_sub_exp_neg_nonneg hxr)
    rw [Real.norm_eq_abs, abs_of_nonneg hF'_nonneg]
    change r * (1 - Real.exp (-(x * r))) ≤ max 1 (2 * q) * min r (r ^ 2)
    by_cases hr1 : r ≤ 1
    · have hmin : min r (r ^ 2) = r ^ 2 := min_eq_right (by nlinarith [hr, hr1])
      rw [hmin]
      calc
        r * (1 - Real.exp (-(x * r))) ≤ r * (x * r) :=
          mul_le_mul_of_nonneg_left one_sub_exp_neg_le hr.le
        _ = x * r ^ 2 := by ring
        _ ≤ 2 * q * r ^ 2 :=
          mul_le_mul_of_nonneg_right hxle (sq_nonneg r)
        _ ≤ max 1 (2 * q) * r ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right 1 (2 * q)) (sq_nonneg r)
    · push Not at hr1
      have hmin : min r (r ^ 2) = r := min_eq_left (by nlinarith [hr, hr1])
      rw [hmin]
      calc
        r * (1 - Real.exp (-(x * r))) ≤ r * 1 := by
          apply mul_le_mul_of_nonneg_left _ hr.le
          have := Real.exp_pos (-(x * r))
          linarith
        _ = r := mul_one r
        _ ≤ max 1 (2 * q) * r := by
          have hmax : 1 ≤ max 1 (2 * q) := le_max_left 1 (2 * q)
          nlinarith [hr]
  have hbound_int : Integrable bound T.π :=
    hT.integrable_min.const_mul (max 1 (2 * q))
  have hdiff : ∀ᵐ r ∂T.π, ∀ x ∈ s,
      HasDerivAt (fun lam : ℝ => F lam r) (F' x r) x := by
    refine Eventually.of_forall fun r x _ => ?_
    have hlin : HasDerivAt (fun y : ℝ => y * r) r x := by
      simpa using (hasDerivAt_id x).mul_const r
    have hcomp := (hasDerivAt_kernel (x * r)).comp x hlin
    have hcomp' : HasDerivAt (fun lam : ℝ => LevyKernel.kernel (lam * r))
        (F' x r) x := by
      exact hcomp.congr_deriv (by simp only [F']; ring)
    simpa only [F] using hcomp'
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := T.π) (𝕜 := ℝ) (E := ℝ) (F := F) (F' := F')
    (x₀ := q) (s := s) (bound := bound)
    hs hF_meas hF_int hF'_meas hbound hbound_int hdiff
  have hpoly : HasDerivAt (fun lam : ℝ => -T.d * lam + T.β * lam ^ 2)
      (-T.d + T.β * (2 * q)) q := by
    have h1 : HasDerivAt (fun lam : ℝ => -T.d * lam) (-T.d) q := by
      simpa using (hasDerivAt_id q).const_mul (-T.d)
    have h2 : HasDerivAt (fun lam : ℝ => lam ^ 2) (2 * q) q := by
      simpa using hasDerivAt_pow 2 q
    exact h1.add (h2.const_mul T.β)
  have htmp := hpoly.add hderiv.2
  have hpsi : HasDerivAt (fun lam : ℝ =>
      -T.d * lam + T.β * lam ^ 2 + ∫ r, LevyKernel.kernel (lam * r) ∂T.π)
      (-T.d + T.β * (2 * q) +
        ∫ r, r * (1 - Real.exp (-(q * r))) ∂T.π) q := by
    have hfun : (fun lam : ℝ => -T.d * lam + T.β * lam ^ 2 +
        ∫ r, LevyKernel.kernel (lam * r) ∂T.π) =
        (fun lam : ℝ => (-T.d * lam + T.β * lam ^ 2) +
          ∫ r, F lam r ∂T.π) := by
      ext lam
      rfl
    rw [hfun]
    convert htmp using 1
  change HasDerivAt (fun lam : ℝ => -T.d * lam + T.β * lam ^ 2 +
    ∫ r, LevyKernel.kernel (lam * r) ∂T.π)
    (-T.d + T.β * (2 * q) + ∫ r, r * (1 - Real.exp (-(q * r))) ∂T.π) q
  exact hpsi

theorem spineExponent_one (hT : T.Admissible) {q : ℝ} (hq : 0 < q) :
    spineExponent T (fun _ => 1) q = deriv T.psi q + T.d - T.β * q := by
  have hf_range : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (fun _ : ℝ => (1 : ℝ)) u ∧
      (fun _ : ℝ => (1 : ℝ)) u ≤ 1 := fun _ _ => ⟨zero_le_one, le_rfl⟩
  calc
    spineExponent T (fun _ => 1) q
        = T.β * q + ∫ r, r * (∫ u in Icc (0 : ℝ) 1,
            (1 - Real.exp (-(q * ((fun _ : ℝ => (1 : ℝ)) u * r))))) ∂T.π :=
          spineExponent_eq_integral hT continuous_const hf_range hq.le
    _ = T.β * q + ∫ r, r * (1 - Real.exp (-(q * r))) ∂T.π := by
          congr 1
          apply integral_congr_ae
          filter_upwards
          intro r
          simp only [one_mul]
          rw [integral_Icc_one_const]
    _ = deriv T.psi q + T.d - T.β * q := by
          rw [(hasDerivAt_psi hT hq).deriv]
          ring

theorem spineExponent_id (hT : T.Admissible) {q : ℝ} (hq : 0 < q) :
    spineExponent T (fun u => u) q = T.psi q / q + T.d := by
  have hf_range : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (fun u : ℝ => u) u ∧
      (fun u : ℝ => u) u ≤ 1 := fun u hu => ⟨hu.1, hu.2⟩
  calc
    spineExponent T (fun u => u) q
        = T.β * q + ∫ r, r * (∫ u in Icc (0 : ℝ) 1,
            (1 - Real.exp (-(q * (u * r))))) ∂T.π :=
          spineExponent_eq_integral hT continuous_id hf_range hq.le
    _ = T.β * q + ∫ r, LevyKernel.kernel (q * r) / q ∂T.π := by
          congr 1
          apply integral_congr_ae
          filter_upwards [ae_pos_of_admissible hT] with r hr
          have hqr : q * r ≠ 0 := ne_of_gt (mul_pos hq hr)
          have harg : (fun u : ℝ => 1 - Real.exp (-(q * (u * r)))) =
              fun u : ℝ => 1 - Real.exp (-((q * r) * u)) := by
            ext u
            ring_nf
          rw [harg, integral_Icc_one_sub_exp_mul (q * r) hqr]
          field_simp [ne_of_gt hq, ne_of_gt hr]
          unfold LevyKernel.kernel
          ring
    _ = T.β * q + (∫ r, LevyKernel.kernel (q * r) ∂T.π) / q := by
          congr 1
          rw [integral_div]
    _ = T.psi q / q + T.d := by
          unfold LevyTriple.psi LaplaceExponent.tripletExponent LaplaceExponent.jumpPart
          field_simp [ne_of_gt hq]
          ring


private lemma integral_Icc_const {a b c : ℝ} (hab : a ≤ b) :
    (∫ _u in Icc a b, c) = (b - a) * c := by
  rw [setIntegral_const, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

private lemma integral_Icc_eq_interval (f : ℝ → ℝ) :
    (∫ u in Icc (0 : ℝ) 1, f u) = ∫ u in (0 : ℝ)..1, f u := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le (μ := volume) zero_le_one).symm

private lemma integral_Icc_min_fold (G : ℝ → ℝ) (hG : Continuous G) :
    (∫ u in Icc (0 : ℝ) 1, G (min u (1 - u))) =
      ∫ w in Icc (0 : ℝ) 1, G (w / 2) := by
  rw [integral_Icc_eq_interval, integral_Icc_eq_interval]
  have hcont_min : Continuous fun u : ℝ => G (min u (1 - u)) :=
    hG.comp (continuous_id.min (continuous_const.sub continuous_id))
  have hsplit : (∫ u in (0 : ℝ)..1, G (min u (1 - u))) =
      (∫ u in (0 : ℝ)..(1 / 2), G (min u (1 - u))) +
        ∫ u in (1 / 2 : ℝ)..1, G (min u (1 - u)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_min.intervalIntegrable 0 (1 / 2))
      (hcont_min.intervalIntegrable (1 / 2) 1)]
  have hleft : (∫ u in (0 : ℝ)..(1 / 2), G (min u (1 - u))) =
      ∫ u in (0 : ℝ)..(1 / 2), G u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [show Set.uIcc (0 : ℝ) (1 / 2) = Icc (0 : ℝ) (1 / 2) from
      Set.uIcc_of_le (by norm_num)] at hu
    have hmin : min u (1 - u) = u := min_eq_left (by linarith [hu.2])
    dsimp only
    rw [hmin]
  have hright : (∫ u in (1 / 2 : ℝ)..1, G (min u (1 - u))) =
      ∫ u in (1 / 2 : ℝ)..1, G (1 - u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [show Set.uIcc (1 / 2 : ℝ) 1 = Icc (1 / 2 : ℝ) 1 from
      Set.uIcc_of_le (by norm_num)] at hu
    have hmin : min u (1 - u) = 1 - u := min_eq_right (by linarith [hu.1])
    dsimp only
    rw [hmin]
  have hsub : (∫ u in (1 / 2 : ℝ)..1, G (1 - u)) =
      ∫ u in (0 : ℝ)..(1 / 2), G u := by
    have h := intervalIntegral.integral_comp_sub_left (f := G)
      (a := (1 / 2 : ℝ)) (b := 1) (d := 1)
    rw [show (1 : ℝ) - 1 = 0 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    exact h
  have hscale : (∫ w in (0 : ℝ)..1, G (w / 2)) =
      2 * ∫ u in (0 : ℝ)..(1 / 2), G u := by
    rw [intervalIntegral.integral_comp_div (f := G) (a := (0 : ℝ)) (b := 1)
      (c := 2) (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num [smul_eq_mul]
  calc
    ∫ u in (0 : ℝ)..1, G (min u (1 - u))
        = (∫ u in (0 : ℝ)..(1 / 2), G u) + ∫ u in (0 : ℝ)..(1 / 2), G u := by
          rw [hsplit, hleft, hright, hsub]
    _ = 2 * ∫ u in (0 : ℝ)..(1 / 2), G u := by ring
    _ = ∫ w in (0 : ℝ)..1, G (w / 2) := hscale.symm

private lemma quarter_one_sub_exp_le {w : ℝ} (hw : 0 ≤ w) :
    (1 - Real.exp (-w)) / 4 ≤ 1 - Real.exp (-(w / 4)) := by
  let a : ℝ := Real.exp (-(w / 4))
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have ha4 : a ^ 4 = Real.exp (-w) := by
    calc
      a ^ 4 = Real.exp ((4 : ℕ) * (-(w / 4))) := by
        rw [show a = Real.exp (-(w / 4)) from rfl, Real.exp_nat_mul]
      _ = Real.exp (-w) := by
        congr 1
        ring
  have hpoly : 1 - a ^ 4 = (1 - a) * (1 + a + a ^ 2 + a ^ 3) := by ring
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
  have ha3 : a ^ 3 ≤ 1 := pow_le_one₀ ha0 ha1
  have hsum_le : 1 + a + a ^ 2 + a ^ 3 ≤ 4 := by linarith
  have h1ma : 0 ≤ 1 - a := by linarith
  calc
    (1 - Real.exp (-w)) / 4 = (1 - a ^ 4) / 4 := by rw [ha4]
    _ = (1 - a) * (1 + a + a ^ 2 + a ^ 3) / 4 := by rw [hpoly]
    _ ≤ (1 - a) * 4 / 4 := by
        have := mul_le_mul_of_nonneg_left hsum_le h1ma
        linarith
    _ = 1 - a := by ring

private lemma one_sub_exp_le_eight_integral_min {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    1 - Real.exp (-(q * r)) ≤
      8 * ∫ u in Icc (0 : ℝ) 1,
        (1 - Real.exp (-(q * (min u (1 - u) * r)))) := by
  let w : ℝ := q * r
  have hw : 0 < w := mul_pos hq hr
  let H : ℝ → ℝ := fun u => 1 - Real.exp (-(q * (min u (1 - u) * r)))
  have hH_cont : Continuous H := by fun_prop
  have hsub : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Icc (0 : ℝ) 1 := by
    intro u hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hH_nonneg : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] H := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hmin0 : 0 ≤ min u (1 - u) := le_min hu.1 (by linarith [hu.2])
    exact one_sub_exp_neg_nonneg (mul_nonneg hq.le (mul_nonneg hmin0 hr.le))
  have hle_big : (∫ u in Icc (1 / 4 : ℝ) (3 / 4), H u) ≤
      ∫ u in Icc (0 : ℝ) 1, H u :=
    setIntegral_mono_set hH_cont.integrableOn_Icc hH_nonneg
      (Eventually.of_forall fun u hu => hsub hu)
  have hlow : (∫ u in Icc (1 / 4 : ℝ) (3 / 4), (1 - Real.exp (-(w / 4)))) ≤
      ∫ u in Icc (1 / 4 : ℝ) (3 / 4), H u := by
    apply setIntegral_mono_on
    · exact continuous_const.integrableOn_Icc
    · exact hH_cont.integrableOn_Icc
    · exact measurableSet_Icc
    · intro u hu
      have hmin_ge : (1 / 4 : ℝ) ≤ min u (1 - u) :=
        le_min (by linarith [hu.1]) (by linarith [hu.2])
      have harg_ge : w / 4 ≤ q * (min u (1 - u) * r) := by
        have h := mul_le_mul_of_nonneg_left hmin_ge (le_of_lt hw)
        calc
          w / 4 = w * (1 / 4) := by ring
          _ ≤ w * min u (1 - u) := h
          _ = q * (min u (1 - u) * r) := by dsimp [w]; ring
      have hexp_le : Real.exp (-(q * (min u (1 - u) * r))) ≤
          Real.exp (-(w / 4)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
  have hconst : (∫ _u in Icc (1 / 4 : ℝ) (3 / 4), (1 - Real.exp (-(w / 4)))) =
      (1 / 2) * (1 - Real.exp (-(w / 4))) := by
    rw [integral_Icc_const (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)]
    norm_num
  have hquarter : (1 - Real.exp (-w)) / 4 ≤ 1 - Real.exp (-(w / 4)) :=
    quarter_one_sub_exp_le (le_of_lt hw)
  have hmain : (1 - Real.exp (-w)) / 8 ≤ ∫ u in Icc (0 : ℝ) 1, H u := by
    have hstep : (1 - Real.exp (-w)) / 8 ≤
        (1 / 2) * (1 - Real.exp (-(w / 4))) := by
      have := mul_le_mul_of_nonneg_left hquarter (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    rw [← hconst] at hstep
    exact hstep.trans (hlow.trans hle_big)
  have hmul := mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ 8)
  have h8 : 8 * ((1 - Real.exp (-w)) / 8) = 1 - Real.exp (-w) := by ring
  rw [h8] at hmul
  simpa [H, w] using hmul

theorem spineExponent_min (hT : T.Admissible) {q : ℝ} (hq : 0 < q) :
    spineExponent T (fun u => min u (1 - u)) q = T.psi (q / 2) / (q / 2) + T.d + T.β * q / 2 := by
  have hf_cont : Continuous fun u : ℝ => min u (1 - u) := by fun_prop
  have hf_range : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (fun u : ℝ => min u (1 - u)) u ∧
      (fun u : ℝ => min u (1 - u)) u ≤ 1 := by
    intro u hu
    exact ⟨le_min hu.1 (by linarith [hu.2]), (min_le_left _ _).trans hu.2⟩
  calc
    spineExponent T (fun u => min u (1 - u)) q
        = T.β * q + ∫ r, r * (∫ u in Icc (0 : ℝ) 1,
            (1 - Real.exp (-(q * (min u (1 - u) * r))))) ∂T.π :=
          spineExponent_eq_integral hT hf_cont hf_range hq.le
    _ = T.β * q + ∫ r, r * (∫ w in Icc (0 : ℝ) 1,
            (1 - Real.exp (-((q / 2) * (w * r))))) ∂T.π := by
          congr 1
          apply integral_congr_ae
          filter_upwards with r
          congr 1
          have hG : Continuous fun v : ℝ => 1 - Real.exp (-(q * (v * r))) := by fun_prop
          rw [integral_Icc_min_fold (fun v : ℝ => 1 - Real.exp (-(q * (v * r)))) hG]
          apply integral_congr_ae
          filter_upwards with w
          ring_nf
    _ = T.β * q + (spineExponent T (fun u => u) (q / 2) - T.β * (q / 2)) := by
          congr 1
          have hid : spineExponent T (fun u => u) (q / 2) =
              T.β * (q / 2) + ∫ r, r * (∫ w in Icc (0 : ℝ) 1,
                (1 - Real.exp (-((q / 2) * (w * r))))) ∂T.π :=
            spineExponent_eq_integral hT continuous_id (fun u hu => ⟨hu.1, hu.2⟩)
              (by linarith : 0 ≤ q / 2)
          rw [hid]
          ring
    _ = T.psi (q / 2) / (q / 2) + T.d + T.β * q / 2 := by
          rw [spineExponent_id hT (half_pos hq)]
          ring

theorem spineExponent_mul (hT : T.Admissible) {q : ℝ} (hq : 0 < q) :
    spineExponent T (fun u => u * (1 - u)) q = spineLabelLaplaceIntegral T q + T.β * q := by
  have hf_range : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (fun u : ℝ => u * (1 - u)) u ∧
      (fun u : ℝ => u * (1 - u)) u ≤ 1 := by
    intro u hu
    have h0 : 0 ≤ u := hu.1
    have h1 : u ≤ 1 := hu.2
    refine ⟨mul_nonneg h0 (by linarith), ?_⟩
    have hsq : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith [h0, h1]
  have hcont : Continuous fun u : ℝ => u * (1 - u) := by fun_prop
  calc
    spineExponent T (fun u => u * (1 - u)) q
        = T.β * q + ∫ r, r * (∫ u in Icc (0 : ℝ) 1,
            (1 - Real.exp (-(q * (u * (1 - u) * r))))) ∂T.π :=
          spineExponent_eq_integral hT hcont hf_range hq.le
    _ = T.β * q + ∫ x, x * (∫ u in Icc (0 : ℝ) 1,
          (1 - Real.exp (-q * u * (1 - u) * x))) ∂T.π := by
          congr 1
          apply integral_congr_ae
          filter_upwards with r
          congr 1
          apply integral_congr_ae
          filter_upwards with u
          ring_nf
    _ = spineLabelLaplaceIntegral T q + T.β * q := by
          unfold spineLabelLaplaceIntegral
          ring

theorem spineExponent_min_pos (hT : T.Admissible) {q : ℝ} (hq : 0 < q) :
    0 < spineExponent T (fun u => min u (1 - u)) q := by
  let f : ℝ → ℝ := fun u => min u (1 - u)
  let g : ℝ × ℝ → ℝ := fun p => 1 - Real.exp (-(q * (f p.2 * p.1)))
  have hf_cont : Continuous f := by fun_prop
  have hf_range : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u ∧ f u ≤ 1 := by
    intro u hu
    exact ⟨le_min hu.1 (by linarith [hu.2]), (min_le_left _ _).trans hu.2⟩
  have hg_int : Integrable g (spineMarkMeasure T) :=
    integrable_spine_exponent_integrand hT hf_cont hf_range hq.le
  by_cases hβ : 0 < T.β
  · have hnonneg : 0 ≤ ∫ p, g p ∂spineMarkMeasure T :=
      integral_nonneg_of_ae (by
        filter_upwards [ae_spineMarkMeasure hT] with p hp
        have hf0 : 0 ≤ f p.2 := (hf_range p.2 ⟨hp.2.1.le, hp.2.2.le⟩).1
        exact one_sub_exp_neg_nonneg (mul_nonneg hq.le (mul_nonneg hf0 hp.1.le)))
    unfold spineExponent
    dsimp only [f, g] at hnonneg ⊢
    have hβq : 0 < T.β * q := mul_pos hβ hq
    linarith
  · have hβ0 : T.β = 0 := le_antisymm (not_lt.mp hβ) hT.beta_nonneg
    have hpi_ne : T.π ≠ 0 := by
      intro hzero
      have hinf := hT.infinite_variation
      rcases hinf with hpos | hinfty
      · linarith
      · rw [hzero] at hinfty
        simp at hinfty
    have hMu_ne : T.π.withDensity ENNReal.ofReal ≠ 0 := by
      intro hzero
      have hae : (fun r : ℝ => ENNReal.ofReal r) =ᵐ[T.π] 0 :=
        (withDensity_eq_zero_iff ENNReal.measurable_ofReal.aemeasurable).mp hzero
      have hfalse : ∀ᵐ r ∂T.π, False := by
        filter_upwards [ae_pos_of_admissible hT, hae] with r hr h0
        exact (ENNReal.ofReal_ne_zero_iff.mpr hr) h0
      have huniv : T.π Set.univ = 0 := by
        simpa using (ae_iff.mp hfalse)
      exact hpi_ne (MeasureTheory.Measure.measure_univ_eq_zero.mp huniv)
    have hnu_univ : (volume.restrict (Icc (0 : ℝ) 1)) Set.univ = 1 := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      norm_num
    have hmark_ne : spineMarkMeasure T ≠ 0 := by
      intro hzero
      have huniv0 : (spineMarkMeasure T) Set.univ = 0 := MeasureTheory.Measure.measure_univ_eq_zero.mpr hzero
      unfold spineMarkMeasure at huniv0
      rw [← Set.univ_prod_univ, Measure.prod_prod, hnu_univ, mul_one] at huniv0
      exact hMu_ne (MeasureTheory.Measure.measure_univ_eq_zero.mp huniv0)
    have hg_nonneg_ae : 0 ≤ᵐ[spineMarkMeasure T] g := by
      filter_upwards [ae_spineMarkMeasure hT] with p hp
      have hf0 : 0 ≤ f p.2 := (hf_range p.2 ⟨hp.2.1.le, hp.2.2.le⟩).1
      exact one_sub_exp_neg_nonneg (mul_nonneg hq.le (mul_nonneg hf0 hp.1.le))
    have hg_pos_ae : ∀ᵐ p ∂spineMarkMeasure T, 0 < g p := by
      filter_upwards [ae_spineMarkMeasure hT] with p hp
      have hmin_pos : 0 < f p.2 := by
        dsimp [f]
        exact lt_min hp.2.1 (by linarith [hp.2.2])
      have hw_pos : 0 < q * (f p.2 * p.1) := mul_pos hq (mul_pos hmin_pos hp.1)
      have hexp_lt : Real.exp (-(q * (f p.2 * p.1))) < 1 := by
        rw [Real.exp_lt_one_iff]
        linarith
      dsimp [g]
      linarith
    have hnull_compl : (spineMarkMeasure T) (Function.support g)ᶜ = 0 := by
      apply measure_mono_null ?_ (ae_iff.mp hg_pos_ae)
      intro p hp
      have hp0 : g p = 0 := by simpa [Function.mem_support] using hp
      simp [hp0]
    have hsupp_meas : MeasurableSet (Function.support g) := by
      have hg_cont : Continuous g := by
        dsimp [g]
        have h1 : Continuous (fun p : ℝ × ℝ => f p.2 * p.1) :=
          (hf_cont.comp continuous_snd).mul continuous_fst
        exact continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul h1).neg)
      exact hg_cont.stronglyMeasurable.measurableSet_support
    have hsupp_pos : 0 < (spineMarkMeasure T) (Function.support g) := by
      have huniv_ne : (spineMarkMeasure T) Set.univ ≠ 0 := by
        intro h0
        exact hmark_ne (MeasureTheory.Measure.measure_univ_eq_zero.mp h0)
      have hadd := measure_add_measure_compl (μ := spineMarkMeasure T) hsupp_meas
      rw [hnull_compl, add_zero] at hadd
      rw [hadd]
      exact pos_iff_ne_zero.mpr huniv_ne
    have hpos_int : 0 < ∫ p, g p ∂spineMarkMeasure T :=
      (integral_pos_iff_support_of_nonneg_ae hg_nonneg_ae hg_int).mpr hsupp_pos
    unfold spineExponent
    dsimp only [f, g] at hpos_int
    rw [hβ0, zero_mul, zero_add]
    exact hpos_int

theorem tendsto_spineExponent_min (hT : T.Admissible) :
    Tendsto (spineExponent T fun u => min u (1 - u)) atTop atTop := by
  have hsupp : ∀ᵐ r ∂T.π, 0 ≤ r := (ae_pos_of_admissible hT).mono fun _ hr => hr.le
  have hpsi_tendsto : Tendsto (fun l : ℝ => T.psi l / l) atTop atTop := by
    simpa [LevyTriple.psi] using
      LaplaceLinearGrowth.tendsto_tripletExponent_div_atTop hsupp hT.integrable_min T.d
        hT.beta_nonneg hT.infinite_variation
  have hcomp : Tendsto (fun q : ℝ => T.psi (q / 2) / (q / 2)) atTop atTop :=
    hpsi_tendsto.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hshift : Tendsto (fun q : ℝ => T.psi (q / 2) / (q / 2) - |T.d|) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-|T.d|) hcomp
  apply tendsto_atTop_mono' atTop ?_ hshift
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  rw [spineExponent_min hT hq]
  have hβ : 0 ≤ T.β * q / 2 := by
    have := hT.beta_nonneg
    positivity
  linarith [neg_abs_le T.d]

/-- The exponent of the sum of the sizes is at most eight times that of the sum of the shorter sides. -/
theorem spineExponent_one_le (hT : T.Admissible) {q : ℝ} (hq : 0 ≤ q) :
    spineExponent T (fun _ => 1) q ≤ 8 * spineExponent T (fun u => min u (1 - u)) q := by
  by_cases hq0 : q = 0
  · subst q
    simp [spineExponent]
  · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    let f1 : ℝ → ℝ := fun _ => 1
    let fmin : ℝ → ℝ := fun u => min u (1 - u)
    have hf1_range : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f1 u ∧ f1 u ≤ 1 :=
      fun _ _ => ⟨zero_le_one, le_rfl⟩
    have hfmin_cont : Continuous fmin := by fun_prop
    have hfmin_range : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ fmin u ∧ fmin u ≤ 1 := by
      intro u hu
      exact ⟨le_min hu.1 (by linarith [hu.2]), (min_le_left _ _).trans hu.2⟩
    have h1eq : spineExponent T f1 q = T.β * q +
        ∫ r, r * (∫ u in Icc (0 : ℝ) 1,
          (1 - Real.exp (-(q * (f1 u * r))))) ∂T.π :=
      spineExponent_eq_integral hT (f := f1) continuous_const hf1_range hq
    have hmineq : spineExponent T fmin q = T.β * q +
        ∫ r, r * (∫ u in Icc (0 : ℝ) 1,
          (1 - Real.exp (-(q * (fmin u * r))))) ∂T.π :=
      spineExponent_eq_integral hT (f := fmin) hfmin_cont hfmin_range hq
    have hJ1_int : Integrable (fun r : ℝ => r * (∫ u in Icc (0 : ℝ) 1,
        (1 - Real.exp (-(q * (f1 u * r)))))) T.π :=
      integrable_spine_outer hT (f := f1) continuous_const hf1_range hq
    have hJmin_int : Integrable (fun r : ℝ => r * (∫ u in Icc (0 : ℝ) 1,
        (1 - Real.exp (-(q * (fmin u * r)))))) T.π :=
      integrable_spine_outer hT (f := fmin) hfmin_cont hfmin_range hq
    have hJle : (∫ r, r * (∫ u in Icc (0 : ℝ) 1,
        (1 - Real.exp (-(q * (f1 u * r))))) ∂T.π) ≤
        8 * ∫ r, r * (∫ u in Icc (0 : ℝ) 1,
        (1 - Real.exp (-(q * (fmin u * r))))) ∂T.π := by
      rw [← integral_const_mul]
      apply integral_mono_ae hJ1_int (hJmin_int.const_mul 8) ?_
      filter_upwards [ae_pos_of_admissible hT] with r hr
      have hinner1 : (∫ u in Icc (0 : ℝ) 1,
          (1 - Real.exp (-(q * (f1 u * r))))) = 1 - Real.exp (-(q * r)) := by
        simp only [f1, one_mul]
        rw [integral_Icc_one_const]
      have hinner_min : 1 - Real.exp (-(q * r)) ≤
          8 * ∫ u in Icc (0 : ℝ) 1,
            (1 - Real.exp (-(q * (fmin u * r)))) :=
        one_sub_exp_le_eight_integral_min hqpos hr
      rw [hinner1]
      calc
        r * (1 - Real.exp (-(q * r)))
            ≤ r * (8 * ∫ u in Icc (0 : ℝ) 1,
                (1 - Real.exp (-(q * (fmin u * r))))) :=
              mul_le_mul_of_nonneg_left hinner_min hr.le
        _ = 8 * (r * ∫ u in Icc (0 : ℝ) 1,
                (1 - Real.exp (-(q * (fmin u * r))))) := by ring
    rw [h1eq, hmineq]
    have hdrift : 0 ≤ T.β * q := mul_nonneg hT.beta_nonneg hq
    nlinarith [hJle, hdrift]

end LevyMaps
