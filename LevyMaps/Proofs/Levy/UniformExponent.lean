module

public import LevyMaps.Proofs.Levy.CharFun
public import LevyMaps.Proofs.Levy.Inversion
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Characteristic exponents when the transition densities converge
-/

@[expose] public section

namespace LevyMaps

open Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal BigOperators ENNReal

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
  {X' : Ω' → DLoc}


/-! ## Auxiliary lemmas -/

private lemma ae_pos_of_measure_Iic_zero {μ : Measure ℝ} (h : μ (Set.Iic 0) = 0) :
    ∀ᵐ r ∂μ, 0 < r := by
  rw [ae_iff]
  have hset : {r : ℝ | ¬ 0 < r} = Set.Iic 0 := by
    ext r
    simp
  rw [hset, h]

private lemma ae_pos_of_admissible {T : LevyTriple} (hT : T.Admissible) :
    ∀ᵐ r ∂T.π, 0 < r :=
  ae_pos_of_measure_Iic_zero hT.measure_Iic_zero

private lemma charExponent_zero' (T : LevyTriple) : T.charExponent 0 = 0 := by
  simp [LevyTriple.charExponent]

private lemma norm_charExponent_kernel_le (u r : ℝ) (hr : 0 ≤ r) :
    ‖Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (u : ℂ) * (r : ℂ)‖ ≤
      3 * (1 + u ^ 2) * min r (r ^ 2) := by
  let w : ℂ := Complex.I * (u : ℂ) * (r : ℂ)
  have hwre : w.re = 0 := by
    simp [w, Complex.mul_re]
  have hw_norm : ‖w‖ = |u| * r := by
    simp [w, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hEq : Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (u : ℂ) * (r : ℂ) = Complex.exp w - 1 - w := by
    simp [w]
  rw [hEq]
  by_cases hwle : ‖w‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_sub_id_le hwle
    have hw2 : ‖w‖ ^ 2 = u ^ 2 * r ^ 2 := by
      rw [hw_norm, mul_pow, sq_abs]
    have hle : u ^ 2 * r ^ 2 ≤ (1 + u ^ 2) * min r (r ^ 2) := by
      by_cases hr1 : r ≤ 1
      · have hmin : min r (r ^ 2) = r ^ 2 := min_eq_right (by nlinarith [hr])
        rw [hmin]
        nlinarith [sq_nonneg u, sq_nonneg r]
      · push Not at hr1
        have hmin : min r (r ^ 2) = r := min_eq_left (by nlinarith [hr, hr1])
        rw [hmin]
        have hu2r2 : u ^ 2 * r ^ 2 ≤ 1 := by
          have hle1 : |u| * r ≤ 1 := by simpa [hw_norm] using hwle
          have hsq : (|u| * r) ^ 2 ≤ 1 := by
            nlinarith [mul_nonneg (abs_nonneg u) hr, hle1]
          have heq : u ^ 2 * r ^ 2 = (|u| * r) ^ 2 := by rw [mul_pow, sq_abs]
          rwa [heq]
        have h1 : (1 : ℝ) ≤ (1 + u ^ 2) * r := by nlinarith [sq_nonneg u, hr1]
        linarith
    calc
      ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 := h
      _ = u ^ 2 * r ^ 2 := hw2
      _ ≤ (1 + u ^ 2) * min r (r ^ 2) := hle
      _ ≤ 3 * (1 + u ^ 2) * min r (r ^ 2) := by
        have hnn : 0 ≤ (1 + u ^ 2) * min r (r ^ 2) := by
          have hmin : 0 ≤ min r (r ^ 2) := le_min hr (sq_nonneg r)
          positivity
        nlinarith
  · push Not at hwle
    have hexp_w : ‖Complex.exp w‖ = 1 := by
      rw [Complex.norm_exp, hwre, Real.exp_zero]
    have htri : ‖Complex.exp w - 1 - w‖ ≤ 2 + ‖w‖ := by
      calc
        ‖Complex.exp w - 1 - w‖ ≤ ‖Complex.exp w - 1‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ (‖Complex.exp w‖ + 1) + ‖w‖ := by
              have hsub := norm_sub_le (Complex.exp w) (1 : ℂ)
              simpa [norm_one] using add_le_add_right hsub ‖w‖
        _ = 2 + ‖w‖ := by rw [hexp_w]; norm_num
    have hwpos : 1 < |u| * r := by simpa [hw_norm] using hwle
    have hmin_nonneg : 0 ≤ min r (r ^ 2) := le_min hr (sq_nonneg r)
    by_cases hr1 : r ≤ 1
    · have hmin : min r (r ^ 2) = r ^ 2 := min_eq_right (by nlinarith [hr])
      rw [hmin]
      have h1 : 2 + |u| * r ≤ 3 * |u| * r := by nlinarith [hwpos]
      have h2 : |u| * r ≤ u ^ 2 * r ^ 2 := by
        have hsq : u ^ 2 * r ^ 2 = (|u| * r) ^ 2 := by rw [mul_pow, sq_abs]
        rw [hsq]
        nlinarith [hwpos]
      have h3 : u ^ 2 * r ^ 2 ≤ (1 + u ^ 2) * r ^ 2 := by
        nlinarith [sq_nonneg u, sq_nonneg r]
      rw [hw_norm] at htri
      nlinarith
    · push Not at hr1
      have hmin : min r (r ^ 2) = r := min_eq_left (by nlinarith [hr, hr1])
      rw [hmin]
      rw [hw_norm] at htri
      have h1 : 2 + |u| * r ≤ (2 + |u|) * r := by nlinarith [hr1]
      have h2 : 2 + |u| ≤ 3 * (1 + u ^ 2) := by
        have hu1 : |u| ≤ 1 + u ^ 2 := by
          by_cases h : |u| ≤ 1
          · nlinarith [sq_nonneg u]
          · push Not at h
            have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
            nlinarith [h, hsq]
        nlinarith [sq_nonneg u, hu1]
      have h2r : (2 + |u|) * r ≤ 3 * (1 + u ^ 2) * r :=
        mul_le_mul_of_nonneg_right h2 hr
      linarith

private lemma integrable_charExponent_kernel (T : LevyTriple) (hT : T.Admissible) (u : ℝ) :
    Integrable (fun r : ℝ => Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (u : ℂ) * (r : ℂ)) T.π := by
  refine (hT.integrable_min.const_mul (3 * (1 + u ^ 2))).mono' ?_ ?_
  · have hcont : Continuous (fun r : ℝ => Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
        Complex.I * (u : ℂ) * (r : ℂ)) := by fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_pos_of_admissible hT] with r hr
    have h := norm_charExponent_kernel_le u r hr.le
    have hmin : 0 ≤ min r (r ^ 2) := le_min hr.le (sq_nonneg r)
    have hnn : 0 ≤ 3 * (1 + u ^ 2) * min r (r ^ 2) := by positivity
    simpa [Real.norm_eq_abs] using h

private lemma continuous_charExponent' (T : LevyTriple) (hT : T.Admissible) :
    Continuous T.charExponent := by
  unfold LevyTriple.charExponent
  have hpoly : Continuous fun u : ℝ => Complex.I * (T.d : ℂ) * (u : ℂ) -
      (T.β : ℂ) * (u : ℂ) ^ 2 := by fun_prop
  have hint : Continuous fun u : ℝ => ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) -
      1 - Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π := by
    rw [continuous_iff_continuousAt]
    intro u0
    set R : ℝ := max 1 (|u0| + 1) with hRdef
    have hR : 1 ≤ R := le_max_left _ _
    have hF_meas : ∀ᶠ u : ℝ in 𝓝 u0,
        AEStronglyMeasurable (fun r : ℝ => Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
          Complex.I * (u : ℂ) * (r : ℂ)) T.π := by
      refine Eventually.of_forall fun u => ?_
      have hcont : Continuous (fun r : ℝ => Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
          Complex.I * (u : ℂ) * (r : ℂ)) := by fun_prop
      exact hcont.aestronglyMeasurable
    have hbound : ∀ᶠ u : ℝ in 𝓝 u0, ∀ᵐ r : ℝ ∂T.π,
        ‖Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
          Complex.I * (u : ℂ) * (r : ℂ)‖ ≤ 3 * (1 + R ^ 2) * min r (r ^ 2) := by
      have hnear : ∀ᶠ u : ℝ in 𝓝 u0, |u| < |u0| + 1 := by
        have hmem : Set.Iio (|u0| + 1) ∈ 𝓝 |u0| := Iio_mem_nhds (by linarith)
        simpa using (continuous_abs.tendsto u0).eventually hmem
      filter_upwards [hnear] with u hu
      filter_upwards [ae_pos_of_admissible hT] with r hr
      have hRbound : |u| ≤ R := by
        calc
          |u| ≤ |u0| + 1 := hu.le
          _ ≤ R := le_max_right _ _
      have hker := norm_charExponent_kernel_le u r hr.le
      have hmin : 0 ≤ min r (r ^ 2) := le_min hr.le (sq_nonneg r)
      have hsq : u ^ 2 ≤ R ^ 2 := by
        have hsq_abs : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        rw [hsq_abs]
        nlinarith [abs_nonneg u, hRbound]
      have : 1 + u ^ 2 ≤ 1 + R ^ 2 := by linarith
      nlinarith
    have hlim : ∀ᵐ r : ℝ ∂T.π, Tendsto (fun u : ℝ =>
        Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
          Complex.I * (u : ℂ) * (r : ℂ)) (𝓝 u0)
        (𝓝 (Complex.exp (Complex.I * (u0 : ℂ) * (r : ℂ)) - 1 -
          Complex.I * (u0 : ℂ) * (r : ℂ))) := by
      refine Eventually.of_forall fun r => ?_
      have hcont : Continuous (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
          Complex.I * (u : ℂ) * (r : ℂ)) := by fun_prop
      exact hcont.tendsto u0
    exact tendsto_integral_filter_of_dominated_convergence
      (bound := fun r : ℝ => 3 * (1 + R ^ 2) * min r (r ^ 2))
      hF_meas hbound (hT.integrable_min.const_mul (3 * (1 + R ^ 2))) hlim
  exact hpoly.add hint

private lemma transitionDensity_one_props
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) :
    Integrable (transitionDensity X P 1) ∧
      (∀ x, 0 ≤ transitionDensity X P 1 x) ∧
      ∫ x, transitionDensity X P 1 x = 1 := by
  let p : ℝ → ℝ := transitionDensity X P 1
  have h1 : (0 : ℝ≥0) < 1 := by norm_num
  have hcont : Continuous p :=
    continuous_transitionDensity (X := X) (P := P) hint h1
  have hmeas_eval : Measurable fun ω => DLoc.eval (1 : ℝ≥0) (X ω) :=
    (DLoc.measurable_eval (1 : ℝ≥0)).comp hX.measurable
  have hmap := map_eval_eq_withDensity hX hint (t := 1) h1
  have htotal : (volume.withDensity (fun x => ENNReal.ofReal (p x))) Set.univ = 1 := by
    rw [← hmap, Measure.map_apply hmeas_eval MeasurableSet.univ]
    simp
  have hlin : ∫⁻ x, ENNReal.ofReal (p x) = 1 := by
    have h := htotal
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h
  have hnn : 0 ≤ᵐ[volume] p :=
    Eventually.of_forall (fun x => transitionDensity_nonneg hX hint h1 x)
  have hpint : Integrable p := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, hlin]
    exact ENNReal.one_lt_top
  have hpone : ∫ x, p x = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hpint hnn
    rw [hlin] at h
    have hnn_int : 0 ≤ ∫ x, p x := integral_nonneg_of_ae hnn
    have h' : ENNReal.ofReal (∫ x, p x) = ENNReal.ofReal (1 : ℝ) := by
      simpa using h
    exact (ENNReal.ofReal_eq_ofReal_iff hnn_int zero_le_one).mp h'
  exact ⟨hpint, fun x => transitionDensity_nonneg hX hint h1 x, hpone⟩

private lemma charFun_eq_integral_transitionDensity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P) (u : ℝ) :
    Complex.exp (T.charExponent u) =
      ∫ x : ℝ, (transitionDensity X P 1 x : ℂ) *
        Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) := by
  have h1 : (0 : ℝ≥0) < 1 := by norm_num
  have hchar := charFun_eval hT hX 1 u
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul] at hchar
  rw [← hchar, map_eval_eq_withDensity hX hint (t := 1) h1, charFun_apply_real]
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun x : ℝ => ENNReal.ofReal (transitionDensity X P 1 x))
    (ENNReal.measurable_ofReal.comp
      (continuous_transitionDensity (X := X) (P := P) hint h1).measurable)
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [ENNReal.toReal_ofReal (transitionDensity_nonneg hX hint h1 x), Complex.real_smul]
  rw [show (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) by push_cast; ring]

private lemma norm_density_integral_sub_le
    {p q : ℝ → ℝ} (hp : Integrable p) (hq : Integrable q) (u : ℝ) :
    ‖(∫ x : ℝ, (p x : ℂ) * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)) -
      (∫ x : ℝ, (q x : ℂ) * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I))‖
      ≤ ∫ x : ℝ, |p x - q x| := by
  let E : ℝ → ℂ := fun x => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)
  have hEmeas : AEStronglyMeasurable E volume :=
    (by fun_prop : Continuous E).aestronglyMeasurable
  have hEbound : ∀ᵐ x ∂volume, ‖E x‖ ≤ 1 := by
    refine Eventually.of_forall fun x => ?_
    rw [show E x = Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) from rfl, Complex.norm_exp]
    simp
  have hprod_p : Integrable (fun x => (p x : ℂ) * E x) :=
    hp.ofReal.mul_bdd hEmeas hEbound
  have hprod_q : Integrable (fun x => (q x : ℂ) * E x) :=
    hq.ofReal.mul_bdd hEmeas hEbound
  rw [← integral_sub hprod_p hprod_q]
  calc
    ‖∫ x, ((p x : ℂ) * E x - (q x : ℂ) * E x)‖
        ≤ ∫ x, ‖(p x : ℂ) * E x - (q x : ℂ) * E x‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ x, |p x - q x| := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      have hE1 : ‖E x‖ = 1 := by
        rw [show E x = Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) from rfl, Complex.norm_exp]
        simp
      have hsub : (p x : ℂ) * E x - (q x : ℂ) * E x =
          ((p x - q x : ℝ) : ℂ) * E x := by push_cast; ring
      dsimp only
      rw [hsub, norm_mul, hE1, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma tendsto_integral_abs_sub_of_tendstoUniformly
    {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, Integrable (f n)) (hg : Integrable g)
    (hf_nn : ∀ n, ∀ x, 0 ≤ f n x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_one : ∀ n, ∫ x, f n x = 1) (hg_one : ∫ x, g x = 1)
    (hconv : TendstoUniformly f g atTop) :
    Tendsto (fun n => ∫ x, |f n x - g x|) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail_tendsto : Tendsto
      (fun k : ℕ => ∫ x in ((Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ : Set ℝ), g x) atTop (𝓝 0) := by
    have hmeas : ∀ k : ℕ, MeasurableSet ((Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ : Set ℝ) :=
      fun k => measurableSet_Icc.compl
    have hanti : Antitone (fun k : ℕ => ((Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ : Set ℝ)) := by
      intro k l hkl x hx
      simp only [Set.mem_compl_iff, Set.mem_Icc] at hx ⊢
      intro hxk
      have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
      exact hx ⟨by linarith [hxk.1, hkl'], by linarith [hxk.2, hkl']⟩
    have hinter : (⋂ k : ℕ, ((Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ : Set ℝ)) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false]
      constructor
      · intro h
        obtain ⟨k, hk⟩ := exists_nat_ge |x|
        exact h k ⟨by linarith [neg_abs_le x, hk], by linarith [le_abs_self x, hk]⟩
      · intro h
        exact h.elim
    have ht := tendsto_setIntegral_of_antitone (μ := volume) (f := g)
      (s := fun k : ℕ => ((Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ : Set ℝ))
      hmeas hanti ⟨0, hg.integrableOn⟩
    simpa [hinter] using ht
  have hsmall_tail : ∀ᶠ k : ℕ in atTop,
      ∫ x in ((Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ : Set ℝ), g x < ε / 4 := by
    have hmem : Set.Iio (ε / 4) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by linarith)
    exact htail_tendsto.eventually hmem
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hsmall_tail
  let K : ℕ := max K0 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKge : K0 ≤ K := le_max_left _ _
  have htailK : ∫ x in ((Set.Icc (-(K : ℝ)) (K : ℝ))ᶜ : Set ℝ), g x < ε / 4 :=
    hK0 K hKge
  let δ : ℝ := ε / (16 * (K : ℝ))
  have hδ : 0 < δ := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by
      have : 0 < K := lt_of_lt_of_le (by norm_num) hK1
      exact_mod_cast this
    positivity
  have hconv_ev : ∀ᶠ n in atTop, ∀ x, |f n x - g x| < δ := by
    rw [Metric.tendstoUniformly_iff] at hconv
    have h := hconv δ hδ
    filter_upwards [h] with n hn x
    have hdist := hn x
    rw [Real.dist_eq] at hdist
    simpa [abs_sub_comm] using hdist
  filter_upwards [hconv_ev] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)]
  let s : Set ℝ := Set.Icc (-(K : ℝ)) (K : ℝ)
  have hs : MeasurableSet s := measurableSet_Icc
  have hdiff_int : Integrable (fun x => |f n x - g x|) volume := ((hf n).sub hg).abs
  have hsplit : ∫ x, |f n x - g x| =
      (∫ x in s, |f n x - g x|) + (∫ x in sᶜ, |f n x - g x|) :=
    (integral_add_compl (μ := volume) hs hdiff_int).symm
  rw [hsplit]
  have hfirst_le : ∫ x in s, |f n x - g x| ≤ ε / 8 := by
    have hmono : ∫ x in s, |f n x - g x| ≤ ∫ x in s, δ := by
      apply setIntegral_mono_on hdiff_int.integrableOn
        (integrableOn_const (C := δ) (by
          rw [show s = Set.Icc (-(K : ℝ)) (K : ℝ) from rfl, Real.volume_Icc]
          simp)) hs
      intro x _
      exact (hn x).le
    have hconst : (∫ x in s, δ) = 2 * (K : ℝ) * δ := by
      rw [setIntegral_const, smul_eq_mul]
      have hKle : (-(K : ℝ)) ≤ (K : ℝ) := by
        have : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        linarith
      rw [show volume.real s = (K : ℝ) - (-(K : ℝ)) by
        exact Real.volume_real_Icc_of_le hKle]
      ring
    have hdelta : 2 * (K : ℝ) * δ = ε / 8 := by
      have hKne : (K : ℝ) ≠ 0 := ne_of_gt (by
        have : 0 < K := lt_of_lt_of_le (by norm_num) hK1
        exact_mod_cast this)
      dsimp [δ]
      field_simp [hKne]
      ring
    rw [hconst, hdelta] at hmono
    exact hmono
  have hfn_compl : (∫ x in sᶜ, f n x) = 1 - (∫ x in s, f n x) := by
    have h := integral_add_compl (μ := volume) (f := f n) hs (hf n)
    rw [hf_one n] at h
    linarith
  have hg_compl : (∫ x in sᶜ, g x) = 1 - (∫ x in s, g x) := by
    have h := integral_add_compl (μ := volume) (f := g) hs hg
    rw [hg_one] at h
    linarith
  have hdiff_s : |(∫ x in s, f n x) - (∫ x in s, g x)| ≤ ∫ x in s, |f n x - g x| := by
    rw [← integral_sub (μ := volume.restrict s) (hf n).integrableOn hg.integrableOn]
    exact abs_integral_le_integral_abs
  have hfn_s_ge : (∫ x in s, g x) - ε / 8 ≤ ∫ x in s, f n x := by
    have hfirst : ∫ x in s, |f n x - g x| ≤ ε / 8 := hfirst_le
    have := (abs_le.mp hdiff_s).1
    linarith
  have htail_f : (∫ x in sᶜ, f n x) ≤ (∫ x in sᶜ, g x) + ε / 8 := by
    rw [hfn_compl, hg_compl]
    linarith [hfn_s_ge]
  have hsecond : ∫ x in sᶜ, |f n x - g x| < 5 * ε / 8 := by
    have hmono : ∫ x in sᶜ, |f n x - g x| ≤ ∫ x in sᶜ, (f n x + g x) := by
      apply setIntegral_mono_on hdiff_int.integrableOn ((hf n).add hg).integrableOn hs.compl
      intro x _
      rw [abs_le]
      change -(f n x + g x) ≤ f n x - g x ∧ f n x - g x ≤ f n x + g x
      constructor <;> linarith [hf_nn n x, hg_nn x]
    have hsum : (∫ x in sᶜ, (f n x + g x)) =
        (∫ x in sᶜ, f n x) + (∫ x in sᶜ, g x) :=
      integral_add (μ := volume.restrict sᶜ) (hf n).integrableOn hg.integrableOn
    rw [hsum] at hmono
    have htailg : ∫ x in sᶜ, g x < ε / 4 := htailK
    linarith
  linarith

private lemma log_exp_eq_of_continuousOn
    {R : ℝ} (hR : 0 ≤ R) {z : ℝ → ℂ}
    (hcont : ContinuousOn z (Set.Icc (-R) R))
    (h0 : z 0 = 0)
    (hclose : ∀ u ∈ Set.Icc (-R) R, ‖Complex.exp (z u) - 1‖ < 1) :
    ∀ u ∈ Set.Icc (-R) R, Complex.log (Complex.exp (z u)) = z u := by
  have hpre : IsPreconnected (Set.Icc (-R) R) := isPreconnected_Icc
  have h0mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR⟩
  have hcont_im : ContinuousOn (fun u => (z u).im) (Set.Icc (-R) R) :=
    Complex.continuous_im.comp_continuousOn hcont
  have hcos_pos : ∀ u ∈ Set.Icc (-R) R, 0 < Real.cos (z u).im := by
    intro u hu
    have hne : ‖Complex.exp (z u) - 1‖ < 1 := hclose u hu
    have hre : 0 < (Complex.exp (z u)).re := by
      have h1 : (Complex.exp (z u)).re = 1 - (1 - Complex.exp (z u)).re := by
        rw [Complex.sub_re, Complex.one_re]
        ring
      have h2 : (1 - Complex.exp (z u)).re ≤ |(1 - Complex.exp (z u)).re| := le_abs_self _
      have h3 : |(1 - Complex.exp (z u)).re| ≤ ‖1 - Complex.exp (z u)‖ :=
        Complex.abs_re_le_norm _
      have h4 : ‖1 - Complex.exp (z u)‖ = ‖Complex.exp (z u) - 1‖ := by
        rw [← norm_neg]
        congr 1
        ring
      linarith
    rw [Complex.exp_re] at hre
    exact pos_of_mul_pos_right hre (Real.exp_pos _).le
  have him : ∀ u ∈ Set.Icc (-R) R,
      (z u).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro u hu
    constructor
    · by_contra hle
      push Not at hle
      have hval : (-(Real.pi / 2) : ℝ) ∈ Set.Icc ((fun x => (z x).im) u) ((fun x => (z x).im) 0) := by
        constructor
        · dsimp only
          exact hle
        · dsimp only
          rw [h0]
          simp
          linarith [Real.pi_pos]
      obtain ⟨v, hv, hvval⟩ := hpre.intermediate_value hu h0mem hcont_im hval
      have hcosv := hcos_pos v hv
      dsimp only at hvval
      rw [hvval, Real.cos_neg, Real.cos_pi_div_two] at hcosv
      exact lt_irrefl 0 hcosv
    · by_contra hle
      push Not at hle
      have hval : (Real.pi / 2 : ℝ) ∈ Set.Icc ((fun x => (z x).im) 0) ((fun x => (z x).im) u) := by
        constructor
        · dsimp only
          rw [h0]
          simp
          linarith [Real.pi_pos]
        · dsimp only
          exact hle
      obtain ⟨v, hv, hvval⟩ := hpre.intermediate_value h0mem hu hcont_im hval
      have hcosv := hcos_pos v hv
      dsimp only at hvval
      rw [hvval, Real.cos_pi_div_two] at hcosv
      exact lt_irrefl 0 hcosv
  intro u hu
  have hstrip := him u hu
  exact Complex.log_exp (by linarith [hstrip.1, Real.pi_pos])
    (by linarith [hstrip.2, Real.pi_pos])

/-- If the transition densities at every positive time converge uniformly in space, the
characteristic exponents converge uniformly on bounded sets. -/
theorem tendstoUniformlyOn_charExponent (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop) (R : ℝ) :
    TendstoUniformlyOn (fun n => (T n).charExponent) T'.charExponent atTop (Set.Icc (-R) R) := by
  have h1 : (0 : ℝ≥0) < 1 := by norm_num
  have hconv1 := hconv 1 h1
  let p : ℕ → ℝ → ℝ := fun n => transitionDensity (X n) (P n) 1
  let p' : ℝ → ℝ := transitionDensity X' P' 1
  have hp_props : ∀ n, Integrable (p n) ∧ (∀ x, 0 ≤ p n x) ∧ ∫ x, p n x = 1 :=
    fun n => transitionDensity_one_props (hX n) (hint n)
  have hp'_props : Integrable p' ∧ (∀ x, 0 ≤ p' x) ∧ ∫ x, p' x = 1 :=
    transitionDensity_one_props hX' hint'
  have hL1 : Tendsto (fun n => ∫ x, |p n x - p' x|) atTop (𝓝 0) :=
    tendsto_integral_abs_sub_of_tendstoUniformly
      (fun n => (hp_props n).1) hp'_props.1
      (fun n x => (hp_props n).2.1 x) hp'_props.2.1
      (fun n => (hp_props n).2.2) hp'_props.2.2
      (by simpa [p, p'] using hconv1)
  have hExp : TendstoUniformly
      (fun n => fun u : ℝ => Complex.exp ((T n).charExponent u))
      (fun u : ℝ => Complex.exp (T'.charExponent u)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hsmall : ∀ᶠ n in atTop, ∫ x, |p n x - p' x| < ε := by
      have hmem : Set.Iio ε ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hε
      exact hL1.eventually hmem
    filter_upwards [hsmall] with n hn
    intro u
    rw [dist_eq_norm]
    calc
      ‖Complex.exp (T'.charExponent u) - Complex.exp ((T n).charExponent u)‖
          = ‖(∫ x : ℝ, (p' x : ℂ) * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)) -
              (∫ x : ℝ, (p n x : ℂ) * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I))‖ := by
            rw [charFun_eq_integral_transitionDensity hT' hX' hint' u,
              charFun_eq_integral_transitionDensity (hT n) (hX n) (hint n) u]
      _ ≤ ∫ x : ℝ, |p' x - p n x| :=
            norm_density_integral_sub_le hp'_props.1 ((hp_props n).1) u
      _ = ∫ x : ℝ, |p n x - p' x| := by
            apply integral_congr_ae
            filter_upwards [] with x
            rw [abs_sub_comm]
      _ < ε := hn
  by_cases hR : 0 ≤ R
  · let s : Set ℝ := Set.Icc (-R) R
    have h0s : (0 : ℝ) ∈ s := ⟨by linarith, hR⟩
    have hcont_norm : Continuous fun u : ℝ => ‖Complex.exp (T'.charExponent u)‖ :=
      (Complex.continuous_exp.comp (continuous_charExponent' T' hT')).norm
    obtain ⟨u0, hu0s, hu0min⟩ :=
      (isCompact_Icc (a := -R) (b := R)).exists_isMinOn ⟨0, h0s⟩ hcont_norm.continuousOn
    let δ : ℝ := ‖Complex.exp (T'.charExponent u0)‖
    have hδpos : 0 < δ := by
      dsimp [δ]
      rw [Complex.norm_exp]
      exact Real.exp_pos _
    have hδle : ∀ u ∈ s, δ ≤ ‖Complex.exp (T'.charExponent u)‖ :=
      fun u hu => hu0min hu
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := by
      unfold Complex.slitPlane
      exact Or.inl (by norm_num)
    have hlog_cont : Tendsto Complex.log (𝓝 (1 : ℂ)) (𝓝 (Complex.log 1)) :=
      continuousAt_clog h1_slit
    have hev_log : ∀ᶠ w in 𝓝 (1 : ℂ), dist (Complex.log w) (Complex.log 1) < ε := by
      rw [Metric.tendsto_nhds] at hlog_cont
      exact hlog_cont ε hε
    rw [Metric.eventually_nhds_iff] at hev_log
    obtain ⟨η, hηpos, hη⟩ := hev_log
    let ρ : ℝ := min (δ / 2) (δ * η)
    have hρpos : 0 < ρ := lt_min (half_pos hδpos) (mul_pos hδpos hηpos)
    have hExp_close : ∀ᶠ n in atTop, ∀ u : ℝ,
        dist (Complex.exp (T'.charExponent u)) (Complex.exp ((T n).charExponent u)) < ρ := by
      rw [Metric.tendstoUniformly_iff] at hExp
      exact hExp ρ hρpos
    filter_upwards [hExp_close] with n hn
    intro u hu
    let z : ℝ → ℂ := fun v => (T n).charExponent v - T'.charExponent v
    have hz_cont : ContinuousOn z s :=
      ((continuous_charExponent' (T n) (hT n)).sub (continuous_charExponent' T' hT')).continuousOn
    have hz0 : z 0 = 0 := by
      dsimp [z]
      rw [charExponent_zero', charExponent_zero', sub_self]
    have hclose_z_all : ∀ v ∈ s, ‖Complex.exp (z v) - 1‖ < 1 := by
      intro v hv
      have hden : δ ≤ ‖Complex.exp (T'.charExponent v)‖ := hδle v hv
      have hdist_v : dist (Complex.exp (T'.charExponent v)) (Complex.exp ((T n).charExponent v)) <
          δ / 2 := lt_of_lt_of_le (hn v) (min_le_left _ _)
      rw [dist_eq_norm] at hdist_v
      have hnum : ‖Complex.exp ((T n).charExponent v) - Complex.exp (T'.charExponent v)‖ <
          δ / 2 := by
        rw [← norm_neg]
        simpa using hdist_v
      have hqz : Complex.exp (z v) - 1 =
          (Complex.exp ((T n).charExponent v) - Complex.exp (T'.charExponent v)) /
            Complex.exp (T'.charExponent v) := by
        dsimp [z]
        rw [Complex.exp_sub]
        field_simp [Complex.exp_ne_zero (T'.charExponent v)]
      rw [hqz, norm_div]
      calc
        ‖Complex.exp ((T n).charExponent v) - Complex.exp (T'.charExponent v)‖ /
            ‖Complex.exp (T'.charExponent v)‖
            ≤ _ / δ := div_le_div_of_nonneg_left (norm_nonneg _) hδpos hden
        _ < (δ / 2) / δ := div_lt_div_of_pos_right hnum hδpos
        _ = 1 / 2 := by field_simp [ne_of_gt hδpos]
        _ < 1 := by norm_num
    have hlog_z : Complex.log (Complex.exp (z u)) = z u :=
      log_exp_eq_of_continuousOn hR hz_cont hz0 hclose_z_all u hu
    have hq_close : dist (Complex.exp ((T n).charExponent u) /
        Complex.exp (T'.charExponent u)) (1 : ℂ) < η := by
      have hden : δ ≤ ‖Complex.exp (T'.charExponent u)‖ := hδle u hu
      have hdist_u : dist (Complex.exp (T'.charExponent u)) (Complex.exp ((T n).charExponent u)) <
          δ * η := lt_of_lt_of_le (hn u) (min_le_right _ _)
      rw [dist_eq_norm] at hdist_u
      have hnum : ‖Complex.exp ((T n).charExponent u) - Complex.exp (T'.charExponent u)‖ <
          δ * η := by
        rw [← norm_neg]
        simpa using hdist_u
      rw [dist_eq_norm]
      have hq : Complex.exp ((T n).charExponent u) / Complex.exp (T'.charExponent u) - 1 =
          (Complex.exp ((T n).charExponent u) - Complex.exp (T'.charExponent u)) /
            Complex.exp (T'.charExponent u) := by
        field_simp [Complex.exp_ne_zero (T'.charExponent u)]
      rw [hq, norm_div]
      have hdenpos : 0 < δ := hδpos
      calc
        ‖Complex.exp ((T n).charExponent u) - Complex.exp (T'.charExponent u)‖ /
            ‖Complex.exp (T'.charExponent u)‖
            ≤ _ / δ := div_le_div_of_nonneg_left (norm_nonneg _) hdenpos hden
        _ < (δ * η) / δ := div_lt_div_of_pos_right hnum hdenpos
        _ = η := by field_simp [ne_of_gt hdenpos]
    have hlog_q : Complex.log (Complex.exp ((T n).charExponent u) /
        Complex.exp (T'.charExponent u)) = z u := by
      have hzexp : Complex.exp (z u) = Complex.exp ((T n).charExponent u) /
          Complex.exp (T'.charExponent u) := by
        dsimp [z]
        exact Complex.exp_sub _ _
      rw [← hzexp]
      exact hlog_z
    have hz_eq_log : z u = Complex.log (Complex.exp ((T n).charExponent u) /
        Complex.exp (T'.charExponent u)) := hlog_q.symm
    calc
      dist (T'.charExponent u) ((T n).charExponent u)
          = ‖(T n).charExponent u - T'.charExponent u‖ := by
              rw [dist_eq_norm, norm_sub_rev]
      _ = ‖z u‖ := rfl
      _ = dist (Complex.log (Complex.exp ((T n).charExponent u) /
              Complex.exp (T'.charExponent u))) (Complex.log 1) := by
              rw [Complex.log_one, dist_zero_right, hz_eq_log]
      _ < ε := hη (hq_close)
  · have hempty : Set.Icc (-R) R = ∅ := Set.Icc_eq_empty (by linarith)
    rw [hempty]
    exact tendstoUniformlyOn_empty



/-! ## Bounds on the characteristic exponent -/

private lemma abs_le_one_add_sq (u : ℝ) : |u| ≤ 1 + u ^ 2 := by
  by_cases h : |u| ≤ 1
  · nlinarith [sq_nonneg u]
  · push Not at h
    have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
    nlinarith [h, hsq]

private lemma re_charExponent_kernel (u r : ℝ) :
    (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (u : ℂ) * (r : ℂ)).re = Real.cos (u * r) - 1 := by
  have hre : (Complex.I * (u : ℂ) * (r : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  have him : (Complex.I * (u : ℂ) * (r : ℂ)).im = u * r := by
    simp [Complex.mul_im]
  simp [Complex.exp_re, hre, him]

private lemma im_charExponent_kernel (u r : ℝ) :
    (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (u : ℂ) * (r : ℂ)).im = Real.sin (u * r) - u * r := by
  have hre : (Complex.I * (u : ℂ) * (r : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  have him : (Complex.I * (u : ℂ) * (r : ℂ)).im = u * r := by
    simp [Complex.mul_im]
  simp [Complex.exp_im, hre, him]

private lemma charExponent_def' (T : LevyTriple) (u : ℝ) :
    T.charExponent u =
      (Complex.I * (T.d : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2) +
        ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
          Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π := by
  unfold LevyTriple.charExponent
  rfl

private lemma re_charExponent_eq (T : LevyTriple) (hT : T.Admissible) (u : ℝ) :
    (T.charExponent u).re = -T.β * u ^ 2 +
      ∫ r : ℝ, (Real.cos (u * r) - 1) ∂T.π := by
  have hker_int := integrable_charExponent_kernel T hT u
  have h1 : (Complex.I * (T.d : ℂ) * (u : ℂ)).re = 0 := by
    have : Complex.I * (T.d : ℂ) * (u : ℂ) = ((T.d * u : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this]
    simp [Complex.mul_re]
  have h2 : ((T.β : ℂ) * (u : ℂ) ^ 2).re = T.β * u ^ 2 := by
    have : (T.β : ℂ) * (u : ℂ) ^ 2 = ((T.β * u ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, Complex.ofReal_re]
  have hpoly : (Complex.I * (T.d : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2).re =
      -T.β * u ^ 2 := by
    rw [Complex.sub_re, h1, h2]
    ring
  rw [charExponent_def', Complex.add_re, hpoly]
  have hre_int : Complex.re (∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π) =
      RCLike.re (∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
        Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π) :=
    (congrFun RCLike.re_eq_complex_re _).symm
  rw [hre_int, ← integral_re hker_int, RCLike.re_eq_complex_re]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun r => re_charExponent_kernel u r

private lemma im_charExponent_eq (T : LevyTriple) (hT : T.Admissible) (u : ℝ) :
    (T.charExponent u).im = T.d * u +
      ∫ r : ℝ, (Real.sin (u * r) - u * r) ∂T.π := by
  have hker_int := integrable_charExponent_kernel T hT u
  have h1 : (Complex.I * (T.d : ℂ) * (u : ℂ)).im = T.d * u := by
    have : Complex.I * (T.d : ℂ) * (u : ℂ) = ((T.d * u : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this]
    simp [Complex.mul_im]
  have h2 : ((T.β : ℂ) * (u : ℂ) ^ 2).im = 0 := by
    have : (T.β : ℂ) * (u : ℂ) ^ 2 = ((T.β * u ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, Complex.ofReal_im]
  have hpoly : (Complex.I * (T.d : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2).im =
      T.d * u := by
    rw [Complex.sub_im, h1, h2]
    ring
  rw [charExponent_def', Complex.add_im, hpoly]
  have him_int : Complex.im (∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π) =
      RCLike.im (∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
        Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π) :=
    (congrFun RCLike.im_eq_complex_im _).symm
  rw [him_int, ← integral_im hker_int, RCLike.im_eq_complex_im]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun r => im_charExponent_kernel u r

private lemma neg_re_charExponent_eq (T : LevyTriple) (hT : T.Admissible) (u : ℝ) :
    -(T.charExponent u).re = T.β * u ^ 2 +
      ∫ r : ℝ, (1 - Real.cos (u * r)) ∂T.π := by
  rw [re_charExponent_eq T hT u]
  have hker_int := integrable_charExponent_kernel T hT u
  have hcos_int : Integrable (fun r : ℝ => Real.cos (u * r) - 1) T.π := by
    have h := hker_int.re
    simp only [RCLike.re_eq_complex_re] at h
    refine h.congr (Eventually.of_forall fun r => ?_)
    exact re_charExponent_kernel u r
  have hneg : (∫ r : ℝ, (Real.cos (u * r) - 1) ∂T.π) =
      -∫ r : ℝ, (1 - Real.cos (u * r)) ∂T.π := by
    rw [← integral_neg]
    congr 1
    ext r
    ring
  rw [hneg]
  ring

private lemma abs_one_sub_cos_le_two_min {u r : ℝ} (hu : |u| ≤ 1) (hr : 0 ≤ r) :
    |1 - Real.cos (u * r)| ≤ 2 * min r (r ^ 2) := by
  have hnn : 0 ≤ 1 - Real.cos (u * r) := by
    linarith [(Real.cos_mem_Icc (u * r)).2]
  have hup : 1 - Real.cos (u * r) ≤ (u * r) ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := u * r)]
  rw [abs_of_nonneg hnn]
  by_cases hr1 : r ≤ 1
  · have hmin : min r (r ^ 2) = r ^ 2 := min_eq_right (by nlinarith [hr])
    rw [hmin]
    have hu2 : u ^ 2 ≤ 1 := by
      have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      rw [hsq]
      nlinarith [abs_nonneg u, hu]
    have hsq : (u * r) ^ 2 ≤ r ^ 2 := by
      rw [mul_pow]
      simpa using mul_le_mul_of_nonneg_right hu2 (sq_nonneg r)
    nlinarith [sq_nonneg r]
  · push Not at hr1
    have hmin : min r (r ^ 2) = r := min_eq_left (by nlinarith [hr, hr1])
    rw [hmin]
    have hcos_ge : -1 ≤ Real.cos (u * r) := (Real.cos_mem_Icc (u * r)).1
    linarith [hcos_ge, hr1]

private lemma integral_one_sub_cos_eq (r : ℝ) :
    (∫ t in (0 : ℝ)..r, (1 - Real.cos t)) = r - Real.sin r := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Real.continuous_cos.intervalIntegrable (μ := volume) 0 r)]
  simp [intervalIntegral.integral_const, integral_cos]

private lemma integral_one_sub_cos_ge (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 / Real.pi ^ 2) * r ^ 3 / 3 ≤ ∫ t in (0 : ℝ)..r, (1 - Real.cos t) := by
  let c0 : ℝ := 2 / Real.pi ^ 2
  have hf_int : IntervalIntegrable (fun t : ℝ => c0 * t ^ 2) volume 0 r :=
    (by fun_prop : Continuous fun t : ℝ => c0 * t ^ 2).intervalIntegrable 0 r
  have hg_int : IntervalIntegrable (fun t : ℝ => 1 - Real.cos t) volume 0 r :=
    (by fun_prop : Continuous fun t : ℝ => 1 - Real.cos t).intervalIntegrable 0 r
  have hmono : (∫ t in (0 : ℝ)..r, (c0 * t ^ 2)) ≤
      ∫ t in (0 : ℝ)..r, (1 - Real.cos t) := by
    apply intervalIntegral.integral_mono_on hr0 hf_int hg_int
    intro t ht
    have ht_abs : |t| ≤ Real.pi := by
      rw [abs_of_nonneg ht.1]
      linarith [ht.2, hr1, Real.pi_gt_three]
    have hcos := Real.cos_le_one_sub_mul_cos_sq ht_abs
    dsimp [c0]
    linarith
  have hpow : (∫ t in (0 : ℝ)..r, (c0 * t ^ 2)) = c0 * (r ^ 3 / 3) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [integral_pow]
    norm_num
  calc
    (2 / Real.pi ^ 2) * r ^ 3 / 3 = c0 * (r ^ 3 / 3) := by
      dsimp [c0]
      ring
    _ = ∫ t in (0 : ℝ)..r, (c0 * t ^ 2) := hpow.symm
    _ ≤ ∫ t in (0 : ℝ)..r, (1 - Real.cos t) := hmono

private lemma one_sub_sin_div_ge (r : ℝ) (hr : 0 < r) :
    (1 / 64 : ℝ) * min (1 : ℝ) (r ^ 2) ≤ 1 - Real.sin r / r := by
  have hpi2 : Real.pi ^ 2 < 10 := by
    have h := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hc64 : (1 / 64 : ℝ) ≤ 2 / (3 * Real.pi ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.pi ^ 2)]
    nlinarith [hpi2]
  have hint_rep : (∫ t in (0 : ℝ)..r, (1 - Real.cos t)) = r - Real.sin r :=
    integral_one_sub_cos_eq r
  have hdiv : (r - Real.sin r) / r = 1 - Real.sin r / r := by
    field_simp [ne_of_gt hr]
  by_cases hr1 : r ≤ 1
  · have hmin : min (1 : ℝ) (r ^ 2) = r ^ 2 :=
      min_eq_right (by nlinarith [hr, hr1, sq_nonneg r])
    rw [hmin]
    have hlow := integral_one_sub_cos_ge r hr.le hr1
    have hlower : (2 / (3 * Real.pi ^ 2)) * r ^ 2 ≤ 1 - Real.sin r / r := by
      rw [← hdiv, le_div_iff₀ hr]
      have hlow' : (2 / (3 * Real.pi ^ 2)) * r ^ 3 ≤ r - Real.sin r := by
        rw [hint_rep] at hlow
        have heq : (2 / Real.pi ^ 2) * r ^ 3 / 3 = (2 / (3 * Real.pi ^ 2)) * r ^ 3 := by
          ring
        rwa [heq] at hlow
      convert hlow' using 1
      ring
    calc
      (1 / 64 : ℝ) * r ^ 2 ≤ (2 / (3 * Real.pi ^ 2)) * r ^ 2 :=
        mul_le_mul_of_nonneg_right hc64 (sq_nonneg r)
      _ ≤ 1 - Real.sin r / r := hlower
  · push Not at hr1
    have hmin : min (1 : ℝ) (r ^ 2) = 1 := min_eq_left (by nlinarith [hr1])
    rw [hmin, mul_one]
    by_cases hr2 : r ≤ 2
    · have hlow1 : (2 / (3 * Real.pi ^ 2)) ≤
          ∫ t in (0 : ℝ)..1, (1 - Real.cos t) := by
        have h := integral_one_sub_cos_ge 1 (by norm_num) le_rfl
        have heq : (2 / Real.pi ^ 2) * (1 : ℝ) ^ 3 / 3 = 2 / (3 * Real.pi ^ 2) := by
          ring
        rwa [heq] at h
      have hsplit : (∫ t in (0 : ℝ)..r, (1 - Real.cos t)) =
          (∫ t in (0 : ℝ)..1, (1 - Real.cos t)) +
            (∫ t in (1 : ℝ)..r, (1 - Real.cos t)) := by
        exact (intervalIntegral.integral_add_adjacent_intervals
          (μ := volume) (f := fun t : ℝ => 1 - Real.cos t)
          ((by fun_prop : Continuous fun t : ℝ => 1 - Real.cos t).intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun t : ℝ => 1 - Real.cos t).intervalIntegrable 1 r)).symm
      have hnonneg : 0 ≤ ∫ t in (1 : ℝ)..r, (1 - Real.cos t) := by
        apply intervalIntegral.integral_nonneg hr1.le
        intro t _
        linarith [(Real.cos_mem_Icc t).2]
      have hlow_r : 2 / (3 * Real.pi ^ 2) ≤ r - Real.sin r := by
        rw [← hint_rep, hsplit]
        linarith
      have h32 : (1 / 32 : ℝ) ≤ 2 / (3 * Real.pi ^ 2) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.pi ^ 2)]
        nlinarith [hpi2]
      have hsub : (1 / 64 : ℝ) ≤ 1 - Real.sin r / r := by
        rw [← hdiv, le_div_iff₀ hr]
        calc
          (1 / 64 : ℝ) * r ≤ (1 / 64 : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hr2 (by norm_num)
          _ = 1 / 32 := by norm_num
          _ ≤ r - Real.sin r := h32.trans hlow_r
      exact hsub
    · push Not at hr2
      have hsin_div : Real.sin r / r ≤ 1 / r :=
        div_le_div_of_nonneg_right (Real.sin_le_one r) hr.le
      have h1r : 1 / r ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hr2.le
      linarith

private lemma abs_one_sub_sin_div_le {r : ℝ} (hr : 0 < r) :
    |1 - Real.sin r / r| ≤ 2 * min r (r ^ 2) := by
  have hle : Real.sin r / r ≤ 1 := by
    rw [div_le_iff₀ hr]
    simpa using Real.sin_le hr.le
  have hnn : 0 ≤ 1 - Real.sin r / r := by linarith
  rw [abs_of_nonneg hnn]
  by_cases hr1 : r ≤ 1
  · have hmin : min r (r ^ 2) = r ^ 2 := min_eq_right (by nlinarith [hr.le])
    rw [hmin]
    have hsin_ge : r - r ^ 3 / 6 ≤ Real.sin r := Real.sin_ge_sub_cube hr.le
    have hdiv_ge : 1 - r ^ 2 / 6 ≤ Real.sin r / r := by
      rw [le_div_iff₀ hr]
      have heq : (1 - r ^ 2 / 6) * r = r - r ^ 3 / 6 := by ring
      rw [heq]
      exact hsin_ge
    linarith
  · push Not at hr1
    have hmin : min r (r ^ 2) = r := min_eq_left (by nlinarith [hr, hr1])
    rw [hmin]
    have hsin_ge : -1 ≤ Real.sin r := (Real.sin_mem_Icc r).1
    have hbound : 1 - Real.sin r / r ≤ 1 + 1 / r := by
      have hle_neg : -(1 / r) ≤ Real.sin r / r := by
        simpa [neg_div] using div_le_div_of_nonneg_right hsin_ge hr.le
      linarith
    have h1 : 1 / r ≤ 1 := by
      rw [div_le_one hr]
      exact hr1.le
    have htwo : 1 + 1 / r ≤ 2 * r := by nlinarith [h1, hr1]
    linarith

private lemma integral_one_sub_cos_mul (r : ℝ) (hr : r ≠ 0) :
    (∫ u in (0 : ℝ)..1, (1 - Real.cos (u * r))) = 1 - Real.sin r / r := by
  have hcos_cont : Continuous fun u : ℝ => Real.cos (u * r) := by fun_prop
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (hcos_cont.intervalIntegrable 0 1)]
  have hcomp : (fun u : ℝ => Real.cos (u * r)) = (fun u : ℝ => Real.cos (r * u)) := by
    ext u
    ring_nf
  rw [hcomp, intervalIntegral.integral_comp_mul_left (f := Real.cos)
    (a := (0 : ℝ)) (b := 1) hr]
  simp only [mul_zero, mul_one, intervalIntegral.integral_const,
    integral_cos, smul_eq_mul, Real.sin_zero, sub_zero]
  field_simp [hr]

private lemma measure_Icc_lt_top_of_admissible {T : LevyTriple} (hT : T.Admissible)
    {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) : T.π (Set.Icc a b) < ∞ := by
  let c : ℝ := min a (a ^ 2)
  have hcpos : 0 < c := lt_min ha (sq_pos_of_pos ha)
  have hc_le : ∀ r ∈ Set.Icc a b, c ≤ min r (r ^ 2) := by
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
  have hmin_nn : 0 ≤ᵐ[T.π] (fun r : ℝ => min r (r ^ 2)) :=
    (ae_pos_of_admissible hT).mono fun r hr => le_min hr.le (sq_nonneg r)
  have hlin : ∫⁻ r : ℝ, ENNReal.ofReal (min r (r ^ 2)) ∂T.π < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hT.integrable_min hmin_nn]
    exact ENNReal.ofReal_lt_top
  have hbound : ENNReal.ofReal c * T.π (Set.Icc a b) =
      ∫⁻ r in Set.Icc a b, ENNReal.ofReal c ∂T.π := by
    rw [setLIntegral_const, mul_comm]
  have hle : ∫⁻ r in Set.Icc a b, ENNReal.ofReal c ∂T.π ≤
      ∫⁻ r in Set.Icc a b, ENNReal.ofReal (min r (r ^ 2)) ∂T.π := by
    apply setLIntegral_mono' measurableSet_Icc
    intro r hr
    exact ENNReal.ofReal_le_ofReal (hc_le r hr)
  have hle2 : ∫⁻ r in Set.Icc a b, ENNReal.ofReal (min r (r ^ 2)) ∂T.π ≤
      ∫⁻ r : ℝ, ENNReal.ofReal (min r (r ^ 2)) ∂T.π :=
    setLIntegral_le_lintegral _ _
  have hlt : ENNReal.ofReal c * T.π (Set.Icc a b) < ∞ := by
    rw [hbound]
    exact lt_of_le_of_lt (le_trans hle hle2) hlin
  have htop : T.π (Set.Icc a b) ≠ ∞ := by
    intro hpiTop
    have hc0 : ENNReal.ofReal c ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]
      exact hcpos
    have : ENNReal.ofReal c * T.π (Set.Icc a b) = ∞ := by
      rw [hpiTop, ENNReal.mul_top hc0]
    rw [this] at hlt
    exact lt_irrefl ∞ hlt
  exact lt_top_iff_ne_top.mpr htop

private lemma sigmaFinite_pi {T : LevyTriple} (hT : T.Admissible) : SigmaFinite T.π := by
  rw [sigmaFinite_iff]
  let s : ℕ → Set ℝ := fun n =>
    if n = 0 then Set.Iic 0 else Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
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

private lemma integrable_one_sub_cos_prod (T : LevyTriple) (hT : T.Admissible) :
    Integrable (fun z : ℝ × ℝ => 1 - Real.cos (z.1 * z.2))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod T.π) := by
  have uniformExponentSigmaFinitePi : SigmaFinite T.π := sigmaFinite_pi hT
  have uniformExponentSFinitePi : SFinite T.π := inferInstance
  have hleft : Integrable (fun _ : ℝ => (2 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrable_const 2
  have hbound_int : Integrable (fun z : ℝ × ℝ => 2 * min z.2 (z.2 ^ 2))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod T.π) :=
    hleft.mul_prod hT.integrable_min
  have hcont_F : Continuous (fun z : ℝ × ℝ => 1 - Real.cos (z.1 * z.2)) := by fun_prop
  have hbound_prod : ∀ᵐ z ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod T.π),
      ‖1 - Real.cos (z.1 * z.2)‖ ≤ 2 * min z.2 (z.2 ^ 2) := by
    rw [MeasureTheory.Measure.ae_prod_iff_ae_ae (by
      apply measurableSet_le
      · exact (by fun_prop : Continuous fun z : ℝ × ℝ => ‖1 - Real.cos (z.1 * z.2)‖).measurable
      · exact (by fun_prop : Continuous fun z : ℝ × ℝ => 2 * min z.2 (z.2 ^ 2)).measurable)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    filter_upwards [ae_pos_of_admissible hT] with r hr
    have hu_abs : |u| ≤ 1 := by
      rw [abs_of_nonneg hu.1.le]
      exact hu.2
    have h := abs_one_sub_cos_le_two_min hu_abs hr.le
    simpa [Real.norm_eq_abs] using h
  exact hbound_int.mono' hcont_F.aestronglyMeasurable hbound_prod

private lemma integral_neg_re_charExponent (T : LevyTriple) (hT : T.Admissible) :
    (∫ u in (0 : ℝ)..1, -(T.charExponent u).re) =
      T.β / 3 + ∫ r : ℝ, (1 - Real.sin r / r) ∂T.π := by
  have uniformExponentSigmaFinitePi : SigmaFinite T.π := sigmaFinite_pi hT
  have uniformExponentSFinitePi : SFinite T.π := inferInstance
  have hprod_int := integrable_one_sub_cos_prod T hT
  have hinner_int : Integrable (fun u : ℝ => ∫ r : ℝ, (1 - Real.cos (u * r)) ∂T.π)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    simpa [Function.uncurry] using hprod_int.integral_prod_left
  have hbeta_int : Integrable (fun u : ℝ => T.β * u ^ 2)
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (by fun_prop : Continuous fun u : ℝ => T.β * u ^ 2).integrableOn_Ioc
  have hsplit : (∫ u in Set.Ioc (0 : ℝ) 1, -(T.charExponent u).re) =
      (∫ u in Set.Ioc (0 : ℝ) 1, T.β * u ^ 2) +
        (∫ u in Set.Ioc (0 : ℝ) 1, ∫ r : ℝ, (1 - Real.cos (u * r)) ∂T.π) := by
    rw [← integral_add hbeta_int hinner_int]
    apply integral_congr_ae
    exact Eventually.of_forall fun u => neg_re_charExponent_eq T hT u
  have hbeta_eval : (∫ u in Set.Ioc (0 : ℝ) 1, T.β * u ^ 2) = T.β / 3 := by
    rw [← intervalIntegral.integral_of_le (μ := volume) zero_le_one]
    rw [intervalIntegral.integral_const_mul]
    have hpow : (∫ u in (0 : ℝ)..1, u ^ 2) = 1 / 3 := by
      rw [integral_pow]
      norm_num
    rw [hpow]
    ring
  have hprod_swap : Integrable (Function.uncurry (fun u r : ℝ => 1 - Real.cos (u * r)))
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod T.π) := by
    rw [Set.uIoc_of_le zero_le_one]
    convert hprod_int using 1
    ext z
    rfl
  have hswap := intervalIntegral_integral_swap (μ := T.π) (a := (0 : ℝ)) (b := 1)
    (f := fun u r : ℝ => 1 - Real.cos (u * r)) hprod_swap
  have hswap' : (∫ u in Set.Ioc (0 : ℝ) 1, ∫ r : ℝ, (1 - Real.cos (u * r)) ∂T.π) =
      ∫ r : ℝ, (∫ u in (0 : ℝ)..1, (1 - Real.cos (u * r))) ∂T.π := by
    rw [← intervalIntegral.integral_of_le (μ := volume) zero_le_one]
    exact hswap
  have hinner_eval : (∫ r : ℝ, (∫ u in (0 : ℝ)..1, (1 - Real.cos (u * r))) ∂T.π) =
      ∫ r : ℝ, (1 - Real.sin r / r) ∂T.π := by
    apply integral_congr_ae
    filter_upwards [ae_pos_of_admissible hT] with r hr
    exact integral_one_sub_cos_mul r (ne_of_gt hr)
  have hLHS : (∫ u in (0 : ℝ)..1, -(T.charExponent u).re) =
      ∫ u in Set.Ioc (0 : ℝ) 1, -(T.charExponent u).re :=
    intervalIntegral.integral_of_le (μ := volume) zero_le_one
  rw [hLHS, hsplit, hbeta_eval, hswap', hinner_eval]

private lemma norm_exp_sub_one_sub_I_mul_sin_le (u r : ℝ) (hr : 0 ≤ r) :
    ‖Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (u : ℂ) * (Real.sin r : ℂ)‖ ≤
      4 * (1 + u ^ 2) * min (1 : ℝ) (r ^ 2) := by
  by_cases hr1 : r ≤ 1
  · have hmin : min (1 : ℝ) (r ^ 2) = r ^ 2 :=
      min_eq_right (by nlinarith [hr, hr1, sq_nonneg r])
    rw [hmin]
    have hsplit : Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
        Complex.I * (u : ℂ) * (Real.sin r : ℂ) =
        (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
          Complex.I * (u : ℂ) * (r : ℂ)) +
          (Complex.I * (u : ℂ)) * ((r - Real.sin r : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hsplit]
    have h1 := norm_charExponent_kernel_le u r hr
    have hminr : min r (r ^ 2) = r ^ 2 := min_eq_right (by nlinarith [hr])
    rw [hminr] at h1
    have h2 : ‖(Complex.I * (u : ℂ)) * ((r - Real.sin r : ℝ) : ℂ)‖ ≤
        (1 + u ^ 2) * r ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hsin : |r - Real.sin r| ≤ r ^ 2 := by
        have h := Real.abs_sub_sin_le r
        rw [abs_of_nonneg hr] at h
        have h23 : r ^ 3 / 6 ≤ r ^ 2 := by
          have : r ^ 3 ≤ r ^ 2 := by nlinarith [hr, hr1, sq_nonneg r]
          nlinarith
        exact h.trans h23
      exact mul_le_mul (abs_le_one_add_sq u) hsin (abs_nonneg _) (by positivity)
    have htri := norm_add_le
      (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 - Complex.I * (u : ℂ) * (r : ℂ))
      ((Complex.I * (u : ℂ)) * ((r - Real.sin r : ℝ) : ℂ))
    linarith
  · push Not at hr1
    have hmin : min (1 : ℝ) (r ^ 2) = 1 := min_eq_left (by nlinarith [hr1])
    rw [hmin]
    have hexp_norm : ‖Complex.exp (Complex.I * (u : ℂ) * (r : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    have hsin_norm : ‖Complex.I * (u : ℂ) * (Real.sin r : ℂ)‖ ≤ |u| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg u) (Real.abs_sin_le_one r)
    have htri : ‖Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
        Complex.I * (u : ℂ) * (Real.sin r : ℂ)‖ ≤ 2 + |u| := by
      calc
        ‖Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
            Complex.I * (u : ℂ) * (Real.sin r : ℂ)‖
            ≤ ‖Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1‖ +
                ‖Complex.I * (u : ℂ) * (Real.sin r : ℂ)‖ := norm_sub_le _ _
        _ ≤ (‖Complex.exp (Complex.I * (u : ℂ) * (r : ℂ))‖ + 1) + |u| := by
              have hsub := norm_sub_le (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ))) (1 : ℂ)
              have hsub' : ‖Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1‖ ≤
                  ‖Complex.exp (Complex.I * (u : ℂ) * (r : ℂ))‖ + 1 := by
                simpa [norm_one] using hsub
              linarith
        _ = 2 + |u| := by rw [hexp_norm]; norm_num
    have hu := abs_le_one_add_sq u
    nlinarith [htri, hu, sq_nonneg u]


private lemma charExponent_eq_im_one_form
    (T : LevyTriple) (hT : T.Admissible) (u : ℝ) :
    T.charExponent u =
      Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2 +
        ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
          Complex.I * (u : ℂ) * (Real.sin r : ℂ)) ∂T.π := by
  have hker_u : Integrable (fun r : ℝ => Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (u : ℂ) * (r : ℂ)) T.π := integrable_charExponent_kernel T hT u
  have hker_1 : Integrable (fun r : ℝ => Complex.exp (Complex.I * (1 : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (1 : ℂ) * (r : ℂ)) T.π := integrable_charExponent_kernel T hT 1
  have hsinm_int : Integrable (fun r : ℝ => Real.sin r - r) T.π := by
    have h := hker_1.im
    simp only [RCLike.im_eq_complex_im] at h
    refine h.congr (Eventually.of_forall fun r => ?_)
    simpa using im_charExponent_kernel 1 r
  have hIm1 : (T.charExponent 1).im = T.d + ∫ r : ℝ, (Real.sin r - r) ∂T.π := by
    have h := im_charExponent_eq T hT 1
    simpa using h
  have hd_eq : T.d = (T.charExponent 1).im - ∫ r : ℝ, (Real.sin r - r) ∂T.π := by
    linarith [hIm1]
  have hterm_int : Integrable (fun r : ℝ =>
      (Complex.I * (u : ℂ)) * ((Real.sin r - r : ℝ) : ℂ)) T.π :=
    hsinm_int.ofReal.const_mul (Complex.I * (u : ℂ))
  have hnew_int : Integrable (fun r : ℝ => Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (u : ℂ) * (Real.sin r : ℂ)) T.π := by
    have h := hker_u.sub hterm_int
    refine h.congr (Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply]
    push_cast
    ring
  have hS : ((∫ r : ℝ, (Real.sin r - r) ∂T.π : ℝ) : ℂ) =
      ∫ r : ℝ, ((Real.sin r - r : ℝ) : ℂ) ∂T.π :=
    (integral_ofReal (μ := T.π) (f := fun r : ℝ => Real.sin r - r)).symm
  have hterm_eq : (Complex.I * (u : ℂ)) *
        (∫ r : ℝ, ((Real.sin r - r : ℝ) : ℂ) ∂T.π) +
      ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
        Complex.I * (u : ℂ) * (Real.sin r : ℂ)) ∂T.π =
      ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
        Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π := by
    rw [← integral_const_mul]
    rw [← integral_add hterm_int hnew_int]
    apply integral_congr_ae
    refine Eventually.of_forall fun r => ?_
    dsimp only
    push_cast
    ring
  calc
    T.charExponent u
        = Complex.I * (T.d : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2 +
            ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
              Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π := charExponent_def' T u
    _ = Complex.I * (((T.charExponent 1).im -
            ∫ r : ℝ, (Real.sin r - r) ∂T.π : ℝ) : ℂ) * (u : ℂ)
          - (T.β : ℂ) * (u : ℂ) ^ 2 +
            ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
              Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π := by rw [hd_eq]
    _ = Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2
          - (Complex.I * (u : ℂ)) *
              (∫ r : ℝ, ((Real.sin r - r : ℝ) : ℂ) ∂T.π) +
            ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
              Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π := by
          rw [Complex.ofReal_sub, hS]
          ring
    _ = Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2 +
          ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
            Complex.I * (u : ℂ) * (Real.sin r : ℂ)) ∂T.π := by
          have hA : -(Complex.I * (u : ℂ)) *
              (∫ r : ℝ, ((Real.sin r - r : ℝ) : ℂ) ∂T.π) +
              ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
                Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π =
              ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
                Complex.I * (u : ℂ) * (Real.sin r : ℂ)) ∂T.π := by
            rw [← hterm_eq]
            ring
          calc
            Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2
                - (Complex.I * (u : ℂ)) *
                    (∫ r : ℝ, ((Real.sin r - r : ℝ) : ℂ) ∂T.π) +
                  ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
                    Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π
              = Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2
                  + (-(Complex.I * (u : ℂ)) *
                      (∫ r : ℝ, ((Real.sin r - r : ℝ) : ℂ) ∂T.π) +
                    ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
                      Complex.I * (u : ℂ) * (r : ℂ)) ∂T.π) := by ring
            _ = Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2 +
                  ∫ r : ℝ, (Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
                    Complex.I * (u : ℂ) * (Real.sin r : ℂ)) ∂T.π := by rw [hA]

private lemma norm_charExponent_le_of_bound
    {T : LevyTriple} (hT : T.Admissible) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖T.charExponent u‖ ≤ M) (u : ℝ) :
    ‖T.charExponent u‖ ≤ (260 * M + 1) * (1 + u ^ 2) := by
  let A : ℝ := ∫ v in (0 : ℝ)..1, -(T.charExponent v).re
  have hcont_neg_re : Continuous fun v : ℝ => -(T.charExponent v).re :=
    (Complex.continuous_re.comp (continuous_charExponent' T hT)).neg
  have hA_upper : A ≤ M := by
    have hmono : A ≤ ∫ v in (0 : ℝ)..1, M := by
      apply intervalIntegral.integral_mono_on zero_lt_one.le
        (hcont_neg_re.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
      intro v hv
      have hv_abs : v ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor <;> linarith [hv.1, hv.2]
      have h1 : -(T.charExponent v).re ≤ |(T.charExponent v).re| := neg_le_abs _
      have h2 : |(T.charExponent v).re| ≤ ‖T.charExponent v‖ := Complex.abs_re_le_norm _
      exact le_trans (le_trans h1 h2) (hbound v hv_abs)
    calc
      A ≤ ∫ v in (0 : ℝ)..1, M := hmono
      _ = M := by simp [intervalIntegral.integral_const]
  have hJ_nonneg : 0 ≤ ∫ r : ℝ, (1 - Real.sin r / r) ∂T.π := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_pos_of_admissible hT] with r hr
    have hle : Real.sin r / r ≤ 1 := by
      rw [div_le_iff₀ hr]
      simpa using Real.sin_le hr.le
    exact sub_nonneg.mpr hle
  have hA_eq : A = T.β / 3 + ∫ r : ℝ, (1 - Real.sin r / r) ∂T.π :=
    integral_neg_re_charExponent T hT
  have hβ_nonneg : 0 ≤ T.β / 3 := div_nonneg hT.beta_nonneg (by norm_num)
  have hβ_le : T.β ≤ 3 * M := by
    have : T.β / 3 ≤ M := by linarith [hA_upper, hA_eq, hJ_nonneg]
    linarith
  have hsin_int : Integrable (fun r : ℝ => 1 - Real.sin r / r) T.π := by
    refine (hT.integrable_min.const_mul 2).mono' ?_ ?_
    · exact (by measurability : Measurable fun r : ℝ => 1 - Real.sin r / r).aestronglyMeasurable
    · filter_upwards [ae_pos_of_admissible hT] with r hr
      have h := abs_one_sub_sin_div_le hr
      simpa [Real.norm_eq_abs] using h
  have hmin1_int : Integrable (fun r : ℝ => min (1 : ℝ) (r ^ 2)) T.π := by
    refine hT.integrable_min.mono'
      (by fun_prop : Continuous fun r : ℝ => min (1 : ℝ) (r ^ 2)).aestronglyMeasurable ?_
    filter_upwards [ae_pos_of_admissible hT] with r hr
    have hle : min (1 : ℝ) (r ^ 2) ≤ min r (r ^ 2) := by
      by_cases h1 : 1 ≤ r
      · have hmin1 : min (1 : ℝ) (r ^ 2) = 1 := min_eq_left (by nlinarith [h1])
        have hmin2 : min r (r ^ 2) = r := min_eq_left (by nlinarith [h1])
        rw [hmin1, hmin2]
        exact h1
      · push Not at h1
        have hr1 : r ≤ 1 := h1.le
        have hr2le1 : r ^ 2 ≤ 1 := by nlinarith [hr.le, hr1]
        have hr2ler : r ^ 2 ≤ r := by nlinarith [hr.le, hr1]
        rw [min_eq_right hr2le1, min_eq_right hr2ler]
    have hnn : 0 ≤ min (1 : ℝ) (r ^ 2) := le_min (by norm_num) (sq_nonneg r)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle
  let Q : ℝ := ∫ r : ℝ, min (1 : ℝ) (r ^ 2) ∂T.π
  have hQ_le : Q ≤ 64 * M := by
    have h1 : (1 / 64 : ℝ) * Q ≤ ∫ r : ℝ, (1 - Real.sin r / r) ∂T.π := by
      dsimp [Q]
      rw [← integral_const_mul]
      apply integral_mono_ae (hmin1_int.const_mul (1 / 64)) hsin_int
      filter_upwards [ae_pos_of_admissible hT] with r hr
      exact one_sub_sin_div_ge r hr
    have hJ_le : (∫ r : ℝ, (1 - Real.sin r / r) ∂T.π) ≤ M := by
      have h1' : (∫ r : ℝ, (1 - Real.sin r / r) ∂T.π) ≤ A := by
        linarith [hA_eq, hβ_nonneg]
      linarith [h1', hA_upper]
    nlinarith [h1, hJ_le]
  let newker : ℝ → ℂ := fun r => Complex.exp (Complex.I * (u : ℂ) * (r : ℂ)) - 1 -
      Complex.I * (u : ℂ) * (Real.sin r : ℂ)
  have hnew_bound : ∀ r ∈ Set.Ioi (0 : ℝ),
      ‖newker r‖ ≤ 4 * (1 + u ^ 2) * min (1 : ℝ) (r ^ 2) := by
    intro r hr
    exact norm_exp_sub_one_sub_I_mul_sin_le u r hr.le
  have hnew_int : Integrable newker T.π := by
    refine (hmin1_int.const_mul (4 * (1 + u ^ 2))).mono' ?_ ?_
    · have hcont : Continuous newker := by
        dsimp [newker]
        fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards [ae_pos_of_admissible hT] with r hr
      exact hnew_bound r hr
  have hnew_norm_le : ‖∫ r : ℝ, newker r ∂T.π‖ ≤ 4 * (1 + u ^ 2) * Q := by
    calc
      ‖∫ r : ℝ, newker r ∂T.π‖ ≤ ∫ r : ℝ, ‖newker r‖ ∂T.π :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ r : ℝ, 4 * (1 + u ^ 2) * min (1 : ℝ) (r ^ 2) ∂T.π := by
        apply integral_mono_ae hnew_int.norm (hmin1_int.const_mul (4 * (1 + u ^ 2)))
        filter_upwards [ae_pos_of_admissible hT] with r hr
        exact hnew_bound r hr
      _ = 4 * (1 + u ^ 2) * Q := by
        dsimp [Q]
        rw [integral_const_mul]
  have hIm_bound : |(T.charExponent 1).im| ≤ M := by
    have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    exact (Complex.abs_im_le_norm _).trans (hbound 1 h1)
  have hterm_a : ‖Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ)‖ ≤ M * (1 + u ^ 2) := by
    have hnorm : ‖Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ)‖ =
        |(T.charExponent 1).im| * |u| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    rw [hnorm]
    calc
      |(T.charExponent 1).im| * |u| ≤ M * |u| :=
        mul_le_mul_of_nonneg_right hIm_bound (abs_nonneg u)
      _ ≤ M * (1 + u ^ 2) := mul_le_mul_of_nonneg_left (abs_le_one_add_sq u) hM
  have hterm_b : ‖(T.β : ℂ) * (u : ℂ) ^ 2‖ ≤ 3 * M * (1 + u ^ 2) := by
    have hnorm : ‖(T.β : ℂ) * (u : ℂ) ^ 2‖ = T.β * u ^ 2 := by
      have hcast : (T.β : ℂ) * (u : ℂ) ^ 2 = ((T.β * u ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hT.beta_nonneg (sq_nonneg u))]
    rw [hnorm]
    calc
      T.β * u ^ 2 ≤ (3 * M) * u ^ 2 := mul_le_mul_of_nonneg_right hβ_le (sq_nonneg u)
      _ ≤ 3 * M * (1 + u ^ 2) := by
        have h3M : 0 ≤ 3 * M := by linarith
        exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg u]) h3M
  have hterm_c : ‖∫ r : ℝ, newker r ∂T.π‖ ≤ 256 * M * (1 + u ^ 2) := by
    have h1 : 4 * (1 + u ^ 2) * Q ≤ 4 * (1 + u ^ 2) * (64 * M) :=
      mul_le_mul_of_nonneg_left hQ_le (by positivity)
    have h2 : 4 * (1 + u ^ 2) * (64 * M) = 256 * M * (1 + u ^ 2) := by ring
    linarith
  have hgoal : ‖Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2 +
      ∫ r : ℝ, newker r ∂T.π‖ ≤ (260 * M + 1) * (1 + u ^ 2) := by
    have htri : ‖Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2 +
        ∫ r : ℝ, newker r ∂T.π‖ ≤
        ‖Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ)‖ +
          ‖(T.β : ℂ) * (u : ℂ) ^ 2‖ + ‖∫ r : ℝ, newker r ∂T.π‖ := by
      let a : ℂ := Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ)
      let b : ℂ := (T.β : ℂ) * (u : ℂ) ^ 2
      let c : ℂ := ∫ r : ℝ, newker r ∂T.π
      change ‖a - b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖
      calc
        ‖a - b + c‖ ≤ ‖a - b‖ + ‖c‖ := norm_add_le _ _
        _ ≤ (‖a‖ + ‖b‖) + ‖c‖ := by
              have h := norm_sub_le a b
              linarith
        _ = ‖a‖ + ‖b‖ + ‖c‖ := by ring
    calc
      ‖Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ) - (T.β : ℂ) * (u : ℂ) ^ 2 +
          ∫ r : ℝ, newker r ∂T.π‖
          ≤ ‖Complex.I * ((T.charExponent 1).im : ℂ) * (u : ℂ)‖ +
              ‖(T.β : ℂ) * (u : ℂ) ^ 2‖ + ‖∫ r : ℝ, newker r ∂T.π‖ := htri
      _ ≤ M * (1 + u ^ 2) + 3 * M * (1 + u ^ 2) + 256 * M * (1 + u ^ 2) := by
            linarith [hterm_a, hterm_b, hterm_c]
      _ = 260 * M * (1 + u ^ 2) := by ring
      _ ≤ (260 * M + 1) * (1 + u ^ 2) := by
            nlinarith [sq_nonneg u]
  rw [charExponent_eq_im_one_form T hT u]
  simpa [newker] using hgoal

private lemma exists_nonneg_bound_on_Icc (f : ℝ → ℂ) (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖f u‖ ≤ M := by
  have hmax := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    (⟨0, by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty) hf.norm.continuousOn
  obtain ⟨u0, _, hu0max⟩ := hmax
  exact ⟨‖f u0‖, norm_nonneg _, fun u hu => hu0max hu⟩

/-- If the transition densities at every positive time converge uniformly in space, the
characteristic exponents are bounded by `C (1 + u²)` with the same `C` for the whole sequence. -/
theorem exists_forall_norm_charExponent_le (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : ℝ), ‖(T n).charExponent u‖ ≤ C * (1 + u ^ 2) := by
  have hconv1 := tendstoUniformlyOn_charExponent hT hX hint hT' hX' hint' hconv (R := 1)
  have hev : ∀ᶠ n in atTop, ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      dist (T'.charExponent u) ((T n).charExponent u) < 1 := by
    rw [Metric.tendstoUniformlyOn_iff] at hconv1
    exact hconv1 1 zero_lt_one
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨M', hM'nonneg, hM'bound⟩ :=
    exists_nonneg_bound_on_Icc (T'.charExponent) (continuous_charExponent' T' hT')
  let Mtail : ℝ := M' + 1
  have hMtail : 0 ≤ Mtail := by dsimp [Mtail]; linarith
  have hbound_tail : ∀ n ≥ N, ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖(T n).charExponent u‖ ≤ Mtail := by
    intro n hn u hu
    have hdist := hN n hn u hu
    rw [dist_eq_norm] at hdist
    have htri : ‖(T n).charExponent u‖ ≤
        ‖T'.charExponent u‖ + ‖T'.charExponent u - (T n).charExponent u‖ := by
      have hre : (T n).charExponent u =
          T'.charExponent u - (T'.charExponent u - (T n).charExponent u) := by ring
      calc
        ‖(T n).charExponent u‖
            = ‖T'.charExponent u - (T'.charExponent u - (T n).charExponent u)‖ :=
              congrArg norm hre
        _ ≤ ‖T'.charExponent u‖ + ‖T'.charExponent u - (T n).charExponent u‖ :=
              norm_sub_le (E := ℂ) _ _
    have := hM'bound u hu
    dsimp [Mtail]
    linarith
  have hMn : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ Set.Icc (-1 : ℝ) 1, ‖(T n).charExponent u‖ ≤ M :=
    fun n => exists_nonneg_bound_on_Icc ((T n).charExponent)
      (continuous_charExponent' (T n) (hT n))
  let Mn : ℕ → ℝ := fun n => Classical.choose (hMn n)
  have hMn_spec : ∀ n, 0 ≤ Mn n ∧ ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      ‖(T n).charExponent u‖ ≤ Mn n := fun n => Classical.choose_spec (hMn n)
  let Cn : ℕ → ℝ := fun n => 260 * Mn n + 1
  have hCnpos : ∀ n, 0 < Cn n := fun n => by
    dsimp [Cn]
    have := (hMn_spec n).1
    linarith
  let Ctail : ℝ := 260 * Mtail + 1
  have hCtailpos : 0 < Ctail := by dsimp [Ctail]; linarith
  let C : ℝ := 1 + Ctail + ∑ n ∈ Finset.range N, Cn n
  have hCpos : 0 < C := by
    dsimp [C]
    have hsum : 0 ≤ ∑ n ∈ Finset.range N, Cn n :=
      Finset.sum_nonneg fun n _ => (hCnpos n).le
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro n u
  have h1u : 0 ≤ 1 + u ^ 2 := by positivity
  by_cases hn : n < N
  · have hCn_le_sum : Cn n ≤ ∑ k ∈ Finset.range N, Cn k :=
      Finset.single_le_sum (fun k _ => (hCnpos k).le) (Finset.mem_range.mpr hn)
    have hCn_le_C : Cn n ≤ C := by
      dsimp [C]
      have hsum : 0 ≤ ∑ k ∈ Finset.range N, Cn k :=
        Finset.sum_nonneg fun k _ => (hCnpos k).le
      linarith [hCtailpos]
    have hbound_n : ‖(T n).charExponent u‖ ≤ Cn n * (1 + u ^ 2) := by
      have := norm_charExponent_le_of_bound (hT n) (hMn_spec n).1 (hMn_spec n).2 u
      simpa [Cn] using this
    exact hbound_n.trans (mul_le_mul_of_nonneg_right hCn_le_C h1u)
  · push Not at hn
    have hbound_n : ‖(T n).charExponent u‖ ≤ Ctail * (1 + u ^ 2) := by
      have hb := norm_charExponent_le_of_bound (hT n) hMtail (hbound_tail n hn) u
      simpa [Ctail] using hb
    have hCtail_le_C : Ctail ≤ C := by
      dsimp [C]
      have hsum : 0 ≤ ∑ k ∈ Finset.range N, Cn k :=
        Finset.sum_nonneg fun k _ => (hCnpos k).le
      linarith
    exact hbound_n.trans (mul_le_mul_of_nonneg_right hCtail_le_C h1u)

end LevyMaps
