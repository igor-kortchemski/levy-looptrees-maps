module

public import LevyMaps.Statements.Definitions
public import LevyMaps.Proofs.Levy.ExponentGrowth
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.NNRat.Lemmas

/-! # Laplace transform at every time, and absence of negative jumps -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod
open Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}

/-- The nonnegative Laplace moment `E[exp(-l X_t)]`, possibly infinite. -/
private noncomputable def lmoment (P : Measure Ω) (X : Ω → DLoc) (l : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (-l * DLoc.eval t (X ω))) ∂P

omit [IsProbabilityMeasure P] in
private lemma measurable_exp_eval (hX : IsLevyProcess T X P) (l : ℝ) (t : ℝ≥0) :
    Measurable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) := by
  exact (Real.continuous_exp.measurable.comp
    ((measurable_const.mul ((DLoc.measurable_eval t).comp hX.measurable))))

private lemma lmoment_zero (hX : IsLevyProcess T X P) (l : ℝ) :
    lmoment P X l 0 = 1 := by
  unfold lmoment
  calc
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-l * DLoc.eval 0 (X ω))) ∂P
        = ∫⁻ _, (1 : ℝ≥0∞) ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hX.start] with ω hω
          simp [hω]
    _ = 1 := by simp

omit [IsProbabilityMeasure P] in
private lemma lmoment_one (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 ≤ l) :
    lmoment P X l 1 = ENNReal.ofReal (Real.exp (T.psi l)) := by
  have hlap := hX.laplace l hl
  have h := ofReal_integral_eq_lintegral_ofReal hlap.1
    (Eventually.of_forall fun ω => (Real.exp_pos _).le)
  rw [hlap.2] at h
  exact h.symm

omit [IsProbabilityMeasure P] in
private lemma lmoment_add (hX : IsLevyProcess T X P) (l : ℝ) (s t : ℝ≥0) :
    lmoment P X l (s + t) = lmoment P X l s * lmoment P X l t := by
  let Y : ℝ≥0 → Ω → ℝ := fun r ω => DLoc.eval r (X ω)
  have hY_meas : ∀ r, Measurable (Y r) := fun r =>
    (DLoc.measurable_eval r).comp hX.measurable
  let φ : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-l * x))
  have hφ : Measurable φ := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hind : Y s ⟂ᵢ[P] (fun ω => Y (s + t) ω - Y s ω) :=
    hX.indep.indepFun_eval_sub (show (0 : ℝ≥0) ≤ s from bot_le)
      (show s ≤ s + t from le_add_of_nonneg_right bot_le) hX.start
  have hindφ : (φ ∘ Y s) ⟂ᵢ[P]
      (φ ∘ fun ω => Y (s + t) ω - Y s ω) :=
    hind.comp hφ hφ
  have hf : Measurable (φ ∘ Y s) := hφ.comp (hY_meas s)
  have hg : Measurable (φ ∘ fun ω => Y (s + t) ω - Y s ω) :=
    hφ.comp ((hY_meas (s + t)).sub (hY_meas s))
  have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf hg hindφ
  have hpoint : ∀ ω, ENNReal.ofReal (Real.exp (-l * Y (s + t) ω)) =
      (φ ∘ Y s) ω * (φ ∘ fun ω => Y (s + t) ω - Y s ω) ω := by
    intro ω
    dsimp [φ, Y]
    have harg : -l * DLoc.eval (s + t) (X ω) =
        -l * DLoc.eval s (X ω) + -l * (DLoc.eval (s + t) (X ω) - DLoc.eval s (X ω)) := by
      ring
    rw [harg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hstat : IdentDistrib
      (φ ∘ fun ω => Y (s + t) ω - Y s ω) (φ ∘ Y t) P P :=
    (hX.stationary s t).comp hφ
  calc
    lmoment P X l (s + t)
        = ∫⁻ ω, (φ ∘ Y s) ω * (φ ∘ fun ω => Y (s + t) ω - Y s ω) ω ∂P := by
          unfold lmoment
          exact lintegral_congr hpoint
    _ = (∫⁻ ω, (φ ∘ Y s) ω ∂P) * ∫⁻ ω, (φ ∘ fun ω => Y (s + t) ω - Y s ω) ω ∂P := hprod
    _ = lmoment P X l s * lmoment P X l t := by
          rw [hstat.lintegral_eq]
          rfl

private lemma lmoment_nsmul (hX : IsLevyProcess T X P) (l : ℝ) (t : ℝ≥0) (n : ℕ) :
    lmoment P X l (n • t) = (lmoment P X l t) ^ n := by
  induction n with
  | zero =>
      simp only [zero_nsmul, pow_zero]
      exact lmoment_zero hX l
  | succ n ih =>
      rw [succ_nsmul, lmoment_add hX l, ih, pow_succ]

private lemma ennreal_pow_eq_ofReal_exp {x : ℝ≥0∞} {d : ℕ} (hd : 0 < d) {ψ : ℝ}
    (hpow : x ^ d = ENNReal.ofReal (Real.exp ψ)) :
    x = ENNReal.ofReal (Real.exp (ψ / d)) := by
  have hx_ne_top : x ≠ ∞ := by
    intro hx
    have htop : x ^ d = (∞ : ℝ≥0∞) := by rw [hx]; exact ENNReal.top_pow hd.ne'
    rw [hpow] at htop
    exact ENNReal.ofReal_ne_top htop
  have hto : x.toReal ^ d = Real.exp ψ := by
    have h := congrArg ENNReal.toReal hpow
    simpa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.exp_pos ψ).le] using h
  have hexp_pow : (Real.exp (ψ / (d : ℝ))) ^ d = Real.exp ψ := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [show (d : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hd.ne']
  have hpow_eq : x.toReal ^ d = (Real.exp (ψ / (d : ℝ))) ^ d := by
    rw [hto, hexp_pow]
  have hroot : x.toReal = Real.exp (ψ / (d : ℝ)) :=
    (pow_left_inj₀ ENNReal.toReal_nonneg (Real.exp_pos _).le
      (Nat.cast_ne_zero.mpr hd.ne')).mp hpow_eq
  calc
    x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx_ne_top).symm
    _ = ENNReal.ofReal (Real.exp (ψ / d)) := by rw [hroot]

private lemma lmoment_inv_nat (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 ≤ l)
    {d : ℕ} (hd : 0 < d) :
    lmoment P X l ((1 : ℝ≥0) / (d : ℝ≥0)) = ENNReal.ofReal (Real.exp (T.psi l / d)) := by
  set x := lmoment P X l ((1 : ℝ≥0) / (d : ℝ≥0))
  have hdne : (d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hns : d • ((1 : ℝ≥0) / (d : ℝ≥0)) = 1 := by
    calc
      d • ((1 : ℝ≥0) / (d : ℝ≥0)) = (d : ℝ≥0) * ((1 : ℝ≥0) / (d : ℝ≥0)) := by
        rw [nsmul_eq_mul]
      _ = (d : ℝ≥0) * (d : ℝ≥0)⁻¹ := by rw [one_div]
      _ = 1 := mul_inv_cancel₀ hdne
  have hpow : x ^ d = ENNReal.ofReal (Real.exp (T.psi l)) := by
    change (lmoment P X l ((1 : ℝ≥0) / (d : ℝ≥0))) ^ d =
      ENNReal.ofReal (Real.exp (T.psi l))
    rw [← lmoment_nsmul hX l ((1 : ℝ≥0) / (d : ℝ≥0)) d, hns, lmoment_one hX hl]
  exact ennreal_pow_eq_ofReal_exp hd hpow

private lemma lmoment_nnrat (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 ≤ l) (q : ℚ≥0) :
    lmoment P X l (q : ℝ≥0) = ENNReal.ofReal (Real.exp ((q : ℝ) * T.psi l)) := by
  set d := q.den
  set n := q.num
  have hd : 0 < d := q.val.den_pos
  have hq_nn : (q : ℝ≥0) = (n : ℝ≥0) / (d : ℝ≥0) := by
    rw [NNRat.cast_def]
  have hq_r : (q : ℝ) = (n : ℝ) / (d : ℝ) := by
    rw [NNRat.cast_def]
  have h1 := lmoment_inv_nat hX hl hd
  calc
    lmoment P X l (q : ℝ≥0)
        = lmoment P X l (n • ((1 : ℝ≥0) / (d : ℝ≥0))) := by
          rw [hq_nn]
          congr 1
          rw [nsmul_eq_mul, mul_one_div]
    _ = (lmoment P X l ((1 : ℝ≥0) / (d : ℝ≥0))) ^ n :=
          lmoment_nsmul hX l ((1 : ℝ≥0) / (d : ℝ≥0)) n
    _ = (ENNReal.ofReal (Real.exp (T.psi l / d))) ^ n := by rw [h1]
    _ = ENNReal.ofReal ((Real.exp (T.psi l / d)) ^ n) := by
          rw [ENNReal.ofReal_pow (Real.exp_pos _).le]
    _ = ENNReal.ofReal (Real.exp ((n : ℝ) * (T.psi l / d))) := by
          rw [← Real.exp_nat_mul]
    _ = ENNReal.ofReal (Real.exp ((q : ℝ) * T.psi l)) := by
          congr 2
          rw [hq_r]
          field_simp [show (d : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hd.ne']

private lemma le_min_add_inv_mul_sq (a R : ℝ≥0∞) (hR0 : R ≠ 0) (hRt : R ≠ ∞) :
    a ≤ min a R + R⁻¹ * a ^ 2 := by
  by_cases ha : a ≤ R
  · rw [min_eq_left ha]
    exact le_add_of_nonneg_right bot_le
  · rw [min_eq_right (le_of_not_ge ha)]
    have hRa : R ≤ a := le_of_not_ge ha
    have h1 : R * a ≤ a * a := mul_le_mul_left hRa a
    calc
      a = R⁻¹ * (R * a) := (ENNReal.inv_mul_cancel_left hR0 hRt).symm
      _ ≤ R⁻¹ * (a * a) := mul_le_mul_right h1 R⁻¹
      _ = R⁻¹ * a ^ 2 := by rw [sq]
      _ ≤ R + R⁻¹ * a ^ 2 := le_add_of_nonneg_left bot_le

private lemma lintegral_eq_of_tendsto_of_sq_le
    {g : ℕ → Ω → ℝ≥0∞} {glim : Ω → ℝ≥0∞} {h : ℕ → Ω → ℝ≥0∞} {L C : ℝ≥0∞}
    (hg_meas : ∀ k, Measurable (g k)) (hgl_meas : Measurable glim)
    (hh_meas : ∀ k, Measurable (h k))
    (hg_lim : ∀ᵐ ω ∂P, Tendsto (fun k => g k ω) atTop (𝓝 (glim ω)))
    (hgL : Tendsto (fun k => ∫⁻ ω, g k ω ∂P) atTop (𝓝 L))
    (hsq : ∀ k, ∀ᵐ ω ∂P, (g k ω) ^ 2 ≤ h k ω)
    (hC : ∀ k, ∫⁻ ω, h k ω ∂P ≤ C) (hCfin : C ≠ ∞) :
    ∫⁻ ω, glim ω ∂P = L := by
  have hle_fatou : ∫⁻ ω, glim ω ∂P ≤ L := by
    have hfat := lintegral_liminf_le (μ := P) (f := g) (u := atTop) hg_meas
    have hliminf : ∫⁻ ω, liminf (fun k => g k ω) atTop ∂P = ∫⁻ ω, glim ω ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg_lim] with ω hω
      exact hω.liminf_eq
    rw [hliminf, hgL.liminf_eq] at hfat
    exact hfat
  have hle_other : L ≤ ∫⁻ ω, glim ω ∂P := by
    have hbound_R : ∀ R : ℕ, 1 ≤ R →
        L ≤ (∫⁻ ω, min (glim ω) (R : ℝ≥0∞) ∂P) + (R : ℝ≥0∞)⁻¹ * C := by
      intro R hR
      have hR_ne_zero : (R : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (show R ≠ 0 by omega)
      have hR_ne_top : (R : ℝ≥0∞) ≠ ∞ := by simp
      have htrunc_meas : ∀ k, Measurable (fun ω => min (g k ω) (R : ℝ≥0∞)) :=
        fun k => (hg_meas k).min measurable_const
      have htrunc_tendsto : Tendsto (fun k => ∫⁻ ω, min (g k ω) (R : ℝ≥0∞) ∂P)
          atTop (𝓝 (∫⁻ ω, min (glim ω) (R : ℝ≥0∞) ∂P)) := by
        refine tendsto_lintegral_of_dominated_convergence (bound := fun _ => (R : ℝ≥0∞))
          htrunc_meas (fun k => Eventually.of_forall fun ω => min_le_right _ _) ?_ ?_
        · simp
        · filter_upwards [hg_lim] with ω hω
          exact hω.min tendsto_const_nhds
      have hstep : ∀ k, (∫⁻ ω, g k ω ∂P) ≤
          (∫⁻ ω, min (g k ω) (R : ℝ≥0∞) ∂P) + (R : ℝ≥0∞)⁻¹ * C := by
        intro k
        have hpoint : g k ≤ᵐ[P] fun ω => min (g k ω) (R : ℝ≥0∞) + (R : ℝ≥0∞)⁻¹ * h k ω := by
          filter_upwards [hsq k] with ω hω
          have h0 := le_min_add_inv_mul_sq (g k ω) (R : ℝ≥0∞) hR_ne_zero hR_ne_top
          have h1 : (R : ℝ≥0∞)⁻¹ * (g k ω) ^ 2 ≤ (R : ℝ≥0∞)⁻¹ * h k ω :=
            mul_le_mul_right hω _
          exact h0.trans (add_le_add_right h1 _)
        have hmeas_min : Measurable (fun ω => min (g k ω) (R : ℝ≥0∞)) := htrunc_meas k
        calc
          (∫⁻ ω, g k ω ∂P)
              ≤ ∫⁻ ω, (min (g k ω) (R : ℝ≥0∞) + (R : ℝ≥0∞)⁻¹ * h k ω) ∂P :=
                lintegral_mono_ae hpoint
          _ = (∫⁻ ω, min (g k ω) (R : ℝ≥0∞) ∂P) +
                ∫⁻ ω, (R : ℝ≥0∞)⁻¹ * h k ω ∂P :=
                lintegral_add_left hmeas_min _
          _ = (∫⁻ ω, min (g k ω) (R : ℝ≥0∞) ∂P) +
                (R : ℝ≥0∞)⁻¹ * ∫⁻ ω, h k ω ∂P := by
                rw [lintegral_const_mul _ (hh_meas k)]
          _ ≤ (∫⁻ ω, min (g k ω) (R : ℝ≥0∞) ∂P) + (R : ℝ≥0∞)⁻¹ * C := by
                exact add_le_add_right (mul_le_mul_right (hC k) _) _
      have hupper : Tendsto
          (fun k => (∫⁻ ω, min (g k ω) (R : ℝ≥0∞) ∂P) + (R : ℝ≥0∞)⁻¹ * C)
          atTop (𝓝 ((∫⁻ ω, min (glim ω) (R : ℝ≥0∞) ∂P) + (R : ℝ≥0∞)⁻¹ * C)) :=
        htrunc_tendsto.add tendsto_const_nhds
      exact le_of_tendsto_of_tendsto hgL hupper (Eventually.of_forall hstep)
    have hmin_mono : Monotone (fun R : ℕ => ∫⁻ ω, min (glim ω) (R : ℝ≥0∞) ∂P) := by
      intro a b hab
      refine lintegral_mono fun ω => ?_
      exact min_le_min_left _ (by exact_mod_cast hab)
    have hmin_sup : (⨆ R : ℕ, ∫⁻ ω, min (glim ω) (R : ℝ≥0∞) ∂P) =
        ∫⁻ ω, glim ω ∂P := by
      have hmin_meas : ∀ R : ℕ, Measurable (fun ω => min (glim ω) (R : ℝ≥0∞)) :=
        fun R => hgl_meas.min measurable_const
      have hmin_mono_fun : Monotone (fun R : ℕ => fun ω => min (glim ω) (R : ℝ≥0∞)) := by
        intro a b hab ω
        exact min_le_min_left _ (by exact_mod_cast hab)
      rw [← lintegral_iSup hmin_meas hmin_mono_fun]
      congr 1
      ext ω
      have hsup : (⨆ R : ℕ, (R : ℝ≥0∞)) = ∞ := ENNReal.iSup_natCast
      calc
        (⨆ R : ℕ, min (glim ω) (R : ℝ≥0∞))
            = glim ω ⊓ ⨆ R : ℕ, (R : ℝ≥0∞) := (inf_iSup_eq (glim ω) (fun R : ℕ => (R : ℝ≥0∞))).symm
        _ = glim ω := by rw [hsup, inf_top_eq]
    have hmin_tendsto : Tendsto (fun R : ℕ => ∫⁻ ω, min (glim ω) (R : ℝ≥0∞) ∂P)
        atTop (𝓝 (∫⁻ ω, glim ω ∂P)) := by
      simpa [hmin_sup] using tendsto_atTop_iSup hmin_mono
    have hinv_tendsto : Tendsto (fun R : ℕ => (R : ℝ≥0∞)⁻¹ * C) atTop (𝓝 0) := by
      have hc : Tendsto (fun x : ℝ≥0∞ => x * C) (𝓝 0) (𝓝 (0 * C)) :=
        (ENNReal.continuous_mul_const hCfin).tendsto 0
      have hcomp := hc.comp ENNReal.tendsto_inv_nat_nhds_zero
      simpa only [Function.comp_def, zero_mul] using hcomp
    have hupper_tendsto : Tendsto
        (fun R : ℕ => (∫⁻ ω, min (glim ω) (R : ℝ≥0∞) ∂P) + (R : ℝ≥0∞)⁻¹ * C)
        atTop (𝓝 (∫⁻ ω, glim ω ∂P)) := by
      have := hmin_tendsto.add hinv_tendsto
      simpa using this
    have hev : ∀ᶠ R : ℕ in atTop, L ≤
        (∫⁻ ω, min (glim ω) (R : ℝ≥0∞) ∂P) + (R : ℝ≥0∞)⁻¹ * C :=
      eventually_atTop.2 ⟨1, fun R hR => hbound_R R hR⟩
    exact ge_of_tendsto hupper_tendsto hev
  exact le_antisymm hle_fatou hle_other

private lemma lmoment_real (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 ≤ l) (t : ℝ≥0) :
    lmoment P X l t = ENNReal.ofReal (Real.exp ((t : ℝ) * T.psi l)) := by
  have hex : ∀ k : ℕ, ∃ q : ℚ≥0, (t : ℝ) < (q : ℝ) ∧
      (q : ℝ) < (t : ℝ) + 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show (t : ℝ) < (t : ℝ) + 1 / ((k : ℝ) + 1) by
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith)
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_trans (NNReal.coe_nonneg t) hq1.le
    have hq0' : (0 : ℚ) ≤ q := by exact_mod_cast hq0
    exact ⟨⟨q, hq0'⟩, hq1, hq2⟩
  choose q hqt hq_up using hex
  let τ : ℕ → ℝ≥0 := fun k => (q k : ℝ≥0)
  have hτ_gt : ∀ k, t < τ k := fun k => by exact_mod_cast hqt k
  have hτ_upper : ∀ k, (τ k : ℝ) < (t : ℝ) + 1 := by
    intro k
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have h := hq_up k
    have hτ : (τ k : ℝ) = (q k : ℝ) := rfl
    rw [hτ]
    linarith
  have hτ_tendsto : Tendsto τ atTop (𝓝 t) := by
    apply NNReal.tendsto_coe.mp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    · have hup : Tendsto (fun k : ℕ => (t : ℝ) + 1 / ((k : ℝ) + 1))
          atTop (𝓝 ((t : ℝ) + 0)) :=
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using hup
    · intro k
      exact (hτ_gt k).le
    · intro k
      have hτ_coe : ((τ k : ℝ≥0) : ℝ) = (q k : ℝ) := by
        simp [τ, NNRat.cast_def]
      dsimp only
      rw [hτ_coe]
      simpa [one_div] using (hq_up k).le
  let Y : ℝ≥0 → Ω → ℝ := fun r ω => DLoc.eval r (X ω)
  let g : ℕ → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (Real.exp (-l * Y (τ k) ω))
  let glim : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-l * Y t ω))
  have hY_meas : ∀ r, Measurable (Y r) := fun r =>
    (DLoc.measurable_eval r).comp hX.measurable
  have hg_meas : ∀ k, Measurable (g k) := fun k =>
    ENNReal.measurable_ofReal.comp (measurable_exp_eval hX l (τ k))
  have hgl_meas : Measurable glim :=
    ENNReal.measurable_ofReal.comp (measurable_exp_eval hX l t)
  have hg_lim : ∀ᵐ ω ∂P, Tendsto (fun k => g k ω) atTop (𝓝 (glim ω)) := by
    refine Eventually.of_forall fun ω => ?_
    have hxω : IsCadlag (fun s : ℝ≥0 => DLoc.eval s (X ω)) := (X ω).2
    have hτw : Tendsto τ atTop (𝓝[>] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hτ_tendsto, Eventually.of_forall fun k => hτ_gt k⟩
    have hYlim : Tendsto (fun k => Y (τ k) ω) atTop (𝓝 (Y t ω)) :=
      (hxω.isRightContinuous t).tendsto.comp hτw
    have harg : Tendsto (fun k => -l * Y (τ k) ω) atTop (𝓝 (-l * Y t ω)) :=
      tendsto_const_nhds.mul hYlim
    have hexp_lim : Tendsto (fun k => Real.exp (-l * Y (τ k) ω))
        atTop (𝓝 (Real.exp (-l * Y t ω))) :=
      (Real.continuous_exp.tendsto _).comp harg
    exact ENNReal.tendsto_ofReal hexp_lim
  have hgL : Tendsto (fun k => ∫⁻ ω, g k ω ∂P) atTop
      (𝓝 (ENNReal.ofReal (Real.exp ((t : ℝ) * T.psi l)))) := by
    have hτR : Tendsto (fun k => (τ k : ℝ)) atTop (𝓝 (t : ℝ)) :=
      NNReal.tendsto_coe.mpr hτ_tendsto
    have harg : Tendsto (fun k => (τ k : ℝ) * T.psi l) atTop
        (𝓝 ((t : ℝ) * T.psi l)) := hτR.mul_const (T.psi l)
    have hexp : Tendsto (fun k => Real.exp ((τ k : ℝ) * T.psi l)) atTop
        (𝓝 (Real.exp ((t : ℝ) * T.psi l))) :=
      (Real.continuous_exp.tendsto _).comp harg
    have hEq : (fun k => ∫⁻ ω, g k ω ∂P) =
        fun k => ENNReal.ofReal (Real.exp ((τ k : ℝ) * T.psi l)) := by
      funext k
      exact lmoment_nnrat hX hl (q k)
    rw [hEq]
    exact ENNReal.tendsto_ofReal hexp
  have h2l : 0 ≤ 2 * l := by nlinarith
  have h2l_bdd : ∀ k, ∫⁻ ω, (g k ω) ^ 2 ∂P ≤
      ENNReal.ofReal (Real.exp (max 0 (((t : ℝ) + 1) * T.psi (2 * l)))) := by
    intro k
    have hEq : ∫⁻ ω, (g k ω) ^ 2 ∂P = lmoment P X (2 * l) (τ k) := by
      unfold lmoment
      refine lintegral_congr fun ω => ?_
      dsimp [g, Y]
      have hpow : (ENNReal.ofReal (Real.exp (-l * DLoc.eval (τ k) (X ω)))) ^ 2 =
          ENNReal.ofReal ((Real.exp (-l * DLoc.eval (τ k) (X ω))) ^ 2) :=
        (ENNReal.ofReal_pow (Real.exp_pos _).le 2).symm
      rw [hpow]
      congr 2
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hEq, lmoment_nnrat hX h2l (q k)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hτ_nonneg : 0 ≤ (τ k : ℝ) := NNReal.coe_nonneg _
    have hτ_top : (τ k : ℝ) ≤ (t : ℝ) + 1 := (hτ_upper k).le
    have hmax : (τ k : ℝ) * T.psi (2 * l) ≤ max 0 (((t : ℝ) + 1) * T.psi (2 * l)) := by
      by_cases hpsi : 0 ≤ T.psi (2 * l)
      · have := mul_le_mul_of_nonneg_right hτ_top hpsi
        exact le_trans this (le_max_right _ _)
      · have hle0 : (τ k : ℝ) * T.psi (2 * l) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hτ_nonneg (le_of_not_ge hpsi)
        exact le_trans hle0 (le_max_left _ _)
    exact Real.exp_le_exp.mpr hmax
  have hmain : ∫⁻ ω, glim ω ∂P = ENNReal.ofReal (Real.exp ((t : ℝ) * T.psi l)) := by
    refine lintegral_eq_of_tendsto_of_sq_le (P := P) hg_meas hgl_meas
      (fun k => (hg_meas k).pow_const 2) hg_lim hgL ?_ h2l_bdd ?_
    · intro k
      exact Eventually.of_forall fun ω => le_rfl
    · exact ENNReal.ofReal_ne_top
  exact hmain

theorem laplace_eval (hX : IsLevyProcess T X P) (t : ℝ≥0) {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fun ω => Real.exp (-l * DLoc.eval t (X ω))) P ∧
      ∫ ω, Real.exp (-l * DLoc.eval t (X ω)) ∂P = Real.exp (t * T.psi l) := by
  have hlin := lmoment_real hX hl t
  let f : Ω → ℝ := fun ω => Real.exp (-l * DLoc.eval t (X ω))
  have hmeas_f : AEStronglyMeasurable f P :=
    (measurable_exp_eval hX l t).aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[P] f := Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hlin_ne_top : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≠ ∞ := by
    change lmoment P X l t ≠ ∞
    rw [hlin]
    exact ENNReal.ofReal_ne_top
  have hint : Integrable f P :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas_f hnonneg).mp hlin_ne_top
  refine ⟨hint, ?_⟩
  have hofReal : ENNReal.ofReal (∫ ω, f ω ∂P) = ENNReal.ofReal (Real.exp ((t : ℝ) * T.psi l)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnonneg]
    change lmoment P X l t = _
    exact hlin
  have hint_nonneg : 0 ≤ ∫ ω, f ω ∂P := integral_nonneg_of_ae hnonneg
  exact (ENNReal.ofReal_eq_ofReal_iff hint_nonneg (Real.exp_pos _).le).mp hofReal


private lemma tendsto_nat_mul_exp_neg_sqrt (K c : ℝ) (hK : 0 < K) (hc : 0 < c) :
    Tendsto (fun m : ℕ => (m : ℝ) * Real.exp (-c * Real.sqrt ((m : ℝ) / K)))
      atTop (𝓝 0) := by
  have hsqrt_arg : Tendsto (fun m : ℕ => (m : ℝ) / K) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hK
  have hsqrt : Tendsto (fun m : ℕ => Real.sqrt ((m : ℝ) / K)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hsqrt_arg
  have hx : Tendsto (fun m : ℕ => c * Real.sqrt ((m : ℝ) / K)) atTop atTop :=
    hsqrt.const_mul_atTop hc
  have hpow : Tendsto
      (fun m : ℕ => (c * Real.sqrt ((m : ℝ) / K)) ^ 2 *
        Real.exp (-(c * Real.sqrt ((m : ℝ) / K)))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hx
  have hconst : Tendsto
      (fun m : ℕ => (K / c ^ 2) * ((c * Real.sqrt ((m : ℝ) / K)) ^ 2 *
        Real.exp (-(c * Real.sqrt ((m : ℝ) / K))))) atTop (𝓝 0) := by
    simpa using hpow.const_mul (K / c ^ 2)
  refine hconst.congr fun m => ?_
  have hcne : c ≠ 0 := hc.ne'
  have hsqrt_sq : Real.sqrt ((m : ℝ) / K) ^ 2 = (m : ℝ) / K := by
    exact Real.sq_sqrt (by positivity)
  field_simp [hcne, hK.ne']
  rw [hsqrt_sq]
  field_simp [hK.ne']

private lemma jump_subset_grid_event {K : ℕ} (hK : 0 < K) {a : ℝ} (ha : 0 < a)
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {t : ℝ≥0} (ht0 : 0 < t) (htK : t ≤ (K : ℝ≥0))
    (hjump : a < Function.leftLim x t - x t) :
    ∀ᶠ m : ℕ in atTop, ∃ i : ℕ, i < m ∧
      x (((i + 1 : ℕ) : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) -
        x ((i : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) < -a / 2 := by
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht0
  have hLlim : Tendsto x (𝓝[<] t) (𝓝 (Function.leftLim x t)) :=
    hx.tendsto_nhdsLT_leftLim t
  have hRlim : Tendsto x (𝓝[>] t) (𝓝 (x t)) :=
    (hx.isRightContinuous t).tendsto
  have hLlow_ev : ∀ᶠ s in 𝓝[<] t, Function.leftLim x t - a / 4 < x s :=
    (tendsto_order.1 hLlim).1 _ (by linarith)
  obtain ⟨u, hut, hu⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht0).1 hLlow_ev
  have hRhigh_ev : ∀ᶠ s in 𝓝[>] t, x s < x t + a / 4 :=
    (tendsto_order.1 hRlim).2 _ (by linarith)
  obtain ⟨v, htv, hv⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' (show t < t + 1 by simp)).1 hRhigh_ev
  have hu_lt_t_R : (u : ℝ) < (t : ℝ) := by exact_mod_cast hut
  have ht_lt_v_R : (t : ℝ) < (v : ℝ) := by exact_mod_cast htv
  let δ : ℝ := min ((t : ℝ) - (u : ℝ)) ((v : ℝ) - (t : ℝ))
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hh_tendsto : Tendsto (fun m : ℕ => (K : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ m : ℕ in atTop, (K : ℝ) / (m : ℝ) < δ :=
    (tendsto_order.1 hh_tendsto).2 δ hδ
  filter_upwards [hsmall, eventually_ge_atTop 1] with m hsmall_m hm1
  have hmpos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  let h : ℝ≥0 := (K : ℝ≥0) / (m : ℝ≥0)
  have hhR : (h : ℝ) = (K : ℝ) / (m : ℝ) := by
    simp [h]
  have hhpos : 0 < (h : ℝ) := by
    rw [hhR]
    exact div_pos hKreal hmR
  have hh_lt : (h : ℝ) < δ := by simpa [hhR] using hsmall_m
  have hh_lt_tu : (h : ℝ) < (t : ℝ) - (u : ℝ) := by
    have := lt_of_lt_of_le hh_lt (min_le_left _ _)
    simpa using this
  have hh_lt_vt : (h : ℝ) < (v : ℝ) - (t : ℝ) := by
    have := lt_of_lt_of_le hh_lt (min_le_right _ _)
    simpa using this
  let j : ℕ := Nat.ceil ((t : ℝ) / (h : ℝ))
  let i : ℕ := j - 1
  have htr_pos : 0 < (t : ℝ) / (h : ℝ) := div_pos htR hhpos
  have hj_pos : 0 < j := Nat.ceil_pos.mpr htr_pos
  have hi_succ : i + 1 = j := by omega
  have hsi_lt_t : (i : ℝ) * (h : ℝ) < (t : ℝ) := by
    have hlt := Nat.ceil_lt_add_one htr_pos.le
    have hiR : (i : ℝ) = (j : ℝ) - 1 := by
      dsimp [i]
      rw [Nat.cast_sub (show 1 ≤ j by omega)]
      norm_num
    rw [hiR]
    have hdiv : (t : ℝ) / (h : ℝ) * (h : ℝ) = (t : ℝ) :=
      div_mul_cancel₀ _ hhpos.ne'
    nlinarith
  have ht_le_sj : (t : ℝ) ≤ (j : ℝ) * (h : ℝ) := by
    have hle := Nat.le_ceil ((t : ℝ) / (h : ℝ))
    have hdiv : (t : ℝ) / (h : ℝ) * (h : ℝ) = (t : ℝ) :=
      div_mul_cancel₀ _ hhpos.ne'
    nlinarith
  have hsj_lt_v : (j : ℝ) * (h : ℝ) < (v : ℝ) := by
    have hlt := Nat.ceil_lt_add_one htr_pos.le
    have hjh_le : (j : ℝ) * (h : ℝ) ≤ (t : ℝ) + (h : ℝ) := by
      have : (j : ℝ) < (t : ℝ) / (h : ℝ) + 1 := hlt
      have := mul_le_mul_of_nonneg_right this.le hhpos.le
      have hdiv : (t : ℝ) / (h : ℝ) * (h : ℝ) = (t : ℝ) :=
        div_mul_cancel₀ _ hhpos.ne'
      nlinarith
    linarith
  have htj_le_m : (t : ℝ) / (h : ℝ) ≤ (m : ℝ) := by
    rw [div_le_iff₀ hhpos]
    have hmh : (m : ℝ) * (h : ℝ) = (K : ℝ) := by
      rw [hhR]
      field_simp [hmR.ne']
    rw [hmh]
    exact_mod_cast htK
  have hj_le_m : j ≤ m := Nat.ceil_le.mpr htj_le_m
  have hi_lt_m : i < m := by omega
  have hu_lt_si : (u : ℝ) < (i : ℝ) * (h : ℝ) := by
    have hgate : (t : ℝ) ≤ (i : ℝ) * (h : ℝ) + (h : ℝ) := by
      have hiR : (i : ℝ) = (j : ℝ) - 1 := by
        dsimp [i]
        rw [Nat.cast_sub (show 1 ≤ j by omega)]
        norm_num
      nlinarith [ht_le_sj]
    linarith
  have hsi_pos_lt : ((i : ℝ≥0) * h : ℝ≥0) < t := by
    exact_mod_cast hsi_lt_t
  have hu_lt_si' : u < (i : ℝ≥0) * h := by
    exact_mod_cast hu_lt_si
  have hLxsi : Function.leftLim x t - a / 4 < x ((i : ℝ≥0) * h) :=
    hu ⟨hu_lt_si', hsi_pos_lt⟩
  have ht_le_sj' : t ≤ (j : ℝ≥0) * h := by
    exact_mod_cast ht_le_sj
  have hsj_lt_v' : (j : ℝ≥0) * h < v := by
    exact_mod_cast hsj_lt_v
  have hxsj_high : x ((j : ℝ≥0) * h) < x t + a / 4 := by
    rcases eq_or_lt_of_le ht_le_sj' with heq | hlt
    · rw [← heq]
      linarith
    · exact hv ⟨hlt, hsj_lt_v'⟩
  refine ⟨i, hi_lt_m, ?_⟩
  have hcast : ((i + 1 : ℕ) : ℝ≥0) = (j : ℝ≥0) := by
    rw [hi_succ]
  rw [hcast]
  linarith

private lemma measure_neg_increment_le (hX : IsLevyProcess T X P)
    {K : ℕ} (hK : 0 < K) {a : ℝ} {m i : ℕ} (hm : 0 < m) :
    P {ω | DLoc.eval (((i + 1 : ℕ) : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω) -
        DLoc.eval ((i : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω) < -a / 2} ≤
      ENNReal.ofReal (Real.exp (((K : ℝ≥0) / (m : ℝ≥0) : ℝ) * T.psi
        (Real.sqrt ((m : ℝ) / (K : ℝ))) - Real.sqrt ((m : ℝ) / (K : ℝ)) * a / 2)) := by
  let h : ℝ≥0 := (K : ℝ≥0) / (m : ℝ≥0)
  let l : ℝ := Real.sqrt ((m : ℝ) / (K : ℝ))
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hhpos : 0 < h := by
    dsimp [h]
    exact div_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hm)
  have hl_nonneg : 0 ≤ l := Real.sqrt_nonneg _
  let Y : ℝ≥0 → Ω → ℝ := fun r ω => DLoc.eval r (X ω)
  have hY_meas : ∀ r, Measurable (Y r) := fun r =>
    (DLoc.measurable_eval r).comp hX.measurable
  have hstat : IdentDistrib (fun ω => Y (((i : ℝ≥0) * h) + h) ω - Y ((i : ℝ≥0) * h) ω)
      (Y h) P P := hX.stationary ((i : ℝ≥0) * h) h
  have hsum : ((i : ℝ≥0) * h) + h = (((i + 1 : ℕ) : ℝ≥0) * h) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hstat' : IdentDistrib (fun ω => Y (((i + 1 : ℕ) : ℝ≥0) * h) ω -
      Y ((i : ℝ≥0) * h) ω) (Y h) P P := by
    simpa [hsum] using hstat
  have hsame : P {ω | Y (((i + 1 : ℕ) : ℝ≥0) * h) ω - Y ((i : ℝ≥0) * h) ω < -a / 2} =
      P {ω | Y h ω < -a / 2} := by
    simpa [Set.preimage, Y] using hstat'.measure_mem_eq (s := Set.Iio (-a / 2)) measurableSet_Iio
  rw [hsame]
  have hlap := laplace_eval hX h hl_nonneg
  have hZ_int : Integrable (fun ω => Real.exp (l * (-Y h ω))) P := by
    convert hlap.1 using 1
    ext ω
    congr 1
    ring
  have hInt : ∫ ω, Real.exp (l * (-Y h ω)) ∂P = Real.exp ((h : ℝ) * T.psi l) := by
    calc
      ∫ ω, Real.exp (l * (-Y h ω)) ∂P
          = ∫ ω, Real.exp (-l * DLoc.eval h (X ω)) ∂P := by
            refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
            dsimp [Y]
            congr 1
            ring
      _ = Real.exp ((h : ℝ) * T.psi l) := hlap.2
  have hset_sub : P.real {ω | Y h ω < -a / 2} ≤
      P.real {ω | Real.exp (l * (a / 2)) ≤ Real.exp (l * (-Y h ω))} := by
    refine measureReal_mono ?_
    intro ω hω
    have hYlt : Y h ω < -a / 2 := hω
    have harg : l * (a / 2) ≤ l * (-Y h ω) := by
      apply mul_le_mul_of_nonneg_left _ hl_nonneg
      linarith
    exact Real.exp_le_exp.mpr harg
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun ω => Real.exp (l * (-Y h ω)))
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) hZ_int (Real.exp (l * (a / 2)))
  have hreal : P.real {ω | Y h ω < -a / 2} ≤
      Real.exp ((h : ℝ) * T.psi l - l * a / 2) := by
    have hdiv : P.real {ω | Real.exp (l * (a / 2)) ≤ Real.exp (l * (-Y h ω))} ≤
        (Real.exp (l * (a / 2)))⁻¹ * ∫ ω, Real.exp (l * (-Y h ω)) ∂P := by
      rw [← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
      simpa [mul_comm] using hmarkov
    calc
      P.real {ω | Y h ω < -a / 2}
          ≤ P.real {ω | Real.exp (l * (a / 2)) ≤ Real.exp (l * (-Y h ω))} := hset_sub
      _ ≤ (Real.exp (l * (a / 2)))⁻¹ * ∫ ω, Real.exp (l * (-Y h ω)) ∂P := hdiv
      _ = (Real.exp (l * (a / 2)))⁻¹ * Real.exp ((h : ℝ) * T.psi l) := by rw [hInt]
      _ = Real.exp ((h : ℝ) * T.psi l - l * a / 2) := by
        rw [← Real.exp_neg, ← Real.exp_add]
        congr 1
        ring
  have hfin : P {ω | Y h ω < -a / 2} ≠ ∞ := measure_ne_top _ _
  calc
    P {ω | Y h ω < -a / 2} = ENNReal.ofReal (P.real {ω | Y h ω < -a / 2}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal hfin]
    _ ≤ ENNReal.ofReal (Real.exp ((h : ℝ) * T.psi l - l * a / 2)) :=
      ENNReal.ofReal_le_ofReal hreal


private noncomputable def gridEvent (X : Ω → DLoc) (K : ℕ) (a : ℝ) (m : ℕ) : Set Ω :=
  {ω | ∃ i : ℕ, i < m ∧
    DLoc.eval (((i + 1 : ℕ) : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω) -
      DLoc.eval ((i : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω) < -a / 2}

omit [IsProbabilityMeasure P] in
private lemma measurable_gridEvent (hX : IsLevyProcess T X P) (K : ℕ) (a : ℝ) (m : ℕ) :
    MeasurableSet (gridEvent X K a m) := by
  have hE : gridEvent X K a m = ⋃ i ∈ Finset.range m,
      {ω | DLoc.eval (((i + 1 : ℕ) : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω) -
        DLoc.eval ((i : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω) < -a / 2} := by
    ext ω
    simp [gridEvent, Finset.mem_range]
  rw [hE]
  refine Finset.measurableSet_biUnion _ ?_
  intro i hi
  have hmeas : Measurable (fun ω =>
      DLoc.eval (((i + 1 : ℕ) : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω) -
        DLoc.eval ((i : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω)) :=
    ((DLoc.measurable_eval _).comp hX.measurable).sub
      ((DLoc.measurable_eval _).comp hX.measurable)
  exact measurableSet_lt hmeas measurable_const

private lemma measure_gridEvent_le (hX : IsLevyProcess T X P) {K : ℕ} (hK : 0 < K)
    {a : ℝ} {m : ℕ} (hm : 0 < m) :
    P (gridEvent X K a m) ≤ (m : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (((K : ℝ≥0) / (m : ℝ≥0) : ℝ) * T.psi
        (Real.sqrt ((m : ℝ) / (K : ℝ))) -
          Real.sqrt ((m : ℝ) / (K : ℝ)) * a / 2)) := by
  have hE : gridEvent X K a m = ⋃ i ∈ Finset.range m,
      {ω | DLoc.eval (((i + 1 : ℕ) : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω) -
        DLoc.eval ((i : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω) < -a / 2} := by
    ext ω
    simp [gridEvent, Finset.mem_range]
  rw [hE]
  calc
    P (⋃ i ∈ Finset.range m,
        {ω | DLoc.eval (((i + 1 : ℕ) : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω) -
          DLoc.eval ((i : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω) < -a / 2})
        ≤ ∑ i ∈ Finset.range m, P
          {ω | DLoc.eval (((i + 1 : ℕ) : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω) -
            DLoc.eval ((i : ℝ≥0) * ((K : ℝ≥0) / (m : ℝ≥0))) (X ω) < -a / 2} :=
          measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ Finset.range m,
        ENNReal.ofReal (Real.exp (((K : ℝ≥0) / (m : ℝ≥0) : ℝ) * T.psi
          (Real.sqrt ((m : ℝ) / (K : ℝ))) -
            Real.sqrt ((m : ℝ) / (K : ℝ)) * a / 2)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact measure_neg_increment_le hX hK hm
    _ = (m : ℝ≥0∞) * ENNReal.ofReal (Real.exp (((K : ℝ≥0) / (m : ℝ≥0) : ℝ) * T.psi
          (Real.sqrt ((m : ℝ) / (K : ℝ))) -
            Real.sqrt ((m : ℝ) / (K : ℝ)) * a / 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma exists_gridEvent_bound (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {K : ℕ} (hK : 0 < K) {a : ℝ} :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      P (gridEvent X K a m) ≤ ENNReal.ofReal (Real.exp C *
        ((m : ℝ) * Real.exp (-(a / 2) * Real.sqrt ((m : ℝ) / (K : ℝ))))) := by
  obtain ⟨C, hCpos, hpsi⟩ := exists_psi_le_sq hT
  refine ⟨C, hCpos, ?_⟩
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  filter_upwards [eventually_ge_atTop K, eventually_gt_atTop 0] with m hmK hmpos
  let h : ℝ≥0 := (K : ℝ≥0) / (m : ℝ≥0)
  let l : ℝ := Real.sqrt ((m : ℝ) / (K : ℝ))
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hhR : (h : ℝ) = (K : ℝ) / (m : ℝ) := by
    simp [h]
  have hl_sq : l ^ 2 = (m : ℝ) / (K : ℝ) := by
    dsimp [l]
    exact Real.sq_sqrt (by positivity)
  have hhl2 : (h : ℝ) * l ^ 2 = 1 := by
    rw [hl_sq, hhR]
    field_simp [hKreal.ne', hmR.ne']
  have hl1 : 1 ≤ l := by
    dsimp [l]
    rw [Real.one_le_sqrt]
    rw [one_le_div hKreal]
    exact_mod_cast hmK
  have hψl : T.psi l ≤ C * l ^ 2 := hpsi l hl1
  have hhψ : (h : ℝ) * T.psi l ≤ C := by
    calc
      (h : ℝ) * T.psi l ≤ (h : ℝ) * (C * l ^ 2) :=
        mul_le_mul_of_nonneg_left hψl (NNReal.coe_nonneg h)
      _ = C * ((h : ℝ) * l ^ 2) := by ring
      _ = C := by rw [hhl2, mul_one]
  have hExp_le : Real.exp ((h : ℝ) * T.psi l - l * a / 2) ≤
      Real.exp C * Real.exp (-(a / 2) * l) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hgrid := measure_gridEvent_le hX hK hmpos (a := a) (m := m)
  calc
    P (gridEvent X K a m)
        ≤ (m : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((h : ℝ) * T.psi l - l * a / 2)) := hgrid
    _ ≤ (m : ℝ≥0∞) * ENNReal.ofReal (Real.exp C * Real.exp (-(a / 2) * l)) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal hExp_le) _
    _ = ENNReal.ofReal (Real.exp C *
          ((m : ℝ) * Real.exp (-(a / 2) * Real.sqrt ((m : ℝ) / (K : ℝ))))) := by
          rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
          congr 1
          dsimp [l]
          ring

private lemma measure_jump_event_zero (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {K : ℕ} (hK : 0 < K) {a : ℝ} (ha : 0 < a) :
    P {ω | ∃ t : ℝ≥0, 0 < t ∧ t ≤ (K : ℝ≥0) ∧
      a < Function.leftLim (fun s => DLoc.eval s (X ω)) t - DLoc.eval t (X ω)} = 0 := by
  let E : ℕ → Set Ω := fun m => gridEvent X K a m
  have hE_meas : ∀ m, MeasurableSet (E m) := fun m => measurable_gridEvent hX K a m
  obtain ⟨C, hCpos, hbound⟩ := exists_gridEvent_bound hT hX hK (a := a)
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have ha2 : 0 < a / 2 := by linarith
  have hb_tendsto : Tendsto
      (fun m : ℕ => Real.exp C * ((m : ℝ) * Real.exp (-(a / 2) * Real.sqrt ((m : ℝ) / (K : ℝ)))))
      atTop (𝓝 0) := by
    have h0 := tendsto_nat_mul_exp_neg_sqrt (K : ℝ) (a / 2) hKreal ha2
    simpa using h0.const_mul (Real.exp C)
  have hbound_tendsto : Tendsto
      (fun m : ℕ => ENNReal.ofReal (Real.exp C *
        ((m : ℝ) * Real.exp (-(a / 2) * Real.sqrt ((m : ℝ) / (K : ℝ)))))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hb_tendsto
  have hE_tendsto : Tendsto (fun m : ℕ => P (E m)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
      (Eventually.of_forall fun _ => bot_le) hbound
  let Cset : ℕ → Set Ω := fun N => ⋂ m, ⋂ (_ : N ≤ m), E m
  have hCmono : Monotone Cset := by
    intro N N' hNN' ω hω
    simp only [Cset, Set.mem_iInter] at hω ⊢
    intro m hm
    exact hω m (le_trans hNN' hm)
  have hCsubsetE : ∀ N, Cset N ⊆ E N := by
    intro N ω hω
    exact (Set.mem_iInter.mp (Set.mem_iInter.mp hω N)) le_rfl
  let L : Set Ω := liminf E atTop
  have hL_eq : L = ⋃ N, Cset N := by
    simp only [L, Cset, Filter.liminf_eq_iSup_iInf_of_nat, Set.iSup_eq_iUnion,
      Set.iInf_eq_iInter]
  have hL_zero : P L = 0 := by
    apply le_antisymm _ bot_le
    refine ENNReal.le_of_forall_pos_le_add (b := 0) ?_
    intro ε hε _
    have hεpos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := by exact_mod_cast hε
    have hev_lt : ∀ᶠ m : ℕ in atTop, P (E m) < (ε : ℝ≥0∞) :=
      (tendsto_order.1 hE_tendsto).2 (ε : ℝ≥0∞) hεpos
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev_lt
    rw [hL_eq, hCmono.measure_iUnion]
    refine iSup_le fun N => ?_
    by_cases hN : N0 ≤ N
    · simpa using ((measure_mono (hCsubsetE N)).trans_lt (hN0 N hN)).le
    · have hle : N ≤ N0 := le_of_not_ge hN
      simpa using ((measure_mono ((hCmono hle).trans (hCsubsetE N0))).trans_lt
        (hN0 N0 le_rfl)).le
  refine le_antisymm ?_ bot_le
  have hsubset : {ω | ∃ t : ℝ≥0, 0 < t ∧ t ≤ (K : ℝ≥0) ∧
      a < Function.leftLim (fun s => DLoc.eval s (X ω)) t - DLoc.eval t (X ω)} ⊆ L := by
    intro ω hω
    rw [mem_liminf_iff_eventually_mem]
    rcases hω with ⟨t, ht0, htK, hjump⟩
    exact jump_subset_grid_event hK ha (X ω).2 ht0 htK hjump
  exact (measure_mono hsubset).trans_eq hL_zero

/-- Almost surely, the process has no negative jump. -/
theorem ae_leftLim_le (hT : T.Admissible) (hX : IsLevyProcess T X P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Function.leftLim (fun s => DLoc.eval s (X ω)) t ≤ DLoc.eval t (X ω) := by
  rw [ae_iff]
  let bad : Set Ω := {ω | ¬ ∀ t : ℝ≥0,
    Function.leftLim (fun s => DLoc.eval s (X ω)) t ≤ DLoc.eval t (X ω)}
  change P bad = 0
  let PosRat := {q : ℚ // 0 < (q : ℝ)}
  let J : ℕ → PosRat → Set Ω := fun K a =>
    {ω | ∃ t : ℝ≥0, 0 < t ∧ t ≤ (K : ℝ≥0) ∧
      (a : ℝ) < Function.leftLim (fun s => DLoc.eval s (X ω)) t - DLoc.eval t (X ω)}
  have hJnull : ∀ (K : ℕ) (a : PosRat), P (J K a) = 0 := by
    intro K a
    by_cases hK : K = 0
    · have hEmpty : J K a = ∅ := by
        ext ω
        simp only [J, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨t, ht0, htK, -⟩
        rw [hK] at htK
        have htK' : t ≤ 0 := by simpa using htK
        have htbot : t = 0 := le_antisymm htK' bot_le
        exact lt_irrefl (0 : ℝ≥0) (htbot ▸ ht0)
      rw [hEmpty]
      simp
    · have hKpos : 0 < K := Nat.pos_of_ne_zero hK
      exact measure_jump_event_zero hT hX hKpos a.property
  have hUnion_null : P (⋃ K : ℕ, ⋃ a : PosRat, J K a) = 0 := by
    refine measure_iUnion_null fun K => measure_iUnion_null fun a => hJnull K a
  have hBad_subset : bad ⊆ ⋃ K : ℕ, ⋃ a : PosRat, J K a := by
    intro ω hω
    have hnot : ¬ ∀ t : ℝ≥0,
        Function.leftLim (fun s => DLoc.eval s (X ω)) t ≤ DLoc.eval t (X ω) := hω
    push Not at hnot
    rcases hnot with ⟨t, htlt⟩
    have ht0 : 0 < t := by
      by_contra h
      have htbot : t = 0 := le_antisymm (le_of_not_gt h) bot_le
      have hleft0 : Function.leftLim (fun s : ℝ≥0 => DLoc.eval s (X ω)) 0 =
          DLoc.eval 0 (X ω) :=
        leftLim_eq_of_isBot (f := fun s : ℝ≥0 => DLoc.eval s (X ω))
          (show IsBot (0 : ℝ≥0) from fun _ => bot_le)
      rw [htbot, hleft0] at htlt
      exact lt_irrefl _ htlt
    let K : ℕ := Nat.ceil (t : ℝ) + 1
    have hKpos : 0 < K := by omega
    have htK : t ≤ (K : ℝ≥0) := by
      have hle : (t : ℝ) ≤ (Nat.ceil (t : ℝ) : ℝ) + 1 :=
        (Nat.le_ceil (t : ℝ)).trans (by norm_num)
      exact_mod_cast hle
    have hdiff_pos : 0 < Function.leftLim (fun s => DLoc.eval s (X ω)) t -
        DLoc.eval t (X ω) := sub_pos.mpr htlt
    obtain ⟨q, hq0, hqdiff⟩ := exists_rat_btwn hdiff_pos
    let a : PosRat := ⟨q, hq0⟩
    refine Set.mem_iUnion.mpr ⟨K, Set.mem_iUnion.mpr ⟨a, ?_⟩⟩
    exact ⟨t, ht0, htK, hqdiff⟩
  exact le_antisymm ((measure_mono hBad_subset).trans_eq hUnion_null) bot_le

end LevyMaps
