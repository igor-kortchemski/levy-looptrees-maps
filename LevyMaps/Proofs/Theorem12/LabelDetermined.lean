module

public import LevyMaps.Proofs.Theorem12.LabelEstimates
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Data.Finset.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Uniqueness of the joint law of a path and of its labels from characteristic functions at uniform times
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval BoundedContinuousFunction RealInnerProductSpace

private lemma isOpenPosMeasure_volume_I : Measure.IsOpenPosMeasure (volume : Measure I) := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨x, hxU⟩ := hne
  rw [Metric.isOpen_iff] at hU
  obtain ⟨r, hr, hball⟩ := hU x hxU
  let a : I := ⟨max 0 ((x : ℝ) - r / 2),
    le_max_left _ _,
    max_le (by norm_num) (by linarith [(x : I).2.2, hr])⟩
  let b : I := ⟨min 1 ((x : ℝ) + r / 2),
    by
      rw [min_def]
      split_ifs with h
      · norm_num
      · linarith [(x : I).2.1, hr],
    min_le_left _ _⟩
  have hab : a < b := by
    change max 0 ((x : ℝ) - r / 2) < min 1 ((x : ℝ) + r / 2)
    apply lt_min
    · apply max_lt
      · norm_num
      · linarith [(x : I).2.2, hr]
    · apply max_lt
      · linarith [(x : I).2.1, hr]
      · linarith
  have hsub : Set.Ico a b ⊆ U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor
    · have hy1 : (a : ℝ) ≤ (y : ℝ) := hy.1
      have ha1 : (x : ℝ) - r / 2 ≤ (a : ℝ) := le_max_right _ _
      linarith
    · have hy2 : (y : ℝ) < (b : ℝ) := hy.2
      have hb2 : (b : ℝ) ≤ (x : ℝ) + r / 2 := min_le_right _ _
      linarith
  have hpos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (by exact_mod_cast hab)
  have hvol : volume (Set.Ico a b) = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) :=
    unitInterval.volume_Ico a b
  have hle : volume (Set.Ico a b) ≤ volume U := measure_mono hsub
  rw [hvol] at hle
  exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos) hle)

private lemma isOpenPosMeasure_labelLimitTimeLaw (q : ℕ) :
    Measure.IsOpenPosMeasure (labelLimitTimeLaw q) := by
  unfold labelLimitTimeLaw
  have : Measure.IsOpenPosMeasure (volume : Measure I) := isOpenPosMeasure_volume_I
  infer_instance

private lemma continuous_integral_exp_labels
    (q : ℕ) (u : Fin q → ℝ) (F : D 1 ℝ →ᵇ ℂ) (P : Measure (D 1 ℝ × C(I, ℝ))) [IsFiniteMeasure P] :
    Continuous (fun V : Fin q → I =>
      ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (V a) : ℝ) : ℂ) * Complex.I) ∂P) := by
  refine continuous_of_dominated (bound := fun _ => ‖F‖) ?_ ?_ ?_ ?_
  · intro V
    have hcont : Continuous (fun p : D 1 ℝ × C(I, ℝ) =>
        F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (V a) : ℝ) : ℂ) * Complex.I)) := by
      refine Continuous.mul (F.continuous.comp continuous_fst) ?_
      refine Complex.continuous_exp.comp ?_
      refine Continuous.mul ?_ continuous_const
      refine Complex.continuous_ofReal.comp ?_
      refine continuous_finsetSum Finset.univ fun a _ => ?_
      exact continuous_const.mul ((continuous_eval_const (V a)).comp continuous_snd)
    exact hcont.aestronglyMeasurable
  · intro V
    refine Eventually.of_forall fun p => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact F.norm_coe_le_norm p.1
  · exact integrable_const ‖F‖
  · refine Eventually.of_forall fun p => ?_
    have hcont : Continuous (fun V : Fin q → I =>
        F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (V a) : ℝ) : ℂ) * Complex.I)) := by
      refine Continuous.mul continuous_const ?_
      refine Complex.continuous_exp.comp ?_
      refine Continuous.mul ?_ continuous_const
      refine Complex.continuous_ofReal.comp ?_
      refine continuous_finsetSum Finset.univ fun a _ => ?_
      exact continuous_const.mul (p.2.continuous.comp (continuous_apply a))
    exact hcont


private lemma integral_g_mul_integral_exp_eq
    {q : ℕ} (u : Fin q → ℝ) (F : D 1 ℝ →ᵇ ℂ) (G : (Fin q → I) →ᵇ ℂ)
    {P : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] :
    ∫ V : Fin q → I, G V * (∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (V a) : ℝ) : ℂ) * Complex.I) ∂P)
        ∂(labelLimitTimeLaw q) =
      ∫ z : (D 1 ℝ × C(I, ℝ)) × (Fin q → I),
        (F z.1.1 * G z.2) * Complex.exp (((∑ a : Fin q, u a * z.1.2 (z.2 a) : ℝ) : ℂ) * Complex.I)
          ∂(P.prod (labelLimitTimeLaw q)) := by
  let f : (D 1 ℝ × C(I, ℝ)) × (Fin q → I) → ℂ := fun z =>
    (F z.1.1 * G z.2) * Complex.exp (((∑ a : Fin q, u a * z.1.2 (z.2 a) : ℝ) : ℂ) * Complex.I)
  have hcont : Continuous f := by
    dsimp [f]
    refine Continuous.mul ?_ ?_
    · refine Continuous.mul ?_ ?_
      · exact F.continuous.comp (continuous_fst.comp continuous_fst)
      · exact G.continuous.comp continuous_snd
    · refine Complex.continuous_exp.comp ?_
      refine Continuous.mul ?_ continuous_const
      refine Complex.continuous_ofReal.comp ?_
      refine continuous_finsetSum Finset.univ fun a _ => ?_
      exact continuous_const.mul (continuous_eval.comp
        ((continuous_snd.comp continuous_fst).prodMk
          ((continuous_apply a).comp continuous_snd)))
  have hbound : ∀ᵐ z ∂(P.prod (labelLimitTimeLaw q)), ‖f z‖ ≤ ‖F‖ * ‖G‖ := by
    refine Eventually.of_forall fun z => ?_
    dsimp [f]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_mul (F.norm_coe_le_norm z.1.1) (G.norm_coe_le_norm z.2)
      (norm_nonneg _) (norm_nonneg _)
  have hint : Integrable f (P.prod (labelLimitTimeLaw q)) :=
    Integrable.of_bound hcont.aestronglyMeasurable (‖F‖ * ‖G‖) hbound
  calc
    ∫ V : Fin q → I, G V * (∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (V a) : ℝ) : ℂ) * Complex.I) ∂P)
        ∂(labelLimitTimeLaw q)
        = ∫ V : Fin q → I, ∫ p : D 1 ℝ × C(I, ℝ), f (p, V) ∂P
            ∂(labelLimitTimeLaw q) := by
          apply integral_congr_ae
          filter_upwards with V
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with p
          dsimp [f]
          ring
    _ = ∫ z : (D 1 ℝ × C(I, ℝ)) × (Fin q → I), f z
          ∂(P.prod (labelLimitTimeLaw q)) := (integral_prod_symm f hint).symm

private lemma integral_exp_labels_eq_of_sum_zero
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    {q : ℕ} {u : Fin q → ℝ} (F : D 1 ℝ →ᵇ ℂ)
    (h : ∀ H : (D 1 ℝ × (Fin q → I)) →ᵇ ℂ,
      ∫ p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I),
          H (p.1.1, p.2) * Complex.exp (((∑ a, u a * p.1.2 (p.2 a) : ℝ) : ℂ) * Complex.I)
            ∂(P.prod (labelLimitTimeLaw q)) =
        ∫ p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I),
          H (p.1.1, p.2) * Complex.exp (((∑ a, u a * p.1.2 (p.2 a) : ℝ) : ℂ) * Complex.I)
            ∂(L.prod (labelLimitTimeLaw q))) :
    ∀ V : Fin q → I,
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a, u a * p.2 (V a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a, u a * p.2 (V a) : ℝ) : ℂ) * Complex.I) ∂L := by
  let ΦP : (Fin q → I) → ℂ := fun V =>
    ∫ p : D 1 ℝ × C(I, ℝ),
      F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (V a) : ℝ) : ℂ) * Complex.I) ∂P
  let ΦL : (Fin q → I) → ℂ := fun V =>
    ∫ p : D 1 ℝ × C(I, ℝ),
      F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (V a) : ℝ) : ℂ) * Complex.I) ∂L
  have hcontP : Continuous ΦP := continuous_integral_exp_labels q u F P
  have hcontL : Continuous ΦL := continuous_integral_exp_labels q u F L
  have hG : ∀ G : (Fin q → I) →ᵇ ℂ,
      ∫ V, G V * ΦP V ∂(labelLimitTimeLaw q) =
        ∫ V, G V * ΦL V ∂(labelLimitTimeLaw q) := by
    intro G
    let H : (D 1 ℝ × (Fin q → I)) →ᵇ ℂ :=
      (F.compContinuous ⟨Prod.fst, continuous_fst⟩) *
        (G.compContinuous ⟨Prod.snd, continuous_snd⟩)
    have hH : ∀ (f : D 1 ℝ) (V : Fin q → I), H (f, V) = F f * G V := by
      intro f V
      simp [H]
    have hP := integral_g_mul_integral_exp_eq (q := q) u F G (P := P)
    have hL := integral_g_mul_integral_exp_eq (q := q) u F G (P := L)
    have hEq := h H
    simp_rw [fun z : (D 1 ℝ × C(I, ℝ)) × (Fin q → I) => hH z.1.1 z.2] at hEq
    rw [hP, hL]
    exact hEq
  let w : (Fin q → I) → ℂ := fun V => ΦP V - ΦL V
  have hw_cont : Continuous w := hcontP.sub hcontL
  let Gstar : (Fin q → I) →ᵇ ℂ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun V => star (w V), continuous_star.comp hw_cont⟩
  have hGstar : ∀ V, Gstar V = star (w V) := fun V => rfl
  have hintP : Integrable (fun V => Gstar V * ΦP V) (labelLimitTimeLaw q) := by
    let b : (Fin q → I) →ᵇ ℂ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun V => Gstar V * ΦP V, Gstar.continuous.mul hcontP⟩
    exact Integrable.of_bound b.continuous.aestronglyMeasurable ‖b‖
      (Eventually.of_forall fun V => b.norm_coe_le_norm V)
  have hintL : Integrable (fun V => Gstar V * ΦL V) (labelLimitTimeLaw q) := by
    let b : (Fin q → I) →ᵇ ℂ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun V => Gstar V * ΦL V, Gstar.continuous.mul hcontL⟩
    exact Integrable.of_bound b.continuous.aestronglyMeasurable ‖b‖
      (Eventually.of_forall fun V => b.norm_coe_le_norm V)
  have hzero : ∫ V, Gstar V * w V ∂(labelLimitTimeLaw q) = 0 := by
    have h1 : ∫ V, Gstar V * ΦP V ∂(labelLimitTimeLaw q) =
        ∫ V, Gstar V * ΦL V ∂(labelLimitTimeLaw q) := hG Gstar
    rw [← sub_eq_zero] at h1
    rw [← h1, ← integral_sub hintP hintL]
    apply integral_congr_ae
    exact Eventually.of_forall fun V => by dsimp [w]; ring
  have hzero' : ∫ V, ((‖w V‖ ^ 2 : ℝ) : ℂ) ∂(labelLimitTimeLaw q) = 0 := by
    rw [← hzero]
    apply integral_congr_ae
    exact Eventually.of_forall fun V => by
      change ((‖w V‖ ^ 2 : ℝ) : ℂ) = Gstar V * w V
      rw [hGstar V, Complex.star_def, mul_comm, Complex.mul_conj']
      norm_cast
  have hreal : ∫ V, ‖w V‖ ^ 2 ∂(labelLimitTimeLaw q) = 0 := by
    have h2 : ∫ V, ((‖w V‖ ^ 2 : ℝ) : ℂ) ∂(labelLimitTimeLaw q) =
        ((∫ V, ‖w V‖ ^ 2 ∂(labelLimitTimeLaw q) : ℝ) : ℂ) :=
      integral_ofReal
    rw [h2] at hzero'
    exact Complex.ofReal_eq_zero.mp hzero'
  have hint_sq : Integrable (fun V : Fin q → I => ‖w V‖ ^ 2) (labelLimitTimeLaw q) := by
    let b : (Fin q → I) →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun V => ‖w V‖ ^ 2, (hw_cont.norm).pow 2⟩
    exact Integrable.of_bound b.continuous.aestronglyMeasurable ‖b‖
      (Eventually.of_forall fun V => b.norm_coe_le_norm V)
  have hae_sq : ∀ᵐ V ∂(labelLimitTimeLaw q), ‖w V‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun V => sq_nonneg _) hint_sq).mp hreal
  have hae : ΦP =ᵐ[labelLimitTimeLaw q] ΦL := by
    filter_upwards [hae_sq] with V hV
    have hnorm : ‖w V‖ = 0 := sq_eq_zero_iff.mp hV
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have : Measure.IsOpenPosMeasure (labelLimitTimeLaw q) :=
    isOpenPosMeasure_labelLimitTimeLaw q
  have hfun : ΦP = ΦL := (Continuous.ae_eq_iff_eq (labelLimitTimeLaw q) hcontP hcontL).mp hae
  intro V
  exact congrFun hfun V

private lemma integral_exp_labels_eq
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    (hP : ∀ᵐ p ∂P, p.2 0 = 0) (hL : ∀ᵐ p ∂L, p.2 0 = 0)
    (h : ∀ (q : ℕ) (u : Fin q → ℝ), ∑ a, u a = 0 → ∀ H : (D 1 ℝ × (Fin q → I)) →ᵇ ℂ,
      ∫ p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I),
          H (p.1.1, p.2) * Complex.exp (((∑ a, u a * p.1.2 (p.2 a) : ℝ) : ℂ) * Complex.I)
            ∂(P.prod (labelLimitTimeLaw q)) =
        ∫ p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I),
          H (p.1.1, p.2) * Complex.exp (((∑ a, u a * p.1.2 (p.2 a) : ℝ) : ℂ) * Complex.I)
            ∂(L.prod (labelLimitTimeLaw q)))
    (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : D 1 ℝ →ᵇ ℂ) :
    ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
      ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L := by
  let u' : Fin (q + 1) → ℝ := Fin.cons (-∑ a, u a) u
  let t' : Fin (q + 1) → I := Fin.cons (0 : I) t
  have hu' : ∑ a : Fin (q + 1), u' a = 0 := by
    rw [Fin.sum_univ_succ]
    simp [u']
  have h1 := integral_exp_labels_eq_of_sum_zero (q := q + 1) (u := u') F (h (q + 1) u' hu') t'
  have hsum : ∀ p : D 1 ℝ × C(I, ℝ), p.2 0 = 0 →
      (∑ a : Fin (q + 1), u' a * p.2 (t' a)) = ∑ a : Fin q, u a * p.2 (t a) := by
    intro p hp
    rw [Fin.sum_univ_succ]
    simp [u', t', hp]
  calc
    ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P
        = ∫ p : D 1 ℝ × C(I, ℝ),
            F p.1 * Complex.exp (((∑ a : Fin (q + 1), u' a * p.2 (t' a) : ℝ) : ℂ) * Complex.I) ∂P := by
          apply integral_congr_ae
          filter_upwards [hP] with p hp
          rw [hsum p hp]
    _ = ∫ p : D 1 ℝ × C(I, ℝ),
            F p.1 * Complex.exp (((∑ a : Fin (q + 1), u' a * p.2 (t' a) : ℝ) : ℂ) * Complex.I) ∂L := h1
    _ = ∫ p : D 1 ℝ × C(I, ℝ),
            F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L := by
          apply integral_congr_ae
          filter_upwards [hL] with p hp
          rw [hsum p hp]

private noncomputable def labelProjEuclid (q : ℕ) (t : Fin q → I)
    (p : D 1 ℝ × C(I, ℝ)) : EuclideanSpace ℝ (Fin q) :=
  (EuclideanSpace.equiv (Fin q) ℝ).symm (fun a => p.2 (t a))

private lemma continuous_labelProjEuclid (q : ℕ) (t : Fin q → I) :
    Continuous (labelProjEuclid q t) := by
  refine (EuclideanSpace.equiv (Fin q) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun a => ?_
  exact (continuous_eval_const (t a)).comp continuous_snd

private lemma inner_labelProjEuclid (q : ℕ) (t : Fin q → I)
    (u : EuclideanSpace ℝ (Fin q)) (p : D 1 ℝ × C(I, ℝ)) :
    ⟪u, labelProjEuclid q t p⟫ = ∑ a : Fin q, u a * p.2 (t a) := by
  rw [labelProjEuclid, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [mul_comm]

private lemma inner_labelProjEuclid_right (q : ℕ) (t : Fin q → I)
    (u : EuclideanSpace ℝ (Fin q)) (p : D 1 ℝ × C(I, ℝ)) :
    ⟪labelProjEuclid q t p, u⟫ = ∑ a : Fin q, u a * p.2 (t a) := by
  rw [real_inner_comm, inner_labelProjEuclid]

private lemma weighted_finiteDim_law_eq
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    (hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : D 1 ℝ →ᵇ ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L)
    (q : ℕ) (t : Fin q → I) (F : D 1 ℝ →ᵇ ℝ) (hF : ∀ f, 0 ≤ F f) :
    (P.withDensity (fun p : D 1 ℝ × C(I, ℝ) => ENNReal.ofReal (F p.1))).map
        (labelProjEuclid q t) =
      (L.withDensity (fun p : D 1 ℝ × C(I, ℝ) => ENNReal.ofReal (F p.1))).map
        (labelProjEuclid q t) := by
  let M_P : Measure (D 1 ℝ × C(I, ℝ)) :=
    P.withDensity (fun p => ENNReal.ofReal (F p.1))
  let M_L : Measure (D 1 ℝ × C(I, ℝ)) :=
    L.withDensity (fun p => ENNReal.ofReal (F p.1))
  let μP : Measure (EuclideanSpace ℝ (Fin q)) := M_P.map (labelProjEuclid q t)
  let μL : Measure (EuclideanSpace ℝ (Fin q)) := M_L.map (labelProjEuclid q t)
  have hF_meas : Measurable (fun p : D 1 ℝ × C(I, ℝ) => ENNReal.ofReal (F p.1)) :=
    ENNReal.measurable_ofReal.comp ((F.continuous.comp continuous_fst).measurable)
  have hF_lt_top : ∀ᵐ p ∂P, ENNReal.ofReal (F p.1) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hF_lt_top_L : ∀ᵐ p ∂L, ENNReal.ofReal (F p.1) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hM_P_fin : IsFiniteMeasure M_P := by
    refine isFiniteMeasure_withDensity ?_
    have hle : ∫⁻ p, ENNReal.ofReal (F p.1) ∂P ≤ ENNReal.ofReal ‖F‖ := by
      calc
        ∫⁻ p, ENNReal.ofReal (F p.1) ∂P
            ≤ ∫⁻ p, ENNReal.ofReal ‖F‖ ∂P := by
              refine lintegral_mono fun p => ?_
              exact ENNReal.ofReal_le_ofReal
                (le_trans (le_abs_self _) (F.norm_coe_le_norm p.1))
        _ = ENNReal.ofReal ‖F‖ * P Set.univ := by rw [lintegral_const]
        _ = ENNReal.ofReal ‖F‖ := by simp
    exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
  have hM_L_fin : IsFiniteMeasure M_L := by
    refine isFiniteMeasure_withDensity ?_
    have hle : ∫⁻ p, ENNReal.ofReal (F p.1) ∂L ≤ ENNReal.ofReal ‖F‖ := by
      calc
        ∫⁻ p, ENNReal.ofReal (F p.1) ∂L
            ≤ ∫⁻ p, ENNReal.ofReal ‖F‖ ∂L := by
              refine lintegral_mono fun p => ?_
              exact ENNReal.ofReal_le_ofReal
                (le_trans (le_abs_self _) (F.norm_coe_le_norm p.1))
        _ = ENNReal.ofReal ‖F‖ * L Set.univ := by rw [lintegral_const]
        _ = ENNReal.ofReal ‖F‖ := by simp
    exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
  have hcharP : ∀ u : EuclideanSpace ℝ (Fin q), charFun μP u =
      ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P := by
    intro u
    rw [charFun_apply]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin q) =>
        Complex.exp (⟪x, u⟫ * Complex.I)) := by
      refine Complex.continuous_exp.comp ?_
      refine Continuous.mul ?_ continuous_const
      exact Complex.continuous_ofReal.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const))
    dsimp [μP]
    rw [integral_map (continuous_labelProjEuclid q t).measurable.aemeasurable hcont.aestronglyMeasurable]
    dsimp [M_P]
    rw [integral_withDensity_eq_integral_toReal_smul hF_meas hF_lt_top]
    apply integral_congr_ae
    filter_upwards with p
    rw [ENNReal.toReal_ofReal (hF p.1), inner_labelProjEuclid_right,
      RCLike.real_smul_eq_coe_mul]
    rfl
  have hcharL : ∀ u : EuclideanSpace ℝ (Fin q), charFun μL u =
      ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L := by
    intro u
    rw [charFun_apply]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin q) =>
        Complex.exp (⟪x, u⟫ * Complex.I)) := by
      refine Complex.continuous_exp.comp ?_
      refine Continuous.mul ?_ continuous_const
      exact Complex.continuous_ofReal.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const))
    dsimp [μL]
    rw [integral_map (continuous_labelProjEuclid q t).measurable.aemeasurable hcont.aestronglyMeasurable]
    dsimp [M_L]
    rw [integral_withDensity_eq_integral_toReal_smul hF_meas hF_lt_top_L]
    apply integral_congr_ae
    filter_upwards with p
    rw [ENNReal.toReal_ofReal (hF p.1), inner_labelProjEuclid_right,
      RCLike.real_smul_eq_coe_mul]
    rfl
  refine Measure.ext_of_charFun ?_
  funext u
  rw [hcharP u, hcharL u]
  let Fℂ : D 1 ℝ →ᵇ ℂ :=
    BoundedContinuousFunction.comp (fun r : ℝ => (r : ℂ))
      (RCLike.lipschitzWith_ofReal (K := ℂ)) F
  have hEq := hchar q (fun a => u a) t Fℂ
  simpa [Fℂ] using hEq

private lemma weighted_indicator_integral_eq
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    (hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : D 1 ℝ →ᵇ ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L)
    (q : ℕ) (t : Fin q → I) (F : D 1 ℝ →ᵇ ℝ) (hF : ∀ f, 0 ≤ F f)
    (B : Set (EuclideanSpace ℝ (Fin q))) (hB : MeasurableSet B) :
    ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * B.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) ∂P =
      ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * B.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) ∂L := by
  let z := labelProjEuclid q t
  let M_P : Measure (D 1 ℝ × C(I, ℝ)) :=
    P.withDensity (fun p : D 1 ℝ × C(I, ℝ) => ENNReal.ofReal (F p.1))
  let M_L : Measure (D 1 ℝ × C(I, ℝ)) :=
    L.withDensity (fun p : D 1 ℝ × C(I, ℝ) => ENNReal.ofReal (F p.1))
  let μP : Measure (EuclideanSpace ℝ (Fin q)) := M_P.map z
  let μL : Measure (EuclideanSpace ℝ (Fin q)) := M_L.map z
  have hμ : μP = μL := weighted_finiteDim_law_eq hchar q t F hF
  have hF_meas : Measurable (fun p : D 1 ℝ × C(I, ℝ) => ENNReal.ofReal (F p.1)) :=
    ENNReal.measurable_ofReal.comp ((F.continuous.comp continuous_fst).measurable)
  have hF_lt_top_P : ∀ᵐ p ∂P, ENNReal.ofReal (F p.1) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hF_lt_top_L : ∀ᵐ p ∂L, ENNReal.ofReal (F p.1) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hind_meas : Measurable (fun x : EuclideanSpace ℝ (Fin q) =>
      B.indicator (fun _ => (1 : ℝ)) x) :=
    measurable_const.indicator hB
  have hP_calc : ∫ p : D 1 ℝ × C(I, ℝ),
      F p.1 * B.indicator (fun _ => (1 : ℝ)) (z p) ∂P = μP.real B := by
    calc
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * B.indicator (fun _ => (1 : ℝ)) (z p) ∂P
          = ∫ p : D 1 ℝ × C(I, ℝ),
              B.indicator (fun _ => (1 : ℝ)) (z p) ∂M_P := by
            dsimp [M_P]
            rw [integral_withDensity_eq_integral_toReal_smul hF_meas hF_lt_top_P]
            apply integral_congr_ae
            filter_upwards with p
            rw [ENNReal.toReal_ofReal (hF p.1), smul_eq_mul]
      _ = ∫ x : EuclideanSpace ℝ (Fin q),
              B.indicator (fun _ => (1 : ℝ)) x ∂μP := by
            dsimp [μP]
            exact (integral_map (continuous_labelProjEuclid q t).measurable.aemeasurable
              hind_meas.aestronglyMeasurable).symm
      _ = μP.real B := integral_indicator_one hB
  have hL_calc : ∫ p : D 1 ℝ × C(I, ℝ),
      F p.1 * B.indicator (fun _ => (1 : ℝ)) (z p) ∂L = μL.real B := by
    calc
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * B.indicator (fun _ => (1 : ℝ)) (z p) ∂L
          = ∫ p : D 1 ℝ × C(I, ℝ),
              B.indicator (fun _ => (1 : ℝ)) (z p) ∂M_L := by
            dsimp [M_L]
            rw [integral_withDensity_eq_integral_toReal_smul hF_meas hF_lt_top_L]
            apply integral_congr_ae
            filter_upwards with p
            rw [ENNReal.toReal_ofReal (hF p.1), smul_eq_mul]
      _ = ∫ x : EuclideanSpace ℝ (Fin q),
              B.indicator (fun _ => (1 : ℝ)) x ∂μL := by
            dsimp [μL]
            exact (integral_map (continuous_labelProjEuclid q t).measurable.aemeasurable
              hind_meas.aestronglyMeasurable).symm
      _ = μL.real B := integral_indicator_one hB
  rw [hP_calc, hL_calc]
  rw [hμ]

private noncomputable def labelProjPi (q : ℕ) (t : Fin q → I)
    (p : D 1 ℝ × C(I, ℝ)) : Fin q → ℝ :=
  fun a => p.2 (t a)

private lemma measurable_labelProjPi (q : ℕ) (t : Fin q → I) :
    Measurable (labelProjPi q t) := by
  rw [measurable_pi_iff]
  intro a
  exact ((continuous_eval_const (t a)).comp continuous_snd).measurable

private lemma euclid_labelProjEuclid (q : ℕ) (t : Fin q → I) (p : D 1 ℝ × C(I, ℝ)) :
    EuclideanSpace.equiv (Fin q) ℝ (labelProjEuclid q t p) = labelProjPi q t p := by
  rw [labelProjEuclid, (EuclideanSpace.equiv (Fin q) ℝ).apply_symm_apply]
  rfl

private lemma finiteDim_cylinder_eq
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    (hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : D 1 ℝ →ᵇ ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L)
    (q : ℕ) (t : Fin q → I) (A : Set (D 1 ℝ)) (hA : MeasurableSet A)
    (B : Set (Fin q → ℝ)) (hB : MeasurableSet B) :
    P {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ labelProjPi q t p ∈ B} =
    L {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ labelProjPi q t p ∈ B} := by
  let B_E : Set (EuclideanSpace ℝ (Fin q)) := (EuclideanSpace.equiv (Fin q) ℝ) ⁻¹' B
  have hB_E : MeasurableSet B_E :=
    (EuclideanSpace.equiv (Fin q) ℝ).continuous.measurable hB
  have hmem_f : ∀ p : D 1 ℝ × C(I, ℝ),
      labelProjEuclid q t p ∈ B_E ↔ labelProjPi q t p ∈ B := by
    intro p
    rw [show labelProjEuclid q t p ∈ B_E ↔
        EuclideanSpace.equiv (Fin q) ℝ (labelProjEuclid q t p) ∈ B from Iff.rfl,
      euclid_labelProjEuclid]
  let S : Set (D 1 ℝ × C(I, ℝ)) := {p | labelProjPi q t p ∈ B}
  have hS : MeasurableSet S := (measurable_labelProjPi q t) hB
  let ρP : Measure (D 1 ℝ) := (P.restrict S).map Prod.fst
  let ρL : Measure (D 1 ℝ) := (L.restrict S).map Prod.fst
  have hInt_bcf : ∀ (G : D 1 ℝ →ᵇ ℝ),
      Integrable (fun f => G f) ρP ∧ Integrable (fun f => G f) ρL := by
    intro G
    constructor
    · exact Integrable.of_bound G.continuous.aestronglyMeasurable ‖G‖
        (Eventually.of_forall fun f => G.norm_coe_le_norm f)
    · exact Integrable.of_bound G.continuous.aestronglyMeasurable ‖G‖
        (Eventually.of_forall fun f => G.norm_coe_le_norm f)
  have hsingle : ∀ (G : D 1 ℝ →ᵇ ℝ), (∀ f, 0 ≤ G f) →
      ∫ f, G f ∂ρP = ∫ f, G f ∂ρL := by
    intro G hG
    have hw := weighted_indicator_integral_eq hchar q t G hG B_E hB_E
    have hind_eq : ∀ p : D 1 ℝ × C(I, ℝ),
        S.indicator (fun p => G p.1) p =
          G p.1 * B_E.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) := by
      intro p
      by_cases hpB : labelProjPi q t p ∈ B
      · have hpS : p ∈ S := hpB
        have hpE : labelProjEuclid q t p ∈ B_E := (hmem_f p).mpr hpB
        rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hpE]
        simp
      · have hpS : p ∉ S := hpB
        have hpE : labelProjEuclid q t p ∉ B_E := mt (hmem_f p).mp hpB
        rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hpE]
        simp
    have hcalcP : ∫ f, G f ∂ρP =
        ∫ p : D 1 ℝ × C(I, ℝ),
          G p.1 * B_E.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) ∂P := by
      calc
        ∫ f, G f ∂ρP = ∫ p : D 1 ℝ × C(I, ℝ), G p.1 ∂(P.restrict S) := by
              dsimp [ρP]
              exact integral_map measurable_fst.aemeasurable
                G.continuous.aestronglyMeasurable
        _ = ∫ p in S, G p.1 ∂P := rfl
        _ = ∫ p : D 1 ℝ × C(I, ℝ), S.indicator (fun p => G p.1) p ∂P :=
              (integral_indicator hS).symm
        _ = ∫ p : D 1 ℝ × C(I, ℝ),
              G p.1 * B_E.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) ∂P := by
              apply integral_congr_ae
              exact Eventually.of_forall hind_eq
    have hcalcL : ∫ f, G f ∂ρL =
        ∫ p : D 1 ℝ × C(I, ℝ),
          G p.1 * B_E.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) ∂L := by
      calc
        ∫ f, G f ∂ρL = ∫ p : D 1 ℝ × C(I, ℝ), G p.1 ∂(L.restrict S) := by
              dsimp [ρL]
              exact integral_map measurable_fst.aemeasurable
                G.continuous.aestronglyMeasurable
        _ = ∫ p in S, G p.1 ∂L := rfl
        _ = ∫ p : D 1 ℝ × C(I, ℝ), S.indicator (fun p => G p.1) p ∂L :=
              (integral_indicator hS).symm
        _ = ∫ p : D 1 ℝ × C(I, ℝ),
              G p.1 * B_E.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) ∂L := by
              apply integral_congr_ae
              exact Eventually.of_forall hind_eq
    rw [hcalcP, hcalcL]
    exact hw
  have hF_eq : ∀ F : D 1 ℝ →ᵇ ℝ, ∫ f, F f ∂ρP = ∫ f, F f ∂ρL := by
    intro F
    have hpos_lip : LipschitzWith 1 (fun r : ℝ => max r 0) :=
      LipschitzWith.id.max_const 0
    have hneg_lip : LipschitzWith 1 (fun r : ℝ => max (-r) 0) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, Real.dist_eq]
      simp only [NNReal.coe_one, one_mul]
      have h := abs_max_sub_max_le_max (-x) 0 (-y) 0
      have hsub : (-x - (-y)) = y - x := by ring
      rw [hsub] at h
      calc
        |max (-x) 0 - max (-y) 0| ≤ max |y - x| |0 - 0| := h
        _ = |x - y| := by
          rw [show (0 - 0 : ℝ) = 0 by norm_num, abs_zero,
            max_eq_left (abs_nonneg (y - x)), abs_sub_comm]
    let Fp : D 1 ℝ →ᵇ ℝ :=
      BoundedContinuousFunction.comp (fun r : ℝ => max r 0) hpos_lip F
    let Fm : D 1 ℝ →ᵇ ℝ :=
      BoundedContinuousFunction.comp (fun r : ℝ => max (-r) 0) hneg_lip F
    have hFp_nonneg : ∀ f, 0 ≤ Fp f := fun f => le_max_right _ _
    have hFm_nonneg : ∀ f, 0 ≤ Fm f := fun f => le_max_right _ _
    have hdecomp : ∀ f, F f = Fp f - Fm f := by
      intro f
      dsimp [Fp, Fm]
      rcases le_total (F f) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
        ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        ring
    calc
      ∫ f, F f ∂ρP = ∫ f, (Fp f - Fm f) ∂ρP := by
            apply integral_congr_ae
            exact Eventually.of_forall hdecomp
      _ = ∫ f, Fp f ∂ρP - ∫ f, Fm f ∂ρP :=
            integral_sub (hInt_bcf Fp).1 (hInt_bcf Fm).1
      _ = ∫ f, Fp f ∂ρL - ∫ f, Fm f ∂ρL := by
            rw [hsingle Fp hFp_nonneg, hsingle Fm hFm_nonneg]
      _ = ∫ f, (Fp f - Fm f) ∂ρL :=
            (integral_sub (hInt_bcf Fp).2 (hInt_bcf Fm).2).symm
      _ = ∫ f, F f ∂ρL := by
            apply integral_congr_ae
            exact Eventually.of_forall fun f => (hdecomp f).symm
  have hρ : ρP = ρL := MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure hF_eq
  have hpre : {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ labelProjPi q t p ∈ B} =
      Prod.fst ⁻¹' A ∩ S := by
    ext p
    simp [S]
  rw [hpre]
  have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (D 1 ℝ × C(I, ℝ))) := measurable_fst hA
  have hcalcP : ρP A = P (Prod.fst ⁻¹' A ∩ S) := by
    dsimp [ρP]
    rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply hA']
  have hcalcL : ρL A = L (Prod.fst ⁻¹' A ∩ S) := by
    dsimp [ρL]
    rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply hA']
  exact hcalcP.symm.trans ((congrArg (fun μ : Measure (D 1 ℝ) => μ A) hρ).trans hcalcL)

private lemma measurable_eval_finset (J : Finset I) :
    Measurable (fun z : C(I, ℝ) => J.restrict (fun t : I => z t)) := by
  rw [measurable_pi_iff]
  intro i
  simpa [Finset.restrict_def] using ContinuousMap.measurable_eval (i : I)

private lemma generateFrom_restrict_eq :
    (inferInstance : MeasurableSpace C(I, ℝ)) =
      MeasurableSpace.generateFrom { V : Set C(I, ℝ) |
        ∃ (J : Finset I) (U : Set (J → ℝ)), MeasurableSet U ∧
          V = {z : C(I, ℝ) | J.restrict (fun t : I => z t) ∈ U} } := by
  apply le_antisymm
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    apply iSup_le
    intro t
    rw [MeasurableSpace.comap_eq_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨S, hS, rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨{t}, {x : ({t} : Finset I) → ℝ | x ⟨t, Finset.mem_singleton_self t⟩ ∈ S}, ?_, ?_⟩
    · exact (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset I))) hS
    · ext z
      simp [Finset.restrict_def]
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨J, U, hU, rfl⟩
    exact (measurable_eval_finset J) hU

private lemma isPiSystem_restrict_cyl :
    IsPiSystem { V : Set C(I, ℝ) |
      ∃ (J : Finset I) (U : Set (J → ℝ)), MeasurableSet U ∧
        V = {z : C(I, ℝ) | J.restrict (fun t : I => z t) ∈ U} } := by
  rintro V1 ⟨J1, U1, hU1, rfl⟩ V2 ⟨J2, U2, hU2, rfl⟩ _
  let J := J1 ∪ J2
  let f1 : (J → ℝ) → (J1 → ℝ) := fun x j => x ⟨j, Finset.mem_union_left J2 j.2⟩
  let f2 : (J → ℝ) → (J2 → ℝ) := fun x j => x ⟨j, Finset.mem_union_right J1 j.2⟩
  have hf1 : Measurable f1 := by
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply _
  have hf2 : Measurable f2 := by
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply _
  let U : Set (J → ℝ) := f1 ⁻¹' U1 ∩ f2 ⁻¹' U2
  have hU : MeasurableSet U := (hf1 hU1).inter (hf2 hU2)
  have hf1_eq : ∀ z : C(I, ℝ), f1 (J.restrict (fun t : I => z t)) =
      J1.restrict (fun t : I => z t) := by
    intro z
    funext j
    simp [f1, J, Finset.restrict_def]
  have hf2_eq : ∀ z : C(I, ℝ), f2 (J.restrict (fun t : I => z t)) =
      J2.restrict (fun t : I => z t) := by
    intro z
    funext j
    simp [f2, J, Finset.restrict_def]
  refine ⟨J, U, hU, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, U]
  rw [hf1_eq z, hf2_eq z]

private lemma finset_cylinder_eq
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    (hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : D 1 ℝ →ᵇ ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L)
    (J : Finset I) (A : Set (D 1 ℝ)) (hA : MeasurableSet A)
    (U : Set (J → ℝ)) (hU : MeasurableSet U) :
    P {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ J.restrict (fun t : I => p.2 t) ∈ U} =
    L {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ J.restrict (fun t : I => p.2 t) ∈ U} := by
  let q := Fintype.card J
  let e : J ≃ Fin q := Fintype.equivFin J
  let t : Fin q → I := fun a => (e.symm a : I)
  let perm : (Fin q → ℝ) → (J → ℝ) := fun x j => x (e j)
  have hperm : Measurable perm := by
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply (e j)
  let U' : Set (Fin q → ℝ) := perm ⁻¹' U
  have hU' : MeasurableSet U' := hperm hU
  have hmem : ∀ p : D 1 ℝ × C(I, ℝ),
      (fun a => p.2 (t a)) ∈ U' ↔ J.restrict (fun t : I => p.2 t) ∈ U := by
    intro p
    change perm (fun a => p.2 (t a)) ∈ U ↔ J.restrict (fun t : I => p.2 t) ∈ U
    have hfun : perm (fun a => p.2 (t a)) = J.restrict (fun t : I => p.2 t) := by
      funext j
      simp [perm, t]
    rw [hfun]
  have hcyl := finiteDim_cylinder_eq hchar q t A hA U' hU'
  have hset : {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ labelProjPi q t p ∈ U'} =
      {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ J.restrict (fun t : I => p.2 t) ∈ U} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    rw [show labelProjPi q t p = fun a => p.2 (t a) from rfl, hmem p]
  simpa [hset] using hcyl

private lemma fixed_path_measure_eq
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    (hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : D 1 ℝ →ᵇ ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L)
    (A : Set (D 1 ℝ)) (hA : MeasurableSet A) :
    (P.restrict (Prod.fst ⁻¹' A)).map Prod.snd =
      (L.restrict (Prod.fst ⁻¹' A)).map Prod.snd := by
  let ηP : Measure C(I, ℝ) := (P.restrict (Prod.fst ⁻¹' A)).map Prod.snd
  let ηL : Measure C(I, ℝ) := (L.restrict (Prod.fst ⁻¹' A)).map Prod.snd
  let C : Set (Set C(I, ℝ)) := { V | ∃ (J : Finset I) (U : Set (J → ℝ)), MeasurableSet U ∧
      V = {z : C(I, ℝ) | J.restrict (fun t : I => z t) ∈ U} }
  have hmarginal : P (Prod.fst ⁻¹' A) = L (Prod.fst ⁻¹' A) := by
    have h0 := finiteDim_cylinder_eq hchar 0 (fun a : Fin 0 => a.elim0) A hA Set.univ
      MeasurableSet.univ
    have hset : {p : D 1 ℝ × C(I, ℝ) |
        p.1 ∈ A ∧ labelProjPi 0 (fun a : Fin 0 => a.elim0) p ∈ Set.univ} =
        Prod.fst ⁻¹' A := by
      ext p
      simp
    rw [hset] at h0
    exact h0
  refine ext_of_generate_finite C generateFrom_restrict_eq isPiSystem_restrict_cyl ?_ ?_
  · rintro V ⟨J, U, hU, rfl⟩
    have hP_calc : ηP {z : C(I, ℝ) | J.restrict (fun t : I => z t) ∈ U} =
        P {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ J.restrict (fun t : I => p.2 t) ∈ U} := by
      dsimp [ηP]
      change (Measure.map Prod.snd (P.restrict (Prod.fst ⁻¹' A)))
        ((fun z : C(I, ℝ) => J.restrict (fun t : I => z t)) ⁻¹' U) = _
      rw [Measure.map_apply measurable_snd ((measurable_eval_finset J) hU),
        Measure.restrict_apply (measurable_snd ((measurable_eval_finset J) hU))]
      congr 1
      ext p
      simp [Finset.restrict_def]
      exact and_comm
    have hL_calc : ηL {z : C(I, ℝ) | J.restrict (fun t : I => z t) ∈ U} =
        L {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ J.restrict (fun t : I => p.2 t) ∈ U} := by
      dsimp [ηL]
      change (Measure.map Prod.snd (L.restrict (Prod.fst ⁻¹' A)))
        ((fun z : C(I, ℝ) => J.restrict (fun t : I => z t)) ⁻¹' U) = _
      rw [Measure.map_apply measurable_snd ((measurable_eval_finset J) hU),
        Measure.restrict_apply (measurable_snd ((measurable_eval_finset J) hU))]
      congr 1
      ext p
      simp [Finset.restrict_def]
      exact and_comm
    rw [hP_calc, hL_calc]
    exact finset_cylinder_eq hchar J A hA U hU
  · rw [Measure.map_apply measurable_snd MeasurableSet.univ,
      Measure.map_apply measurable_snd MeasurableSet.univ]
    rw [Measure.restrict_apply (measurable_snd MeasurableSet.univ),
      Measure.restrict_apply (measurable_snd MeasurableSet.univ)]
    simp [hmarginal]

private lemma prod_rectangle_eq
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    (hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : D 1 ℝ →ᵇ ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L)
    (A : Set (D 1 ℝ)) (hA : MeasurableSet A)
    (V : Set C(I, ℝ)) (hV : MeasurableSet V) :
    P (A ×ˢ V) = L (A ×ˢ V) := by
  have hη := fixed_path_measure_eq hchar A hA
  have hcalcP : ((P.restrict (Prod.fst ⁻¹' A)).map Prod.snd) V = P (A ×ˢ V) := by
    rw [Measure.map_apply measurable_snd hV, Measure.restrict_apply (measurable_snd hV)]
    congr 1
    ext p
    simp [Set.mem_prod]
    exact and_comm
  have hcalcL : ((L.restrict (Prod.fst ⁻¹' A)).map Prod.snd) V = L (A ×ˢ V) := by
    rw [Measure.map_apply measurable_snd hV, Measure.restrict_apply (measurable_snd hV)]
    congr 1
    ext p
    simp [Set.mem_prod]
    exact and_comm
  rw [← hcalcP, ← hcalcL]
  exact congrArg (fun μ : Measure C(I, ℝ) => μ V) hη

/-- The joint law of a path and of a continuous function vanishing at `0` is determined by the characteristic
functions of the combinations, with coefficients of sum zero, of the values of the function at independent
uniform times, jointly with the path and the times. -/
theorem eq_of_integral_exp_labels {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P]
    [IsProbabilityMeasure L] (hP : ∀ᵐ p ∂P, p.2 0 = 0) (hL : ∀ᵐ p ∂L, p.2 0 = 0)
    (h : ∀ (q : ℕ) (u : Fin q → ℝ), ∑ a, u a = 0 → ∀ H : (D 1 ℝ × (Fin q → I)) →ᵇ ℂ,
      ∫ p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I),
          H (p.1.1, p.2) * Complex.exp (((∑ a, u a * p.1.2 (p.2 a) : ℝ) : ℂ) * Complex.I)
            ∂(P.prod (labelLimitTimeLaw q)) =
        ∫ p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I),
          H (p.1.1, p.2) * Complex.exp (((∑ a, u a * p.1.2 (p.2 a) : ℝ) : ℂ) * Complex.I)
            ∂(L.prod (labelLimitTimeLaw q))) :
    P = L := by
  have hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : D 1 ℝ →ᵇ ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L := by
    intro q u t F
    exact integral_exp_labels_eq hP hL h q u t F
  refine Measure.ext_prod ?_
  intro A B hA hB
  exact prod_rectangle_eq hchar A hA B hB

end LevyMaps
