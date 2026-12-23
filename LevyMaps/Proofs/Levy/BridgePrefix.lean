module

public import LevyMaps.Proofs.Levy.Inversion
public import LevyMaps.Proofs.Levy.Markov

/-! # The laws of the bridge on `[0, a]`, `a < 1` -/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal

/-- The density at `ω` of the law of the bridge on `[0, a]`: `p_{1-a}(-X_a) / p_1(0)`. -/
noncomputable def bridgeWeight {Ω : Type*} [MeasurableSpace Ω] (X : Ω → DLoc) (P : Measure Ω)
    (a : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal
    (transitionDensity X P (1 - a) (-DLoc.eval a (X ω)) / transitionDensity X P 1 0)

/-- The law of the bridge on `[0, a]`. -/
noncomputable def bridgePrefixLaw {Ω : Type*} [MeasurableSpace Ω] (X : Ω → DLoc) (P : Measure Ω)
    (a : ℝ≥0) : Measure (D (a : ℝ) ℝ) :=
  (P.withDensity (bridgeWeight X P a)).map fun ω => DLoc.restrict a (X ω)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}

omit [IsProbabilityMeasure P] in
private lemma measurable_eval_X (hX : IsLevyProcess T X P) (t : ℝ≥0) :
    Measurable (fun ω => DLoc.eval t (X ω)) :=
  (DLoc.measurable_eval t).comp hX.measurable

private lemma integrable_transitionDensity_of_pos (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (transitionDensity X P t) := by
  have hmeas : AEStronglyMeasurable (transitionDensity X P t) volume :=
    (continuous_transitionDensity hint ht).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[volume] transitionDensity X P t :=
    Filter.Eventually.of_forall (transitionDensity_nonneg hX hint ht)
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  have hlin : ∫⁻ x, ENNReal.ofReal (transitionDensity X P t x) ∂volume = 1 := by
    have h := congrArg (fun μ : Measure ℝ => μ Set.univ)
      (map_eval_eq_withDensity hX hint ht)
    rw [Measure.map_apply (measurable_eval_X hX t) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    exact h.symm
  rw [hlin]
  exact ENNReal.one_lt_top

private lemma transitionDensity_add_lintegral (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (transitionDensity X P s y) *
        ENNReal.ofReal (transitionDensity X P t (x - y)) ∂volume =
      ENNReal.ofReal (transitionDensity X P (s + t) x) := by
  obtain ⟨M, hM⟩ := exists_transitionDensity_le hX hint ht
  have hfirst : Integrable (transitionDensity X P s) :=
    integrable_transitionDensity_of_pos hX hint hs
  have hsecond_cont : Continuous (fun y => transitionDensity X P t (x - y)) :=
    (continuous_transitionDensity hint ht).comp (continuous_const.sub continuous_id)
  have hbound : ∀ y, ‖transitionDensity X P t (x - y)‖ ≤ M := by
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (transitionDensity_nonneg hX hint ht (x - y))]
    exact hM t le_rfl (x - y)
  have hprod_int : Integrable
      (fun y => transitionDensity X P s y * transitionDensity X P t (x - y)) :=
    hfirst.mul_bdd hsecond_cont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hprod_nonneg : 0 ≤ᵐ[volume]
      (fun y => transitionDensity X P s y * transitionDensity X P t (x - y)) :=
    Filter.Eventually.of_forall fun y =>
      mul_nonneg (transitionDensity_nonneg hX hint hs y)
        (transitionDensity_nonneg hX hint ht (x - y))
  have hintegral := transitionDensity_add hX hint hs ht x
  calc
    ∫⁻ y, ENNReal.ofReal (transitionDensity X P s y) *
        ENNReal.ofReal (transitionDensity X P t (x - y)) ∂volume
        = ∫⁻ y, ENNReal.ofReal (transitionDensity X P s y *
            transitionDensity X P t (x - y)) ∂volume := by
            apply lintegral_congr
            intro y
            exact (ENNReal.ofReal_mul (transitionDensity_nonneg hX hint hs y)).symm
    _ = ENNReal.ofReal (∫ y, transitionDensity X P s y *
            transitionDensity X P t (x - y)) :=
            (ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nonneg).symm
    _ = ENNReal.ofReal (transitionDensity X P (s + t) x) := by rw [← hintegral]

omit [IsProbabilityMeasure P] T in
private lemma bridgeWeight_eq_mul_inv (hpos : 0 < transitionDensity X P 1 0)
    (a : ℝ≥0) (ω : Ω) :
    bridgeWeight X P a ω =
      ENNReal.ofReal (transitionDensity X P (1 - a) (-DLoc.eval a (X ω))) *
        (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ := by
  rw [bridgeWeight, ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]

private lemma lintegral_bridgeWeight (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0)
    {a : ℝ≥0} (ha : 0 < a) (ha1 : a < 1) :
    ∫⁻ ω, bridgeWeight X P a ω ∂P = 1 := by
  have h1a : 0 < (1 : ℝ≥0) - a := tsub_pos_of_lt ha1
  have hsum : a + (1 - a) = 1 := add_tsub_cancel_of_le ha1.le
  have hmeas_a : Measurable (fun ω =>
      ENNReal.ofReal (transitionDensity X P (1 - a) (-DLoc.eval a (X ω)))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_transitionDensity hint h1a).measurable.comp
        (measurable_eval_X hX a).neg)
  have hmain : ∫⁻ ω, ENNReal.ofReal (transitionDensity X P (1 - a) (-DLoc.eval a (X ω))) ∂P =
      ENNReal.ofReal (transitionDensity X P 1 0) := by
    have hg : Measurable (fun y : ℝ =>
        ENNReal.ofReal (transitionDensity X P (1 - a) (-y))) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_transitionDensity hint h1a).measurable.comp continuous_neg.measurable)
    have hXa : Measurable (fun ω => DLoc.eval a (X ω)) := measurable_eval_X hX a
    have hfa : Measurable (fun y : ℝ => ENNReal.ofReal (transitionDensity X P a y)) :=
      ENNReal.measurable_ofReal.comp (continuous_transitionDensity hint ha).measurable
    calc
      ∫⁻ ω, ENNReal.ofReal (transitionDensity X P (1 - a) (-DLoc.eval a (X ω))) ∂P
          = ∫⁻ y, ENNReal.ofReal (transitionDensity X P (1 - a) (-y)) ∂
              (P.map fun ω => DLoc.eval a (X ω)) := by
              rw [lintegral_map hg hXa]
      _ = ∫⁻ y, ENNReal.ofReal (transitionDensity X P (1 - a) (-y)) ∂
              (volume.withDensity fun y => ENNReal.ofReal (transitionDensity X P a y)) := by
              rw [map_eval_eq_withDensity hX hint ha]
      _ = ∫⁻ y, ENNReal.ofReal (transitionDensity X P a y) *
              ENNReal.ofReal (transitionDensity X P (1 - a) (-y)) ∂volume := by
              rw [lintegral_withDensity_eq_lintegral_mul volume hfa hg]
              simp only [Pi.mul_apply]
      _ = ENNReal.ofReal (transitionDensity X P (a + (1 - a)) 0) := by
              simpa only [zero_sub] using
                transitionDensity_add_lintegral hX hint ha h1a 0
      _ = ENNReal.ofReal (transitionDensity X P 1 0) := by rw [hsum]
  calc
    ∫⁻ ω, bridgeWeight X P a ω ∂P
        = ∫⁻ ω, ENNReal.ofReal (transitionDensity X P (1 - a) (-DLoc.eval a (X ω))) *
            (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂P := by
            apply lintegral_congr
            intro ω
            exact bridgeWeight_eq_mul_inv hpos a ω
    _ = (∫⁻ ω, ENNReal.ofReal (transitionDensity X P (1 - a) (-DLoc.eval a (X ω))) ∂P) *
            (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ := by
            rw [lintegral_mul_const _ hmeas_a]
    _ = 1 := by
            rw [hmain, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

private lemma bridgeWeight_step_lintegral (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {a b : ℝ≥0} (hab : a < b) (hb : b < 1) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (transitionDensity X P (1 - b) (-(x + y))) *
        ENNReal.ofReal (transitionDensity X P (b - a) y) ∂volume =
      ENNReal.ofReal (transitionDensity X P (1 - a) (-x)) := by
  have hba : 0 < b - a := tsub_pos_of_lt hab
  have h1b : 0 < (1 : ℝ≥0) - b := tsub_pos_of_lt hb
  have ha1 : a < 1 := lt_trans hab hb
  have hsum : (b - a) + (1 - b) = 1 - a := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, NNReal.coe_sub hab.le, NNReal.coe_sub hb.le,
      NNReal.coe_sub ha1.le]
    push_cast
    ring
  have h := transitionDensity_add_lintegral hX hint hba h1b (-x)
  rw [hsum] at h
  calc
    ∫⁻ y, ENNReal.ofReal (transitionDensity X P (1 - b) (-(x + y))) *
        ENNReal.ofReal (transitionDensity X P (b - a) y) ∂volume
        = ∫⁻ y, ENNReal.ofReal (transitionDensity X P (b - a) y) *
            ENNReal.ofReal (transitionDensity X P (1 - b) (-x - y)) ∂volume := by
            apply lintegral_congr
            intro y
            rw [mul_comm]
            ring_nf
    _ = ENNReal.ofReal (transitionDensity X P (1 - a) (-x)) := h

private lemma lintegral_bridgeWeight_eq_of_restrict (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0)
    {a b : ℝ≥0} (hab : a < b) (hb : b < 1)
    {C : Set (D (a : ℝ) ℝ)} (hC : MeasurableSet C) :
    ∫⁻ ω in {ω | DLoc.restrict a (X ω) ∈ C}, bridgeWeight X P b ω ∂P =
      ∫⁻ ω in {ω | DLoc.restrict a (X ω) ∈ C}, bridgeWeight X P a ω ∂P := by
  classical
  have ha1 : a < 1 := lt_trans hab hb
  have hba : 0 < b - a := tsub_pos_of_lt hab
  have h1b : 0 < (1 : ℝ≥0) - b := tsub_pos_of_lt hb
  have h1a : 0 < (1 : ℝ≥0) - a := tsub_pos_of_lt ha1
  let S : Ω → D (a : ℝ) ℝ := fun ω => DLoc.restrict a (X ω)
  let Z : Ω → DLoc := fun ω => DLoc.shift a (X ω)
  let r : ℝ≥0 := b - a
  let Y : Ω → ℝ := fun ω => DLoc.eval b (X ω) - DLoc.eval a (X ω)
  let e : Set.Icc (0 : ℝ) (a : ℝ) := ⟨(a : ℝ), a.2, le_rfl⟩
  have hr : a + r = b := add_tsub_cancel_of_le hab.le
  have hSe : ∀ ω, (S ω) e = DLoc.eval a (X ω) := fun _ => rfl
  have hY_eq : Y = fun ω => DLoc.eval r (Z ω) := by
    funext ω
    simp only [Y, Z, r, DLoc.eval, DLoc.shift, hr]
  have hS_meas : Measurable S := (DLoc.measurable_restrict a).comp hX.measurable
  have hY_meas : Measurable Y :=
    ((DLoc.measurable_eval b).comp hX.measurable).sub
      ((DLoc.measurable_eval a).comp hX.measurable)
  have hIndep_SZ : IndepFun S Z P := hX.indepFun_restrict_shift a
  have hIndep_SY : IndepFun S Y P := by
    have h := hIndep_SZ.comp measurable_id (DLoc.measurable_eval r)
    simpa only [Function.comp_def, id_eq, hY_eq] using h
  have hProd : P.map (fun ω => (S ω, Y ω)) = (P.map S).prod (P.map Y) :=
    hIndep_SY.map_prod_eq_prod_map_map hS_meas.aemeasurable hY_meas.aemeasurable
  have hLawY : P.map Y = volume.withDensity
      (fun y => ENNReal.ofReal (transitionDensity X P r y)) := by
    have hYstat : P.map Y = P.map (fun ω => DLoc.eval r (X ω)) := by
      simpa only [Y, hr] using (hX.stationary a r).map_eq
    rw [hYstat, map_eval_eq_withDensity hX hint hba]
  let G : D (a : ℝ) ℝ × ℝ → ℝ≥0∞ := fun z =>
    if z.1 ∈ C then
      ENNReal.ofReal (transitionDensity X P (1 - b) (-((z.1 e) + z.2)))
    else 0
  have hG_meas : Measurable G := by
    have heval : Measurable (fun s : D (a : ℝ) ℝ => s e) := measurable_eval e
    have harg : Measurable (fun z : D (a : ℝ) ℝ × ℝ => -((z.1 e) + z.2)) :=
      ((heval.comp measurable_fst).add measurable_snd).neg
    have hmeas : Measurable (fun z : D (a : ℝ) ℝ × ℝ =>
        transitionDensity X P (1 - b) (-((z.1 e) + z.2))) :=
      (continuous_transitionDensity hint h1b).measurable.comp harg
    exact Measurable.ite (hC.preimage measurable_fst)
      (ENNReal.measurable_ofReal.comp hmeas) measurable_const
  have hcomp : (fun ω => G (S ω, Y ω)) =
      (S ⁻¹' C).indicator (fun ω =>
        ENNReal.ofReal (transitionDensity X P (1 - b) (-DLoc.eval b (X ω)))) := by
    funext ω
    have hxb : DLoc.eval b (X ω) = S ω e + Y ω := by
      rw [hSe ω]
      dsimp only [Y]
      ring
    by_cases hω : S ω ∈ C
    · simp only [G, hω, ite_true, Set.indicator_of_mem (show ω ∈ S ⁻¹' C from hω), hxb]
    · simp only [G, hω, ite_false, Set.indicator_of_notMem (show ω ∉ S ⁻¹' C from hω)]
  have hS_pre : MeasurableSet (S ⁻¹' C) := hS_meas hC
  have hf_b_meas : Measurable (fun ω => ENNReal.ofReal
      (transitionDensity X P (1 - b) (-DLoc.eval b (X ω)))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_transitionDensity hint h1b).measurable.comp
        (measurable_eval_X hX b).neg)
  have hInner : ∀ s : D (a : ℝ) ℝ,
      ∫⁻ y, G (s, y) ∂(P.map Y) =
        if s ∈ C then ENNReal.ofReal (transitionDensity X P (1 - a) (-(s e))) else 0 := by
    intro s
    calc
      ∫⁻ y, G (s, y) ∂(P.map Y)
          = ∫⁻ y, G (s, y) ∂(volume.withDensity
              (fun y => ENNReal.ofReal (transitionDensity X P r y))) := by
              rw [hLawY]
      _ = ∫⁻ y, ENNReal.ofReal (transitionDensity X P r y) * G (s, y) ∂volume := by
              exact lintegral_withDensity_eq_lintegral_mul volume
                (ENNReal.measurable_ofReal.comp (continuous_transitionDensity hint hba).measurable)
                (g := fun y => G (s, y))
                (hG_meas.comp (measurable_const.prodMk measurable_id))
      _ = if s ∈ C then ENNReal.ofReal (transitionDensity X P (1 - a) (-(s e))) else 0 := by
              by_cases hs : s ∈ C
              · rw [ite_eq_left hs]
                simp only [G, hs, ite_true]
                calc
                  ∫⁻ y, ENNReal.ofReal (transitionDensity X P r y) *
                      ENNReal.ofReal (transitionDensity X P (1 - b) (-(s e + y))) ∂volume
                      = ∫⁻ y, ENNReal.ofReal (transitionDensity X P (1 - b) (-(s e + y))) *
                          ENNReal.ofReal (transitionDensity X P r y) ∂volume := by
                          apply lintegral_congr
                          intro y
                          rw [mul_comm]
                  _ = ENNReal.ofReal (transitionDensity X P (1 - a) (-(s e))) :=
                          bridgeWeight_step_lintegral hX hint hab hb (s e)
              · rw [ite_eq_right hs]
                simp [G, hs]
  have hIntegral : ∫⁻ ω in S ⁻¹' C,
      ENNReal.ofReal (transitionDensity X P (1 - b) (-DLoc.eval b (X ω))) ∂P =
      ∫⁻ s, (if s ∈ C then ENNReal.ofReal
        (transitionDensity X P (1 - a) (-(s e))) else 0) ∂(P.map S) := by
    calc
      ∫⁻ ω in S ⁻¹' C, ENNReal.ofReal (transitionDensity X P (1 - b) (-DLoc.eval b (X ω))) ∂P
          = ∫⁻ ω, (S ⁻¹' C).indicator (fun ω => ENNReal.ofReal
              (transitionDensity X P (1 - b) (-DLoc.eval b (X ω)))) ω ∂P := by
              rw [lintegral_indicator hS_pre]
      _ = ∫⁻ ω, G (S ω, Y ω) ∂P := by
              apply lintegral_congr
              intro ω
              exact (congrFun hcomp ω).symm
      _ = ∫⁻ z, G z ∂(P.map fun ω => (S ω, Y ω)) := by
              rw [lintegral_map hG_meas (hS_meas.prodMk hY_meas)]
      _ = ∫⁻ z, G z ∂((P.map S).prod (P.map Y)) := by rw [hProd]
      _ = ∫⁻ s, ∫⁻ y, G (s, y) ∂(P.map Y) ∂(P.map S) := by
              rw [lintegral_prod _ hG_meas.aemeasurable]
      _ = ∫⁻ s, (if s ∈ C then ENNReal.ofReal
              (transitionDensity X P (1 - a) (-(s e))) else 0) ∂(P.map S) := by
              apply lintegral_congr
              intro s
              exact hInner s
  have hOuter : ∫⁻ s, (if s ∈ C then ENNReal.ofReal
        (transitionDensity X P (1 - a) (-(s e))) else 0) ∂(P.map S) =
      ∫⁻ ω in S ⁻¹' C, ENNReal.ofReal
        (transitionDensity X P (1 - a) (-DLoc.eval a (X ω))) ∂P := by
    have heval : Measurable (fun s : D (a : ℝ) ℝ => s e) := measurable_eval e
    have hcont : Measurable (fun s : D (a : ℝ) ℝ =>
        ENNReal.ofReal (transitionDensity X P (1 - a) (-(s e)))) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_transitionDensity hint h1a).measurable.comp heval.neg)
    calc
      ∫⁻ s, (if s ∈ C then ENNReal.ofReal
            (transitionDensity X P (1 - a) (-(s e))) else 0) ∂(P.map S)
          = ∫⁻ s, C.indicator (fun s => ENNReal.ofReal
              (transitionDensity X P (1 - a) (-(s e)))) s ∂(P.map S) := by
              apply lintegral_congr
              intro s
              by_cases hs : s ∈ C
              · rw [ite_eq_left hs, Set.indicator_of_mem hs]
              · rw [ite_eq_right hs, Set.indicator_of_notMem hs]
      _ = ∫⁻ ω, C.indicator (fun s => ENNReal.ofReal
              (transitionDensity X P (1 - a) (-(s e)))) (S ω) ∂P :=
              lintegral_map (Measurable.ite hC hcont measurable_const) hS_meas
      _ = ∫⁻ ω, (S ⁻¹' C).indicator (fun ω => ENNReal.ofReal
              (transitionDensity X P (1 - a) (-DLoc.eval a (X ω)))) ω ∂P := by
              apply lintegral_congr
              intro ω
              by_cases hω : S ω ∈ C
              · rw [Set.indicator_of_mem hω,
                  Set.indicator_of_mem (show ω ∈ S ⁻¹' C from hω), hSe ω]
              · rw [Set.indicator_of_notMem hω,
                  Set.indicator_of_notMem (show ω ∉ S ⁻¹' C from hω)]
      _ = ∫⁻ ω in S ⁻¹' C, ENNReal.ofReal
              (transitionDensity X P (1 - a) (-DLoc.eval a (X ω))) ∂P := by
              rw [lintegral_indicator hS_pre]
  have hnum : ∫⁻ ω in S ⁻¹' C, ENNReal.ofReal
        (transitionDensity X P (1 - b) (-DLoc.eval b (X ω))) ∂P =
      ∫⁻ ω in S ⁻¹' C, ENNReal.ofReal
        (transitionDensity X P (1 - a) (-DLoc.eval a (X ω))) ∂P := by
    rw [hIntegral, hOuter]
  have hLHS : ∫⁻ ω in S ⁻¹' C, bridgeWeight X P b ω ∂P =
      (∫⁻ ω in S ⁻¹' C, ENNReal.ofReal
        (transitionDensity X P (1 - b) (-DLoc.eval b (X ω))) ∂P) *
        (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ := by
    calc
      ∫⁻ ω in S ⁻¹' C, bridgeWeight X P b ω ∂P
          = ∫⁻ ω in S ⁻¹' C, ENNReal.ofReal
              (transitionDensity X P (1 - b) (-DLoc.eval b (X ω))) *
                (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂P := by
              apply lintegral_congr
              intro ω
              exact bridgeWeight_eq_mul_inv hpos b ω
      _ = (∫⁻ ω in S ⁻¹' C, ENNReal.ofReal
              (transitionDensity X P (1 - b) (-DLoc.eval b (X ω))) ∂P) *
              (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ := by
              rw [lintegral_mul_const _ hf_b_meas]
  have hRHS : ∫⁻ ω in S ⁻¹' C, bridgeWeight X P a ω ∂P =
      (∫⁻ ω in S ⁻¹' C, ENNReal.ofReal
        (transitionDensity X P (1 - a) (-DLoc.eval a (X ω))) ∂P) *
        (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ := by
    have hf_a_meas : Measurable (fun ω => ENNReal.ofReal
        (transitionDensity X P (1 - a) (-DLoc.eval a (X ω)))) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_transitionDensity hint h1a).measurable.comp
          (measurable_eval_X hX a).neg)
    calc
      ∫⁻ ω in S ⁻¹' C, bridgeWeight X P a ω ∂P
          = ∫⁻ ω in S ⁻¹' C, ENNReal.ofReal
              (transitionDensity X P (1 - a) (-DLoc.eval a (X ω))) *
                (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂P := by
              apply lintegral_congr
              intro ω
              exact bridgeWeight_eq_mul_inv hpos a ω
      _ = (∫⁻ ω in S ⁻¹' C, ENNReal.ofReal
              (transitionDensity X P (1 - a) (-DLoc.eval a (X ω))) ∂P) *
              (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ := by
              rw [lintegral_mul_const _ hf_a_meas]
  have hgoal : ∫⁻ ω in S ⁻¹' C, bridgeWeight X P b ω ∂P =
      ∫⁻ ω in S ⁻¹' C, bridgeWeight X P a ω ∂P := by
    rw [hLHS, hRHS, hnum]
  exact hgoal

theorem measurable_bridgeWeight (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {a : ℝ≥0} (ha : a < 1) : Measurable (bridgeWeight X P a) := by
  have h1a : 0 < (1 : ℝ≥0) - a := tsub_pos_of_lt ha
  have hcont : Continuous (fun x : ℝ =>
      transitionDensity X P (1 - a) (-x) / transitionDensity X P 1 0) :=
    ((continuous_transitionDensity hint h1a).comp continuous_neg).div_const _
  exact ENNReal.measurable_ofReal.comp
    (hcont.measurable.comp (measurable_eval_X hX a))

theorem isProbabilityMeasure_bridgePrefixLaw (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0) {a : ℝ≥0}
    (ha : 0 < a) (ha1 : a < 1) : IsProbabilityMeasure (bridgePrefixLaw X P a) := by
  refine ⟨?_⟩
  have hmap : Measurable (fun ω => DLoc.restrict a (X ω)) :=
    (DLoc.measurable_restrict a).comp hX.measurable
  rw [bridgePrefixLaw, Measure.map_apply hmap MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_bridgeWeight hX hint hpos ha ha1

/-- The laws on `[0, a]` are consistent. -/
theorem map_restrict_bridgePrefixLaw (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {a b : ℝ≥0} (ha : 0 < a) (hab : (a : ℝ) ≤ b) (hb : b < 1) :
    (bridgePrefixLaw X P b).map (restrict hab) = bridgePrefixLaw X P a := by
  have _ : 0 < a := ha
  by_cases hzero : transitionDensity X P 1 0 = 0
  · have hbw_zero : ∀ a : ℝ≥0, bridgeWeight X P a = fun _ => 0 := by
      intro a
      funext ω
      simp [bridgeWeight, hzero]
    have hlaw_zero : ∀ a : ℝ≥0, bridgePrefixLaw X P a = 0 := by
      intro a
      rw [bridgePrefixLaw, hbw_zero a]
      change (P.withDensity (0 : Ω → ℝ≥0∞)).map (fun ω => DLoc.restrict a (X ω)) = 0
      rw [withDensity_zero, Measure.map_zero]
    rw [hlaw_zero b, hlaw_zero a, Measure.map_zero]
  · have hpos : 0 < transitionDensity X P 1 0 :=
      lt_of_le_of_ne (transitionDensity_nonneg hX hint (by norm_num : (0 : ℝ≥0) < 1) 0)
        (Ne.symm hzero)
    by_cases hEq : a = b
    · subst b
      have hre : BGW.Skorokhod.restrict (E := ℝ) (T := (a : ℝ)) (a := (a : ℝ)) hab = id := by
        funext f
        apply BGW.Skorokhod.ext
        intro t
        rfl
      rw [hre, Measure.map_id]
    · have hab_le : a ≤ b := NNReal.coe_le_coe.mp hab
      have ha_lt_b : a < b := lt_of_le_of_ne hab_le hEq
      apply Measure.ext
      intro C hC
      have hmapa : Measurable (fun ω => DLoc.restrict a (X ω)) :=
        (DLoc.measurable_restrict a).comp hX.measurable
      have hmapb : Measurable (fun ω => DLoc.restrict b (X ω)) :=
        (DLoc.measurable_restrict b).comp hX.measurable
      have hpre : MeasurableSet {ω | DLoc.restrict a (X ω) ∈ C} := hmapa hC
      have hre : ∀ ω, BGW.Skorokhod.restrict hab (DLoc.restrict b (X ω)) =
          DLoc.restrict a (X ω) :=
        fun ω => DLoc.restrict_restrict hab_le (X ω)
      have hset : ((fun ω => DLoc.restrict b (X ω)) ⁻¹'
          (BGW.Skorokhod.restrict hab ⁻¹' C)) =
          {ω | DLoc.restrict a (X ω) ∈ C} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hre ω]
      calc
        ((bridgePrefixLaw X P b).map (BGW.Skorokhod.restrict hab)) C
            = (bridgePrefixLaw X P b) (BGW.Skorokhod.restrict hab ⁻¹' C) := by
                rw [Measure.map_apply (BGW.Skorokhod.measurable_restrict hab) hC]
        _ = (P.withDensity (bridgeWeight X P b))
              ((fun ω => DLoc.restrict b (X ω)) ⁻¹'
                (BGW.Skorokhod.restrict hab ⁻¹' C)) := by
                rw [bridgePrefixLaw, Measure.map_apply hmapb
                  ((BGW.Skorokhod.measurable_restrict hab) hC)]
        _ = (P.withDensity (bridgeWeight X P b)) {ω | DLoc.restrict a (X ω) ∈ C} := by
                rw [hset]
        _ = ∫⁻ ω in {ω | DLoc.restrict a (X ω) ∈ C}, bridgeWeight X P b ω ∂P := by
                rw [withDensity_apply _ hpre]
        _ = ∫⁻ ω in {ω | DLoc.restrict a (X ω) ∈ C}, bridgeWeight X P a ω ∂P :=
                lintegral_bridgeWeight_eq_of_restrict hX hint hpos ha_lt_b hb hC
        _ = (P.withDensity (bridgeWeight X P a)) {ω | DLoc.restrict a (X ω) ∈ C} := by
                rw [withDensity_apply _ hpre]
        _ = (bridgePrefixLaw X P a) C := by
                rw [bridgePrefixLaw, Measure.map_apply hmapa hC]
                congr 1

/-- For `a ≤ s < 1`, the law on `[0, a]` is dominated by that of `X`. -/
theorem exists_bridgePrefixLaw_le (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hpos : 0 < transitionDensity X P 1 0) {s : ℝ≥0} (hs : s < 1) :
    ∃ M : ℝ≥0, ∀ a : ℝ≥0, 0 < a → a ≤ s →
      bridgePrefixLaw X P a ≤ (M : ℝ≥0∞) • P.map fun ω => DLoc.restrict a (X ω) := by
  have h1s : 0 < (1 : ℝ≥0) - s := tsub_pos_of_lt hs
  obtain ⟨M', hM'⟩ := exists_transitionDensity_le hX hint h1s
  have hM'_nn : 0 ≤ M' := by
    have h := transitionDensity_nonneg hX hint h1s 0
    exact le_trans h (hM' (1 - s) le_rfl 0)
  let M : ℝ≥0 := ⟨M' / transitionDensity X P 1 0, div_nonneg hM'_nn hpos.le⟩
  have hM_eq : ENNReal.ofReal M' * (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ =
      (M : ℝ≥0∞) := by
    rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hpos,
      ENNReal.ofReal_eq_coe_nnreal (div_nonneg hM'_nn hpos.le)]
    rfl
  refine ⟨M, ?_⟩
  intro a ha has
  have h1a : 0 < (1 : ℝ≥0) - a := tsub_pos_of_lt (lt_of_le_of_lt has hs)
  have h1sa : (1 : ℝ≥0) - s ≤ (1 : ℝ≥0) - a := tsub_le_tsub_left has 1
  have hbound : ∀ ω, bridgeWeight X P a ω ≤ (M : ℝ≥0∞) := by
    intro ω
    have hnum_le : transitionDensity X P (1 - a) (-DLoc.eval a (X ω)) ≤ M' :=
      hM' (1 - a) h1sa _
    have hquot : transitionDensity X P (1 - a) (-DLoc.eval a (X ω)) /
        transitionDensity X P 1 0 ≤ M' / transitionDensity X P 1 0 :=
      div_le_div_of_nonneg_right hnum_le hpos.le
    rw [bridgeWeight, ← hM_eq, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hpos]
    exact ENNReal.ofReal_le_ofReal hquot
  have hmeas : Measurable (fun ω => DLoc.restrict a (X ω)) :=
    (DLoc.measurable_restrict a).comp hX.measurable
  calc
    bridgePrefixLaw X P a
        = (P.withDensity (bridgeWeight X P a)).map (fun ω => DLoc.restrict a (X ω)) := rfl
    _ ≤ (P.withDensity (fun _ => (M : ℝ≥0∞))).map
          (fun ω => DLoc.restrict a (X ω)) := by
          apply Measure.map_mono _ hmeas
          exact withDensity_mono (Filter.Eventually.of_forall hbound)
    _ = ((M : ℝ≥0∞) • P).map (fun ω => DLoc.restrict a (X ω)) := by
          rw [withDensity_const]
    _ = (M : ℝ≥0∞) • P.map (fun ω => DLoc.restrict a (X ω)) := by
          rw [Measure.map_smul _ hmeas.aemeasurable]

/-- The law of the increments of the bridge on `[s, s + r]` is dominated by the law of `X` on
`[0, r]`, uniformly in `r < 1 - s`. -/
theorem exists_map_shift_bridgeWeight_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hpos : 0 < transitionDensity X P 1 0) {s : ℝ≥0}
    (hs : 0 < s) :
    ∃ M : ℝ≥0, ∀ r : ℝ≥0, s + r < 1 →
      (P.withDensity (bridgeWeight X P (s + r))).map
          (fun ω => DLoc.restrict r (DLoc.shift s (X ω))) ≤
        (M : ℝ≥0∞) • P.map fun ω => DLoc.restrict r (X ω) := by
  classical
  obtain ⟨M', hM'⟩ := exists_transitionDensity_le hX hint hs
  have hM'_nn : 0 ≤ M' := by
    have h := transitionDensity_nonneg hX hint hs 0
    exact le_trans h (hM' s le_rfl 0)
  let M : ℝ≥0 := ⟨M' / transitionDensity X P 1 0, div_nonneg hM'_nn hpos.le⟩
  have hM_eq : ENNReal.ofReal M' * (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ =
      (M : ℝ≥0∞) := by
    rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hpos,
      ENNReal.ofReal_eq_coe_nnreal (div_nonneg hM'_nn hpos.le)]
    rfl
  refine ⟨M, ?_⟩
  intro r hsr
  rw [Measure.le_iff]
  intro C hC
  have h1sr : 0 < (1 : ℝ≥0) - (s + r) := tsub_pos_of_lt hsr
  have hr1 : r ≤ 1 := by
    have hsrR : (s : ℝ) + (r : ℝ) ≤ 1 := by exact_mod_cast hsr.le
    have hsR : (0 : ℝ) ≤ (s : ℝ) := s.2
    have hrR : (r : ℝ) ≤ 1 := by linarith
    exact_mod_cast hrR
  have hs_le : s ≤ (1 : ℝ≥0) - r :=
    (le_tsub_iff_right hr1).mpr hsr.le
  let U : Ω → ℝ := fun ω => DLoc.eval s (X ω)
  let Z : Ω → DLoc := fun ω => DLoc.shift s (X ω)
  let W : Ω → D (r : ℝ) ℝ := fun ω => DLoc.restrict r (Z ω)
  let Y : Ω → ℝ := fun ω => DLoc.eval r (Z ω)
  let F : Ω → D (r : ℝ) ℝ × ℝ := fun ω => (W ω, Y ω)
  have hZ_meas : Measurable Z :=
    DLoc.measurable_shift.comp (measurable_const.prodMk hX.measurable)
  have hW_meas : Measurable W := (DLoc.measurable_restrict r).comp hZ_meas
  have hY_meas : Measurable Y := (DLoc.measurable_eval r).comp hZ_meas
  have hF_meas : Measurable F := hW_meas.prodMk hY_meas
  have hU_meas : Measurable U := (DLoc.measurable_eval s).comp hX.measurable
  have hIndep_UZ : IndepFun U Z P := by
    let es : Set.Icc (0 : ℝ) (s : ℝ) := ⟨(s : ℝ), s.2, le_rfl⟩
    have heval : Measurable (fun p : D (s : ℝ) ℝ => p es) := measurable_eval es
    have h0 : IndepFun (fun ω => DLoc.restrict s (X ω)) Z P :=
      hX.indepFun_restrict_shift s
    have h1 : IndepFun ((fun p : D (s : ℝ) ℝ => p es) ∘
        (fun ω => DLoc.restrict s (X ω))) Z P :=
      h0.comp heval measurable_id
    have hU_eq : ((fun p : D (s : ℝ) ℝ => p es) ∘
        (fun ω => DLoc.restrict s (X ω))) = U := rfl
    rw [hU_eq] at h1
    exact h1
  have hPairMeas : Measurable (fun p : DLoc =>
      (DLoc.restrict r p, DLoc.eval r p)) :=
    (DLoc.measurable_restrict r).prodMk (DLoc.measurable_eval r)
  have hIndep_UF : IndepFun U F P := by
    have h := hIndep_UZ.comp measurable_id hPairMeas
    simpa only [Function.comp_def, id_eq, F, W, Y] using h
  have hProd : P.map (fun ω => (U ω, F ω)) = (P.map U).prod (P.map F) :=
    hIndep_UF.map_prod_eq_prod_map_map hU_meas.aemeasurable hF_meas.aemeasurable
  have hUlaw : P.map U = volume.withDensity
      (fun x => ENNReal.ofReal (transitionDensity X P s x)) :=
    map_eval_eq_withDensity hX hint hs
  let K : ℝ × (D (r : ℝ) ℝ × ℝ) → ℝ≥0∞ := fun q =>
    if q.2.1 ∈ C then
      ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (-(q.1 + q.2.2)) /
        transitionDensity X P 1 0)
    else 0
  have hK_meas : Measurable K := by
    have harg : Measurable (fun q : ℝ × (D (r : ℝ) ℝ × ℝ) => -(q.1 + q.2.2)) :=
      (measurable_fst.add (measurable_snd.comp measurable_snd)).neg
    have hcont : Measurable (fun q : ℝ × (D (r : ℝ) ℝ × ℝ) =>
        transitionDensity X P (1 - (s + r)) (-(q.1 + q.2.2)) /
          transitionDensity X P 1 0) :=
      ((continuous_transitionDensity hint h1sr).measurable.comp harg).div_const _
    exact Measurable.ite (hC.preimage (measurable_fst.comp measurable_snd))
      (ENNReal.measurable_ofReal.comp hcont) measurable_const
  have hcomp : (fun ω => K (U ω, F ω)) =
      (W ⁻¹' C).indicator (bridgeWeight X P (s + r)) := by
    funext ω
    have hXsr : DLoc.eval (s + r) (X ω) = U ω + Y ω := by
      dsimp only [U, Y, Z, DLoc.eval, DLoc.shift]
      ring
    change (if W ω ∈ C then ENNReal.ofReal
        (transitionDensity X P (1 - (s + r)) (-(U ω + Y ω)) /
          transitionDensity X P 1 0) else 0) =
      (W ⁻¹' C).indicator (bridgeWeight X P (s + r)) ω
    by_cases hω : W ω ∈ C
    · rw [ite_eq_left hω, Set.indicator_of_mem (show ω ∈ W ⁻¹' C from hω), bridgeWeight, hXsr]
    · rw [ite_eq_right hω, Set.indicator_of_notMem (show ω ∉ W ⁻¹' C from hω)]
  have hLHS : ((P.withDensity (bridgeWeight X P (s + r))).map W) C =
      ∫⁻ ω, (W ⁻¹' C).indicator (bridgeWeight X P (s + r)) ω ∂P := by
    calc
      ((P.withDensity (bridgeWeight X P (s + r))).map W) C
          = (P.withDensity (bridgeWeight X P (s + r))) (W ⁻¹' C) := by
              rw [Measure.map_apply hW_meas hC]
      _ = ∫⁻ ω in W ⁻¹' C, bridgeWeight X P (s + r) ω ∂P := by
              rw [withDensity_apply _ (hW_meas hC)]
      _ = ∫⁻ ω, (W ⁻¹' C).indicator (bridgeWeight X P (s + r)) ω ∂P := by
              rw [lintegral_indicator (hW_meas hC)]
  have hsumsr : s + ((1 : ℝ≥0) - (s + r)) = 1 - r := by
    apply NNReal.coe_injective
    have hsrR : (s : ℝ) + (r : ℝ) ≤ 1 := by exact_mod_cast hsr.le
    rw [NNReal.coe_add, NNReal.coe_sub hsr.le, NNReal.coe_sub hr1]
    push_cast
    ring
  have hInner : ∀ q : D (r : ℝ) ℝ × ℝ,
      ∫⁻ x, K (x, q) ∂(P.map U) ≤
        if q.1 ∈ C then ENNReal.ofReal M' *
          (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ else 0 := by
    intro q
    have hKq_meas : Measurable (fun x : ℝ => K (x, q)) :=
      hK_meas.comp (measurable_id.prodMk measurable_const)
    have hinner_eq : ∫⁻ x, K (x, q) ∂(P.map U) =
        ∫⁻ x, ENNReal.ofReal (transitionDensity X P s x) * K (x, q) ∂volume := by
      calc
        ∫⁻ x, K (x, q) ∂(P.map U)
            = ∫⁻ x, K (x, q) ∂(volume.withDensity
                (fun x => ENNReal.ofReal (transitionDensity X P s x))) := by rw [hUlaw]
        _ = ∫⁻ x, ENNReal.ofReal (transitionDensity X P s x) * K (x, q) ∂volume := by
                exact lintegral_withDensity_eq_lintegral_mul volume
                  (ENNReal.measurable_ofReal.comp (continuous_transitionDensity hint hs).measurable)
                  (g := fun x => K (x, q)) hKq_meas
    rw [hinner_eq]
    by_cases hq : q.1 ∈ C
    · simp only [K, hq, ite_true]
      have hconv : ∫⁻ x, ENNReal.ofReal (transitionDensity X P s x) *
            ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (-(x + q.2))) ∂volume =
          ENNReal.ofReal (transitionDensity X P (1 - r) (-q.2)) := by
        have h1 := transitionDensity_add_lintegral hX hint hs h1sr (-q.2)
        rw [hsumsr] at h1
        calc
          ∫⁻ x, ENNReal.ofReal (transitionDensity X P s x) *
              ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (-(x + q.2))) ∂volume
              = ∫⁻ x, ENNReal.ofReal (transitionDensity X P s x) *
                  ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (-q.2 - x)) ∂volume := by
                  apply lintegral_congr
                  intro x
                  ring_nf
          _ = ENNReal.ofReal (transitionDensity X P (1 - r) (-q.2)) := h1
      have hfg_meas : Measurable (fun x : ℝ =>
          ENNReal.ofReal (transitionDensity X P s x) *
          ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (-(x + q.2)))) :=
        (ENNReal.measurable_ofReal.comp (continuous_transitionDensity hint hs).measurable).mul
          (ENNReal.measurable_ofReal.comp
            ((continuous_transitionDensity hint h1sr).measurable.comp
              (measurable_id.add measurable_const).neg))
      have hp_bound : transitionDensity X P (1 - r) (-q.2) ≤ M' :=
        hM' (1 - r) hs_le (-q.2)
      calc
        ∫⁻ x, ENNReal.ofReal (transitionDensity X P s x) *
            ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (-(x + q.2)) /
              transitionDensity X P 1 0) ∂volume
            = ∫⁻ x, ENNReal.ofReal (transitionDensity X P s x) *
                (ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (-(x + q.2))) *
                  (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹) ∂volume := by
                apply lintegral_congr
                intro x
                rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
        _ = ∫⁻ x, (ENNReal.ofReal (transitionDensity X P s x) *
                ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (-(x + q.2)))) *
                (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂volume := by
                apply lintegral_congr
                intro x
                rw [mul_assoc]
        _ = (∫⁻ x, ENNReal.ofReal (transitionDensity X P s x) *
                ENNReal.ofReal (transitionDensity X P (1 - (s + r)) (-(x + q.2))) ∂volume) *
                (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ := by
                rw [lintegral_mul_const _ hfg_meas]
        _ = ENNReal.ofReal (transitionDensity X P (1 - r) (-q.2)) *
                (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ := by rw [hconv]
        _ ≤ ENNReal.ofReal M' * (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ := by
                gcongr
    · simp [K, hq]
  have hCalc : ∫⁻ ω, K (U ω, F ω) ∂P =
      ∫⁻ q, ∫⁻ x, K (x, q) ∂(P.map U) ∂(P.map F) := by
    calc
      ∫⁻ ω, K (U ω, F ω) ∂P
          = ∫⁻ z, K z ∂(P.map fun ω => (U ω, F ω)) := by
              rw [lintegral_map hK_meas (hU_meas.prodMk hF_meas)]
      _ = ∫⁻ z, K z ∂((P.map U).prod (P.map F)) := by rw [hProd]
      _ = ∫⁻ q, ∫⁻ x, K (x, q) ∂(P.map U) ∂(P.map F) := by
              rw [lintegral_prod_symm _ hK_meas.aemeasurable]
  have hOuter : ∫⁻ q, (if q.1 ∈ C then ENNReal.ofReal M' *
        (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ else 0) ∂(P.map F) =
      ENNReal.ofReal M' * (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ *
        (P.map W) C := by
    let h : D (r : ℝ) ℝ → ℝ≥0∞ := fun w =>
      if w ∈ C then ENNReal.ofReal M' *
        (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ else 0
    have hh_meas : Measurable h :=
      Measurable.ite hC measurable_const measurable_const
    calc
      ∫⁻ q, (if q.1 ∈ C then ENNReal.ofReal M' *
            (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ else 0) ∂(P.map F)
          = ∫⁻ q, h (Prod.fst q) ∂(P.map F) := rfl
      _ = ∫⁻ w, h w ∂((P.map F).map Prod.fst) :=
              (lintegral_map hh_meas measurable_fst).symm
      _ = ∫⁻ w, h w ∂(P.map W) := by
              rw [Measure.map_map measurable_fst hF_meas]
              congr 1
      _ = ∫⁻ w in C, ENNReal.ofReal M' *
            (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂(P.map W) := by
              rw [← lintegral_indicator hC]
              apply lintegral_congr
              intro w
              by_cases hw : w ∈ C <;> simp [h, hw]
      _ = ENNReal.ofReal M' * (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ *
            (P.map W) C := by
              rw [setLIntegral_const]
  have hZLaw : P.map Z = P.map X := (hX.map_eq hT (hX.shift s)).symm
  have hWLaw : P.map W = P.map (fun ω => DLoc.restrict r (X ω)) := by
    calc
      P.map W = (P.map Z).map (DLoc.restrict r) := by
          rw [Measure.map_map (DLoc.measurable_restrict r) hZ_meas]
          rfl
      _ = (P.map X).map (DLoc.restrict r) := by rw [hZLaw]
      _ = P.map (fun ω => DLoc.restrict r (X ω)) := by
          rw [Measure.map_map (DLoc.measurable_restrict r) hX.measurable]
          rfl
  calc
    ((P.withDensity (bridgeWeight X P (s + r))).map W) C
        = ∫⁻ ω, K (U ω, F ω) ∂P := by rw [hLHS, hcomp]
    _ = ∫⁻ q, ∫⁻ x, K (x, q) ∂(P.map U) ∂(P.map F) := hCalc
    _ ≤ ∫⁻ q, (if q.1 ∈ C then ENNReal.ofReal M' *
            (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ else 0) ∂(P.map F) := by
            apply lintegral_mono
            intro q
            exact hInner q
    _ = ENNReal.ofReal M' * (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ *
            (P.map W) C := hOuter
    _ = (M : ℝ≥0∞) * (P.map W) C := by rw [hM_eq]
    _ = (M : ℝ≥0∞) * (P.map fun ω => DLoc.restrict r (X ω)) C := by rw [hWLaw]
    _ = ((M : ℝ≥0∞) • P.map fun ω => DLoc.restrict r (X ω)) C := by
            rw [Measure.smul_apply, smul_eq_mul]

/-- The bridge is small near time `1`: its value at time `a ≥ 1/2` has tails dominated by those
of `X_{1-a}`. -/
theorem exists_bridgeWeight_tail_le (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hpos : 0 < transitionDensity X P 1 0) :
    ∃ M : ℝ≥0, ∀ a : ℝ≥0, 1 / 2 ≤ a → a < 1 → ∀ x : ℝ,
      P.withDensity (bridgeWeight X P a) {ω | x < |DLoc.eval a (X ω)|} ≤
        (M : ℝ≥0∞) * P {ω | x < |DLoc.eval (1 - a) (X ω)|} := by
  have hhalf : (0 : ℝ≥0) < 1 / 2 := by norm_num
  obtain ⟨M', hM'⟩ := exists_transitionDensity_le hX hint hhalf
  have hM'_nn : 0 ≤ M' := by
    have h := transitionDensity_nonneg hX hint hhalf 0
    exact le_trans h (hM' (1 / 2) le_rfl 0)
  let M : ℝ≥0 := ⟨M' / transitionDensity X P 1 0, div_nonneg hM'_nn hpos.le⟩
  have hM_eq : ENNReal.ofReal M' * (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ =
      (M : ℝ≥0∞) := by
    rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hpos,
      ENNReal.ofReal_eq_coe_nnreal (div_nonneg hM'_nn hpos.le)]
    rfl
  refine ⟨M, ?_⟩
  intro a ha2 ha1 x
  have ha_pos : 0 < a := lt_of_lt_of_le hhalf ha2
  have h1a : 0 < (1 : ℝ≥0) - a := tsub_pos_of_lt ha1
  let U : Ω → ℝ := fun ω => DLoc.eval a (X ω)
  let V : Ω → ℝ := fun ω => DLoc.eval (1 - a) (X ω)
  let S : Set ℝ := {y : ℝ | x < |y|}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hU_meas : Measurable U := measurable_eval_X hX a
  have hV_meas : Measurable V := measurable_eval_X hX (1 - a)
  have hUlaw : P.map U = volume.withDensity
      (fun y => ENNReal.ofReal (transitionDensity X P a y)) :=
    map_eval_eq_withDensity hX hint ha_pos
  have hVlaw : P.map V = volume.withDensity
      (fun y => ENNReal.ofReal (transitionDensity X P (1 - a) y)) :=
    map_eval_eq_withDensity hX hint h1a
  let fV : ℝ → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (transitionDensity X P (1 - a) y)
  let fA : ℝ → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (transitionDensity X P a y)
  have hfA_meas : Measurable fA :=
    ENNReal.measurable_ofReal.comp (continuous_transitionDensity hint ha_pos).measurable
  have hfV_meas : Measurable fV :=
    ENNReal.measurable_ofReal.comp (continuous_transitionDensity hint h1a).measurable
  let g : ℝ → ℝ≥0∞ := fun y => S.indicator (fun y =>
    ENNReal.ofReal (transitionDensity X P (1 - a) (-y) /
      transitionDensity X P 1 0)) y
  have hg_meas : Measurable g := by
    have hcont : Measurable (fun y : ℝ =>
        ENNReal.ofReal (transitionDensity X P (1 - a) (-y) /
          transitionDensity X P 1 0)) :=
      ENNReal.measurable_ofReal.comp
        ((((continuous_transitionDensity hint h1a).comp continuous_neg).div_const _).measurable)
    exact Measurable.ite hS_meas hcont measurable_const
  have hLHS : P.withDensity (bridgeWeight X P a) {ω | x < |DLoc.eval a (X ω)|} =
      ∫⁻ y in S, fA y * fV (-y) *
        (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂volume := by
    have hU_pre : MeasurableSet (U ⁻¹' S) := hU_meas hS_meas
    have hstep1 : P.withDensity (bridgeWeight X P a) (U ⁻¹' S) =
        ∫⁻ ω, (U ⁻¹' S).indicator (bridgeWeight X P a) ω ∂P := by
      rw [withDensity_apply _ hU_pre, lintegral_indicator hU_pre]
    have hstep2 : ∫⁻ ω, (U ⁻¹' S).indicator (bridgeWeight X P a) ω ∂P =
        ∫⁻ ω, g (U ω) ∂P := by
      apply lintegral_congr
      intro ω
      by_cases hω : U ω ∈ S
      · simp only [g]
        rw [Set.indicator_of_mem (show ω ∈ U ⁻¹' S from hω), Set.indicator_of_mem hω]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ U ⁻¹' S from hω)]
        simp only [g]
        rw [Set.indicator_of_notMem hω]
    have hstep3 : ∫⁻ ω, g (U ω) ∂P = ∫⁻ y, g y ∂(P.map U) :=
      (lintegral_map hg_meas hU_meas).symm
    have hstep4 : ∫⁻ y, g y ∂(P.map U) =
        ∫⁻ y, fA y * g y ∂volume := by
      rw [hUlaw, lintegral_withDensity_eq_lintegral_mul volume hfA_meas hg_meas]
      simp only [Pi.mul_apply, fA]
    have hstep5 : ∫⁻ y, fA y * g y ∂volume =
        ∫⁻ y in S, fA y * fV (-y) *
          (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂volume := by
      calc
        ∫⁻ y, fA y * g y ∂volume
            = ∫⁻ y, S.indicator (fun y => fA y * fV (-y) *
                (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹) y ∂volume := by
                apply lintegral_congr
                intro y
                by_cases hy : y ∈ S
                · rw [show g y = ENNReal.ofReal (transitionDensity X P (1 - a) (-y) /
                      transitionDensity X P 1 0) from by
                        simp only [g]
                        exact Set.indicator_of_mem hy _]
                  rw [Set.indicator_of_mem hy, ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
                  simp only [fA, fV]
                  rw [mul_assoc]
                · rw [show g y = 0 from by
                        simp only [g]
                        exact Set.indicator_of_notMem hy _]
                  rw [Set.indicator_of_notMem hy]
                  simp
        _ = ∫⁻ y in S, fA y * fV (-y) *
                (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂volume := by
                rw [lintegral_indicator hS_meas]
    calc
      P.withDensity (bridgeWeight X P a) {ω | x < |DLoc.eval a (X ω)|}
          = P.withDensity (bridgeWeight X P a) (U ⁻¹' S) := rfl
      _ = ∫⁻ ω, (U ⁻¹' S).indicator (bridgeWeight X P a) ω ∂P := hstep1
      _ = ∫⁻ ω, g (U ω) ∂P := hstep2
      _ = ∫⁻ y, g y ∂(P.map U) := hstep3
      _ = ∫⁻ y, fA y * g y ∂volume := hstep4
      _ = ∫⁻ y in S, fA y * fV (-y) *
            (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂volume := hstep5
  have hle1 : ∫⁻ y in S, fA y * fV (-y) *
        (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂volume ≤
      ∫⁻ y in S, ENNReal.ofReal M' * fV (-y) *
        (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂volume := by
    apply lintegral_mono
    intro y
    dsimp only
    gcongr
    exact ENNReal.ofReal_le_ofReal (hM' a ha2 y)
  have hle2 : ∫⁻ y in S, ENNReal.ofReal M' * fV (-y) *
        (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂volume =
      ENNReal.ofReal M' * (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ *
        ∫⁻ y in S, fV (-y) ∂volume := by
    have hfg_meas : Measurable (fun y : ℝ => ENNReal.ofReal M' * fV (-y)) :=
      measurable_const.mul (hfV_meas.comp measurable_neg)
    have hneg_meas : Measurable (fun y : ℝ => fV (-y)) := hfV_meas.comp measurable_neg
    calc
      ∫⁻ y in S, ENNReal.ofReal M' * fV (-y) *
          (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂volume
          = (∫⁻ y in S, ENNReal.ofReal M' * fV (-y) ∂volume) *
              (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ := by
              rw [lintegral_mul_const _ hfg_meas]
      _ = (ENNReal.ofReal M' * ∫⁻ y in S, fV (-y) ∂volume) *
              (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ := by
              rw [lintegral_const_mul (r := ENNReal.ofReal M')
                (f := fun y : ℝ => fV (-y)) hneg_meas]
      _ = ENNReal.ofReal M' * (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ *
              ∫⁻ y in S, fV (-y) ∂volume := by
              ring
  have hneg : ∫⁻ y in S, fV (-y) ∂volume = ∫⁻ y in S, fV y ∂volume := by
    have hSsymm : ∀ y : ℝ, -y ∈ S ↔ y ∈ S := by
      intro y
      simp only [S, Set.mem_ofPred_eq, abs_neg]
    calc
      ∫⁻ y in S, fV (-y) ∂volume
          = ∫⁻ y, S.indicator (fun y => fV (-y)) y ∂volume := by
              rw [lintegral_indicator hS_meas]
      _ = ∫⁻ y, (S.indicator fV) (-y) ∂volume := by
              apply lintegral_congr
              intro y
              by_cases hy : y ∈ S
              · have hny : -y ∈ S := (hSsymm y).mpr hy
                rw [Set.indicator_of_mem hy, Set.indicator_of_mem hny]
              · have hny : -y ∉ S := by
                  intro h
                  exact hy ((hSsymm y).mp h)
                rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hny]
      _ = ∫⁻ z, (S.indicator fV) z ∂(volume.map fun y : ℝ => -y) := by
              rw [lintegral_map (hfV_meas.indicator hS_meas) measurable_neg]
      _ = ∫⁻ z, (S.indicator fV) z ∂volume := by
              rw [Measure.map_neg_eq_self (volume : Measure ℝ)]
      _ = ∫⁻ y in S, fV y ∂volume := by
              rw [lintegral_indicator hS_meas]
  have hVint : ∫⁻ y in S, fV y ∂volume = P {ω | x < |DLoc.eval (1 - a) (X ω)|} := by
    calc
      ∫⁻ y in S, fV y ∂volume
          = (volume.withDensity fV) S := (withDensity_apply fV hS_meas).symm
      _ = (P.map V) S := by rw [hVlaw]
      _ = P (V ⁻¹' S) := by rw [Measure.map_apply hV_meas hS_meas]
      _ = P {ω | x < |DLoc.eval (1 - a) (X ω)|} := rfl
  calc
    P.withDensity (bridgeWeight X P a) {ω | x < |DLoc.eval a (X ω)|}
        = ∫⁻ y in S, fA y * fV (-y) *
            (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂volume := hLHS
    _ ≤ ∫⁻ y in S, ENNReal.ofReal M' * fV (-y) *
            (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂volume := hle1
    _ = ENNReal.ofReal M' * (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ *
            ∫⁻ y in S, fV (-y) ∂volume := hle2
    _ = ENNReal.ofReal M' * (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ *
            ∫⁻ y in S, fV y ∂volume := by rw [hneg]
    _ = ENNReal.ofReal M' * (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ *
            P {ω | x < |DLoc.eval (1 - a) (X ω)|} := by rw [hVint]
    _ = (M : ℝ≥0∞) * P {ω | x < |DLoc.eval (1 - a) (X ω)|} := by rw [hM_eq]

end LevyMaps
