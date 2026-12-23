module

public import LevyMaps.Proofs.Theorem12.BridgeLocal

/-!
# Infima of the bridge over separated intervals
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod
open Filter Topology Set
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

/-- The restriction to `[0, q]` of the constant extension to `[0, a]` of a path on `[0, a]` is the
restriction of the path to `[0, q]`. -/
private lemma DLoc.restrict_extendToDLoc_eq_restrict {a q : ℝ≥0} (h : q ≤ a)
    (g : D (a : ℝ) ℝ) :
    DLoc.restrict q (BGW.Skorokhod.extendToDLoc a g) = BGW.Skorokhod.restrict h g := by
  apply BGW.Skorokhod.ext
  intro t
  have ht : (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) ≤ a := by
    apply NNReal.coe_le_coe.mp
    exact le_trans t.2.2 h
  have h1 := BridgeLocal.extendToDLoc_eval (T := a) (g := g)
    (t := ⟨(t : ℝ), t.2.1⟩) ht
  have heq : (⟨(↑(⟨(t : ℝ), t.2.1⟩ : ℝ≥0) : ℝ), (⟨(t : ℝ), t.2.1⟩ : ℝ≥0).2,
      by exact_mod_cast ht⟩ : Set.Icc (0 : ℝ) (a : ℝ)) =
      (⟨(t : ℝ), t.2.1, t.2.2.trans h⟩ : Set.Icc (0 : ℝ) (a : ℝ)) := Subtype.ext rfl
  change DLoc.eval (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) (BGW.Skorokhod.extendToDLoc a g) =
    g ⟨(t : ℝ), t.2.1, t.2.2.trans h⟩
  rw [h1]
  exact congrArg g heq

/-- Restricting the constant extension of a restricted local path recovers the restriction of the
local path. -/
private lemma DLoc.restrict_extendToDLoc_restrict {a q : ℝ≥0} (h : q ≤ a) (f : DLoc) :
    DLoc.restrict q (BGW.Skorokhod.extendToDLoc a (DLoc.restrict a f)) =
      DLoc.restrict q f := by
  rw [DLoc.restrict_extendToDLoc_eq_restrict h (DLoc.restrict a f)]
  exact DLoc.restrict_restrict h f

/-- If `U` is a measurable function of the path on `[0, q]` and `W` a measurable function of the
shifted path after `p'`, with `q < p'`, then `U` almost surely does not equal the increment
`X(p') - X(q)` plus `W`. -/
private lemma measure_eq_zero_of_restrict_eq_increment_add_shift
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {qT pT : ℝ≥0} (hqp : qT < pT)
    {U : D (qT : ℝ) ℝ → ℝ} (hU : Measurable U)
    {W : DLoc → ℝ} (hW : Measurable W) :
    P {ω | U (DLoc.restrict qT (X ω)) =
      (DLoc.eval pT (X ω) - DLoc.eval qT (X ω)) + W (DLoc.shift pT (X ω))} = 0 := by
  let r : ℝ≥0 := pT - qT
  have hqr : qT + r = pT := add_tsub_cancel_of_le hqp.le
  let A : Ω → D (qT : ℝ) ℝ := fun ω => DLoc.restrict qT (X ω)
  let Y : Ω → DLoc := fun ω => DLoc.shift qT (X ω)
  let B : Ω → D (r : ℝ) ℝ := fun ω => DLoc.restrict r (Y ω)
  let C : Ω → DLoc := fun ω => DLoc.shift r (Y ω)
  let topR : Set.Icc (0 : ℝ) (r : ℝ) := ⟨(r : ℝ), r.2, le_rfl⟩
  let U' : Ω → ℝ := fun ω => U (A ω)
  let V : Ω → ℝ := fun ω => B ω topR
  let W' : Ω → ℝ := fun ω => W (C ω)
  have hA_meas : Measurable A := (DLoc.measurable_restrict qT).comp hX.measurable
  have hY_meas : Measurable Y :=
    (BridgeLocal.measurable_DLoc_shift_const qT).comp hX.measurable
  have hB_meas : Measurable B := (DLoc.measurable_restrict r).comp hY_meas
  have hC_meas : Measurable C :=
    (BridgeLocal.measurable_DLoc_shift_const r).comp hY_meas
  have hU'_meas : Measurable U' := hU.comp hA_meas
  have hV_meas : Measurable V := (measurable_eval topR).comp hB_meas
  have hW'_meas : Measurable W' := hW.comp hC_meas
  have hV_eq : ∀ ω, V ω = DLoc.eval pT (X ω) - DLoc.eval qT (X ω) := by
    intro ω
    change DLoc.eval r (DLoc.shift qT (X ω)) =
      DLoc.eval pT (X ω) - DLoc.eval qT (X ω)
    change DLoc.eval (qT + r) (X ω) - DLoc.eval qT (X ω) = _
    rw [hqr]
  have hC_eq : ∀ ω, C ω = DLoc.shift pT (X ω) := by
    intro ω
    change DLoc.shift r (DLoc.shift qT (X ω)) = DLoc.shift pT (X ω)
    rw [DLoc.shift_shift, hqr]
  have hAY : IndepFun A Y P := hX.indepFun_restrict_shift qT
  let φ : DLoc → D (r : ℝ) ℝ × DLoc := fun y => (DLoc.restrict r y, DLoc.shift r y)
  have hφ_meas : Measurable φ :=
    (DLoc.measurable_restrict r).prodMk (BridgeLocal.measurable_DLoc_shift_const r)
  have hφ_eq : ∀ ω, φ (Y ω) = (B ω, C ω) := fun ω => rfl
  have hAB : IndepFun A (fun ω => (B ω, C ω)) P := by
    have h := hAY.comp measurable_id hφ_meas
    refine h.congr (Filter.Eventually.of_forall fun ω => rfl)
      (Filter.Eventually.of_forall fun ω => hφ_eq ω)
  have hBC : IndepFun B C P :=
    (hX.shift qT).indepFun_restrict_shift r
  have htriple : ∀ (sU sV sW : Set ℝ),
      MeasurableSet sU → MeasurableSet sV → MeasurableSet sW →
      P {ω | U' ω ∈ sU ∧ V ω ∈ sV ∧ W' ω ∈ sW} =
        P {ω | U' ω ∈ sU} * P {ω | V ω ∈ sV} * P {ω | W' ω ∈ sW} := by
    intro sU sV sW hsU hsV hsW
    let E0 : Set (D (qT : ℝ) ℝ) := U ⁻¹' sU
    let E1 : Set (D (r : ℝ) ℝ) := (fun g : D (r : ℝ) ℝ => g topR) ⁻¹' sV
    let E2 : Set DLoc := W ⁻¹' sW
    have hE0 : MeasurableSet E0 := hU hsU
    have hE1 : MeasurableSet E1 := (measurable_eval topR) hsV
    have hE2 : MeasurableSet E2 := hW hsW
    have hEvent : {ω | U' ω ∈ sU ∧ V ω ∈ sV ∧ W' ω ∈ sW} =
        {ω | A ω ∈ E0 ∧ B ω ∈ E1 ∧ C ω ∈ E2} := by
      ext ω
      simp [E0, E1, E2, U', V, W', A, B, C]
    have hI1 : {ω | A ω ∈ E0 ∧ B ω ∈ E1 ∧ C ω ∈ E2} =
        A ⁻¹' E0 ∩ (fun ω => (B ω, C ω)) ⁻¹' (E1 ×ˢ E2) := by
      ext ω
      simp [Set.mem_prod]
    have hI2 : (fun ω => (B ω, C ω)) ⁻¹' (E1 ×ˢ E2) =
        B ⁻¹' E1 ∩ C ⁻¹' E2 := by
      ext ω
      simp [Set.mem_prod]
    have hprobU : P (A ⁻¹' E0) = P {ω | U' ω ∈ sU} := rfl
    have hprobV : P (B ⁻¹' E1) = P {ω | V ω ∈ sV} := rfl
    have hprobW : P (C ⁻¹' E2) = P {ω | W' ω ∈ sW} := rfl
    rw [hEvent, hI1]
    rw [hAB.measure_inter_preimage_eq_mul (s := E0) (t := E1 ×ˢ E2) hE0 (hE1.prod hE2)]
    rw [hI2, hBC.measure_inter_preimage_eq_mul (s := E1) (t := E2) hE1 hE2]
    rw [hprobU, hprobV, hprobW]
    ring
  have hVZ : IndepFun V (fun ω => U' ω - W' ω) P := by
    have h := (BridgeLocal.indepFun_of_triple_measure hU'_meas hV_meas hW'_meas htriple).comp
      measurable_id (measurable_fst.sub measurable_snd)
    simpa [Function.comp_def] using h
  have hVlaw : P.map V ≪ volume := by
    have hVshift : V = fun ω => DLoc.eval (pT - qT) (DLoc.shift qT (X ω)) := by
      funext ω
      change DLoc.eval r (DLoc.shift qT (X ω)) = _
      rfl
    rw [hVshift]
    exact BridgeLocal.map_shift_eval_absolutelyContinuous hX hint hqp
  have hVZ_eq : P {ω | V ω = U' ω - W' ω} = 0 :=
    BridgeLocal.measure_eq_zero_of_indepFun_of_absolutelyContinuous hV_meas
      (hU'_meas.sub hW'_meas) hVZ hVlaw
  have hset : {ω | U' ω = V ω + W' ω} = {ω | V ω = U' ω - W' ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hzero : P {ω | U' ω = V ω + W' ω} = 0 := by
    rw [hset]
    exact hVZ_eq
  have hset2 : {ω | U (DLoc.restrict qT (X ω)) =
      (DLoc.eval pT (X ω) - DLoc.eval qT (X ω)) + W (DLoc.shift pT (X ω))} =
      {ω | U' ω = V ω + W' ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, U', W', A]
    rw [hV_eq ω, hC_eq ω]
  rwa [hset2]

/-- The infima of the bridge over two separated intervals are different. -/
theorem IsBridgeLaw.ae_inf_ne (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, ∀ p q p' q' : ℚ, 0 ≤ p → p < q → q < p' → p' < q' → q' < 1 →
      BridgeLocal.infIntervalD f p q ≠ BridgeLocal.infIntervalD f p' q' := by
  have hpos : 0 < transitionDensity X P 1 0 := transitionDensity_one_pos hT hX hint 0
  have hcount : ∀ᵐ f : D 1 ℝ ∂Q, ∀ a : ℚ,
      ∀ (_ha0 : (0 : ℚ) < a) (_ha1 : a < 1),
      ∀ p q p' q' : ℚ, 0 ≤ p → p < q → q < p' → p' < q' → q' < a →
        BridgeLocal.infIntervalD f p q ≠ BridgeLocal.infIntervalD f p' q' := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases ha : (0 : ℚ) < a ∧ a < 1
    · let aT : ℝ≥0 := Real.toNNReal (a : ℝ)
      have ha0R : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha.1
      have ha1R : (a : ℝ) < 1 := by exact_mod_cast ha.2
      have haTval : (aT : ℝ) = (a : ℝ) := Real.coe_toNNReal _ ha0R.le
      have ha0T : 0 < aT := Real.toNNReal_pos.mpr ha0R
      have ha1T : (aT : ℝ) < 1 := by rw [haTval]; exact ha1R
      have hmain : ∀ᵐ f : D 1 ℝ ∂Q, ∀ p q p' q' : ℚ,
          0 ≤ p → p < q → q < p' → p' < q' → q' < a →
            BridgeLocal.infIntervalD f p q ≠ BridgeLocal.infIntervalD f p' q' := by
        refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q =>
          ae_all_iff.mpr fun p' => ae_all_iff.mpr fun q' => ?_
        by_cases hcond : 0 ≤ p ∧ p < q ∧ q < p' ∧ p' < q' ∧ q' < a
        · have hp0R : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hcond.1
          have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hcond.2.1
          have hqp'R : (q : ℝ) < (p' : ℝ) := by exact_mod_cast hcond.2.2.1
          have hp'q'R : (p' : ℝ) < (q' : ℝ) := by exact_mod_cast hcond.2.2.2.1
          have hq'aR : (q' : ℝ) < (a : ℝ) := by exact_mod_cast hcond.2.2.2.2
          have hq0R : (0 : ℝ) ≤ (q : ℝ) := le_trans hp0R hpqR.le
          have hq'0R : (0 : ℝ) < (q' : ℝ) :=
            lt_of_le_of_lt hp0R (lt_trans hpqR (lt_trans hqp'R hp'q'R))
          let qT : ℝ≥0 := ⟨(q : ℝ), hq0R⟩
          let p'T : ℝ≥0 := ⟨(p' : ℝ), le_of_lt (lt_of_le_of_lt hq0R hqp'R)⟩
          let q'T : ℝ≥0 := ⟨(q' : ℝ), le_of_lt (lt_of_le_of_lt hq0R (lt_trans hqp'R hp'q'R))⟩
          have hp'Tq'T : p'T ≤ q'T := by
            change (p' : ℝ) ≤ (q' : ℝ)
            exact hp'q'R.le
          have hq'T_aT : q'T ≤ aT := by
            apply NNReal.coe_le_coe.mp
            change (q' : ℝ) ≤ (aT : ℝ)
            rw [haTval]
            exact hq'aR.le
          have hqT_aT : qT ≤ aT :=
            le_trans (le_trans (by change (q : ℝ) ≤ (p' : ℝ); exact hqp'R.le) hp'Tq'T) hq'T_aT
          have hqTp'T : qT < p'T := by
            change (q : ℝ) < (p' : ℝ)
            exact hqp'R
          let B : Set (D (aT : ℝ) ℝ) :=
            {g | BridgeLocal.infIntervalD g (p : ℝ) (q : ℝ) =
              BridgeLocal.infIntervalD g (p' : ℝ) (q' : ℝ)}
          have hB_meas : MeasurableSet B :=
            measurableSet_eq_fun (BridgeLocal.measurable_infIntervalD (p : ℝ) (q : ℝ))
              (BridgeLocal.measurable_infIntervalD (p' : ℝ) (q' : ℝ))
          let topQ : Set.Icc (0 : ℝ) (qT : ℝ) := ⟨(qT : ℝ), qT.2, le_rfl⟩
          let U : D (qT : ℝ) ℝ → ℝ := fun g =>
            BridgeLocal.infIntervalD g (p : ℝ) (q : ℝ) - g topQ
          have hU_meas : Measurable U := by
            have h1 : Measurable (fun g : D (qT : ℝ) ℝ =>
                BridgeLocal.infIntervalD g (p : ℝ) (q : ℝ)) :=
              BridgeLocal.measurable_infIntervalD (T := (qT : ℝ)) (p : ℝ) (q : ℝ)
            have h2 : Measurable (fun g : D (qT : ℝ) ℝ => g topQ) :=
              measurable_eval topQ
            exact h1.sub h2
          let W : DLoc → ℝ := fun y =>
            BridgeLocal.infPrefixD (DLoc.restrict (q'T - p'T) y)
              ((q'T - p'T : ℝ≥0) : ℝ)
          have hW_meas : Measurable W :=
            (BridgeLocal.measurable_infPrefixD (T := ((q'T - p'T : ℝ≥0) : ℝ))
              ((q'T - p'T : ℝ≥0) : ℝ)).comp (DLoc.measurable_restrict (q'T - p'T))
          have hzero : P ((fun ω => DLoc.restrict aT (X ω)) ⁻¹' B) = 0 := by
            have hgen :=
              measure_eq_zero_of_restrict_eq_increment_add_shift hX hint hqTp'T hU_meas hW_meas
            apply measure_mono_null ?_ hgen
            intro ω hω
            change BridgeLocal.infIntervalD (DLoc.restrict aT (X ω)) (p : ℝ) (q : ℝ) =
              BridgeLocal.infIntervalD (DLoc.restrict aT (X ω)) (p' : ℝ) (q' : ℝ) at hω
            have hrest_q : BGW.Skorokhod.restrict (show (qT : ℝ) ≤ (aT : ℝ) from hqT_aT)
                (DLoc.restrict aT (X ω)) = DLoc.restrict qT (X ω) :=
              DLoc.restrict_restrict hqT_aT (X ω)
            have hrest_q' : BGW.Skorokhod.restrict (show (q'T : ℝ) ≤ (aT : ℝ) from hq'T_aT)
                (DLoc.restrict aT (X ω)) = DLoc.restrict q'T (X ω) :=
              DLoc.restrict_restrict hq'T_aT (X ω)
            have h1 : BridgeLocal.infIntervalD (DLoc.restrict aT (X ω)) (p : ℝ) (q : ℝ) =
                BridgeLocal.infIntervalD (DLoc.restrict qT (X ω)) (p : ℝ) (q : ℝ) := by
              have h := BridgeLocal.infIntervalD_restrict (T := (aT : ℝ)) (a := (qT : ℝ))
                hqT_aT (DLoc.restrict aT (X ω)) hp0R hpqR.le (le_rfl)
              rw [hrest_q] at h
              exact h.symm
            have h2 : BridgeLocal.infIntervalD (DLoc.restrict aT (X ω)) (p' : ℝ) (q' : ℝ) =
                DLoc.eval p'T (X ω) + W (DLoc.shift p'T (X ω)) := by
              have h := BridgeLocal.infIntervalD_restrict (T := (aT : ℝ)) (a := (q'T : ℝ))
                hq'T_aT (DLoc.restrict aT (X ω)) (le_trans hp0R (lt_trans hpqR hqp'R).le) hp'q'R.le (le_rfl)
              rw [hrest_q'] at h
              rw [← h]
              exact BridgeLocal.infIntervalD_DLoc_restrict (X ω) hp'Tq'T
            have hUval : U (DLoc.restrict qT (X ω)) =
                BridgeLocal.infIntervalD (DLoc.restrict qT (X ω)) (p : ℝ) (q : ℝ) -
                  DLoc.eval qT (X ω) := rfl
            change U (DLoc.restrict qT (X ω)) =
              (DLoc.eval p'T (X ω) - DLoc.eval qT (X ω)) +
                W (DLoc.shift p'T (X ω))
            rw [hUval, ← h1, hω, h2]
            ring
          have hnot := BridgeLocal.ae_notMem_bridge_restrict hX hint hQ hpos ha0T ha1T hB_meas hzero
          filter_upwards [hnot] with f hf hp hpq hqp' hp'q' hq'a
          have hp0R : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
          have hqp'R : (q : ℝ) < (p' : ℝ) := by exact_mod_cast hqp'
          have hp'q'R : (p' : ℝ) < (q' : ℝ) := by exact_mod_cast hp'q'
          have hq'aR : (q' : ℝ) < (a : ℝ) := by exact_mod_cast hq'a
          have hq_le_a : (q : ℝ) ≤ (aT : ℝ) := by
            rw [haTval]
            exact le_of_lt (lt_trans (lt_trans hqp'R hp'q'R) hq'aR)
          have hq'_le_a : (q' : ℝ) ≤ (aT : ℝ) := by
            rw [haTval]
            exact hq'aR.le
          have h1 := BridgeLocal.infIntervalD_restrict (T := 1) (a := (aT : ℝ))
            ha1T.le f hp0R hpqR.le hq_le_a
          have h2 := BridgeLocal.infIntervalD_restrict (T := 1) (a := (aT : ℝ))
            ha1T.le f (le_trans hp0R (lt_trans hpqR hqp'R).le) hp'q'R.le hq'_le_a
          change BridgeLocal.infIntervalD (BGW.Skorokhod.restrict ha1T.le f) (p : ℝ) (q : ℝ) ≠
            BridgeLocal.infIntervalD (BGW.Skorokhod.restrict ha1T.le f) (p' : ℝ) (q' : ℝ) at hf
          rw [h1, h2] at hf
          exact hf
        · exact Filter.Eventually.of_forall fun f hp hpq hqp' hp'q' hq'a =>
            (hcond ⟨hp, hpq, hqp', hp'q', hq'a⟩).elim
      filter_upwards [hmain] with f hf ha0 ha1
      exact hf
    · exact Filter.Eventually.of_forall fun f ha0 ha1 => (ha ⟨ha0, ha1⟩).elim
  filter_upwards [hcount] with f hf p q p' q' hp hpq hqp' hp'q' hq'1
  have hq'0 : (0 : ℚ) < q' := lt_of_le_of_lt hp (lt_trans (lt_trans hpq hqp') hp'q')
  obtain ⟨a, hq'a, ha1⟩ := exists_rat_btwn hq'1
  have ha0 : (0 : ℚ) < a := lt_trans hq'0 hq'a
  exact hf a ha0 ha1 p q p' q' hp hpq hqp' hp'q' hq'a

/-- The left limits of the bridge at its jump times in an interval are different from its infimum over a later
interval. -/
theorem IsBridgeLaw.ae_leftLim_ne_inf_right (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, ∀ p q p' q' : ℚ, 0 ≤ p → p < q → q < p' → p' < q' → q' < 1 →
      ∀ s : I, (p : ℝ) < s → (s : ℝ) < q → Function.leftLim f s < f s →
        Function.leftLim f s ≠ BridgeLocal.infIntervalD f p' q' := by
  have hpos : 0 < transitionDensity X P 1 0 := transitionDensity_one_pos hT hX hint 0
  have hcount : ∀ᵐ f : D 1 ℝ ∂Q, ∀ a : ℚ,
      ∀ (_ha0 : (0 : ℚ) < a) (_ha1 : a < 1),
      ∀ p q p' q' : ℚ, 0 ≤ p → p < q → q < p' → p' < q' → q' < a →
        ∀ s : I, (p : ℝ) < s → (s : ℝ) < q → Function.leftLim f s < f s →
          Function.leftLim f s ≠ BridgeLocal.infIntervalD f p' q' := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases ha : (0 : ℚ) < a ∧ a < 1
    · let aT : ℝ≥0 := Real.toNNReal (a : ℝ)
      have ha0R : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha.1
      have ha1R : (a : ℝ) < 1 := by exact_mod_cast ha.2
      have haTval : (aT : ℝ) = (a : ℝ) := Real.coe_toNNReal _ ha0R.le
      have ha0T : 0 < aT := Real.toNNReal_pos.mpr ha0R
      have ha1T : (aT : ℝ) < 1 := by rw [haTval]; exact ha1R
      have hmain : ∀ᵐ f : D 1 ℝ ∂Q, ∀ p q p' q' : ℚ,
          0 ≤ p → p < q → q < p' → p' < q' → q' < a →
            ∀ s : I, (p : ℝ) < s → (s : ℝ) < q → Function.leftLim f s < f s →
              Function.leftLim f s ≠ BridgeLocal.infIntervalD f p' q' := by
        refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q =>
          ae_all_iff.mpr fun p' => ae_all_iff.mpr fun q' => ?_
        by_cases hcond : 0 ≤ p ∧ p < q ∧ q < p' ∧ p' < q' ∧ q' < a
        · have hp0R : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hcond.1
          have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hcond.2.1
          have hqp'R : (q : ℝ) < (p' : ℝ) := by exact_mod_cast hcond.2.2.1
          have hp'q'R : (p' : ℝ) < (q' : ℝ) := by exact_mod_cast hcond.2.2.2.1
          have hq'aR : (q' : ℝ) < (a : ℝ) := by exact_mod_cast hcond.2.2.2.2
          have hq0R : (0 : ℝ) ≤ (q : ℝ) := le_trans hp0R hpqR.le
          let qT : ℝ≥0 := ⟨(q : ℝ), hq0R⟩
          let p'T : ℝ≥0 := ⟨(p' : ℝ), le_of_lt (lt_of_le_of_lt hq0R hqp'R)⟩
          let q'T : ℝ≥0 := ⟨(q' : ℝ), le_of_lt (lt_of_le_of_lt hq0R (lt_trans hqp'R hp'q'R))⟩
          have hp'Tq'T : p'T ≤ q'T := by
            change (p' : ℝ) ≤ (q' : ℝ)
            exact hp'q'R.le
          have hq'T_aT : q'T ≤ aT := by
            apply NNReal.coe_le_coe.mp
            change (q' : ℝ) ≤ (aT : ℝ)
            rw [haTval]
            exact hq'aR.le
          have hqT_aT : qT ≤ aT :=
            le_trans (le_trans (by change (q : ℝ) ≤ (p' : ℝ); exact hqp'R.le) hp'Tq'T) hq'T_aT
          have hqTp'T : qT < p'T := by
            change (q : ℝ) < (p' : ℝ)
            exact hqp'R
          let Bn : ℕ → Set (D (aT : ℝ) ℝ) := fun n =>
            {g | Function.leftLim
                (fun t => DLoc.eval t
                  (BGW.Skorokhod.extendToDLoc qT
                    (DLoc.restrict qT (BGW.Skorokhod.extendToDLoc aT g))))
                (BridgeLocal.coverTime qT n
                  (DLoc.restrict qT (BGW.Skorokhod.extendToDLoc aT g))) =
              BridgeLocal.infIntervalD g (p' : ℝ) (q' : ℝ)}
          have hBn_meas (n : ℕ) : MeasurableSet (Bn n) := by
            have hH : Measurable (fun g : D (aT : ℝ) ℝ =>
                DLoc.restrict qT (BGW.Skorokhod.extendToDLoc aT g)) :=
              (DLoc.measurable_restrict qT).comp (BGW.Skorokhod.measurable_extendToDLoc aT)
            have hleft : Measurable (fun g : D (aT : ℝ) ℝ =>
                Function.leftLim
                  (fun t => DLoc.eval t
                    (BGW.Skorokhod.extendToDLoc qT
                      (DLoc.restrict qT (BGW.Skorokhod.extendToDLoc aT g))))
                  (BridgeLocal.coverTime qT n
                    (DLoc.restrict qT (BGW.Skorokhod.extendToDLoc aT g)))) :=
              (BridgeLocal.measurable_coverTime_leftLim qT n).comp hH
            exact measurableSet_eq_fun hleft
              (BridgeLocal.measurable_infIntervalD (p' : ℝ) (q' : ℝ))
          let B : Set (D (aT : ℝ) ℝ) := ⋃ n, Bn n
          have hB_meas : MeasurableSet B := MeasurableSet.iUnion hBn_meas
          let topQ : Set.Icc (0 : ℝ) (qT : ℝ) := ⟨(qT : ℝ), qT.2, le_rfl⟩
          let W : DLoc → ℝ := fun y =>
            BridgeLocal.infPrefixD (DLoc.restrict (q'T - p'T) y)
              ((q'T - p'T : ℝ≥0) : ℝ)
          have hW_meas : Measurable W :=
            (BridgeLocal.measurable_infPrefixD (T := ((q'T - p'T : ℝ≥0) : ℝ))
              ((q'T - p'T : ℝ≥0) : ℝ)).comp (DLoc.measurable_restrict (q'T - p'T))
          have hzero : P ((fun ω => DLoc.restrict aT (X ω)) ⁻¹' B) = 0 := by
            have hset : (fun ω => DLoc.restrict aT (X ω)) ⁻¹' B =
                ⋃ n, {ω | DLoc.restrict aT (X ω) ∈ Bn n} := by
              ext ω
              simp [B]
            rw [hset]
            refine measure_iUnion_null fun n => ?_
            let U : D (qT : ℝ) ℝ → ℝ := fun g =>
              Function.leftLim
                (fun t => DLoc.eval t (BGW.Skorokhod.extendToDLoc qT g))
                (BridgeLocal.coverTime qT n g) - g topQ
            have hU_meas : Measurable U :=
              (BridgeLocal.measurable_coverTime_leftLim qT n).sub (measurable_eval topQ)
            have hgen :=
              measure_eq_zero_of_restrict_eq_increment_add_shift hX hint hqTp'T hU_meas hW_meas
            apply measure_mono_null ?_ hgen
            intro ω hω
            rw [Set.mem_ofPred_eq] at hω
            dsimp only [Bn] at hω
            rw [Set.mem_ofPred_eq] at hω
            have hH : DLoc.restrict qT
                (BGW.Skorokhod.extendToDLoc aT (DLoc.restrict aT (X ω))) =
                DLoc.restrict qT (X ω) :=
              DLoc.restrict_extendToDLoc_restrict hqT_aT (X ω)
            rw [hH] at hω
            have hUval : U (DLoc.restrict qT (X ω)) =
                Function.leftLim
                  (fun t => DLoc.eval t (BGW.Skorokhod.extendToDLoc qT
                    (DLoc.restrict qT (X ω))))
                  (BridgeLocal.coverTime qT n (DLoc.restrict qT (X ω))) -
                DLoc.eval qT (X ω) := rfl
            have hinf_eq : BridgeLocal.infIntervalD (DLoc.restrict aT (X ω)) (p' : ℝ) (q' : ℝ) =
                DLoc.eval p'T (X ω) + W (DLoc.shift p'T (X ω)) := by
              have hrest_eq := DLoc.restrict_restrict hq'T_aT (X ω)
              have h := BridgeLocal.infIntervalD_restrict (T := (aT : ℝ)) (a := (q'T : ℝ))
                hq'T_aT (DLoc.restrict aT (X ω))
                (le_trans hp0R (lt_trans hpqR hqp'R).le) hp'q'R.le (le_rfl)
              have h1 : BridgeLocal.infIntervalD (DLoc.restrict q'T (X ω)) (p' : ℝ) (q' : ℝ) =
                  BridgeLocal.infIntervalD (DLoc.restrict aT (X ω)) (p' : ℝ) (q' : ℝ) := by
                calc
                  BridgeLocal.infIntervalD (DLoc.restrict q'T (X ω)) (p' : ℝ) (q' : ℝ)
                      = BridgeLocal.infIntervalD
                          (BGW.Skorokhod.restrict hq'T_aT (DLoc.restrict aT (X ω)))
                          (p' : ℝ) (q' : ℝ) :=
                        congrArg (fun g => BridgeLocal.infIntervalD g (p' : ℝ) (q' : ℝ))
                          hrest_eq.symm
                  _ = BridgeLocal.infIntervalD (DLoc.restrict aT (X ω)) (p' : ℝ) (q' : ℝ) := h
              rw [← h1]
              exact BridgeLocal.infIntervalD_DLoc_restrict (X ω) hp'Tq'T
            change U (DLoc.restrict qT (X ω)) =
              (DLoc.eval p'T (X ω) - DLoc.eval qT (X ω)) +
                W (DLoc.shift p'T (X ω))
            rw [hUval, hω, hinf_eq]
            ring
          have hnot := BridgeLocal.ae_notMem_bridge_restrict hX hint hQ hpos ha0T ha1T hB_meas hzero
          filter_upwards [hnot] with f hf hp hpq hqp' hp'q' hq'a s hps hsq hjump
          intro heq
          have hp0R : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
          have hqp'R : (q : ℝ) < (p' : ℝ) := by exact_mod_cast hqp'
          have hp'q'R : (p' : ℝ) < (q' : ℝ) := by exact_mod_cast hp'q'
          have hq'aR : (q' : ℝ) < (a : ℝ) := by exact_mod_cast hq'a
          have hs0 : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt hp0R hps
          have hs_q : (s : ℝ) < (q : ℝ) := hsq
          have hs_a : (s : ℝ) < (aT : ℝ) := by
            rw [haTval]
            exact lt_trans hs_q (lt_trans hqp'R (lt_trans hp'q'R hq'aR))
          have hq_le_a : (q : ℝ) ≤ (aT : ℝ) := by
            rw [haTval]
            exact le_of_lt (lt_trans hqp'R (lt_trans hp'q'R hq'aR))
          have hq'_le_a : (q' : ℝ) ≤ (aT : ℝ) := by
            rw [haTval]
            exact hq'aR.le
          let g : D (aT : ℝ) ℝ := BGW.Skorokhod.restrict ha1T.le f
          have hfB : g ∉ B := hf
          let gq : D (qT : ℝ) ℝ := BGW.Skorokhod.restrict hqT_aT g
          let sQ : Set.Icc (0 : ℝ) (qT : ℝ) := ⟨(s : ℝ), s.2.1, hsq.le⟩
          let sA : Set.Icc (0 : ℝ) (aT : ℝ) := ⟨(s : ℝ), s.2.1, hs_a.le⟩
          have hsQ_pos : 0 < (sQ : ℝ) := hs0
          have hsA_pos : 0 < (sA : ℝ) := hs0
          have hval_gq : gq sQ = f s := by
            have h1 : gq sQ = g sA := rfl
            have h2 : g sA = f s := rfl
            exact h1.trans h2
          have hlim_gq : Function.leftLim gq sQ = Function.leftLim f s := by
            have h1 := BridgeLocal.leftLim_restrict_compact hqT_aT g (t := sQ) hsQ_pos
            have h1feq : (⟨(sQ : ℝ), sQ.2.1, by linarith [sQ.2.2]⟩ :
                Set.Icc (0 : ℝ) (aT : ℝ)) = sA := Subtype.ext rfl
            have h1' : Function.leftLim gq sQ = Function.leftLim g sA :=
              h1.trans (congrArg (Function.leftLim g) h1feq)
            have h2 := BridgeLocal.leftLim_restrict_compact ha1T.le f (t := sA) hsA_pos
            have h2feq : (⟨(sA : ℝ), sA.2.1, by linarith [sA.2.2]⟩ :
                Set.Icc (0 : ℝ) 1) = s := Subtype.ext rfl
            have h2' : Function.leftLim g sA = Function.leftLim f s :=
              h2.trans (congrArg (Function.leftLim f) h2feq)
            exact h1'.trans h2'
          have hne : gq sQ ≠ Function.leftLim gq sQ := by
            rw [hval_gq, hlim_gq]
            exact ne_of_gt hjump
          obtain ⟨n, hn⟩ :=
            BridgeLocal.exists_coverTime_eq (T := qT) (g := gq) (u := sQ) hsQ_pos hne
          have hH_gq : DLoc.restrict qT (BGW.Skorokhod.extendToDLoc aT g) = gq :=
            DLoc.restrict_extendToDLoc_eq_restrict hqT_aT g
          have hmem : g ∈ Bn n := by
            dsimp only [Bn]
            rw [Set.mem_ofPred_eq]
            rw [hH_gq]
            have hleft_ext : Function.leftLim
                (fun t => DLoc.eval t (BGW.Skorokhod.extendToDLoc qT gq))
                (BridgeLocal.coverTime qT n gq) = Function.leftLim gq sQ := by
              rw [hn]
              exact BridgeLocal.extendToDLoc_leftLim_Icc gq sQ hsQ_pos
            have hinf_rest : BridgeLocal.infIntervalD g (p' : ℝ) (q' : ℝ) =
                BridgeLocal.infIntervalD f (p' : ℝ) (q' : ℝ) :=
              BridgeLocal.infIntervalD_restrict (T := 1) (a := (aT : ℝ)) ha1T.le f
                (le_trans hp0R (lt_trans hpqR hqp'R).le) hp'q'R.le hq'_le_a
            rw [hleft_ext, hlim_gq, heq, ← hinf_rest]
          exact hfB (Set.mem_iUnion.mpr ⟨n, hmem⟩)
        · exact Filter.Eventually.of_forall fun f hp hpq hqp' hp'q' hq'a s hps hsq hjump =>
            (hcond ⟨hp, hpq, hqp', hp'q', hq'a⟩).elim
      filter_upwards [hmain] with f hf ha0 ha1
      exact hf
    · exact Filter.Eventually.of_forall fun f ha0 ha1 => (ha ⟨ha0, ha1⟩).elim
  filter_upwards [hcount] with f hf p q p' q' hp hpq hqp' hp'q' hq'1
  have hq'0 : (0 : ℚ) < q' := lt_of_le_of_lt hp (lt_trans (lt_trans hpq hqp') hp'q')
  obtain ⟨a, hq'a, ha1⟩ := exists_rat_btwn hq'1
  have ha0 : (0 : ℚ) < a := lt_trans hq'0 hq'a
  exact hf a ha0 ha1 p q p' q' hp hpq hqp' hp'q' hq'a

/-- The left limits of the bridge at its jump times in an interval are different from its infimum over an earlier
interval. -/
theorem IsBridgeLaw.ae_leftLim_ne_inf_left (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, ∀ p q p' q' : ℚ, 0 ≤ p → p < q → q < p' → p' < q' → q' < 1 →
      ∀ s : I, (p' : ℝ) < s → (s : ℝ) < q' → Function.leftLim f s < f s →
        Function.leftLim f s ≠ BridgeLocal.infIntervalD f p q := by
  have hpos : 0 < transitionDensity X P 1 0 := transitionDensity_one_pos hT hX hint 0
  have hcount : ∀ᵐ f : D 1 ℝ ∂Q, ∀ a : ℚ,
      ∀ (_ha0 : (0 : ℚ) < a) (_ha1 : a < 1),
      ∀ p q p' q' : ℚ, 0 ≤ p → p < q → q < p' → p' < q' → q' < a →
        ∀ s : I, (p' : ℝ) < s → (s : ℝ) < q' → Function.leftLim f s < f s →
          Function.leftLim f s ≠ BridgeLocal.infIntervalD f p q := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases ha : (0 : ℚ) < a ∧ a < 1
    · let aT : ℝ≥0 := Real.toNNReal (a : ℝ)
      have ha0R : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha.1
      have ha1R : (a : ℝ) < 1 := by exact_mod_cast ha.2
      have haTval : (aT : ℝ) = (a : ℝ) := Real.coe_toNNReal _ ha0R.le
      have ha0T : 0 < aT := Real.toNNReal_pos.mpr ha0R
      have ha1T : (aT : ℝ) < 1 := by rw [haTval]; exact ha1R
      have hmain : ∀ᵐ f : D 1 ℝ ∂Q, ∀ p q p' q' : ℚ,
          0 ≤ p → p < q → q < p' → p' < q' → q' < a →
            ∀ s : I, (p' : ℝ) < s → (s : ℝ) < q' → Function.leftLim f s < f s →
              Function.leftLim f s ≠ BridgeLocal.infIntervalD f p q := by
        refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q =>
          ae_all_iff.mpr fun p' => ae_all_iff.mpr fun q' => ?_
        by_cases hcond : 0 ≤ p ∧ p < q ∧ q < p' ∧ p' < q' ∧ q' < a
        · have hp0R : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hcond.1
          have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hcond.2.1
          have hqp'R : (q : ℝ) < (p' : ℝ) := by exact_mod_cast hcond.2.2.1
          have hp'q'R : (p' : ℝ) < (q' : ℝ) := by exact_mod_cast hcond.2.2.2.1
          have hq'aR : (q' : ℝ) < (a : ℝ) := by exact_mod_cast hcond.2.2.2.2
          have hq0R : (0 : ℝ) ≤ (q : ℝ) := le_trans hp0R hpqR.le
          have hp'0R : (0 : ℝ) ≤ (p' : ℝ) := le_trans hp0R (lt_trans hpqR hqp'R).le
          have hq'0R : (0 : ℝ) ≤ (q' : ℝ) := le_trans hp'0R hp'q'R.le
          let qT : ℝ≥0 := ⟨(q : ℝ), hq0R⟩
          let p'T : ℝ≥0 := ⟨(p' : ℝ), hp'0R⟩
          let q'T : ℝ≥0 := ⟨(q' : ℝ), hq'0R⟩
          have hqTp'T : qT < p'T := by
            change (q : ℝ) < (p' : ℝ)
            exact hqp'R
          have hp'Tq'T : p'T < q'T := by
            change (p' : ℝ) < (q' : ℝ)
            exact hp'q'R
          have hq'T_aT : q'T ≤ aT := by
            apply NNReal.coe_le_coe.mp
            change (q' : ℝ) ≤ (aT : ℝ)
            rw [haTval]
            exact hq'aR.le
          have hp'T_aT : p'T ≤ aT := le_trans (le_of_lt hp'Tq'T) hq'T_aT
          have hqT_aT : qT ≤ aT := le_trans (le_of_lt hqTp'T) hp'T_aT
          let rT : ℝ≥0 := q'T - p'T
          have hrT_val : (rT : ℝ) = (q' : ℝ) - (p' : ℝ) := NNReal.coe_sub hp'Tq'T.le
          let YrFn : D (aT : ℝ) ℝ → D (rT : ℝ) ℝ := fun g =>
            DLoc.restrict rT (DLoc.shift p'T (BGW.Skorokhod.extendToDLoc aT g))
          have hYrFn_meas : Measurable YrFn :=
            (DLoc.measurable_restrict rT).comp
              ((BridgeLocal.measurable_DLoc_shift_const p'T).comp
                (BGW.Skorokhod.measurable_extendToDLoc aT))
          let L : ℕ → D (aT : ℝ) ℝ → ℝ := fun n g =>
            Function.leftLim
              (fun t => DLoc.eval t (BGW.Skorokhod.extendToDLoc rT (YrFn g)))
              (BridgeLocal.coverTime rT n (YrFn g))
          have hL_meas (n : ℕ) : Measurable (L n) :=
            (BridgeLocal.measurable_coverTime_leftLim rT n).comp hYrFn_meas
          let EvalP : D (aT : ℝ) ℝ → ℝ := fun g =>
            DLoc.eval p'T (BGW.Skorokhod.extendToDLoc aT g)
          have hEvalP_meas : Measurable EvalP :=
            (DLoc.measurable_eval p'T).comp (BGW.Skorokhod.measurable_extendToDLoc aT)
          let En : ℕ → Set (D (aT : ℝ) ℝ) := fun n =>
            {g | EvalP g + L n g = BridgeLocal.infIntervalD g (p : ℝ) (q : ℝ)}
          have hEn_meas (n : ℕ) : MeasurableSet (En n) :=
            measurableSet_eq_fun (hEvalP_meas.add (hL_meas n))
              (BridgeLocal.measurable_infIntervalD (p : ℝ) (q : ℝ))
          let E : Set (D (aT : ℝ) ℝ) := ⋃ n, En n
          have hE_meas : MeasurableSet E := MeasurableSet.iUnion hEn_meas
          let topQ : Set.Icc (0 : ℝ) (qT : ℝ) := ⟨(qT : ℝ), qT.2, le_rfl⟩
          let U : D (qT : ℝ) ℝ → ℝ := fun h =>
            BridgeLocal.infIntervalD h (p : ℝ) (q : ℝ) - h topQ
          have hU_meas : Measurable U := by
            have h1 : Measurable (fun h : D (qT : ℝ) ℝ =>
                BridgeLocal.infIntervalD h (p : ℝ) (q : ℝ)) :=
              BridgeLocal.measurable_infIntervalD (T := (qT : ℝ)) (p : ℝ) (q : ℝ)
            have h2 : Measurable (fun h : D (qT : ℝ) ℝ => h topQ) :=
              measurable_eval topQ
            exact h1.sub h2
          let Wn : ℕ → DLoc → ℝ := fun n y =>
            Function.leftLim
              (fun t => DLoc.eval t
                (BGW.Skorokhod.extendToDLoc rT (DLoc.restrict rT y)))
              (BridgeLocal.coverTime rT n (DLoc.restrict rT y))
          have hWn_meas (n : ℕ) : Measurable (Wn n) :=
            (BridgeLocal.measurable_coverTime_leftLim rT n).comp
              (DLoc.measurable_restrict rT)
          have hzero : P ((fun ω => DLoc.restrict aT (X ω)) ⁻¹' E) = 0 := by
            have hset : (fun ω => DLoc.restrict aT (X ω)) ⁻¹' E =
                ⋃ n, {ω | DLoc.restrict aT (X ω) ∈ En n} := by
              ext ω
              simp [E]
            rw [hset]
            refine measure_iUnion_null fun n => ?_
            have hgen :=
              measure_eq_zero_of_restrict_eq_increment_add_shift hX hint hqTp'T hU_meas (hWn_meas n)
            apply measure_mono_null ?_ hgen
            intro ω hω
            rw [Set.mem_ofPred_eq] at hω
            dsimp only [En] at hω
            rw [Set.mem_ofPred_eq] at hω
            change EvalP (DLoc.restrict aT (X ω)) + L n (DLoc.restrict aT (X ω)) =
              BridgeLocal.infIntervalD (DLoc.restrict aT (X ω)) (p : ℝ) (q : ℝ) at hω
            have hEvalP_eq : EvalP (DLoc.restrict aT (X ω)) = DLoc.eval p'T (X ω) := by
              have h := BridgeLocal.extendToDLoc_eval (T := aT)
                (g := DLoc.restrict aT (X ω)) (t := p'T) hp'T_aT
              change DLoc.eval p'T (BGW.Skorokhod.extendToDLoc aT
                  (DLoc.restrict aT (X ω))) = DLoc.eval p'T (X ω)
              rw [h]
              rfl
            have hYr_eq : DLoc.restrict rT
                (DLoc.shift p'T (BGW.Skorokhod.extendToDLoc aT (DLoc.restrict aT (X ω)))) =
                DLoc.restrict rT (DLoc.shift p'T (X ω)) := by
              apply BGW.Skorokhod.ext
              intro u
              let uNN : ℝ≥0 := ⟨(u : ℝ), u.2.1⟩
              have huNN_le : uNN ≤ rT := by
                apply NNReal.coe_le_coe.mp
                change (u : ℝ) ≤ (rT : ℝ)
                exact u.2.2
              have hsum_le : p'T + uNN ≤ aT := by
                calc p'T + uNN ≤ p'T + rT := by
                      simpa [add_comm] using add_le_add_left huNN_le p'T
                  _ = q'T := add_tsub_cancel_of_le hp'Tq'T.le
                  _ ≤ aT := hq'T_aT
              have h1 : DLoc.eval (p'T + uNN)
                  (BGW.Skorokhod.extendToDLoc aT (DLoc.restrict aT (X ω))) =
                  DLoc.eval (p'T + uNN) (X ω) := by
                have h := BridgeLocal.extendToDLoc_eval (T := aT)
                  (g := DLoc.restrict aT (X ω)) (t := p'T + uNN) hsum_le
                change DLoc.eval (p'T + uNN)
                    (BGW.Skorokhod.extendToDLoc aT (DLoc.restrict aT (X ω))) =
                  (X ω).1 (p'T + uNN)
                rw [h]
                rfl
              have h0 : DLoc.eval p'T
                  (BGW.Skorokhod.extendToDLoc aT (DLoc.restrict aT (X ω))) =
                  DLoc.eval p'T (X ω) := hEvalP_eq
              change DLoc.eval (p'T + uNN)
                  (BGW.Skorokhod.extendToDLoc aT (DLoc.restrict aT (X ω))) -
                  DLoc.eval p'T
                    (BGW.Skorokhod.extendToDLoc aT (DLoc.restrict aT (X ω))) =
                DLoc.eval (p'T + uNN) (X ω) - DLoc.eval p'T (X ω)
              rw [h1, h0]
            have hL_eq : L n (DLoc.restrict aT (X ω)) = Wn n (DLoc.shift p'T (X ω)) := by
              change Function.leftLim
                  (fun t => DLoc.eval t (BGW.Skorokhod.extendToDLoc rT
                    (DLoc.restrict rT (DLoc.shift p'T
                      (BGW.Skorokhod.extendToDLoc aT (DLoc.restrict aT (X ω)))))))
                  (BridgeLocal.coverTime rT n
                    (DLoc.restrict rT (DLoc.shift p'T
                      (BGW.Skorokhod.extendToDLoc aT (DLoc.restrict aT (X ω)))))) =
                Function.leftLim
                  (fun t => DLoc.eval t (BGW.Skorokhod.extendToDLoc rT
                    (DLoc.restrict rT (DLoc.shift p'T (X ω)))))
                  (BridgeLocal.coverTime rT n (DLoc.restrict rT (DLoc.shift p'T (X ω))))
              rw [hYr_eq]
            have hrest_q : BGW.Skorokhod.restrict hqT_aT (DLoc.restrict aT (X ω)) =
                DLoc.restrict qT (X ω) :=
              DLoc.restrict_restrict hqT_aT (X ω)
            have hinf_q : BridgeLocal.infIntervalD (DLoc.restrict aT (X ω)) (p : ℝ) (q : ℝ) =
                BridgeLocal.infIntervalD (DLoc.restrict qT (X ω)) (p : ℝ) (q : ℝ) := by
              have h := BridgeLocal.infIntervalD_restrict (T := (aT : ℝ)) (a := (qT : ℝ))
                hqT_aT (DLoc.restrict aT (X ω)) hp0R hpqR.le (le_rfl)
              calc
                BridgeLocal.infIntervalD (DLoc.restrict aT (X ω)) (p : ℝ) (q : ℝ)
                    = BridgeLocal.infIntervalD
                        (BGW.Skorokhod.restrict hqT_aT (DLoc.restrict aT (X ω)))
                        (p : ℝ) (q : ℝ) := h.symm
                _ = BridgeLocal.infIntervalD (DLoc.restrict qT (X ω)) (p : ℝ) (q : ℝ) :=
                      congrArg (fun z => BridgeLocal.infIntervalD z (p : ℝ) (q : ℝ)) hrest_q
            have hUval : U (DLoc.restrict qT (X ω)) =
                BridgeLocal.infIntervalD (DLoc.restrict qT (X ω)) (p : ℝ) (q : ℝ) -
                  DLoc.eval qT (X ω) := rfl
            change U (DLoc.restrict qT (X ω)) =
              (DLoc.eval p'T (X ω) - DLoc.eval qT (X ω)) +
                Wn n (DLoc.shift p'T (X ω))
            rw [hUval, ← hinf_q, ← hEvalP_eq, ← hL_eq, ← hω]
            ring
          have hnot := BridgeLocal.ae_notMem_bridge_restrict hX hint hQ hpos ha0T ha1T hE_meas hzero
          filter_upwards [hnot] with f hf hp hpq hqp' hp'q' hq'a s hps hsq hjump
          intro heq
          have hp0R : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
          have hqp'R : (q : ℝ) < (p' : ℝ) := by exact_mod_cast hqp'
          have hp'q'R : (p' : ℝ) < (q' : ℝ) := by exact_mod_cast hp'q'
          have hq'aR : (q' : ℝ) < (a : ℝ) := by exact_mod_cast hq'a
          have hp'0R : (0 : ℝ) ≤ (p' : ℝ) := le_trans hp0R (lt_trans hpqR hqp'R).le
          have hs0 : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt hp'0R hps
          have hs_q' : (s : ℝ) < (q' : ℝ) := hsq
          have hs_a : (s : ℝ) < (aT : ℝ) := by
            rw [haTval]
            exact lt_trans hs_q' hq'aR
          have hq_le_a : (q : ℝ) ≤ (aT : ℝ) := by
            rw [haTval]
            exact le_of_lt (lt_trans (lt_trans hqp'R hp'q'R) hq'aR)
          have hq'_le_a : (q' : ℝ) ≤ (aT : ℝ) := by
            rw [haTval]
            exact hq'aR.le
          let g : D (aT : ℝ) ℝ := BGW.Skorokhod.restrict ha1T.le f
          have hfE : g ∉ E := hf
          let F : DLoc := BGW.Skorokhod.extendToDLoc aT g
          let pA : Set.Icc (0 : ℝ) (aT : ℝ) :=
            ⟨(p' : ℝ), hp'0R, le_trans hp'q'R.le hq'_le_a⟩
          let pI : I :=
            ⟨(p' : ℝ), hp'0R, le_of_lt (lt_trans hp'q'R (lt_trans hq'aR ha1R))⟩
          have hFp' : DLoc.eval p'T F = f pI := by
            have h := BridgeLocal.extendToDLoc_eval_Icc g pA
            have hnn : (⟨(pA : ℝ), pA.2.1⟩ : ℝ≥0) = p'T := Subtype.ext rfl
            rw [hnn] at h
            change DLoc.eval p'T (BGW.Skorokhod.extendToDLoc aT g) = f pI
            rw [h]
            rfl
          let sNN : ℝ≥0 := ⟨(s : ℝ), s.2.1⟩
          let sA : Set.Icc (0 : ℝ) (aT : ℝ) := ⟨(s : ℝ), s.2.1, hs_a.le⟩
          have hFs : DLoc.eval sNN F = f s := by
            have h := BridgeLocal.extendToDLoc_eval_Icc g sA
            have hnn : (⟨(sA : ℝ), sA.2.1⟩ : ℝ≥0) = sNN := Subtype.ext rfl
            rw [hnn] at h
            change DLoc.eval sNN (BGW.Skorokhod.extendToDLoc aT g) = f s
            rw [h]
            rfl
          have hFlim : Function.leftLim (fun u => DLoc.eval u F) sNN = Function.leftLim f s := by
            have h1 := BridgeLocal.extendToDLoc_leftLim_Icc g sA hs0
            have hnn : (⟨(sA : ℝ), sA.2.1⟩ : ℝ≥0) = sNN := Subtype.ext rfl
            rw [hnn] at h1
            have h2 := BridgeLocal.leftLim_restrict_compact ha1T.le f (t := sA) hs0
            have hfeq : (⟨(sA : ℝ), sA.2.1, by linarith [sA.2.2]⟩ : Set.Icc (0 : ℝ) 1) = s :=
              Subtype.ext rfl
            have h2' : Function.leftLim g sA = Function.leftLim f s :=
              h2.trans (congrArg (Function.leftLim f) hfeq)
            exact h1.trans h2'
          have hp'TsNN : p'T < sNN := by
            apply NNReal.coe_lt_coe.mp
            exact hps
          have hsNN_le_q'T : sNN ≤ q'T := by
            apply NNReal.coe_le_coe.mp
            exact hsq.le
          let s'NN : ℝ≥0 := sNN - p'T
          have hs'NN_val : (s'NN : ℝ) = (s : ℝ) - (p' : ℝ) := by
            change ((sNN - p'T : ℝ≥0) : ℝ) = (s : ℝ) - (p' : ℝ)
            rw [NNReal.coe_sub hp'TsNN.le]
            rfl
          have hs'NN_pos : 0 < s'NN := tsub_pos_of_lt hp'TsNN
          have hs'NN_le_rT : s'NN ≤ rT := by
            apply NNReal.coe_le_coe.mp
            rw [hs'NN_val, hrT_val]
            linarith [hsq]
          let s' : Set.Icc (0 : ℝ) (rT : ℝ) :=
            ⟨(s'NN : ℝ), s'NN.2, NNReal.coe_le_coe.mp hs'NN_le_rT⟩
          let Yr : D (rT : ℝ) ℝ := DLoc.restrict rT (DLoc.shift p'T F)
          have hYr_val : Yr s' = f s - f pI := by
            change DLoc.eval (p'T + s'NN) F - DLoc.eval p'T F = f s - f pI
            have hsum : p'T + s'NN = sNN := by
              change p'T + (sNN - p'T) = sNN
              exact add_tsub_cancel_of_le hp'TsNN.le
            rw [hsum, hFs, hFp']
          have hYr_lim : Function.leftLim Yr s' = Function.leftLim f s - f pI := by
            have h1 := BridgeLocal.leftLim_DLoc_restrict rT (DLoc.shift p'T F) s'
            change Function.leftLim Yr s' =
              Function.leftLim (fun u => DLoc.eval u (DLoc.shift p'T F)) s'NN at h1
            rw [h1]
            have h2 := BridgeLocal.leftLim_DLoc_shift F hp'TsNN
            change Function.leftLim (fun u => DLoc.eval u (DLoc.shift p'T F)) (sNN - p'T) =
              Function.leftLim f s - f pI
            rw [h2, hFlim, hFp']
          have hs'_pos : 0 < (s' : ℝ) := hs'NN_pos
          have hYr_ne : Yr s' ≠ Function.leftLim Yr s' := by
            rw [hYr_val, hYr_lim]
            exact ne_of_gt (by linarith [hjump])
          obtain ⟨n, hn⟩ :=
            BridgeLocal.exists_coverTime_eq (T := rT) (g := Yr) (u := s') hs'_pos hYr_ne
          have hmem : g ∈ En n := by
            dsimp only [En]
            rw [Set.mem_ofPred_eq]
            have hL_eq : L n g = Function.leftLim Yr s' := by
              change Function.leftLim
                  (fun t => DLoc.eval t (BGW.Skorokhod.extendToDLoc rT Yr))
                  (BridgeLocal.coverTime rT n Yr) =
                Function.leftLim Yr s'
              rw [hn]
              exact BridgeLocal.extendToDLoc_leftLim_Icc Yr s' hs'_pos
            have hinf_rest : BridgeLocal.infIntervalD g (p : ℝ) (q : ℝ) =
                BridgeLocal.infIntervalD f (p : ℝ) (q : ℝ) :=
              BridgeLocal.infIntervalD_restrict (T := 1) (a := (aT : ℝ)) ha1T.le f
                hp0R hpqR.le hq_le_a
            have hEvalP_g : EvalP g = f pI := hFp'
            rw [hEvalP_g, hL_eq, hYr_lim, hinf_rest, heq]
            ring
          exact hfE (Set.mem_iUnion.mpr ⟨n, hmem⟩)
        · exact Filter.Eventually.of_forall fun f hp hpq hqp' hp'q' hq'a s hps hsq hjump =>
            (hcond ⟨hp, hpq, hqp', hp'q', hq'a⟩).elim
      filter_upwards [hmain] with f hf ha0 ha1
      exact hf
    · exact Filter.Eventually.of_forall fun f ha0 ha1 => (ha ⟨ha0, ha1⟩).elim
  filter_upwards [hcount] with f hf p q p' q' hp hpq hqp' hp'q' hq'1
  have hq'0 : (0 : ℚ) < q' := lt_of_le_of_lt hp (lt_trans (lt_trans hpq hqp') hp'q')
  obtain ⟨a, hq'a, ha1⟩ := exists_rat_btwn hq'1
  have ha0 : (0 : ℚ) < a := lt_trans hq'0 hq'a
  exact hf a ha0 ha1 p q p' q' hp hpq hqp' hp'q' hq'a

end LevyMaps
