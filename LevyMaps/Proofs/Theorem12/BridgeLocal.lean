module

public import LevyMaps.Proofs.Levy.BridgeMinimum
public import LevyMaps.Proofs.Levy.NoNegJump

/-!
# The paths of the bridge around its jumps

Just before a jump time `t` the bridge takes values below its left limit at `t`, and just after values below its
value at `t`.
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod
open Filter Topology Set
open scoped NNReal ENNReal unitInterval

namespace BridgeLocal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}


/-- The infimum of a path on `[0, p]`. -/
noncomputable def infPrefixD {T : ℝ} (f : D T ℝ) (p : ℝ) : ℝ :=
  ⨅ u : {u : Set.Icc (0 : ℝ) T // (u : ℝ) ≤ p}, f u

/-- The infimum of a path on `[q, r]`. -/
noncomputable def infIntervalD {T : ℝ} (f : D T ℝ) (q r : ℝ) : ℝ :=
  ⨅ u : {u : Set.Icc (0 : ℝ) T // q ≤ (u : ℝ) ∧ (u : ℝ) ≤ r}, f u


lemma bddBelow_range_subtype {T : ℝ} (f : D T ℝ) {J : Set (Set.Icc (0 : ℝ) T)} :
    BddBelow (Set.range fun s : J => f s) :=
  (isBounded_range f).bddBelow.mono (by
    rintro _ ⟨s, rfl⟩
    exact ⟨(s : Set.Icc (0 : ℝ) T), rfl⟩)

lemma bddAbove_range_subtype {T : ℝ} (f : D T ℝ) {J : Set (Set.Icc (0 : ℝ) T)} :
    BddAbove (Set.range fun s : J => f s) :=
  (isBounded_range f).bddAbove.mono (by
    rintro _ ⟨s, rfl⟩
    exact ⟨(s : Set.Icc (0 : ℝ) T), rfl⟩)

/-- The infimum of a path on `[0, p]`. -/

lemma measurable_infPrefixD {T : ℝ} (p : ℝ) :
    Measurable (fun f : D T ℝ => infPrefixD f p) := by
  unfold infPrefixD
  refine measurable_iInf_eval (T := T) (J := {u : Set.Icc (0 : ℝ) T | (u : ℝ) ≤ p}) ?_
  refine ⟨fun x hx y hy z hz => ?_⟩
  have hzy : (z : ℝ) ≤ (y : ℝ) := hz.2
  exact le_trans hzy hy

lemma measurable_infIntervalD {T : ℝ} (q r : ℝ) :
    Measurable (fun f : D T ℝ => infIntervalD f q r) := by
  unfold infIntervalD
  refine measurable_iInf_eval (T := T)
    (J := {u : Set.Icc (0 : ℝ) T | q ≤ (u : ℝ) ∧ (u : ℝ) ≤ r}) ?_
  refine ⟨fun x hx y hy z hz => ?_⟩
  have hxz : (x : ℝ) ≤ (z : ℝ) := hz.1
  have hzy : (z : ℝ) ≤ (y : ℝ) := hz.2
  exact ⟨le_trans hx.1 hxz, le_trans hzy hy.2⟩

lemma infPrefixD_restrict {T a : ℝ} (ha0 : 0 ≤ a) (haT : a ≤ T) (f : D T ℝ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ a) :
    infPrefixD (BGW.Skorokhod.restrict (E := ℝ) haT f) p = infPrefixD f p := by
  have hT0 : 0 ≤ T := le_trans ha0 haT
  have _ : Nonempty {v : Set.Icc (0 : ℝ) a // (v : ℝ) ≤ p} :=
    ⟨⟨⟨0, le_rfl, ha0⟩, hp0⟩⟩
  have _ : Nonempty {v : Set.Icc (0 : ℝ) T // (v : ℝ) ≤ p} :=
    ⟨⟨⟨0, le_rfl, hT0⟩, hp0⟩⟩
  apply le_antisymm
  · apply le_ciInf
    intro u
    have hu_a : (u : ℝ) ≤ a := le_trans u.2 hp
    let u' : {v : Set.Icc (0 : ℝ) a // (v : ℝ) ≤ p} :=
      ⟨⟨(u : ℝ), u.1.2.1, hu_a⟩, u.2⟩
    have hval : BGW.Skorokhod.restrict (E := ℝ) haT f u' = f u := rfl
    have hle : infPrefixD (BGW.Skorokhod.restrict (E := ℝ) haT f) p ≤
        BGW.Skorokhod.restrict (E := ℝ) haT f u' :=
      ciInf_le (bddBelow_range_subtype _) u'
    simpa [hval] using hle
  · apply le_ciInf
    intro u
    have huT : (u : ℝ) ≤ T := le_trans u.1.2.2 haT
    let u' : {v : Set.Icc (0 : ℝ) T // (v : ℝ) ≤ p} :=
      ⟨⟨(u : ℝ), u.1.2.1, huT⟩, u.2⟩
    have hval : BGW.Skorokhod.restrict (E := ℝ) haT f u = f u' := rfl
    have hle : infPrefixD f p ≤ f u' := ciInf_le (bddBelow_range_subtype f) u'
    simpa [hval] using hle

lemma infIntervalD_restrict {T a q r : ℝ} (haT : a ≤ T) (f : D T ℝ)
    (hq0 : 0 ≤ q) (hqr : q ≤ r) (hra : r ≤ a) :
    infIntervalD (BGW.Skorokhod.restrict (E := ℝ) haT f) q r = infIntervalD f q r := by
  have hraT : r ≤ T := le_trans hra haT
  have _ : Nonempty {v : Set.Icc (0 : ℝ) a // q ≤ (v : ℝ) ∧ (v : ℝ) ≤ r} :=
    ⟨⟨⟨q, hq0, le_trans hqr hra⟩, le_rfl, hqr⟩⟩
  have _ : Nonempty {v : Set.Icc (0 : ℝ) T // q ≤ (v : ℝ) ∧ (v : ℝ) ≤ r} :=
    ⟨⟨⟨q, hq0, le_trans hqr hraT⟩, le_rfl, hqr⟩⟩
  apply le_antisymm
  · apply le_ciInf
    intro u
    have hu_a : (u : ℝ) ≤ a := le_trans u.2.2 hra
    let u' : {v : Set.Icc (0 : ℝ) a // q ≤ (v : ℝ) ∧ (v : ℝ) ≤ r} :=
      ⟨⟨(u : ℝ), u.1.2.1, hu_a⟩, u.2.1, u.2.2⟩
    have hval : BGW.Skorokhod.restrict (E := ℝ) haT f u' = f u := rfl
    have hle : infIntervalD (BGW.Skorokhod.restrict (E := ℝ) haT f) q r ≤
        BGW.Skorokhod.restrict (E := ℝ) haT f u' :=
      ciInf_le (bddBelow_range_subtype _) u'
    simpa [hval] using hle
  · apply le_ciInf
    intro u
    have huT : (u : ℝ) ≤ T := le_trans u.1.2.2 haT
    let u' : {v : Set.Icc (0 : ℝ) T // q ≤ (v : ℝ) ∧ (v : ℝ) ≤ r} :=
      ⟨⟨(u : ℝ), u.1.2.1, huT⟩, u.2.1, u.2.2⟩
    have hval : BGW.Skorokhod.restrict (E := ℝ) haT f u = f u' := rfl
    have hle : infIntervalD f q r ≤ f u' := ciInf_le (bddBelow_range_subtype f) u'
    simpa [hval] using hle

lemma tendsto_psi_atTop (hT : T.Admissible) :
    Tendsto T.psi atTop atTop := by
  have h := (tendsto_psi_div_atTop hT).atTop_mul_atTop₀
    (tendsto_id : Tendsto (fun l : ℝ => l) atTop atTop)
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with l hl
  simp only [id_eq]
  field_simp [hl]

/-- Almost surely, the process takes a negative value before any positive time. -/
lemma ae_exists_neg_before (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {a : ℝ≥0} (ha : 0 < a) :
    ∀ᵐ ω ∂P, ∃ t : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) t < 0 := by
  rw [ae_iff]
  let B : Set Ω := {ω | ¬ ∃ t : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) t < 0}
  change P B = 0
  let l : ℕ → ℝ := fun n => (n : ℝ) + 1
  let x : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 2
  have hl_pos : ∀ n, 0 < l n := fun n => by dsimp [l]; positivity
  have hx_pos : ∀ n, 0 < x n := fun n => by dsimp [x]; positivity
  have hlx : Tendsto (fun n : ℕ => l n * x n) atTop (𝓝 0) := by
    have hfun : (fun n : ℕ => l n * x n) = fun n : ℕ => 1 / ((n : ℝ) + 1) := by
      funext n
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      dsimp [l, x]
      field_simp [hn]
    rw [hfun]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hpsi_atTop := tendsto_psi_atTop hT
  have hpsi_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < T.psi (l n) :=
    ((hpsi_atTop.comp (by
      simpa [l] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))))
      ).eventually (eventually_gt_atTop (0 : ℝ))
  have hbound (n : ℕ) (hψn : 0 < T.psi (l n)) :
      P B ≤ ENNReal.ofReal (1 - Real.exp (-l n * x n) +
        Real.exp (-T.psi (l n) * (a : ℝ))) := by
    have hsubset : B ⊆ {ω : Ω | ∀ s ≤ a, -x n ≤ DLoc.eval s (X ω)} := by
      intro ω hω s hs
      have hnonneg : 0 ≤ DLoc.eval s (X ω) := by
        by_contra hlt
        let t : Set.Icc (0 : ℝ) (a : ℝ) := ⟨(s : ℝ), s.2, by exact_mod_cast hs⟩
        have hval : DLoc.restrict a (X ω) t = DLoc.eval s (X ω) := rfl
        exact hω ⟨t, by rw [hval]; exact lt_of_not_ge hlt⟩
      linarith [hx_pos n]
    exact (measure_mono hsubset).trans
      (measure_forall_ge_le hT hX (hl_pos n) hψn (hx_pos n) a)
  have hreal : Tendsto (fun n : ℕ => 1 - Real.exp (-l n * x n) +
      Real.exp (-T.psi (l n) * (a : ℝ))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ => -(l n * x n)) atTop (𝓝 0) := by
      simpa using hlx.neg
    have hexp₁ : Tendsto (fun n : ℕ => Real.exp (-(l n * x n))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp hneg
    have h1 : Tendsto (fun n : ℕ => 1 - Real.exp (-(l n * x n))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp₁
    have hpsi_l : Tendsto (fun n : ℕ => T.psi (l n)) atTop atTop :=
      hpsi_atTop.comp (by
        simpa [l] using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
    have hpsi_mul : Tendsto (fun n : ℕ => T.psi (l n) * (a : ℝ)) atTop atTop :=
      hpsi_l.atTop_mul_const' (NNReal.coe_pos.mpr ha)
    have hexp₂ : Tendsto (fun n : ℕ => Real.exp (-(T.psi (l n) * (a : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpsi_mul)
    have hsum := h1.add hexp₂
    have harg : (fun n : ℕ => 1 - Real.exp (-l n * x n) +
        Real.exp (-T.psi (l n) * (a : ℝ))) =
        fun n : ℕ => (1 - Real.exp (-(l n * x n))) +
          Real.exp (-(T.psi (l n) * (a : ℝ))) := by
      funext n
      ring_nf
    rw [harg]
    simpa using hsum
  have hlimRHS : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - Real.exp (-l n * x n) +
      Real.exp (-T.psi (l n) * (a : ℝ)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hreal
  have hbound_ev : ∀ᶠ n : ℕ in atTop, P B ≤ ENNReal.ofReal (1 - Real.exp (-l n * x n) +
      Real.exp (-T.psi (l n) * (a : ℝ))) :=
    hpsi_pos_ev.mono fun n hψn => hbound n hψn
  have hzero : P B ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlimRHS hbound_ev
  exact le_antisymm hzero bot_le

lemma ae_notMem_bridge_restrict (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hpos : 0 < transitionDensity X P 1 0) {a : ℝ≥0} (ha0 : 0 < a) (ha1 : (a : ℝ) < 1)
    {B : Set (D (a : ℝ) ℝ)} (hB : MeasurableSet B)
    (hzero : P ((fun ω => DLoc.restrict a (X ω)) ⁻¹' B) = 0) :
    ∀ᵐ f : D 1 ℝ ∂Q, BGW.Skorokhod.restrict ha1.le f ∉ B := by
  have ha1NN : a < 1 := NNReal.coe_lt_coe.mp ha1
  obtain ⟨M, hM⟩ := exists_bridgePrefixLaw_le hX hint hpos (s := a) ha1NN
  have hle : bridgePrefixLaw X P a ≤
      (M : ℝ≥0∞) • P.map (fun ω => DLoc.restrict a (X ω)) :=
    hM a ha0 le_rfl
  have hmapB : (P.map (fun ω => DLoc.restrict a (X ω))) B = 0 := by
    change (P.map (DLoc.restrict a ∘ X)) B = 0
    rw [Measure.map_apply ((DLoc.measurable_restrict a).comp hX.measurable) hB]
    simpa only [Function.comp_def] using hzero
  have hbridgeB : bridgePrefixLaw X P a B = 0 := by
    have h1 : bridgePrefixLaw X P a B ≤
        ((M : ℝ≥0∞) • P.map (fun ω => DLoc.restrict a (X ω))) B :=
      Measure.le_iff'.1 hle B
    rw [Measure.smul_apply, smul_eq_mul, hmapB, mul_zero] at h1
    exact le_antisymm h1 bot_le
  have hQmap := hQ.prefix_law a ha1 ha0
  have hQpre : Q ((BGW.Skorokhod.restrict ha1.le) ⁻¹' B) = 0 := by
    rw [← Measure.map_apply (BGW.Skorokhod.measurable_restrict ha1.le) hB, hQmap]
    exact hbridgeB
  rw [ae_iff]
  have hset : {f : D 1 ℝ | ¬ BGW.Skorokhod.restrict ha1.le f ∉ B} =
      (BGW.Skorokhod.restrict ha1.le) ⁻¹' B := by
    ext f
    simp
  rw [hset]
  exact hQpre


lemma continuousAt_of_leftLim_eq {T : ℝ} (f : D T ℝ) {t : Set.Icc (0 : ℝ) T}
    (h : Function.leftLim f t = f t) : ContinuousAt f t := by
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, (isCadlag f).isRightContinuous t⟩
  have hlim := (isCadlag f).tendsto_nhdsLT_leftLim t
  rw [h] at hlim
  exact hlim

lemma map_shift_eval_absolutelyContinuous (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {s t : ℝ≥0} (hst : s < t) :
    P.map (fun ω => DLoc.eval (t - s) (DLoc.shift s (X ω))) ≪ volume := by
  let r : ℝ≥0 := t - s
  have hrpos : 0 < r := tsub_pos_of_lt hst
  have hsr : s + r = t := add_tsub_cancel_of_le hst.le
  have hEq : (fun ω => DLoc.eval r (DLoc.shift s (X ω))) =
      fun ω => DLoc.eval t (X ω) - DLoc.eval s (X ω) := by
    funext ω
    change DLoc.eval (s + r) (X ω) - DLoc.eval s (X ω) = _
    rw [hsr]
  have hstat : P.map (fun ω => DLoc.eval t (X ω) - DLoc.eval s (X ω)) =
      P.map (fun ω => DLoc.eval r (X ω)) := by
    have h := (hX.stationary s r).map_eq
    simpa only [hsr] using h
  rw [hEq, hstat, map_eval_eq_withDensity hX hint hrpos]
  exact withDensity_absolutelyContinuous _ _

/-- The interval infimum after a shift is the value at the shift time plus the prefix infimum. -/
lemma infIntervalD_DLoc_restrict (f : DLoc) {qT rT : ℝ≥0} (hqr : qT ≤ rT) :
    infIntervalD (DLoc.restrict rT f) (qT : ℝ) (rT : ℝ) =
      DLoc.eval qT f +
        infPrefixD (DLoc.restrict (rT - qT) (DLoc.shift qT f))
          ((rT - qT : ℝ≥0) : ℝ) := by
  let h : ℝ := ((rT - qT : ℝ≥0) : ℝ)
  let C : D h ℝ := DLoc.restrict (rT - qT) (DLoc.shift qT f)
  have hsubR : h = (rT : ℝ) - (qT : ℝ) := NNReal.coe_sub hqr
  have hqTle : (qT : ℝ) ≤ (rT : ℝ) := by exact_mod_cast hqr
  have h0h : 0 ≤ h := NNReal.coe_nonneg _
  have _ : Nonempty {u : Set.Icc (0 : ℝ) (rT : ℝ) //
      (qT : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ (rT : ℝ)} :=
    ⟨⟨⟨(qT : ℝ), qT.2, hqTle⟩, le_rfl, hqTle⟩⟩
  have _ : Nonempty {u : Set.Icc (0 : ℝ) h // (u : ℝ) ≤ h} :=
    ⟨⟨⟨0, le_rfl, h0h⟩, h0h⟩⟩
  change infIntervalD (DLoc.restrict rT f) (qT : ℝ) (rT : ℝ) =
    DLoc.eval qT f + infPrefixD C h
  apply le_antisymm
  · -- show the interval infimum is at most the shifted value
    have hle : infIntervalD (DLoc.restrict rT f) (qT : ℝ) (rT : ℝ) - DLoc.eval qT f ≤
        infPrefixD C h := by
      apply le_ciInf
      intro t
      change infIntervalD (DLoc.restrict rT f) (qT : ℝ) (rT : ℝ) - DLoc.eval qT f ≤ C t.1
      let tI : Set.Icc (0 : ℝ) h := t.1
      have htI0 : 0 ≤ (tI : ℝ) := tI.2.1
      have htIh : (tI : ℝ) ≤ h := tI.2.2
      have hqT0 : 0 ≤ (qT : ℝ) := qT.2
      let tNN : ℝ≥0 := ⟨(tI : ℝ), htI0⟩
      let u : Set.Icc (0 : ℝ) (rT : ℝ) :=
        ⟨(qT : ℝ) + (tI : ℝ), by linarith [htI0, hqT0],
          by linarith [htIh, hsubR]⟩
      have hu_idx : (qT : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ (rT : ℝ) :=
        ⟨by change (qT : ℝ) ≤ (qT : ℝ) + (tI : ℝ); linarith [htI0],
          by change (qT : ℝ) + (tI : ℝ) ≤ (rT : ℝ); linarith [htIh, hsubR]⟩
      let u' : {u : Set.Icc (0 : ℝ) (rT : ℝ) //
          (qT : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ (rT : ℝ)} := ⟨u, hu_idx⟩
      have hI : infIntervalD (DLoc.restrict rT f) (qT : ℝ) (rT : ℝ) ≤
          DLoc.restrict rT f u := ciInf_le (bddBelow_range_subtype _) u'
      have hu_nn : qT + tNN = ⟨(u : ℝ), u.2.1⟩ := Subtype.ext rfl
      have hCval : C tI = DLoc.eval (qT + tNN) f - DLoc.eval qT f := rfl
      have hUval : DLoc.restrict rT f u = DLoc.eval (qT + tNN) f := by
        change DLoc.eval ⟨(u : ℝ), u.2.1⟩ f = _
        rw [hu_nn]
      have hL : infIntervalD (DLoc.restrict rT f) (qT : ℝ) (rT : ℝ) ≤
          DLoc.eval (qT + tNN) f := hI.trans_eq hUval
      rw [show C tI = DLoc.eval (qT + tNN) f - DLoc.eval qT f from hCval]
      linarith
    linarith
  · -- show the shifted value is at most the interval infimum
    have hR : DLoc.eval qT f + infPrefixD C h ≤
        infIntervalD (DLoc.restrict rT f) (qT : ℝ) (rT : ℝ) := by
      apply le_ciInf
      intro u
      let uI : Set.Icc (0 : ℝ) (rT : ℝ) := u.1
      change DLoc.eval qT f + infPrefixD C h ≤ DLoc.restrict rT f uI
      have hu0 : 0 ≤ (uI : ℝ) - (qT : ℝ) := by linarith [u.2.1]
      have hule : (uI : ℝ) - (qT : ℝ) ≤ h := by linarith [u.2.2, hsubR]
      let t : Set.Icc (0 : ℝ) h := ⟨(uI : ℝ) - (qT : ℝ), hu0, hule⟩
      let tNN : ℝ≥0 := ⟨(t : ℝ), t.2.1⟩
      let t' : {v : Set.Icc (0 : ℝ) h // (v : ℝ) ≤ h} := ⟨t, hule⟩
      have hC : infPrefixD C h ≤ C t := ciInf_le (bddBelow_range_subtype _) t'
      have ht_nn : qT + tNN = ⟨(uI : ℝ), uI.2.1⟩ := by
        apply Subtype.ext
        change (qT : ℝ) + ((uI : ℝ) - (qT : ℝ)) = (uI : ℝ)
        ring
      have hCval : C t = DLoc.eval (qT + tNN) f - DLoc.eval qT f := rfl
      have hUval : DLoc.restrict rT f uI = DLoc.eval (qT + tNN) f := by
        change DLoc.eval ⟨(uI : ℝ), uI.2.1⟩ f = _
        rw [ht_nn]
      have hEq : DLoc.eval qT f + C t = DLoc.restrict rT f uI := by
        rw [hCval, hUval]
        ring
      calc
        DLoc.eval qT f + infPrefixD C h ≤ DLoc.eval qT f + C t := by linarith
        _ = DLoc.restrict rT f uI := hEq
    exact hR

/-- A triple factorization of the joint law implies that the middle variable is independent of
the first and third variables together. -/

lemma indepFun_of_triple_measure {U V W : Ω → ℝ}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (htriple : ∀ (sU sV sW : Set ℝ), MeasurableSet sU → MeasurableSet sV → MeasurableSet sW →
      P {ω | U ω ∈ sU ∧ V ω ∈ sV ∧ W ω ∈ sW} =
        P {ω | U ω ∈ sU} * P {ω | V ω ∈ sV} * P {ω | W ω ∈ sW}) :
    IndepFun V (fun ω => (U ω, W ω)) P := by
  let f : Fin 3 → Ω → ℝ := ![U, V, W]
  have hf_meas : ∀ i, Measurable (f i) := by
    intro i
    fin_cases i <;> simp [f, hU, hV, hW]
  have hIndep : iIndepFun f P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hf_meas i).aemeasurable)]
    symm
    apply Measure.pi_eq
    intro s hs
    have hmap : Measurable (fun ω (i : Fin 3) => f i ω) :=
      measurable_pi_iff.mpr fun i => hf_meas i
    have hset : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    rw [Measure.map_apply hmap hset]
    have hL : (fun ω (i : Fin 3) => f i ω) ⁻¹' Set.univ.pi s =
        {ω | U ω ∈ s 0 ∧ V ω ∈ s 1 ∧ W ω ∈ s 2} := by
      ext ω
      constructor
      · intro h
        exact ⟨h 0 (by simp), h 1 (by simp), h 2 (by simp)⟩
      · rintro ⟨h0, h1, h2⟩ i
        fin_cases i
        · simpa [f] using h0
        · simpa [f] using h1
        · simpa [f] using h2
    rw [hL]
    have hprod : (∏ i : Fin 3, (P.map (f i)) (s i)) =
        (P.map U) (s 0) * (P.map V) (s 1) * (P.map W) (s 2) := by
      rw [Fin.prod_univ_three]
      simp [f]
    rw [hprod]
    rw [Measure.map_apply hU (hs 0), Measure.map_apply hV (hs 1), Measure.map_apply hW (hs 2)]
    exact htriple (s 0) (s 1) (s 2) (hs 0) (hs 1) (hs 2)
  let S : Set (Fin 3) := {1}
  let T : Set (Fin 3) := {0, 2}
  have hDisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [S, T, Set.mem_singleton_iff, Set.mem_insert_iff] at hx1 hx2
    rcases hx2 with rfl | rfl <;> simp at hx1
  have hVT := hIndep.indepFun_set S T hDisj hf_meas
  let gL : (S → ℝ) → ℝ := fun x => x ⟨1, by simp [S]⟩
  let gR : (T → ℝ) → ℝ × ℝ := fun x =>
    (x ⟨0, by simp [T]⟩, x ⟨2, by simp [T]⟩)
  have hgL : Measurable gL := measurable_pi_apply (a := (⟨1, by simp [S]⟩ : S))
  have hgR : Measurable gR :=
    (measurable_pi_apply (a := (⟨0, by simp [T]⟩ : T))).prodMk
      (measurable_pi_apply (a := (⟨2, by simp [T]⟩ : T)))
  have hcomp := hVT.comp hgL hgR
  have hleft : (gL ∘ fun ω (i : S) => f i ω) = V := by
    funext ω
    simp [gL, f]
  have hright : (gR ∘ fun ω (i : T) => f i ω) = fun ω => (U ω, W ω) := by
    funext ω
    simp [gR, T, f]
  rwa [hleft, hright] at hcomp

/-- If two independent real random variables are often equal, the first has an atom; hence if the
first is absolutely continuous with respect to Lebesgue measure, equality is almost surely false. -/
lemma measure_eq_zero_of_indepFun_of_absolutelyContinuous {V Z : Ω → ℝ}
    (hV : Measurable V) (hZ : Measurable Z) (hVZ : IndepFun V Z P)
    (hac : P.map V ≪ volume) :
    P {ω | V ω = Z ω} = 0 := by
  have hprod : P.map (fun ω => (V ω, Z ω)) = (P.map V).prod (P.map Z) :=
    hVZ.map_prod_eq_prod_map_map hV.aemeasurable hZ.aemeasurable
  have hD : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hpair : Measurable (fun ω => (V ω, Z ω)) := hV.prodMk hZ
  have hpre : (fun ω => (V ω, Z ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} =
      {ω | V ω = Z ω} := by
    ext ω
    simp
  calc
    P {ω | V ω = Z ω}
        = P ((fun ω => (V ω, Z ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) := by rw [hpre]
    _ = (P.map (fun ω => (V ω, Z ω))) {p : ℝ × ℝ | p.1 = p.2} := by
          rw [Measure.map_apply hpair hD]
    _ = ((P.map V).prod (P.map Z)) {p : ℝ × ℝ | p.1 = p.2} := by rw [hprod]
    _ = ∫⁻ y, (P.map V) ((fun x : ℝ => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) ∂(P.map Z) :=
          Measure.prod_apply_symm hD
    _ = 0 := by
          have hzero : ∀ y : ℝ, (P.map V) {y} = 0 := fun y =>
            hac (by simp : volume ({y} : Set ℝ) = 0)
          simp [hzero]

lemma restrict_proof_irrel {T a : ℝ} (h1 h2 : a ≤ T) (f : D T ℝ) :
    BGW.Skorokhod.restrict h1 f = BGW.Skorokhod.restrict h2 f := by
  apply BGW.Skorokhod.ext
  intro t
  exact congrArg f (Subtype.ext rfl)

lemma measurable_DLoc_shift_const (s : ℝ≥0) :
    Measurable (fun f : DLoc => DLoc.shift s f) :=
  DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id)

/-- For fixed rationals `p < q < r < 1`, the prefix infimum on `[0, p]` and the interval infimum
on `[q, r]` almost surely do not coincide for the bridge. -/

lemma leftLim_restrict_compact {T a : ℝ} (haT : a ≤ T) (g : D T ℝ)
    {t : Set.Icc (0 : ℝ) a} (ht : 0 < (t : ℝ)) :
    Function.leftLim (BGW.Skorokhod.restrict haT g) t =
      Function.leftLim g ⟨(t : ℝ), t.2.1, by linarith [t.2.2]⟩ := by
  have ha0 : 0 ≤ a := t.2.1.trans t.2.2
  have excNeBot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) a)
      ⟨⟨0, le_rfl, ha0⟩, ht⟩
  let inc : Set.Icc (0 : ℝ) a → Set.Icc (0 : ℝ) T := fun s =>
    ⟨(s : ℝ), s.2.1, by linarith [s.2.2]⟩
  have hinc : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
  have hmap : Tendsto inc (𝓝[<] t) (𝓝[<] inc t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (hinc.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hs
  have h1 : Tendsto (BGW.Skorokhod.restrict haT g) (𝓝[<] t)
      (𝓝 (Function.leftLim (BGW.Skorokhod.restrict haT g) t)) :=
    (isCadlag (BGW.Skorokhod.restrict haT g)).tendsto_nhdsLT_leftLim t
  have h2 : Tendsto (fun s => g (inc s)) (𝓝[<] t)
      (𝓝 (Function.leftLim g (inc t))) :=
    (isCadlag g).tendsto_nhdsLT_leftLim (inc t) |>.comp hmap
  have hsame : (fun s : Set.Icc (0 : ℝ) a => BGW.Skorokhod.restrict haT g s) =
      fun s => g (inc s) := rfl
  exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall (fun x => congrFun hsame x))) h2

lemma measurable_dloc_leftLim₂ :
    Measurable (fun p : DLoc × ℝ≥0 => Function.leftLim p.1.1 p.2) := by
  have hmeas (n : ℕ) : Measurable (fun p : DLoc × ℝ≥0 =>
      DLoc.eval (Real.toNNReal (max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ)))) p.1) := by
    have hτ : Measurable (fun p : DLoc × ℝ≥0 =>
        Real.toNNReal (max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ)))) := by
      have hc : Measurable (fun p : DLoc × ℝ≥0 => (p.2 : ℝ)) :=
        measurable_coe_nnreal_real.comp measurable_snd
      have hmax : Measurable (fun p : DLoc × ℝ≥0 =>
          max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ))) :=
        measurable_const.max (hc.sub measurable_const)
      exact measurable_real_toNNReal.comp hmax
    exact DLoc.measurable_eval₂.comp (measurable_fst.prodMk hτ)
  apply measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (p : DLoc × ℝ≥0) =>
      DLoc.eval (Real.toNNReal (max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ)))) p.1) hmeas
  rw [tendsto_pi_nhds]
  intro p
  by_cases hp0 : (p.2 : ℝ) = 0
  · have hbot : IsBot p.2 := by
      intro u
      change (p.2 : ℝ) ≤ (u : ℝ)
      rw [hp0]
      exact u.2
    rw [leftLim_eq_of_isBot hbot]
    have hfun : (fun n : ℕ =>
        DLoc.eval (Real.toNNReal (max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ)))) p.1) =
        fun _ => DLoc.eval 0 p.1 := by
      funext n
      rw [hp0]
      have hle : (0 - 1 / (n + 1 : ℝ)) ≤ 0 := by
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
      rw [max_eq_left hle, Real.toNNReal_zero]
    rw [hfun]
    have hp2 : p.2 = 0 := Subtype.ext hp0
    rw [hp2]
    exact tendsto_const_nhds
  · have hp_pos : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.2 (Ne.symm hp0)
    have hτ : Tendsto (fun n : ℕ =>
        Real.toNNReal (max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ)))) atTop (𝓝[<] p.2) := by
      have hval : Tendsto (fun n : ℕ => max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ))) atTop
          (𝓝 (p.2 : ℝ)) := by
        have h : Tendsto (fun n : ℕ => (p.2 : ℝ) - 1 / (n + 1 : ℝ)) atTop
            (𝓝 (p.2 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (p.2 : ℝ))).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        refine h.congr' ?_
        filter_upwards [h.eventually (eventually_gt_nhds hp_pos)] with n hn
        exact (max_eq_right hn.le).symm
      have hNN : Tendsto (fun n : ℕ =>
          Real.toNNReal (max 0 ((p.2 : ℝ) - 1 / (n + 1 : ℝ)))) atTop (𝓝 p.2) := by
        have h := tendsto_real_toNNReal hval
        rwa [Real.toNNReal_coe] at h
      refine tendsto_nhdsWithin_iff.mpr ⟨hNN, ?_⟩
      filter_upwards with n
      apply NNReal.coe_lt_coe.mp
      rw [Real.coe_toNNReal _ (le_max_left _ _)]
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      exact max_lt hp_pos (by linarith)
    have hlim := p.1.2.tendsto_nhdsLT_leftLim p.2 |>.comp hτ
    simpa only [DLoc.eval, Function.comp_def] using hlim


noncomputable def coverTime (T : ℝ≥0) (n : ℕ) (g : D (T : ℝ) ℝ) : ℝ≥0 :=
  (BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g)).untopD 0

lemma measurable_coverTime (T : ℝ≥0) (n : ℕ) :
    Measurable (coverTime T n) := by
  have h : Measurable (fun g : D (T : ℝ) ℝ =>
      BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g)) :=
    (BGW.Skorokhod.localJumpTimeCover_spec.1 n).comp (BGW.Skorokhod.measurable_extendToDLoc T)
  exact h.untopD 0


lemma extendToDLoc_eval {T : ℝ≥0} (g : D (T : ℝ) ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    DLoc.eval t (BGW.Skorokhod.extendToDLoc T g) =
      g ⟨(t : ℝ), NNReal.coe_nonneg t, by exact_mod_cast ht⟩ := by
  change g ⟨min (t : ℝ) (T : ℝ), le_min (NNReal.coe_nonneg t) (NNReal.coe_nonneg T),
      min_le_right _ _⟩ = g ⟨(t : ℝ), NNReal.coe_nonneg t, by exact_mod_cast ht⟩
  congr 1
  apply Subtype.ext
  exact min_eq_left (by exact_mod_cast ht)

lemma extendToDLoc_leftLim {T : ℝ≥0} (g : D (T : ℝ) ℝ) {t : ℝ≥0}
    (ht0 : 0 < t) (htT : t ≤ T) :
    Function.leftLim (BGW.Skorokhod.extendToDLoc T g).1 t =
      Function.leftLim g ⟨(t : ℝ), NNReal.coe_nonneg t, by exact_mod_cast htT⟩ := by
  have excNeBot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, ht0⟩
  let κ : ℝ≥0 → Set.Icc (0 : ℝ) (T : ℝ) := fun u =>
    ⟨min (u : ℝ) T, le_min u.2 T.2, min_le_right _ _⟩
  have hκc : Continuous κ :=
    Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _
  have hκt : κ t = ⟨(t : ℝ), NNReal.coe_nonneg t, by exact_mod_cast htT⟩ := by
    apply Subtype.ext
    change min (t : ℝ) (T : ℝ) = (t : ℝ)
    exact min_eq_left (by exact_mod_cast htT)
  have hmap : Tendsto κ (𝓝[<] t) (𝓝[<] κ t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [hκt] using (hκc.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change (u : ℝ) < (t : ℝ) at hu
      apply Subtype.coe_lt_coe.mp
      change min (u : ℝ) (T : ℝ) < min (t : ℝ) (T : ℝ)
      have huT : (u : ℝ) ≤ (T : ℝ) := hu.le.trans (by exact_mod_cast htT)
      rw [min_eq_left huT, min_eq_left (by exact_mod_cast htT)]
      exact hu
  have h1 : Tendsto (BGW.Skorokhod.extendToDLoc T g).1 (𝓝[<] t)
      (𝓝 (Function.leftLim (BGW.Skorokhod.extendToDLoc T g).1 t)) :=
    (BGW.Skorokhod.extendToDLoc T g).2.tendsto_nhdsLT_leftLim t
  have h2 : Tendsto (fun u => g (κ u)) (𝓝[<] t)
      (𝓝 (Function.leftLim g (κ t))) :=
    (isCadlag g).tendsto_nhdsLT_leftLim (κ t) |>.comp hmap
  have hsame : (fun u : ℝ≥0 => (BGW.Skorokhod.extendToDLoc T g).1 u) =
      fun u => g (κ u) := rfl
  have hres := tendsto_nhds_unique (h1.congr' (Eventually.of_forall (fun x => congrFun hsame x))) h2
  simpa [hκt] using hres

lemma extendToDLoc_eval_Icc {T : ℝ≥0} (g : D (T : ℝ) ℝ) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    DLoc.eval ⟨(t : ℝ), t.2.1⟩ (BGW.Skorokhod.extendToDLoc T g) = g t := by
  have h := extendToDLoc_eval g (t := ⟨(t : ℝ), t.2.1⟩) (by exact_mod_cast t.2.2)
  have he : (⟨(↑(⟨(t : ℝ), t.2.1⟩ : ℝ≥0) : ℝ), (⟨(t : ℝ), t.2.1⟩ : ℝ≥0).2,
      by exact_mod_cast t.2.2⟩ : Set.Icc (0 : ℝ) (T : ℝ)) = t := by
    apply Subtype.ext
    rfl
  exact h.trans (congrArg g he)

lemma extendToDLoc_leftLim_Icc {T : ℝ≥0} (g : D (T : ℝ) ℝ)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) (ht : 0 < (t : ℝ)) :
    Function.leftLim (fun s => DLoc.eval s (BGW.Skorokhod.extendToDLoc T g))
        ⟨(t : ℝ), t.2.1⟩ = Function.leftLim g t := by
  have h := extendToDLoc_leftLim g (t := ⟨(t : ℝ), t.2.1⟩) ht (by exact_mod_cast t.2.2)
  have he : (⟨(↑(⟨(t : ℝ), t.2.1⟩ : ℝ≥0) : ℝ), (⟨(t : ℝ), t.2.1⟩ : ℝ≥0).2,
      by exact_mod_cast t.2.2⟩ : Set.Icc (0 : ℝ) (T : ℝ)) = t := by
    apply Subtype.ext
    rfl
  exact h.trans (congrArg (Function.leftLim g) he)


lemma vervaatD_apply (f : D 1 ℝ) (t : unitInterval) :
    vervaatD f t =
      if (vervaatTime f : ℝ) + (t : ℝ) ≤ 1 then
        f (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ))) - ⨅ s, f s
      else
        f (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ) - 1)) +
          f 1 - (⨅ s, f s) - f 0 := rfl

lemma tendsto_comp_of_cont_strict (f : D 1 ℝ) {t : unitInterval} (ht : 0 < (t : ℝ))
    {φ : unitInterval → unitInterval} (hφc : Continuous φ)
    (hφlt : ∀ s : unitInterval, (s : ℝ) < (t : ℝ) → φ s < φ t) :
    Tendsto (fun s => f (φ s)) (𝓝[<] t) (𝓝 (Function.leftLim f (φ t))) := by
  have excNeBot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := unitInterval) ⟨⟨0, le_rfl, zero_le_one⟩, ht⟩
  have hφmap : Tendsto φ (𝓝[<] t) (𝓝[<] φ t) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hφc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with s hs
        change (s : ℝ) < (t : ℝ) at hs
        exact hφlt s hs⟩
  exact ((isCadlag f).tendsto_nhdsLT_leftLim (φ t)).comp hφmap

lemma leftLim_vervaatD_lt (f : D 1 ℝ) {t : unitInterval} (ht : 0 < (t : ℝ))
    (hlt : (vervaatTime f : ℝ) + (t : ℝ) < 1) :
    Function.leftLim (vervaatD f) t =
      Function.leftLim f
        ⟨(vervaatTime f : ℝ) + (t : ℝ),
          by linarith [(vervaatTime f).2.1, ht.le], by linarith⟩ - ⨅ s, f s := by
  have excNeBot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := unitInterval) ⟨⟨0, le_rfl, zero_le_one⟩, ht⟩
  let φ : unitInterval → unitInterval := fun s =>
    Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (s : ℝ))
  have hφc : Continuous φ := continuous_projIcc.comp (continuous_const.add continuous_subtype_val)
  have hφt : φ t = ⟨(vervaatTime f : ℝ) + (t : ℝ),
      by linarith [(vervaatTime f).2.1, ht.le], by linarith⟩ := by
    simp only [φ]
    exact projIcc_of_mem zero_le_one
      (show (vervaatTime f : ℝ) + (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
        ⟨by linarith [(vervaatTime f).2.1, ht.le], by linarith⟩)
  have hφlt : ∀ s : unitInterval, (s : ℝ) < (t : ℝ) → φ s < φ t := by
    intro s hs
    have hs_le1 : (vervaatTime f : ℝ) + (s : ℝ) ≤ 1 := by linarith [hlt, hs]
    have hs_mem : (vervaatTime f : ℝ) + (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(vervaatTime f).2.1, s.2.1], hs_le1⟩
    have ht_mem : (vervaatTime f : ℝ) + (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(vervaatTime f).2.1, ht.le], by linarith⟩
    apply Subtype.coe_lt_coe.mp
    have hsval : (φ s : ℝ) = (vervaatTime f : ℝ) + (s : ℝ) := by
      simpa [φ] using congrArg Subtype.val (projIcc_of_mem zero_le_one hs_mem)
    have htval : (φ t : ℝ) = (vervaatTime f : ℝ) + (t : ℝ) := by
      simpa [φ] using congrArg Subtype.val hφt
    rw [hsval, htval]
    linarith
  have hcomp := tendsto_comp_of_cont_strict f ht hφc hφlt
  have hbranch : (fun s => f (φ s) - (⨅ s, f s)) =ᶠ[𝓝[<] t] (vervaatD f) := by
    rw [Filter.EventuallyEq]
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (s : ℝ) < (t : ℝ) at hs
    have hs_le1 : (vervaatTime f : ℝ) + (s : ℝ) ≤ 1 := by linarith [hlt, hs]
    have hs_mem : (vervaatTime f : ℝ) + (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(vervaatTime f).2.1, s.2.1], hs_le1⟩
    simp only [φ]
    rw [vervaatD_apply, ite_eq_left hs_le1, projIcc_of_mem zero_le_one hs_mem]
  have hbranch_lim : Tendsto (fun s => f (φ s) - (⨅ s, f s)) (𝓝[<] t)
      (𝓝 (Function.leftLim f (φ t) - (⨅ s, f s))) := hcomp.sub_const (⨅ s, f s)
  have hverv : Tendsto (vervaatD f) (𝓝[<] t) (𝓝 (Function.leftLim f (φ t) - (⨅ s, f s))) :=
    hbranch_lim.congr' hbranch
  have hres := leftLim_eq_of_tendsto hverv
  simpa [hφt] using hres

lemma leftLim_vervaatD_eq_one (f : D 1 ℝ) {t : unitInterval} (ht : 0 < (t : ℝ))
    (heq : (vervaatTime f : ℝ) + (t : ℝ) = 1) :
    Function.leftLim (vervaatD f) t = Function.leftLim f 1 - ⨅ s, f s := by
  have excNeBot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := unitInterval) ⟨⟨0, le_rfl, zero_le_one⟩, ht⟩
  let φ : unitInterval → unitInterval := fun s =>
    Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (s : ℝ))
  have hφc : Continuous φ := continuous_projIcc.comp (continuous_const.add continuous_subtype_val)
  have hφt : φ t = ⟨1, zero_le_one, le_rfl⟩ := by
    simp only [φ]
    rw [show (vervaatTime f : ℝ) + (t : ℝ) = 1 from heq]
    exact projIcc_of_right_le zero_le_one le_rfl
  have hφlt : ∀ s : unitInterval, (s : ℝ) < (t : ℝ) → φ s < φ t := by
    intro s hs
    have hs_lt1 : (vervaatTime f : ℝ) + (s : ℝ) < 1 := by linarith [heq, hs]
    have hs_mem : (vervaatTime f : ℝ) + (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(vervaatTime f).2.1, s.2.1], hs_lt1.le⟩
    apply Subtype.coe_lt_coe.mp
    have hsval : (φ s : ℝ) = (vervaatTime f : ℝ) + (s : ℝ) := by
      simpa [φ] using congrArg Subtype.val (projIcc_of_mem zero_le_one hs_mem)
    have htval : (φ t : ℝ) = 1 := by
      simpa [φ] using congrArg Subtype.val hφt
    rw [hsval, htval]
    exact hs_lt1
  have hcomp := tendsto_comp_of_cont_strict f ht hφc hφlt
  have hbranch : (fun s => f (φ s) - (⨅ s, f s)) =ᶠ[𝓝[<] t] (vervaatD f) := by
    rw [Filter.EventuallyEq]
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (s : ℝ) < (t : ℝ) at hs
    have hs_lt1 : (vervaatTime f : ℝ) + (s : ℝ) < 1 := by linarith [heq, hs]
    have hs_mem : (vervaatTime f : ℝ) + (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(vervaatTime f).2.1, s.2.1], hs_lt1.le⟩
    simp only [φ]
    rw [vervaatD_apply, ite_eq_left hs_lt1.le, projIcc_of_mem zero_le_one hs_mem]
  have hbranch_lim : Tendsto (fun s => f (φ s) - (⨅ s, f s)) (𝓝[<] t)
      (𝓝 (Function.leftLim f (φ t) - (⨅ s, f s))) := hcomp.sub_const (⨅ s, f s)
  have hverv : Tendsto (vervaatD f) (𝓝[<] t) (𝓝 (Function.leftLim f (φ t) - (⨅ s, f s))) :=
    hbranch_lim.congr' hbranch
  have hres := leftLim_eq_of_tendsto hverv
  have h1 : (⟨1, zero_le_one, le_rfl⟩ : unitInterval) = 1 := Subtype.ext rfl
  simpa [hφt, h1] using hres

lemma leftLim_vervaatD_gt_one (f : D 1 ℝ) {t : unitInterval} (ht : 0 < (t : ℝ))
    (hgt : 1 < (vervaatTime f : ℝ) + (t : ℝ)) :
    Function.leftLim (vervaatD f) t =
      Function.leftLim f
        ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
          by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩
        + f 1 - (⨅ s, f s) - f 0 := by
  have excNeBot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := unitInterval) ⟨⟨0, le_rfl, zero_le_one⟩, ht⟩
  let φ : unitInterval → unitInterval := fun s =>
    Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (s : ℝ) - 1)
  have hφc : Continuous φ := continuous_projIcc.comp
    ((continuous_const.add continuous_subtype_val).sub continuous_const)
  have hmem_t : (vervaatTime f : ℝ) + (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩
  have hφt : φ t = ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
      by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩ := by
    simp only [φ]
    exact projIcc_of_mem zero_le_one hmem_t
  have hφlt : ∀ s : unitInterval, (s : ℝ) < (t : ℝ) → φ s < φ t := by
    intro s hs
    have h1 : (vervaatTime f : ℝ) + (s : ℝ) - 1 < (vervaatTime f : ℝ) + (t : ℝ) - 1 := by
      linarith [hs]
    have hpos_t : 0 < (vervaatTime f : ℝ) + (t : ℝ) - 1 := by linarith
    have htval : (φ t : ℝ) = (vervaatTime f : ℝ) + (t : ℝ) - 1 := by
      simpa [φ] using congrArg Subtype.val hφt
    apply Subtype.coe_lt_coe.mp
    by_cases hs0 : (vervaatTime f : ℝ) + (s : ℝ) - 1 ≤ 0
    · have hleft : φ s = ⟨0, le_rfl, zero_le_one⟩ := by
        simp only [φ]
        exact projIcc_of_le_left zero_le_one hs0
      rw [hleft, htval]
      simpa using hpos_t
    · have hs0' : 0 < (vervaatTime f : ℝ) + (s : ℝ) - 1 := lt_of_not_ge hs0
      have hs_le1 : (vervaatTime f : ℝ) + (s : ℝ) - 1 ≤ 1 := by
        linarith [(vervaatTime f).2.2, s.2.2]
      have hs_mem : (vervaatTime f : ℝ) + (s : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0'.le, hs_le1⟩
      have hsval : (φ s : ℝ) = (vervaatTime f : ℝ) + (s : ℝ) - 1 := by
        simpa [φ] using congrArg Subtype.val (projIcc_of_mem zero_le_one hs_mem)
      rw [hsval, htval]
      exact h1
  have hcomp := tendsto_comp_of_cont_strict f ht hφc hφlt
  have hnear : ∀ᶠ s : unitInterval in 𝓝[<] t, 1 < (vervaatTime f : ℝ) + (s : ℝ) := by
    have hcont : Tendsto (fun s : unitInterval => (vervaatTime f : ℝ) + (s : ℝ)) (𝓝 t)
        (𝓝 ((vervaatTime f : ℝ) + (t : ℝ))) :=
      (continuous_const.add continuous_subtype_val).tendsto t
    exact nhdsWithin_le_nhds (hcont.eventually (eventually_gt_nhds hgt))
  have hbranch : (fun s => f (φ s) + f 1 - (⨅ s, f s) - f 0) =ᶠ[𝓝[<] t] (vervaatD f) := by
    rw [Filter.EventuallyEq]
    filter_upwards [self_mem_nhdsWithin, hnear] with s hs hsgt
    change (s : ℝ) < (t : ℝ) at hs
    have hs_pos : 0 < (vervaatTime f : ℝ) + (s : ℝ) - 1 := by linarith
    have hs_le1 : (vervaatTime f : ℝ) + (s : ℝ) - 1 ≤ 1 := by
      linarith [(vervaatTime f).2.2, s.2.2]
    have hs_mem : (vervaatTime f : ℝ) + (s : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_pos.le, hs_le1⟩
    simp only [φ]
    rw [vervaatD_apply, ite_eq_right (not_le.mpr hsgt), projIcc_of_mem zero_le_one hs_mem]
  have hbranch_lim : Tendsto (fun s => f (φ s) + f 1 - (⨅ s, f s) - f 0) (𝓝[<] t)
      (𝓝 (Function.leftLim f (φ t) + f 1 - (⨅ s, f s) - f 0)) :=
    ((hcomp.add_const (f 1)).sub_const (⨅ s, f s)).sub_const (f 0)
  have hverv : Tendsto (vervaatD f) (𝓝[<] t)
      (𝓝 (Function.leftLim f (φ t) + f 1 - (⨅ s, f s) - f 0)) :=
    hbranch_lim.congr' hbranch
  have hres := leftLim_eq_of_tendsto hverv
  simpa [hφt] using hres



/-! ### Free-path behaviour before a jump -/

lemma bddBelow_range_restrict (f : DLoc) (s : ℝ≥0) :
    BddBelow (Set.range fun u : Set.Icc (0 : ℝ) (s : ℝ) => DLoc.restrict s f u) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range (DLoc.restrict s f))
  refine ⟨-C, ?_⟩
  rintro y ⟨u, rfl⟩
  have hle : ‖DLoc.restrict s f u‖ ≤ C := hC _ ⟨u, rfl⟩
  rw [Real.norm_eq_abs] at hle
  linarith [neg_abs_le (DLoc.restrict s f u)]

lemma bddAbove_range_restrict (f : DLoc) (s : ℝ≥0) :
    BddAbove (Set.range fun u : Set.Icc (0 : ℝ) (s : ℝ) => DLoc.restrict s f u) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range (DLoc.restrict s f))
  refine ⟨C, ?_⟩
  rintro y ⟨u, rfl⟩
  have hle : ‖DLoc.restrict s f u‖ ≤ C := hC _ ⟨u, rfl⟩
  rw [Real.norm_eq_abs] at hle
  exact (le_abs_self _).trans hle

lemma bddBelow_image_eval (f : DLoc) (s : ℝ≥0) :
    BddBelow ((fun t => DLoc.eval t f) '' Set.Icc (0 : ℝ≥0) s) := by
  obtain ⟨C, hC⟩ := bddBelow_range_restrict f s
  refine ⟨C, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  let u : Set.Icc (0 : ℝ) (s : ℝ) :=
    ⟨(t : ℝ), t.2, by exact_mod_cast ht.2⟩
  exact hC (Set.mem_range_self u)

lemma bddAbove_image_eval (f : DLoc) (s : ℝ≥0) :
    BddAbove ((fun t => DLoc.eval t f) '' Set.Icc (0 : ℝ≥0) s) := by
  obtain ⟨C, hC⟩ := bddAbove_range_restrict f s
  refine ⟨C, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  let u : Set.Icc (0 : ℝ) (s : ℝ) :=
    ⟨(t : ℝ), t.2, by exact_mod_cast ht.2⟩
  exact hC (Set.mem_range_self u)


lemma runSup_eq_iSup_restrict (f : DLoc) (s : ℝ≥0) :
    runSup f s =
      ⨆ u : Set.Icc (0 : ℝ) (s : ℝ), DLoc.restrict s f u := by
  let excNonemptyIcc : Nonempty (Set.Icc (0 : ℝ) (s : ℝ)) :=
    ⟨⟨0, le_rfl, by exact_mod_cast s.2⟩⟩
  unfold runSup
  apply le_antisymm
  · apply csSup_le
    · exact ⟨DLoc.eval 0 f, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
    · rintro y ⟨t, ht, rfl⟩
      let u : Set.Icc (0 : ℝ) (s : ℝ) :=
        ⟨(t : ℝ), t.2, by exact_mod_cast ht.2⟩
      have h := le_ciSup (bddAbove_range_restrict f s) u
      have hu : DLoc.restrict s f u = DLoc.eval t f := rfl
      rwa [hu] at h
  · apply ciSup_le
    intro u
    have hu : DLoc.restrict s f u = DLoc.eval ⟨(u : ℝ), u.2.1⟩ f := rfl
    rw [hu]
    apply le_csSup
    · exact bddAbove_image_eval f s
    · exact ⟨⟨(u : ℝ), u.2.1⟩, ⟨u.2.1, by exact_mod_cast u.2.2⟩, rfl⟩

lemma measurable_iSup_restrict (t : ℝ≥0) :
    Measurable (fun f : DLoc => ⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t f u) := by
  let _ : Nonempty (Set.Icc (0 : ℝ) (t : ℝ)) :=
    ⟨⟨0, le_rfl, by exact_mod_cast t.2⟩⟩
  have hm := BGW.Skorokhod.measurable_iSup_eval (T := (t : ℝ))
    (J := (Set.univ : Set (Set.Icc (0 : ℝ) (t : ℝ)))) Set.ordConnected_univ
  have hcomp : Measurable (fun f : DLoc =>
      ⨆ s : (Set.univ : Set (Set.Icc (0 : ℝ) (t : ℝ))), DLoc.restrict t f s) :=
    hm.comp (DLoc.measurable_restrict t)
  convert hcomp using 1
  funext f
  have hb := (isBounded_range (DLoc.restrict t f)).bddAbove
  have hb' : BddAbove (Set.range (fun s : (Set.univ : Set (Set.Icc (0 : ℝ) (t : ℝ))) =>
      DLoc.restrict t f s)) :=
    hb.mono (by rintro _ ⟨u, rfl⟩; exact ⟨u.1, rfl⟩)
  apply le_antisymm
  · exact ciSup_le fun u => le_ciSup hb' ⟨u, Set.mem_univ _⟩
  · exact ciSup_le fun u => le_ciSup hb u.1

lemma measurable_runSup_eval (t : ℝ≥0) :
    Measurable (fun f : DLoc => runSup f t) := by
  simpa only [runSup_eq_iSup_restrict] using measurable_iSup_restrict t

lemma leftLim_DLoc_restrict (T : ℝ≥0) (f : DLoc)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    Function.leftLim (DLoc.restrict T f) t =
      Function.leftLim (fun s => DLoc.eval s f) ⟨(t : ℝ), t.2.1⟩ := by
  by_cases ht0 : (t : ℝ) = 0
  · have hbot : IsBot t := by intro u; change (t : ℝ) ≤ (u : ℝ); simp [ht0]; exact u.2.1
    have hbot' : IsBot (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) := by
      intro u; change (t : ℝ) ≤ (u : ℝ); simp [ht0]; exact u.2
    have hL : Function.leftLim (DLoc.restrict T f) t = DLoc.restrict T f t :=
      leftLim_eq_of_isBot hbot
    have hR : Function.leftLim (fun s => DLoc.eval s f) ⟨(t : ℝ), t.2.1⟩ =
        DLoc.eval ⟨(t : ℝ), t.2.1⟩ f :=
      leftLim_eq_of_isBot hbot'
    have hV : DLoc.restrict T f t = DLoc.eval ⟨(t : ℝ), t.2.1⟩ f := rfl
    rw [hL, hR, hV]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have excNeBot : NeBot (𝓝[<] t) :=
      nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) (T : ℝ)) ⟨⟨0, le_rfl, T.2⟩, htpos⟩
    let inc : Set.Icc (0 : ℝ) (T : ℝ) → ℝ≥0 := fun u => ⟨(u : ℝ), u.2.1⟩
    have hinc : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
    have hmap : Tendsto inc (𝓝[<] t) (𝓝[<] inc t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (hinc.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact hu
    have h1 : Tendsto (DLoc.restrict T f) (𝓝[<] t)
        (𝓝 (Function.leftLim (DLoc.restrict T f) t)) :=
      (isCadlag (DLoc.restrict T f)).tendsto_nhdsLT_leftLim t
    have h2 : Tendsto (fun u => DLoc.eval (inc u) f) (𝓝[<] t)
        (𝓝 (Function.leftLim (fun s => DLoc.eval s f) (inc t))) :=
      f.2.tendsto_nhdsLT_leftLim (inc t) |>.comp hmap
    have hsame : (fun u : Set.Icc (0 : ℝ) (T : ℝ) => DLoc.restrict T f u) =
        fun u => DLoc.eval (inc u) f := rfl
    exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall (fun x => congrFun hsame x))) h2

lemma leftLim_DLoc_shift (f : DLoc) {p r : ℝ≥0} (hpr : p < r) :
    Function.leftLim (fun u => DLoc.eval u (DLoc.shift p f)) (r - p) =
      Function.leftLim (fun u => DLoc.eval u f) r - DLoc.eval p f := by
  let t : ℝ≥0 := r - p
  have htpos : 0 < t := tsub_pos_of_lt hpr
  have hsum : p + t = r := add_tsub_cancel_of_le hpr.le
  have hne : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, htpos⟩
  apply leftLim_eq_of_tendsto (a := t)
  have hf : Tendsto (fun u : ℝ≥0 => DLoc.eval u f) (𝓝[<] r)
      (𝓝 (Function.leftLim (fun u => DLoc.eval u f) r)) :=
    f.2.tendsto_nhdsLT_leftLim r
  let φ : ℝ≥0 → ℝ≥0 := fun u => p + u
  have hφ : Tendsto φ (𝓝[<] t) (𝓝[<] r) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous φ := continuous_const.add continuous_id
      have h := hc.tendsto t
      rw [show φ t = r from hsum] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change (u : ℝ≥0) < t at hu
      change p + u < r
      calc p + u < p + t := add_lt_add_right hu p
        _ = r := hsum
  have hcomp := hf.comp hφ
  have hsub := hcomp.sub_const (DLoc.eval p f)
  refine hsub.congr' ?_
  filter_upwards with u
  rfl

lemma pathJump_DLoc_shift (f : DLoc) {p r : ℝ≥0} (hpr : p < r) :
    pathJump (DLoc.shift p f) (r - p) = pathJump f r := by
  unfold pathJump
  rw [leftLim_DLoc_shift f hpr]
  change (DLoc.eval (p + (r - p)) f - DLoc.eval p f) -
      (Function.leftLim (fun u => DLoc.eval u f) r - DLoc.eval p f) = _
  rw [add_tsub_cancel_of_le hpr.le]
  ring

lemma ae_runSup_pos_shift (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (p : ℝ≥0) :
    ∀ K : ℝ≥0, 0 < K → ∀ᵐ ω ∂P, 0 < runSup (DLoc.shift p (X ω)) K := by
  intro K hK
  have hY := hX.shift p
  have hmap : P.map (fun ω => DLoc.shift p (X ω)) = P.map X :=
    IsLevyProcess.map_eq hT hY hX
  have hmeas : MeasurableSet {g : DLoc | 0 < runSup g K} :=
    measurableSet_lt measurable_const (measurable_runSup_eval K)
  have hX' : ∀ᵐ g ∂P.map X, 0 < runSup g K :=
    (ae_map_iff hX.measurable.aemeasurable hmeas).mpr (ae_runSup_pos hT hX K hK)
  rw [← hmap] at hX'
  exact (ae_map_iff hY.measurable.aemeasurable hmeas).mp hX'

lemma exists_eval_lt_of_eval_lt_right (f : DLoc) {p r : ℝ≥0} (hpr : p < r) {L : ℝ}
    (hpL : DLoc.eval p f < L) :
    ∃ s : ℝ≥0, p < s ∧ s < r ∧ DLoc.eval s f < L := by
  have hright : ∀ᶠ u : ℝ≥0 in 𝓝[>] p, DLoc.eval u f < L := by
    have hlim := (f.2.isRightContinuous p).tendsto
    exact hlim.eventually (Iio_mem_nhds hpL)
  have hev : ∀ᶠ u : ℝ≥0 in 𝓝 p, u ∈ Set.Ioi p → DLoc.eval u f < L :=
    eventually_nhdsWithin_iff.mp hright
  rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
  have hmin : (p : ℝ) < min (r : ℝ) ((p : ℝ) + δ) :=
    lt_min (by exact_mod_cast hpr) (by linarith)
  obtain ⟨q, hpq, hqmin⟩ := exists_rat_btwn hmin
  have hqr : (q : ℝ) < (r : ℝ) := hqmin.trans_le (min_le_left _ _)
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2
  have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  have hq0 : 0 ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt hp0 hpqR)
  let qNN : ℝ≥0 := Real.toNNReal (q : ℝ)
  have hqNN : (qNN : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq0
  have hq_ball : qNN ∈ Metric.ball p δ := by
    rw [Metric.mem_ball]
    change dist (qNN : ℝ) (p : ℝ) < δ
    rw [Real.dist_eq, hqNN, abs_of_pos (sub_pos.mpr hpqR)]
    linarith [hqmin.trans_le (min_le_right _ _)]
  have hq_gt : qNN ∈ Set.Ioi p :=
    NNReal.coe_lt_coe.mp (by rw [hqNN]; exact hpq)
  have hq_r : qNN < r := NNReal.coe_lt_coe.mp (by rw [hqNN]; exact hqr)
  exact ⟨qNN, hq_gt, hq_r, hball hq_ball hq_gt⟩

lemma ae_exists_lt_shift (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (p : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ r : ℝ≥0, p < r → 0 < pathJump (X ω) r →
      ∃ s : ℝ≥0, p < s ∧ s < r ∧
        DLoc.eval s (X ω) < Function.leftLim (fun u => DLoc.eval u (X ω)) r := by
  have hY : IsLevyProcess T (fun ω => DLoc.shift p (X ω)) P := hX.shift p
  have hsupY := ae_runSup_pos_shift hT hX p
  have h := ae_exists_lt_leftLim_of_jump hT hY hsupY
  filter_upwards [h] with ω hω r hpr hjr
  have hrp0 : 0 < r - p := tsub_pos_of_lt hpr
  have hjp : 0 < pathJump (DLoc.shift p (X ω)) (r - p) := by
    rwa [pathJump_DLoc_shift _ hpr]
  obtain ⟨s', hs'lt, hs'val⟩ := hω (r - p) hjp
  have hval : DLoc.eval s' (DLoc.shift p (X ω)) =
      DLoc.eval (p + s') (X ω) - DLoc.eval p (X ω) := rfl
  have hlim : Function.leftLim (fun u => DLoc.eval u (DLoc.shift p (X ω))) (r - p) =
      Function.leftLim (fun u => DLoc.eval u (X ω)) r - DLoc.eval p (X ω) :=
    leftLim_DLoc_shift _ hpr
  rw [hval, hlim] at hs'val
  have hs'val' : DLoc.eval (p + s') (X ω) <
      Function.leftLim (fun u => DLoc.eval u (X ω)) r := by linarith
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s') with hs'0 | hs'pos
  · have hs'0' : s' = 0 := hs'0.symm
    have hpval : DLoc.eval p (X ω) <
        Function.leftLim (fun u => DLoc.eval u (X ω)) r := by
      simpa [hs'0'] using hs'val'
    exact exists_eval_lt_of_eval_lt_right (X ω) hpr hpval
  · refine ⟨p + s', ?_, ?_, hs'val'⟩
    · simpa using add_lt_add_right hs'pos p
    · calc p + s' < p + (r - p) := by simpa using add_lt_add_right hs'lt p
        _ = r := add_tsub_cancel_of_le hpr.le

/-- A compact-path bad covariant event for the property before a jump. -/
def BeforeBadCov (T : ℝ≥0) (n : ℕ) (p : ℚ) (g : D (T : ℝ) ℝ) : Prop :=
  let τ := coverTime T n g
  let F := BGW.Skorokhod.extendToDLoc T g
  0 < (τ : ℝ) ∧ (τ : ℝ) ≤ (T : ℝ) ∧ (p : ℝ) < (τ : ℝ) ∧
    0 < DLoc.eval τ F - Function.leftLim (fun s => DLoc.eval s F) τ ∧
    ∀ r : ℚ, (p : ℝ) < (r : ℝ) → (r : ℝ) < (τ : ℝ) →
      Function.leftLim (fun s => DLoc.eval s F) τ ≤
        DLoc.eval (Real.toNNReal (r : ℝ)) F

lemma measurable_coverTime_eval (T : ℝ≥0) (n : ℕ) :
    Measurable (fun g : D (T : ℝ) ℝ =>
      DLoc.eval (coverTime T n g) (BGW.Skorokhod.extendToDLoc T g)) :=
  DLoc.measurable_eval₂.comp
    ((BGW.Skorokhod.measurable_extendToDLoc T).prodMk (measurable_coverTime T n))

lemma measurable_coverTime_leftLim (T : ℝ≥0) (n : ℕ) :
    Measurable (fun g : D (T : ℝ) ℝ =>
      Function.leftLim (fun s => DLoc.eval s (BGW.Skorokhod.extendToDLoc T g))
        (coverTime T n g)) := by
  have h := measurable_dloc_leftLim₂.comp
    ((BGW.Skorokhod.measurable_extendToDLoc T).prodMk (measurable_coverTime T n))
  simpa [DLoc.eval, Function.comp_def] using h

lemma measurableSet_beforeBadCov (T : ℝ≥0) (n : ℕ) (p : ℚ) :
    MeasurableSet {g : D (T : ℝ) ℝ | BeforeBadCov T n p g} := by
  let τ : D (T : ℝ) ℝ → ℝ≥0 := coverTime T n
  let F : D (T : ℝ) ℝ → DLoc := BGW.Skorokhod.extendToDLoc T
  have hτR : Measurable (fun g => (τ g : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_coverTime T n)
  have hEvalτ := measurable_coverTime_eval T n
  have hLeftτ := measurable_coverTime_leftLim T n
  have hEvalRat (r : ℚ) : Measurable (fun g : D (T : ℝ) ℝ =>
      DLoc.eval (Real.toNNReal (r : ℝ)) (F g)) :=
    (DLoc.measurable_eval _).comp (BGW.Skorokhod.measurable_extendToDLoc T)
  have h1 : MeasurableSet {g : D (T : ℝ) ℝ | 0 < (τ g : ℝ)} :=
    measurableSet_lt measurable_const hτR
  have h2 : MeasurableSet {g : D (T : ℝ) ℝ | (τ g : ℝ) ≤ (T : ℝ)} :=
    measurableSet_le hτR measurable_const
  have h2' : MeasurableSet {g : D (T : ℝ) ℝ | (p : ℝ) < (τ g : ℝ)} :=
    measurableSet_lt measurable_const hτR
  have h3 : MeasurableSet {g : D (T : ℝ) ℝ |
      0 < DLoc.eval (τ g) (F g) - Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} :=
    measurableSet_lt measurable_const (hEvalτ.sub hLeftτ)
  have h4 : MeasurableSet {g : D (T : ℝ) ℝ | ∀ r : ℚ, (p : ℝ) < (r : ℝ) →
      (r : ℝ) < (τ g : ℝ) →
      Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
        DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} := by
    have hset : {g : D (T : ℝ) ℝ | ∀ r : ℚ, (p : ℝ) < (r : ℝ) →
        (r : ℝ) < (τ g : ℝ) →
        Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
          DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} =
        ⋂ r : ℚ, {g : D (T : ℝ) ℝ | (p : ℝ) < (r : ℝ) → (r : ℝ) < (τ g : ℝ) →
          Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
            DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    apply MeasurableSet.iInter
    intro r
    have hB : MeasurableSet {g : D (T : ℝ) ℝ | (τ g : ℝ) ≤ (r : ℝ)} :=
      measurableSet_le hτR measurable_const
    have hC : MeasurableSet {g : D (T : ℝ) ℝ |
        Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
          DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} :=
      measurableSet_le hLeftτ (hEvalRat r)
    by_cases hpr : (p : ℝ) < (r : ℝ)
    · have hset2 : {g : D (T : ℝ) ℝ | (p : ℝ) < (r : ℝ) → (r : ℝ) < (τ g : ℝ) →
          Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
            DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} =
          {g : D (T : ℝ) ℝ | (τ g : ℝ) ≤ (r : ℝ)} ∪
            {g : D (T : ℝ) ℝ |
              Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
                DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} := by
        ext g
        simp only [hpr, true_implies, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · intro h
          by_cases hlt : (r : ℝ) < (τ g : ℝ)
          · exact Or.inr (h hlt)
          · exact Or.inl (le_of_not_gt hlt)
        · rintro (hle | hle) hlt
          · linarith
          · exact hle
      rw [hset2]
      exact hB.union hC
    · have hset2 : {g : D (T : ℝ) ℝ | (p : ℝ) < (r : ℝ) → (r : ℝ) < (τ g : ℝ) →
          Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
            DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} = Set.univ := by
        ext g
        simp [hpr]
      rw [hset2]
      exact MeasurableSet.univ
  have hset : {g : D (T : ℝ) ℝ | BeforeBadCov T n p g} =
      {g | 0 < (τ g : ℝ)} ∩ ({g | (τ g : ℝ) ≤ (T : ℝ)} ∩
        ({g | (p : ℝ) < (τ g : ℝ)} ∩
          ({g | 0 < DLoc.eval (τ g) (F g) -
              Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} ∩
            {g | ∀ r : ℚ, (p : ℝ) < (r : ℝ) → (r : ℝ) < (τ g : ℝ) →
              Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
                DLoc.eval (Real.toNNReal (r : ℝ)) (F g)}))) := by
    ext g
    simp only [BeforeBadCov, τ, F, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [hset]
  exact h1.inter (h2.inter (h2'.inter (h3.inter h4)))

lemma ae_notMem_beforeBadCov (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (T : ℝ≥0) (n : ℕ) (p : ℚ) (hp : 0 ≤ (p : ℝ)) :
    ∀ᵐ ω ∂P, ¬ BeforeBadCov T n p (DLoc.restrict T (X ω)) := by
  let pT : ℝ≥0 := Real.toNNReal (p : ℝ)
  have hpT : (pT : ℝ) = (p : ℝ) := Real.coe_toNNReal _ hp
  have hgood := ae_exists_lt_shift hT hX pT
  filter_upwards [hgood] with ω hω hbad
  let g : D (T : ℝ) ℝ := DLoc.restrict T (X ω)
  let F := BGW.Skorokhod.extendToDLoc T g
  let τ : ℝ≥0 := coverTime T n g
  dsimp only [BeforeBadCov] at hbad
  obtain ⟨hτ0, hτT, hpτ, hjump, hpast⟩ := hbad
  have hτT' : τ ≤ T := by exact_mod_cast hτT
  have hval_τ : DLoc.eval τ F = DLoc.eval τ (X ω) := by
    have h1 : DLoc.eval τ F = g ⟨(τ : ℝ), τ.2, hτT'⟩ :=
      extendToDLoc_eval_Icc g ⟨(τ : ℝ), τ.2, hτT'⟩
    have h2 : g ⟨(τ : ℝ), τ.2, hτT'⟩ = DLoc.eval τ (X ω) := rfl
    exact h1.trans h2
  have hlim_τ : Function.leftLim (fun s => DLoc.eval s F) τ =
      Function.leftLim (fun u => DLoc.eval u (X ω)) τ := by
    have h1 : Function.leftLim (fun s => DLoc.eval s F) τ =
        Function.leftLim g ⟨(τ : ℝ), τ.2, hτT'⟩ :=
      extendToDLoc_leftLim_Icc g ⟨(τ : ℝ), τ.2, hτT'⟩
        (show (0 : ℝ) < (τ : ℝ) from hτ0)
    have h2 : Function.leftLim g ⟨(τ : ℝ), τ.2, hτT'⟩ =
        Function.leftLim (fun s => DLoc.eval s (X ω)) τ :=
      leftLim_DLoc_restrict T (X ω) ⟨(τ : ℝ), τ.2, hτT'⟩
    exact h1.trans h2
  have hjump_shift : 0 < pathJump (X ω) τ := by
    unfold pathJump
    rw [← hval_τ, ← hlim_τ]
    exact hjump
  have hpτ' : pT < τ := by
    apply NNReal.coe_lt_coe.mp
    rw [hpT]
    exact hpτ
  obtain ⟨s, hps, hsτ, hsval⟩ := hω τ hpτ' hjump_shift
  have hLlt : DLoc.eval s (X ω) < Function.leftLim (fun u => DLoc.eval u (X ω)) τ := hsval
  have hright : ∀ᶠ u : ℝ≥0 in 𝓝[>] s,
      DLoc.eval u (X ω) < Function.leftLim (fun u => DLoc.eval u (X ω)) τ := by
    have hlim : Tendsto (fun u : ℝ≥0 => DLoc.eval u (X ω)) (𝓝[>] s)
        (𝓝 (DLoc.eval s (X ω))) :=
      ((X ω).2.isRightContinuous s).tendsto
    exact hlim.eventually (Iio_mem_nhds hLlt)
  have hev : ∀ᶠ u : ℝ≥0 in 𝓝 s, u ∈ Set.Ioi s →
      DLoc.eval u (X ω) < Function.leftLim (fun u => DLoc.eval u (X ω)) τ :=
    eventually_nhdsWithin_iff.mp hright
  rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
  have hmin : (s : ℝ) < min (τ : ℝ) ((s : ℝ) + δ) := by
    exact lt_min (by exact_mod_cast hsτ) (by linarith)
  obtain ⟨q, hsq, hqmin⟩ := exists_rat_btwn hmin
  have hqτ : (q : ℝ) < (τ : ℝ) := hqmin.trans_le (min_le_left _ _)
  have hqδ : (q : ℝ) < (s : ℝ) + δ := hqmin.trans_le (min_le_right _ _)
  have hq0 : 0 ≤ (q : ℝ) := le_of_lt (by
    have : (p : ℝ) < (s : ℝ) := by rw [← hpT]; exact_mod_cast hps
    linarith)
  let qNN : ℝ≥0 := Real.toNNReal (q : ℝ)
  have hqNN : (qNN : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq0
  have hqT : (q : ℝ) ≤ (T : ℝ) := le_of_lt (lt_of_lt_of_le hqτ hτT)
  have hq_le_T : qNN ≤ T := by
    apply NNReal.coe_le_coe.mp
    rw [hqNN]
    exact hqT
  have hsqR : (s : ℝ) < (q : ℝ) := by exact_mod_cast hsq
  have hq_mem_ball : qNN ∈ Metric.ball s δ := by
    rw [Metric.mem_ball]
    change dist (qNN : ℝ) (s : ℝ) < δ
    rw [Real.dist_eq, hqNN, abs_of_pos (sub_pos.mpr hsqR)]
    linarith
  have hq_gt : qNN ∈ Set.Ioi s := by
    change s < qNN
    exact NNReal.coe_lt_coe.mp (by rw [hqNN]; exact hsq)
  have hq_lt_L := hball hq_mem_ball hq_gt
  have hval_q : DLoc.eval qNN F = DLoc.eval qNN (X ω) := by
    have h1 : DLoc.eval qNN F = g ⟨(qNN : ℝ), qNN.2, hq_le_T⟩ :=
      extendToDLoc_eval_Icc g ⟨(qNN : ℝ), qNN.2, hq_le_T⟩
    have h2 : g ⟨(qNN : ℝ), qNN.2, hq_le_T⟩ = DLoc.eval qNN (X ω) := rfl
    exact h1.trans h2
  have hqτ' : (q : ℝ) < (coverTime T n (DLoc.restrict T (X ω)) : ℝ) := by
    simpa [τ, g] using hqτ
  have hpq : (p : ℝ) < (q : ℝ) := by
    rw [← hpT]
    exact lt_trans (by exact_mod_cast hps) hsq
  have hge := hpast q hpq hqτ' 
  rw [hval_q, hlim_τ] at hge
  linarith

/-- Almost surely, the bridge takes values below `f(t-)` in every interval ending at a jump time. -/
lemma ae_bridge_before (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
      Function.leftLim f t < f t → ∀ s : unitInterval, s < t →
        ∃ q : unitInterval, s < q ∧ q < t ∧ f q < Function.leftLim f t := by
  have hpos : 0 < transitionDensity X P 1 0 := transitionDensity_one_pos hT hX hint 0
  have hcount : ∀ᵐ f : D 1 ℝ ∂Q, ∀ a : ℚ, ∀ (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1),
      ∀ p : ℚ, ∀ (_hp0 : 0 ≤ (p : ℝ)) (_hpa : (p : ℝ) < (a : ℝ)),
        ¬ ∃ n, BeforeBadCov (Real.toNNReal (a : ℝ)) n p
          (BGW.Skorokhod.restrict (show (Real.toNNReal (a : ℝ) : ℝ) ≤ 1 by
            rw [Real.coe_toNNReal _ ha0.le]; exact ha1.le) f) := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1
    · let aT : ℝ≥0 := Real.toNNReal (a : ℝ)
      have haTval : (aT : ℝ) = (a : ℝ) := Real.coe_toNNReal _ ha.1.le
      have ha0T : 0 < aT := Real.toNNReal_pos.mpr ha.1
      have ha1T : (aT : ℝ) < 1 := by rw [haTval]; exact ha.2
      have haT_le1 : (aT : ℝ) ≤ 1 := ha1T.le
      have hmain : ∀ᵐ f : D 1 ℝ ∂Q, ∀ p : ℚ, ∀ (_hp0 : 0 ≤ (p : ℝ))
          (_hpa : (p : ℝ) < (a : ℝ)),
          ¬ ∃ n, BeforeBadCov aT n p (BGW.Skorokhod.restrict haT_le1 f) := by
        refine ae_all_iff.mpr fun p => ?_
        by_cases hp : 0 ≤ (p : ℝ) ∧ (p : ℝ) < (a : ℝ)
        · let B : Set (D (aT : ℝ) ℝ) := {g | ∃ n, BeforeBadCov aT n p g}
          have hB : MeasurableSet B := by
            have hset : B = ⋃ n, {g | BeforeBadCov aT n p g} := by
              ext g
              simp [B]
            rw [hset]
            exact MeasurableSet.iUnion (fun n => measurableSet_beforeBadCov aT n p)
          have hzero : P ((fun ω => DLoc.restrict aT (X ω)) ⁻¹' B) = 0 := by
            have hset : (fun ω => DLoc.restrict aT (X ω)) ⁻¹' B =
                ⋃ n, {ω | BeforeBadCov aT n p (DLoc.restrict aT (X ω))} := by
              ext ω
              simp [B]
            rw [hset]
            exact measure_iUnion_null fun n => by
              simpa using (ae_iff.mp (ae_notMem_beforeBadCov hT hX aT n p hp.1))
          have hnot := ae_notMem_bridge_restrict hX hint hQ hpos ha0T ha1T hB hzero
          filter_upwards [hnot] with f hf hp0 hpa
          have hreq : BGW.Skorokhod.restrict ha1T.le f =
              BGW.Skorokhod.restrict haT_le1 f :=
            restrict_proof_irrel _ _ f
          simpa [B, hreq] using hf
        · exact Filter.Eventually.of_forall fun f hp0 hpa => (hp ⟨hp0, hpa⟩).elim
      filter_upwards [hmain] with f hf ha0 ha1 p hp0 hpa hBex
      have hreq : BGW.Skorokhod.restrict (show (Real.toNNReal (a : ℝ) : ℝ) ≤ 1 by
            rw [Real.coe_toNNReal _ ha0.le]; exact ha1.le) f =
          BGW.Skorokhod.restrict haT_le1 f :=
        restrict_proof_irrel _ _ f
      exact hf p hp0 hpa (by simpa [hreq, aT] using hBex)
    · exact Filter.Eventually.of_forall fun f ha0 ha1 => (ha ⟨ha0, ha1⟩).elim
  filter_upwards [hcount] with f hf t ht0 ht1 hjump s hst
  obtain ⟨a, hta, ha1⟩ := exists_rat_btwn ht1
  have ha0 : 0 < (a : ℝ) := lt_trans ht0 hta
  have hstR : (s : ℝ) < (t : ℝ) := hst
  obtain ⟨p, hsp, hpt⟩ := exists_rat_btwn hstR
  have hp0 : 0 ≤ (p : ℝ) := le_of_lt (lt_of_le_of_lt s.2.1 hsp)
  have hpa : (p : ℝ) < (a : ℝ) := lt_trans hpt hta
  let aT : ℝ≥0 := Real.toNNReal (a : ℝ)
  have haTval : (aT : ℝ) = (a : ℝ) := Real.coe_toNNReal _ ha0.le
  have haT_le1 : (aT : ℝ) ≤ 1 := by rw [haTval]; exact ha1.le
  let g : D (aT : ℝ) ℝ := BGW.Skorokhod.restrict haT_le1 f
  have hnotIn : ¬ ∃ n, BeforeBadCov aT n p g := by
    intro h
    apply hf a ha0 ha1 p hp0 hpa
    simpa only [g, aT] using h
  by_contra hno
  push Not at hno
  let tNN : ℝ≥0 := ⟨(t : ℝ), le_of_lt ht0⟩
  have tNN_val : (tNN : ℝ) = (t : ℝ) := rfl
  let tI : Set.Icc (0 : ℝ) (aT : ℝ) :=
    ⟨(tNN : ℝ), tNN.2, by rw [tNN_val, haTval]; exact hta.le⟩
  have htI_eq : (tI : ℝ) = (t : ℝ) := rfl
  have htI_pos : 0 < (tI : ℝ) := ht0
  have hlim_g : Function.leftLim g tI = Function.leftLim f t := by
    have h := leftLim_restrict_compact haT_le1 f (t := tI) htI_pos
    have hfeq : (⟨(tI : ℝ), tI.2.1, by linarith [tI.2.2]⟩ : Set.Icc (0 : ℝ) 1) = t :=
      Subtype.ext htI_eq
    simpa [g, hfeq] using h
  have hval_g : g tI = f t := by
    change f ⟨(tI : ℝ), tI.2.1, by linarith [tI.2.2]⟩ = f t
    exact congrArg f (Subtype.ext htI_eq)
  have hjump_g : 0 < g tI - Function.leftLim g tI := by
    rw [hval_g, hlim_g]
    linarith
  let F := BGW.Skorokhod.extendToDLoc aT g
  have hval_F : DLoc.eval tNN F = g tI := by
    have h := extendToDLoc_eval_Icc g tI
    have htNN : tNN = (⟨(tI : ℝ), tI.2.1⟩ : ℝ≥0) := by
      apply Subtype.ext
      rfl
    rw [htNN]
    exact h
  have hlim_F : Function.leftLim (fun s => DLoc.eval s F) tNN =
      Function.leftLim g tI := by
    have h := extendToDLoc_leftLim_Icc g tI htI_pos
    have htNN : tNN = (⟨(tI : ℝ), tI.2.1⟩ : ℝ≥0) := by
      apply Subtype.ext
      rfl
    rw [htNN]
    exact h
  have hne : DLoc.eval tNN F ≠ Function.leftLim (fun s => DLoc.eval s F) tNN := by
    rw [hval_F, hlim_F]
    exact ne_of_gt (sub_pos.mp hjump_g)
  obtain ⟨n, hn⟩ := BGW.Skorokhod.localJumpTimeCover_spec.2 F tNN htI_pos hne
  refine hnotIn ⟨n, ?_⟩
  have hτ : coverTime aT n g = tNN := by
    change (BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc aT g)).untopD 0 = tNN
    have hn' : BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc aT g) =
        WithTop.some tNN := hn
    rw [hn']
    rfl
  unfold BeforeBadCov
  dsimp only
  rw [hτ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact htI_pos
  · rw [tNN_val, haTval]
    exact hta.le
  · exact hpt
  · change 0 < DLoc.eval tNN F - Function.leftLim (fun s => DLoc.eval s F) tNN
    rw [hval_F, hlim_F]
    exact hjump_g
  · intro r hrp hrt
    have hrp' : (p : ℝ) < (r : ℝ) := hrp
    have hrt' : (r : ℝ) < (t : ℝ) := hrt
    have hr0 : 0 ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt hp0 hrp')
    have hrt_aT : (r : ℝ) < (aT : ℝ) := by
      rw [haTval]
      exact lt_trans hrt' hta
    have hrt_1 : (r : ℝ) < 1 := lt_trans hrt' ht1
    have hrT : (Real.toNNReal (r : ℝ) : ℝ≥0) ≤ aT := by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ hr0]
      exact le_of_lt hrt_aT
    have hval_r : DLoc.eval (Real.toNNReal (r : ℝ)) F =
        f ⟨(r : ℝ), hr0, le_of_lt hrt_1⟩ := by
      have h1 := extendToDLoc_eval (T := aT) g (t := Real.toNNReal (r : ℝ)) hrT
      change DLoc.eval (Real.toNNReal (r : ℝ)) F =
        g ⟨((Real.toNNReal (r : ℝ) : ℝ≥0) : ℝ), NNReal.coe_nonneg _,
          by exact_mod_cast hrT⟩ at h1
      have h2 : g ⟨((Real.toNNReal (r : ℝ) : ℝ≥0) : ℝ), NNReal.coe_nonneg _,
            by exact_mod_cast hrT⟩ =
          f ⟨(r : ℝ), hr0, le_of_lt hrt_1⟩ := by
        apply congrArg f
        apply Subtype.ext
        exact Real.coe_toNNReal _ hr0
      exact h1.trans h2
    rw [hlim_F, hval_r, hlim_g]
    let qI : unitInterval := ⟨(r : ℝ), hr0, le_of_lt hrt_1⟩
    have hq_s : s < qI := by
      change (s : ℝ) < (r : ℝ)
      exact lt_trans hsp hrp'
    have hq_t : qI < t := by
      change (r : ℝ) < (t : ℝ)
      exact hrt'
    have hno_q := hno qI hq_s hq_t
    linarith


/-! ### Free-path behaviour just before a jump: running supremum -/

lemma exists_rat_seq_right {x y : ℝ} (hxy : x < y) :
    ∃ q : ℕ → ℚ, (∀ n, x < (q n : ℝ) ∧ (q n : ℝ) < y) ∧
      Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x) := by
  have hq (n : ℕ) : ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < min y (x + 1 / (n + 1 : ℝ)) := by
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    exact exists_rat_btwn (lt_min hxy (by linarith))
  let q : ℕ → ℚ := fun n => Classical.choose (hq n)
  have hspec (n : ℕ) : x < (q n : ℝ) ∧
      (q n : ℝ) < min y (x + 1 / (n + 1 : ℝ)) := Classical.choose_spec (hq n)
  refine ⟨q, fun n => ⟨(hspec n).1, (hspec n).2.trans_le (min_le_left _ _)⟩, ?_⟩
  have hlow : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have hhigh : Tendsto (fun n : ℕ => x + 1 / (n + 1 : ℝ)) atTop (𝓝 x) := by
    simpa using hlow.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
    (fun n => le_of_lt (hspec n).1)
    (fun n => ((hspec n).2.trans_le (min_le_right _ _)).le)

lemma meas_iInf_restrict_aux (t : ℝ≥0) :
    Measurable (fun f : DLoc => ⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t f u) := by
  let _ : Nonempty (Set.Icc (0 : ℝ) (t : ℝ)) :=
    ⟨⟨0, le_rfl, by exact_mod_cast t.2⟩⟩
  have hm := BGW.Skorokhod.measurable_iInf_eval (T := (t : ℝ))
    (J := (Set.univ : Set (Set.Icc (0 : ℝ) (t : ℝ)))) Set.ordConnected_univ
  have hcomp : Measurable (fun f : DLoc =>
      ⨅ s : (Set.univ : Set (Set.Icc (0 : ℝ) (t : ℝ))), DLoc.restrict t f s) :=
    hm.comp (DLoc.measurable_restrict t)
  convert hcomp using 1
  funext f
  have hb := (isBounded_range (DLoc.restrict t f)).bddBelow
  have hb' : BddBelow (Set.range (fun s : (Set.univ : Set (Set.Icc (0 : ℝ) (t : ℝ))) =>
      DLoc.restrict t f s)) :=
    hb.mono (by rintro _ ⟨u, rfl⟩; exact ⟨u.1, rfl⟩)
  apply le_antisymm
  · exact le_ciInf fun s => ciInf_le hb s.1
  · exact le_ciInf fun u => ciInf_le hb' ⟨u, Set.mem_univ _⟩

lemma eval_le_runSup_fun (f : DLoc) {t s : ℝ≥0} (hts : t ≤ s) :
    DLoc.eval t f ≤ runSup f s :=
  le_csSup (bddAbove_image_eval f s) ⟨t, ⟨bot_le, hts⟩, rfl⟩

noncomputable def excursionSup (f : DLoc) (s : ℝ≥0) : ℝ :=
  ⨆ q : ℚ, DLoc.eval (min (Real.toNNReal (q : ℝ)) s) f

lemma bddAbove_excursionSup_terms (f : DLoc) (s : ℝ≥0) :
    BddAbove (Set.range fun q : ℚ => DLoc.eval (min (Real.toNNReal (q : ℝ)) s) f) := by
  obtain ⟨C, hC⟩ := bddAbove_range_restrict f s
  refine ⟨C, ?_⟩
  rintro _ ⟨q, rfl⟩
  have hle : min (Real.toNNReal (q : ℝ)) s ≤ s := min_le_right _ _
  let u : Set.Icc (0 : ℝ) (s : ℝ) :=
    ⟨(min (Real.toNNReal (q : ℝ)) s : ℝ), (min (Real.toNNReal (q : ℝ)) s).2,
      by exact_mod_cast hle⟩
  have hu : DLoc.restrict s f u = DLoc.eval (min (Real.toNNReal (q : ℝ)) s) f := rfl
  simpa [hu] using hC ⟨u, rfl⟩

lemma eval_le_excursionSup (f : DLoc) {t s : ℝ≥0} (hts : t ≤ s) :
    DLoc.eval t f ≤ excursionSup f s := by
  rcases lt_or_eq_of_le hts with hlt | heq
  · obtain ⟨q, hqmem, hqlim⟩ :=
      exists_rat_seq_right (show (t : ℝ) < (s : ℝ) by exact_mod_cast hlt)
    let a : ℕ → ℝ≥0 := fun n => Real.toNNReal (q n : ℝ)
    have ha_pos : ∀ n, t < a n := by
      intro n
      apply NNReal.coe_lt_coe.mp
      rw [Real.coe_toNNReal _ (by
        have := (hqmem n).1
        exact (le_of_lt (lt_of_le_of_lt t.2 this)))]
      exact (hqmem n).1
    have ha_le : ∀ n, a n ≤ s := by
      intro n
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ (by
        have := (hqmem n).1
        exact (le_of_lt (lt_of_le_of_lt t.2 this)))]
      exact le_of_lt (hqmem n).2
    have ha_coe : ∀ n, (a n : ℝ) = (q n : ℝ) := by
      intro n
      exact Real.coe_toNNReal _ (by
        have := (hqmem n).1
        exact (le_of_lt (lt_of_le_of_lt t.2 this)))
    have ha_tendsto : Tendsto a atTop (𝓝 t) := by
      rw [← NNReal.tendsto_coe]
      have hseq : (fun n : ℕ => (a n : ℝ)) = fun n => (q n : ℝ) := funext ha_coe
      rw [hseq]
      exact hqlim
    have hle_n (n : ℕ) : DLoc.eval (a n) f ≤ excursionSup f s := by
      have hmin : min (Real.toNNReal (q n : ℝ)) s = a n := min_eq_left (ha_le n)
      have hterm : DLoc.eval (a n) f =
          DLoc.eval (min (Real.toNNReal (q n : ℝ)) s) f := by rw [hmin]
      rw [hterm]
      exact le_ciSup (bddAbove_excursionSup_terms f s) (q n)
    have hwithin : Tendsto a atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha_tendsto, Eventually.of_forall ha_pos⟩
    have hlim : Tendsto (fun n : ℕ => DLoc.eval (a n) f) atTop (𝓝 (DLoc.eval t f)) := by
      have h := (f.2.isRightContinuous t).tendsto.comp hwithin
      simpa [DLoc.eval, Function.comp_def] using h
    exact le_of_tendsto' hlim hle_n
  · rw [heq]
    obtain ⟨q, hq⟩ := exists_rat_gt (s : ℝ)
    have hsq : (s : ℝ) < (q : ℝ) := hq
    have hcoe : (Real.toNNReal (q : ℝ) : ℝ) = (q : ℝ) :=
      Real.coe_toNNReal _ (le_trans s.2 hsq.le)
    have hle : s ≤ Real.toNNReal (q : ℝ) := by
      apply NNReal.coe_le_coe.mp
      calc (s : ℝ) ≤ (q : ℝ) := hsq.le
        _ = (Real.toNNReal (q : ℝ) : ℝ) := hcoe.symm
    have hmin : min (Real.toNNReal (q : ℝ)) s = s := min_eq_right hle
    have hterm : DLoc.eval s f = DLoc.eval (min (Real.toNNReal (q : ℝ)) s) f := by rw [hmin]
    rw [hterm]
    exact le_ciSup (bddAbove_excursionSup_terms f s) q

lemma le_excursionSup (f : DLoc) {s : ℝ≥0} {a : ℝ}
    (h : ∀ t ≤ s, DLoc.eval t f ≤ a) : excursionSup f s ≤ a := by
  apply ciSup_le
  intro q
  exact h (min (Real.toNNReal (q : ℝ)) s) (min_le_right _ _)

lemma excursionSup_monotone (f : DLoc) : Monotone (excursionSup f) := by
  intro s t hst
  apply ciSup_le
  intro q
  have hmin : min (Real.toNNReal (q : ℝ)) s ≤ min (Real.toNNReal (q : ℝ)) t :=
    min_le_min le_rfl hst
  exact eval_le_excursionSup f (le_trans hmin (min_le_right _ _))

lemma excursionSup_eq_runSup (f : DLoc) (s : ℝ≥0) :
    excursionSup f s = runSup f s := by
  apply le_antisymm
  · apply ciSup_le
    intro q
    exact eval_le_runSup_fun f (min_le_right _ _)
  · unfold runSup
    apply csSup_le
    · refine ⟨DLoc.eval 0 f, ?_⟩
      exact ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩
    · rintro y ⟨t, ht, rfl⟩
      exact eval_le_excursionSup f ht.2

lemma runSup_monotone_fun (f : DLoc) : Monotone (runSup f) := by
  intro s t hst
  rw [← excursionSup_eq_runSup, ← excursionSup_eq_runSup]
  exact excursionSup_monotone f hst

lemma measurable_excursionSup_eval (t : ℝ≥0) :
    Measurable (fun f : DLoc => excursionSup f t) := by
  unfold excursionSup
  exact Measurable.iSup (fun q : ℚ => DLoc.measurable_eval _)

omit [IsProbabilityMeasure P] in
lemma measurable_excursionSup_X (hX : IsLevyProcess T X P) (t : ℝ≥0) :
    Measurable (fun ω => excursionSup (X ω) t) := by
  exact (measurable_excursionSup_eval t).comp hX.measurable

lemma measurable_eval_rawFiltration {s t : ℝ≥0} (hst : t ≤ s) :
    Measurable[DLoc.rawFiltration s] (DLoc.eval t) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (DLoc.eval t) inferInstance ≤
    ⨆ r ≤ s, MeasurableSpace.comap (DLoc.eval r) inferInstance
  exact le_iSup_of_le t (le_iSup_of_le hst le_rfl)


noncomputable def excursionHSup (X : Ω → DLoc) (j : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  max 0 (1 - (j : ℝ) * (runSup (X ω) s - DLoc.eval s (X ω)))

omit [MeasurableSpace Ω] in
lemma excursionHSup_nonneg (X : Ω → DLoc) (j : ℕ) (s : ℝ≥0) (ω : Ω) :
    0 ≤ excursionHSup X j s ω := le_max_left _ _

omit [MeasurableSpace Ω] in
lemma excursionHSup_le_one (X : Ω → DLoc) (j : ℕ) (s : ℝ≥0) (ω : Ω) :
    excursionHSup X j s ω ≤ 1 := by
  have hd : 0 ≤ runSup (X ω) s - DLoc.eval s (X ω) :=
    sub_nonneg.mpr (eval_le_runSup_fun (X ω) le_rfl)
  have hmul : 0 ≤ (j : ℝ) * (runSup (X ω) s - DLoc.eval s (X ω)) :=
    mul_nonneg (Nat.cast_nonneg j) hd
  exact max_le (by norm_num) (by linarith)

omit [MeasurableSpace Ω] in
lemma excursionHSup_antitone_j (X : Ω → DLoc) {j k : ℕ} (hjk : j ≤ k) (s : ℝ≥0) (ω : Ω) :
    excursionHSup X k s ω ≤ excursionHSup X j s ω := by
  have hd : 0 ≤ runSup (X ω) s - DLoc.eval s (X ω) :=
    sub_nonneg.mpr (eval_le_runSup_fun (X ω) le_rfl)
  have hjkR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  have hmul : (j : ℝ) * (runSup (X ω) s - DLoc.eval s (X ω)) ≤
      (k : ℝ) * (runSup (X ω) s - DLoc.eval s (X ω)) :=
    mul_le_mul_of_nonneg_right hjkR hd
  exact max_le_max le_rfl (by linarith)

omit [IsProbabilityMeasure P] [MeasurableSpace Ω] in
lemma measurable_excursionHSup_adapted (X : Ω → DLoc) (j : ℕ) (s : ℝ≥0) :
    Measurable[MeasurableSpace.comap X (DLoc.rawFiltration s)] (excursionHSup X j s) := by
  let excComap : MeasurableSpace Ω := MeasurableSpace.comap X (DLoc.rawFiltration s)
  have hX' : Measurable[excComap, DLoc.rawFiltration s] X :=
    measurable_iff_comap_le.mpr le_rfl
  have hAt : ∀ t ≤ s, Measurable[excComap] (fun ω => DLoc.eval t (X ω)) := by
    intro t ht
    exact (measurable_eval_rawFiltration ht).comp hX'
  have hEval : Measurable[excComap] (fun ω => DLoc.eval s (X ω)) := hAt s le_rfl
  have hSup : Measurable[excComap] (fun ω => runSup (X ω) s) := by
    rw [show (fun ω => runSup (X ω) s) = fun ω => excursionSup (X ω) s from
      funext fun ω => (excursionSup_eq_runSup (X ω) s).symm]
    unfold excursionSup
    exact Measurable.iSup fun q : ℚ =>
      hAt (min (Real.toNNReal (q : ℝ)) s) (min_le_right _ _)
  exact measurable_const.max (measurable_const.sub (measurable_const.mul (hSup.sub hEval)))

omit [IsProbabilityMeasure P] in
lemma measurable_excursionHSup_uncurry (hX : IsLevyProcess T X P) (j : ℕ) :
    Measurable (Function.uncurry (excursionHSup X j : ℝ≥0 → Ω → ℝ)) := by
  have heval : Measurable (fun p : ℝ≥0 × Ω => DLoc.eval p.1 (X p.2)) := by
    have h := DLoc.measurable_eval₂.comp
      ((hX.measurable.comp measurable_snd).prodMk measurable_fst)
    simpa [DLoc.eval, Function.comp_def] using h
  have hSup : Measurable (fun p : ℝ≥0 × Ω => runSup (X p.2) p.1) := by
    rw [show (fun p : ℝ≥0 × Ω => runSup (X p.2) p.1) =
        fun p : ℝ≥0 × Ω => excursionSup (X p.2) p.1 from
      funext fun p => (excursionSup_eq_runSup (X p.2) p.1).symm]
    unfold excursionSup
    apply Measurable.iSup
    intro q
    have hpair : Measurable (fun p : ℝ≥0 × Ω =>
        (X p.2, min (Real.toNNReal (q : ℝ)) p.1)) :=
      (hX.measurable.comp measurable_snd).prodMk (measurable_const.min measurable_fst)
    have h := DLoc.measurable_eval₂.comp hpair
    simpa [DLoc.eval, Function.comp_def] using h
  have h : Measurable (fun p : ℝ≥0 × Ω =>
      max 0 (1 - (j : ℝ) * (runSup (X p.2) p.1 - DLoc.eval p.1 (X p.2)))) :=
    measurable_const.max
      (measurable_const.sub (measurable_const.mul (hSup.sub heval)))
  change Measurable (fun p : ℝ≥0 × Ω =>
      max 0 (1 - (j : ℝ) * (runSup (X p.2) p.1 - DLoc.eval p.1 (X p.2))))
  exact h

omit [IsProbabilityMeasure P] in
lemma measurable_excursionHSup_fixed (hX : IsLevyProcess T X P) (j : ℕ) (s : ℝ≥0) :
    Measurable (fun ω => excursionHSup X j s ω) := by
  have heval : Measurable (fun ω : Ω => DLoc.eval s (X ω)) :=
    (DLoc.measurable_eval s).comp hX.measurable
  have hSup : Measurable (fun ω : Ω => runSup (X ω) s) :=
    (measurable_runSup_eval s).comp hX.measurable
  have h : Measurable (fun ω : Ω =>
      max 0 (1 - (j : ℝ) * (runSup (X ω) s - DLoc.eval s (X ω)))) :=
    measurable_const.max
      (measurable_const.sub (measurable_const.mul (hSup.sub heval)))
  change Measurable (fun ω : Ω =>
      max 0 (1 - (j : ℝ) * (runSup (X ω) s - DLoc.eval s (X ω))))
  exact h

omit [MeasurableSpace Ω] in
lemma excursionHSup_tendsto_nhdsLT (X : Ω → DLoc) (j : ℕ) (ω : Ω) :
    ∀ t : ℝ≥0, 0 < t → ∃ l, Tendsto (fun s => excursionHSup X j s ω) (𝓝[<] t) (𝓝 l) := by
  intro t ht
  have excNeBot : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, ht⟩
  have hg : Tendsto (fun s => DLoc.eval s (X ω)) (𝓝[<] t)
      (𝓝 (Function.leftLim (fun s => DLoc.eval s (X ω)) t)) :=
    (X ω).2.tendsto_nhdsLT_leftLim t
  have hI : Tendsto (fun s => runSup (X ω) s) (𝓝[<] t)
      (𝓝 (sSup (runSup (X ω) '' Set.Iio t))) :=
    (runSup_monotone_fun (X ω)).tendsto_nhdsLT t
  let c : ℝ → ℝ := fun x => max 0 (1 - (j : ℝ) * x)
  have hc : Continuous c :=
    continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))
  have hlim : Tendsto (fun s => excursionHSup X j s ω) (𝓝[<] t)
      (𝓝 (c (sSup (runSup (X ω) '' Set.Iio t) - Function.leftLim (fun s => DLoc.eval s (X ω)) t))) := by
    have h := (hc.tendsto _).comp (hI.sub hg)
    simpa [Function.comp_def, c, excursionHSup] using h
  exact ⟨_, hlim⟩

omit [MeasurableSpace Ω] in
lemma tendsto_runSup_sub_eval (f : DLoc) {r : ℝ≥0} (hr : 0 < r)
    (hmax : ∀ s < r, DLoc.eval s f ≤ Function.leftLim (fun u => DLoc.eval u f) r) :
    Tendsto (fun s => runSup f s - DLoc.eval s f) (𝓝[<] r) (𝓝 0) := by
  have excNeBot : NeBot (𝓝[<] r) := nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, hr⟩
  have hX : Tendsto (fun s => DLoc.eval s f) (𝓝[<] r)
      (𝓝 (Function.leftLim (fun u => DLoc.eval u f) r)) :=
    f.2.tendsto_nhdsLT_leftLim r
  have hI : Tendsto (fun s => runSup f s) (𝓝[<] r)
      (𝓝 (Function.leftLim (fun u => DLoc.eval u f) r)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hX tendsto_const_nhds
      (Eventually.of_forall fun s => eval_le_runSup_fun f le_rfl)
      (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        apply csSup_le
        · refine ⟨DLoc.eval 0 f, ?_⟩
          exact ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩
        · rintro y ⟨t, ht, rfl⟩
          exact hmax t (lt_of_le_of_lt ht.2 hs))
  have hsub := hI.sub hX
  simpa only [sub_self] using hsub

omit [MeasurableSpace Ω] in
lemma leftLim_excursionHSup_eq_one (X : Ω → DLoc) (j : ℕ) (ω : Ω) {r : ℝ≥0} (hr : 0 < r)
    (hmax : ∀ s < r, DLoc.eval s (X ω) ≤ Function.leftLim (fun u => DLoc.eval u (X ω)) r) :
    Function.leftLim (fun s => excursionHSup X j s ω) r = 1 := by
  have excNeBot : NeBot (𝓝[<] r) := nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, hr⟩
  have hlim := tendsto_runSup_sub_eval (X ω) hr hmax
  let c : ℝ → ℝ := fun x => max 0 (1 - (j : ℝ) * x)
  have hc : Continuous c :=
    continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))
  have hcomp : Tendsto (fun s => excursionHSup X j s ω) (𝓝[<] r) (𝓝 (c 0)) := by
    have h := (hc.tendsto 0).comp hlim
    simpa [Function.comp_def, c, excursionHSup] using h
  have hc0 : c 0 = 1 := by simp [c]
  rw [hc0] at hcomp
  exact leftLim_eq_of_tendsto hcomp

omit [MeasurableSpace Ω] in
lemma tendsto_excursionHSup_nat (X : Ω → DLoc) (s : ℝ≥0) (ω : Ω) :
    Tendsto (fun j : ℕ => excursionHSup X j s ω) atTop
      (𝓝 (if DLoc.eval s (X ω) = runSup (X ω) s then (1 : ℝ) else 0)) := by
  set d : ℝ := runSup (X ω) s - DLoc.eval s (X ω) with hd_def
  have hd_nonneg : 0 ≤ d := sub_nonneg.mpr (eval_le_runSup_fun (X ω) le_rfl)
  by_cases hd0 : d = 0
  · have hval : (if DLoc.eval s (X ω) = runSup (X ω) s then (1 : ℝ) else 0) = 1 := by
      rw [ite_eq_left]
      exact (sub_eq_zero.mp hd0).symm
    rw [hval]
    have hfun : (fun j : ℕ => excursionHSup X j s ω) = fun _ => (1 : ℝ) := by
      funext j
      rw [excursionHSup, show runSup (X ω) s - DLoc.eval s (X ω) = d from hd_def, hd0]
      simp
    rw [hfun]
    exact tendsto_const_nhds
  · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
    have hval : (if DLoc.eval s (X ω) = runSup (X ω) s then (1 : ℝ) else 0) = 0 := by
      rw [ite_eq_right]
      exact fun h => hd0 (sub_eq_zero.mpr h.symm)
    rw [hval]
    have hbig : Tendsto (fun j : ℕ => (j : ℝ) * d) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hd_pos
    have hge : ∀ᶠ j : ℕ in atTop, (1 : ℝ) ≤ (j : ℝ) * d :=
      hbig.eventually (eventually_ge_atTop 1)
    have hfun : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (fun j : ℕ => excursionHSup X j s ω) := by
      filter_upwards [hge] with j hj
      rw [excursionHSup, show runSup (X ω) s - DLoc.eval s (X ω) = d from hd_def]
      rw [max_eq_left (by linarith : 1 - (j : ℝ) * d ≤ 0)]
    exact tendsto_const_nhds.congr' hfun

noncomputable def ramp (a x : ℝ) : ℝ :=
  max 0 (min 1 ((2 * x - a) / a))

lemma continuous_ramp (a : ℝ) : Continuous (ramp a) := by
  unfold ramp
  fun_prop

lemma ramp_nonneg (a x : ℝ) : 0 ≤ ramp a x := le_max_left _ _

lemma ramp_le_one (a x : ℝ) : ramp a x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma ramp_zero_of_le (a : ℝ) (ha : 0 < a) {x : ℝ} (hx : x ≤ a / 2) :
    ramp a x = 0 := by
  unfold ramp
  have h1 : (2 * x - a) / a ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
  rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]

lemma ramp_one_of_le (a : ℝ) (ha : 0 < a) {x : ℝ} (hx : a ≤ x) :
    ramp a x = 1 := by
  unfold ramp
  have h1 : 1 ≤ (2 * x - a) / a := by
    rw [le_div_iff₀ ha]
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

lemma ramp_tendsto_atTop (a : ℝ) (ha : 0 < a) :
    Tendsto (ramp a) atTop (𝓝 1) := by
  have hev : ramp a =ᶠ[atTop] (fun _ => (1 : ℝ)) :=
    (eventually_ge_atTop a).mono fun x hx => ramp_one_of_le a ha hx
  exact tendsto_const_nhds.congr' hev.symm

lemma measure_Ioi_lt_top_of_admissible (hT : T.Admissible) {x : ℝ} (hx : 0 < x) :
    T.π (Ioi x) ≠ ∞ := by
  let c : ℝ := min x (x ^ 2)
  have hcpos : 0 < c := lt_min hx (by positivity)
  have hmin_ge : ∀ r ∈ Ioi x, c ≤ min r (r ^ 2) := by
    intro r hr
    have h1 : x ≤ r := le_of_lt hr
    have h2 : x ^ 2 ≤ r ^ 2 := by
      have hr0 : 0 ≤ r := (lt_trans hx hr).le
      nlinarith
    exact le_min ((min_le_left x (x ^ 2)).trans h1) ((min_le_right x (x ^ 2)).trans h2)
  have hfin : ∫⁻ r, ENNReal.ofReal (min r (r ^ 2)) ∂T.π < ∞ :=
    Integrable.lintegral_lt_top hT.integrable_min
  have hconst : ∫⁻ r in Ioi x, ENNReal.ofReal c ∂T.π =
      ENNReal.ofReal c * T.π (Ioi x) := by
    rw [lintegral_const, Measure.restrict_apply_univ]
  have hle1 : ENNReal.ofReal c * T.π (Ioi x) ≤
      ∫⁻ r in Ioi x, ENNReal.ofReal (min r (r ^ 2)) ∂T.π := by
    rw [← hconst]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ENNReal.ofReal_le_ofReal (hmin_ge r hr)
  have hle2 : ∫⁻ r in Ioi x, ENNReal.ofReal (min r (r ^ 2)) ∂T.π ≤
      ∫⁻ r, ENNReal.ofReal (min r (r ^ 2)) ∂T.π :=
    setLIntegral_le_lintegral _ _
  have hlt : ENNReal.ofReal c * T.π (Ioi x) < ∞ := lt_of_le_of_lt (hle1.trans hle2) hfin
  intro htop
  rw [htop] at hlt
  have hcne : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hcpos).ne'
  have htopmul : ENNReal.ofReal c * (∞ : ℝ≥0∞) = ∞ := ENNReal.mul_top hcne
  rw [htopmul] at hlt
  exact lt_irrefl ∞ hlt

lemma ramp_lintegral_ne_top (hT : T.Admissible) {a : ℝ} (ha : 0 < a) :
    ∫⁻ r, ENNReal.ofReal (ramp a r) ∂T.π ≠ ∞ := by
  have hle : ∫⁻ r, ENNReal.ofReal (ramp a r) ∂T.π ≤
      ∫⁻ r, (Ioi (a / 2)).indicator (fun _ => (1 : ℝ≥0∞)) r ∂T.π := by
    apply lintegral_mono
    intro r
    by_cases hr : r ∈ Ioi (a / 2)
    · have h1 : ENNReal.ofReal (ramp a r) ≤ 1 :=
        ENNReal.ofReal_le_one.mpr (ramp_le_one a r)
      simpa [Set.indicator_of_mem hr] using h1
    · have h0 : ramp a r = 0 :=
        ramp_zero_of_le a ha (le_of_not_gt (by simpa [Ioi] using hr))
      simp [Set.indicator_of_notMem hr, h0]
  have hval : ∫⁻ r, (Ioi (a / 2)).indicator (fun _ => (1 : ℝ≥0∞)) r ∂T.π =
      T.π (Ioi (a / 2)) := by
    rw [lintegral_indicator_const measurableSet_Ioi (1 : ℝ≥0∞), one_mul]
  rw [hval] at hle
  exact ne_top_of_le_ne_top (measure_Ioi_lt_top_of_admissible hT (half_pos ha)) hle


lemma lintegral_ofReal_excursionHSup_limit (hX : IsLevyProcess T X P) (t : ℝ≥0) :
    Tendsto (fun j : ℕ => ∫⁻ ω, ENNReal.ofReal (excursionHSup X j t ω) ∂P) atTop
      (𝓝 (P {ω : Ω | DLoc.eval t (X ω) = runSup (X ω) t})) := by
  have hS : MeasurableSet {ω : Ω | DLoc.eval t (X ω) = runSup (X ω) t} :=
    measurableSet_eq_fun ((DLoc.measurable_eval t).comp hX.measurable)
      ((measurable_runSup_eval t).comp hX.measurable)
  have hh : ∀ j : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (excursionHSup X j t ω)) P := fun j =>
    (ENNReal.measurable_ofReal.comp (measurable_excursionHSup_fixed hX j t)).aemeasurable
  have hanti : ∀ᵐ ω ∂P, Antitone fun j : ℕ => ENNReal.ofReal (excursionHSup X j t ω) := by
    filter_upwards with ω
    intro j k hjk
    exact ENNReal.ofReal_le_ofReal (excursionHSup_antitone_j X hjk t ω)
  have h0 : (∫⁻ ω, ENNReal.ofReal (excursionHSup X 0 t ω) ∂P) ≠ ∞ := by
    have hfun : (fun ω => ENNReal.ofReal (excursionHSup X 0 t ω)) = fun _ => (1 : ℝ≥0∞) := by
      funext ω
      simp [excursionHSup]
    rw [hfun]
    simp
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ENNReal.ofReal (excursionHSup X j t ω)) atTop
      (𝓝 (({ω : Ω | DLoc.eval t (X ω) = runSup (X ω) t}).indicator
        (1 : Ω → ℝ≥0∞) ω)) := by
    filter_upwards with ω
    have hreal := tendsto_excursionHSup_nat X t ω
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hval : ENNReal.ofReal
        (if DLoc.eval t (X ω) = runSup (X ω) t then (1 : ℝ) else 0) =
        ({ω : Ω | DLoc.eval t (X ω) = runSup (X ω) t}).indicator
          (1 : Ω → ℝ≥0∞) ω := by
      by_cases hω : DLoc.eval t (X ω) = runSup (X ω) t <;>
        simp [Set.indicator, hω]
    rw [hval] at hcomp
    exact hcomp
  have hres := lintegral_tendsto_of_tendsto_of_antitone hh hanti h0 hlim
  rwa [lintegral_indicator_one hS] at hres

lemma measure_eval_eq_runSup_zero (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {t : ℝ≥0} (ht : 0 < t) :
    P {ω : Ω | DLoc.eval t (X ω) = runSup (X ω) t} = 0 := by
  have hmeas_sup : Measurable (fun ω => ⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) :=
    (measurable_iSup_restrict t).comp hX.measurable
  have hmeas_inf : Measurable (fun ω => ⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) :=
    (meas_iInf_restrict_aux t).comp hX.measurable
  have hmeas_eval : Measurable (fun ω => DLoc.eval t (X ω)) :=
    (DLoc.measurable_eval t).comp hX.measurable
  let p1 : Ω → ℝ × ℝ := fun ω =>
    ((⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u),
      (⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) - DLoc.eval t (X ω))
  let p2 : Ω → ℝ × ℝ := fun ω =>
    (DLoc.eval t (X ω) - (⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u),
      -(⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u))
  have hp1 : Measurable p1 := hmeas_sup.prodMk (hmeas_sup.sub hmeas_eval)
  have hp2 : Measurable p2 := (hmeas_eval.sub hmeas_inf).prodMk hmeas_inf.neg
  have hmap := IsLevyProcess.map_iSup_eq_map_iInf hT hX t
  have hsnd := congrArg (fun μ => μ.map Prod.snd) hmap
  have hleft : (P.map p1).map Prod.snd =
      P.map (fun ω => (⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) -
        DLoc.eval t (X ω)) := by
    rw [Measure.map_map measurable_snd hp1]
    rfl
  have hright : (P.map p2).map Prod.snd =
      P.map (fun ω => -(⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u)) := by
    rw [Measure.map_map measurable_snd hp2]
    rfl
  rw [hleft, hright] at hsnd
  have hsupEq : (fun ω => (⨆ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) -
      DLoc.eval t (X ω)) = fun ω => runSup (X ω) t - DLoc.eval t (X ω) := by
    funext ω
    rw [runSup_eq_iSup_restrict]
  rw [hsupEq] at hsnd
  have hmeas_run : Measurable (fun ω => runSup (X ω) t) :=
    (measurable_runSup_eval t).comp hX.measurable
  have hmeas_diff : Measurable (fun ω => runSup (X ω) t - DLoc.eval t (X ω)) :=
    hmeas_run.sub hmeas_eval
  have hmeas_ninf : Measurable (fun ω => -(⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u)) :=
    hmeas_inf.neg
  have hset1 : {ω : Ω | DLoc.eval t (X ω) = runSup (X ω) t} =
      {ω : Ω | runSup (X ω) t - DLoc.eval t (X ω) = 0} := by
    ext ω
    exact ⟨fun h => sub_eq_zero.mpr h.symm, fun h => (sub_eq_zero.mp h).symm⟩
  have hmap1 : P {ω : Ω | runSup (X ω) t - DLoc.eval t (X ω) = 0} =
      (P.map (fun ω => runSup (X ω) t - DLoc.eval t (X ω))) {0} := by
    simpa only [Set.preimage_singleton] using
      (Measure.map_apply hmeas_diff (measurableSet_singleton (0 : ℝ))).symm
  have hmap2 : (P.map (fun ω => runSup (X ω) t - DLoc.eval t (X ω))) {0} =
      (P.map (fun ω => -(⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u))) {0} := by
    rw [hsnd]
  have hmap3 : (P.map (fun ω => -(⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u))) {0} =
      P {ω : Ω | -(⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) = 0} := by
    simpa only [Set.preimage_singleton] using
      Measure.map_apply hmeas_ninf (measurableSet_singleton (0 : ℝ))
  rw [hset1, hmap1, hmap2, hmap3]
  have hneg := ae_exists_neg_before hT hX ht
  apply measure_mono_null ?_ (ae_iff.mp hneg)
  intro ω hω hEx
  obtain ⟨s, hs⟩ := hEx
  have hle : (⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) ≤
      DLoc.restrict t (X ω) s :=
    ciInf_le (bddBelow_range_restrict (X ω) t) s
  have h0 : (⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) = 0 := by
    have : -(⨅ u : Set.Icc (0 : ℝ) (t : ℝ), DLoc.restrict t (X ω) u) = 0 := hω
    linarith
  rw [h0] at hle
  linarith

lemma tendsto_lintegral_excursionHSup_zero (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (K : ℝ≥0) :
    Tendsto (fun j : ℕ => ∫⁻ ω,
      (∫⁻ s in Icc (0 : ℝ) (K : ℝ), ENNReal.ofReal (excursionHSup X j s.toNNReal ω)) ∂P)
      atTop (𝓝 0) := by
  let B : ℕ → ℝ → ℝ≥0∞ := fun j s =>
    ∫⁻ ω, ENNReal.ofReal (excursionHSup X j s.toNNReal ω) ∂P
  let F : ℝ → ℝ≥0∞ := fun s =>
    P {ω : Ω | DLoc.eval s.toNNReal (X ω) = runSup (X ω) s.toNNReal}
  have hmeas_f (j : ℕ) : Measurable (fun p : ℝ × Ω =>
      ENNReal.ofReal (excursionHSup X j p.1.toNNReal p.2)) := by
    have hcomp := (measurable_excursionHSup_uncurry hX j).comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
    exact ENNReal.measurable_ofReal.comp hcomp
  have hB_meas (j : ℕ) : Measurable (B j) :=
    (hmeas_f j).lintegral_prod_right
  have hswap (j : ℕ) :
      (∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ),
          ENNReal.ofReal (excursionHSup X j s.toNNReal ω)) ∂P) =
        ∫⁻ s in Icc (0 : ℝ) (K : ℝ), B j s := by
    have hcurry : Measurable (Function.uncurry fun (ω : Ω) (s : ℝ) =>
        ENNReal.ofReal (excursionHSup X j s.toNNReal ω)) := by
      have hcomp := (measurable_excursionHSup_uncurry hX j).comp
        ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
      exact ENNReal.measurable_ofReal.comp hcomp
    have hlin := lintegral_lintegral_swap
      (μ := P) (ν := volume.restrict (Icc (0 : ℝ) (K : ℝ)))
      (f := fun ω s => ENNReal.ofReal (excursionHSup X j s.toNNReal ω))
      hcurry.aemeasurable
    simpa [B] using hlin
  have hanti : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (K : ℝ))),
      Antitone fun j : ℕ => B j s := by
    filter_upwards with s
    intro j k hjk
    exact lintegral_mono fun ω =>
      ENNReal.ofReal_le_ofReal (excursionHSup_antitone_j X hjk s.toNNReal ω)
  have h0fin : (∫⁻ s in Icc (0 : ℝ) (K : ℝ), B 0 s ∂volume) ≠ ∞ := by
    have hcongr : (∫⁻ s in Icc (0 : ℝ) (K : ℝ), B 0 s ∂volume) =
        ∫⁻ s in Icc (0 : ℝ) (K : ℝ), (1 : ℝ≥0∞) ∂volume := by
      apply lintegral_congr
      intro s
      simp [B, excursionHSup]
    rw [hcongr, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    simp
  have hlim : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (K : ℝ))),
      Tendsto (fun j : ℕ => B j s) atTop (𝓝 (F s)) := by
    filter_upwards with s
    simpa [B, F] using lintegral_ofReal_excursionHSup_limit hX s.toNNReal
  have hlim_int : Tendsto (fun j : ℕ => ∫⁻ s in Icc (0 : ℝ) (K : ℝ), B j s ∂volume)
      atTop (𝓝 (∫⁻ s in Icc (0 : ℝ) (K : ℝ), F s ∂volume)) :=
    lintegral_tendsto_of_tendsto_of_antitone
      (μ := volume.restrict (Icc (0 : ℝ) (K : ℝ)))
      (fun j => (hB_meas j).aemeasurable) hanti h0fin hlim
  have hpos_ae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (K : ℝ))), (0 : ℝ) < s := by
    rw [ae_iff]
    have hset : {s : ℝ | ¬ (0 : ℝ) < s} = Iic 0 := by ext s; exact not_lt
    have hsubset : Iic (0 : ℝ) ∩ Icc (0 : ℝ) (K : ℝ) ⊆ ({0} : Set ℝ) := by
      intro s hs
      exact Set.mem_singleton_iff.mpr (le_antisymm hs.1 (Set.mem_Icc.mp hs.2).1)
    rw [hset, Measure.restrict_apply measurableSet_Iic]
    exact measure_mono_null hsubset Real.volume_singleton
  have hF_ae_zero : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (K : ℝ))), F s = 0 := by
    filter_upwards [hpos_ae] with s hs
    exact measure_eval_eq_runSup_zero hT hX (Real.toNNReal_pos.mpr hs)
  have hzero_int : (∫⁻ s in Icc (0 : ℝ) (K : ℝ), F s ∂volume) = 0 :=
    lintegral_eq_zero_of_ae_eq_zero hF_ae_zero
  rw [hzero_int] at hlim_int
  exact hlim_int.congr' (Eventually.of_forall fun j => (hswap j).symm)

/-- Almost surely, just before each jump of the process there are values above its left limit. -/
lemma pathJump_zero (f : DLoc) : pathJump f 0 = 0 := by
  unfold pathJump
  have hbot : IsBot (0 : ℝ≥0) := fun u => u.2
  rw [leftLim_eq_of_isBot hbot]
  simp

lemma ae_exists_gt_leftLim_of_jump (hT : T.Admissible) (hX : IsLevyProcess T X P) :
    ∀ᵐ ω ∂P, ∀ r : ℝ≥0, 0 < pathJump (X ω) r →
      ∃ s < r, Function.leftLim (fun u => DLoc.eval u (X ω)) r < DLoc.eval s (X ω) := by
  classical
  rw [ae_iff]
  let bad : Set Ω := {ω | ¬ ∀ r : ℝ≥0, 0 < pathJump (X ω) r →
      ∃ s < r, Function.leftLim (fun u => DLoc.eval u (X ω)) r < DLoc.eval s (X ω)}
  change P bad = 0
  let badEvent : ℕ → ℚ → Set Ω := fun K a =>
    {ω | ∃ r : Set.Ioc (0 : ℝ≥0) (K : ℝ≥0),
      (a : ℝ) < pathJump (X ω) r ∧
      ∀ s < (r : ℝ≥0),
        DLoc.eval s (X ω) ≤ Function.leftLim (fun u => DLoc.eval u (X ω)) (r : ℝ≥0)}
  have hstep : ∀ (K : ℕ) (a : ℚ), 0 < (a : ℝ) → P (badEvent K a) = 0 := by
    intro K a ha
    let b : ℝ → ℝ := ramp (a : ℝ)
    have hbcont : Continuous b := continuous_ramp (a : ℝ)
    have hbnonneg : ∀ x, 0 ≤ b x := ramp_nonneg (a : ℝ)
    have hbzero : ∀ x ≤ (a : ℝ) / 2, b x = 0 := fun x hx => ramp_zero_of_le (a : ℝ) ha hx
    have hblim : Tendsto b atTop (𝓝 1) := ramp_tendsto_atTop (a : ℝ) ha
    have hex (j : ℕ) := exists_measurable_ge_tsum_jump hT hX hbcont hbnonneg
      (show (0 : ℝ) < (a : ℝ) / 2 by positivity) hbzero hblim
      (H := excursionHSup X j) (M := 1)
      (fun s ω => excursionHSup_nonneg X j s ω)
      (fun s ω => excursionHSup_le_one X j s ω)
      (measurable_excursionHSup_uncurry hX j)
      (fun s => measurable_excursionHSup_adapted X j s)
      (fun ω => excursionHSup_tendsto_nhdsLT X j ω) (K : ℝ≥0)
    let J : ℕ → Ω → ℝ≥0∞ := fun j => Classical.choose (hex j)
    have hJ_meas (j : ℕ) : Measurable (J j) := (Classical.choose_spec (hex j)).1
    have hJ_dom (j : ℕ) : ∀ᵐ ω ∂P,
        (∑' r : Set.Ioc (0 : ℝ≥0) (K : ℝ≥0),
          ENNReal.ofReal (Function.leftLim (fun s => excursionHSup X j s ω) r *
            b (DLoc.eval r (X ω) - Function.leftLim (fun s => DLoc.eval s (X ω)) r)))
          ≤ J j ω := (Classical.choose_spec (hex j)).2.1
    have hJ_bound (j : ℕ) : ∫⁻ ω, J j ω ∂P ≤
        (∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ),
            ENNReal.ofReal (excursionHSup X j s.toNNReal ω)) ∂P) *
          ∫⁻ r, ENNReal.ofReal (b r) ∂T.π := (Classical.choose_spec (hex j)).2.2
    let Ndom : ℕ → Set Ω := fun j =>
      toMeasurable P {ω | ¬ (∑' r : Set.Ioc (0 : ℝ≥0) (K : ℝ≥0),
        ENNReal.ofReal (Function.leftLim (fun s => excursionHSup X j s ω) r *
          b (DLoc.eval r (X ω) - Function.leftLim (fun s => DLoc.eval s (X ω)) r))
        ≤ J j ω)}
    have hNdom_meas (j : ℕ) : MeasurableSet (Ndom j) :=
      measurableSet_toMeasurable P _
    have hNdom_null (j : ℕ) : P (Ndom j) = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp (hJ_dom j)
    have hNdom_sub (j : ℕ) :
        {ω | ¬ (∑' r : Set.Ioc (0 : ℝ≥0) (K : ℝ≥0),
          ENNReal.ofReal (Function.leftLim (fun s => excursionHSup X j s ω) r *
            b (DLoc.eval r (X ω) - Function.leftLim (fun s => DLoc.eval s (X ω)) r))
          ≤ J j ω)} ⊆ Ndom j := subset_toMeasurable P _
    let BadKA : Set Ω := ⋂ j : ℕ, ({ω | (1 : ℝ≥0∞) ≤ J j ω} ∪ Ndom j)
    have hsub : badEvent K a ⊆ BadKA := by
      intro ω hω
      simp only [BadKA, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
      intro j
      by_cases hN : ω ∈ Ndom j
      · exact Or.inr hN
      · left
        have hdom : (∑' r : Set.Ioc (0 : ℝ≥0) (K : ℝ≥0),
            ENNReal.ofReal (Function.leftLim (fun s => excursionHSup X j s ω) r *
              b (DLoc.eval r (X ω) - Function.leftLim (fun s => DLoc.eval s (X ω)) r)))
            ≤ J j ω := by
          by_contra hlt
          exact hN (hNdom_sub j hlt)
        rcases hω with ⟨r, hajump, hmax⟩
        have hrpos : (0 : ℝ≥0) < (r : ℝ≥0) := r.2.1
        have hleftH : Function.leftLim (fun s => excursionHSup X j s ω) (r : ℝ≥0) = 1 :=
          leftLim_excursionHSup_eq_one X j ω hrpos hmax
        have hb1 : b (DLoc.eval (r : ℝ≥0) (X ω) -
            Function.leftLim (fun s => DLoc.eval s (X ω)) (r : ℝ≥0)) = 1 := by
          rw [← pathJump]
          exact ramp_one_of_le (a : ℝ) ha (le_of_lt hajump)
        have hterm : ENNReal.ofReal
            (Function.leftLim (fun s => excursionHSup X j s ω) (r : ℝ≥0) *
              b (DLoc.eval (r : ℝ≥0) (X ω) -
                Function.leftLim (fun s => DLoc.eval s (X ω)) (r : ℝ≥0))) = 1 := by
          rw [hleftH, hb1]
          simp
        have hle := ENNReal.le_tsum
          (f := fun r' : Set.Ioc (0 : ℝ≥0) (K : ℝ≥0) =>
            ENNReal.ofReal (Function.leftLim (fun s => excursionHSup X j s ω) r' *
              b (DLoc.eval r' (X ω) -
                Function.leftLim (fun s => DLoc.eval s (X ω)) r'))) r
        rw [hterm] at hle
        exact le_trans hle hdom
    have hP_bad_le (j : ℕ) : P BadKA ≤ ∫⁻ ω, J j ω ∂P := by
      have hmeasS : MeasurableSet {ω : Ω | (1 : ℝ≥0∞) ≤ J j ω} :=
        measurableSet_le measurable_const (hJ_meas j)
      calc
        P BadKA ≤ P ({ω : Ω | (1 : ℝ≥0∞) ≤ J j ω} ∪ Ndom j) :=
          measure_mono (Set.iInter_subset _ j)
        _ ≤ P {ω : Ω | (1 : ℝ≥0∞) ≤ J j ω} + P (Ndom j) := measure_union_le _ _
        _ = P {ω : Ω | (1 : ℝ≥0∞) ≤ J j ω} := by rw [hNdom_null j, add_zero]
        _ = ∫⁻ ω, ({ω : Ω | (1 : ℝ≥0∞) ≤ J j ω}).indicator (1 : Ω → ℝ≥0∞) ω ∂P :=
          (lintegral_indicator_one hmeasS).symm
        _ ≤ ∫⁻ ω, J j ω ∂P := by
          apply lintegral_mono
          intro ω
          by_cases hω : (1 : ℝ≥0∞) ≤ J j ω
          · have hmem : ω ∈ {ω : Ω | (1 : ℝ≥0∞) ≤ J j ω} := hω
            rw [Set.indicator_of_mem hmem]
            exact hω
          · have hnot : ω ∉ {ω : Ω | (1 : ℝ≥0∞) ≤ J j ω} := hω
            rw [Set.indicator_of_notMem hnot]
            exact bot_le
    have hA_tendsto : Tendsto (fun j : ℕ =>
        ∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ),
          ENNReal.ofReal (excursionHSup X j s.toNNReal ω)) ∂P) atTop (𝓝 0) :=
      tendsto_lintegral_excursionHSup_zero hT hX (K : ℝ≥0)
    have hCtop : ∫⁻ r, ENNReal.ofReal (b r) ∂T.π ≠ ∞ :=
      ramp_lintegral_ne_top hT ha
    have hprod_tendsto : Tendsto (fun j : ℕ =>
        (∫⁻ ω, (∫⁻ s in Icc (0 : ℝ) (K : ℝ),
          ENNReal.ofReal (excursionHSup X j s.toNNReal ω)) ∂P) *
        ∫⁻ r, ENNReal.ofReal (b r) ∂T.π) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.mul_const hA_tendsto (Or.inr hCtop)
      simpa using h
    have hBadKA_zero : P BadKA = 0 := by
      have hle0 : P BadKA ≤ 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds hprod_tendsto
          (fun j => le_trans (hP_bad_le j) (hJ_bound j))
      exact le_antisymm hle0 bot_le
    exact measure_mono_null hsub hBadKA_zero
  have hbad_sub : bad ⊆ ⋃ K : ℕ, ⋃ a : {a : ℚ // 0 < (a : ℝ)}, badEvent K a := by
    intro ω hω
    simp only [bad, Set.mem_ofPred_eq] at hω
    push Not at hω
    rcases hω with ⟨r, hjr, hmax⟩
    have hr0 : r ≠ 0 := by
      intro hzero
      subst r
      rw [pathJump_zero (X ω)] at hjr
      exact lt_irrefl 0 hjr
    have hrpos : 0 < r := lt_of_le_of_ne bot_le (Ne.symm hr0)
    obtain ⟨K, hKr⟩ : ∃ K : ℕ, r ≤ (K : ℝ≥0) := by
      refine ⟨⌈(r : ℝ)⌉₊, ?_⟩
      have h : (r : ℝ) ≤ (⌈(r : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      exact_mod_cast h
    obtain ⟨a, ha0, haj⟩ := exists_rat_btwn hjr
    refine Set.mem_iUnion.mpr ⟨K, Set.mem_iUnion.mpr ⟨⟨a, ha0⟩, ?_⟩⟩
    exact ⟨⟨r, hrpos, hKr⟩, haj, hmax⟩
  have hnull : P (⋃ K : ℕ, ⋃ a : {a : ℚ // 0 < (a : ℝ)}, badEvent K a) = 0 := by
    apply measure_iUnion_null
    intro K
    apply measure_iUnion_null
    intro a
    exact hstep K a a.2
  exact measure_mono_null hbad_sub hnull



/-! ### Fixed-time continuity of the free process -/

lemma ae_leftLim_eq_eval_fixed (_hT : T.Admissible) (hX : IsLevyProcess T X P)
    {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, Function.leftLim (fun u => DLoc.eval u (X ω)) t = DLoc.eval t (X ω) := by
  let u : ℕ → ℝ≥0 := fun n => t / ((n : ℝ≥0) + 1)
  have hu_pos : ∀ n, 0 < u n := by intro n; dsimp [u]; positivity
  have hu_le : ∀ n, u n ≤ t := by
    intro n
    dsimp [u]
    exact div_le_self t.2 (by simp)
  have hu_tendsto_real : Tendsto (fun n : ℕ => (u n : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (t : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((t : ℝ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [u, div_eq_mul_inv, mul_one] using h
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simpa using hu_tendsto_real
  have htminus_tendsto_real : Tendsto (fun n : ℕ => ((t - u n : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    have hfun : (fun n : ℕ => ((t - u n : ℝ≥0) : ℝ)) =
        fun n => (t : ℝ) - (u n : ℝ) := by
      funext n
      exact NNReal.coe_sub (hu_le n)
    rw [hfun]
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub hu_tendsto_real
  have htminus_tendsto : Tendsto (fun n : ℕ => t - u n) atTop (𝓝 t) := by
    rw [← NNReal.tendsto_coe]
    simpa using htminus_tendsto_real
  have htminus_within : Tendsto (fun n : ℕ => t - u n) atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨htminus_tendsto, Eventually.of_forall fun n => tsub_lt_self ht (hu_pos n)⟩
  have hu_within : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_tendsto, Eventually.of_forall hu_pos⟩
  let Z : ℕ → Ω → ℝ := fun n ω =>
    DLoc.eval t (X ω) - DLoc.eval (t - u n) (X ω)
  let Y : ℕ → Ω → ℝ := fun n ω => (X ω).1 (u n)
  have hZY (n : ℕ) : P.map (Z n) = P.map (Y n) := by
    have hstat := (hX.stationary (t - u n) (u n)).map_eq
    have hsum : (t - u n) + u n = t := tsub_add_cancel_of_le (hu_le n)
    simpa [Z, Y, DLoc.eval, hsum] using hstat
  have hYmeas (n : ℕ) : Measurable (Y n) :=
    (DLoc.measurable_eval (u n)).comp hX.measurable
  have hZmeas (n : ℕ) : Measurable (Z n) :=
    ((DLoc.measurable_eval t).comp hX.measurable).sub
      ((DLoc.measurable_eval (t - u n)).comp hX.measurable)
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 0) := by
    filter_upwards [hX.start] with ω h0
    have hlim := ((X ω).2.isRightContinuous 0).tendsto.comp hu_within
    have hzero : (X ω).1 0 = 0 := h0
    simpa [Y, Function.comp_def, hzero] using hlim
  have hY_im : TendstoInMeasure P Y atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hYmeas n).aestronglyMeasurable) hY_ae
  have hZ_im_zero : TendstoInMeasure P Z atTop (fun _ => (0 : ℝ)) := by
    intro ε hε
    have hYε := hY_im ε hε
    have hset : MeasurableSet {y : ℝ | ε ≤ edist y (0 : ℝ)} :=
      measurableSet_le measurable_const measurable_edist_left
    have hEq (n : ℕ) : P {ω | ε ≤ edist (Z n ω) (0 : ℝ)} =
        P {ω | ε ≤ edist (Y n ω) (0 : ℝ)} := by
      rw [show {ω : Ω | ε ≤ edist (Z n ω) (0 : ℝ)} =
            (Z n) ⁻¹' {y : ℝ | ε ≤ edist y (0 : ℝ)} from rfl,
          show {ω : Ω | ε ≤ edist (Y n ω) (0 : ℝ)} =
            (Y n) ⁻¹' {y : ℝ | ε ≤ edist y (0 : ℝ)} from rfl,
          ← Measure.map_apply (hZmeas n) hset, ← Measure.map_apply (hYmeas n) hset, hZY n]
    have hfun : (fun n : ℕ => P {ω | ε ≤ edist (Z n ω) (0 : ℝ)}) =
        fun n => P {ω | ε ≤ edist (Y n ω) (0 : ℝ)} := funext hEq
    rw [hfun]
    exact hYε
  have hZ_ae : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop
      (𝓝 (DLoc.eval t (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) t)) := by
    filter_upwards with ω
    have hlim := ((X ω).2.tendsto_nhdsLT_leftLim t).comp htminus_within
    exact (tendsto_const_nhds (x := DLoc.eval t (X ω))).sub hlim
  have hZ_im : TendstoInMeasure P Z atTop
      (fun ω => DLoc.eval t (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) t) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hZmeas n).aestronglyMeasurable) hZ_ae
  have hzero_ae : (fun _ : Ω => (0 : ℝ)) =ᵐ[P]
      fun ω => DLoc.eval t (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) t :=
    tendstoInMeasure_ae_unique hZ_im_zero hZ_im
  filter_upwards [hzero_ae] with ω hω
  have hsub : DLoc.eval t (X ω) - Function.leftLim (fun u => DLoc.eval u (X ω)) t = 0 := hω.symm
  exact (sub_eq_zero.mp hsub).symm

/-! ### The free path just after a jump -/

lemma tendsto_leftLim_nhdsGT {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {g : α → ℝ} {a : α} (h : Tendsto g (𝓝[>] a) (𝓝 (g a))) :
    Tendsto (Function.leftLim g) (𝓝[>] a) (𝓝 (g a)) := by
  apply (closed_nhds_basis (g a)).tendsto_right_iff.2
  rintro S ⟨hS, hclosed⟩
  rcases eq_or_neBot (𝓝[>] a) with hbot | hne
  · simp [hbot]
  obtain ⟨b, hb⟩ : (Set.Ioi a).Nonempty :=
    Filter.nonempty_of_mem (self_mem_nhdsWithin : Set.Ioi a ∈ 𝓝[>] a)
  obtain ⟨c, hac, hc⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hb).mp (h.eventually hS)
  filter_upwards [Ioo_mem_nhdsGT hac] with x hx
  apply hclosed.mem_of_mapClusterPt (mapClusterPt_leftLim g x)
  filter_upwards [Ioo_mem_nhdsLE_of_mem hx] with y hy using hc hy

lemma leftLim_reverseIncrements {a : ℝ} (ha : 0 ≤ a) (f : D a ℝ)
    {u : Set.Icc (0 : ℝ) a} (hu : 0 < (u : ℝ)) :
    Function.leftLim (reverseIncrements ha f) u =
      f ⟨a, ha, le_rfl⟩ - f ⟨a - (u : ℝ), by linarith [u.2.2], by linarith [u.2.1]⟩ := by
  let t : Set.Icc (0 : ℝ) a :=
    ⟨a - (u : ℝ), by linarith [u.2.2], by linarith [u.2.1]⟩
  have hne : NeBot (𝓝[<] u) :=
    nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) a) ⟨⟨0, le_rfl, ha⟩, hu⟩
  let ψ : Set.Icc (0 : ℝ) a → Set.Icc (0 : ℝ) a := fun w =>
    ⟨a - (w : ℝ), by linarith [w.2.2], by linarith [w.2.1]⟩
  have hψt : ψ u = t := Subtype.ext rfl
  have hψ_within : Tendsto ψ (𝓝[<] u) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous ψ :=
        Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
      have h := hc.tendsto u
      rw [hψt] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      change (ψ w : ℝ) > (t : ℝ)
      change (w : ℝ) < (u : ℝ) at hw
      change a - (w : ℝ) > a - (u : ℝ)
      linarith
  have hright : Tendsto (fun z : Set.Icc (0 : ℝ) a => f z) (𝓝[>] t) (𝓝 (f t)) :=
    ((isCadlag f).isRightContinuous t).tendsto
  have hleftLim : Tendsto (fun w : Set.Icc (0 : ℝ) a => Function.leftLim f (ψ w))
      (𝓝[<] u) (𝓝 (f t)) := by
    have h := (tendsto_leftLim_nhdsGT hright).comp hψ_within
    simpa [Function.comp_def, hψt] using h
  have hlim : Tendsto (fun w : Set.Icc (0 : ℝ) a => reverseIncrements ha f w)
      (𝓝[<] u) (𝓝 (f ⟨a, ha, le_rfl⟩ - f t)) := by
    have h := (tendsto_const_nhds (x := f ⟨a, ha, le_rfl⟩)).sub hleftLim
    refine h.congr' ?_
    filter_upwards with w
    rfl
  exact leftLim_eq_of_tendsto hlim

lemma exists_coverTime_eq {T : ℝ≥0} {g : D (T : ℝ) ℝ} {u : Set.Icc (0 : ℝ) (T : ℝ)}
    (hu : 0 < (u : ℝ)) (hne : g u ≠ Function.leftLim g u) :
    ∃ n, coverTime T n g = ⟨(u : ℝ), u.2.1⟩ := by
  let F := BGW.Skorokhod.extendToDLoc T g
  have heval : DLoc.eval ⟨(u : ℝ), u.2.1⟩ F = g u :=
    extendToDLoc_eval_Icc g u
  have hlim : Function.leftLim (fun s => DLoc.eval s F) ⟨(u : ℝ), u.2.1⟩ =
      Function.leftLim g u :=
    extendToDLoc_leftLim_Icc g u hu
  have hne' : DLoc.eval ⟨(u : ℝ), u.2.1⟩ F ≠
      Function.leftLim (fun s => DLoc.eval s F) ⟨(u : ℝ), u.2.1⟩ := by
    rw [heval, hlim]
    exact hne
  obtain ⟨n, hn⟩ := BGW.Skorokhod.localJumpTimeCover_spec.2 F ⟨(u : ℝ), u.2.1⟩ hu hne'
  refine ⟨n, ?_⟩
  change (BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g)).untopD 0 =
    ⟨(u : ℝ), u.2.1⟩
  rw [hn]
  rfl

lemma exists_eval_gt_of_eval_gt_right (f : DLoc) {p r : ℝ≥0} (hpr : p < r) {L : ℝ}
    (hpL : L < DLoc.eval p f) :
    ∃ s : ℝ≥0, p < s ∧ s < r ∧ L < DLoc.eval s f := by
  have hright : ∀ᶠ u : ℝ≥0 in 𝓝[>] p, L < DLoc.eval u f := by
    have hlim := (f.2.isRightContinuous p).tendsto
    exact hlim.eventually (Ioi_mem_nhds hpL)
  have hev : ∀ᶠ u : ℝ≥0 in 𝓝 p, u ∈ Set.Ioi p → L < DLoc.eval u f :=
    eventually_nhdsWithin_iff.mp hright
  rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
  have hmin : (p : ℝ) < min (r : ℝ) ((p : ℝ) + δ) :=
    lt_min (by exact_mod_cast hpr) (by linarith)
  obtain ⟨q, hpq, hqmin⟩ := exists_rat_btwn hmin
  have hqr : (q : ℝ) < (r : ℝ) := hqmin.trans_le (min_le_left _ _)
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2
  have hpqR : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
  have hq0 : 0 ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt hp0 hpqR)
  let qNN : ℝ≥0 := Real.toNNReal (q : ℝ)
  have hqNN : (qNN : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq0
  have hq_ball : qNN ∈ Metric.ball p δ := by
    rw [Metric.mem_ball]
    change dist (qNN : ℝ) (p : ℝ) < δ
    rw [Real.dist_eq, hqNN, abs_of_pos (sub_pos.mpr hpqR)]
    linarith [hqmin.trans_le (min_le_right _ _)]
  have hq_gt : qNN ∈ Set.Ioi p :=
    NNReal.coe_lt_coe.mp (by rw [hqNN]; exact hpq)
  have hq_r : qNN < r := NNReal.coe_lt_coe.mp (by rw [hqNN]; exact hqr)
  exact ⟨qNN, hq_gt, hq_r, hball hq_ball hq_gt⟩

lemma ae_exists_gt_shift (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (p : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ r : ℝ≥0, p < r → 0 < pathJump (X ω) r →
      ∃ s : ℝ≥0, p < s ∧ s < r ∧
        Function.leftLim (fun u => DLoc.eval u (X ω)) r < DLoc.eval s (X ω) := by
  have hY : IsLevyProcess T (fun ω => DLoc.shift p (X ω)) P := hX.shift p
  have h := ae_exists_gt_leftLim_of_jump hT hY
  filter_upwards [h] with ω hω r hpr hjr
  have hjp : 0 < pathJump (DLoc.shift p (X ω)) (r - p) := by
    rwa [pathJump_DLoc_shift _ hpr]
  obtain ⟨s', hs'lt, hs'val⟩ := hω (r - p) hjp
  have hval : DLoc.eval s' (DLoc.shift p (X ω)) =
      DLoc.eval (p + s') (X ω) - DLoc.eval p (X ω) := rfl
  have hlim : Function.leftLim (fun u => DLoc.eval u (DLoc.shift p (X ω))) (r - p) =
      Function.leftLim (fun u => DLoc.eval u (X ω)) r - DLoc.eval p (X ω) :=
    leftLim_DLoc_shift _ hpr
  rw [hval, hlim] at hs'val
  have hs'val' : Function.leftLim (fun u => DLoc.eval u (X ω)) r <
      DLoc.eval (p + s') (X ω) := by linarith
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ s') with hs'0 | hs'pos
  · have hs'0' : s' = 0 := hs'0.symm
    have hpval : Function.leftLim (fun u => DLoc.eval u (X ω)) r < DLoc.eval p (X ω) := by
      simpa [hs'0'] using hs'val'
    exact exists_eval_gt_of_eval_gt_right (X ω) hpr hpval
  · refine ⟨p + s', ?_, ?_, hs'val'⟩
    · simpa using add_lt_add_right hs'pos p
    · calc p + s' < p + (r - p) := by simpa using add_lt_add_right hs'lt p
        _ = r := add_tsub_cancel_of_le hpr.le

def SupBeforeBadCov (T : ℝ≥0) (n : ℕ) (p : ℚ) (g : D (T : ℝ) ℝ) : Prop :=
  let τ := coverTime T n g
  let F := BGW.Skorokhod.extendToDLoc T g
  0 < (τ : ℝ) ∧ (τ : ℝ) ≤ (T : ℝ) ∧ (p : ℝ) < (τ : ℝ) ∧
    0 < DLoc.eval τ F - Function.leftLim (fun s => DLoc.eval s F) τ ∧
    ∀ r : ℚ, (p : ℝ) < (r : ℝ) → (r : ℝ) < (τ : ℝ) →
      DLoc.eval (Real.toNNReal (r : ℝ)) F ≤
        Function.leftLim (fun s => DLoc.eval s F) τ

lemma measurableSet_supBeforeBadCov (T : ℝ≥0) (n : ℕ) (p : ℚ) :
    MeasurableSet {g : D (T : ℝ) ℝ | SupBeforeBadCov T n p g} := by
  let τ : D (T : ℝ) ℝ → ℝ≥0 := coverTime T n
  let F : D (T : ℝ) ℝ → DLoc := BGW.Skorokhod.extendToDLoc T
  have hτR : Measurable (fun g => (τ g : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_coverTime T n)
  have hEvalτ := measurable_coverTime_eval T n
  have hLeftτ := measurable_coverTime_leftLim T n
  have hEvalRat (r : ℚ) : Measurable (fun g : D (T : ℝ) ℝ =>
      DLoc.eval (Real.toNNReal (r : ℝ)) (F g)) :=
    (DLoc.measurable_eval _).comp (BGW.Skorokhod.measurable_extendToDLoc T)
  have h1 : MeasurableSet {g : D (T : ℝ) ℝ | 0 < (τ g : ℝ)} :=
    measurableSet_lt measurable_const hτR
  have h2 : MeasurableSet {g : D (T : ℝ) ℝ | (τ g : ℝ) ≤ (T : ℝ)} :=
    measurableSet_le hτR measurable_const
  have h2' : MeasurableSet {g : D (T : ℝ) ℝ | (p : ℝ) < (τ g : ℝ)} :=
    measurableSet_lt measurable_const hτR
  have h3 : MeasurableSet {g : D (T : ℝ) ℝ |
      0 < DLoc.eval (τ g) (F g) - Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} :=
    measurableSet_lt measurable_const (hEvalτ.sub hLeftτ)
  have h4 : MeasurableSet {g : D (T : ℝ) ℝ | ∀ r : ℚ, (p : ℝ) < (r : ℝ) →
      (r : ℝ) < (τ g : ℝ) →
      DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≤
        Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} := by
    have hset : {g : D (T : ℝ) ℝ | ∀ r : ℚ, (p : ℝ) < (r : ℝ) →
        (r : ℝ) < (τ g : ℝ) →
        DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≤
          Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} =
        ⋂ r : ℚ, {g : D (T : ℝ) ℝ | (p : ℝ) < (r : ℝ) → (r : ℝ) < (τ g : ℝ) →
          DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≤
            Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    apply MeasurableSet.iInter
    intro r
    have hB : MeasurableSet {g : D (T : ℝ) ℝ | (τ g : ℝ) ≤ (r : ℝ)} :=
      measurableSet_le hτR measurable_const
    have hC : MeasurableSet {g : D (T : ℝ) ℝ |
        DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≤
          Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} :=
      measurableSet_le (hEvalRat r) hLeftτ
    by_cases hpr : (p : ℝ) < (r : ℝ)
    · have hset2 : {g : D (T : ℝ) ℝ | (p : ℝ) < (r : ℝ) → (r : ℝ) < (τ g : ℝ) →
          DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≤
            Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} =
          {g : D (T : ℝ) ℝ | (τ g : ℝ) ≤ (r : ℝ)} ∪
            {g : D (T : ℝ) ℝ |
              DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≤
                Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} := by
        ext g
        simp only [hpr, true_implies, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · intro h
          by_cases hlt : (r : ℝ) < (τ g : ℝ)
          · exact Or.inr (h hlt)
          · exact Or.inl (le_of_not_gt hlt)
        · rintro (hle | hle) hlt
          · linarith
          · exact hle
      rw [hset2]
      exact hB.union hC
    · have hset2 : {g : D (T : ℝ) ℝ | (p : ℝ) < (r : ℝ) → (r : ℝ) < (τ g : ℝ) →
          DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≤
            Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} = Set.univ := by
        ext g
        simp [hpr]
      rw [hset2]
      exact MeasurableSet.univ
  have hset : {g : D (T : ℝ) ℝ | SupBeforeBadCov T n p g} =
      {g | 0 < (τ g : ℝ)} ∩ ({g | (τ g : ℝ) ≤ (T : ℝ)} ∩
        ({g | (p : ℝ) < (τ g : ℝ)} ∩
          ({g | 0 < DLoc.eval (τ g) (F g) -
              Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} ∩
            {g | ∀ r : ℚ, (p : ℝ) < (r : ℝ) → (r : ℝ) < (τ g : ℝ) →
              DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≤
                Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)}))) := by
    ext g
    simp only [SupBeforeBadCov, τ, F, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [hset]
  exact h1.inter (h2.inter (h2'.inter (h3.inter h4)))

lemma ae_notMem_supBeforeBadCov (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (T : ℝ≥0) (n : ℕ) (p : ℚ) (hp : 0 ≤ (p : ℝ)) :
    ∀ᵐ ω ∂P, ¬ SupBeforeBadCov T n p (DLoc.restrict T (X ω)) := by
  let pT : ℝ≥0 := Real.toNNReal (p : ℝ)
  have hpT : (pT : ℝ) = (p : ℝ) := Real.coe_toNNReal _ hp
  have hgood := ae_exists_gt_shift hT hX pT
  filter_upwards [hgood] with ω hω hbad
  let g : D (T : ℝ) ℝ := DLoc.restrict T (X ω)
  let F := BGW.Skorokhod.extendToDLoc T g
  let τ : ℝ≥0 := coverTime T n g
  dsimp only [SupBeforeBadCov] at hbad
  obtain ⟨hτ0, hτT, hpτ, hjump, hpast⟩ := hbad
  have hτT' : τ ≤ T := by exact_mod_cast hτT
  have hval_τ : DLoc.eval τ F = DLoc.eval τ (X ω) := by
    have h1 : DLoc.eval τ F = g ⟨(τ : ℝ), τ.2, hτT'⟩ :=
      extendToDLoc_eval_Icc g ⟨(τ : ℝ), τ.2, hτT'⟩
    exact h1.trans rfl
  have hlim_τ : Function.leftLim (fun s => DLoc.eval s F) τ =
      Function.leftLim (fun u => DLoc.eval u (X ω)) τ := by
    have h1 : Function.leftLim (fun s => DLoc.eval s F) τ =
        Function.leftLim g ⟨(τ : ℝ), τ.2, hτT'⟩ :=
      extendToDLoc_leftLim_Icc g ⟨(τ : ℝ), τ.2, hτT'⟩
        (show (0 : ℝ) < (τ : ℝ) from hτ0)
    exact h1.trans (leftLim_DLoc_restrict T (X ω) ⟨(τ : ℝ), τ.2, hτT'⟩)
  have hjump_shift : 0 < pathJump (X ω) τ := by
    unfold pathJump
    rw [← hval_τ, ← hlim_τ]
    exact hjump
  have hpτ' : pT < τ := by
    apply NNReal.coe_lt_coe.mp
    rw [hpT]
    exact hpτ
  obtain ⟨s, hps, hsτ, hsval⟩ := hω τ hpτ' hjump_shift
  have hLlt : Function.leftLim (fun u => DLoc.eval u (X ω)) τ < DLoc.eval s (X ω) := hsval
  have hright : ∀ᶠ u : ℝ≥0 in 𝓝[>] s,
      Function.leftLim (fun u => DLoc.eval u (X ω)) τ < DLoc.eval u (X ω) := by
    have hlim := ((X ω).2.isRightContinuous s).tendsto
    exact hlim.eventually (Ioi_mem_nhds hLlt)
  have hev : ∀ᶠ u : ℝ≥0 in 𝓝 s, u ∈ Set.Ioi s →
      Function.leftLim (fun u => DLoc.eval u (X ω)) τ < DLoc.eval u (X ω) :=
    eventually_nhdsWithin_iff.mp hright
  rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
  have hmin : (s : ℝ) < min (τ : ℝ) ((s : ℝ) + δ) :=
    lt_min (by exact_mod_cast hsτ) (by linarith)
  obtain ⟨q, hsq, hqmin⟩ := exists_rat_btwn hmin
  have hqτ : (q : ℝ) < (τ : ℝ) := hqmin.trans_le (min_le_left _ _)
  have hq0 : 0 ≤ (q : ℝ) := le_of_lt (by
    have : (p : ℝ) < (s : ℝ) := by rw [← hpT]; exact_mod_cast hps
    linarith)
  let qNN : ℝ≥0 := Real.toNNReal (q : ℝ)
  have hqNN : (qNN : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq0
  have hqT : (q : ℝ) ≤ (T : ℝ) := le_of_lt (lt_of_lt_of_le hqτ hτT)
  have hq_le_T : qNN ≤ T := by
    apply NNReal.coe_le_coe.mp
    rw [hqNN]
    exact hqT
  have hsqR : (s : ℝ) < (q : ℝ) := by exact_mod_cast hsq
  have hq_mem_ball : qNN ∈ Metric.ball s δ := by
    rw [Metric.mem_ball]
    change dist (qNN : ℝ) (s : ℝ) < δ
    rw [Real.dist_eq, hqNN, abs_of_pos (sub_pos.mpr hsqR)]
    linarith [hqmin.trans_le (min_le_right _ _)]
  have hq_gt : qNN ∈ Set.Ioi s :=
    NNReal.coe_lt_coe.mp (by rw [hqNN]; exact hsq)
  have hq_L : Function.leftLim (fun u => DLoc.eval u (X ω)) τ < DLoc.eval qNN (X ω) :=
    hball hq_mem_ball hq_gt
  have hval_q : DLoc.eval qNN F = DLoc.eval qNN (X ω) := by
    have h1 : DLoc.eval qNN F = g ⟨(qNN : ℝ), qNN.2, hq_le_T⟩ :=
      extendToDLoc_eval_Icc g ⟨(qNN : ℝ), qNN.2, hq_le_T⟩
    exact h1.trans rfl
  have hpq : (p : ℝ) < (q : ℝ) := by
    rw [← hpT]
    exact lt_trans (by exact_mod_cast hps) hsq
  have hqτ' : (q : ℝ) < (coverTime T n (DLoc.restrict T (X ω)) : ℝ) := by
    simpa [τ, g] using hqτ
  have hle := hpast q hpq hqτ'
  rw [hval_q, hlim_τ] at hle
  linarith

def GoodAfterOn (T : ℝ≥0) (f : D (T : ℝ) ℝ) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) (T : ℝ), 0 < (t : ℝ) → Function.leftLim f t < f t →
    ∀ s : Set.Icc (0 : ℝ) (T : ℝ), t < s →
      ∃ q : Set.Icc (0 : ℝ) (T : ℝ), t < q ∧ q < s ∧ f q < f t

lemma exists_eval_lt_of_leftLim_lt {T : ℝ} (f : D T ℝ) {t q : Set.Icc (0 : ℝ) T}
    (htq : t < q) {c : ℝ} (h : Function.leftLim f q < c) :
    ∃ z : Set.Icc (0 : ℝ) T, t < z ∧ z < q ∧ f z < c := by
  have hne : NeBot (𝓝[<] q) :=
    nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) T) ⟨t, htq⟩
  have hev1 : ∀ᶠ z in 𝓝[<] q, f z < c :=
    ((isCadlag f).tendsto_nhdsLT_leftLim q).eventually (Iio_mem_nhds h)
  have hev2 : ∀ᶠ z in 𝓝[<] q, t < z := by
    have hgt : ∀ᶠ z in 𝓝 q, t < z := eventually_gt_nhds htq
    exact hgt.filter_mono nhdsWithin_le_nhds
  obtain ⟨z, hz1, hz2, hz3⟩ := (hev1.and (hev2.and self_mem_nhdsWithin)).exists
  exact ⟨z, hz2, hz3, hz1⟩

lemma goodAfterOn_of_reverse_avoids (T : ℝ≥0) (_hTpos : 0 < T)
    (f : D (T : ℝ) ℝ)
    (hY : ∀ p : ℚ, 0 ≤ (p : ℝ) → (p : ℝ) < (T : ℝ) →
      ¬ ∃ n, SupBeforeBadCov T n p (reverseIncrements T.2 f)) :
    GoodAfterOn T f := by
  intro t ht0 hjump s hts
  by_contra hno
  push Not at hno
  let Y := reverseIncrements T.2 f
  let top : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(T : ℝ), T.2, le_rfl⟩
  let tNN : ℝ≥0 := ⟨(t : ℝ), t.2.1⟩
  let uNN : ℝ≥0 := T - tNN
  have htT : (t : ℝ) < (T : ℝ) := lt_of_lt_of_le hts s.2.2
  have ht_le_T : tNN ≤ T := by exact_mod_cast htT.le
  have hu_val : (uNN : ℝ) = (T : ℝ) - (t : ℝ) := NNReal.coe_sub ht_le_T
  have hu_pos : 0 < (uNN : ℝ) := by rw [hu_val]; linarith
  let uI : Set.Icc (0 : ℝ) (T : ℝ) :=
    ⟨(uNN : ℝ), uNN.2, by rw [hu_val]; linarith [t.2.1]⟩
  have huI_pos : 0 < (uI : ℝ) := hu_pos
  have hpt_t : (⟨(T : ℝ) - (uI : ℝ), by linarith [uI.2.2], by linarith [uI.2.1]⟩ :
      Set.Icc (0 : ℝ) (T : ℝ)) = t := by
    apply Subtype.ext
    change (T : ℝ) - (uNN : ℝ) = (t : ℝ)
    rw [hu_val]; ring
  have hvalY : Y uI = f top - Function.leftLim f t := by
    change f top - Function.leftLim f
        ⟨(T : ℝ) - (uI : ℝ), by linarith [uI.2.2], by linarith [uI.2.1]⟩ =
      f top - Function.leftLim f t
    exact congrArg (fun x => f top - Function.leftLim f x) hpt_t
  have hlimY : Function.leftLim Y uI = f top - f t := by
    change Function.leftLim (reverseIncrements T.2 f) uI = f top - f t
    rw [leftLim_reverseIncrements T.2 f (u := uI) huI_pos]
    exact congrArg (fun x => f top - f x) hpt_t
  have hjumpY : 0 < Y uI - Function.leftLim Y uI := by
    rw [hvalY, hlimY]
    linarith
  have hneY : Y uI ≠ Function.leftLim Y uI := ne_of_gt (sub_pos.mp hjumpY)
  obtain ⟨n, hn⟩ := exists_coverTime_eq (T := T) (g := Y) (u := uI) huI_pos hneY
  have hp_lt_u : (T : ℝ) - (s : ℝ) < (uNN : ℝ) := by
    rw [hu_val]; linarith [show (t : ℝ) < (s : ℝ) from hts]
  obtain ⟨p, hpgt, hplt⟩ := exists_rat_btwn hp_lt_u
  have hp0 : 0 ≤ (p : ℝ) := le_of_lt (by linarith [s.2.2, t.2.1])
  have hpT : (p : ℝ) < (T : ℝ) := lt_of_lt_of_le hplt (by linarith [hu_val])
  have hcontra := hY p hp0 hpT
  apply hcontra
  refine ⟨n, ?_⟩
  have hτ : coverTime T n Y = uNN := by
    change coverTime T n Y = ⟨(uNN : ℝ), uNN.2⟩
    exact hn
  have huNN_eq : uNN = (⟨(uI : ℝ), uI.2.1⟩ : ℝ≥0) := by
    apply Subtype.ext
    rfl
  have hval_F : DLoc.eval uNN (BGW.Skorokhod.extendToDLoc T Y) = Y uI := by
    have h := extendToDLoc_eval_Icc Y uI
    rw [← huNN_eq] at h
    exact h
  have hlim_F : Function.leftLim (fun u => DLoc.eval u (BGW.Skorokhod.extendToDLoc T Y)) uNN =
      Function.leftLim Y uI := by
    have h := extendToDLoc_leftLim_Icc Y uI huI_pos
    rw [← huNN_eq] at h
    exact h
  have hτ' : coverTime T n (reverseIncrements T.2 f) = uNN := hτ
  have hval_F' : DLoc.eval uNN (BGW.Skorokhod.extendToDLoc T (reverseIncrements T.2 f)) =
      reverseIncrements T.2 f uI := hval_F
  have hlim_F' : Function.leftLim
      (fun u => DLoc.eval u (BGW.Skorokhod.extendToDLoc T (reverseIncrements T.2 f))) uNN =
      Function.leftLim (reverseIncrements T.2 f) uI := hlim_F
  unfold SupBeforeBadCov
  dsimp only
  rw [hτ']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hu_pos
  · rw [hu_val]; linarith
  · simpa [uNN] using hplt
  · rw [hval_F', hlim_F']
    exact hjumpY
  · intro r hrp hrt
    by_contra hnot
    push Not at hnot
    have hrp' : (p : ℝ) < (r : ℝ) := hrp
    have hrt' : (r : ℝ) < (uNN : ℝ) := hrt
    have hr0 : 0 ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt hp0 hrp')
    have hr_lt_T : Real.toNNReal (r : ℝ) < T := by
      apply NNReal.coe_lt_coe.mp
      rw [Real.coe_toNNReal _ hr0]
      rw [hu_val] at hrt'
      linarith
    let rNN : ℝ≥0 := Real.toNNReal (r : ℝ)
    have hrNN : (rNN : ℝ) = (r : ℝ) := Real.coe_toNNReal _ hr0
    let rI : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(rNN : ℝ), rNN.2, hr_lt_T.le⟩
    have hval_r : DLoc.eval rNN (BGW.Skorokhod.extendToDLoc T (reverseIncrements T.2 f)) =
        reverseIncrements T.2 f rI := by
      have h := extendToDLoc_eval (T := T) (reverseIncrements T.2 f) (t := rNN) hr_lt_T.le
      exact h
    rw [hlim_F', hval_r] at hnot
    have hYr_gt : Function.leftLim (reverseIncrements T.2 f) uI <
        reverseIncrements T.2 f rI := hnot
    let wNN : ℝ≥0 := T - rNN
    have hw_val : (wNN : ℝ) = (T : ℝ) - (r : ℝ) := by
      rw [NNReal.coe_sub hr_lt_T.le, Real.coe_toNNReal _ hr0]
    have htw : (t : ℝ) < (wNN : ℝ) := by rw [hw_val]; linarith
    have hws : (wNN : ℝ) < (s : ℝ) := by
      rw [hw_val]
      have h2 : (T : ℝ) - (r : ℝ) < (s : ℝ) := by
        have h3 : (T : ℝ) - (s : ℝ) < (r : ℝ) := lt_trans hpgt hrp'
        linarith
      exact h2
    have hw_le_T : wNN ≤ T := by
      apply NNReal.coe_le_coe.mp
      rw [hw_val]
      linarith [t.2.1]
    let wI : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(wNN : ℝ), wNN.2, hw_le_T⟩
    have hYw : reverseIncrements T.2 f rI = f top - Function.leftLim f wI := by
      have h := reverseIncrements_apply T.2 f rI
      have hw : (⟨(T : ℝ) - (rI : ℝ), by linarith [rI.2.2], by linarith [rI.2.1]⟩ :
          Set.Icc (0 : ℝ) (T : ℝ)) = wI := by
        apply Subtype.ext
        change (T : ℝ) - (rNN : ℝ) = (wNN : ℝ)
        rw [hw_val, hrNN]
      exact h.trans (congrArg (fun x => f top - Function.leftLim f x) hw)
    have hlimY' : Function.leftLim (reverseIncrements T.2 f) uI = f top - f t := hlimY
    rw [hlimY', hYw] at hYr_gt
    have hleft_w : Function.leftLim f wI < f t := by linarith
    have htwI : t < wI := by
      change (t : ℝ) < (wNN : ℝ)
      exact htw
    have hwsI : wI < s := by
      change (wNN : ℝ) < (s : ℝ)
      exact hws
    obtain ⟨q, htq, hqw, hfq⟩ := exists_eval_lt_of_leftLim_lt f htwI hleft_w
    have hqs : q < s := lt_trans hqw hwsI
    exact (not_lt_of_ge (hno q htq hqs)) hfq

lemma ae_goodAfterOn_prefix (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (T : ℝ≥0) (hTpos : 0 < T) :
    ∀ᵐ ω ∂P, GoodAfterOn T (DLoc.restrict T (X ω)) := by
  have hfor_one : ∀ p : ℚ, 0 ≤ (p : ℝ) → (p : ℝ) < (T : ℝ) →
      ∀ᵐ ω ∂P, ¬ ∃ n, SupBeforeBadCov T n p
        (reverseIncrements T.2 (DLoc.restrict T (X ω))) := by
    intro p hp0 hpT
    let B : Set (D (T : ℝ) ℝ) := {g | ∃ n, SupBeforeBadCov T n p g}
    have hB : MeasurableSet B := by
      have hset : B = ⋃ n, {g | SupBeforeBadCov T n p g} := by ext g; simp [B]
      rw [hset]
      exact MeasurableSet.iUnion (fun n => measurableSet_supBeforeBadCov T n p)
    have hAvX : ∀ᵐ ω ∂P, ¬ ∃ n, SupBeforeBadCov T n p (DLoc.restrict T (X ω)) := by
      rw [ae_iff]
      have hset : {ω : Ω | ¬ ¬ ∃ n, SupBeforeBadCov T n p (DLoc.restrict T (X ω))} =
          ⋃ n, {ω : Ω | SupBeforeBadCov T n p (DLoc.restrict T (X ω))} := by
        ext ω; simp
      rw [hset]
      apply measure_iUnion_null
      intro n
      simpa using (ae_iff.mp (ae_notMem_supBeforeBadCov hT hX T n p hp0))
    have hFmeas : Measurable (fun ω => DLoc.restrict T (X ω)) :=
      (DLoc.measurable_restrict T).comp hX.measurable
    have hAvMap : ∀ᵐ g ∂P.map (fun ω => DLoc.restrict T (X ω)), g ∈ Bᶜ := by
      have h' : ∀ᵐ g ∂P.map (fun ω => DLoc.restrict T (X ω)),
          ¬ ∃ n, SupBeforeBadCov T n p g :=
        (ae_map_iff hFmeas.aemeasurable hB.compl).mpr
          (by simpa [B, Set.mem_compl_iff] using hAvX)
      simpa [B, Set.mem_compl_iff] using h'
    have hYmeas : Measurable (fun ω => reverseIncrements T.2 (DLoc.restrict T (X ω))) :=
      (measurable_reverseIncrements T.2).comp hFmeas
    have hmap := hX.map_reverseIncrements hT hTpos
    rw [← hmap] at hAvMap
    have hAvY : ∀ᵐ ω ∂P, reverseIncrements T.2 (DLoc.restrict T (X ω)) ∉ B := by
      have h'' := (ae_map_iff hYmeas.aemeasurable hB.compl).mp hAvMap
      simpa [B, Set.mem_compl_iff] using h''
    filter_upwards [hAvY] with ω hω
    simpa [B] using hω
  have hfor_all : ∀ᵐ ω ∂P, ∀ p : ℚ, 0 ≤ (p : ℝ) → (p : ℝ) < (T : ℝ) →
      ¬ ∃ n, SupBeforeBadCov T n p (reverseIncrements T.2 (DLoc.restrict T (X ω))) := by
    refine ae_all_iff.mpr fun p => ?_
    by_cases hp : 0 ≤ (p : ℝ) ∧ (p : ℝ) < (T : ℝ)
    · filter_upwards [hfor_one p hp.1 hp.2] with ω hω hp0 hpT
      exact hω
    · exact Filter.Eventually.of_forall fun ω hp0 hpT => (hp ⟨hp0, hpT⟩).elim
  filter_upwards [hfor_all] with ω hω
  exact goodAfterOn_of_reverse_avoids T hTpos (DLoc.restrict T (X ω))
    (fun p hp0 hpT => hω p hp0 hpT)

def AfterBadCov (T : ℝ≥0) (n : ℕ) (p : ℚ) (g : D (T : ℝ) ℝ) : Prop :=
  let τ := coverTime T n g
  let F := BGW.Skorokhod.extendToDLoc T g
  0 < (τ : ℝ) ∧ (τ : ℝ) ≤ (T : ℝ) ∧ (τ : ℝ) < (p : ℝ) ∧
    0 < DLoc.eval τ F - Function.leftLim (fun s => DLoc.eval s F) τ ∧
    ∀ r : ℚ, (τ : ℝ) < (r : ℝ) → (r : ℝ) < (p : ℝ) →
      DLoc.eval (Real.toNNReal (r : ℝ)) F ≥ DLoc.eval τ F

lemma measurableSet_afterBadCov (T : ℝ≥0) (n : ℕ) (p : ℚ) :
    MeasurableSet {g : D (T : ℝ) ℝ | AfterBadCov T n p g} := by
  let τ : D (T : ℝ) ℝ → ℝ≥0 := coverTime T n
  let F : D (T : ℝ) ℝ → DLoc := BGW.Skorokhod.extendToDLoc T
  have hτR : Measurable (fun g => (τ g : ℝ)) :=
    measurable_coe_nnreal_real.comp (measurable_coverTime T n)
  have hEvalτ := measurable_coverTime_eval T n
  have hLeftτ := measurable_coverTime_leftLim T n
  have hEvalRat (r : ℚ) : Measurable (fun g : D (T : ℝ) ℝ =>
      DLoc.eval (Real.toNNReal (r : ℝ)) (F g)) :=
    (DLoc.measurable_eval _).comp (BGW.Skorokhod.measurable_extendToDLoc T)
  have h1 : MeasurableSet {g : D (T : ℝ) ℝ | 0 < (τ g : ℝ)} :=
    measurableSet_lt measurable_const hτR
  have h2 : MeasurableSet {g : D (T : ℝ) ℝ | (τ g : ℝ) ≤ (T : ℝ)} :=
    measurableSet_le hτR measurable_const
  have h2' : MeasurableSet {g : D (T : ℝ) ℝ | (τ g : ℝ) < (p : ℝ)} :=
    measurableSet_lt hτR measurable_const
  have h3 : MeasurableSet {g : D (T : ℝ) ℝ |
      0 < DLoc.eval (τ g) (F g) - Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} :=
    measurableSet_lt measurable_const (hEvalτ.sub hLeftτ)
  have h4 : MeasurableSet {g : D (T : ℝ) ℝ | ∀ r : ℚ, (τ g : ℝ) < (r : ℝ) →
      (r : ℝ) < (p : ℝ) →
      DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≥ DLoc.eval (τ g) (F g)} := by
    have hset : {g : D (T : ℝ) ℝ | ∀ r : ℚ, (τ g : ℝ) < (r : ℝ) →
        (r : ℝ) < (p : ℝ) →
        DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≥ DLoc.eval (τ g) (F g)} =
        ⋂ r : ℚ, {g : D (T : ℝ) ℝ | (τ g : ℝ) < (r : ℝ) → (r : ℝ) < (p : ℝ) →
          DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≥ DLoc.eval (τ g) (F g)} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    apply MeasurableSet.iInter
    intro r
    have hC : MeasurableSet {g : D (T : ℝ) ℝ |
        (τ g : ℝ) < (r : ℝ)} := measurableSet_lt hτR measurable_const
    have hP : MeasurableSet {g : D (T : ℝ) ℝ | (r : ℝ) < (p : ℝ)} :=
      measurableSet_lt measurable_const measurable_const
    have hD : MeasurableSet {g : D (T : ℝ) ℝ |
        DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≥ DLoc.eval (τ g) (F g)} :=
      measurableSet_le (hEvalτ) (hEvalRat r)
    have hset2 : {g : D (T : ℝ) ℝ | (τ g : ℝ) < (r : ℝ) → (r : ℝ) < (p : ℝ) →
          DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≥ DLoc.eval (τ g) (F g)} =
        {g : D (T : ℝ) ℝ | ¬ ((τ g : ℝ) < (r : ℝ))} ∪
          ({g : D (T : ℝ) ℝ | ¬ ((r : ℝ) < (p : ℝ))} ∪
            {g : D (T : ℝ) ℝ | DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≥
              DLoc.eval (τ g) (F g)}) := by
      ext g
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      tauto
    rw [hset2]
    exact hC.compl.union (hP.compl.union hD)
  have hset : {g : D (T : ℝ) ℝ | AfterBadCov T n p g} =
      {g | 0 < (τ g : ℝ)} ∩ ({g | (τ g : ℝ) ≤ (T : ℝ)} ∩
        ({g | (τ g : ℝ) < (p : ℝ)} ∩
          ({g | 0 < DLoc.eval (τ g) (F g) -
              Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} ∩
            {g | ∀ r : ℚ, (τ g : ℝ) < (r : ℝ) → (r : ℝ) < (p : ℝ) →
              DLoc.eval (Real.toNNReal (r : ℝ)) (F g) ≥ DLoc.eval (τ g) (F g)}))) := by
    ext g
    simp only [AfterBadCov, τ, F, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [hset]
  exact h1.inter (h2.inter (h2'.inter (h3.inter h4)))

lemma ae_notMem_afterBadCov (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (T : ℝ≥0) (hTpos : 0 < T)
    (n : ℕ) (p : ℚ) (hp0 : 0 ≤ (p : ℝ)) (hpT : (p : ℝ) < (T : ℝ)) :
    ∀ᵐ ω ∂P, ¬ AfterBadCov T n p (DLoc.restrict T (X ω)) := by
  have hgood := ae_goodAfterOn_prefix hT hX T hTpos
  filter_upwards [hgood] with ω hg hbad
  let g : D (T : ℝ) ℝ := DLoc.restrict T (X ω)
  let F := BGW.Skorokhod.extendToDLoc T g
  let τ : ℝ≥0 := coverTime T n g
  dsimp only [AfterBadCov] at hbad
  obtain ⟨hτ0, hτT, hτp, hjump, hpast⟩ := hbad
  have hτT' : τ ≤ T := by exact_mod_cast hτT
  let tI : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(τ : ℝ), τ.2, hτT'⟩
  let pNN : ℝ≥0 := Real.toNNReal (p : ℝ)
  have hpNN : (pNN : ℝ) = (p : ℝ) := Real.coe_toNNReal _ hp0
  have hp_le_T : pNN ≤ T := by
    apply NNReal.coe_le_coe.mp
    rw [hpNN]
    exact hpT.le
  let sI : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(pNN : ℝ), pNN.2, hp_le_T⟩
  have hval_τ : DLoc.eval τ F = g tI := extendToDLoc_eval_Icc g tI
  have hlim_τ : Function.leftLim (fun s => DLoc.eval s F) τ = Function.leftLim g tI :=
    extendToDLoc_leftLim_Icc g tI (by exact hτ0)
  have hjump_g : Function.leftLim g tI < g tI := by
    rw [← hlim_τ, ← hval_τ]
    linarith
  have hts : tI < sI := by
    change (τ : ℝ) < (pNN : ℝ)
    rw [hpNN]
    exact hτp
  obtain ⟨q, htq, hqs, hfq⟩ := hg tI (by exact hτ0) hjump_g sI hts
  have hq_lt_s : (q : ℝ) < (sI : ℝ) := hqs
  have hright : ∀ᶠ u : Set.Icc (0 : ℝ) (T : ℝ) in 𝓝[>] q, g u < g tI :=
    ((isCadlag g).isRightContinuous q).tendsto.eventually (Iio_mem_nhds hfq)
  have hev : ∀ᶠ u : Set.Icc (0 : ℝ) (T : ℝ) in 𝓝 q, u ∈ Set.Ioi q → g u < g tI :=
    eventually_nhdsWithin_iff.mp hright
  rcases Metric.mem_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
  obtain ⟨r, hqr, hrmin⟩ :=
    exists_rat_btwn (lt_min hq_lt_s (by linarith : (q : ℝ) < (q : ℝ) + δ))
  have hrs : (r : ℝ) < (sI : ℝ) := hrmin.trans_le (min_le_left _ _)
  have hr0 : 0 ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt q.2.1 (by exact_mod_cast hqr))
  let rNN : ℝ≥0 := Real.toNNReal (r : ℝ)
  have hrNN : (rNN : ℝ) = (r : ℝ) := Real.coe_toNNReal _ hr0
  have hrp0 : (r : ℝ) < (p : ℝ) := by simpa [sI, hpNN] using hrs
  have hr_le_T : rNN ≤ T := by
    apply NNReal.coe_le_coe.mp
    rw [hrNN]
    exact le_of_lt (lt_trans hrp0 hpT)
  let rI : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(rNN : ℝ), rNN.2, hr_le_T⟩
  have hq_mem_ball : rI ∈ Metric.ball q δ := by
    have hqrR : (q : ℝ) < (r : ℝ) := by exact_mod_cast hqr
    rw [Metric.mem_ball]
    change dist (rNN : ℝ) (q : ℝ) < δ
    rw [hrNN, Real.dist_eq, abs_of_pos (sub_pos.mpr hqrR)]
    linarith [hrmin.trans_le (min_le_right _ _)]
  have hr_gt : rI ∈ Set.Ioi q := by
    change (q : ℝ) < (rNN : ℝ)
    rw [hrNN]
    exact_mod_cast hqr
  have hgr : g rI < g tI := hball hq_mem_ball hr_gt
  have hval_r : DLoc.eval rNN F = g rI := by
    have hrNN_eq : rNN = (⟨(rI : ℝ), rI.2.1⟩ : ℝ≥0) := by
      apply Subtype.ext
      rfl
    have h := extendToDLoc_eval_Icc g rI
    rw [← hrNN_eq] at h
    exact h
  have hτr : (τ : ℝ) < (r : ℝ) := by
    have h1 : (τ : ℝ) < (rNN : ℝ) := by
      change (tI : ℝ) < (rI : ℝ)
      exact lt_trans htq hr_gt
    rwa [hrNN] at h1
  have hrp : (r : ℝ) < (p : ℝ) := hrp0
  have hle := hpast r hτr hrp
  rw [hval_τ, hval_r] at hle
  linarith

/-! ### Behaviour of the bridge just after a jump -/

lemma ae_bridge_after (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 →
      Function.leftLim f t < f t → ∀ s : unitInterval, t < s →
        ∃ q : unitInterval, t < q ∧ q < s ∧ f q < f t := by
  have hpos : 0 < transitionDensity X P 1 0 := transitionDensity_one_pos hT hX hint 0
  have hcount : ∀ᵐ f : D 1 ℝ ∂Q, ∀ a : ℚ, ∀ (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1),
      ∀ p : ℚ, ∀ (_hp0 : 0 ≤ (p : ℝ)) (_hpa : (p : ℝ) < (a : ℝ)),
        ¬ ∃ n, AfterBadCov (Real.toNNReal (a : ℝ)) n p
          (BGW.Skorokhod.restrict (show (Real.toNNReal (a : ℝ) : ℝ) ≤ 1 by
            rw [Real.coe_toNNReal _ ha0.le]; exact ha1.le) f) := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases ha : 0 < (a : ℝ) ∧ (a : ℝ) < 1
    · let aT : ℝ≥0 := Real.toNNReal (a : ℝ)
      have haTval : (aT : ℝ) = (a : ℝ) := Real.coe_toNNReal _ ha.1.le
      have ha0T : 0 < aT := Real.toNNReal_pos.mpr ha.1
      have ha1T : (aT : ℝ) < 1 := by rw [haTval]; exact ha.2
      have haT_le1 : (aT : ℝ) ≤ 1 := ha1T.le
      have hmain : ∀ᵐ f : D 1 ℝ ∂Q, ∀ p : ℚ, ∀ (hp0 : 0 ≤ (p : ℝ))
          (hpa : (p : ℝ) < (a : ℝ)),
          ¬ ∃ n, AfterBadCov aT n p (BGW.Skorokhod.restrict haT_le1 f) := by
        refine ae_all_iff.mpr fun p => ?_
        by_cases hp : 0 ≤ (p : ℝ) ∧ (p : ℝ) < (a : ℝ)
        · let B : Set (D (aT : ℝ) ℝ) := {g | ∃ n, AfterBadCov aT n p g}
          have hB : MeasurableSet B := by
            have hset : B = ⋃ n, {g | AfterBadCov aT n p g} := by ext g; simp [B]
            rw [hset]
            exact MeasurableSet.iUnion (fun n => measurableSet_afterBadCov aT n p)
          have hzero : P ((fun ω => DLoc.restrict aT (X ω)) ⁻¹' B) = 0 := by
            have hset : (fun ω => DLoc.restrict aT (X ω)) ⁻¹' B =
                ⋃ n, {ω | AfterBadCov aT n p (DLoc.restrict aT (X ω))} := by
              ext ω
              simp [B]
            rw [hset]
            exact measure_iUnion_null fun n => by
              simpa using (ae_iff.mp
                (ae_notMem_afterBadCov hT hX aT ha0T n p hp.1 (by rw [haTval]; exact hp.2)))
          have hnot := ae_notMem_bridge_restrict hX hint hQ hpos ha0T ha1T hB hzero
          filter_upwards [hnot] with f hf hp0 hpa
          have hreq : BGW.Skorokhod.restrict ha1T.le f =
              BGW.Skorokhod.restrict haT_le1 f := restrict_proof_irrel _ _ f
          simpa [B, hreq] using hf
        · exact Filter.Eventually.of_forall fun f hp0 hpa => (hp ⟨hp0, hpa⟩).elim
      filter_upwards [hmain] with f hf ha0 ha1 p hp0 hpa hBex
      have hreq : BGW.Skorokhod.restrict (show (Real.toNNReal (a : ℝ) : ℝ) ≤ 1 by
            rw [Real.coe_toNNReal _ ha0.le]; exact ha1.le) f =
          BGW.Skorokhod.restrict haT_le1 f := restrict_proof_irrel _ _ f
      exact hf p hp0 hpa (by simpa [hreq, aT] using hBex)
    · exact Filter.Eventually.of_forall fun f ha0 ha1 => (ha ⟨ha0, ha1⟩).elim
  filter_upwards [hcount] with f hf t ht0 ht1 hjump s hts
  have hstR : (t : ℝ) < (s : ℝ) := hts
  obtain ⟨p, htp, hps⟩ := exists_rat_btwn hstR
  have hp1 : (p : ℝ) < 1 := lt_of_lt_of_le hps s.2.2
  obtain ⟨a, hpa, ha1⟩ := exists_rat_btwn hp1
  have ha0 : 0 < (a : ℝ) := lt_trans (lt_of_le_of_lt t.2.1 htp) hpa
  have hp0 : 0 ≤ (p : ℝ) := le_of_lt (lt_of_le_of_lt t.2.1 htp)
  let aT : ℝ≥0 := Real.toNNReal (a : ℝ)
  have haTval : (aT : ℝ) = (a : ℝ) := Real.coe_toNNReal _ ha0.le
  have haT_le1 : (aT : ℝ) ≤ 1 := by rw [haTval]; exact ha1.le
  let g : D (aT : ℝ) ℝ := BGW.Skorokhod.restrict haT_le1 f
  have hnotIn : ¬ ∃ n, AfterBadCov aT n p g := by
    intro h
    apply hf a ha0 ha1 p hp0 hpa
    simpa only [g, aT] using h
  by_contra hno
  push Not at hno
  let tNN : ℝ≥0 := ⟨(t : ℝ), le_of_lt ht0⟩
  have tNN_val : (tNN : ℝ) = (t : ℝ) := rfl
  let tI : Set.Icc (0 : ℝ) (aT : ℝ) :=
    ⟨(tNN : ℝ), tNN.2, by rw [tNN_val, haTval]; exact le_of_lt (lt_trans htp hpa)⟩
  have htI_eq : (tI : ℝ) = (t : ℝ) := rfl
  have htI_pos : 0 < (tI : ℝ) := ht0
  have hlim_g : Function.leftLim g tI = Function.leftLim f t := by
    have h := leftLim_restrict_compact haT_le1 f (t := tI) htI_pos
    have hfeq : (⟨(tI : ℝ), tI.2.1, by linarith [tI.2.2]⟩ : Set.Icc (0 : ℝ) 1) = t :=
      Subtype.ext htI_eq
    simpa [g, hfeq] using h
  have hval_g : g tI = f t := by
    change f ⟨(tI : ℝ), tI.2.1, by linarith [tI.2.2]⟩ = f t
    exact congrArg f (Subtype.ext htI_eq)
  have hjump_g : 0 < g tI - Function.leftLim g tI := by
    rw [hval_g, hlim_g]
    linarith
  let F := BGW.Skorokhod.extendToDLoc aT g
  have hval_F : DLoc.eval tNN F = g tI := by
    have h := extendToDLoc_eval_Icc g tI
    have htNN : tNN = (⟨(tI : ℝ), tI.2.1⟩ : ℝ≥0) := by apply Subtype.ext; rfl
    rw [htNN]
    exact h
  have hlim_F : Function.leftLim (fun s => DLoc.eval s F) tNN =
      Function.leftLim g tI := by
    have h := extendToDLoc_leftLim_Icc g tI htI_pos
    have htNN : tNN = (⟨(tI : ℝ), tI.2.1⟩ : ℝ≥0) := by apply Subtype.ext; rfl
    rw [htNN]
    exact h
  have hne : DLoc.eval tNN F ≠ Function.leftLim (fun s => DLoc.eval s F) tNN := by
    rw [hval_F, hlim_F]
    exact ne_of_gt (sub_pos.mp hjump_g)
  obtain ⟨n, hn⟩ := BGW.Skorokhod.localJumpTimeCover_spec.2 F tNN htI_pos hne
  refine hnotIn ⟨n, ?_⟩
  have hτ : coverTime aT n g = tNN := by
    change (BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc aT g)).untopD 0 = tNN
    rw [hn]
    rfl
  unfold AfterBadCov
  dsimp only
  rw [hτ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact htI_pos
  · rw [tNN_val, haTval]; exact le_of_lt (lt_trans htp hpa)
  · exact htp
  · change 0 < DLoc.eval tNN F - Function.leftLim (fun s => DLoc.eval s F) tNN
    rw [hval_F, hlim_F]
    exact hjump_g
  · intro r htr hrp
    have htr' : (t : ℝ) < (r : ℝ) := htr
    have hrp' : (r : ℝ) < (p : ℝ) := hrp
    have hr0 : 0 ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt t.2.1 htr')
    have hr_lt_1 : (r : ℝ) < 1 := lt_trans hrp' hp1
    have hrT : (Real.toNNReal (r : ℝ) : ℝ≥0) ≤ aT := by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ hr0, haTval]
      exact le_of_lt (lt_trans hrp' hpa)
    have hval_r : DLoc.eval (Real.toNNReal (r : ℝ)) F =
        f ⟨(r : ℝ), hr0, le_of_lt hr_lt_1⟩ := by
      let rI : Set.Icc (0 : ℝ) 1 := ⟨(r : ℝ), hr0, le_of_lt hr_lt_1⟩
      have h1 := extendToDLoc_eval (T := aT) g (t := Real.toNNReal (r : ℝ)) hrT
      change DLoc.eval (Real.toNNReal (r : ℝ)) F =
        g ⟨((Real.toNNReal (r : ℝ) : ℝ≥0) : ℝ), NNReal.coe_nonneg _,
          by exact_mod_cast hrT⟩ at h1
      have h2 : g ⟨((Real.toNNReal (r : ℝ) : ℝ≥0) : ℝ), NNReal.coe_nonneg _,
            by exact_mod_cast hrT⟩ = f rI := by
        change f ⟨(Real.toNNReal (r : ℝ) : ℝ), NNReal.coe_nonneg _, by
          rw [Real.coe_toNNReal _ hr0]; exact le_of_lt hr_lt_1⟩ = f rI
        apply congrArg f
        apply Subtype.ext
        exact Real.coe_toNNReal _ hr0
      exact h1.trans h2
    rw [hval_F, hval_r]
    let qI : unitInterval := ⟨(r : ℝ), hr0, le_of_lt hr_lt_1⟩
    have hno_q := hno qI
      (by change (t : ℝ) < (qI : ℝ); exact htr')
      (by change (qI : ℝ) < (s : ℝ); exact lt_trans hrp' hps)
    linarith

end BridgeLocal

end LevyMaps
