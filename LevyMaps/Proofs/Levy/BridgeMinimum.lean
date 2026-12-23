module

public import LevyMaps.Proofs.Theorem11.Excursion
public import LevyMaps.Proofs.Theorem62.BridgeLaw
public import LevyMaps.Proofs.Levy.Occupation
public import BGW.Skorokhod.VervaatContinuity

/-!
# The minimum of the bridge

Almost surely, the bridge attains its minimum at a single time, in `(0,1)`, where it is continuous; so the
Vervaat transform is continuous at the bridge.
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod
open Filter Topology
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}


/-! ### Auxiliary order-theoretic quantities on paths -/

private lemma bddBelow_range_subtype {T : ℝ} (f : D T ℝ) {J : Set (Set.Icc (0 : ℝ) T)} :
    BddBelow (Set.range fun s : J => f s) :=
  (isBounded_range f).bddBelow.mono (by
    rintro _ ⟨s, rfl⟩
    exact ⟨(s : Set.Icc (0 : ℝ) T), rfl⟩)

private lemma bddAbove_range_subtype {T : ℝ} (f : D T ℝ) {J : Set (Set.Icc (0 : ℝ) T)} :
    BddAbove (Set.range fun s : J => f s) :=
  (isBounded_range f).bddAbove.mono (by
    rintro _ ⟨s, rfl⟩
    exact ⟨(s : Set.Icc (0 : ℝ) T), rfl⟩)

/-- The infimum of a path on `[0, p]`. -/
private noncomputable def infPrefixD {T : ℝ} (f : D T ℝ) (p : ℝ) : ℝ :=
  ⨅ u : {u : Set.Icc (0 : ℝ) T // (u : ℝ) ≤ p}, f u

/-- The infimum of a path on `[q, r]`. -/
private noncomputable def infIntervalD {T : ℝ} (f : D T ℝ) (q r : ℝ) : ℝ :=
  ⨅ u : {u : Set.Icc (0 : ℝ) T // q ≤ (u : ℝ) ∧ (u : ℝ) ≤ r}, f u

private lemma measurable_infPrefixD {T : ℝ} (p : ℝ) :
    Measurable (fun f : D T ℝ => infPrefixD f p) := by
  unfold infPrefixD
  refine measurable_iInf_eval (T := T) (J := {u : Set.Icc (0 : ℝ) T | (u : ℝ) ≤ p}) ?_
  refine ⟨fun x hx y hy z hz => ?_⟩
  have hzy : (z : ℝ) ≤ (y : ℝ) := hz.2
  exact le_trans hzy hy

private lemma measurable_infIntervalD {T : ℝ} (q r : ℝ) :
    Measurable (fun f : D T ℝ => infIntervalD f q r) := by
  unfold infIntervalD
  refine measurable_iInf_eval (T := T)
    (J := {u : Set.Icc (0 : ℝ) T | q ≤ (u : ℝ) ∧ (u : ℝ) ≤ r}) ?_
  refine ⟨fun x hx y hy z hz => ?_⟩
  have hxz : (x : ℝ) ≤ (z : ℝ) := hz.1
  have hzy : (z : ℝ) ≤ (y : ℝ) := hz.2
  exact ⟨le_trans hx.1 hxz, le_trans hzy hy.2⟩

private lemma infPrefixD_restrict {T a : ℝ} (ha0 : 0 ≤ a) (haT : a ≤ T) (f : D T ℝ)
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

private lemma infIntervalD_restrict {T a q r : ℝ} (haT : a ≤ T) (f : D T ℝ)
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

private lemma infPrefixD_one (f : D 1 ℝ) :
    infPrefixD f (1 : ℝ) = ⨅ s : Set.Icc (0 : ℝ) 1, f s := by
  unfold infPrefixD
  have _ : Nonempty {u : Set.Icc (0 : ℝ) 1 // (u : ℝ) ≤ (1 : ℝ)} :=
    ⟨⟨⟨0, le_rfl, zero_le_one⟩, zero_le_one⟩⟩
  apply le_antisymm
  · apply le_ciInf
    intro s
    have hs : (s : ℝ) ≤ (1 : ℝ) := s.2.2
    let s' : {u : Set.Icc (0 : ℝ) 1 // (u : ℝ) ≤ (1 : ℝ)} := ⟨s, hs⟩
    exact ciInf_le
      (bddBelow_range_subtype (J := {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ 1}) f) s'
  · apply le_ciInf
    intro s
    exact ciInf_le (isBounded_range f).bddBelow (s : Set.Icc (0 : ℝ) 1)

/-- A prefix containing a minimizer has the global infimum. -/
private lemma infPrefixD_eq_iInf_of_minimizer {f : D 1 ℝ} {s : Set.Icc (0 : ℝ) 1} {p : ℝ}
    (hmin : min (Function.leftLim f s) (f s) = ⨅ t, f t)
    (hsp : (s : ℝ) < p) :
    infPrefixD f p = ⨅ t, f t := by
  set m := ⨅ t, f t
  have _ : Nonempty {u : Set.Icc (0 : ℝ) 1 // (u : ℝ) ≤ p} := ⟨⟨s, hsp.le⟩⟩
  have hmle : m ≤ infPrefixD f p := by
    apply le_ciInf
    intro u
    exact ciInf_le (isBounded_range f).bddBelow u.1
  have hle : infPrefixD f p ≤ m := by
    by_cases hfs : f s = m
    · let s' : {u : Set.Icc (0 : ℝ) 1 // (u : ℝ) ≤ p} := ⟨s, hsp.le⟩
      have hle' : infPrefixD f p ≤ f s := ciInf_le (bddBelow_range_subtype f) s'
      exact hle'.trans_eq hfs
    · have hleft : Function.leftLim f s = m := by
        rw [min_eq_iff] at hmin
        rcases hmin with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (hfs h).elim
      by_contra hnot
      have hgt : m < infPrefixD f p := not_le.mp hnot
      have hs_pos : 0 < (s : ℝ) := by
        by_contra hsle
        have hs0 : (s : ℝ) = 0 := le_antisymm (not_lt.mp hsle) s.2.1
        have hisbot : IsBot s := by
          intro u
          change (s : ℝ) ≤ (u : ℝ)
          rw [hs0]
          exact u.2.1
        rw [leftLim_eq_of_isBot hisbot] at hleft
        exact hfs hleft
      have hnebot : (𝓝[<] s).NeBot :=
        nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) 1)
          ⟨⟨0, le_rfl, zero_le_one⟩, hs_pos⟩
      have hlim : Tendsto f (𝓝[<] s) (𝓝 m) := by
        simpa [hleft] using (isCadlag f).tendsto_nhdsLT_leftLim s
      have hnev : ∀ᶠ u : Set.Icc (0 : ℝ) 1 in 𝓝[<] s, (u : ℝ) < (s : ℝ) ∧ f u < infPrefixD f p := by
        filter_upwards [hlim.eventually (eventually_lt_nhds hgt), self_mem_nhdsWithin]
          with u hfu hus
        exact ⟨show (u : ℝ) < (s : ℝ) from hus, hfu⟩
      have _ : (𝓝[<] s).NeBot := hnebot
      obtain ⟨u, hus, hfu⟩ := hnev.exists
      have hu_idx : (u : ℝ) ≤ p := le_of_lt (lt_trans hus hsp)
      let u' : {v : Set.Icc (0 : ℝ) 1 // (v : ℝ) ≤ p} := ⟨u, hu_idx⟩
      have hle' : infPrefixD f p ≤ f u := ciInf_le (bddBelow_range_subtype f) u'
      exact (lt_irrefl _) (hle'.trans_lt hfu)
  exact le_antisymm hle hmle

/-- An interval containing a minimizer has the global infimum. -/
private lemma infIntervalD_eq_iInf_of_minimizer {f : D 1 ℝ} {t : Set.Icc (0 : ℝ) 1} {q r : ℝ}
    (hmin : min (Function.leftLim f t) (f t) = ⨅ s, f s)
    (hqt : q < (t : ℝ)) (htr : (t : ℝ) ≤ r) :
    infIntervalD f q r = ⨅ s, f s := by
  set m := ⨅ s, f s
  have _ : Nonempty {u : Set.Icc (0 : ℝ) 1 // q ≤ (u : ℝ) ∧ (u : ℝ) ≤ r} :=
    ⟨⟨t, hqt.le, htr⟩⟩
  have hmle : m ≤ infIntervalD f q r := by
    apply le_ciInf
    intro u
    exact ciInf_le (isBounded_range f).bddBelow u.1
  have hle : infIntervalD f q r ≤ m := by
    by_cases hft : f t = m
    · let t' : {u : Set.Icc (0 : ℝ) 1 // q ≤ (u : ℝ) ∧ (u : ℝ) ≤ r} :=
        ⟨t, hqt.le, htr⟩
      have hle' : infIntervalD f q r ≤ f t := ciInf_le (bddBelow_range_subtype f) t'
      exact hle'.trans_eq hft
    · have hleft : Function.leftLim f t = m := by
        rw [min_eq_iff] at hmin
        rcases hmin with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (hft h).elim
      by_contra hnot
      have hgt : m < infIntervalD f q r := not_le.mp hnot
      have ht_pos : 0 < (t : ℝ) := by
        by_contra htle
        have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp htle) t.2.1
        have hisbot : IsBot t := by
          intro u
          change (t : ℝ) ≤ (u : ℝ)
          rw [ht0]
          exact u.2.1
        rw [leftLim_eq_of_isBot hisbot] at hleft
        exact hft hleft
      have hnebot : (𝓝[<] t).NeBot :=
        nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) 1)
          ⟨⟨0, le_rfl, zero_le_one⟩, ht_pos⟩
      have hlim : Tendsto f (𝓝[<] t) (𝓝 m) := by
        simpa [hleft] using (isCadlag f).tendsto_nhdsLT_leftLim t
      have hev : ∀ᶠ u in 𝓝[<] t, f u < infIntervalD f q r :=
        hlim.eventually (eventually_lt_nhds hgt)
      have hev_q : ∀ᶠ u : Set.Icc (0 : ℝ) 1 in 𝓝[<] t, q < (u : ℝ) := by
        have hcont : Tendsto (fun u : Set.Icc (0 : ℝ) 1 => (u : ℝ)) (𝓝[<] t)
            (𝓝 (t : ℝ)) :=
          (continuous_subtype_val.tendsto t).mono_left nhdsWithin_le_nhds
        exact hcont.eventually (eventually_gt_nhds hqt)
      have hnev : ∀ᶠ u : Set.Icc (0 : ℝ) 1 in 𝓝[<] t,
          q < (u : ℝ) ∧ (u : ℝ) < (t : ℝ) ∧ f u < infIntervalD f q r := by
        filter_upwards [hev, hev_q, self_mem_nhdsWithin] with u hfu hqu hut
        exact ⟨hqu, show (u : ℝ) < (t : ℝ) from hut, hfu⟩
      have _ : (𝓝[<] t).NeBot := hnebot
      obtain ⟨u, hqu, hut, hfu⟩ := hnev.exists
      have hu_idx : q ≤ (u : ℝ) ∧ (u : ℝ) ≤ r :=
        ⟨hqu.le, le_trans hut.le htr⟩
      let u' : {v : Set.Icc (0 : ℝ) 1 // q ≤ (v : ℝ) ∧ (v : ℝ) ≤ r} := ⟨u, hu_idx⟩
      have hle' : infIntervalD f q r ≤ f u := ciInf_le (bddBelow_range_subtype f) u'
      exact (lt_irrefl _) (hle'.trans_lt hfu)
  exact le_antisymm hle hmle

/-! ### Stochastic and order-theoretic transfer lemmas -/

private lemma tendsto_psi_atTop (hT : T.Admissible) :
    Tendsto T.psi atTop atTop := by
  have h := (tendsto_psi_div_atTop hT).atTop_mul_atTop₀
    (tendsto_id : Tendsto (fun l : ℝ => l) atTop atTop)
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with l hl
  simp only [id_eq]
  field_simp [hl]

/-- Almost surely, the process takes a negative value before any positive time. -/
private lemma ae_exists_neg_before (hT : T.Admissible) (hX : IsLevyProcess T X P)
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

private lemma ae_notMem_bridge_restrict (hX : IsLevyProcess T X P)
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

private lemma continuousAt_of_leftLim_eq {T : ℝ} (f : D T ℝ) {t : Set.Icc (0 : ℝ) T}
    (h : Function.leftLim f t = f t) : ContinuousAt f t := by
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, (isCadlag f).isRightContinuous t⟩
  have hlim := (isCadlag f).tendsto_nhdsLT_leftLim t
  rw [h] at hlim
  exact hlim

private lemma map_shift_eval_absolutelyContinuous (hX : IsLevyProcess T X P)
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
private lemma infIntervalD_DLoc_restrict (f : DLoc) {qT rT : ℝ≥0} (hqr : qT ≤ rT) :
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
private lemma indepFun_of_triple_measure {U V W : Ω → ℝ}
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
private lemma measure_eq_zero_of_indepFun_of_absolutelyContinuous {V Z : Ω → ℝ}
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

private lemma restrict_proof_irrel {T a : ℝ} (h1 h2 : a ≤ T) (f : D T ℝ) :
    BGW.Skorokhod.restrict h1 f = BGW.Skorokhod.restrict h2 f := by
  apply BGW.Skorokhod.ext
  intro t
  exact congrArg f (Subtype.ext rfl)

private lemma measurable_DLoc_shift_const (s : ℝ≥0) :
    Measurable (fun f : DLoc => DLoc.shift s f) :=
  DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id)

/-- For fixed rationals `p < q < r < 1`, the prefix infimum on `[0, p]` and the interval infimum
on `[q, r]` almost surely do not coincide for the bridge. -/
private lemma ae_infPrefix_ne_infInterval_bridge
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hpos : 0 < transitionDensity X P 1 0) {p q r : ℚ}
    (hp0 : (0 : ℝ) < p) (hpq : (p : ℝ) < q) (hqr : (q : ℝ) < r) (hr1 : (r : ℝ) < 1) :
    ∀ᵐ f : D 1 ℝ ∂Q,
      infPrefixD (BGW.Skorokhod.restrict (show (r : ℝ) ≤ 1 from hr1.le) f) (p : ℝ) ≠
        infIntervalD (BGW.Skorokhod.restrict (show (r : ℝ) ≤ 1 from hr1.le) f) (q : ℝ) (r : ℝ) := by
  let pT : ℝ≥0 := ⟨(p : ℝ), le_of_lt hp0⟩
  let qT : ℝ≥0 := ⟨(q : ℝ), le_of_lt (lt_trans hp0 hpq)⟩
  let rT : ℝ≥0 := ⟨(r : ℝ), le_of_lt (lt_trans (lt_trans hp0 hpq) hqr)⟩
  have hpTqT : pT ≤ qT := by
    change (p : ℝ) ≤ (q : ℝ)
    exact hpq.le
  have hqTrT : qT ≤ rT := by
    change (q : ℝ) ≤ (r : ℝ)
    exact hqr.le
  have hpTrT : pT ≤ rT := le_trans hpTqT hqTrT
  have hpTqT_lt : pT < qT := by
    change (p : ℝ) < (q : ℝ)
    exact hpq
  have hrT1 : (rT : ℝ) < 1 := by
    change (r : ℝ) < 1
    exact hr1
  let A : Ω → D (pT : ℝ) ℝ := fun ω => DLoc.restrict pT (X ω)
  let Y : Ω → DLoc := fun ω => DLoc.shift pT (X ω)
  let B : Ω → D ((qT - pT : ℝ≥0) : ℝ) ℝ := fun ω => DLoc.restrict (qT - pT) (Y ω)
  let C : Ω → D ((rT - qT : ℝ≥0) : ℝ) ℝ := fun ω =>
    DLoc.restrict (rT - qT) (DLoc.shift qT (X ω))
  let topP : Set.Icc (0 : ℝ) (pT : ℝ) := ⟨(pT : ℝ), pT.2, le_rfl⟩
  let topQ : Set.Icc (0 : ℝ) ((qT - pT : ℝ≥0) : ℝ) :=
    ⟨((qT - pT : ℝ≥0) : ℝ), (qT - pT).2, le_rfl⟩
  let F : D (pT : ℝ) ℝ → ℝ := fun g => infPrefixD g (pT : ℝ) - g topP
  let G : D ((qT - pT : ℝ≥0) : ℝ) ℝ → ℝ := fun g => g topQ
  let H : D ((rT - qT : ℝ≥0) : ℝ) ℝ → ℝ := fun g =>
    infPrefixD g ((rT - qT : ℝ≥0) : ℝ)
  let U : Ω → ℝ := fun ω => F (A ω)
  let V : Ω → ℝ := fun ω => G (B ω)
  let W : Ω → ℝ := fun ω => H (C ω)
  have hA_meas : Measurable A := (DLoc.measurable_restrict pT).comp hX.measurable
  have hY_meas : Measurable Y := (measurable_DLoc_shift_const pT).comp hX.measurable
  have hB_meas : Measurable B := (DLoc.measurable_restrict (qT - pT)).comp hY_meas
  have hC_meas : Measurable C :=
    (DLoc.measurable_restrict (rT - qT)).comp
      ((measurable_DLoc_shift_const qT).comp hX.measurable)
  have hF_meas : Measurable F := by
    have hinf : Measurable (fun g : D (pT : ℝ) ℝ => infPrefixD g (pT : ℝ)) :=
      measurable_infPrefixD (T := (pT : ℝ)) (pT : ℝ)
    have htop : Measurable (fun g : D (pT : ℝ) ℝ => g topP) := measurable_eval topP
    exact hinf.sub htop
  have hG_meas : Measurable G := measurable_eval topQ
  have hH_meas : Measurable H :=
    measurable_infPrefixD (T := ((rT - qT : ℝ≥0) : ℝ)) ((rT - qT : ℝ≥0) : ℝ)
  have hU_meas : Measurable U := hF_meas.comp hA_meas
  have hV_meas : Measurable V := hG_meas.comp hB_meas
  have hW_meas : Measurable W := hH_meas.comp hC_meas
  have hU_eq : ∀ ω, U ω =
      infPrefixD (DLoc.restrict rT (X ω)) (p : ℝ) - DLoc.eval pT (X ω) := by
    intro ω
    unfold U F A
    change infPrefixD (DLoc.restrict pT (X ω)) (p : ℝ) - (DLoc.restrict pT (X ω)) topP =
      infPrefixD (DLoc.restrict rT (X ω)) (p : ℝ) - DLoc.eval pT (X ω)
    have hrest : BGW.Skorokhod.restrict (show (pT : ℝ) ≤ (rT : ℝ) from hpTrT)
        (DLoc.restrict rT (X ω)) = DLoc.restrict pT (X ω) :=
      DLoc.restrict_restrict hpTrT (X ω)
    have h1 := infPrefixD_restrict (T := (rT : ℝ)) (a := (pT : ℝ)) pT.2 hpTrT
      (DLoc.restrict rT (X ω)) (p : ℝ) hp0.le (by rfl)
    rw [hrest] at h1
    rw [h1]
    rfl
  have hV_eq : ∀ ω, V ω = DLoc.eval qT (X ω) - DLoc.eval pT (X ω) := by
    intro ω
    unfold V G B Y
    change DLoc.eval (qT - pT) (DLoc.shift pT (X ω)) = _
    change DLoc.eval (pT + (qT - pT)) (X ω) - DLoc.eval pT (X ω) = _
    rw [add_tsub_cancel_of_le hpTqT]
  have hW_eq : ∀ ω, infIntervalD (DLoc.restrict rT (X ω)) (q : ℝ) (r : ℝ) =
      DLoc.eval qT (X ω) + W ω := by
    intro ω
    unfold W H C
    exact infIntervalD_DLoc_restrict (X ω) hqTrT
  -- independence of the three pieces
  have hAY : IndepFun A Y P := hX.indepFun_restrict_shift pT
  let φ : DLoc → D ((qT - pT : ℝ≥0) : ℝ) ℝ × D ((rT - qT : ℝ≥0) : ℝ) ℝ :=
    fun y => (DLoc.restrict (qT - pT) y,
      DLoc.restrict (rT - qT) (DLoc.shift (qT - pT) y))
  have hφ_meas : Measurable φ :=
    (DLoc.measurable_restrict (qT - pT)).prodMk
      ((DLoc.measurable_restrict (rT - qT)).comp (measurable_DLoc_shift_const (qT - pT)))
  have hφ_eq : ∀ ω, φ (Y ω) = (B ω, C ω) := by
    intro ω
    have hC : DLoc.restrict (rT - qT) (DLoc.shift (qT - pT) (Y ω)) = C ω := by
      unfold C Y
      rw [DLoc.shift_shift, add_tsub_cancel_of_le hpTqT]
    exact Prod.ext rfl hC
  have hAB : IndepFun A (fun ω => (B ω, C ω)) P := by
    have h := hAY.comp measurable_id hφ_meas
    refine h.congr (Filter.Eventually.of_forall fun ω => rfl)
      (Filter.Eventually.of_forall fun ω => hφ_eq ω)
  have hBC : IndepFun B C P := by
    have h0 := (hX.shift pT).indepFun_restrict_shift (qT - pT)
    have h := h0.comp measurable_id (DLoc.measurable_restrict (rT - qT))
    refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
      (Filter.Eventually.of_forall fun ω => ?_)
    · rfl
    · change DLoc.restrict (rT - qT) (DLoc.shift (qT - pT) (DLoc.shift pT (X ω))) = C ω
      unfold C
      rw [DLoc.shift_shift, add_tsub_cancel_of_le hpTqT]
  have htriple : ∀ (sU sV sW : Set ℝ),
      MeasurableSet sU → MeasurableSet sV → MeasurableSet sW →
      P {ω | U ω ∈ sU ∧ V ω ∈ sV ∧ W ω ∈ sW} =
        P {ω | U ω ∈ sU} * P {ω | V ω ∈ sV} * P {ω | W ω ∈ sW} := by
    intro sU sV sW hsU hsV hsW
    let E0 : Set (D (pT : ℝ) ℝ) := F ⁻¹' sU
    let E1 : Set (D ((qT - pT : ℝ≥0) : ℝ) ℝ) := G ⁻¹' sV
    let E2 : Set (D ((rT - qT : ℝ≥0) : ℝ) ℝ) := H ⁻¹' sW
    have hE0 : MeasurableSet E0 := hF_meas hsU
    have hE1 : MeasurableSet E1 := hG_meas hsV
    have hE2 : MeasurableSet E2 := hH_meas hsW
    have hI1 : {ω | A ω ∈ E0 ∧ B ω ∈ E1 ∧ C ω ∈ E2} =
        A ⁻¹' E0 ∩ (fun ω => (B ω, C ω)) ⁻¹' (E1 ×ˢ E2) := by
      ext ω
      simp [Set.mem_prod]
    have hI2 : (fun ω => (B ω, C ω)) ⁻¹' (E1 ×ˢ E2) =
        B ⁻¹' E1 ∩ C ⁻¹' E2 := by
      ext ω
      simp [Set.mem_prod]
    have hEvent : {ω | U ω ∈ sU ∧ V ω ∈ sV ∧ W ω ∈ sW} =
        {ω | A ω ∈ E0 ∧ B ω ∈ E1 ∧ C ω ∈ E2} := rfl
    have hprobU : P (A ⁻¹' E0) = P {ω | U ω ∈ sU} := rfl
    have hprobV : P (B ⁻¹' E1) = P {ω | V ω ∈ sV} := rfl
    have hprobW : P (C ⁻¹' E2) = P {ω | W ω ∈ sW} := rfl
    rw [hEvent, hI1]
    rw [hAB.measure_inter_preimage_eq_mul (s := E0) (t := E1 ×ˢ E2) hE0 (hE1.prod hE2)]
    rw [hI2, hBC.measure_inter_preimage_eq_mul (s := E1) (t := E2) hE1 hE2]
    rw [hprobU, hprobV, hprobW]
    ring
  have hVZ : IndepFun V (fun ω => U ω - W ω) P := by
    have h := (indepFun_of_triple_measure hU_meas hV_meas hW_meas htriple).comp
      measurable_id (measurable_fst.sub measurable_snd)
    simpa [Function.comp_def] using h
  have hVlaw : P.map V ≪ volume := by
    have hVshift : V = fun ω => DLoc.eval (qT - pT) (DLoc.shift pT (X ω)) := by
      funext ω
      change DLoc.eval (qT - pT) (DLoc.shift pT (X ω)) = _
      rfl
    rw [hVshift]
    exact map_shift_eval_absolutelyContinuous hX hint hpTqT_lt
  have hVZ_eq : P {ω | V ω = U ω - W ω} = 0 :=
    measure_eq_zero_of_indepFun_of_absolutelyContinuous hV_meas
      (hU_meas.sub hW_meas) hVZ hVlaw
  -- assemble the bad event
  let bad : Set (D (rT : ℝ) ℝ) :=
    {g | infPrefixD g (p : ℝ) = infIntervalD g (q : ℝ) (r : ℝ)}
  have hbad_meas : MeasurableSet bad :=
    measurableSet_eq_fun (measurable_infPrefixD (p : ℝ))
      (measurable_infIntervalD (q : ℝ) (r : ℝ))
  have hzero : P ((fun ω => DLoc.restrict rT (X ω)) ⁻¹' bad) = 0 := by
    apply measure_mono_null ?_ hVZ_eq
    intro ω hω
    have h1 := hU_eq ω
    have h2 := hV_eq ω
    have h3 := hW_eq ω
    have heq : infPrefixD (DLoc.restrict rT (X ω)) (p : ℝ) =
        infIntervalD (DLoc.restrict rT (X ω)) (q : ℝ) (r : ℝ) := hω
    change V ω = U ω - W ω
    linarith
  have hnotin := ae_notMem_bridge_restrict hX hint hQ hpos (a := rT)
    (by change (0 : ℝ) < (r : ℝ); linarith) hrT1 hbad_meas hzero
  refine hnotin.mono fun f hf => ?_
  have hreq : BGW.Skorokhod.restrict (show (r : ℝ) ≤ 1 from hr1.le) f =
      BGW.Skorokhod.restrict (show (rT : ℝ) ≤ 1 from hrT1.le) f :=
    restrict_proof_irrel _ _ f
  change BGW.Skorokhod.restrict (show (r : ℝ) ≤ 1 from hr1.le) f ∉
    {g : D (r : ℝ) ℝ | infPrefixD g (p : ℝ) = infIntervalD g (q : ℝ) (r : ℝ)}
  rw [hreq]
  change BGW.Skorokhod.restrict (show (rT : ℝ) ≤ 1 from hrT1.le) f ∉ bad
  exact hf

/-! ### Jump properties on bridge prefixes -/

private lemma leftLim_restrict_compact {T a : ℝ} (haT : a ≤ T) (g : D T ℝ)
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

private lemma measurable_dloc_leftLim₂ :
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

private def BadJumpOn (T : ℝ≥0) (g : D (T : ℝ) ℝ) : Prop :=
  ∃ t : Set.Icc (0 : ℝ) (T : ℝ), 0 < (t : ℝ) ∧
    0 < g t - Function.leftLim g t ∧
    ∀ s : Set.Icc (0 : ℝ) (T : ℝ), (s : ℝ) < (t : ℝ) → Function.leftLim g t ≤ g s

/-- A negative jump. -/
private def NegJumpOn (T : ℝ≥0) (g : D (T : ℝ) ℝ) : Prop :=
  ∃ t : Set.Icc (0 : ℝ) (T : ℝ), g t < Function.leftLim g t

private noncomputable def coverTime (T : ℝ≥0) (n : ℕ) (g : D (T : ℝ) ℝ) : ℝ≥0 :=
  (BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g)).untopD 0

private lemma measurable_coverTime (T : ℝ≥0) (n : ℕ) :
    Measurable (coverTime T n) := by
  have h : Measurable (fun g : D (T : ℝ) ℝ =>
      BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g)) :=
    (BGW.Skorokhod.localJumpTimeCover_spec.1 n).comp (BGW.Skorokhod.measurable_extendToDLoc T)
  exact h.untopD 0

private def BadJumpCov (T : ℝ≥0) (n : ℕ) (g : D (T : ℝ) ℝ) : Prop :=
  let τ := coverTime T n g
  let F := BGW.Skorokhod.extendToDLoc T g
  0 < (τ : ℝ) ∧ (τ : ℝ) ≤ (T : ℝ) ∧
    0 < DLoc.eval τ F - Function.leftLim (fun s => DLoc.eval s F) τ ∧
    ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) < (τ : ℝ) →
      Function.leftLim (fun s => DLoc.eval s F) τ ≤
        DLoc.eval (Real.toNNReal (r : ℝ)) F

private def NegJumpCov (T : ℝ≥0) (n : ℕ) (g : D (T : ℝ) ℝ) : Prop :=
  let τ := coverTime T n g
  let F := BGW.Skorokhod.extendToDLoc T g
  0 < (τ : ℝ) ∧ (τ : ℝ) ≤ (T : ℝ) ∧
    DLoc.eval τ F < Function.leftLim (fun s => DLoc.eval s F) τ

private lemma measurableSet_badJumpCov (T : ℝ≥0) (n : ℕ) :
    MeasurableSet {g : D (T : ℝ) ℝ | BadJumpCov T n g} := by
  let τ : D (T : ℝ) ℝ → ℝ≥0 := coverTime T n
  let F : D (T : ℝ) ℝ → DLoc := BGW.Skorokhod.extendToDLoc T
  have hτ : Measurable τ := measurable_coverTime T n
  have hF : Measurable F := BGW.Skorokhod.measurable_extendToDLoc T
  have hτR : Measurable (fun g => (τ g : ℝ)) :=
    measurable_coe_nnreal_real.comp hτ
  have hEvalτ : Measurable (fun g => DLoc.eval (τ g) (F g)) :=
    DLoc.measurable_eval₂.comp (hF.prodMk hτ)
  have hLeftτ : Measurable (fun g =>
      Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)) := by
    have h := measurable_dloc_leftLim₂.comp (hF.prodMk hτ)
    simpa [DLoc.eval, Function.comp_def] using h
  have hEvalR (r : ℚ) : Measurable (fun g =>
      DLoc.eval (Real.toNNReal (r : ℝ)) (F g)) :=
    (DLoc.measurable_eval _).comp hF
  have h1 : MeasurableSet {g : D (T : ℝ) ℝ | 0 < (τ g : ℝ)} :=
    measurableSet_lt measurable_const hτR
  have h2 : MeasurableSet {g : D (T : ℝ) ℝ | (τ g : ℝ) ≤ (T : ℝ)} :=
    measurableSet_le hτR measurable_const
  have h3 : MeasurableSet {g : D (T : ℝ) ℝ |
      0 < DLoc.eval (τ g) (F g) - Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} :=
    measurableSet_lt measurable_const (hEvalτ.sub hLeftτ)
  have h4 : MeasurableSet {g : D (T : ℝ) ℝ | ∀ r : ℚ, 0 ≤ (r : ℝ) →
      (r : ℝ) < (τ g : ℝ) →
      Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
        DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} := by
    have hset : {g : D (T : ℝ) ℝ | ∀ r : ℚ, 0 ≤ (r : ℝ) →
        (r : ℝ) < (τ g : ℝ) →
        Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
          DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} =
        ⋂ r : ℚ, {g : D (T : ℝ) ℝ | 0 ≤ (r : ℝ) → (r : ℝ) < (τ g : ℝ) →
          Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
            DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} := by
      ext g
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    apply MeasurableSet.iInter
    intro r
    have hA : MeasurableSet {g : D (T : ℝ) ℝ | (r : ℝ) < 0} :=
      measurableSet_lt measurable_const measurable_const
    have hB : MeasurableSet {g : D (T : ℝ) ℝ | (τ g : ℝ) ≤ (r : ℝ)} :=
      measurableSet_le hτR measurable_const
    have hC : MeasurableSet {g : D (T : ℝ) ℝ |
        Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
          DLoc.eval (Real.toNNReal (r : ℝ)) (F g)} :=
      measurableSet_le hLeftτ (hEvalR r)
    convert hA.union (hB.union hC) using 1
    ext g
    constructor
    · intro hg
      by_cases hr0 : (r : ℝ) < 0
      · exact Or.inl hr0
      · by_cases hlt : (r : ℝ) < (τ g : ℝ)
        · exact Or.inr (Or.inr (hg (le_of_not_gt hr0) hlt))
        · exact Or.inr (Or.inl (le_of_not_gt hlt))
    · rintro (hneg | hleT | hleE)
      · intro _
        have hrneg : (r : ℝ) < 0 := hneg
        linarith
      · intro h0 hlt
        have hle : (τ g : ℝ) ≤ (r : ℝ) := hleT
        linarith
      · intro _ _
        exact hleE
  have hset : {g : D (T : ℝ) ℝ | BadJumpCov T n g} =
      {g | 0 < (τ g : ℝ)} ∩ ({g | (τ g : ℝ) ≤ (T : ℝ)} ∩
        ({g | 0 < DLoc.eval (τ g) (F g) -
            Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} ∩
          {g | ∀ r : ℚ, 0 ≤ (r : ℝ) → (r : ℝ) < (τ g : ℝ) →
            Function.leftLim (fun s => DLoc.eval s (F g)) (τ g) ≤
              DLoc.eval (Real.toNNReal (r : ℝ)) (F g)})) := by
    rfl
  rw [hset]
  exact h1.inter (h2.inter (h3.inter h4))

private lemma measurableSet_negJumpCov (T : ℝ≥0) (n : ℕ) :
    MeasurableSet {g : D (T : ℝ) ℝ | NegJumpCov T n g} := by
  let τ : D (T : ℝ) ℝ → ℝ≥0 := coverTime T n
  let F : D (T : ℝ) ℝ → DLoc := BGW.Skorokhod.extendToDLoc T
  have hτ : Measurable τ := measurable_coverTime T n
  have hF : Measurable F := BGW.Skorokhod.measurable_extendToDLoc T
  have hτR : Measurable (fun g => (τ g : ℝ)) :=
    measurable_coe_nnreal_real.comp hτ
  have hEvalτ : Measurable (fun g => DLoc.eval (τ g) (F g)) :=
    DLoc.measurable_eval₂.comp (hF.prodMk hτ)
  have hLeftτ : Measurable (fun g =>
      Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)) := by
    have h := measurable_dloc_leftLim₂.comp (hF.prodMk hτ)
    simpa [DLoc.eval, Function.comp_def] using h
  have h1 : MeasurableSet {g : D (T : ℝ) ℝ | 0 < (τ g : ℝ)} :=
    measurableSet_lt measurable_const hτR
  have h2 : MeasurableSet {g : D (T : ℝ) ℝ | (τ g : ℝ) ≤ (T : ℝ)} :=
    measurableSet_le hτR measurable_const
  have h3 : MeasurableSet {g : D (T : ℝ) ℝ |
      DLoc.eval (τ g) (F g) < Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)} :=
    measurableSet_lt hEvalτ hLeftτ
  have hset : {g : D (T : ℝ) ℝ | NegJumpCov T n g} =
      {g | 0 < (τ g : ℝ)} ∩ ({g | (τ g : ℝ) ≤ (T : ℝ)} ∩
        {g | DLoc.eval (τ g) (F g) <
          Function.leftLim (fun s => DLoc.eval s (F g)) (τ g)}) := by
    rfl
  rw [hset]
  exact h1.inter (h2.inter h3)

private lemma extendToDLoc_eval {T : ℝ≥0} (g : D (T : ℝ) ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    DLoc.eval t (BGW.Skorokhod.extendToDLoc T g) =
      g ⟨(t : ℝ), NNReal.coe_nonneg t, by exact_mod_cast ht⟩ := by
  change g ⟨min (t : ℝ) (T : ℝ), le_min (NNReal.coe_nonneg t) (NNReal.coe_nonneg T),
      min_le_right _ _⟩ = g ⟨(t : ℝ), NNReal.coe_nonneg t, by exact_mod_cast ht⟩
  congr 1
  apply Subtype.ext
  exact min_eq_left (by exact_mod_cast ht)

private lemma extendToDLoc_leftLim {T : ℝ≥0} (g : D (T : ℝ) ℝ) {t : ℝ≥0}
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

private lemma extendToDLoc_eval_Icc {T : ℝ≥0} (g : D (T : ℝ) ℝ) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    DLoc.eval ⟨(t : ℝ), t.2.1⟩ (BGW.Skorokhod.extendToDLoc T g) = g t := by
  have h := extendToDLoc_eval g (t := ⟨(t : ℝ), t.2.1⟩) (by exact_mod_cast t.2.2)
  have he : (⟨(↑(⟨(t : ℝ), t.2.1⟩ : ℝ≥0) : ℝ), (⟨(t : ℝ), t.2.1⟩ : ℝ≥0).2,
      by exact_mod_cast t.2.2⟩ : Set.Icc (0 : ℝ) (T : ℝ)) = t := by
    apply Subtype.ext
    rfl
  exact h.trans (congrArg g he)

private lemma extendToDLoc_leftLim_Icc {T : ℝ≥0} (g : D (T : ℝ) ℝ)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) (ht : 0 < (t : ℝ)) :
    Function.leftLim (fun s => DLoc.eval s (BGW.Skorokhod.extendToDLoc T g))
        ⟨(t : ℝ), t.2.1⟩ = Function.leftLim g t := by
  have h := extendToDLoc_leftLim g (t := ⟨(t : ℝ), t.2.1⟩) ht (by exact_mod_cast t.2.2)
  have he : (⟨(↑(⟨(t : ℝ), t.2.1⟩ : ℝ≥0) : ℝ), (⟨(t : ℝ), t.2.1⟩ : ℝ≥0).2,
      by exact_mod_cast t.2.2⟩ : Set.Icc (0 : ℝ) (T : ℝ)) = t := by
    apply Subtype.ext
    rfl
  exact h.trans (congrArg (Function.leftLim g) he)

private lemma exists_rat_seq_right {x y : ℝ} (hxy : x < y) :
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

private lemma badJumpOn_iff (T : ℝ≥0) (g : D (T : ℝ) ℝ) :
    BadJumpOn T g ↔ ∃ n : ℕ, BadJumpCov T n g := by
  constructor
  · rintro ⟨t, htpos, htjump, hpast⟩
    let F := BGW.Skorokhod.extendToDLoc T g
    have ht_eval : DLoc.eval ⟨(t : ℝ), t.2.1⟩ F = g t := extendToDLoc_eval_Icc g t
    have ht_lim : Function.leftLim (fun s => DLoc.eval s F) ⟨(t : ℝ), t.2.1⟩ =
        Function.leftLim g t := extendToDLoc_leftLim_Icc g t htpos
    have hne : DLoc.eval ⟨(t : ℝ), t.2.1⟩ F ≠
        Function.leftLim (fun s => DLoc.eval s F) ⟨(t : ℝ), t.2.1⟩ := by
      rw [ht_eval, ht_lim]
      exact ne_of_gt (sub_pos.mp htjump)
    obtain ⟨n, hn⟩ := BGW.Skorokhod.localJumpTimeCover_spec.2 F
      ⟨(t : ℝ), t.2.1⟩ htpos hne
    refine ⟨n, ?_⟩
    have hτ : coverTime T n g = ⟨(t : ℝ), t.2.1⟩ := by
      change (BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g)).untopD 0 =
        ⟨(t : ℝ), t.2.1⟩
      have hn' : BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g) =
          WithTop.some (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) := hn
      rw [hn']
      rfl
    simp only [BadJumpCov]
    rw [hτ]
    refine ⟨htpos, by exact_mod_cast t.2.2, ?_, ?_⟩
    · rw [ht_eval, ht_lim]
      exact htjump
    · intro r hr0 hrt
      have hrT : (Real.toNNReal (r : ℝ) : ℝ≥0) ≤ T := by
        apply NNReal.coe_le_coe.mp
        calc (Real.toNNReal (r : ℝ) : ℝ) = (r : ℝ) := Real.coe_toNNReal _ hr0
          _ ≤ (T : ℝ) := (le_of_lt hrt).trans (by exact_mod_cast t.2.2)
      let s : Set.Icc (0 : ℝ) (T : ℝ) :=
        ⟨(Real.toNNReal (r : ℝ) : ℝ), NNReal.coe_nonneg (Real.toNNReal (r : ℝ)),
          NNReal.coe_le_coe.mp hrT⟩
      have hst : (s : ℝ) < (t : ℝ) := by
        change (Real.toNNReal (r : ℝ) : ℝ) < (t : ℝ)
        rw [Real.coe_toNNReal _ hr0]
        exact hrt
      have hle := hpast s hst
      have hval : DLoc.eval (Real.toNNReal (r : ℝ)) F = g s := by
        have h := extendToDLoc_eval g (t := Real.toNNReal (r : ℝ)) hrT
        simpa [F, s] using h
      rw [ht_lim, hval]
      exact hle
  · rintro ⟨n, hτpos, hτT, hjumpF, hrat⟩
    let τ := coverTime T n g
    let F := BGW.Skorokhod.extendToDLoc T g
    let t : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(τ : ℝ), τ.2, by exact_mod_cast hτT⟩
    have hval : DLoc.eval τ F = g t := extendToDLoc_eval_Icc g t
    have hlim : Function.leftLim (fun s => DLoc.eval s F) τ = Function.leftLim g t :=
      extendToDLoc_leftLim_Icc g t hτpos
    refine ⟨t, hτpos, ?_, ?_⟩
    · rw [← hval, ← hlim]
      exact hjumpF
    · intro s hs
      have hst : (s : ℝ) < (τ : ℝ) := hs
      obtain ⟨q, hq, hq_tendsto⟩ := exists_rat_seq_right hst
      let u : ℕ → Set.Icc (0 : ℝ) (T : ℝ) := fun k =>
        ⟨(q k : ℝ), le_trans s.2.1 (hq k).1.le, by
          exact le_trans (hq k).2.le (by exact_mod_cast hτT)⟩
      have hrat_k (k : ℕ) : Function.leftLim (fun s => DLoc.eval s F) τ ≤ g (u k) := by
        have hq_nonneg : (0 : ℝ) ≤ (q k : ℝ) := le_trans s.2.1 (hq k).1.le
        have h := hrat (q k) hq_nonneg (hq k).2
        have heval : DLoc.eval (Real.toNNReal (q k : ℝ)) F = g (u k) := by
          have h1 : DLoc.eval ⟨(q k : ℝ), hq_nonneg⟩ F = g (u k) :=
            extendToDLoc_eval_Icc g (u k)
          rw [← h1]
          congr 1
          apply Subtype.ext
          exact Real.coe_toNNReal (q k : ℝ) hq_nonneg
        rwa [heval] at h
      have hu_within : Tendsto u atTop (𝓝[>] s) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · apply tendsto_subtype_rng.mpr
          simpa [u] using hq_tendsto
        · filter_upwards with k
          exact (hq k).1
      have hglim : Tendsto (fun k => g (u k)) atTop (𝓝 (g s)) :=
        (g.2.isRightContinuous s).tendsto.comp hu_within
      have hres : Function.leftLim (fun s => DLoc.eval s F) τ ≤ g s :=
        ge_of_tendsto' hglim hrat_k
      rwa [hlim] at hres

private lemma negJumpOn_iff (T : ℝ≥0) (g : D (T : ℝ) ℝ) :
    NegJumpOn T g ↔ ∃ n : ℕ, NegJumpCov T n g := by
  constructor
  · rintro ⟨t, hneg⟩
    have htpos : 0 < (t : ℝ) := by
      by_contra hle
      have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp hle) t.2.1
      have hbot : IsBot t := by intro u; change (t : ℝ) ≤ (u : ℝ); simp [ht0]; exact u.2.1
      rw [leftLim_eq_of_isBot hbot] at hneg
      exact lt_irrefl _ hneg
    let F := BGW.Skorokhod.extendToDLoc T g
    have hval : DLoc.eval ⟨(t : ℝ), t.2.1⟩ F = g t := extendToDLoc_eval_Icc g t
    have hlim : Function.leftLim (fun s => DLoc.eval s F) ⟨(t : ℝ), t.2.1⟩ =
        Function.leftLim g t := extendToDLoc_leftLim_Icc g t htpos
    have hne : DLoc.eval ⟨(t : ℝ), t.2.1⟩ F ≠
        Function.leftLim (fun s => DLoc.eval s F) ⟨(t : ℝ), t.2.1⟩ := by
      rw [hval, hlim]
      exact ne_of_lt hneg
    obtain ⟨n, hn⟩ := BGW.Skorokhod.localJumpTimeCover_spec.2 F
      ⟨(t : ℝ), t.2.1⟩ htpos hne
    refine ⟨n, ?_⟩
    have hτ : coverTime T n g = ⟨(t : ℝ), t.2.1⟩ := by
      change (BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g)).untopD 0 =
        ⟨(t : ℝ), t.2.1⟩
      have hn' : BGW.Skorokhod.localJumpTimeCover n (BGW.Skorokhod.extendToDLoc T g) =
          WithTop.some (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) := hn
      rw [hn']
      rfl
    simp only [NegJumpCov]
    rw [hτ]
    exact ⟨htpos, by exact_mod_cast t.2.2, by rwa [hval, hlim]⟩
  · rintro ⟨n, hτpos, hτT, hnegF⟩
    let τ := coverTime T n g
    let F := BGW.Skorokhod.extendToDLoc T g
    let t : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(τ : ℝ), τ.2, by exact_mod_cast hτT⟩
    have hval : DLoc.eval τ F = g t := extendToDLoc_eval_Icc g t
    have hlim : Function.leftLim (fun s => DLoc.eval s F) τ = Function.leftLim g t :=
      extendToDLoc_leftLim_Icc g t hτpos
    refine ⟨t, ?_⟩
    rw [← hval, ← hlim]
    exact hnegF

private lemma measurableSet_badJumpOn (T : ℝ≥0) :
    MeasurableSet {g : D (T : ℝ) ℝ | BadJumpOn T g} := by
  have hset : {g : D (T : ℝ) ℝ | BadJumpOn T g} =
      ⋃ n : ℕ, {g : D (T : ℝ) ℝ | BadJumpCov T n g} := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact badJumpOn_iff T g
  rw [hset]
  exact MeasurableSet.iUnion fun n => measurableSet_badJumpCov T n

private lemma measurableSet_negJumpOn (T : ℝ≥0) :
    MeasurableSet {g : D (T : ℝ) ℝ | NegJumpOn T g} := by
  have hset : {g : D (T : ℝ) ℝ | NegJumpOn T g} =
      ⋃ n : ℕ, {g : D (T : ℝ) ℝ | NegJumpCov T n g} := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact negJumpOn_iff T g
  rw [hset]
  exact MeasurableSet.iUnion fun n => measurableSet_negJumpCov T n

private lemma leftLim_DLoc_restrict (T : ℝ≥0) (f : DLoc)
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

private lemma not_badJumpOn_restrict_of_good {f : DLoc} {T : ℝ≥0}
    (hgood : ∀ r : ℝ≥0, 0 < pathJump f r →
      ∃ s < r, DLoc.eval s f < Function.leftLim (fun u => DLoc.eval u f) r) :
    ¬ BadJumpOn T (DLoc.restrict T f) := by
  rintro ⟨t, htpos, htjump, hpast⟩
  have hpath : 0 < pathJump f ⟨(t : ℝ), t.2.1⟩ := by
    have hval : (DLoc.restrict T f) t = DLoc.eval ⟨(t : ℝ), t.2.1⟩ f := rfl
    have hlim := leftLim_DLoc_restrict T f t
    rw [hval, hlim] at htjump
    exact htjump
  obtain ⟨s, hsr, hslow⟩ := hgood ⟨(t : ℝ), t.2.1⟩ hpath
  have hsT : s ≤ T := (le_of_lt hsr).trans (by exact_mod_cast t.2.2)
  let s' : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(s : ℝ), s.2, by exact_mod_cast hsT⟩
  have hs'_lt : (s' : ℝ) < (t : ℝ) := by exact_mod_cast hsr
  have hle := hpast s' hs'_lt
  have hval_s : (DLoc.restrict T f) s' = DLoc.eval s f := rfl
  have hlim' := leftLim_DLoc_restrict T f t
  rw [hval_s, hlim'] at hle
  exact not_lt_of_ge hle hslow

private lemma not_negJumpOn_restrict_of_noNeg {f : DLoc} {T : ℝ≥0}
    (hnoneg : ∀ r : ℝ≥0,
      Function.leftLim (fun u => DLoc.eval u f) r ≤ DLoc.eval r f) :
    ¬ NegJumpOn T (DLoc.restrict T f) := by
  rintro ⟨t, hneg⟩
  have htpos : 0 < (t : ℝ) := by
    by_contra hle
    have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp hle) t.2.1
    have hbot : IsBot t := by intro u; change (t : ℝ) ≤ (u : ℝ); simp [ht0]; exact u.2.1
    rw [leftLim_eq_of_isBot hbot] at hneg
    exact lt_irrefl _ hneg
  have hval : (DLoc.restrict T f) t = DLoc.eval ⟨(t : ℝ), t.2.1⟩ f := rfl
  have hlim := leftLim_DLoc_restrict T f t
  rw [hval, hlim] at hneg
  exact not_lt_of_ge (hnoneg ⟨(t : ℝ), t.2.1⟩) hneg

private lemma ae_not_badJumpOn_prefix (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (_hint : HasIntegrableCharFun X P) (_hpos : 0 < transitionDensity X P 1 0)
    (hQ : IsBridgeLaw X P Q)
    (hsup : ∀ K : ℝ≥0, 0 < K → ∀ᵐ ω ∂P, 0 < runSup (X ω) K)
    (a : ℝ≥0) (ha0 : 0 < a) (ha1 : (a : ℝ) < 1) :
    ∀ᵐ f : D 1 ℝ ∂Q, ¬ BadJumpOn a (BGW.Skorokhod.restrict ha1.le f) := by
  classical
  rw [ae_iff]
  simp only [not_not]
  change Q ((BGW.Skorokhod.restrict ha1.le) ⁻¹' {g : D a ℝ | BadJumpOn a g}) = 0
  have hgoodX := ae_exists_lt_leftLim_of_jump hT hX hsup
  have hmeasB := measurableSet_badJumpOn a
  have hmeasR := BGW.Skorokhod.measurable_restrict ha1.le
  have hpre : P ((fun ω => DLoc.restrict a (X ω)) ⁻¹'
      {g : D a ℝ | BadJumpOn a g}) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hgoodX)
    intro ω hω
    exact fun hgood => not_badJumpOn_restrict_of_good hgood hω
  have hQmap := hQ.prefix_law a ha1 ha0
  have hcomp : (fun ω => DLoc.restrict a (X ω)) = DLoc.restrict a ∘ X := rfl
  rw [← Measure.map_apply hmeasR hmeasB, hQmap, hcomp,
    Measure.map_apply ((DLoc.measurable_restrict a).comp hX.measurable) hmeasB]
  exact withDensity_absolutelyContinuous P _ hpre

private lemma ae_not_negJumpOn_prefix (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (_hint : HasIntegrableCharFun X P) (_hpos : 0 < transitionDensity X P 1 0)
    (hQ : IsBridgeLaw X P Q)
    (a : ℝ≥0) (ha0 : 0 < a) (ha1 : (a : ℝ) < 1) :
    ∀ᵐ f : D 1 ℝ ∂Q, ¬ NegJumpOn a (BGW.Skorokhod.restrict ha1.le f) := by
  classical
  rw [ae_iff]
  simp only [not_not]
  change Q ((BGW.Skorokhod.restrict ha1.le) ⁻¹' {g : D a ℝ | NegJumpOn a g}) = 0
  have hnegX := ae_leftLim_le hT hX
  have hmeasB := measurableSet_negJumpOn a
  have hmeasR := BGW.Skorokhod.measurable_restrict ha1.le
  have hpre : P ((fun ω => DLoc.restrict a (X ω)) ⁻¹'
      {g : D a ℝ | NegJumpOn a g}) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hnegX)
    intro ω hω
    exact fun hnonneg => not_negJumpOn_restrict_of_noNeg hnonneg hω
  have hQmap := hQ.prefix_law a ha1 ha0
  have hcomp : (fun ω => DLoc.restrict a (X ω)) = DLoc.restrict a ∘ X := rfl
  rw [← Measure.map_apply hmeasR hmeasB, hQmap, hcomp,
    Measure.map_apply ((DLoc.measurable_restrict a).comp hX.measurable) hmeasB]
  exact withDensity_absolutelyContinuous P _ hpre

/-- Almost surely, the infimum of the bridge is approached at a single time, which lies in `(0,1)`, and the
bridge is continuous there. -/
theorem IsBridgeLaw.ae_unique_minimum (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, (∀ t : I, min (Function.leftLim f t) (f t) = ⨅ s, f s → t = vervaatTime f) ∧
      (0 < (vervaatTime f : ℝ) ∧ (vervaatTime f : ℝ) < 1) ∧ ContinuousAt f (vervaatTime f) := by
  have hpos : 0 < transitionDensity X P 1 0 := transitionDensity_one_pos hT hX hint 0
  have hsup : ∀ K : ℝ≥0, 0 < K → ∀ᵐ ω ∂P, 0 < runSup (X ω) K := ae_runSup_pos hT hX
  have hzero : ∀ᵐ f : D 1 ℝ ∂Q, f 0 = 0 := IsBridgeLaw.ae_zero hX hQ
  have hterm : ∀ᵐ f : D 1 ℝ ∂Q, f 1 = 0 := hQ.terminal
  have hleft1 : ∀ᵐ f : D 1 ℝ ∂Q, Function.leftLim f 1 = 0 :=
    IsBridgeLaw.ae_leftLim_one hT hX hint hpos hQ
  -- The infimum is negative.
  let aH : ℝ≥0 := 1 / 2
  have haH0 : 0 < aH := by norm_num [aH]
  have haH1 : (aH : ℝ) < 1 := by norm_num [aH]
  let Bneg : Set (D (aH : ℝ) ℝ) := {g | ¬ (⨅ t, g t) < 0}
  have hBneg_meas : MeasurableSet Bneg := by
    have hinf : Measurable (fun g : D (aH : ℝ) ℝ => ⨅ t, g t) :=
      (lipschitzWith_one_iInf (T := (aH : ℝ)) aH.2).continuous.measurable
    have hset : Bneg = {g : D (aH : ℝ) ℝ | (0 : ℝ) ≤ ⨅ t, g t} := by
      ext g
      simp [Bneg, not_lt]
    rw [hset]
    exact measurableSet_le measurable_const hinf
  have hnegX := ae_exists_neg_before hT hX (a := aH) haH0
  have hzero_neg : P ((fun ω => DLoc.restrict aH (X ω)) ⁻¹' Bneg) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hnegX)
    intro ω hω hEx
    obtain ⟨t, ht⟩ := hEx
    have hle : (⨅ s : Set.Icc (0 : ℝ) (aH : ℝ), (DLoc.restrict aH (X ω)) s) ≤
        (DLoc.restrict aH (X ω)) t :=
      ciInf_le (isBounded_range (DLoc.restrict aH (X ω))).bddBelow t
    have hnonneg : 0 ≤ (⨅ s : Set.Icc (0 : ℝ) (aH : ℝ), (DLoc.restrict aH (X ω)) s) :=
      not_lt.mp hω
    linarith
  have hneg_inf : ∀ᵐ f : D 1 ℝ ∂Q, (⨅ s, f s) < 0 := by
    have hnot := ae_notMem_bridge_restrict hX hint hQ hpos haH0 haH1 hBneg_meas hzero_neg
    filter_upwards [hnot] with f hf
    have hlt : (⨅ t : Set.Icc (0 : ℝ) (aH : ℝ),
        (BGW.Skorokhod.restrict haH1.le f) t) < 0 := by
      by_contra h
      exact hf (show BGW.Skorokhod.restrict haH1.le f ∈ Bneg from h)
    have hle : (⨅ s : I, f s) ≤ ⨅ t : Set.Icc (0 : ℝ) (aH : ℝ),
        (BGW.Skorokhod.restrict haH1.le f) t := by
      have _ : Nonempty (Set.Icc (0 : ℝ) (aH : ℝ)) := ⟨⟨0, le_rfl, aH.2⟩⟩
      apply le_ciInf
      intro t
      have hval : (BGW.Skorokhod.restrict haH1.le f) t =
          f ⟨(t : ℝ), t.2.1, le_trans t.2.2 haH1.le⟩ := rfl
      rw [hval]
      exact ciInf_le (isBounded_range f).bddBelow _
    linarith
  -- Distinct rational infima above the bridge.
  have huniq_rat : ∀ᵐ f : D 1 ℝ ∂Q, ∀ p q r : ℚ,
      ∀ (hp0 : 0 < (p : ℝ)) (hpq : (p : ℝ) < q) (hqr : (q : ℝ) < r) (hr1 : (r : ℝ) < 1),
      infPrefixD (BGW.Skorokhod.restrict (show (r : ℝ) ≤ 1 from hr1.le) f) (p : ℝ) ≠
        infIntervalD (BGW.Skorokhod.restrict (show (r : ℝ) ≤ 1 from hr1.le) f) (q : ℝ) (r : ℝ) := by
    refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ae_all_iff.mpr fun r => ?_
    by_cases h : 0 < (p : ℝ) ∧ (p : ℝ) < q ∧ (q : ℝ) < r ∧ (r : ℝ) < 1
    · filter_upwards [ae_infPrefix_ne_infInterval_bridge hX hint hQ hpos
        h.1 h.2.1 h.2.2.1 h.2.2.2] with f hf
      intro hp hpq hqr hr1
      exact hf
    · refine Filter.Eventually.of_forall ?_
      intro f hp hpq hqr hr1
      exact (h ⟨hp, hpq, hqr, hr1⟩).elim
  -- Almost surely no negative jump and no bad positive jump on every rational prefix.
  have hnoNeg_all : ∀ᵐ f : D 1 ℝ ∂Q, ∀ a : ℚ,
      ∀ (ha0 : (0 : ℝ) < (a : ℝ)) (ha1 : (a : ℝ) < 1),
      ¬ NegJumpOn (Real.toNNReal (a : ℝ))
        (BGW.Skorokhod.restrict (a := (Real.toNNReal (a : ℝ) : ℝ)) (T := 1)
          (show (Real.toNNReal (a : ℝ) : ℝ) ≤ 1 by
            rw [Real.coe_toNNReal _ ha0.le]
            exact ha1.le) f) := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases h : (0 : ℝ) < (a : ℝ) ∧ (a : ℝ) < 1
    · let aT : ℝ≥0 := Real.toNNReal (a : ℝ)
      have haT_val : (aT : ℝ) = (a : ℝ) := Real.coe_toNNReal _ h.1.le
      have ha0T : 0 < aT := Real.toNNReal_pos.mpr h.1
      have ha1T : (aT : ℝ) < 1 := by rw [haT_val]; exact h.2
      filter_upwards [ae_not_negJumpOn_prefix hT hX hint hpos hQ aT ha0T ha1T]
        with f hf ha0 ha1
      have hgoal_restrict : BGW.Skorokhod.restrict (a := (Real.toNNReal (a : ℝ) : ℝ))
          (T := 1)
          (show (Real.toNNReal (a : ℝ) : ℝ) ≤ 1 by
            rw [Real.coe_toNNReal _ ha0.le]
            exact ha1.le) f =
          BGW.Skorokhod.restrict (a := (aT : ℝ)) (T := 1) ha1T.le f :=
        restrict_proof_irrel _ _ f
      rw [hgoal_restrict]
      exact hf
    · refine Filter.Eventually.of_forall ?_
      intro f ha0 ha1
      exact (h ⟨ha0, ha1⟩).elim
  have hgood_all : ∀ᵐ f : D 1 ℝ ∂Q, ∀ a : ℚ,
      ∀ (ha0 : (0 : ℝ) < (a : ℝ)) (ha1 : (a : ℝ) < 1),
      ¬ BadJumpOn (Real.toNNReal (a : ℝ))
        (BGW.Skorokhod.restrict (a := (Real.toNNReal (a : ℝ) : ℝ)) (T := 1)
          (show (Real.toNNReal (a : ℝ) : ℝ) ≤ 1 by
            rw [Real.coe_toNNReal _ ha0.le]
            exact ha1.le) f) := by
    refine ae_all_iff.mpr fun a => ?_
    by_cases h : (0 : ℝ) < (a : ℝ) ∧ (a : ℝ) < 1
    · let aT : ℝ≥0 := Real.toNNReal (a : ℝ)
      have haT_val : (aT : ℝ) = (a : ℝ) := Real.coe_toNNReal _ h.1.le
      have ha0T : 0 < aT := Real.toNNReal_pos.mpr h.1
      have ha1T : (aT : ℝ) < 1 := by rw [haT_val]; exact h.2
      filter_upwards [ae_not_badJumpOn_prefix hT hX hint hpos hQ hsup aT ha0T ha1T]
        with f hf ha0 ha1
      have hgoal_restrict : BGW.Skorokhod.restrict (a := (Real.toNNReal (a : ℝ) : ℝ))
          (T := 1)
          (show (Real.toNNReal (a : ℝ) : ℝ) ≤ 1 by
            rw [Real.coe_toNNReal _ ha0.le]
            exact ha1.le) f =
          BGW.Skorokhod.restrict (a := (aT : ℝ)) (T := 1) ha1T.le f :=
        restrict_proof_irrel _ _ f
      rw [hgoal_restrict]
      exact hf
    · refine Filter.Eventually.of_forall ?_
      intro f ha0 ha1
      exact (h ⟨ha0, ha1⟩).elim
  filter_upwards [hneg_inf, hzero, hterm, hleft1, huniq_rat, hnoNeg_all, hgood_all]
    with f hneg_f hf0 hf1 hfl1 huniq_rat_f hnoNeg_f hgood_f
  have hvmin : min (Function.leftLim f (vervaatTime f)) (f (vervaatTime f)) = ⨅ s, f s :=
    min_leftLim_vervaatTime f
  have h0I : (0 : I) = (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) := Subtype.ext rfl
  have h1I : (1 : I) = (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) := Subtype.ext rfl
  have hf0' : f ⟨0, le_rfl, zero_le_one⟩ = 0 := by rw [← h0I]; exact hf0
  have hf1' : f ⟨1, zero_le_one, le_rfl⟩ = 0 := by rw [← h1I]; exact hf1
  have hfl1' : Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = 0 := by
    rw [← h1I]; exact hfl1
  have hnot0 : vervaatTime f ≠ (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) := by
    intro hV
    have h0lim : Function.leftLim f ⟨0, le_rfl, zero_le_one⟩ = f ⟨0, le_rfl, zero_le_one⟩ :=
      leftLim_eq_of_isBot (by intro u; change (0 : ℝ) ≤ (u : ℝ); exact u.2.1)
    have hmin0 : min (Function.leftLim f (vervaatTime f)) (f (vervaatTime f)) = 0 := by
      rw [hV, h0lim, hf0', min_self]
    rw [hvmin] at hmin0
    linarith
  have hnot1 : vervaatTime f ≠ (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) := by
    intro hV
    have hmin1 : min (Function.leftLim f (vervaatTime f)) (f (vervaatTime f)) = 0 := by
      rw [hV, hfl1', hf1', min_self]
    rw [hvmin] at hmin1
    linarith
  have hv0 : 0 < (vervaatTime f : ℝ) := by
    apply lt_of_le_of_ne (vervaatTime f).2.1
    intro h0
    exact hnot0 (Subtype.ext h0.symm)
  have hv1 : (vervaatTime f : ℝ) < 1 := by
    apply lt_of_le_of_ne (vervaatTime f).2.2
    intro h1
    exact hnot1 (Subtype.ext h1)
  have huniq : ∀ t : I, min (Function.leftLim f t) (f t) = ⨅ s, f s → t = vervaatTime f := by
    have hcontra : ∀ s u : I, s < u →
        min (Function.leftLim f s) (f s) = ⨅ v, f v →
        min (Function.leftLim f u) (f u) = ⨅ v, f v → False := by
      intro s u hsu hsm hum
      have hs_pos : 0 < (s : ℝ) := by
        by_contra hsle
        have hs0 : (s : ℝ) = 0 := le_antisymm (not_lt.mp hsle) s.2.1
        have h0lim : Function.leftLim f s = f s := by
          have hisbot : IsBot s := by
            intro v; change (s : ℝ) ≤ (v : ℝ); rw [hs0]; exact v.2.1
          exact leftLim_eq_of_isBot hisbot
        have hsm0 : min (Function.leftLim f s) (f s) = 0 := by
          have hs_eq : s = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hs0
          rw [h0lim, hs_eq, hf0', min_self]
        rw [hsm] at hsm0
        linarith
      have hu_lt1 : (u : ℝ) < 1 := by
        by_contra hule
        have hu1 : (u : ℝ) = 1 := le_antisymm u.2.2 (not_lt.mp hule)
        have hu_eq : u = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext hu1
        have hum1 : min (Function.leftLim f u) (f u) = 0 := by
          rw [hu_eq, hfl1', hf1', min_self]
        rw [hum] at hum1
        linarith
      have hsuR : (s : ℝ) < (u : ℝ) := hsu
      have hmid1 : (s : ℝ) < ((s : ℝ) + (u : ℝ)) / 2 := by linarith [hsuR]
      obtain ⟨p, hsp_mid, hpm⟩ := exists_rat_btwn hmid1
      have hmid2 : ((s : ℝ) + (u : ℝ)) / 2 < (u : ℝ) := by linarith [hsuR]
      obtain ⟨q, hmq, hqu⟩ := exists_rat_btwn hmid2
      obtain ⟨r, hur, hr1⟩ := exists_rat_btwn hu_lt1
      have hsp : (s : ℝ) < (p : ℝ) := hsp_mid
      have hpq : (p : ℝ) < (q : ℝ) := hpm.trans hmq
      have hq_u : (q : ℝ) < (u : ℝ) := hqu
      have hp0 : (0 : ℝ) < (p : ℝ) := hs_pos.trans hsp
      have hqr : (q : ℝ) < (r : ℝ) := hq_u.trans hur
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := (hp0.trans hpq).le
      have hp_le_r : (p : ℝ) ≤ (r : ℝ) := (hpq.trans hqr).le
      have hprefix_eq : infPrefixD f (p : ℝ) = ⨅ v, f v :=
        infPrefixD_eq_iInf_of_minimizer hsm hsp
      have hinterval_eq : infIntervalD f (q : ℝ) (r : ℝ) = ⨅ v, f v :=
        infIntervalD_eq_iInf_of_minimizer hum hq_u hur.le
      have hne := huniq_rat_f p q r hp0 hpq hqr hr1
      have hpref := infPrefixD_restrict (T := (1 : ℝ)) (a := (r : ℝ))
        (by linarith) hr1.le f (p : ℝ) hp0.le hp_le_r
      have hintv := infIntervalD_restrict (T := (1 : ℝ)) (a := (r : ℝ))
        hr1.le f hq0 hqr.le le_rfl
      rw [hpref, hintv] at hne
      exact hne (hprefix_eq.trans hinterval_eq.symm)
    intro t ht
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra t (vervaatTime f) hlt ht hvmin
    · exact hcontra (vervaatTime f) t hgt hvmin ht
  have hcont : ContinuousAt f (vervaatTime f) := by
    set tv : ℝ := (vervaatTime f : ℝ)
    have htv0 : 0 < tv := hv0
    have htv1 : tv < 1 := hv1
    obtain ⟨a, hta, ha1⟩ := exists_rat_btwn htv1
    have ha0 : (0 : ℝ) < (a : ℝ) := htv0.trans hta
    let aT : ℝ≥0 := Real.toNNReal (a : ℝ)
    have haT_val : (aT : ℝ) = (a : ℝ) := Real.coe_toNNReal _ ha0.le
    have ha1T_le : (aT : ℝ) ≤ 1 := by rw [haT_val]; exact ha1.le
    let s : Set.Icc (0 : ℝ) (aT : ℝ) :=
      ⟨tv, le_of_lt htv0, by rw [haT_val]; exact hta.le⟩
    let g : D (aT : ℝ) ℝ :=
      BGW.Skorokhod.restrict (a := (aT : ℝ)) (T := 1) ha1T_le f
    have hnoNeg_g : ¬ NegJumpOn aT g := by
      have h := hnoNeg_f a ha0 ha1
      have hg_eq : BGW.Skorokhod.restrict (a := (Real.toNNReal (a : ℝ) : ℝ))
          (T := 1)
          (show (Real.toNNReal (a : ℝ) : ℝ) ≤ 1 by
            rw [Real.coe_toNNReal _ ha0.le]
            exact ha1.le) f = g := by
        unfold g
        exact restrict_proof_irrel _ _ f
      rwa [hg_eq] at h
    have hgood_g : ¬ BadJumpOn aT g := by
      have h := hgood_f a ha0 ha1
      have hg_eq : BGW.Skorokhod.restrict (a := (Real.toNNReal (a : ℝ) : ℝ))
          (T := 1)
          (show (Real.toNNReal (a : ℝ) : ℝ) ≤ 1 by
            rw [Real.coe_toNNReal _ ha0.le]
            exact ha1.le) f = g := by
        unfold g
        exact restrict_proof_irrel _ _ f
      rwa [hg_eq] at h
    have hleft_s : Function.leftLim g s = Function.leftLim f (vervaatTime f) := by
      have h := leftLim_restrict_compact (T := 1) (a := (aT : ℝ)) ha1T_le f
        (t := s) htv0
      change Function.leftLim (BGW.Skorokhod.restrict (a := (aT : ℝ)) (T := 1) ha1T_le f) s = _
      rw [h]
    have hval_s : g s = f (vervaatTime f) := by
      change f ⟨(s : ℝ), s.2.1, le_trans s.2.2 ha1T_le⟩ = f (vervaatTime f)
      congr 1
    have hleft_le : Function.leftLim f (vervaatTime f) ≤ f (vervaatTime f) := by
      by_contra hnot
      have hlt : g s < Function.leftLim g s := by
        rw [hval_s, hleft_s]
        exact lt_of_not_ge hnot
      exact hnoNeg_g ⟨s, hlt⟩
    have hleft_m : Function.leftLim f (vervaatTime f) = ⨅ s, f s := by
      have h := hvmin
      rwa [min_eq_left hleft_le] at h
    by_contra hnotcont
    have hne_val : Function.leftLim f (vervaatTime f) ≠ f (vervaatTime f) := by
      intro heq
      exact hnotcont (continuousAt_of_leftLim_eq f heq)
    have hlt_val : Function.leftLim f (vervaatTime f) < f (vervaatTime f) :=
      lt_of_le_of_ne hleft_le hne_val
    have hbad : BadJumpOn aT g := by
      refine ⟨s, htv0, ?_, ?_⟩
      · have hdiff : 0 < g s - Function.leftLim g s := by
          rw [hval_s, hleft_s, hleft_m]
          linarith
        exact hdiff
      · intro r hr
        rw [hleft_s, hleft_m]
        have hval_r : g r = f ⟨(r : ℝ), r.2.1, le_trans r.2.2 ha1T_le⟩ := rfl
        rw [hval_r]
        exact ciInf_le (isBounded_range f).bddBelow ⟨(r : ℝ), r.2.1, le_trans r.2.2 ha1T_le⟩
    exact hgood_g hbad
  exact ⟨huniq, ⟨⟨hv0, hv1⟩, hcont⟩⟩

/-- Almost surely, the Vervaat transform is continuous at the bridge, for the Skorokhod topology. -/
theorem IsBridgeLaw.ae_continuousAt_vervaatD (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, ContinuousAt vervaatD f := by
  have hpos : 0 < transitionDensity X P 1 0 := transitionDensity_one_pos hT hX hint 0
  filter_upwards [IsBridgeLaw.ae_zero hX hQ, IsBridgeLaw.ae_leftLim_one hT hX hint hpos hQ,
    hQ.terminal, IsBridgeLaw.ae_unique_minimum hT hX hint hQ]
    with f hf0 hfl1 hf1 hmin
  have h0I : (0 : I) = (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) := Subtype.ext rfl
  have h1I : (1 : I) = (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) := Subtype.ext rfl
  have hf0' : f ⟨0, le_rfl, zero_le_one⟩ = 0 := by rw [← h0I]; exact hf0
  have hf1' : f ⟨1, zero_le_one, le_rfl⟩ = 0 := by rw [← h1I]; exact hf1
  have hfl1' : Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = 0 := by
    rw [← h1I]; exact hfl1
  have hcont1 : ContinuousAt f ⟨1, zero_le_one, le_rfl⟩ := by
    apply continuousAt_of_leftLim_eq
    rw [hfl1', hf1']
  exact (BGW.Skorokhod.continuousAt_vervaatD hf0' hcont1 hmin.1 hmin.2.1 hmin.2.2).1

end LevyMaps
