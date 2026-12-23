module

public import LevyMaps.Proofs.Levy.Laplace
public import BGW.Probability.DoobL2Resolvent
public import BGW.StableTrees.StableFirstPassagePath
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.IdentDistrib

/-! # Exponential bounds for the running infimum of the Lévy process -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

/-- The running infimum `inf_{[0,t]} f`. -/
noncomputable def runInf (f : DLoc) (t : ℝ≥0) : ℝ :=
  sInf ((fun s => DLoc.eval s f) '' Set.Icc 0 t)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}

/-! ## Basic pathwise facts -/

private lemma DLoc_bddBelow_image (f : DLoc) (t : ℝ≥0) :
    BddBelow ((fun s => DLoc.eval s f) '' Set.Icc 0 t) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_range (DLoc.restrict t f))
  refine ⟨-C, ?_⟩
  rintro y ⟨s, hs, rfl⟩
  have hmem : (DLoc.restrict t f) ⟨(s : ℝ), s.2, by exact_mod_cast hs.2⟩ ∈
      Set.range (DLoc.restrict t f) := ⟨_, rfl⟩
  have hle : ‖(DLoc.restrict t f) ⟨(s : ℝ), s.2, by exact_mod_cast hs.2⟩‖ ≤ C := hC _ hmem
  change ‖DLoc.eval s f‖ ≤ C at hle
  rw [Real.norm_eq_abs] at hle
  linarith [neg_abs_le (DLoc.eval s f)]

private lemma runInf_le_eval (f : DLoc) {s t : ℝ≥0} (hst : s ≤ t) :
    runInf f t ≤ DLoc.eval s f := by
  exact csInf_le (DLoc_bddBelow_image f t) ⟨s, ⟨bot_le, hst⟩, rfl⟩

private lemma le_runInf (f : DLoc) (t : ℝ≥0) {a : ℝ}
    (h : ∀ s ≤ t, a ≤ DLoc.eval s f) : a ≤ runInf f t := by
  exact le_csInf ⟨DLoc.eval 0 f, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩ (by
    rintro y ⟨s, hs, rfl⟩
    exact h s hs.2)

private lemma runInf_antitone (f : DLoc) : Antitone (runInf f) := by
  intro s t hst
  exact le_runInf f s fun u hu => runInf_le_eval f (hu.trans hst)

private lemma runInf_zero (f : DLoc) : runInf f 0 = DLoc.eval 0 f := by
  apply le_antisymm (runInf_le_eval f le_rfl)
  apply le_runInf f 0
  intro s hs
  have hs0 : s = 0 := le_antisymm hs bot_le
  rw [hs0]

private lemma exists_lt_of_runInf_lt (f : DLoc) (t : ℝ≥0) {a : ℝ}
    (h : runInf f t < a) : ∃ s ≤ t, DLoc.eval s f < a := by
  by_contra hcon
  push Not at hcon
  exact not_le_of_gt h (le_runInf f t fun s hs => hcon s hs)

private lemma runInf_le_of_strictPassageBelow_le (f : DLoc) {c : ℝ} {s : ℝ≥0}
    (h : DLoc.strictPassageBelow (-c) f ≤ (s : WithTop ℝ≥0)) : runInf f s ≤ -c := by
  by_contra hgt
  push Not at hgt
  have hft : -c < DLoc.eval s f := lt_of_lt_of_le hgt (runInf_le_eval f le_rfl)
  have hev : ∀ᶠ u in 𝓝[Set.Ioi s] s, -c < DLoc.eval u f :=
    (f.2.isRightContinuous s).eventually (isOpen_Ioi.mem_nhds hft)
  have hset : {u : ℝ≥0 | -c < DLoc.eval u f} ∈ 𝓝[Set.Ioi s] s := hev
  rw [(nhdsGT_basis s).mem_iff] at hset
  obtain ⟨b, hsb, hb⟩ := hset
  have hle : (b : WithTop ℝ≥0) ≤ DLoc.strictPassageBelow (-c) f := by
    apply le_iInf
    intro u
    apply le_iInf
    intro hu
    change DLoc.eval u f < -c at hu
    by_cases hus : u < s
    · have hle1 : runInf f s ≤ DLoc.eval u f := runInf_le_eval f hus.le
      linarith
    · push Not at hus
      by_contra hlt
      have hub : u < b := WithTop.coe_lt_coe.mp (not_le.mp hlt)
      rcases eq_or_lt_of_le hus with rfl | hsu
      · linarith
      · have hgt' : -c < DLoc.eval u f := hb ⟨hsu, hub⟩
        linarith
  have hcontra : (s : WithTop ℝ≥0) < DLoc.strictPassageBelow (-c) f :=
    lt_of_lt_of_le (by exact_mod_cast hsb) hle
  exact not_le_of_gt hcontra h

private lemma strictPassageBelow_le_of_runInf_lt (f : DLoc) {c : ℝ} {s : ℝ≥0}
    (h : runInf f s < -c) : DLoc.strictPassageBelow (-c) f ≤ (s : WithTop ℝ≥0) := by
  obtain ⟨u, hus, hfu⟩ := exists_lt_of_runInf_lt f s h
  exact (iInf_le_of_le u (iInf_le _ hfu)).trans (by exact_mod_cast hus)

private lemma strictPassageBelow_neg_mono (f : DLoc) {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    DLoc.strictPassageBelow (-c₁) f ≤ DLoc.strictPassageBelow (-c₂) f := by
  apply le_iInf
  intro u
  apply le_iInf
  intro hu
  change DLoc.eval u f < -c₂ at hu
  exact iInf_le_of_le u (iInf_le _ (show DLoc.eval u f < -c₁ by linarith))

private lemma eval_le_of_strictPassageBelow_eq (f : DLoc) {a : ℝ} {τ : ℝ≥0}
    (hT : DLoc.strictPassageBelow a f = (τ : WithTop ℝ≥0)) : DLoc.eval τ f ≤ a := by
  by_contra h
  have ha : a < DLoc.eval τ f := lt_of_not_ge h
  have he : ∀ᶠ u in 𝓝[Set.Ioi τ] τ, a < DLoc.eval u f :=
    (f.2.isRightContinuous τ).eventually (isOpen_Ioi.mem_nhds ha)
  have hset : {u : ℝ≥0 | a < DLoc.eval u f} ∈ 𝓝[Set.Ioi τ] τ := he
  rw [(nhdsGT_basis τ).mem_iff] at hset
  obtain ⟨b, hτb, hb⟩ := hset
  have hbelow : DLoc.strictPassageBelow a f < (b : WithTop ℝ≥0) := by
    rw [hT]
    exact_mod_cast hτb
  have exists_u : ∃ u : ℝ≥0, DLoc.eval u f < a ∧ u < b := by
    simpa only [DLoc.eval, DLoc.strictPassageBelow, iInf_lt_iff, WithTop.coe_lt_coe,
        exists_prop] using hbelow
  obtain ⟨u, hua, hub⟩ := exists_u
  rcases lt_trichotomy u τ with hut | hut | htu
  · have hle : a ≤ DLoc.eval u f :=
      BGW.StableTrees.le_eval_of_lt_strictPassageBelow (f := f) (by rw [hT]; exact_mod_cast hut)
    linarith
  · subst u
    linarith
  · have hgt : a < DLoc.eval u f := hb ⟨htu, hub⟩
    linarith

private lemma eval_eq_of_strictPassageBelow_eq_coe' (f : DLoc) {a : ℝ} {τ : ℝ≥0}
    (hnj : ∀ t : ℝ≥0, Function.leftLim (fun s => DLoc.eval s f) t ≤ DLoc.eval t f)
    (h0 : a ≤ DLoc.eval 0 f) (hT : DLoc.strictPassageBelow a f = (τ : WithTop ℝ≥0)) :
    DLoc.eval τ f = a := by
  apply le_antisymm (eval_le_of_strictPassageBelow_eq f hT)
  by_cases hτ0 : τ = 0
  · rw [hτ0]
    exact h0
  · have hne : (𝓝[Set.Iio τ] τ).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr hτ0⟩
    have hle : ∀ᶠ s in 𝓝[Set.Iio τ] τ, a ≤ DLoc.eval s f := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact BGW.StableTrees.le_eval_of_lt_strictPassageBelow (f := f) (by rw [hT]; exact_mod_cast hs)
    have hleft : a ≤ Function.leftLim (fun s : ℝ≥0 => DLoc.eval s f) τ :=
      ge_of_tendsto (f.2.tendsto_nhdsLT_leftLim τ) hle
    exact hleft.trans (hnj τ)

private lemma eval_ge_of_le_strictPassageBelow (f : DLoc) {c : ℝ} {τ : ℝ≥0}
    (hnj : ∀ t : ℝ≥0, Function.leftLim (fun s => DLoc.eval s f) t ≤ DLoc.eval t f)
    (h0 : DLoc.eval 0 f = 0) (hc : 0 ≤ c)
    (hτ : (τ : WithTop ℝ≥0) ≤ DLoc.strictPassageBelow (-c) f) : -c ≤ DLoc.eval τ f := by
  rcases lt_or_eq_of_le hτ with hlt | heq
  · exact BGW.StableTrees.le_eval_of_lt_strictPassageBelow hlt
  · have hT : DLoc.strictPassageBelow (-c) f = (τ : WithTop ℝ≥0) := heq.symm
    have h0' : -c ≤ DLoc.eval 0 f := by rw [h0]; linarith
    have := eval_eq_of_strictPassageBelow_eq_coe' f hnj h0' hT
    linarith

private lemma eval_eq_of_strictPassageBelow_eq_of_zero (f : DLoc) {c : ℝ} {τ : ℝ≥0}
    (hnj : ∀ t : ℝ≥0, Function.leftLim (fun s => DLoc.eval s f) t ≤ DLoc.eval t f)
    (h0 : DLoc.eval 0 f = 0) (hc : 0 ≤ c)
    (hT : DLoc.strictPassageBelow (-c) f = (τ : WithTop ℝ≥0)) :
    DLoc.eval τ f = -c := by
  have h0' : -c ≤ DLoc.eval 0 f := by rw [h0]; linarith
  exact eval_eq_of_strictPassageBelow_eq_coe' f hnj h0' hT

/-! ## Filtrations and independence of increments -/

private noncomputable def rawPullbackFiltration
    {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → DLoc) (hXm : Measurable X) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω) where
  seq t := MeasurableSpace.comap X (DLoc.rawFiltration t)
  mono' _ _ hij := MeasurableSpace.comap_mono (DLoc.rawFiltration.mono hij)
  le' t := (MeasurableSpace.comap_mono (DLoc.rawFiltration.le t)).trans hXm.comap_le

private lemma measurable_eval_rawFiltration (t : ℝ≥0) :
    Measurable[DLoc.rawFiltration t] (fun f : DLoc => DLoc.eval t f) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (DLoc.eval t) inferInstance ≤
    ⨆ s ≤ t, MeasurableSpace.comap (DLoc.eval s) inferInstance
  exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)

omit [IsProbabilityMeasure P] in
private lemma measurable_eval_pullback (hX : IsLevyProcess T X P) (t : ℝ≥0) :
    Measurable[rawPullbackFiltration X hX.measurable t]
      (fun ω => DLoc.eval t (X ω)) := by
  exact (measurable_eval_rawFiltration t).comp (measurable_iff_comap_le.mpr le_rfl)

private lemma rawFiltration_eq_comap_restrict (t : ℝ≥0) :
    DLoc.rawFiltration t =
      MeasurableSpace.comap (DLoc.restrict t)
        (inferInstance : MeasurableSpace (D t ℝ)) := by
  apply le_antisymm
  · apply iSup_le
    intro r
    apply iSup_le
    intro hrt
    let r' : Set.Icc (0 : ℝ) (t : ℝ) := ⟨r, r.2, by exact_mod_cast hrt⟩
    have heq : DLoc.eval r = (fun g : D t ℝ => g r') ∘ DLoc.restrict t := rfl
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (BGW.Skorokhod.measurable_eval r').comap_le
  · change (inferInstance : MeasurableSpace (D t ℝ)).comap (DLoc.restrict t) ≤
      ⨆ r ≤ t, MeasurableSpace.comap (DLoc.eval r) inferInstance
    rw [BGW.Skorokhod.measurableSpace_eq_iSup_comap_eval
      (T := (t : ℝ)) (E := ℝ) (S := Set.univ) dense_univ t.2 (by simp)]
    simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
      Function.comp_def, Set.mem_univ, iSup_true]
    intro r
    let u : ℝ≥0 := ⟨r, r.2.1⟩
    have hur : u ≤ t := by exact_mod_cast r.2.2
    exact le_iSup_of_le u (le_iSup_of_le hur le_rfl)

omit [MeasurableSpace Ω] in
private lemma comap_pi_eq_iSup {ι : Type*} (f : ι → Ω → ℝ) :
    MeasurableSpace.comap (fun ω (i : ι) => f i ω)
        (inferInstance : MeasurableSpace (ι → ℝ)) =
      ⨆ i, MeasurableSpace.comap (f i) (inferInstance : MeasurableSpace ℝ) := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp, Function.comp_def]

private lemma sum_Ico_sub_eq (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (f (j + 1) - f j) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      ring

omit [IsProbabilityMeasure P] in
private lemma indep_finset_eval_sub (hX : IsLevyProcess T X P) {s t : ℝ≥0} (hst : s ≤ t)
    (F : Finset {r : ℝ≥0 // r ≤ s}) :
    IndepFun (fun ω (r : F) => DLoc.eval r.1 (X ω))
      (fun ω => DLoc.eval t (X ω) - DLoc.eval s (X ω)) P := by
  let Y : ℝ≥0 → Ω → ℝ := fun r ω => DLoc.eval r (X ω)
  let G : Finset ℝ≥0 := insert 0 (insert s (insert t (F.image Subtype.val)))
  let m : ℕ := G.card
  have hm : 0 < m := by
    dsimp [m, G]
    exact Finset.card_pos.mpr ⟨0, by simp⟩
  let e : Fin m ≃o G := G.orderIsoOfFin rfl
  have hGmax : ∀ x ∈ G, x ≤ t := by
    intro x hx
    simp only [G, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | rfl | rfl | ⟨r, _, rfl⟩
    · exact bot_le
    · exact hst
    · exact le_rfl
    · exact r.2.trans hst
  let σ : ℕ → ℝ≥0 := fun j => if hj : j < m then (e ⟨j, hj⟩).1 else t
  have hσ : Monotone σ := by
    intro i j hij
    by_cases hj : j < m
    · have hi : i < m := hij.trans_lt hj
      simp only [σ, dite_eq_left hi, dite_eq_left hj]
      exact e.monotone (Fin.mk_le_mk.mpr hij)
    · rw [show σ j = t from dite_eq_right hj]
      by_cases hi : i < m
      · simp only [σ, dite_eq_left hi]
        exact hGmax _ (e ⟨i, hi⟩).2
      · simp only [σ, dite_eq_right hi]
        exact le_rfl
  have hσ0 : σ 0 = 0 := by
    have h0lt : 0 < m := hm
    simp only [σ, dite_eq_left h0lt]
    have hy0 : (e ⟨0, h0lt⟩).1 = 0 := by
      apply le_antisymm _ bot_le
      by_contra h
      push Not at h
      have hlt : (⟨0, by simp [G]⟩ : G) < e ⟨0, h0lt⟩ :=
        Subtype.mk_lt_mk.mpr h
      have hslt := e.symm.strictMono hlt
      rw [e.symm_apply_apply] at hslt
      have hslt' : (e.symm ⟨0, by simp [G]⟩ : ℕ) < (⟨0, h0lt⟩ : Fin m).1 := hslt
      exact Nat.not_lt_zero _ hslt'
    exact hy0
  let js : Fin m := e.symm ⟨s, by simp [G]⟩
  let jt : Fin m := e.symm ⟨t, by simp [G]⟩
  have hσ_js : σ (js : ℕ) = s := by
    have hlt : (js : ℕ) < m := js.2
    simp only [σ, dite_eq_left hlt, js, e.apply_symm_apply]
  have hσ_jt : σ (jt : ℕ) = t := by
    have hlt : (jt : ℕ) < m := jt.2
    simp only [σ, dite_eq_left hlt, jt, e.apply_symm_apply]
  have hjs_le_jt : js ≤ jt := by
    apply e.symm.monotone
    exact Subtype.mk_le_mk.mpr hst
  let a : ℕ := (js : ℕ)
  let b : ℕ := (jt : ℕ)
  have hab : a ≤ b := hjs_le_jt
  let Δ : ℕ → Ω → ℝ := fun j ω => Y (σ (j + 1)) ω - Y (σ j) ω
  have hΔ_meas : ∀ j : ℕ, Measurable (Δ j) := fun j =>
    (((DLoc.measurable_eval (σ (j + 1))).comp hX.measurable).sub
      ((DLoc.measurable_eval (σ j)).comp hX.measurable))
  have hΔ_indep : iIndepFun Δ P := by
    simpa only [Δ, Y] using hX.indep.nat hσ
  have hmemG : ∀ r : F, r.1.1 ∈ G := by
    intro r
    simp only [G, Finset.mem_insert, Finset.mem_image]
    exact Or.inr (Or.inr (Or.inr ⟨r.1, r.2, rfl⟩))
  let ir : F → Fin m := fun r => e.symm ⟨r.1.1, hmemG r⟩
  have hσ_ir : ∀ r : F, σ (ir r : ℕ) = r.1 := by
    intro r
    have hlt : (ir r : ℕ) < m := (ir r).2
    simp only [σ, dite_eq_left hlt, ir, e.apply_symm_apply]
  have hir_le : ∀ r : F, (ir r : ℕ) ≤ a := by
    intro r
    apply e.symm.monotone
    exact Subtype.mk_le_mk.mpr r.1.2
  have hY_sum : ∀ (r : F) (ω : Ω),
      Y r.1 ω - Y 0 ω = ∑ j ∈ Finset.range (ir r : ℕ), Δ j ω := by
    intro r ω
    have h := Finset.sum_range_sub (fun j => Y (σ j) ω) (ir r : ℕ)
    rw [hσ0, hσ_ir r] at h
    exact h.symm
  have hY_ts : ∀ ω : Ω,
      Y t ω - Y s ω = ∑ j ∈ Finset.Ico a b, Δ j ω := by
    intro ω
    have h := sum_Ico_sub_eq (fun j => Y (σ j) ω) hab
    rw [hσ_js, hσ_jt] at h
    exact h.symm
  -- independence of the tuple of increments over range a and the sum over Ico a b
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range] at hx1
    simp only [Finset.mem_Ico] at hx2
    omega
  have htuple := hΔ_indep.indepFun_finset (Finset.range a) (Finset.Ico a b) hdisj hΔ_meas
  let Φ : (↥(Finset.range a) → ℝ) → (F → ℝ) := fun p r =>
    ∑ j : ↥(Finset.range (ir r : ℕ)),
      p ⟨j.1, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp j.2) (hir_le r))⟩
  let Ψ : (↥(Finset.Ico a b) → ℝ) → ℝ := fun q => ∑ j : ↥(Finset.Ico a b), q j
  have hΦ_meas : Measurable Φ := by
    rw [measurable_pi_iff]
    intro r
    exact Finset.measurable_fun_sum Finset.univ
      (fun j _ => measurable_pi_apply (⟨j.1, Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp j.2) (hir_le r))⟩ : ↥(Finset.range a)))
  have hΨ_meas : Measurable Ψ := by
    exact Finset.measurable_fun_sum Finset.univ (fun j _ => measurable_pi_apply j)
  have hcomp := htuple.comp hΦ_meas hΨ_meas
  have hleft_eq :
      (fun ω (r : F) => Φ (fun j : ↥(Finset.range a) => Δ j.1 ω) r) =
        (fun ω (r : F) => Y r.1 ω - Y 0 ω) := by
    funext ω r
    dsimp only [Φ]
    rw [Finset.sum_coe_sort (Finset.range (ir r : ℕ)) (fun j => Δ j ω)]
    exact (hY_sum r ω).symm
  have hright_eq :
      (fun ω => Ψ (fun j : ↥(Finset.Ico a b) => Δ j.1 ω)) =
        (fun ω => Y t ω - Y s ω) := by
    funext ω
    dsimp only [Ψ]
    rw [Finset.sum_coe_sort (Finset.Ico a b) (fun j => Δ j ω)]
    exact (hY_ts ω).symm
  have hcomp' : IndepFun (fun ω (r : F) => Y r.1 ω - Y 0 ω)
      (fun ω => Y t ω - Y s ω) P := by
    have := hcomp
    rw [Function.comp_def, Function.comp_def, hleft_eq, hright_eq] at this
    exact this
  have hstart : ∀ᵐ ω ∂P, Y 0 ω = 0 := by
    filter_upwards [hX.start] with ω hω
    simpa [Y] using hω
  have hleft_ae : (fun ω (r : F) => Y r.1 ω - Y 0 ω) =ᵐ[P]
      (fun ω (r : F) => Y r.1 ω) := by
    filter_upwards [hstart] with ω hω
    ext r
    simp [hω]
  exact hcomp'.congr hleft_ae (EventuallyEq.rfl)

private lemma indep_increment_rawFiltration (hX : IsLevyProcess T X P) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun ω => DLoc.eval t (X ω) - DLoc.eval s (X ω))
      (inferInstance : MeasurableSpace ℝ))
      (rawPullbackFiltration X hX.measurable s) P := by
  let Y : ℝ≥0 → Ω → ℝ := fun r ω => DLoc.eval r (X ω)
  let Dfun : Ω → ℝ := fun ω => Y t ω - Y s ω
  let m : Finset {r : ℝ≥0 // r ≤ s} → MeasurableSpace Ω := fun F =>
    ⨆ r : F, MeasurableSpace.comap (fun ω => Y r.1 ω) (inferInstance : MeasurableSpace ℝ)
  have hm_le : ∀ F, m F ≤ (inferInstance : MeasurableSpace Ω) := by
    intro F
    refine iSup_le fun r => ?_
    exact ((DLoc.measurable_eval r.1).comp hX.measurable).comap_le
  have hm_ind : ∀ F, Indep (m F) (MeasurableSpace.comap Dfun inferInstance) P := by
    intro F
    have h : Indep (MeasurableSpace.comap (fun ω (r : F) => Y r.1 ω)
        (inferInstance : MeasurableSpace (F → ℝ)))
        (MeasurableSpace.comap Dfun inferInstance) P := indep_finset_eval_sub hX hst F
    have hEq : MeasurableSpace.comap (fun ω (r : F) => Y r.1 ω)
        (inferInstance : MeasurableSpace (F → ℝ)) = m F := by
      exact comap_pi_eq_iSup (fun (r : F) (ω : Ω) => Y r.1 ω)
    rw [hEq] at h
    exact h
  have hD_le : MeasurableSpace.comap Dfun (inferInstance : MeasurableSpace ℝ) ≤
      (inferInstance : MeasurableSpace Ω) :=
    (((DLoc.measurable_eval t).comp hX.measurable).sub
      ((DLoc.measurable_eval s).comp hX.measurable)).comap_le
  have hdir : Directed (· ≤ ·) m := by
    intro F₁ F₂
    refine ⟨F₁ ∪ F₂, ?_, ?_⟩
    · refine iSup_le fun r => ?_
      have hmem : r.1 ∈ F₁ ∪ F₂ := Finset.mem_union_left _ r.2
      exact le_iSup_of_le (⟨r.1, hmem⟩ : ↥(F₁ ∪ F₂)) le_rfl
    · refine iSup_le fun r => ?_
      have hmem : r.1 ∈ F₁ ∪ F₂ := Finset.mem_union_right _ r.2
      exact le_iSup_of_le (⟨r.1, hmem⟩ : ↥(F₁ ∪ F₂)) le_rfl
  have hsup := indep_iSup_of_directed_le hm_ind hm_le hD_le hdir
  have hEqSup : (⨆ F : Finset {r : ℝ≥0 // r ≤ s}, m F) =
      rawPullbackFiltration X hX.measurable s := by
    have single_le : ∀ u : {r : ℝ≥0 // r ≤ s},
        MeasurableSpace.comap (fun ω => Y u.1 ω) inferInstance ≤
          rawPullbackFiltration X hX.measurable s := by
      intro u
      have h1 : MeasurableSpace.comap (fun ω => Y u.1 ω) inferInstance =
          MeasurableSpace.comap X (MeasurableSpace.comap (DLoc.eval u.1) inferInstance) := by
        change MeasurableSpace.comap (DLoc.eval u.1 ∘ X) inferInstance = _
        exact MeasurableSpace.comap_comp.symm
      rw [h1]
      refine MeasurableSpace.comap_mono ?_
      change MeasurableSpace.comap (DLoc.eval u.1) inferInstance ≤
        ⨆ v ≤ s, MeasurableSpace.comap (DLoc.eval v) inferInstance
      exact le_iSup_of_le u.1 (le_iSup_of_le u.2 le_rfl)
    have hm_singleton : ∀ u : {r : ℝ≥0 // r ≤ s},
        m {u} = MeasurableSpace.comap (fun ω => Y u.1 ω) inferInstance := by
      intro u
      apply le_antisymm
      · refine iSup_le fun r => ?_
        have hr : r.1 = u := by
          simpa only [Finset.mem_singleton] using r.2
        rw [hr]
      · exact le_iSup_of_le (⟨u, by simp⟩ :
          ↥({u} : Finset {r : ℝ≥0 // r ≤ s})) le_rfl
    apply le_antisymm
    · refine iSup_le fun F => iSup_le fun r => ?_
      exact single_le r.1
    · change MeasurableSpace.comap X (DLoc.rawFiltration s) ≤
        ⨆ F : Finset {r : ℝ≥0 // r ≤ s}, m F
      change MeasurableSpace.comap X
        (⨆ u ≤ s, MeasurableSpace.comap (DLoc.eval u) inferInstance) ≤
          ⨆ F : Finset {r : ℝ≥0 // r ≤ s}, m F
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun u => ?_
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun hus => ?_
      have hcomp : MeasurableSpace.comap X
          (MeasurableSpace.comap (DLoc.eval u) inferInstance) =
          MeasurableSpace.comap (fun ω => Y u ω) inferInstance := by
        change MeasurableSpace.comap X (MeasurableSpace.comap (DLoc.eval u) inferInstance) =
          MeasurableSpace.comap (DLoc.eval u ∘ X) inferInstance
        exact MeasurableSpace.comap_comp
      rw [hcomp, ← hm_singleton ⟨u, hus⟩]
      exact le_iSup (fun F => m F) {⟨u, hus⟩}
  rw [hEqSup] at hsup
  exact hsup.symm

private lemma condExp_increment_eq (hX : IsLevyProcess T X P) {s t : ℝ≥0} (hst : s ≤ t)
    {F : ℝ → ℝ} (hF : Measurable F)
    (_hFint : Integrable (fun ω => F (DLoc.eval t (X ω) - DLoc.eval s (X ω))) P) :
    P[(fun ω => F (DLoc.eval t (X ω) - DLoc.eval s (X ω))) |
        rawPullbackFiltration X hX.measurable s] =ᵐ[P]
      fun _ => ∫ ω, F (DLoc.eval t (X ω) - DLoc.eval s (X ω)) ∂P := by
  let Dfun : Ω → ℝ := fun ω => DLoc.eval t (X ω) - DLoc.eval s (X ω)
  let g : Ω → ℝ := fun ω => F (Dfun ω)
  have hD_le : MeasurableSpace.comap Dfun (inferInstance : MeasurableSpace ℝ) ≤
      (inferInstance : MeasurableSpace Ω) := by
    exact (((DLoc.measurable_eval t).comp hX.measurable).sub
      ((DLoc.measurable_eval s).comp hX.measurable)).comap_le
  have hg_meas : Measurable[MeasurableSpace.comap Dfun (inferInstance : MeasurableSpace ℝ)] g := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap (F ∘ Dfun) inferInstance ≤
      MeasurableSpace.comap Dfun inferInstance
    have hcomp_meas : MeasurableSpace.comap (F ∘ Dfun) inferInstance =
        MeasurableSpace.comap Dfun (MeasurableSpace.comap F inferInstance) :=
      MeasurableSpace.comap_comp.symm
    rw [hcomp_meas]
    exact MeasurableSpace.comap_mono hF.comap_le
  have hind := indep_increment_rawFiltration hX hst
  have h := condExp_indep_eq (μ := P) hD_le
    ((rawPullbackFiltration X hX.measurable).le s) hg_meas.stronglyMeasurable hind
  simpa only [g, Dfun] using h

private lemma integral_exp_neg_increment (hX : IsLevyProcess T X P) {s t : ℝ≥0} (hst : s ≤ t)
    {l : ℝ} (hl : 0 ≤ l) :
    ∫ ω, Real.exp (-l * (DLoc.eval t (X ω) - DLoc.eval s (X ω))) ∂P =
      Real.exp (((t - s : ℝ≥0) : ℝ) * T.psi l) := by
  have hsd : s + (t - s) = t := add_tsub_cancel_of_le hst
  have hφ : Measurable (fun x : ℝ => Real.exp (-l * x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hcomp := (hX.stationary s (t - s)).comp hφ
  simp only [hsd] at hcomp
  have hint := hcomp.integral_eq
  have hgoal : ∫ ω, Real.exp (-l * (DLoc.eval t (X ω) - DLoc.eval s (X ω))) ∂P =
      ∫ ω, Real.exp (-l * DLoc.eval (t - s) (X ω)) ∂P := by
    simpa only [Function.comp_apply] using hint
  rw [hgoal, (laplace_eval hX (t - s) hl).2]

private lemma integrable_exp_neg_increment (hX : IsLevyProcess T X P) {s t : ℝ≥0} (hst : s ≤ t)
    {l : ℝ} (hl : 0 ≤ l) :
    Integrable (fun ω => Real.exp (-l * (DLoc.eval t (X ω) - DLoc.eval s (X ω)))) P := by
  have hsd : s + (t - s) = t := add_tsub_cancel_of_le hst
  have hφ : Measurable (fun x : ℝ => Real.exp (-l * x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hcomp := (hX.stationary s (t - s)).comp hφ
  simp only [hsd] at hcomp
  have h := hcomp.integrable_iff.mpr (laplace_eval hX (t - s) hl).1
  convert h using 1
  ext ω
  rfl

private lemma martingale_exp_tilted (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 ≤ l) :
    Martingale (fun (t : ℝ≥0) (ω : Ω) =>
      Real.exp (-l * DLoc.eval t (X ω) - (t : ℝ) * T.psi l))
      (rawPullbackFiltration X hX.measurable) P := by
  let N : ℝ≥0 → Ω → ℝ := fun t ω =>
    Real.exp (-l * DLoc.eval t (X ω) - (t : ℝ) * T.psi l)
  have hN_int (t : ℝ≥0) : Integrable (N t) P := by
    have hbase := (laplace_eval hX t hl).1
    have hconst := hbase.const_mul (Real.exp (-(t : ℝ) * T.psi l))
    have heq : N t = fun ω => Real.exp (-(t : ℝ) * T.psi l) *
        Real.exp (-l * DLoc.eval t (X ω)) := by
      funext ω
      dsimp only [N]
      rw [show -l * DLoc.eval t (X ω) - (t : ℝ) * T.psi l =
        -(t : ℝ) * T.psi l + -l * DLoc.eval t (X ω) by ring, Real.exp_add]
    rw [heq]
    exact hconst
  refine ⟨fun t => ?_, fun s t hst => ?_⟩
  · dsimp only [N]
    exact (Real.continuous_exp.measurable.comp
      (((measurable_const.mul (measurable_eval_pullback hX t)).sub measurable_const))).stronglyMeasurable
  · let d : ℝ≥0 := t - s
    have hsd : s + d = t := add_tsub_cancel_of_le hst
    let G : Ω → ℝ := fun ω => Real.exp
      (-l * (DLoc.eval t (X ω) - DLoc.eval s (X ω)) - (d : ℝ) * T.psi l)
    have hG_int : Integrable G P := by
      have hbase := (integrable_exp_neg_increment hX hst hl).const_mul
        (Real.exp (-(d : ℝ) * T.psi l))
      have heq : G = fun ω => Real.exp (-(d : ℝ) * T.psi l) *
          Real.exp (-l * (DLoc.eval t (X ω) - DLoc.eval s (X ω))) := by
        funext ω
        dsimp only [G]
        rw [show -l * (DLoc.eval t (X ω) - DLoc.eval s (X ω)) - (d : ℝ) * T.psi l =
          -(d : ℝ) * T.psi l +
            -l * (DLoc.eval t (X ω) - DLoc.eval s (X ω)) by ring, Real.exp_add]
      rw [heq]
      exact hbase
    have hNt_eq : ∀ ω, N t ω = N s ω * G ω := by
      intro ω
      dsimp only [N, G]
      rw [← Real.exp_add]
      congr 1
      have hcast : (t : ℝ) = (s : ℝ) + (d : ℝ) := by
        rw [← hsd]; push_cast; ring
      rw [hcast]
      ring
    have hG_one : ∫ ω, G ω ∂P = 1 := by
      have heq : G = fun ω => Real.exp (-(d : ℝ) * T.psi l) *
          Real.exp (-l * (DLoc.eval t (X ω) - DLoc.eval s (X ω))) := by
        funext ω
        dsimp only [G]
        rw [show -l * (DLoc.eval t (X ω) - DLoc.eval s (X ω)) - (d : ℝ) * T.psi l =
          -(d : ℝ) * T.psi l +
            -l * (DLoc.eval t (X ω) - DLoc.eval s (X ω)) by ring, Real.exp_add]
      rw [heq, integral_const_mul, integral_exp_neg_increment hX hst hl]
      change Real.exp (-(d : ℝ) * T.psi l) * Real.exp ((d : ℝ) * T.psi l) = 1
      rw [← Real.exp_add]
      simp
    have hcondG : P[G | rawPullbackFiltration X hX.measurable s] =ᵐ[P]
        fun _ => ∫ ω, G ω ∂P := by
      have hF : Measurable (fun x : ℝ => Real.exp (-l * x - (d : ℝ) * T.psi l)) := by
        fun_prop
      have h := condExp_increment_eq hX hst hF hG_int
      simpa only [G] using h
    have hprod_int : Integrable (fun ω => N s ω * G ω) P := by
      refine (hN_int t).congr ?_
      exact Eventually.of_forall fun ω => hNt_eq ω
    have hN_ss : StronglyMeasurable[rawPullbackFiltration X hX.measurable s] (N s) := by
      dsimp only [N]
      exact (Real.continuous_exp.measurable.comp
        (((measurable_const.mul (measurable_eval_pullback hX s)).sub measurable_const))).stronglyMeasurable
    have hpull := condExp_mul_of_stronglyMeasurable_left hN_ss hprod_int hG_int
    calc
      P[N t | rawPullbackFiltration X hX.measurable s] =ᵐ[P]
          P[fun ω => N s ω * G ω | rawPullbackFiltration X hX.measurable s] :=
        condExp_congr_ae (Eventually.of_forall fun ω => hNt_eq ω)
      _ =ᵐ[P] fun ω => N s ω *
          P[G | rawPullbackFiltration X hX.measurable s] ω := hpull
      _ =ᵐ[P] fun ω => N s ω * ∫ ω, G ω ∂P := by
        filter_upwards [hcondG] with ω hω
        rw [hω]
      _ =ᵐ[P] N s := by
        filter_upwards [] with ω
        rw [hG_one, mul_one]

/-! ## The compensated exponential martingale -/

private noncomputable def timeInt {Ω : Type*} (X : Ω → DLoc) (l : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (-l * DLoc.eval s.toNNReal (X ω))

private noncomputable def compensatedExp {Ω : Type*} (T : LevyTriple) (X : Ω → DLoc) (l : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-l * DLoc.eval t (X ω)) - T.psi l * timeInt X l t ω

omit [IsProbabilityMeasure P] in
private lemma measurable_exp_eval_prod (hX : IsLevyProcess T X P) (l : ℝ) :
    Measurable (fun p : Ω × ℝ => Real.exp (-l * DLoc.eval p.2.toNNReal (X p.1))) := by
  have h1 : Measurable (fun p : Ω × ℝ => DLoc.eval p.2.toNNReal (X p.1)) :=
    DLoc.measurable_eval₂.comp ((hX.measurable.comp measurable_fst).prodMk
      (measurable_real_toNNReal.comp measurable_snd))
  exact Real.continuous_exp.measurable.comp (measurable_const.mul h1)

private noncomputable def indicatorExp {Ω : Type*} (X : Ω → DLoc) (l : ℝ) (t : ℝ≥0)
    (p : Ω × ℝ) : ℝ :=
  (Set.Ioc (0 : ℝ) (t : ℝ)).indicator
    (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X p.1))) p.2

omit [IsProbabilityMeasure P] in
private lemma measurable_indicatorExp (hX : IsLevyProcess T X P) (l : ℝ) (t : ℝ≥0) :
    Measurable (indicatorExp X l t) := by
  have hbase := measurable_exp_eval_prod hX l
  have hs : MeasurableSet {p : Ω × ℝ | p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ)} :=
    measurableSet_Ioc.preimage measurable_snd
  have hfun : indicatorExp X l t = ({p : Ω × ℝ | p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ)}).indicator
      (fun p : Ω × ℝ => Real.exp (-l * DLoc.eval p.2.toNNReal (X p.1))) := by
    funext p
    rfl
  rw [hfun]
  exact hbase.indicator hs

private lemma integrable_indicatorExp (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 ≤ l)
    (t : ℝ≥0) : Integrable (indicatorExp X l t) (P.prod volume) := by
  have hmeas := measurable_indicatorExp hX l t
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hind_eq : indicatorExp X l t =
      ({p : Ω × ℝ | p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ)}).indicator
        (fun p : Ω × ℝ => Real.exp (-l * DLoc.eval p.2.toNNReal (X p.1))) := by
    funext p
    simp only [indicatorExp, Set.indicator_apply]
    by_cases hp : p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ)
    · have hp' : p ∈ {p : Ω × ℝ | p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ)} := hp
      simp only [ite_eq_left hp, ite_eq_left hp']
    · have hp' : p ∉ {p : Ω × ℝ | p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ)} := hp
      simp only [ite_eq_right hp, ite_eq_right hp']
  have hnorm_eq : ∀ p : Ω × ℝ, ‖indicatorExp X l t p‖ₑ =
      ({p : Ω × ℝ | p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ)}).indicator
        (fun p : Ω × ℝ =>
          ENNReal.ofReal (Real.exp (-l * DLoc.eval p.2.toNNReal (X p.1)))) p := by
    intro p
    rw [hind_eq]
    simp only [Set.indicator_apply]
    by_cases hp : p ∈ {p : Ω × ℝ | p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ)}
    · simp only [ite_eq_left hp]
      exact Real.enorm_eq_ofReal (Real.exp_pos _).le
    · simp only [ite_eq_right hp, enorm_zero]
  rw [lintegral_congr hnorm_eq, lintegral_indicator]
  · have hset : {p : Ω × ℝ | p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ)} =
        Set.univ ×ˢ Set.Ioc (0 : ℝ) (t : ℝ) := by
      ext p; simp
    rw [hset]
    have hinner : ∀ r ∈ Set.Ioc (0 : ℝ) (t : ℝ),
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-l * DLoc.eval r.toNNReal (X ω))) ∂P =
          ENNReal.ofReal (Real.exp ((r.toNNReal : ℝ) * T.psi l)) := by
      intro r _
      have h := ofReal_integral_eq_lintegral_ofReal (laplace_eval hX r.toNNReal hl).1
        (Eventually.of_forall fun ω => (Real.exp_pos _).le)
      rw [← h, (laplace_eval hX r.toNNReal hl).2]
    rw [setLIntegral_prod_symm _ (by
      exact (ENNReal.measurable_ofReal.comp (measurable_exp_eval_prod hX l)).aemeasurable)]
    simp only [Measure.restrict_univ]
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner]
    have hbound : (∫⁻ r in Set.Ioc (0 : ℝ) (t : ℝ),
        ENNReal.ofReal (Real.exp ((r.toNNReal : ℝ) * T.psi l)) ∂volume) ≤
        ENNReal.ofReal (Real.exp (max 0 ((t : ℝ) * T.psi l))) * ENNReal.ofReal (t : ℝ) := by
      calc
        (∫⁻ r in Set.Ioc (0 : ℝ) (t : ℝ),
            ENNReal.ofReal (Real.exp ((r.toNNReal : ℝ) * T.psi l)) ∂volume)
            ≤ ∫⁻ r in Set.Ioc (0 : ℝ) (t : ℝ),
                ENNReal.ofReal (Real.exp (max 0 ((t : ℝ) * T.psi l))) ∂volume := by
              refine setLIntegral_mono measurable_const ?_
              intro r hr
              apply ENNReal.ofReal_le_ofReal
              apply Real.exp_le_exp.mpr
              have hr0 : 0 ≤ r := hr.1.le
              have hrt : r ≤ (t : ℝ) := hr.2
              have hrt' : (r.toNNReal : ℝ) ≤ (t : ℝ) := by
                rw [Real.coe_toNNReal r hr0]; exact hrt
              by_cases hpsi : 0 ≤ T.psi l
              · exact (mul_le_mul_of_nonneg_right hrt' hpsi).trans (le_max_right _ _)
              · have hle0 : (r.toNNReal : ℝ) * T.psi l ≤ 0 :=
                  mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) (le_of_not_ge hpsi)
                exact hle0.trans (le_max_left _ _)
        _ = ENNReal.ofReal (Real.exp (max 0 ((t : ℝ) * T.psi l))) *
              volume (Set.Ioc (0 : ℝ) (t : ℝ)) := setLIntegral_const _ _
        _ = ENNReal.ofReal (Real.exp (max 0 ((t : ℝ) * T.psi l))) * ENNReal.ofReal (t : ℝ) := by
              rw [Real.volume_Ioc]; simp
    exact hbound.trans_lt (ENNReal.mul_lt_top (a := ENNReal.ofReal (Real.exp (max 0 ((t : ℝ) * T.psi l))))
      (b := ENNReal.ofReal (t : ℝ)) ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  · exact measurableSet_Ioc.preimage measurable_snd

private def clampToIcc (t : ℝ≥0) (x : ℝ) : Set.Icc (0 : ℝ) (t : ℝ) :=
  ⟨max 0 (min x (t : ℝ)), le_max_left _ _, max_le t.coe_nonneg (min_le_right _ _)⟩

private lemma clampToIcc_eq {t : ℝ≥0} {x : ℝ} (h0 : 0 ≤ x) (ht : x ≤ (t : ℝ)) :
    (clampToIcc t x : ℝ) = x := by
  dsimp only [clampToIcc]
  rw [min_eq_left ht, max_eq_right h0]

omit [IsProbabilityMeasure P] in
private lemma measurable_timeInt (hX : IsLevyProcess T X P) (l : ℝ) (t : ℝ≥0) :
    Measurable[rawPullbackFiltration X hX.measurable t] (timeInt X l t) := by
  let F : D t ℝ × ℝ → ℝ := fun p =>
    Real.exp (-l * p.1 (clampToIcc t p.2))
  have hclamp : Measurable (fun x : ℝ => clampToIcc t x) := by
    apply Measurable.subtype_mk
    fun_prop
  have hF_meas : Measurable F := by
    have heval : Measurable (fun p : D t ℝ × ℝ => p.1 (clampToIcc t p.2)) :=
      (BGW.Skorokhod.measurable_eval₂ (T := (t : ℝ)) (E := ℝ)).comp
        (measurable_fst.prodMk (hclamp.comp measurable_snd))
    exact Real.continuous_exp.measurable.comp (measurable_const.mul heval)
  let Φ : D t ℝ → ℝ := fun g =>
    ∫ x in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (-l * g (clampToIcc t x))
  have hΦ_ss : StronglyMeasurable Φ := by
    have h := hF_meas.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)))
    simpa only [Φ, F] using h
  have hΦ_meas : Measurable Φ := hΦ_ss.measurable
  have hres : Measurable[rawPullbackFiltration X hX.measurable t]
      (fun ω => DLoc.restrict t (X ω)) := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap (DLoc.restrict t ∘ X) inferInstance ≤
      MeasurableSpace.comap X (DLoc.rawFiltration t)
    rw [rawFiltration_eq_comap_restrict t, MeasurableSpace.comap_comp]
  have hcomp := hΦ_meas.comp hres
  have hEq : timeInt X l t = fun ω => Φ (DLoc.restrict t (X ω)) := by
    funext ω
    rw [timeInt]
    dsimp only [Φ]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have harg : -l * DLoc.restrict t (X ω) (clampToIcc t x) =
        -l * DLoc.eval x.toNNReal (X ω) := by
      congr 2
      have hyz : (⟨(clampToIcc t x : ℝ), (clampToIcc t x).2.1⟩ : ℝ≥0) = x.toNNReal := by
        apply NNReal.coe_injective
        change (clampToIcc t x : ℝ) = (x.toNNReal : ℝ)
        rw [Real.coe_toNNReal x hx.1.le, clampToIcc_eq hx.1.le hx.2]
      exact congrArg (X ω).1 hyz
    rw [harg]
  rw [hEq]
  exact hcomp

private lemma integrable_timeInt (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 ≤ l) (t : ℝ≥0) :
    Integrable (timeInt X l t) P := by
  have hG := integrable_indicatorExp hX hl t
  have hint := hG.integral_prod_left
  convert hint using 1
  funext ω
  rw [timeInt]
  dsimp only [indicatorExp]
  rw [integral_indicator measurableSet_Ioc]

private lemma timeInt_swap (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 ≤ l) (t : ℝ≥0)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω in A, timeInt X l t ω ∂P =
      ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
        ∫ ω in A, Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂P ∂volume := by
  let G := indicatorExp X l t
  let GA : Ω × ℝ → ℝ := fun p =>
    A.indicator (fun _ => (1 : ℝ)) p.1 * G p
  have hG_int : Integrable G (P.prod volume) := integrable_indicatorExp hX hl t
  have hAind : Measurable (fun ω : Ω => A.indicator (fun _ => (1 : ℝ)) ω) :=
    measurable_const.indicator hA
  have hGA_meas : Measurable GA := by
    have h1 : Measurable (fun p : Ω × ℝ => A.indicator (fun _ => (1 : ℝ)) p.1) :=
      hAind.comp measurable_fst
    have h2 : Measurable (fun p : Ω × ℝ => G p) := measurable_indicatorExp hX l t
    exact h1.mul h2
  have hGA_int : Integrable GA (P.prod volume) := by
    refine hG_int.mono hGA_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have hGnn : 0 ≤ G p := by
      dsimp only [G, indicatorExp]
      rw [Set.indicator_apply]
      by_cases hp : p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) <;> simp [hp, Real.exp_nonneg]
    have h1 : |A.indicator (fun _ => (1 : ℝ)) p.1| ≤ 1 := by
      by_cases hp : p.1 ∈ A <;> simp [hp]
    dsimp only [GA]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hGnn, Real.norm_eq_abs, abs_of_nonneg hGnn]
    exact mul_le_of_le_one_left hGnn h1
  have hGA_eq : (Function.uncurry fun (ω : Ω) (s : ℝ) => GA (ω, s)) = GA := by
    funext p
    rfl
  have hswap := integral_integral_swap (f := fun (ω : Ω) (s : ℝ) => GA (ω, s))
    (by rwa [hGA_eq])
  have hleft_eq : ∀ ω : Ω,
      (∫ s, GA (ω, s) ∂volume) = A.indicator (fun ω => timeInt X l t ω) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · simp only [Set.indicator_of_mem hω]
      dsimp only [GA, G, indicatorExp]
      have hfun : (fun s : ℝ => A.indicator (fun _ => (1 : ℝ)) ω *
          (Set.Ioc (0 : ℝ) (t : ℝ)).indicator
            (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X ω))) s) =
          fun s : ℝ => (Set.Ioc (0 : ℝ) (t : ℝ)).indicator
            (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X ω))) s := by
        funext s
        simp only [Set.indicator_of_mem hω, one_mul]
      rw [hfun, integral_indicator measurableSet_Ioc]
      rfl
    · simp only [Set.indicator_of_notMem hω]
      dsimp only [GA, G, indicatorExp]
      have hfun : (fun s : ℝ => A.indicator (fun _ => (1 : ℝ)) ω *
          (Set.Ioc (0 : ℝ) (t : ℝ)).indicator
            (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X ω))) s) = fun _ => 0 := by
        funext s
        simp only [Set.indicator_of_notMem hω, zero_mul]
      rw [hfun, integral_zero]
  have hright_eq : ∀ s : ℝ, (∫ ω, GA (ω, s) ∂P) =
      (Set.Ioc (0 : ℝ) (t : ℝ)).indicator
        (fun s => ∫ ω in A, Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂P) s := by
    intro s
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) (t : ℝ)
    · simp only [Set.indicator_of_mem hs]
      dsimp only [GA, G, indicatorExp]
      have hfun : (fun ω => A.indicator (fun _ => (1 : ℝ)) ω *
          (Set.Ioc (0 : ℝ) (t : ℝ)).indicator
            (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X ω))) s) =
          fun ω => A.indicator (fun _ => (1 : ℝ)) ω *
            Real.exp (-l * DLoc.eval s.toNNReal (X ω)) := by
        funext ω
        simp only [Set.indicator_apply, ite_eq_left hs]
      rw [hfun]
      have hfun2 : (fun ω => A.indicator (fun _ => (1 : ℝ)) ω *
          Real.exp (-l * DLoc.eval s.toNNReal (X ω))) =
          A.indicator (fun ω => Real.exp (-l * DLoc.eval s.toNNReal (X ω))) := by
        funext ω
        by_cases hω : ω ∈ A <;> simp [hω]
      rw [hfun2, integral_indicator hA]
    · simp only [Set.indicator_of_notMem hs]
      dsimp only [GA, G, indicatorExp]
      have hfun : (fun ω => A.indicator (fun _ => (1 : ℝ)) ω *
          (Set.Ioc (0 : ℝ) (t : ℝ)).indicator
            (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X ω))) s) = fun _ => 0 := by
        funext ω
        simp only [Set.indicator_apply, ite_eq_right hs, mul_zero]
      rw [hfun, integral_zero]
  have hleft : (∫ ω, ∫ s, GA (ω, s) ∂volume ∂P) =
      ∫ ω in A, timeInt X l t ω ∂P := by
    rw [← integral_indicator hA]
    exact integral_congr_ae (Eventually.of_forall hleft_eq)
  have hright : (∫ s, ∫ ω, GA (ω, s) ∂P ∂volume) =
      ∫ s in Set.Ioc (0 : ℝ) (t : ℝ),
        ∫ ω in A, Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂P ∂volume := by
    rw [show (∫ s, ∫ ω, GA (ω, s) ∂P ∂volume) =
        ∫ s, (Set.Ioc (0 : ℝ) (t : ℝ)).indicator
          (fun s => ∫ ω in A, Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂P) s ∂volume from
        integral_congr_ae (Eventually.of_forall hright_eq)]
    rw [integral_indicator measurableSet_Ioc]
  rw [← hleft, hswap, hright]

private lemma integrableOn_integral_exp (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 ≤ l)
    (t : ℝ≥0) {A : Set Ω} (hA : MeasurableSet A) :
    IntegrableOn (fun r : ℝ => ∫ ω in A, Real.exp (-l * DLoc.eval r.toNNReal (X ω)) ∂P)
      (Set.Ioc (0 : ℝ) (t : ℝ)) volume := by
  let H : ℝ → ℝ := fun r => ∫ ω in A, Real.exp (-l * DLoc.eval r.toNNReal (X ω)) ∂P
  let C := Real.exp (max 0 ((t : ℝ) * T.psi l))
  have hC0 : 0 ≤ C := (Real.exp_pos _).le
  let F : ℝ × Ω → ℝ := fun p =>
    A.indicator (fun _ => (1 : ℝ)) p.2 * Real.exp (-l * DLoc.eval p.1.toNNReal (X p.2))
  have hF_meas : Measurable F := by
    have hbase : Measurable (fun p : ℝ × Ω => Real.exp (-l * DLoc.eval p.1.toNNReal (X p.2))) :=
      (measurable_exp_eval_prod hX l).comp (measurable_snd.prodMk measurable_fst)
    have hAind : Measurable (fun p : ℝ × Ω => A.indicator (fun _ => (1 : ℝ)) p.2) :=
      (measurable_const.indicator hA).comp measurable_snd
    exact hAind.mul hbase
  have hH_eq : H = fun r : ℝ => ∫ ω, F (r, ω) ∂P := by
    funext r
    dsimp only [H, F]
    have hfun : (fun ω => A.indicator (fun _ => (1 : ℝ)) ω *
        Real.exp (-l * DLoc.eval r.toNNReal (X ω))) =
        A.indicator (fun ω => Real.exp (-l * DLoc.eval r.toNNReal (X ω))) := by
      funext ω
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [hfun, integral_indicator hA]
  have hH_meas : Measurable H := by
    rw [hH_eq]
    exact (hF_meas.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; rw [Real.volume_Ioc]; simp⟩
  refine (integrable_const C).mono hH_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr0 : 0 ≤ r := hr.1.le
  have hH_nonneg : 0 ≤ H r := integral_nonneg fun ω => (Real.exp_pos _).le
  have hH_le1 : H r ≤ ∫ ω, Real.exp (-l * DLoc.eval r.toNNReal (X ω)) ∂P := by
    have h1 : H r = ∫ ω, A.indicator
        (fun ω => Real.exp (-l * DLoc.eval r.toNNReal (X ω))) ω ∂P := by
      dsimp only [H]
      exact (integral_indicator hA).symm
    rw [h1]
    refine integral_mono ?_ (laplace_eval hX r.toNNReal hl).1 ?_
    · exact ((laplace_eval hX r.toNNReal hl).1).indicator hA
    · intro ω
      by_cases hω : ω ∈ A <;> simp [hω, Real.exp_nonneg]
  rw [(laplace_eval hX r.toNNReal hl).2] at hH_le1
  rw [Real.norm_eq_abs, abs_of_nonneg hH_nonneg, Real.norm_eq_abs, abs_of_nonneg hC0]
  refine hH_le1.trans ?_
  dsimp only [C]
  apply Real.exp_le_exp.mpr
  have hrt : r ≤ (t : ℝ) := hr.2
  have hrt' : (r.toNNReal : ℝ) ≤ (t : ℝ) := by
    rw [Real.coe_toNNReal r hr0]; exact hrt
  by_cases hpsi : 0 ≤ T.psi l
  · exact (mul_le_mul_of_nonneg_right hrt' hpsi).trans (le_max_right _ _)
  · have hle0 : (r.toNNReal : ℝ) * T.psi l ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) (le_of_not_ge hpsi)
    exact hle0.trans (le_max_left _ _)

private lemma integral_exp_on_rawFilter (hX : IsLevyProcess T X P) {s u : ℝ≥0} (hsu : s ≤ u)
    {l : ℝ} (hl : 0 ≤ l) {A : Set Ω}
    (hA : MeasurableSet[rawPullbackFiltration X hX.measurable s] A) :
    ∫ ω in A, Real.exp (-l * DLoc.eval u (X ω)) ∂P =
      Real.exp (((u - s : ℝ≥0) : ℝ) * T.psi l) *
        ∫ ω in A, Real.exp (-l * DLoc.eval s (X ω)) ∂P := by
  have hA_amb : MeasurableSet A := (rawPullbackFiltration X hX.measurable).le s A hA
  let f : Ω → ℝ := A.indicator (fun ω => Real.exp (-l * DLoc.eval s (X ω)))
  let g : Ω → ℝ := fun ω => Real.exp (-l * (DLoc.eval u (X ω) - DLoc.eval s (X ω)))
  have hf_raw_meas : Measurable[rawPullbackFiltration X hX.measurable s] f := by
    have h1 : Measurable[rawPullbackFiltration X hX.measurable s]
        (fun ω => Real.exp (-l * DLoc.eval s (X ω))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_eval_pullback hX s))
    exact h1.indicator hA
  have hg_meas : Measurable[MeasurableSpace.comap
      (fun ω => DLoc.eval u (X ω) - DLoc.eval s (X ω)) inferInstance] g := by
    rw [measurable_iff_comap_le]
    have hcomp : MeasurableSpace.comap g inferInstance = MeasurableSpace.comap
        (fun ω => DLoc.eval u (X ω) - DLoc.eval s (X ω))
        (MeasurableSpace.comap (fun x : ℝ => Real.exp (-l * x)) inferInstance) := by
      change MeasurableSpace.comap ((fun x : ℝ => Real.exp (-l * x)) ∘
        fun ω => DLoc.eval u (X ω) - DLoc.eval s (X ω)) inferInstance = _
      exact MeasurableSpace.comap_comp.symm
    rw [hcomp]
    refine MeasurableSpace.comap_mono ?_
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).comap_le
  have hind := indep_increment_rawFiltration hX hsu
  have hind_fg : IndepFun f g P := by
    have h1 : Indep (MeasurableSpace.comap f inferInstance)
        (MeasurableSpace.comap
          (fun ω => DLoc.eval u (X ω) - DLoc.eval s (X ω)) inferInstance) P :=
      (indep_of_indep_of_le_right hind hf_raw_meas.comap_le).symm
    exact indep_of_indep_of_le_right h1 hg_meas.comap_le
  have hf_int : Integrable f P := ((laplace_eval hX s hl).1).indicator hA_amb
  have hg_int : Integrable g P := integrable_exp_neg_increment hX hsu hl
  have hprod := hind_fg.integral_fun_mul_eq_mul_integral
    hf_int.aestronglyMeasurable hg_int.aestronglyMeasurable
  have hfg_eq : (fun ω => f ω * g ω) =
      A.indicator (fun ω => Real.exp (-l * DLoc.eval u (X ω))) := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [f, g, Set.indicator_of_mem hω]
      rw [← Real.exp_add]
      congr 1; ring
    · simp only [f, g, Set.indicator_of_notMem hω, zero_mul]
  have hInt_f : ∫ ω, f ω ∂P = ∫ ω in A, Real.exp (-l * DLoc.eval s (X ω)) ∂P := by
    dsimp only [f]
    exact integral_indicator hA_amb
  have hInt_prod : ∫ ω, f ω * g ω ∂P =
      ∫ ω in A, Real.exp (-l * DLoc.eval u (X ω)) ∂P := by
    rw [hfg_eq, integral_indicator hA_amb]
  have hInt_g : ∫ ω, g ω ∂P = Real.exp (((u - s : ℝ≥0) : ℝ) * T.psi l) := by
    dsimp only [g]
    exact integral_exp_neg_increment hX hsu hl
  rw [hInt_prod, hInt_f, hInt_g] at hprod
  exact hprod.trans (mul_comm _ _)

private lemma integral_Ioc_exp_sub {ψ : ℝ} (hψ : 0 < ψ) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ r in Set.Ioc (s : ℝ) (t : ℝ), Real.exp ((r - (s : ℝ)) * ψ) ∂volume =
      (Real.exp (((t - s : ℝ≥0) : ℝ) * ψ) - 1) / ψ := by
  have hle : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  rw [← intervalIntegral.integral_of_le hle]
  let F : ℝ → ℝ := fun x => Real.exp ((x - (s : ℝ)) * ψ) / ψ
  have hderiv : ∀ x ∈ Set.uIcc (s : ℝ) (t : ℝ),
      HasDerivAt F (Real.exp ((x - (s : ℝ)) * ψ)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => (x - (s : ℝ)) * ψ) ψ x := by
      simpa using ((hasDerivAt_id x).sub_const (s : ℝ)).mul_const ψ
    have h2 : HasDerivAt (fun x : ℝ => Real.exp ((x - (s : ℝ)) * ψ))
        (Real.exp ((x - (s : ℝ)) * ψ) * ψ) x := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_exp ((x - (s : ℝ)) * ψ)).comp x h1
    have h3 := h2.div_const ψ
    convert h3 using 1
    field_simp [hψ.ne']
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp ((x - (s : ℝ)) * ψ)) volume
      (s : ℝ) (t : ℝ) :=
    (by fun_prop : Continuous (fun x : ℝ => Real.exp ((x - (s : ℝ)) * ψ))).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  dsimp only [F] at h
  rw [h]
  rw [NNReal.coe_sub hst]
  rw [show (s : ℝ) - (s : ℝ) = 0 by ring, zero_mul, Real.exp_zero]
  field_simp [hψ.ne']

private lemma martingale_exp_compensated (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 ≤ l)
    (hψ : 0 < T.psi l) :
    Martingale (fun t ω => compensatedExp T X l t ω)
      (rawPullbackFiltration X hX.measurable) P := by
  let M : ℝ≥0 → Ω → ℝ := fun t ω => compensatedExp T X l t ω
  have hM_int (t : ℝ≥0) : Integrable (M t) P := by
    have h1 := (laplace_eval hX t hl).1
    have h2 := (integrable_timeInt hX hl t).const_mul (T.psi l)
    exact h1.sub h2
  have hadapt : StronglyAdapted (rawPullbackFiltration X hX.measurable) M := by
    intro t
    have h1 : Measurable[rawPullbackFiltration X hX.measurable t]
        (fun ω => Real.exp (-l * DLoc.eval t (X ω))) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_eval_pullback hX t))
    have h2 : Measurable[rawPullbackFiltration X hX.measurable t] (timeInt X l t) :=
      measurable_timeInt hX l t
    exact (h1.sub (measurable_const.mul h2)).stronglyMeasurable
  refine ⟨hadapt, fun s t hst => ?_⟩
  have hforall : ∀ A : Set Ω, MeasurableSet[rawPullbackFiltration X hX.measurable s] A →
      ∫ ω in A, M s ω ∂P = ∫ ω in A, M t ω ∂P := by
    intro A hA
    have hA_amb : MeasurableSet A := (rawPullbackFiltration X hX.measurable).le s A hA
    let H : ℝ → ℝ := fun r => ∫ ω in A, Real.exp (-l * DLoc.eval r.toNNReal (X ω)) ∂P
    have hH_int := integrableOn_integral_exp hX hl t hA_amb
    have hH_s : IntegrableOn H (Set.Ioc (0 : ℝ) (s : ℝ)) volume :=
      hH_int.mono_set (by
        intro r hr
        exact ⟨hr.1, hr.2.trans (by exact_mod_cast hst)⟩)
    have hH_t : IntegrableOn H (Set.Ioc (s : ℝ) (t : ℝ)) volume :=
      hH_int.mono_set (by
        intro r hr
        exact ⟨lt_of_le_of_lt s.coe_nonneg hr.1, hr.2⟩)
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (s : ℝ)) (Set.Ioc (s : ℝ) (t : ℝ)) := by
      rw [Set.disjoint_left]
      intro r hr1 hr2
      linarith [hr1.2, hr2.1]
    have hunion : Set.Ioc (0 : ℝ) (s : ℝ) ∪ Set.Ioc (s : ℝ) (t : ℝ) =
        Set.Ioc (0 : ℝ) (t : ℝ) := by
      ext r
      simp only [Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, le_trans h2 (by exact_mod_cast hst)⟩
        · exact ⟨lt_of_le_of_lt s.coe_nonneg h1, h2⟩
      · intro hr
        by_cases hrs : r ≤ (s : ℝ)
        · exact Or.inl ⟨hr.1, hrs⟩
        · push Not at hrs
          exact Or.inr ⟨hrs, hr.2⟩
    have hsplit : ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), H r ∂volume =
        ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), H r ∂volume +
          ∫ r in Set.Ioc (s : ℝ) (t : ℝ), H r ∂volume := by
      rw [← hunion]
      exact setIntegral_union hdisj measurableSet_Ioc hH_s hH_t
    have hIt_split : ∫ ω in A, timeInt X l t ω ∂P =
        ∫ ω in A, timeInt X l s ω ∂P +
          ∫ r in Set.Ioc (s : ℝ) (t : ℝ), H r ∂volume := by
      rw [timeInt_swap hX hl t hA_amb]
      change (∫ r in Set.Ioc (0 : ℝ) (t : ℝ), H r ∂volume) =
        ∫ ω in A, timeInt X l s ω ∂P + ∫ r in Set.Ioc (s : ℝ) (t : ℝ), H r ∂volume
      rw [timeInt_swap hX hl s hA_amb]
      exact hsplit
    have htail : ∫ r in Set.Ioc (s : ℝ) (t : ℝ), H r ∂volume =
        (Real.exp (((t - s : ℝ≥0) : ℝ) * T.psi l) - 1) / T.psi l *
          ∫ ω in A, Real.exp (-l * DLoc.eval s (X ω)) ∂P := by
      have hcongr : ∫ r in Set.Ioc (s : ℝ) (t : ℝ), H r ∂volume =
          ∫ r in Set.Ioc (s : ℝ) (t : ℝ),
            Real.exp ((r - (s : ℝ)) * T.psi l) *
              ∫ ω in A, Real.exp (-l * DLoc.eval s (X ω)) ∂P ∂volume := by
        refine setIntegral_congr_fun measurableSet_Ioc ?_
        intro r hr
        dsimp only [H]
        have hr0 : 0 ≤ r := le_trans s.coe_nonneg hr.1.le
        have hsr : s ≤ r.toNNReal := by
          rw [← NNReal.coe_le_coe]
          rw [Real.coe_toNNReal r hr0]
          exact hr.1.le
        have h := integral_exp_on_rawFilter hX hsr hl hA
        have hsubeq : ((r.toNNReal - s : ℝ≥0) : ℝ) = r - (s : ℝ) := by
          rw [NNReal.coe_sub hsr, Real.coe_toNNReal r hr0]
        rwa [hsubeq] at h
      rw [hcongr, integral_mul_const, integral_Ioc_exp_sub hψ hst]
    have hMt_val : ∫ ω in A, M t ω ∂P =
        Real.exp (((t - s : ℝ≥0) : ℝ) * T.psi l) *
            ∫ ω in A, Real.exp (-l * DLoc.eval s (X ω)) ∂P -
          T.psi l * ∫ ω in A, timeInt X l t ω ∂P := by
      have h1 : ∫ ω in A, M t ω ∂P =
          ∫ ω in A, Real.exp (-l * DLoc.eval t (X ω)) ∂P -
            T.psi l * ∫ ω in A, timeInt X l t ω ∂P := by
        dsimp only [M, compensatedExp]
        rw [integral_sub ((laplace_eval hX t hl).1.integrableOn)
          ((integrable_timeInt hX hl t).const_mul (T.psi l)).integrableOn, integral_const_mul]
      rw [h1, integral_exp_on_rawFilter hX hst hl hA]
    have hMs_val : ∫ ω in A, M s ω ∂P =
        ∫ ω in A, Real.exp (-l * DLoc.eval s (X ω)) ∂P -
          T.psi l * ∫ ω in A, timeInt X l s ω ∂P := by
      dsimp only [M, compensatedExp]
      rw [integral_sub ((laplace_eval hX s hl).1.integrableOn)
        ((integrable_timeInt hX hl s).const_mul (T.psi l)).integrableOn, integral_const_mul]
    rw [hMs_val, hMt_val, hIt_split, htail]
    field_simp [hψ.ne']
    ring
  have h := ae_eq_condExp_of_forall_setIntegral_eq
    ((rawPullbackFiltration X hX.measurable).le s)
    (f := fun ω => M t ω) (g := fun ω => M s ω) (hM_int t)
    (fun A _ _ => (hM_int s).integrableOn)
    (fun A hA _ => hforall A hA)
    (hadapt s).aestronglyMeasurable
  exact h.symm

private lemma exists_nat_mul_between {δ : ℝ≥0} (hδ : 0 < δ) (s : ℝ≥0) :
    ∃ i : ℕ, s < (i : ℝ≥0) * δ ∧ (i : ℝ≥0) * δ ≤ s + δ := by
  let x : ℝ := (s : ℝ) / (δ : ℝ)
  let i : ℕ := Nat.floor x + 1
  have hδpos : 0 < (δ : ℝ) := hδ
  have hx_nonneg : 0 ≤ x := div_nonneg s.2 hδ.le
  have hfloor : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx_nonneg
  refine ⟨i, ?_, ?_⟩
  · have hlt : x < (i : ℝ) := by
      dsimp only [i]
      push_cast
      exact Nat.lt_floor_add_one x
    have h := mul_lt_mul_of_pos_right hlt hδpos
    dsimp only [x] at h
    rw [div_mul_cancel₀ _ (ne_of_gt hδpos)] at h
    rw [← NNReal.coe_lt_coe]
    push_cast
    exact h
  · have hle : (i : ℝ) ≤ x + 1 := by
      dsimp only [i]
      push_cast
      linarith
    have h := mul_le_mul_of_nonneg_right hle hδpos.le
    rw [add_mul, one_mul] at h
    dsimp only [x] at h
    rw [div_mul_cancel₀ _ (ne_of_gt hδpos)] at h
    rw [← NNReal.coe_le_coe]
    push_cast
    exact h

private lemma exists_dyadic_grid_lt {f : DLoc} {K : ℝ≥0} {y : ℝ} {s : ℝ≥0}
    (hsK : s ≤ K) (hlt : DLoc.eval s f < -y) :
    ∃ m i : ℕ, i ≤ 2 ^ m ∧
      DLoc.eval ((i : ℝ≥0) * (K / ((2 : ℝ≥0) ^ m))) f < -y := by
  by_cases hsK_eq : s = K
  · refine ⟨0, 1, by norm_num, ?_⟩
    subst s
    have h2 : ((2 : ℝ≥0) ^ 0) = 1 := by norm_num
    have hdiv : K / ((2 : ℝ≥0) ^ 0) = K := by rw [h2, div_one]
    simp only [Nat.cast_one, one_mul, hdiv]
    exact hlt
  · have hs_lt_K : s < K := lt_of_le_of_ne hsK hsK_eq
    have hKpos : 0 < K := lt_of_le_of_lt (bot_le : (0 : ℝ≥0) ≤ s) hs_lt_K
    have hev : ∀ᶠ u in 𝓝[Set.Ioi s] s, DLoc.eval u f < -y :=
      (f.2.isRightContinuous s).eventually (isOpen_Iio.mem_nhds hlt)
    have hset : {u : ℝ≥0 | DLoc.eval u f < -y} ∈ 𝓝[Set.Ioi s] s := hev
    rw [(nhdsGT_basis s).mem_iff] at hset
    obtain ⟨b, hsb, hb⟩ := hset
    let eps : ℝ≥0 := min (b - s) (K - s)
    have hepspos : 0 < eps := by
      apply lt_min
      · exact tsub_pos_of_lt hsb
      · exact tsub_pos_of_lt hs_lt_K
    have htop : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    have hev_m : ∀ᶠ m : ℕ in atTop, ((K : ℝ) / (eps : ℝ)) < (2 : ℝ) ^ m :=
      htop.eventually (eventually_gt_atTop _)
    obtain ⟨m, hm⟩ := hev_m.exists
    let δ : ℝ≥0 := K / ((2 : ℝ≥0) ^ m)
    have hδpos : 0 < δ := by
      dsimp only [δ]
      exact div_pos hKpos (by positivity)
    have hδlt : δ < eps := by
      rw [← NNReal.coe_lt_coe]
      dsimp only [δ]
      rw [NNReal.coe_div]
      push_cast
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
      rw [div_lt_iff₀ h2pos]
      have hepsR : (0 : ℝ) < (eps : ℝ) := hepspos
      have h := (div_lt_iff₀ hepsR).mp hm
      nlinarith [h]
    have hδ_b : δ < b - s := lt_of_lt_of_le hδlt (min_le_left _ _)
    have hδ_K : δ < K - s := lt_of_lt_of_le hδlt (min_le_right _ _)
    obtain ⟨i, his, hile⟩ := exists_nat_mul_between hδpos s
    have hi_lt_b : (i : ℝ≥0) * δ < b := by
      calc (i : ℝ≥0) * δ ≤ s + δ := hile
        _ < s + (b - s) := add_lt_add_of_le_of_lt (le_refl s) hδ_b
        _ = b := add_tsub_cancel_of_le hsb.le
    have hi_lt_K : (i : ℝ≥0) * δ < K := by
      calc (i : ℝ≥0) * δ ≤ s + δ := hile
        _ < s + (K - s) := add_lt_add_of_le_of_lt (le_refl s) hδ_K
        _ = K := add_tsub_cancel_of_le hsK
    have hval : DLoc.eval ((i : ℝ≥0) * δ) f < -y := hb ⟨his, hi_lt_b⟩
    have hi_le : i ≤ 2 ^ m := by
      by_contra hgt
      push Not at hgt
      have hpowpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ m := by positivity
      have hK_eq : K = ((2 : ℝ≥0) ^ m) * δ := by
        dsimp only [δ]
        rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hpowpos)]
      have hle_nat : 2 ^ m ≤ i := Nat.le_of_lt hgt
      have hle : ((2 : ℝ≥0) ^ m) * δ ≤ (i : ℝ≥0) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle_nat) δ.2
      rw [← hK_eq] at hle
      exact not_lt_of_ge hle hi_lt_K
    exact ⟨m, i, hi_le, hval⟩

private lemma mul_pow_mul_div {K : ℝ≥0} {m d i : ℕ} :
    (((i * 2 ^ d : ℕ) : ℝ≥0) * (K / ((2 : ℝ≥0) ^ (m + d)))) =
      (i : ℝ≥0) * (K / ((2 : ℝ≥0) ^ m)) := by
  apply NNReal.coe_injective
  push_cast
  rw [pow_add]
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [h2, h2d]

/-! ## Dyadic grid stopping times -/

private noncomputable def gridIdx (c : ℝ) (K : ℝ≥0) (m : ℕ) (f : DLoc) : ℕ :=
  if h : ∃ i : ℕ, i ≤ 2 ^ m ∧ DLoc.eval ((i : ℝ≥0) * (K / ((2 : ℝ≥0) ^ m))) f < -c then
    Nat.find h else 2 ^ m

private noncomputable def gridTime (c : ℝ) (K : ℝ≥0) (m : ℕ) (f : DLoc) : ℝ≥0 :=
  (gridIdx c K m f : ℝ≥0) * (K / ((2 : ℝ≥0) ^ m))

private lemma gridIdx_le (c : ℝ) (K : ℝ≥0) (m : ℕ) (f : DLoc) :
    gridIdx c K m f ≤ 2 ^ m := by
  dsimp only [gridIdx]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

private lemma gridTime_le_K (c : ℝ) (K : ℝ≥0) (m : ℕ) (f : DLoc) :
    gridTime c K m f ≤ K := by
  dsimp only [gridTime]
  have hpowpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ m := by positivity
  calc
    (gridIdx c K m f : ℝ≥0) * (K / (2 : ℝ≥0) ^ m)
        ≤ (2 : ℝ≥0) ^ m * (K / (2 : ℝ≥0) ^ m) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast gridIdx_le c K m f) bot_le
    _ = K := by
          rw [mul_comm]
          exact div_mul_cancel₀ K (ne_of_gt hpowpos)

private lemma gridTime_eq_K_of_not (c : ℝ) (K : ℝ≥0) (m : ℕ) (f : DLoc)
    (h : ¬ ∃ i : ℕ, i ≤ 2 ^ m ∧ DLoc.eval ((i : ℝ≥0) * (K / ((2 : ℝ≥0) ^ m))) f < -c) :
    gridTime c K m f = K := by
  have hK : ((2 : ℝ≥0) ^ m) * (K / ((2 : ℝ≥0) ^ m)) = K := by
    have hpowpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ m := by positivity
    rw [mul_comm]
    exact div_mul_cancel₀ K (ne_of_gt hpowpos)
  dsimp only [gridTime, gridIdx]
  rw [dite_eq_right h]
  exact_mod_cast hK

omit [IsProbabilityMeasure P] in
private lemma gridTime_isStoppingTime (hX : IsLevyProcess T X P) (c : ℝ) (K : ℝ≥0) (m : ℕ) :
    IsStoppingTime (rawPullbackFiltration X hX.measurable)
      (fun ω => (gridTime c K m (X ω) : WithTop ℝ≥0)) := by
  intro t
  by_cases hKt : K ≤ t
  · have hset : {ω : Ω | (gridTime c K m (X ω) : WithTop ℝ≥0) ≤ t} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact_mod_cast (gridTime_le_K c K m (X ω)).trans hKt
    rw [hset]
    exact MeasurableSet.univ
  · let N : ℕ := 2 ^ m
    let δ : ℝ≥0 := K / (N : ℝ≥0)
    let idxSet : Finset ℕ := (Finset.range (N + 1)).filter (fun i => (i : ℝ≥0) * δ ≤ t)
    have hset : {ω : Ω | (gridTime c K m (X ω) : WithTop ℝ≥0) ≤ t} =
        ⋃ i ∈ idxSet, {ω : Ω | DLoc.eval ((i : ℝ≥0) * δ) (X ω) < -c} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, idxSet, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hle
        have hpowpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ m := by positivity
        have hNpow : (N : ℝ≥0) = (2 : ℝ≥0) ^ m := by
          dsimp only [N]; push_cast; rfl
        have hNeq : (N : ℝ≥0) * δ = K := by
          dsimp only [δ]
          rw [mul_comm]
          exact div_mul_cancel₀ K (by exact_mod_cast (Nat.pos_iff_ne_zero.mp
            (by dsimp only [N]; positivity)))
        have hidxle : gridIdx c K m (X ω) ≤ N := gridIdx_le c K m (X ω)
        have hidxlt : gridIdx c K m (X ω) < N := by
          by_contra hge
          push Not at hge
          have heqN : gridIdx c K m (X ω) = N := le_antisymm hidxle hge
          have hteqK : gridTime c K m (X ω) = K := by
            dsimp only [gridTime]
            rw [heqN]
            exact_mod_cast hNeq
          have hgt : (K : ℝ≥0) ≤ t := by
            rw [← hteqK]
            exact_mod_cast hle
          exact hKt hgt
        have hh : ∃ i : ℕ, i ≤ 2 ^ m ∧
            DLoc.eval ((i : ℝ≥0) * (K / ((2 : ℝ≥0) ^ m))) (X ω) < -c := by
          by_contra hno
          have heq : gridTime c K m (X ω) = K := gridTime_eq_K_of_not c K m (X ω) hno
          have hgt : K ≤ t := by
            rw [← heq]
            exact_mod_cast hle
          exact hKt hgt
        have hgrid : gridIdx c K m (X ω) = Nat.find hh := by
          dsimp only [gridIdx]
          exact dite_eq_left hh
        have hspec := Nat.find_spec hh
        have hle_t : (gridIdx c K m (X ω) : ℝ≥0) * δ ≤ t := by
          have hle0 : gridTime c K m (X ω) ≤ t := by exact_mod_cast hle
          dsimp only [gridTime] at hle0
          rw [show δ = K / (2 : ℝ≥0) ^ m by dsimp only [δ]; rw [hNpow]]
          exact hle0
        refine ⟨gridIdx c K m (X ω), ⟨Nat.lt_succ_of_le hidxle, hle_t⟩, ?_⟩
        rw [hgrid]
        simpa only [δ, hNpow] using hspec.2
      · rintro ⟨i, ⟨hi_lt, hile⟩, hval⟩
        have hpow : (N : ℝ≥0) = (2 : ℝ≥0) ^ m := by
          dsimp only [N]; push_cast; rfl
        have hile2 : i ≤ 2 ^ m := by simpa only [N] using Nat.lt_succ_iff.mp hi_lt
        have hval2 : DLoc.eval ((i : ℝ≥0) * (K / ((2 : ℝ≥0) ^ m))) (X ω) < -c := by
          simpa only [δ, hpow] using hval
        have hh : ∃ j : ℕ, j ≤ 2 ^ m ∧
            DLoc.eval ((j : ℝ≥0) * (K / ((2 : ℝ≥0) ^ m))) (X ω) < -c :=
          ⟨i, hile2, hval2⟩
        have hgrid : gridIdx c K m (X ω) = Nat.find hh := by
          dsimp only [gridIdx]
          exact dite_eq_left hh
        have hmin : gridIdx c K m (X ω) ≤ i := by
          rw [hgrid]
          exact Nat.find_min' hh ⟨hile2, hval2⟩
        have hile' : (i : ℝ≥0) * (K / (2 : ℝ≥0) ^ m) ≤ t := by
          simpa only [δ, hpow] using hile
        have hle_t : gridTime c K m (X ω) ≤ t := by
          dsimp only [gridTime]
          calc (gridIdx c K m (X ω) : ℝ≥0) * (K / (2 : ℝ≥0) ^ m)
              ≤ (i : ℝ≥0) * (K / (2 : ℝ≥0) ^ m) := by
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmin) bot_le
            _ ≤ t := hile'
        exact_mod_cast hle_t
    rw [hset]
    refine MeasurableSet.biUnion (Finset.countable_toSet idxSet) ?_
    intro i hi
    have hi_lt : i < N + 1 := (Finset.mem_filter.mp hi).1 |> Finset.mem_range.mp
    have hile : (i : ℝ≥0) * δ ≤ t := (Finset.mem_filter.mp hi).2
    have hmeas : Measurable[rawPullbackFiltration X hX.measurable ((i : ℝ≥0) * δ)]
        (fun ω => DLoc.eval ((i : ℝ≥0) * δ) (X ω)) := measurable_eval_pullback hX _
    have hmeas' := hmeas.mono ((rawPullbackFiltration X hX.measurable).mono hile) le_rfl
    exact measurableSet_lt hmeas' measurable_const

private lemma path_exp_bound (f : DLoc) (l : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ≥0, s ≤ K →
      |Real.exp (-l * DLoc.eval s f)| ≤ C := by
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range (DLoc.restrict K f))
  refine ⟨Real.exp (|l| * max D 0), (Real.exp_pos _).le, ?_⟩
  intro s hs
  have hmem : (DLoc.restrict K f) ⟨(s : ℝ), s.2, by exact_mod_cast hs⟩ ∈
      Set.range (DLoc.restrict K f) := ⟨_, rfl⟩
  have hle : |DLoc.eval s f| ≤ D := by
    have h := hD _ hmem
    change ‖DLoc.eval s f‖ ≤ D at h
    rwa [Real.norm_eq_abs] at h
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc -l * DLoc.eval s f = -(l * DLoc.eval s f) := by ring
    _ ≤ |l * DLoc.eval s f| := neg_le_abs _
    _ = |l| * |DLoc.eval s f| := abs_mul l _
    _ ≤ |l| * max D 0 := mul_le_mul_of_nonneg_left (hle.trans (le_max_left D 0)) (abs_nonneg l)

private noncomputable def timeIntPath (f : DLoc) (l : ℝ) (t : ℝ≥0) : ℝ :=
  ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), Real.exp (-l * DLoc.eval s.toNNReal f)

omit [MeasurableSpace Ω] in
private lemma timeInt_eq_path (ω : Ω) (l : ℝ) (t : ℝ≥0) :
    timeInt X l t ω = timeIntPath (X ω) l t := rfl

private lemma integrableOn_path_exp (f : DLoc) (l : ℝ) (K : ℝ≥0) :
    IntegrableOn (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal f))
      (Set.Ioc (0 : ℝ) (K : ℝ)) volume := by
  obtain ⟨B, hB0, hB⟩ := path_exp_bound f l K
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (K : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; rw [Real.volume_Ioc]; simp⟩
  refine (integrable_const B).mono ?_ ?_
  · have heval : Measurable (fun s : ℝ => DLoc.eval s.toNNReal f) :=
      DLoc.measurable_eval₂.comp (measurable_const.prodMk
        (measurable_real_toNNReal.comp measurable_id))
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul heval)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simpa only [Real.norm_eq_abs, abs_of_nonneg hB0] using
      hB s.toNNReal (by rw [← NNReal.coe_le_coe]; rw [Real.coe_toNNReal s hs.1.le]; exact hs.2)

private lemma timeIntPath_sub_eq (f : DLoc) (l : ℝ) (K : ℝ≥0) {s t : ℝ≥0}
    (hs : s ≤ K) (ht : t ≤ K) (hst : s ≤ t) :
    timeIntPath f l t = timeIntPath f l s +
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), Real.exp (-l * DLoc.eval r.toNNReal f) := by
  have hfi := integrableOn_path_exp f l K
  have hsub1 : Set.Ioc (0 : ℝ) (s : ℝ) ⊆ Set.Ioc (0 : ℝ) (K : ℝ) := by
    intro r hr; exact ⟨hr.1, hr.2.trans (by exact_mod_cast hs)⟩
  have hsub2 : Set.Ioc (s : ℝ) (t : ℝ) ⊆ Set.Ioc (0 : ℝ) (K : ℝ) := by
    intro r hr; exact ⟨lt_of_le_of_lt (NNReal.coe_nonneg s) hr.1, hr.2.trans (by exact_mod_cast ht)⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) (s : ℝ)) (Set.Ioc (s : ℝ) (t : ℝ)) := by
    rw [Set.disjoint_left]; intro r hr1 hr2; linarith [hr1.2, hr2.1]
  have hunion : Set.Ioc (0 : ℝ) (s : ℝ) ∪ Set.Ioc (s : ℝ) (t : ℝ) =
      Set.Ioc (0 : ℝ) (t : ℝ) := by
    ext r; simp only [Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans (by exact_mod_cast hst)⟩
      · exact ⟨lt_of_le_of_lt (NNReal.coe_nonneg s) h1, h2⟩
    · intro hr
      by_cases hrs : r ≤ (s : ℝ)
      · exact Or.inl ⟨hr.1, hrs⟩
      · push Not at hrs; exact Or.inr ⟨hrs, hr.2⟩
  have hsplit := setIntegral_union hdisj measurableSet_Ioc (hfi.mono_set hsub1) (hfi.mono_set hsub2)
  rw [hunion] at hsplit
  exact hsplit

private lemma exists_timeIntPath_lipschitz (f : DLoc) (l : ℝ) (K : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ≥0, s ≤ K → t ≤ K → s ≤ t →
      |timeIntPath f l t - timeIntPath f l s| ≤ C * ((t - s : ℝ≥0) : ℝ) := by
  obtain ⟨B, hB0, hB⟩ := path_exp_bound f l K
  refine ⟨B, hB0, fun s t hs ht hst => ?_⟩
  have hsub := timeIntPath_sub_eq f l K hs ht hst
  have hbound : ‖∫ r in Set.Ioc (s : ℝ) (t : ℝ),
      Real.exp (-l * DLoc.eval r.toNNReal f)‖ ≤
      B * volume.real (Set.Ioc (s : ℝ) (t : ℝ)) := by
    refine norm_setIntegral_le_of_norm_le_const ?_ ?_
    · rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    · intro r hr
      have hr0 : 0 ≤ r := lt_of_le_of_lt (NNReal.coe_nonneg s) hr.1 |>.le
      have hrt : r ≤ (K : ℝ) := hr.2.trans (by exact_mod_cast ht)
      have hrn : r.toNNReal ≤ K := by
        rw [← NNReal.coe_le_coe]; simpa [Real.coe_toNNReal r hr0] using hrt
      rw [Real.norm_eq_abs]
      exact hB r.toNNReal hrn
  have hdiff : timeIntPath f l t - timeIntPath f l s =
      ∫ r in Set.Ioc (s : ℝ) (t : ℝ), Real.exp (-l * DLoc.eval r.toNNReal f) := by
    rw [hsub]; ring
  have hvol : volume.real (Set.Ioc (s : ℝ) (t : ℝ)) = ((t - s : ℝ≥0) : ℝ) := by
    rw [Measure.real, Real.volume_Ioc]
    have hle : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    exact (NNReal.coe_sub hst).symm
  rw [hdiff, ← Real.norm_eq_abs]
  rw [hvol] at hbound
  exact hbound

omit [MeasurableSpace Ω] in
private lemma timeInt_mono (ω : Ω) (l : ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    timeInt X l s ω ≤ timeInt X l t ω := by
  rw [timeInt_eq_path ω l s, timeInt_eq_path ω l t]
  have hfi := integrableOn_path_exp (X ω) l t
  refine setIntegral_mono_set hfi ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Real.exp_nonneg _
  · exact Eventually.of_forall fun r hr => ⟨hr.1, hr.2.trans (by exact_mod_cast hst)⟩

omit [MeasurableSpace Ω] in
private lemma timeInt_nonneg (ω : Ω) (l : ℝ) (t : ℝ≥0) : 0 ≤ timeInt X l t ω :=
  integral_nonneg fun _ => Real.exp_nonneg _

private noncomputable def Tcap (c : ℝ) (K : ℝ≥0) (f : DLoc) : ℝ≥0 :=
  ((min (DLoc.strictPassageBelow (-c) f) (K : WithTop ℝ≥0))).untopA

private lemma untopA_coe_nnreal (r : ℝ≥0) : ((r : WithTop ℝ≥0).untopA) = r := by
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
  exact (WithTop.untop_eq_iff _).2 rfl

private lemma min_passage_ne_top (c : ℝ) (K : ℝ≥0) (f : DLoc) :
    min (DLoc.strictPassageBelow (-c) f) (K : WithTop ℝ≥0) ≠ ⊤ :=
  ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)

private lemma coe_Tcap (c : ℝ) (K : ℝ≥0) (f : DLoc) :
    (Tcap c K f : WithTop ℝ≥0) = min (DLoc.strictPassageBelow (-c) f) (K : WithTop ℝ≥0) := by
  dsimp only [Tcap]
  cases h : min (DLoc.strictPassageBelow (-c) f) (K : WithTop ℝ≥0) with
  | top => exact (min_passage_ne_top c K f h).elim
  | coe r => exact untopA_coe_nnreal r ▸ rfl

private lemma Tcap_le_K (c : ℝ) (K : ℝ≥0) (f : DLoc) : Tcap c K f ≤ K := by
  rw [← WithTop.coe_le_coe, coe_Tcap]
  exact min_le_right _ _

private lemma Tcap_le_gridTime (c : ℝ) (K : ℝ≥0) (m : ℕ) (f : DLoc) :
    Tcap c K f ≤ gridTime c K m f := by
  by_cases h : ∃ i : ℕ, i ≤ 2 ^ m ∧ DLoc.eval ((i : ℝ≥0) * (K / ((2 : ℝ≥0) ^ m))) f < -c
  · have hgrid : gridIdx c K m f = Nat.find h := by dsimp only [gridIdx]; exact dite_eq_left h
    have hspec := Nat.find_spec h
    have hcross : DLoc.eval (gridTime c K m f) f < -c := by
      dsimp only [gridTime]
      rw [hgrid]
      exact hspec.2
    have hleT : DLoc.strictPassageBelow (-c) f ≤ (gridTime c K m f : WithTop ℝ≥0) :=
      iInf_le_of_le (gridTime c K m f) (iInf_le _ hcross)
    have hmin : min (DLoc.strictPassageBelow (-c) f) (K : WithTop ℝ≥0) ≤
        (gridTime c K m f : WithTop ℝ≥0) :=
      le_trans (min_le_left _ _) hleT
    have hco : (Tcap c K f : WithTop ℝ≥0) ≤ (gridTime c K m f : WithTop ℝ≥0) := by
      rw [coe_Tcap]; exact hmin
    exact WithTop.coe_le_coe.mp hco
  · rw [gridTime_eq_K_of_not c K m f h]
    exact Tcap_le_K c K f

private lemma eventually_gridTime_le (c : ℝ) (K : ℝ≥0) (f : DLoc) {s : ℝ≥0}
    (hs : Tcap c K f < s) :
    ∃ M : ℕ, ∀ m ≥ M, gridTime c K m f ≤ s := by
  by_cases hKs : K ≤ s
  · exact ⟨0, fun m _ => (gridTime_le_K c K m f).trans hKs⟩
  · push Not at hKs
    have hmin_ltK : min (DLoc.strictPassageBelow (-c) f) (K : WithTop ℝ≥0) <
        (K : WithTop ℝ≥0) := by
      rw [← coe_Tcap]
      exact_mod_cast lt_trans hs hKs
    have hTK : DLoc.strictPassageBelow (-c) f < (K : WithTop ℝ≥0) := by
      by_contra hge
      push Not at hge
      have hmin_eq : min (DLoc.strictPassageBelow (-c) f) (K : WithTop ℝ≥0) = (K : WithTop ℝ≥0) :=
        min_eq_right hge
      rw [hmin_eq] at hmin_ltK
      exact lt_irrefl _ hmin_ltK
    have hmin : min (DLoc.strictPassageBelow (-c) f) (K : WithTop ℝ≥0) =
        DLoc.strictPassageBelow (-c) f := min_eq_left hTK.le
    have hTlt : DLoc.strictPassageBelow (-c) f < (s : WithTop ℝ≥0) := by
      calc DLoc.strictPassageBelow (-c) f = min _ _ := hmin.symm
        _ = (Tcap c K f : WithTop ℝ≥0) := (coe_Tcap c K f).symm
        _ < (s : WithTop ℝ≥0) := by exact_mod_cast hs
    have hex : ∃ u : ℝ≥0, DLoc.eval u f < -c ∧ u < s := by
      have h' := hTlt
      rw [DLoc.strictPassageBelow] at h'
      simp only [iInf_lt_iff, WithTop.coe_lt_coe] at h'
      obtain ⟨u, hu, hult⟩ := h'
      exact ⟨u, hu, hult⟩
    obtain ⟨u, hu, hult_s⟩ := hex
    have hev : ∀ᶠ v in 𝓝[Set.Ioi u] u, DLoc.eval v f < -c :=
      (f.2.isRightContinuous u).eventually (isOpen_Iio.mem_nhds hu)
    have hset : {v : ℝ≥0 | DLoc.eval v f < -c} ∈ 𝓝[Set.Ioi u] u := hev
    rw [(nhdsGT_basis u).mem_iff] at hset
    obtain ⟨b, hub, hb⟩ := hset
    let eps : ℝ≥0 := min (s - u) (b - u)
    have hepspos : 0 < eps := by
      apply lt_min
      · exact tsub_pos_of_lt hult_s
      · exact tsub_pos_of_lt hub
    have htop : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    have hev_m : ∀ᶠ m : ℕ in atTop, ((K : ℝ) / (eps : ℝ)) < (2 : ℝ) ^ m :=
      htop.eventually (eventually_gt_atTop _)
    obtain ⟨M, hM⟩ := hev_m.exists
    refine ⟨M, fun m hm => ?_⟩
    let δ : ℝ≥0 := K / ((2 : ℝ≥0) ^ m)
    have hKpos : 0 < K := lt_of_le_of_lt bot_le hKs
    have hδpos : 0 < δ := by
      dsimp only [δ]
      exact div_pos hKpos (by positivity)
    have hδlt : δ < eps := by
      have h2mono : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
      have hm2 : ((K : ℝ) / (eps : ℝ)) < (2 : ℝ) ^ m := lt_of_lt_of_le hM h2mono
      rw [← NNReal.coe_lt_coe]
      dsimp only [δ]
      rw [NNReal.coe_div]
      push_cast
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
      rw [div_lt_iff₀ h2pos]
      have hepsR : (0 : ℝ) < (eps : ℝ) := hepspos
      have h := (div_lt_iff₀ hepsR).mp hm2
      nlinarith [h]
    have hδ_s : δ < s - u := lt_of_lt_of_le hδlt (min_le_left _ _)
    have hδ_b : δ < b - u := lt_of_lt_of_le hδlt (min_le_right _ _)
    obtain ⟨i, hi_lt, hile⟩ := exists_nat_mul_between hδpos u
    have hi_lt_s : (i : ℝ≥0) * δ < s := by
      calc (i : ℝ≥0) * δ ≤ u + δ := hile
        _ < u + (s - u) := add_lt_add_of_le_of_lt (le_refl u) hδ_s
        _ = s := add_tsub_cancel_of_le hult_s.le
    have hi_lt_b : (i : ℝ≥0) * δ < b := by
      calc (i : ℝ≥0) * δ ≤ u + δ := hile
        _ < u + (b - u) := add_lt_add_of_le_of_lt (le_refl u) hδ_b
        _ = b := add_tsub_cancel_of_le hub.le
    have hval : DLoc.eval ((i : ℝ≥0) * δ) f < -c := hb ⟨hi_lt, hi_lt_b⟩
    have hi_le : i ≤ 2 ^ m := by
      by_contra hgt
      push Not at hgt
      have hle_nat : (2 : ℕ) ^ m ≤ i := Nat.le_of_lt hgt
      have hpowpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ m := by positivity
      have hK_eq : K = ((2 : ℝ≥0) ^ m) * δ := by
        dsimp only [δ]; rw [mul_comm]; exact (div_mul_cancel₀ K (ne_of_gt hpowpos)).symm
      have hle : ((2 : ℝ≥0) ^ m) * δ ≤ (i : ℝ≥0) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle_nat) bot_le
      rw [← hK_eq] at hle
      exact not_lt_of_ge hle (lt_of_lt_of_le hi_lt_s hKs.le)
    have hh : ∃ j : ℕ, j ≤ 2 ^ m ∧ DLoc.eval ((j : ℝ≥0) * (K / ((2 : ℝ≥0) ^ m))) f < -c :=
      ⟨i, hi_le, hval⟩
    have hgrid : gridIdx c K m f = Nat.find hh := by
      dsimp only [gridIdx]; exact dite_eq_left hh
    have hmin : gridIdx c K m f ≤ i := by
      rw [hgrid]; exact Nat.find_min' hh ⟨hi_le, hval⟩
    have hle_t : gridTime c K m f ≤ (i : ℝ≥0) * δ := by
      dsimp only [gridTime]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmin) bot_le
    exact hle_t.trans hi_lt_s.le

private lemma gridTime_tendsto_Tcap (c : ℝ) (K : ℝ≥0) (f : DLoc) :
    Tendsto (fun m : ℕ => gridTime c K m f) atTop (𝓝 (Tcap c K f)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun m => lt_of_lt_of_le ha (Tcap_le_gridTime c K m f)
  · intro b hb
    obtain ⟨s, hTs, hsb⟩ := exists_between hb
    obtain ⟨M, hM⟩ := eventually_gridTime_le c K f hTs
    exact eventually_atTop.mpr ⟨M, fun m hm => (hM m hm).trans_lt hsb⟩

private lemma continuousWithinAt_Ici_of_Ioi {f : ℝ≥0 → ℝ} {a : ℝ≥0}
    (hf : Tendsto f (𝓝[Set.Ioi a] a) (𝓝 (f a))) :
    Tendsto f (𝓝[Set.Ici a] a) (𝓝 (f a)) := by
  intro s hs
  rw [Filter.mem_map]
  have hs' : f ⁻¹' s ∈ 𝓝[Set.Ioi a] a := Filter.mem_map.mp (hf hs)
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs' ⊢
  obtain ⟨u, hu, hsub⟩ := hs'
  refine ⟨u, hu, ?_⟩
  rintro x ⟨hxu, hxIci⟩
  by_cases hxa : x = a
  · rw [hxa]
    change f a ∈ s
    exact mem_of_mem_nhds hs
  · have hxle : a ≤ x := hxIci
    have hxlt : a < x := lt_of_le_of_ne hxle (fun h => hxa h.symm)
    exact hsub ⟨hxu, hxlt⟩

private lemma gridTime_mem_dyadicQ (c : ℝ) (K : ℝ≥0) (m : ℕ) (f : DLoc) :
    gridTime c K m f ∈ Set.range (fun p : ℕ × ℕ =>
      ((p.2 : ℝ≥0) * (K / ((2 : ℝ≥0) ^ p.1)))) := by
  refine ⟨(m, gridIdx c K m f), ?_⟩
  rfl

omit [IsProbabilityMeasure P] in
private lemma measurable_gridTime (hX : IsLevyProcess T X P) (c : ℝ) (K : ℝ≥0) (m : ℕ) :
    Measurable (fun ω => gridTime c K m (X ω)) := by
  apply measurable_of_Iic
  intro t
  have hset := gridTime_isStoppingTime hX c K m t
  have hset' : MeasurableSet {ω : Ω | gridTime c K m (X ω) ≤ t} := by
    have hEq : {ω : Ω | gridTime c K m (X ω) ≤ t} =
        {ω : Ω | (gridTime c K m (X ω) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
      ext ω; exact (WithTop.coe_le_coe (α := ℝ≥0)).symm
    rw [hEq]
    exact (rawPullbackFiltration X hX.measurable).le t _ hset
  exact hset'

omit [IsProbabilityMeasure P] in
private lemma measurable_Tcap (hX : IsLevyProcess T X P) (c : ℝ) (K : ℝ≥0) :
    Measurable (fun ω => Tcap c K (X ω)) := by
  have hlim : ∀ ω, Tendsto (fun m => gridTime c K m (X ω)) atTop (𝓝 (Tcap c K (X ω))) :=
    fun ω => gridTime_tendsto_Tcap c K (X ω)
  exact measurable_of_tendsto_metrizable
    (fun m => measurable_gridTime hX c K m) (tendsto_pi_nhds.mpr hlim)

omit [IsProbabilityMeasure P] in
private lemma measurable_timeInt_prod (hX : IsLevyProcess T X P) (l : ℝ) :
    Measurable (fun p : Ω × ℝ≥0 => timeInt X l p.2 p.1) := by
  let F : (Ω × ℝ≥0) × ℝ → ℝ := fun q =>
    if q.2 ∈ Set.Ioc (0 : ℝ) (q.1.2 : ℝ) then
      Real.exp (-l * DLoc.eval q.2.toNNReal (X q.1.1)) else 0
  have hF_meas : Measurable F := by
    have hbase : Measurable (fun q : (Ω × ℝ≥0) × ℝ =>
        Real.exp (-l * DLoc.eval q.2.toNNReal (X q.1.1))) := by
      have heval : Measurable (fun q : (Ω × ℝ≥0) × ℝ =>
          DLoc.eval q.2.toNNReal (X q.1.1)) :=
        DLoc.measurable_eval₂.comp
          (((hX.measurable.comp measurable_fst).comp measurable_fst).prodMk
            (measurable_real_toNNReal.comp measurable_snd))
      exact Real.continuous_exp.measurable.comp (measurable_const.mul heval)
    have hset : MeasurableSet {q : (Ω × ℝ≥0) × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) (q.1.2 : ℝ)} := by
      have h : {q : (Ω × ℝ≥0) × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) (q.1.2 : ℝ)} =
          {q | 0 < q.2} ∩ {q | q.2 ≤ (q.1.2 : ℝ)} := by
        ext q; simp [Set.mem_Ioc]
      rw [h]
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd
          (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)))
    have hfun : F = ({q : (Ω × ℝ≥0) × ℝ | q.2 ∈ Set.Ioc (0 : ℝ) (q.1.2 : ℝ)}).indicator
        (fun q : (Ω × ℝ≥0) × ℝ => Real.exp (-l * DLoc.eval q.2.toNNReal (X q.1.1))) := by
      funext q
      by_cases hq : q.2 ∈ Set.Ioc (0 : ℝ) (q.1.2 : ℝ) <;> simp [F, Set.indicator]
    rw [hfun]
    exact hbase.indicator hset
  have hss := hF_meas.stronglyMeasurable.integral_prod_right' (ν := volume)
  convert hss.measurable using 1
  funext p
  dsimp only [F]
  rw [timeInt]
  rw [show (fun s : ℝ => if s ∈ Set.Ioc (0 : ℝ) (p.2 : ℝ) then
      Real.exp (-l * DLoc.eval s.toNNReal (X p.1)) else 0) =
      (Set.Ioc (0 : ℝ) (p.2 : ℝ)).indicator
        (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X p.1))) by
    funext s
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) (p.2 : ℝ) <;> simp [Set.indicator, hs]]
  rw [integral_indicator measurableSet_Ioc]

omit [IsProbabilityMeasure P] in
private lemma measurable_timeInt_Tcap (hX : IsLevyProcess T X P) (l : ℝ) (c : ℝ) (K : ℝ≥0) :
    Measurable (fun ω => timeInt X l (Tcap c K (X ω)) ω) :=
  (measurable_timeInt_prod hX l).comp (measurable_id.prodMk (measurable_Tcap hX c K))

omit [IsProbabilityMeasure P] in
private lemma measurable_exp_Tcap (hX : IsLevyProcess T X P) (l : ℝ) (c : ℝ) (K : ℝ≥0) :
    Measurable (fun ω => Real.exp (-l * DLoc.eval (Tcap c K (X ω)) (X ω))) := by
  have heval : Measurable (fun ω => DLoc.eval (Tcap c K (X ω)) (X ω)) :=
    DLoc.measurable_eval₂.comp (hX.measurable.prodMk (measurable_Tcap hX c K))
  exact Real.continuous_exp.measurable.comp (measurable_const.mul heval)

omit [IsProbabilityMeasure P] in
private lemma measurable_compensated_Tcap (hX : IsLevyProcess T X P) (l : ℝ) (c : ℝ) (K : ℝ≥0) :
    Measurable (fun ω => compensatedExp T X l (Tcap c K (X ω)) ω) := by
  have h1 := measurable_exp_Tcap hX l c K
  have h2 := measurable_timeInt_Tcap hX l c K
  exact h1.sub (measurable_const.mul h2)

omit [IsProbabilityMeasure P] in
private lemma measurable_exp_gridTime (hX : IsLevyProcess T X P) (l : ℝ) (c : ℝ)
    (K : ℝ≥0) (m : ℕ) :
    Measurable (fun ω => Real.exp (-l * DLoc.eval (gridTime c K m (X ω)) (X ω)
      - ((gridTime c K m (X ω) : ℝ≥0) : ℝ) * T.psi l)) := by
  have hgt := measurable_gridTime hX c K m
  have heval : Measurable (fun ω => DLoc.eval (gridTime c K m (X ω)) (X ω)) :=
    DLoc.measurable_eval₂.comp (hX.measurable.prodMk hgt)
  have hco : Measurable (fun ω => ((gridTime c K m (X ω) : ℝ≥0) : ℝ)) :=
    measurable_coe_nnreal_real.comp hgt
  exact Real.continuous_exp.measurable.comp
    ((measurable_const.mul heval).sub (hco.mul measurable_const))

omit [IsProbabilityMeasure P] in
private lemma measurable_compensated_gridTime (hX : IsLevyProcess T X P) (l : ℝ) (c : ℝ)
    (K : ℝ≥0) (m : ℕ) :
    Measurable (fun ω => compensatedExp T X l (gridTime c K m (X ω)) ω) := by
  have hgt := measurable_gridTime hX c K m
  have heval : Measurable (fun ω => DLoc.eval (gridTime c K m (X ω)) (X ω)) :=
    DLoc.measurable_eval₂.comp (hX.measurable.prodMk hgt)
  have hZ : Measurable (fun ω => Real.exp (-l * DLoc.eval (gridTime c K m (X ω)) (X ω))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul heval)
  have hT : Measurable (fun ω => timeInt X l (gridTime c K m (X ω)) ω) :=
    (measurable_timeInt_prod hX l).comp (measurable_id.prodMk hgt)
  exact hZ.sub (measurable_const.mul hT)

private lemma integrable_NK_sq (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 ≤ l) (K : ℝ≥0) :
    Integrable (fun ω => (Real.exp (-l * DLoc.eval K (X ω) - (K : ℝ) * T.psi l)) ^ 2) P := by
  let Nfun : ℝ≥0 → Ω → ℝ := fun t ω =>
    Real.exp (-l * DLoc.eval t (X ω) - (t : ℝ) * T.psi l)
  have hbase := (laplace_eval hX K (by linarith : 0 ≤ 2 * l)).1
  have hconst := hbase.const_mul (Real.exp (-2 * (K : ℝ) * T.psi l))
  have heq : (fun ω => (Nfun K ω) ^ 2) = fun ω =>
      Real.exp (-2 * (K : ℝ) * T.psi l) * Real.exp (-(2 * l) * DLoc.eval K (X ω)) := by
    funext ω
    dsimp only [Nfun]
    rw [pow_two, ← Real.exp_add]
    have harg : -l * DLoc.eval K (X ω) - (K : ℝ) * T.psi l +
        (-l * DLoc.eval K (X ω) - (K : ℝ) * T.psi l) =
        -2 * (K : ℝ) * T.psi l + -(2 * l) * DLoc.eval K (X ω) := by ring
    rw [harg, Real.exp_add]
  rw [heq]
  exact hconst

private lemma exists_dominating (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 ≤ l)
    (hψ : 0 < T.psi l) (K : ℝ≥0) :
    ∃ g : Ω → ℝ, Integrable g P ∧
      (∀ᵐ ω ∂P, ∀ m c,
        |Real.exp (-l * DLoc.eval (gridTime c K m (X ω)) (X ω)
          - ((gridTime c K m (X ω) : ℝ≥0) : ℝ) * T.psi l)| ≤ g ω) ∧
      (∀ᵐ ω ∂P, ∀ m c, |compensatedExp T X l (gridTime c K m (X ω)) ω| ≤ g ω) := by
  let Nfun : ℝ≥0 → Ω → ℝ := fun t ω =>
    Real.exp (-l * DLoc.eval t (X ω) - (t : ℝ) * T.psi l)
  let Q : Set ℝ≥0 := Set.range (fun p : ℕ × ℕ =>
    ((p.2 : ℝ≥0) * (K / ((2 : ℝ≥0) ^ p.1))))
  let S : Ω → ℝ≥0∞ := fun ω =>
    ⨆ q : {q : Q // q.1 ≤ K}, ‖Nfun q.1.1 ω‖ₑ
  have hQc : Q.Countable := Set.countable_range _
  have : Countable Q := hQc.to_subtype
  have hNmeas : ∀ t : ℝ≥0, Measurable (fun ω => ‖Nfun t ω‖ₑ) := by
    intro t
    have h1 : Measurable[rawPullbackFiltration X hX.measurable t] (fun ω => Nfun t ω) :=
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_eval_pullback hX t)).sub measurable_const))
    exact (h1.mono ((rawPullbackFiltration X hX.measurable).le t) le_rfl).enorm
  have hS_meas : Measurable S := by
    exact Measurable.iSup fun q : {q : Q // q.1 ≤ K} => hNmeas q.1.1
  have hS_le_sup : ∀ ω, S ω ≤ ⨆ t ∈ Set.Icc (0 : ℝ≥0) K, ‖Nfun t ω‖ₑ := by
    intro ω
    refine iSup_le fun q => ?_
    exact le_iSup_of_le q.1.1 (le_iSup_of_le ⟨q.1.1.2, q.2⟩ le_rfl)
  have hNK2_int := integrable_NK_sq hX hl K
  have hNK2_lin : ∫⁻ ω, ‖Nfun K ω‖ₑ ^ 2 ∂P < ∞ := by
    have hnorm : ∀ ω, ‖Nfun K ω‖ₑ ^ 2 = ENNReal.ofReal ((Nfun K ω) ^ 2) := by
      intro ω
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [lintegral_congr hnorm]
    have h := ofReal_integral_eq_lintegral_ofReal hNK2_int
      (Eventually.of_forall fun ω => sq_nonneg _)
    rw [← h]
    exact ENNReal.ofReal_lt_top
  have hrc : ∀ ω (t : ℝ≥0), ContinuousWithinAt (fun s => Nfun s ω) (Set.Ici t) t := by
    intro ω t
    have hY : Tendsto (fun s : ℝ≥0 => DLoc.eval s (X ω)) (𝓝[Set.Ioi t] t)
        (𝓝 (DLoc.eval t (X ω))) := (X ω).2.isRightContinuous t
    have harg : Tendsto (fun s : ℝ≥0 => -l * DLoc.eval s (X ω) - (s : ℝ) * T.psi l)
        (𝓝[Set.Ioi t] t) (𝓝 (-l * DLoc.eval t (X ω) - (t : ℝ) * T.psi l)) :=
      (hY.const_mul (-l)).sub ((continuous_subtype_val.continuousAt.tendsto).mono_left nhdsWithin_le_nhds |>.mul
        tendsto_const_nhds)
    have hcont : Tendsto (fun s : ℝ≥0 => Nfun s ω) (𝓝[Set.Ioi t] t) (𝓝 (Nfun t ω)) :=
      (Real.continuous_exp.continuousAt.tendsto).comp harg
    exact continuousWithinAt_Ici_of_Ioi hcont
  have hS2_lin : ∫⁻ ω, (S ω) ^ 2 ∂P ≤ 4 * ∫⁻ ω, ‖Nfun K ω‖ₑ ^ 2 ∂P := by
    calc
      ∫⁻ ω, (S ω) ^ 2 ∂P ≤ ∫⁻ ω, (⨆ t ∈ Set.Icc (0 : ℝ≥0) K, ‖Nfun t ω‖ₑ) ^ 2 ∂P := by
        refine lintegral_mono fun ω => ?_
        exact pow_le_pow_left' (hS_le_sup ω) 2
      _ ≤ 4 * ∫⁻ ω, ‖Nfun K ω‖ₑ ^ 2 ∂P :=
        BGW.Probability.lintegral_sq_sup_Icc_le_four_mul_of_martingale (martingale_exp_tilted hX hl) hrc K
  have hS2 : ∫⁻ ω, (S ω) ^ 2 ∂P < ∞ :=
    lt_of_le_of_lt hS2_lin (ENNReal.mul_lt_top (by simp) hNK2_lin)
  have hS_lin : ∫⁻ ω, S ω ∂P < ∞ := by
    have hle : ∀ ω, S ω ≤ 1 + (S ω) ^ 2 := by
      intro ω
      by_cases h : S ω = ∞
      · simp [h]
      · have hfin : S ω ≠ ∞ := h
        have hreal : (S ω).toReal ≤ 1 + (S ω).toReal ^ 2 := by
          nlinarith [sq_nonneg ((S ω).toReal - 1 / 2), (show (0 : ℝ) ≤ (S ω).toReal from ENNReal.toReal_nonneg)]
        calc S ω = ENNReal.ofReal (S ω).toReal := (ENNReal.ofReal_toReal hfin).symm
          _ ≤ ENNReal.ofReal (1 + (S ω).toReal ^ 2) := ENNReal.ofReal_le_ofReal hreal
          _ = 1 + (S ω) ^ 2 := by
              have hsq : (S ω) ^ 2 = ENNReal.ofReal ((S ω).toReal ^ 2) := by
                conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
                rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
              rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, hsq,
                ← ENNReal.ofReal_add zero_le_one (by positivity)]
    have h1 := lintegral_mono (μ := P) hle
    have h2 : ∫⁻ ω, (1 + (S ω) ^ 2) ∂P = 1 + ∫⁻ ω, (S ω) ^ 2 ∂P := by
      rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
    rw [h2] at h1
    exact lt_of_le_of_lt h1 (ENNReal.add_lt_top.mpr ⟨by simp, hS2⟩)
  have hS_ae : ∀ᵐ ω ∂P, S ω < ∞ := ae_lt_top hS_meas (ne_of_lt hS_lin)
  have hS_int : Integrable (fun ω => (S ω).toReal) P := by
    refine ⟨(ENNReal.measurable_toReal.comp hS_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hnorm : ∀ ω, ‖(S ω).toReal‖ₑ = ENNReal.ofReal (S ω).toReal := fun ω =>
      Real.enorm_eq_ofReal ENNReal.toReal_nonneg
    rw [lintegral_congr hnorm]
    have hle : ∀ ω, ENNReal.ofReal (S ω).toReal ≤ S ω := by
      intro ω
      by_cases h : S ω = ∞
      · rw [h, ENNReal.toReal_top, ENNReal.ofReal_zero]; exact bot_le
      · rw [ENNReal.ofReal_toReal h]
    exact lt_of_le_of_lt (lintegral_mono hle) hS_lin
  let g : Ω → ℝ := fun ω =>
    Real.exp ((K : ℝ) * T.psi l) * (S ω).toReal + T.psi l * timeInt X l K ω
  have hg_int : Integrable g P :=
    (hS_int.const_mul _).add ((integrable_timeInt hX hl K).const_mul _)
  refine ⟨g, hg_int, ?_, ?_⟩
  · filter_upwards [hS_ae] with ω hSfin
    intro m c
    let t0 : ℝ≥0 := gridTime c K m (X ω)
    have ht0Q : t0 ∈ Q := gridTime_mem_dyadicQ c K m (X ω)
    have ht0K : t0 ≤ K := gridTime_le_K c K m (X ω)
    have hNle : ‖Nfun t0 ω‖ₑ ≤ S ω :=
      le_iSup (fun q : {q : Q // q.1 ≤ K} => ‖Nfun q.1.1 ω‖ₑ) ⟨⟨t0, ht0Q⟩, ht0K⟩
    have hNabs : |Nfun t0 ω| ≤ (S ω).toReal := by
      have h := ENNReal.toReal_mono hSfin.ne hNle
      rwa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h
    have h_exp_le : Real.exp ((t0 : ℝ) * T.psi l) ≤ Real.exp ((K : ℝ) * T.psi l) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast ht0K) hψ.le)
    have hNabs2 : |Nfun t0 ω| ≤ Real.exp ((K : ℝ) * T.psi l) * (S ω).toReal := by
      have hge1 : 1 ≤ Real.exp ((t0 : ℝ) * T.psi l) := by
        rw [Real.one_le_exp_iff]; exact mul_nonneg (NNReal.coe_nonneg _) hψ.le
      calc |Nfun t0 ω| ≤ Real.exp ((t0 : ℝ) * T.psi l) * |Nfun t0 ω| := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hge1 (abs_nonneg _)
        _ ≤ Real.exp ((K : ℝ) * T.psi l) * |Nfun t0 ω| :=
            mul_le_mul_of_nonneg_right h_exp_le (abs_nonneg _)
        _ ≤ Real.exp ((K : ℝ) * T.psi l) * (S ω).toReal :=
            mul_le_mul_of_nonneg_left hNabs (Real.exp_pos _).le
    have hg2 : 0 ≤ T.psi l * timeInt X l K ω :=
      mul_nonneg hψ.le (timeInt_nonneg ω l K)
    dsimp only [g]
    exact hNabs2.trans (le_add_of_nonneg_right hg2)
  · filter_upwards [hS_ae] with ω hSfin
    intro m c
    let t0 : ℝ≥0 := gridTime c K m (X ω)
    have ht0Q : t0 ∈ Q := gridTime_mem_dyadicQ c K m (X ω)
    have ht0K : t0 ≤ K := gridTime_le_K c K m (X ω)
    have hNle : ‖Nfun t0 ω‖ₑ ≤ S ω :=
      le_iSup (fun q : {q : Q // q.1 ≤ K} => ‖Nfun q.1.1 ω‖ₑ) ⟨⟨t0, ht0Q⟩, ht0K⟩
    have hNabs : |Nfun t0 ω| ≤ (S ω).toReal := by
      have h := ENNReal.toReal_mono hSfin.ne hNle
      rwa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h
    have h_exp_le : Real.exp ((t0 : ℝ) * T.psi l) ≤ Real.exp ((K : ℝ) * T.psi l) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast ht0K) hψ.le)
    have hZabs : |Real.exp (-l * DLoc.eval t0 (X ω))| ≤
        Real.exp ((K : ℝ) * T.psi l) * (S ω).toReal := by
      have hZeq : Real.exp (-l * DLoc.eval t0 (X ω)) =
          Real.exp ((t0 : ℝ) * T.psi l) * Nfun t0 ω := by
        dsimp only [Nfun]
        rw [mul_comm, ← Real.exp_add]
        congr 1; ring
      rw [hZeq, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul h_exp_le hNabs (abs_nonneg _) (Real.exp_pos _).le
    have hImono : timeInt X l t0 ω ≤ timeInt X l K ω := timeInt_mono ω l ht0K
    have hI_nonneg : 0 ≤ timeInt X l t0 ω := timeInt_nonneg ω l t0
    dsimp only [compensatedExp]
    calc
      |Real.exp (-l * DLoc.eval t0 (X ω)) - T.psi l * timeInt X l t0 ω|
          ≤ |Real.exp (-l * DLoc.eval t0 (X ω))| + |T.psi l * timeInt X l t0 ω| :=
            abs_sub _ _
      _ = |Real.exp (-l * DLoc.eval t0 (X ω))| + T.psi l * timeInt X l t0 ω := by
            rw [abs_of_nonneg (mul_nonneg hψ.le hI_nonneg)]
      _ ≤ Real.exp ((K : ℝ) * T.psi l) * (S ω).toReal + T.psi l * timeInt X l K ω :=
            add_le_add hZabs (mul_le_mul_of_nonneg_left hImono hψ.le)
      _ = g ω := rfl

private lemma integral_gridStop_eq_one (hX : IsLevyProcess T X P) (F : ℝ≥0 → Ω → ℝ)
    (hF : Martingale F (rawPullbackFiltration X hX.measurable) P)
    (hF0 : F 0 =ᵐ[P] fun _ => 1) (c : ℝ) (K : ℝ≥0) (m : ℕ) :
    ∫ ω, F (gridTime c K m (X ω)) ω ∂P = 1 := by
  let τ : Ω → WithTop ℝ≥0 := fun ω => (gridTime c K m (X ω) : WithTop ℝ≥0)
  have hτ : IsStoppingTime (rawPullbackFiltration X hX.measurable) τ :=
    gridTime_isStoppingTime hX c K m
  have hτ_le : ∀ ω, τ ω ≤ K := fun ω =>
    WithTop.coe_le_coe.mpr (gridTime_le_K c K m (X ω))
  have hrange : (Set.range τ).Countable := by
    let tval : Fin (2 ^ m + 1) → ℝ≥0 := fun i =>
      ((i : ℕ) : ℝ≥0) * (K / ((2 : ℝ≥0) ^ m))
    have hsub : Set.range τ ⊆ Set.range (fun i : Fin (2 ^ m + 1) => (tval i : WithTop ℝ≥0)) := by
      rintro _ ⟨ω, rfl⟩
      exact ⟨⟨gridIdx c K m (X ω), Nat.lt_succ_of_le (gridIdx_le c K m (X ω))⟩, rfl⟩
    exact (Set.countable_range _).mono hsub
  have hOS := hF.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτ hτ_le hrange
  have hstopped : stoppedValue F τ = fun ω => F (gridTime c K m (X ω)) ω := by
    funext ω
    simp only [stoppedValue, τ]
    rw [untopA_coe_nnreal]
  have hint_cond : ∫ ω, stoppedValue F τ ω ∂P = ∫ ω, F K ω ∂P := by
    rw [integral_congr_ae hOS, integral_condExp hτ.measurableSpace_le]
  have hFK : ∫ ω, F K ω ∂P = 1 := by
    calc
      ∫ ω, F K ω ∂P = ∫ ω, P[F K | rawPullbackFiltration X hX.measurable 0] ω ∂P :=
        (integral_condExp ((rawPullbackFiltration X hX.measurable).le 0)).symm
      _ = ∫ ω, F 0 ω ∂P := integral_congr_ae (hF.condExp_ae_eq (bot_le : (0 : ℝ≥0) ≤ K))
      _ = 1 := by rw [integral_congr_ae hF0]; simp
  rw [← hstopped]
  exact hint_cond.trans hFK

omit [IsProbabilityMeasure P] in
private lemma integral_Tcap_eq_one (_hX : IsLevyProcess T X P) (c : ℝ) (K : ℝ≥0)
    (F : ℝ≥0 → Ω → ℝ)
    (hmeas : ∀ m, AEStronglyMeasurable (fun ω => F (gridTime c K m (X ω)) ω) P)
    (hstop : ∀ m, ∫ ω, F (gridTime c K m (X ω)) ω ∂P = 1)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun m => F (gridTime c K m (X ω)) ω) atTop
      (𝓝 (F (Tcap c K (X ω)) ω)))
    {g : Ω → ℝ} (hg : Integrable g P)
    (hdom : ∀ᵐ ω ∂P, ∀ m, |F (gridTime c K m (X ω)) ω| ≤ g ω) :
    ∫ ω, F (Tcap c K (X ω)) ω ∂P = 1 := by
  have hdom' : ∀ m, ∀ᵐ ω ∂P, |F (gridTime c K m (X ω)) ω| ≤ g ω :=
    fun m => hdom.mono fun ω hω => hω m
  have hlim := tendsto_integral_of_dominated_convergence g hmeas hg hdom' hconv
  have hconst : Tendsto (fun m => ∫ ω, F (gridTime c K m (X ω)) ω ∂P) atTop (𝓝 1) := by
    simp_rw [hstop]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hconst

private lemma optional_stopping_tilted (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 < l)
    (hψ : 0 < T.psi l) (c : ℝ) (K : ℝ≥0) :
    ∫ ω, Real.exp (-l * DLoc.eval (Tcap c K (X ω)) (X ω)
      - ((Tcap c K (X ω) : ℝ≥0) : ℝ) * T.psi l) ∂P = 1 := by
  let Nfun : ℝ≥0 → Ω → ℝ := fun t ω =>
    Real.exp (-l * DLoc.eval t (X ω) - (t : ℝ) * T.psi l)
  have hN : Martingale Nfun (rawPullbackFiltration X hX.measurable) P :=
    martingale_exp_tilted hX hl.le
  have hN0 : Nfun 0 =ᵐ[P] fun _ => 1 := by
    filter_upwards [hX.start] with ω hω
    dsimp only [Nfun]
    rw [hω]
    simp
  obtain ⟨g, hg_int, hdomN, -⟩ := exists_dominating hX hl.le hψ K
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun m => Nfun (gridTime c K m (X ω)) ω) atTop
      (𝓝 (Nfun (Tcap c K (X ω)) ω)) := by
    refine Eventually.of_forall fun ω => ?_
    have hlim := gridTime_tendsto_Tcap c K (X ω)
    have hge : ∀ᶠ m : ℕ in atTop, Tcap c K (X ω) ≤ gridTime c K m (X ω) :=
      Eventually.of_forall fun m => Tcap_le_gridTime c K m (X ω)
    have hwithin : Tendsto (fun m => gridTime c K m (X ω)) atTop
        (𝓝[Set.Ici (Tcap c K (X ω))] (Tcap c K (X ω))) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, hge⟩
    have hY : Tendsto (fun m => DLoc.eval (gridTime c K m (X ω)) (X ω)) atTop
        (𝓝 (DLoc.eval (Tcap c K (X ω)) (X ω))) := by
      have hrcIci := continuousWithinAt_Ici_of_Ioi
        (f := fun s : ℝ≥0 => DLoc.eval s (X ω))
        (a := Tcap c K (X ω)) ((X ω).2.isRightContinuous (Tcap c K (X ω)))
      exact hrcIci.comp hwithin
    have harg : Tendsto (fun m => -l * DLoc.eval (gridTime c K m (X ω)) (X ω)
        - (((gridTime c K m (X ω) : ℝ≥0) : ℝ)) * T.psi l) atTop
        (𝓝 (-l * DLoc.eval (Tcap c K (X ω)) (X ω)
          - (((Tcap c K (X ω) : ℝ≥0) : ℝ)) * T.psi l)) := by
      have hco : Tendsto (fun m => ((gridTime c K m (X ω) : ℝ≥0) : ℝ)) atTop
          (𝓝 ((Tcap c K (X ω) : ℝ≥0) : ℝ)) :=
        NNReal.tendsto_coe.mpr hlim
      exact (hY.const_mul (-l)).sub (hco.mul tendsto_const_nhds)
    exact (Real.continuous_exp.continuousAt.tendsto).comp harg
  have hmeas : ∀ m, AEStronglyMeasurable (fun ω =>
      Nfun (gridTime c K m (X ω)) ω) P := by
    intro m
    exact (measurable_exp_gridTime hX l c K m).aestronglyMeasurable
  have hdom : ∀ᵐ ω ∂P, ∀ m, |Nfun (gridTime c K m (X ω)) ω| ≤ g ω := by
    filter_upwards [hdomN] with ω hω m
    exact hω m c
  have hstop : ∀ m, ∫ ω, Nfun (gridTime c K m (X ω)) ω ∂P = 1 :=
    fun m => integral_gridStop_eq_one hX Nfun hN hN0 c K m
  simpa only [Nfun] using integral_Tcap_eq_one hX c K Nfun hmeas hstop hconv hg_int hdom

private lemma optional_stopping_compensated (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 < l)
    (hψ : 0 < T.psi l) (c : ℝ) (K : ℝ≥0) :
    ∫ ω, compensatedExp T X l (Tcap c K (X ω)) ω ∂P = 1 := by
  let F : ℝ≥0 → Ω → ℝ := fun t ω => compensatedExp T X l t ω
  have hF : Martingale F (rawPullbackFiltration X hX.measurable) P :=
    martingale_exp_compensated hX hl.le hψ
  have hF0 : F 0 =ᵐ[P] fun _ => 1 := by
    filter_upwards [hX.start] with ω hω
    dsimp only [F, compensatedExp, timeInt]
    rw [hω]
    simp
  obtain ⟨g, hg_int, -, hdomM⟩ := exists_dominating hX hl.le hψ K
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun m => F (gridTime c K m (X ω)) ω) atTop
      (𝓝 (F (Tcap c K (X ω)) ω)) := by
    refine Eventually.of_forall fun ω => ?_
    have hlim := gridTime_tendsto_Tcap c K (X ω)
    have hge : ∀ᶠ m : ℕ in atTop, Tcap c K (X ω) ≤ gridTime c K m (X ω) :=
      Eventually.of_forall fun m => Tcap_le_gridTime c K m (X ω)
    have hwithin : Tendsto (fun m => gridTime c K m (X ω)) atTop
        (𝓝[Set.Ici (Tcap c K (X ω))] (Tcap c K (X ω))) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, hge⟩
    have hY : Tendsto (fun m => DLoc.eval (gridTime c K m (X ω)) (X ω)) atTop
        (𝓝 (DLoc.eval (Tcap c K (X ω)) (X ω))) := by
      have hrcIci := continuousWithinAt_Ici_of_Ioi
        (f := fun s : ℝ≥0 => DLoc.eval s (X ω))
        (a := Tcap c K (X ω)) ((X ω).2.isRightContinuous (Tcap c K (X ω)))
      exact hrcIci.comp hwithin
    have hZ : Tendsto (fun m => Real.exp (-l * DLoc.eval (gridTime c K m (X ω)) (X ω))) atTop
        (𝓝 (Real.exp (-l * DLoc.eval (Tcap c K (X ω)) (X ω)))) :=
      (Real.continuous_exp.continuousAt.tendsto).comp (hY.const_mul (-l))
    have hT : Tendsto (fun m => timeInt X l (gridTime c K m (X ω)) ω) atTop
        (𝓝 (timeInt X l (Tcap c K (X ω)) ω)) := by
      obtain ⟨C, hC0, hC⟩ := exists_timeIntPath_lipschitz (X ω) l K
      have hTcap_le : ∀ m, Tcap c K (X ω) ≤ gridTime c K m (X ω) :=
        fun m => Tcap_le_gridTime c K m (X ω)
      have hTcapK : Tcap c K (X ω) ≤ K := Tcap_le_K c K (X ω)
      have hgtK : ∀ m, gridTime c K m (X ω) ≤ K :=
        fun m => gridTime_le_K c K m (X ω)
      have hdiff : ∀ m, |timeInt X l (gridTime c K m (X ω)) ω -
          timeInt X l (Tcap c K (X ω)) ω| ≤
          C * (((gridTime c K m (X ω) : ℝ≥0) : ℝ) - ((Tcap c K (X ω) : ℝ≥0) : ℝ)) := by
        intro m
        rw [timeInt_eq_path ω l, timeInt_eq_path ω l]
        have hle := hC (Tcap c K (X ω)) (gridTime c K m (X ω)) hTcapK (hgtK m) (hTcap_le m)
        have hsubR : ((gridTime c K m (X ω) - Tcap c K (X ω) : ℝ≥0) : ℝ) =
            ((gridTime c K m (X ω) : ℝ≥0) : ℝ) - ((Tcap c K (X ω) : ℝ≥0) : ℝ) :=
          NNReal.coe_sub (hTcap_le m)
        rwa [hsubR] at hle
      have hlimR : Tendsto (fun m : ℕ => ((gridTime c K m (X ω) : ℝ≥0) : ℝ)) atTop
          (𝓝 (((Tcap c K (X ω) : ℝ≥0) : ℝ))) := NNReal.tendsto_coe.mpr hlim
      have hconstR : Tendsto (fun _ : ℕ => ((Tcap c K (X ω) : ℝ≥0) : ℝ)) atTop
          (𝓝 (((Tcap c K (X ω) : ℝ≥0) : ℝ))) := tendsto_const_nhds
      have hdist : Tendsto (fun m : ℕ =>
          ((gridTime c K m (X ω) : ℝ≥0) : ℝ) - ((Tcap c K (X ω) : ℝ≥0) : ℝ))
          atTop (𝓝 0) := by simpa using hlimR.sub hconstR
      have hzero : Tendsto (fun m : ℕ => |timeInt X l (gridTime c K m (X ω)) ω -
          timeInt X l (Tcap c K (X ω)) ω|) atTop (𝓝 0) :=
        squeeze_zero (fun m => abs_nonneg _) hdiff
          (by simpa using (tendsto_const_nhds.mul hdist))
      have hsubzero : Tendsto (fun m : ℕ => timeInt X l (gridTime c K m (X ω)) ω -
          timeInt X l (Tcap c K (X ω)) ω) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hzero)
      have hsum := (tendsto_const_nhds : Tendsto
        (fun _ : ℕ => timeInt X l (Tcap c K (X ω)) ω) atTop
        (𝓝 (timeInt X l (Tcap c K (X ω)) ω))).add hsubzero
      simpa using hsum
    exact hZ.sub (tendsto_const_nhds.mul hT)
  have hmeas : ∀ m, AEStronglyMeasurable (fun ω => F (gridTime c K m (X ω)) ω) P := by
    intro m
    exact (measurable_compensated_gridTime hX l c K m).aestronglyMeasurable
  have hdom : ∀ᵐ ω ∂P, ∀ m, |F (gridTime c K m (X ω)) ω| ≤ g ω := by
    filter_upwards [hdomM] with ω hω m
    exact hω m c
  have hstop : ∀ m, ∫ ω, F (gridTime c K m (X ω)) ω ∂P = 1 :=
    fun m => integral_gridStop_eq_one hX F hF hF0 c K m
  simpa only [F] using integral_Tcap_eq_one hX c K F hmeas hstop hconv hg_int hdom

private lemma strictPassageBelow_lt_iff (a : ℝ) (f : DLoc) (t : ℝ≥0) :
    DLoc.strictPassageBelow a f < (t : WithTop ℝ≥0) ↔
      ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) < t ∧ f.1 (Real.toNNReal (q : ℝ)) < a := by
  have hreflect : DLoc.strictPassageBelow a f =
      DLoc.strictPassageAbove (-a)
        (⟨fun u => -f.1 u, f.2.continuous_comp continuous_neg⟩ : DLoc) := by
    simpa only [neg_neg] using DLoc.strictPassageBelow_neg (-a) f
  have hrat := DLoc.strictPassageAbove_lt_iff (-a)
    (⟨fun u => -f.1 u, f.2.continuous_comp continuous_neg⟩ : DLoc) t
  rw [hreflect, hrat]
  constructor
  · rintro ⟨q, hq0, hqt, hval⟩
    exact ⟨q, hq0, hqt, by simpa using neg_lt_neg_iff.mp hval⟩
  · rintro ⟨q, hq0, hqt, hval⟩
    exact ⟨q, hq0, hqt, by simpa using neg_lt_neg_iff.mpr hval⟩

private lemma measurable_set_strictPassageBelow_lt_coe (a : ℝ) (s : ℝ≥0) :
    MeasurableSet {f : DLoc | DLoc.strictPassageBelow a f < (s : WithTop ℝ≥0)} := by
  have hset : {f : DLoc | DLoc.strictPassageBelow a f < (s : WithTop ℝ≥0)} =
      ⋃ q : {q : ℚ // 0 ≤ q ∧ (q : ℝ) < (s : ℝ)},
        {f : DLoc | DLoc.eval (Real.toNNReal (q.1 : ℝ)) f < a} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [strictPassageBelow_lt_iff]
    constructor
    · rintro ⟨q, hq0, hqt, hval⟩
      exact ⟨⟨q, hq0, hqt⟩, hval⟩
    · rintro ⟨⟨q, hq0, hqt⟩, hval⟩
      exact ⟨q, hq0, hqt, hval⟩
  rw [hset]
  exact MeasurableSet.iUnion fun q =>
    measurableSet_lt (DLoc.measurable_eval (Real.toNNReal (q.1 : ℝ))) measurable_const

private lemma measurable_strictPassageBelow (a : ℝ) :
    Measurable (fun f : DLoc => DLoc.strictPassageBelow a f) := by
  apply measurable_of_Iio
  intro t
  induction t using WithTop.recTopCoe with
  | top =>
      change MeasurableSet {f : DLoc | DLoc.strictPassageBelow a f < (⊤ : WithTop ℝ≥0)}
      have hset : {f : DLoc | DLoc.strictPassageBelow a f < (⊤ : WithTop ℝ≥0)} =
          ⋃ n : ℕ, {f : DLoc | DLoc.strictPassageBelow a f < (n : WithTop ℝ≥0)} := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · intro h
          obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt h)
          obtain ⟨n, hn⟩ := exists_nat_gt (r : ℝ)
          refine ⟨n, ?_⟩
          rw [← hr]
          exact_mod_cast hn
        · rintro ⟨n, hn⟩
          exact hn.trans_le le_top
      rw [hset]
      exact MeasurableSet.iUnion fun n => measurable_set_strictPassageBelow_lt_coe a n
  | coe s =>
      exact measurable_set_strictPassageBelow_lt_coe a s

private lemma eval_eq_neg_Tcap_of_le (f : DLoc) {c : ℝ} {K : ℝ≥0}
    (hnj : ∀ t : ℝ≥0, Function.leftLim (fun s => DLoc.eval s f) t ≤ DLoc.eval t f)
    (h0 : DLoc.eval 0 f = 0) (hc : 0 ≤ c)
    (hTK : DLoc.strictPassageBelow (-c) f ≤ (K : WithTop ℝ≥0)) :
    DLoc.eval (Tcap c K f) f = -c := by
  have hTne : DLoc.strictPassageBelow (-c) f ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hTK
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hTne
  have hT : DLoc.strictPassageBelow (-c) f = (r : WithTop ℝ≥0) := hr.symm
  have hmin : min (DLoc.strictPassageBelow (-c) f) (K : WithTop ℝ≥0) = (r : WithTop ℝ≥0) := by
    rw [hT]
    exact min_eq_left (by simpa only [hT] using hTK)
  have hTcap : Tcap c K f = r := by
    dsimp only [Tcap]
    rw [hmin]
    exact untopA_coe_nnreal r
  rw [hTcap]
  exact eval_eq_of_strictPassageBelow_eq_of_zero f hnj h0 hc hT

private lemma eval_ge_neg_Tcap (f : DLoc) {c : ℝ} {K : ℝ≥0}
    (hnj : ∀ t : ℝ≥0, Function.leftLim (fun s => DLoc.eval s f) t ≤ DLoc.eval t f)
    (h0 : DLoc.eval 0 f = 0) (hc : 0 ≤ c) :
    -c ≤ DLoc.eval (Tcap c K f) f := by
  by_cases hTK : DLoc.strictPassageBelow (-c) f ≤ (K : WithTop ℝ≥0)
  · rw [eval_eq_neg_Tcap_of_le f hnj h0 hc hTK]
  · have hKT : (K : WithTop ℝ≥0) < DLoc.strictPassageBelow (-c) f := not_le.mp hTK
    have hmin : min (DLoc.strictPassageBelow (-c) f) (K : WithTop ℝ≥0) = (K : WithTop ℝ≥0) :=
      min_eq_right hKT.le
    have hTcap : Tcap c K f = K := by
      dsimp only [Tcap]; rw [hmin]; exact untopA_coe_nnreal K
    rw [hTcap]
    exact BGW.StableTrees.le_eval_of_lt_strictPassageBelow hKT

private lemma le_strictPassageBelow_of_runInf_ge (f : DLoc) {c : ℝ} {s : ℝ≥0}
    (h : -c ≤ runInf f s) : (s : WithTop ℝ≥0) ≤ DLoc.strictPassageBelow (-c) f := by
  apply le_iInf
  intro t
  apply le_iInf
  intro ht
  change DLoc.eval t f < -c at ht
  by_contra hlt
  have hts : t < s := WithTop.coe_lt_coe.mp (not_le.mp hlt)
  have hle := runInf_le_eval f hts.le
  linarith

private lemma Tcap_mono (f : DLoc) {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) (K : ℝ≥0) :
    Tcap c₁ K f ≤ Tcap c₂ K f := by
  rw [← WithTop.coe_le_coe, coe_Tcap, coe_Tcap]
  exact min_le_min (strictPassageBelow_neg_mono f h) le_rfl

private lemma integrable_Z_Tcap (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {l : ℝ} (hl : 0 < l) {c : ℝ} (hc : 0 ≤ c) (K : ℝ≥0) :
    Integrable (fun ω => Real.exp (-l * DLoc.eval (Tcap c K (X ω)) (X ω))) P := by
  have hmeas := measurable_exp_Tcap hX l c K
  have hbound : ∀ᵐ ω ∂P,
      ‖Real.exp (-l * DLoc.eval (Tcap c K (X ω)) (X ω))‖ ≤ ‖Real.exp (l * c)‖ := by
    filter_upwards [hX.start, ae_leftLim_le hT hX] with ω h0 hnj
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hge := eval_ge_neg_Tcap (X ω) hnj h0 hc (K := K)
    nlinarith [hl, hge]
  exact (integrable_const _).mono hmeas.aestronglyMeasurable hbound

private lemma integrable_timeInt_Tcap (hX : IsLevyProcess T X P) {l : ℝ} (hl : 0 ≤ l)
    (c : ℝ) (K : ℝ≥0) :
    Integrable (fun ω => timeInt X l (Tcap c K (X ω)) ω) P := by
  have hmeas := measurable_timeInt_Tcap hX l c K
  have hKint := integrable_timeInt hX hl K
  refine hKint.mono hmeas.aestronglyMeasurable ?_
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (timeInt_nonneg ω l _),
    Real.norm_eq_abs, abs_of_nonneg (timeInt_nonneg ω l K)]
  exact timeInt_mono ω l (Tcap_le_K c K (X ω))

private lemma integral_timeInt_Tcap_diff (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {l : ℝ} (hl : 0 < l) (hψ : 0 < T.psi l) (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (K : ℝ≥0) :
    ∫ ω, timeInt X l (Tcap c₂ K (X ω)) ω ∂P -
        ∫ ω, timeInt X l (Tcap c₁ K (X ω)) ω ∂P =
      (∫ ω, Real.exp (-l * DLoc.eval (Tcap c₂ K (X ω)) (X ω)) ∂P -
        ∫ ω, Real.exp (-l * DLoc.eval (Tcap c₁ K (X ω)) (X ω)) ∂P) / T.psi l := by
  let Z : ℝ → Ω → ℝ := fun c ω => Real.exp (-l * DLoc.eval (Tcap c K (X ω)) (X ω))
  let I : ℝ → Ω → ℝ := fun c ω => timeInt X l (Tcap c K (X ω)) ω
  have hZ1 := integrable_Z_Tcap hT hX hl hc₁ K
  have hZ2 := integrable_Z_Tcap hT hX hl hc₂ K
  have hI1 := integrable_timeInt_Tcap hX hl.le c₁ K
  have hI2 := integrable_timeInt_Tcap hX hl.le c₂ K
  have hcomp1 : ∫ ω, (Z c₁ ω - T.psi l * I c₁ ω) ∂P = 1 := by
    simpa only [compensatedExp, Z, I] using optional_stopping_compensated hX hl hψ c₁ K
  have hcomp2 : ∫ ω, (Z c₂ ω - T.psi l * I c₂ ω) ∂P = 1 := by
    simpa only [compensatedExp, Z, I] using optional_stopping_compensated hX hl hψ c₂ K
  have hsplit1 := integral_sub (μ := P) hZ1 (hI1.const_mul (T.psi l))
  have hsplit2 := integral_sub (μ := P) hZ2 (hI2.const_mul (T.psi l))
  have hconst1 := integral_const_mul (μ := P) (T.psi l) (I c₁)
  have hconst2 := integral_const_mul (μ := P) (T.psi l) (I c₂)
  have hrel : ∫ ω, Z c₂ ω ∂P - ∫ ω, Z c₁ ω ∂P =
      T.psi l * (∫ ω, I c₂ ω ∂P - ∫ ω, I c₁ ω ∂P) := by
    linarith [hcomp1, hcomp2, hsplit1, hsplit2, hconst1, hconst2]
  dsimp only [Z, I] at hrel ⊢
  rw [eq_div_iff hψ.ne']
  linarith [hrel]

private lemma measure_strictPassageBelow_le_ge (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {l x : ℝ} (hl : 0 < l) (hψ : 0 < T.psi l) (hx : 0 < x) (v : ℝ≥0) :
    ENNReal.ofReal (Real.exp (-l * x) - Real.exp (-T.psi l * v)) ≤
      P {ω | DLoc.strictPassageBelow (-x) (X ω) ≤ (v : WithTop ℝ≥0)} := by
  let NfunTcap : Ω → ℝ := fun ω =>
    Real.exp (-l * DLoc.eval (Tcap x v (X ω)) (X ω)
      - ((Tcap x v (X ω) : ℝ≥0) : ℝ) * T.psi l)
  have hTx_meas : Measurable (fun ω => DLoc.strictPassageBelow (-x) (X ω)) :=
    (measurable_strictPassageBelow (-x)).comp hX.measurable
  have hE_meas : MeasurableSet {ω : Ω | DLoc.strictPassageBelow (-x) (X ω) ≤ (v : WithTop ℝ≥0)} :=
    hTx_meas (isClosed_Iic.measurableSet)
  have hgood : ∀ᵐ ω ∂P,
      DLoc.eval 0 (X ω) = 0 ∧
        ∀ t : ℝ≥0, Function.leftLim (fun s => DLoc.eval s (X ω)) t ≤ DLoc.eval t (X ω) :=
    hX.start.and (ae_leftLim_le hT hX)
  have hN_meas : Measurable NfunTcap := by
    have hZ := measurable_exp_Tcap hX l x v
    have hTmeas : Measurable (fun ω => ((Tcap x v (X ω) : ℝ≥0) : ℝ)) :=
      measurable_coe_nnreal_real.comp (measurable_Tcap hX x v)
    have hfac : Measurable (fun ω => Real.exp (-(((Tcap x v (X ω) : ℝ≥0) : ℝ) * T.psi l))) :=
      Real.continuous_exp.measurable.comp ((hTmeas.mul measurable_const).neg)
    have hEq : NfunTcap = fun ω => Real.exp (-l * DLoc.eval (Tcap x v (X ω)) (X ω)) *
        Real.exp (-(((Tcap x v (X ω) : ℝ≥0) : ℝ) * T.psi l)) := by
      funext ω
      dsimp only [NfunTcap]
      rw [← Real.exp_add]
      congr 1
    rw [hEq]
    exact hZ.mul hfac
  have hbound_E : ∀ᵐ ω ∂P, ω ∈ {ω : Ω | DLoc.strictPassageBelow (-x) (X ω) ≤ (v : WithTop ℝ≥0)} →
      NfunTcap ω ≤ Real.exp (l * x) := by
    filter_upwards [hgood] with ω hgood
    intro hE
    have hTK : DLoc.strictPassageBelow (-x) (X ω) ≤ (v : WithTop ℝ≥0) := hE
    have hval := eval_eq_neg_Tcap_of_le (X ω) hgood.2 hgood.1 hx.le hTK
    dsimp only [NfunTcap]
    rw [hval]
    apply Real.exp_le_exp.mpr
    have hTnonneg : (0 : ℝ) ≤ ((Tcap x v (X ω) : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    nlinarith [hψ]
  have hbound_Ec : ∀ᵐ ω ∂P, ω ∉ {ω : Ω | DLoc.strictPassageBelow (-x) (X ω) ≤ (v : WithTop ℝ≥0)} →
      NfunTcap ω ≤ Real.exp (l * x - T.psi l * v) := by
    filter_upwards [hgood] with ω hgood
    intro hE
    have hlt : (v : WithTop ℝ≥0) < DLoc.strictPassageBelow (-x) (X ω) := not_le.mp hE
    have hmin : min (DLoc.strictPassageBelow (-x) (X ω)) (v : WithTop ℝ≥0) = (v : WithTop ℝ≥0) :=
      min_eq_right hlt.le
    have hTcap : Tcap x v (X ω) = v := by
      dsimp only [Tcap]; rw [hmin]; exact untopA_coe_nnreal v
    have hge : -x ≤ DLoc.eval v (X ω) := BGW.StableTrees.le_eval_of_lt_strictPassageBelow hlt
    dsimp only [NfunTcap]
    rw [hTcap]
    apply Real.exp_le_exp.mpr
    nlinarith [hl, hge]
  have hN_bound : ∀ᵐ ω ∂P, ‖NfunTcap ω‖ ≤ ‖Real.exp (l * x)‖ := by
    filter_upwards [hgood, hbound_E, hbound_Ec] with ω hgood hE hEc
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    by_cases hmem : ω ∈ {ω : Ω | DLoc.strictPassageBelow (-x) (X ω) ≤ (v : WithTop ℝ≥0)}
    · exact hE hmem
    · have h1 := hEc hmem
      have hexp_le : Real.exp (l * x - T.psi l * v) ≤ Real.exp (l * x) := by
        apply Real.exp_le_exp.mpr
        have : 0 ≤ T.psi l * (v : ℝ) := mul_nonneg hψ.le v.2
        linarith
      exact h1.trans hexp_le
  have hN_int : Integrable NfunTcap P :=
    (integrable_const _).mono hN_meas.aestronglyMeasurable hN_bound
  have hOS : ∫ ω, NfunTcap ω ∂P = 1 := by
    simpa only [NfunTcap] using optional_stopping_tilted hX hl hψ x v
  let E : Set Ω := {ω : Ω | DLoc.strictPassageBelow (-x) (X ω) ≤ (v : WithTop ℝ≥0)}
  have hEcomp : ∀ᵐ ω ∂P, ω ∈ Eᶜ → NfunTcap ω ≤ Real.exp (l * x - T.psi l * v) := by
    filter_upwards [hbound_Ec] with ω hω
    exact hω
  have hsplit := integral_add_compl hE_meas hN_int
  have hle1 : ∫ ω in E, NfunTcap ω ∂P ≤ Real.exp (l * x) * P.real E := by
    have hmono := setIntegral_mono_on_ae (μ := P)
      (f := NfunTcap) (g := fun _ => Real.exp (l * x))
      (hf := hN_int.integrableOn) (hg := (integrable_const _).integrableOn)
      hE_meas hbound_E
    calc ∫ ω in E, NfunTcap ω ∂P ≤ ∫ _ in E, Real.exp (l * x) ∂P := hmono
      _ = Real.exp (l * x) * P.real E := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hle2 : ∫ ω in Eᶜ, NfunTcap ω ∂P ≤ Real.exp (l * x - T.psi l * v) := by
    have hmono := setIntegral_mono_on_ae (μ := P)
      (f := NfunTcap) (g := fun _ => Real.exp (l * x - T.psi l * v))
      (hf := hN_int.integrableOn) (hg := (integrable_const _).integrableOn)
      hE_meas.compl hEcomp
    have hconst_le : ∫ _ in Eᶜ, Real.exp (l * x - T.psi l * v) ∂P ≤
        Real.exp (l * x - T.psi l * v) := by
      have hnonneg : 0 ≤ Real.exp (l * x - T.psi l * v) := (Real.exp_pos _).le
      calc ∫ _ in Eᶜ, Real.exp (l * x - T.psi l * v) ∂P
          ≤ ∫ _ : Ω, Real.exp (l * x - T.psi l * v) ∂P :=
            setIntegral_le_integral (integrable_const _) (Eventually.of_forall fun _ => hnonneg)
        _ = Real.exp (l * x - T.psi l * v) := by simp
    exact hmono.trans hconst_le
  have hreal_ineq : 1 ≤ Real.exp (l * x) * P.real E + Real.exp (l * x - T.psi l * v) := by
    have hsum := hsplit.trans hOS
    linarith [hle1, hle2]
  have hprob_ge : Real.exp (-l * x) - Real.exp (-T.psi l * v) ≤ P.real E := by
    have hineq : 1 - Real.exp (l * x - T.psi l * v) ≤ Real.exp (l * x) * P.real E := by
      linarith [hreal_ineq]
    have hmul := mul_le_mul_of_nonneg_left hineq (Real.exp_pos (-l * x)).le
    have hL : Real.exp (-l * x) * (1 - Real.exp (l * x - T.psi l * v)) =
        Real.exp (-l * x) - Real.exp (-T.psi l * v) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      have harg : -l * x + (l * x - T.psi l * v) = -T.psi l * v := by ring
      rw [harg]
    have hR : Real.exp (-l * x) * (Real.exp (l * x) * P.real E) = P.real E := by
      rw [← mul_assoc, ← Real.exp_add]
      simp
    calc
      Real.exp (-l * x) - Real.exp (-T.psi l * v)
          = Real.exp (-l * x) * (1 - Real.exp (l * x - T.psi l * v)) := hL.symm
      _ ≤ Real.exp (-l * x) * (Real.exp (l * x) * P.real E) := hmul
      _ = P.real E := hR
  rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
  exact ENNReal.ofReal_le_ofReal hprob_ge
/-- The process stays above `-x` on `[0, v]` with small probability. -/
theorem measure_forall_ge_le (hT : T.Admissible) (hX : IsLevyProcess T X P) {l x : ℝ}
    (hl : 0 < l) (hψ : 0 < T.psi l) (hx : 0 < x) (v : ℝ≥0) :
    P {ω | ∀ s ≤ v, -x ≤ DLoc.eval s (X ω)} ≤
      ENNReal.ofReal (1 - Real.exp (-l * x) + Real.exp (-T.psi l * v)) := by
  by_cases hv0 : v = 0
  · subst v
    have hle1 : P {ω : Ω | ∀ s ≤ (0 : ℝ≥0), -x ≤ DLoc.eval s (X ω)} ≤ 1 := by
      have h1 : P {ω : Ω | ∀ s ≤ (0 : ℝ≥0), -x ≤ DLoc.eval s (X ω)} ≤
          P (Set.univ : Set Ω) := measure_mono (Set.subset_univ _)
      simpa using h1
    have hreal : 1 ≤ 1 - Real.exp (-l * x) + Real.exp (-T.psi l * 0) := by
      have hexp_le : Real.exp (-l * x) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        nlinarith [hl, hx]
      rw [mul_zero, Real.exp_zero]
      linarith
    calc
      P {ω : Ω | ∀ s ≤ (0 : ℝ≥0), -x ≤ DLoc.eval s (X ω)} ≤ 1 := hle1
      _ = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (1 - Real.exp (-l * x) + Real.exp (-T.psi l * 0)) :=
        ENNReal.ofReal_le_ofReal hreal
  · have hvpos : 0 < v := pos_iff_ne_zero.mpr hv0
    let v' : ℕ → ℝ≥0 := fun n => v * (n : ℝ≥0) / ((n : ℝ≥0) + 1)
    have hv'lt (n : ℕ) : v' n < v := by
      have hratio : (n : ℝ≥0) / ((n : ℝ≥0) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast Nat.lt_succ_self n
      have h := mul_lt_mul_of_pos_left hratio hvpos
      dsimp only [v']
      simpa only [mul_one, mul_div_assoc] using h
    have hv'_tend : Tendsto (fun n : ℕ => ((v' n : ℝ≥0) : ℝ)) atTop (𝓝 (v : ℝ)) := by
      have hEq : ∀ n : ℕ, ((v' n : ℝ≥0) : ℝ) = (v : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) := by
        intro n
        dsimp only [v']
        push_cast
        ring
      simp_rw [hEq]
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have h2 : Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
        refine Tendsto.congr' (Eventually.of_forall fun n => ?_) h2
        have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]
        ring
      simpa using tendsto_const_nhds.mul hratio
    let Aev : Set Ω := {ω : Ω | ∀ s ≤ v, -x ≤ DLoc.eval s (X ω)}
    let Ea : ℕ → Set Ω := fun n =>
      {ω : Ω | DLoc.strictPassageBelow (-x) (X ω) ≤ (v' n : WithTop ℝ≥0)}
    have hTx_meas : Measurable (fun ω => DLoc.strictPassageBelow (-x) (X ω)) :=
      (measurable_strictPassageBelow (-x)).comp hX.measurable
    have hEa_meas (n : ℕ) : MeasurableSet (Ea n) :=
      hTx_meas (isClosed_Iic.measurableSet)
    let Nbad : Set Ω := {ω : Ω | ¬(∀ t : ℝ≥0,
        Function.leftLim (fun s => DLoc.eval s (X ω)) t ≤ DLoc.eval t (X ω))} ∪
      {ω : Ω | DLoc.eval 0 (X ω) ≠ 0}
    have hNbad : P Nbad = 0 := by
      have h1 : P {ω : Ω | ¬(∀ t : ℝ≥0,
          Function.leftLim (fun s => DLoc.eval s (X ω)) t ≤ DLoc.eval t (X ω))} = 0 :=
        ae_iff.mp (ae_leftLim_le hT hX)
      have h2 : P {ω : Ω | DLoc.eval 0 (X ω) ≠ 0} = 0 := by
        have h := hX.start
        rw [ae_iff] at h
        simpa only [ne_eq] using h
      exact le_antisymm ((measure_union_le _ _).trans (le_of_eq (by rw [h1, h2]; simp))) bot_le
    have hsub (n : ℕ) : Aev ⊆ (Ea n)ᶜ ∪ Nbad := by
      intro ω hω
      by_cases hbad : ω ∈ Nbad
      · exact Or.inr hbad
      · left
        intro hEa
        have hlt : DLoc.strictPassageBelow (-x) (X ω) < (v : WithTop ℝ≥0) := by
          have h1 : DLoc.strictPassageBelow (-x) (X ω) ≤ (v' n : WithTop ℝ≥0) := hEa
          have h2 : (v' n : WithTop ℝ≥0) < (v : WithTop ℝ≥0) := by exact_mod_cast hv'lt n
          exact lt_of_le_of_lt h1 h2
        have hex : ∃ s : ℝ≥0, DLoc.eval s (X ω) < -x ∧ s < v := by
          have h' := hlt
          rw [DLoc.strictPassageBelow] at h'
          simp only [iInf_lt_iff, WithTop.coe_lt_coe] at h'
          obtain ⟨s, hs, hsv⟩ := h'
          exact ⟨s, hs, hsv⟩
        obtain ⟨s, hsval, hsv⟩ := hex
        have hle := hω s hsv.le
        linarith
    have hPA_le (n : ℕ) : P Aev ≤
        ENNReal.ofReal (1 - Real.exp (-l * x) + Real.exp (-T.psi l * (v' n))) := by
      let a0 : ℝ := Real.exp (-l * x) - Real.exp (-T.psi l * (v' n))
      have hle_n : ENNReal.ofReal a0 ≤ P (Ea n) :=
        measure_strictPassageBelow_le_ge hT hX hl hψ hx (v' n)
      have hP_Ea_real : a0 ≤ P.real (Ea n) := by
        by_cases ha0 : 0 ≤ a0
        · have h2 := ENNReal.toReal_mono (measure_ne_top P (Ea n)) hle_n
          rw [ENNReal.toReal_ofReal ha0] at h2
          rw [measureReal_def]
          exact h2
        · have hneg : a0 ≤ 0 := le_of_not_ge ha0
          have hrealnn : 0 ≤ P.real (Ea n) := ENNReal.toReal_nonneg
          linarith
      have hcompl_real : P.real (Ea n)ᶜ ≤
          1 - Real.exp (-l * x) + Real.exp (-T.psi l * (v' n)) := by
        have hprob_univ : P.real (Set.univ : Set Ω) = 1 := by simp [measureReal_def]
        rw [measureReal_compl (hEa_meas n), hprob_univ]
        linarith
      have hPA_real : P.real Aev ≤ P.real (Ea n)ᶜ := by
        have h1 : P Aev ≤ P (Ea n)ᶜ := by
          calc P Aev ≤ P ((Ea n)ᶜ ∪ Nbad) := measure_mono (hsub n)
            _ ≤ P (Ea n)ᶜ + P Nbad := measure_union_le _ _
            _ = P (Ea n)ᶜ := by rw [hNbad]; simp
        exact ENNReal.toReal_mono (measure_ne_top P (Ea n)ᶜ) h1
      have hreal_le : P.real Aev ≤
          1 - Real.exp (-l * x) + Real.exp (-T.psi l * (v' n)) :=
        hPA_real.trans hcompl_real
      calc
        P Aev = ENNReal.ofReal (P.real Aev) := by
          rw [measureReal_def]
          exact (ENNReal.ofReal_toReal (measure_ne_top P Aev)).symm
        _ ≤ ENNReal.ofReal (1 - Real.exp (-l * x) + Real.exp (-T.psi l * (v' n))) :=
          ENNReal.ofReal_le_ofReal hreal_le
    have hlim : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (1 - Real.exp (-l * x) + Real.exp (-T.psi l * (v' n))))
        atTop (𝓝 (ENNReal.ofReal (1 - Real.exp (-l * x) + Real.exp (-T.psi l * v)))) := by
      have hconstT : Tendsto (fun _ : ℕ => (-T.psi l : ℝ)) atTop (𝓝 (-T.psi l)) :=
        tendsto_const_nhds
      have hExp : Tendsto (fun n : ℕ => Real.exp (-T.psi l * ((v' n : ℝ≥0) : ℝ)))
          atTop (𝓝 (Real.exp (-T.psi l * (v : ℝ)))) :=
        (Real.continuous_exp.continuousAt.tendsto).comp (hconstT.mul hv'_tend)
      have harg : Tendsto (fun n : ℕ =>
          1 - Real.exp (-l * x) + Real.exp (-T.psi l * ((v' n : ℝ≥0) : ℝ)))
          atTop (𝓝 (1 - Real.exp (-l * x) + Real.exp (-T.psi l * (v : ℝ)))) :=
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => 1 - Real.exp (-l * x)) atTop _).add hExp
      exact ENNReal.tendsto_ofReal harg
    exact ge_of_tendsto' hlim hPA_le

/-- The process goes below `-y` before time `K` with small probability. -/
theorem measure_exists_lt_le (hT : T.Admissible) (hX : IsLevyProcess T X P) {l y : ℝ}
    (hl : 0 < l) (hψ : 0 < T.psi l) (K : ℝ≥0) :
    P {ω | ∃ s ≤ K, DLoc.eval s (X ω) < -y} ≤
      ENNReal.ofReal (Real.exp (K * T.psi l - l * y)) := by
  have _ := hT
  let t : ℕ → ℕ → ℝ≥0 := fun m i => (i : ℝ≥0) * (K / ((2 : ℝ≥0) ^ m))
  let E : ℕ → Set Ω := fun m => {ω | ∃ i ≤ 2 ^ m, DLoc.eval (t m i) (X ω) < -y}
  have hunion : (⋃ m, E m) = {ω | ∃ s ≤ K, DLoc.eval s (X ω) < -y} := by
    ext ω
    constructor
    · intro hω
      simp only [Set.mem_iUnion, E] at hω
      obtain ⟨m, i, hi, hlt⟩ := hω
      refine ⟨t m i, ?_, hlt⟩
      dsimp only [t]
      calc (i : ℝ≥0) * (K / (2 : ℝ≥0) ^ m) ≤ (2 : ℝ≥0) ^ m * (K / (2 : ℝ≥0) ^ m) := by
            gcongr
            exact_mod_cast hi
        _ = K := by
            rw [mul_comm]
            exact div_mul_cancel₀ K (by positivity)
    · rintro ⟨s, hsK, hlt⟩
      obtain ⟨m, i, hi, hval⟩ := exists_dyadic_grid_lt (f := X ω) hsK hlt
      simp only [Set.mem_iUnion, E]
      exact ⟨m, i, hi, hval⟩
  have hmono : Monotone E := by
    intro m m' hmm ω hω
    simp only [E] at hω ⊢
    obtain ⟨i, hi, hlt⟩ := hω
    let d : ℕ := m' - m
    have hm' : m' = m + d := (Nat.add_sub_of_le hmm).symm
    refine ⟨i * 2 ^ d, ?_, ?_⟩
    · rw [hm', pow_add]
      exact Nat.mul_le_mul_right (2 ^ d) hi
    · rw [hm']
      dsimp only [t]
      rw [mul_pow_mul_div (K := K) (m := m) (d := d) (i := i)]
      simpa only [t] using hlt
  have hbound (m : ℕ) : P (E m) ≤ ENNReal.ofReal (Real.exp (K * T.psi l - l * y)) := by
    let N : ℕ := 2 ^ m
    let δ : ℝ≥0 := K / (N : ℝ≥0)
    let tt : ℕ → ℝ≥0 := fun i => (i : ℝ≥0) * δ
    have hNpos : 0 < N := by dsimp only [N]; positivity
    have hδK : (N : ℝ≥0) * δ = K := by
      dsimp only [δ]
      rw [mul_comm]
      exact div_mul_cancel₀ K (by exact_mod_cast (Nat.pos_iff_ne_zero.mp hNpos))
    have htt_mono : Monotone tt := by
      intro i j hij
      dsimp only [tt]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) δ.2
    let 𝒢m : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
      { seq := fun i => rawPullbackFiltration X hX.measurable (tt i)
        mono' := fun i j hij => (rawPullbackFiltration X hX.measurable).mono (htt_mono hij)
        le' := fun i => (rawPullbackFiltration X hX.measurable).le (tt i) }
    let Z : ℕ → Ω → ℝ := fun i ω => Real.exp (-l * DLoc.eval (tt i) (X ω))
    have hZ_adp : StronglyAdapted 𝒢m Z := by
      intro i
      exact (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_eval_pullback hX (tt i)))).stronglyMeasurable
    have hZ_int : ∀ i, Integrable (Z i) P := fun i => (laplace_eval hX (tt i) hl.le).1
    have hZ_nonneg : 0 ≤ Z := fun i ω => (Real.exp_pos _).le
    have hsub : Submartingale Z 𝒢m P := by
      refine submartingale_of_setIntegral_le_succ hZ_adp hZ_int ?_
      intro i s hs
      have hle : tt i ≤ tt (i + 1) := htt_mono (Nat.le_succ i)
      have hZ_int_eq : ∫ ω in s, Z (i + 1) ω ∂P =
          Real.exp (((tt (i + 1) - tt i : ℝ≥0) : ℝ) * T.psi l) * ∫ ω in s, Z i ω ∂P :=
        integral_exp_on_rawFilter hX hle hl.le hs
      have hpos : 0 ≤ ∫ ω in s, Z i ω ∂P :=
        integral_nonneg fun ω => Real.exp_nonneg _
      have hexp_ge : 1 ≤ Real.exp (((tt (i + 1) - tt i : ℝ≥0) : ℝ) * T.psi l) := by
        rw [Real.one_le_exp_iff]
        exact mul_nonneg (NNReal.coe_nonneg _) hψ.le
      calc ∫ ω in s, Z i ω ∂P ≤ Real.exp (((tt (i + 1) - tt i : ℝ≥0) : ℝ) * T.psi l) *
              ∫ ω in s, Z i ω ∂P := by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_ge hpos
        _ = ∫ ω in s, Z (i + 1) ω ∂P := hZ_int_eq.symm
    let a : ℝ := Real.exp (l * y)
    have ha_pos : 0 < a := Real.exp_pos _
    let ε : ℝ≥0 := a.toNNReal
    have hε_coe : (ε : ℝ) = a := Real.coe_toNNReal a ha_pos.le
    have hmax := maximal_ineq hsub hZ_nonneg (ε := ε) (n := N)
    let Mstar : Ω → ℝ := fun ω => (Finset.range (N + 1)).sup'
      Finset.nonempty_range_add_one fun k => Z k ω
    have hsub_event : E m ⊆ {ω | (ε : ℝ) ≤ Mstar ω} := by
      intro ω hω
      simp only [E] at hω
      obtain ⟨i, hi, hlt⟩ := hω
      have hiN : i ≤ N := hi
      have hmem : i ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hiN)
      have hZ_gt : a ≤ Z i ω := by
        dsimp only [Z, a, tt]
        have hNpow : (N : ℝ≥0) = (2 : ℝ≥0) ^ m := by
          dsimp only [N]
          push_cast
          rfl
        have hteq : tt i = t m i := by
          dsimp only [tt, t, δ]
          rw [hNpow]
        have harg : l * y ≤ -l * DLoc.eval ((i : ℝ≥0) * δ) (X ω) := by
          have hlt' : DLoc.eval (tt i) (X ω) < -y := by
            rw [hteq]
            exact hlt
          nlinarith [hl]
        exact Real.exp_le_exp.mpr harg
      have hsuple : Z i ω ≤ Mstar ω := by
        exact Finset.le_sup' (fun k => Z k ω) hmem
      rw [hε_coe]
      exact hZ_gt.trans hsuple
    have hP_le : ε * P (E m) ≤ ENNReal.ofReal (Real.exp (K * T.psi l)) := by
      calc
        ε * P (E m) ≤ ε * P {ω | (ε : ℝ) ≤ Mstar ω} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub_event) bot_le
        _ ≤ ENNReal.ofReal (∫ ω in {ω | (ε : ℝ) ≤ Mstar ω}, Z N ω ∂P) := hmax
        _ ≤ ENNReal.ofReal (∫ ω, Z N ω ∂P) := by
          apply ENNReal.ofReal_le_ofReal
          exact setIntegral_le_integral (hZ_int N) (Eventually.of_forall fun ω => Real.exp_nonneg _)
        _ = ENNReal.ofReal (Real.exp (K * T.psi l)) := by
          rw [(laplace_eval hX (tt N) hl.le).2]
          rw [show tt N = K from hδK]
    have hε_enn : (ε : ℝ≥0∞) = ENNReal.ofReal a := by
      rw [ENNReal.coe_nnreal_eq, hε_coe]
    have hP_le' : ENNReal.ofReal a * P (E m) ≤ ENNReal.ofReal (Real.exp (K * T.psi l)) := by
      simpa only [hε_enn] using hP_le
    have hB : Real.exp (K * T.psi l) = a * Real.exp (K * T.psi l - l * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      P (E m) = (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal a * P (E m)) := by
        rw [ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr ha_pos) ENNReal.ofReal_ne_top]
      _ ≤ (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (Real.exp (K * T.psi l)) :=
        mul_le_mul_of_nonneg_left hP_le' bot_le
      _ = ENNReal.ofReal (Real.exp (K * T.psi l - l * y)) := by
        rw [hB, ENNReal.ofReal_mul ha_pos.le]
        rw [ENNReal.inv_mul_cancel_left (ENNReal.ofReal_ne_zero_iff.mpr ha_pos) ENNReal.ofReal_ne_top]
  have hlim := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [← hunion]
  exact le_of_tendsto hlim (Eventually.of_forall hbound)

/-- Expected time spent near the running infimum, when this infimum is in `[-b, -a)`. -/
theorem lintegral_volume_runInf_mem_Ioc_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {l a b : ℝ} (hl : 0 < l) (hψ : 0 < T.psi l) (ha : 0 ≤ a) (hab : a < b) (x : ℝ) (K : ℝ≥0) :
    ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ -runInf (X ω) s.toNNReal ∈ Set.Ioc a b ∧
        DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x} ∂P ≤
      ENNReal.ofReal (Real.exp (l * x) * (Real.exp (l * (b - a)) - 1) / T.psi l) *
        P {ω | ∃ s ≤ K, DLoc.eval s (X ω) < -a} := by
  have hbpos : 0 ≤ b := le_trans ha (le_of_lt hab)
  let f : Ω → DLoc := fun ω => X ω
  let A : Ω → ℝ≥0 := fun ω => Tcap a K (X ω)
  let B : Ω → ℝ≥0 := fun ω => Tcap b K (X ω)
  let Sset : Ω → Set ℝ := fun ω => {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
    -runInf (X ω) s.toNNReal ∈ Set.Ioc a b ∧
    DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x}
  let C : ℝ := Real.exp (l * (a - x))
  have hCpos : 0 < C := Real.exp_pos _
  have hgood : ∀ᵐ ω ∂P, DLoc.eval 0 (X ω) = 0 ∧
      ∀ t : ℝ≥0, Function.leftLim (fun s => DLoc.eval s (X ω)) t ≤ DLoc.eval t (X ω) :=
    hX.start.and (ae_leftLim_le hT hX)
  have hAB : ∀ ω, A ω ≤ B ω := fun ω => Tcap_mono (X ω) (le_of_lt hab) K
  have hAK : ∀ ω, A ω ≤ K := fun ω => Tcap_le_K a K (X ω)
  have hBK : ∀ ω, B ω ≤ K := fun ω => Tcap_le_K b K (X ω)
  -- Pointwise inclusion of the measurable set in the interval
  have hS_sub : ∀ᵐ ω ∂P, Sset ω ⊆ {s : ℝ | s ∈ Set.Ioc (A ω : ℝ) (B ω : ℝ) ∧
      C ≤ Real.exp (-l * DLoc.eval s.toNNReal (X ω))} := by
    filter_upwards [hgood] with ω hgood s hs
    rcases hs with ⟨hs0, hsK, hIoc, hdraw⟩
    let u : ℝ≥0 := s.toNNReal
    have hu : (u : ℝ) = s := Real.coe_toNNReal s hs0
    have huK : u ≤ K := by rw [← NNReal.coe_le_coe, hu]; exact hsK
    have hunion : runInf (X ω) u < -a ∧ -b ≤ runInf (X ω) u := by
      constructor <;> linarith [hIoc.1, hIoc.2]
    have hA_lt : (A ω : ℝ) < s := by
      have hTa_le : DLoc.strictPassageBelow (-a) (X ω) ≤ (u : WithTop ℝ≥0) :=
        strictPassageBelow_le_of_runInf_lt (X ω) hunion.1
      have hTa_ne : DLoc.strictPassageBelow (-a) (X ω) ≠ (u : WithTop ℝ≥0) := by
        intro hEq
        have hval := eval_eq_of_strictPassageBelow_eq_of_zero (X ω) hgood.2 hgood.1 ha hEq
        obtain ⟨w, hwu, hw⟩ := exists_lt_of_runInf_lt (X ω) u hunion.1
        rcases hwu.lt_or_eq with hlt | rfl
        · have hwT : DLoc.strictPassageBelow (-a) (X ω) ≤ (w : WithTop ℝ≥0) :=
            iInf_le_of_le w (iInf_le _ hw)
          rw [hEq] at hwT
          exact absurd (WithTop.coe_le_coe.mp hwT) (not_le.mpr hlt)
        · exact absurd hval hw.ne
      have hTa_lt : DLoc.strictPassageBelow (-a) (X ω) < (u : WithTop ℝ≥0) :=
        lt_of_le_of_ne hTa_le hTa_ne
      have hmin : min (DLoc.strictPassageBelow (-a) (X ω)) (K : WithTop ℝ≥0) =
          DLoc.strictPassageBelow (-a) (X ω) :=
        min_eq_left (hTa_lt.le.trans (by exact_mod_cast huK))
      have hco : (A ω : WithTop ℝ≥0) < (u : WithTop ℝ≥0) := by
        dsimp only [A]
        rw [coe_Tcap, hmin]
        exact hTa_lt
      have hNN : A ω < u := WithTop.coe_lt_coe.mp hco
      simpa only [hu] using (by exact_mod_cast hNN : (A ω : ℝ) < (u : ℝ))
    have hB_ge : s ≤ (B ω : ℝ) := by
      have hsub : (u : WithTop ℝ≥0) ≤ DLoc.strictPassageBelow (-b) (X ω) :=
        le_strictPassageBelow_of_runInf_ge (X ω) hunion.2
      have hsub2 : (u : WithTop ℝ≥0) ≤ (B ω : WithTop ℝ≥0) := by
        dsimp only [B]
        rw [coe_Tcap]
        exact le_min hsub (by exact_mod_cast huK)
      have hNN : u ≤ B ω := WithTop.coe_le_coe.mp hsub2
      simpa only [hu] using (by exact_mod_cast hNN : (u : ℝ) ≤ (B ω : ℝ))
    have hC_le : C ≤ Real.exp (-l * DLoc.eval u (X ω)) := by
      apply Real.exp_le_exp.mpr
      have hI_lt : runInf (X ω) u < -a := hunion.1
      nlinarith [hl, hI_lt, hdraw]
    exact ⟨⟨hA_lt, hB_ge⟩, hC_le⟩
  -- Pointwise outer-measure bound
  have hvol_le : ∀ᵐ ω ∂P, volume (Sset ω) ≤
      ENNReal.ofReal ((timeInt X l (B ω) ω - timeInt X l (A ω) ω) / C) := by
    filter_upwards [hgood, hS_sub] with ω hgood hsub
    let T : Set ℝ := {s : ℝ | s ∈ Set.Ioc (A ω : ℝ) (B ω : ℝ) ∧
      C ≤ Real.exp (-l * DLoc.eval s.toNNReal (X ω))}
    have hT_meas : MeasurableSet T := by
      have hmeasZ : Measurable (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X ω))) := by
        have heval : Measurable (fun s : ℝ => DLoc.eval s.toNNReal (X ω)) :=
          DLoc.measurable_eval₂.comp ((hX.measurable.comp measurable_const).prodMk
            (measurable_real_toNNReal.comp measurable_id))
        exact Real.continuous_exp.measurable.comp (measurable_const.mul heval)
      change MeasurableSet (Set.Ioc (A ω : ℝ) (B ω : ℝ) ∩
        {s : ℝ | C ≤ Real.exp (-l * DLoc.eval s.toNNReal (X ω))})
      exact measurableSet_Ioc.inter (measurableSet_le measurable_const hmeasZ)
    have hT_sub_K : T ⊆ Set.Ioc (0 : ℝ) (K : ℝ) := by
      intro s hs
      have hA0 : 0 ≤ (A ω : ℝ) := NNReal.coe_nonneg _
      have hBK' : (B ω : ℝ) ≤ K := by exact_mod_cast hBK ω
      exact ⟨lt_of_le_of_lt hA0 hs.1.1, hs.1.2.trans hBK'⟩
    have hT_fin : volume T ≠ ∞ := by
      have hle : volume T ≤ volume (Set.Ioc (0 : ℝ) (K : ℝ)) := measure_mono hT_sub_K
      have hKfin : volume (Set.Ioc (0 : ℝ) (K : ℝ)) < ∞ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      exact ne_of_lt (lt_of_le_of_lt hle hKfin)
    have hvolS_le : volume (Sset ω) ≤ volume T := measure_mono hsub
    have hintZ_Ioc : IntegrableOn (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X ω)))
        (Set.Ioc (A ω : ℝ) (B ω : ℝ)) volume := by
      refine (integrableOn_path_exp (X ω) l K).mono_set ?_
      intro s hs
      have hA0 : 0 ≤ (A ω : ℝ) := NNReal.coe_nonneg _
      have hBK' : (B ω : ℝ) ≤ K := by exact_mod_cast hBK ω
      exact ⟨lt_of_le_of_lt hA0 hs.1, hs.2.trans hBK'⟩
    have hT_intZ : IntegrableOn (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X ω))) T volume :=
      hintZ_Ioc.mono_set (fun _ hs => hs.1)
    have hT_intC : IntegrableOn (fun _ : ℝ => C) T volume := integrableOn_const hT_fin
    have h1 : C * volume.real T ≤
        ∫ s in T, Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂volume := by
      have hmono := setIntegral_mono_on (μ := volume) (f := fun _ : ℝ => C)
        (g := fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X ω)))
        hT_intC hT_intZ hT_meas (fun s hs => hs.2)
      calc C * volume.real T = ∫ s in T, C ∂volume := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ s in T, Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂volume := hmono
    have h2 : ∫ s in T, Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂volume ≤
        ∫ s in Set.Ioc (A ω : ℝ) (B ω : ℝ),
          Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂volume := by
      refine setIntegral_mono_set hintZ_Ioc ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
        exact Real.exp_nonneg _
      · exact Eventually.of_forall fun s hs => hs.1
    have h3 : ∫ s in Set.Ioc (A ω : ℝ) (B ω : ℝ),
          Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂volume =
        timeInt X l (B ω) ω - timeInt X l (A ω) ω := by
      have hsubp := timeIntPath_sub_eq (X ω) l K (hAK ω) (hBK ω) (hAB ω)
      rw [timeInt_eq_path ω l, timeInt_eq_path ω l]
      linarith
    have hvolT : volume T = ENNReal.ofReal (volume.real T) := by
      rw [measureReal_def]; exact (ENNReal.ofReal_toReal hT_fin).symm
    have hreal_le : volume.real T ≤
        (timeInt X l (B ω) ω - timeInt X l (A ω) ω) / C := by
      have hchain : C * volume.real T ≤
          timeInt X l (B ω) ω - timeInt X l (A ω) ω :=
        h1.trans (h2.trans (le_of_eq h3))
      rw [le_div_iff₀ hCpos]
      calc volume.real T * C = C * volume.real T := by ring
        _ ≤ _ := hchain
    calc
      volume (Sset ω) ≤ volume T := hvolS_le
      _ = ENNReal.ofReal (volume.real T) := hvolT
      _ ≤ ENNReal.ofReal ((timeInt X l (B ω) ω - timeInt X l (A ω) ω) / C) :=
        ENNReal.ofReal_le_ofReal hreal_le
  -- Integrate the pointwise bound
  let Dfun : Ω → ℝ := fun ω => (timeInt X l (B ω) ω - timeInt X l (A ω) ω) / C
  have hE1 : ∫⁻ ω, volume (Sset ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (Dfun ω) ∂P :=
    lintegral_mono_ae hvol_le
  have hIb_int : Integrable (fun ω => timeInt X l (B ω) ω) P :=
    integrable_timeInt_Tcap hX hl.le b K
  have hIa_int : Integrable (fun ω => timeInt X l (A ω) ω) P :=
    integrable_timeInt_Tcap hX hl.le a K
  have hDiff_int : Integrable (fun ω => timeInt X l (B ω) ω - timeInt X l (A ω) ω) P :=
    hIb_int.sub hIa_int
  have hDfun_int : Integrable Dfun P := hDiff_int.div_const C
  have hDfun_nonneg : ∀ ω, 0 ≤ Dfun ω := by
    intro ω
    apply div_nonneg _ (le_of_lt hCpos)
    exact sub_nonneg.mpr (timeInt_mono ω l (hAB ω))
  have hlinD : ∫⁻ ω, ENNReal.ofReal (Dfun ω) ∂P = ENNReal.ofReal (∫ ω, Dfun ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hDfun_int (Eventually.of_forall hDfun_nonneg)).symm
  have hDfun_int_eq : ∫ ω, Dfun ω ∂P =
      (∫ ω, timeInt X l (B ω) ω ∂P - ∫ ω, timeInt X l (A ω) ω ∂P) / C := by
    dsimp only [Dfun]
    rw [integral_div, integral_sub hIb_int hIa_int]
  -- Bound the integral of the compensated time difference
  have hZb_int : Integrable (fun ω => Real.exp (-l * DLoc.eval (B ω) (X ω))) P :=
    integrable_Z_Tcap hT hX hl hbpos K
  have hZa_int : Integrable (fun ω => Real.exp (-l * DLoc.eval (A ω) (X ω))) P :=
    integrable_Z_Tcap hT hX hl ha K
  have hID := integral_timeInt_Tcap_diff hT hX hl hψ a b ha hbpos K
  -- Event {T_a < K}
  let Ea : Set Ω := {ω : Ω | DLoc.strictPassageBelow (-a) (X ω) < (K : WithTop ℝ≥0)}
  have hEa_meas : MeasurableSet Ea :=
    hX.measurable (measurable_set_strictPassageBelow_lt_coe (-a) K)
  let COEF : ℝ := Real.exp (l * b) - Real.exp (l * a)
  have hCOEF_nonneg : 0 ≤ COEF := by
    apply sub_nonneg.mpr
    apply Real.exp_le_exp.mpr
    nlinarith [hl, hab]
  have hpoint : ∀ᵐ ω ∂P, Real.exp (-l * DLoc.eval (B ω) (X ω)) -
      Real.exp (-l * DLoc.eval (A ω) (X ω)) ≤
      COEF * Ea.indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [hgood] with ω hgood
    by_cases hmem : ω ∈ Ea
    · have hEa' : DLoc.strictPassageBelow (-a) (X ω) < (K : WithTop ℝ≥0) := hmem
      have hTK : DLoc.strictPassageBelow (-a) (X ω) ≤ (K : WithTop ℝ≥0) := hEa'.le
      have hval := eval_eq_neg_Tcap_of_le (X ω) hgood.2 hgood.1 ha hTK
      have hza : Real.exp (-l * DLoc.eval (A ω) (X ω)) = Real.exp (l * a) := by
        dsimp only [A]; rw [hval]; congr 1; ring
      have hzb_le : Real.exp (-l * DLoc.eval (B ω) (X ω)) ≤ Real.exp (l * b) := by
        apply Real.exp_le_exp.mpr
        have hge := eval_ge_neg_Tcap (X ω) hgood.2 hgood.1 hbpos (K := K)
        dsimp only [B]
        nlinarith [hl, hge]
      rw [Set.indicator_of_mem hmem, mul_one, hza]
      dsimp only [COEF]
      linarith
    · have hKleTa : (K : WithTop ℝ≥0) ≤ DLoc.strictPassageBelow (-a) (X ω) :=
        not_lt.mp hmem
      have hTa_le_Tb : DLoc.strictPassageBelow (-a) (X ω) ≤
          DLoc.strictPassageBelow (-b) (X ω) :=
        strictPassageBelow_neg_mono (X ω) (le_of_lt hab)
      have hKleTb : (K : WithTop ℝ≥0) ≤ DLoc.strictPassageBelow (-b) (X ω) :=
        hKleTa.trans hTa_le_Tb
      have hAeq : A ω = K := by
        dsimp only [A, Tcap]
        rw [min_eq_right hKleTa]
        exact untopA_coe_nnreal K
      have hBeq : B ω = K := by
        dsimp only [B, Tcap]
        rw [min_eq_right hKleTb]
        exact untopA_coe_nnreal K
      rw [Set.indicator_of_notMem hmem, mul_zero, hAeq, hBeq, sub_self]
  have hZdiff_int : Integrable (fun ω => Real.exp (-l * DLoc.eval (B ω) (X ω)) -
      Real.exp (-l * DLoc.eval (A ω) (X ω))) P := hZb_int.sub hZa_int
  have hRHS_int : Integrable (fun ω => COEF * Ea.indicator (fun _ => (1 : ℝ)) ω) P :=
    ((integrable_const (1 : ℝ)).indicator hEa_meas).const_mul COEF
  have hZ_le_int : ∫ ω, (Real.exp (-l * DLoc.eval (B ω) (X ω)) -
      Real.exp (-l * DLoc.eval (A ω) (X ω))) ∂P ≤
      COEF * P.real Ea := by
    have hmono := integral_mono_ae hZdiff_int hRHS_int hpoint
    have hval : ∫ ω, COEF * Ea.indicator (fun _ => (1 : ℝ)) ω ∂P = COEF * P.real Ea := by
      rw [integral_const_mul]
      congr 1
      simpa only [Pi.one_def] using integral_indicator_one hEa_meas
    simpa only [hval] using hmono
  have hZ_diff_le : ∫ ω, Real.exp (-l * DLoc.eval (B ω) (X ω)) ∂P -
      ∫ ω, Real.exp (-l * DLoc.eval (A ω) (X ω)) ∂P ≤ COEF * P.real Ea := by
    rw [← integral_sub hZb_int hZa_int]
    exact hZ_le_int
  let Etarget : Set Ω := {ω : Ω | ∃ s ≤ K, DLoc.eval s (X ω) < -a}
  have hEa_sub : Ea ⊆ Etarget := by
    intro ω hω
    have h' : DLoc.strictPassageBelow (-a) (X ω) < (K : WithTop ℝ≥0) := hω
    simp only [DLoc.strictPassageBelow] at h'
    simp only [iInf_lt_iff, WithTop.coe_lt_coe] at h'
    obtain ⟨s, hs, hsv⟩ := h'
    exact ⟨s, hsv.le, hs⟩
  have hEa_prob_le : P.real Ea ≤ P.real Etarget := by
    have hmono : P Ea ≤ P Etarget := measure_mono hEa_sub
    exact ENNReal.toReal_mono (measure_ne_top P Etarget) hmono
  have hID_sub : ∫ ω, timeInt X l (B ω) ω ∂P - ∫ ω, timeInt X l (A ω) ω ∂P =
      (∫ ω, Real.exp (-l * DLoc.eval (B ω) (X ω)) ∂P -
        ∫ ω, Real.exp (-l * DLoc.eval (A ω) (X ω)) ∂P) / T.psi l := hID
  have hDiff_bound : ∫ ω, timeInt X l (B ω) ω ∂P - ∫ ω, timeInt X l (A ω) ω ∂P ≤
      (COEF / T.psi l) * P.real Etarget := by
    rw [hID_sub]
    calc (∫ ω, Real.exp (-l * DLoc.eval (B ω) (X ω)) ∂P -
            ∫ ω, Real.exp (-l * DLoc.eval (A ω) (X ω)) ∂P) / T.psi l
        ≤ (COEF * P.real Ea) / T.psi l :=
          div_le_div_of_nonneg_right hZ_diff_le hψ.le
      _ ≤ (COEF * P.real Etarget) / T.psi l :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEa_prob_le hCOEF_nonneg) hψ.le
      _ = (COEF / T.psi l) * P.real Etarget := by ring
  have hD_bound : ∫ ω, Dfun ω ∂P ≤
      (Real.exp (l * x) * (Real.exp (l * (b - a)) - 1) / T.psi l) * P.real Etarget := by
    rw [hDfun_int_eq]
    calc (∫ ω, timeInt X l (B ω) ω ∂P - ∫ ω, timeInt X l (A ω) ω ∂P) / C
        ≤ ((COEF / T.psi l) * P.real Etarget) / C :=
          div_le_div_of_nonneg_right hDiff_bound hCpos.le
      _ = (Real.exp (l * x) * (Real.exp (l * (b - a)) - 1) / T.psi l) * P.real Etarget := by
          have hcoef : COEF / T.psi l / C =
              Real.exp (l * x) * (Real.exp (l * (b - a)) - 1) / T.psi l := by
            have h1 : Real.exp (l * (b - a)) = Real.exp (l * b) / Real.exp (l * a) := by
              rw [← Real.exp_sub]; congr 1; ring
            have h2 : C = Real.exp (l * a) / Real.exp (l * x) := by
              dsimp only [C]
              rw [← Real.exp_sub]; congr 1; ring
            rw [h1, h2]
            dsimp only [COEF]
            field_simp [ne_of_gt (Real.exp_pos (l * a)), ne_of_gt (Real.exp_pos (l * x)), hψ.ne']
          rw [← hcoef]
          ring
  let COEF2 : ℝ := Real.exp (l * x) * (Real.exp (l * (b - a)) - 1) / T.psi l
  have hCOEF2_nonneg : 0 ≤ COEF2 := by
    apply div_nonneg
    · apply mul_nonneg (Real.exp_pos _).le
      apply sub_nonneg.mpr
      apply Real.one_le_exp_iff.mpr
      nlinarith [hl, hab]
    · exact hψ.le
  have hconvP : P Etarget = ENNReal.ofReal (P.real Etarget) := by
    rw [measureReal_def]
    exact (ENNReal.ofReal_toReal (measure_ne_top P Etarget)).symm
  calc
    ∫⁻ ω, volume (Sset ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (Dfun ω) ∂P := hE1
    _ = ENNReal.ofReal (∫ ω, Dfun ω ∂P) := hlinD
    _ ≤ ENNReal.ofReal (COEF2 * P.real Etarget) := by
        apply ENNReal.ofReal_le_ofReal
        simpa only [COEF2] using hD_bound
    _ = ENNReal.ofReal COEF2 * P Etarget := by
        rw [ENNReal.ofReal_mul hCOEF2_nonneg, hconvP]

/-- Expected time spent near the running infimum, when this infimum is in `[-b, 0]`. -/
theorem lintegral_volume_runInf_mem_Icc_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {l b : ℝ} (hl : 0 < l) (hψ : 0 < T.psi l) (hb : 0 < b) (x : ℝ) (K : ℝ≥0) :
    ∫⁻ ω, volume {s : ℝ | 0 ≤ s ∧ s ≤ K ∧ -runInf (X ω) s.toNNReal ∈ Set.Icc 0 b ∧
        DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x} ∂P ≤
      ENNReal.ofReal (Real.exp (l * x) * (Real.exp (l * b) - 1) / T.psi l) := by
  let B : Ω → ℝ≥0 := fun ω => Tcap b K (X ω)
  let Sset : Ω → Set ℝ := fun ω => {s : ℝ | 0 ≤ s ∧ s ≤ K ∧
    -runInf (X ω) s.toNNReal ∈ Set.Icc 0 b ∧
    DLoc.eval s.toNNReal (X ω) - runInf (X ω) s.toNNReal ≤ x}
  let C : ℝ := Real.exp (-l * x)
  have hCpos : 0 < C := Real.exp_pos _
  have hgood : ∀ᵐ ω ∂P, DLoc.eval 0 (X ω) = 0 ∧
      ∀ t : ℝ≥0, Function.leftLim (fun s => DLoc.eval s (X ω)) t ≤ DLoc.eval t (X ω) :=
    hX.start.and (ae_leftLim_le hT hX)
  have hBK : ∀ ω, B ω ≤ K := fun ω => Tcap_le_K b K (X ω)
  have hS_sub : ∀ᵐ ω ∂P, Sset ω ⊆ ({0} : Set ℝ) ∪ {s : ℝ | s ∈ Set.Ioc (0 : ℝ) (B ω : ℝ) ∧
      C ≤ Real.exp (-l * DLoc.eval s.toNNReal (X ω))} := by
    filter_upwards [hgood] with ω hgood s hs
    rcases hs with ⟨hs0, hsK, hIcc, hdraw⟩
    by_cases hs_zero : s = 0
    · exact Or.inl hs_zero
    · right
      have hs_gt : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
      let u : ℝ≥0 := s.toNNReal
      have hu : (u : ℝ) = s := Real.coe_toNNReal s hs0
      have huK : u ≤ K := by rw [← NNReal.coe_le_coe, hu]; exact hsK
      have hrun_le0 : runInf (X ω) u ≤ 0 := by
        have := runInf_le_eval (X ω) (s := 0) (t := u) (by exact bot_le)
        linarith [hgood.1]
      have hrun_ge : -b ≤ runInf (X ω) u := by linarith [hIcc.2]
      have hB_ge : s ≤ (B ω : ℝ) := by
        have hsub : (u : WithTop ℝ≥0) ≤ DLoc.strictPassageBelow (-b) (X ω) :=
          le_strictPassageBelow_of_runInf_ge (X ω) hrun_ge
        have hsub2 : (u : WithTop ℝ≥0) ≤ (B ω : WithTop ℝ≥0) := by
          dsimp only [B]
          rw [coe_Tcap]
          exact le_min hsub (by exact_mod_cast huK)
        have hNN : u ≤ B ω := WithTop.coe_le_coe.mp hsub2
        simpa only [hu] using (by exact_mod_cast hNN : (u : ℝ) ≤ (B ω : ℝ))
      have hC_le : C ≤ Real.exp (-l * DLoc.eval u (X ω)) := by
        apply Real.exp_le_exp.mpr
        have hY_le : DLoc.eval u (X ω) ≤ x := by linarith [hdraw, hrun_le0]
        nlinarith [hl]
      exact ⟨⟨hs_gt, hB_ge⟩, hC_le⟩
  have hvol_le : ∀ᵐ ω ∂P, volume (Sset ω) ≤
      ENNReal.ofReal (timeInt X l (B ω) ω / C) := by
    filter_upwards [hgood, hS_sub] with ω hgood hsub
    let T : Set ℝ := {s : ℝ | s ∈ Set.Ioc (0 : ℝ) (B ω : ℝ) ∧
      C ≤ Real.exp (-l * DLoc.eval s.toNNReal (X ω))}
    have hT_meas : MeasurableSet T := by
      have hmeasZ : Measurable (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X ω))) := by
        have heval : Measurable (fun s : ℝ => DLoc.eval s.toNNReal (X ω)) :=
          DLoc.measurable_eval₂.comp ((hX.measurable.comp measurable_const).prodMk
            (measurable_real_toNNReal.comp measurable_id))
        exact Real.continuous_exp.measurable.comp (measurable_const.mul heval)
      change MeasurableSet (Set.Ioc (0 : ℝ) (B ω : ℝ) ∩
        {s : ℝ | C ≤ Real.exp (-l * DLoc.eval s.toNNReal (X ω))})
      exact measurableSet_Ioc.inter (measurableSet_le measurable_const hmeasZ)
    have hT_sub_K : T ⊆ Set.Ioc (0 : ℝ) (K : ℝ) := by
      intro s hs
      have hBK' : (B ω : ℝ) ≤ K := by exact_mod_cast hBK ω
      exact ⟨hs.1.1, hs.1.2.trans hBK'⟩
    have hT_fin : volume T ≠ ∞ := by
      have hle : volume T ≤ volume (Set.Ioc (0 : ℝ) (K : ℝ)) := measure_mono hT_sub_K
      have hKfin : volume (Set.Ioc (0 : ℝ) (K : ℝ)) < ∞ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
      exact ne_of_lt (lt_of_le_of_lt hle hKfin)
    have hvolS_le : volume (Sset ω) ≤ volume T := by
      have hmono : volume (Sset ω) ≤ volume (({0} : Set ℝ) ∪ T) := measure_mono hsub
      have hzero : volume ({0} : Set ℝ) = 0 := by simp
      calc volume (Sset ω) ≤ volume (({0} : Set ℝ) ∪ T) := hmono
        _ ≤ volume ({0} : Set ℝ) + volume T := measure_union_le _ _
        _ = volume T := by rw [hzero, zero_add]
    have hintZ_Ioc : IntegrableOn (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X ω)))
        (Set.Ioc (0 : ℝ) (B ω : ℝ)) volume := by
      refine (integrableOn_path_exp (X ω) l K).mono_set ?_
      intro s hs
      have hBK' : (B ω : ℝ) ≤ K := by exact_mod_cast hBK ω
      exact ⟨hs.1, hs.2.trans hBK'⟩
    have hT_intZ : IntegrableOn (fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X ω))) T volume :=
      hintZ_Ioc.mono_set (fun _ hs => hs.1)
    have hT_intC : IntegrableOn (fun _ : ℝ => C) T volume := integrableOn_const hT_fin
    have h1 : C * volume.real T ≤
        ∫ s in T, Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂volume := by
      have hmono := setIntegral_mono_on (μ := volume) (f := fun _ : ℝ => C)
        (g := fun s : ℝ => Real.exp (-l * DLoc.eval s.toNNReal (X ω)))
        hT_intC hT_intZ hT_meas (fun s hs => hs.2)
      calc C * volume.real T = ∫ s in T, C ∂volume := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ s in T, Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂volume := hmono
    have h2 : ∫ s in T, Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂volume ≤
        ∫ s in Set.Ioc (0 : ℝ) (B ω : ℝ),
          Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂volume := by
      refine setIntegral_mono_set hintZ_Ioc ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
        exact Real.exp_nonneg _
      · exact Eventually.of_forall fun s hs => hs.1
    have h3 : ∫ s in Set.Ioc (0 : ℝ) (B ω : ℝ),
          Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂volume =
        timeInt X l (B ω) ω := by
      have hsubp := timeIntPath_sub_eq (X ω) l K (s := 0) (t := B ω) (show (0:ℝ≥0) ≤ K from bot_le) (hBK ω) (show (0:ℝ≥0) ≤ B ω from bot_le)
      rw [timeInt_eq_path ω l]
      have hzero : timeIntPath (X ω) l 0 = 0 := by
        dsimp only [timeIntPath]
        rw [show Set.Ioc (0 : ℝ) ((0 : ℝ≥0) : ℝ) = ∅ by ext x; simp]
        simp
      have hIntEq : ∫ s in Set.Ioc (0 : ℝ) (B ω : ℝ),
            Real.exp (-l * DLoc.eval s.toNNReal (X ω)) ∂volume =
          timeIntPath (X ω) l (B ω) := by
        rw [hsubp, hzero, zero_add]
        congr 1
      exact hIntEq
    have hvolT : volume T = ENNReal.ofReal (volume.real T) := by
      rw [measureReal_def]; exact (ENNReal.ofReal_toReal hT_fin).symm
    have hreal_le : volume.real T ≤ timeInt X l (B ω) ω / C := by
      have hchain : C * volume.real T ≤ timeInt X l (B ω) ω := h1.trans (h2.trans (le_of_eq h3))
      rw [le_div_iff₀ hCpos]
      calc volume.real T * C = C * volume.real T := by ring
        _ ≤ _ := hchain
    calc
      volume (Sset ω) ≤ volume T := hvolS_le
      _ = ENNReal.ofReal (volume.real T) := hvolT
      _ ≤ ENNReal.ofReal (timeInt X l (B ω) ω / C) := ENNReal.ofReal_le_ofReal hreal_le
  let Dfun : Ω → ℝ := fun ω => timeInt X l (B ω) ω / C
  have hE1 : ∫⁻ ω, volume (Sset ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (Dfun ω) ∂P :=
    lintegral_mono_ae hvol_le
  have hB_int : Integrable (fun ω => timeInt X l (B ω) ω) P :=
    integrable_timeInt_Tcap hX hl.le b K
  have hDfun_int : Integrable Dfun P := hB_int.div_const C
  have hDfun_nonneg : ∀ ω, 0 ≤ Dfun ω := fun ω =>
    div_nonneg (timeInt_nonneg ω l (B ω)) (le_of_lt hCpos)
  have hlinD : ∫⁻ ω, ENNReal.ofReal (Dfun ω) ∂P = ENNReal.ofReal (∫ ω, Dfun ω ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hDfun_int (Eventually.of_forall hDfun_nonneg)).symm
  have hDfun_int_eq : ∫ ω, Dfun ω ∂P = (∫ ω, timeInt X l (B ω) ω ∂P) / C := by
    dsimp only [Dfun]
    rw [integral_div]
  have hZb_int : Integrable (fun ω => Real.exp (-l * DLoc.eval (B ω) (X ω))) P :=
    integrable_Z_Tcap hT hX hl hb.le K
  have hOSb : ∫ ω, (Real.exp (-l * DLoc.eval (B ω) (X ω)) -
      T.psi l * timeInt X l (B ω) ω) ∂P = 1 := by
    simpa only [compensatedExp] using optional_stopping_compensated hX hl hψ b K
  have hOSb' : ∫ ω, Real.exp (-l * DLoc.eval (B ω) (X ω)) ∂P -
      T.psi l * ∫ ω, timeInt X l (B ω) ω ∂P = 1 := by
    rw [← hOSb]
    rw [integral_sub hZb_int (hB_int.const_mul (T.psi l)), integral_const_mul]
  have hZb_le : ∫ ω, Real.exp (-l * DLoc.eval (B ω) (X ω)) ∂P ≤ Real.exp (l * b) := by
    have hbound : ∀ᵐ ω ∂P,
        Real.exp (-l * DLoc.eval (B ω) (X ω)) ≤ Real.exp (l * b) := by
      filter_upwards [hgood] with ω hgood
      apply Real.exp_le_exp.mpr
      have hge := eval_ge_neg_Tcap (X ω) hgood.2 hgood.1 hb.le (K := K)
      dsimp only [B]
      nlinarith [hl, hge]
    have hmono := integral_mono_ae hZb_int (integrable_const _) hbound
    simpa using hmono
  have hIdiff_le : ∫ ω, timeInt X l (B ω) ω ∂P ≤ (Real.exp (l * b) - 1) / T.psi l := by
    have hmul : T.psi l * ∫ ω, timeInt X l (B ω) ω ∂P =
        ∫ ω, Real.exp (-l * DLoc.eval (B ω) (X ω)) ∂P - 1 := by linarith [hOSb']
    have hle : T.psi l * ∫ ω, timeInt X l (B ω) ω ∂P ≤ Real.exp (l * b) - 1 := by
      rw [hmul]; linarith [hZb_le]
    have hcomm : (∫ ω, timeInt X l (B ω) ω ∂P) * T.psi l ≤ Real.exp (l * b) - 1 := by
      simpa only [mul_comm] using hle
    exact (le_div_iff₀ hψ).mpr hcomm
  have hD_bound : ∫ ω, Dfun ω ∂P ≤
      (Real.exp (l * x) * (Real.exp (l * b) - 1) / T.psi l) := by
    rw [hDfun_int_eq]
    calc (∫ ω, timeInt X l (B ω) ω ∂P) / C
        ≤ ((Real.exp (l * b) - 1) / T.psi l) / C :=
          div_le_div_of_nonneg_right hIdiff_le hCpos.le
      _ = Real.exp (l * x) * (Real.exp (l * b) - 1) / T.psi l := by
          dsimp only [C]
          have hCinv : (Real.exp (-l * x))⁻¹ = Real.exp (l * x) := by
            rw [show -l * x = -(l * x) by ring, Real.exp_neg, inv_inv]
          rw [div_eq_mul_inv, div_eq_mul_inv, hCinv]
          ring
  have hcoef_nonneg : 0 ≤ Real.exp (l * x) * (Real.exp (l * b) - 1) / T.psi l := by
    apply div_nonneg
    · apply mul_nonneg (Real.exp_pos _).le
      apply sub_nonneg.mpr
      apply Real.one_le_exp_iff.mpr
      nlinarith [hl, hb]
    · exact hψ.le
  calc
    ∫⁻ ω, volume (Sset ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (Dfun ω) ∂P := hE1
    _ = ENNReal.ofReal (∫ ω, Dfun ω ∂P) := hlinD
    _ ≤ ENNReal.ofReal (Real.exp (l * x) * (Real.exp (l * b) - 1) / T.psi l) :=
        ENNReal.ofReal_le_ofReal hD_bound

end LevyMaps
