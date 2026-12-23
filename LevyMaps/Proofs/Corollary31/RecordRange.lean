module

public import LevyMaps.Statements.Corollary31Definitions
public import LevyMaps.Proofs.Levy.FirstPassage
public import LevyMaps.Proofs.Levy.Markov
public import LevyMaps.Proofs.Levy.Maximal
public import LevyMaps.Proofs.Levy.Record
public import LevyMaps.Proofs.Levy.Reversal
public import LevyMaps.Proofs.Theorem11.Stable
public import LevyMaps.Proofs.Theorem12.BridgeLocal
public import LevyMaps.Proofs.Theorem62.BridgeLaw
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The range of the running supremum of the stable process with drift
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal unitInterval BigOperators Classical

namespace Cor31

/-! ### Auxiliary path functionals -/

/-- `stableDriftTriple` is admissible whenever the stable triple is. -/
private lemma stableDriftTriple_admissible {α ϑ : ℝ} (hα : 1 < α ∧ α < 2) :
    (stableDriftTriple α ϑ).Admissible := by
  obtain ⟨h1, h2, h3, h4⟩ := stableTriple_admissible hα
  exact ⟨h1, h2, h3, h4⟩

/-- The Laplace exponent of `stableDriftTriple α ϑ`. -/
private lemma stableDriftTriple_psi {α ϑ : ℝ} (hα : 1 < α ∧ α < 2) {l : ℝ} (hl : 0 ≤ l) :
    (stableDriftTriple α ϑ).psi l = l ^ α + ϑ * l := by
  have h0 := stableTriple_psi hα hl
  change LaplaceExponent.tripletExponent (stableTriple α).π (-ϑ) 0 l = l ^ α + ϑ * l
  have hd := LaplaceExponent.tripletExponent_add_drift (stableTriple α).π 0 (-ϑ) 0 l
  have h0' : LaplaceExponent.tripletExponent (stableTriple α).π 0 0 l = l ^ α := h0
  rw [show -ϑ = 0 + (-ϑ) by ring, hd, h0']
  ring

/-- The path `t ↦ -f t`. -/
private noncomputable def negPath (f : DLoc) : DLoc :=
  ⟨fun t => -f.1 t, by
    have h : IsCadlag ((fun x : ℝ => -x) ∘ f.1) :=
      f.2.continuous_comp (g := fun x : ℝ => -x) continuous_neg
    simpa [Function.comp_def] using h⟩

@[simp] private lemma eval_negPath (t : ℝ≥0) (f : DLoc) :
    DLoc.eval t (negPath f) = -DLoc.eval t f := rfl

private lemma measurable_negPath : Measurable negPath := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap negPath (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
    (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance)
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  have hcomp : (DLoc.eval t ∘ negPath) = (fun x : ℝ => -x) ∘ DLoc.eval t := by
    funext f
    rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact le_trans (MeasurableSpace.comap_mono measurable_neg.comap_le)
    (le_iSup_of_le t le_rfl)

/-- A symmetric supremum on `[0, h]`: `sup_{t ≤ h} |f t|`. -/
private noncomputable def absSup (h : ℝ≥0) (f : DLoc) : ℝ :=
  max (runSup f h) (runSup (negPath f) h)

private lemma measurable_absSup (h : ℝ≥0) : Measurable (fun f : DLoc => absSup h f) :=
  (BridgeLocal.measurable_runSup_eval h).max
    ((BridgeLocal.measurable_runSup_eval h).comp measurable_negPath)

private lemma absSup_nonneg (h : ℝ≥0) (f : DLoc) : 0 ≤ absSup h f := by
  have h1 : DLoc.eval 0 f ≤ runSup f h := BridgeLocal.eval_le_runSup_fun f bot_le
  have h2 : DLoc.eval 0 (negPath f) ≤ runSup (negPath f) h :=
    BridgeLocal.eval_le_runSup_fun (negPath f) bot_le
  rw [eval_negPath] at h2
  have hmem : |DLoc.eval 0 f| ≤ absSup h f := by
    rw [abs_le]
    unfold absSup
    constructor
    · linarith [le_max_right (runSup f h) (runSup (negPath f) h), h2]
    · linarith [le_max_left (runSup f h) (runSup (negPath f) h), h1]
  exact le_trans (abs_nonneg _) hmem

private lemma eval_abs_le_absSup {h : ℝ≥0} {f : DLoc} {t : ℝ≥0} (ht : t ≤ h) :
    |DLoc.eval t f| ≤ absSup h f := by
  have h1 : DLoc.eval t f ≤ runSup f h := BridgeLocal.eval_le_runSup_fun f ht
  have h2 : DLoc.eval t (negPath f) ≤ runSup (negPath f) h :=
    BridgeLocal.eval_le_runSup_fun (negPath f) ht
  rw [eval_negPath] at h2
  have hle1 : DLoc.eval t f ≤ absSup h f := le_trans h1 (le_max_left _ _)
  have hle2 : -DLoc.eval t f ≤ absSup h f := le_trans h2 (le_max_right _ _)
  rw [abs_le]
  exact ⟨by linarith, hle1⟩

private lemma absSup_le_of_abs_le {h : ℝ≥0} {f : DLoc} {B : ℝ}
    (hB : ∀ t ≤ h, |DLoc.eval t f| ≤ B) : absSup h f ≤ B := by
  unfold absSup
  apply max_le
  · unfold runSup
    apply csSup_le
    · exact ⟨DLoc.eval 0 f, 0, ⟨bot_le, bot_le⟩, rfl⟩
    · rintro y ⟨t, ht, rfl⟩
      exact le_trans (le_abs_self _) (hB t ht.2)
  · unfold runSup
    apply csSup_le
    · exact ⟨DLoc.eval 0 (negPath f), 0, ⟨bot_le, bot_le⟩, rfl⟩
    · rintro y ⟨t, ht, rfl⟩
      dsimp only
      rw [eval_negPath]
      exact le_trans (neg_le_abs _) (hB t ht.2)

private lemma absSup_mono_time {h₁ h₂ : ℝ≥0} (hh : h₁ ≤ h₂) (f : DLoc) :
    absSup h₁ f ≤ absSup h₂ f := by
  unfold absSup
  exact max_le_max (BridgeLocal.runSup_monotone_fun f hh)
    (BridgeLocal.runSup_monotone_fun (negPath f) hh)

private lemma lt_absSup_exists {h : ℝ≥0} {f : DLoc} {x : ℝ} (hx : x < absSup h f) :
    ∃ t ≤ h, x < |DLoc.eval t f| := by
  unfold absSup at hx
  rcases lt_max_iff.mp hx with hx1 | hx2
  · have hne : ((fun t => DLoc.eval t f) '' Icc 0 h).Nonempty :=
      ⟨DLoc.eval 0 f, 0, ⟨bot_le, bot_le⟩, rfl⟩
    obtain ⟨y, hy, hxy⟩ := lt_csSup_iff (BridgeLocal.bddAbove_image_eval f h) hne |>.mp hx1
    obtain ⟨t, ht, rfl⟩ := hy
    refine ⟨t, ht.2, ?_⟩
    rcases le_or_gt 0 x with hx0 | hxneg
    · exact lt_of_lt_of_le hxy (le_abs_self _)
    · exact lt_of_lt_of_le hxneg (abs_nonneg _)
  · have hne : ((fun t => DLoc.eval t (negPath f)) '' Icc 0 h).Nonempty :=
      ⟨DLoc.eval 0 (negPath f), 0, ⟨bot_le, bot_le⟩, rfl⟩
    obtain ⟨y, hy, hxy⟩ := lt_csSup_iff (BridgeLocal.bddAbove_image_eval (negPath f) h) hne |>.mp hx2
    obtain ⟨t, ht, rfl⟩ := hy
    refine ⟨t, ht.2, ?_⟩
    simp only [eval_negPath] at hxy
    rcases le_or_gt 0 x with hx0 | hxneg
    · exact lt_of_lt_of_le hxy (neg_le_abs _)
    · exact lt_of_lt_of_le hxneg (abs_nonneg _)

/-- Rational-time representation of `runSup`. -/
private lemma runSup_eq_iSup_rat (f : DLoc) (t : ℝ≥0) :
    runSup f t = ⨆ q : ℚ, (if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) then
      DLoc.eval (Real.toNNReal q) f else DLoc.eval t f) := by
  let h : ℚ → ℝ := fun q =>
    if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) then DLoc.eval (Real.toNNReal q) f else DLoc.eval t f
  have hbdd : BddAbove (range h) := by
    obtain ⟨B, hB⟩ := BridgeLocal.bddAbove_image_eval f t
    refine ⟨B, ?_⟩
    rintro y ⟨q, rfl⟩
    dsimp only [h]
    split_ifs with hq
    · exact hB ⟨Real.toNNReal q, ⟨bot_le, by
        rw [← NNReal.coe_le_coe]
        rw [Real.coe_toNNReal _ hq.1]
        exact hq.2⟩, rfl⟩
    · exact hB ⟨t, ⟨bot_le, le_rfl⟩, rfl⟩
  apply le_antisymm
  · apply csSup_le
    · exact ⟨DLoc.eval 0 f, 0, ⟨bot_le, bot_le⟩, rfl⟩
    · rintro y ⟨u, hu, rfl⟩
      by_cases hut : u = t
      · obtain ⟨q, hq⟩ := exists_rat_gt (u : ℝ)
        have hq' : ¬ (0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ)) := by
          intro hcon
          exact not_le.mpr hq (hut ▸ hcon.2)
        have hterm : h q = DLoc.eval u f := by
          dsimp only [h]
          rw [ite_eq_right hq', hut]
        change DLoc.eval u f ≤ ⨆ q : ℚ, h q
        rw [← hterm]
        exact le_ciSup hbdd q
      · have hut' : (u : ℝ) < (t : ℝ) := by
          exact_mod_cast lt_of_le_of_ne hu.2 hut
        apply le_of_forall_lt
        intro c hc
        have hcont := f.2.isRightContinuous u
        have hev : ∀ᶠ s : ℝ≥0 in 𝓝[>] u, c < DLoc.eval s f :=
          hcont.eventually (isOpen_Ioi.mem_nhds hc)
        have hset : {s : ℝ≥0 | c < DLoc.eval s f} ∈ 𝓝[>] u := hev
        rw [(nhdsGT_basis u).mem_iff] at hset
        obtain ⟨b, hub, hb⟩ := hset
        have hmin : (u : ℝ) < min (t : ℝ) (b : ℝ) := lt_min hut' hub
        obtain ⟨q, hqu, hqb⟩ := exists_rat_btwn hmin
        have hq_ge0 : 0 ≤ (q : ℝ) := le_trans (NNReal.coe_nonneg u) hqu.le
        have hq_le_t : (q : ℝ) ≤ (t : ℝ) := le_of_lt (lt_of_lt_of_le hqb (min_le_left _ _))
        have hq_lt_b : (q : ℝ) < (b : ℝ) := lt_of_lt_of_le hqb (min_le_right _ _)
        have hcond : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) := ⟨hq_ge0, hq_le_t⟩
        have hterm : h q = DLoc.eval (Real.toNNReal q) f := by
          dsimp only [h]
          rw [ite_eq_left hcond]
        have hq_gt : u < Real.toNNReal q := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq_ge0]
          exact hqu
        have hq_lt_b' : (Real.toNNReal q : ℝ≥0) < b := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq_ge0]
          exact hq_lt_b
        have hval : c < DLoc.eval (Real.toNNReal q) f := hb ⟨hq_gt, hq_lt_b'⟩
        have hgoal : DLoc.eval (Real.toNNReal q) f ≤ ⨆ q : ℚ, h q := by
          rw [← hterm]
          exact le_ciSup hbdd q
        exact hval.trans_le hgoal
  · apply ciSup_le
    intro q
    split_ifs with hq
    · exact BridgeLocal.eval_le_runSup_fun f (by
        rw [← NNReal.coe_le_coe]
        rw [Real.coe_toNNReal _ hq.1]
        exact hq.2)
    · exact BridgeLocal.eval_le_runSup_fun f le_rfl

/-- Evaluations at times `≤ t` are measurable for the raw filtration at `t`. -/
private lemma measurable_eval_rawFiltration {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[DLoc.rawFiltration t] (DLoc.eval s) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (DLoc.eval s) inferInstance ≤
    ⨆ r ≤ t, MeasurableSpace.comap (DLoc.eval r) inferInstance
  exact le_iSup_of_le s (le_iSup_of_le hst le_rfl)

private lemma eval_shift_eq (a u : ℝ≥0) (f : DLoc) :
    DLoc.eval u (DLoc.shift a f) = DLoc.eval (a + u) f - DLoc.eval a f := rfl

/-- `runSup` at a fixed time is measurable for the raw filtration. -/
private lemma measurable_runSup_rawFiltration (t : ℝ≥0) :
    Measurable[DLoc.rawFiltration t] (fun f : DLoc => runSup f t) := by
  have hfun : (fun f : DLoc => runSup f t) = fun f => ⨆ q : ℚ,
      (if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) then
        DLoc.eval (Real.toNNReal q) f else DLoc.eval t f) := by
    funext f
    exact runSup_eq_iSup_rat f t
  rw [hfun]
  apply Measurable.iSup
  intro q
  by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ)
  · simp only [ite_eq_left hq]
    exact measurable_eval_rawFiltration (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq.1]
      exact hq.2)
  · simp only [ite_eq_right hq]
    exact measurable_eval_rawFiltration le_rfl

/-- `runSup` of a shifted path is measurable for the raw filtration at a later time. -/
private lemma measurable_runSup_shift_rawFiltration {a t s : ℝ≥0} (h : a + t ≤ s) :
    Measurable[DLoc.rawFiltration s] (fun f : DLoc => runSup (DLoc.shift a f) t) := by
  have hfun : (fun f : DLoc => runSup (DLoc.shift a f) t) = fun f => ⨆ q : ℚ,
      (if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) then
        DLoc.eval (Real.toNNReal q) (DLoc.shift a f) else DLoc.eval t (DLoc.shift a f)) := by
    funext f
    exact runSup_eq_iSup_rat (DLoc.shift a f) t
  rw [hfun]
  apply Measurable.iSup
  intro q
  have ha : a ≤ s := le_trans (le_add_of_nonneg_right bot_le) h
  by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ)
  · simp only [ite_eq_left hq]
    have heq : (fun f : DLoc => DLoc.eval (Real.toNNReal q) (DLoc.shift a f)) =
        fun f => DLoc.eval (a + Real.toNNReal q) f - DLoc.eval a f := by
      funext f
      exact eval_shift_eq a _ f
    rw [heq]
    have hu : a + Real.toNNReal q ≤ s := by
      have hq' : (Real.toNNReal q : ℝ≥0) ≤ t := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq.1]
        exact hq.2
      exact le_trans (add_le_add (le_refl a) hq') h
    exact (measurable_eval_rawFiltration hu).sub (measurable_eval_rawFiltration ha)
  · simp only [ite_eq_right hq]
    have heq : (fun f : DLoc => DLoc.eval t (DLoc.shift a f)) =
        fun f => DLoc.eval (a + t) f - DLoc.eval a f := by
      funext f
      exact eval_shift_eq a t f
    rw [heq]
    exact (measurable_eval_rawFiltration h).sub (measurable_eval_rawFiltration ha)

/-- `absSup` at time `h` is measurable for the raw filtration at any later time. -/
private lemma measurable_absSup_rawFiltration {s h : ℝ≥0} (hh : h ≤ s) :
    Measurable[DLoc.rawFiltration s] (fun f : DLoc => absSup h f) := by
  have h1 : Measurable[DLoc.rawFiltration s] (fun f : DLoc => runSup f h) :=
    (measurable_runSup_rawFiltration h).mono (DLoc.rawFiltration.mono hh) le_rfl
  have h2 : Measurable[DLoc.rawFiltration s] (fun f : DLoc => runSup (negPath f) h) := by
    have hfun : (fun f : DLoc => runSup (negPath f) h) = fun f => ⨆ q : ℚ,
        (if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (h : ℝ) then
          DLoc.eval (Real.toNNReal q) (negPath f) else DLoc.eval h (negPath f)) := by
      funext f
      exact runSup_eq_iSup_rat (negPath f) h
    rw [hfun]
    apply Measurable.iSup
    intro q
    by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (h : ℝ)
    · simp only [ite_eq_left hq]
      have heq : (fun f : DLoc => DLoc.eval (Real.toNNReal q) (negPath f)) =
          fun f => -DLoc.eval (Real.toNNReal q) f := by
        funext f
        rw [eval_negPath]
      rw [heq]
      have hu : Real.toNNReal q ≤ s := by
        have hq' : (Real.toNNReal q : ℝ≥0) ≤ h := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq.1]
          exact hq.2
        exact le_trans hq' hh
      exact (measurable_eval_rawFiltration hu).neg
    · simp only [ite_eq_right hq]
      have heq : (fun f : DLoc => DLoc.eval h (negPath f)) =
          fun f => -DLoc.eval h f := by
        funext f
        rw [eval_negPath]
      rw [heq]
      exact (measurable_eval_rawFiltration hh).neg
  exact h1.max h2


/-- Layer-cake bound from a power tail. -/
private lemma lintegral_ofReal_le_rpow_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α c : ℝ} (hα : 1 < α) (hc : 0 ≤ c) {f : Ω → ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hfm : Measurable f)
    (htail : ∀ x : ℝ, 0 < x → P {ω | x < f ω} ≤ ENNReal.ofReal (c * x ^ (-α))) :
    ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤
      ENNReal.ofReal (c ^ (1 / α) * (α / (α - 1))) := by
  have hαpos : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  by_cases hc0 : c = 0
  · subst c
    have hzero : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), P {ω | x < f ω} = 0 := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      have h := htail x hx
      simp only [zero_mul, ENNReal.ofReal_zero] at h
      exact le_antisymm h bot_le
    have hle := lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hf0) hfm.aemeasurable
    rw [hle, lintegral_congr_ae hzero, lintegral_zero]
    simp
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    let a : ℝ := c ^ (1 / α)
    have hapos : 0 < a := Real.rpow_pos_of_pos hcpos _
    have hca : c = a ^ α := by
      dsimp only [a]
      rw [← Real.rpow_mul hcpos.le]
      have : (1 / α) * α = 1 := by field_simp [hαpos.ne']
      rw [this, Real.rpow_one]
    have hle := lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hf0) hfm.aemeasurable
    rw [hle]
    have hpoint : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
        P {ω | x < f ω} ≤ ENNReal.ofReal (min 1 (c * x ^ (-α))) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      have h1 : P {ω | x < f ω} ≤ 1 := prob_le_one
      have h2 : P {ω | x < f ω} ≤ ENNReal.ofReal (c * x ^ (-α)) := htail x hx
      have hmin : ENNReal.ofReal (min 1 (c * x ^ (-α))) =
          min 1 (ENNReal.ofReal (c * x ^ (-α))) := by
        rw [ENNReal.ofReal_min]
        simp
      rw [hmin]
      exact le_min h1 h2
    have hsplit : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := by
      ext x
      simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro hx
        by_cases hxa : x ≤ a
        · exact Or.inl ⟨hx, hxa⟩
        · exact Or.inr (lt_of_not_ge hxa)
      · rintro (h | h)
        · exact h.1
        · exact lt_trans hapos h
    calc
      ∫⁻ x in Ioi (0 : ℝ), P {ω | x < f ω}
          ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (c * x ^ (-α))) :=
            lintegral_mono_ae hpoint
      _ ≤ (∫⁻ x in Ioc (0 : ℝ) a, (1 : ℝ≥0∞)) +
            ∫⁻ x in Ioi a, ENNReal.ofReal (c * x ^ (-α)) := by
            rw [hsplit]
            refine le_trans (lintegral_union_le _ (Ioc (0 : ℝ) a) (Ioi a)) ?_
            apply add_le_add
            · apply lintegral_mono
              intro x
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
            · apply lintegral_mono
              intro x
              exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal a +
            ENNReal.ofReal (∫ x in Ioi a, c * x ^ (-α)) := by
            congr 1
            · rw [setLIntegral_const, one_mul, Real.volume_Ioc]
              simp
            · rw [← ofReal_integral_eq_lintegral_ofReal]
              · have h := Integrable.smul c
                  (integrableOn_Ioi_rpow_of_lt (a := -α) (by linarith : -α < -1) hapos)
                simpa [Pi.smul_def] using h
              · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                exact mul_nonneg hcpos.le (Real.rpow_nonneg (le_of_lt (lt_trans hapos hx)) _)
      _ = ENNReal.ofReal (a * (α / (α - 1))) := by
            have hint : ∫ x in Ioi a, c * x ^ (-α) = a / (α - 1) := by
              have hint1 : ∫ x in Ioi a, c * x ^ (-α) = c * ∫ x in Ioi a, x ^ (-α) := by
                rw [integral_const_mul]
              have hint2 : ∫ x in Ioi a, x ^ (-α) = a ^ (1 - α) / (α - 1) := by
                rw [integral_Ioi_rpow_of_lt (by linarith : -α < -1) hapos]
                rw [show -α + 1 = 1 - α by ring]
                have hne : (1 - α) ≠ 0 := by linarith
                field_simp [hne]
                ring
              rw [hint1, hint2]
              have hpow : c * a ^ (1 - α) = a := by
                rw [hca]
                have hsum : α + (1 - α) = 1 := by ring
                rw [← Real.rpow_add hapos, hsum, Real.rpow_one]
              rw [mul_div_assoc', hpow]
            rw [hint, ← ENNReal.ofReal_add hapos.le (div_nonneg hapos.le hα1.le)]
            congr 1
            field_simp [hα1.ne']
            ring
      _ = ENNReal.ofReal (c ^ (1 / α) * (α / (α - 1))) := rfl

/-- Adding a zero-drift linear perturbation to a stable process with drift gives the stable process. -/
private lemma isLevyProcess_addLinear_stableTriple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → DLoc} {α ϑ : ℝ} (_hα : 1 < α ∧ α < 2)
    (hX : IsLevyProcess (stableDriftTriple α ϑ) X P) :
    IsLevyProcess (stableTriple α) (fun ω => DLoc.addLinear ϑ (X ω)) P := by
  have h := hX.addLinear ϑ
  have hT : { stableDriftTriple α ϑ with d := (stableDriftTriple α ϑ).d + ϑ } =
      (stableTriple α : LevyTriple) := by
    change LevyTriple.mk ((stableDriftTriple α ϑ).d + ϑ) (stableTriple α).β (stableTriple α).π =
      LevyTriple.mk (stableTriple α).d (stableTriple α).β (stableTriple α).π
    rw [LevyTriple.mk.injEq]
    refine ⟨?_, rfl, rfl⟩
    simp [stableDriftTriple, stableTriple]
  rw [hT] at h
  exact h

/-- First moment bound for the symmetric supremum on a short interval. -/
private lemma exists_absSup_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → DLoc} {α ϑ : ℝ} (hα : 1 < α ∧ α < 2)
    (hX : IsLevyProcess (stableDriftTriple α ϑ) X P) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ≥0, 0 < h → h ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (absSup h (X ω)) ∂P ≤
        ENNReal.ofReal (K * (h : ℝ) ^ (1 / α)) := by
  obtain ⟨C, hCpos, hC⟩ := exists_measure_sup_le P
  let X0 : Ω → DLoc := fun ω => DLoc.addLinear ϑ (X ω)
  have hX0 : IsLevyProcess (stableTriple α) X0 P :=
    isLevyProcess_addLinear_stableTriple hα hX
  have hT0 : (stableTriple α).Admissible := stableTriple_admissible hα
  have htail0 : ∀ h : ℝ≥0, 0 < h → ∀ x : ℝ, 0 < x →
      P {ω | x < absSup h (X0 ω)} ≤ ENNReal.ofReal (C * (h : ℝ) * x ^ (-α)) := by
    intro h hh x hx
    have hsub : {ω | x < absSup h (X0 ω)} ⊆ {ω | ∃ s ≤ h, x < |DLoc.eval s (X0 ω)|} := by
      intro ω hω
      obtain ⟨s, hs, hxs⟩ := lt_absSup_exists hω
      exact ⟨s, hs, hxs⟩
    refine le_trans (measure_mono hsub) ?_
    have h := hC hT0 hX0 h hx
    have hpsi : (stableTriple α).psi x⁻¹ = (x⁻¹) ^ α := stableTriple_psi hα (inv_nonneg.mpr hx.le)
    have hd0 : 2 * max (stableTriple α).d 0 * x⁻¹ = 0 := by simp [stableTriple]
    have hpoweq : (x⁻¹) ^ α = x ^ (-α) := by
      rw [Real.inv_rpow hx.le, Real.rpow_neg hx.le]
    rw [hpsi, hd0, zero_add, hpoweq] at h
    simpa only [mul_assoc] using h
  have hint0 : ∀ h : ℝ≥0, 0 < h →
      ∫⁻ ω, ENNReal.ofReal (absSup h (X0 ω)) ∂P ≤
        ENNReal.ofReal (C ^ (1 / α) * (α / (α - 1)) * (h : ℝ) ^ (1 / α)) := by
    intro h hh
    have hc : 0 ≤ C * (h : ℝ) := mul_nonneg hCpos.le hh.le
    have hf0 : ∀ ω, 0 ≤ absSup h (X0 ω) := fun ω => absSup_nonneg h _
    have hfm : Measurable (fun ω => absSup h (X0 ω)) :=
      (measurable_absSup h).comp hX0.measurable
    have hineq := lintegral_ofReal_le_rpow_tail hα.1 hc hf0 hfm (htail0 h hh)
    have hpow : (C * (h : ℝ)) ^ (1 / α) = C ^ (1 / α) * (h : ℝ) ^ (1 / α) :=
      Real.mul_rpow (z := 1 / α) hCpos.le hh.le
    calc
      ∫⁻ ω, ENNReal.ofReal (absSup h (X0 ω)) ∂P
          ≤ ENNReal.ofReal ((C * (h : ℝ)) ^ (1 / α) * (α / (α - 1))) := hineq
      _ = ENNReal.ofReal (C ^ (1 / α) * (h : ℝ) ^ (1 / α) * (α / (α - 1))) := by
            rw [hpow]
      _ = ENNReal.ofReal (C ^ (1 / α) * (α / (α - 1)) * (h : ℝ) ^ (1 / α)) := by
            congr 1
            ring
  let K : ℝ := C ^ (1 / α) * (α / (α - 1)) + |ϑ|
  have hKpos : 0 < C ^ (1 / α) * (α / (α - 1)) + |ϑ| := by
    have h1 : 0 < C ^ (1 / α) := Real.rpow_pos_of_pos hCpos _
    have h2 : 0 < α / (α - 1) := div_pos (by linarith) (by linarith)
    have h3 : 0 < C ^ (1 / α) * (α / (α - 1)) := mul_pos h1 h2
    exact add_pos_of_pos_of_nonneg h3 (abs_nonneg ϑ)
  refine ⟨K, hKpos, ?_⟩
  intro h hh hh1
  have hh_le_pow : (h : ℝ) ≤ (h : ℝ) ^ (1 / α) := by
    have hlt : 1 / α ≤ 1 := le_of_lt (by
      rw [div_lt_one (by linarith [hα.1])]
      exact hα.1)
    have h := Real.rpow_le_rpow_of_exponent_ge hh hh1 hlt
    simpa using h
  have hboundX : ∀ ω, absSup h (X ω) ≤ absSup h (X0 ω) + |ϑ| * (h : ℝ) := by
    intro ω
    apply absSup_le_of_abs_le
    intro t ht
    have hXeq : DLoc.eval t (X ω) = DLoc.eval t (X0 ω) - ϑ * (t : ℝ) := by
      dsimp only [X0, DLoc.addLinear, DLoc.eval]
      ring
    rw [hXeq]
    have h1 := eval_abs_le_absSup ht (f := X0 ω)
    have htle : (t : ℝ) ≤ (h : ℝ) := by exact_mod_cast ht
    have h2 : |ϑ * (t : ℝ)| ≤ |ϑ| * (h : ℝ) := by
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg t)]
      exact mul_le_mul_of_nonneg_left htle (abs_nonneg ϑ)
    calc
      |DLoc.eval t (X0 ω) - ϑ * (t : ℝ)| ≤
          |DLoc.eval t (X0 ω)| + |ϑ * (t : ℝ)| := abs_sub _ _
      _ ≤ absSup h (X0 ω) + |ϑ| * (h : ℝ) := add_le_add h1 h2
  have hstep : ∫⁻ ω, ENNReal.ofReal (absSup h (X ω)) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (absSup h (X0 ω) + |ϑ| * (h : ℝ)) ∂P :=
    lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hboundX ω)
  have hsplit : ∫⁻ ω, ENNReal.ofReal (absSup h (X0 ω) + |ϑ| * (h : ℝ)) ∂P ≤
      (∫⁻ ω, ENNReal.ofReal (absSup h (X0 ω)) ∂P) +
        ENNReal.ofReal (|ϑ| * (h : ℝ) ^ (1 / α)) := by
    have hpt : ∀ ω, ENNReal.ofReal (absSup h (X0 ω) + |ϑ| * (h : ℝ)) ≤
        ENNReal.ofReal (absSup h (X0 ω)) + ENNReal.ofReal (|ϑ| * (h : ℝ) ^ (1 / α)) := by
      intro ω
      have hθ : |ϑ| * (h : ℝ) ≤ |ϑ| * (h : ℝ) ^ (1 / α) :=
        mul_le_mul_of_nonneg_left hh_le_pow (abs_nonneg ϑ)
      have hsum : absSup h (X0 ω) + |ϑ| * (h : ℝ) ≤
          absSup h (X0 ω) + |ϑ| * (h : ℝ) ^ (1 / α) := by linarith [hθ]
      exact le_trans (ENNReal.ofReal_le_ofReal hsum)
        (le_of_eq (ENNReal.ofReal_add (absSup_nonneg h (X0 ω))
          (mul_nonneg (abs_nonneg ϑ) (Real.rpow_nonneg hh.le _))))
    calc
      ∫⁻ ω, ENNReal.ofReal (absSup h (X0 ω) + |ϑ| * (h : ℝ)) ∂P
          ≤ ∫⁻ ω, (ENNReal.ofReal (absSup h (X0 ω)) +
              ENNReal.ofReal (|ϑ| * (h : ℝ) ^ (1 / α))) ∂P := lintegral_mono hpt
      _ = (∫⁻ ω, ENNReal.ofReal (absSup h (X0 ω)) ∂P) +
            ENNReal.ofReal (|ϑ| * (h : ℝ) ^ (1 / α)) := by
          have hf : Measurable (fun ω : Ω => ENNReal.ofReal (absSup h (X0 ω))) :=
            ENNReal.measurable_ofReal.comp ((measurable_absSup h).comp hX0.measurable)
          rw [lintegral_add_left hf]
          simp
  have hfinal : ∫⁻ ω, ENNReal.ofReal (absSup h (X ω)) ∂P ≤
      ENNReal.ofReal (K * (h : ℝ) ^ (1 / α)) := by
    calc
      ∫⁻ ω, ENNReal.ofReal (absSup h (X ω)) ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal (absSup h (X0 ω) + |ϑ| * (h : ℝ)) ∂P := hstep
      _ ≤ (∫⁻ ω, ENNReal.ofReal (absSup h (X0 ω)) ∂P) +
            ENNReal.ofReal (|ϑ| * (h : ℝ) ^ (1 / α)) := hsplit
      _ ≤ ENNReal.ofReal (C ^ (1 / α) * (α / (α - 1)) * (h : ℝ) ^ (1 / α)) +
            ENNReal.ofReal (|ϑ| * (h : ℝ) ^ (1 / α)) := add_le_add (hint0 h hh) le_rfl
      _ = ENNReal.ofReal (K * (h : ℝ) ^ (1 / α)) := by
          have hA : 0 ≤ C ^ (1 / α) * (α / (α - 1)) * (h : ℝ) ^ (1 / α) :=
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hCpos.le _)
              (div_nonneg (by linarith [hα.1]) (by linarith [hα.1]))) (Real.rpow_nonneg hh.le _)
          have hB : 0 ≤ |ϑ| * (h : ℝ) ^ (1 / α) :=
            mul_nonneg (abs_nonneg ϑ) (Real.rpow_nonneg hh.le _)
          rw [← ENNReal.ofReal_add (p := C ^ (1 / α) * (α / (α - 1)) * (h : ℝ) ^ (1 / α))
            (q := |ϑ| * (h : ℝ) ^ (1 / α)) hA hB]
          congr 1
          dsimp only [K]
          ring
  exact hfinal


/-- The drawdown `S_a - X_a` of a path. -/
private noncomputable def draw (a : ℝ≥0) (f : DLoc) : ℝ :=
  runSup f a - DLoc.eval a f

private lemma draw_nonneg (a : ℝ≥0) (f : DLoc) : 0 ≤ draw a f :=
  sub_nonneg.mpr (BridgeLocal.eval_le_runSup_fun f le_rfl)

private lemma neg_iInf_restrict_eq_runSup_neg (f : DLoc) (a : ℝ≥0) :
    - (⨅ u : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a f u) =
      runSup (negPath f) a := by
  rw [BridgeLocal.runSup_eq_iSup_restrict]
  have h1 : (fun u : Set.Icc (0 : ℝ) (a : ℝ) => DLoc.restrict a (negPath f) u) =
      fun u => -(DLoc.restrict a f u) := by
    funext u
    rfl
  rw [h1, ← sSup_range]
  have h3 : Set.range (fun u : Set.Icc (0 : ℝ) (a : ℝ) => -(DLoc.restrict a f u)) =
      Neg.neg '' Set.range (fun u : Set.Icc (0 : ℝ) (a : ℝ) => DLoc.restrict a f u) := by
    ext x
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨DLoc.restrict a f u, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
  rw [h3, Set.image_neg_eq_neg, Real.sSup_neg, sInf_range]

/-- Tail bound for the drawdown at time `a`, using reversal and the first-passage estimate. -/
private lemma measure_draw_lt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → DLoc} {α ϑ : ℝ} (hα : 1 < α ∧ α < 2)
    (hX : IsLevyProcess (stableDriftTriple α ϑ) X P)
    {l x : ℝ} (hl : 0 < l) (a : ℝ≥0) :
    P {ω | draw a (X ω) < x} ≤
      ENNReal.ofReal (l * x + Real.exp (-(stableDriftTriple α ϑ).psi l * (a : ℝ))) := by
  by_cases hx : x ≤ 0
  · have hempty : {ω | draw a (X ω) < x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      change draw a (X ω) < x at hω
      linarith [draw_nonneg a (X ω)]
    rw [hempty, measure_empty]
    exact bot_le
  · have hxpos : 0 < x := lt_of_not_ge hx
    have hT : (stableDriftTriple α ϑ).Admissible := stableDriftTriple_admissible hα
    have hjoint := IsLevyProcess.map_iSup_eq_map_iInf hT hX a
    let Dfun : Ω → ℝ := fun ω => draw a (X ω)
    let Nfun : Ω → ℝ := fun ω => runSup (negPath (X ω)) a
    let supf : Ω → ℝ := fun ω => ⨆ u : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) u
    have hsupf_meas : Measurable supf := by
      have heq : supf = fun ω => runSup (X ω) a := by
        funext ω
        exact (BridgeLocal.runSup_eq_iSup_restrict (X ω) a).symm
      rw [heq]
      exact (BridgeLocal.measurable_runSup_eval a).comp hX.measurable
    have heval_meas : Measurable (fun ω => DLoc.eval a (X ω)) :=
      (DLoc.measurable_eval a).comp hX.measurable
    have hN_meas : Measurable Nfun :=
      (BridgeLocal.measurable_runSup_eval a).comp (measurable_negPath.comp hX.measurable)
    have hD_meas : Measurable Dfun :=
      ((BridgeLocal.measurable_runSup_eval a).comp hX.measurable).sub heval_meas
    have hpairL_meas : Measurable
        (fun ω : Ω => (supf ω, supf ω - DLoc.eval a (X ω))) :=
      hsupf_meas.prodMk (hsupf_meas.sub heval_meas)
    have hpairR_meas : Measurable
        (fun ω : Ω => (DLoc.eval a (X ω) -
          (⨅ u : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) u),
          -(⨅ u : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) u))) := by
      have h0 : Measurable (fun ω : Ω =>
          -(⨅ u : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) u)) := by
        have heq : (fun ω : Ω => -(⨅ u : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) u)) =
            Nfun := by
          funext ω
          exact neg_iInf_restrict_eq_runSup_neg (X ω) a
        rw [heq]
        exact hN_meas
      have h1 : Measurable (fun ω : Ω =>
          DLoc.eval a (X ω) - (⨅ u : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) u)) := by
        have heq : (fun ω : Ω =>
            DLoc.eval a (X ω) - (⨅ u : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) u)) =
            fun ω => DLoc.eval a (X ω) + (-(⨅ u : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) u)) := by
          funext ω
          ring
        rw [heq]
        exact heval_meas.add h0
      exact h1.prodMk h0
    have hjoint' : P.map (fun ω : Ω => (supf ω, supf ω - DLoc.eval a (X ω))) =
        P.map (fun ω : Ω => (DLoc.eval a (X ω) -
          (⨅ u : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) u),
          -(⨅ u : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) u))) := by
      simpa [supf] using hjoint
    have h2 := congrArg (fun μ : Measure (ℝ × ℝ) => μ.map Prod.snd) hjoint'
    have hL : (P.map (fun ω : Ω => (supf ω, supf ω - DLoc.eval a (X ω)))).map Prod.snd =
        P.map (fun ω : Ω => supf ω - DLoc.eval a (X ω)) :=
      Measure.map_map measurable_snd hpairL_meas
    have hR : (P.map (fun ω : Ω => (DLoc.eval a (X ω) -
          (⨅ u : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) u),
          -(⨅ u : Set.Icc (0 : ℝ) (a : ℝ), DLoc.restrict a (X ω) u)))).map Prod.snd =
        P.map Nfun := by
      rw [Measure.map_map measurable_snd hpairR_meas]
      apply Measure.map_congr
      filter_upwards with ω
      exact neg_iInf_restrict_eq_runSup_neg (X ω) a
    rw [hL, hR] at h2
    have hL2 : P.map (fun ω : Ω => supf ω - DLoc.eval a (X ω)) = P.map Dfun := by
      apply Measure.map_congr
      filter_upwards with ω
      dsimp only [Dfun, draw, supf]
      rw [BridgeLocal.runSup_eq_iSup_restrict]
    rw [hL2] at h2
    have hDprob : P {ω | Dfun ω < x} = P {ω | Nfun ω < x} := by
      have h := congrArg (fun μ : Measure ℝ => μ (Iio x)) h2
      rw [Measure.map_apply hD_meas measurableSet_Iio,
        Measure.map_apply hN_meas measurableSet_Iio] at h
      simpa [Set.preimage] using h
    have hsub : {ω | Nfun ω < x} ⊆ {ω | ∀ s ≤ a, -x ≤ DLoc.eval s (X ω)} := by
      intro ω hω s hs
      have hle : DLoc.eval s (negPath (X ω)) ≤ runSup (negPath (X ω)) a :=
        BridgeLocal.eval_le_runSup_fun (negPath (X ω)) hs
      rw [eval_negPath] at hle
      have hlt : -DLoc.eval s (X ω) < x := lt_of_le_of_lt hle hω
      linarith
    have hrew : P {ω | draw a (X ω) < x} = P {ω | Dfun ω < x} := rfl
    rw [hrew, hDprob]
    by_cases hψ : 0 < (stableDriftTriple α ϑ).psi l
    · have hbase := measure_forall_ge_le hT hX hl hψ hxpos a
      refine le_trans (measure_mono hsub) (le_trans hbase ?_)
      apply ENNReal.ofReal_le_ofReal
      have hexp : 1 - Real.exp (-l * x) ≤ l * x := by
        have h := Real.add_one_le_exp (-l * x)
        linarith
      have hpos : 0 < Real.exp (-(stableDriftTriple α ϑ).psi l * (a : ℝ)) := Real.exp_pos _
      linarith
    · have hψle : (stableDriftTriple α ϑ).psi l ≤ 0 := le_of_not_gt hψ
      have hge1 : 1 ≤ l * x + Real.exp (-(stableDriftTriple α ϑ).psi l * (a : ℝ)) := by
        have harg : 0 ≤ -(stableDriftTriple α ϑ).psi l * (a : ℝ) :=
          mul_nonneg (by linarith) a.2
        have hexp : 1 ≤ Real.exp (-(stableDriftTriple α ϑ).psi l * (a : ℝ)) :=
          Real.one_le_exp harg
        have hlx : 0 ≤ l * x := mul_nonneg hl.le hxpos.le
        linarith
      calc
        P {ω | Nfun ω < x} ≤ 1 := prob_le_one
        _ = ENNReal.ofReal 1 := by simp
        _ ≤ ENNReal.ofReal (l * x + Real.exp (-(stableDriftTriple α ϑ).psi l * (a : ℝ))) :=
          ENNReal.ofReal_le_ofReal hge1


/-- The shifted process has the law of the original process. -/
private lemma map_shift_eq_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → DLoc} {T : LevyTriple} (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (a : ℝ≥0) :
    P.map (fun ω => DLoc.shift a (X ω)) = P.map X :=
  IsLevyProcess.map_eq hT (hX.shift a) hX

private lemma lintegral_absSup_shift_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → DLoc} {T : LevyTriple} (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (a h : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (absSup h (DLoc.shift a (X ω))) ∂P =
      ∫⁻ ω, ENNReal.ofReal (absSup h (X ω)) ∂P := by
  have hshift_meas : Measurable (fun ω : Ω => DLoc.shift a (X ω)) :=
    (DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id)).comp hX.measurable
  have hF : Measurable (fun f : DLoc => ENNReal.ofReal (absSup h f)) :=
    ENNReal.measurable_ofReal.comp (measurable_absSup h)
  have hlaw := map_shift_eq_map hT hX a
  calc
    ∫⁻ ω, ENNReal.ofReal (absSup h (DLoc.shift a (X ω))) ∂P =
        ∫⁻ f, ENNReal.ofReal (absSup h f) ∂(P.map (fun ω => DLoc.shift a (X ω))) :=
      (lintegral_map hF hshift_meas).symm
    _ = ∫⁻ f, ENNReal.ofReal (absSup h f) ∂(P.map X) := by rw [hlaw]
    _ = ∫⁻ ω, ENNReal.ofReal (absSup h (X ω)) ∂P :=
      lintegral_map hF hX.measurable

/-- Conditional probability that the drawdown is below the future symmetric supremum. -/
private lemma measure_draw_lt_absSup_shift_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → DLoc} {α ϑ : ℝ} (hα : 1 < α ∧ α < 2)
    (hX : IsLevyProcess (stableDriftTriple α ϑ) X P)
    {l : ℝ} (hl : 0 < l) {a : ℝ≥0} {h : ℝ≥0} {K : ℝ} (hK : 0 ≤ K)
    (hM : ∫⁻ ω, ENNReal.ofReal (absSup h (X ω)) ∂P ≤
      ENNReal.ofReal (K * (h : ℝ) ^ (1 / α))) :
    P {ω | draw a (X ω) < absSup h (DLoc.shift a (X ω))} ≤
      ENNReal.ofReal (l * (K * h ^ (1 / α)) +
        Real.exp (-(stableDriftTriple α ϑ).psi l * (a : ℝ))) := by
  have hT : (stableDriftTriple α ϑ).Admissible := stableDriftTriple_admissible hα
  let A : Ω → ℝ := fun ω => draw a (X ω)
  let Mfun : Ω → ℝ := fun ω => absSup h (DLoc.shift a (X ω))
  have hA_raw : Measurable[DLoc.rawFiltration a] (fun f : DLoc => draw a f) :=
    (measurable_runSup_rawFiltration a).sub (measurable_eval_rawFiltration le_rfl)
  have hA_comap : Measurable[MeasurableSpace.comap X (DLoc.rawFiltration a)] A := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap ((fun f : DLoc => draw a f) ∘ X) inferInstance ≤
      MeasurableSpace.comap X (DLoc.rawFiltration a)
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hA_raw.comap_le
  have hM_comap : Measurable[MeasurableSpace.comap (fun ω => DLoc.shift a (X ω)) inferInstance]
      Mfun := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap
        ((fun f : DLoc => absSup h f) ∘ (fun ω => DLoc.shift a (X ω))) inferInstance ≤
      MeasurableSpace.comap (fun ω => DLoc.shift a (X ω)) inferInstance
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_absSup h).comap_le
  have hIndep : IndepFun A Mfun P := by
    exact ProbabilityTheory.indep_of_indep_of_le (hX.indep_rawFiltration_shift a)
      (measurable_iff_comap_le.mp hA_comap) (measurable_iff_comap_le.mp hM_comap)
  have hA_meas : Measurable A := by
    rw [measurable_iff_comap_le]
    exact le_trans (measurable_iff_comap_le.mp hA_comap)
      (le_trans (MeasurableSpace.comap_mono (DLoc.rawFiltration.le a)) hX.measurable.comap_le)
  have hM_meas : Measurable Mfun :=
    (measurable_absSup h).comp
      ((DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id)).comp hX.measurable)
  have hprod : P.map (fun ω => (A ω, Mfun ω)) = (P.map A).prod (P.map Mfun) :=
    hIndep.map_prod_eq_prod_map_map hA_meas.aemeasurable hM_meas.aemeasurable
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  have hP_eq : P {ω | A ω < Mfun ω} = (P.map (fun ω => (A ω, Mfun ω))) S := by
    rw [Measure.map_apply (hA_meas.prodMk hM_meas) hS_meas]
    rfl
  have hprod_app : ((P.map A).prod (P.map Mfun)) S =
      ∫⁻ y, (P.map A) ((fun x => (x, y)) ⁻¹' S) ∂(P.map Mfun) :=
    Measure.prod_apply_symm hS_meas
  have hinner : ∀ y : ℝ, (P.map A) ((fun x => (x, y)) ⁻¹' S) =
      P {ω | A ω < y} := by
    intro y
    have hset : (fun x : ℝ => (x, y)) ⁻¹' S = Iio y := by
      ext x
      simp [S]
    rw [hset, Measure.map_apply hA_meas measurableSet_Iio]
    rfl
  have hsupp : ∀ᵐ y ∂(P.map Mfun), 0 ≤ y := by
    rw [ae_map_iff hM_meas.aemeasurable measurableSet_Ici]
    filter_upwards with ω
    exact absSup_nonneg h _
  let e : ℝ := Real.exp (-(stableDriftTriple α ϑ).psi l * (a : ℝ))
  have he_pos : 0 < e := Real.exp_pos _
  have hstep1 : P {ω | A ω < Mfun ω} ≤
      ∫⁻ y, ENNReal.ofReal (l * y + e) ∂(P.map Mfun) := by
    rw [hP_eq, hprod, hprod_app]
    apply lintegral_mono
    intro y
    dsimp only
    rw [hinner y]
    exact measure_draw_lt_le hα hX hl a
  have hstep2 : ∫⁻ y, ENNReal.ofReal (l * y + e) ∂(P.map Mfun) =
      ∫⁻ y, (ENNReal.ofReal l * ENNReal.ofReal y + ENNReal.ofReal e) ∂(P.map Mfun) := by
    apply lintegral_congr_ae
    filter_upwards [hsupp] with y hy
    have hly : 0 ≤ l * y := mul_nonneg hl.le hy
    rw [ENNReal.ofReal_add hly he_pos.le, ENNReal.ofReal_mul hl.le]
  have hstep3 : ∫⁻ y, (ENNReal.ofReal l * ENNReal.ofReal y + ENNReal.ofReal e)
        ∂(P.map Mfun) =
      ENNReal.ofReal l * (∫⁻ ω, ENNReal.ofReal (absSup h (X ω)) ∂P) + ENNReal.ofReal e := by
    have hmeas1 : Measurable (fun y : ℝ => ENNReal.ofReal l * ENNReal.ofReal y) :=
      measurable_const.mul ENNReal.measurable_ofReal
    rw [lintegral_add_left hmeas1, lintegral_const_mul _ ENNReal.measurable_ofReal]
    simp only [lintegral_const, measure_univ, mul_one]
    congr 1
    rw [show (∫⁻ y, ENNReal.ofReal y ∂(P.map Mfun)) =
        ∫⁻ ω, ENNReal.ofReal (Mfun ω) ∂P from lintegral_map ENNReal.measurable_ofReal hM_meas]
    exact congrArg (fun z => ENNReal.ofReal l * z) (lintegral_absSup_shift_eq hT hX a h)
  calc
    P {ω | draw a (X ω) < absSup h (DLoc.shift a (X ω))}
        = P {ω | A ω < Mfun ω} := rfl
    _ ≤ ∫⁻ y, ENNReal.ofReal (l * y + e) ∂(P.map Mfun) := hstep1
    _ = ∫⁻ y, (ENNReal.ofReal l * ENNReal.ofReal y + ENNReal.ofReal e)
          ∂(P.map Mfun) := hstep2
    _ = ENNReal.ofReal l * (∫⁻ ω, ENNReal.ofReal (absSup h (X ω)) ∂P) +
          ENNReal.ofReal e := hstep3
    _ ≤ ENNReal.ofReal l * ENNReal.ofReal (K * (h : ℝ) ^ (1 / α)) + ENNReal.ofReal e := by
          exact add_le_add (mul_le_mul_of_nonneg_left hM bot_le) le_rfl
    _ = ENNReal.ofReal (l * (K * (h : ℝ) ^ (1 / α)) + e) := by
          rw [← ENNReal.ofReal_mul hl.le,
            ← ENNReal.ofReal_add
              (mul_nonneg hl.le (mul_nonneg hK (Real.rpow_nonneg h.coe_nonneg _))) he_pos.le]


/-- Mesh step of the dyadic grid on `[0, h]` at level `k`. -/
private noncomputable def gridStep (h : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  h / ((2 ^ k : ℕ) : ℝ≥0)

/-- The `j`-th point of the dyadic grid on `[0, h]` at level `k`. -/
private noncomputable def gridTime (h : ℝ≥0) (k j : ℕ) : ℝ≥0 :=
  (j : ℝ≥0) * gridStep h k

private lemma gridTime_top (h : ℝ≥0) (k : ℕ) : gridTime h k (2 ^ k) = h := by
  unfold gridTime gridStep
  rw [mul_comm, div_mul_cancel₀ h]
  positivity

private lemma gridTime_mono {h : ℝ≥0} {k : ℕ} {i j : ℕ} (hij : i ≤ j) :
    gridTime h k i ≤ gridTime h k j := by
  unfold gridTime
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)

private lemma gridTime_le (h : ℝ≥0) (k j : ℕ) (hj : j ≤ 2 ^ k) : gridTime h k j ≤ h := by
  calc
    gridTime h k j ≤ gridTime h k (2 ^ k) := gridTime_mono hj
    _ = h := gridTime_top h k

/-- The first grid point after a level is crossed. -/
private def firstCross (a h : ℝ≥0) (k j : ℕ) : Set DLoc :=
  {f | draw a f < runSup (DLoc.shift a f) (gridTime h k j)} ∩
    ⋂ i ∈ Finset.Icc 1 (j - 1),
      {f | runSup (DLoc.shift a f) (gridTime h k i) ≤ draw a f}

private lemma mem_firstCross_iff {a h : ℝ≥0} {k j : ℕ} {f : DLoc} :
    f ∈ firstCross a h k j ↔
      draw a f < runSup (DLoc.shift a f) (gridTime h k j) ∧
        ∀ i ∈ Finset.Icc 1 (j - 1),
          runSup (DLoc.shift a f) (gridTime h k i) ≤ draw a f := by
  simp [firstCross, Set.mem_iInter]

private lemma firstCross_disjoint {a h : ℝ≥0} {k j₁ j₂ : ℕ}
    (hj₁ : j₁ ∈ Finset.Icc 1 (2 ^ k)) (hj₂ : j₂ ∈ Finset.Icc 1 (2 ^ k))
    (hne : j₁ ≠ j₂) : Disjoint (firstCross a h k j₁) (firstCross a h k j₂) := by
  rw [Set.disjoint_left]
  intro f hf₁ hf₂
  rw [mem_firstCross_iff] at hf₁ hf₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : j₁ ∈ Finset.Icc 1 (j₂ - 1) := by
      rw [Finset.mem_Icc]
      constructor
      · exact (Finset.mem_Icc.mp hj₁).1
      · omega
    have hle := hf₂.2 j₁ hmem
    linarith [hf₁.1]
  · have hmem : j₂ ∈ Finset.Icc 1 (j₁ - 1) := by
      rw [Finset.mem_Icc]
      constructor
      · exact (Finset.mem_Icc.mp hj₂).1
      · omega
    have hle := hf₁.2 j₂ hmem
    linarith [hf₂.1]

private lemma exists_firstCross_iff {a h : ℝ≥0} {k : ℕ} {f : DLoc} :
    (∃ j ∈ Finset.Icc 1 (2 ^ k), f ∈ firstCross a h k j) ↔
      draw a f < runSup (DLoc.shift a f) h := by
  constructor
  · rintro ⟨j, hj, hfj⟩
    rw [mem_firstCross_iff] at hfj
    rw [← gridTime_top h k]
    exact lt_of_lt_of_le hfj.1
      (BridgeLocal.runSup_monotone_fun (DLoc.shift a f)
        (gridTime_mono (Finset.mem_Icc.mp hj).2))
  · intro hlt
    let J : Finset ℕ := (Finset.Icc 1 (2 ^ k)).filter
      fun j => draw a f < runSup (DLoc.shift a f) (gridTime h k j)
    have hJne : J.Nonempty := by
      refine ⟨2 ^ k, ?_⟩
      simp only [J, Finset.mem_filter, Finset.mem_Icc]
      have h1 : 1 ≤ 2 ^ k := by
        have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
        omega
      exact ⟨⟨h1, le_rfl⟩, by simpa [gridTime_top] using hlt⟩
    let j₀ := J.min' hJne
    have hj₀J : j₀ ∈ J := Finset.min'_mem J hJne
    have hj₀Icc : j₀ ∈ Finset.Icc 1 (2 ^ k) := (Finset.mem_filter.mp hj₀J).1
    refine ⟨j₀, hj₀Icc, ?_⟩
    rw [mem_firstCross_iff]
    refine ⟨(Finset.mem_filter.mp hj₀J).2, ?_⟩
    intro i hi
    by_contra hnot
    have hlt_i : draw a f < runSup (DLoc.shift a f) (gridTime h k i) := lt_of_not_ge hnot
    have hiI : 1 ≤ i ∧ i ≤ 2 ^ k := by
      rw [Finset.mem_Icc] at hi hj₀Icc
      omega
    have hiJ : i ∈ J := by
      simp only [J, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨hiI, hlt_i⟩
    have hle : j₀ ≤ i := Finset.min'_le J i hiJ
    have hlt' : i ≤ j₀ - 1 := (Finset.mem_Icc.mp hi).2
    have hj₀pos : 1 ≤ j₀ := (Finset.mem_Icc.mp hj₀Icc).1
    omega

private lemma measurableSet_firstCross {a h : ℝ≥0} {k j : ℕ} :
    MeasurableSet[DLoc.rawFiltration (a + gridTime h k j)] (firstCross a h k j) := by
  let s : ℝ≥0 := a + gridTime h k j
  have ha_le : a ≤ s := le_add_of_nonneg_right bot_le
  have hdraw : Measurable[DLoc.rawFiltration s] (fun f : DLoc => draw a f) :=
    ((measurable_runSup_rawFiltration a).mono (DLoc.rawFiltration.mono ha_le) le_rfl).sub
      (measurable_eval_rawFiltration ha_le)
  have hcur : MeasurableSet[DLoc.rawFiltration s]
      {f : DLoc | draw a f < runSup (DLoc.shift a f) (gridTime h k j)} :=
    measurableSet_lt hdraw (measurable_runSup_shift_rawFiltration le_rfl)
  have hprev : MeasurableSet[DLoc.rawFiltration s]
      (⋂ i ∈ Finset.Icc 1 (j - 1),
        {f : DLoc | runSup (DLoc.shift a f) (gridTime h k i) ≤ draw a f}) := by
    apply MeasurableSet.biInter (Finset.countable_toSet _)
    intro i hi
    have hle : gridTime h k i ≤ gridTime h k j := by
      apply gridTime_mono
      have := (Finset.mem_Icc.mp hi).2
      omega
    have hmeas_i : Measurable[DLoc.rawFiltration s]
        (fun f : DLoc => runSup (DLoc.shift a f) (gridTime h k i)) :=
      measurable_runSup_shift_rawFiltration (by
        calc
          a + gridTime h k i ≤ a + gridTime h k j := by gcongr
          _ = s := rfl)
    exact measurableSet_le hmeas_i hdraw
  simpa [firstCross, s] using hcur.inter hprev

private lemma measurableSet_firstCross' {a h : ℝ≥0} {k j : ℕ} :
    MeasurableSet (firstCross a h k j) := by
  have hs := measurableSet_firstCross (a := a) (h := h) (k := k) (j := j)
  exact (DLoc.rawFiltration.le (a + gridTime h k j)) _ hs

/-- A deterministic upper bound for the range above the drawdown in one window. -/
private noncomputable def Greal (a h : ℝ≥0) (k : ℕ) (f : DLoc) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (2 ^ k),
    if f ∈ firstCross a h k j then
      absSup h (DLoc.shift (a + gridTime h k j) f)
    else 0

private lemma Greal_nonneg (a h : ℝ≥0) (k : ℕ) (f : DLoc) : 0 ≤ Greal a h k f := by
  unfold Greal
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact absSup_nonneg h _
  · exact le_rfl

private lemma measurable_greal_shift (a h : ℝ≥0) (k j : ℕ) :
    Measurable (fun f : DLoc => absSup h (DLoc.shift (a + gridTime h k j) f)) :=
  (measurable_absSup h).comp
    (DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id))

private lemma measurable_Greal (a h : ℝ≥0) (k : ℕ) : Measurable (Greal a h k) := by
  unfold Greal
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite
    (measurableSet_firstCross'.preimage measurable_id)
    (measurable_greal_shift a h k j) measurable_const

private lemma Greal_eq_zero_of_not_cross {a h : ℝ≥0} {k : ℕ} {f : DLoc}
    (hc : ¬ draw a f < runSup (DLoc.shift a f) h) : Greal a h k f = 0 := by
  unfold Greal
  apply Finset.sum_eq_zero
  intro j hj
  have hnot : f ∉ firstCross a h k j := by
    intro hf
    exact hc (exists_firstCross_iff.mp ⟨j, hj, hf⟩)
  simp [hnot]

private lemma Greal_eq_of_mem_firstCross {a h : ℝ≥0} {k j₀ : ℕ} {f : DLoc}
    (hj₀ : j₀ ∈ Finset.Icc 1 (2 ^ k)) (hf₀ : f ∈ firstCross a h k j₀) :
    Greal a h k f = absSup h (DLoc.shift (a + gridTime h k j₀) f) := by
  unfold Greal
  rw [Finset.sum_eq_single j₀]
  · simp [hf₀]
  · intro j hj hne
    have hnot : f ∉ firstCross a h k j := by
      intro hfj
      exact (Set.disjoint_left.mp (firstCross_disjoint hj hj₀ hne) hfj hf₀)
    simp [hnot]
  · intro hnot
    exact absurd hj₀ hnot

private lemma Greal_le_two_absSup {a h : ℝ≥0} {k : ℕ} {f : DLoc} :
    Greal a h k f ≤ 2 * absSup (a + 2 * h) f := by
  by_cases hne : ∃ j ∈ Finset.Icc 1 (2 ^ k), f ∈ firstCross a h k j
  · obtain ⟨j₀, hj₀, hf₀⟩ := hne
    rw [Greal_eq_of_mem_firstCross hj₀ hf₀]
    have ht_le : a + gridTime h k j₀ ≤ a + h :=
      add_le_add (le_refl a) (gridTime_le h k j₀ (Finset.mem_Icc.mp hj₀).2)
    have ht_le' : a + gridTime h k j₀ ≤ a + 2 * h := by
      have hh : h ≤ 2 * h := by
        simp [two_mul]
      exact le_trans ht_le (add_le_add (le_refl a) hh)
    have hbound : ∀ u ≤ h, |DLoc.eval u (DLoc.shift (a + gridTime h k j₀) f)| ≤
        2 * absSup (a + 2 * h) f := by
      intro u hu
      have h1 : DLoc.eval u (DLoc.shift (a + gridTime h k j₀) f) =
          DLoc.eval (a + gridTime h k j₀ + u) f - DLoc.eval (a + gridTime h k j₀) f := rfl
      have hu_le : a + gridTime h k j₀ + u ≤ a + 2 * h := by
        have hstep : gridTime h k j₀ + u ≤ 2 * h := by
          calc
            gridTime h k j₀ + u ≤ h + h := add_le_add
              (gridTime_le h k j₀ (Finset.mem_Icc.mp hj₀).2) hu
            _ = 2 * h := by ring
        have hassoc : a + gridTime h k j₀ + u = a + (gridTime h k j₀ + u) := by ring
        rw [hassoc]
        exact add_le_add (le_refl a) hstep
      rw [h1]
      have h2 := eval_abs_le_absSup (f := f) (t := a + gridTime h k j₀ + u) hu_le
      have h3 := eval_abs_le_absSup (f := f) (t := a + gridTime h k j₀) ht_le'
      have h23 : |DLoc.eval (a + gridTime h k j₀ + u) f| + |DLoc.eval (a + gridTime h k j₀) f| ≤
          2 * absSup (a + 2 * h) f := by
        have := add_le_add h2 h3
        linarith
      exact le_trans (abs_sub _ _) h23
    exact absSup_le_of_abs_le hbound
  · have hzero : Greal a h k f = 0 := by
      unfold Greal
      apply Finset.sum_eq_zero
      intro j hj
      have hnot : f ∉ firstCross a h k j := fun hf => hne ⟨j, hj, hf⟩
      simp [hnot]
    rw [hzero]
    have : 0 ≤ 2 * absSup (a + 2 * h) f := by
      exact mul_nonneg (by norm_num) (absSup_nonneg _ _)
    exact this

private lemma liminf_Greal_lt_top (a h : ℝ≥0) (f : DLoc) :
    atTop.liminf (fun n : ℕ => ENNReal.ofReal (Greal a h n f)) < ⊤ := by
  have hbound : (atTop.liminf (fun n : ℕ => ENNReal.ofReal (Greal a h n f))) ≤
      ENNReal.ofReal (2 * absSup (a + 2 * h) f) := by
    rw [Filter.liminf_eq_iSup_iInf_of_nat]
    apply iSup_le
    intro N
    have h1 : (⨅ i : ℕ, ⨅ (_ : i ≥ N), ENNReal.ofReal (Greal a h i f)) ≤
        ⨅ (_ : N ≥ N), ENNReal.ofReal (Greal a h N f) :=
      iInf_le (fun i : ℕ => ⨅ (_ : i ≥ N), ENNReal.ofReal (Greal a h i f)) N
    have h2 : (⨅ (_ : N ≥ N), ENNReal.ofReal (Greal a h N f)) ≤
        ENNReal.ofReal (Greal a h N f) := iInf_le _ (le_refl N)
    exact le_trans (le_trans h1 h2)
      (ENNReal.ofReal_le_ofReal (Greal_le_two_absSup (a := a) (h := h) (k := N) (f := f)))
  exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top


private lemma runSup_add_eq_max (f : DLoc) (a u : ℝ≥0) :
    runSup f (a + u) = max (runSup f a) (DLoc.eval a f + runSup (DLoc.shift a f) u) := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨DLoc.eval 0 f, 0, ⟨bot_le, bot_le⟩, rfl⟩
    · rintro y ⟨s, hs, rfl⟩
      by_cases hsa : s ≤ a
      · exact le_trans (BridgeLocal.eval_le_runSup_fun f hsa) (le_max_left _ _)
      · have has : a ≤ s := le_of_not_ge hsa
        let v : ℝ≥0 := s - a
        have hav : a + v = s := add_tsub_cancel_of_le has
        have hvu : v ≤ u := by
          apply NNReal.coe_le_coe.mp
          have hs' : (s : ℝ) ≤ (a : ℝ) + (u : ℝ) := by exact_mod_cast hs.2
          have hav' : (a : ℝ) + (v : ℝ) = (s : ℝ) := by exact_mod_cast hav
          linarith
        have heval : DLoc.eval s f = DLoc.eval a f + DLoc.eval v (DLoc.shift a f) := by
          rw [← hav]
          dsimp [DLoc.eval, DLoc.shift]
          ring
        change DLoc.eval s f ≤ max (runSup f a) (DLoc.eval a f + runSup (DLoc.shift a f) u)
        rw [heval]
        have hle : DLoc.eval v (DLoc.shift a f) ≤ runSup (DLoc.shift a f) u :=
          BridgeLocal.eval_le_runSup_fun (DLoc.shift a f) hvu
        have hle' : DLoc.eval a f + DLoc.eval v (DLoc.shift a f) ≤
            DLoc.eval a f + runSup (DLoc.shift a f) u := by linarith
        exact le_trans hle' (le_max_right _ _)
  · apply max_le
    · exact BridgeLocal.runSup_monotone_fun f (le_add_of_nonneg_right bot_le)
    · have hshift_le : runSup (DLoc.shift a f) u ≤ runSup f (a + u) - DLoc.eval a f := by
        apply csSup_le
        · exact ⟨DLoc.eval 0 (DLoc.shift a f), 0, ⟨bot_le, bot_le⟩, rfl⟩
        · rintro y ⟨v, hv, rfl⟩
          have hval : DLoc.eval v (DLoc.shift a f) = DLoc.eval (a + v) f - DLoc.eval a f := rfl
          change DLoc.eval v (DLoc.shift a f) ≤ runSup f (a + u) - DLoc.eval a f
          rw [hval]
          have hle : DLoc.eval (a + v) f ≤ runSup f (a + u) :=
            BridgeLocal.eval_le_runSup_fun f (add_le_add (le_refl a) hv.2)
          linarith
      linarith

private lemma volume_image_add_left (c : ℝ) (A : Set ℝ) :
    volume ((fun z : ℝ => c + z) '' A) = volume A := by
  have himg : (fun z : ℝ => c + z) '' A = (fun y : ℝ => (-c) + y) ⁻¹' A := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change -c + (c + z) ∈ A
      simpa using hz
    · intro hy
      exact ⟨-c + y, by simpa using hy, by ring⟩
  rw [himg, measure_preimage_add]

private lemma runSup_window_translate (f : DLoc) (a w : ℝ≥0) :
    runSup f '' Icc a (a + w) ∩ Ioi (runSup f a) =
      (fun z : ℝ => DLoc.eval a f + z) ''
        (runSup (DLoc.shift a f) '' Icc 0 w ∩ Ioi (draw a f)) := by
  ext y
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hty⟩
    have hat : a ≤ t := ht.1
    let u : ℝ≥0 := t - a
    have hau : a + u = t := add_tsub_cancel_of_le hat
    have hu_le : u ≤ w := by
      apply NNReal.coe_le_coe.mp
      have ht' : (t : ℝ) ≤ (a : ℝ) + (w : ℝ) := by exact_mod_cast ht.2
      have hau' : (a : ℝ) + (u : ℝ) = (t : ℝ) := by exact_mod_cast hau
      linarith
    have hS_eq0 := runSup_add_eq_max f a u
    rw [hau] at hS_eq0
    have hmax_lt : runSup f a < max (runSup f a) (DLoc.eval a f + runSup (DLoc.shift a f) u) := by
      rw [← hS_eq0]
      exact hty
    have hgt : runSup f a < DLoc.eval a f + runSup (DLoc.shift a f) u := by
      rcases lt_max_iff.mp hmax_lt with hbad | hgood
      · exact absurd hbad (lt_irrefl _)
      · exact hgood
    have hS : runSup f t = DLoc.eval a f + runSup (DLoc.shift a f) u := by
      rw [hS_eq0, max_eq_right (le_of_lt hgt)]
    have hy : draw a f < runSup (DLoc.shift a f) u := by
      dsimp [draw]
      linarith
    refine ⟨runSup (DLoc.shift a f) u, ⟨⟨u, ⟨bot_le, hu_le⟩, rfl⟩, hy⟩, ?_⟩
    simpa using hS.symm
  · rintro ⟨z, ⟨⟨u, hu, rfl⟩, hz⟩, rfl⟩
    change draw a f < runSup (DLoc.shift a f) u at hz
    have hS_eq := runSup_add_eq_max f a u
    have hy : runSup f a < DLoc.eval a f + runSup (DLoc.shift a f) u := by
      dsimp [draw] at hz
      linarith
    have hgt : runSup f (a + u) = DLoc.eval a f + runSup (DLoc.shift a f) u := by
      rw [hS_eq, max_eq_right (le_of_lt hy)]
    refine ⟨⟨a + u, ⟨le_add_of_nonneg_right bot_le, add_le_add (le_refl a) hu.2⟩, ?_⟩, ?_⟩
    · simpa using hgt
    · exact hy

private lemma exists_gridStep_lt {w : ℝ≥0} {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ k ≥ N, ((gridStep w k : ℝ≥0) : ℝ) < δ := by
  by_cases hw : w = 0
  · refine ⟨0, fun k _ => ?_⟩
    simp [gridStep, hw, hδ]
  · have hwpos : 0 < (w : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hw : (0 : ℝ≥0) < w)
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((w : ℝ) / δ) (by norm_num : (1 : ℝ) < 2)
    refine ⟨N, fun k hk => ?_⟩
    have hpow : ((2 : ℝ) ^ N) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
    have hlt : (w : ℝ) / δ < (2 : ℝ) ^ k := lt_of_lt_of_le hN hpow
    have hdiv : (w : ℝ) < δ * (2 : ℝ) ^ k := by
      have h := (div_lt_iff₀ hδ).mp hlt
      linarith
    have hgrid : ((gridStep w k : ℝ≥0) : ℝ) = (w : ℝ) / ((2 : ℝ) ^ k) := by
      unfold gridStep
      push_cast
      rfl
    rw [hgrid]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

private lemma exists_grid_close {w s : ℝ≥0} (hs : s ≤ w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ k ≥ N, ∃ j ∈ Finset.Icc 1 (2 ^ k),
      s ≤ gridTime w k j ∧ ((gridTime w k j : ℝ≥0) : ℝ) < (s : ℝ) + δ := by
  by_cases hw : w = 0
  · refine ⟨0, fun k _ => ?_⟩
    have hs0 : s = 0 := le_antisymm (by simpa [hw] using hs) bot_le
    have h1 : 1 ≤ 2 ^ k := by
      have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
      omega
    refine ⟨1, ?_, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      exact ⟨le_rfl, h1⟩
    · simp [gridTime, gridStep, hw, hs0]
    · simp [gridTime, gridStep, hw, hs0, hδ]
  · have hwpos : 0 < (w : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hw : (0 : ℝ≥0) < w)
    obtain ⟨N, hN⟩ := exists_gridStep_lt (w := w) (δ := δ) hδ
    refine ⟨N, fun k hk => ?_⟩
    let step : ℝ≥0 := gridStep w k
    have hstep_pos : 0 < step := by
      unfold step gridStep
      have hwpos : 0 < w := pos_iff_ne_zero.mpr hw
      exact div_pos hwpos (by positivity)
    have hstep_lt : ((step : ℝ≥0) : ℝ) < δ := hN k hk
    let j : ℕ := max 1 (Nat.ceil ((s : ℝ) / (step : ℝ)))
    have hceil_le : Nat.ceil ((s : ℝ) / (step : ℝ)) ≤ 2 ^ k := by
      have hx_nonneg : 0 ≤ (s : ℝ) / (step : ℝ) := div_nonneg s.coe_nonneg step.coe_nonneg
      have hceil_lt : ((Nat.ceil ((s : ℝ) / (step : ℝ)) : ℕ) : ℝ) <
          (s : ℝ) / (step : ℝ) + 1 := Nat.ceil_lt_add_one hx_nonneg
      have hs_le : (s : ℝ) / (step : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by exact_mod_cast hstep_pos)]
        have hswitch : (w : ℝ) = ((2 ^ k : ℕ) : ℝ) * (step : ℝ) := by
          unfold step gridStep
          push_cast
          field_simp [show ((2 ^ k : ℕ) : ℝ) ≠ 0 by positivity]
        have hs' : (s : ℝ) ≤ (w : ℝ) := by exact_mod_cast hs
        rw [hswitch] at hs'
        exact hs'
      have hlt_real : ((Nat.ceil ((s : ℝ) / (step : ℝ)) : ℕ) : ℝ) <
          ((2 ^ k : ℕ) : ℝ) + 1 := by linarith
      have hlt_nat : Nat.ceil ((s : ℝ) / (step : ℝ)) < 2 ^ k + 1 := by
        exact_mod_cast hlt_real
      omega
    have h1le : 1 ≤ 2 ^ k := by
      have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
      omega
    have hjIcc : j ∈ Finset.Icc 1 (2 ^ k) := by
      rw [Finset.mem_Icc]
      exact ⟨le_max_left _ _, max_le h1le hceil_le⟩
    refine ⟨j, hjIcc, ?_, ?_⟩
    · have hle_ceil : ((s : ℝ) / (step : ℝ)) ≤ (j : ℝ) := by
        have h1 := Nat.le_ceil ((s : ℝ) / (step : ℝ))
        have h2 : (Nat.ceil ((s : ℝ) / (step : ℝ)) : ℝ) ≤ (j : ℝ) := by
          exact_mod_cast le_max_right 1 (Nat.ceil ((s : ℝ) / (step : ℝ)))
        exact le_trans h1 h2
      have hs_le : (s : ℝ) ≤ (j : ℝ) * (step : ℝ) := by
        have hmul : ((s : ℝ) / (step : ℝ)) * (step : ℝ) = (s : ℝ) := by
          field_simp [show (step : ℝ) ≠ 0 by exact_mod_cast hstep_pos.ne']
        calc
          (s : ℝ) = ((s : ℝ) / (step : ℝ)) * (step : ℝ) := hmul.symm
          _ ≤ (j : ℝ) * (step : ℝ) :=
            mul_le_mul_of_nonneg_right hle_ceil (by exact_mod_cast hstep_pos.le)
      have hgrid_eq : ((gridTime w k j : ℝ≥0) : ℝ) = (j : ℝ) * (step : ℝ) := by
        unfold gridTime step
        push_cast
        rfl
      apply NNReal.coe_le_coe.mp
      rw [hgrid_eq]
      exact hs_le
    · have hgrid_eq : ((gridTime w k j : ℝ≥0) : ℝ) = (j : ℝ) * (step : ℝ) := by
        unfold gridTime step
        push_cast
        rfl
      rw [hgrid_eq]
      by_cases hs0 : s = 0
      · subst s
        have hj1 : j = 1 := by
          unfold j
          simp
        rw [hj1]
        norm_num
        exact hstep_lt
      · have hs_pos : 0 < (s : ℝ) := by
          exact_mod_cast (pos_iff_ne_zero.mpr hs0 : (0 : ℝ≥0) < s)
        have hceil_pos : 1 ≤ Nat.ceil ((s : ℝ) / (step : ℝ)) := by
          by_contra hnot
          have hzero : Nat.ceil ((s : ℝ) / (step : ℝ)) = 0 := by omega
          have hle := Nat.le_ceil ((s : ℝ) / (step : ℝ))
          rw [hzero] at hle
          have hpos : 0 < (s : ℝ) / (step : ℝ) := div_pos hs_pos (by exact_mod_cast hstep_pos)
          simp at hle
          linarith
        have hj_eq : j = Nat.ceil ((s : ℝ) / (step : ℝ)) := by
          unfold j
          exact max_eq_right hceil_pos
        rw [hj_eq]
        have hceil_lt := Nat.ceil_lt_add_one (div_nonneg s.coe_nonneg step.coe_nonneg :
          0 ≤ (s : ℝ) / (step : ℝ))
        have hmul := mul_lt_mul_of_pos_right hceil_lt (by exact_mod_cast hstep_pos)
        have hmul' : ((Nat.ceil ((s : ℝ) / (step : ℝ)) : ℕ) : ℝ) * (step : ℝ) <
            (s : ℝ) + (step : ℝ) := by
          calc
            _ < ((s : ℝ) / (step : ℝ) + 1) * (step : ℝ) := hmul
            _ = (s : ℝ) + (step : ℝ) := by
              field_simp [show (step : ℝ) ≠ 0 by exact_mod_cast hstep_pos.ne']
        linarith [hmul', hstep_lt]

private lemma volume_runSup_shift_le_liminf (f : DLoc) (a w : ℝ≥0) :
    volume (runSup (DLoc.shift a f) '' Icc 0 w ∩ Ioi (draw a f)) ≤
      atTop.liminf (fun k : ℕ => ENNReal.ofReal (Greal a w k f)) := by
  let W := DLoc.shift a f
  let S : ℝ≥0 → ℝ := fun u => runSup W u
  let y : ℝ := draw a f
  have hSmono : Monotone S := BridgeLocal.runSup_monotone_fun W
  have hy_nonneg : 0 ≤ y := draw_nonneg a f
  by_cases hcross : y < S w
  · let T : Set ℝ≥0 := {s | s ≤ w ∧ y < S s}
    have hTbdd : BddBelow T := ⟨0, fun s _ => bot_le⟩
    have hTne : T.Nonempty := ⟨w, le_rfl, hcross⟩
    let tau : ℝ≥0 := sInf T
    have htau_le_w : tau ≤ w := csInf_le hTbdd ⟨le_rfl, hcross⟩
    have hlt_tau : ∀ t : ℝ≥0, t < tau → S t ≤ y := by
      intro t ht
      by_contra hnot
      have hyt : y < S t := lt_of_not_ge hnot
      have htle : t ≤ w := le_trans ht.le htau_le_w
      exact (not_le_of_gt ht) (csInf_le hTbdd ⟨htle, hyt⟩)
    have hsubset : S '' Icc 0 w ∩ Ioi y ⊆ Icc (S tau) (S w) := by
      rintro z ⟨⟨t, ht, rfl⟩, hz⟩
      have hty : y < S t := hz
      have htau_le_t : tau ≤ t := by
        by_contra hnot
        have hlt : t < tau := lt_of_not_ge hnot
        exact not_lt_of_ge (hlt_tau t hlt) hty
      exact ⟨hSmono htau_le_t, hSmono ht.2⟩
    have hvol_base : volume (S '' Icc 0 w ∩ Ioi y) ≤ ENNReal.ofReal (S w - S tau) := by
      calc
        volume (S '' Icc 0 w ∩ Ioi y) ≤ volume (Icc (S tau) (S w)) := measure_mono hsubset
        _ = ENNReal.ofReal (S w - S tau) := Real.volume_Icc
    refine le_trans hvol_base (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    let half : ℝ := (ε : ℝ) / 2
    have hhalf : 0 < half := by positivity
    have hcont : Tendsto (fun u : ℝ≥0 => DLoc.eval u W) (𝓝[>] tau) (𝓝 (DLoc.eval tau W)) :=
      W.2.isRightContinuous tau
    have hev : ∀ᶠ u in 𝓝[>] tau, |DLoc.eval u W - DLoc.eval tau W| < half := by
      have hball : Metric.ball (DLoc.eval tau W) half ∈ 𝓝 (DLoc.eval tau W) :=
        Metric.ball_mem_nhds _ hhalf
      filter_upwards [hcont.eventually hball] with u hu
      simpa [Real.dist_eq] using hu
    rw [Filter.eventually_iff, (nhdsGT_basis tau).mem_iff] at hev
    obtain ⟨b, htaub, hball⟩ := hev
    let η : ℝ := (b : ℝ) - (tau : ℝ)
    have hη : 0 < η := by
      have : (tau : ℝ) < (b : ℝ) := by exact_mod_cast htaub
      linarith
    have hηhalf : 0 < η / 2 := by positivity
    let δNN : ℝ≥0 := ⟨η / 2, hηhalf.le⟩
    have hδNN : 0 < δNN := by
      change (0 : ℝ) < η / 2
      exact hηhalf
    have hs_exists : ∃ s ∈ T, (s : ℝ) < (tau : ℝ) + η / 2 := by
      by_contra hno
      have hlower : ∀ s ∈ T, tau + δNN ≤ s := by
        intro s hs
        apply NNReal.coe_le_coe.mp
        change (tau : ℝ) + η / 2 ≤ (s : ℝ)
        exact le_of_not_gt (fun hlt => hno ⟨s, hs, hlt⟩)
      have hle' : tau + δNN ≤ tau := le_csInf hTne hlower
      have hle_real : (tau : ℝ) + η / 2 ≤ (tau : ℝ) := by
        have h := NNReal.coe_le_coe.mpr hle'
        have hcoe : ((tau + δNN : ℝ≥0) : ℝ) = (tau : ℝ) + η / 2 := by
          rw [NNReal.coe_add]
          congr 1
        rw [hcoe] at h
        linarith
      linarith
    obtain ⟨s, hsT, hs_lt⟩ := hs_exists
    obtain ⟨Ns, hNs⟩ := exists_grid_close (w := w) (s := s) hsT.1 (δ := η / 2) hηhalf
    have hev_k : ∀ᶠ k : ℕ in atTop,
        ENNReal.ofReal (S w - S tau) ≤ ENNReal.ofReal (Greal a w k f) + ENNReal.ofReal ε := by
      filter_upwards [eventually_ge_atTop Ns] with k hk
      obtain ⟨j, hjIcc, hs_le_grid, hgrid_lt⟩ := hNs k hk
      have hgrid_le : gridTime w k j ≤ w := gridTime_le w k j (Finset.mem_Icc.mp hjIcc).2
      -- choose the first grid point where S exceeds y
      let J : Finset ℕ := (Finset.Icc 1 (2 ^ k)).filter
        fun j' => y < S (gridTime w k j')
      have hJne : J.Nonempty := by
        refine ⟨j, ?_⟩
        simp only [J, Finset.mem_filter]
        exact ⟨hjIcc, lt_of_lt_of_le hsT.2 (hSmono hs_le_grid)⟩
      let j₀ := J.min' hJne
      have hj₀J : j₀ ∈ J := Finset.min'_mem J hJne
      have hj₀Icc : j₀ ∈ Finset.Icc 1 (2 ^ k) := (Finset.mem_filter.mp hj₀J).1
      have htauk_gt : y < S (gridTime w k j₀) := (Finset.mem_filter.mp hj₀J).2
      have htau_le_tauk : tau ≤ gridTime w k j₀ := by
        apply csInf_le hTbdd
        exact ⟨gridTime_le w k j₀ (Finset.mem_Icc.mp hj₀Icc).2, htauk_gt⟩
      have htauk_lt : gridTime w k j₀ ≤ gridTime w k j := by
        apply gridTime_mono
        exact Finset.min'_le J j (by simp only [J, Finset.mem_filter]; exact ⟨hjIcc, lt_of_lt_of_le hsT.2 (hSmono hs_le_grid)⟩)
      have htauk_close : ((gridTime w k j₀ : ℝ≥0) : ℝ) < (tau : ℝ) + η := by
        have h1 : ((gridTime w k j₀ : ℝ≥0) : ℝ) ≤ ((gridTime w k j : ℝ≥0) : ℝ) := by exact_mod_cast htauk_lt
        have h2 : ((gridTime w k j : ℝ≥0) : ℝ) < (s : ℝ) + η / 2 := hgrid_lt
        have h3 : (s : ℝ) < (tau : ℝ) + η / 2 := hs_lt
        linarith
      have hf_first : f ∈ firstCross a w k j₀ := by
        rw [mem_firstCross_iff]
        refine ⟨htauk_gt, ?_⟩
        intro i hi
        by_contra hnot
        have hlt_i : y < S (gridTime w k i) := lt_of_not_ge hnot
        have hiI : i ∈ Finset.Icc 1 (2 ^ k) := by
          rw [Finset.mem_Icc] at hi hj₀Icc ⊢
          omega
        have hiJ : i ∈ J := by
          simp only [J, Finset.mem_filter]
          exact ⟨hiI, hlt_i⟩
        have hmin : j₀ ≤ i := Finset.min'_le J i hiJ
        have hi_le : i ≤ j₀ - 1 := (Finset.mem_Icc.mp hi).2
        have hj₀pos : 1 ≤ j₀ := (Finset.mem_Icc.mp hj₀Icc).1
        omega
      have hG_eq : Greal a w k f = absSup w (DLoc.shift (a + gridTime w k j₀) f) :=
        Greal_eq_of_mem_firstCross hj₀Icc hf_first
      have hclose : S (gridTime w k j₀) - S tau ≤ half := by
        have hsup_le : S (gridTime w k j₀) ≤ S tau + half := by
          apply csSup_le
          · exact ⟨DLoc.eval 0 W, 0, ⟨bot_le, bot_le⟩, rfl⟩
          · rintro z ⟨u, hu, rfl⟩
            change DLoc.eval u W ≤ S tau + half
            by_cases hule : u ≤ tau
            · have := BridgeLocal.eval_le_runSup_fun W hule
              linarith
            · have hult : tau < u := lt_of_not_ge hule
              have hu_lt : (u : ℝ) < (b : ℝ) := by
                have hu_le : (u : ℝ) ≤ ((gridTime w k j₀ : ℝ≥0) : ℝ) := by exact_mod_cast hu.2
                linarith
              have hub : u < b := by exact_mod_cast hu_lt
              have hu_ball := hball ⟨hult, hub⟩
              have hu_abs : |DLoc.eval u W - DLoc.eval tau W| < half := hball ⟨hult, hub⟩
              have hwu : DLoc.eval u W - DLoc.eval tau W < half := by linarith [abs_lt.mp hu_abs]
              have hw_tau_le : DLoc.eval tau W ≤ S tau := BridgeLocal.eval_le_runSup_fun W le_rfl
              linarith
        linarith
      have hsw_le : S w ≤ S (gridTime w k j₀) + absSup w (DLoc.shift (a + gridTime w k j₀) f) := by
        apply csSup_le
        · exact ⟨DLoc.eval 0 W, 0, ⟨bot_le, bot_le⟩, rfl⟩
        · rintro z ⟨u, hu, rfl⟩
          change DLoc.eval u W ≤ S (gridTime w k j₀) + absSup w (DLoc.shift (a + gridTime w k j₀) f)
          by_cases hule : u ≤ gridTime w k j₀
          · have := BridgeLocal.eval_le_runSup_fun W hule
            linarith [absSup_nonneg w (DLoc.shift (a + gridTime w k j₀) f)]
          · have hult : gridTime w k j₀ < u := lt_of_not_ge hule
            let v : ℝ≥0 := u - gridTime w k j₀
            have huv : gridTime w k j₀ + v = u := add_tsub_cancel_of_le hult.le
            have hv_le : v ≤ w := by
              apply NNReal.coe_le_coe.mp
              have hu' : (u : ℝ) ≤ (w : ℝ) := by exact_mod_cast hu.2
              have huv' : ((gridTime w k j₀ : ℝ≥0) : ℝ) + (v : ℝ) = (u : ℝ) := by exact_mod_cast huv
              have h0 : (0 : ℝ) ≤ ((gridTime w k j₀ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
              linarith
            have hshift_eq : DLoc.shift (gridTime w k j₀) W =
                DLoc.shift (a + gridTime w k j₀) f := by
              dsimp [W]
              exact DLoc.shift_shift (gridTime w k j₀) a f
            have hval : DLoc.eval u W = DLoc.eval (gridTime w k j₀) W +
                DLoc.eval v (DLoc.shift (gridTime w k j₀) W) := by
              rw [← huv]
              dsimp [DLoc.eval, DLoc.shift]
              ring
            have h1 : DLoc.eval (gridTime w k j₀) W ≤ S (gridTime w k j₀) :=
              BridgeLocal.eval_le_runSup_fun W le_rfl
            have h2 : |DLoc.eval v (DLoc.shift (gridTime w k j₀) W)| ≤
                absSup w (DLoc.shift (a + gridTime w k j₀) f) := by
              rw [hshift_eq]
              exact eval_abs_le_absSup hv_le
            have h3 : DLoc.eval v (DLoc.shift (gridTime w k j₀) W) ≤
                absSup w (DLoc.shift (a + gridTime w k j₀) f) :=
              le_trans (le_abs_self _) h2
            rw [hval]
            linarith
      have hdiff_le : S w - S tau ≤ absSup w (DLoc.shift (a + gridTime w k j₀) f) + half := by
        linarith [hsw_le, hclose]
      have hdiff_nonneg : 0 ≤ S w - S tau := sub_nonneg.mpr (hSmono htau_le_w)
      have hM_nonneg : 0 ≤ absSup w (DLoc.shift (a + gridTime w k j₀) f) :=
        absSup_nonneg w _
      have hrhs : ENNReal.ofReal (S w - S tau) ≤
          ENNReal.ofReal (absSup w (DLoc.shift (a + gridTime w k j₀) f) + half) :=
        ENNReal.ofReal_le_ofReal hdiff_le
      have hhalf_le : half ≤ (ε : ℝ) := by dsimp [half]; linarith [ε.coe_nonneg]
      calc
        ENNReal.ofReal (S w - S tau)
            ≤ ENNReal.ofReal (absSup w (DLoc.shift (a + gridTime w k j₀) f) + half) := hrhs
        _ = ENNReal.ofReal (absSup w (DLoc.shift (a + gridTime w k j₀) f)) +
              ENNReal.ofReal half := ENNReal.ofReal_add hM_nonneg (by linarith)
        _ ≤ ENNReal.ofReal (Greal a w k f) + ENNReal.ofReal ε := by
              rw [hG_eq]
              apply add_le_add le_rfl (ENNReal.ofReal_le_ofReal hhalf_le)
    have hle_main : ENNReal.ofReal (S w - S tau) ≤
        atTop.liminf (fun k : ℕ => ENNReal.ofReal (Greal a w k f)) + ENNReal.ofReal ε := by
      have hsum : atTop.liminf
            (fun k : ℕ => ENNReal.ofReal (Greal a w k f) + ENNReal.ofReal ε) =
          atTop.liminf (fun k : ℕ => ENNReal.ofReal (Greal a w k f)) + ENNReal.ofReal ε :=
        liminf_add_const atTop _ _ (by isBoundedDefault) (by isBoundedDefault)
      have hle_liminf : ENNReal.ofReal (S w - S tau) ≤
          atTop.liminf (fun k : ℕ => ENNReal.ofReal (Greal a w k f) + ENNReal.ofReal ε) := by
        rw [Filter.liminf_eq_iSup_iInf_of_nat]
        rw [Filter.eventually_atTop] at hev_k
        obtain ⟨K, hK⟩ := hev_k
        have htail : ENNReal.ofReal (S w - S tau) ≤
            ⨅ i : ℕ, ⨅ (_ : i ≥ K),
              ENNReal.ofReal (Greal a w i f) + ENNReal.ofReal ε := by
          apply le_iInf
          intro i
          apply le_iInf
          intro hi
          exact hK i hi
        exact le_trans htail
          (le_iSup (fun n : ℕ => ⨅ i : ℕ, ⨅ (_ : i ≥ n),
            ENNReal.ofReal (Greal a w i f) + ENNReal.ofReal ε) K)
      rw [hsum] at hle_liminf
      exact hle_liminf
    simpa using hle_main
  · have hsub_empty : S '' Icc 0 w ∩ Ioi y = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨⟨t, ht, rfl⟩, hz⟩
      have hty : y < S t := hz
      have hle : S t ≤ S w := hSmono ht.2
      linarith
    rw [hsub_empty, measure_empty]
    exact bot_le


private lemma volume_runSup_window_le_liminf (f : DLoc) (a w : ℝ≥0) :
    volume (runSup f '' Icc a (a + w)) ≤
      atTop.liminf (fun k : ℕ => ENNReal.ofReal (Greal a w k f)) := by
  have hsub : runSup f '' Icc a (a + w) ⊆
      {runSup f a} ∪ (runSup f '' Icc a (a + w) ∩ Ioi (runSup f a)) := by
    rintro y ⟨t, ht, rfl⟩
    by_cases hle : runSup f t ≤ runSup f a
    · left
      have hge : runSup f a ≤ runSup f t := BridgeLocal.runSup_monotone_fun f ht.1
      exact le_antisymm hle hge
    · right
      exact ⟨⟨t, ht, rfl⟩, lt_of_not_ge hle⟩
  calc
    volume (runSup f '' Icc a (a + w))
        ≤ volume ({runSup f a} ∪
            (runSup f '' Icc a (a + w) ∩ Ioi (runSup f a))) := measure_mono hsub
    _ ≤ volume ({runSup f a}) +
          volume (runSup f '' Icc a (a + w) ∩ Ioi (runSup f a)) := measure_union_le _ _
    _ = volume (runSup f '' Icc a (a + w) ∩ Ioi (runSup f a)) := by simp
    _ = volume (runSup (DLoc.shift a f) '' Icc 0 w ∩ Ioi (draw a f)) := by
          rw [runSup_window_translate, volume_image_add_left]
    _ ≤ atTop.liminf (fun k : ℕ => ENNReal.ofReal (Greal a w k f)) :=
          volume_runSup_shift_le_liminf f a w

private lemma lintegral_Greal_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → DLoc} {α ϑ : ℝ} (hα : 1 < α ∧ α < 2)
    (hX : IsLevyProcess (stableDriftTriple α ϑ) X P)
    {l : ℝ} (hl : 0 < l) {a w : ℝ≥0} {K : ℝ} (hK : 0 ≤ K)
    (hM : ∫⁻ ω, ENNReal.ofReal (absSup w (X ω)) ∂P ≤
      ENNReal.ofReal (K * (w : ℝ) ^ (1 / α)))
    (k : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Greal a w k (X ω)) ∂P ≤
      ENNReal.ofReal (l * (K * (w : ℝ) ^ (1 / α)) +
        Real.exp (-(stableDriftTriple α ϑ).psi l * (a : ℝ))) *
      ENNReal.ofReal (K * (w : ℝ) ^ (1 / α)) := by
  have hT : (stableDriftTriple α ϑ).Admissible := stableDriftTriple_admissible hα
  let EM : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (absSup w (X ω)) ∂P
  have hshift_meas (s : ℝ≥0) : Measurable (fun ω : Ω => DLoc.shift s (X ω)) :=
    (DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id)).comp hX.measurable
  have hofReal_sum : ∀ ω : Ω, ENNReal.ofReal (Greal a w k (X ω)) =
      ∑ j ∈ Finset.Icc 1 (2 ^ k),
        if X ω ∈ firstCross a w k j then
          ENNReal.ofReal (absSup w (DLoc.shift (a + gridTime w k j) (X ω)))
        else 0 := by
    intro ω
    unfold Greal
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hj : X ω ∈ firstCross a w k j
      · simp [hj]
      · simp [hj]
    · intro j _
      split_ifs
      · exact absSup_nonneg w _
      · exact le_rfl
  let A : ℕ → Set Ω := fun j => {ω | X ω ∈ firstCross a w k j}
  have hA_meas (j : ℕ) : MeasurableSet (A j) :=
    measurableSet_firstCross'.preimage hX.measurable
  have hterm_le (j : ℕ) (hj : j ∈ Finset.Icc 1 (2 ^ k)) :
      ∫⁻ ω, (if X ω ∈ firstCross a w k j then
          ENNReal.ofReal (absSup w (DLoc.shift (a + gridTime w k j) (X ω)))
        else 0) ∂P ≤ P (A j) * EM := by
    let s : ℝ≥0 := a + gridTime w k j
    let f : Ω → ℝ≥0∞ := (A j).indicator 1
    let g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (absSup w (DLoc.shift s (X ω)))
    have hfun_eq : (fun ω : Ω => if X ω ∈ firstCross a w k j then
          ENNReal.ofReal (absSup w (DLoc.shift (a + gridTime w k j) (X ω)))
        else 0) = (A j).indicator g := by
      funext ω
      by_cases hω : ω ∈ A j
      · have hmem : X ω ∈ firstCross a w k j := hω
        simp [g, s, hω, hmem]
      · have hmem : X ω ∉ firstCross a w k j := hω
        simp [hω, hmem]
    have hmul_eq : (A j).indicator g = fun ω => f ω * g ω := by
      funext ω
      by_cases hω : ω ∈ A j
      · simp [f, hω]
      · simp [f, hω]
    have hf_meas : Measurable f :=
      (measurable_const : Measurable (fun _ : Ω => (1 : ℝ≥0∞))).indicator (hA_meas j)
    have hg_meas : Measurable g :=
      (ENNReal.measurable_ofReal.comp (measurable_absSup w)).comp (hshift_meas s)
    have hA_raw : MeasurableSet[MeasurableSpace.comap X (DLoc.rawFiltration s)] (A j) := by
      rw [MeasurableSpace.measurableSet_comap]
      exact ⟨firstCross a w k j, measurableSet_firstCross, rfl⟩
    have hf_raw : Measurable[MeasurableSpace.comap X (DLoc.rawFiltration s)] f := by
      change Measurable[MeasurableSpace.comap X (DLoc.rawFiltration s)]
        (fun ω => if ω ∈ A j then (1 : ℝ≥0∞) else 0)
      exact Measurable.ite hA_raw measurable_const measurable_const
    have hg_comap :
        Measurable[MeasurableSpace.comap (fun ω : Ω => DLoc.shift s (X ω)) inferInstance] g := by
      rw [measurable_iff_comap_le]
      change MeasurableSpace.comap
          ((fun h : DLoc => ENNReal.ofReal (absSup w h)) ∘
            (fun ω : Ω => DLoc.shift s (X ω))) inferInstance ≤
        MeasurableSpace.comap (fun ω : Ω => DLoc.shift s (X ω)) inferInstance
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (ENNReal.measurable_ofReal.comp (measurable_absSup w)).comap_le
    have hIndep : IndepFun f g P := by
      exact ProbabilityTheory.indep_of_indep_of_le (hX.indep_rawFiltration_shift s)
        (measurable_iff_comap_le.mp hf_raw) (measurable_iff_comap_le.mp hg_comap)
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf_meas hg_meas hIndep
    have hf_int : ∫⁻ ω, f ω ∂P = P (A j) := by
      simpa [f] using lintegral_indicator_one (μ := P) (hA_meas j)
    have hg_int : ∫⁻ ω, g ω ∂P = EM := by
      simpa [g, s, EM] using lintegral_absSup_shift_eq hT hX s w
    calc
      ∫⁻ ω, (if X ω ∈ firstCross a w k j then
          ENNReal.ofReal (absSup w (DLoc.shift (a + gridTime w k j) (X ω)))
        else 0) ∂P
          = ∫⁻ ω, (A j).indicator g ω ∂P := by rw [hfun_eq]
      _ = ∫⁻ ω, f ω * g ω ∂P := by rw [hmul_eq]
      _ = (∫⁻ ω, f ω ∂P) * ∫⁻ ω, g ω ∂P := hmul
      _ = P (A j) * EM := by rw [hf_int, hg_int]
      _ ≤ P (A j) * EM := le_rfl
  have hG_eq : ∫⁻ ω, ENNReal.ofReal (Greal a w k (X ω)) ∂P =
      ∑ j ∈ Finset.Icc 1 (2 ^ k),
        ∫⁻ ω, (if X ω ∈ firstCross a w k j then
          ENNReal.ofReal (absSup w (DLoc.shift (a + gridTime w k j) (X ω)))
        else 0) ∂P := by
    rw [lintegral_congr hofReal_sum]
    apply lintegral_finsetSum
    intro j _
    have hA_j := hA_meas j
    exact Measurable.ite (hA_j)
      ((ENNReal.measurable_ofReal.comp (measurable_absSup w)).comp
        ((DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id)).comp
          (hshift_meas (a + gridTime w k j) |> fun _ => hX.measurable)))
      measurable_const
  have hsum_le : ∑ j ∈ Finset.Icc 1 (2 ^ k),
        ∫⁻ ω, (if X ω ∈ firstCross a w k j then
          ENNReal.ofReal (absSup w (DLoc.shift (a + gridTime w k j) (X ω)))
        else 0) ∂P ≤
      P (⋃ j ∈ Finset.Icc 1 (2 ^ k), A j) * EM := by
    have hfin : ∑ j ∈ Finset.Icc 1 (2 ^ k),
        ∫⁻ ω, (if X ω ∈ firstCross a w k j then
          ENNReal.ofReal (absSup w (DLoc.shift (a + gridTime w k j) (X ω)))
        else 0) ∂P ≤
        ∑ j ∈ Finset.Icc 1 (2 ^ k), P (A j) * EM :=
      Finset.sum_le_sum fun j hj => hterm_le j hj
    refine le_trans hfin ?_
    rw [← Finset.sum_mul]
    have hdisj : PairwiseDisjoint (↑(Finset.Icc 1 (2 ^ k) : Finset ℕ)) A := by
      intro j₁ hj₁ j₂ hj₂ hne
      change Disjoint (A j₁) (A j₂)
      rw [Set.disjoint_left]
      intro ω hω₁ hω₂
      exact (Set.disjoint_left.mp (firstCross_disjoint hj₁ hj₂ hne)) hω₁ hω₂
    rw [← measure_biUnion_finset hdisj (fun j _ => hA_meas j)]
  have hunion_eq : (⋃ j ∈ Finset.Icc 1 (2 ^ k), A j) =
      {ω : Ω | draw a (X ω) < runSup (DLoc.shift a (X ω)) w} := by
    ext ω
    constructor
    · intro hω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A] at hω
      obtain ⟨j, hj, hω⟩ := hω
      exact exists_firstCross_iff.mp ⟨j, hj, hω⟩
    · intro hω
      obtain ⟨j, hj, hω⟩ := exists_firstCross_iff.mpr hω
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, A]
      exact ⟨j, hj, hω⟩
  have hprob_le : P (⋃ j ∈ Finset.Icc 1 (2 ^ k), A j) ≤
      ENNReal.ofReal (l * (K * (w : ℝ) ^ (1 / α)) +
        Real.exp (-(stableDriftTriple α ϑ).psi l * (a : ℝ))) := by
    rw [hunion_eq]
    have hsub : {ω : Ω | draw a (X ω) < runSup (DLoc.shift a (X ω)) w} ⊆
        {ω : Ω | draw a (X ω) < absSup w (DLoc.shift a (X ω))} := by
      intro ω hω
      change draw a (X ω) < runSup (DLoc.shift a (X ω)) w at hω
      exact lt_of_lt_of_le hω (le_max_left _ _)
    refine le_trans (measure_mono hsub) ?_
    exact measure_draw_lt_absSup_shift_le hα hX hl hK hM
  calc
    ∫⁻ ω, ENNReal.ofReal (Greal a w k (X ω)) ∂P
        = ∑ j ∈ Finset.Icc 1 (2 ^ k),
            ∫⁻ ω, (if X ω ∈ firstCross a w k j then
              ENNReal.ofReal (absSup w (DLoc.shift (a + gridTime w k j) (X ω)))
            else 0) ∂P := hG_eq
    _ ≤ P (⋃ j ∈ Finset.Icc 1 (2 ^ k), A j) * EM := hsum_le
    _ ≤ ENNReal.ofReal (l * (K * (w : ℝ) ^ (1 / α)) +
          Real.exp (-(stableDriftTriple α ϑ).psi l * (a : ℝ))) * EM :=
        mul_le_mul_of_nonneg_right hprob_le bot_le
    _ ≤ ENNReal.ofReal (l * (K * (w : ℝ) ^ (1 / α)) +
          Real.exp (-(stableDriftTriple α ϑ).psi l * (a : ℝ))) *
        ENNReal.ofReal (K * (w : ℝ) ^ (1 / α)) :=
        mul_le_mul_of_nonneg_left hM bot_le


private lemma exists_psi_ge {α ϑ : ℝ} (hα : 1 < α ∧ α < 2) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ l : ℝ, L ≤ l → l ≤ (stableDriftTriple α ϑ).psi l := by
  have hpow : Tendsto (fun l : ℝ => l ^ (α - 1)) atTop atTop :=
    tendsto_rpow_atTop (by linarith [hα.1])
  have hev := hpow.eventually (eventually_ge_atTop (1 - ϑ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L₀, hL₀⟩ := hev
  refine ⟨max 1 L₀, le_max_left _ _, fun l hl => ?_⟩
  have hl1 : 1 ≤ l := le_trans (le_max_left _ _) hl
  have hlpos : 0 < l := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hL : L₀ ≤ l := le_trans (le_max_right _ _) hl
  have hge : 1 - ϑ ≤ l ^ (α - 1) := hL₀ l hL
  rw [stableDriftTriple_psi hα hl0]
  have hmul : l ^ α = l * l ^ (α - 1) := by
    have : l ^ α = l ^ (1 + (α - 1)) := by congr 1; ring
    rw [this, Real.rpow_add hlpos, Real.rpow_one]
  rw [hmul]
  nlinarith

/-- The sum of the liminf window bounds used in the covering argument. -/
private noncomputable def Hreal (t δ : ℝ≥0) (n : ℕ) (f : DLoc) : ℝ≥0∞ :=
  if 0 < n ∧ (t / (n : ℝ≥0)) ≤ 1 ∧ (t / (n : ℝ≥0)) ≤ δ / 2 then
    ∑ i ∈ (Finset.range n).filter
        (fun i : ℕ => δ / 2 ≤ ((i : ℕ) : ℝ≥0) * (t / (n : ℝ≥0))),
      atTop.liminf (fun k : ℕ => ENNReal.ofReal
        (Greal (((i : ℕ) : ℝ≥0) * (t / (n : ℝ≥0))) (t / (n : ℝ≥0)) k f))
  else 0

private lemma measurable_Hreal (t δ : ℝ≥0) (n : ℕ) :
    Measurable (fun f : DLoc => Hreal t δ n f) := by
  unfold Hreal
  by_cases hgood : 0 < n ∧ (t / (n : ℝ≥0)) ≤ 1 ∧ (t / (n : ℝ≥0)) ≤ δ / 2
  · simp only [ite_eq_left hgood]
    apply Finset.measurable_sum
    intro i _
    exact Measurable.liminf fun k : ℕ =>
      ENNReal.measurable_ofReal.comp
        (measurable_Greal (((i : ℕ) : ℝ≥0) * (t / (n : ℝ≥0))) (t / (n : ℝ≥0)) k)
  · simp only [ite_eq_right hgood]
    exact measurable_const

private lemma volume_Icc_le_Hreal {t δ : ℝ≥0} {n : ℕ} (_hδ : 0 < δ) (ht : 0 < t)
    (hgood : 0 < n ∧ (t / (n : ℝ≥0)) ≤ 1 ∧ (t / (n : ℝ≥0)) ≤ δ / 2) (f : DLoc) :
    volume (runSup f '' Icc δ t) ≤ Hreal t δ n f := by
  let h : ℝ≥0 := t / (n : ℝ≥0)
  have hnpos : 0 < n := hgood.1
  have hhpos : 0 < h := div_pos ht (by exact_mod_cast hnpos)
  have hh_le : h ≤ δ / 2 := hgood.2.2
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hhRpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhpos
  have htn : (t : ℝ) = (n : ℝ) * (h : ℝ) := by
    dsimp [h]
    push_cast
    field_simp
  let Sidx : Finset ℕ := (Finset.range n).filter
    (fun i : ℕ => δ / 2 ≤ ((i : ℕ) : ℝ≥0) * h)
  have hcover : Icc δ t ⊆
      ⋃ i ∈ Sidx, Icc (((i : ℕ) : ℝ≥0) * h) ((((i : ℕ) : ℝ≥0) * h) + h) := by
    intro s hs
    have hs_le : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs.2
    have hs_ge : (δ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
    let j : ℕ := Nat.floor ((s : ℝ) / (h : ℝ))
    have hj_le : (j : ℝ) * (h : ℝ) ≤ (s : ℝ) := by
      have hnonneg : 0 ≤ (s : ℝ) / (h : ℝ) := div_nonneg s.coe_nonneg hhpos.le
      have hfloor := Nat.floor_le hnonneg
      have := mul_le_mul_of_nonneg_right hfloor hhRpos.le
      have hdiv_mul : ((s : ℝ) / (h : ℝ)) * (h : ℝ) = (s : ℝ) := by
        field_simp [hhRpos.ne']
      rwa [hdiv_mul] at this
    have hj_lt : (s : ℝ) < ((j : ℝ) + 1) * (h : ℝ) := by
      have hfloor := Nat.lt_floor_add_one ((s : ℝ) / (h : ℝ))
      have hlt' : ((j : ℝ) + 1) > (s : ℝ) / (h : ℝ) := by
        change ((Nat.floor ((s : ℝ) / (h : ℝ)) : ℕ) : ℝ) + 1 > _
        linarith
      have := mul_lt_mul_of_pos_right hlt' hhRpos
      have hdiv_mul : ((s : ℝ) / (h : ℝ)) * (h : ℝ) = (s : ℝ) := by
        field_simp [hhRpos.ne']
      rwa [hdiv_mul] at this
    let i : ℕ := min (n - 1) j
    have hi_le_n : i < n := by
      have : i ≤ n - 1 := min_le_left _ _
      omega
    have hi_le_j : i ≤ j := min_le_right _ _
    have hi_floor_le : ((i : ℕ) : ℝ) * (h : ℝ) ≤ (s : ℝ) := by
      have hle : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi_le_j
      have hthis := mul_le_mul_of_nonneg_right hle hhpos.le
      calc
        ((i : ℕ) : ℝ) * (h : ℝ) = (i : ℝ) * (h : ℝ) := rfl
        _ ≤ (j : ℝ) * (h : ℝ) := hthis
        _ ≤ (s : ℝ) := hj_le
    have hi_upper : (s : ℝ) ≤ ((i : ℝ) + 1) * (h : ℝ) := by
      by_cases hij : j ≤ n - 1
      · have : i = j := min_eq_right hij
        rw [this]
        exact le_of_lt hj_lt
      · have hjn : n - 1 < j := lt_of_not_ge hij
        have : i = n - 1 := min_eq_left (le_of_lt hjn)
        have hi_succ : ((i : ℝ) + 1) = (n : ℝ) := by
          have hi1 : i + 1 = n := by omega
          exact_mod_cast hi1
        rw [hi_succ, ← htn]
        exact hs_le
    have hi_delta : ((i : ℕ) : ℝ≥0) * h ≥ δ / 2 := by
      apply NNReal.coe_le_coe.mp
      change (δ : ℝ) / 2 ≤ (i : ℝ) * (h : ℝ)
      by_cases hij : j ≤ n - 1
      · have : i = j := min_eq_right hij
        rw [this]
        have hhR : (h : ℝ) ≤ (δ : ℝ) / 2 := by exact_mod_cast hh_le
        have hsplit : (s : ℝ) - (h : ℝ) < (j : ℝ) * (h : ℝ) := by linarith [hj_lt]
        linarith
      · have hjn : n - 1 < j := lt_of_not_ge hij
        have hi_eq : i = n - 1 := min_eq_left (le_of_lt hjn)
        have hi_succ : ((i : ℝ) + 1) = (n : ℝ) := by
          have hi1 : i + 1 = n := by omega
          exact_mod_cast hi1
        have hnh : ((i : ℝ) + 1) * (h : ℝ) = (n : ℝ) * (h : ℝ) := by rw [hi_succ]
        have hmul_eq : ((i : ℝ) + 1) * (h : ℝ) = (i : ℝ) * (h : ℝ) + (h : ℝ) := by ring
        have hhR : (h : ℝ) ≤ (δ : ℝ) / 2 := by exact_mod_cast hh_le
        rw [← htn] at hnh
        have hδt : (δ : ℝ) ≤ (t : ℝ) := by
          have hst : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hs.2
          have hδs : (δ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs.1
          linarith
        linarith [hnh, hmul_eq, hhR, hδt, hi_eq]
    have hi_mem : i ∈ Sidx := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi_le_n, hi_delta⟩
    have hmem : s ∈ Icc (((i : ℕ) : ℝ≥0) * h) ((((i : ℕ) : ℝ≥0) * h) + h) := by
      constructor
      · apply NNReal.coe_le_coe.mp
        change ((i : ℕ) : ℝ) * (h : ℝ) ≤ (s : ℝ)
        exact hi_floor_le
      · apply NNReal.coe_le_coe.mp
        change (s : ℝ) ≤ ((i : ℕ) : ℝ) * (h : ℝ) + (h : ℝ)
        have : ((i : ℝ) + 1) * (h : ℝ) = (i : ℝ) * (h : ℝ) + (h : ℝ) := by ring
        linarith
    exact Set.mem_biUnion hi_mem hmem
  have himage_sub : runSup f '' Icc δ t ⊆
      ⋃ i ∈ Sidx, runSup f '' Icc (((i : ℕ) : ℝ≥0) * h) ((((i : ℕ) : ℝ≥0) * h) + h) := by
    rintro y ⟨s, hs, rfl⟩
    obtain ⟨i, hi, hsi⟩ := Set.mem_iUnion₂.mp (hcover hs)
    exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨s, hsi, rfl⟩⟩
  have hvol_union : volume (runSup f '' Icc δ t) ≤
      ∑ i ∈ Sidx, volume (runSup f '' Icc (((i : ℕ) : ℝ≥0) * h) ((((i : ℕ) : ℝ≥0) * h) + h)) := by
    refine le_trans (measure_mono himage_sub) ?_
    exact measure_biUnion_finset_le Sidx _
  have hsum_le : ∑ i ∈ Sidx, volume (runSup f '' Icc (((i : ℕ) : ℝ≥0) * h) ((((i : ℕ) : ℝ≥0) * h) + h)) ≤
      ∑ i ∈ Sidx, atTop.liminf (fun k : ℕ => ENNReal.ofReal (Greal (((i : ℕ) : ℝ≥0) * h) h k f)) := by
    apply Finset.sum_le_sum
    intro i _
    exact volume_runSup_window_le_liminf f (((i : ℕ) : ℝ≥0) * h) h
  have hH : Hreal t δ n f =
      ∑ i ∈ Sidx, atTop.liminf (fun k : ℕ => ENNReal.ofReal (Greal (((i : ℕ) : ℝ≥0) * h) h k f)) := by
    unfold Hreal
    simp only [ite_eq_left hgood]
    rfl
  rw [hH]
  exact le_trans hvol_union hsum_le


private lemma lintegral_Hreal_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → DLoc} {α ϑ : ℝ} (hα : 1 < α ∧ α < 2)
    (hX : IsLevyProcess (stableDriftTriple α ϑ) X P)
    {t δ : ℝ≥0} {n : ℕ} (ht : 0 < t)
    (hgood : 0 < n ∧ (t / (n : ℝ≥0)) ≤ 1 ∧ (t / (n : ℝ≥0)) ≤ δ / 2)
    {K l : ℝ} (hK : 0 ≤ K) (hl : 0 < l)
    (hM : ∫⁻ ω, ENNReal.ofReal (absSup (t / (n : ℝ≥0)) (X ω)) ∂P ≤
      ENNReal.ofReal (K * ((t / (n : ℝ≥0)) : ℝ) ^ (1 / α)))
    (hpsi : l ≤ (stableDriftTriple α ϑ).psi l) :
    ∫⁻ ω, Hreal t δ n (X ω) ∂P ≤
      ENNReal.ofReal ((n : ℝ) * ((l * (K * ((t / (n : ℝ≥0)) : ℝ) ^ (1 / α)) +
        Real.exp (-(l * (δ : ℝ) / 2))) * (K * ((t / (n : ℝ≥0)) : ℝ) ^ (1 / α)))) := by
  let h : ℝ≥0 := t / (n : ℝ≥0)
  have hhpos : 0 < h := div_pos ht (by exact_mod_cast hgood.1)
  have hhpow_nonneg : 0 ≤ (h : ℝ) ^ (1 / α) := Real.rpow_nonneg hhpos.le _
  have hM_pos : 0 ≤ K * (h : ℝ) ^ (1 / α) := mul_nonneg hK hhpow_nonneg
  let Sidx : Finset ℕ := (Finset.range n).filter
    (fun i : ℕ => δ / 2 ≤ ((i : ℕ) : ℝ≥0) * h)
  have hH_fun : (fun ω : Ω => Hreal t δ n (X ω)) =
      fun ω => ∑ i ∈ Sidx, atTop.liminf (fun k : ℕ => ENNReal.ofReal
        (Greal (((i : ℕ) : ℝ≥0) * h) h k (X ω))) := by
    funext ω
    unfold Hreal
    simp only [hgood]
    rfl
  rw [hH_fun]
  have hmeas_term (i : ℕ) : Measurable (fun ω : Ω =>
      atTop.liminf (fun k : ℕ => ENNReal.ofReal
        (Greal (((i : ℕ) : ℝ≥0) * h) h k (X ω)))) :=
    Measurable.liminf fun k : ℕ =>
      ENNReal.measurable_ofReal.comp ((measurable_Greal (((i : ℕ) : ℝ≥0) * h) h k).comp
        hX.measurable)
  rw [lintegral_finsetSum _ (fun i _ => hmeas_term i)]
  have hterm_bound (i : ℕ) (hi : i ∈ Sidx) :
      ∫⁻ ω, atTop.liminf (fun k : ℕ => ENNReal.ofReal
        (Greal (((i : ℕ) : ℝ≥0) * h) h k (X ω))) ∂P ≤
      ENNReal.ofReal (l * (K * (h : ℝ) ^ (1 / α)) +
        Real.exp (-(l * (δ : ℝ) / 2))) * ENNReal.ofReal (K * (h : ℝ) ^ (1 / α)) := by
    let ai : ℝ≥0 := ((i : ℕ) : ℝ≥0) * h
    have hai : δ / 2 ≤ ai := (Finset.mem_filter.mp hi).2
    let fseq : ℕ → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (Greal ai h k (X ω))
    have hfseq_meas : ∀ k : ℕ, Measurable (fseq k) := fun k =>
      ENNReal.measurable_ofReal.comp ((measurable_Greal ai h k).comp hX.measurable)
    have hlinf : (∫⁻ ω, atTop.liminf (fun k : ℕ => fseq k ω) ∂P) ≤
        atTop.liminf (fun k : ℕ => ∫⁻ ω, fseq k ω ∂P) :=
      lintegral_liminf_le (μ := P) (f := fseq) (u := atTop) hfseq_meas
    let Ci : ℝ≥0∞ := ENNReal.ofReal (l * (K * (h : ℝ) ^ (1 / α)) +
      Real.exp (-(stableDriftTriple α ϑ).psi l * (ai : ℝ))) *
      ENNReal.ofReal (K * (h : ℝ) ^ (1 / α))
    have hliminf_le_Ci : atTop.liminf (fun k : ℕ => ∫⁻ ω, fseq k ω ∂P) ≤ Ci := by
      rw [Filter.liminf_eq_iSup_iInf_of_nat]
      apply iSup_le
      intro N
      have h1 : (⨅ k : ℕ, ⨅ (_ : k ≥ N), ∫⁻ ω, fseq k ω ∂P) ≤
          ⨅ (_ : N ≥ N), ∫⁻ ω, fseq N ω ∂P :=
        iInf_le (fun k : ℕ => ⨅ (_ : k ≥ N), ∫⁻ ω, fseq k ω ∂P) N
      have h2 : (⨅ (_ : N ≥ N), ∫⁻ ω, fseq N ω ∂P) ≤ ∫⁻ ω, fseq N ω ∂P :=
        iInf_le _ (le_refl N)
      refine le_trans (le_trans h1 h2) ?_
      exact lintegral_Greal_le hα hX hl hK hM N
    have hCi_le : Ci ≤ ENNReal.ofReal (l * (K * (h : ℝ) ^ (1 / α)) +
        Real.exp (-(l * (δ : ℝ) / 2))) * ENNReal.ofReal (K * (h : ℝ) ^ (1 / α)) := by
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply ENNReal.ofReal_le_ofReal
      have haiR : (δ : ℝ) / 2 ≤ (ai : ℝ) := by exact_mod_cast hai
      have harg : -(stableDriftTriple α ϑ).psi l * (ai : ℝ) ≤ -(l * (δ : ℝ) / 2) := by
        have hai0 : 0 ≤ (ai : ℝ) := NNReal.coe_nonneg ai
        have h1 : l * (ai : ℝ) ≤ (stableDriftTriple α ϑ).psi l * (ai : ℝ) :=
          mul_le_mul_of_nonneg_right hpsi hai0
        have h2 : l * ((δ : ℝ) / 2) ≤ l * (ai : ℝ) :=
          mul_le_mul_of_nonneg_left haiR hl.le
        have h3 : l * ((δ : ℝ) / 2) ≤ (stableDriftTriple α ϑ).psi l * (ai : ℝ) := le_trans h2 h1
        linarith
      have hexp_le : Real.exp (-(stableDriftTriple α ϑ).psi l * (ai : ℝ)) ≤
          Real.exp (-(l * (δ : ℝ) / 2)) := Real.exp_le_exp.mpr harg
      have hlm : 0 ≤ l * (K * (h : ℝ) ^ (1 / α)) := mul_nonneg hl.le hM_pos
      have he_pos : 0 < Real.exp (-(stableDriftTriple α ϑ).psi l * (ai : ℝ)) := Real.exp_pos _
      linarith
    exact le_trans (le_trans hlinf hliminf_le_Ci) hCi_le
  have hsum_bound : ∑ i ∈ Sidx,
        ∫⁻ ω, atTop.liminf (fun k : ℕ => ENNReal.ofReal
          (Greal (((i : ℕ) : ℝ≥0) * h) h k (X ω))) ∂P ≤
      (n : ℝ≥0∞) * (ENNReal.ofReal (l * (K * (h : ℝ) ^ (1 / α)) +
        Real.exp (-(l * (δ : ℝ) / 2))) * ENNReal.ofReal (K * (h : ℝ) ^ (1 / α))) := by
    have hsum1 : ∑ i ∈ Sidx,
        ∫⁻ ω, atTop.liminf (fun k : ℕ => ENNReal.ofReal
          (Greal (((i : ℕ) : ℝ≥0) * h) h k (X ω))) ∂P ≤
        ∑ i ∈ Sidx, ENNReal.ofReal (l * (K * (h : ℝ) ^ (1 / α)) +
          Real.exp (-(l * (δ : ℝ) / 2))) * ENNReal.ofReal (K * (h : ℝ) ^ (1 / α)) :=
      Finset.sum_le_sum fun i hi => hterm_bound i hi
    refine le_trans hsum1 ?_
    calc
      ∑ i ∈ Sidx, ENNReal.ofReal (l * (K * (h : ℝ) ^ (1 / α)) +
          Real.exp (-(l * (δ : ℝ) / 2))) * ENNReal.ofReal (K * (h : ℝ) ^ (1 / α))
          = (Sidx.card : ℝ≥0∞) * (ENNReal.ofReal (l * (K * (h : ℝ) ^ (1 / α)) +
            Real.exp (-(l * (δ : ℝ) / 2))) * ENNReal.ofReal (K * (h : ℝ) ^ (1 / α))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ≥0∞) * (ENNReal.ofReal (l * (K * (h : ℝ) ^ (1 / α)) +
            Real.exp (-(l * (δ : ℝ) / 2))) * ENNReal.ofReal (K * (h : ℝ) ^ (1 / α))) := by
              gcongr
              have hcard : Sidx.card ≤ n := by
                have hle : Sidx.card ≤ (Finset.range n).card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
                simpa using hle
              exact_mod_cast hcard
  have hrewrite : (n : ℝ≥0∞) * (ENNReal.ofReal (l * (K * (h : ℝ) ^ (1 / α)) +
        Real.exp (-(l * (δ : ℝ) / 2))) * ENNReal.ofReal (K * (h : ℝ) ^ (1 / α))) =
      ENNReal.ofReal ((n : ℝ) * ((l * (K * (h : ℝ) ^ (1 / α)) +
        Real.exp (-(l * (δ : ℝ) / 2))) * (K * (h : ℝ) ^ (1 / α)))) := by
    let A : ℝ := l * (K * (h : ℝ) ^ (1 / α)) + Real.exp (-(l * (δ : ℝ) / 2))
    let B : ℝ := K * (h : ℝ) ^ (1 / α)
    have hA : 0 ≤ A := by
      have h1 : 0 ≤ l * (K * (h : ℝ) ^ (1 / α)) := mul_nonneg hl.le hM_pos
      have h2 : 0 ≤ Real.exp (-(l * (δ : ℝ) / 2)) := Real.exp_pos _ |>.le
      dsimp [A]; linarith
    have hB : 0 ≤ B := hM_pos
    change (n : ℝ≥0∞) * (ENNReal.ofReal A * ENNReal.ofReal B) =
      ENNReal.ofReal ((n : ℝ) * (A * B))
    calc
      (n : ℝ≥0∞) * (ENNReal.ofReal A * ENNReal.ofReal B)
          = ENNReal.ofReal (n : ℝ) * (ENNReal.ofReal A * ENNReal.ofReal B) := by
              rw [ENNReal.ofReal_natCast]
      _ = (ENNReal.ofReal (n : ℝ) * ENNReal.ofReal A) * ENNReal.ofReal B := by
              rw [mul_assoc]
      _ = ENNReal.ofReal ((n : ℝ) * A) * ENNReal.ofReal B := by
              rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      _ = ENNReal.ofReal ((n : ℝ) * A * B) := by
              rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) hA)]
      _ = ENNReal.ofReal ((n : ℝ) * (A * B)) := by
              congr 1; ring
  have hgoal : (∑ i ∈ Sidx, ∫⁻ ω, atTop.liminf (fun k : ℕ => ENNReal.ofReal
        (Greal (((i : ℕ) : ℝ≥0) * h) h k (X ω))) ∂P) ≤
      ENNReal.ofReal ((n : ℝ) * ((l * (K * (h : ℝ) ^ (1 / α)) +
        Real.exp (-(l * (δ : ℝ) / 2))) * (K * (h : ℝ) ^ (1 / α)))) :=
    le_trans hsum_bound (le_of_eq hrewrite)
  simpa [h] using hgoal


private lemma tendsto_cover_bound {α t δ K : ℝ} (hα : 1 < α ∧ α < 2)
    (ht : 0 < t) (hδ : 0 < δ) (_hK : 0 ≤ K) :
    Tendsto (fun n : ℕ =>
      ENNReal.ofReal ((n : ℝ) *
        (((n : ℝ) ^ ((2 / α - 1) / 2) * (K * ((t : ℝ) / (n : ℝ)) ^ (1 / α)) +
          Real.exp (-(((n : ℝ) ^ ((2 / α - 1) / 2)) * (δ : ℝ) / 2))) *
          (K * ((t : ℝ) / (n : ℝ)) ^ (1 / α))))) atTop (𝓝 0) := by
  let η : ℝ := (2 / α - 1) / 2
  let c : ℝ := 1 - 1 / α
  let b : ℝ := (δ : ℝ) / 2
  have hαpos : 0 < α := by linarith [hα.1]
  have hηpos : 0 < η := by
    dsimp [η]
    have h2α : 1 < 2 / α := by
      rw [lt_div_iff₀ hαpos]
      nlinarith [hα.2]
    linarith
  have hcpos : 0 < c := by
    dsimp [c]
    have h1α : 1 / α < 1 := by
      rw [div_lt_one hαpos]
      exact hα.1
    linarith
  have hbpos : 0 < b := by dsimp [b]; positivity
  have h1 : Tendsto (fun n : ℕ => (K ^ 2 * t ^ (2 / α)) * (n : ℝ) ^ (-η)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ => x ^ (-η)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hηpos
    simpa using (hpow.comp tendsto_natCast_atTop_atTop).const_mul (K ^ 2 * t ^ (2 / α))
  have h2 : Tendsto (fun n : ℕ => (K * t ^ (1 / α)) *
      ((n : ℝ) ^ c * Real.exp (-b * (n : ℝ) ^ η))) atTop (𝓝 0) := by
    have hcomp0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (c / η) b hbpos
    have hη_tend : Tendsto (fun n : ℕ => (n : ℝ) ^ η) atTop atTop :=
      (tendsto_rpow_atTop hηpos).comp tendsto_natCast_atTop_atTop
    have hcomp := hcomp0.comp hη_tend
    have hcomp' : Tendsto (fun n : ℕ => (n : ℝ) ^ c * Real.exp (-b * (n : ℝ) ^ η)) atTop (𝓝 0) := by
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
      have hpoweq : ((n : ℝ) ^ η) ^ (c / η) = (n : ℝ) ^ c := by
        rw [← Real.rpow_mul hnpos.le]
        congr 1
        field_simp [hηpos.ne']
      change ((n : ℝ) ^ η) ^ (c / η) * Real.exp (-b * (n : ℝ) ^ η) =
        (n : ℝ) ^ c * Real.exp (-b * (n : ℝ) ^ η)
      rw [hpoweq]
    simpa using hcomp'.const_mul (K * t ^ (1 / α))
  have hsum : Tendsto (fun n : ℕ => (K ^ 2 * t ^ (2 / α)) * (n : ℝ) ^ (-η) +
      (K * t ^ (1 / α)) * ((n : ℝ) ^ c * Real.exp (-b * (n : ℝ) ^ η))) atTop (𝓝 0) := by
    simpa using h1.add h2
  have hgoal_tend : Tendsto (fun n : ℕ =>
      (n : ℝ) * (((n : ℝ) ^ η * (K * ((t : ℝ) / (n : ℝ)) ^ (1 / α)) +
        Real.exp (-(((n : ℝ) ^ η) * (δ : ℝ) / 2))) * (K * ((t : ℝ) / (n : ℝ)) ^ (1 / α))))
      atTop (𝓝 0) := by
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    symm
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
    have hM_eq : K * ((t : ℝ) / (n : ℝ)) ^ (1 / α) =
        K * (t : ℝ) ^ (1 / α) * (n : ℝ) ^ (-(1 / α)) := by
      rw [Real.div_rpow ht.le hnpos.le, div_eq_mul_inv, ← Real.rpow_neg hnpos.le]
      ring
    have hT2 : (t : ℝ) ^ (2 / α) = (t : ℝ) ^ (1 / α) * (t : ℝ) ^ (1 / α) := by
      rw [← Real.rpow_add ht]
      congr 1
      field_simp [hαpos.ne']
      ring
    have hpow_neg : (n : ℝ) * (n : ℝ) ^ η * (n : ℝ) ^ (-(1 / α)) *
        (n : ℝ) ^ (-(1 / α)) = (n : ℝ) ^ (-η) := by
      calc
        (n : ℝ) * (n : ℝ) ^ η * (n : ℝ) ^ (-(1 / α)) * (n : ℝ) ^ (-(1 / α))
            = ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ η) *
                ((n : ℝ) ^ (-(1 / α)) * (n : ℝ) ^ (-(1 / α))) := by
              rw [Real.rpow_one]; ring
        _ = (n : ℝ) ^ (1 + η) * (n : ℝ) ^ (-(1 / α) + -(1 / α)) := by
              rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
        _ = (n : ℝ) ^ (1 + η + (-(1 / α) + -(1 / α))) := by
              rw [← Real.rpow_add hnpos]
        _ = (n : ℝ) ^ (-η) := by
              congr 1
              dsimp [η]
              field_simp [hαpos.ne']
              ring
        
    have hpow_c : (n : ℝ) * (n : ℝ) ^ (-(1 / α)) = (n : ℝ) ^ c := by
      calc
        (n : ℝ) * (n : ℝ) ^ (-(1 / α)) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / α)) := by
              rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + -(1 / α)) := (Real.rpow_add hnpos 1 (-(1 / α))).symm
        _ = (n : ℝ) ^ c := by
              congr 1
    calc
      (n : ℝ) * (((n : ℝ) ^ η * (K * ((t : ℝ) / (n : ℝ)) ^ (1 / α)) +
          Real.exp (-(((n : ℝ) ^ η) * (δ : ℝ) / 2))) *
          (K * ((t : ℝ) / (n : ℝ)) ^ (1 / α)))
          = (n : ℝ) * (n : ℝ) ^ η * (K * ((t : ℝ) / (n : ℝ)) ^ (1 / α)) *
              (K * ((t : ℝ) / (n : ℝ)) ^ (1 / α)) +
            (n : ℝ) * Real.exp (-(((n : ℝ) ^ η) * (δ : ℝ) / 2)) *
              (K * ((t : ℝ) / (n : ℝ)) ^ (1 / α)) := by ring
      _ = ((n : ℝ) * (n : ℝ) ^ η * (n : ℝ) ^ (-(1 / α)) * (n : ℝ) ^ (-(1 / α))) *
            (K ^ 2 * ((t : ℝ) ^ (1 / α) * (t : ℝ) ^ (1 / α))) +
          ((n : ℝ) * (n : ℝ) ^ (-(1 / α))) *
            (K * (t : ℝ) ^ (1 / α) * Real.exp (-(((n : ℝ) ^ η) * (δ : ℝ) / 2))) := by
              rw [hM_eq]
              ring
      _ = (K ^ 2 * t ^ (2 / α)) * (n : ℝ) ^ (-η) +
            (K * t ^ (1 / α)) * ((n : ℝ) ^ c * Real.exp (-b * (n : ℝ) ^ η)) := by
              rw [hpow_neg, ← hT2, hpow_c]
              have harg : (n : ℝ) ^ η * (δ : ℝ) / 2 = b * (n : ℝ) ^ η := by
                dsimp [b]
                ring
              rw [harg]
              ring_nf
  simpa using ENNReal.tendsto_ofReal hgoal_tend


private lemma ae_volume_Icc_le_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → DLoc} {α ϑ : ℝ} (hα : 1 < α ∧ α < 2)
    (hX : IsLevyProcess (stableDriftTriple α ϑ) X P) {t δ : ℝ≥0}
    (hδ : 0 < δ) (hδt : δ ≤ t) :
    ∀ᵐ ω ∂P, volume (runSup (X ω) '' Icc δ t) = 0 := by
  have htpos : 0 < t := lt_of_lt_of_le hδ hδt
  obtain ⟨K, hKpos, hK⟩ := exists_absSup_lintegral_le hα hX
  let η : ℝ := (2 / α - 1) / 2
  have hαpos : 0 < α := by linarith [hα.1]
  have hηpos : 0 < η := by
    dsimp [η]
    have h2α : 1 < 2 / α := by
      rw [lt_div_iff₀ hαpos]
      nlinarith [hα.2]
    linarith
  let B : ℝ := max (t : ℝ) (2 * (t : ℝ) / (δ : ℝ))
  obtain ⟨N0, hN0⟩ := exists_nat_gt B
  have hgood_ev : ∀ᶠ n : ℕ in atTop,
      0 < n ∧ (t / (n : ℝ≥0)) ≤ 1 ∧ (t / (n : ℝ≥0)) ≤ δ / 2 := by
    filter_upwards [eventually_ge_atTop N0] with n hn
    have hnR : B < (n : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hn)
    have ht0R : 0 < (t : ℝ) := by exact_mod_cast htpos
    have hδ0R : 0 < (δ : ℝ) := by exact_mod_cast hδ
    have hnposR : 0 < (n : ℝ) := by
      have : (t : ℝ) ≤ B := le_max_left _ _
      linarith
    have hnpos : 0 < n := by exact_mod_cast hnposR
    refine ⟨hnpos, ?_, ?_⟩
    · apply NNReal.coe_le_coe.mp
      have hdiv : (t : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hnposR]
        have : (t : ℝ) ≤ B := le_max_left _ _
        linarith
      simpa using hdiv
    · apply NNReal.coe_le_coe.mp
      have hdiv : (t : ℝ) / (n : ℝ) ≤ (δ : ℝ) / 2 := by
        rw [div_le_iff₀ hnposR]
        have hlt : (2 * (t : ℝ) / (δ : ℝ)) < (n : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) hnR
        rw [div_lt_iff₀ hδ0R] at hlt
        linarith
      simpa using hdiv
  obtain ⟨L, hL1, hpsiL⟩ := exists_psi_ge hα
  have hη_tend : Tendsto (fun n : ℕ => (n : ℝ) ^ η) atTop atTop :=
    (tendsto_rpow_atTop hηpos).comp tendsto_natCast_atTop_atTop
  have hpsi_ev : ∀ᶠ n : ℕ in atTop, L ≤ (n : ℝ) ^ η :=
    hη_tend.eventually (eventually_ge_atTop L)
  let Breal : ℕ → ℝ := fun n =>
    (n : ℝ) * (((n : ℝ) ^ η * (K * ((t : ℝ) / (n : ℝ)) ^ (1 / α)) +
      Real.exp (-(((n : ℝ) ^ η) * (δ : ℝ) / 2))) * (K * ((t : ℝ) / (n : ℝ)) ^ (1 / α)))
  let H : ℕ → Ω → ℝ≥0∞ := fun n ω => Hreal t δ n (X ω)
  have hH_meas : ∀ n : ℕ, Measurable (H n) := fun n =>
    (measurable_Hreal t δ n).comp hX.measurable
  have hbound_ev : ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, H n ω ∂P ≤ ENNReal.ofReal (Breal n) := by
    filter_upwards [hgood_ev, hpsi_ev, eventually_ge_atTop 1] with n hgood hpsiLle hn1
    let h : ℝ≥0 := t / (n : ℝ≥0)
    have hhpos : 0 < h := div_pos htpos (by exact_mod_cast hgood.1)
    have hhle1 : h ≤ 1 := hgood.2.1
    have hM := hK h hhpos hhle1
    have hM' : ∫⁻ ω, ENNReal.ofReal (absSup h (X ω)) ∂P ≤
        ENNReal.ofReal (K * (h : ℝ) ^ (1 / α)) := hM
    let l : ℝ := (n : ℝ) ^ η
    have hlpos : 0 < l := Real.rpow_pos_of_pos (by exact_mod_cast hgood.1) η
    have hpsi : l ≤ (stableDriftTriple α ϑ).psi l := hpsiL l hpsiLle
    have hle := lintegral_Hreal_le (Ω := Ω) (P := P) (X := X) hα hX htpos hgood
      hKpos.le hlpos hM' hpsi
    have hsame : Breal n = (n : ℝ) * ((l * (K * (h : ℝ) ^ (1 / α)) +
        Real.exp (-(l * (δ : ℝ) / 2))) * (K * (h : ℝ) ^ (1 / α))) := by
      dsimp [Breal, h, l]
      push_cast
      rfl
    rw [hsame]
    exact hle
  have hB_tend : Tendsto (fun n : ℕ => ENNReal.ofReal (Breal n)) atTop (𝓝 0) := by
    simpa [Breal, η] using tendsto_cover_bound hα htpos hδ hKpos.le
  have hlim_int : atTop.liminf (fun n : ℕ => ∫⁻ ω, H n ω ∂P) = 0 := by
    have hlim_le : atTop.liminf (fun n : ℕ => ∫⁻ ω, H n ω ∂P) ≤
        atTop.liminf (fun n : ℕ => ENNReal.ofReal (Breal n)) :=
      Filter.liminf_le_liminf hbound_ev
    have hlim_B : atTop.liminf (fun n : ℕ => ENNReal.ofReal (Breal n)) = 0 :=
      hB_tend.liminf_eq
    rw [hlim_B] at hlim_le
    exact le_antisymm hlim_le bot_le
  have hlimH_meas : Measurable (fun ω : Ω => atTop.liminf (fun n : ℕ => H n ω)) :=
    Measurable.liminf (fun n => hH_meas n)
  have hfatou : ∫⁻ ω, atTop.liminf (fun n : ℕ => H n ω) ∂P = 0 := by
    have hle : ∫⁻ ω, atTop.liminf (fun n : ℕ => H n ω) ∂P ≤
        atTop.liminf (fun n : ℕ => ∫⁻ ω, H n ω ∂P) :=
      lintegral_liminf_le (μ := P) (f := fun n ω => H n ω) (u := atTop) hH_meas
    rw [hlim_int] at hle
    exact le_antisymm hle bot_le
  have hae_liminf : ∀ᵐ ω ∂P, atTop.liminf (fun n : ℕ => H n ω) = 0 :=
    (lintegral_eq_zero_iff hlimH_meas).mp hfatou
  rw [Filter.eventually_atTop] at hgood_ev
  obtain ⟨N1, hN1⟩ := hgood_ev
  filter_upwards [hae_liminf] with ω hω
  have hle_vol : volume (runSup (X ω) '' Icc δ t) ≤
      atTop.liminf (fun n : ℕ => H n ω) := by
    rw [Filter.liminf_eq_iSup_iInf_of_nat]
    apply le_iSup_of_le N1
    apply le_iInf
    intro n
    apply le_iInf
    intro hn
    exact volume_Icc_le_Hreal hδ htpos (hN1 n hn) (X ω)
  rw [hω] at hle_vol
  exact le_antisymm hle_vol bot_le

/-- For `1 < α < 2` and any drift, the running supremum increases only by jumps: its range on a
bounded interval has zero Lebesgue measure. -/
theorem ae_volume_image_runSup_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → DLoc} {α ϑ : ℝ} (hα : 1 < α ∧ α < 2)
    (hX : IsLevyProcess (stableDriftTriple α ϑ) X P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, volume (runSup (X ω) '' Icc 0 t) = 0 := by
  by_cases ht0 : t = 0
  · subst t
    filter_upwards with ω
    have himg : runSup (X ω) '' Icc (0 : ℝ≥0) 0 = {runSup (X ω) 0} := by
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩
        congr 1
        exact le_antisymm hs.2 hs.1
      · rintro rfl
        exact ⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩
    rw [himg, Real.volume_singleton]
  · have htpos : 0 < t := lt_of_le_of_ne t.coe_nonneg (Ne.symm ht0)
    have hδpos : ∀ m : ℕ, 0 < min t (1 / ((m + 1 : ℕ) : ℝ≥0)) := fun m =>
      lt_min htpos (by positivity)
    have hδle : ∀ m : ℕ, min t (1 / ((m + 1 : ℕ) : ℝ≥0)) ≤ t := fun m =>
      min_le_left _ _
    have hae_all : ∀ᵐ ω ∂P, ∀ m : ℕ,
        volume (runSup (X ω) '' Icc (min t (1 / ((m + 1 : ℕ) : ℝ≥0))) t) = 0 :=
      ae_all_iff.2 fun m => ae_volume_Icc_le_zero hα hX (hδpos m) (hδle m)
    filter_upwards [hae_all] with ω hω
    have hsub : runSup (X ω) '' Icc 0 t ⊆
        {runSup (X ω) 0} ∪
          ⋃ m : ℕ, runSup (X ω) '' Icc (min t (1 / ((m + 1 : ℕ) : ℝ≥0))) t := by
      rintro y ⟨s, hs, rfl⟩
      by_cases hs0 : s = 0
      · left
        rw [hs0]
        simp
      · right
        have hspos : 0 < (s : ℝ) := by
          exact_mod_cast (pos_iff_ne_zero.mpr hs0 : (0 : ℝ≥0) < s)
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / (s : ℝ))
        have hrec : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (s : ℝ) := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
          have h1 : (1 : ℝ) ≤ (m : ℝ) * (s : ℝ) := by
            have := (div_lt_iff₀ hspos).mp hm
            linarith
          have hmle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          nlinarith [hspos, hmle]
        have hrecNN : (1 : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0) ≤ s := by
          apply NNReal.coe_le_coe.mp
          simpa using hrec
        have hmem : s ∈ Icc (min t (1 / ((m + 1 : ℕ) : ℝ≥0))) t :=
          ⟨le_trans (min_le_right _ _) hrecNN, hs.2⟩
        exact Set.mem_iUnion.mpr ⟨m, ⟨s, hmem, rfl⟩⟩
    have hnull_union : volume (⋃ m : ℕ,
        runSup (X ω) '' Icc (min t (1 / ((m + 1 : ℕ) : ℝ≥0))) t) = 0 :=
      measure_iUnion_null fun m => hω m
    have hnull_big : volume ({runSup (X ω) 0} ∪
        ⋃ m : ℕ, runSup (X ω) '' Icc (min t (1 / ((m + 1 : ℕ) : ℝ≥0))) t) = 0 := by
      have hle : volume ({runSup (X ω) 0} ∪
          ⋃ m : ℕ, runSup (X ω) '' Icc (min t (1 / ((m + 1 : ℕ) : ℝ≥0))) t) ≤
          volume ({runSup (X ω) 0} : Set ℝ) +
            volume (⋃ m : ℕ,
              runSup (X ω) '' Icc (min t (1 / ((m + 1 : ℕ) : ℝ≥0))) t) :=
        measure_union_le _ _
      rw [Real.volume_singleton, hnull_union, add_zero] at hle
      exact le_antisymm hle bot_le
    exact measure_mono_null hsub hnull_big

end Cor31

end LevyMaps
