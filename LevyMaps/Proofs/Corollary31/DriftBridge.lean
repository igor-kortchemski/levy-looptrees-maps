module

public import LevyMaps.Proofs.Corollary31.WordDefinitions
public import LevyMaps.Proofs.Theorem11.Stable
public import LevyMaps.Proofs.Levy.Integrability
public import LevyMaps.Proofs.Levy.Laplace
public import LevyMaps.Proofs.Levy.Inversion
public import LevyMaps.Proofs.Theorem62.BridgeLaw
public import LevyMaps.Proofs.Levy.NoNegJump
public import LevyMaps.Proofs.Theorem62.CodeToLooptree
public import LevyMaps.Proofs.Labels.Measurability
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The bridge of the stable process with drift
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

namespace Cor31

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open BGW.Probability.BridgeConvergence (prefixLaw endValue)

private lemma stableDriftTriple_eq_with_drift (α ϑ : ℝ) :
    { stableDriftTriple α ϑ with d := (stableDriftTriple α ϑ).d + ϑ } = stableTriple α := by
  simp [stableDriftTriple, stableTriple]

private lemma DLoc_addLinear_neg_add_cancel (c : ℝ) (f : DLoc) :
    DLoc.addLinear (-c) (DLoc.addLinear c f) = f := by
  apply Subtype.ext
  funext t
  change (f.1 t + c * (t : ℝ)) + (-c) * (t : ℝ) = f.1 t
  ring

private lemma DLoc_addLinear_add_neg_cancel (c : ℝ) (f : DLoc) :
    DLoc.addLinear c (DLoc.addLinear (-c) f) = f := by
  apply Subtype.ext
  funext t
  change (f.1 t + (-c) * (t : ℝ)) + c * (t : ℝ) = f.1 t
  ring

private lemma stableDriftTriple_psi_aux {α ϑ l : ℝ} (hα : 1 < α ∧ α < 2) (hl : 0 ≤ l) :
    (stableDriftTriple α ϑ).psi l = l ^ α + ϑ * l := by
  have hstable : (stableTriple α).psi l = l ^ α := stableTriple_psi hα hl
  have htriple := LaplaceExponent.tripletExponent_add_drift (stableTriple α).π 0 (-ϑ)
    (stableTriple α).β l
  have hd : (stableDriftTriple α ϑ).psi l = (stableTriple α).psi l - (-ϑ) * l := by
    simpa [LevyTriple.psi, stableDriftTriple, stableTriple] using htriple
  rw [hd, hstable]
  ring

private lemma eval_law_eq_stableLawAt {α : ℝ} (hα : 1 < α ∧ α < 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → DLoc} (hY : IsLevyProcess (stableTriple α) Y P)
    {t : ℝ≥0} (ht : 0 < t) :
    P.map (fun ω => DLoc.eval t (Y ω)) = (stableLawAt α (t : ℝ) : Measure ℝ) := by
  let c : ℝ := (t : ℝ) ^ (1 / α)
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hc : 0 < c := Real.rpow_pos_of_pos htpos _
  have hαne : α ≠ 0 := ne_of_gt (by linarith [hα.1])
  have hcα : c ^ α = (t : ℝ) := by
    dsimp [c]
    rw [← Real.rpow_mul htpos.le]
    have hmul : (1 / α) * α = 1 := by field_simp [hαne]
    rw [hmul, Real.rpow_one]
  let ν : Measure ℝ := P.map (fun ω => DLoc.eval t (Y ω))
  let ν' : Measure ℝ := ν.map (fun y : ℝ => y * c⁻¹)
  have : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  have : IsProbabilityMeasure ν' := by
    dsimp [ν']
    infer_instance
  have hν' : ν' = (stableLaw α : Measure ℝ) := by
    apply eq_stableLaw_of_laplace ⟨hα.1, hα.2.le⟩
    intro lam hlam
    have hscaled_nonneg : 0 ≤ lam * c⁻¹ :=
      mul_nonneg hlam.le (inv_nonneg.mpr hc.le)
    have hint := laplace_eval hY t hscaled_nonneg
    have hmap1 : ∫ y, Real.exp (-lam * y) ∂ν'
        = ∫ y, Real.exp (-lam * (y * c⁻¹)) ∂ν := by
      dsimp [ν']
      exact integral_map
        (by fun_prop : Measurable (fun y : ℝ => y * c⁻¹)).aemeasurable
        (by fun_prop : Continuous (fun y : ℝ => Real.exp (-lam * y))).aestronglyMeasurable
    have hmap2 : ∫ y, Real.exp (-lam * (y * c⁻¹)) ∂ν
        = ∫ ω, Real.exp (-(lam * c⁻¹) * DLoc.eval t (Y ω)) ∂P := by
      dsimp [ν]
      have hmeas_eval : AEMeasurable (fun ω => DLoc.eval t (Y ω)) P :=
        ((DLoc.measurable_eval t).comp hY.measurable).aemeasurable
      have hmeas_exp : AEStronglyMeasurable
          (fun y : ℝ => Real.exp (-lam * (y * c⁻¹)))
          (Measure.map (fun ω => DLoc.eval t (Y ω)) P) :=
        (by fun_prop : Continuous (fun y : ℝ => Real.exp (-lam * (y * c⁻¹)))).aestronglyMeasurable
      rw [integral_map (μ := P) (φ := fun ω => DLoc.eval t (Y ω))
        (f := fun y : ℝ => Real.exp (-lam * (y * c⁻¹))) hmeas_eval hmeas_exp]
      apply integral_congr_ae
      filter_upwards with ω
      congr 1
      ring
    calc
      ∫ y, Real.exp (-lam * y) ∂ν'
          = ∫ y, Real.exp (-lam * (y * c⁻¹)) ∂ν := hmap1
      _ = ∫ ω, Real.exp (-(lam * c⁻¹) * DLoc.eval t (Y ω)) ∂P := hmap2
      _ = Real.exp ((t : ℝ) * (stableTriple α).psi (lam * c⁻¹)) := hint.2
      _ = Real.exp ((t : ℝ) * (lam * c⁻¹) ^ α) := by
            rw [stableTriple_psi hα hscaled_nonneg]
      _ = Real.exp (lam ^ α) := by
            congr 1
            rw [Real.mul_rpow hlam.le (inv_nonneg.mpr hc.le)]
            rw [Real.inv_rpow hc.le α, hcα]
            field_simp [ne_of_gt htpos]
  have hleft : (ν.map (fun y : ℝ => y * c⁻¹)).map (fun y : ℝ => c * y) = ν := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : (fun y : ℝ => c * y) ∘ (fun y : ℝ => y * c⁻¹) = id := by
      funext y
      change c * (y * c⁻¹) = y
      calc
        c * (y * c⁻¹) = (c * c⁻¹) * y := by ring
        _ = y := by rw [mul_inv_cancel₀ hc.ne', one_mul]
    rw [hcomp, Measure.map_id]
  change ν = (stableLawAt α (t : ℝ) : Measure ℝ)
  rw [← hleft]
  rw [show ν.map (fun y : ℝ => y * c⁻¹) = ν' from rfl, hν']
  dsimp [stableLawAt, c]

private lemma restrict_map_eq_stableProcessLaw {α : ℝ} (hα : 1 < α ∧ α < 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → DLoc} (hY : IsLevyProcess (stableTriple α) Y P)
    {a : ℝ≥0} (ha : 0 < a) :
    P.map (fun ω => DLoc.restrict a (Y ω)) =
      (stableProcessLaw α (a : ℝ) : Measure (D (a : ℝ) ℝ)) := by
  let QY : ProbabilityMeasure (D (a : ℝ) ℝ) :=
    ⟨P.map (fun ω => DLoc.restrict a (Y ω)), inferInstance⟩
  have hQY : IsStableLevyLaw α (a : ℝ) QY := by
    refine ⟨?_, ?_⟩
    · intro h
      have hset : MeasurableSet
          {f : D (a : ℝ) ℝ | f ⟨0, le_rfl, h⟩ = 0} :=
        measurableSet_eq_fun (BGW.Skorokhod.measurable_eval _) measurable_const
      change ∀ᵐ f : D (a : ℝ) ℝ ∂(P.map (fun ω => DLoc.restrict a (Y ω))),
        f ⟨0, le_rfl, h⟩ = 0
      have hmeas : AEMeasurable (fun ω => DLoc.restrict a (Y ω)) P :=
        ((DLoc.measurable_restrict a).comp hY.measurable).aemeasurable
      rw [ae_map_iff (p := fun f : D (a : ℝ) ℝ => f ⟨0, le_rfl, h⟩ = 0) hmeas hset]
      filter_upwards [hY.start] with ω hω
      change DLoc.eval 0 (Y ω) = 0
      exact hω
    · intro k t ht ht0
      let tloc : Fin (k + 1) → ℝ≥0 := fun i => ⟨(t i : ℝ), (t i).2.1⟩
      have htloc_mono : Monotone tloc := by
        intro i j hij
        exact ht.monotone hij
      let inc : D (a : ℝ) ℝ → (Fin k → ℝ) :=
        fun f i => f (t i.succ) - f (t i.castSucc)
      let incLoc : Ω → (Fin k → ℝ) :=
        fun ω i => DLoc.eval (tloc i.succ) (Y ω) - DLoc.eval (tloc i.castSucc) (Y ω)
      have hinc_meas : Measurable inc :=
        Measurable.of_eval fun i =>
          (BGW.Skorokhod.measurable_eval (t i.succ)).sub
            (BGW.Skorokhod.measurable_eval (t i.castSucc))
      have hmap : Measure.map inc (QY : Measure (D (a : ℝ) ℝ)) =
          Measure.map incLoc P := by
        change Measure.map inc (P.map (fun ω => DLoc.restrict a (Y ω))) =
          Measure.map incLoc P
        have hfun : (fun ω => DLoc.restrict a (Y ω)) = (DLoc.restrict a) ∘ Y := rfl
        rw [hfun, Measure.map_map hinc_meas ((DLoc.measurable_restrict a).comp hY.measurable)]
        have hcomp : inc ∘ DLoc.restrict a ∘ Y = incLoc := by
          funext ω i
          rfl
        rw [hcomp]
      have hind : iIndepFun (fun i ω => incLoc ω i) P := by
        simpa only [incLoc] using hY.indep k tloc htloc_mono
      have hincLoc_meas : ∀ i : Fin k, AEMeasurable (fun ω => incLoc ω i) P := by
        intro i
        change AEMeasurable (fun ω => DLoc.eval (tloc i.succ) (Y ω) -
          DLoc.eval (tloc i.castSucc) (Y ω)) P
        exact (((DLoc.measurable_eval (tloc i.succ)).comp hY.measurable).sub
          ((DLoc.measurable_eval (tloc i.castSucc)).comp hY.measurable)).aemeasurable
      have hpi := hind.map_fun_eq_pi_map hincLoc_meas
      have hrow : ∀ i : Fin k, P.map (fun ω => incLoc ω i) =
          (stableLawAt α ((t i.succ : ℝ) - (t i.castSucc : ℝ)) : Measure ℝ) := by
        intro i
        let s : ℝ≥0 := tloc i.castSucc
        let u : ℝ≥0 := tloc i.succ
        have hsu : s ≤ u := htloc_mono (Fin.castSucc_le_succ i)
        have hsult : s < u := by
          change (t i.castSucc : ℝ) < (t i.succ : ℝ)
          exact ht i.castSucc_lt_succ
        have hstat := (hY.stationary s (u - s)).map_eq
        rw [add_tsub_cancel_of_le hsu] at hstat
        have hcast : ((u - s : ℝ≥0) : ℝ) = (t i.succ : ℝ) - (t i.castSucc : ℝ) := by
          rw [NNReal.coe_sub hsu]
          rfl
        have hdiff_pos : 0 < (u - s : ℝ≥0) := tsub_pos_iff_lt.mpr hsult
        have heval := eval_law_eq_stableLawAt hα hY (t := u - s) hdiff_pos
        rw [hcast] at heval
        change P.map (fun ω => DLoc.eval u (Y ω) - DLoc.eval s (Y ω)) = _
        exact hstat.trans heval
      rw [hmap, hpi]
      congr 1
      funext i
      exact hrow i
  have hEq := (eq_stableProcessLaw_iff ⟨hα.1, hα.2.le⟩ (by exact_mod_cast ha)).mpr hQY
  exact congrArg ProbabilityMeasure.toMeasure hEq

private lemma eq_of_withDensity_ofReal_eq {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (h : volume.withDensity (fun x => ENNReal.ofReal (f x)) =
         volume.withDensity (fun x => ENNReal.ofReal (g x))) :
    f = g := by
  have hmeas_f : Measurable (fun x : ℝ => ENNReal.ofReal (f x)) :=
    ENNReal.measurable_ofReal.comp hf.measurable
  have hmeas_g : Measurable (fun x : ℝ => ENNReal.ofReal (g x)) :=
    ENNReal.measurable_ofReal.comp hg.measurable
  have hcont_f : Continuous (fun x : ℝ => ENNReal.ofReal (f x)) :=
    ENNReal.continuous_ofReal.comp hf
  have hcont_g : Continuous (fun x : ℝ => ENNReal.ofReal (g x)) :=
    ENNReal.continuous_ofReal.comp hg
  have hae : (fun x : ℝ => ENNReal.ofReal (f x)) =ᵐ[volume]
      (fun x : ℝ => ENNReal.ofReal (g x)) := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hmeas_f hmeas_g
    intro s hs _
    calc
      ∫⁻ x in s, ENNReal.ofReal (f x) ∂volume
          = volume.withDensity (fun x => ENNReal.ofReal (f x)) s :=
            (withDensity_apply _ hs).symm
      _ = volume.withDensity (fun x => ENNReal.ofReal (g x)) s := by rw [h]
      _ = ∫⁻ x in s, ENNReal.ofReal (g x) ∂volume := withDensity_apply _ hs
  have hcont_eq : (fun x : ℝ => ENNReal.ofReal (f x)) =
      (fun x : ℝ => ENNReal.ofReal (g x)) :=
    MeasureTheory.Measure.eq_of_ae_eq hae hcont_f hcont_g
  funext x
  exact (ENNReal.ofReal_eq_ofReal_iff (hf0 x) (hg0 x)).mp (congrFun hcont_eq x)

private lemma transitionDensity_eq_stableDensityAt {α : ℝ} (hα : 1 < α ∧ α < 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → DLoc} (hY : IsLevyProcess (stableTriple α) Y P)
    (hint : HasIntegrableCharFun Y P) {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    transitionDensity Y P t x = stableDensityAt α (t : ℝ) x := by
  have hα' : 1 < α ∧ α ≤ 2 := ⟨hα.1, hα.2.le⟩
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hmapY := map_eval_eq_withDensity hY hint ht
  have hLaw := eval_law_eq_stableLawAt hα hY ht
  have hmapS := stableLawAt_eq_withDensity hα' htpos
  have hwith :
      volume.withDensity (fun x => ENNReal.ofReal (transitionDensity Y P t x)) =
        volume.withDensity (fun x => ENNReal.ofReal (stableDensityAt α (t : ℝ) x)) := by
    rw [← hmapY, hLaw, hmapS]
  have hfun := eq_of_withDensity_ofReal_eq
    (continuous_transitionDensity hint ht)
    (stableDensityAt_continuous hα')
    (fun x => transitionDensity_nonneg hY hint ht x)
    (fun x => stableDensityAt_nonneg hα' htpos x)
    hwith
  exact congrFun hfun x

private lemma map_withDensity_ofReal_comp {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {π : Ω → β} (hπ : Measurable π) {w : β → ℝ} (hw : Measurable w) :
    (P.withDensity (fun ω => ENNReal.ofReal (w (π ω)))).map π =
      (P.map π).withDensity (fun y => ENNReal.ofReal (w y)) := by
  ext s hs
  rw [Measure.map_apply hπ hs, withDensity_apply _ (hπ hs), withDensity_apply _ hs]
  exact (setLIntegral_map hs (ENNReal.measurable_ofReal.comp hw) hπ).symm

private lemma isBridgeLawTo_stableBridgeAtLaw {α ϑ : ℝ} (hα : 1 < α ∧ α < 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → DLoc} (hY : IsLevyProcess (stableTriple α) Y P)
    (hint : HasIntegrableCharFun Y P) :
    IsBridgeLawTo Y P ϑ (stableBridgeAtLaw α ϑ : Measure (D 1 ℝ)) := by
  have hα' : 1 < α ∧ α ≤ 2 := ⟨hα.1, hα.2.le⟩
  refine ⟨inferInstance, ?_, ?_⟩
  · filter_upwards [stableBridgeAtLaw_endpoints hα' ϑ] with f hf
    exact hf.2.1
  · intro a ha ha0
    have ha0' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
    have h1a_cast : ((1 - a : ℝ≥0) : ℝ) = 1 - (a : ℝ) := by
      rw [NNReal.coe_sub ha.le]
      simp
    have h1a_pos : (0 : ℝ≥0) < 1 - a := by
      have hcoereal : ((0 : ℝ≥0) : ℝ) < ((1 - a : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_zero, h1a_cast]
        linarith
      exact NNReal.coe_lt_coe.mp hcoereal
    have hleft : ((stableBridgeAtLaw α ϑ : Measure (D 1 ℝ)).map (restrict ha.le)) =
        (stableProcessLaw α (a : ℝ) : Measure (D (a : ℝ) ℝ)).withDensity
          (fun f => ENNReal.ofReal (bridgePrefixWeightAt α ϑ (a : ℝ) a.coe_nonneg f)) := by
      rw [map_restrict_stableBridgeAtLaw hα' ϑ ha0' ha]
      rfl
    let π : Ω → D (a : ℝ) ℝ := fun ω => DLoc.restrict a (Y ω)
    let w : D (a : ℝ) ℝ → ℝ := fun f =>
      transitionDensity Y P (1 - a) (ϑ - f ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩) /
        transitionDensity Y P 1 ϑ
    have hπ : Measurable π := (DLoc.measurable_restrict a).comp hY.measurable
    have hw_meas : Measurable w := by
      have hcont := continuous_transitionDensity hint h1a_pos
      have heval : Measurable (fun f : D (a : ℝ) ℝ => f ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩) :=
        BGW.Skorokhod.measurable_eval _
      exact ((hcont.measurable.comp (measurable_const.sub heval)).div_const _)
    have hw_eq : ∀ f : D (a : ℝ) ℝ, w f =
        bridgePrefixWeightAt α ϑ (a : ℝ) a.coe_nonneg f := by
      intro f
      unfold w bridgePrefixWeightAt
      rw [transitionDensity_eq_stableDensityAt hα hY hint h1a_pos,
        transitionDensity_eq_stableDensityAt hα hY hint one_pos, h1a_cast]
      have h1coe : ((1 : ℝ≥0) : ℝ) = 1 := by norm_num
      rw [h1coe, stableDensityAt_one]
    have hpush : (P.withDensity (fun ω => ENNReal.ofReal (w (π ω)))).map π =
        (P.map π).withDensity (fun f => ENNReal.ofReal (w f)) :=
      map_withDensity_ofReal_comp hπ hw_meas
    have hright :
        (P.withDensity (fun ω => ENNReal.ofReal
          (transitionDensity Y P (1 - a) (ϑ - DLoc.eval a (Y ω)) /
            transitionDensity Y P 1 ϑ))).map (fun ω => DLoc.restrict a (Y ω)) =
          (stableProcessLaw α (a : ℝ) : Measure (D (a : ℝ) ℝ)).withDensity
            (fun f => ENNReal.ofReal (bridgePrefixWeightAt α ϑ (a : ℝ) a.coe_nonneg f)) := by
      calc
        (P.withDensity (fun ω => ENNReal.ofReal
            (transitionDensity Y P (1 - a) (ϑ - DLoc.eval a (Y ω)) /
              transitionDensity Y P 1 ϑ))).map (fun ω => DLoc.restrict a (Y ω))
            = (P.withDensity (fun ω => ENNReal.ofReal (w (π ω)))).map π := rfl
        _ = (P.map π).withDensity (fun f => ENNReal.ofReal (w f)) := hpush
        _ = (P.map π).withDensity
            (fun f => ENNReal.ofReal (bridgePrefixWeightAt α ϑ (a : ℝ) a.coe_nonneg f)) := by
              congr 1
              funext f
              rw [hw_eq f]
        _ = (stableProcessLaw α (a : ℝ) : Measure (D (a : ℝ) ℝ)).withDensity
            (fun f => ENNReal.ofReal (bridgePrefixWeightAt α ϑ (a : ℝ) a.coe_nonneg f)) := by
              rw [restrict_map_eq_stableProcessLaw hα hY ha0]
    rw [hleft, hright]

/-- The shifted stable bridge is the bridge to zero of the stable process with drift. -/
theorem reduction_stableDriftBridge_spec {α ϑ : ℝ} (hα : 1 < α ∧ α < 2) :
    (stableDriftTriple α ϑ).Admissible ∧
    (∀ l : ℝ, 0 ≤ l → (stableDriftTriple α ϑ).psi l = l ^ α + ϑ * l) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : Ω → DLoc}, IsLevyProcess (stableDriftTriple α ϑ) X P →
        HasIntegrableCharFun X P ∧
        IsBridgeLaw X P (stableDriftBridgeLaw α ϑ).toMeasure := by
  refine ⟨?_, ?_, ?_⟩
  · have hT := stableTriple_admissible hα
    refine ⟨hT.beta_nonneg, hT.measure_Iic_zero, hT.integrable_min,
      hT.infinite_variation⟩
  · intro l hl
    exact stableDriftTriple_psi_aux hα hl
  · intro Ω _ P _ X hX
    let Y : Ω → DLoc := fun ω => DLoc.addLinear ϑ (X ω)
    have hY : IsLevyProcess (stableTriple α) Y P := by
      have hXadd := hX.addLinear ϑ
      have hTeq := stableDriftTriple_eq_with_drift α ϑ
      rwa [hTeq] at hXadd
    have hintY : HasIntegrableCharFun Y P := hasIntegrableCharFun_stable hα hY
    have hX_eq : (fun ω => DLoc.addLinear (-ϑ) (Y ω)) = X := by
      funext ω
      exact DLoc_addLinear_neg_add_cancel ϑ (X ω)
    have hintX : HasIntegrableCharFun X P := by
      have h := hintY.addLinear hY (-ϑ)
      simpa only [hX_eq] using h
    have hBT := isBridgeLawTo_stableBridgeAtLaw (ϑ := ϑ) hα hY hintY
    have hB := (isBridgeLawTo_iff hY ϑ).mp hBT
    refine ⟨hintX, ?_⟩
    simpa only [stableDriftBridgeLaw, ProbabilityMeasure.toMeasure_map, hX_eq] using hB

private def cor31IsPseudometricCode (c : C(I × I, ℝ)) : Prop :=
  (∀ s : I, c (s, s) = 0) ∧
  (∀ s t : I, c (s, t) = c (t, s)) ∧
  (∀ s t u : I, c (s, u) ≤ c (s, t) + c (t, u))

private abbrev Cor31PseudometricCode := {c : C(I × I, ℝ) // cor31IsPseudometricCode c}

private lemma cor31LoopCode_mem (a : ℝ) (f : D 1 ℝ) :
    cor31IsPseudometricCode (loopCode a f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact (pathLoopPseudometric a f).self s
  · intro s t
    exact (pathLoopPseudometric a f).comm s t
  · intro s t u
    exact (pathLoopPseudometric a f).triangle s t u

private lemma cor31ContinuousPseudometric_eq_of_distance_eq
    (d e : CodedMetricMeasure.ContinuousPseudometric I)
    (h : ∀ s t : I, d.distance s t = e.distance s t) : d = e := by
  cases d with
  | mk dDist dSelf dComm dTri dCont =>
    cases e with
    | mk eDist eSelf eComm eTri eCont =>
      have hd : dDist = eDist := by
        funext s t
        exact h s t
      simp only [hd]

private def cor31ToContinuousPseudometric (c : Cor31PseudometricCode) :
    CodedMetricMeasure.ContinuousPseudometric I where
  distance s t := c.1 (s, t)
  self := c.2.1
  comm := c.2.2.1
  triangle := c.2.2.2
  continuous_distance := by
    simpa using c.1.continuous

private def cor31MeasuredGHSpaceOf (d : CodedMetricMeasure.ContinuousPseudometric I) :
    MeasuredGHSpace.{0} :=
  have : Nonempty (CodedMetricMeasure.Space d) := ⟨CodedMetricMeasure.project d 0⟩
  toMeasuredGHSpace <| CompactMeasuredSpace.of (CodedMetricMeasure.Space d)
    ⟨CodedMetricMeasure.volumeMeasure d, inferInstance⟩

private def cor31CodeGHSpace (c : Cor31PseudometricCode) : MeasuredGHSpace.{0} :=
  cor31MeasuredGHSpaceOf (cor31ToContinuousPseudometric c)

private lemma cor31ToContinuousPseudometric_loopCode (a : ℝ) (f : D 1 ℝ) :
    cor31ToContinuousPseudometric ⟨loopCode a f, cor31LoopCode_mem a f⟩ =
      pathLoopPseudometric a f := by
  apply cor31ContinuousPseudometric_eq_of_distance_eq
  intro s t
  rfl

private lemma cor31CodeGHSpace_loopCode (a : ℝ) (f : D 1 ℝ) :
    cor31CodeGHSpace ⟨loopCode a f, cor31LoopCode_mem a f⟩ = measuredPathLooptree a f := by
  change cor31MeasuredGHSpaceOf
      (cor31ToContinuousPseudometric ⟨loopCode a f, cor31LoopCode_mem a f⟩) =
    cor31MeasuredGHSpaceOf (pathLoopPseudometric a f)
  rw [cor31ToContinuousPseudometric_loopCode]

private lemma cor31Continuous_codeGHSpace : Continuous cor31CodeGHSpace := by
  rw [Metric.continuous_iff]
  intro c ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  intro c' hc'
  have hpoint : ∀ s t : I, |c'.1 (s, t) - c.1 (s, t)| ≤ dist c' c := by
    intro s t
    have h := ContinuousMap.dist_apply_le_dist (f := c'.1) (g := c.1) (s, t)
    simpa [Real.dist_eq, Subtype.dist_eq] using h
  have hdist_eq :
      dist (cor31CodeGHSpace c') (cor31CodeGHSpace c) =
        ghpDistance
          ((volume : Measure I).map
            (CodedMetricMeasure.project (cor31ToContinuousPseudometric c')))
          ((volume : Measure I).map
            (CodedMetricMeasure.project (cor31ToContinuousPseudometric c))) := by
    change dist (cor31MeasuredGHSpaceOf (cor31ToContinuousPseudometric c'))
      (cor31MeasuredGHSpaceOf (cor31ToContinuousPseudometric c)) = _
    unfold cor31MeasuredGHSpaceOf
    rw [MeasuredGHSpace.dist_toMeasuredGHSpace]
    simp only [CompactMeasuredSpace.distance, CompactMeasuredSpace.of,
      CodedMetricMeasure.volumeMeasure, CodedMetricMeasure.codingMeasure,
      ProbabilityMeasure.toMeasure]
  have hη : (0 : ℝ) < ε / 4 := by positivity
  have hdis : ∀ s t : I,
      |dist (CodedMetricMeasure.project (cor31ToContinuousPseudometric c') s)
          (CodedMetricMeasure.project (cor31ToContinuousPseudometric c') t) -
        dist (CodedMetricMeasure.project (cor31ToContinuousPseudometric c) s)
          (CodedMetricMeasure.project (cor31ToContinuousPseudometric c) t)| ≤
        2 * (ε / 4) := by
    intro s t
    change |c'.1 (s, t) - c.1 (s, t)| ≤ 2 * (ε / 4)
    have hlt : |c'.1 (s, t) - c.1 (s, t)| < ε / 2 :=
      lt_of_le_of_lt (hpoint s t) hc'
    linarith
  have hghp := BGW.MetricMeasure.ghpDistance_map_le_of_distortion
    (volume : Measure I)
    (CodedMetricMeasure.project (cor31ToContinuousPseudometric c'))
    (CodedMetricMeasure.project (cor31ToContinuousPseudometric c))
    (CodedMetricMeasure.measurable_project _)
    (CodedMetricMeasure.measurable_project _)
    (CodedMetricMeasure.project_surjective _)
    (CodedMetricMeasure.project_surjective _)
    hη hdis
  rw [hdist_eq]
  linarith

private lemma cor31AEMeasurable_measuredPathLooptree_of_aemeasurable_loopCode {a : ℝ}
    {Q : Measure (D 1 ℝ)} (hloop : AEMeasurable (fun f : D 1 ℝ => loopCode a f) Q) :
    AEMeasurable (measuredPathLooptree a) Q := by
  have hsub : AEMeasurable
      (fun f : D 1 ℝ =>
        (⟨loopCode a f, cor31LoopCode_mem a f⟩ : Cor31PseudometricCode)) Q :=
    hloop.subtype_mk
  have hcomp := cor31Continuous_codeGHSpace.measurable.comp_aemeasurable hsub
  exact hcomp.congr (Eventually.of_forall fun f => cor31CodeGHSpace_loopCode a f)

private lemma cor31LoopCode_eq_pathLoopDist {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ}
    (hf : NoNegJump f) (s t : I) :
    loopCode a f (s, t) = pathLoopDist a f s t := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist hf ha
  have hdist : (pathLoopPseudometric a f).distance = pathLoopDist a f := by
    unfold pathLoopPseudometric
    split_ifs with h
    · exact h.choose_spec
    · exact absurd ⟨d, hd⟩ h
  change (pathLoopPseudometric a f).distance s t = pathLoopDist a f s t
  rw [hdist]

private lemma cor31ExistsInterpolation {K : Type*} [MetricSpace K] [CompactSpace K]
    {Z : Set K} (hZ : Dense Z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : ℕ) (z : Fin q → K) (φ : Fin q → C(K, ℝ)),
      (∀ j, z j ∈ Z) ∧
      (∀ x, ∃ j, dist x (z j) < δ) ∧
      (∀ j x, 0 ≤ φ j x) ∧
      (∀ x, ∑ j, φ j x = 1) ∧
      (∀ j x, δ ≤ dist x (z j) → φ j x = 0) := by
  have hcover : (Set.univ : Set K) ⊆ ⋃ z : Z, Metric.ball (z : K) δ := by
    intro x _
    obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.mp (hZ x) δ hδ
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, by simpa [Metric.mem_ball] using hxz⟩
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set K)).elim_finite_subcover
    (fun z : Z => Metric.ball (z : K) δ) (fun _ => Metric.isOpen_ball) hcover
  let e := t.equivFin
  let zZ : Fin t.card → Z := fun j => (e.symm j : Z)
  let z : Fin t.card → K := fun j => (zZ j : K)
  have hzZ : ∀ j, z j ∈ Z := fun j => (zZ j).2
  have hzcover : ∀ x : K, ∃ j, dist x (z j) < δ := by
    intro x
    have hx := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨i, hit, hxball⟩ := hx
    let j : Fin t.card := e ⟨i, hit⟩
    refine ⟨j, ?_⟩
    have hzj : z j = (i : K) := by
      simp [z, zZ, j, e]
    simpa [hzj, Metric.mem_ball] using hxball
  let ψ : Fin t.card → C(K, ℝ) := fun j =>
    ⟨fun x => max 0 (δ - dist x (z j)), by fun_prop⟩
  have hψ_nonneg : ∀ j x, 0 ≤ ψ j x := fun j x => le_max_left _ _
  let S : C(K, ℝ) := ∑ j, ψ j
  have hSpos : ∀ x, 0 < S x := by
    intro x
    obtain ⟨j0, hj0⟩ := hzcover x
    have hψpos : 0 < ψ j0 x := by
      simp [ψ, max_eq_right (sub_pos.mpr hj0).le, sub_pos.mpr hj0]
    have hsum_eq : S x = ∑ j, ψ j x := by simp [S]
    rw [hsum_eq]
    exact lt_of_lt_of_le hψpos
      (Finset.single_le_sum (fun j _ => hψ_nonneg j x) (Finset.mem_univ j0))
  let φ : Fin t.card → C(K, ℝ) := fun j =>
    ⟨fun x => ψ j x / S x, by
      exact (ψ j).continuous.div S.continuous (fun x => (hSpos x).ne')⟩
  refine ⟨t.card, z, φ, hzZ, hzcover, ?_, ?_, ?_⟩
  · intro j x
    exact div_nonneg (hψ_nonneg j x) (hSpos x).le
  · intro x
    change ∑ j, ψ j x / S x = 1
    rw [← Finset.sum_div]
    have hSx : S x = ∑ j, ψ j x := by simp [S]
    rw [← hSx, div_self (hSpos x).ne']
  · intro j x hdist
    change ψ j x / S x = 0
    have hle : δ - dist x (z j) ≤ 0 := sub_nonpos.mpr hdist
    have hψzero : ψ j x = 0 := by simp [ψ, max_eq_left hle]
    simp [hψzero]

private lemma cor31ContinuousFinsetSumSmulContinuousMap {K : Type*}
    [MetricSpace K] [CompactSpace K] {q : ℕ} (φ : Fin q → C(K, ℝ))
    (hφ_nonneg : ∀ j x, 0 ≤ φ j x) (hφ_sum : ∀ x, ∑ j, φ j x = 1) :
    Continuous (fun v : Fin q → ℝ => ∑ j, v j • φ j) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨ε / ((q : ℝ) + 1), by positivity, fun w hw => ?_⟩
  rw [dist_comm w v] at hw
  have hnorm : ‖(∑ j, w j • φ j) - (∑ j, v j • φ j)‖ ≤ (q : ℝ) * dist v w := by
    rw [ContinuousMap.norm_le _ (mul_nonneg (Nat.cast_nonneg q) dist_nonneg)]
    intro x
    change ‖(∑ j, w j • φ j) x - (∑ j, v j • φ j) x‖ ≤ (q : ℝ) * dist v w
    have hval : ((∑ j, w j • φ j) x - (∑ j, v j • φ j) x)
        = ∑ j, (w j - v j) * φ j x := by
      simp [Finset.sum_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hval, Real.norm_eq_abs]
    calc
      |∑ j, (w j - v j) * φ j x| ≤ ∑ j, |(w j - v j) * φ j x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin q, dist v w := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have hvj : |w j - v j| ≤ dist v w := by
          have hd := dist_le_pi_dist v w j
          simpa [Real.dist_eq, abs_sub_comm] using hd
        have hφle : |φ j x| ≤ 1 := by
          rw [abs_of_nonneg (hφ_nonneg j x)]
          exact (Finset.single_le_sum (fun i _ => hφ_nonneg i x)
            (Finset.mem_univ j)).trans_eq (hφ_sum x)
        calc
          |w j - v j| * |φ j x| ≤ dist v w * 1 := by gcongr
          _ = dist v w := mul_one _
      _ = (q : ℝ) * dist v w := by simp
  have hlt : (q : ℝ) * dist v w < ε := by
    have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hmain : (q : ℝ) * (ε / ((q : ℝ) + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ hq1]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hw.le (Nat.cast_nonneg q)).trans_lt hmain
  rw [dist_eq_norm]
  exact hnorm.trans_lt hlt

private lemma cor31NormInterpolationApprox {K : Type*}
    [MetricSpace K] [CompactSpace K] {q : ℕ} {z : Fin q → K} {φ : Fin q → C(K, ℝ)}
    {δ ε : ℝ} (hε : 0 ≤ ε)
    (hφ_nonneg : ∀ j x, 0 ≤ φ j x) (hφ_sum : ∀ x, ∑ j, φ j x = 1)
    (hφ_zero : ∀ j x, δ ≤ dist x (z j) → φ j x = 0)
    {f : C(K, ℝ)} (hf : ∀ x y, dist x y ≤ δ → |f x - f y| ≤ ε) :
    ‖(∑ j, f (z j) • φ j) - f‖ ≤ ε := by
  rw [ContinuousMap.norm_le _ hε]
  intro x
  have hval : (∑ j, f (z j) • φ j) x - f x
      = ∑ j, φ j x * (f (z j) - f x) := by
    have h1 : (∑ j, f (z j) • φ j) x = ∑ j, f (z j) * φ j x := by
      simp [Finset.sum_apply]
    have h2 : f x = ∑ j, φ j x * f x := by
      calc
        f x = (∑ j, φ j x) * f x := by rw [hφ_sum x, one_mul]
        _ = ∑ j, φ j x * f x := by rw [Finset.sum_mul]
    calc
      (∑ j, f (z j) • φ j) x - f x
          = (∑ j, f (z j) * φ j x) - f x := by rw [h1]
      _ = (∑ j, f (z j) * φ j x) - ∑ j, φ j x * f x := by rw [← h2]
      _ = ∑ j, (f (z j) * φ j x - φ j x * f x) := by rw [Finset.sum_sub_distrib]
      _ = ∑ j, φ j x * (f (z j) - f x) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
  change ‖(∑ j, f (z j) • φ j) x - f x‖ ≤ ε
  rw [hval, Real.norm_eq_abs]
  calc
    |∑ j, φ j x * (f (z j) - f x)| ≤ ∑ j, |φ j x * (f (z j) - f x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, φ j x * ε := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hd : dist x (z j) ≤ δ
      · rw [abs_mul, abs_of_nonneg (hφ_nonneg j x)]
        exact mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using hf x (z j) hd)
          (hφ_nonneg j x)
      · have hge : δ ≤ dist x (z j) := le_of_not_ge hd
        have h0 : φ j x = 0 := hφ_zero j x hge
        simp [h0]
    _ = (∑ j, φ j x) * ε := by rw [Finset.sum_mul]
    _ = ε := by rw [hφ_sum x, one_mul]

private lemma cor31AEMeasurable_loopCode_of_ae_noNegJump {a : ℝ} (ha : 0 ≤ a)
    {Q : Measure (D 1 ℝ)} (hjump : ∀ᵐ f ∂Q, NoNegJump f) :
    AEMeasurable (fun f : D 1 ℝ => loopCode a f) Q := by
  classical
  let δk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδk_pos : ∀ k, 0 < δk k := fun k => by dsimp [δk]; positivity
  have hδk_tendsto : Tendsto δk atTop (𝓝 0) := by
    dsimp [δk]
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose q z φ hq using fun k : ℕ =>
    cor31ExistsInterpolation (K := I × I) (Z := Set.univ) dense_univ (hδk_pos k)
  have hφ_nonneg : ∀ k j x, 0 ≤ φ k j x := fun k j x => (hq k).2.2.1 j x
  have hφ_sum : ∀ k x, ∑ j, φ k j x = 1 := fun k x => (hq k).2.2.2.1 x
  have hφ_zero : ∀ k j x, δk k ≤ dist x (z k j) → φ k j x = 0 :=
    fun k j x => (hq k).2.2.2.2 j x
  let T : ∀ k, (Fin (q k) → ℝ) → C(I × I, ℝ) := fun k v => ∑ j, v j • φ k j
  have hT_cont : ∀ k, Continuous (T k) := fun k =>
    cor31ContinuousFinsetSumSmulContinuousMap (φ k) (hφ_nonneg k) (hφ_sum k)
  have hloop_coord_ae : ∀ x : I × I,
      ∀ᵐ f ∂Q, loopCode a f x =
        (exists_measurable_pathLoopDist a x.1 x.2).choose f := by
    intro x
    filter_upwards [hjump] with f hf
    rw [cor31LoopCode_eq_pathLoopDist ha hf x.1 x.2]
    exact (exists_measurable_pathLoopDist a x.1 x.2).choose_spec.2 f hf
  have hloop_coord : ∀ x : I × I,
      AEMeasurable (fun f : D 1 ℝ => loopCode a f x) Q := by
    intro x
    have hGmeas : Measurable
        ((exists_measurable_pathLoopDist a x.1 x.2).choose : D 1 ℝ → ℝ) :=
      (exists_measurable_pathLoopDist a x.1 x.2).choose_spec.1
    have hsymm : ∀ᵐ f ∂Q, (exists_measurable_pathLoopDist a x.1 x.2).choose f =
        loopCode a f x := by
      filter_upwards [hloop_coord_ae x] with f hf
      exact hf.symm
    exact hGmeas.aemeasurable.congr hsymm
  let F : ℕ → D 1 ℝ → C(I × I, ℝ) := fun k f =>
    T k (fun j : Fin (q k) => loopCode a f (z k j))
  have hF_meas : ∀ k, AEMeasurable (F k) Q := by
    intro k
    have hv : AEMeasurable
        (fun f : D 1 ℝ => fun j : Fin (q k) => loopCode a f (z k j)) Q := by
      rw [aemeasurable_pi_iff]
      intro j
      exact hloop_coord (z k j)
    exact (hT_cont k).measurable.comp_aemeasurable hv
  have hF_tendsto : ∀ f : D 1 ℝ,
      Tendsto (fun k => F k f) atTop (𝓝 (loopCode a f)) := by
    intro f
    have huc : UniformContinuous (loopCode a f) :=
      CompactSpace.uniformContinuous_of_continuous (loopCode a f).continuous
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δu, hδu, hmod⟩ :=
      Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity)
    filter_upwards [hδk_tendsto.eventually (Iio_mem_nhds hδu)] with k hk
    have hosc : ∀ x y : I × I, dist x y ≤ δk k →
        |(loopCode a f) x - (loopCode a f) y| ≤ ε / 2 := by
      intro x y hxy
      have hd := hmod (hxy.trans_lt hk)
      rw [Real.dist_eq] at hd
      exact hd.le
    have hnorm := cor31NormInterpolationApprox
      (K := I × I) (q := q k) (z := z k) (φ := φ k) (δ := δk k) (ε := ε / 2)
      (by positivity) (hφ_nonneg k) (hφ_sum k) (hφ_zero k) hosc
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hnorm (half_lt_self hε)
  exact aemeasurable_of_tendsto_metrizable_ae'
    (f := F) (g := fun f : D 1 ℝ => loopCode a f) hF_meas
    (Filter.Eventually.of_forall hF_tendsto)

/-- The measured looptree of the excursion is almost everywhere measurable. -/
theorem reduction_stableDriftExcursion_measuredLooptree_aemeasurable {α ϑ : ℝ} (hα : 1 < α ∧ α < 2) :
    AEMeasurable (measuredPathLooptree 1 ∘ vervaatD) (stableDriftBridgeLaw α ϑ).toMeasure := by
  obtain ⟨hT, -, hSpec⟩ := reduction_stableDriftBridge_spec (ϑ := ϑ) hα
  obtain ⟨P, hP, hX⟩ := exists_isLevyProcess hT
  have : IsProbabilityMeasure P := hP
  obtain ⟨hint, hQ⟩ := hSpec hX
  let Q := (stableDriftBridgeLaw α ϑ).toMeasure
  have hjump : ∀ᵐ f ∂Q, NoNegJump (vervaatD f) :=
    hQ.ae_noNegJump_vervaatD hT hX hint
  have hjump_map : ∀ᵐ g ∂(Q.map vervaatD), NoNegJump g :=
    (ae_map_iff measurable_vervaatD.aemeasurable measurableSet_noNegJump).mpr hjump
  have hloop : AEMeasurable (fun g : D 1 ℝ => loopCode 1 g) (Q.map vervaatD) :=
    cor31AEMeasurable_loopCode_of_ae_noNegJump (by norm_num : (0 : ℝ) ≤ 1) hjump_map
  have hmeas : AEMeasurable (measuredPathLooptree 1) (Q.map vervaatD) :=
    cor31AEMeasurable_measuredPathLooptree_of_aemeasurable_loopCode hloop
  exact hmeas.comp_quasiMeasurePreserving (measurable_vervaatD.quasiMeasurePreserving Q)

end Cor31

end LevyMaps
