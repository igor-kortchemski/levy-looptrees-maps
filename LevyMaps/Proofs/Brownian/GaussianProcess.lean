module

public import LevyMaps.Statements.Theorem11
public import LevyMaps.Probability.GaussianLevy
public import LevyMaps.Proofs.Levy.Markov
public import BGW.Probability.LaplaceUniqueness
public import BGW.ContinuumTrees.BrownianD

/-!
# Lévy processes without jumps
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.ContinuumTrees
open scoped unitInterval NNReal ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}

/-- The path `t ↦ d t + c g(t)`. -/
def driftedPath (c d : ℝ) (g : C(I, ℝ)) : D 1 ℝ :=
  ofContinuous (T := 1) ⟨fun t : I => d * (t : ℝ) + c * g t, by fun_prop⟩

/-- The Gaussian density is continuous, including at zero variance. -/
private lemma continuous_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    Continuous (gaussianPDFReal μ v) := by
  rw [gaussianPDFReal_def]
  fun_prop

/-- With zero Lévy measure, admissibility forces a positive Gaussian coefficient. -/
private lemma beta_pos_of_pi_zero (hT : T.Admissible) (hπ : T.π = 0) : 0 < T.β := by
  rcases hT.infinite_variation with hβ | hdiv
  · exact hβ
  · exfalso
    have hzero : (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r ∂T.π) = 0 := by
      rw [hπ]
      simp
    rw [hzero] at hdiv
    exact ENNReal.zero_ne_top hdiv

/-- The exponent of a Gaussian Laplace transform has positive variance whenever `β > 0`. -/
private lemma toNNReal_two_beta_mul_ne_zero {β : ℝ} {t : ℝ≥0} (hβ : 0 < β) (ht : 0 < t) :
    Real.toNNReal (2 * β) * t ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · exact ne_of_gt (Real.toNNReal_pos.mpr (by linarith))
  · exact ne_of_gt ht

/-- A probability law with Gaussian Laplace transform has the Gaussian density. -/
private lemma transitionDensity_eq_gaussian_pdf
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hπ : T.π = 0) {t : ℝ≥0} (ht : 0 < t) :
    transitionDensity X P t =
      gaussianPDFReal (T.d * (t : ℝ)) (Real.toNNReal (2 * T.β) * t) := by
  have hβ : 0 < T.β := beta_pos_of_pi_zero hT hπ
  let v : ℝ≥0 := Real.toNNReal (2 * T.β) * t
  have hv_ne : v ≠ 0 := toNNReal_two_beta_mul_ne_zero hβ ht
  let μ : Measure ℝ := P.map fun ω => DLoc.eval t (X ω)
  let ν : Measure ℝ := gaussianReal (T.d * (t : ℝ)) v
  have hmeas : Measurable (fun ω => DLoc.eval t (X ω)) :=
    (DLoc.measurable_eval t).comp hX.measurable
  have hμ_int (s : ℝ) (hs : 0 < s) :
      Integrable (fun x : ℝ => Real.exp (-s * x)) μ := by
    have h := (laplace_eval hX t hs.le).1
    exact (integrable_map_measure (by fun_prop) hmeas.aemeasurable).mpr h
  have hν_int (s : ℝ) (hs : 0 < s) :
      Integrable (fun x : ℝ => Real.exp (-s * x)) ν := by
    have h := integrable_exp_mul_gaussianReal (μ := T.d * (t : ℝ)) (v := v) (-s)
    simpa only [neg_mul] using h
  have hv_coe : (v : ℝ) = 2 * T.β * (t : ℝ) := by
    change ((Real.toNNReal (2 * T.β) * t : ℝ≥0) : ℝ) = 2 * T.β * (t : ℝ)
    rw [NNReal.coe_mul, Real.coe_toNNReal (2 * T.β) (by linarith [hT.beta_nonneg])]
  have hν_lap (s : ℝ) :
      ∫ x : ℝ, Real.exp (-s * x) ∂ν = Real.exp ((t : ℝ) * T.psi s) := by
    have h := congrFun (mgf_id_gaussianReal (μ := T.d * (t : ℝ)) (v := v)) (-s)
    have hpsi : T.psi s = -T.d * s + T.β * s ^ 2 := by
      rw [show T.psi s = LaplaceExponent.tripletExponent T.π T.d T.β s from rfl, hπ]
      exact LaplaceExponent.tripletExponent_zero_measure T.d T.β s
    change mgf id ν (-s) = _
    rw [h]
    congr 1
    rw [hpsi, hv_coe]
    ring
  have hμ_lap (s : ℝ) (hs : 0 < s) :
      ∫ x : ℝ, Real.exp (-s * x) ∂μ = Real.exp ((t : ℝ) * T.psi s) := by
    rw [integral_map hmeas.aemeasurable (by fun_prop)]
    exact (laplace_eval hX t hs.le).2
  have hμν : μ = ν := BGW.Probability.measure_eq_of_laplace_eq_Ioi hμ_int hν_int
    (fun s hs => (hμ_lap s hs).trans (hν_lap s).symm)
  have hμ_dens : μ = volume.withDensity
      (fun x : ℝ => ENNReal.ofReal (transitionDensity X P t x)) :=
    map_eval_eq_withDensity hX hint ht
  have hν_dens : ν = volume.withDensity (gaussianPDF (T.d * (t : ℝ)) v) :=
    gaussianReal_of_var_ne_zero _ hv_ne
  have hdens_eq : volume.withDensity
      (fun x : ℝ => ENNReal.ofReal (transitionDensity X P t x)) =
      volume.withDensity (gaussianPDF (T.d * (t : ℝ)) v) := by
    rw [← hμ_dens, hμν, hν_dens]
  have hf_meas : AEMeasurable
      (fun x : ℝ => ENNReal.ofReal (transitionDensity X P t x)) volume :=
    (ENNReal.measurable_ofReal.comp
      (continuous_transitionDensity hint ht).measurable).aemeasurable
  have hg_meas : AEMeasurable (gaussianPDF (T.d * (t : ℝ)) v) volume :=
    (ENNReal.measurable_ofReal.comp
      (continuous_gaussianPDFReal (T.d * (t : ℝ)) v).measurable).aemeasurable
  have hae : (fun x : ℝ => ENNReal.ofReal (transitionDensity X P t x)) =ᵐ[volume]
      gaussianPDF (T.d * (t : ℝ)) v :=
    (withDensity_eq_iff_of_sigmaFinite hf_meas hg_meas).mp hdens_eq
  have hreal_ae : transitionDensity X P t =ᵐ[volume]
      gaussianPDFReal (T.d * (t : ℝ)) v := by
    filter_upwards [hae] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (transitionDensity_nonneg hX hint ht x)
      (gaussianPDFReal_nonneg _ _ _)).mp hx
  exact ((continuous_transitionDensity hint ht).ae_eq_iff_eq volume
    (continuous_gaussianPDFReal _ _)).mp hreal_ae

/-- A Lévy process without jumps has Gaussian transition densities, with mean `d t` and variance
`2 β t`. -/
theorem transitionDensity_eq_gaussian (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hBrownian : T.π = 0) {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    transitionDensity X P t x =
      gaussianPDFReal (T.d * (t : ℝ)) (Real.toNNReal (2 * T.β) * t) x := by
  exact congrFun (transitionDensity_eq_gaussian_pdf hT hX hint hBrownian ht) x

/-- The drifted scaled Brownian motion as a `DLoc`-valued process. -/
private noncomputable def brownianDLoc (d c : ℝ) (ω : ℝ≥0 → ℝ) : DLoc :=
  ⟨fun t => d * (t : ℝ) + c * (brownian t ω - brownian 0 ω), by
    have h1 : Continuous (fun t : ℝ≥0 => brownian t ω) := continuous_brownian ω
    have h2 : Continuous (fun t : ℝ≥0 => (t : ℝ)) := continuous_subtype_val
    exact ((continuous_const.mul h2).add
      (continuous_const.mul (h1.sub continuous_const))).isCadlag⟩

/-- Evaluation of the drifted scaled Brownian path. -/
private lemma brownianDLoc_eval (d c : ℝ) (ω : ℝ≥0 → ℝ) (t : ℝ≥0) :
    DLoc.eval t (brownianDLoc d c ω) =
      d * (t : ℝ) + c * (brownian t ω - brownian 0 ω) := rfl

/-- The `DLoc`-valued drifted Brownian motion is measurable. -/
private lemma measurable_brownianDLoc (d c : ℝ) :
    Measurable (brownianDLoc d c) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (brownianDLoc d c)
      (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp]
  change MeasurableSpace.comap (fun ω => DLoc.eval t (brownianDLoc d c ω)) inferInstance ≤ _
  have hmeas : Measurable (fun ω : ℝ≥0 → ℝ =>
      DLoc.eval t (brownianDLoc d c ω)) := by
    simp only [brownianDLoc_eval]
    exact measurable_const.add (measurable_const.mul
      ((measurable_brownian t).sub (measurable_brownian 0)))
  exact hmeas.comap_le

/-- Independent increments of the drifted scaled Brownian motion. -/
private lemma indep_brownianDLoc (d c : ℝ) :
    HasIndepIncrements (fun t ω => DLoc.eval t (brownianDLoc d c ω)) gaussianLimit := by
  have hBr : IsPreBrownianReal brownian gaussianLimit :=
    isBrownianReal_brownian.toIsPreBrownianReal
  intro n t ht
  let g : Fin n → ℝ → ℝ := fun i y =>
    d * (((t i.succ : ℝ≥0) : ℝ) - ((t i.castSucc : ℝ≥0) : ℝ)) + c * y
  have hbase : iIndepFun (fun (i : Fin n) ω =>
      brownian (t i.succ) ω - brownian (t i.castSucc) ω) gaussianLimit :=
    hBr.hasIndepIncrements n t ht
  have hg : ∀ i, Measurable (g i) := fun i => by
    dsimp [g]
    fun_prop
  have hcomp : iIndepFun (fun (i : Fin n) ω =>
      g i (brownian (t i.succ) ω - brownian (t i.castSucc) ω)) gaussianLimit :=
    hbase.comp g hg
  refine hcomp.congr ?_
  intro i
  filter_upwards with ω
  simp only [brownianDLoc_eval, g]
  ring

/-- Stationary increments of the drifted scaled Brownian motion. -/
private lemma stationary_brownianDLoc (d c : ℝ) (s t : ℝ≥0) :
    IdentDistrib
      (fun ω => DLoc.eval (s + t) (brownianDLoc d c ω) -
        DLoc.eval s (brownianDLoc d c ω))
      (fun ω => DLoc.eval t (brownianDLoc d c ω)) gaussianLimit gaussianLimit := by
  have hBr : IsPreBrownianReal brownian gaussianLimit :=
    isBrownianReal_brownian.toIsPreBrownianReal
  have hdist_st : nndist (s + t).1 s.1 = t := by
    apply NNReal.eq
    rw [coe_nndist, Real.dist_eq]
    rw [show (s + t).1 - s.1 = (t : ℝ) by
      change ((s + t : ℝ≥0) : ℝ) - ((s : ℝ≥0) : ℝ) = (t : ℝ)
      push_cast
      ring]
    exact abs_of_nonneg t.2
  have hdist_t0 : nndist t.1 (0 : ℝ≥0).1 = t := by
    apply NNReal.eq
    rw [coe_nndist, Real.dist_eq]
    rw [show t.1 - (0 : ℝ≥0).1 = (t : ℝ) by
      change ((t : ℝ≥0) : ℝ) - ((0 : ℝ≥0) : ℝ) = (t : ℝ)
      push_cast
      ring]
    exact abs_of_nonneg t.2
  have hsub_law : HasLaw (fun ω : ℝ≥0 → ℝ => brownian (s + t) ω - brownian s ω)
      (gaussianReal 0 t) gaussianLimit := by
    have h := hBr.hasLaw_sub (s + t) s
    rw [Pi.sub_def, hdist_st] at h
    exact h
  have hlaw_t : HasLaw (fun ω : ℝ≥0 → ℝ => brownian t ω - brownian 0 ω)
      (gaussianReal 0 t) gaussianLimit := by
    have h := hBr.hasLaw_sub t 0
    rw [Pi.sub_def, hdist_t0] at h
    exact h
  let φ : ℝ → ℝ := fun y => d * (t : ℝ) + c * y
  have hφ : Measurable φ := by
    dsimp [φ]
    fun_prop
  have hlaw1_raw : HasLaw
      (fun ω : ℝ≥0 → ℝ => φ (brownian (s + t) ω - brownian s ω))
      ((gaussianReal 0 t).map φ) gaussianLimit :=
    (hasLaw_map hφ.aemeasurable).comp hsub_law
  have hlaw2_raw : HasLaw
      (fun ω : ℝ≥0 → ℝ => φ (brownian t ω - brownian 0 ω))
      ((gaussianReal 0 t).map φ) gaussianLimit :=
    (hasLaw_map hφ.aemeasurable).comp hlaw_t
  have hlaw1 : HasLaw
      (fun ω => DLoc.eval (s + t) (brownianDLoc d c ω) -
        DLoc.eval s (brownianDLoc d c ω))
      ((gaussianReal 0 t).map φ) gaussianLimit := by
    refine hlaw1_raw.congr ?_
    filter_upwards with ω
    simp only [brownianDLoc_eval, φ, NNReal.coe_add]
    ring
  have hlaw2 : HasLaw (fun ω => DLoc.eval t (brownianDLoc d c ω))
      ((gaussianReal 0 t).map φ) gaussianLimit := by
    refine hlaw2_raw.congr ?_
    filter_upwards with ω
    simp only [brownianDLoc_eval, φ]
  exact ⟨hlaw1.aemeasurable, hlaw2.aemeasurable,
    hlaw1.map_eq.trans hlaw2.map_eq.symm⟩

/-- Laplace transform of the drifted scaled Brownian motion. -/
private lemma laplace_brownianDLoc (_hT : T.Admissible) (hπ : T.π = 0) (c : ℝ)
    (hc : c ^ 2 = 2 * T.β) (l : ℝ) (_hl : 0 ≤ l) :
    Integrable (fun ω => Real.exp (-l * DLoc.eval 1 (brownianDLoc T.d c ω))) gaussianLimit ∧
      ∫ ω, Real.exp (-l * DLoc.eval 1 (brownianDLoc T.d c ω)) ∂gaussianLimit =
        Real.exp (T.psi l) := by
  have hBr : IsPreBrownianReal brownian gaussianLimit :=
    isBrownianReal_brownian.toIsPreBrownianReal
  have hdist10 : nndist (1 : ℝ≥0).1 (0 : ℝ≥0).1 = (1 : ℝ≥0) := by
    apply NNReal.eq
    rw [coe_nndist, Real.dist_eq]
    norm_num
  have hB1_law : HasLaw (fun ω : ℝ≥0 → ℝ => brownian 1 ω - brownian 0 ω)
      (gaussianReal 0 1) gaussianLimit := by
    have h := hBr.hasLaw_sub 1 0
    rw [Pi.sub_def, hdist10] at h
    exact h
  have hpoint : (fun ω : ℝ≥0 → ℝ =>
        Real.exp (-l * DLoc.eval 1 (brownianDLoc T.d c ω))) =
      fun ω => Real.exp (-l * T.d) *
        Real.exp ((-l * c) * (brownian 1 ω - brownian 0 ω)) := by
    funext ω
    rw [brownianDLoc_eval]
    have harg : -l * (T.d * (((1 : ℝ≥0) : ℝ)) +
        c * (brownian 1 ω - brownian 0 ω)) =
        -l * T.d + (-l * c) * (brownian 1 ω - brownian 0 ω) := by
      rw [show (((1 : ℝ≥0) : ℝ)) = 1 by norm_num]
      ring
    rw [harg, Real.exp_add]
  have hmgf_raw := mgf_gaussianReal hB1_law (-l * c)
  have h_int_B1 : Integrable
      (fun ω : ℝ≥0 → ℝ => Real.exp ((-l * c) * (brownian 1 ω - brownian 0 ω)))
      gaussianLimit :=
    mgf_pos_iff.mp (by rw [hmgf_raw]; exact Real.exp_pos _)
  have hmgf_B1 : ∫ ω, Real.exp ((-l * c) * (brownian 1 ω - brownian 0 ω))
        ∂gaussianLimit = Real.exp ((1 : ℝ) * (-l * c) ^ 2 / 2) := by
    simpa only [mgf, zero_mul, zero_add, NNReal.coe_one] using hmgf_raw
  refine ⟨?_, ?_⟩
  · rw [hpoint]
    exact h_int_B1.const_mul _
  · calc
      ∫ ω, Real.exp (-l * DLoc.eval 1 (brownianDLoc T.d c ω)) ∂gaussianLimit
          = Real.exp (-l * T.d) *
              ∫ ω, Real.exp ((-l * c) * (brownian 1 ω - brownian 0 ω)) ∂gaussianLimit := by
              rw [hpoint, integral_const_mul]
      _ = Real.exp (-l * T.d) * Real.exp ((1 : ℝ) * (-l * c) ^ 2 / 2) := by
              rw [hmgf_B1]
      _ = Real.exp (T.psi l) := by
              rw [← Real.exp_add]
              congr 1
              have hpsi : T.psi l = -T.d * l + T.β * l ^ 2 := by
                rw [show T.psi l = LaplaceExponent.tripletExponent T.π T.d T.β l from rfl, hπ]
                exact LaplaceExponent.tripletExponent_zero_measure T.d T.β l
              rw [hpsi]
              have hsquare : (-l * c) ^ 2 = l ^ 2 * (2 * T.β) := by
                rw [mul_pow, hc]
                ring
              rw [hsquare]
              ring

/-- The drifted scaled Brownian motion is a Lévy process with Gaussian characteristics. -/
private lemma isLevyProcess_brownianDLoc (hT : T.Admissible) (hπ : T.π = 0) (c : ℝ)
    (hc : c ^ 2 = 2 * T.β) :
    IsLevyProcess T (brownianDLoc T.d c) gaussianLimit := by
  refine ⟨measurable_brownianDLoc T.d c, ?_, indep_brownianDLoc T.d c,
    stationary_brownianDLoc T.d c, fun l hl => laplace_brownianDLoc hT hπ c hc l hl⟩
  filter_upwards with ω
  simp [brownianDLoc_eval]

/-- Restricting the drifted path map to `[0, a]` is measurable. -/
private lemma measurable_driftedRestrict (c d : ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) :
    Measurable (fun g : C(I, ℝ) =>
      BGW.Skorokhod.restrict (E := ℝ) ha (driftedPath c d g)) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap
      (fun g : C(I, ℝ) => BGW.Skorokhod.restrict (E := ℝ) ha (driftedPath c d g))
      (inferInstance : MeasurableSpace (D a ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (T := a) (E := ℝ) (S := Set.univ)
    dense_univ ha0 (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  have hmeas : Measurable (fun g : C(I, ℝ) =>
      (BGW.Skorokhod.restrict (E := ℝ) ha (driftedPath c d g)) t) := by
    change Measurable (fun g : C(I, ℝ) =>
      d * (t : ℝ) + c * g ⟨(t : ℝ), t.property.1, t.property.2.trans ha⟩)
    have heval : Measurable (fun g : C(I, ℝ) =>
        g ⟨(t : ℝ), t.property.1, t.property.2.trans ha⟩) :=
      (continuous_eval_const _).measurable
    exact measurable_const.add (measurable_const.mul heval)
  exact hmeas.comap_le

/-- A Lévy process without jumps is, up to a time `a ≤ 1`, the drifted scaled Brownian motion. -/
theorem map_restrict_eq_drifted_wiener (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hBrownian : T.π = 0) {a : ℝ≥0} (ha : (a : ℝ) ≤ 1) :
    P.map (fun ω => DLoc.restrict a (X ω)) =
      (BrownianD.wienerPathLaw 1 1 : Measure C(I, ℝ)).map
        (fun g => BGW.Skorokhod.restrict ha (driftedPath (√(2 * T.β)) T.d g)) := by
  let c : ℝ := √(2 * T.β)
  have hc : c ^ 2 = 2 * T.β := by
    dsimp [c]
    rw [Real.sq_sqrt (by linarith [hT.beta_nonneg])]
  have hX' : IsLevyProcess T (brownianDLoc T.d c) gaussianLimit :=
    isLevyProcess_brownianDLoc hT hBrownian c hc
  have hmap := IsLevyProcess.map_eq hT hX hX'
  have hmap_restrict := congrArg (fun μ : Measure DLoc => μ.map (DLoc.restrict a)) hmap
  have hwiener : (BrownianD.wienerPathLaw 1 1 : Measure C(I, ℝ)) =
      Measure.map (BrownianD.brownianPath 1) gaussianLimit := by
    change Measure.map (fun ω => (1 : ℝ) • BrownianD.brownianPath 1 ω) gaussianLimit = _
    apply Measure.map_congr
    filter_upwards with ω
    ext t
    simp [BrownianD.brownianPath]
  have hpath : (fun ω : ℝ≥0 → ℝ =>
      DLoc.restrict a (brownianDLoc T.d c ω)) =
      (fun ω : ℝ≥0 → ℝ =>
        BGW.Skorokhod.restrict (E := ℝ) ha
          (driftedPath c T.d (BrownianD.brownianPath 1 ω))) := by
    funext ω
    ext t
    have hL : DLoc.restrict a (brownianDLoc T.d c ω) t =
        T.d * (t : ℝ) + c *
          (brownian ⟨(t : ℝ), (Set.mem_Icc.mp t.property).1⟩ ω - brownian 0 ω) := rfl
    have hR : BGW.Skorokhod.restrict (E := ℝ) ha
        (driftedPath c T.d (BrownianD.brownianPath 1 ω)) t =
        T.d * (t : ℝ) + c *
          (brownian ⟨(t : ℝ), (Set.mem_Icc.mp t.property).1⟩ ω - brownian 0 ω) := rfl
    rw [hL, hR]
  calc
    P.map (fun ω => DLoc.restrict a (X ω)) =
        (P.map X).map (DLoc.restrict a) := by
          rw [Measure.map_map (DLoc.measurable_restrict a) hX.measurable]
          rfl
    _ = (gaussianLimit.map (brownianDLoc T.d c)).map (DLoc.restrict a) := hmap_restrict
    _ = gaussianLimit.map (fun ω => DLoc.restrict a (brownianDLoc T.d c ω)) := by
        rw [Measure.map_map (DLoc.measurable_restrict a)
          (measurable_brownianDLoc T.d c)]
        rfl
    _ = gaussianLimit.map (fun ω =>
          BGW.Skorokhod.restrict (E := ℝ) ha
            (driftedPath c T.d (BrownianD.brownianPath 1 ω))) := by
        rw [hpath]
    _ = (Measure.map (BrownianD.brownianPath 1) gaussianLimit).map
          (fun g => BGW.Skorokhod.restrict (E := ℝ) ha
            (driftedPath c T.d g)) := by
        exact (Measure.map_map
          (measurable_driftedRestrict c T.d a.2 ha)
          (BrownianD.measurable_brownianPath 1)).symm
    _ = (BrownianD.wienerPathLaw 1 1 : Measure C(I, ℝ)).map
          (fun g => BGW.Skorokhod.restrict (E := ℝ) ha
            (driftedPath c T.d g)) := by
        rw [hwiener]
    _ = (BrownianD.wienerPathLaw 1 1 : Measure C(I, ℝ)).map
          (fun g => BGW.Skorokhod.restrict ha
            (driftedPath (√(2 * T.β)) T.d g)) := by
        rfl

end LevyMaps
