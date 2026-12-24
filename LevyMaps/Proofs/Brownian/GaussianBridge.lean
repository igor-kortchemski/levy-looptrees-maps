module

public import LevyMaps.Proofs.Brownian.GaussianProcess
public import BGW.ContinuumTrees.BridgeConvergence.TriangularDensity
public import BGW.Skorokhod.ScalingMultiplication

/-!
# The bridge of a Lévy process without jumps
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.ContinuumTrees
open scoped unitInterval NNReal ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}

private lemma gb_beta_pos {T : LevyTriple} (hT : T.Admissible) (hBrownian : T.π = 0) :
    0 < T.β := by
  rcases hT.infinite_variation with h | h
  · exact h
  · simp [hBrownian] at h

private theorem gb_withDensity_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {g : α → β} (hg : Measurable g) (f : β → ℝ≥0∞) (hf : Measurable f) :
    (μ.map g).withDensity f = (μ.withDensity (fun x => f (g x))).map g := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hg hs, withDensity_apply _ (hg hs),
    setLIntegral_map hs hf hg]

private theorem gb_measurable_mulPath {T : ℝ} (hT : 0 ≤ T) (k : ℝ) :
    Measurable (BGW.Skorokhod.mulPath k : D T ℝ → D T ℝ) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (BGW.Skorokhod.mulPath k : D T ℝ → D T ℝ)
      (inferInstance : MeasurableSpace (D T ℝ)) ≤
    (inferInstance : MeasurableSpace (D T ℝ))
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := T) (E := ℝ) (S := Set.univ)
      dense_univ hT (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  exact (((measurable_eval t).const_mul k)).comap_le

private theorem gb_mulPath_bridgeD (c : ℝ≥0) :
    (BrownianD.bridgeD 1 : Measure (D 1 ℝ)).map
        (BGW.Skorokhod.mulPath (c : ℝ)) =
      (BrownianD.bridgeD c : Measure (D 1 ℝ)) := by
  rw [BrownianD.coe_bridgeD 1, BrownianD.coe_bridgeD c]
  change Measure.map (BGW.Skorokhod.mulPath (c : ℝ))
      (Measure.map (fun g : C(unitInterval, ℝ) =>
        ofContinuous (T := 1) (((1 : ℝ≥0) : ℝ) • g))
        (BrownianBridge.law : Measure C(unitInterval, ℝ))) =
    Measure.map (fun g : C(unitInterval, ℝ) =>
      ofContinuous (T := 1) ((c : ℝ) • g))
      (BrownianBridge.law : Measure C(unitInterval, ℝ))
  have hscaled1 : Measurable (fun g : C(unitInterval, ℝ) =>
      ((1 : ℝ≥0) : ℝ) • g) := by fun_prop
  rw [Measure.map_map (g := BGW.Skorokhod.mulPath (c : ℝ))
      (f := fun g : C(unitInterval, ℝ) =>
        ofContinuous (T := 1) (((1 : ℝ≥0) : ℝ) • g))
      (gb_measurable_mulPath zero_le_one (c : ℝ))
      (BrownianD.measurable_ofContinuous.comp hscaled1)]
  congr 1
  funext g
  ext t
  simp only [Function.comp_apply, NNReal.coe_one, one_smul]
  change (c : ℝ) * g t = (c : ℝ) * g t
  rfl

private theorem gb_normalDensity_mul_sq {s : ℝ} (hs : 0 < s) (v x : ℝ) :
    BGW.Probability.BridgeConvergence.normalDensity (s ^ 2 * v) (s * x) =
      BGW.Probability.BridgeConvergence.normalDensity v x / s := by
  unfold BGW.Probability.BridgeConvergence.normalDensity
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  have hexp : -(s * x) ^ 2 / (2 * (s ^ 2 * v)) = -x ^ 2 / (2 * v) := by
    rw [show -(s * x) ^ 2 = s ^ 2 * (-x ^ 2) by ring,
      show 2 * (s ^ 2 * v) = s ^ 2 * (2 * v) by ring, mul_div_mul_left _ _ hs2]
  have hsqrt : Real.sqrt (2 * Real.pi * (s ^ 2 * v)) =
      s * Real.sqrt (2 * Real.pi * v) := by
    rw [show 2 * Real.pi * (s ^ 2 * v) = s ^ 2 * (2 * Real.pi * v) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [hexp, hsqrt, div_div, mul_comm s]

private theorem gb_gaussianPrefixDensity_mulPath {s : ℝ} (hs : 0 < s) (d : ℝ)
    (a : ℝ≥0) (x : D (a : ℝ) ℝ) :
    BGW.Probability.BridgeConvergence.gaussianPrefixDensity s (-d) a
        (BGW.Skorokhod.mulPath s x) =
      BGW.Probability.BridgeConvergence.gaussianPrefixDensity 1 (-d / s) a x := by
  have hend : BGW.Probability.BridgeConvergence.endValue a (BGW.Skorokhod.mulPath s x) =
      s * BGW.Probability.BridgeConvergence.endValue a x := rfl
  simp only [BGW.Probability.BridgeConvergence.gaussianPrefixDensity, hend, one_pow, one_mul]
  have hnum : BGW.Probability.BridgeConvergence.normalDensity (s ^ 2 * (1 - (a : ℝ)))
        ((-d) * (1 - (a : ℝ)) - s * BGW.Probability.BridgeConvergence.endValue a x) =
      BGW.Probability.BridgeConvergence.normalDensity (1 - (a : ℝ))
        ((-d / s) * (1 - (a : ℝ)) - BGW.Probability.BridgeConvergence.endValue a x) / s := by
    have h := gb_normalDensity_mul_sq hs (1 - (a : ℝ))
      ((-d / s) * (1 - (a : ℝ)) - BGW.Probability.BridgeConvergence.endValue a x)
    have harg : s * ((-d / s) * (1 - (a : ℝ)) -
        BGW.Probability.BridgeConvergence.endValue a x) =
        (-d) * (1 - (a : ℝ)) - s * BGW.Probability.BridgeConvergence.endValue a x := by
      field_simp
    rw [harg] at h
    simpa only [one_pow, one_mul] using h
  have hden : BGW.Probability.BridgeConvergence.normalDensity (s ^ 2) (-d) =
      BGW.Probability.BridgeConvergence.normalDensity 1 (-d / s) / s := by
    have h := gb_normalDensity_mul_sq hs 1 (-d / s)
    have harg : s * (-d / s) = -d := by field_simp
    rw [harg] at h
    simpa only [mul_one] using h
  rw [hnum, hden]
  field_simp

private theorem gb_prefixLaw_bridgeD_mulPath (c : ℝ≥0) {a : ℝ≥0} (ha : a ≤ 1) :
    (((BGW.Probability.BridgeConvergence.prefixLaw (BrownianD.bridgeD 1) a ha :
        ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)).map
        (BGW.Skorokhod.mulPath (c : ℝ))) =
      (((BGW.Probability.BridgeConvergence.prefixLaw (BrownianD.bridgeD c) a ha :
        ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ))) := by
  have hle : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  simp only [BGW.Probability.BridgeConvergence.prefixLaw, ProbabilityMeasure.toMeasure_map]
  calc
    Measure.map (BGW.Skorokhod.mulPath (c : ℝ))
        (Measure.map (BGW.Skorokhod.restrict (E := ℝ) hle)
          (BrownianD.bridgeD 1 : Measure (D 1 ℝ))) =
      Measure.map (BGW.Skorokhod.mulPath (c : ℝ) ∘ BGW.Skorokhod.restrict (E := ℝ) hle)
        (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) :=
        Measure.map_map (gb_measurable_mulPath a.coe_nonneg (c : ℝ))
          (BGW.Skorokhod.measurable_restrict hle)
    _ = Measure.map (BGW.Skorokhod.restrict (E := ℝ) hle ∘ BGW.Skorokhod.mulPath (c : ℝ))
        (BrownianD.bridgeD 1 : Measure (D 1 ℝ)) := by
        congr 1
    _ = Measure.map (BGW.Skorokhod.restrict (E := ℝ) hle)
        (Measure.map (BGW.Skorokhod.mulPath (c : ℝ))
          (BrownianD.bridgeD 1 : Measure (D 1 ℝ))) :=
        (Measure.map_map (BGW.Skorokhod.measurable_restrict hle)
          (gb_measurable_mulPath zero_le_one (c : ℝ))).symm
    _ = Measure.map (BGW.Skorokhod.restrict (E := ℝ) hle)
        (BrownianD.bridgeD c : Measure (D 1 ℝ)) := by
        rw [gb_mulPath_bridgeD c]

private theorem gb_drifted_wiener_eq_prefixLaw
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hBrownian : T.π = 0) {a : ℝ≥0} (ha : (a : ℝ) < 1) :
    P.map (fun ω => DLoc.restrict a (X ω)) =
      (((BGW.Probability.BridgeConvergence.prefixLaw
        ((BrownianD.wienerD 1 1).map
          (BGW.Probability.BridgeConvergence.driftPath (-T.d / √(2 * T.β))))
        a (by exact_mod_cast ha.le) : ProbabilityMeasure (D (a : ℝ) ℝ)) :
          Measure (D (a : ℝ) ℝ)).map
        (BGW.Skorokhod.mulPath (√(2 * T.β)))) := by
  have hβ : 0 < T.β := gb_beta_pos hT hBrownian
  set s : ℝ := √(2 * T.β) with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set lam : ℝ := -T.d / s with hlamdef
  have hlam : s * lam = -T.d := by
    rw [hlamdef]
    field_simp
  have haNN : a ≤ 1 := by exact_mod_cast ha.le
  have hle : (a : ℝ) ≤ 1 := ha.le
  rw [map_restrict_eq_drifted_wiener hT hX hBrownian hle]
  simp only [BGW.Probability.BridgeConvergence.prefixLaw, ProbabilityMeasure.toMeasure_map,
    BrownianD.coe_wienerD]
  have hrestrict : Measurable (BGW.Skorokhod.restrict (E := ℝ) hle) :=
    BGW.Skorokhod.measurable_restrict hle
  have hdrift : Measurable (BGW.Probability.BridgeConvergence.driftPath lam) :=
    BGW.Probability.BridgeConvergence.measurable_driftPath lam
  have hmulA : Measurable (BGW.Skorokhod.mulPath s : D (a : ℝ) ℝ → D (a : ℝ) ℝ) :=
    gb_measurable_mulPath a.coe_nonneg s
  have hcomp : (fun g : C(I, ℝ) =>
        BGW.Skorokhod.restrict (E := ℝ) hle (driftedPath s T.d g)) =
      BGW.Skorokhod.mulPath s ∘ BGW.Skorokhod.restrict (E := ℝ) hle ∘
        BGW.Probability.BridgeConvergence.driftPath lam ∘
          (ofContinuous (T := 1) : C(I, ℝ) → D 1 ℝ) := by
    funext g
    ext t
    change T.d * (t : ℝ) + s * g ⟨(t : ℝ), t.2.1, t.2.2.trans hle⟩ =
      s * (g ⟨(t : ℝ), t.2.1, t.2.2.trans hle⟩ - lam * (t : ℝ))
    rw [mul_sub, ← mul_assoc, hlam]
    ring
  rw [hcomp]
  rw [Measure.map_map hdrift BrownianD.measurable_ofContinuous]
  rw [Measure.map_map hrestrict (hdrift.comp BrownianD.measurable_ofContinuous)]
  rw [Measure.map_map hmulA
    (hrestrict.comp (hdrift.comp BrownianD.measurable_ofContinuous))]

private theorem gb_gaussianPDFReal_eq_normalDensity (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal μ v x =
      BGW.Probability.BridgeConvergence.normalDensity (v : ℝ) (x - μ) := by
  rw [gaussianPDFReal_def, BGW.Probability.BridgeConvergence.normalDensity, div_eq_mul_inv]
  dsimp only
  rw [mul_comm]

private theorem gb_transitionDensity_ratio_eq
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hBrownian : T.π = 0)
    {a : ℝ≥0} (ha : (a : ℝ) < 1) (z : D (a : ℝ) ℝ) :
    transitionDensity X P (1 - a) (-(z ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩)) /
      transitionDensity X P 1 0 =
    BGW.Probability.BridgeConvergence.gaussianPrefixDensity (√(2 * T.β)) (-T.d) a z := by
  have hβ : 0 < T.β := gb_beta_pos hT hBrownian
  set s : ℝ := √(2 * T.β) with hsdef
  have hV : ((Real.toNNReal (2 * T.β) : ℝ≥0) : ℝ) = s ^ 2 := by
    rw [Real.coe_toNNReal _ (by positivity), hsdef, Real.sq_sqrt (by positivity)]
  have h1a_nn_le : a ≤ 1 := by exact_mod_cast ha.le
  have h1a_r : ((1 - a : ℝ≥0) : ℝ) = 1 - (a : ℝ) := NNReal.coe_sub h1a_nn_le
  have h1a_nn : (0 : ℝ≥0) < 1 - a := by
    change (0 : ℝ) < ((1 - a : ℝ≥0) : ℝ)
    rw [h1a_r]
    linarith
  rw [transitionDensity_eq_gaussian hT hX hint hBrownian h1a_nn,
    transitionDensity_eq_gaussian hT hX hint hBrownian (by norm_num : (0 : ℝ≥0) < 1)]
  rw [gb_gaussianPDFReal_eq_normalDensity, gb_gaussianPDFReal_eq_normalDensity]
  unfold BGW.Probability.BridgeConvergence.gaussianPrefixDensity
    BGW.Probability.BridgeConvergence.endValue
  have hV1a : ((Real.toNNReal (2 * T.β) * (1 - a) : ℝ≥0) : ℝ) =
      s ^ 2 * (1 - (a : ℝ)) := by
    rw [NNReal.coe_mul, hV, h1a_r]
  have hV1 : ((Real.toNNReal (2 * T.β) * 1 : ℝ≥0) : ℝ) = s ^ 2 := by
    rw [mul_one, hV]
  rw [hV1a, hV1, h1a_r]
  simp only [NNReal.coe_one, mul_one]
  have harg1 : -(z ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩) - T.d * (1 - (a : ℝ)) =
      (-T.d) * (1 - (a : ℝ)) - z ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩ := by ring
  have harg2 : (0 : ℝ) - T.d = -T.d := by ring
  rw [harg1, harg2]

/-- The bridge of a Lévy process without jumps is `√(2 β)` times the standard Brownian bridge. -/
theorem bridgeLaw_eq_brownianBridge (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (hBrownian : T.π = 0) :
    (Q : Measure (D 1 ℝ)) = (BrownianBridge.law : Measure C(I, ℝ)).map
      (fun g => ofContinuous (T := 1) (√(2 * T.β) • g)) := by
  have hβ : 0 < T.β := gb_beta_pos hT hBrownian
  set s : ℝ := √(2 * T.β) with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let c : ℝ≥0 := Real.toNNReal s
  have hc : (c : ℝ) = s := Real.coe_toNNReal s hs.le
  have hRHS : (BrownianBridge.law : Measure C(I, ℝ)).map
      (fun g => ofContinuous (T := 1) (s • g)) =
      (BrownianD.bridgeD c : Measure (D 1 ℝ)) := by
    rw [BrownianD.coe_bridgeD c]
    congr 1
    funext g
    rw [hc]
  have hBridge : IsBridgeLaw X P (BrownianD.bridgeD c : Measure (D 1 ℝ)) := by
    refine ⟨inferInstance, ?_, ?_⟩
    · filter_upwards [BrownianD.ae_endpoints_bridgeD c] with f hf
      exact hf.2
    · intro a ha ha0
      have haNN : a ≤ 1 := by exact_mod_cast ha.le
      have ha_lt_nn : a < 1 := by exact_mod_cast ha
      let e₀ : Set.Icc (0 : ℝ) (a : ℝ) := ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩
      let gX : Ω → D (a : ℝ) ℝ := fun ω => DLoc.restrict a (X ω)
      let f_rhs : D (a : ℝ) ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal
        (transitionDensity X P (1 - a) (-(z e₀)) / transitionDensity X P 1 0)
      have hgX : Measurable gX := (DLoc.measurable_restrict a).comp hX.measurable
      have hratio : (fun z : D (a : ℝ) ℝ =>
            transitionDensity X P (1 - a) (-(z e₀)) / transitionDensity X P 1 0) =
          BGW.Probability.BridgeConvergence.gaussianPrefixDensity s (-T.d) a := by
        funext z
        exact gb_transitionDensity_ratio_eq hT hX hint hBrownian ha z
      have hf_rhs : Measurable f_rhs := by
        change Measurable (fun z : D (a : ℝ) ℝ => ENNReal.ofReal
          (transitionDensity X P (1 - a) (-(z e₀)) / transitionDensity X P 1 0))
        have hmeas_eq : (fun z : D (a : ℝ) ℝ => ENNReal.ofReal
            (transitionDensity X P (1 - a) (-(z e₀)) / transitionDensity X P 1 0)) =
            fun z => ENNReal.ofReal
              (BGW.Probability.BridgeConvergence.gaussianPrefixDensity s (-T.d) a z) := by
          funext z
          rw [congrFun hratio z]
        rw [hmeas_eq]
        exact (BGW.Probability.BridgeConvergence.measurable_gaussianPrefixDensity s (-T.d) a).ennreal_ofReal
      have hmulA : Measurable (BGW.Skorokhod.mulPath s :
          D (a : ℝ) ℝ → D (a : ℝ) ℝ) :=
        gb_measurable_mulPath a.coe_nonneg s
      let μ : Measure (D (a : ℝ) ℝ) :=
        ((BGW.Probability.BridgeConvergence.prefixLaw
          ((BrownianD.wienerD 1 1).map
            (BGW.Probability.BridgeConvergence.driftPath (-T.d / s)))
          a haNN : ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ))
      have hLHS : (BrownianD.bridgeD c : Measure (D 1 ℝ)).map
          (BGW.Skorokhod.restrict (E := ℝ) ha.le) =
          (((BGW.Probability.BridgeConvergence.prefixLaw (BrownianD.bridgeD 1) a haNN :
            ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)).map
            (BGW.Skorokhod.mulPath s)) := by
        have hpref : (((BGW.Probability.BridgeConvergence.prefixLaw
              (BrownianD.bridgeD c) a haNN : ProbabilityMeasure (D (a : ℝ) ℝ)) :
                Measure (D (a : ℝ) ℝ))) =
            (BrownianD.bridgeD c : Measure (D 1 ℝ)).map
              (BGW.Skorokhod.restrict (E := ℝ) ha.le) := by
          simp only [BGW.Probability.BridgeConvergence.prefixLaw,
            ProbabilityMeasure.toMeasure_map]
        calc
          (BrownianD.bridgeD c : Measure (D 1 ℝ)).map
              (BGW.Skorokhod.restrict (E := ℝ) ha.le) =
              (((BGW.Probability.BridgeConvergence.prefixLaw (BrownianD.bridgeD c) a haNN :
                ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ))) := hpref.symm
          _ = (((BGW.Probability.BridgeConvergence.prefixLaw (BrownianD.bridgeD 1) a haNN :
                ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)).map
                (BGW.Skorokhod.mulPath (c : ℝ))) :=
                (gb_prefixLaw_bridgeD_mulPath c haNN).symm
          _ = (((BGW.Probability.BridgeConvergence.prefixLaw (BrownianD.bridgeD 1) a haNN :
                ProbabilityMeasure (D (a : ℝ) ℝ)) : Measure (D (a : ℝ) ℝ)).map
                (BGW.Skorokhod.mulPath s)) := by rw [hc]
      have hPmap : P.map gX = μ.map (BGW.Skorokhod.mulPath s) := by
        simpa only [hsdef, μ] using gb_drifted_wiener_eq_prefixLaw hT hX hBrownian ha
      have hRHS1 : (P.withDensity (fun ω => ENNReal.ofReal
            (transitionDensity X P (1 - a) (-DLoc.eval a (X ω)) /
              transitionDensity X P 1 0))).map gX =
          (P.map gX).withDensity f_rhs := by
        change (P.withDensity (fun ω => f_rhs (gX ω))).map gX =
          (P.map gX).withDensity f_rhs
        exact (gb_withDensity_map_eq P hgX f_rhs hf_rhs).symm
      have hμLHS : (((BGW.Probability.BridgeConvergence.prefixLaw
            (BrownianD.bridgeD 1) a haNN : ProbabilityMeasure (D (a : ℝ) ℝ)) :
              Measure (D (a : ℝ) ℝ)).map (BGW.Skorokhod.mulPath s)) =
          (μ.withDensity (fun z => ENNReal.ofReal
            (BGW.Probability.BridgeConvergence.gaussianPrefixDensity 1 (-T.d / s) a z))).map
            (BGW.Skorokhod.mulPath s) := by
        rw [BGW.Probability.BridgeConvergence.prefixLaw_bridgeD_eq_withDensity_drift
          (-T.d / s) ⟨ha0, ha_lt_nn⟩]
      have hden_eq : (fun z : D (a : ℝ) ℝ => f_rhs (BGW.Skorokhod.mulPath s z)) =
          fun z => ENNReal.ofReal
            (BGW.Probability.BridgeConvergence.gaussianPrefixDensity 1 (-T.d / s) a z) := by
        funext z
        change ENNReal.ofReal
          (transitionDensity X P (1 - a) (-(BGW.Skorokhod.mulPath s z e₀)) /
            transitionDensity X P 1 0) = _
        rw [gb_transitionDensity_ratio_eq hT hX hint hBrownian ha
            (BGW.Skorokhod.mulPath s z),
          gb_gaussianPrefixDensity_mulPath hs T.d a z]
      calc
        (BrownianD.bridgeD c : Measure (D 1 ℝ)).map
            (BGW.Skorokhod.restrict (E := ℝ) ha.le) =
            (μ.withDensity (fun z => ENNReal.ofReal
              (BGW.Probability.BridgeConvergence.gaussianPrefixDensity 1 (-T.d / s) a z))).map
              (BGW.Skorokhod.mulPath s) :=
            hLHS.trans hμLHS
        _ = (μ.withDensity (fun z => f_rhs (BGW.Skorokhod.mulPath s z))).map
              (BGW.Skorokhod.mulPath s) := by rw [hden_eq]
        _ = (μ.map (BGW.Skorokhod.mulPath s)).withDensity f_rhs :=
            (gb_withDensity_map_eq μ hmulA f_rhs hf_rhs).symm
        _ = (P.map gX).withDensity f_rhs := by rw [← hPmap]
        _ = (P.withDensity (fun ω => ENNReal.ofReal
              (transitionDensity X P (1 - a) (-DLoc.eval a (X ω)) /
                transitionDensity X P 1 0))).map gX := hRHS1.symm
  obtain ⟨Q₀, hQ₀, huniq⟩ := existsUnique_isBridgeLaw hT hX hint
  have hEq : (Q : Measure (D 1 ℝ)) = (BrownianD.bridgeD c : Measure (D 1 ℝ)) :=
    (huniq _ hQ).trans (huniq _ hBridge).symm
  exact hEq.trans hRHS.symm

end LevyMaps
