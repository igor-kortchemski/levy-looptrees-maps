module

public import LevyMaps.Statements.LabelledLooptree
public import LevyMaps.Proofs.Theorem11.Bridge
public import LevyMaps.Proofs.Theorem11.Density

/-!
# Existence and uniqueness of the bridges to any endpoint

The bridge of `X` to `x`, minus `t ↦ x t`, is the bridge to `0` of the Lévy process `X_t - x t`.
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod
open scoped NNReal unitInterval

/-- The path `t ↦ f(t) + c t`. -/
noncomputable def addLinear (c : ℝ) (f : D 1 ℝ) : D 1 ℝ where
  toFun t := f t + c * t
  isCadlag' := by
    let F : Set.Icc (0 : ℝ) 1 → ℝ := f
    let g : Set.Icc (0 : ℝ) 1 → ℝ := fun t => c * (t : ℝ)
    have hlin : IsCadlag g := (continuous_const.mul continuous_subtype_val).isCadlag
    have hfun : (F + g) = fun t => f t + c * (t : ℝ) := by
      funext t
      exact Pi.add_apply F g t
    have h := (isCadlag f).add hlin
    rwa [hfun] at h

/-- The path `t ↦ f(t) + c t` on `[0, ∞)`. -/
noncomputable def DLoc.addLinear (c : ℝ) (f : DLoc) : DLoc :=
  ⟨fun t => f.1 t + c * t, by
    let F : ℝ≥0 → ℝ := f.1
    let g : ℝ≥0 → ℝ := fun t => c * (t : ℝ)
    have hlin : IsCadlag g := (continuous_const.mul continuous_subtype_val).isCadlag
    have hfun : (F + g) = fun t => f.1 t + c * (t : ℝ) := by
      funext t
      exact Pi.add_apply F g t
    have h := f.2.add hlin
    rwa [hfun] at h⟩

/-- `t ↦ f(t) + c t` on a general horizon. -/
private noncomputable def addLinearD (a c : ℝ) (f : D a ℝ) : D a ℝ where
  toFun t := f t + c * t
  isCadlag' := by
    let F : Set.Icc (0 : ℝ) a → ℝ := f
    let g : Set.Icc (0 : ℝ) a → ℝ := fun t => c * (t : ℝ)
    have hlin : IsCadlag g := (continuous_const.mul continuous_subtype_val).isCadlag
    have hfun : (F + g) = fun t => f t + c * (t : ℝ) := by
      funext t
      exact Pi.add_apply F g t
    have h := (isCadlag f).add hlin
    rwa [hfun] at h

private lemma addLinear_apply (c : ℝ) (f : D 1 ℝ) (t : Set.Icc (0 : ℝ) 1) :
    addLinear c f t = f t + c * (t : ℝ) := rfl

private lemma addLinearD_apply (a c : ℝ) (f : D a ℝ) (t : Set.Icc (0 : ℝ) a) :
    addLinearD a c f t = f t + c * (t : ℝ) := rfl

private lemma addLinearD_add_neg (a c : ℝ) (f : D a ℝ) :
    addLinearD a c (addLinearD a (-c) f) = f := by
  ext t
  simp only [addLinearD_apply]
  ring

private lemma addLinearD_neg_add (a c : ℝ) (f : D a ℝ) :
    addLinearD a (-c) (addLinearD a c f) = f := by
  simpa using addLinearD_add_neg a (-c) f

private lemma addLinear_add_neg (c : ℝ) (f : D 1 ℝ) :
    addLinear c (addLinear (-c) f) = f := by
  ext t
  simp only [addLinear_apply]
  ring

private lemma addLinear_eq_addLinearD (c : ℝ) : addLinear c = addLinearD 1 c := by
  funext f
  ext t
  rfl

private lemma measurable_addLinearD {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    Measurable (addLinearD a c) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (addLinearD a c)
      (inferInstance : MeasurableSpace (D a ℝ)) ≤
    (inferInstance : MeasurableSpace (D a ℝ))
  rw [measurableSpace_eq_iSup_comap_eval (T := a) (E := ℝ) (S := Set.univ)
    dense_univ ha (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def, Set.mem_univ, iSup_true]
  intro t
  have hcomp : (fun f : D a ℝ => (addLinearD a c f) t) =
      (fun x : ℝ => x + c * (t : ℝ)) ∘ (fun f : D a ℝ => f t) := by
    funext f
    rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact le_trans
    (MeasurableSpace.comap_mono (measurable_id.add_const (c * (t : ℝ))).comap_le)
    (le_iSup_of_le t le_rfl)

private lemma measurable_DLoc_addLinear (c : ℝ) : Measurable (DLoc.addLinear c) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (DLoc.addLinear c)
      (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance) ≤
    (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) inferInstance)
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  have hcomp : (DLoc.eval t ∘ DLoc.addLinear c) =
      (fun x : ℝ => x + c * (t : ℝ)) ∘ DLoc.eval t := by
    funext f
    rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact le_trans
    (MeasurableSpace.comap_mono (measurable_id.add_const (c * (t : ℝ))).comap_le)
    (le_iSup_of_le t le_rfl)

private lemma DLoc.eval_addLinear (c : ℝ) (f : DLoc) (t : ℝ≥0) :
    DLoc.eval t (DLoc.addLinear c f) = DLoc.eval t f + c * (t : ℝ) := rfl

private lemma restrict_addLinear {a : ℝ} (ha : a ≤ 1) (c : ℝ) (f : D 1 ℝ) :
    restrict ha (addLinear c f) = addLinearD a c (restrict ha f) := by
  ext t
  rfl

private lemma DLoc.restrict_addLinear (a : ℝ≥0) (c : ℝ) (f : DLoc) :
    DLoc.restrict a (DLoc.addLinear c f) = addLinearD (a : ℝ) c (DLoc.restrict a f) := by
  ext t
  rfl

private lemma map_addLinearD_injective {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    Function.Injective (fun μ : Measure (D a ℝ) => μ.map (addLinearD a c)) := by
  intro μ ν h
  have h' := congrArg (fun ρ : Measure (D a ℝ) => ρ.map (addLinearD a (-c))) h
  simp_rw [Measure.map_map (measurable_addLinearD ha (-c)) (measurable_addLinearD ha c)] at h'
  have hcomp : (addLinearD a (-c) ∘ addLinearD a c) = id := by
    funext f
    exact addLinearD_neg_add a c f
  rw [hcomp, Measure.map_id, Measure.map_id] at h'
  exact h'

theorem measurable_addLinear (c : ℝ) : Measurable (addLinear c) := by
  rw [addLinear_eq_addLinearD c]
  exact measurable_addLinearD (a := 1) zero_le_one c

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

/-- Adding `c t` to a Lévy process with exponent `ψ` gives one with exponent `ψ(λ) - c λ`. -/
theorem IsLevyProcess.addLinear (hX : IsLevyProcess T X P) (c : ℝ) :
    IsLevyProcess { T with d := T.d + c } (fun ω => DLoc.addLinear c (X ω)) P := by
  have hProb : IsProbabilityMeasure P := inferInstance
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (measurable_DLoc_addLinear c).comp hX.measurable
  · filter_upwards [hX.start] with ω hω
    rw [DLoc.eval_addLinear, hω]
    simp
  · intro n t ht
    have hbase := hX.indep n t ht
    let k : Fin n → ℝ := fun i => c * ((t i.succ : ℝ) - (t i.castSucc : ℝ))
    have hcomp := hbase.comp (fun i x => x + k i)
      (fun i => measurable_id.add_const (k i))
    have heq : ∀ i : Fin n,
        (fun ω => ((fun x : ℝ => x + k i) ∘
          (fun ω => DLoc.eval (t i.succ) (X ω) - DLoc.eval (t i.castSucc) (X ω))) ω) =ᵐ[P]
        (fun ω => DLoc.eval (t i.succ) (DLoc.addLinear c (X ω)) -
          DLoc.eval (t i.castSucc) (DLoc.addLinear c (X ω))) := by
      intro i
      refine Filter.Eventually.of_forall fun ω => ?_
      simp only [Function.comp_apply, DLoc.eval_addLinear, k]
      ring
    exact (ProbabilityTheory.iIndepFun_congr heq).mp hcomp
  · intro s t
    let u : ℝ → ℝ := fun x => x + c * (t : ℝ)
    have hu : Measurable u := measurable_id.add_const _
    have h := (hX.stationary s t).comp (u := u) hu
    have heq1 : (u ∘ fun ω => DLoc.eval (s + t) (X ω) - DLoc.eval s (X ω)) =
        (fun ω => DLoc.eval (s + t) (DLoc.addLinear c (X ω)) -
          DLoc.eval s (DLoc.addLinear c (X ω))) := by
      funext ω
      simp only [Function.comp_apply, u, DLoc.eval_addLinear, NNReal.coe_add]
      ring
    have heq2 : (u ∘ fun ω => DLoc.eval t (X ω)) =
        (fun ω => DLoc.eval t (DLoc.addLinear c (X ω))) := by
      funext ω
      simp only [Function.comp_apply, u, DLoc.eval_addLinear]
    rw [← heq1, ← heq2]
    exact h
  · intro l hl
    have hfun : (fun ω => Real.exp (-l * DLoc.eval 1 (DLoc.addLinear c (X ω)))) =
        fun ω => Real.exp (-l * c) * Real.exp (-l * DLoc.eval 1 (X ω)) := by
      funext ω
      rw [DLoc.eval_addLinear, NNReal.coe_one]
      rw [show -l * (DLoc.eval 1 (X ω) + c * 1) =
          (-l * c) + (-l * DLoc.eval 1 (X ω)) by ring, Real.exp_add]
    constructor
    · rw [hfun]
      exact (hX.laplace l hl).1.const_mul _
    · rw [hfun, integral_const_mul, (hX.laplace l hl).2]
      have hpsi : ({ T with d := T.d + c } : LevyTriple).psi l = T.psi l - c * l := by
        simp only [LevyTriple.psi]
        rw [LaplaceExponent.tripletExponent_add_drift]
      rw [hpsi, ← Real.exp_add]
      congr 1
      ring

theorem HasIntegrableCharFun.addLinear (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (c : ℝ) : HasIntegrableCharFun (fun ω => DLoc.addLinear c (X ω)) P := by
  have hProb : IsProbabilityMeasure P := inferInstance
  intro t ht
  let μ : Measure ℝ := P.map (fun ω => DLoc.eval t (X ω))
  have hmap : P.map (fun ω => DLoc.eval t (DLoc.addLinear c (X ω))) =
      μ.map (fun z : ℝ => z + c * (t : ℝ)) := by
    let f : Ω → ℝ := fun ω => DLoc.eval t (X ω)
    let g : ℝ → ℝ := fun z => z + c * (t : ℝ)
    have hf : Measurable f := (DLoc.measurable_eval t).comp hX.measurable
    have hg : Measurable g := measurable_id.add_const (c * (t : ℝ))
    have hcomp : (fun ω => DLoc.eval t (DLoc.addLinear c (X ω))) = g ∘ f := by
      funext ω
      rfl
    have hμ : μ = P.map f := rfl
    rw [hμ, hcomp]
    exact (Measure.map_map hg hf).symm
  have hchar : charFun (μ.map (fun z : ℝ => z + c * (t : ℝ))) =
      fun u : ℝ => charFun μ u *
        Complex.exp ((inner ℝ (c * (t : ℝ)) u : ℂ) * Complex.I) := by
    funext u
    rw [charFun_map_add_const]
  rw [hmap, hchar]
  have hcont : Continuous (fun u : ℝ =>
      Complex.exp ((inner ℝ (c * (t : ℝ)) u : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)).mul continuous_const)
  have hbound : ∀ᵐ u : ℝ ∂(volume : Measure ℝ),
      ‖Complex.exp ((inner ℝ (c * (t : ℝ)) u : ℂ) * Complex.I)‖ ≤ 1 := by
    refine Filter.Eventually.of_forall fun u => ?_
    have hu : (inner ℝ (c * (t : ℝ)) u : ℂ) = ((c * (t : ℝ) * u : ℝ) : ℂ) := by
      simp only [Real.inner_apply]
    rw [hu, Complex.norm_exp_ofReal_mul_I]
  exact (hint t ht).mul_bdd hcont.aestronglyMeasurable hbound

/-- The transition densities of `X_t + c t`. -/
theorem transitionDensity_addLinear (hX : IsLevyProcess T X P) (c : ℝ) (t : ℝ≥0) (x : ℝ) :
    transitionDensity (fun ω => DLoc.addLinear c (X ω)) P t x = transitionDensity X P t (x - c * t) := by
  have hProb : IsProbabilityMeasure P := inferInstance
  let μ : Measure ℝ := P.map (fun ω => DLoc.eval t (X ω))
  have hmap : P.map (fun ω => DLoc.eval t (DLoc.addLinear c (X ω))) =
      μ.map (fun z : ℝ => z + c * (t : ℝ)) := by
    let f : Ω → ℝ := fun ω => DLoc.eval t (X ω)
    let g : ℝ → ℝ := fun z => z + c * (t : ℝ)
    have hf : Measurable f := (DLoc.measurable_eval t).comp hX.measurable
    have hg : Measurable g := measurable_id.add_const (c * (t : ℝ))
    have hcomp : (fun ω => DLoc.eval t (DLoc.addLinear c (X ω))) = g ∘ f := by
      funext ω
      rfl
    have hμ : μ = P.map f := rfl
    rw [hμ, hcomp]
    exact (Measure.map_map hg hf).symm
  unfold transitionDensity
  rw [hmap]
  congr 1
  apply congrArg Complex.re
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  dsimp only
  rw [charFun_map_add_const]
  have hexp : -(u * x * Complex.I) + ((inner ℝ (c * (t : ℝ)) u : ℂ) * Complex.I) =
      -(u * (((x - c * (t : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    simp only [Real.inner_apply]
    push_cast
    ring
  calc
    Complex.exp (-(u * x * Complex.I)) *
        (charFun μ u * Complex.exp ((inner ℝ (c * (t : ℝ)) u : ℂ) * Complex.I))
        = (Complex.exp (-(u * x * Complex.I)) *
            Complex.exp ((inner ℝ (c * (t : ℝ)) u : ℂ) * Complex.I)) * charFun μ u := by ring
    _ = Complex.exp (-(u * x * Complex.I) + (inner ℝ (c * (t : ℝ)) u : ℂ) * Complex.I) *
          charFun μ u := by rw [← Complex.exp_add]
    _ = Complex.exp (-(u * (((x - c * (t : ℝ)) : ℝ) : ℂ) * Complex.I)) * charFun μ u := by
          rw [hexp]

/-- The density `p_1` does not vanish. -/
theorem transitionDensity_one_pos (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (x : ℝ) : 0 < transitionDensity X P 1 x := by
  let Y : Ω → DLoc := fun ω => DLoc.addLinear (-x) (X ω)
  let T' : LevyTriple := { T with d := T.d + (-x) }
  have hT' : T'.Admissible :=
    ⟨hT.beta_nonneg, hT.measure_Iic_zero, hT.integrable_min, hT.infinite_variation⟩
  have hY : IsLevyProcess T' Y P := hX.addLinear (-x)
  have hYint : HasIntegrableCharFun Y P := hint.addLinear hX (-x)
  have hpos : 0 < transitionDensity Y P 1 0 :=
    transitionDensity_one_zero_pos hT' hY hYint (fun t _ hl => laplace_eval hY t hl)
  have heq : transitionDensity Y P 1 0 = transitionDensity X P 1 x := by
    have h := transitionDensity_addLinear hX (-x) 1 0
    have harg : (0 : ℝ) - (-x) * ((1 : ℝ≥0) : ℝ) = x := by
      rw [NNReal.coe_one]
      ring
    simpa [Y, harg] using h
  rwa [← heq]

private lemma bridgeWeight_addLinear (hX : IsLevyProcess T X P) (x : ℝ) (a : ℝ≥0)
    (ha : (a : ℝ) < 1) (ω : Ω) :
    ENNReal.ofReal
        (transitionDensity (fun ω => DLoc.addLinear (-x) (X ω)) P (1 - a)
          (-DLoc.eval a (DLoc.addLinear (-x) (X ω))) /
          transitionDensity (fun ω => DLoc.addLinear (-x) (X ω)) P 1 0) =
      ENNReal.ofReal
        (transitionDensity X P (1 - a) (x - DLoc.eval a (X ω)) /
          transitionDensity X P 1 x) := by
  have hProb : IsProbabilityMeasure P := inferInstance
  have ha_le : a ≤ (1 : ℝ≥0) := by exact_mod_cast ha.le
  have h1a : ((1 - a : ℝ≥0) : ℝ) = 1 - (a : ℝ) := by
    rw [NNReal.coe_sub ha_le]
    simp
  have hnum : transitionDensity (fun ω => DLoc.addLinear (-x) (X ω)) P (1 - a)
      (-DLoc.eval a (DLoc.addLinear (-x) (X ω))) =
      transitionDensity X P (1 - a) (x - DLoc.eval a (X ω)) := by
    rw [transitionDensity_addLinear hX (-x) (1 - a)
      (-DLoc.eval a (DLoc.addLinear (-x) (X ω))), h1a]
    congr 1
    simp only [DLoc.eval_addLinear]
    ring
  have hden : transitionDensity (fun ω => DLoc.addLinear (-x) (X ω)) P 1 0 =
      transitionDensity X P 1 x := by
    rw [transitionDensity_addLinear hX (-x) 1 0]
    congr 1
    rw [NNReal.coe_one]
    ring
  rw [hnum, hden]

/-- `Q` is the law of the bridge of `X` to `x` if and only if its image by `f ↦ f - x t` is the law of the
bridge to `0` of `X_t - x t`. -/
theorem isBridgeLawTo_iff (hX : IsLevyProcess T X P) (x : ℝ) :
    IsBridgeLawTo X P x Q ↔
      IsBridgeLaw (fun ω => DLoc.addLinear (-x) (X ω)) P (Q.map (addLinear (-x))) := by
  have hProb : IsProbabilityMeasure P := inferInstance
  constructor
  · intro hQ
    refine ⟨?_, ?_, ?_⟩
    · exact (Measure.isProbabilityMeasure_map_iff
        (measurable_addLinear (-x)).aemeasurable).mpr hQ.isProbabilityMeasure
    · have hset : MeasurableSet {g : D 1 ℝ | g 1 = 0} :=
        (measurable_eval (T := 1) (E := ℝ) 1) (measurableSet_singleton 0)
      rw [ae_map_iff (measurable_addLinear (-x)).aemeasurable hset]
      filter_upwards [hQ.terminal] with f hf
      change f 1 + (-x) * ((1 : Set.Icc (0 : ℝ) 1) : ℝ) = 0
      rw [hf, Set.Icc.coe_one]
      ring
    · intro a ha ha0
      have hcomm : (restrict ha.le : D 1 ℝ → D (a : ℝ) ℝ) ∘ addLinear (-x) =
          addLinearD (a : ℝ) (-x) ∘ restrict ha.le := by
        funext f
        exact restrict_addLinear ha.le (-x) f
      have hmeasX : Measurable (fun ω => DLoc.restrict a (X ω)) :=
        (DLoc.measurable_restrict a).comp hX.measurable
      calc
        (Q.map (addLinear (-x))).map (restrict ha.le)
            = Q.map ((restrict ha.le : D 1 ℝ → D (a : ℝ) ℝ) ∘ addLinear (-x)) := by
                rw [Measure.map_map (measurable_restrict ha.le) (measurable_addLinear (-x))]
        _ = Q.map (addLinearD (a : ℝ) (-x) ∘ restrict ha.le) := by rw [hcomm]
        _ = (Q.map (restrict ha.le)).map (addLinearD (a : ℝ) (-x)) :=
              (Measure.map_map (measurable_addLinearD a.coe_nonneg (-x))
                (measurable_restrict ha.le)).symm
        _ = ((P.withDensity (fun ω => ENNReal.ofReal
                (transitionDensity X P (1 - a) (x - DLoc.eval a (X ω)) /
                  transitionDensity X P 1 x))).map
              (fun ω => DLoc.restrict a (X ω))).map (addLinearD (a : ℝ) (-x)) := by
                rw [hQ.prefix_law a ha ha0]
        _ = (P.withDensity (fun ω => ENNReal.ofReal
                (transitionDensity X P (1 - a) (x - DLoc.eval a (X ω)) /
                  transitionDensity X P 1 x))).map
              (addLinearD (a : ℝ) (-x) ∘ fun ω => DLoc.restrict a (X ω)) :=
                Measure.map_map (measurable_addLinearD a.coe_nonneg (-x)) hmeasX
        _ = (P.withDensity (fun ω => ENNReal.ofReal
                (transitionDensity X P (1 - a) (x - DLoc.eval a (X ω)) /
                  transitionDensity X P 1 x))).map
              (fun ω => DLoc.restrict a (DLoc.addLinear (-x) (X ω))) := rfl
        _ = (P.withDensity (fun ω => ENNReal.ofReal
                (transitionDensity (fun ω => DLoc.addLinear (-x) (X ω)) P (1 - a)
                  (-DLoc.eval a (DLoc.addLinear (-x) (X ω))) /
                  transitionDensity (fun ω => DLoc.addLinear (-x) (X ω)) P 1 0))).map
              (fun ω => DLoc.restrict a (DLoc.addLinear (-x) (X ω))) := by
                congr 1
                exact withDensity_congr_ae (Filter.Eventually.of_forall fun ω =>
                  (bridgeWeight_addLinear hX x a ha ω).symm)
  · intro hR
    refine ⟨?_, ?_, ?_⟩
    · exact (Measure.isProbabilityMeasure_map_iff
        (measurable_addLinear (-x)).aemeasurable).mp hR.isProbabilityMeasure
    · have hset : MeasurableSet {g : D 1 ℝ | g 1 = 0} :=
        (measurable_eval (T := 1) (E := ℝ) 1) (measurableSet_singleton 0)
      have hterm := hR.terminal
      rw [ae_map_iff (measurable_addLinear (-x)).aemeasurable hset] at hterm
      filter_upwards [hterm] with f hf
      have hf' : f 1 + (-x) = 0 := by
        simpa [addLinear] using hf
      linarith
    · intro a ha ha0
      have hcomm : (restrict ha.le : D 1 ℝ → D (a : ℝ) ℝ) ∘ addLinear (-x) =
          addLinearD (a : ℝ) (-x) ∘ restrict ha.le := by
        funext f
        exact restrict_addLinear ha.le (-x) f
      have hmeasX : Measurable (fun ω => DLoc.restrict a (X ω)) :=
        (DLoc.measurable_restrict a).comp hX.measurable
      have hpref := hR.prefix_law a ha ha0
      have hleft : (Q.map (addLinear (-x))).map (restrict ha.le) =
          (Q.map (restrict ha.le)).map (addLinearD (a : ℝ) (-x)) := by
        calc
          (Q.map (addLinear (-x))).map (restrict ha.le)
              = Q.map ((restrict ha.le : D 1 ℝ → D (a : ℝ) ℝ) ∘ addLinear (-x)) := by
                  rw [Measure.map_map (measurable_restrict ha.le) (measurable_addLinear (-x))]
          _ = Q.map (addLinearD (a : ℝ) (-x) ∘ restrict ha.le) := by rw [hcomm]
          _ = (Q.map (restrict ha.le)).map (addLinearD (a : ℝ) (-x)) :=
                (Measure.map_map (measurable_addLinearD a.coe_nonneg (-x))
                  (measurable_restrict ha.le)).symm
      have hright : (P.withDensity (fun ω => ENNReal.ofReal
              (transitionDensity (fun ω => DLoc.addLinear (-x) (X ω)) P (1 - a)
                (-DLoc.eval a (DLoc.addLinear (-x) (X ω))) /
                transitionDensity (fun ω => DLoc.addLinear (-x) (X ω)) P 1 0))).map
            (fun ω => DLoc.restrict a (DLoc.addLinear (-x) (X ω))) =
          ((P.withDensity (fun ω => ENNReal.ofReal
              (transitionDensity X P (1 - a) (x - DLoc.eval a (X ω)) /
                transitionDensity X P 1 x))).map
            (fun ω => DLoc.restrict a (X ω))).map (addLinearD (a : ℝ) (-x)) := by
        rw [withDensity_congr_ae (Filter.Eventually.of_forall fun ω =>
          bridgeWeight_addLinear hX x a ha ω)]
        have hfun : (fun ω => DLoc.restrict a (DLoc.addLinear (-x) (X ω))) =
            addLinearD (a : ℝ) (-x) ∘ (fun ω => DLoc.restrict a (X ω)) := by
          funext ω
          exact (DLoc.restrict_addLinear a (-x) (X ω)).symm
        rw [hfun]
        exact (Measure.map_map (measurable_addLinearD a.coe_nonneg (-x)) hmeasX).symm
      have hmapped : (Q.map (restrict ha.le)).map (addLinearD (a : ℝ) (-x)) =
          ((P.withDensity (fun ω => ENNReal.ofReal
              (transitionDensity X P (1 - a) (x - DLoc.eval a (X ω)) /
                transitionDensity X P 1 x))).map
            (fun ω => DLoc.restrict a (X ω))).map (addLinearD (a : ℝ) (-x)) := by
        rw [← hleft, hpref, hright]
      exact map_addLinearD_injective a.coe_nonneg (-x) hmapped

theorem existsUnique_isBridgeLawTo_aux (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (x : ℝ) : ∃! Q : Measure (D 1 ℝ), IsBridgeLawTo X P x Q := by
  let Y : Ω → DLoc := fun ω => DLoc.addLinear (-x) (X ω)
  let T' : LevyTriple := { T with d := T.d + (-x) }
  have hT' : T'.Admissible :=
    ⟨hT.beta_nonneg, hT.measure_Iic_zero, hT.integrable_min, hT.infinite_variation⟩
  have hY : IsLevyProcess T' Y P := hX.addLinear (-x)
  have hYint : HasIntegrableCharFun Y P := hint.addLinear hX (-x)
  have hposY : 0 < transitionDensity Y P 1 0 :=
    transitionDensity_one_zero_pos hT' hY hYint (fun t _ hl => laplace_eval hY t hl)
  obtain ⟨R, hR, hRuniq⟩ := existsUnique_isBridgeLaw_aux hT' hY hYint hposY
  refine ⟨R.map (addLinear x), ?_, ?_⟩
  · change IsBridgeLawTo X P x (R.map (addLinear x))
    rw [isBridgeLawTo_iff hX x]
    have hmap : (R.map (addLinear x)).map (addLinear (-x)) = R := by
      calc
        (R.map (addLinear x)).map (addLinear (-x))
            = R.map (addLinear (-x) ∘ addLinear x) := by
                rw [Measure.map_map (measurable_addLinear (-x)) (measurable_addLinear x)]
        _ = R.map id := by
              rw [show addLinear (-x) ∘ addLinear x = id from by
                funext f
                simpa using addLinear_add_neg (-x) f]
        _ = R := Measure.map_id
    rwa [hmap]
  · intro Q hQ
    rw [isBridgeLawTo_iff hX x] at hQ
    have hQR : Q.map (addLinear (-x)) = R := hRuniq (Q.map (addLinear (-x))) hQ
    have hback : (Q.map (addLinear (-x))).map (addLinear x) = Q := by
      rw [Measure.map_map (measurable_addLinear x) (measurable_addLinear (-x))]
      rw [show addLinear x ∘ addLinear (-x) = id from by
        funext f
        exact addLinear_add_neg x f]
      exact Measure.map_id
    exact hback.symm.trans (congrArg (fun μ : Measure (D 1 ℝ) => μ.map (addLinear x)) hQR)

end LevyMaps
