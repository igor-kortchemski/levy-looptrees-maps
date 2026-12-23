module

public import LevyMaps.Proofs.Theorem62.BridgeLaw
public import LevyMaps.Proofs.Levy.BridgePrefix
public import BGW.Skorokhod.ShiftIncrement

/-!
# The increments of a bridge after a fixed time
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod Filter Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

/-- The left limit of `t ↦ f t + c t` at `1` is that of `f` plus `c`. -/
private lemma leftLim_addLinear_one (c : ℝ) (f : D 1 ℝ) :
    Function.leftLim (addLinear c f) 1 = Function.leftLim f 1 + c := by
  let top : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have htop : (1 : Set.Icc (0 : ℝ) 1) = top := by
    ext
    simp [top]
  rw [htop]
  have hbot : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) < top := by
    change (0 : ℝ) < 1
    norm_num
  have : (𝓝[<] top).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, hbot⟩
  apply leftLim_eq_of_tendsto
  have hf : Tendsto (fun t : Set.Icc (0 : ℝ) 1 => f t)
      (𝓝[<] top) (𝓝 (Function.leftLim f top)) :=
    (isCadlag f).tendsto_nhdsLT_leftLim top
  have hlin : Tendsto (fun t : Set.Icc (0 : ℝ) 1 => c * (t : ℝ))
      (𝓝[<] top) (𝓝 (c * (top : ℝ))) := by
    have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => c * (t : ℝ)) :=
      continuous_const.mul continuous_subtype_val
    exact (hcont.continuousAt (x := top)).tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto (fun t : Set.Icc (0 : ℝ) 1 => f t + c * (t : ℝ))
      (𝓝[<] top) (𝓝 (Function.leftLim f top + c * (top : ℝ))) :=
    hf.add hlin
  have htopval : c * (top : ℝ) = c := by
    simp [top]
  rw [htopval] at hsum
  simpa [addLinear] using hsum

/-- The bridge to `x` is almost surely left-continuous at time `1`. -/
theorem IsBridgeLawTo.ae_leftLim_one (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {x : ℝ} (hQ : IsBridgeLawTo X P x Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, Function.leftLim f 1 = x := by
  let Y : Ω → DLoc := fun ω => DLoc.addLinear (-x) (X ω)
  let T' : LevyTriple := { T with d := T.d + (-x) }
  have hT' : T'.Admissible :=
    ⟨hT.beta_nonneg, hT.measure_Iic_zero, hT.integrable_min, hT.infinite_variation⟩
  have hY : IsLevyProcess T' Y P := hX.addLinear (-x)
  have hYint : HasIntegrableCharFun Y P := hint.addLinear hX (-x)
  have hQ0 : IsBridgeLaw Y P (Q.map (addLinear (-x))) := (isBridgeLawTo_iff hX x).mp hQ
  have hposX : 0 < transitionDensity X P 1 x := transitionDensity_one_pos hT hX hint x
  have hposY : 0 < transitionDensity Y P 1 0 := by
    have h := transitionDensity_addLinear hX (-x) 1 0
    have harg : (0 : ℝ) - (-x) * (((1 : ℝ≥0) : ℝ)) = x := by
      rw [NNReal.coe_one]
      ring
    have heq : transitionDensity Y P 1 0 = transitionDensity X P 1 x := by
      simpa [Y, harg] using h
    rwa [heq]
  have hae := IsBridgeLaw.ae_leftLim_one hT' hY hYint hposY hQ0
  have hset : MeasurableSet {g : D 1 ℝ | Function.leftLim g 1 = 0} :=
    (BGW.Skorokhod.measurable_leftLim_eval (1 : Set.Icc (0 : ℝ) 1))
      (measurableSet_singleton 0)
  rw [ae_map_iff (measurable_addLinear (-x)).aemeasurable hset] at hae
  filter_upwards [hae] with f hf
  have hleft := leftLim_addLinear_one (-x) f
  rw [hleft] at hf
  have hcast : (-x) * (1 : ℝ) = -x := by ring
  have hsub : Function.leftLim f 1 + (-x) = 0 := by
    simpa only [hcast] using hf
  linarith


/-- The path `t ↦ f(t) + c t` on a general horizon. -/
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

private lemma addLinearD_apply (a c : ℝ) (f : D a ℝ) (t : Set.Icc (0 : ℝ) a) :
    addLinearD a c f t = f t + c * (t : ℝ) := rfl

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

private lemma shiftIncrement_addLinear {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (c : ℝ)
    (f : D 1 ℝ) :
    BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := a) ha0 ha1 (addLinear c f) =
      addLinearD (1 - a) c
        (BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := a) ha0 ha1 f) := by
  ext t
  simp only [BGW.Skorokhod.shiftIncrement, addLinear, addLinearD, coe_mk]
  ring

private lemma restrict_addLinear {a : ℝ} (ha : a ≤ 1) (c : ℝ) (f : D 1 ℝ) :
    BGW.Skorokhod.restrict ha (addLinear c f) =
      addLinearD a c (BGW.Skorokhod.restrict ha f) := by
  ext t
  simp only [BGW.Skorokhod.restrict, addLinear, addLinearD, coe_mk]

private lemma addLinear_comp_neg (x : ℝ) :
    (addLinear x : D 1 ℝ → D 1 ℝ) ∘ (addLinear (-x) : D 1 ℝ → D 1 ℝ) = id := by
  funext f
  ext t
  simp only [Function.comp_def, addLinear, id_eq, coe_mk]
  ring

/-- Left limits commute with shifting increments. -/
private lemma leftLim_shiftIncrement_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (f : D 1 ℝ) :
    Function.leftLim (BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := a) ha0.le ha1.le f)
        (⟨1 - a, by linarith, by linarith⟩ : Set.Icc (0 : ℝ) (1 - a)) =
      Function.leftLim f (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) -
        f (⟨a, ha0.le, ha1.le⟩ : Set.Icc (0 : ℝ) 1) := by
  let t : Set.Icc (0 : ℝ) (1 - a) := ⟨1 - a, by linarith, by linarith⟩
  let top1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hbot : (⟨0, le_rfl, by linarith⟩ : Set.Icc (0 : ℝ) (1 - a)) < t := by
    change (0 : ℝ) < 1 - a
    linarith
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, hbot⟩
  apply leftLim_eq_of_tendsto
  let inc : Set.Icc (0 : ℝ) (1 - a) → Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨a + (u : ℝ), by linarith [u.2.1], by linarith [u.2.2]⟩
  have hinc_cont : Continuous inc := by
    simpa only [inc, Pi.add_apply] using
      (continuous_const.add (continuous_subtype_val : Continuous fun u : Set.Icc (0 : ℝ) (1 - a) => (u : ℝ))).subtype_mk
        (p := fun x : ℝ => x ∈ Set.Icc (0 : ℝ) 1) (fun u : Set.Icc (0 : ℝ) (1 - a) => by
          simp only [Set.mem_Icc, Pi.add_apply]
          constructor <;> linarith [u.2.1, u.2.2])
  have hinc_t : inc t = top1 := by
    apply Subtype.ext
    change a + (1 - a) = 1
    ring
  have hmem : ∀ᶠ u in 𝓝[<] t, inc u < top1 := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    apply Subtype.coe_lt_coe.mpr
    change a + (u : ℝ) < 1
    have hu' : (u : ℝ) < 1 - a := hu
    linarith
  have hinc_tend : Tendsto inc (𝓝[<] t) (𝓝[<] top1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hmem⟩
    have hc : Tendsto inc (𝓝[<] t) (𝓝 (inc t)) :=
      hinc_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hinc_t] at hc
  have hflim := ((isCadlag f).tendsto_nhdsLT_leftLim top1).comp hinc_tend
  have hdiff := hflim.sub_const (f ⟨a, ha0.le, ha1.le⟩)
  simpa only [Function.comp_def, BGW.Skorokhod.shiftIncrement, inc, coe_mk] using hdiff

/-- Left limits commute with restriction. -/
private lemma leftLim_restrict_eq {U a : ℝ} (haU : a ≤ U) (f : D U ℝ)
    (t : Set.Icc (0 : ℝ) a) :
    Function.leftLim (BGW.Skorokhod.restrict haU f) t =
      Function.leftLim f ⟨t, t.2.1, t.2.2.trans haU⟩ := by
  by_cases ht0 : (t : ℝ) = 0
  · have hbot_t : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    have hbot_q : IsBot (⟨t, t.2.1, t.2.2.trans haU⟩ : Set.Icc (0 : ℝ) U) := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    rw [leftLim_eq_of_isBot hbot_t, leftLim_eq_of_isBot hbot_q]
    rfl
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    let z : Set.Icc (0 : ℝ) a := ⟨0, le_rfl, by linarith [t.2.1, t.2.2]⟩
    have hzt : z < t := by
      change (0 : ℝ) < (t : ℝ)
      exact htpos
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨z, hzt⟩
    apply leftLim_eq_of_tendsto
    let q : Set.Icc (0 : ℝ) U := ⟨t, t.2.1, t.2.2.trans haU⟩
    let inc : Set.Icc (0 : ℝ) a → Set.Icc (0 : ℝ) U := fun u =>
      ⟨(u : ℝ), u.2.1, u.2.2.trans haU⟩
    have hinc_cont : Continuous inc :=
      Continuous.subtype_mk continuous_subtype_val (fun u => ⟨u.2.1, u.2.2.trans haU⟩)
    have hinc_t : inc t = q := rfl
    have hmem : ∀ᶠ u in 𝓝[<] t, inc u < q := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact Subtype.coe_lt_coe.mpr hu
    have hbase : Tendsto inc (𝓝[<] t) (𝓝 (inc t)) :=
      hinc_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [hinc_t] at hbase
    have hinc_tend : Tendsto inc (𝓝[<] t) (𝓝[<] q) :=
      tendsto_nhdsWithin_iff.mpr ⟨hbase, hmem⟩
    exact ((isCadlag f).tendsto_nhdsLT_leftLim q).comp hinc_tend

/-- A Lévy process is almost surely continuous at each fixed time on each restricted path. -/
private lemma ae_leftLim_restrict_eq (hX : IsLevyProcess T X P) (U : ℝ≥0)
    (t : Set.Icc (0 : ℝ) (U : ℝ)) :
    ∀ᵐ ω ∂P, Function.leftLim (DLoc.restrict U (X ω)) t = DLoc.restrict U (X ω) t := by
  by_cases ht0 : (t : ℝ) = 0
  · have htbot : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      simpa [ht0] using u.property.1
    exact Eventually.of_forall fun ω => leftLim_eq_of_isBot htbot
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
    let d : ℕ → ℝ := fun n => (t : ℝ) / (n + 1)
    have hdpos (n : ℕ) : 0 < d n := by
      dsimp [d]
      positivity
    let r : ℕ → Set.Icc (0 : ℝ) (U : ℝ) := fun n =>
      ⟨(t : ℝ) - d n, by
        constructor
        · have hden : 1 ≤ (n + 1 : ℝ) := by norm_cast; omega
          have hdle : d n ≤ (t : ℝ) := by
            dsimp [d]
            exact div_le_self t.property.1 hden
          linarith
        · exact (sub_le_self _ (hdpos n).le).trans t.property.2⟩
    let dNN : ℕ → ℝ≥0 := fun n => ⟨d n, (hdpos n).le⟩
    let rNN : ℕ → ℝ≥0 := fun n => ⟨r n, (r n).2.1⟩
    let tNN : ℝ≥0 := ⟨t, t.2.1⟩
    have hd : Tendsto d atTop (𝓝 0) := by
      simpa [d, div_eq_mul_inv, mul_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
    have hdNN : Tendsto dNN atTop (𝓝 0) := tendsto_subtype_rng.mpr hd
    have hdNNpos (n : ℕ) : 0 < dNN n := hdpos n
    have hrd (n : ℕ) : rNN n + dNN n = tNN := by
      apply Subtype.ext
      change (t : ℝ) - d n + d n = (t : ℝ)
      ring
    have hrlt (n : ℕ) : r n < t := by
      apply Subtype.coe_lt_coe.mpr
      exact sub_lt_self _ (hdpos n)
    have hrval : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (t : ℝ)) := by
      have h := (tendsto_const_nhds (x := (t : ℝ)) (f := atTop (α := ℕ))).sub hd
      simpa [r] using h
    have hrWithin : Tendsto r atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr hrval, Eventually.of_forall hrlt⟩
    let Z : ℕ → Ω → ℝ := fun n ω => DLoc.eval (dNN n) (X ω)
    have hZmeas (n : ℕ) : Measurable (Z n) := (DLoc.measurable_eval _).comp hX.measurable
    have hZae : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
      filter_upwards [hX.start] with ω hω
      have hdWithin : Tendsto dNN atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hdNN, Eventually.of_forall hdNNpos⟩
      have hlim := ((X ω).2.isRightContinuous 0).tendsto.comp hdWithin
      change Tendsto (fun n => DLoc.eval (dNN n) (X ω)) atTop
        (𝓝 (DLoc.eval 0 (X ω))) at hlim
      simpa only [Z, hω] using hlim
    have hZzero : TendstoInMeasure P Z atTop (fun _ => 0) :=
      tendstoInMeasure_of_tendsto_ae (fun n => (hZmeas n).aestronglyMeasurable) hZae
    let Y : ℕ → Ω → ℝ := fun n ω =>
      DLoc.eval tNN (X ω) - DLoc.eval (rNN n) (X ω)
    have hYmeas (n : ℕ) : Measurable (Y n) :=
      ((DLoc.measurable_eval _).comp hX.measurable).sub
        ((DLoc.measurable_eval _).comp hX.measurable)
    have hYmap (n : ℕ) : P.map (Y n) = P.map (Z n) := by
      simpa only [Y, Z, hrd n] using (hX.stationary (rNN n) (dNN n)).map_eq
    have hYzero : TendstoInMeasure P Y atTop (fun _ => 0) := by
      intro ε hε
      have hA : MeasurableSet {x : ℝ | ε ≤ edist x 0} :=
        measurableSet_Ici.preimage (measurable_id.edist measurable_const)
      have hEq (n : ℕ) : P {ω | ε ≤ edist (Y n ω) 0} = P {ω | ε ≤ edist (Z n ω) 0} := by
        calc
          P {ω | ε ≤ edist (Y n ω) 0} = (P.map (Y n)) {x | ε ≤ edist x 0} := by
            rw [Measure.map_apply (hYmeas n) hA]
            rfl
          _ = (P.map (Z n)) {x | ε ≤ edist x 0} := by rw [hYmap n]
          _ = P {ω | ε ≤ edist (Z n ω) 0} := by
            rw [Measure.map_apply (hZmeas n) hA]
            rfl
      exact (hZzero ε hε).congr' (Eventually.of_forall fun n => (hEq n).symm)
    have hYlim : TendstoInMeasure P Y atTop (fun ω =>
        DLoc.eval tNN (X ω) - Function.leftLim (DLoc.restrict U (X ω)) t) := by
      apply tendstoInMeasure_of_tendsto_ae (fun n => (hYmeas n).aestronglyMeasurable)
      exact Eventually.of_forall fun ω => tendsto_const_nhds.sub
        (((isCadlag (DLoc.restrict U (X ω))).tendsto_nhdsLT_leftLim t).comp hrWithin)
    have hjump : (fun _ : Ω => (0 : ℝ)) =ᵐ[P] fun ω =>
        DLoc.eval tNN (X ω) - Function.leftLim (DLoc.restrict U (X ω)) t :=
      tendstoInMeasure_ae_unique hYzero hYlim
    filter_upwards [hjump] with ω hω
    change Function.leftLim (DLoc.restrict U (X ω)) t = DLoc.eval tNN (X ω)
    linarith



/-- The transition density is integrable on `ℝ`. -/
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
    have hev : Measurable (fun ω => DLoc.eval t (X ω)) :=
      (DLoc.measurable_eval t).comp hX.measurable
    rw [Measure.map_apply hev MeasurableSet.univ,
      Set.preimage_univ, measure_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    exact h.symm
  rw [hlin]
  exact ENNReal.one_lt_top

/-- The `L¹` form of the Chapman–Kolmogorov identity for transition densities. -/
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

/-- The law of the increments of the bridge after time `s`, restricted to a duration `r`, is
the bridge prefix law at time `r`. -/
private lemma map_restrict_shift_bridgeWeight_eq_bridgePrefixLaw (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hpos : 0 < transitionDensity X P 1 0) {a b : ℝ≥0} (ha : 0 < a) (hab : a + b < 1) :
    (P.withDensity (bridgeWeight X P (a + b))).map
        (fun ω => DLoc.restrict b (DLoc.shift a (X ω))) =
      bridgePrefixLaw X P b := by
  classical
  have hb1 : b < 1 := by
    have hle : (b : ℝ) ≤ (a + b : ℝ≥0) := by
      push_cast
      exact le_add_of_nonneg_left a.2
    exact lt_of_le_of_lt (by exact_mod_cast hle) hab
  have h1ab : 0 < (1 : ℝ≥0) - (a + b) := tsub_pos_of_lt hab
  have h1b : 0 < (1 : ℝ≥0) - b := tsub_pos_of_lt hb1
  let U : Ω → ℝ := fun ω => DLoc.eval a (X ω)
  let Z : Ω → DLoc := fun ω => DLoc.shift a (X ω)
  let W : Ω → D (b : ℝ) ℝ := fun ω => DLoc.restrict b (Z ω)
  let Yend : Ω → ℝ := fun ω => DLoc.eval b (Z ω)
  let F : Ω → D (b : ℝ) ℝ × ℝ := fun ω => (W ω, Yend ω)
  have hZ_meas : Measurable Z :=
    DLoc.measurable_shift.comp (measurable_const.prodMk hX.measurable)
  have hW_meas : Measurable W := (DLoc.measurable_restrict b).comp hZ_meas
  have hYend_meas : Measurable Yend := (DLoc.measurable_eval b).comp hZ_meas
  have hF_meas : Measurable F := hW_meas.prodMk hYend_meas
  have hU_meas : Measurable U := (DLoc.measurable_eval a).comp hX.measurable
  have hIndep_UZ : IndepFun U Z P := by
    let es : Set.Icc (0 : ℝ) (a : ℝ) := ⟨(a : ℝ), a.2, le_rfl⟩
    have heval : Measurable (fun p : D (a : ℝ) ℝ => p es) := measurable_eval es
    have h0 : IndepFun (fun ω => DLoc.restrict a (X ω)) Z P :=
      hX.indepFun_restrict_shift a
    have h1 : IndepFun ((fun p : D (a : ℝ) ℝ => p es) ∘
        (fun ω => DLoc.restrict a (X ω))) Z P :=
      h0.comp heval measurable_id
    have hU_eq : ((fun p : D (a : ℝ) ℝ => p es) ∘
        (fun ω => DLoc.restrict a (X ω))) = U := rfl
    rw [hU_eq] at h1
    exact h1
  have hIndep_UF : IndepFun U F P := by
    have hPairMeas : Measurable (fun p : DLoc => (DLoc.restrict b p, DLoc.eval b p)) :=
      (DLoc.measurable_restrict b).prodMk (DLoc.measurable_eval b)
    have h := hIndep_UZ.comp measurable_id hPairMeas
    simpa only [Function.comp_def, id_eq, F, W, Yend, Z] using h
  have hProd : P.map (fun ω => (U ω, F ω)) = (P.map U).prod (P.map F) :=
    hIndep_UF.map_prod_eq_prod_map_map hU_meas.aemeasurable hF_meas.aemeasurable
  have hUlaw : P.map U = volume.withDensity
      (fun x => ENNReal.ofReal (transitionDensity X P a x)) :=
    map_eval_eq_withDensity hX hint ha
  have hsum : a + ((1 : ℝ≥0) - (a + b)) = 1 - b := by
    apply NNReal.coe_injective
    have hab_le : (a + b : ℝ≥0) ≤ 1 := hab.le
    have hb_le : b ≤ 1 := le_trans (le_add_of_nonneg_left a.2) hab_le
    rw [NNReal.coe_add, NNReal.coe_sub hab_le, NNReal.coe_sub hb_le]
    push_cast
    ring
  apply Measure.ext
  intro C hC
  let K : ℝ × (D (b : ℝ) ℝ × ℝ) → ℝ≥0∞ := fun q =>
    if q.2.1 ∈ C then
      ENNReal.ofReal (transitionDensity X P (1 - (a + b)) (-(q.1 + q.2.2)) /
        transitionDensity X P 1 0)
    else 0
  have hK_meas : Measurable K := by
    have harg : Measurable (fun q : ℝ × (D (b : ℝ) ℝ × ℝ) => -(q.1 + q.2.2)) :=
      (measurable_fst.add (measurable_snd.comp measurable_snd)).neg
    have hcont : Measurable (fun q : ℝ × (D (b : ℝ) ℝ × ℝ) =>
        transitionDensity X P (1 - (a + b)) (-(q.1 + q.2.2)) /
          transitionDensity X P 1 0) :=
      ((continuous_transitionDensity hint h1ab).measurable.comp harg).div_const _
    exact Measurable.ite (hC.preimage (measurable_fst.comp measurable_snd))
      (ENNReal.measurable_ofReal.comp hcont) measurable_const
  have hcomp : (fun ω => K (U ω, F ω)) =
      (W ⁻¹' C).indicator (bridgeWeight X P (a + b)) := by
    funext ω
    have hXab : DLoc.eval (a + b) (X ω) = U ω + Yend ω := by
      dsimp only [U, Yend, Z, DLoc.eval, DLoc.shift]
      ring
    by_cases hω : W ω ∈ C
    · have hmem : ω ∈ W ⁻¹' C := hω
      rw [Set.indicator_of_mem hmem]
      simp only [K, F, W, Yend, hω, ite_true]
      rw [bridgeWeight, hXab]
    · have hnot : ω ∉ W ⁻¹' C := hω
      rw [Set.indicator_of_notMem hnot]
      simp only [K, F, W, hω, ite_false]
  have hLHS : ((P.withDensity (bridgeWeight X P (a + b))).map W) C =
      ∫⁻ ω, (W ⁻¹' C).indicator (bridgeWeight X P (a + b)) ω ∂P := by
    calc
      ((P.withDensity (bridgeWeight X P (a + b))).map W) C
          = (P.withDensity (bridgeWeight X P (a + b))) (W ⁻¹' C) := by
              rw [Measure.map_apply hW_meas hC]
      _ = ∫⁻ ω in W ⁻¹' C, bridgeWeight X P (a + b) ω ∂P := by
              rw [withDensity_apply _ (hW_meas hC)]
      _ = ∫⁻ ω, (W ⁻¹' C).indicator (bridgeWeight X P (a + b)) ω ∂P := by
              rw [lintegral_indicator (hW_meas hC)]
  have hInner : ∀ q : D (b : ℝ) ℝ × ℝ,
      ∫⁻ x, K (x, q) ∂(P.map U) =
        if q.1 ∈ C then ENNReal.ofReal (transitionDensity X P (1 - b) (-q.2)) *
          (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ else 0 := by
    intro q
    have hKq_meas : Measurable (fun x : ℝ => K (x, q)) :=
      hK_meas.comp (measurable_id.prodMk measurable_const)
    have hinner_eq : ∫⁻ x, K (x, q) ∂(P.map U) =
        ∫⁻ x, ENNReal.ofReal (transitionDensity X P a x) * K (x, q) ∂volume := by
      calc
        ∫⁻ x, K (x, q) ∂(P.map U)
            = ∫⁻ x, K (x, q) ∂(volume.withDensity
                (fun x => ENNReal.ofReal (transitionDensity X P a x))) := by rw [hUlaw]
        _ = ∫⁻ x, ENNReal.ofReal (transitionDensity X P a x) * K (x, q) ∂volume := by
                exact lintegral_withDensity_eq_lintegral_mul volume
                  (ENNReal.measurable_ofReal.comp (continuous_transitionDensity hint ha).measurable)
                  (g := fun x => K (x, q)) hKq_meas
    rw [hinner_eq]
    by_cases hq : q.1 ∈ C
    · simp only [K, hq, ite_true]
      have hconv : ∫⁻ x, ENNReal.ofReal (transitionDensity X P a x) *
            ENNReal.ofReal (transitionDensity X P (1 - (a + b)) (-(x + q.2))) ∂volume =
          ENNReal.ofReal (transitionDensity X P (1 - b) (-q.2)) := by
        have h1 := transitionDensity_add_lintegral hX hint ha h1ab (-q.2)
        rw [hsum] at h1
        calc
          ∫⁻ x, ENNReal.ofReal (transitionDensity X P a x) *
              ENNReal.ofReal (transitionDensity X P (1 - (a + b)) (-(x + q.2))) ∂volume
              = ∫⁻ x, ENNReal.ofReal (transitionDensity X P a x) *
                  ENNReal.ofReal (transitionDensity X P (1 - (a + b)) (-q.2 - x)) ∂volume := by
                  apply lintegral_congr
                  intro x
                  ring_nf
          _ = ENNReal.ofReal (transitionDensity X P (1 - b) (-q.2)) := h1
      have hfg_meas : Measurable (fun x : ℝ =>
          ENNReal.ofReal (transitionDensity X P a x) *
          ENNReal.ofReal (transitionDensity X P (1 - (a + b)) (-(x + q.2)))) :=
        (ENNReal.measurable_ofReal.comp (continuous_transitionDensity hint ha).measurable).mul
          (ENNReal.measurable_ofReal.comp
            ((continuous_transitionDensity hint h1ab).measurable.comp
              (measurable_id.add measurable_const).neg))
      calc
        ∫⁻ x, ENNReal.ofReal (transitionDensity X P a x) *
            ENNReal.ofReal (transitionDensity X P (1 - (a + b)) (-(x + q.2)) /
              transitionDensity X P 1 0) ∂volume
            = ∫⁻ x, ENNReal.ofReal (transitionDensity X P a x) *
                (ENNReal.ofReal (transitionDensity X P (1 - (a + b)) (-(x + q.2))) *
                  (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹) ∂volume := by
                apply lintegral_congr
                intro x
                rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
        _ = ∫⁻ x, (ENNReal.ofReal (transitionDensity X P a x) *
                ENNReal.ofReal (transitionDensity X P (1 - (a + b)) (-(x + q.2)))) *
                (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ ∂volume := by
                apply lintegral_congr
                intro x
                rw [mul_assoc]
        _ = (∫⁻ x, ENNReal.ofReal (transitionDensity X P a x) *
                ENNReal.ofReal (transitionDensity X P (1 - (a + b)) (-(x + q.2))) ∂volume) *
                (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ := by
                rw [lintegral_mul_const _ hfg_meas]
        _ = ENNReal.ofReal (transitionDensity X P (1 - b) (-q.2)) *
                (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ := by rw [hconv]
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
  let topb : Set.Icc (0 : ℝ) (b : ℝ) := ⟨b, b.2, le_rfl⟩
  let hB : D (b : ℝ) ℝ → ℝ≥0∞ := fun w =>
    if w ∈ C then ENNReal.ofReal (transitionDensity X P (1 - b) (-(w topb))) *
      (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ else 0
  have hB_meas : Measurable hB := by
    have heval : Measurable (fun w : D (b : ℝ) ℝ => w topb) := measurable_eval topb
    have hcont : Measurable (fun w : D (b : ℝ) ℝ =>
        transitionDensity X P (1 - b) (-(w topb))) :=
      (continuous_transitionDensity hint h1b).measurable.comp heval.neg
    exact Measurable.ite hC
      ((ENNReal.measurable_ofReal.comp hcont).mul_const _) measurable_const
  have hOuter : ∫⁻ q, (if q.1 ∈ C then
        ENNReal.ofReal (transitionDensity X P (1 - b) (-q.2)) *
          (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ else 0) ∂(P.map F) =
      ∫⁻ w, hB w ∂(P.map W) := by
    have hg_meas : Measurable (fun q : D (b : ℝ) ℝ × ℝ =>
        if q.1 ∈ C then ENNReal.ofReal (transitionDensity X P (1 - b) (-q.2)) *
          (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ else 0) := by
      have hcont : Measurable (fun q : D (b : ℝ) ℝ × ℝ =>
          transitionDensity X P (1 - b) (-q.2)) :=
        (continuous_transitionDensity hint h1b).measurable.comp measurable_snd.neg
      exact Measurable.ite (hC.preimage measurable_fst)
        ((ENNReal.measurable_ofReal.comp hcont).mul_const _) measurable_const
    have htop : ∀ ω, Yend ω = W ω topb := by
      intro ω
      rfl
    calc
      ∫⁻ q, (if q.1 ∈ C then
            ENNReal.ofReal (transitionDensity X P (1 - b) (-q.2)) *
              (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ else 0) ∂(P.map F)
          = ∫⁻ ω, (if W ω ∈ C then
              ENNReal.ofReal (transitionDensity X P (1 - b) (-Yend ω)) *
                (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ else 0) ∂P := by
              rw [lintegral_map hg_meas hF_meas]
      _ = ∫⁻ ω, hB (W ω) ∂P := by
              apply lintegral_congr
              intro ω
              simp only [hB, htop ω]
      _ = ∫⁻ w, hB w ∂(P.map W) :=
              (lintegral_map hB_meas hW_meas).symm
  have hZLaw : P.map Z = P.map X := (hX.map_eq hT (hX.shift a)).symm
  let R : Ω → D (b : ℝ) ℝ := fun ω => DLoc.restrict b (X ω)
  have hR_meas : Measurable R := (DLoc.measurable_restrict b).comp hX.measurable
  have hWLaw : P.map W = P.map R := by
    calc
      P.map W = (P.map Z).map (DLoc.restrict b) := by
          rw [Measure.map_map (DLoc.measurable_restrict b) hZ_meas]
          rfl
      _ = (P.map X).map (DLoc.restrict b) := by rw [hZLaw]
      _ = P.map R := by
          rw [Measure.map_map (DLoc.measurable_restrict b) hX.measurable]
          rfl
  have hRhs : ∫⁻ w, hB w ∂(P.map R) = bridgePrefixLaw X P b C := by
    have hpre : MeasurableSet (R ⁻¹' C) := hR_meas hC
    have h1 : ∫⁻ w, hB w ∂(P.map R) =
        ∫⁻ ω, (R ⁻¹' C).indicator (fun ω =>
          ENNReal.ofReal (transitionDensity X P (1 - b) (-DLoc.eval b (X ω))) *
            (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹) ω ∂P := by
      rw [lintegral_map hB_meas hR_meas]
      apply lintegral_congr
      intro ω
      by_cases hω : R ω ∈ C
      · have hmem : ω ∈ R ⁻¹' C := hω
        rw [Set.indicator_of_mem hmem]
        simp only [hB, R, hω, ite_true]
        have htopR : (DLoc.restrict b (X ω)) topb = DLoc.eval b (X ω) := rfl
        rw [htopR]
      · have hnot : ω ∉ R ⁻¹' C := hω
        rw [Set.indicator_of_notMem hnot]
        simp only [hB, R, hω, ite_false]
    have h2 : ∫⁻ ω, (R ⁻¹' C).indicator (fun ω =>
          ENNReal.ofReal (transitionDensity X P (1 - b) (-DLoc.eval b (X ω))) *
            (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹) ω ∂P =
        ∫⁻ ω in R ⁻¹' C, bridgeWeight X P b ω ∂P := by
      rw [lintegral_indicator hpre]
      apply lintegral_congr
      intro ω
      rw [bridgeWeight, ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv]
    have h3 : ∫⁻ ω in R ⁻¹' C, bridgeWeight X P b ω ∂P =
        ((P.withDensity (bridgeWeight X P b)).map R) C := by
      rw [Measure.map_apply hR_meas hC, withDensity_apply _ hpre]
    calc
      ∫⁻ w, hB w ∂(P.map R) = _ := h1
      _ = _ := h2
      _ = ((P.withDensity (bridgeWeight X P b)).map R) C := h3
      _ = bridgePrefixLaw X P b C := by rfl
  calc
    ((P.withDensity (bridgeWeight X P (a + b))).map W) C
        = ∫⁻ ω, K (U ω, F ω) ∂P := by rw [hLHS, hcomp]
    _ = ∫⁻ q, ∫⁻ x, K (x, q) ∂(P.map U) ∂(P.map F) := hCalc
    _ = ∫⁻ q, (if q.1 ∈ C then
          ENNReal.ofReal (transitionDensity X P (1 - b) (-q.2)) *
            (ENNReal.ofReal (transitionDensity X P 1 0))⁻¹ else 0) ∂(P.map F) := by
          apply lintegral_congr
          intro q
          exact hInner q
    _ = ∫⁻ w, hB w ∂(P.map W) := hOuter
    _ = ∫⁻ w, hB w ∂(P.map R) := by rw [hWLaw]
    _ = bridgePrefixLaw X P b C := hRhs


/-- A finite set of times strictly below `S` has a bound strictly below `S`. -/
private lemma exists_finset_bound_lt {S : ℝ} (hSpos : 0 < S)
    {s : Finset (Set.Icc (0 : ℝ) S)} (h : ∀ t ∈ s, (t : ℝ) < S) :
    ∃ b0 : ℝ, 0 ≤ b0 ∧ b0 < S ∧ ∀ t ∈ s, (t : ℝ) ≤ b0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, hSpos, by simp⟩
  | insert u s hu ih =>
      have hu_lt : (u : ℝ) < S := h u (Finset.mem_insert_self u s)
      have hs_lt : ∀ t ∈ s, (t : ℝ) < S := by
        intro t ht
        exact h t (Finset.mem_insert_of_mem ht)
      obtain ⟨b, hb0, hbS, hbs⟩ := ih hs_lt
      refine ⟨max (u : ℝ) b, ?_, ?_, ?_⟩
      · exact le_trans u.2.1 (le_max_left _ _)
      · exact max_lt hu_lt hbS
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact le_max_left _ _
        · exact le_trans (hbs t ht') (le_max_right _ _)

/-- Integrals of a bounded continuous function agree if the approximating laws agree. -/
private lemma integral_boundedContinuous_eq_of_tendsto_ae {α E : Type*}
    [MeasurableSpace α] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : ℕ → α → E} {G : α → E}
    (hF_meas : ∀ k, Measurable (F k))
    (hlaw : ∀ k, μ.map (F k) = ν.map (F k))
    (hμ : ∀ᵐ x ∂μ, Tendsto (fun k => F k x) atTop (𝓝 (G x)))
    (hν : ∀ᵐ x ∂ν, Tendsto (fun k => F k x) atTop (𝓝 (G x)))
    (φ : E →ᵇ ℝ) :
    ∫ x, φ (G x) ∂μ = ∫ x, φ (G x) ∂ν := by
  have hlimμ : Tendsto (fun k => ∫ x, φ (F k x) ∂μ) atTop
      (𝓝 (∫ x, φ (G x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖) ?_ (integrable_const _) ?_ ?_
    · intro k
      exact (φ.continuous.measurable.comp (hF_meas k)).aestronglyMeasurable
    · intro k
      exact Filter.Eventually.of_forall fun x =>
        BoundedContinuousFunction.norm_coe_le_norm φ (F k x)
    · filter_upwards [hμ] with x hx
      exact (φ.continuous.tendsto (G x)).comp hx
  have hlimν : Tendsto (fun k => ∫ x, φ (F k x) ∂ν) atTop
      (𝓝 (∫ x, φ (G x) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖) ?_ (integrable_const _) ?_ ?_
    · intro k
      exact (φ.continuous.measurable.comp (hF_meas k)).aestronglyMeasurable
    · intro k
      exact Filter.Eventually.of_forall fun x =>
        BoundedContinuousFunction.norm_coe_le_norm φ (F k x)
    · filter_upwards [hν] with x hx
      exact (φ.continuous.tendsto (G x)).comp hx
  have hfun : (fun k => ∫ x, φ (F k x) ∂μ) = fun k => ∫ x, φ (F k x) ∂ν := by
    funext k
    calc
      ∫ x, φ (F k x) ∂μ = ∫ y, φ y ∂(μ.map (F k)) :=
        (integral_map (hF_meas k).aemeasurable φ.continuous.aestronglyMeasurable).symm
      _ = ∫ y, φ y ∂(ν.map (F k)) := by rw [hlaw k]
      _ = ∫ x, φ (F k x) ∂ν :=
        integral_map (hF_meas k).aemeasurable φ.continuous.aestronglyMeasurable
  rw [hfun] at hlimμ
  exact tendsto_nhds_unique hlimμ hlimν

/-- Finite-dimensional distributions on a finite set of times are determined by the restrictions
to earlier times and by left continuity at the terminal time. -/
private lemma map_eval_finset_eq_of_prefix {S : ℝ} (hS0 : 0 ≤ S) (hSpos : 0 < S)
    {μ ν : Measure (D S ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprefix : ∀ b : ℝ≥0, 0 < b → ∀ hbS : (b : ℝ) < S,
      μ.map (BGW.Skorokhod.restrict hbS.le) =
      ν.map (BGW.Skorokhod.restrict hbS.le))
    (hμ : ∀ᵐ f : D S ℝ ∂μ, f ⟨S, hS0, le_rfl⟩ =
      Function.leftLim f ⟨S, hS0, le_rfl⟩)
    (hν : ∀ᵐ f : D S ℝ ∂ν, f ⟨S, hS0, le_rfl⟩ =
      Function.leftLim f ⟨S, hS0, le_rfl⟩)
    (s : Finset (Set.Icc (0 : ℝ) S)) :
    μ.map (fun f : D S ℝ => fun t : s => f t.val) =
      ν.map (fun f : D S ℝ => fun t : s => f t.val) := by
  classical
  let top : Set.Icc (0 : ℝ) S := ⟨S, hS0, le_rfl⟩
  let evalS : D S ℝ → (s → ℝ) := fun f t => f t.1
  by_cases htop : top ∈ s
  · let s0 : Finset (Set.Icc (0 : ℝ) S) := s.erase top
    have hs0_lt : ∀ t ∈ s0, (t : ℝ) < S := by
      intro t ht
      have hts : t ∈ s := (Finset.mem_erase.mp ht).2
      have hne : t ≠ top := (Finset.mem_erase.mp ht).1
      exact lt_of_le_of_ne t.2.2 (fun h => hne (Subtype.ext h))
    obtain ⟨b0, hb0, hb0S, hbs0⟩ := exists_finset_bound_lt hSpos hs0_lt
    have hdelta : 0 < S - b0 := sub_pos.mpr hb0S
    let bR : ℕ → ℝ := fun k => S - (S - b0) / (k + 2 : ℝ)
    have hbR_pos (k : ℕ) : 0 < bR k := by
      have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hdiv : (S - b0) / (k + 2 : ℝ) < S - b0 :=
        div_lt_self hdelta (by linarith [Nat.cast_nonneg (α := ℝ) k])
      dsimp [bR]
      linarith
    have hbR_lt (k : ℕ) : bR k < S := by
      dsimp [bR]
      have hdivpos : 0 < (S - b0) / (k + 2 : ℝ) := div_pos hdelta (by positivity)
      linarith
    have hb0_le_bR (k : ℕ) : b0 ≤ bR k := by
      have hk : (1 : ℝ) ≤ (k : ℝ) + 2 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hdiv : (S - b0) / (k + 2 : ℝ) ≤ S - b0 :=
        div_le_self hdelta.le hk
      dsimp [bR]
      linarith
    have hbR_tendsto : Tendsto bR atTop (𝓝 S) := by
      have hden : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      have hdiv : Tendsto (fun k : ℕ => (S - b0) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        hden.const_div_atTop (S - b0)
      have hsub := (tendsto_const_nhds (x := S)).sub hdiv
      simpa [bR, Nat.cast_add, Nat.cast_ofNat] using hsub
    let bNN : ℕ → ℝ≥0 := fun k => ⟨bR k, (hbR_pos k).le⟩
    have hbNN_lt (k : ℕ) : (bNN k : ℝ) < S := hbR_lt k
    have hbNN_pos (k : ℕ) : 0 < bNN k := by
      change (0 : ℝ) < bR k
      exact hbR_pos k
    have hb0_le_bNN (k : ℕ) : b0 ≤ (bNN k : ℝ) := hb0_le_bR k
    let Fk : ℕ → D S ℝ → (s → ℝ) := fun k f t =>
      if t.1 = top then f ⟨(bNN k : ℝ), (bNN k).2, (hbNN_lt k).le⟩ else f t.1
    let Gk : (k : ℕ) → D (bNN k : ℝ) ℝ → (s → ℝ) := fun k g t =>
      if ht : t.1 = top then g ⟨(bNN k : ℝ), (bNN k).2, le_rfl⟩
      else g ⟨(t.1 : ℝ), t.1.2.1,
        le_trans (hbs0 t.1 (Finset.mem_erase.mpr ⟨ht, t.2⟩)) (hb0_le_bNN k)⟩
    have hFk_meas (k : ℕ) : Measurable (Fk k) := by
      apply Measurable.of_eval
      intro t
      by_cases ht : t.1 = top
      · simp only [Fk, ht, ite_true]
        exact measurable_eval _
      · simp only [Fk, ht, ite_false]
        exact measurable_eval t.1
    have hGk_meas (k : ℕ) : Measurable (Gk k) := by
      apply Measurable.of_eval
      intro t
      by_cases ht : t.1 = top
      · simp only [Gk, ht, dite_true]
        exact measurable_eval _
      · simp only [Gk, ht, dite_false]
        exact measurable_eval _
    have hFk_eq (k : ℕ) : Fk k =
        Gk k ∘ BGW.Skorokhod.restrict ((hbNN_lt k).le) := by
      funext f t
      by_cases ht : t.1 = top
      · simp only [Function.comp_def, Fk, Gk, ht, ite_true, dite_true,
          BGW.Skorokhod.restrict, coe_mk]
      · simp only [Function.comp_def, Fk, Gk, ht, ite_false, dite_false,
          BGW.Skorokhod.restrict, coe_mk]
    have hmapFk (k : ℕ) : μ.map (Fk k) = ν.map (Fk k) := by
      have hrest : Measurable (BGW.Skorokhod.restrict (E := ℝ) (T := S)
          (a := (bNN k : ℝ)) ((hbNN_lt k).le)) :=
        measurable_restrict _
      calc
        μ.map (Fk k) =
            μ.map (Gk k ∘ BGW.Skorokhod.restrict ((hbNN_lt k).le)) := by
              rw [hFk_eq k]
        _ = (μ.map (BGW.Skorokhod.restrict ((hbNN_lt k).le))).map (Gk k) :=
              (Measure.map_map (hGk_meas k) hrest).symm
        _ = (ν.map (BGW.Skorokhod.restrict ((hbNN_lt k).le))).map (Gk k) := by
              rw [hprefix (bNN k) (hbNN_pos k) (hbNN_lt k)]
        _ = ν.map (Gk k ∘ BGW.Skorokhod.restrict ((hbNN_lt k).le)) :=
              Measure.map_map (hGk_meas k) hrest
        _ = ν.map (Fk k) := by rw [hFk_eq k]
    have hmu_conv : ∀ᵐ f ∂μ, Tendsto (fun k => Fk k f) atTop (𝓝 (evalS f)) := by
      filter_upwards [hμ] with f hftop
      rw [tendsto_pi_nhds]
      intro t
      by_cases ht : t.1 = top
      · have hb_tend : Tendsto (fun k : ℕ =>
            (⟨(bNN k : ℝ), (bNN k).2, (hbNN_lt k).le⟩ : Set.Icc (0 : ℝ) S))
              atTop (𝓝[<] top) := by
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨tendsto_subtype_rng.mpr hbR_tendsto, Filter.Eventually.of_forall fun k => ?_⟩
          exact Subtype.coe_lt_coe.mpr (hbNN_lt k)
        have hftend := ((isCadlag f).tendsto_nhdsLT_leftLim top).comp hb_tend
        have hfval : Function.leftLim f top = f top := hftop.symm
        rw [hfval] at hftend
        have hfun : (fun k => Fk k f t) =
            fun k => f ⟨(bNN k : ℝ), (bNN k).2, (hbNN_lt k).le⟩ := by
          funext k
          simp only [Fk, ht, ite_true]
        rw [hfun, show evalS f t = f top from by
          change f t.1 = f top
          rw [ht]]
        exact hftend
      · have hconst : (fun k => Fk k f t) = fun _ => f t.1 := by
          funext k
          simp only [Fk, ht, ite_false]
        rw [hconst]
        exact tendsto_const_nhds
    have hnu_conv : ∀ᵐ f ∂ν, Tendsto (fun k => Fk k f) atTop (𝓝 (evalS f)) := by
      filter_upwards [hν] with f hftop
      rw [tendsto_pi_nhds]
      intro t
      by_cases ht : t.1 = top
      · have hb_tend : Tendsto (fun k : ℕ =>
            (⟨(bNN k : ℝ), (bNN k).2, (hbNN_lt k).le⟩ : Set.Icc (0 : ℝ) S))
              atTop (𝓝[<] top) := by
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨tendsto_subtype_rng.mpr hbR_tendsto, Filter.Eventually.of_forall fun k => ?_⟩
          exact Subtype.coe_lt_coe.mpr (hbNN_lt k)
        have hftend := ((isCadlag f).tendsto_nhdsLT_leftLim top).comp hb_tend
        have hfval : Function.leftLim f top = f top := hftop.symm
        rw [hfval] at hftend
        have hfun : (fun k => Fk k f t) =
            fun k => f ⟨(bNN k : ℝ), (bNN k).2, (hbNN_lt k).le⟩ := by
          funext k
          simp only [Fk, ht, ite_true]
        rw [hfun, show evalS f t = f top from by
          change f t.1 = f top
          rw [ht]]
        exact hftend
      · have hconst : (fun k => Fk k f t) = fun _ => f t.1 := by
          funext k
          simp only [Fk, ht, ite_false]
        rw [hconst]
        exact tendsto_const_nhds
    have hevalS : Measurable evalS := Measurable.of_eval fun t => measurable_eval t.1
    let μs : Measure (s → ℝ) := μ.map evalS
    let νs : Measure (s → ℝ) := ν.map evalS
    have : IsProbabilityMeasure μs := inferInstance
    have : IsProbabilityMeasure νs := inferInstance
    change μs = νs
    apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := μs) (ν := νs)
    intro φ
    change ∫ x, φ x ∂(μ.map evalS) = ∫ x, φ x ∂(ν.map evalS)
    rw [integral_map hevalS.aemeasurable φ.continuous.aestronglyMeasurable,
      integral_map hevalS.aemeasurable φ.continuous.aestronglyMeasurable]
    exact integral_boundedContinuous_eq_of_tendsto_ae (F := Fk) (G := evalS)
      (fun k => hFk_meas k) hmapFk hmu_conv hnu_conv φ
  · have hlt : ∀ t ∈ s, (t : ℝ) < S := by
      intro t ht
      have hne : t ≠ top := fun h => htop (h ▸ ht)
      exact lt_of_le_of_ne t.2.2 (fun h => hne (Subtype.ext h))
    obtain ⟨b0, hb0, hb0S, hbs⟩ := exists_finset_bound_lt hSpos hlt
    let bR : ℝ := (b0 + S) / 2
    have hbRpos : 0 < bR := by dsimp [bR]; linarith
    have hbRlt : bR < S := by dsimp [bR]; linarith
    let b : ℝ≥0 := ⟨bR, hbRpos.le⟩
    have hb_le : (b : ℝ) ≤ S := hbRlt.le
    have hb_coe : (b : ℝ) = (b0 + S) / 2 := rfl
    have hb0_le_b : b0 ≤ (b : ℝ) := by rw [hb_coe]; linarith
    let proj : D (b : ℝ) ℝ → (s → ℝ) := fun g t =>
      g ⟨(t.1 : ℝ), t.1.2.1, le_trans (hbs t.1 t.2) hb0_le_b⟩
    have hproj : Measurable proj :=
      Measurable.of_eval fun t => measurable_eval _
    have hcomp : evalS = proj ∘ BGW.Skorokhod.restrict hb_le := by
      funext f t
      rfl
    have hrestr : Measurable (BGW.Skorokhod.restrict (E := ℝ) (T := S) hb_le) :=
      measurable_restrict hb_le
    calc
      μ.map evalS = μ.map (proj ∘ BGW.Skorokhod.restrict hb_le) := by rw [hcomp]
      _ = (μ.map (BGW.Skorokhod.restrict hb_le)).map proj :=
            (Measure.map_map hproj hrestr).symm
      _ = (ν.map (BGW.Skorokhod.restrict hb_le)).map proj := by
            rw [hprefix b hbRpos hbRlt]
      _ = ν.map (proj ∘ BGW.Skorokhod.restrict hb_le) :=
            Measure.map_map hproj hrestr
      _ = ν.map evalS := by rw [hcomp]

/-- Two probability laws on `D([0, S])` agree if all restrictions to earlier times agree and
both paths are almost surely left-continuous at `S`. -/
private lemma eq_of_prefix_restrict_eq_of_ae_leftLim_eq {S : ℝ} (hS0 : 0 ≤ S) (hSpos : 0 < S)
    {μ ν : Measure (D S ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hprefix : ∀ b : ℝ≥0, 0 < b → ∀ hbS : (b : ℝ) < S,
      μ.map (BGW.Skorokhod.restrict hbS.le) =
      ν.map (BGW.Skorokhod.restrict hbS.le))
    (hμ : ∀ᵐ f : D S ℝ ∂μ, f ⟨S, hS0, le_rfl⟩ =
      Function.leftLim f ⟨S, hS0, le_rfl⟩)
    (hν : ∀ᵐ f : D S ℝ ∂ν, f ⟨S, hS0, le_rfl⟩ =
      Function.leftLim f ⟨S, hS0, le_rfl⟩) :
    μ = ν := by
  let Pμ : ProbabilityMeasure (D S ℝ) := ⟨μ, inferInstance⟩
  let Pν : ProbabilityMeasure (D S ℝ) := ⟨ν, inferInstance⟩
  have hP : Pμ = Pν := by
    apply BGW.Skorokhod.ext_of_finiteDimensional (S := Set.univ) dense_univ hS0 (by simp)
    intro s _
    apply ProbabilityMeasure.toMeasure_injective
    have h := map_eval_finset_eq_of_prefix hS0 hSpos hprefix hμ hν s
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    simpa [Pμ, Pν] using h
  exact congrArg Subtype.val hP


/-- The increments after time `s`, restricted to a duration `r`, as a function of the path on
`[0, s + r]`. -/
private noncomputable def prefixIncrement (s r : ℝ≥0) (_hsr : s + r ≤ 1)
    (g : D (((s + r : ℝ≥0) : ℝ)) ℝ) : D (r : ℝ) ℝ :=
  BGW.Skorokhod.restrict (show (r : ℝ) ≤ ((s + r : ℝ≥0) : ℝ) - (s : ℝ) by
      have h : ((s + r : ℝ≥0) : ℝ) = (s : ℝ) + (r : ℝ) := by push_cast; ring
      rw [h]
      ring_nf
      exact le_rfl)
    (BGW.Skorokhod.shiftIncrement (T := ((s + r : ℝ≥0) : ℝ)) (s := (s : ℝ)) s.2
      (by
        have h : ((s + r : ℝ≥0) : ℝ) = (s : ℝ) + (r : ℝ) := by push_cast; ring
        rw [h]
        linarith [r.coe_nonneg])
      g)

private lemma measurable_prefixIncrement (s r : ℝ≥0) (hsr : s + r ≤ 1) :
    Measurable (prefixIncrement s r hsr) :=
  (BGW.Skorokhod.measurable_restrict _).comp (BGW.Skorokhod.measurable_shiftIncrement _ _)

private lemma restrict_shiftIncrement_eq_prefixIncrement {a b : ℝ≥0} (hab : a + b ≤ 1)
    (f : D 1 ℝ) :
    BGW.Skorokhod.restrict (show (b : ℝ) ≤ 1 - (a : ℝ) by
        have habR : (a : ℝ) + (b : ℝ) ≤ 1 := by exact_mod_cast hab
        linarith)
      (BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := (a : ℝ)) a.2
        (by
          have habR : (a : ℝ) + (b : ℝ) ≤ 1 := by exact_mod_cast hab
          linarith [b.coe_nonneg]) f) =
    prefixIncrement a b hab
      (BGW.Skorokhod.restrict (show ((a + b : ℝ≥0) : ℝ) ≤ 1 by
        have habR : (a : ℝ) + (b : ℝ) ≤ 1 := by exact_mod_cast hab
        simpa only [NNReal.coe_add] using habR) f) := by
  ext t
  simp only [BGW.Skorokhod.restrict, BGW.Skorokhod.shiftIncrement, prefixIncrement, coe_mk]

/-- The law of the increments of a bridge to `0` after a fixed time is the law of its restriction
to the remaining time. -/
private lemma map_shiftIncrement_eq_map_restrict_of_bridge (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hpos : 0 < transitionDensity X P 1 0) (hQ : IsBridgeLaw X P Q) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    Q.map (BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := a) ha0.le ha1.le) =
      Q.map (BGW.Skorokhod.restrict (show 1 - a ≤ 1 by linarith)) := by
  classical
  have hQprob : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let S : ℝ := 1 - a
  have hS0 : 0 ≤ S := by dsimp [S]; linarith
  have hSpos : 0 < S := by dsimp [S]; linarith
  let μ₁ : Measure (D S ℝ) :=
    Q.map (BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := a) ha0.le ha1.le)
  let μ₂ : Measure (D S ℝ) :=
    Q.map (BGW.Skorokhod.restrict (show S ≤ 1 by dsimp [S]; linarith))
  let aNN : ℝ≥0 := ⟨a, ha0.le⟩
  have haNN_coe : (aNN : ℝ) = a := rfl
  have haNN_pos : 0 < aNN := by change (0 : ℝ) < a; exact ha0
  have hprefix : ∀ b : ℝ≥0, 0 < b → ∀ hbS : (b : ℝ) < S,
      μ₁.map (BGW.Skorokhod.restrict hbS.le) =
      μ₂.map (BGW.Skorokhod.restrict hbS.le) := by
    intro b hb0 hbS
    have hbT : (b : ℝ) < 1 - a := by simpa [S] using hbS
    have hab1 : aNN + b < 1 := by
      rw [← NNReal.coe_lt_coe]
      rw [NNReal.coe_add, haNN_coe, NNReal.coe_one]
      linarith
    have hab_le : aNN + b ≤ 1 := hab1.le
    have habR_lt : (aNN : ℝ) + (b : ℝ) < 1 := by
      simpa only [NNReal.coe_add, haNN_coe, NNReal.coe_one] using NNReal.coe_lt_coe.mpr hab1
    have habR_le : (aNN : ℝ) + (b : ℝ) ≤ 1 := habR_lt.le
    have ha1ab : ((aNN + b : ℝ≥0) : ℝ) < 1 := by
      simpa only [NNReal.coe_add, haNN_coe, NNReal.coe_one] using NNReal.coe_lt_coe.mpr hab1
    have ha1ab_le : ((aNN + b : ℝ≥0) : ℝ) ≤ 1 := ha1ab.le
    have hpos_ab : 0 < aNN + b := add_pos haNN_pos hb0
    have hL : μ₁.map (BGW.Skorokhod.restrict hbS.le) =
        (P.withDensity (bridgeWeight X P (aNN + b))).map
          (fun ω => DLoc.restrict b (DLoc.shift aNN (X ω))) := by
      calc
        μ₁.map (BGW.Skorokhod.restrict hbS.le) =
            Q.map ((BGW.Skorokhod.restrict hbS.le) ∘
              (BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := a) ha0.le ha1.le)) := by
              rw [Measure.map_map (BGW.Skorokhod.measurable_restrict hbS.le)
                (BGW.Skorokhod.measurable_shiftIncrement ha0.le ha1.le)]
        _ = Q.map (prefixIncrement aNN b hab_le ∘
              (BGW.Skorokhod.restrict ha1ab_le)) := by
              apply Measure.map_congr
              filter_upwards with f
              have h := restrict_shiftIncrement_eq_prefixIncrement (a := aNN) (b := b) hab_le f
              change BGW.Skorokhod.restrict hbS.le
                  (BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := a) ha0.le ha1.le f) =
                prefixIncrement aNN b hab_le (BGW.Skorokhod.restrict ha1ab_le f)
              convert h using 1
              congr 1
        _ = (Q.map (BGW.Skorokhod.restrict ha1ab_le)).map (prefixIncrement aNN b hab_le) :=
              (Measure.map_map (measurable_prefixIncrement aNN b hab_le)
                (BGW.Skorokhod.measurable_restrict ha1ab_le)).symm
        _ = (bridgePrefixLaw X P (aNN + b)).map (prefixIncrement aNN b hab_le) := by
              rw [hQ.prefix_law (aNN + b) ha1ab hpos_ab]
              rfl
        _ = (P.withDensity (bridgeWeight X P (aNN + b))).map
              (fun ω => DLoc.restrict b (DLoc.shift aNN (X ω))) := by
              unfold bridgePrefixLaw
              have hXr : Measurable (fun ω => DLoc.restrict (aNN + b) (X ω)) :=
                (DLoc.measurable_restrict (aNN + b)).comp hX.measurable
              rw [Measure.map_map (measurable_prefixIncrement aNN b hab_le) hXr]
              apply Measure.map_congr
              filter_upwards with ω
              ext t
              simp only [Function.comp_def, prefixIncrement, DLoc.restrict, DLoc.shift,
                BGW.Skorokhod.shiftIncrement, BGW.Skorokhod.restrict, BGW.Skorokhod.coe_mk]
              congr 1
    have hR : μ₂.map (BGW.Skorokhod.restrict hbS.le) = bridgePrefixLaw X P b := by
      calc
        μ₂.map (BGW.Skorokhod.restrict hbS.le) =
            Q.map (BGW.Skorokhod.restrict (show (b : ℝ) ≤ 1 by linarith)) := by
              show (Q.map (BGW.Skorokhod.restrict (show S ≤ 1 by dsimp [S]; linarith))).map
                  (BGW.Skorokhod.restrict hbS.le) = _
              rw [Measure.map_map (BGW.Skorokhod.measurable_restrict hbS.le)
                (BGW.Skorokhod.measurable_restrict _)]
              apply Measure.map_congr
              filter_upwards with f
              ext t
              rfl
        _ = bridgePrefixLaw X P b := by
              have hb1 : (b : ℝ) < 1 := by linarith [hbT]
              rw [hQ.prefix_law b hb1 hb0]
              rfl
    calc
      μ₁.map (BGW.Skorokhod.restrict hbS.le) =
          (P.withDensity (bridgeWeight X P (aNN + b))).map
            (fun ω => DLoc.restrict b (DLoc.shift aNN (X ω))) := hL
      _ = bridgePrefixLaw X P b :=
            map_restrict_shift_bridgeWeight_eq_bridgePrefixLaw (T := T) (X := X) (P := P)
              hT hX hint hpos haNN_pos hab1
      _ = μ₂.map (BGW.Skorokhod.restrict hbS.le) := hR.symm
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨1 - a, by linarith, by linarith⟩
  let c : ℝ≥0 := ⟨1 - a / 2, by linarith⟩
  have hc_gt : 1 - a < (c : ℝ) := by change 1 - a < 1 - a / 2; linarith
  have hc_lt1 : (c : ℝ) < 1 := by change 1 - a / 2 < 1; linarith
  have hc0 : 0 < c := by change (0 : ℝ) < 1 - a / 2; linarith
  let tc : Set.Icc (0 : ℝ) (c : ℝ) := ⟨1 - a, by linarith, hc_gt.le⟩
  let Sc : Set (D (c : ℝ) ℝ) := {g | Function.leftLim g tc = g tc}
  have hSc : MeasurableSet Sc :=
    measurableSet_eq_fun (BGW.Skorokhod.measurable_leftLim_eval tc)
      (BGW.Skorokhod.measurable_eval tc)
  let Rc : Ω → D (c : ℝ) ℝ := fun ω => DLoc.restrict c (X ω)
  have hRc : Measurable Rc := (DLoc.measurable_restrict c).comp hX.measurable
  have hPae : ∀ᵐ ω ∂P, Rc ω ∈ Sc := by
    have h := ae_leftLim_restrict_eq hX c tc
    filter_upwards [h] with ω hω
    exact hω
  have hQc_ae : ∀ᵐ g : D (c : ℝ) ℝ ∂(Q.map (BGW.Skorokhod.restrict hc_lt1.le)),
      Function.leftLim g tc = g tc := by
    have hlaw : Q.map (BGW.Skorokhod.restrict hc_lt1.le) =
        (P.withDensity (bridgeWeight X P c)).map Rc := by
      rw [hQ.prefix_law c hc_lt1 hc0]
      rfl
    rw [hlaw]
    change ∀ᵐ g : D (c : ℝ) ℝ ∂((P.withDensity (bridgeWeight X P c)).map Rc),
      Function.leftLim g tc = g tc
    rw [ae_map_iff hRc.aemeasurable hSc]
    exact (withDensity_absolutelyContinuous P (bridgeWeight X P c)).ae_le hPae
  have hQae_restrict : ∀ᵐ f ∂Q,
      Function.leftLim (BGW.Skorokhod.restrict hc_lt1.le f) tc =
        BGW.Skorokhod.restrict hc_lt1.le f tc := by
    rw [← ae_map_iff (BGW.Skorokhod.measurable_restrict hc_lt1.le).aemeasurable hSc]
    exact hQc_ae
  have hae_cont : ∀ᵐ f : D 1 ℝ ∂Q, Function.leftLim f t0 = f t0 := by
    filter_upwards [hQae_restrict] with f hf
    have hleft := leftLim_restrict_eq hc_lt1.le f tc
    have hq_eq : (⟨tc, tc.2.1, tc.2.2.trans hc_lt1.le⟩ : Set.Icc (0 : ℝ) 1) = t0 := rfl
    have hval : (BGW.Skorokhod.restrict hc_lt1.le f) tc = f t0 := rfl
    rw [hq_eq] at hleft
    rw [hval] at hf
    rw [hleft] at hf
    exact hf
  let topS : Set.Icc (0 : ℝ) S := ⟨S, hS0, le_rfl⟩
  have hμ₂_left : ∀ᵐ g : D S ℝ ∂μ₂, g topS = Function.leftLim g topS := by
    have hset : MeasurableSet {g : D S ℝ | g topS = Function.leftLim g topS} :=
      measurableSet_eq_fun (BGW.Skorokhod.measurable_eval topS)
        (BGW.Skorokhod.measurable_leftLim_eval topS)
    show ∀ᵐ g : D S ℝ ∂(Q.map (BGW.Skorokhod.restrict (show S ≤ 1 by dsimp [S]; linarith))),
      g topS = Function.leftLim g topS
    rw [ae_map_iff (BGW.Skorokhod.measurable_restrict _).aemeasurable hset]
    filter_upwards [hae_cont] with f hf
    have hleft := leftLim_restrict_eq (show S ≤ 1 by dsimp [S]; linarith) f topS
    have hq_eq : (⟨topS, topS.2.1,
        topS.2.2.trans (show S ≤ 1 by dsimp [S]; linarith)⟩ : Set.Icc (0 : ℝ) 1) = t0 := rfl
    have hval : BGW.Skorokhod.restrict (show S ≤ 1 by dsimp [S]; linarith) f topS = f t0 := rfl
    rw [hq_eq] at hleft
    change (BGW.Skorokhod.restrict (show S ≤ 1 by dsimp [S]; linarith) f) topS =
      Function.leftLim (BGW.Skorokhod.restrict (show S ≤ 1 by dsimp [S]; linarith) f) topS
    rw [hval, hleft]
    exact hf.symm
  have hμ₁_left : ∀ᵐ g : D S ℝ ∂μ₁, g topS = Function.leftLim g topS := by
    have hset : MeasurableSet {g : D S ℝ | g topS = Function.leftLim g topS} :=
      measurableSet_eq_fun (BGW.Skorokhod.measurable_eval topS)
        (BGW.Skorokhod.measurable_leftLim_eval topS)
    show ∀ᵐ g : D S ℝ ∂(Q.map (BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := a) ha0.le ha1.le)),
      g topS = Function.leftLim g topS
    rw [ae_map_iff (BGW.Skorokhod.measurable_shiftIncrement ha0.le ha1.le).aemeasurable hset]
    filter_upwards [hQ.terminal, IsBridgeLaw.ae_leftLim_one hT hX hint hpos hQ] with f hterm hleft
    let top1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
    let a0 : Set.Icc (0 : ℝ) 1 := ⟨a, ha0.le, ha1.le⟩
    have htopval : (BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := a) ha0.le ha1.le f) topS =
        f top1 - f a0 := by
      have hsub : (⟨a + S, by linarith [topS.2.1],
          by dsimp [S]; linarith [topS.2.2]⟩ : Set.Icc (0 : ℝ) 1) = top1 := by
        apply Subtype.ext
        change a + S = 1
        dsimp [S]
        ring
      change f ⟨a + S, by linarith [topS.2.1], by dsimp [S]; linarith [topS.2.2]⟩ - f a0 =
        f top1 - f a0
      rw [hsub]
    have hleftlim : Function.leftLim
        (BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := a) ha0.le ha1.le f) topS =
        Function.leftLim f top1 - f a0 := by
      simpa only [topS, top1, a0, S] using leftLim_shiftIncrement_eq ha0 ha1 f
    have htop1_eq : top1 = (1 : Set.Icc (0 : ℝ) 1) := by
      apply Subtype.ext
      rfl
    have hf1 : f top1 = 0 := by rw [htop1_eq]; exact hterm
    have hl1 : Function.leftLim f top1 = 0 := by rw [htop1_eq]; exact hleft
    change (BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := a) ha0.le ha1.le f) topS =
      Function.leftLim (BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := a) ha0.le ha1.le f) topS
    rw [htopval, hleftlim, hf1, hl1]
  have hprob1 : IsProbabilityMeasure μ₁ := by
    change IsProbabilityMeasure
      (Q.map (BGW.Skorokhod.shiftIncrement (T := (1 : ℝ)) (s := a) ha0.le ha1.le))
    infer_instance
  have hprob2 : IsProbabilityMeasure μ₂ := by
    change IsProbabilityMeasure
      (Q.map (BGW.Skorokhod.restrict (show S ≤ 1 by dsimp [S]; linarith)))
    infer_instance
  have heq : μ₁ = μ₂ :=
    eq_of_prefix_restrict_eq_of_ae_leftLim_eq hS0 hSpos hprefix hμ₁_left hμ₂_left
  simpa only [μ₁, μ₂, S] using heq

/-- The increments of the bridge to `x` after time `a` have the law of its restriction to `[0, 1 - a]`. -/
theorem IsBridgeLawTo.map_shiftIncrement (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {x : ℝ} (hQ : IsBridgeLawTo X P x Q) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) :
    Q.map (shiftIncrement ha0.le ha1.le) =
      Q.map (restrict (show 1 - a ≤ 1 by linarith)) := by
  let Y : Ω → DLoc := fun ω => DLoc.addLinear (-x) (X ω)
  let T' : LevyTriple := { T with d := T.d + (-x) }
  have hT' : T'.Admissible :=
    ⟨hT.beta_nonneg, hT.measure_Iic_zero, hT.integrable_min, hT.infinite_variation⟩
  have hY : IsLevyProcess T' Y P := hX.addLinear (-x)
  have hYint : HasIntegrableCharFun Y P := hint.addLinear hX (-x)
  let Q0 : Measure (D 1 ℝ) := Q.map (addLinear (-x))
  have hQ0 : IsBridgeLaw Y P Q0 := (isBridgeLawTo_iff hX x).mp hQ
  have hposX : 0 < transitionDensity X P 1 x := transitionDensity_one_pos hT hX hint x
  have hposY : 0 < transitionDensity Y P 1 0 := by
    have h := transitionDensity_addLinear hX (-x) 1 0
    have harg : (0 : ℝ) - (-x) * (((1 : ℝ≥0) : ℝ)) = x := by
      rw [NNReal.coe_one]
      ring
    have heq : transitionDensity Y P 1 0 = transitionDensity X P 1 x := by
      simpa [Y, harg] using h
    rwa [heq]
  have hQmap : Q = Q0.map (addLinear x) := by
    have hcomp : (addLinear x : D 1 ℝ → D 1 ℝ) ∘
        (addLinear (-x) : D 1 ℝ → D 1 ℝ) = id := addLinear_comp_neg x
    calc
      Q = Q.map id := by rw [Measure.map_id]
      _ = Q.map ((addLinear x) ∘ (addLinear (-x))) := by rw [hcomp]
      _ = (Q.map (addLinear (-x))).map (addLinear x) :=
            (Measure.map_map (measurable_addLinear x) (measurable_addLinear (-x))).symm
      _ = Q0.map (addLinear x) := rfl
  have hQ0eq := map_shiftIncrement_eq_map_restrict_of_bridge (T := T') (X := Y) (P := P)
    (Q := Q0) hT' hY hYint hposY hQ0 ha0 ha1
  calc
    Q.map (shiftIncrement ha0.le ha1.le)
        = (Q0.map (addLinear x)).map (shiftIncrement ha0.le ha1.le) := by rw [← hQmap]
    _ = Q0.map ((shiftIncrement ha0.le ha1.le) ∘ (addLinear x)) := by
          rw [Measure.map_map (measurable_shiftIncrement ha0.le ha1.le) (measurable_addLinear x)]
    _ = Q0.map ((addLinearD (1 - a) x) ∘ (shiftIncrement ha0.le ha1.le)) := by
          apply Measure.map_congr
          filter_upwards with f
          exact shiftIncrement_addLinear ha0.le ha1.le x f
    _ = (Q0.map (shiftIncrement ha0.le ha1.le)).map (addLinearD (1 - a) x) :=
          (Measure.map_map (measurable_addLinearD (by linarith : 0 ≤ 1 - a) x)
            (measurable_shiftIncrement ha0.le ha1.le)).symm
    _ = (Q0.map (restrict (show 1 - a ≤ 1 by linarith))).map (addLinearD (1 - a) x) := by
          rw [hQ0eq]
    _ = Q0.map ((addLinearD (1 - a) x) ∘ (restrict (show 1 - a ≤ 1 by linarith))) :=
          Measure.map_map (measurable_addLinearD (by linarith : 0 ≤ 1 - a) x)
            (measurable_restrict _)
    _ = Q0.map ((restrict (show 1 - a ≤ 1 by linarith)) ∘ (addLinear x)) := by
          apply Measure.map_congr
          filter_upwards with f
          exact (restrict_addLinear (show 1 - a ≤ 1 by linarith) x f).symm
    _ = (Q0.map (addLinear x)).map (restrict (show 1 - a ≤ 1 by linarith)) :=
          (Measure.map_map (measurable_restrict _) (measurable_addLinear x)).symm
    _ = Q.map (restrict (show 1 - a ≤ 1 by linarith)) := by rw [← hQmap]

end LevyMaps
