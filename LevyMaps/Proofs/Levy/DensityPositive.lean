module

public import LevyMaps.Proofs.Theorem62.BridgeLaw

/-!
# Positivity of the transition densities at every time
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal

open Set Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple}
  {X : Ω → DLoc}

private lemma isCadlag_comp_mul {t : ℝ≥0} (ht : 0 < t) {f : ℝ≥0 → ℝ}
    (hf : IsCadlag f) : IsCadlag (fun s : ℝ≥0 => f (t * s)) := by
  let κ : ℝ≥0 → ℝ≥0 := fun s => t * s
  have hκ : Continuous κ := continuous_const.mul continuous_id
  constructor
  · intro s
    have hmap : MapsTo κ (Set.Ioi s) (Set.Ioi (κ s)) := by
      intro u hu
      change s < u at hu
      change κ s < κ u
      exact mul_lt_mul_of_pos_left hu ht
    exact (hf.isRightContinuous (κ s)).comp
      hκ.continuousAt.continuousWithinAt hmap
  · intro s
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (κ s)
    have hmem : ∀ᶠ u in 𝓝[Set.Iio s] s, κ u ∈ Set.Iio (κ s) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      change u < s at hu
      change κ u < κ s
      exact mul_lt_mul_of_pos_left hu ht
    have hleft : Tendsto κ (𝓝[Set.Iio s] s) (𝓝[Set.Iio (κ s)] (κ s)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_nhdsWithin_of_tendsto_nhds hκ.continuousAt, hmem⟩
    exact ⟨l, hl.comp hleft⟩

/-- Time scaling of a local càdlàg path: `s ↦ f (t s)`. -/
private noncomputable def timeScale (t : ℝ≥0) (f : DLoc) : DLoc :=
  ⟨fun s => f.1 (t * s), by
    by_cases ht : t = 0
    · subst t
      have hconst : (fun s : ℝ≥0 => f.1 (0 * s)) = fun _ => f.1 0 := by
        funext s
        simp
      rw [hconst]
      exact IsCadlag.const
    · exact isCadlag_comp_mul (pos_iff_ne_zero.mpr ht) f.2⟩

private lemma timeScale_apply (t s : ℝ≥0) (f : DLoc) :
    (timeScale t f).1 s = f.1 (t * s) := rfl

private lemma measurable_timeScale (t : ℝ≥0) : Measurable (timeScale t) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (timeScale t)
      (⨆ s : ℝ≥0, MeasurableSpace.comap (DLoc.eval s) inferInstance) ≤
    (⨆ s : ℝ≥0, MeasurableSpace.comap (DLoc.eval s) inferInstance)
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro s
  rw [MeasurableSpace.comap_comp]
  have hcomp : (DLoc.eval s ∘ timeScale t) = DLoc.eval (t * s) := by
    funext f
    rfl
  rw [hcomp]
  exact le_iSup_of_le (t * s) le_rfl

private lemma psi_timeScale {T : LevyTriple} (t : ℝ≥0) (l : ℝ) :
    ({ T with d := (t : ℝ) * T.d, β := (t : ℝ) * T.β, π := t • T.π } : LevyTriple).psi l =
      (t : ℝ) * T.psi l := by
  change LaplaceExponent.tripletExponent (t • T.π) ((t : ℝ) * T.d) ((t : ℝ) * T.β) l =
    (t : ℝ) * LaplaceExponent.tripletExponent T.π T.d T.β l
  unfold LaplaceExponent.tripletExponent LaplaceExponent.jumpPart
  rw [integral_smul_nnreal_measure]
  simp only [NNReal.smul_def, smul_eq_mul]
  ring

private lemma admissible_timeScale {T : LevyTriple} (hT : T.Admissible) {t : ℝ≥0} (ht : 0 < t) :
    ({ T with d := (t : ℝ) * T.d, β := (t : ℝ) * T.β, π := t • T.π } : LevyTriple).Admissible := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mul_nonneg ht.le hT.beta_nonneg
  · change (t • T.π) (Set.Iic 0) = 0
    rw [Measure.coe_nnreal_smul_apply, hT.measure_Iic_zero, mul_zero]
  · exact hT.integrable_min.smul_measure_nnreal (c := t)
  · rcases hT.infinite_variation with hβ | hI
    · left
      exact mul_pos (show (0 : ℝ) < t from ht) hβ
    · right
      rw [setLIntegral_smul_measure]
      simp only [hI]
      exact ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ht.ne')

/-- The transition densities do not vanish. -/
theorem transitionDensity_pos (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {t : ℝ≥0} (ht : 0 < t) (x : ℝ) : 0 < transitionDensity X P t x := by
  let T' : LevyTriple :=
    { d := (t : ℝ) * T.d, β := (t : ℝ) * T.β, π := t • T.π }
  let Y : Ω → DLoc := fun ω => timeScale t (X ω)
  have hT' : T'.Admissible := admissible_timeScale hT ht
  have hY : IsLevyProcess T' Y P := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (measurable_timeScale t).comp hX.measurable
    · filter_upwards [hX.start] with ω hω
      simpa [Y, timeScale_apply, DLoc.eval] using hω
    · intro n u hu
      have hbase := hX.indep n (fun i => t * u i)
        (fun i j hij => mul_le_mul_of_nonneg_left (hu hij) t.2)
      simpa [Y, timeScale_apply, DLoc.eval] using hbase
    · intro s r
      have h := hX.stationary (t * s) (t * r)
      simpa [Y, timeScale_apply, DLoc.eval, mul_add] using h
    · intro l hl
      have hlap := laplace_eval hX t hl
      have hpsi : T'.psi l = (t : ℝ) * T.psi l := psi_timeScale (T := T) t l
      constructor
      · simpa [Y, timeScale_apply, DLoc.eval] using hlap.1
      · have hfun : (fun ω => Real.exp (-l * DLoc.eval 1 (Y ω))) =
            fun ω => Real.exp (-l * DLoc.eval t (X ω)) := by
          funext ω
          simp [Y, timeScale_apply, DLoc.eval]
        rw [hfun, hlap.2, hpsi]
  have hYint : HasIntegrableCharFun Y P := by
    intro s hs
    simpa [Y, timeScale_apply, DLoc.eval] using hint (t * s) (mul_pos ht hs)
  have hpos : 0 < transitionDensity Y P 1 x := transitionDensity_one_pos hT' hY hYint x
  have hdens : transitionDensity Y P 1 x = transitionDensity X P t x := by
    have hmap : P.map (fun ω => DLoc.eval 1 (Y ω)) =
        P.map (fun ω => DLoc.eval t (X ω)) := by
      congr 1
      funext ω
      simp [Y, timeScale_apply, DLoc.eval]
    rw [transitionDensity, transitionDensity, hmap]
  rwa [hdens] at hpos

end LevyMaps
