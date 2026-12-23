module

public import LevyMaps.Statements.LabelledLooptree
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Uniqueness of the joint law of the path and its labels
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval


private lemma measurable_eval_finset (J : Finset I) :
    Measurable (fun z : C(I, ℝ) => J.restrict (fun t : I => z t)) := by
  rw [measurable_pi_iff]
  intro i
  simpa [Finset.restrict_def] using ContinuousMap.measurable_eval (i : I)

private lemma measurable_eval_all :
    Measurable (fun z : C(I, ℝ) => fun t : I => z t) := by
  rw [measurable_pi_iff]
  intro t
  exact ContinuousMap.measurable_eval t

private lemma strongDual_pi_apply {J : Finset I} (L : StrongDual ℝ (J → ℝ)) (v : J → ℝ) :
    L v = ∑ i : J, L (Pi.single i (1 : ℝ)) * v i := by
  calc
    L v = ∑ i : J, L.comp (ContinuousLinearMap.single ℝ (fun _ : J => ℝ) i) (v i) :=
      (ContinuousLinearMap.sum_comp_single ℝ (fun _ : J => ℝ) L v).symm
    _ = ∑ i : J, L (Pi.single i (1 : ℝ)) * v i := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [ContinuousLinearMap.comp_apply]
      change L (Pi.single i (v i)) = L (Pi.single i (1 : ℝ)) * v i
      have hsingle : Pi.single i (v i) = v i • Pi.single i (1 : ℝ) := by
        ext j
        by_cases hji : j = i <;> simp [hji]
      rw [hsingle, map_smul, smul_eq_mul, mul_comm]

private lemma integral_restrict_linear_eq_zero {P : Measure (C(I, ℝ))}
    (hG : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) P)
    (h0 : ∀ t : I, ∫ z, z t ∂P = 0)
    {J : Finset I} (L : StrongDual ℝ (J → ℝ)) :
    ∫ z, L (J.restrict (fun t : I => z t)) ∂P = 0 := by
  have hfun : (fun z : C(I, ℝ) => L (J.restrict (fun t : I => z t))) =
      fun z => ∑ i : J, L (Pi.single i (1 : ℝ)) * z (i : I) := by
    funext z
    rw [strongDual_pi_apply]
    simp
  rw [hfun, integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul, h0 (i : I), mul_zero]
  · intro i _
    exact (hG.hasGaussianLaw_eval (i : I)).integrable.const_mul (L (Pi.single i (1 : ℝ)))

private lemma variance_restrict_linear_eq {P : Measure (C(I, ℝ))}
    (hG : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) P)
    (h0 : ∀ t : I, ∫ z, z t ∂P = 0)
    {J : Finset I} (L : StrongDual ℝ (J → ℝ)) :
    Var[fun z : C(I, ℝ) => L (J.restrict (fun t : I => z t)); P] =
      ∑ s : J, ∑ t : J, L (Pi.single s (1 : ℝ)) * L (Pi.single t (1 : ℝ)) *
        ∫ z, z (s : I) * z (t : I) ∂P := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hX2 : ∀ i : I, MemLp (fun z : C(I, ℝ) => z i) 2 P :=
    fun i => (hG.hasGaussianLaw_eval i).memLp_two
  have hfun : (fun z : C(I, ℝ) => L (J.restrict (fun t : I => z t))) =
      fun z => ∑ i : J, L (Pi.single i (1 : ℝ)) * z (i : I) := by
    funext z
    rw [strongDual_pi_apply]
    simp
  have hAe : AEMeasurable (fun z : C(I, ℝ) => L (J.restrict (fun t : I => z t))) P :=
    (L.continuous.measurable.comp (measurable_eval_finset J)).aemeasurable
  rw [← covariance_self hAe, hfun]
  have hcovsum := covariance_fun_sum_fun_sum
    (X := fun (i : J) (z : C(I, ℝ)) => L (Pi.single i (1 : ℝ)) * z (i : I))
    (Y := fun (i : J) (z : C(I, ℝ)) => L (Pi.single i (1 : ℝ)) * z (i : I))
    (hX := fun i => (hX2 (i : I)).const_mul (L (Pi.single i (1 : ℝ))))
    (hY := fun i => (hX2 (i : I)).const_mul (L (Pi.single i (1 : ℝ))))
  rw [hcovsum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  have hcov : cov[fun z : C(I, ℝ) => z (s : I), fun z : C(I, ℝ) => z (t : I); P] =
      ∫ z, z (s : I) * z (t : I) ∂P := by
    rw [covariance_eq_sub (hX2 (s : I)) (hX2 (t : I))]
    simp only [h0, mul_zero, sub_zero]
    rfl
  rw [hcov]
  ring

private lemma map_restrict_eval_eq {μ ν : Measure (C(I, ℝ))}
    (hμ : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ)
    (hν : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hμ0 : ∀ t, ∫ z, z t ∂μ = 0) (hν0 : ∀ t, ∫ z, z t ∂ν = 0)
    (hcov : ∀ s t, ∫ z, z s * z t ∂μ = ∫ z, z s * z t ∂ν)
    (J : Finset I) :
    μ.map (fun z : C(I, ℝ) => J.restrict (fun t : I => z t)) =
      ν.map (fun z : C(I, ℝ) => J.restrict (fun t : I => z t)) := by
  have hμG : HasGaussianLaw (fun z : C(I, ℝ) => J.restrict (fun t : I => z t)) μ :=
    hμ.hasGaussianLaw J
  have hνG : HasGaussianLaw (fun z : C(I, ℝ) => J.restrict (fun t : I => z t)) ν :=
    hν.hasGaussianLaw J
  have : IsGaussian (μ.map (fun z : C(I, ℝ) => J.restrict (fun t : I => z t))) :=
    hμG.isGaussian_map
  have : IsGaussian (ν.map (fun z : C(I, ℝ) => J.restrict (fun t : I => z t))) :=
    hνG.isGaussian_map
  apply Measure.ext_of_charFunDual
  funext L
  rw [hμG.charFunDual_map_eq L, hνG.charFunDual_map_eq L]
  have hmeanμ : (μ[L ∘ fun z : C(I, ℝ) => J.restrict (fun t : I => z t)] : ℝ) = 0 :=
    integral_restrict_linear_eq_zero hμ hμ0 L
  have hmeanν : (ν[L ∘ fun z : C(I, ℝ) => J.restrict (fun t : I => z t)] : ℝ) = 0 :=
    integral_restrict_linear_eq_zero hν hν0 L
  have hvar : Var[L ∘ fun z : C(I, ℝ) => J.restrict (fun t : I => z t); μ] =
      Var[L ∘ fun z : C(I, ℝ) => J.restrict (fun t : I => z t); ν] := by
    have hvarμ := variance_restrict_linear_eq hμ hμ0 L
    have hvarν := variance_restrict_linear_eq hν hν0 L
    change Var[fun z : C(I, ℝ) => L (J.restrict (fun t : I => z t)); μ] =
      Var[fun z : C(I, ℝ) => L (J.restrict (fun t : I => z t)); ν]
    rw [hvarμ, hvarν]
    simp_rw [hcov]
  rw [hmeanμ, hmeanν, hvar]

/-- The law of a continuous centred Gaussian process on `[0,1]` is determined by its covariance. -/
theorem eq_of_isGaussianProcess {μ ν : Measure C(I, ℝ)}
    (hμ : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ)
    (hν : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) ν)
    (hμ0 : ∀ t, ∫ z, z t ∂μ = 0) (hν0 : ∀ t, ∫ z, z t ∂ν = 0)
    (hcov : ∀ s t, ∫ z, z s * z t ∂μ = ∫ z, z s * z t ∂ν) : μ = ν := by
  classical
  have hfd : ∀ J : Finset I,
      μ.map (fun z : C(I, ℝ) => J.restrict (fun t : I => z t)) =
        ν.map (fun z : C(I, ℝ) => J.restrict (fun t : I => z t)) :=
    fun J => map_restrict_eval_eq hμ hν hμ0 hν0 hcov J
  let e : C(I, ℝ) → (I → ℝ) := fun z t => z t
  have he : Measurable e := measurable_eval_all
  let P : ∀ J : Finset I, Measure (J → ℝ) :=
    fun J => μ.map (fun z : C(I, ℝ) => J.restrict (fun t : I => z t))
  have hlimμ : IsProjectiveLimit (μ.map e) P := by
    intro J
    rw [Measure.map_map (Finset.measurable_restrict J) he]
    rfl
  have hlimν : IsProjectiveLimit (ν.map e) P := by
    intro J
    rw [Measure.map_map (Finset.measurable_restrict J) he]
    exact (hfd J).symm
  have hPfin : ∀ J : Finset I, IsFiniteMeasure (P J) := by
    intro J
    have : IsGaussian (P J) := (hμ.hasGaussianLaw J).isGaussian_map
    infer_instance
  have hmap : μ.map e = ν.map e := hlimμ.unique hlimν
  let d : ℕ → I := TopologicalSpace.denseSeq I
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq I
  let eSeq : C(I, ℝ) → (ℕ → ℝ) := fun z n => z (d n)
  have heSeq_meas : Measurable eSeq := by
    rw [measurable_pi_iff]
    intro n
    simpa [eSeq] using ContinuousMap.measurable_eval (d n)
  have heSeq_inj : Function.Injective eSeq := by
    intro z z' h
    apply ContinuousMap.ext
    intro t
    exact congrFun (z.continuous.ext_on hd z'.continuous <| by
      rintro t ⟨n, rfl⟩
      exact congrFun h n) t
  have heSeq_emb : MeasurableEmbedding eSeq :=
    heSeq_meas.measurableEmbedding heSeq_inj
  have hmapSeq : μ.map eSeq = ν.map eSeq := by
    let rseq : (I → ℝ) → (ℕ → ℝ) := fun f n => f (d n)
    have hrseq : Measurable rseq := by
      rw [measurable_pi_iff]
      intro n
      simpa [rseq] using measurable_pi_apply (d n)
    have hcomp : rseq ∘ e = eSeq := rfl
    calc
      μ.map eSeq = μ.map (rseq ∘ e) := by rw [hcomp]
      _ = (μ.map e).map rseq := (Measure.map_map hrseq he).symm
      _ = (ν.map e).map rseq := by rw [hmap]
      _ = ν.map (rseq ∘ e) := Measure.map_map hrseq he
      _ = ν.map eSeq := by rw [hcomp]
  exact heSeq_emb.map_injective hmapSeq

/-- The joint law of a path with law `Q` and of its labels is unique. -/
theorem IsLabelledLaw.unique {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L L' : Measure (D 1 ℝ × C(I, ℝ))} (h : IsLabelledLaw a Q L) (h' : IsLabelledLaw a Q L') :
    L = L' := by
  rcases h with ⟨κ, hκ, rfl, hκprops⟩
  rcases h' with ⟨κ', hκ', rfl, hκ'props⟩
  have : IsMarkovKernel κ := hκ
  have : IsMarkovKernel κ' := hκ'
  refine Measure.compProd_congr ?_
  filter_upwards [hκprops, hκ'props] with f hf hf'
  exact eq_of_isGaussianProcess hf.1 hf'.1 hf.2.1 hf'.2.1
    (fun s t => by rw [hf.2.2 s t, hf'.2.2 s t])

end LevyMaps
