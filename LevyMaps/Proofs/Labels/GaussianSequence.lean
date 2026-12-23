module

public import KolmogorovExtension4.KolmogorovExtension
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Kernel.Basic

/-!
# Gaussian sequences with a random covariance

A covariance depending measurably on a parameter defines a kernel of centred Gaussian sequences.
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory

section GaussianSequenceHelpers

variable {E : Type*}

private def gaussianCovMatrix (c : E → ℕ → ℕ → ℝ) (x : E) (J : Finset ℕ) :
    Matrix J J ℝ :=
  Matrix.of fun i j => c x i.1 j.1

private lemma posSemidef_gaussianCovMatrix (c : E → ℕ → ℕ → ℝ) (x : E) (J : Finset ℕ)
    (hsymm : ∀ i j, c x i j = c x j i)
    (hpos : ∀ (S : Finset ℕ) (w : ℕ → ℝ), 0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * c x i j) :
    (gaussianCovMatrix c x J).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [gaussianCovMatrix, hsymm j.1 i.1]
  · intro v
    let w : ℕ → ℝ := fun i => if hi : i ∈ J then v ⟨i, hi⟩ else 0
    have hw : ∀ i : ↥J, w i = v i := by
      intro i
      simp [w, i.2]
    have hsum : (∑ i ∈ J, ∑ j ∈ J, w i * w j * c x i j) =
        ∑ i : ↥J, ∑ j : ↥J, v i * v j * c x i.1 j.1 := by
      rw [← Finset.sum_attach J (fun i : ℕ => ∑ j ∈ J, w i * w j * c x i j)]
      rw [Finset.attach_eq_univ]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← Finset.sum_attach J (fun j : ℕ => w ↑i * w j * c x ↑i j)]
      rw [Finset.attach_eq_univ]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [hw i, hw j]
    have h := hpos J w
    rw [hsum] at h
    have hdot : dotProduct (star v) (Matrix.mulVec (gaussianCovMatrix c x J) v) =
        ∑ i : ↥J, ∑ j : ↥J, v i * v j * c x i.1 j.1 := by
      rw [Matrix.dot_mulVec_eq_sum_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [gaussianCovMatrix, Matrix.of_apply, Pi.star_apply, star_trivial]
      rw [hsymm j.1 i.1]
      ring
    rw [hdot]
    exact h

private noncomputable def finiteGaussian (c : E → ℕ → ℕ → ℝ) (x : E) (J : Finset ℕ) :
    Measure (J → ℝ) :=
  (multivariateGaussian 0 (gaussianCovMatrix c x J)).map
    (MeasurableEquiv.toLp 2 (J → ℝ)).symm

private lemma measurePreserving_ofLp_finiteGaussian (c : E → ℕ → ℕ → ℝ) (x : E)
    (J : Finset ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (J → ℝ)).symm
      (multivariateGaussian 0 (gaussianCovMatrix c x J)) (finiteGaussian c x J) where
  measurable := (MeasurableEquiv.toLp 2 (J → ℝ)).symm.measurable
  map_eq := rfl

private lemma isGaussian_finiteGaussian (c : E → ℕ → ℕ → ℝ) (x : E) (J : Finset ℕ) :
    IsGaussian (finiteGaussian c x J) := by
  rw [finiteGaussian,
    show ⇑(MeasurableEquiv.toLp 2 (J → ℝ)).symm = ⇑(EuclideanSpace.equiv J ℝ) from rfl]
  infer_instance

private lemma isProbabilityMeasure_finiteGaussian (c : E → ℕ → ℕ → ℝ) (x : E) (J : Finset ℕ) :
    IsProbabilityMeasure (finiteGaussian c x J) :=
  @IsGaussian.toIsProbabilityMeasure (J → ℝ) _ _ _ _
    (finiteGaussian c x J) (isGaussian_finiteGaussian c x J)

private lemma isProjectiveMeasureFamily_finiteGaussian (c : E → ℕ → ℕ → ℝ) (x : E)
    (hsymm : ∀ i j, c x i j = c x j i)
    (hpos : ∀ (S : Finset ℕ) (w : ℕ → ℝ), 0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * c x i j) :
    IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ)
      (fun J : Finset ℕ => finiteGaussian c x J) := by
  intro I J hJI
  change finiteGaussian c x J =
    ((multivariateGaussian 0 (gaussianCovMatrix c x I)).map
      (MeasurableEquiv.toLp 2 (I → ℝ)).symm).map
      (Finset.restrict₂ (π := fun _ : ℕ => ℝ) hJI)
  rw [Measure.map_map]
  · have hcomp : (Finset.restrict₂ (π := fun _ : ℕ => ℝ) hJI ∘
        (MeasurableEquiv.toLp 2 (I → ℝ)).symm) =
        (MeasurableEquiv.toLp 2 (J → ℝ)).symm ∘ EuclideanSpace.restrict₂ hJI := by
      ext; simp
    rw [hcomp, ((measurePreserving_ofLp_finiteGaussian c x J).comp
      (measurePreserving_restrict₂_multivariateGaussian
        (posSemidef_gaussianCovMatrix c x I hsymm hpos) hJI)).map_eq]
  · exact Finset.measurable_restrict₂ _
  · fun_prop

private noncomputable def projectiveGaussian (c : E → ℕ → ℕ → ℝ)
    (hProj : ∀ x, IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ)
      (fun J : Finset ℕ => finiteGaussian c x J))
    (x : E) : Measure (ℕ → ℝ) := by
  have hprob : ∀ J : Finset ℕ, IsProbabilityMeasure (finiteGaussian c x J) :=
    fun J => isProbabilityMeasure_finiteGaussian c x J
  exact projectiveLimit (α := fun _ : ℕ => ℝ)
    (fun J : Finset ℕ => finiteGaussian c x J) (hProj x)

private lemma isProbabilityMeasure_projectiveGaussian (c : E → ℕ → ℕ → ℝ)
    (hProj : ∀ x, IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ)
      (fun J : Finset ℕ => finiteGaussian c x J))
    (x : E) : IsProbabilityMeasure (projectiveGaussian c hProj x) := by
  have hprob : ∀ J : Finset ℕ, IsProbabilityMeasure (finiteGaussian c x J) :=
    fun J => isProbabilityMeasure_finiteGaussian c x J
  change IsProbabilityMeasure (projectiveLimit (α := fun _ : ℕ => ℝ)
    (fun J : Finset ℕ => finiteGaussian c x J) (hProj x))
  exact isProbabilityMeasure_projectiveLimit (hProj x)

private lemma measurable_finiteGaussian {E : Type*} [MeasurableSpace E]
    (c : E → ℕ → ℕ → ℝ)
    (hmeas : ∀ i j, Measurable fun x => c x i j) (J : Finset ℕ) :
    Measurable fun x : E => finiteGaussian c x J := by
  have hS : Measurable fun x : E => gaussianCovMatrix c x J := by
    change Measurable fun x : E => (fun i : J => fun j : J => c x i.1 j.1)
    refine measurable_pi_iff.mpr ?_
    intro i
    refine measurable_pi_iff.mpr ?_
    intro j
    exact hmeas i.1 j.1
  have hconst : Measurable fun _ : E => (0 : EuclideanSpace ℝ J) := measurable_const
  have hpair : Measurable fun x : E =>
      ((0 : EuclideanSpace ℝ J), gaussianCovMatrix c x J) :=
    hconst.prod hS
  have hmulti : Measurable fun x : E =>
      multivariateGaussian (0 : EuclideanSpace ℝ J) (gaussianCovMatrix c x J) :=
    measurable_multivariateGaussian.comp hpair
  exact (Measure.measurable_map (MeasurableEquiv.toLp 2 (J → ℝ)).symm
    (MeasurableEquiv.toLp 2 (J → ℝ)).symm.measurable).comp hmulti

private lemma measurable_projectiveGaussian {E : Type*} [MeasurableSpace E]
    (c : E → ℕ → ℕ → ℝ)
    (hmeas : ∀ i j, Measurable fun x => c x i j)
    (hProj : ∀ x, IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ)
      (fun J : Finset ℕ => finiteGaussian c x J)) :
    Measurable (projectiveGaussian c hProj) := by
  have hprob : ∀ x, IsProbabilityMeasure (projectiveGaussian c hProj x) :=
    fun x => isProbabilityMeasure_projectiveGaussian c hProj x
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := fun x => projectiveGaussian c hProj x)
    (S := measurableCylinders (fun _ : ℕ => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
  intro s hs
  obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  have hcyl : (fun x : E => projectiveGaussian c hProj x (cylinder J S)) =
      fun x : E => finiteGaussian c x J S := by
    funext x
    have hfin : ∀ K : Finset ℕ, IsProbabilityMeasure (finiteGaussian c x K) :=
      fun K => isProbabilityMeasure_finiteGaussian c x K
    exact (isProjectiveLimit_projectiveLimit (α := fun _ : ℕ => ℝ)
      (P := fun K : Finset ℕ => finiteGaussian c x K) (hProj x)).measure_cylinder J hS
  rw [hcyl]
  exact (Measure.measurable_coe hS).comp (measurable_finiteGaussian c hmeas J)

private lemma integral_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (i : ι) :
    ∫ x, x i ∂(multivariateGaussian (ι := ι) 0 S) = 0 := by
  change ∫ x, EuclideanSpace.proj i x ∂(multivariateGaussian (ι := ι) 0 S) = 0
  rw [ContinuousLinearMap.integral_comp_id_comm (𝕜 := ℝ)
      (μ := multivariateGaussian (ι := ι) 0 S)
      (IsGaussian.integrable_id (μ := multivariateGaussian (ι := ι) 0 S))
      (EuclideanSpace.proj i),
    integral_id_multivariateGaussian]
  simp

private lemma integral_mul_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    ∫ x, x i * x j ∂(multivariateGaussian (ι := ι) 0 S) = S i j := by
  have hi : MemLp (fun x : EuclideanSpace ℝ ι => x i) 2
      (multivariateGaussian (ι := ι) 0 S) := by
    have h := ContinuousLinearMap.comp_memLp' (EuclideanSpace.proj (𝕜 := ℝ) i)
      (IsGaussian.memLp_two_id (μ := multivariateGaussian (ι := ι) 0 S))
    simpa [Function.comp_def] using h
  have hj : MemLp (fun x : EuclideanSpace ℝ ι => x j) 2
      (multivariateGaussian (ι := ι) 0 S) := by
    have h := ContinuousLinearMap.comp_memLp' (EuclideanSpace.proj (𝕜 := ℝ) j)
      (IsGaussian.memLp_two_id (μ := multivariateGaussian (ι := ι) 0 S))
    simpa [Function.comp_def] using h
  rw [← covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS i j,
    covariance_eq_sub hi hj]
  simp [integral_eval_multivariateGaussian (S := S) i,
    integral_eval_multivariateGaussian (S := S) j]

private lemma integral_eval_finiteGaussian (c : E → ℕ → ℕ → ℝ) (x : E) (J : Finset ℕ) (i : J) :
    ∫ y : J → ℝ, y i ∂finiteGaussian c x J = 0 := by
  have hfm : AEStronglyMeasurable (fun y : J → ℝ => y i)
      (Measure.map (MeasurableEquiv.toLp 2 (J → ℝ)).symm
        (multivariateGaussian 0 (gaussianCovMatrix c x J))) :=
    (measurable_pi_apply i).aestronglyMeasurable
  rw [finiteGaussian,
    integral_map (MeasurableEquiv.toLp 2 (J → ℝ)).symm.measurable.aemeasurable hfm]
  exact integral_eval_multivariateGaussian i

private lemma integral_mul_eval_finiteGaussian (c : E → ℕ → ℕ → ℝ) (x : E) (J : Finset ℕ)
    (hsymm : ∀ i j, c x i j = c x j i)
    (hpos : ∀ (S : Finset ℕ) (w : ℕ → ℝ), 0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * c x i j)
    (i j : J) :
    ∫ y : J → ℝ, y i * y j ∂finiteGaussian c x J = gaussianCovMatrix c x J i j := by
  have hfm : AEStronglyMeasurable (fun y : J → ℝ => y i * y j)
      (Measure.map (MeasurableEquiv.toLp 2 (J → ℝ)).symm
        (multivariateGaussian 0 (gaussianCovMatrix c x J))) := by
    fun_prop
  rw [finiteGaussian,
    integral_map (MeasurableEquiv.toLp 2 (J → ℝ)).symm.measurable.aemeasurable hfm]
  exact integral_mul_eval_multivariateGaussian
    (posSemidef_gaussianCovMatrix c x J hsymm hpos) i j

private lemma integral_eval_projectiveGaussian (c : E → ℕ → ℕ → ℝ)
    (hProj : ∀ x, IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ)
      (fun J : Finset ℕ => finiteGaussian c x J))
    (x : E) (i : ℕ) :
    ∫ z, z i ∂projectiveGaussian c hProj x = 0 := by
  classical
  let J : Finset ℕ := {i}
  have hi : i ∈ J := Finset.mem_singleton_self i
  have hfin : ∀ K : Finset ℕ, IsProbabilityMeasure (finiteGaussian c x K) :=
    fun K => isProbabilityMeasure_finiteGaussian c x K
  have hmap : (projectiveGaussian c hProj x).map J.restrict = finiteGaussian c x J := by
    change (projectiveLimit (α := fun _ : ℕ => ℝ)
      (fun K : Finset ℕ => finiteGaussian c x K) (hProj x)).map J.restrict =
      finiteGaussian c x J
    exact (isProjectiveLimit_projectiveLimit (α := fun _ : ℕ => ℝ)
      (P := fun K : Finset ℕ => finiteGaussian c x K) (hProj x)) J
  calc
    ∫ z : ℕ → ℝ, z i ∂projectiveGaussian c hProj x
        = ∫ z, (fun y : J → ℝ => y ⟨i, hi⟩) (J.restrict z)
            ∂projectiveGaussian c hProj x := rfl
    _ = ∫ y : J → ℝ, y ⟨i, hi⟩
          ∂(projectiveGaussian c hProj x).map J.restrict := by
          exact (integral_map (Finset.measurable_restrict (X := fun _ : ℕ => ℝ) J).aemeasurable
            (measurable_pi_apply (⟨i, hi⟩ : J)).aestronglyMeasurable).symm
    _ = ∫ y : J → ℝ, y ⟨i, hi⟩ ∂finiteGaussian c x J := by rw [hmap]
    _ = 0 := integral_eval_finiteGaussian c x J ⟨i, hi⟩

private lemma integral_mul_eval_projectiveGaussian (c : E → ℕ → ℕ → ℝ)
    (hProj : ∀ x, IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ)
      (fun J : Finset ℕ => finiteGaussian c x J))
    (x : E) (hsymm : ∀ i j, c x i j = c x j i)
    (hpos : ∀ (S : Finset ℕ) (w : ℕ → ℝ), 0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * c x i j)
    (i j : ℕ) :
    ∫ z, z i * z j ∂projectiveGaussian c hProj x = c x i j := by
  classical
  let J : Finset ℕ := {i, j}
  have hi : i ∈ J := Finset.mem_insert_self i {j}
  have hj : j ∈ J := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  have hfin : ∀ K : Finset ℕ, IsProbabilityMeasure (finiteGaussian c x K) :=
    fun K => isProbabilityMeasure_finiteGaussian c x K
  have hmap : (projectiveGaussian c hProj x).map J.restrict = finiteGaussian c x J := by
    change (projectiveLimit (α := fun _ : ℕ => ℝ)
      (fun K : Finset ℕ => finiteGaussian c x K) (hProj x)).map J.restrict =
      finiteGaussian c x J
    exact (isProjectiveLimit_projectiveLimit (α := fun _ : ℕ => ℝ)
      (P := fun K : Finset ℕ => finiteGaussian c x K) (hProj x)) J
  calc
    ∫ z : ℕ → ℝ, z i * z j ∂projectiveGaussian c hProj x
        = ∫ z, (fun y : J → ℝ => y ⟨i, hi⟩ * y ⟨j, hj⟩) (J.restrict z)
            ∂projectiveGaussian c hProj x := rfl
    _ = ∫ y : J → ℝ, y ⟨i, hi⟩ * y ⟨j, hj⟩
          ∂(projectiveGaussian c hProj x).map J.restrict := by
          have hmeas : Measurable fun y : J → ℝ => y ⟨i, hi⟩ * y ⟨j, hj⟩ :=
            (measurable_pi_apply (X := fun _ : J => ℝ) (⟨i, hi⟩ : J)).mul
              (measurable_pi_apply (X := fun _ : J => ℝ) (⟨j, hj⟩ : J))
          exact (integral_map (Finset.measurable_restrict (X := fun _ : ℕ => ℝ) J).aemeasurable
            hmeas.aestronglyMeasurable).symm
    _ = ∫ y : J → ℝ, y ⟨i, hi⟩ * y ⟨j, hj⟩ ∂finiteGaussian c x J := by rw [hmap]
    _ = gaussianCovMatrix c x J ⟨i, hi⟩ ⟨j, hj⟩ :=
          integral_mul_eval_finiteGaussian c x J hsymm hpos ⟨i, hi⟩ ⟨j, hj⟩
    _ = c x i j := rfl

end GaussianSequenceHelpers

/-- If `c x` is a symmetric positive semidefinite covariance on `ℕ` depending measurably on `x`, the laws
of the centred Gaussian sequences with covariance `c x` form a Markov kernel. -/
theorem exists_kernel_gaussianSequence {E : Type*} [MeasurableSpace E] (c : E → ℕ → ℕ → ℝ)
    (hmeas : ∀ i j, Measurable fun x => c x i j) (hsymm : ∀ x i j, c x i j = c x j i)
    (hpos : ∀ (x : E) (S : Finset ℕ) (w : ℕ → ℝ), 0 ≤ ∑ i ∈ S, ∑ j ∈ S, w i * w j * c x i j) :
    ∃ κ : Kernel E (ℕ → ℝ), IsMarkovKernel κ ∧
      ∀ x, IsGaussianProcess (fun (i : ℕ) (z : ℕ → ℝ) => z i) (κ x) ∧
        (∀ i, ∫ z, z i ∂κ x = 0) ∧ ∀ i j, ∫ z, z i * z j ∂κ x = c x i j := by
  classical
  let hProj : ∀ x : E, IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ)
      (fun J : Finset ℕ => finiteGaussian c x J) :=
    fun x => isProjectiveMeasureFamily_finiteGaussian c x (hsymm x) (hpos x)
  let κ : Kernel E (ℕ → ℝ) :=
    ⟨fun x => projectiveGaussian c hProj x, measurable_projectiveGaussian c hmeas hProj⟩
  refine ⟨κ, ?_, ?_⟩
  · exact ⟨fun x => isProbabilityMeasure_projectiveGaussian c hProj x⟩
  · intro x
    refine ⟨?_, integral_eval_projectiveGaussian c hProj x,
      integral_mul_eval_projectiveGaussian c hProj x (hsymm x) (hpos x)⟩
    · constructor
      intro I
      have hfin : ∀ J : Finset ℕ, IsProbabilityMeasure (finiteGaussian c x J) :=
        fun J => isProbabilityMeasure_finiteGaussian c x J
      have hmap : (κ x).map I.restrict = finiteGaussian c x I :=
        (isProjectiveLimit_projectiveLimit (α := fun _ : ℕ => ℝ)
          (P := fun K : Finset ℕ => finiteGaussian c x K) (hProj x)) I
      refine ⟨(Finset.measurable_restrict (X := fun _ : ℕ => ℝ) I).aemeasurable, ?_⟩
      have hfun : (fun z : ℕ → ℝ => I.restrict (fun i : ℕ => z i)) = I.restrict := by
        funext z
        rfl
      show IsGaussian ((κ x).map (fun z : ℕ → ℝ => I.restrict (fun i : ℕ => z i)))
      rw [hfun, hmap]
      exact isGaussian_finiteGaussian c x I

end LevyMaps
