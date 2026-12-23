module

public import LevyMaps.Statements.LabelledLooptree
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Finite-dimensional laws of the labels
-/

@[expose] public section

namespace LevyMaps

open Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod Matrix
open scoped unitInterval RealInnerProductSpace BoundedContinuousFunction Matrix

variable {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

private instance labelFiniteLawsPseudoMetrizableMatrix {q : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin q) (Fin q) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin q → Fin q → ℝ))

private noncomputable def labelMatrix {q : ℕ} (a : ℝ) (z : Fin q → I) (f : D 1 ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  fun i j => labelCovariance a f (z i) (z j)

private noncomputable def zproj {q : ℕ} (z : Fin q → I) (g : C(I, ℝ)) : Fin q → ℝ :=
  fun j => g (z j)

private noncomputable def zprojEuclid {q : ℕ} (z : Fin q → I) (g : C(I, ℝ)) :
    EuclideanSpace ℝ (Fin q) :=
  (EuclideanSpace.equiv (Fin q) ℝ).symm (zproj z g)

private lemma continuous_zproj {q : ℕ} (z : Fin q → I) : Continuous (zproj z) := by
  apply continuous_pi
  intro j
  exact continuous_eval_const (z j)

private lemma continuous_zprojEuclid {q : ℕ} (z : Fin q → I) :
    Continuous (zprojEuclid z) :=
  (EuclideanSpace.equiv (Fin q) ℝ).symm.continuous.comp (continuous_zproj z)

private noncomputable def evalMapEuclidean {q : ℕ} :
    C(E × EuclideanSpace ℝ (Fin q), E × (Fin q → ℝ)) where
  toFun p := (p.1, EuclideanSpace.equiv (Fin q) ℝ p.2)
  continuous_toFun :=
    continuous_fst.prodMk
      ((EuclideanSpace.equiv (Fin q) ℝ).continuous.comp continuous_snd)

private noncomputable def prodMatrixOfPiMap {q : ℕ} :
    C(E × (Fin q → Fin q → ℝ), E × Matrix (Fin q) (Fin q) ℝ) where
  toFun p := (p.1, Matrix.of p.2)
  continuous_toFun := continuous_fst.prodMk (Continuous.matrixOf continuous_snd)

private noncomputable def precompEuclidean {q : ℕ}
    (F : (E × (Fin q → ℝ)) →ᵇ ℝ) : (E × EuclideanSpace ℝ (Fin q)) →ᵇ ℝ :=
  F.compContinuous evalMapEuclidean

omit [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma precompEuclidean_apply_zprojEuclid {q : ℕ}
    (F : (E × (Fin q → ℝ)) →ᵇ ℝ) (y : E) (z : Fin q → I) (g : C(I, ℝ)) :
    precompEuclidean F (y, zprojEuclid z g) = F (y, zproj z g) := by
  change F (y, (EuclideanSpace.equiv (Fin q) ℝ)
    ((EuclideanSpace.equiv (Fin q) ℝ).symm (zproj z g))) = F (y, zproj z g)
  rw [ContinuousLinearEquiv.apply_symm_apply]

private noncomputable def gaussianProbMeasure {q : ℕ}
    (c : {c : Matrix (Fin q) (Fin q) ℝ // Matrix.PosSemidef c}) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin q)) :=
  ⟨multivariateGaussian 0 c.1, inferInstance⟩

private noncomputable def gaussianProductMeasure {q : ℕ}
    (y : E) (c : {c : Matrix (Fin q) (Fin q) ℝ // Matrix.PosSemidef c}) :
    ProbabilityMeasure (E × EuclideanSpace ℝ (Fin q)) :=
  (diracProba y).prod (gaussianProbMeasure c)

omit [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E] in
private lemma gaussianProductMeasure_integral {q : ℕ}
    (F : (E × (Fin q → ℝ)) →ᵇ ℝ)
    (y : E) (c : {c : Matrix (Fin q) (Fin q) ℝ // Matrix.PosSemidef c}) :
    ∫ p, precompEuclidean F p ∂(gaussianProductMeasure y c) =
      ∫ w, precompEuclidean F (y, w) ∂(multivariateGaussian 0 c.1) := by
  change ∫ p, precompEuclidean F p ∂
    ((Measure.dirac y).prod (multivariateGaussian 0 c.1)) = _
  rw [Measure.dirac_prod]
  exact integral_map (measurable_prodMk_left (x := y)).aemeasurable
    (precompEuclidean F).continuous.measurable.aestronglyMeasurable

private lemma charFun_gaussianProbMeasure {q : ℕ}
    (c : {c : Matrix (Fin q) (Fin q) ℝ // Matrix.PosSemidef c})
    (u : EuclideanSpace ℝ (Fin q)) :
    charFun (gaussianProbMeasure c) u =
      Complex.exp (-(((u ⬝ᵥ c.1 *ᵥ u : ℝ) : ℂ) / 2)) := by
  change charFun (multivariateGaussian 0 c.1) u = _
  rw [charFun_multivariateGaussian c.2 u]
  simp

private lemma continuous_matrix_quadratic {q : ℕ} (u : EuclideanSpace ℝ (Fin q)) :
    Continuous (fun c : Matrix (Fin q) (Fin q) ℝ => u ⬝ᵥ c *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  have hcoord : Continuous (fun c : Matrix (Fin q) (Fin q) ℝ => c i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact continuous_const.mul (hcoord.mul continuous_const)

private lemma tendsto_multivariateGaussian_of_tendsto {q : ℕ}
    {c : ℕ → Matrix (Fin q) (Fin q) ℝ} {c0 : Matrix (Fin q) (Fin q) ℝ}
    (hc : ∀ n, Matrix.PosSemidef (c n)) (hc0 : Matrix.PosSemidef c0)
    (h : Tendsto c atTop (𝓝 c0)) :
    Tendsto (fun n => gaussianProbMeasure ⟨c n, hc n⟩) atTop
      (𝓝 (gaussianProbMeasure ⟨c0, hc0⟩)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro u
  simp_rw [charFun_gaussianProbMeasure]
  have hquad : Tendsto (fun n => u ⬝ᵥ c n *ᵥ u) atTop (𝓝 (u ⬝ᵥ c0 *ᵥ u)) :=
    (continuous_matrix_quadratic u).tendsto c0 |>.comp h
  have hcont : Continuous (fun x : ℝ =>
      Complex.exp (-(((x : ℝ) : ℂ) / 2))) :=
    Complex.continuous_exp.comp
      (Complex.continuous_ofReal.div_const 2).neg
  exact (hcont.tendsto (u ⬝ᵥ c0 *ᵥ u)).comp hquad

private lemma continuous_gaussianProbMeasure {q : ℕ} :
    Continuous (gaussianProbMeasure (q := q) :
      {c : Matrix (Fin q) (Fin q) ℝ // Matrix.PosSemidef c} →
        ProbabilityMeasure (EuclideanSpace ℝ (Fin q))) := by
  rw [continuous_iff_seqContinuous]
  intro cseq c0 hseq
  have hval : Tendsto (fun n => (cseq n).1) atTop (𝓝 c0.1) :=
    (continuous_subtype_val.tendsto c0).comp hseq
  exact tendsto_multivariateGaussian_of_tendsto (fun n => (cseq n).2) c0.2 hval

private noncomputable def gaussianIntegralOnPSD {q : ℕ}
    (F : (E × (Fin q → ℝ)) →ᵇ ℝ)
    (p : {p : E × Matrix (Fin q) (Fin q) ℝ // Matrix.PosSemidef p.2}) : ℝ :=
  ∫ x, precompEuclidean F x ∂(gaussianProductMeasure p.1.1 ⟨p.1.2, p.2⟩)

private lemma continuous_gaussianIntegralOnPSD {q : ℕ}
    (F : (E × (Fin q → ℝ)) →ᵇ ℝ) :
    Continuous (gaussianIntegralOnPSD (E := E) F) := by
  let Fe := precompEuclidean F
  let projE : {p : E × Matrix (Fin q) (Fin q) ℝ // Matrix.PosSemidef p.2} → E :=
    fun p => p.1.1
  let projC : {p : E × Matrix (Fin q) (Fin q) ℝ // Matrix.PosSemidef p.2} →
      {c : Matrix (Fin q) (Fin q) ℝ // Matrix.PosSemidef c} :=
    fun p => ⟨p.1.2, p.2⟩
  have hprojE : Continuous projE :=
    continuous_fst.comp continuous_subtype_val
  have hprojC : Continuous projC :=
    Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) (fun p => p.2)
  have hprod : Continuous (fun p =>
      (diracProba (projE p)).prod (gaussianProbMeasure (projC p))) := by
    have hpair : Continuous (fun p =>
        (diracProba (projE p), gaussianProbMeasure (projC p))) :=
      Continuous.prodMk (continuous_diracProba.comp hprojE)
        (continuous_gaussianProbMeasure.comp hprojC)
    exact (ProbabilityMeasure.continuous_prod (α := E)
      (β := EuclideanSpace ℝ (Fin q))).comp hpair
  have hIntCont := ProbabilityMeasure.continuous_integral_boundedContinuousFunction Fe
  exact hIntCont.comp hprod

private lemma integral_sum_mul_labels_eq_zero {q : ℕ}
    {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ] (z : Fin q → I)
    (hX_memLp : ∀ j, MemLp (fun g : C(I, ℝ) => g (z j)) 2 μ)
    (hmean : ∀ j, ∫ g, g (z j) ∂μ = 0)
    (u : Fin q → ℝ) :
    ∫ g, (∑ j : Fin q, u j * g (z j)) ∂μ = 0 := by
  have houter : ∫ g, (∑ j : Fin q, u j * g (z j)) ∂μ =
      ∑ j : Fin q, ∫ g, u j * g (z j) ∂μ :=
    integral_finsetSum (Finset.univ) fun j _ =>
      ((hX_memLp j).const_mul (u j)).integrable (by norm_num)
  rw [houter]
  simp_rw [integral_const_mul, hmean]
  simp

private lemma variance_sum_mul_labels {q : ℕ}
    {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ] (z : Fin q → I)
    (C : Matrix (Fin q) (Fin q) ℝ)
    (hX_memLp : ∀ j, MemLp (fun g : C(I, ℝ) => g (z j)) 2 μ)
    (hmean : ∀ j, ∫ g, g (z j) ∂μ = 0)
    (hcov : ∀ i j, ∫ g, g (z i) * g (z j) ∂μ = C i j)
    (u : Fin q → ℝ) :
    variance (fun g : C(I, ℝ) => ∑ j : Fin q, u j * g (z j)) μ =
      u ⬝ᵥ C *ᵥ u := by
  let F : C(I, ℝ) → ℝ := fun g => ∑ j : Fin q, u j * g (z j)
  have hF_cont : Continuous F := by
    dsimp [F]
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (continuous_eval_const (z j))
  have hF_meas : AEMeasurable F μ := hF_cont.measurable.aemeasurable
  have hmeanF : ∫ g, F g ∂μ = 0 :=
    integral_sum_mul_labels_eq_zero z hX_memLp hmean u
  rw [variance_eq_integral hF_meas]
  simp only [hmeanF, sub_zero]
  have hterm_int (i j : Fin q) :
      Integrable (fun g : C(I, ℝ) => (u i * u j) * (g (z i) * g (z j))) μ :=
    ((hX_memLp i).integrable_mul (hX_memLp j)).const_mul (u i * u j)
  have hfun : (fun g : C(I, ℝ) => (F g) ^ 2) =
      fun g : C(I, ℝ) => ∑ i : Fin q, ∑ j : Fin q,
        (u i * u j) * (g (z i) * g (z j)) := by
    funext g
    simp only [F, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have houter : ∫ g, (∑ i : Fin q, ∑ j : Fin q,
        (u i * u j) * (g (z i) * g (z j))) ∂μ =
      ∑ i : Fin q, ∫ g, (∑ j : Fin q,
        (u i * u j) * (g (z i) * g (z j))) ∂μ :=
    integral_finsetSum (Finset.univ) fun i _ =>
      integrable_finsetSum (Finset.univ) fun j _ => hterm_int i j
  have hstep1 : ∫ g, (F g) ^ 2 ∂μ =
      ∑ i : Fin q, ∑ j : Fin q,
        ∫ g, (u i * u j) * (g (z i) * g (z j)) ∂μ := by
    rw [hfun, houter]
    apply Finset.sum_congr rfl
    intro i _
    have hinner : ∫ g, (∑ j : Fin q,
          (u i * u j) * (g (z i) * g (z j))) ∂μ =
        ∑ j : Fin q, ∫ g,
          (u i * u j) * (g (z i) * g (z j)) ∂μ :=
      integral_finsetSum (Finset.univ) fun j _ => hterm_int i j
    rw [hinner]
  have hstep2 : (∑ i : Fin q, ∑ j : Fin q,
        ∫ g, (u i * u j) * (g (z i) * g (z j)) ∂μ) =
      ∑ i : Fin q, ∑ j : Fin q, u i * u j * C i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, hcov i j]
  have hdot : u ⬝ᵥ C *ᵥ u = ∑ i : Fin q, ∑ j : Fin q, u i * u j * C i j := by
    simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hdot]
  exact hstep1.trans hstep2

private lemma hasGaussianLaw_eval_labels {q : ℕ} {μ : Measure (C(I, ℝ))}
    (z : Fin q → I)
    (hproc : IsGaussianProcess (fun (t : I) (g : C(I, ℝ)) => g t) μ) :
    HasGaussianLaw (fun g : C(I, ℝ) => fun j : Fin q => g (z j)) μ := by
  classical
  let s : Finset I := Finset.univ.image z
  let idx : Fin q → s :=
    fun j => ⟨z j, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  let Lmap : ((i : s) → ℝ) →L[ℝ] (Fin q → ℝ) :=
    Pi.compRightL ℝ (fun _ : s => ℝ) idx
  have hbase : HasGaussianLaw (fun g : C(I, ℝ) => s.restrict (fun t => g t)) μ :=
    hproc.hasGaussianLaw s
  have hmap := hbase.map Lmap
  exact hmap.congr (Filter.Eventually.of_forall fun g => by
    funext j
    simp [Lmap, idx, Pi.compRightL, Finset.restrict_def])

private lemma inner_zprojEuclid {q : ℕ} (z : Fin q → I)
    (u : EuclideanSpace ℝ (Fin q)) (g : C(I, ℝ)) :
    ⟪u, zprojEuclid z g⟫ = ∑ j : Fin q, u j * g (z j) := by
  rw [zprojEuclid, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [zproj, mul_comm]

private lemma ae_gaussianLaw_and_posSemidef {a : ℝ} {Q : Measure (D 1 ℝ)}
    {κ : Kernel (D 1 ℝ) C(I, ℝ)} {q : ℕ} (z : Fin q → I)
    (h : ∀ᵐ f ∂Q,
      IsGaussianProcess (fun (t : I) (g : C(I, ℝ)) => g t) (κ f) ∧
      (∀ t, ∫ g, g t ∂(κ f) = 0) ∧
      ∀ s t, ∫ g, g s * g t ∂(κ f) = labelCovariance a f s t) :
    ∀ᵐ f ∂Q,
      (κ f).map (zprojEuclid z) = multivariateGaussian 0 (labelMatrix a z f) ∧
      Matrix.PosSemidef (labelMatrix a z f) := by
  filter_upwards [h] with f hf
  rcases hf with ⟨hproc, hmean, hcov⟩
  let μ := κ f
  let C : Matrix (Fin q) (Fin q) ℝ := labelMatrix a z f
  have hXz : HasGaussianLaw (fun g : C(I, ℝ) => fun j : Fin q => g (z j)) μ :=
    hasGaussianLaw_eval_labels z hproc
  have : IsProbabilityMeasure μ := hXz.isProbabilityMeasure
  have hX_memLp (j : Fin q) : MemLp (fun g : C(I, ℝ) => g (z j)) 2 μ := by
    have hcoord : HasGaussianLaw (fun g : C(I, ℝ) => g (z j)) μ := hXz.eval j
    exact hcoord.memLp_two
  have hmeanC : ∀ j : Fin q, ∫ g, g (z j) ∂μ = 0 := fun j => hmean (z j)
  have hcovC : ∀ i j : Fin q, ∫ g, g (z i) * g (z j) ∂μ = C i j :=
    fun i j => hcov (z i) (z j)
  have hC_herm : Matrix.IsHermitian C := Matrix.IsHermitian.ext fun i j => by
    simp only [star_trivial]
    change labelCovariance a f (z j) (z i) = labelCovariance a f (z i) (z j)
    rw [← hcov (z j) (z i), ← hcov (z i) (z j)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun g => by ring
  have hC_psd : Matrix.PosSemidef C := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hC_herm ?_
    intro u
    have hvar := variance_sum_mul_labels z C hX_memLp hmeanC hcovC u
    have hnonneg : 0 ≤ u ⬝ᵥ C *ᵥ u := by
      rw [← hvar]
      exact variance_nonneg _ _
    simpa only [star_trivial] using hnonneg
  let toEuclid : (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    (EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap
  have hXe : HasGaussianLaw (zprojEuclid z) μ := by
    have hmap := hXz.map toEuclid
    exact hmap.congr (Filter.Eventually.of_forall fun g => rfl)
  have hLaw : μ.map (zprojEuclid z) = multivariateGaussian 0 C := by
    apply Measure.ext_of_charFun
    funext u
    have hmean_inner : ∫ g, ⟪u, zprojEuclid z g⟫ ∂μ = 0 := by
      have hcongr : (fun g : C(I, ℝ) => ⟪u, zprojEuclid z g⟫) =
          fun g : C(I, ℝ) => ∑ j : Fin q, u j * g (z j) := by
        funext g
        exact inner_zprojEuclid z u g
      rw [hcongr]
      exact integral_sum_mul_labels_eq_zero z hX_memLp hmeanC u
    have hvar_inner : variance (fun g : C(I, ℝ) => ⟪u, zprojEuclid z g⟫) μ =
        u ⬝ᵥ C *ᵥ u := by
      have hcongr : (fun g : C(I, ℝ) => ⟪u, zprojEuclid z g⟫) =
          fun g : C(I, ℝ) => ∑ j : Fin q, u j * g (z j) := by
        funext g
        exact inner_zprojEuclid z u g
      rw [hcongr]
      exact variance_sum_mul_labels z C hX_memLp hmeanC hcovC u
    rw [hXe.charFun_map_eq u, charFun_multivariateGaussian hC_psd u,
      hmean_inner, hvar_inner]
    simp
  exact ⟨hLaw, hC_psd⟩

omit [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma integral_compProd_labelled {a : ℝ} {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q] {κ : Kernel (D 1 ℝ) C(I, ℝ)} [IsMarkovKernel κ]
    {Y : D 1 ℝ → E} {q : ℕ} (z : Fin q → I)
    (F : (E × (Fin q → ℝ)) →ᵇ ℝ)
    (Gext : (E × Matrix (Fin q) (Fin q) ℝ) →ᵇ ℝ)
    (hae : ∀ᵐ f ∂Q,
      (κ f).map (zprojEuclid z) = multivariateGaussian 0 (labelMatrix a z f) ∧
      Matrix.PosSemidef (labelMatrix a z f))
    (hGext : ∀ (y : E) (c : Matrix (Fin q) (Fin q) ℝ), Matrix.PosSemidef c →
      Gext (y, c) = ∫ w, precompEuclidean F (y, w) ∂(multivariateGaussian 0 c))
    (hInt : Integrable (fun p : D 1 ℝ × C(I, ℝ) => F (Y p.1, zproj z p.2))
      (Q ⊗ₘ κ)) :
    ∫ p, F (Y p.1, zproj z p.2) ∂(Q ⊗ₘ κ) =
      ∫ f, Gext (Y f, labelMatrix a z f) ∂Q := by
  rw [Measure.integral_compProd hInt]
  apply integral_congr_ae
  filter_upwards [hae] with f hf
  rcases hf with ⟨hLaw, hPSD⟩
  have hXe_meas : AEMeasurable (zprojEuclid z) (κ f) :=
    (continuous_zprojEuclid z).measurable.aemeasurable
  have hsection : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin q) =>
      precompEuclidean F (Y f, w)) ((κ f).map (zprojEuclid z)) :=
    ((precompEuclidean F).continuous.comp
      (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
  calc
    ∫ g, F (Y f, zproj z g) ∂(κ f)
        = ∫ g, precompEuclidean F (Y f, zprojEuclid z g) ∂(κ f) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun g =>
              (precompEuclidean_apply_zprojEuclid F (Y f) z g).symm
    _ = ∫ w, precompEuclidean F (Y f, w) ∂((κ f).map (zprojEuclid z)) := by
            exact (integral_map hXe_meas hsection).symm
    _ = ∫ w, precompEuclidean F (Y f, w) ∂(multivariateGaussian 0 (labelMatrix a z f)) := by
            rw [hLaw]
    _ = Gext (Y f, labelMatrix a z f) := by
            rw [hGext (Y f) (labelMatrix a z f) hPSD]

/-- If a function `Y` of the path and the covariances of the labels at finitely many times converge jointly
in law, then so do `Y` and the labels at these times. -/
theorem tendstoInDistribution_labels {a : ℝ} {Q : ℕ → Measure (D 1 ℝ)} {Q' : Measure (D 1 ℝ)}
    [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure Q']
    {L : ℕ → Measure (D 1 ℝ × C(I, ℝ))} {L' : Measure (D 1 ℝ × C(I, ℝ))}
    [∀ n, IsProbabilityMeasure (L n)] [IsProbabilityMeasure L']
    (hL : ∀ n, IsLabelledLaw a (Q n) (L n)) (hL' : IsLabelledLaw a Q' L') {Y : D 1 ℝ → E} {q : ℕ}
    (z : Fin q → I)
    (h : TendstoInDistribution
      (fun _ f => (Y f, fun i j : Fin q => labelCovariance a f (z i) (z j))) atTop
      (fun f => (Y f, fun i j : Fin q => labelCovariance a f (z i) (z j))) Q Q') :
    TendstoInDistribution (fun _ p => (Y p.1, fun j => p.2 (z j))) atTop
      (fun p => (Y p.1, fun j => p.2 (z j))) L L' := by
  classical
  choose κ hκ using hL
  choose κ' hκ' using hL'
  have hAe (n : ℕ) : ∀ᵐ f ∂Q n,
      (κ n f).map (zprojEuclid z) = multivariateGaussian 0 (labelMatrix a z f) ∧
      Matrix.PosSemidef (labelMatrix a z f) :=
    ae_gaussianLaw_and_posSemidef (a := a) (Q := Q n) (κ := κ n) z (hκ n).2.2
  have hAe' : ∀ᵐ f ∂Q',
      (κ' f).map (zprojEuclid z) = multivariateGaussian 0 (labelMatrix a z f) ∧
      Matrix.PosSemidef (labelMatrix a z f) :=
    ae_gaussianLaw_and_posSemidef (a := a) (Q := Q') (κ := κ') z hκ'.2.2
  have hY_Q (n : ℕ) : AEMeasurable Y (Q n) := by
    exact (continuous_fst.measurable.comp_aemeasurable (h.forall_aemeasurable n)).congr
      (Filter.Eventually.of_forall fun f => rfl)
  have hY_Q' : AEMeasurable Y Q' := by
    exact (continuous_fst.measurable.comp_aemeasurable h.aemeasurable_limit).congr
      (Filter.Eventually.of_forall fun f => rfl)
  have hL_fst (n : ℕ) : (L n).fst = Q n := by
    have : IsMarkovKernel (κ n) := (hκ n).1
    rw [(hκ n).2.1]
    exact Measure.fst_compProd (Q n) (κ n)
  have hL'_fst : L'.fst = Q' := by
    have : IsMarkovKernel κ' := hκ'.1
    rw [hκ'.2.1]
    exact Measure.fst_compProd Q' κ'
  have hqmpL (n : ℕ) : QuasiMeasurePreserving Prod.fst (L n) (Q n) := by
    refine ⟨measurable_fst, ?_⟩
    change (L n).fst ≪ Q n
    rw [hL_fst n]
  have hqmpL' : QuasiMeasurePreserving Prod.fst L' Q' := by
    refine ⟨measurable_fst, ?_⟩
    change L'.fst ≪ Q'
    rw [hL'_fst]
  have hY_L (n : ℕ) : AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) => Y p.1) (L n) :=
    (hY_Q n).comp_quasiMeasurePreserving (hqmpL n)
  have hY_L' : AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) => Y p.1) L' :=
    (hY_Q').comp_quasiMeasurePreserving hqmpL'
  have hz_meas : Measurable (fun p : D 1 ℝ × C(I, ℝ) => zproj z p.2) :=
    ((continuous_zproj z).comp continuous_snd).measurable
  have htarget_L (n : ℕ) : AEMeasurable
      (fun p : D 1 ℝ × C(I, ℝ) => (Y p.1, zproj z p.2)) (L n) :=
    (hY_L n).prodMk hz_meas.aemeasurable
  have htarget_L' : AEMeasurable
      (fun p : D 1 ℝ × C(I, ℝ) => (Y p.1, zproj z p.2)) L' :=
    hY_L'.prodMk hz_meas.aemeasurable
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto (E := E × (Fin q → ℝ))
    ℝ htarget_L htarget_L').2 ?_
  intro F
  let s : Set (E × Matrix (Fin q) (Fin q) ℝ) := {p | Matrix.PosSemidef p.2}
  have hs : IsClosed s := by
    simpa [s] using Matrix.posSemidef_is_closed.preimage
      (continuous_snd : Continuous
        (Prod.snd : (E × Matrix (Fin q) (Fin q) ℝ) → Matrix (Fin q) (Fin q) ℝ))
  have hbound (p : s) : |gaussianIntegralOnPSD F p| ≤ ‖precompEuclidean F‖ := by
    simpa [gaussianIntegralOnPSD, Real.norm_eq_abs] using
      (precompEuclidean F).norm_integral_le_norm
        (gaussianProductMeasure p.1.1 ⟨p.1.2, p.2⟩)
  let Gb : s →ᵇ ℝ :=
    { toFun := gaussianIntegralOnPSD F
      continuous_toFun := continuous_gaussianIntegralOnPSD F
      map_bounded' := ⟨2 * ‖precompEuclidean F‖, fun x y => by
        have htri : |gaussianIntegralOnPSD F x - gaussianIntegralOnPSD F y| ≤
            |gaussianIntegralOnPSD F x| + |gaussianIntegralOnPSD F y| := by
          calc
            |gaussianIntegralOnPSD F x - gaussianIntegralOnPSD F y|
                = |gaussianIntegralOnPSD F x + -gaussianIntegralOnPSD F y| := by
                    rw [sub_eq_add_neg]
            _ ≤ |gaussianIntegralOnPSD F x| + |-gaussianIntegralOnPSD F y| := abs_add_le _ _
            _ = |gaussianIntegralOnPSD F x| + |gaussianIntegralOnPSD F y| := by rw [abs_neg]
        calc
          dist (gaussianIntegralOnPSD F x) (gaussianIntegralOnPSD F y)
              = |gaussianIntegralOnPSD F x - gaussianIntegralOnPSD F y| := Real.dist_eq _ _
          _ ≤ |gaussianIntegralOnPSD F x| + |gaussianIntegralOnPSD F y| := htri
          _ ≤ ‖precompEuclidean F‖ + ‖precompEuclidean F‖ := add_le_add (hbound x) (hbound y)
          _ = 2 * ‖precompEuclidean F‖ := by ring⟩ }
  obtain ⟨Gext, -, hGext_restrict⟩ :=
    BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed Gb hs
  have hGext_formula (y : E) (c : Matrix (Fin q) (Fin q) ℝ) (hc : Matrix.PosSemidef c) :
      Gext (y, c) = ∫ w, precompEuclidean F (y, w) ∂(multivariateGaussian 0 c) := by
    have h := congrArg (fun g : s →ᵇ ℝ => g ⟨(y, c), hc⟩) hGext_restrict
    rw [BoundedContinuousFunction.domRestrict_apply] at h
    rw [h]
    change ∫ x, precompEuclidean F x ∂(gaussianProductMeasure y ⟨c, hc⟩) = _
    exact gaussianProductMeasure_integral F y ⟨c, hc⟩
  have hconv : Tendsto (fun n => ∫ f, Gext (Y f, labelMatrix a z f) ∂Q n) atTop
      (𝓝 (∫ f, Gext (Y f, labelMatrix a z f) ∂Q')) := by
    have hmeas_pair (n : ℕ) : AEMeasurable (fun f : D 1 ℝ =>
        (Y f, fun i j : Fin q => labelCovariance a f (z i) (z j))) (Q n) :=
      h.forall_aemeasurable n
    have hmeas_pair' : AEMeasurable (fun f : D 1 ℝ =>
        (Y f, fun i j : Fin q => labelCovariance a f (z i) (z j))) Q' :=
      h.aemeasurable_limit
    let GextPi : (E × (Fin q → Fin q → ℝ)) →ᵇ ℝ :=
      Gext.compContinuous (prodMatrixOfPiMap (E := E) (q := q))
    have htest := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto
      (Ω := E × (Fin q → Fin q → ℝ)) ℝ).1 h.tendsto GextPi
    have hmap_int (n : ℕ) :
        ∫ ω : E × (Fin q → Fin q → ℝ), GextPi ω ∂((Q n).map
          (fun f : D 1 ℝ => (Y f, fun i j : Fin q => labelCovariance a f (z i) (z j))))
          = ∫ f, Gext (Y f, labelMatrix a z f) ∂Q n := by
      rw [integral_map (hmeas_pair n) GextPi.continuous.measurable.aestronglyMeasurable]
      rfl
    have hmap_int' :
        ∫ ω : E × (Fin q → Fin q → ℝ), GextPi ω ∂(Q'.map
          (fun f : D 1 ℝ => (Y f, fun i j : Fin q => labelCovariance a f (z i) (z j))))
          = ∫ f, Gext (Y f, labelMatrix a z f) ∂Q' := by
      rw [integral_map hmeas_pair' GextPi.continuous.measurable.aestronglyMeasurable]
      rfl
    change Tendsto (fun n => ∫ ω : E × (Fin q → Fin q → ℝ), GextPi ω ∂
        ((Q n).map (fun f : D 1 ℝ => (Y f, fun i j : Fin q => labelCovariance a f (z i) (z j)))))
      atTop (𝓝 (∫ ω : E × (Fin q → Fin q → ℝ), GextPi ω ∂
        (Q'.map (fun f : D 1 ℝ => (Y f, fun i j : Fin q => labelCovariance a f (z i) (z j)))))) at htest
    rw [hmap_int'] at htest
    exact htest.congr fun n => hmap_int n
  have hIntL (n : ℕ) : Integrable (fun p : D 1 ℝ × C(I, ℝ) =>
      F (Y p.1, zproj z p.2)) (L n) := by
    refine Integrable.of_bound
      (F.continuous.measurable.comp_aemeasurable (htarget_L n)).aestronglyMeasurable
      ‖F‖ ?_
    filter_upwards with p
    exact F.norm_coe_le_norm (Y p.1, zproj z p.2)
  have hIntL' : Integrable (fun p : D 1 ℝ × C(I, ℝ) =>
      F (Y p.1, zproj z p.2)) L' := by
    refine Integrable.of_bound
      (F.continuous.measurable.comp_aemeasurable htarget_L').aestronglyMeasurable
      ‖F‖ ?_
    filter_upwards with p
    exact F.norm_coe_le_norm (Y p.1, zproj z p.2)
  have hEqL (n : ℕ) :
      ∫ p, F (Y p.1, zproj z p.2) ∂(L n) =
        ∫ f, Gext (Y f, labelMatrix a z f) ∂(Q n) := by
    have : IsMarkovKernel (κ n) := (hκ n).1
    have hInt : Integrable (fun p : D 1 ℝ × C(I, ℝ) =>
        F (Y p.1, zproj z p.2)) (Q n ⊗ₘ κ n) := by
      rw [← (hκ n).2.1]
      exact hIntL n
    have hEq := integral_compProd_labelled (a := a) (Q := Q n) (κ := κ n) (Y := Y)
      z F Gext (hAe n) hGext_formula hInt
    rw [← (hκ n).2.1] at hEq
    exact hEq
  have hEqL' :
      ∫ p, F (Y p.1, zproj z p.2) ∂L' =
        ∫ f, Gext (Y f, labelMatrix a z f) ∂Q' := by
    have : IsMarkovKernel κ' := hκ'.1
    have hInt : Integrable (fun p : D 1 ℝ × C(I, ℝ) =>
        F (Y p.1, zproj z p.2)) (Q' ⊗ₘ κ') := by
      rw [← hκ'.2.1]
      exact hIntL'
    have hEq := integral_compProd_labelled (a := a) (Q := Q') (κ := κ') (Y := Y)
      z F Gext hAe' hGext_formula hInt
    rw [← hκ'.2.1] at hEq
    exact hEq
  simpa [hEqL, hEqL'] using hconv

end LevyMaps
