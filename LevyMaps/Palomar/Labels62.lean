module

public import LevyMaps.Palomar.MeasuredSpace62

/-!
# Labels given by conditional characteristic functions and the labels of the library
-/

@[expose] public section

noncomputable section

namespace LevyMaps.Challenge62

open Set MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval Classical

private lemma labelCovariance_coe (a : ℝ) (f : D 1 ℝ) (s t : I) :
    labelCovariance a (⇑f) s t = LevyMaps.labelCovariance a f s t := rfl

private lemma comap_coe_D {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → D 1 ℝ) :
    MeasurableSpace.comap (fun ω => ⇑(Y ω)) (inferInstance : MeasurableSpace (I → ℝ)) =
      MeasurableSpace.comap Y inferInstance := by
  have hcoe : MeasurableSpace.comap (fun f : D 1 ℝ => ⇑f)
      (inferInstance : MeasurableSpace (I → ℝ)) =
        (inferInstance : MeasurableSpace (D 1 ℝ)) := by
    change MeasurableSpace.comap (fun f : D 1 ℝ => ⇑f) MeasurableSpace.pi = _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    simpa [Function.comp_def] using
      (BGW.Skorokhod.measurableSpace_eq_iSup_comap_eval (T := (1 : ℝ)) (E := ℝ)
        (S := Set.univ) dense_univ zero_le_one (mem_univ _)).symm
  rw [show (fun ω => ⇑(Y ω)) = (fun f : D 1 ℝ => ⇑f) ∘ Y from rfl,
    ← MeasurableSpace.comap_comp, hcoe]

private lemma integrable_of_norm_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → E}
    (hmeas : AEStronglyMeasurable f μ) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) : Integrable f μ :=
  Integrable.of_bound hmeas M (Filter.Eventually.of_forall hM)

private lemma norm_exp_I_mul_real_le_one (x : ℝ) : ‖Complex.exp (((x : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
  rw [Complex.norm_exp_ofReal_mul_I]

private lemma gaussian_cexp_eval {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ)
    (hmean : ∀ t, ∫ z, z t ∂μ = 0)
    {K : I → I → ℝ} (hcov : ∀ s t, ∫ z, z s * z t ∂μ = K s t)
    {q : ℕ} (u : Fin q → ℝ) (V : Fin q → I) :
    ∫ z, Complex.exp (((∑ a, u a * z (V a) : ℝ) : ℂ) * Complex.I) ∂μ =
      Complex.exp ((-(1 / 2) * (∑ a, ∑ b, u a * u b * K (V a) (V b)) : ℝ) : ℂ) := by
  classical
  let J : Finset I := Finset.univ.image V
  have hVmem : ∀ a : Fin q, V a ∈ J := fun a => Finset.mem_image_of_mem V (Finset.mem_univ a)
  let ℓ : (J → ℝ) →L[ℝ] ℝ :=
    ∑ a : Fin q, u a • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) ⟨V a, hVmem a⟩)
  let X : C(I, ℝ) → ℝ := fun z => ℓ (J.restrict (fun t : I => z t))
  have hX_eq : ∀ z : C(I, ℝ), X z = ∑ a : Fin q, u a * z (V a) := by
    intro z
    change (∑ a : Fin q, u a • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ)
      ⟨V a, hVmem a⟩)) (J.restrict (fun t : I => z t)) = _
    simp [Finset.restrict_def]
  have hX_gauss : HasGaussianLaw X μ := by
    have hJ := hGP.hasGaussianLaw J
    exact hJ.map ℓ
  have hX2 : MemLp X 2 μ := hX_gauss.memLp_two
  have hXint : Integrable X μ := hX2.integrable one_le_two
  have hmeanX : ∫ z, X z ∂μ = 0 := by
    simp_rw [hX_eq]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [integral_const_mul, hmean (V a), mul_zero]
    · intro a _
      exact (hGP.hasGaussianLaw_eval (V a)).integrable.const_mul (u a)
  have hvar : Var[X; μ] = ∑ a : Fin q, ∑ b : Fin q, u a * u b * K (V a) (V b) := by
    rw [variance_eq_sub hX2, hmeanX]
    simp
    have hsq : (fun z : C(I, ℝ) => X z ^ 2) =
        fun z => ∑ a : Fin q, ∑ b : Fin q, u a * u b * (z (V a) * z (V b)) := by
      funext z
      rw [hX_eq z, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hsq, integral_finsetSum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_const_mul, hcov (V a) (V b)]
      · intro b _
        exact ((hGP.hasGaussianLaw_eval (V a)).memLp_two.integrable_mul
          (hGP.hasGaussianLaw_eval (V b)).memLp_two).const_mul (u a * u b)
    · intro a _
      exact integrable_finsetSum Finset.univ fun b _ =>
        ((hGP.hasGaussianLaw_eval (V a)).memLp_two.integrable_mul
          (hGP.hasGaussianLaw_eval (V b)).memLp_two).const_mul (u a * u b)
  have hchar_int : ∫ z, Complex.exp (((∑ a, u a * z (V a) : ℝ) : ℂ) * Complex.I) ∂μ =
      charFunDual (μ.map X) (ContinuousLinearMap.id ℝ ℝ) := by
    rw [charFunDual_apply]
    rw [integral_map hX_gauss.aemeasurable (by fun_prop)]
    congr 1
    funext z
    simp [hX_eq z]
  calc
    ∫ z, Complex.exp (((∑ a, u a * z (V a) : ℝ) : ℂ) * Complex.I) ∂μ
        = charFunDual (μ.map X) (ContinuousLinearMap.id ℝ ℝ) := hchar_int
    _ = Complex.exp ((-Var[X; μ] / 2 : ℝ) : ℂ) := by
        have hcomp : (ContinuousLinearMap.id ℝ ℝ) ∘ X = X := rfl
        rw [hX_gauss.charFunDual_map_eq (ContinuousLinearMap.id ℝ ℝ), hcomp, hmeanX]
        congr 1
        push_cast
        ring
    _ = Complex.exp ((-(1 / 2) * (∑ a : Fin q, ∑ b : Fin q, u a * u b * K (V a) (V b)) : ℝ) : ℂ) := by
        rw [hvar]
        congr 1
        ring_nf

private lemma labelledLaw_char_ae {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {κ : Kernel (D 1 ℝ) C(I, ℝ)} [IsMarkovKernel κ]
    (hκ : ∀ᵐ f ∂Q, IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (κ f) ∧
      (∀ t, ∫ z, z t ∂κ f = 0) ∧
        ∀ s t, ∫ z, z s * z t ∂κ f = LevyMaps.labelCovariance a f s t)
    (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) :
    ∀ᵐ f ∂Q,
      ∫ z, Complex.exp (((∑ j, u j * z (t j) : ℝ) : ℂ) * Complex.I) ∂κ f =
        Complex.exp ((-(1 / 2) * (∑ j, ∑ l, u j * u l *
          LevyMaps.labelCovariance a f (t j) (t l)) : ℝ) : ℂ) := by
  filter_upwards [hκ] with f hf
  exact gaussian_cexp_eval hf.1 hf.2.1 hf.2.2 u t

private lemma condDistrib_fst_snd_compProd {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (κ : Kernel (D 1 ℝ) C(I, ℝ)) [IsMarkovKernel κ] :
    condDistrib (fun p : D 1 ℝ × C(I, ℝ) => p.2) (fun p : D 1 ℝ × C(I, ℝ) => p.1)
        (Q ⊗ₘ κ) =ᵐ[Q] κ := by
  have hcomp : (Q ⊗ₘ κ).map (fun p : D 1 ℝ × C(I, ℝ) => (p.1, p.2)) =
      (Q ⊗ₘ κ).map Prod.fst ⊗ₘ κ := by
    have hid : (fun p : D 1 ℝ × C(I, ℝ) => (p.1, p.2)) = id := by funext p; rfl
    rw [hid, Measure.map_id]
    change Q ⊗ₘ κ = (Q ⊗ₘ κ).fst ⊗ₘ κ
    rw [Measure.fst_compProd]
  have h := condDistrib_ae_eq_of_measure_eq_compProd (μ := Q ⊗ₘ κ)
    (X := fun p : D 1 ℝ × C(I, ℝ) => p.1)
    (Y := fun p : D 1 ℝ × C(I, ℝ) => p.2) (κ := κ)
    measurable_fst.aemeasurable measurable_snd.aemeasurable hcomp
  change condDistrib (fun p : D 1 ℝ × C(I, ℝ) => p.2)
    (fun p : D 1 ℝ × C(I, ℝ) => p.1) (Q ⊗ₘ κ) =ᵐ[(Q ⊗ₘ κ).map Prod.fst] κ at h
  rw [show (Q ⊗ₘ κ).map Prod.fst = Q from by
    simpa [Measure.fst] using (Measure.fst_compProd Q κ)] at h
  exact h

private lemma measurable_z_of_isLabelProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a : ℝ} {Y : Ω → D 1 ℝ} {z : Ω → C(I, ℝ)}
    (hz : IsLabelProcess P a (fun ω => ⇑(Y ω)) fun ω => ⇑(z ω)) : Measurable z := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  simpa using hz.measurable t

private lemma map_prod_char_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : ℝ} {Y : Ω → D 1 ℝ} (hY : Measurable Y)
    {z : Ω → C(I, ℝ)}
    (hz : IsLabelProcess P a (fun ω => ⇑(Y ω)) fun ω => ⇑(z ω))
    {L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure L]
    (hL : LevyMaps.IsLabelledLaw a (P.map Y) L)
    (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : BoundedContinuousFunction (D 1 ℝ) ℂ) :
    ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * Complex.exp (((∑ j, u j * p.2 (t j) : ℝ) : ℂ) * Complex.I)
          ∂(P.map (fun ω => (Y ω, z ω))) =
      ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * Complex.exp (((∑ j, u j * p.2 (t j) : ℝ) : ℂ) * Complex.I) ∂L := by
  let g : C(I, ℝ) → ℂ := fun ζ =>
    Complex.exp (((∑ j, u j * ζ (t j) : ℝ) : ℂ) * Complex.I)
  have hg_cont : Continuous g := by
    refine Complex.continuous_exp.comp ?_
    refine Continuous.mul ?_ continuous_const
    refine Complex.continuous_ofReal.comp ?_
    refine continuous_finsetSum Finset.univ fun j _ => ?_
    exact continuous_const.mul (continuous_eval_const (t j))
  have hz_meas : Measurable z := measurable_z_of_isLabelProcess hz
  have hmaps : Measurable (fun ω => (Y ω, z ω)) := hY.prodMk hz_meas
  have hleft1 : ∫ p : D 1 ℝ × C(I, ℝ), F p.1 * g p.2
      ∂(P.map (fun ω => (Y ω, z ω))) =
      ∫ ω, F (Y ω) * g (z ω) ∂P := by
    exact integral_map hmaps.aemeasurable
      ((F.continuous.comp continuous_fst).mul
        (hg_cont.comp continuous_snd)).measurable.aestronglyMeasurable
  have hcond0 := hz.condExp_eq q u t
  rw [comap_coe_D Y] at hcond0
  have hcond : P[fun ω => g (z ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω => Complex.exp (-(1 / 2) * (∑ j, ∑ l, u j * u l *
        labelCovariance a (fun t : I => Y ω t) (t j) (t l) : ℝ)) := by
    simpa [g] using hcond0
  have hFY_meas : Measurable[MeasurableSpace.comap Y inferInstance] (fun ω => F (Y ω)) :=
    F.continuous.measurable.comp (comap_measurable Y)
  have hFY_st : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
      (fun ω => F (Y ω)) := hFY_meas.stronglyMeasurable
  have hfg_int : Integrable (fun ω => F (Y ω) * g (z ω)) P := by
    refine integrable_of_norm_le
      ((F.continuous.measurable.comp hY).mul (hg_cont.measurable.comp hz_meas)).aestronglyMeasurable
      (M := ‖F‖) fun ω => ?_
    rw [norm_mul]
    calc
      ‖F (Y ω)‖ * ‖g (z ω)‖ ≤ ‖F‖ * 1 := by
        refine mul_le_mul (F.norm_coe_le_norm (Y ω)) ?_ (norm_nonneg _) (norm_nonneg _)
        simpa [g] using norm_exp_I_mul_real_le_one (∑ j, u j * z ω (t j))
      _ = ‖F‖ := mul_one _
  have hg_int : Integrable (fun ω => g (z ω)) P := by
    refine integrable_of_norm_le (hg_cont.measurable.comp hz_meas).aestronglyMeasurable
      (M := 1) fun ω => ?_
    simpa [g] using norm_exp_I_mul_real_le_one (∑ j, u j * z ω (t j))
  have hpull := condExp_bilin_of_aestronglyMeasurable_left
    (B := ContinuousLinearMap.mul ℝ ℂ) (μ := P)
    (m := MeasurableSpace.comap Y inferInstance)
    hFY_st.aestronglyMeasurable hfg_int hg_int
  have hP1 : ∫ ω, F (Y ω) * g (z ω) ∂P =
      ∫ ω, P[fun ω => F (Y ω) * g (z ω) | MeasurableSpace.comap Y inferInstance] ω ∂P := by
    exact (integral_condExp (μ := P) (m := MeasurableSpace.comap Y inferInstance)
      hY.comap_le).symm
  have hP2 : ∫ ω, P[fun ω => F (Y ω) * g (z ω) |
        MeasurableSpace.comap Y inferInstance] ω ∂P =
      ∫ ω, F (Y ω) * P[fun ω => g (z ω) | MeasurableSpace.comap Y inferInstance] ω ∂P := by
    apply integral_congr_ae
    filter_upwards [hpull] with ω hω
    simpa only [ContinuousLinearMap.mul_apply'] using hω
  have hP3 : ∫ ω, F (Y ω) * P[fun ω => g (z ω) |
        MeasurableSpace.comap Y inferInstance] ω ∂P =
      ∫ ω, F (Y ω) * Complex.exp (-(1 / 2) * (∑ j, ∑ l, u j * u l *
        labelCovariance a (fun t : I => Y ω t) (t j) (t l) : ℝ)) ∂P := by
    apply integral_congr_ae
    filter_upwards [hcond] with ω hω
    rw [hω]
  have hPside : ∫ p : D 1 ℝ × C(I, ℝ), F p.1 * g p.2
      ∂(P.map (fun ω => (Y ω, z ω))) =
      ∫ ω, F (Y ω) * Complex.exp (-(1 / 2) * (∑ j, ∑ l, u j * u l *
        labelCovariance a (fun t : I => Y ω t) (t j) (t l) : ℝ)) ∂P := by
    rw [hleft1, hP1, hP2, hP3]
  rcases hL with ⟨κ, hκmark, rfl, hκprops⟩
  have markovKernel_kappa : IsMarkovKernel κ := hκmark
  have hprod_meas : AEStronglyMeasurable
      (fun p : D 1 ℝ × C(I, ℝ) => F p.1 * g p.2) ((P.map Y) ⊗ₘ κ) :=
    ((F.continuous.comp continuous_fst).mul
      (hg_cont.comp continuous_snd)).measurable.aestronglyMeasurable
  have hprod_int : Integrable (fun p : D 1 ℝ × C(I, ℝ) => F p.1 * g p.2)
      ((P.map Y) ⊗ₘ κ) := by
    refine integrable_of_norm_le hprod_meas (M := ‖F‖) fun p => ?_
    rw [norm_mul]
    calc
      ‖F p.1‖ * ‖g p.2‖ ≤ ‖F‖ * 1 := by
        refine mul_le_mul (F.norm_coe_le_norm p.1) ?_ (norm_nonneg _) (norm_nonneg _)
        simpa [g] using norm_exp_I_mul_real_le_one (∑ j, u j * p.2 (t j))
      _ = ‖F‖ := mul_one _
  have hint_st : StronglyMeasurable (fun f : D 1 ℝ => ∫ z, g z ∂κ f) :=
    hg_cont.measurable.stronglyMeasurable.integral_kernel (κ := κ)
  have hqint_meas : AEStronglyMeasurable
      (fun f : D 1 ℝ => F f * ∫ z, g z ∂κ f) (P.map Y) :=
    (F.continuous.measurable.mul hint_st.measurable).aestronglyMeasurable
  have hLside : ∫ p : D 1 ℝ × C(I, ℝ), F p.1 * g p.2 ∂((P.map Y) ⊗ₘ κ) =
      ∫ ω, F (Y ω) * Complex.exp (-(1 / 2) * (∑ j, ∑ l, u j * u l *
        labelCovariance a (fun t : I => Y ω t) (t j) (t l) : ℝ)) ∂P := by
    calc
      ∫ p : D 1 ℝ × C(I, ℝ), F p.1 * g p.2 ∂((P.map Y) ⊗ₘ κ)
          = ∫ f, ∫ z, F f * g z ∂κ f ∂(P.map Y) := by
            rw [Measure.integral_compProd hprod_int]
      _ = ∫ f, F f * ∫ z, g z ∂κ f ∂(P.map Y) := by
            apply integral_congr_ae
            filter_upwards with f
            rw [integral_const_mul]
      _ = ∫ ω, F (Y ω) * ∫ z, g z ∂κ (Y ω) ∂P := by
            exact integral_map hY.aemeasurable hqint_meas
      _ = ∫ ω, F (Y ω) * Complex.exp (-(1 / 2) * (∑ j, ∑ l, u j * u l *
            labelCovariance a (fun t : I => Y ω t) (t j) (t l) : ℝ)) ∂P := by
            apply integral_congr_ae
            filter_upwards [ae_of_ae_map hY.aemeasurable
              (labelledLaw_char_ae hκprops q u t)] with ω hω
            rw [hω]
            simp [labelCovariance_coe]
  rw [hPside, hLside]

private noncomputable def labelProjEuclid (q : ℕ) (t : Fin q → I)
    (p : D 1 ℝ × C(I, ℝ)) : EuclideanSpace ℝ (Fin q) :=
  (EuclideanSpace.equiv (Fin q) ℝ).symm (fun a => p.2 (t a))

private lemma continuous_labelProjEuclid (q : ℕ) (t : Fin q → I) :
    Continuous (labelProjEuclid q t) := by
  refine (EuclideanSpace.equiv (Fin q) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun a => ?_
  exact (continuous_eval_const (t a)).comp continuous_snd

private lemma inner_labelProjEuclid (q : ℕ) (t : Fin q → I)
    (u : EuclideanSpace ℝ (Fin q)) (p : D 1 ℝ × C(I, ℝ)) :
    inner ℝ u (labelProjEuclid q t p) = ∑ a : Fin q, u a * p.2 (t a) := by
  rw [labelProjEuclid, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [mul_comm]

private lemma inner_labelProjEuclid_right (q : ℕ) (t : Fin q → I)
    (u : EuclideanSpace ℝ (Fin q)) (p : D 1 ℝ × C(I, ℝ)) :
    inner ℝ (labelProjEuclid q t p) u = ∑ a : Fin q, u a * p.2 (t a) := by
  rw [real_inner_comm, inner_labelProjEuclid]

private lemma weighted_finiteDim_law_eq
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    (hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : BoundedContinuousFunction (D 1 ℝ) ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L)
    (q : ℕ) (t : Fin q → I) (F : BoundedContinuousFunction (D 1 ℝ) ℝ) (hF : ∀ f, 0 ≤ F f) :
    (P.withDensity (fun p : D 1 ℝ × C(I, ℝ) => ENNReal.ofReal (F p.1))).map
        (labelProjEuclid q t) =
      (L.withDensity (fun p : D 1 ℝ × C(I, ℝ) => ENNReal.ofReal (F p.1))).map
        (labelProjEuclid q t) := by
  let M_P : Measure (D 1 ℝ × C(I, ℝ)) :=
    P.withDensity (fun p => ENNReal.ofReal (F p.1))
  let M_L : Measure (D 1 ℝ × C(I, ℝ)) :=
    L.withDensity (fun p => ENNReal.ofReal (F p.1))
  let μP : Measure (EuclideanSpace ℝ (Fin q)) := M_P.map (labelProjEuclid q t)
  let μL : Measure (EuclideanSpace ℝ (Fin q)) := M_L.map (labelProjEuclid q t)
  have hF_meas : Measurable (fun p : D 1 ℝ × C(I, ℝ) => ENNReal.ofReal (F p.1)) :=
    ENNReal.measurable_ofReal.comp ((F.continuous.comp continuous_fst).measurable)
  have hF_lt_top : ∀ᵐ p ∂P, ENNReal.ofReal (F p.1) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hF_lt_top_L : ∀ᵐ p ∂L, ENNReal.ofReal (F p.1) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hM_P_fin : IsFiniteMeasure M_P := by
    refine isFiniteMeasure_withDensity ?_
    have hle : ∫⁻ p, ENNReal.ofReal (F p.1) ∂P ≤ ENNReal.ofReal ‖F‖ := by
      calc
        ∫⁻ p, ENNReal.ofReal (F p.1) ∂P
            ≤ ∫⁻ p, ENNReal.ofReal ‖F‖ ∂P := by
              refine lintegral_mono fun p => ?_
              exact ENNReal.ofReal_le_ofReal
                (le_trans (le_abs_self _) (F.norm_coe_le_norm p.1))
        _ = ENNReal.ofReal ‖F‖ * P Set.univ := by rw [lintegral_const]
        _ = ENNReal.ofReal ‖F‖ := by simp
    exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
  have hM_L_fin : IsFiniteMeasure M_L := by
    refine isFiniteMeasure_withDensity ?_
    have hle : ∫⁻ p, ENNReal.ofReal (F p.1) ∂L ≤ ENNReal.ofReal ‖F‖ := by
      calc
        ∫⁻ p, ENNReal.ofReal (F p.1) ∂L
            ≤ ∫⁻ p, ENNReal.ofReal ‖F‖ ∂L := by
              refine lintegral_mono fun p => ?_
              exact ENNReal.ofReal_le_ofReal
                (le_trans (le_abs_self _) (F.norm_coe_le_norm p.1))
        _ = ENNReal.ofReal ‖F‖ * L Set.univ := by rw [lintegral_const]
        _ = ENNReal.ofReal ‖F‖ := by simp
    exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
  have hcharP : ∀ u : EuclideanSpace ℝ (Fin q), charFun μP u =
      ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P := by
    intro u
    rw [charFun_apply]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin q) =>
        Complex.exp (inner ℝ x u * Complex.I)) := by
      refine Complex.continuous_exp.comp ?_
      refine Continuous.mul ?_ continuous_const
      exact Complex.continuous_ofReal.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const))
    dsimp [μP]
    rw [integral_map (continuous_labelProjEuclid q t).measurable.aemeasurable hcont.aestronglyMeasurable]
    dsimp [M_P]
    rw [integral_withDensity_eq_integral_toReal_smul hF_meas hF_lt_top]
    apply integral_congr_ae
    filter_upwards with p
    rw [ENNReal.toReal_ofReal (hF p.1), inner_labelProjEuclid_right,
      RCLike.real_smul_eq_coe_mul]
    rfl
  have hcharL : ∀ u : EuclideanSpace ℝ (Fin q), charFun μL u =
      ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L := by
    intro u
    rw [charFun_apply]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin q) =>
        Complex.exp (inner ℝ x u * Complex.I)) := by
      refine Complex.continuous_exp.comp ?_
      refine Continuous.mul ?_ continuous_const
      exact Complex.continuous_ofReal.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const))
    dsimp [μL]
    rw [integral_map (continuous_labelProjEuclid q t).measurable.aemeasurable hcont.aestronglyMeasurable]
    dsimp [M_L]
    rw [integral_withDensity_eq_integral_toReal_smul hF_meas hF_lt_top_L]
    apply integral_congr_ae
    filter_upwards with p
    rw [ENNReal.toReal_ofReal (hF p.1), inner_labelProjEuclid_right,
      RCLike.real_smul_eq_coe_mul]
    rfl
  refine Measure.ext_of_charFun ?_
  funext u
  rw [hcharP u, hcharL u]
  let Fℂ : BoundedContinuousFunction (D 1 ℝ) ℂ :=
    BoundedContinuousFunction.comp (fun r : ℝ => (r : ℂ))
      (RCLike.lipschitzWith_ofReal (K := ℂ)) F
  have hEq := hchar q (fun a => u a) t Fℂ
  simpa [Fℂ] using hEq

private lemma weighted_indicator_integral_eq
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    (hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : BoundedContinuousFunction (D 1 ℝ) ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L)
    (q : ℕ) (t : Fin q → I) (F : BoundedContinuousFunction (D 1 ℝ) ℝ) (hF : ∀ f, 0 ≤ F f)
    (B : Set (EuclideanSpace ℝ (Fin q))) (hB : MeasurableSet B) :
    ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * B.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) ∂P =
      ∫ p : D 1 ℝ × C(I, ℝ),
        F p.1 * B.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) ∂L := by
  let z := labelProjEuclid q t
  let M_P : Measure (D 1 ℝ × C(I, ℝ)) :=
    P.withDensity (fun p : D 1 ℝ × C(I, ℝ) => ENNReal.ofReal (F p.1))
  let M_L : Measure (D 1 ℝ × C(I, ℝ)) :=
    L.withDensity (fun p : D 1 ℝ × C(I, ℝ) => ENNReal.ofReal (F p.1))
  let μP : Measure (EuclideanSpace ℝ (Fin q)) := M_P.map z
  let μL : Measure (EuclideanSpace ℝ (Fin q)) := M_L.map z
  have hμ : μP = μL := weighted_finiteDim_law_eq hchar q t F hF
  have hF_meas : Measurable (fun p : D 1 ℝ × C(I, ℝ) => ENNReal.ofReal (F p.1)) :=
    ENNReal.measurable_ofReal.comp ((F.continuous.comp continuous_fst).measurable)
  have hF_lt_top_P : ∀ᵐ p ∂P, ENNReal.ofReal (F p.1) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hF_lt_top_L : ∀ᵐ p ∂L, ENNReal.ofReal (F p.1) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hind_meas : Measurable (fun x : EuclideanSpace ℝ (Fin q) =>
      B.indicator (fun _ => (1 : ℝ)) x) :=
    measurable_const.indicator hB
  have hP_calc : ∫ p : D 1 ℝ × C(I, ℝ),
      F p.1 * B.indicator (fun _ => (1 : ℝ)) (z p) ∂P = μP.real B := by
    calc
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * B.indicator (fun _ => (1 : ℝ)) (z p) ∂P
          = ∫ p : D 1 ℝ × C(I, ℝ),
              B.indicator (fun _ => (1 : ℝ)) (z p) ∂M_P := by
            dsimp [M_P]
            rw [integral_withDensity_eq_integral_toReal_smul hF_meas hF_lt_top_P]
            apply integral_congr_ae
            filter_upwards with p
            rw [ENNReal.toReal_ofReal (hF p.1), smul_eq_mul]
      _ = ∫ x : EuclideanSpace ℝ (Fin q),
              B.indicator (fun _ => (1 : ℝ)) x ∂μP := by
            dsimp [μP]
            exact (integral_map (continuous_labelProjEuclid q t).measurable.aemeasurable
              hind_meas.aestronglyMeasurable).symm
      _ = μP.real B := integral_indicator_one hB
  have hL_calc : ∫ p : D 1 ℝ × C(I, ℝ),
      F p.1 * B.indicator (fun _ => (1 : ℝ)) (z p) ∂L = μL.real B := by
    calc
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * B.indicator (fun _ => (1 : ℝ)) (z p) ∂L
          = ∫ p : D 1 ℝ × C(I, ℝ),
              B.indicator (fun _ => (1 : ℝ)) (z p) ∂M_L := by
            dsimp [M_L]
            rw [integral_withDensity_eq_integral_toReal_smul hF_meas hF_lt_top_L]
            apply integral_congr_ae
            filter_upwards with p
            rw [ENNReal.toReal_ofReal (hF p.1), smul_eq_mul]
      _ = ∫ x : EuclideanSpace ℝ (Fin q),
              B.indicator (fun _ => (1 : ℝ)) x ∂μL := by
            dsimp [μL]
            exact (integral_map (continuous_labelProjEuclid q t).measurable.aemeasurable
              hind_meas.aestronglyMeasurable).symm
      _ = μL.real B := integral_indicator_one hB
  rw [hP_calc, hL_calc]
  rw [hμ]

private noncomputable def labelProjPi (q : ℕ) (t : Fin q → I)
    (p : D 1 ℝ × C(I, ℝ)) : Fin q → ℝ :=
  fun a => p.2 (t a)

private lemma measurable_labelProjPi (q : ℕ) (t : Fin q → I) :
    Measurable (labelProjPi q t) := by
  rw [measurable_pi_iff]
  intro a
  exact ((continuous_eval_const (t a)).comp continuous_snd).measurable

private lemma euclid_labelProjEuclid (q : ℕ) (t : Fin q → I) (p : D 1 ℝ × C(I, ℝ)) :
    EuclideanSpace.equiv (Fin q) ℝ (labelProjEuclid q t p) = labelProjPi q t p := by
  rw [labelProjEuclid, (EuclideanSpace.equiv (Fin q) ℝ).apply_symm_apply]
  rfl

private lemma finiteDim_cylinder_eq
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    (hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : BoundedContinuousFunction (D 1 ℝ) ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L)
    (q : ℕ) (t : Fin q → I) (A : Set (D 1 ℝ)) (hA : MeasurableSet A)
    (B : Set (Fin q → ℝ)) (hB : MeasurableSet B) :
    P {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ labelProjPi q t p ∈ B} =
    L {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ labelProjPi q t p ∈ B} := by
  let B_E : Set (EuclideanSpace ℝ (Fin q)) := (EuclideanSpace.equiv (Fin q) ℝ) ⁻¹' B
  have hB_E : MeasurableSet B_E :=
    (EuclideanSpace.equiv (Fin q) ℝ).continuous.measurable hB
  have hmem_f : ∀ p : D 1 ℝ × C(I, ℝ),
      labelProjEuclid q t p ∈ B_E ↔ labelProjPi q t p ∈ B := by
    intro p
    rw [show labelProjEuclid q t p ∈ B_E ↔
        EuclideanSpace.equiv (Fin q) ℝ (labelProjEuclid q t p) ∈ B from Iff.rfl,
      euclid_labelProjEuclid]
  let S : Set (D 1 ℝ × C(I, ℝ)) := {p | labelProjPi q t p ∈ B}
  have hS : MeasurableSet S := (measurable_labelProjPi q t) hB
  let ρP : Measure (D 1 ℝ) := (P.restrict S).map Prod.fst
  let ρL : Measure (D 1 ℝ) := (L.restrict S).map Prod.fst
  have hInt_bcf : ∀ (G : BoundedContinuousFunction (D 1 ℝ) ℝ),
      Integrable (fun f => G f) ρP ∧ Integrable (fun f => G f) ρL := by
    intro G
    constructor
    · exact Integrable.of_bound G.continuous.aestronglyMeasurable ‖G‖
        (Filter.Eventually.of_forall fun f => G.norm_coe_le_norm f)
    · exact Integrable.of_bound G.continuous.aestronglyMeasurable ‖G‖
        (Filter.Eventually.of_forall fun f => G.norm_coe_le_norm f)
  have hsingle : ∀ (G : BoundedContinuousFunction (D 1 ℝ) ℝ), (∀ f, 0 ≤ G f) →
      ∫ f, G f ∂ρP = ∫ f, G f ∂ρL := by
    intro G hG
    have hw := weighted_indicator_integral_eq hchar q t G hG B_E hB_E
    have hind_eq : ∀ p : D 1 ℝ × C(I, ℝ),
        S.indicator (fun p => G p.1) p =
          G p.1 * B_E.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) := by
      intro p
      by_cases hpB : labelProjPi q t p ∈ B
      · have hpS : p ∈ S := hpB
        have hpE : labelProjEuclid q t p ∈ B_E := (hmem_f p).mpr hpB
        rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hpE]
        simp
      · have hpS : p ∉ S := hpB
        have hpE : labelProjEuclid q t p ∉ B_E := mt (hmem_f p).mp hpB
        rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hpE]
        simp
    have hcalcP : ∫ f, G f ∂ρP =
        ∫ p : D 1 ℝ × C(I, ℝ),
          G p.1 * B_E.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) ∂P := by
      calc
        ∫ f, G f ∂ρP = ∫ p : D 1 ℝ × C(I, ℝ), G p.1 ∂(P.restrict S) := by
              dsimp [ρP]
              exact integral_map measurable_fst.aemeasurable
                G.continuous.aestronglyMeasurable
        _ = ∫ p in S, G p.1 ∂P := rfl
        _ = ∫ p : D 1 ℝ × C(I, ℝ), S.indicator (fun p => G p.1) p ∂P :=
              (integral_indicator hS).symm
        _ = ∫ p : D 1 ℝ × C(I, ℝ),
              G p.1 * B_E.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) ∂P := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall hind_eq
    have hcalcL : ∫ f, G f ∂ρL =
        ∫ p : D 1 ℝ × C(I, ℝ),
          G p.1 * B_E.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) ∂L := by
      calc
        ∫ f, G f ∂ρL = ∫ p : D 1 ℝ × C(I, ℝ), G p.1 ∂(L.restrict S) := by
              dsimp [ρL]
              exact integral_map measurable_fst.aemeasurable
                G.continuous.aestronglyMeasurable
        _ = ∫ p in S, G p.1 ∂L := rfl
        _ = ∫ p : D 1 ℝ × C(I, ℝ), S.indicator (fun p => G p.1) p ∂L :=
              (integral_indicator hS).symm
        _ = ∫ p : D 1 ℝ × C(I, ℝ),
              G p.1 * B_E.indicator (fun _ => (1 : ℝ)) (labelProjEuclid q t p) ∂L := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall hind_eq
    rw [hcalcP, hcalcL]
    exact hw
  have hF_eq : ∀ F : BoundedContinuousFunction (D 1 ℝ) ℝ, ∫ f, F f ∂ρP = ∫ f, F f ∂ρL := by
    intro F
    have hpos_lip : LipschitzWith 1 (fun r : ℝ => max r 0) :=
      LipschitzWith.id.max_const 0
    have hneg_lip : LipschitzWith 1 (fun r : ℝ => max (-r) 0) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, Real.dist_eq]
      simp only [NNReal.coe_one, one_mul]
      have h := abs_max_sub_max_le_max (-x) 0 (-y) 0
      have hsub : (-x - (-y)) = y - x := by ring
      rw [hsub] at h
      calc
        |max (-x) 0 - max (-y) 0| ≤ max |y - x| |0 - 0| := h
        _ = |x - y| := by
          rw [show (0 - 0 : ℝ) = 0 by norm_num, abs_zero,
            max_eq_left (abs_nonneg (y - x)), abs_sub_comm]
    let Fp : BoundedContinuousFunction (D 1 ℝ) ℝ :=
      BoundedContinuousFunction.comp (fun r : ℝ => max r 0) hpos_lip F
    let Fm : BoundedContinuousFunction (D 1 ℝ) ℝ :=
      BoundedContinuousFunction.comp (fun r : ℝ => max (-r) 0) hneg_lip F
    have hFp_nonneg : ∀ f, 0 ≤ Fp f := fun f => le_max_right _ _
    have hFm_nonneg : ∀ f, 0 ≤ Fm f := fun f => le_max_right _ _
    have hdecomp : ∀ f, F f = Fp f - Fm f := by
      intro f
      dsimp [Fp, Fm]
      rcases le_total (F f) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
        ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        ring
    calc
      ∫ f, F f ∂ρP = ∫ f, (Fp f - Fm f) ∂ρP := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hdecomp
      _ = ∫ f, Fp f ∂ρP - ∫ f, Fm f ∂ρP :=
            integral_sub (hInt_bcf Fp).1 (hInt_bcf Fm).1
      _ = ∫ f, Fp f ∂ρL - ∫ f, Fm f ∂ρL := by
            rw [hsingle Fp hFp_nonneg, hsingle Fm hFm_nonneg]
      _ = ∫ f, (Fp f - Fm f) ∂ρL :=
            (integral_sub (hInt_bcf Fp).2 (hInt_bcf Fm).2).symm
      _ = ∫ f, F f ∂ρL := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun f => (hdecomp f).symm
  have hρ : ρP = ρL := MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure hF_eq
  have hpre : {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ labelProjPi q t p ∈ B} =
      Prod.fst ⁻¹' A ∩ S := by
    ext p
    simp [S]
  rw [hpre]
  have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set (D 1 ℝ × C(I, ℝ))) := measurable_fst hA
  have hcalcP : ρP A = P (Prod.fst ⁻¹' A ∩ S) := by
    dsimp [ρP]
    rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply hA']
  have hcalcL : ρL A = L (Prod.fst ⁻¹' A ∩ S) := by
    dsimp [ρL]
    rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply hA']
  exact hcalcP.symm.trans ((congrArg (fun μ : Measure (D 1 ℝ) => μ A) hρ).trans hcalcL)

private lemma measurable_eval_finset (J : Finset I) :
    Measurable (fun z : C(I, ℝ) => J.restrict (fun t : I => z t)) := by
  rw [measurable_pi_iff]
  intro i
  simpa [Finset.restrict_def] using ContinuousMap.measurable_eval (i : I)

private lemma generateFrom_restrict_eq :
    (inferInstance : MeasurableSpace C(I, ℝ)) =
      MeasurableSpace.generateFrom { V : Set C(I, ℝ) |
        ∃ (J : Finset I) (U : Set (J → ℝ)), MeasurableSet U ∧
          V = {z : C(I, ℝ) | J.restrict (fun t : I => z t) ∈ U} } := by
  apply le_antisymm
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    apply iSup_le
    intro t
    rw [MeasurableSpace.comap_eq_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨S, hS, rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨{t}, {x : ({t} : Finset I) → ℝ | x ⟨t, Finset.mem_singleton_self t⟩ ∈ S}, ?_, ?_⟩
    · exact (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset I))) hS
    · ext z
      simp [Finset.restrict_def]
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨J, U, hU, rfl⟩
    exact (measurable_eval_finset J) hU

private lemma isPiSystem_restrict_cyl :
    IsPiSystem { V : Set C(I, ℝ) |
      ∃ (J : Finset I) (U : Set (J → ℝ)), MeasurableSet U ∧
        V = {z : C(I, ℝ) | J.restrict (fun t : I => z t) ∈ U} } := by
  rintro V1 ⟨J1, U1, hU1, rfl⟩ V2 ⟨J2, U2, hU2, rfl⟩ _
  let J := J1 ∪ J2
  let f1 : (J → ℝ) → (J1 → ℝ) := fun x j => x ⟨j, Finset.mem_union_left J2 j.2⟩
  let f2 : (J → ℝ) → (J2 → ℝ) := fun x j => x ⟨j, Finset.mem_union_right J1 j.2⟩
  have hf1 : Measurable f1 := by
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply _
  have hf2 : Measurable f2 := by
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply _
  let U : Set (J → ℝ) := f1 ⁻¹' U1 ∩ f2 ⁻¹' U2
  have hU : MeasurableSet U := (hf1 hU1).inter (hf2 hU2)
  have hf1_eq : ∀ z : C(I, ℝ), f1 (J.restrict (fun t : I => z t)) =
      J1.restrict (fun t : I => z t) := by
    intro z
    funext j
    simp [f1, J, Finset.restrict_def]
  have hf2_eq : ∀ z : C(I, ℝ), f2 (J.restrict (fun t : I => z t)) =
      J2.restrict (fun t : I => z t) := by
    intro z
    funext j
    simp [f2, J, Finset.restrict_def]
  refine ⟨J, U, hU, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, U]
  rw [hf1_eq z, hf2_eq z]

private lemma finset_cylinder_eq
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    (hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : BoundedContinuousFunction (D 1 ℝ) ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L)
    (J : Finset I) (A : Set (D 1 ℝ)) (hA : MeasurableSet A)
    (U : Set (J → ℝ)) (hU : MeasurableSet U) :
    P {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ J.restrict (fun t : I => p.2 t) ∈ U} =
    L {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ J.restrict (fun t : I => p.2 t) ∈ U} := by
  let q := Fintype.card J
  let e : J ≃ Fin q := Fintype.equivFin J
  let t : Fin q → I := fun a => (e.symm a : I)
  let perm : (Fin q → ℝ) → (J → ℝ) := fun x j => x (e j)
  have hperm : Measurable perm := by
    rw [measurable_pi_iff]
    intro j
    exact measurable_pi_apply (e j)
  let U' : Set (Fin q → ℝ) := perm ⁻¹' U
  have hU' : MeasurableSet U' := hperm hU
  have hmem : ∀ p : D 1 ℝ × C(I, ℝ),
      (fun a => p.2 (t a)) ∈ U' ↔ J.restrict (fun t : I => p.2 t) ∈ U := by
    intro p
    change perm (fun a => p.2 (t a)) ∈ U ↔ J.restrict (fun t : I => p.2 t) ∈ U
    have hfun : perm (fun a => p.2 (t a)) = J.restrict (fun t : I => p.2 t) := by
      funext j
      simp [perm, t]
    rw [hfun]
  have hcyl := finiteDim_cylinder_eq hchar q t A hA U' hU'
  have hset : {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ labelProjPi q t p ∈ U'} =
      {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ J.restrict (fun t : I => p.2 t) ∈ U} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    rw [show labelProjPi q t p = fun a => p.2 (t a) from rfl, hmem p]
  simpa [hset] using hcyl

private lemma fixed_path_measure_eq
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    (hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : BoundedContinuousFunction (D 1 ℝ) ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L)
    (A : Set (D 1 ℝ)) (hA : MeasurableSet A) :
    (P.restrict (Prod.fst ⁻¹' A)).map Prod.snd =
      (L.restrict (Prod.fst ⁻¹' A)).map Prod.snd := by
  let ηP : Measure C(I, ℝ) := (P.restrict (Prod.fst ⁻¹' A)).map Prod.snd
  let ηL : Measure C(I, ℝ) := (L.restrict (Prod.fst ⁻¹' A)).map Prod.snd
  let C : Set (Set C(I, ℝ)) := { V | ∃ (J : Finset I) (U : Set (J → ℝ)), MeasurableSet U ∧
      V = {z : C(I, ℝ) | J.restrict (fun t : I => z t) ∈ U} }
  have hmarginal : P (Prod.fst ⁻¹' A) = L (Prod.fst ⁻¹' A) := by
    have h0 := finiteDim_cylinder_eq hchar 0 (fun a : Fin 0 => a.elim0) A hA Set.univ
      MeasurableSet.univ
    have hset : {p : D 1 ℝ × C(I, ℝ) |
        p.1 ∈ A ∧ labelProjPi 0 (fun a : Fin 0 => a.elim0) p ∈ Set.univ} =
        Prod.fst ⁻¹' A := by
      ext p
      simp
    rw [hset] at h0
    exact h0
  refine ext_of_generate_finite C generateFrom_restrict_eq isPiSystem_restrict_cyl ?_ ?_
  · rintro V ⟨J, U, hU, rfl⟩
    have hP_calc : ηP {z : C(I, ℝ) | J.restrict (fun t : I => z t) ∈ U} =
        P {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ J.restrict (fun t : I => p.2 t) ∈ U} := by
      dsimp [ηP]
      change (Measure.map Prod.snd (P.restrict (Prod.fst ⁻¹' A)))
        ((fun z : C(I, ℝ) => J.restrict (fun t : I => z t)) ⁻¹' U) = _
      rw [Measure.map_apply measurable_snd ((measurable_eval_finset J) hU),
        Measure.restrict_apply (measurable_snd ((measurable_eval_finset J) hU))]
      congr 1
      ext p
      simp [Finset.restrict_def]
      exact and_comm
    have hL_calc : ηL {z : C(I, ℝ) | J.restrict (fun t : I => z t) ∈ U} =
        L {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ A ∧ J.restrict (fun t : I => p.2 t) ∈ U} := by
      dsimp [ηL]
      change (Measure.map Prod.snd (L.restrict (Prod.fst ⁻¹' A)))
        ((fun z : C(I, ℝ) => J.restrict (fun t : I => z t)) ⁻¹' U) = _
      rw [Measure.map_apply measurable_snd ((measurable_eval_finset J) hU),
        Measure.restrict_apply (measurable_snd ((measurable_eval_finset J) hU))]
      congr 1
      ext p
      simp [Finset.restrict_def]
      exact and_comm
    rw [hP_calc, hL_calc]
    exact finset_cylinder_eq hchar J A hA U hU
  · rw [Measure.map_apply measurable_snd MeasurableSet.univ,
      Measure.map_apply measurable_snd MeasurableSet.univ]
    rw [Measure.restrict_apply (measurable_snd MeasurableSet.univ),
      Measure.restrict_apply (measurable_snd MeasurableSet.univ)]
    simp [hmarginal]

private lemma prod_rectangle_eq
    {P L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure P] [IsProbabilityMeasure L]
    (hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : BoundedContinuousFunction (D 1 ℝ) ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ a : Fin q, u a * p.2 (t a) : ℝ) : ℂ) * Complex.I) ∂L)
    (A : Set (D 1 ℝ)) (hA : MeasurableSet A)
    (V : Set C(I, ℝ)) (hV : MeasurableSet V) :
    P (A ×ˢ V) = L (A ×ˢ V) := by
  have hη := fixed_path_measure_eq hchar A hA
  have hcalcP : ((P.restrict (Prod.fst ⁻¹' A)).map Prod.snd) V = P (A ×ˢ V) := by
    rw [Measure.map_apply measurable_snd hV, Measure.restrict_apply (measurable_snd hV)]
    congr 1
    ext p
    simp [Set.mem_prod]
    exact and_comm
  have hcalcL : ((L.restrict (Prod.fst ⁻¹' A)).map Prod.snd) V = L (A ×ˢ V) := by
    rw [Measure.map_apply measurable_snd hV, Measure.restrict_apply (measurable_snd hV)]
    congr 1
    ext p
    simp [Set.mem_prod]
    exact and_comm
  rw [← hcalcP, ← hcalcL]
  exact congrArg (fun μ : Measure C(I, ℝ) => μ V) hη

/-- The labels of a random path, defined by conditional characteristic functions, have with the path the joint
law of the library. -/
theorem map_eq_of_isLabelProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : ℝ} {Y : Ω → D 1 ℝ} (hY : Measurable Y) {z : Ω → C(I, ℝ)}
    (hz : IsLabelProcess P a (fun ω => ⇑(Y ω)) fun ω => ⇑(z ω)) {L : Measure (D 1 ℝ × C(I, ℝ))}
    [IsProbabilityMeasure L] (hL : LevyMaps.IsLabelledLaw a (P.map Y) L) :
    P.map (fun ω => (Y ω, z ω)) = L := by
  have hchar : ∀ (q : ℕ) (u : Fin q → ℝ) (t : Fin q → I) (F : BoundedContinuousFunction (D 1 ℝ) ℂ),
      ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ j, u j * p.2 (t j) : ℝ) : ℂ) * Complex.I)
            ∂(P.map (fun ω => (Y ω, z ω))) =
        ∫ p : D 1 ℝ × C(I, ℝ),
          F p.1 * Complex.exp (((∑ j, u j * p.2 (t j) : ℝ) : ℂ) * Complex.I) ∂L :=
    fun q u t F => map_prod_char_eq hY hz hL q u t F
  refine Measure.ext_prod ?_
  intro A B hA hB
  exact prod_rectangle_eq hchar A hA B hB

/-- Under the joint law of the library, the second coordinate is the process of the labels of the first. -/
theorem isLabelProcess_of_isLabelledLaw {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure L] (hL : LevyMaps.IsLabelledLaw a Q L) :
    IsLabelProcess L a (fun p => ⇑p.1) fun p => ⇑p.2 := by
  rcases hL with ⟨κ, hκmark, rfl, hκprops⟩
  have markovKernel_kappa : IsMarkovKernel κ := hκmark
  have hμκ : condDistrib (fun p : D 1 ℝ × C(I, ℝ) => p.2)
      (fun p : D 1 ℝ × C(I, ℝ) => p.1) (Q ⊗ₘ κ) =ᵐ[Q] κ :=
    condDistrib_fst_snd_compProd κ
  refine ⟨?_, ?_, ?_⟩
  · intro t
    simpa only [Function.comp_def] using
      (ContinuousMap.measurable_eval (t : I)).comp measurable_snd
  · intro p
    exact p.2.continuous
  · intro q u t
    let g : C(I, ℝ) → ℂ := fun z =>
      Complex.exp (((∑ j, u j * z (t j) : ℝ) : ℂ) * Complex.I)
    have hg_cont : Continuous g := by
      refine Complex.continuous_exp.comp ?_
      refine Continuous.mul ?_ continuous_const
      refine Complex.continuous_ofReal.comp ?_
      refine continuous_finsetSum Finset.univ fun j _ => ?_
      exact continuous_const.mul (continuous_eval_const (t j))
    have hg_strong : StronglyMeasurable g := hg_cont.measurable.stronglyMeasurable
    have hg_int : Integrable (fun p : D 1 ℝ × C(I, ℝ) => g p.2) (Q ⊗ₘ κ) := by
      refine integrable_of_norm_le (hg_cont.measurable.comp measurable_snd).aestronglyMeasurable
        (M := 1) fun p => ?_
      simpa [g] using norm_exp_I_mul_real_le_one (∑ j, u j * p.2 (t j))
    have hce := condExp_ae_eq_integral_condDistrib (μ := Q ⊗ₘ κ)
      (X := fun p : D 1 ℝ × C(I, ℝ) => p.1)
      (Y := fun p : D 1 ℝ × C(I, ℝ) => p.2)
      measurable_fst measurable_snd.aemeasurable hg_strong hg_int
    rw [← comap_coe_D (Y := fun p : D 1 ℝ × C(I, ℝ) => p.1)] at hce
    have hQ : ∀ᵐ f ∂Q,
        ∫ z, g z ∂condDistrib (fun p : D 1 ℝ × C(I, ℝ) => p.2)
            (fun p : D 1 ℝ × C(I, ℝ) => p.1) (Q ⊗ₘ κ) f =
          Complex.exp ((-(1 / 2) * (∑ j, ∑ l, u j * u l *
            LevyMaps.labelCovariance a f (t j) (t l)) : ℝ) : ℂ) := by
      filter_upwards [hμκ, labelledLaw_char_ae hκprops q u t] with f hm hc
      rw [hm, hc]
    have hmapfst : (Q ⊗ₘ κ).map Prod.fst = Q := by
      simpa [Measure.fst] using (Measure.fst_compProd Q κ)
    have hQ' : ∀ᵐ f ∂(Q ⊗ₘ κ).map Prod.fst,
        ∫ z, g z ∂condDistrib (fun p : D 1 ℝ × C(I, ℝ) => p.2)
            (fun p : D 1 ℝ × C(I, ℝ) => p.1) (Q ⊗ₘ κ) f =
          Complex.exp ((-(1 / 2) * (∑ j, ∑ l, u j * u l *
            LevyMaps.labelCovariance a f (t j) (t l)) : ℝ) : ℂ) := by
      rw [hmapfst]
      exact hQ
    have hLpre := ae_of_ae_map (μ := Q ⊗ₘ κ) (f := Prod.fst)
      measurable_fst.aemeasurable hQ'
    have hL : (fun p : D 1 ℝ × C(I, ℝ) =>
          ∫ z, g z ∂condDistrib (fun p : D 1 ℝ × C(I, ℝ) => p.2)
            (fun p : D 1 ℝ × C(I, ℝ) => p.1) (Q ⊗ₘ κ) p.1) =ᵐ[Q ⊗ₘ κ]
        fun p => Complex.exp (-(1 / 2) * (∑ j, ∑ l, u j * u l *
          labelCovariance a (fun t : I => p.1 t) (t j) (t l) : ℝ)) := by
      filter_upwards [hLpre] with p hp
      simpa [labelCovariance_coe] using hp
    exact hce.trans hL

end LevyMaps.Challenge62
