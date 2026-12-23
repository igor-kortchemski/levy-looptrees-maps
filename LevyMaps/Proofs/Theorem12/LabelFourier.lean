module

public import LevyMaps.Proofs.Theorem12.LabelEstimates
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Characteristic functions of the labels of random words at uniform times
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval BoundedContinuousFunction

variable {N : ℕ → ℕ} {r : ℕ → ℝ} {ν : ∀ j, Measure (Fin (N j) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)]

private lemma integral_labelledWordLaw_eq_integral_arrangedLaw
    {n : ℕ} (ν : Measure (Fin n → ℕ)) [IsProbabilityMeasure ν]
    (m : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) {q : ℕ}
    (F : ((((Fin n → ℕ) × Equiv.Perm (Fin n)) × (ℕ → ℤ)) × (Fin q → I)) → ℂ)
    (hF_meas : Measurable F) {M : ℝ} (hF_bound : ∀ w, ‖F w‖ ≤ M) :
    (∫ w, F w ∂((labelledWordLaw ν m).prod (labelLimitTimeLaw q)))
      = ∫ p : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (Fin q → I),
          ∫ z : ℕ → ℤ, F ((p.1, z), p.2) ∂(labelLaw (rotatedWord m p.1))
          ∂((arrangedLaw ν).prod (labelLimitTimeLaw q)) := by
  classical
  let α := (Fin n → ℕ) × Equiv.Perm (Fin n)
  let β := ℕ → ℤ
  let γ := Fin q → I
  let μ : Measure α := arrangedLaw ν
  let κ : Kernel α β := labelKernel m
  let τ : Measure γ := labelLimitTimeLaw q
  have hτ : IsProbabilityMeasure τ := by
    dsimp [τ, labelLimitTimeLaw]
    infer_instance
  have hκmk : IsMarkovKernel κ := by
    dsimp [κ]
    infer_instance
  have hμκ : IsProbabilityMeasure (μ ⊗ₘ κ) := by
    dsimp [μ, κ]
    simpa [labelledWordLaw] using (inferInstance : IsProbabilityMeasure (labelledWordLaw ν m))
  have hF_int : Integrable F ((μ ⊗ₘ κ).prod τ) :=
    Integrable.of_bound hF_meas.stronglyMeasurable.aestronglyMeasurable M (Eventually.of_forall hF_bound)
  have h1 : ∫ w : (α × β) × γ, F w ∂((μ ⊗ₘ κ).prod τ)
      = ∫ ab : α × β, (∫ V : γ, F (ab, V) ∂τ) ∂(μ ⊗ₘ κ) :=
    integral_prod F hF_int
  let G : α × β → ℂ := fun ab => ∫ V : γ, F (ab, V) ∂τ
  have hG_int : Integrable G (μ ⊗ₘ κ) := hF_int.integral_prod_left
  have h2 : ∫ ab : α × β, G ab ∂(μ ⊗ₘ κ)
      = ∫ a : α, ∫ z : β, G (a, z) ∂(κ a) ∂μ :=
    Measure.integral_compProd (μ := μ) (κ := κ) (f := G) hG_int
  have hswap : ∀ a : α,
      ∫ z : β, G (a, z) ∂(κ a)
        = ∫ V : γ, ∫ z : β, F ((a, z), V) ∂(κ a) ∂τ := by
    intro a
    have hκa : IsProbabilityMeasure (κ a) := hκmk.isProbabilityMeasure a
    let fa : β × γ → ℂ := fun zV => F ((a, zV.1), zV.2)
    have hfa_meas : Measurable fa :=
      hF_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hfa_int : Integrable fa ((κ a).prod τ) :=
      Integrable.of_bound hfa_meas.stronglyMeasurable.aestronglyMeasurable M
        (Eventually.of_forall fun zV => hF_bound ((a, zV.1), zV.2))
    calc
      ∫ z : β, G (a, z) ∂(κ a)
          = ∫ z : β, (∫ V : γ, fa (z, V) ∂τ) ∂(κ a) := rfl
      _ = ∫ zV : β × γ, fa zV ∂((κ a).prod τ) :=
          (integral_prod fa hfa_int).symm
      _ = ∫ V : γ, ∫ z : β, fa (z, V) ∂(κ a) ∂τ :=
          integral_prod_symm fa hfa_int
  have h3 : ∫ a : α, ∫ z : β, G (a, z) ∂(κ a) ∂μ
      = ∫ a : α, ∫ V : γ, ∫ z : β, F ((a, z), V) ∂(κ a) ∂τ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    exact hswap a
  let hfun : α × γ → ℂ := fun p => ∫ z : β, F ((p.1, z), p.2) ∂(κ p.1)
  have hhmeas : StronglyMeasurable hfun := by
    let κ' : Kernel (α × γ) β := κ.comap Prod.fst measurable_fst
    let f' : (α × γ) → β → ℂ := fun p z => F ((p.1, z), p.2)
    have hf'_ss : StronglyMeasurable (Function.uncurry f') := by
      have hmeas : Measurable (Function.uncurry f') :=
        hF_meas.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
      exact hmeas.stronglyMeasurable
    have hX : StronglyMeasurable (fun p : α × γ => ∫ z : β, f' p z ∂κ' p) :=
      StronglyMeasurable.integral_kernel_prod_right (κ := κ') hf'_ss
    have hEqfun : (fun p : α × γ => ∫ z : β, f' p z ∂κ' p) = hfun := by
      funext p
      simp [f', hfun, κ', Kernel.comap_apply]
    rwa [hEqfun] at hX
  have hh_int : Integrable hfun (μ.prod τ) := by
    refine Integrable.of_bound hhmeas.aestronglyMeasurable M (Eventually.of_forall fun p => ?_)
    have hκp : IsProbabilityMeasure (κ p.1) := hκmk.isProbabilityMeasure p.1
    have hle : ‖∫ z : β, F ((p.1, z), p.2) ∂(κ p.1)‖ ≤ M := by
      have h := norm_integral_le_of_norm_le_const (μ := κ p.1)
        (f := fun z : β => F ((p.1, z), p.2)) (C := M)
        (Eventually.of_forall fun z => hF_bound ((p.1, z), p.2))
      simpa [Measure.real] using h
    simpa [hfun] using hle
  have h4 : ∫ a : α, ∫ V : γ, ∫ z : β, F ((a, z), V) ∂(κ a) ∂τ ∂μ
      = ∫ p : α × γ, hfun p ∂(μ.prod τ) :=
    (integral_prod hfun hh_int).symm
  calc
    ∫ w, F w ∂((labelledWordLaw ν m).prod (labelLimitTimeLaw q))
        = ∫ w, F w ∂((μ ⊗ₘ κ).prod τ) := rfl
    _ = ∫ p : α × γ, hfun p ∂(μ.prod τ) := h1.trans (h2.trans (h3.trans h4))
    _ = ∫ p : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (Fin q → I),
          ∫ z : ℕ → ℤ, F ((p.1, z), p.2) ∂(labelLaw (rotatedWord m p.1))
          ∂((arrangedLaw ν).prod (labelLimitTimeLaw q)) := rfl

private lemma measurable_labelCharFun (n : ℕ) (r : ℝ) {q : ℕ} (u : Fin q → ℝ) :
    Measurable (fun p : (Fin q → I) × (ℕ → ℤ) =>
      Complex.exp (((∑ a : Fin q, u a * (p.2 ⌊(n : ℝ) * (p.1 a : ℝ)⌋₊ : ℝ) / √(2 * r) : ℝ) : ℂ) * Complex.I)) := by
  have hfloor : ∀ a : Fin q, Measurable (fun p : (Fin q → I) × (ℕ → ℤ) =>
      ⌊(n : ℝ) * (p.1 a : ℝ)⌋₊) := by
    intro a
    have hcont : Continuous (fun p : (Fin q → I) × (ℕ → ℤ) => (p.1 a : ℝ)) :=
      continuous_subtype_val.comp ((continuous_apply a).comp continuous_fst)
    exact Nat.measurable_floor.comp ((continuous_const.mul hcont).measurable)
  have hcast : ∀ a : Fin q, Measurable (fun p : (Fin q → I) × (ℕ → ℤ) =>
      ((p.2 ⌊(n : ℝ) * (p.1 a : ℝ)⌋₊ : ℤ) : ℝ)) := by
    intro a
    have heval_nat : Measurable (fun q : ℕ × (ℕ → ℤ) => q.2 q.1) :=
      measurable_from_prod_countable_right fun t => measurable_pi_apply t
    have hpair : Measurable (fun p : (Fin q → I) × (ℕ → ℤ) =>
        (⌊(n : ℝ) * (p.1 a : ℝ)⌋₊, p.2)) := (hfloor a).prodMk measurable_snd
    have heval : Measurable (fun p : (Fin q → I) × (ℕ → ℤ) =>
        p.2 ⌊(n : ℝ) * (p.1 a : ℝ)⌋₊) := heval_nat.comp hpair
    exact (measurable_of_countable (f := fun x : ℤ => (x : ℝ))).comp heval
  have hsum : Measurable (fun p : (Fin q → I) × (ℕ → ℤ) =>
      ∑ a : Fin q, u a * ((p.2 ⌊(n : ℝ) * (p.1 a : ℝ)⌋₊ : ℤ) : ℝ) / √(2 * r)) :=
    Finset.measurable_fun_sum _ fun a _ => (measurable_const.mul (hcast a)).div_const _
  exact (Complex.continuous_exp.measurable).comp
    ((Complex.continuous_ofReal.measurable.comp hsum).mul measurable_const)

private lemma measurable_labelCharFun_integral (n : ℕ) (r : ℝ) (k : ℕ → ℕ) {q : ℕ} (u : Fin q → ℝ) :
    Measurable (fun V : Fin q → I =>
      ∫ z : ℕ → ℤ, Complex.exp (((∑ a : Fin q, u a * (z ⌊(n : ℝ) * (V a : ℝ)⌋₊ : ℝ) / √(2 * r) : ℝ) : ℂ) * Complex.I)
        ∂(labelLaw k)) := by
  have hmeas := measurable_labelCharFun (q := q) n r u
  have hss : StronglyMeasurable (fun p : (Fin q → I) × (ℕ → ℤ) =>
      Complex.exp (((∑ a : Fin q, u a * (p.2 ⌊(n : ℝ) * (p.1 a : ℝ)⌋₊ : ℝ) / √(2 * r) : ℝ) : ℂ) * Complex.I)) :=
    hmeas.stronglyMeasurable
  have hprod := hss.integral_prod_right' (ν := labelLaw k)
  exact hprod.measurable

private lemma tendsto_integral_charFun_sub_wordCode
    (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q)
    {q : ℕ} (u : Fin q → ℝ) (hu : ∑ a, u a = 0) (H : (D 1 ℝ × (Fin q → I)) →ᵇ ℂ) :
    Tendsto (fun j =>
      (∫ p : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I),
        H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2) *
          (∫ z : ℕ → ℤ, Complex.exp (((∑ a : Fin q, u a * (z ⌊(N j : ℝ) * (p.2 a : ℝ)⌋₊ : ℝ) / √(2 * r j) : ℝ) : ℂ) * Complex.I)
              ∂(labelLaw (rotatedWord (m j) p.1)))
        ∂((arrangedLaw (ν j)).prod (labelLimitTimeLaw q))) -
      (∫ p : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I),
        H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2) *
          Complex.exp (((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
            wordCode (N j) (r j) (rotatedWord (m j) p.1) 1 (p.2 a, p.2 b) : ℝ) : ℂ)
        ∂((arrangedLaw (ν j)).prod (labelLimitTimeLaw q))))
      atTop (𝓝 0) := by
  classical
  let M : ℝ := ‖H‖
  have hM0 : 0 ≤ M := norm_nonneg _
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := ε / (4 * (M + 1))
  have hηpos : 0 < η := by dsimp [η]; positivity
  obtain ⟨A, hApos, hAev⟩ :=
    exists_eventually_measure_degree_loop_bound hN hr hsum hbdd m hpath hηpos
  obtain ⟨R, hRpos, hR⟩ := exists_forall_charFun_labelLaw_sub_le (q := q) u A hηpos
  rw [← Filter.eventually_atTop]
  filter_upwards [hAev, hr.eventually (eventually_ge_atTop (max R 1))] with j hAj hrj
  let α := (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))
  let γ := Fin q → I
  let μ : Measure α := arrangedLaw (ν j)
  let τ : Measure γ := labelLimitTimeLaw q
  have hτ : IsProbabilityMeasure τ := by
    dsimp [τ, labelLimitTimeLaw]
    infer_instance
  have hμ : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hrR : R ≤ r j := le_trans (le_max_left R 1) hrj
  have hr1 : (1 : ℝ) ≤ r j := le_trans (le_max_right R 1) hrj
  have hrjpos : 0 < r j := lt_of_lt_of_le zero_lt_one hr1
  let badWord : Set α :=
    {ω | ¬ ((∀ i : ℕ, (rotatedWord (m j) ω i : ℝ) ≤ A * r j) ∧
      (∀ t ≤ N j, wordLoopDist (rotatedWord (m j) ω) 0 t ≤ A * r j))}
  have hbad_meas : MeasurableSet badWord := MeasurableSet.of_discrete
  have hbad_le : μ badWord ≤ ENNReal.ofReal η := hAj
  let bad : Set (α × γ) := Prod.fst ⁻¹' badWord
  have hbad_prod_meas : MeasurableSet bad := hbad_meas.preimage measurable_fst
  have hbad_prod_measure : (μ.prod τ) bad = μ badWord := by
    have hmp : MeasurePreserving Prod.fst (μ.prod τ) μ := measurePreserving_fst
    calc
      (μ.prod τ) bad = (μ.prod τ) (Prod.fst ⁻¹' badWord) := rfl
      _ = (μ.prod τ).map Prod.fst badWord := (Measure.map_apply measurable_fst hbad_meas).symm
      _ = μ badWord := by rw [hmp.map_eq]
  have hbad_real : (μ.prod τ).real bad ≤ η := by
    have hle_enn : (μ.prod τ) bad ≤ ENNReal.ofReal η := by
      rwa [hbad_prod_measure]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    simpa [Measure.real, ENNReal.toReal_ofReal hηpos.le] using hto
  let Φ : (α × γ) → ℂ :=
    fun p => ∫ z : ℕ → ℤ, Complex.exp (((∑ a : Fin q, u a * (z ⌊(N j : ℝ) * (p.2 a : ℝ)⌋₊ : ℝ) / √(2 * r j) : ℝ) : ℂ) * Complex.I)
      ∂(labelLaw (rotatedWord (m j) p.1))
  let Ψ : (α × γ) → ℂ :=
    fun p => Complex.exp (((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
      wordCode (N j) (r j) (rotatedWord (m j) p.1) 1 (p.2 a, p.2 b) : ℝ) : ℂ)
  let F : (α × γ) → ℂ := fun p =>
    H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2) * (Φ p - Ψ p)
  have hΦ_norm : ∀ p, ‖Φ p‖ ≤ 1 := by
    intro p
    dsimp [Φ]
    have h := norm_integral_le_of_norm_le_const (μ := labelLaw (rotatedWord (m j) p.1))
      (f := fun z : ℕ → ℤ => Complex.exp (((∑ a : Fin q, u a * (z ⌊(N j : ℝ) * (p.2 a : ℝ)⌋₊ : ℝ) / √(2 * r j) : ℝ) : ℂ) * Complex.I))
      (C := 1) (Eventually.of_forall fun z => by rw [Complex.norm_exp_ofReal_mul_I])
    simpa [Measure.real] using h
  have hΨ_norm : ∀ p, ‖Ψ p‖ ≤ 1 := by
    intro p
    dsimp [Ψ]
    let k := rotatedWord (m j) p.1
    let V := p.2
    let t : Fin q → ℕ := fun a => ⌊(N j : ℝ) * (V a : ℝ)⌋₊
    have hcode_eq : ∀ a b, wordCode (N j) (r j) k 1 (V a, V b) =
        wordLabelVar k (min (t a) (t b)) (max (t a) (t b)) / r j := by
      intro a b
      simpa [t] using wordCode_floor_eq (N j) (r j) k V a b
    have hnonpos : (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
        wordCode (N j) (r j) k 1 (V a, V b) ≤ 0 := by
      have h := wordCode_exp_nonpos k u hu t hrjpos
      simpa [hcode_eq] using h
    rw [Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr hnonpos
  have hgood_bound : ∀ p, p.1 ∉ badWord → ‖Φ p - Ψ p‖ ≤ η := by
    intro p hp
    have hgood : (∀ i : ℕ, (rotatedWord (m j) p.1 i : ℝ) ≤ A * r j) ∧
        (∀ t ≤ N j, wordLoopDist (rotatedWord (m j) p.1) 0 t ≤ A * r j) := by
      by_contra h
      exact hp h
    let k := rotatedWord (m j) p.1
    let V := p.2
    let t : Fin q → ℕ := fun a => ⌊(N j : ℝ) * (V a : ℝ)⌋₊
    have ht_le : ∀ a, t a ≤ N j := by
      intro a
      dsimp [t]
      have hVa : (V a : ℝ) ≤ 1 := (V a).2.2
      have hmul : (N j : ℝ) * (V a : ℝ) ≤ (N j : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg (N j)) hVa
      calc
        ⌊(N j : ℝ) * (V a : ℝ)⌋₊ ≤ ⌊(N j : ℝ)⌋₊ := Nat.floor_mono hmul
        _ = N j := Nat.floor_natCast (N j)
    have ht : ∀ a, wordLoopDist k 0 (t a) ≤ A * r j := fun a => hgood.2 (t a) (ht_le a)
    have hchar := hR (r j) hrR k hgood.1 t ht
    have hexp_eq : (-(∑ a : Fin q, ∑ b : Fin q, u a * u b * (wordLabelCov k (t a) (t b) / r j)) / 2) =
        (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b * wordCode (N j) (r j) k 1 (V a, V b) :=
      wordLabelCov_exponent_eq_wordCode (N j) (r j) hrjpos k u hu V t (fun a => rfl)
    dsimp [Φ, Ψ]
    rw [← hexp_eq]
    simpa [k, V, t] using hchar
  have hF_norm : ∀ p, ‖F p‖ ≤ M * η + bad.indicator (fun _ => 2 * M) p := by
    intro p
    by_cases hp : p ∈ bad
    · have hb : bad.indicator (fun _ => 2 * M) p = 2 * M := by simp [bad, hp]
      rw [hb]
      have hH : ‖H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2)‖ ≤ M := by
        simpa [M] using H.norm_coe_le_norm (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2)
      have hdiff : ‖Φ p - Ψ p‖ ≤ 2 := by
        calc
          ‖Φ p - Ψ p‖ ≤ ‖Φ p‖ + ‖Ψ p‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hΦ_norm p) (hΨ_norm p)
          _ = 2 := by norm_num
      calc
        ‖F p‖ = ‖H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2)‖ * ‖Φ p - Ψ p‖ := by
          dsimp [F]
          rw [norm_mul]
        _ ≤ M * 2 := mul_le_mul hH hdiff (norm_nonneg _) hM0
        _ ≤ M * η + 2 * M := by nlinarith [hηpos.le]
    · have hb : bad.indicator (fun _ => 2 * M) p = 0 := by simp [bad, hp]
      rw [hb, add_zero]
      have hnot : p.1 ∉ badWord := by simpa [bad] using hp
      have hdiff : ‖Φ p - Ψ p‖ ≤ η := hgood_bound p hnot
      have hH : ‖H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2)‖ ≤ M := by
        simpa [M] using H.norm_coe_le_norm (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2)
      dsimp [F]
      rw [norm_mul]
      exact mul_le_mul hH hdiff (norm_nonneg _) hM0
  let bound : (α × γ) → ℝ := fun p => M * η + bad.indicator (fun _ => 2 * M) p
  have hbound_int : Integrable bound (μ.prod τ) := by
    dsimp [bound]
    have h1 : Integrable (fun _ : α × γ => M * η) (μ.prod τ) := integrable_const _
    have h2 : Integrable (bad.indicator (fun _ : α × γ => 2 * M)) (μ.prod τ) :=
      (integrable_const (2 * M)).indicator hbad_prod_meas
    exact h1.add h2
  have hnorm : ‖∫ p, F p ∂(μ.prod τ)‖ ≤ M * η + 2 * M * η := by
    have h1 := norm_integral_le_of_norm_le hbound_int (Eventually.of_forall hF_norm)
    have h2 : ∫ p, bound p ∂(μ.prod τ) = M * η + 2 * M * (μ.prod τ).real bad := by
      dsimp [bound]
      rw [integral_add (integrable_const _) ((integrable_const (2 * M)).indicator hbad_prod_meas),
        integral_const, integral_indicator_const _ hbad_prod_meas]
      simp [Measure.real]
      ring
    rw [h2] at h1
    have hcoef : 0 ≤ 2 * M := by positivity
    calc
      ‖∫ p, F p ∂(μ.prod τ)‖ ≤ M * η + 2 * M * (μ.prod τ).real bad := h1
      _ ≤ M * η + 2 * M * η := by gcongr
  have hH_path_meas : Measurable (fun p : α × γ =>
      H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2)) := by
    have hpath : Measurable (fun p : α × γ =>
        wordPath (N j) (r j) (rotatedWord (m j) p.1)) :=
      (Measurable.of_discrete (f := fun ω : α => wordPath (N j) (r j) (rotatedWord (m j) ω))).comp measurable_fst
    exact H.continuous.measurable.comp (hpath.prodMk measurable_snd)
  have hΦ_meas : Measurable Φ := by
    refine measurable_from_prod_countable_right fun ω => ?_
    simpa [Φ] using measurable_labelCharFun_integral (N j) (r j) (rotatedWord (m j) ω) (u := u)
  have hcode_meas : ∀ a b : Fin q, Measurable (fun p : α × γ =>
      wordCode (N j) (r j) (rotatedWord (m j) p.1) 1 (p.2 a, p.2 b)) := by
    intro a b
    have hbase : Measurable (fun z : α × ℕ × ℕ =>
        wordLabelVar (rotatedWord (m j) z.1) z.2.1 z.2.2) :=
      Measurable.of_discrete
    have hfloor_a : Measurable (fun p : α × γ => ⌊(N j : ℝ) * (p.2 a : ℝ)⌋₊) := by
      have hcont : Continuous (fun V : γ => (V a : ℝ)) :=
        continuous_subtype_val.comp (continuous_apply a)
      exact (Nat.measurable_floor.comp ((continuous_const.mul hcont).measurable)).comp measurable_snd
    have hfloor_b : Measurable (fun p : α × γ => ⌊(N j : ℝ) * (p.2 b : ℝ)⌋₊) := by
      have hcont : Continuous (fun V : γ => (V b : ℝ)) :=
        continuous_subtype_val.comp (continuous_apply b)
      exact (Nat.measurable_floor.comp ((continuous_const.mul hcont).measurable)).comp measurable_snd
    have hminmax : Measurable (fun p : α × γ =>
        (min (⌊(N j : ℝ) * (p.2 a : ℝ)⌋₊) (⌊(N j : ℝ) * (p.2 b : ℝ)⌋₊),
          max (⌊(N j : ℝ) * (p.2 a : ℝ)⌋₊) (⌊(N j : ℝ) * (p.2 b : ℝ)⌋₊))) :=
      hfloor_a.min hfloor_b |>.prodMk (hfloor_a.max hfloor_b)
    have harg : Measurable (fun p : α × γ =>
        (p.1, (min (⌊(N j : ℝ) * (p.2 a : ℝ)⌋₊) (⌊(N j : ℝ) * (p.2 b : ℝ)⌋₊),
          max (⌊(N j : ℝ) * (p.2 a : ℝ)⌋₊) (⌊(N j : ℝ) * (p.2 b : ℝ)⌋₊)))) :=
      measurable_fst.prodMk hminmax
    have hmeas' : Measurable (fun p : α × γ =>
        wordLabelVar (rotatedWord (m j) p.1)
          (min (⌊(N j : ℝ) * (p.2 a : ℝ)⌋₊) (⌊(N j : ℝ) * (p.2 b : ℝ)⌋₊))
          (max (⌊(N j : ℝ) * (p.2 a : ℝ)⌋₊) (⌊(N j : ℝ) * (p.2 b : ℝ)⌋₊)) / r j) :=
      (hbase.comp harg).div_const (r j)
    have heq : (fun p : α × γ =>
        wordCode (N j) (r j) (rotatedWord (m j) p.1) 1 (p.2 a, p.2 b))
        = fun p => wordLabelVar (rotatedWord (m j) p.1)
          (min (⌊(N j : ℝ) * (p.2 a : ℝ)⌋₊) (⌊(N j : ℝ) * (p.2 b : ℝ)⌋₊))
          (max (⌊(N j : ℝ) * (p.2 a : ℝ)⌋₊) (⌊(N j : ℝ) * (p.2 b : ℝ)⌋₊)) / r j := by
      funext p
      exact wordCode_floor_eq (N j) (r j) (rotatedWord (m j) p.1) p.2 a b
    rw [heq]
    exact hmeas'
  have hΨ_meas : Measurable Ψ := by
    have hsum_meas : Measurable (fun p : α × γ =>
        (1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
          wordCode (N j) (r j) (rotatedWord (m j) p.1) 1 (p.2 a, p.2 b)) := by
      refine measurable_const.mul (Finset.measurable_fun_sum _ fun a _ => ?_)
      refine Finset.measurable_fun_sum _ fun b _ => ?_
      exact (measurable_const.mul measurable_const).mul (hcode_meas a b)
    have hcomp : Measurable (fun p : α × γ =>
        Complex.exp (((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
          wordCode (N j) (r j) (rotatedWord (m j) p.1) 1 (p.2 a, p.2 b) : ℝ) : ℂ)) :=
      Complex.continuous_exp.measurable.comp
        (Complex.continuous_ofReal.measurable.comp hsum_meas)
    dsimp only [Ψ]
    exact hcomp
  have hEexact_int : Integrable (fun p : α × γ =>
      H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2) * Φ p) (μ.prod τ) := by
    refine Integrable.of_bound (hH_path_meas.mul hΦ_meas).stronglyMeasurable.aestronglyMeasurable M
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    simpa using mul_le_mul
      (by simpa [M] using H.norm_coe_le_norm (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2))
      (hΦ_norm p) (norm_nonneg _) hM0
  have hGauss_int : Integrable (fun p : α × γ =>
      H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2) * Ψ p) (μ.prod τ) := by
    refine Integrable.of_bound (hH_path_meas.mul hΨ_meas).stronglyMeasurable.aestronglyMeasurable M
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    simpa using mul_le_mul
      (by simpa [M] using H.norm_coe_le_norm (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2))
      (hΨ_norm p) (norm_nonneg _) hM0
  have hsub_eq : (∫ p, H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2) * Φ p ∂(μ.prod τ)) -
      (∫ p, H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2) * Ψ p ∂(μ.prod τ)) =
      ∫ p, F p ∂(μ.prod τ) := by
    rw [← integral_sub hEexact_int hGauss_int]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp [F]
    ring
  have hsmall : M * η + 2 * M * η < ε := by
    have hEq : M * η + 2 * M * η = 3 * M * η := by ring
    rw [hEq]
    dsimp [η]
    have hMpos : 0 < M + 1 := by linarith
    have hEq2 : 3 * M * (ε / (4 * (M + 1))) = (3 * M / (4 * (M + 1))) * ε := by
      field_simp [hMpos.ne']
    rw [hEq2]
    have hfrac : 3 * M / (4 * (M + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    nlinarith
  calc
    dist ‖(∫ p, H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2) * Φ p ∂(μ.prod τ)) -
        (∫ p, H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2) * Ψ p ∂(μ.prod τ))‖ 0
        = ‖(∫ p, H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2) * Φ p ∂(μ.prod τ)) -
            (∫ p, H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2) * Ψ p ∂(μ.prod τ))‖ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    _ = ‖∫ p, F p ∂(μ.prod τ)‖ := by rw [hsub_eq]
    _ ≤ M * η + 2 * M * η := hnorm
    _ < ε := hsmall

/-- The characteristic functions of the combinations, with coefficients of sum zero, of the interpolated
labels at independent uniform times converge to those of the Gaussian labels, jointly with the path and the
times. -/
theorem tendsto_integral_exp_labels (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q)
    {L : Measure (D 1 ℝ × C(I, ℝ))} [IsProbabilityMeasure L] (hL : IsLabelledLaw (1 / 3) Q L)
    {q : ℕ} (u : Fin q → ℝ) (hu : ∑ a, u a = 0) (H : (D 1 ℝ × (Fin q → I)) →ᵇ ℂ) :
    Tendsto (fun j => ∫ w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I),
        H (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2) *
          Complex.exp (((∑ a, u a * gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ) : ℂ) *
            Complex.I) ∂((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q)))
      atTop (𝓝 (∫ p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I),
        H (p.1.1, p.2) * Complex.exp (((∑ a, u a * p.1.2 (p.2 a) : ℝ) : ℂ) * Complex.I)
          ∂(L.prod (labelLimitTimeLaw q)))) := by
  classical
  obtain ⟨κ, hκm, hLeq, hκp⟩ := hL
  rw [hLeq]
  have hκmk : IsMarkovKernel κ := hκm
  have hτprob : IsProbabilityMeasure (labelLimitTimeLaw q) := by
    unfold labelLimitTimeLaw
    infer_instance
  let M : ℝ := ‖H‖
  have hM0 : 0 ≤ M := norm_nonneg _
  let F1 : ∀ j, ((((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I)) → ℂ :=
    fun j w => H (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2) *
      Complex.exp ((∑ a : Fin q, ((u a : ℝ) : ℂ) *
        ((gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ) : ℂ)) * Complex.I)
  let F2 : ∀ j, ((((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I)) → ℂ :=
    fun j w => H (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2) *
      Complex.exp (Complex.ofReal (∑ a : Fin q, u a *
        ((w.1.2 ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ : ℤ) : ℝ) / √(2 * r j)) * Complex.I)
  let Ival : ℕ → ℂ := fun j =>
    ∫ w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I),
      F1 j w ∂((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q))
  let J : ℕ → ℂ := fun j =>
    ∫ w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I),
      F2 j w ∂((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q))
  let Dval : ℕ → ℂ := fun j =>
    ∫ w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I),
      H (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2) *
        (Complex.exp ((∑ a : Fin q, ((u a : ℝ) : ℂ) *
            ((gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ) : ℂ)) * Complex.I) -
          Complex.exp (Complex.ofReal (∑ a : Fin q, u a *
            ((w.1.2 ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ : ℤ) : ℝ) / √(2 * r j)) * Complex.I))
      ∂((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q))
  let Jarr : ℕ → ℂ := fun j =>
    ∫ p : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I),
      H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2) *
        (∫ z : ℕ → ℤ, Complex.exp (Complex.ofReal (∑ a : Fin q, u a * (z ⌊(N j : ℝ) * (p.2 a : ℝ)⌋₊ : ℝ) / √(2 * r j)) * Complex.I)
          ∂(labelLaw (rotatedWord (m j) p.1)))
      ∂((arrangedLaw (ν j)).prod (labelLimitTimeLaw q))
  let K : ℕ → ℂ := fun j =>
    ∫ p : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I),
      H (wordPath (N j) (r j) (rotatedWord (m j) p.1), p.2) *
        Complex.exp (((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
          wordCode (N j) (r j) (rotatedWord (m j) p.1) 1 (p.2 a, p.2 b) : ℝ) : ℂ)
      ∂((arrangedLaw (ν j)).prod (labelLimitTimeLaw q))
  have hpath_meas : ∀ j, Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
      wordPath (N j) (r j) (rotatedWord (m j) w.1.1)) := by
    intro j
    exact (Measurable.of_discrete (f := fun ω : (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j)) =>
      wordPath (N j) (r j) (rotatedWord (m j) ω))).comp (measurable_fst.comp measurable_fst)
  have hgrid_meas : ∀ j (a : Fin q), Measurable
      (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a)) := by
    intro j a
    have h := measurable_gridPath_scaled (q := q) (N j) (r j) a
    have hpair : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        (w.1.2, w.2)) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hcomp := h.comp hpair
    simpa [Function.comp_def] using hcomp
  have hval_meas : ∀ j (a : Fin q), Measurable
      (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        ((w.1.2 ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ : ℤ) : ℝ)) := by
    intro j a
    have heval_nat : Measurable (fun p : ℕ × (ℕ → ℤ) => p.2 p.1) :=
      measurable_from_prod_countable_right fun t => measurable_pi_apply t
    have hfloor : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊) := by
      have hcont : Continuous (fun V : Fin q → I => (V a : ℝ)) :=
        continuous_subtype_val.comp (continuous_apply a)
      exact (Nat.measurable_floor.comp ((continuous_const.mul hcont).measurable)).comp measurable_snd
    have hz : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        w.1.2) := measurable_snd.comp measurable_fst
    have hpair : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        (⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊, w.1.2)) := hfloor.prodMk hz
    have hcast : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        ((w.1.2 ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ : ℤ) : ℝ)) := by
      have hcomp := (measurable_of_countable (f := fun x : ℤ => (x : ℝ))).comp
        (heval_nat.comp hpair)
      simpa [Function.comp_def] using hcomp
    exact hcast
  have hF1_meas : ∀ j, Measurable (F1 j) := by
    intro j
    have hH : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        H (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2)) :=
      H.continuous.measurable.comp ((hpath_meas j).prodMk measurable_snd)
    have hgridC : ∀ a : Fin q, Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        ((gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ) : ℂ)) := by
      intro a
      have hcomp := Complex.continuous_ofReal.measurable.comp (hgrid_meas j a)
      simpa [Function.comp_def] using hcomp
    have hsumC : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        ∑ a : Fin q, ((u a : ℝ) : ℂ) *
          ((gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ) : ℂ)) :=
      Finset.measurable_fun_sum _ fun a _ => measurable_const.mul (hgridC a)
    have hexp : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        Complex.exp ((∑ a : Fin q, ((u a : ℝ) : ℂ) *
          ((gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ) : ℂ)) * Complex.I)) := by
      have hmul : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
          (∑ a : Fin q, ((u a : ℝ) : ℂ) *
            ((gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ) : ℂ)) * Complex.I) :=
        hsumC.mul measurable_const
      have hcomp := Complex.continuous_exp.measurable.comp hmul
      simpa [Function.comp_def] using hcomp
    dsimp only [F1]
    exact hH.mul hexp
  have hF2_meas : ∀ j, Measurable (F2 j) := by
    intro j
    have hH : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        H (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2)) :=
      H.continuous.measurable.comp ((hpath_meas j).prodMk measurable_snd)
    have hsum : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        ∑ a : Fin q, u a * ((w.1.2 ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ : ℤ) : ℝ) / √(2 * r j)) :=
      Finset.measurable_fun_sum _ fun a _ =>
        (measurable_const.mul (hval_meas j a)).div_const _
    have hsumC : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        Complex.ofReal (∑ a : Fin q, u a * ((w.1.2 ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ : ℤ) : ℝ) / √(2 * r j))) := by
      have hcomp := Complex.continuous_ofReal.measurable.comp hsum
      simpa [Function.comp_def] using hcomp
    have hexp : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
        Complex.exp (Complex.ofReal (∑ a : Fin q, u a *
          ((w.1.2 ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ : ℤ) : ℝ) / √(2 * r j)) * Complex.I)) := by
      have hmul : Measurable (fun w : (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) × (Fin q → I) =>
          Complex.ofReal (∑ a : Fin q, u a *
            ((w.1.2 ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ : ℤ) : ℝ) / √(2 * r j)) * Complex.I) :=
        hsumC.mul measurable_const
      have hcomp := Complex.continuous_exp.measurable.comp hmul
      simpa [Function.comp_def] using hcomp
    dsimp only [F2]
    exact hH.mul hexp
  have hF1_bound : ∀ j w, ‖F1 j w‖ ≤ M := by
    intro j w
    dsimp only [F1]
    have hsum_eq : (∑ a : Fin q, ((u a : ℝ) : ℂ) *
        ((gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ) : ℂ)) =
        Complex.ofReal (∑ a : Fin q, u a *
          (gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ)) := by
      push_cast
      ring
    rw [norm_mul, hsum_eq, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact by
      simpa [M] using H.norm_coe_le_norm (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2)
  have hF2_bound : ∀ j w, ‖F2 j w‖ ≤ M := by
    intro j w
    dsimp only [F2]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact by
      simpa [M] using H.norm_coe_le_norm (wordPath (N j) (r j) (rotatedWord (m j) w.1.1), w.2)
  have hF1_int : ∀ j, Integrable (F1 j)
      ((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q)) := by
    intro j
    exact Integrable.of_bound (hF1_meas j).stronglyMeasurable.aestronglyMeasurable M
      (Eventually.of_forall (hF1_bound j))
  have hF2_int : ∀ j, Integrable (F2 j)
      ((labelledWordLaw (ν j) (m j)).prod (labelLimitTimeLaw q)) := by
    intro j
    exact Integrable.of_bound (hF2_meas j).stronglyMeasurable.aestronglyMeasurable M
      (Eventually.of_forall (hF2_bound j))
  have hIJ_eq : ∀ j, Ival j - J j = Dval j := by
    intro j
    dsimp only [Ival, J, Dval]
    rw [← integral_sub (hF1_int j) (hF2_int j)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only [F1, F2]
    ring
  have hD : Tendsto Dval atTop (𝓝 0) := by
    have h := tendsto_gridPath_sub_gridValue hN hr hsum hbdd m hpath u H
    refine h.congr' ?_
    filter_upwards with j
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only [Dval]
    have hsum_eq : (∑ a : Fin q, u a *
        (((w.1.2 ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ : ℤ) : ℝ) / √(2 * r j))) =
        ∑ a : Fin q, u a * ((w.1.2 ⌊(N j : ℝ) * (w.2 a : ℝ)⌋₊ : ℤ) : ℝ) / √(2 * r j) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    rw [hsum_eq]
  have hJ_eq : ∀ j, J j = Jarr j := by
    intro j
    have hstep2 := integral_labelledWordLaw_eq_integral_arrangedLaw (ν := ν j) (m := m j)
      (F := F2 j) (hF_meas := hF2_meas j) (M := M) (hF_bound := hF2_bound j)
    dsimp only [J]
    rw [hstep2]
    dsimp only [Jarr]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only [F2]
    rw [integral_const_mul]
  have hJarr_K : Tendsto (fun j => Jarr j - K j) atTop (𝓝 0) :=
    tendsto_integral_charFun_sub_wordCode hN hr hsum hbdd m hpath u hu H
  let C_lim : ℂ := ∫ p : D 1 ℝ × (Fin q → I),
    H (p.1, p.2) * Complex.exp (((1 / 4) * ∑ a : Fin q, ∑ b : Fin q, u a * u b *
      pathCode p.1 1 (p.2 a, p.2 b) : ℝ) : ℂ)
    ∂(Q.prod (labelLimitTimeLaw q))
  have hK : Tendsto K atTop (𝓝 C_lim) := by
    simpa [K, C_lim] using tendsto_code_exp hr hsum hbdd m hjump hpath u hu H
  have hconv := tendstoInDistribution_wordCode_one_family hr hsum hbdd m hjump hpath q
  have hmeasC : AEMeasurable (fun p : D 1 ℝ × (Fin q → I) =>
      (fun ab : labelOffDiag q => pathCode p.1 1 (p.2 ab.1.1, p.2 ab.1.2)))
      (Q.prod (labelLimitTimeLaw q)) := by
    have hproj : Measurable (fun x : D 1 ℝ × (Fin q → I) × (labelOffDiag q → ℝ) => x.2.2) :=
      measurable_snd.comp measurable_snd
    simpa [Function.comp_def] using hproj.comp_aemeasurable hconv.aemeasurable_limit
  have hC_eq : C_lim = (∫ p : (D 1 ℝ × C(I, ℝ)) × (Fin q → I),
      H (p.1.1, p.2) * Complex.exp (((∑ a, u a * p.1.2 (p.2 a) : ℝ) : ℂ) * Complex.I)
      ∂((Q ⊗ₘ κ).prod (labelLimitTimeLaw q))) := by
    dsimp only [C_lim]
    exact integral_Q_pathCode_eq_integral_L (κ := κ) hκp hjump u hu H hmeasC
  have hJarr : Tendsto Jarr atTop (𝓝 C_lim) := by
    have hsum := hJarr_K.add hK
    simpa [sub_add_cancel, zero_add] using hsum
  have hJ : Tendsto J atTop (𝓝 C_lim) := by
    refine hJarr.congr' ?_
    exact Eventually.of_forall fun j => (hJ_eq j).symm
  have hIJ : Tendsto (fun j => Ival j - J j) atTop (𝓝 0) := by
    refine hD.congr' ?_
    exact Eventually.of_forall fun j => (hIJ_eq j).symm
  have hI : Tendsto Ival atTop (𝓝 C_lim) := by
    have hsum := hIJ.add hJ
    simpa [sub_add_cancel, zero_add] using hsum
  rw [← hC_eq]
  refine hI.congr' ?_
  filter_upwards with j
  dsimp only [Ival]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only [F1]
  have hsum_eq : (∑ a : Fin q, ((u a : ℝ) : ℂ) *
      ((gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ) : ℂ)) =
      Complex.ofReal (∑ a : Fin q, u a *
        (gridPath (N j) (fun i => (w.1.2 i : ℝ) / √(2 * r j)) (w.2 a) : ℝ)) := by
    push_cast
    ring
  rw [hsum_eq]

end LevyMaps
