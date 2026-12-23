module

public import LevyMaps.Proofs.Levy.PermutedPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Characteristic functions of uniformly permuted paths

At finitely many times, the characteristic function of a uniformly permuted path is close, uniformly over
the rows with bounded sum and energy, to that of the path whose steps occur at independent uniform times.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- The centred linear combination at the times `t` of the indicator that a mark has arrived. -/
def markTest {J : Type*} [Fintype J] (t : J → I) (u : J → ℝ) (v : ℝ) : ℝ :=
  ∑ j, u j * ((if v ≤ t j then 1 else 0) - (t j : ℝ))

private local instance permutedCharFunProbVolume01 :
    IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) where
  measure_univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num

private local instance permutedCharFunDiscretePerm (m : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin m)) :=
  ⟨fun _ => trivial⟩

private lemma norm_cexp_sub_le {a b : ℝ} :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : ‖Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1‖ =
      ‖Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1‖ := by rw [mul_comm]
  rw [h2]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

private lemma abs_sum_mul_sub_le {J : Type*} [Fintype J] (u a b : J → ℝ) :
    |∑ j, u j * (a j - b j)| ≤ ∑ j, |u j| * |a j - b j| := by
  calc
    |∑ j, u j * (a j - b j)| ≤ ∑ j, |u j * (a j - b j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |u j| * |a j - b j| := by simp [abs_mul]

private lemma integral_sqrt_le_sqrt_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {D : α → ℝ} (hD : ∀ x, 0 ≤ D x)
    (hDint : Integrable D μ) :
    ∫ x, Real.sqrt (D x) ∂μ ≤ Real.sqrt (∫ x, D x ∂μ) := by
  set A : ℝ := ∫ x, D x ∂μ
  have hA : 0 ≤ A := integral_nonneg hD
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hae : D =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg hD hDint).mp hA0.symm
    have hsqrt : (fun x => Real.sqrt (D x)) =ᵐ[μ] 0 := by
      filter_upwards [hae] with x hx
      simp [hx]
    have hz : ∫ x, Real.sqrt (D x) ∂μ = 0 := by
      rw [integral_congr_ae hsqrt]
      simp
    rw [hz, ← hA0, Real.sqrt_zero]
  · have hc : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
    have hpoint : ∀ x, Real.sqrt (D x) ≤ (D x + A) / (2 * Real.sqrt A) := by
      intro x
      have hx := hD x
      have hsq : 0 ≤ (Real.sqrt (D x) - Real.sqrt A) ^ 2 := sq_nonneg _
      have hnonneg : 2 * Real.sqrt (D x) * Real.sqrt A ≤ D x + A := by
        nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hApos.le, hsq]
      rw [le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt A)]
      linarith
    have hconst : Integrable (fun _ : α => A) μ := integrable_const A
    have hsum : Integrable (fun x => D x + A) μ := hDint.add hconst
    have hdiv : Integrable (fun x => (D x + A) / (2 * Real.sqrt A)) μ :=
      hsum.div_const _
    have hle : ∫ x, Real.sqrt (D x) ∂μ ≤
        ∫ x, (D x + A) / (2 * Real.sqrt A) ∂μ :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall (fun x => Real.sqrt_nonneg (D x))) hdiv
        (Filter.Eventually.of_forall hpoint)
    calc
      ∫ x, Real.sqrt (D x) ∂μ ≤ ∫ x, (D x + A) / (2 * Real.sqrt A) ∂μ := hle
      _ = (∫ x, (D x + A) ∂μ) / (2 * Real.sqrt A) := by rw [integral_div]
      _ = ((∫ x, D x ∂μ) + A) / (2 * Real.sqrt A) := by
        rw [integral_add hDint hconst, integral_const]
        simp
      _ = Real.sqrt A := by
        rw [show ∫ x, D x ∂μ = A from rfl]
        field_simp [hc.ne']
        nlinarith [Real.sq_sqrt hApos.le]

private lemma integral_uniformOn_fintype {Ω E : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Ω → E) :
    ∫ ω, f ω ∂(uniformOn (univ : Set Ω)) =
      (Fintype.card Ω : ℝ)⁻¹ • ∑ ω, f ω := by
  have hμ : (uniformOn (univ : Set Ω)) =
      ((Fintype.card Ω : ENNReal)⁻¹) • (Measure.count : Measure Ω) := by
    ext s
    simp [uniformOn_univ, smul_eq_mul, ENNReal.div_eq_inv_mul]
  rw [hμ, MeasureTheory.integral_smul_measure, MeasureTheory.integral_count]
  congr 1
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma integral_uniformOn_perm_real {m : ℕ} (f : Equiv.Perm (Fin m) → ℝ) :
    ∫ p, f p ∂(uniformOn (univ : Set (Equiv.Perm (Fin m)))) =
      (∑ p, f p) / (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
  rw [integral_uniformOn_fintype]
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma integral_uniformOn_perm_complex {m : ℕ} (f : Equiv.Perm (Fin m) → ℂ) :
    ∫ p, f p ∂(uniformOn (univ : Set (Equiv.Perm (Fin m)))) =
      (∑ p, f p) / (Fintype.card (Equiv.Perm (Fin m)) : ℂ) := by
  rw [integral_uniformOn_fintype]
  simp [Complex.real_smul, div_eq_mul_inv, mul_comm]

private lemma sum_t_mul_add_markTest {J : Type*} [Fintype J] (t : J → I) (u : J → ℝ) (v : ℝ) :
    (∑ j, u j * (t j : ℝ)) + markTest t u v =
      ∑ j, u j * (if v ≤ (t j : ℝ) then (1 : ℝ) else 0) := by
  unfold markTest
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : v ≤ (t j : ℝ)
  · simp [h]
    ring
  · simp [h]

private def markLinear {J : Type*} [Fintype J] {m : ℕ} (t : J → I) (u : J → ℝ)
    (x : Fin m → ℝ) (V : Fin m → ℝ) : ℝ :=
  ∑ j, u j * ∑ i, x i * (if V i ≤ (t j : ℝ) then (1 : ℝ) else 0)


private def precompEquiv {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Equiv.Perm (Fin m)) where
  toFun p := τ.trans p
  invFun p := τ.symm.trans p
  left_inv p := by
    apply Equiv.ext
    intro x
    simp [Equiv.trans_apply]
  right_inv p := by
    apply Equiv.ext
    intro x
    simp [Equiv.trans_apply]

private lemma card_filter_comp_perm {m : ℕ} (τ : Equiv.Perm (Fin m)) (P : Fin m → Prop)
    [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin m => P (τ i))).card =
      (Finset.univ.filter P).card := by
  classical
  refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i1 _ i2 _ h
    exact τ.injective h
  · intro j hj
    refine ⟨τ.symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj

private lemma sum_filter_eq_BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix {m : ℕ} (x : Fin m → ℝ) (tV : ℝ)
    (V : Fin m → ℝ) (π : Equiv.Perm (Fin m)) :
    (∑ i : Fin m, x (π i) * (if V i ≤ tV then (1 : ℝ) else 0))
      = BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x ((Tuple.sort V).trans π)
          ((Finset.univ.filter (fun i : Fin m => V i ≤ tV)).card) := by
  classical
  let τ : Equiv.Perm (Fin m) := Tuple.sort V
  let N : ℕ := (Finset.univ.filter (fun i : Fin m => V i ≤ tV)).card
  have hN : (Finset.univ.filter (fun i : Fin m => V (τ i) ≤ tV)).card = N := by
    dsimp [N]
    exact card_filter_comp_perm τ (fun i => V i ≤ tV)
  have hlt : ∀ r : Fin m, (r.val < N ↔ V (τ r) ≤ tV) := by
    intro r
    have hmono : Monotone (fun i => V (τ i)) := by
      simpa [τ, Function.comp_def] using Tuple.monotone_sort V
    have h := Tuple.lt_card_le_iff_apply_le_of_monotone (f := fun i => V (τ i))
      (a := tV) hmono (j := r)
    rw [hN] at h
    exact h
  have hL : (∑ i : Fin m, x (π i) * (if V i ≤ tV then (1 : ℝ) else 0))
      = ∑ i ∈ Finset.univ.filter (fun i : Fin m => V i ≤ tV), x (π i) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
  rw [hL]
  unfold BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix
  symm
  refine Finset.sum_bij (fun r _ => τ r) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact (hlt r).mp hr
  · intro r1 _ r2 _ h
    exact τ.injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨τ.symm i, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hlt (τ.symm i)).mpr (by simpa using hi)
  · intro r _
    simp [τ, Equiv.trans_apply]

private lemma sum_perm_exp_markLinear_eq {J : Type*} [Fintype J] {m : ℕ}
    (t : J → I) (u : J → ℝ) (x : Fin m → ℝ) (V : Fin m → ℝ) :
    ∑ π : Equiv.Perm (Fin m),
        Complex.exp (((∑ j, u j * ∑ i, x (π i) *
            (if V i ≤ (t j : ℝ) then (1 : ℝ) else 0) : ℝ) : ℂ) * Complex.I)
      = ∑ p : Equiv.Perm (Fin m),
        Complex.exp (((∑ j, u j * BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p
            ((Finset.univ.filter (fun i : Fin m => V i ≤ (t j : ℝ))).card) : ℝ) : ℂ) *
          Complex.I) := by
  classical
  let τ : Equiv.Perm (Fin m) := Tuple.sort V
  have hπ (π : Equiv.Perm (Fin m)) :
      (∑ j, u j * ∑ i, x (π i) * (if V i ≤ (t j : ℝ) then (1 : ℝ) else 0))
        = ∑ j, u j * BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x (τ.trans π)
            ((Finset.univ.filter (fun i : Fin m => V i ≤ (t j : ℝ))).card) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact sum_filter_eq_BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x (t j : ℝ) V π
  calc
    ∑ π : Equiv.Perm (Fin m),
        Complex.exp (((∑ j, u j * ∑ i, x (π i) *
            (if V i ≤ (t j : ℝ) then (1 : ℝ) else 0) : ℝ) : ℂ) * Complex.I)
        = ∑ π : Equiv.Perm (Fin m),
          Complex.exp (((∑ j, u j * BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x (τ.trans π)
              ((Finset.univ.filter (fun i : Fin m => V i ≤ (t j : ℝ))).card) : ℝ) : ℂ) *
            Complex.I) := by
          apply Finset.sum_congr rfl
          intro π _
          rw [hπ π]
    _ = ∑ p : Equiv.Perm (Fin m),
          Complex.exp (((∑ j, u j * BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p
              ((Finset.univ.filter (fun i : Fin m => V i ≤ (t j : ℝ))).card) : ℝ) : ℂ) *
            Complex.I) := by
          apply Fintype.sum_equiv (precompEquiv τ)
          intro π
          rfl

private lemma measurable_markLinear {J : Type*} [Fintype J] {m : ℕ}
    (t : J → I) (u : J → ℝ) (x : Fin m → ℝ) :
    Measurable (fun V : Fin m → ℝ => markLinear t u x V) := by
  unfold markLinear
  apply Finset.measurable_sum
  intro j _
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro i _
  have hset : MeasurableSet {V : Fin m → ℝ | V i ≤ (t j : ℝ)} :=
    measurableSet_le (measurable_pi_apply i) measurable_const
  have hite : Measurable (fun V : Fin m → ℝ =>
      (if V i ≤ (t j : ℝ) then (1 : ℝ) else 0)) :=
    Measurable.ite hset measurable_const measurable_const
  exact measurable_const.mul hite

private lemma measurable_card_filter_le {m : ℕ} (t : ℝ) :
    Measurable (fun V : Fin m → ℝ =>
      ((Finset.univ.filter (fun i : Fin m => V i ≤ t)).card : ℝ)) := by
  have hfun : (fun V : Fin m → ℝ =>
      ((Finset.univ.filter (fun i : Fin m => V i ≤ t)).card : ℝ))
      = fun V => ∑ i : Fin m, (if V i ≤ t then (1 : ℝ) else 0) := by
    funext V
    rw [Finset.natCast_card_filter]
  rw [hfun]
  apply Finset.measurable_sum
  intro i _
  have hset : MeasurableSet {V : Fin m → ℝ | V i ≤ t} :=
    measurableSet_le (measurable_pi_apply i) measurable_const
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurable_shuffledPrefix_card {m : ℕ} (x : Fin m → ℝ) (p : Equiv.Perm (Fin m))
    (t : ℝ) :
    Measurable (fun V : Fin m → ℝ =>
      BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p
        ((Finset.univ.filter (fun i : Fin m => V i ≤ t)).card)) := by
  have hN := measurable_card_filter_le (m := m) t
  have hfun : (fun V : Fin m → ℝ =>
      BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p
        ((Finset.univ.filter (fun i : Fin m => V i ≤ t)).card))
      = fun V => ∑ i : Fin m,
          (if (i.val : ℝ) < ((Finset.univ.filter (fun i : Fin m => V i ≤ t)).card : ℝ)
            then x (p i) else 0) := by
    funext V
    unfold BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    have hiff : i.val < (Finset.univ.filter (fun i : Fin m => V i ≤ t)).card ↔
        (i.val : ℝ) < ((Finset.univ.filter (fun i : Fin m => V i ≤ t)).card : ℝ) := by
      exact_mod_cast Iff.rfl
    by_cases h : i.val < (Finset.univ.filter (fun i : Fin m => V i ≤ t)).card
    · have h' := hiff.mp h
      simp [h, h']
    · have h' : ¬ (i.val : ℝ) < ((Finset.univ.filter (fun i : Fin m => V i ≤ t)).card : ℝ) :=
        fun hc => h (hiff.mpr hc)
      simp [h, h']
  rw [hfun]
  apply Finset.measurable_sum
  intro i _
  have hset : MeasurableSet
      {V : Fin m → ℝ | (i.val : ℝ) <
        ((Finset.univ.filter (fun i : Fin m => V i ≤ t)).card : ℝ)} :=
    measurableSet_lt measurable_const hN
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurable_prefixStat_card {J : Type*} [Fintype J] {m : ℕ}
    (t : J → I) (u : J → ℝ) (x : Fin m → ℝ) (p : Equiv.Perm (Fin m)) :
    Measurable (fun V : Fin m → ℝ =>
      ∑ j, u j * BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p
        ((Finset.univ.filter (fun i : Fin m => V i ≤ (t j : ℝ))).card)) := by
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.mul (measurable_shuffledPrefix_card x p (t j : ℝ))

private lemma integrable_cexp_real_mul_I {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) :
    Integrable (fun x => Complex.exp (((f x : ℝ) : ℂ) * Complex.I)) μ := by
  have hmeas : Measurable (fun x : α => Complex.exp (((f x : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Complex.norm_exp_ofReal_mul_I]

private def permEquiv {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) π.symm

private lemma permEquiv_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (V : Fin m → ℝ) (i : Fin m) :
    permEquiv π V i = V (π i) := by
  have h := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin m => ℝ) (e := π.symm) V (π i)
  simpa [permEquiv, MeasurableEquiv.coe_piCongrLeft] using h

private lemma measurePreserving_permEquiv {m : ℕ} (π : Equiv.Perm (Fin m)) :
    MeasurePreserving (permEquiv (m := m) π)
      (Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1)))
      (Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1))) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Fin m => ℝ)
    (μ := fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1)) π.symm
  simpa [permEquiv] using h

private lemma integral_markLinear_comp_perm {J : Type*} [Fintype J] {m : ℕ}
    (t : J → I) (u : J → ℝ) (x : Fin m → ℝ) (π : Equiv.Perm (Fin m)) :
    ∫ V, Complex.exp (((markLinear t u (fun i => x (π i)) V : ℝ) : ℂ) * Complex.I)
        ∂(Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1)))
      = ∫ V, Complex.exp (((markLinear t u x V : ℝ) : ℂ) * Complex.I)
        ∂(Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1))) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let ν : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ)
  let F : (Fin m → ℝ) → ℂ := fun V =>
    Complex.exp (((markLinear t u (fun i => x (π i)) V : ℝ) : ℂ) * Complex.I)
  have hmp : MeasurePreserving (permEquiv (m := m) π) ν ν := by
    simpa only [ν, μ] using measurePreserving_permEquiv (m := m) π
  have hpt : ∀ W : Fin m → ℝ,
      markLinear t u (fun i => x (π i)) (permEquiv π W) = markLinear t u x W := by
    intro W
    unfold markLinear
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have hsum := Equiv.sum_comp π
      (fun l : Fin m => x l * (if W l ≤ (t j : ℝ) then (1 : ℝ) else 0))
    simpa [permEquiv_apply] using hsum
  have hcomp : ∫ W, F (permEquiv π W) ∂ν = ∫ V, F V ∂ν := hmp.integral_comp' F
  calc
    ∫ V, Complex.exp (((markLinear t u (fun i => x (π i)) V : ℝ) : ℂ) * Complex.I) ∂ν
        = ∫ V, F V ∂ν := rfl
    _ = ∫ W, F (permEquiv π W) ∂ν := hcomp.symm
    _ = ∫ W, Complex.exp (((markLinear t u x W : ℝ) : ℂ) * Complex.I) ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun W => by
        dsimp only [F]
        rw [hpt W]

private lemma integral_markLinear_eq_double {J : Type*} [Fintype J] {m : ℕ}
    (t : J → I) (u : J → ℝ) (x : Fin m → ℝ) :
    ∫ V : Fin m → ℝ, Complex.exp (((markLinear t u x V : ℝ) : ℂ) * Complex.I)
        ∂(Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1)))
      = ∫ p : Equiv.Perm (Fin m),
          ∫ V : Fin m → ℝ,
            Complex.exp (((∑ j, u j * BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p
              ((Finset.univ.filter (fun i : Fin m => V i ≤ (t j : ℝ))).card) : ℝ) : ℂ) *
              Complex.I)
            ∂(Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1)))
          ∂(uniformOn (univ : Set (Equiv.Perm (Fin m)))) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let ν : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ)
  let U : Measure (Equiv.Perm (Fin m)) := uniformOn (univ : Set (Equiv.Perm (Fin m)))
  let Ncard : ℕ := Fintype.card (Equiv.Perm (Fin m))
  let N : (Fin m → ℝ) → J → ℕ := fun V j =>
    (Finset.univ.filter (fun i : Fin m => V i ≤ (t j : ℝ))).card
  let F : (Equiv.Perm (Fin m)) → (Fin m → ℝ) → ℂ := fun π V =>
    Complex.exp (((markLinear t u (fun i => x (π i)) V : ℝ) : ℂ) * Complex.I)
  let B : (Fin m → ℝ) → (Equiv.Perm (Fin m)) → ℂ := fun V p =>
    Complex.exp (((∑ j, u j * BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (N V j) :
      ℝ) : ℂ) * Complex.I)
  have hNcard_ne : (Ncard : ℂ) ≠ 0 := by
    have hpos : (0 : ℕ) < Ncard := Fintype.card_pos
    exact_mod_cast hpos.ne'
  have hFint : ∀ π : Equiv.Perm (Fin m), Integrable (F π) ν := by
    intro π
    exact integrable_cexp_real_mul_I (measurable_markLinear t u (fun i => x (π i)))
  have hBint : ∀ p : Equiv.Perm (Fin m), Integrable (fun V => B V p) ν := by
    intro p
    exact integrable_cexp_real_mul_I (measurable_prefixStat_card t u x p)
  have hsum_perm (V : Fin m → ℝ) :
      ∑ π : Equiv.Perm (Fin m), F π V = ∑ p : Equiv.Perm (Fin m), B V p := by
    have h := sum_perm_exp_markLinear_eq (t := t) (u := u) (x := x) (V := V)
    simpa [F, B, N, markLinear] using h
  have hstep : ∫ V, Complex.exp (((markLinear t u x V : ℝ) : ℂ) * Complex.I) ∂ν
      = ∫ V : Fin m → ℝ, ((Ncard : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m), F π V) ∂ν := by
    have h1 : ∫ V : Fin m → ℝ, ((Ncard : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m), F π V) ∂ν
        = (Ncard : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m), ∫ V, F π V ∂ν := by
      rw [integral_const_mul]
      congr 1
      rw [integral_finsetSum]
      intro π _
      exact hFint π
    rw [h1]
    have h2 : ∀ π : Equiv.Perm (Fin m), ∫ V, F π V ∂ν =
        ∫ V, Complex.exp (((markLinear t u x V : ℝ) : ℂ) * Complex.I) ∂ν := by
      intro π
      simpa only [F, ν, μ] using integral_markLinear_comp_perm (t := t) (u := u) (x := x) π
    simp_rw [h2]
    have hsum : (∑ π : Equiv.Perm (Fin m),
        ∫ V, Complex.exp (((markLinear t u x V : ℝ) : ℂ) * Complex.I) ∂ν)
        = (Ncard : ℂ) * ∫ V, Complex.exp (((markLinear t u x V : ℝ) : ℂ) * Complex.I) ∂ν := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hNcard_ne, one_mul]
  have hreplace : ∫ V : Fin m → ℝ,
      ((Ncard : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m), F π V) ∂ν
      = ∫ V : Fin m → ℝ,
        ((Ncard : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin m), B V p) ∂ν := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun V => by
      dsimp only
      rw [hsum_perm V]
  have houter : ∫ V : Fin m → ℝ,
      ((Ncard : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin m), B V p) ∂ν
      = ∫ p : Equiv.Perm (Fin m), ∫ V : Fin m → ℝ, B V p ∂ν ∂U := by
    calc
      ∫ V : Fin m → ℝ, ((Ncard : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin m), B V p) ∂ν
          = (Ncard : ℂ)⁻¹ * ∫ V : Fin m → ℝ,
              ∑ p : Equiv.Perm (Fin m), B V p ∂ν := by rw [integral_const_mul]
      _ = (Ncard : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin m),
              ∫ V : Fin m → ℝ, B V p ∂ν := by
            congr 1
            rw [integral_finsetSum]
            intro p _
            exact hBint p
      _ = (∑ p : Equiv.Perm (Fin m), ∫ V : Fin m → ℝ, B V p ∂ν) / (Ncard : ℂ) := by
            rw [div_eq_mul_inv, mul_comm]
      _ = ∫ p : Equiv.Perm (Fin m), ∫ V : Fin m → ℝ, B V p ∂ν ∂U := by
            rw [integral_uniformOn_perm_complex]
  calc
    ∫ V : Fin m → ℝ, Complex.exp (((markLinear t u x V : ℝ) : ℂ) * Complex.I) ∂ν
        = ∫ V : Fin m → ℝ, ((Ncard : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin m), F π V) ∂ν := hstep
    _ = ∫ V : Fin m → ℝ, ((Ncard : ℂ)⁻¹ * ∑ p : Equiv.Perm (Fin m), B V p) ∂ν := hreplace
    _ = ∫ p : Equiv.Perm (Fin m), ∫ V : Fin m → ℝ, B V p ∂ν ∂U := houter

private def postcompEquiv {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Equiv.Perm (Fin m)) where
  toFun p := p.trans τ
  invFun p := p.trans τ.symm
  left_inv p := by
    apply Equiv.ext
    intro x
    simp [Equiv.trans_apply]
  right_inv p := by
    apply Equiv.ext
    intro x
    simp [Equiv.trans_apply]

private lemma exists_perm_maps_pair {m : ℕ} {a b i j : Fin m} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ τ : Equiv.Perm (Fin m), τ a = i ∧ τ b = j := by
  let f : Fin 2 → Fin m := fun t => if t.val = 0 then a else b
  let g : Fin 2 → Fin m := fun t => if t.val = 0 then i else j
  have hf : Function.Injective f := by
    intro t1 t2 h
    fin_cases t1 <;> fin_cases t2 <;> simp_all [f]
  have hg : Function.Injective g := by
    intro t1 t2 h
    fin_cases t1 <;> fin_cases t2 <;> simp_all [g]
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨τ, by simpa [f, g] using hτ 0, by simpa [f, g] using hτ 1⟩

private lemma sum_offdiag_eq_sq_sub_sum_sq {m : ℕ} (y : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else y i * y j))
      = (∑ i : Fin m, y i) ^ 2 - ∑ i : Fin m, y i ^ 2 := by
  have hfull : (∑ i : Fin m, y i) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, y i * y j := by
    rw [sq, Fintype.sum_mul_sum]
  rw [hfull]
  have hsplit : ∀ i : Fin m,
      (∑ j : Fin m, (if i = j then (0 : ℝ) else y i * y j))
        = (∑ j : Fin m, y i * y j) - y i ^ 2 := by
    intro i
    have hsub : (∑ j : Fin m, (if i = j then (0 : ℝ) else y i * y j))
        = ∑ j : Fin m, (y i * y j - if i = j then y i * y j else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j <;> simp [h]
    rw [hsub, Finset.sum_sub_distrib]
    have hdiag : (∑ j : Fin m, (if i = j then y i * y j else (0 : ℝ))) = y i ^ 2 := by
      simp [Finset.sum_ite_eq, sq]
    rw [hdiag]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib]

private lemma sum_filter_ite_eq {α : Type*} [DecidableEq α] (A : Finset α) (D O : ℝ) :
    (∑ i ∈ A, ∑ l ∈ A, (if i = l then D else O))
      = (A.card : ℝ) * D + (A.card : ℝ) * ((A.card : ℝ) - 1) * O := by
  have hinner : ∀ i ∈ A, (∑ l ∈ A, (if i = l then D else O)) =
      D + ((A.card : ℝ) - 1) * O := by
    intro i hi
    have hsplit := Finset.sum_erase_add (s := A) (f := fun l => if i = l then D else O) hi
    have hcard : ((A.erase i).card : ℝ) = (A.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hi]
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨i, hi⟩
      exact_mod_cast (Nat.cast_sub (by omega : 1 ≤ A.card))
    rw [← hsplit]
    have h1 : (∑ l ∈ A.erase i, (if i = l then D else O)) =
        ((A.erase i).card : ℝ) * O := by
      calc
        ∑ l ∈ A.erase i, (if i = l then D else O)
            = ∑ _l ∈ A.erase i, O := by
              apply Finset.sum_congr rfl
              intro l hl
              have hne : i ≠ l := ((Finset.mem_erase.mp hl).1).symm
              simp [hne]
        _ = ((A.erase i).card : ℝ) * O := by
              rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, hcard]
    have hii : (if i = i then D else O) = D := by simp
    rw [hii]
    ring
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

private lemma sum_perm_coord_sq {m : ℕ} (x : Fin m → ℝ) (a : Fin m) :
    (m : ℝ) * (∑ p : Equiv.Perm (Fin m), x (p a) ^ 2) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ i, x i ^ 2 := by
  let d (a : Fin m) := ∑ p : Equiv.Perm (Fin m), x (p a) ^ 2
  have hconst (a b : Fin m) : d a = d b := by
    by_cases hab : a = b
    · subst b; rfl
    · apply Fintype.sum_equiv (precompEquiv (Equiv.swap a b))
      intro p
      simp [precompEquiv, Equiv.trans_apply, Equiv.swap_apply_right]
  calc
    (m : ℝ) * d a = ∑ b : Fin m, d a := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ b : Fin m, d b := by
      apply Finset.sum_congr rfl
      intro b _
      exact hconst a b
    _ = ∑ p : Equiv.Perm (Fin m), ∑ b : Fin m, x (p b) ^ 2 := by
      dsimp only [d]
      rw [Finset.sum_comm]
    _ = ∑ p : Equiv.Perm (Fin m), ∑ i : Fin m, x i ^ 2 := by
      apply Finset.sum_congr rfl
      intro p _
      exact Equiv.sum_comp p (fun i => x i ^ 2)
    _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ i, x i ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]

private lemma sum_perm_coord_mul {m : ℕ} (x : Fin m → ℝ) {a b : Fin m} (hab : a ≠ b) :
    ((m : ℝ) * ((m : ℝ) - 1)) * (∑ p : Equiv.Perm (Fin m), x (p a) * x (p b)) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        ((∑ i, x i) ^ 2 - ∑ i, x i ^ 2) := by
  classical
  let P := Equiv.Perm (Fin m)
  let c : ℕ := (Finset.univ.filter (fun p : P => p a = a ∧ p b = b)).card
  have hfib : ∀ i j : Fin m, i ≠ j →
      (Finset.univ.filter (fun p : P => p a = i ∧ p b = j)).card = c := by
    intro i j hij
    obtain ⟨τ, hτa, hτb⟩ := exists_perm_maps_pair hab hij
    have hcard : (Finset.univ.filter (fun p : P => p a = a ∧ p b = b)).card =
        (Finset.univ.filter (fun p : P => p a = i ∧ p b = j)).card := by
      refine Finset.card_bij (fun p _ => (postcompEquiv τ) p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        constructor
        · calc ((postcompEquiv τ) p) a = τ (p a) := by
                simp [postcompEquiv, Equiv.trans_apply]
            _ = i := by rw [hp.1, hτa]
        · calc ((postcompEquiv τ) p) b = τ (p b) := by
                simp [postcompEquiv, Equiv.trans_apply]
            _ = j := by rw [hp.2, hτb]
      · intro p1 _ p2 _ h
        apply Equiv.ext
        intro x
        have hx := congrArg (fun q : Equiv.Perm (Fin m) => q x) h
        simpa [postcompEquiv, Equiv.trans_apply] using τ.injective hx
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(postcompEquiv τ.symm) q, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · calc ((postcompEquiv τ.symm) q) a = τ.symm (q a) := by
                  simp [postcompEquiv, Equiv.trans_apply]
              _ = τ.symm i := by rw [hq.1]
              _ = a := by rw [← hτa, Equiv.symm_apply_apply]
          · calc ((postcompEquiv τ.symm) q) b = τ.symm (q b) := by
                  simp [postcompEquiv, Equiv.trans_apply]
              _ = τ.symm j := by rw [hq.2]
              _ = b := by rw [← hτb, Equiv.symm_apply_apply]
        · apply Equiv.ext
          intro x
          simp [postcompEquiv, Equiv.trans_apply]
    dsimp only [c]
    rw [hcard]
  have hempty (i : Fin m) :
      Finset.univ.filter (fun p : P => (p a, p b) = (i, i)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hp
    simp only [Prod.mk.injEq] at hp
    exact hab (p.injective (hp.1.trans hp.2.symm))
  have hfilter_eq (i j : Fin m) :
      Finset.univ.filter (fun p : P => (p a, p b) = (i, j)) =
        Finset.univ.filter (fun p : P => p a = i ∧ p b = j) := by
    ext p
    simp [Prod.mk.injEq]
  have hsum : (∑ p : P, x (p a) * x (p b)) =
      (c : ℝ) * ((∑ i, x i) ^ 2 - ∑ i, x i ^ 2) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset P) (fun p : P => (p a, p b))
      (fun p => x (p a) * x (p b))]
    rw [Fintype.sum_prod_type]
    have hinner (i j : Fin m) :
        (∑ p ∈ Finset.univ.filter (fun p : P => (p a, p b) = (i, j)),
            x (p a) * x (p b))
          = if i = j then 0 else (c : ℝ) * (x i * x j) := by
      by_cases hij : i = j
      · subst j
        simp only [ite_true]
        rw [hempty i]
        simp
      · simp only [ite_eq_right hij]
        have hterm : ∀ p ∈ Finset.univ.filter (fun p : P => (p a, p b) = (i, j)),
            x (p a) * x (p b) = x i * x j := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp
          rw [hp.1, hp.2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        congr 2
        rw [hfilter_eq i j, hfib i j hij]
    simp_rw [hinner]
    have hoff := sum_offdiag_eq_sq_sub_sum_sq x
    calc
      ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else (c : ℝ) * (x i * x j))
          = ∑ i : Fin m, ∑ j : Fin m,
              (c : ℝ) * (if i = j then (0 : ℝ) else x i * x j) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            by_cases h : i = j <;> simp [h]
      _ = (c : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
              (if i = j then (0 : ℝ) else x i * x j) := by
            simp_rw [← Finset.mul_sum]
      _ = (c : ℝ) * ((∑ i, x i) ^ 2 - ∑ i, x i ^ 2) := by rw [hoff]
  have hN : (Fintype.card P : ℝ) = (c : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) := by
    have hcard0 : (Fintype.card P : ℝ) =
        ∑ y : Fin m × Fin m, ((Finset.univ.filter
          (fun p : P => (p a, p b) = y)).card : ℝ) := by
      have hc := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset P))
        (t := (Finset.univ : Finset (Fin m × Fin m)))
        (f := fun p : P => (p a, p b)) (by intro p _; exact Finset.mem_univ _)
      simpa using congrArg (fun n : ℕ => (n : ℝ)) hc
    rw [hcard0, Fintype.sum_prod_type]
    have hinner (i j : Fin m) :
        ((Finset.univ.filter (fun p : P => (p a, p b) = (i, j))).card : ℝ) =
          if i = j then 0 else (c : ℝ) := by
      by_cases hij : i = j
      · subst j
        simp only [ite_true]
        rw [hempty i]
        simp
      · simp only [ite_eq_right hij]
        rw [hfilter_eq i j, hfib i j hij]
    simp_rw [hinner]
    calc
      ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else (c : ℝ))
          = ∑ i : Fin m, ∑ j : Fin m,
              (c : ℝ) * (if i = j then (0 : ℝ) else (1 : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            by_cases h : i = j <;> simp [h]
      _ = (c : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
              (if i = j then (0 : ℝ) else (1 : ℝ)) := by
            simp_rw [← Finset.mul_sum]
      _ = (c : ℝ) * ((∑ i : Fin m, (1 : ℝ)) ^ 2 - ∑ i : Fin m, (1 : ℝ) ^ 2) := by
            have h := sum_offdiag_eq_sq_sub_sum_sq (fun _ : Fin m => (1 : ℝ))
            simpa [one_mul] using congrArg (fun z => (c : ℝ) * z) h
      _ = (c : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              one_pow, mul_one]
            ring
  calc
    ((m : ℝ) * ((m : ℝ) - 1)) * (∑ p : P, x (p a) * x (p b))
        = ((m : ℝ) * ((m : ℝ) - 1)) *
            ((c : ℝ) * ((∑ i, x i) ^ 2 - ∑ i, x i ^ 2)) := by rw [hsum]
    _ = ((c : ℝ) * ((m : ℝ) * ((m : ℝ) - 1))) *
            ((∑ i, x i) ^ 2 - ∑ i, x i ^ 2) := by ring
    _ = (Fintype.card P : ℝ) * ((∑ i, x i) ^ 2 - ∑ i, x i ^ 2) := by rw [← hN]

private lemma card_fin_lt {m j : ℕ} (hj : j ≤ m) :
    (Finset.univ.filter (fun i : Fin m => i.val < j)).card = j := by
  have hc : (Finset.univ : Finset (Fin j)).card =
      (Finset.univ.filter (fun i : Fin m => i.val < j)).card := by
    refine Finset.card_bij (fun a _ => (⟨a.val, a.isLt.trans_le hj⟩ : Fin m)) ?_ ?_ ?_
    · intro a _
      simp
    · intro a1 _ a2 _ h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hc' : j = (Finset.univ.filter (fun i : Fin m => i.val < j)).card := by simpa using hc
  exact hc'.symm

private lemma permAvg_interval_prefix_diff_sq_le {m : ℕ} (hm : 2 ≤ m) {K : ℝ}
    {x : Fin m → ℝ} (hsum : |∑ i, x i| ≤ K) (henergy : ∑ i, x i ^ 2 ≤ K)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) :
    (∑ p : Equiv.Perm (Fin m),
        (BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p b -
          BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p a) ^ 2) /
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
      ≤ (((b - a : ℕ) : ℝ) / (m : ℝ)) * (K + K ^ 2) := by
  classical
  let P := Equiv.Perm (Fin m)
  let A : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => a ≤ i.val ∧ i.val < b)
  let dR : ℝ := ((b - a : ℕ) : ℝ)
  let Q : ℝ := ∑ i : Fin m, x i ^ 2
  let S : ℝ := ∑ i : Fin m, x i
  let Ncard : ℝ := (Fintype.card P : ℝ)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm1 : (1 : ℕ) < m := by omega
    have hm1' : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hNpos : 0 < Ncard := by
    dsimp only [Ncard]
    exact_mod_cast (Fintype.card_pos (α := P))
  have hcardA : A.card = b - a := by
    let Sa : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.val < a)
    let Sb : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.val < b)
    have hsub : Sa ⊆ Sb := by
      intro i hi
      simp only [Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    have hdiffset : Sb \ Sa = A := by
      ext i
      simp only [Sb, Sa, A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hcard := Finset.card_sdiff_of_subset hsub
    rw [hdiffset, card_fin_lt hb, card_fin_lt (le_trans hab hb)] at hcard
    omega
  let Sa : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.val < a)
  let Sb : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.val < b)
  have hsub : Sa ⊆ Sb := by
    intro i hi
    simp only [Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hdiffset : Sb \ Sa = A := by
    ext i
    simp only [Sb, Sa, A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdiff (p : P) :
      BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p b -
        BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p a
        = ∑ i ∈ A, x (p i) := by
    unfold BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix
    have hsplit := Finset.sum_sdiff (s₁ := Sa) (s₂ := Sb) hsub (f := fun i => x (p i))
    rw [hdiffset] at hsplit
    linarith
  have hsq (p : P) :
      (BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p b -
        BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p a) ^ 2
        = ∑ i ∈ A, ∑ l ∈ A, x (p i) * x (p l) := by
    rw [hdiff p, sq, Finset.sum_mul_sum]
  have hexpand :
      (∑ p : P, (BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p b -
        BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p a) ^ 2)
        = ∑ i ∈ A, ∑ l ∈ A, ∑ p : P, x (p i) * x (p l) := by
    simp_rw [hsq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  have hinner (i l : Fin m) :
      (∑ p : P, x (p i) * x (p l)) =
        if i = l then Ncard * Q / (m : ℝ)
        else Ncard * (S ^ 2 - Q) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    by_cases hil : i = l
    · subst l
      simp only [ite_true]
      have h := sum_perm_coord_sq x i
      rw [eq_div_iff hmR.ne']
      simpa [Ncard, Q, mul_comm, pow_two] using h
    · simp only [ite_eq_right hil]
      have h := sum_perm_coord_mul x hil
      have hden : ((m : ℝ) * ((m : ℝ) - 1)) ≠ 0 :=
        mul_ne_zero hmR.ne' hm1R.ne'
      rw [eq_div_iff hden]
      simpa [Ncard, Q, S, mul_comm, mul_left_comm, mul_assoc] using h
  have hformula :
      (∑ p : P, (BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p b -
        BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p a) ^ 2)
        = Ncard * ((dR / (m : ℝ)) * Q +
            (dR * (dR - 1) / ((m : ℝ) * ((m : ℝ) - 1))) * (S ^ 2 - Q)) := by
    rw [hexpand]
    have h1 : (∑ i ∈ A, ∑ l ∈ A, ∑ p : P, x (p i) * x (p l))
        = ∑ i ∈ A, ∑ l ∈ A,
            (if i = l then Ncard * Q / (m : ℝ)
              else Ncard * (S ^ 2 - Q) / ((m : ℝ) * ((m : ℝ) - 1))) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      exact hinner i l
    rw [h1]
    have hA := sum_filter_ite_eq A (Ncard * Q / (m : ℝ))
      (Ncard * (S ^ 2 - Q) / ((m : ℝ) * ((m : ℝ) - 1)))
    rw [hA, hcardA]
    have hden : ((m : ℝ) * ((m : ℝ) - 1)) ≠ 0 := mul_ne_zero hmR.ne' hm1R.ne'
    field_simp [hmR.ne', hden]
    ring
  have hd0 : 0 ≤ dR := by dsimp only [dR]; positivity
  have hd_le : dR ≤ (m : ℝ) := by
    dsimp only [dR]
    exact_mod_cast (by omega : b - a ≤ m)
  have hc_nonneg : 0 ≤ dR * (dR - 1) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    apply div_nonneg
    · rcases Nat.eq_zero_or_pos (b - a) with hd | hd
      · simp [dR, hd]
      · have hd1 : (1 : ℝ) ≤ dR := by
          dsimp only [dR]
          exact_mod_cast hd
        nlinarith
    · positivity
  have hc_le : dR * (dR - 1) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ dR / (m : ℝ) := by
    have hdenpos : 0 < (m : ℝ) * ((m : ℝ) - 1) := mul_pos hmR hm1R
    rw [div_le_div_iff₀ hdenpos hmR]
    nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd_le)]
  have hQnonneg : 0 ≤ Q := by
    dsimp only [Q]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hS2K : S ^ 2 ≤ K ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg S) hsum 2
    simpa [sq_abs] using h
  have hbound : (dR / (m : ℝ)) * Q +
      (dR * (dR - 1) / ((m : ℝ) * ((m : ℝ) - 1))) * (S ^ 2 - Q)
      ≤ (dR / (m : ℝ)) * (K + K ^ 2) := by
    have hb1 : (dR / (m : ℝ)) * Q ≤ (dR / (m : ℝ)) * K :=
      mul_le_mul_of_nonneg_left henergy (div_nonneg hd0 hmR.le)
    have hSQ : S ^ 2 - Q ≤ K ^ 2 := by linarith
    have hb2 : (dR * (dR - 1) / ((m : ℝ) * ((m : ℝ) - 1))) * (S ^ 2 - Q)
        ≤ (dR / (m : ℝ)) * K ^ 2 := by
      calc
        (dR * (dR - 1) / ((m : ℝ) * ((m : ℝ) - 1))) * (S ^ 2 - Q)
            ≤ (dR * (dR - 1) / ((m : ℝ) * ((m : ℝ) - 1))) * K ^ 2 :=
              mul_le_mul_of_nonneg_left hSQ hc_nonneg
        _ ≤ (dR / (m : ℝ)) * K ^ 2 :=
              mul_le_mul_of_nonneg_right hc_le (sq_nonneg K)
    calc
      (dR / (m : ℝ)) * Q +
          (dR * (dR - 1) / ((m : ℝ) * ((m : ℝ) - 1))) * (S ^ 2 - Q)
          ≤ (dR / (m : ℝ)) * K + (dR / (m : ℝ)) * K ^ 2 := add_le_add hb1 hb2
      _ = (dR / (m : ℝ)) * (K + K ^ 2) := by ring
  rw [hformula]
  rw [mul_div_cancel_left₀ _ hNpos.ne']
  calc
    (dR / (m : ℝ)) * Q +
        (dR * (dR - 1) / ((m : ℝ) * ((m : ℝ) - 1))) * (S ^ 2 - Q)
        ≤ (dR / (m : ℝ)) * (K + K ^ 2) := hbound

private def markInd (t v : ℝ) : ℝ := if v ≤ t then 1 else 0

private lemma measurable_markInd (t : ℝ) : Measurable (markInd t) := by
  unfold markInd
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

private lemma markInd_memLp (t : ℝ) :
    MemLp (markInd t) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
  refine MemLp.of_bound (measurable_markInd t).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun v => ?_)
  unfold markInd
  by_cases h : v ≤ t <;> simp [h]

private lemma integral_markInd {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ v, markInd t v ∂(volume.restrict (Ioc (0 : ℝ) 1)) = t := by
  let s : Set ℝ := {v | v ≤ t}
  have hs : MeasurableSet s := measurableSet_Iic
  have hfun : markInd t = s.indicator (fun _ => (1 : ℝ)) := by
    funext v
    unfold markInd
    by_cases hv : v ≤ t <;> simp [s, hv]
  rw [hfun]
  rw [integral_indicator_const (μ := volume.restrict (Ioc (0 : ℝ) 1)) (s := s) (e := (1 : ℝ)) hs]
  simp only [smul_eq_mul, mul_one]
  rw [measureReal_restrict_apply hs]
  have hset : s ∩ Ioc (0 : ℝ) 1 = Ioc (0 : ℝ) t := by
    ext x
    constructor
    · rintro ⟨hx, h0, h1⟩
      exact ⟨h0, hx⟩
    · rintro ⟨h0, hx⟩
      exact ⟨hx, h0, hx.trans ht1⟩
  rw [hset, Real.volume_real_Ioc]
  simp [ht0]

private lemma variance_markInd {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    variance (markInd t) (volume.restrict (Ioc (0 : ℝ) 1)) = t * (1 - t) := by
  have hX : MemLp (markInd t) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := markInd_memLp t
  rw [variance_eq_sub hX]
  have hmean : ∫ v, markInd t v ∂(volume.restrict (Ioc (0 : ℝ) 1)) = t :=
    integral_markInd ht0 ht1
  have hsq : ∫ v, markInd t v ^ 2 ∂(volume.restrict (Ioc (0 : ℝ) 1)) = t := by
    have hfun : (fun v => markInd t v ^ 2) = markInd t := by
      funext v
      unfold markInd
      by_cases h : v ≤ t <;> simp [h]
    rw [hfun, hmean]
  simp only [Pi.pow_apply]
  rw [hsq, hmean]
  ring

private def markCount {m : ℕ} (t : ℝ) (V : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, markInd t (V i)

private lemma markCount_nonneg {m : ℕ} (t : ℝ) (V : Fin m → ℝ) : 0 ≤ markCount t V := by
  unfold markCount markInd
  exact Finset.sum_nonneg (fun i _ => by by_cases h : V i ≤ t <;> simp [h])

private lemma markCount_le {m : ℕ} (t : ℝ) (V : Fin m → ℝ) : markCount t V ≤ (m : ℝ) := by
  unfold markCount markInd
  calc
    ∑ i : Fin m, (if V i ≤ t then (1 : ℝ) else 0) ≤ ∑ _i : Fin m, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : V i ≤ t <;> simp [h]
    _ = (m : ℝ) := by simp

private lemma markCount_eq_card_filter {m : ℕ} (t : ℝ) (V : Fin m → ℝ) :
    ((Finset.univ.filter (fun i : Fin m => V i ≤ t)).card : ℝ) = markCount t V := by
  unfold markCount markInd
  exact Finset.natCast_card_filter (R := ℝ) (s := (Finset.univ : Finset (Fin m)))
    (p := fun i : Fin m => V i ≤ t)

private lemma measurable_markCount {m : ℕ} (t : ℝ) :
    Measurable (fun V : Fin m → ℝ => markCount t V) := by
  unfold markCount
  apply Finset.measurable_sum
  intro i _
  exact (measurable_markInd t).comp (measurable_pi_apply i)

private lemma integral_markCount {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ V : Fin m → ℝ, markCount t V
        ∂(Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1))) = (m : ℝ) * t := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let ν : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ)
  have hint_i : ∀ i : Fin m, Integrable (fun V : Fin m → ℝ => markInd t (V i)) ν := by
    intro i
    refine Integrable.of_bound
      ((measurable_markInd t).comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun V => ?_)
    unfold markInd
    by_cases h : V i ≤ t <;> simp [h]
  have hsum_int : ∫ V : Fin m → ℝ, markCount t V ∂ν =
      ∑ i : Fin m, ∫ V : Fin m → ℝ, markInd t (V i) ∂ν := by
    unfold markCount
    rw [integral_finsetSum]
    intro i _
    exact hint_i i
  rw [hsum_int]
  have hterm : ∀ i : Fin m, ∫ V : Fin m → ℝ, markInd t (V i) ∂ν = t := by
    intro i
    have h := integral_comp_eval (μ := fun _ : Fin m => μ) (i := i)
      (f := markInd t) (measurable_markInd t).aestronglyMeasurable
    have h' : ∫ V : Fin m → ℝ, markInd t (V i) ∂ν = ∫ v, markInd t v ∂μ := by
      simpa [ν, μ] using h
    rw [h', integral_markInd ht0 ht1]
  simp_rw [hterm]
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma variance_markCount {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    variance (fun V : Fin m → ℝ => markCount t V)
        (Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1)))
      = (m : ℝ) * (t * (1 - t)) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let ν : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ)
  let X : Fin m → ℝ → ℝ := fun _ v => markInd t v
  have hmem : ∀ i : Fin m, MemLp (X i) 2 μ := fun _ => markInd_memLp t
  have hvar : variance (∑ i : Fin m, fun V : Fin m → ℝ => X i (V i)) ν =
      ∑ i : Fin m, variance (X i) μ := by
    simpa only [ν, μ] using variance_sum_pi (μ := fun _ : Fin m => μ) (X := X) hmem
  have hL : (∑ i : Fin m, fun V : Fin m → ℝ => X i (V i)) =
      fun V : Fin m → ℝ => markCount t V := by
    funext V
    simp [X, markCount]
  have heach : ∀ i : Fin m, variance (X i) μ = t * (1 - t) := by
    intro i
    simpa [X, μ] using variance_markInd ht0 ht1
  rw [hL] at hvar
  simp_rw [heach] at hvar
  rw [hvar]
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma integral_markCount_sub_sq {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ V : Fin m → ℝ, (markCount t V - (m : ℝ) * t) ^ 2
        ∂(Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1)))
      = (m : ℝ) * (t * (1 - t)) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let ν : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ)
  have hmean : ∫ V : Fin m → ℝ, markCount t V ∂ν = (m : ℝ) * t := by
    simpa [ν, μ] using integral_markCount (m := m) ht0 ht1
  have hvar : variance (fun V : Fin m → ℝ => markCount t V) ν
      = (m : ℝ) * (t * (1 - t)) := by
    simpa [ν, μ] using variance_markCount (m := m) ht0 ht1
  have hveq : variance (fun V : Fin m → ℝ => markCount t V) ν =
      ∫ V : Fin m → ℝ, (markCount t V - (m : ℝ) * t) ^ 2 ∂ν := by
    have h := variance_eq_integral (μ := ν)
      (X := fun V : Fin m → ℝ => markCount t V)
      (measurable_markCount (m := m) t).aemeasurable
    simpa [hmean] using h
  rw [← hveq]
  exact hvar

private lemma integral_abs_markCount_sub_le_sqrt {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ V : Fin m → ℝ, |markCount t V - (m : ℝ) * t|
        ∂(Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1)))
      ≤ Real.sqrt (m : ℝ) / 2 := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let ν : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ)
  have hD_nonneg : ∀ V : Fin m → ℝ, 0 ≤ (markCount t V - (m : ℝ) * t) ^ 2 :=
    fun V => sq_nonneg _
  have hD_meas : Measurable (fun V : Fin m → ℝ => (markCount t V - (m : ℝ) * t) ^ 2) :=
    ((measurable_markCount (m := m) t).sub_const _).pow_const 2
  have habs_le (V : Fin m → ℝ) : |markCount t V - (m : ℝ) * t| ≤ (m : ℝ) := by
    have hmt0 : 0 ≤ (m : ℝ) * t := mul_nonneg (Nat.cast_nonneg m) ht0
    have hmt_le : (m : ℝ) * t ≤ (m : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m, ht1]
    rw [abs_le]
    constructor <;> linarith [markCount_nonneg t V, markCount_le t V]
  have hbdd : ∀ V : Fin m → ℝ, ‖(markCount t V - (m : ℝ) * t) ^ 2‖ ≤ (m : ℝ) ^ 2 := by
    intro V
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (habs_le V) 2
  have hDint : Integrable (fun V : Fin m → ℝ => (markCount t V - (m : ℝ) * t) ^ 2) ν :=
    Integrable.of_bound hD_meas.aestronglyMeasurable ((m : ℝ) ^ 2)
      (Filter.Eventually.of_forall hbdd)
  have hle := integral_sqrt_le_sqrt_integral (μ := ν) hD_nonneg hDint
  have hsqrt_eq : (fun V : Fin m → ℝ => Real.sqrt ((markCount t V - (m : ℝ) * t) ^ 2))
      = fun V : Fin m → ℝ => |markCount t V - (m : ℝ) * t| := by
    funext V
    exact Real.sqrt_sq_eq_abs _
  rw [hsqrt_eq] at hle
  have hDint_eq : ∫ V : Fin m → ℝ, (markCount t V - (m : ℝ) * t) ^ 2 ∂ν
      = (m : ℝ) * (t * (1 - t)) := by
    simpa [ν, μ] using integral_markCount_sub_sq (m := m) ht0 ht1
  rw [hDint_eq] at hle
  have htsq : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hmul_le : (m : ℝ) * (t * (1 - t)) ≤ (m : ℝ) * (1 / 4) :=
    mul_le_mul_of_nonneg_left htsq (Nat.cast_nonneg m)
  have hsqrt_le : Real.sqrt ((m : ℝ) * (t * (1 - t))) ≤
      Real.sqrt ((m : ℝ) * (1 / 4)) :=
    Real.sqrt_le_sqrt hmul_le
  refine hle.trans (hsqrt_le.trans ?_)
  rw [show (m : ℝ) * (1 / 4) = (m : ℝ) / (2 ^ 2) by ring]
  rw [Real.sqrt_div (Nat.cast_nonneg m) (2 ^ 2)]
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private lemma integral_abs_markCount_sub_floor_le {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ V : Fin m → ℝ, |markCount t V - (⌊(m : ℝ) * t⌋₊ : ℝ)|
        ∂(Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1)))
      ≤ Real.sqrt (m : ℝ) / 2 + 1 := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let ν : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ)
  let k : ℕ := ⌊(m : ℝ) * t⌋₊
  have hmt0 : 0 ≤ (m : ℝ) * t := mul_nonneg (Nat.cast_nonneg m) ht0
  have hk_le : (k : ℝ) ≤ (m : ℝ) * t := by
    simpa [k] using Nat.floor_le hmt0
  have hx_lt : (m : ℝ) * t < (k : ℝ) + 1 := by
    simpa [k] using Nat.lt_floor_add_one ((m : ℝ) * t)
  have hdiff_le : |(m : ℝ) * t - (k : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hmt_le : (m : ℝ) * t ≤ (m : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m, ht1]
  have hk_le_m : (k : ℝ) ≤ (m : ℝ) := le_trans hk_le hmt_le
  have hk_nonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have habs1 (V : Fin m → ℝ) : |markCount t V - (k : ℝ)| ≤ (m : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [markCount_nonneg t V, markCount_le t V, hk_nonneg, hk_le_m]
  have habs2 (V : Fin m → ℝ) : |markCount t V - (m : ℝ) * t| ≤ (m : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [markCount_nonneg t V, markCount_le t V, hmt0, hmt_le]
  have hmeas1 : Measurable (fun V : Fin m → ℝ => |markCount t V - (k : ℝ)|) :=
    continuous_abs.measurable.comp ((measurable_markCount (m := m) t).sub_const _)
  have hmeas2 : Measurable (fun V : Fin m → ℝ => |markCount t V - (m : ℝ) * t|) :=
    continuous_abs.measurable.comp ((measurable_markCount (m := m) t).sub_const _)
  have hint1 : Integrable (fun V : Fin m → ℝ => |markCount t V - (k : ℝ)|) ν := by
    refine Integrable.of_bound hmeas1.aestronglyMeasurable (m : ℝ)
      (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact habs1 V
  have hint2 : Integrable (fun V : Fin m → ℝ => |markCount t V - (m : ℝ) * t|) ν := by
    refine Integrable.of_bound hmeas2.aestronglyMeasurable (m : ℝ)
      (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact habs2 V
  have hconst : Integrable (fun _ : Fin m → ℝ => (1 : ℝ)) ν := integrable_const 1
  have hle_abs (V : Fin m → ℝ) : |markCount t V - (k : ℝ)|
      ≤ |markCount t V - (m : ℝ) * t| + 1 := by
    calc
      |markCount t V - (k : ℝ)|
          = |(markCount t V - (m : ℝ) * t) + ((m : ℝ) * t - (k : ℝ))| := by
              congr 1
              ring
      _ ≤ |markCount t V - (m : ℝ) * t| + |(m : ℝ) * t - (k : ℝ)| := abs_add_le _ _
      _ ≤ |markCount t V - (m : ℝ) * t| + 1 := by linarith
  have hle_int := integral_mono hint1 (hint2.add hconst) hle_abs
  simp only [Pi.add_apply] at hle_int
  have hsum_int : ∫ V : Fin m → ℝ, (|markCount t V - (m : ℝ) * t| + 1) ∂ν
      = (∫ V : Fin m → ℝ, |markCount t V - (m : ℝ) * t| ∂ν) + 1 := by
    rw [integral_add hint2 hconst, integral_const]
    simp
  rw [hsum_int] at hle_int
  have hbase : ∫ V : Fin m → ℝ, |markCount t V - (m : ℝ) * t| ∂ν
      ≤ Real.sqrt (m : ℝ) / 2 := by
    simpa [ν, μ] using integral_abs_markCount_sub_le_sqrt (m := m) ht0 ht1
  have hcombined : ∫ V : Fin m → ℝ, |markCount t V - (k : ℝ)| ∂ν
      ≤ Real.sqrt (m : ℝ) / 2 + 1 := by
    linarith
  simpa only [ν, μ, k] using hcombined

private lemma nat_max_sub_min_cast_eq_abs (a b : ℕ) :
    ((max a b - min a b : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    have h' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith), Nat.cast_sub h]
    ring
  · rw [min_eq_right h, max_eq_left h]
    have h' : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith), Nat.cast_sub h]

private lemma abs_shuffledPrefix_le_sqrt {m : ℕ} {K : ℝ} {x : Fin m → ℝ}
    (henergy : ∑ i, x i ^ 2 ≤ K) (p : Equiv.Perm (Fin m)) (j : ℕ) :
    |BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p j|
      ≤ Real.sqrt ((m : ℝ) * K) := by
  have hsub : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j), |x (p i)|)
      ≤ ∑ i : Fin m, |x i| := by
    calc
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j), |x (p i)|
          ≤ ∑ i : Fin m, |x (p i)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => abs_nonneg _)
      _ = ∑ i : Fin m, |x i| := Equiv.sum_comp p (fun i => |x i|)
  have hCS : (∑ i : Fin m, |x i|) ^ 2 ≤ (m : ℝ) * ∑ i, x i ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
      (f := fun i => |x i|)
    simpa [sq_abs] using h
  have hle_sq :
      |BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p j| ^ 2 ≤ (m : ℝ) * K := by
    unfold BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix
    calc
      |∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j), x (p i)| ^ 2
          ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j), |x (p i)|) ^ 2 := by
            exact pow_le_pow_left₀ (abs_nonneg _)
              (Finset.abs_sum_le_sum_abs _ _) 2
      _ ≤ (∑ i : Fin m, |x i|) ^ 2 :=
            pow_le_pow_left₀
              (Finset.sum_nonneg (fun i _ => abs_nonneg (x (p i)))) hsub 2
      _ ≤ (m : ℝ) * ∑ i, x i ^ 2 := hCS
      _ ≤ (m : ℝ) * K := mul_le_mul_of_nonneg_left henergy (Nat.cast_nonneg m)
  exact Real.le_sqrt_of_sq_le hle_sq

private lemma abs_shuffledPrefix_sub_le {m : ℕ} {K : ℝ} {x : Fin m → ℝ}
    (henergy : ∑ i, x i ^ 2 ≤ K) (p : Equiv.Perm (Fin m)) (a b : ℕ) :
    |BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p a -
        BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p b|
      ≤ 2 * Real.sqrt ((m : ℝ) * K) := by
  calc
    |BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p a -
        BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p b|
        ≤ |BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p a| +
            |BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p b| := by
          simpa [sub_eq_add_neg] using
            abs_add_le (BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p a)
              (-(BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p b))
    _ ≤ Real.sqrt ((m : ℝ) * K) + Real.sqrt ((m : ℝ) * K) := by
          have h1 := abs_shuffledPrefix_le_sqrt (m := m) henergy p a
          have h2 := abs_shuffledPrefix_le_sqrt (m := m) henergy p b
          linarith
    _ = 2 * Real.sqrt ((m : ℝ) * K) := by ring

private lemma integral_abs_shuffledPrefix_diff_le {m : ℕ} (hm : 2 ≤ m) {K : ℝ} (hK : 0 ≤ K)
    {x : Fin m → ℝ} (hsum : |∑ i, x i| ≤ K) (henergy : ∑ i, x i ^ 2 ≤ K)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ p : Equiv.Perm (Fin m),
      ∫ V : Fin m → ℝ,
        |BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (⌊(m : ℝ) * t⌋₊) -
          BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p
            ((Finset.univ.filter (fun i : Fin m => V i ≤ t)).card)|
        ∂(Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1)))
      ∂(uniformOn (univ : Set (Equiv.Perm (Fin m))))
    ≤ Real.sqrt ((K + K ^ 2) * (Real.sqrt (m : ℝ) / 2 + 1) / (m : ℝ)) := by
  classical
  let P := Equiv.Perm (Fin m)
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let ν : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ)
  let U : Measure P := uniformOn (univ : Set P)
  let k : ℕ := ⌊(m : ℝ) * t⌋₊
  let N : (Fin m → ℝ) → ℕ := fun V =>
    (Finset.univ.filter (fun i : Fin m => V i ≤ t)).card
  let F : P → (Fin m → ℝ) → ℝ := fun p V =>
    BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p k -
      BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (N V)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmt0 : 0 ≤ (m : ℝ) * t := mul_nonneg (Nat.cast_nonneg m) ht0
  have hmt_le : (m : ℝ) * t ≤ (m : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) m, ht1]
  have hk_le : k ≤ m := by
    dsimp only [k]
    exact Nat.floor_le_of_le hmt_le
  have hN_le : ∀ V : Fin m → ℝ, N V ≤ m := by
    intro V
    dsimp only [N]
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m))
      (fun i : Fin m => V i ≤ t)
  have hslice : ∀ p : P, Measurable (fun V : Fin m → ℝ => F p V) := by
    intro p
    dsimp only [F]
    exact Measurable.sub measurable_const (measurable_shuffledPrefix_card x p t)
  have hFmeas : Measurable (Function.uncurry F) :=
    measurable_from_prod_countable_right (fun p => hslice p)
  have hHmeas : Measurable (fun z : P × (Fin m → ℝ) => |F z.1 z.2|) :=
    continuous_abs.measurable.comp hFmeas
  have hDmeas : Measurable (fun z : P × (Fin m → ℝ) => (F z.1 z.2) ^ 2) :=
    hFmeas.pow_const 2
  have hF_bound (p : P) (V : Fin m → ℝ) : |F p V| ≤ 2 * Real.sqrt ((m : ℝ) * K) := by
    dsimp only [F]
    calc
      |BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p k -
          BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (N V)|
          ≤ |BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p k| +
              |BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (N V)| := by
            simpa [sub_eq_add_neg] using
              abs_add_le (BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p k)
                (-(BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (N V)))
      _ ≤ Real.sqrt ((m : ℝ) * K) + Real.sqrt ((m : ℝ) * K) := by
            have h1 := abs_shuffledPrefix_le_sqrt (m := m) henergy p k
            have h2 := abs_shuffledPrefix_le_sqrt (m := m) henergy p (N V)
            linarith
      _ = 2 * Real.sqrt ((m : ℝ) * K) := by ring
  have hHint : Integrable (fun z : P × (Fin m → ℝ) => |F z.1 z.2|) (U.prod ν) := by
    refine Integrable.of_bound hHmeas.aestronglyMeasurable
      (2 * Real.sqrt ((m : ℝ) * K)) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact hF_bound z.1 z.2
  have hDint : Integrable (fun z : P × (Fin m → ℝ) => (F z.1 z.2) ^ 2) (U.prod ν) := by
    refine Integrable.of_bound hDmeas.aestronglyMeasurable
      ((2 * Real.sqrt ((m : ℝ) * K)) ^ 2) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (abs_nonneg (F z.1 z.2)) (hF_bound z.1 z.2) 2
    simpa [sq_abs] using h
  have hJprod : ∫ p : P, ∫ V : Fin m → ℝ, |F p V| ∂ν ∂U
      = ∫ z : P × (Fin m → ℝ), |F z.1 z.2| ∂(U.prod ν) := by
    exact integral_integral (μ := U) (ν := ν) (f := fun p V => |F p V|)
      (by simpa [Function.uncurry_def] using hHint)
  have hsqrt_le := integral_sqrt_le_sqrt_integral (μ := U.prod ν)
    (D := fun z : P × (Fin m → ℝ) => (F z.1 z.2) ^ 2) (fun z => sq_nonneg _) hDint
  have hHsq : (fun z : P × (Fin m → ℝ) => Real.sqrt ((F z.1 z.2) ^ 2))
      = fun z : P × (Fin m → ℝ) => |F z.1 z.2| := by
    funext z
    exact Real.sqrt_sq_eq_abs _
  rw [hHsq] at hsqrt_le
  have hDprod : ∫ z : P × (Fin m → ℝ), (F z.1 z.2) ^ 2 ∂(U.prod ν)
      = ∫ p : P, ∫ V : Fin m → ℝ, (F p V) ^ 2 ∂ν ∂U := by
    symm
    exact integral_integral (μ := U) (ν := ν) (f := fun p V => (F p V) ^ 2)
      (by simpa [Function.uncurry_def] using hDint)
  have hDswap : ∫ p : P, ∫ V : Fin m → ℝ, (F p V) ^ 2 ∂ν ∂U
      = ∫ V : Fin m → ℝ, ∫ p : P, (F p V) ^ 2 ∂U ∂ν := by
    exact integral_integral_swap (μ := U) (ν := ν) (f := fun p V => (F p V) ^ 2)
      (by simpa [Function.uncurry_def] using hDint)
  have hinner_bound (V : Fin m → ℝ) :
      ∫ p : P, (F p V) ^ 2 ∂U
        ≤ ((K + K ^ 2) / (m : ℝ)) * |(N V : ℝ) - (k : ℝ)| := by
    have hu := integral_uniformOn_perm_real (m := m) (f := fun p : P => (F p V) ^ 2)
    have hL : ∫ p : P, (F p V) ^ 2 ∂U
        = (∑ p : P, (F p V) ^ 2) / (Fintype.card P : ℝ) := by
      simpa [U, P] using hu
    rw [hL]
    rcases le_total (N V) k with hNk | hkN
    · have h := permAvg_interval_prefix_diff_sq_le (m := m) hm hsum henergy hNk hk_le
      have hcast : ((k - N V : ℕ) : ℝ) = |(N V : ℝ) - (k : ℝ)| := by
        have hc := nat_max_sub_min_cast_eq_abs (N V) k
        rw [min_eq_left hNk, max_eq_right hNk] at hc
        exact hc
      have h' : (∑ p : P, (F p V) ^ 2) / (Fintype.card P : ℝ)
          ≤ ((k - N V : ℕ) : ℝ) / (m : ℝ) * (K + K ^ 2) := by
        simpa [F, P, N] using h
      refine h'.trans ?_
      rw [hcast]
      ring_nf
      exact le_rfl
    · have h := permAvg_interval_prefix_diff_sq_le (m := m) hm hsum henergy hkN (hN_le V)
      have hcast : ((N V - k : ℕ) : ℝ) = |(N V : ℝ) - (k : ℝ)| := by
        have hc := nat_max_sub_min_cast_eq_abs (N V) k
        rw [min_eq_right hkN, max_eq_left hkN] at hc
        exact hc
      have hsq : ∀ p : P,
          (F p V) ^ 2 =
            (BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (N V) -
              BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p k) ^ 2 := by
        intro p
        dsimp only [F]
        ring
      have h' : (∑ p : P, (F p V) ^ 2) / (Fintype.card P : ℝ)
          ≤ ((N V - k : ℕ) : ℝ) / (m : ℝ) * (K + K ^ 2) := by
        simp_rw [hsq]
        simpa [P, N] using h
      refine h'.trans ?_
      rw [hcast]
      ring_nf
      exact le_rfl
  have hNk_meas : Measurable (fun V : Fin m → ℝ => |(N V : ℝ) - (k : ℝ)|) := by
    have hN_real_meas : Measurable (fun V : Fin m → ℝ => (N V : ℝ)) := by
      have hfunc : (fun V : Fin m → ℝ => (N V : ℝ)) = fun V => markCount t V := by
        funext V
        exact markCount_eq_card_filter t V
      rw [hfunc]
      exact measurable_markCount (m := m) t
    exact continuous_abs.measurable.comp (hN_real_meas.sub_const _)
  have hNk_int : Integrable (fun V : Fin m → ℝ => |(N V : ℝ) - (k : ℝ)|) ν := by
    refine Integrable.of_bound hNk_meas.aestronglyMeasurable (m : ℝ)
      (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    have hNle : (N V : ℝ) ≤ (m : ℝ) := by exact_mod_cast hN_le V
    have hkle : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (N V),
      Nat.cast_nonneg (α := ℝ) k]
  have hinner_int : Integrable (fun V : Fin m → ℝ => ∫ p : P, (F p V) ^ 2 ∂U) ν := by
    simpa [Function.uncurry_def] using hDint.integral_prod_right
  have hmono : ∫ V : Fin m → ℝ, ∫ p : P, (F p V) ^ 2 ∂U ∂ν
      ≤ ∫ V : Fin m → ℝ, ((K + K ^ 2) / (m : ℝ)) * |(N V : ℝ) - (k : ℝ)| ∂ν :=
    integral_mono hinner_int (hNk_int.const_mul _) hinner_bound
  rw [integral_const_mul] at hmono
  have hNk_bound : ∫ V : Fin m → ℝ, |(N V : ℝ) - (k : ℝ)| ∂ν
      ≤ Real.sqrt (m : ℝ) / 2 + 1 := by
    have hcast : (fun V : Fin m → ℝ => |(N V : ℝ) - (k : ℝ)|)
        = fun V => |markCount t V - (⌊(m : ℝ) * t⌋₊ : ℝ)| := by
      funext V
      rw [← markCount_eq_card_filter t V]
    rw [hcast]
    simpa [ν, μ] using integral_abs_markCount_sub_floor_le (m := m) ht0 ht1
  have hKK : 0 ≤ K + K ^ 2 := by nlinarith [hK, sq_nonneg K]
  have hscale : 0 ≤ (K + K ^ 2) / (m : ℝ) := div_nonneg hKK hmR.le
  have hD_le : ∫ V : Fin m → ℝ, ∫ p : P, (F p V) ^ 2 ∂U ∂ν
      ≤ ((K + K ^ 2) / (m : ℝ)) * (Real.sqrt (m : ℝ) / 2 + 1) := by
    calc
      ∫ V : Fin m → ℝ, ∫ p : P, (F p V) ^ 2 ∂U ∂ν
          ≤ ((K + K ^ 2) / (m : ℝ)) *
              ∫ V : Fin m → ℝ, |(N V : ℝ) - (k : ℝ)| ∂ν := hmono
      _ ≤ ((K + K ^ 2) / (m : ℝ)) * (Real.sqrt (m : ℝ) / 2 + 1) :=
            mul_le_mul_of_nonneg_left hNk_bound hscale
  have hstep : ∫ z : P × (Fin m → ℝ), (F z.1 z.2) ^ 2 ∂(U.prod ν)
      ≤ ((K + K ^ 2) / (m : ℝ)) * (Real.sqrt (m : ℝ) / 2 + 1) := by
    rw [hDprod, hDswap]
    exact hD_le
  have hJ_le_sqrt : ∫ p : P, ∫ V : Fin m → ℝ, |F p V| ∂ν ∂U
      ≤ Real.sqrt (((K + K ^ 2) / (m : ℝ)) * (Real.sqrt (m : ℝ) / 2 + 1)) := by
    calc
      ∫ p : P, ∫ V : Fin m → ℝ, |F p V| ∂ν ∂U
          = ∫ z : P × (Fin m → ℝ), |F z.1 z.2| ∂(U.prod ν) := hJprod
      _ ≤ Real.sqrt (∫ z : P × (Fin m → ℝ), (F z.1 z.2) ^ 2 ∂(U.prod ν)) := hsqrt_le
      _ ≤ Real.sqrt (((K + K ^ 2) / (m : ℝ)) * (Real.sqrt (m : ℝ) / 2 + 1)) :=
            Real.sqrt_le_sqrt hstep
  calc
    ∫ p : Equiv.Perm (Fin m),
      ∫ V : Fin m → ℝ,
        |BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (⌊(m : ℝ) * t⌋₊) -
          BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p
            ((Finset.univ.filter (fun i : Fin m => V i ≤ t)).card)|
        ∂(Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1)))
      ∂(uniformOn (univ : Set (Equiv.Perm (Fin m))))
        = ∫ p : P, ∫ V : Fin m → ℝ, |F p V| ∂ν ∂U := by rfl
    _ ≤ Real.sqrt (((K + K ^ 2) / (m : ℝ)) * (Real.sqrt (m : ℝ) / 2 + 1)) := hJ_le_sqrt
    _ = Real.sqrt ((K + K ^ 2) * (Real.sqrt (m : ℝ) / 2 + 1) / (m : ℝ)) := by
          congr 1
          ring

private lemma tendsto_sqrt_bound_atTop (A : ℝ) :
    Filter.Tendsto (fun m : ℕ => Real.sqrt (A * (Real.sqrt (m : ℝ) / 2 + 1) / (m : ℝ)))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / Real.sqrt (m : ℝ)) Filter.atTop (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsqrt
  have h2 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsum : Filter.Tendsto
      (fun m : ℕ => A * ((2 : ℝ)⁻¹ * (1 / Real.sqrt (m : ℝ)) + 1 / (m : ℝ)))
      Filter.atTop (nhds 0) := by
    have hinner : Filter.Tendsto
        (fun m : ℕ => (2 : ℝ)⁻¹ * (1 / Real.sqrt (m : ℝ)) + 1 / (m : ℝ))
        Filter.atTop (nhds 0) := by
      simpa using (h1.const_mul ((2 : ℝ)⁻¹)).add h2
    have hA := (tendsto_const_nhds (x := A)).mul hinner
    simpa using hA
  have heq : (fun m : ℕ => A * ((2 : ℝ)⁻¹ * (1 / Real.sqrt (m : ℝ)) + 1 / (m : ℝ)))
      = fun m : ℕ => A * (Real.sqrt (m : ℝ) / 2 + 1) / (m : ℝ) := by
    funext m
    by_cases hm : (m : ℝ) = 0
    · simp [hm]
    · have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
      have hL : (2 : ℝ)⁻¹ * (1 / Real.sqrt (m : ℝ)) + 1 / (m : ℝ)
          = (Real.sqrt (m : ℝ) / 2 + 1) / (m : ℝ) := by
        have hm' : (m : ℝ) ≠ 0 := by positivity
        field_simp [hm', hsqrt_pos.ne']
        nlinarith [hsq]
      rw [hL, mul_div_assoc]
  rw [heq] at hsum
  have hsqrt_tendsto :
      Filter.Tendsto (fun m : ℕ => Real.sqrt (A * (Real.sqrt (m : ℝ) / 2 + 1) / (m : ℝ)))
        Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsum
  simpa using hsqrt_tendsto
private lemma markLinear_eq_sum_inner {J : Type*} [Fintype J] {m : ℕ} (t : J → I) (u : J → ℝ)
    (x : Fin m → ℝ) (V : Fin m → ℝ) :
    markLinear t u x V =
      ∑ i : Fin m, x i * ∑ j, u j * (if V i ≤ (t j : ℝ) then (1 : ℝ) else 0) := by
  unfold markLinear
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma charFun_factor_eq_integral {J : Type*} [Fintype J] {m : ℕ}
    (t : J → I) (u : J → ℝ) (x : Fin m → ℝ) :
    Complex.exp ((((∑ i, x i) * ∑ j, u j * (t j : ℝ) : ℝ) : ℂ) * Complex.I) *
        ∏ i : Fin m, ∫ v in (0 : ℝ)..1,
          Complex.exp (((x i * markTest t u v : ℝ) : ℂ) * Complex.I)
      = ∫ V : Fin m → ℝ, Complex.exp (((markLinear t u x V : ℝ) : ℂ) * Complex.I)
          ∂(Measure.pi (fun _ : Fin m => volume.restrict (Ioc (0 : ℝ) 1))) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let ν : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ)
  let T : ℝ := ∑ j, u j * (t j : ℝ)
  let c : Fin m → ℂ := fun i =>
    Complex.exp (((x i * T : ℝ) : ℂ) * Complex.I)
  let g : Fin m → ℝ → ℂ := fun i v =>
    Complex.exp (((x i * markTest t u v : ℝ) : ℂ) * Complex.I)
  let h : Fin m → ℝ → ℂ := fun i v =>
    Complex.exp (((x i * ∑ j, u j * (if v ≤ (t j : ℝ) then (1 : ℝ) else 0) : ℝ) : ℂ) *
      Complex.I)
  have hTX : (∑ i : Fin m, x i) * T = ∑ i : Fin m, x i * T := by
    rw [Finset.sum_mul]
  have hc : Complex.exp ((((∑ i, x i) * T : ℝ) : ℂ) * Complex.I) = ∏ i : Fin m, c i := by
    dsimp only [c]
    rw [hTX, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  have hint : ∀ i : Fin m, ∫ v in (0 : ℝ)..1, g i v = ∫ v, g i v ∂μ := by
    intro i
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hfactor : ∀ i : Fin m, c i * ∫ v, g i v ∂μ = ∫ v, h i v ∂μ := by
    intro i
    rw [← integral_const_mul]
    congr with v
    dsimp only [c, g, h, T]
    rw [← Complex.exp_add]
    congr 1
    have hreal : x i * (∑ j, u j * (t j : ℝ)) + x i * markTest t u v =
        x i * ∑ j, u j * (if v ≤ (t j : ℝ) then (1 : ℝ) else 0) := by
      rw [← mul_add, sum_t_mul_add_markTest]
    calc
      (((x i * ∑ j, u j * (t j : ℝ) : ℝ) : ℂ) * Complex.I) +
          (((x i * markTest t u v : ℝ) : ℂ) * Complex.I)
          = (((x i * ∑ j, u j * (t j : ℝ) + x i * markTest t u v : ℝ) : ℂ) * Complex.I) := by
            push_cast
            ring
      _ = (((x i * ∑ j, u j * (if v ≤ (t j : ℝ) then (1 : ℝ) else 0) : ℝ) : ℂ) *
            Complex.I) := by rw [hreal]
  have hprod (V : Fin m → ℝ) :
      ∏ i : Fin m, h i (V i) =
        Complex.exp (((markLinear t u x V : ℝ) : ℂ) * Complex.I) := by
    dsimp only [h]
    rw [← Complex.exp_sum]
    congr 1
    rw [markLinear_eq_sum_inner]
    push_cast
    rw [Finset.sum_mul]
  have hfubini : ∏ i : Fin m, ∫ v, h i v ∂μ =
      ∫ V : Fin m → ℝ, ∏ i : Fin m, h i (V i) ∂ν := by
    simpa only [ν] using (integral_fintype_prod_eq_prod (fun i => h i) (μ := fun _ => μ)).symm
  calc
    Complex.exp ((((∑ i, x i) * ∑ j, u j * (t j : ℝ) : ℝ) : ℂ) * Complex.I) *
        ∏ i : Fin m, ∫ v in (0 : ℝ)..1,
          Complex.exp (((x i * markTest t u v : ℝ) : ℂ) * Complex.I)
        = (∏ i : Fin m, c i) * ∏ i : Fin m, ∫ v, g i v ∂μ := by
          rw [hc]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          simpa only [g] using hint i
    _ = ∏ i : Fin m, (c i * ∫ v, g i v ∂μ) := (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin m, ∫ v, h i v ∂μ := by
      apply Finset.prod_congr rfl
      intro i _
      exact hfactor i
    _ = ∫ V : Fin m → ℝ, ∏ i : Fin m, h i (V i) ∂ν := hfubini
    _ = ∫ V : Fin m → ℝ, Complex.exp (((markLinear t u x V : ℝ) : ℂ) * Complex.I) ∂ν := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hprod

/-- The characteristic function of a long uniformly permuted path at finitely many times is close to the
one obtained by giving independent uniform times to the steps. -/
theorem exists_forall_norm_charFun_permutedPath_sub_le {J : Type*} [Fintype J] (t : J → I) (u : J → ℝ)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ x : Fin m → ℝ, |∑ i, x i| ≤ K → ∑ i, x i ^ 2 ≤ K →
      ‖(∫ p, Complex.exp (((∑ j, u j * permutedPath x p (t j) : ℝ) : ℂ) * Complex.I)
            ∂(uniformOn (univ : Set (Equiv.Perm (Fin m))))) -
          Complex.exp ((((∑ i, x i) * ∑ j, u j * (t j : ℝ) : ℝ) : ℂ) * Complex.I) *
            ∏ i, ∫ v in (0 : ℝ)..1, Complex.exp (((x i * markTest t u v : ℝ) : ℂ) * Complex.I)‖ ≤ ε := by
  by_cases hK : 0 ≤ K
  · let C0 : ℝ := ∑ j : J, |u j|
    let Amax : ℝ := K + K ^ 2
    let Bnd : ℕ → ℝ := fun m =>
      C0 * Real.sqrt (Amax * (Real.sqrt (m : ℝ) / 2 + 1) / (m : ℝ))
    have hBnd_tendsto : Filter.Tendsto Bnd Filter.atTop (nhds 0) := by
      have h := (tendsto_sqrt_bound_atTop Amax).const_mul C0
      simpa [Bnd] using h
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hBnd_tendsto ε hε
    refine ⟨max N0 2, ?_⟩
    intro m hm x hsum henergy
    have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
    have hmN0 : N0 ≤ m := le_trans (le_max_left _ _) hm
    have hBnd_lt : Bnd m < ε := by
      have hnonneg : 0 ≤ Bnd m := by
        dsimp only [Bnd]
        exact mul_nonneg (Finset.sum_nonneg (fun j _ => abs_nonneg _)) (Real.sqrt_nonneg _)
      have hdist : dist (Bnd m) 0 < ε := hN0 m hmN0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
      exact hdist
    let P := Equiv.Perm (Fin m)
    let U : Measure P := uniformOn (univ : Set P)
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let ν : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => μ)
    let k : J → ℕ := fun j => ⌊(m : ℝ) * (t j : ℝ)⌋₊
    let N : (Fin m → ℝ) → J → ℕ := fun V j =>
      (Finset.univ.filter (fun i : Fin m => V i ≤ (t j : ℝ))).card
    let Sshort : P → ℝ := fun p =>
      ∑ j, u j * BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (k j)
    let Slong : P → (Fin m → ℝ) → ℝ := fun p V =>
      ∑ j, u j * BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (N V j)
    let g0 : P → ℂ := fun p =>
      Complex.exp (((Sshort p : ℝ) : ℂ) * Complex.I)
    let g1 : P → (Fin m → ℝ) → ℂ := fun p V =>
      Complex.exp (((Slong p V : ℝ) : ℂ) * Complex.I)
    let Fdiff : P → J → (Fin m → ℝ) → ℝ := fun p j V =>
      |BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (k j) -
        BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (N V j)|
    let Term : P → J → (Fin m → ℝ) → ℝ := fun p j V => |u j| * Fdiff p j V
    let SumTerm : P → (Fin m → ℝ) → ℝ := fun p V => ∑ j : J, Term p j V
    let IntFdiff : P → J → ℝ := fun p j => ∫ V : Fin m → ℝ, Fdiff p j V ∂ν
    let IntSumTerm : P → ℝ := fun p => ∫ V : Fin m → ℝ, SumTerm p V ∂ν
    have hprobν : ν.real univ = 1 := by
      rw [measureReal_def, measure_univ]
      simp
    have hprobU : U.real univ = 1 := by
      rw [measureReal_def, measure_univ]
      simp
    have hpath (p : P) (j : J) :
        permutedPath x p (t j) =
          BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (k j) := by
      simp [permutedPath, BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix, k]
    have hSshort (p : P) :
        (∑ j, u j * permutedPath x p (t j) : ℝ) = Sshort p := by
      dsimp only [Sshort]
      apply Finset.sum_congr rfl
      intro j _
      rw [hpath p j]
    have hPshort : (∫ p, Complex.exp (((∑ j, u j * permutedPath x p (t j) : ℝ) : ℂ) * Complex.I) ∂U)
        = ∫ p, g0 p ∂U := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun p => by
        dsimp only [g0]
        rw [hSshort p]
    have hPlong :
        Complex.exp ((((∑ i, x i) * ∑ j, u j * (t j : ℝ) : ℝ) : ℂ) * Complex.I) *
            ∏ i, ∫ v in (0 : ℝ)..1,
              Complex.exp (((x i * markTest t u v : ℝ) : ℂ) * Complex.I)
          = ∫ p, ∫ V : Fin m → ℝ, g1 p V ∂ν ∂U := by
      have h1 : Complex.exp ((((∑ i, x i) * ∑ j, u j * (t j : ℝ) : ℝ) : ℂ) * Complex.I) *
          ∏ i, ∫ v in (0 : ℝ)..1,
            Complex.exp (((x i * markTest t u v : ℝ) : ℂ) * Complex.I)
          = ∫ V : Fin m → ℝ, Complex.exp (((markLinear t u x V : ℝ) : ℂ) * Complex.I) ∂ν := by
        simpa [ν, μ] using charFun_factor_eq_integral (t := t) (u := u) (x := x)
      have h2 : ∫ V : Fin m → ℝ, Complex.exp (((markLinear t u x V : ℝ) : ℂ) * Complex.I) ∂ν
          = ∫ p, ∫ V : Fin m → ℝ, g1 p V ∂ν ∂U := by
        have h := integral_markLinear_eq_double (t := t) (u := u) (x := x)
        simpa [ν, μ, U, P, Slong, N, g1] using h
      exact h1.trans h2
    have hSlong_meas (p : P) : Measurable (fun V : Fin m → ℝ => Slong p V) := by
      simpa [Slong, N] using measurable_prefixStat_card t u x p
    have hg0_int : Integrable g0 U :=
      integrable_cexp_real_mul_I (Measurable.of_discrete (f := Sshort))
    have hg1_int : ∀ p : P, Integrable (g1 p) ν := fun p =>
      integrable_cexp_real_mul_I (hSlong_meas p)
    have hh1_norm : ∀ p : P, ‖∫ V : Fin m → ℝ, g1 p V ∂ν‖ ≤ 1 := by
      intro p
      have h := norm_integral_le_of_norm_le_const (μ := ν) (f := g1 p) (C := 1)
        (Filter.Eventually.of_forall fun V => by
          dsimp only [g1]
          rw [Complex.norm_exp_ofReal_mul_I])
      simpa [hprobν] using h
    have hh1_int : Integrable (fun p : P => ∫ V : Fin m → ℝ, g1 p V ∂ν) U :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (Filter.Eventually.of_forall hh1_norm)
    have hg0_norm : ∀ p : P, ‖g0 p‖ = 1 := by
      intro p
      dsimp only [g0]
      rw [Complex.norm_exp_ofReal_mul_I]
    have hFp_int : Integrable (fun p : P =>
        ‖g0 p - ∫ V : Fin m → ℝ, g1 p V ∂ν‖) U := by
      refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun p => ?_)
      calc
        ‖‖g0 p - ∫ V : Fin m → ℝ, g1 p V ∂ν‖‖
            = ‖g0 p - ∫ V : Fin m → ℝ, g1 p V ∂ν‖ := by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        _ ≤ ‖g0 p‖ + ‖∫ V : Fin m → ℝ, g1 p V ∂ν‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (le_of_eq (hg0_norm p)) (hh1_norm p)
        _ = 2 := by norm_num
    have hdiffV (p : P) : g0 p - ∫ V : Fin m → ℝ, g1 p V ∂ν =
        ∫ V : Fin m → ℝ, (g0 p - g1 p V) ∂ν := by
      have h := integral_sub (integrable_const (g0 p)) (hg1_int p)
      rw [integral_const] at h
      rw [hprobν, one_smul] at h
      exact h.symm
    have hdiff_abs_meas (p : P) (j : J) : Measurable (fun V : Fin m → ℝ => Fdiff p j V) := by
      dsimp only [Fdiff, N, k]
      exact continuous_abs.measurable.comp
        (Measurable.sub measurable_const (measurable_shuffledPrefix_card x p (t j : ℝ)))
    have hdiff_abs_bound (p : P) (j : J) (V : Fin m → ℝ) :
        Fdiff p j V ≤ 2 * Real.sqrt ((m : ℝ) * K) := by
      dsimp only [Fdiff]
      simpa [N] using
        abs_shuffledPrefix_sub_le (m := m) henergy p (k j) (N V j)
    have hdiff_abs_int (p : P) (j : J) : Integrable (fun V : Fin m → ℝ => Fdiff p j V) ν := by
      refine Integrable.of_bound (hdiff_abs_meas p j).aestronglyMeasurable
        (2 * Real.sqrt ((m : ℝ) * K)) (Filter.Eventually.of_forall fun V => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
      exact hdiff_abs_bound p j V
    have hTerm_int (p : P) (j : J) : Integrable (fun V : Fin m → ℝ => Term p j V) ν := by
      dsimp only [Term]
      exact (hdiff_abs_int p j).const_mul (|u j|)
    have hSumTerm_meas (p : P) : Measurable (fun V : Fin m → ℝ => SumTerm p V) := by
      dsimp only [SumTerm, Term]
      apply Finset.measurable_sum
      intro j _
      exact measurable_const.mul (hdiff_abs_meas p j)
    have hSumTerm_bound (p : P) (V : Fin m → ℝ) :
        ‖SumTerm p V‖ ≤ C0 * (2 * Real.sqrt ((m : ℝ) * K)) := by
      have hnonneg : 0 ≤ SumTerm p V := by
        dsimp only [SumTerm, Term]
        exact Finset.sum_nonneg (fun j _ =>
          mul_nonneg (abs_nonneg _) (abs_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      calc
        SumTerm p V ≤ ∑ j : J, |u j| * (2 * Real.sqrt ((m : ℝ) * K)) := by
          dsimp only [SumTerm, Term]
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (hdiff_abs_bound p j V) (abs_nonneg _)
        _ = (∑ j : J, |u j|) * (2 * Real.sqrt ((m : ℝ) * K)) := by
              rw [Finset.sum_mul]
        _ = C0 * (2 * Real.sqrt ((m : ℝ) * K)) := rfl
    have hSumTerm_int (p : P) : Integrable (fun V : Fin m → ℝ => SumTerm p V) ν :=
      Integrable.of_bound (hSumTerm_meas p).aestronglyMeasurable
        (C0 * (2 * Real.sqrt ((m : ℝ) * K)))
        (Filter.Eventually.of_forall (hSumTerm_bound p))
    have hIntSumTerm_int : Integrable IntSumTerm U := by
      refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
        (C0 * (2 * Real.sqrt ((m : ℝ) * K)))
        (Filter.Eventually.of_forall fun p => ?_)
      have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun V : Fin m → ℝ => SumTerm p V)
        (C := C0 * (2 * Real.sqrt ((m : ℝ) * K)))
        (Filter.Eventually.of_forall (hSumTerm_bound p))
      simpa [IntSumTerm, hprobν] using h
    have hSum_p (p : P) : ‖g0 p - ∫ V : Fin m → ℝ, g1 p V ∂ν‖ ≤ IntSumTerm p := by
      rw [hdiffV p]
      calc
        ‖∫ V : Fin m → ℝ, (g0 p - g1 p V) ∂ν‖
            ≤ ∫ V : Fin m → ℝ, ‖g0 p - g1 p V‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ V : Fin m → ℝ, SumTerm p V ∂ν := by
              apply integral_mono_of_nonneg
              · exact Filter.Eventually.of_forall (fun V => norm_nonneg _)
              · exact hSumTerm_int p
              · exact Filter.Eventually.of_forall fun V => by
                  calc
                    ‖g0 p - g1 p V‖ ≤ |Sshort p - Slong p V| := by
                      dsimp only [g0, g1]
                      exact norm_cexp_sub_le (a := Sshort p) (b := Slong p V)
                    _ ≤ ∑ j : J, |u j| * Fdiff p j V := by
                      have hrew : Sshort p - Slong p V =
                          ∑ j : J, u j * (BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (k j) -
                            BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (N V j)) := by
                        dsimp only [Sshort, Slong]
                        rw [← Finset.sum_sub_distrib]
                        apply Finset.sum_congr rfl
                        intro j _
                        ring
                      rw [hrew]
                      exact abs_sum_mul_sub_le u
                        (fun j => BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (k j))
                        (fun j => BGW.Skorokhod.ExchangeableBlockBridge.shuffledPrefix x p (N V j))
                    _ = SumTerm p V := by
                      dsimp only [SumTerm, Term, Fdiff]
    have hIntTerm_eq (p : P) (j : J) : ∫ V : Fin m → ℝ, Term p j V ∂ν = |u j| * IntFdiff p j := by
      dsimp only [Term, IntFdiff]
      exact integral_const_mul _ _
    have hIntSumTerm_eq (p : P) :
        IntSumTerm p = ∑ j : J, |u j| * IntFdiff p j := by
      have h1 : IntSumTerm p = ∑ j : J, ∫ V : Fin m → ℝ, Term p j V ∂ν := by
        dsimp only [IntSumTerm, SumTerm]
        rw [integral_finsetSum]
        intro j _
        exact hTerm_int p j
      rw [h1]
      apply Finset.sum_congr rfl
      intro j _
      exact hIntTerm_eq p j
    have hIntFdiff_nonneg (p : P) (j : J) : 0 ≤ IntFdiff p j := by
      dsimp only [IntFdiff]
      exact integral_nonneg (fun V => abs_nonneg _)
    have hIntFdiff_le (p : P) (j : J) : IntFdiff p j ≤ 2 * Real.sqrt ((m : ℝ) * K) := by
      have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun V : Fin m → ℝ => Fdiff p j V)
        (C := 2 * Real.sqrt ((m : ℝ) * K))
        (Filter.Eventually.of_forall fun V => by
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
          exact hdiff_abs_bound p j V)
      rw [hprobν] at h
      simpa [IntFdiff, Real.norm_eq_abs, abs_of_nonneg (hIntFdiff_nonneg p j)] using h
    have hterm_p_int (j : J) :
        Integrable (fun p : P => |u j| * IntFdiff p j) U := by
      refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
        (|u j| * (2 * Real.sqrt ((m : ℝ) * K)))
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg (u j)),
        abs_of_nonneg (hIntFdiff_nonneg p j)]
      exact mul_le_mul_of_nonneg_left (hIntFdiff_le p j) (abs_nonneg _)
    have hpull :
        ∫ p : P, IntSumTerm p ∂U
          = ∑ j : J, |u j| * ∫ p : P, IntFdiff p j ∂U := by
      calc
        ∫ p : P, IntSumTerm p ∂U
            = ∫ p : P, ∑ j : J, |u j| * IntFdiff p j ∂U := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun p => hIntSumTerm_eq p
        _ = ∑ j : J, ∫ p : P, |u j| * IntFdiff p j ∂U := by
              rw [integral_finsetSum]
              intro j _
              exact hterm_p_int j
        _ = ∑ j : J, |u j| * ∫ p : P, IntFdiff p j ∂U := by
              apply Finset.sum_congr rfl
              intro j _
              exact integral_const_mul _ _
    have hJ_bound (j : J) :
        ∫ p : P, IntFdiff p j ∂U
          ≤ Real.sqrt ((K + K ^ 2) * (Real.sqrt (m : ℝ) / 2 + 1) / (m : ℝ)) := by
      have ht0 : 0 ≤ (t j : ℝ) := (t j).property.1
      have ht1 : (t j : ℝ) ≤ 1 := (t j).property.2
      have h := integral_abs_shuffledPrefix_diff_le (m := m) hm2 hK hsum henergy ht0 ht1
      simpa [U, ν, μ, P, k, N, IntFdiff, Fdiff] using h
    have hmain : ‖(∫ p, g0 p ∂U) - (∫ p, ∫ V : Fin m → ℝ, g1 p V ∂ν ∂U)‖
        ≤ C0 * Real.sqrt ((K + K ^ 2) * (Real.sqrt (m : ℝ) / 2 + 1) / (m : ℝ)) := by
      calc
        ‖(∫ p, g0 p ∂U) - (∫ p, ∫ V : Fin m → ℝ, g1 p V ∂ν ∂U)‖
            = ‖∫ p, (g0 p - ∫ V : Fin m → ℝ, g1 p V ∂ν) ∂U‖ := by
              rw [← integral_sub hg0_int hh1_int]
        _ ≤ ∫ p : P, ‖g0 p - ∫ V : Fin m → ℝ, g1 p V ∂ν‖ ∂U :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ p : P, IntSumTerm p ∂U := by
              apply integral_mono_of_nonneg
              · exact Filter.Eventually.of_forall (fun p => norm_nonneg _)
              · exact hIntSumTerm_int
              · exact Filter.Eventually.of_forall hSum_p
        _ = ∑ j : J, |u j| * ∫ p : P, IntFdiff p j ∂U := hpull
        _ ≤ ∑ j : J, |u j| *
              Real.sqrt ((K + K ^ 2) * (Real.sqrt (m : ℝ) / 2 + 1) / (m : ℝ)) := by
              apply Finset.sum_le_sum
              intro j _
              exact mul_le_mul_of_nonneg_left (hJ_bound j) (abs_nonneg _)
        _ = C0 * Real.sqrt ((K + K ^ 2) * (Real.sqrt (m : ℝ) / 2 + 1) / (m : ℝ)) := by
              rw [Finset.sum_mul]
        _ = Bnd m := by rfl
    have hfinal : ‖(∫ p, Complex.exp (((∑ j, u j * permutedPath x p (t j) : ℝ) : ℂ) * Complex.I)
            ∂(uniformOn (univ : Set (Equiv.Perm (Fin m))))) -
          Complex.exp ((((∑ i, x i) * ∑ j, u j * (t j : ℝ) : ℝ) : ℂ) * Complex.I) *
            ∏ i, ∫ v in (0 : ℝ)..1, Complex.exp (((x i * markTest t u v : ℝ) : ℂ) * Complex.I)‖
        ≤ C0 * Real.sqrt ((K + K ^ 2) * (Real.sqrt (m : ℝ) / 2 + 1) / (m : ℝ)) := by
      rw [hPshort, hPlong]
      exact hmain
    have hbound_le : C0 * Real.sqrt ((K + K ^ 2) * (Real.sqrt (m : ℝ) / 2 + 1) / (m : ℝ))
        = Bnd m := by rfl
    rw [hbound_le] at hfinal
    exact hfinal.trans (le_of_lt hBnd_lt)
  · refine ⟨0, ?_⟩
    intro m hm x hsum henergy
    exfalso
    have hQnonneg : 0 ≤ ∑ i : Fin m, x i ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
    linarith

end LevyMaps
