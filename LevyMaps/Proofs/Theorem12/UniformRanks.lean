module

public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.Analysis.Convex.Mul
public import BGW.Probability.IndependentPartialSums

/-!
# Independent uniform ranks along a spine

For independent `R i` uniform on `{0, …, k i - 1}`, the costs `R (k - R) / (k + 1)` are on average `R / 3`,
and the costs `min R (k - R)` are on average `R / 2`, up to at most `1/4`. The errors are controlled
simultaneously on all the intervals of indices.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory

private def reverseRank {k : ℕ} (_hk : 1 ≤ k) (x : Fin k) : Fin k :=
  ⟨k - 1 - (x : ℕ), by have := x.isLt; omega⟩

private lemma reverseRank_cast {k : ℕ} (hk : 1 ≤ k) (x : Fin k) :
    ((reverseRank hk x : ℕ) : ℝ) = (k : ℝ) - 1 - (x : ℝ) := by
  have hx : (x : ℕ) < k := x.isLt
  have h1 : (x : ℕ) ≤ k - 1 := by omega
  simp only [reverseRank]
  rw [Nat.cast_sub h1, Nat.cast_sub hk]
  norm_num

private lemma reverseRank_involutive {k : ℕ} (hk : 1 ≤ k) :
    Function.Involutive (reverseRank hk) := by
  intro x
  apply Fin.ext
  have hx : (x : ℕ) < k := x.isLt
  simp only [reverseRank]
  omega

private def reverseRanks {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i) :
    (∀ i, Fin (k i)) ≃ (∀ i, Fin (k i)) where
  toFun R i := reverseRank (hk i) (R i)
  invFun R i := reverseRank (hk i) (R i)
  left_inv R := funext fun i => reverseRank_involutive (hk i) (R i)
  right_inv R := funext fun i => reverseRank_involutive (hk i) (R i)

private lemma reverseRanks_sum {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 1 ≤ k i)
    (R : ∀ i, Fin (k i)) :
    ∑ i, (((reverseRanks hk R i : Fin (k i)) : ℕ) : ℝ) =
      ∑ i, ((k i : ℝ) - 1) - ∑ i, ((R i : ℕ) : ℝ) := by
  have hterm : ∀ i : Fin n,
      (((reverseRanks hk R i : Fin (k i)) : ℕ) : ℝ) = ((k i : ℝ) - 1) - ((R i : ℕ) : ℝ) := by
    intro i
    exact reverseRank_cast (hk i) (R i)
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]

private lemma uniformOn_preimage_equiv {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] (e : Ω ≃ Ω) (S : Set Ω) :
    uniformOn (univ : Set Ω) (e ⁻¹' S) = uniformOn (univ : Set Ω) S := by
  classical
  have hpre : (Finset.univ.filter (fun x : Ω => e x ∈ S) : Set Ω) = e ⁻¹' S := by
    ext x
    simp
  have hset : (Finset.univ.filter (fun x : Ω => x ∈ S) : Set Ω) = S := by
    ext x
    simp
  have hcard : (Finset.univ.filter (fun x : Ω => e x ∈ S)).card =
      (Finset.univ.filter (fun x : Ω => x ∈ S)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro y hy
      refine ⟨e.symm y, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simpa using hy
  rw [← hpre, ← hset]
  simp only [← Finset.coe_univ]
  rw [uniformOn_apply_finset, uniformOn_apply_finset]
  simp [hcard]

private lemma uniformOn_pi_fin {n : ℕ} (k : Fin n → ℕ) :
    (uniformOn (univ : Set (∀ i, Fin (k i)))) =
      Measure.pi (fun i => uniformOn (univ : Set (Fin (k i)))) := by
  classical
  refine (Measure.pi_eq ?_).symm
  intro s _
  let f : (i : Fin n) → Finset (Fin (k i)) := fun i => (Set.toFinite (s i)).toFinset
  have hf : ∀ i, (f i : Set (Fin (k i))) = s i := fun i => Set.Finite.coe_toFinset _
  have hpi : Set.univ.pi s = (Fintype.piFinset f : Set (∀ i, Fin (k i))) := by
    ext x
    simp [hf]
  rw [hpi]
  simp only [← Finset.coe_univ]
  rw [uniformOn_apply_finset]
  simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_pi, Fintype.card_fin]
  rw [Fintype.card_piFinset]
  push_cast
  rw [← ENNReal.prod_div_distrib_of_ne_top (fun i _ => by simp)]
  apply Finset.prod_congr rfl
  intro i _
  rw [← hf i]
  simp only [← Finset.coe_univ]
  rw [uniformOn_apply_finset]
  simp

private lemma integral_uniformOn_fin (k : ℕ) (f : Fin k → ℝ) :
    ∫ x, f x ∂(uniformOn (univ : Set (Fin k))) = (∑ x, f x) / (k : ℝ) := by
  have hμ : (uniformOn (univ : Set (Fin k))) =
      (k : ENNReal)⁻¹ • (Measure.count : Measure (Fin k)) := by
    ext s
    rw [uniformOn_univ, Measure.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
    simp
  rw [hμ, MeasureTheory.integral_smul_measure, MeasureTheory.integral_count]
  simp [ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

/-- A uniform rank among `k` has the law of its reflection, so the sum of independent uniform ranks is
at least half its maximal value with probability at least `1/2`. -/
theorem half_le_measure_sum_uniformRanks {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i) :
    ENNReal.ofReal (1 / 2) ≤ uniformOn (univ : Set (∀ i, Fin (k i)))
      {R | ∑ i, ((k i : ℝ) - 1) ≤ 2 * ∑ i, ((R i : ℕ) : ℝ)} := by
  let Ω := ∀ i, Fin (k i)
  let μ : Measure Ω := uniformOn (univ : Set Ω)
  let e : Ω ≃ Ω := reverseRanks hk
  let E : Set Ω := {R | ∑ i, ((k i : ℝ) - 1) ≤ 2 * ∑ i, ((R i : ℕ) : ℝ)}
  have hpre : Eᶜ ⊆ e ⁻¹' E := by
    intro R hR
    have hsum := reverseRanks_sum hk R
    have hlt : 2 * (∑ i, ((R i : ℕ) : ℝ)) < ∑ i, ((k i : ℝ) - 1) :=
      lt_of_not_ge hR
    change ∑ i, ((k i : ℝ) - 1) ≤ 2 * ∑ i, (((e R i : Fin (k i)) : ℕ) : ℝ)
    rw [hsum]
    linarith
  have hfin : (univ : Set Ω).Finite := Set.finite_univ
  have hne : (univ : Set Ω).Nonempty :=
    ⟨fun i => ⟨0, hk i⟩, by simp⟩
  have hcompl : μ Eᶜ ≤ μ E := by
    calc
      μ Eᶜ ≤ μ (e ⁻¹' E) := measure_mono hpre
      _ = μ E := uniformOn_preimage_equiv e E
  have hadd : μ E + μ Eᶜ = 1 := by
    simpa [μ] using uniformOn_compl E hfin hne
  have htwo : (1 : ENNReal) ≤ 2 * μ E := by
    calc
      (1 : ENNReal) = μ E + μ Eᶜ := hadd.symm
      _ ≤ μ E + μ E := add_le_add le_rfl hcompl
      _ = 2 * μ E := by rw [two_mul]
  have hhalf : (2 : ENNReal)⁻¹ ≤ μ E :=
    (ENNReal.inv_le_iff_le_mul (by simp) (by simp)).2 htwo
  have hof : ENNReal.ofReal (1 / 2) = (2 : ENNReal)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  calc
    ENNReal.ofReal (1 / 2) = (2 : ENNReal)⁻¹ := hof
    _ ≤ μ E := hhalf

private lemma memLp_finite_real {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℝ) : MemLp f 2 μ := by
  have hmeas : AEStronglyMeasurable f μ := (measurable_of_finite f).aestronglyMeasurable
  refine MemLp.of_bound hmeas (∑ x, |f x|) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)

private lemma sum_range_ite_eq_sum_range {n t : ℕ} (f : ℕ → ℝ) (hf : ∀ j, n ≤ j → f j = 0) :
    ∑ j ∈ Finset.range n, (if j < t then f j else 0) = ∑ j ∈ Finset.range t, f j := by
  by_cases ht : t ≤ n
  · rw [← Finset.sum_filter]
    have hfilter : (Finset.range n).filter (fun j => j < t) = Finset.range t := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilter]
  · have hnt : n ≤ t := le_of_not_ge ht
    have hleft : ∑ j ∈ Finset.range n, (if j < t then f j else 0) =
        ∑ j ∈ Finset.range n, f j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      simp [lt_of_lt_of_le hjn hnt]
    rw [hleft]
    refine Finset.sum_subset (Finset.range_subset_range.mpr hnt) ?_
    intro j hj hjn
    apply hf j
    simp only [Finset.mem_range] at hj hjn
    omega


private lemma measure_intervalCost_le {n B : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hB : ∀ i, k i ≤ B) {l : ℝ} (hl : 0 < l)
    (c : ∀ i : Fin n, Fin (k i) → ℝ)
    (hc_center : ∀ i, ∑ x : Fin (k i), c i x = 0)
    (hc_bound : ∀ i x, |c i x| ≤ (k i : ℝ))
    (hc_zero : ∀ i, k i = 1 → ∀ x, c i x = 0) :
    uniformOn (univ : Set (∀ i, Fin (k i)))
      {R | ∃ a b : ℕ, l ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin n => a ≤ (i : ℕ) ∧ (i : ℕ) < b),
        c i (R i)|} ≤
      ENNReal.ofReal (8 * B * (∑ i, ((k i : ℝ) - 1)) / l ^ 2) := by
  classical
  let Ω := ∀ i, Fin (k i)
  let μ : (i : Fin n) → Measure (Fin (k i)) :=
    fun i => uniformOn (univ : Set (Fin (k i)))
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
    have : Nonempty (Fin (k i)) := ⟨⟨0, hk i⟩⟩
    infer_instance
  let P : Measure Ω := Measure.pi μ
  have : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  have hP : (uniformOn (univ : Set Ω)) = P := uniformOn_pi_fin k
  rw [hP]
  let X : ℕ → Ω → ℝ := fun j R =>
    if h : j < n then c ⟨j, h⟩ (R ⟨j, h⟩) else 0
  have hcoord : iIndepFun (fun i (R : Ω) => c i (R i)) P := by
    simpa [P] using iIndepFun_pi (μ := μ) (X := c)
      (fun i => (measurable_of_finite (c i)).aemeasurable)
  have hXindep : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let A : Finset ℕ := S.filter (fun j => j < n)
    let Bset : Finset ℕ := S.filter (fun j => ¬ j < n)
    by_cases hzero : ∀ j ∈ Bset, (0 : ℝ) ∈ sets j
    · have hB_univ : ∀ j ∈ Bset, X j ⁻¹' sets j = univ := by
        intro j hj
        have hjn : ¬ j < n := (Finset.mem_filter.mp hj).2
        ext R
        simp [X, hjn, hzero j hj]
      let g : A → Fin n := fun a => ⟨a.val, (Finset.mem_filter.mp a.2).2⟩
      have hg : Function.Injective g := by
        intro a b h
        apply Subtype.ext
        exact congrArg Fin.val h
      have hAindep : iIndepFun (fun a : A => X a.val) P := by
        have hcomp := hcoord.precomp hg
        refine (iIndepFun_congr (f := fun a : A => (fun i R => c i (R i)) (g a))
          (g := fun a : A => X a.val) ?_).mp hcomp
        intro a
        filter_upwards with R
        simp [X, g, (Finset.mem_filter.mp a.2).2]
      have hAint : P (⋂ a : A, X a.val ⁻¹' sets a.val) =
          ∏ a : A, P (X a.val ⁻¹' sets a.val) := by
        simpa using hAindep.measure_inter_preimage_eq_mul Finset.univ
          (sets := fun a : A => sets a.val)
          (fun a _ => hsets a.val (Finset.mem_filter.mp a.2).1)
      have hAinter : (⋂ a : A, X a.val ⁻¹' sets a.val) =
          ⋂ j ∈ A, X j ⁻¹' sets j := by
        rw [← Finset.set_biInter_coe A (fun j => X j ⁻¹' sets j)]
        exact Set.iInter_coe_set (A : Set ℕ) (fun j => X j ⁻¹' sets j)
      have hAprod : (∏ a : A, P (X a.val ⁻¹' sets a.val)) =
          ∏ j ∈ A, P (X j ⁻¹' sets j) :=
        Finset.prod_coe_sort (s := A) (f := fun j => P (X j ⁻¹' sets j))
      have hS_eq : S = A ∪ Bset := by
        ext j
        simp only [A, Bset, Finset.mem_union, Finset.mem_filter]
        by_cases h : j < n <;> simp [h]
      have hdisj : Disjoint A Bset := by
        rw [Finset.disjoint_left]
        intro j hjA hjB
        have h1 : j < n := (Finset.mem_filter.mp hjA).2
        have h2 : ¬ j < n := (Finset.mem_filter.mp hjB).2
        exact h2 h1
      have hinterS : (⋂ j ∈ S, X j ⁻¹' sets j) =
          ⋂ j ∈ A, X j ⁻¹' sets j := by
        rw [hS_eq]
        ext R
        simp only [Set.mem_iInter, Finset.mem_union]
        constructor
        · intro hR j hjA
          exact hR j (Or.inl hjA)
        · intro hR j hjS
          rcases hjS with hjA | hjB
          · exact hR j hjA
          · rw [hB_univ j hjB]
            exact Set.mem_univ R
      have hBprod : (∏ j ∈ Bset, P (X j ⁻¹' sets j)) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        rw [hB_univ j hj]
        simp
      have hprodS : (∏ j ∈ S, P (X j ⁻¹' sets j)) =
          ∏ j ∈ A, P (X j ⁻¹' sets j) := by
        rw [hS_eq, Finset.prod_union hdisj, hBprod, mul_one]
      calc
        P (⋂ j ∈ S, X j ⁻¹' sets j) = P (⋂ j ∈ A, X j ⁻¹' sets j) := by rw [hinterS]
        _ = ∏ a : A, P (X a.val ⁻¹' sets a.val) := by rw [← hAinter, hAint]
        _ = ∏ j ∈ A, P (X j ⁻¹' sets j) := hAprod
        _ = ∏ j ∈ S, P (X j ⁻¹' sets j) := hprodS.symm
    · push Not at hzero
      rcases hzero with ⟨j₀, hj₀B, hnot⟩
      have hj₀S : j₀ ∈ S := (Finset.mem_filter.mp hj₀B).1
      have hjn : ¬ j₀ < n := (Finset.mem_filter.mp hj₀B).2
      have hpre_empty : X j₀ ⁻¹' sets j₀ = ∅ := by
        ext R
        simp [X, hjn, hnot]
      have hL : P (⋂ j ∈ S, X j ⁻¹' sets j) = 0 := by
        have hsub : (⋂ j ∈ S, X j ⁻¹' sets j) ⊆ ∅ := by
          intro R hR
          have hR' := hR
          simp only [Set.mem_iInter] at hR'
          have hmem : R ∈ X j₀ ⁻¹' sets j₀ := hR' j₀ hj₀S
          rw [hpre_empty] at hmem
          exact hmem
        exact measure_mono_null hsub (by simp)
      have hRHS : (∏ j ∈ S, P (X j ⁻¹' sets j)) = 0 :=
        Finset.prod_eq_zero hj₀S (by simp [hpre_empty])
      rw [hL, hRHS]
  have hXstrong : ∀ j : ℕ, StronglyMeasurable (X j) :=
    fun j => (measurable_of_finite (X j)).stronglyMeasurable
  have hXmem : ∀ j : ℕ, MemLp (X j) 2 P := fun j => memLp_finite_real (X j)
  have hXzero : ∀ j : ℕ, ∫ R, X j R ∂P = 0 := by
    intro j
    by_cases hj : j < n
    · let i : Fin n := ⟨j, hj⟩
      have hXeq : X j = fun R => c i (R i) := by
        funext R
        simp [X, hj, i]
      rw [hXeq]
      rw [integral_comp_eval (μ := μ) (i := i) (f := c i)
        (measurable_of_finite (c i)).aestronglyMeasurable]
      rw [integral_uniformOn_fin (k i) (c i), hc_center i]
      simp
    · have hXeq : X j = fun _ => (0 : ℝ) := by
        funext R
        simp [X, hj]
      rw [hXeq]
      simp
  let M : ℕ → Ω → ℝ := fun m R => ∑ i ∈ Finset.range (m + 1), X i R
  let ℱ := Filtration.natural X hXstrong
  have hM : Martingale M ℱ P := by
    simpa [M, ℱ] using
      (BGW.Probability.martingale_centered_partialSums hXstrong hXindep
        (fun i => (hXmem i).integrable (by norm_num)) hXzero)
  have hMmem : ∀ m : ℕ, MemLp (M m) 2 P := by
    intro m
    have hsum := memLp_finsetSum (s := Finset.range (m + 1)) (f := fun i => X i)
      (fun i _ => hXmem i)
    exact hsum
  have hMsub : Submartingale (fun m R => (M m R) ^ 2) ℱ P := by
    refine ⟨?_, ?_, ?_⟩
    · intro m
      exact (hM.stronglyAdapted m).pow 2
    · intro i j hij
      have hJ := ConvexOn.map_condExp_le_univ (m := ℱ i) (μ := P) (f := M j)
        (φ := fun x : ℝ => x ^ 2) (ℱ.le i)
        (by simpa using (even_two.convexOn_pow (𝕜 := ℝ) (n := 2)))
        (continuous_pow 2).lowerSemicontinuous
        ((hMmem j).integrable (by norm_num)) ((hMmem j).integrable_sq)
      filter_upwards [hM.2 i j hij, hJ] with R hEq hLe
      simp only [Function.comp_apply] at hLe
      rw [hEq] at hLe
      exact hLe
    · intro m
      exact (hMmem m).integrable_sq
  let εR : ℝ := (l / 2) ^ 2
  let εnn : NNReal := Real.toNNReal εR
  have hεcoebe : (εnn : ℝ) = εR := Real.coe_toNNReal εR (by change (0 : ℝ) ≤ (l / 2) ^ 2; exact sq_nonneg _)
  let MaxSet : Set Ω := {R | (εnn : ℝ) ≤
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun m => (M m R) ^ 2}
  let S : ℕ → Ω → ℝ := fun t R =>
    ∑ i : Fin n, if (i : ℕ) < t then c i (R i) else 0
  have hS_M : ∀ t : ℕ, 1 ≤ t → S t = M (t - 1) := by
    intro t ht
    funext R
    have hS_range : S t R =
        ∑ j ∈ Finset.range n, if j < t then X j R else 0 := by
      simp only [S]
      let f : ℕ → ℝ := fun j => if h : j < n then
        (if j < t then c ⟨j, h⟩ (R ⟨j, h⟩) else 0) else 0
      have hL : (∑ i : Fin n, if (i : ℕ) < t then c i (R i) else 0) =
          ∑ i : Fin n, f i := by
        apply Finset.sum_congr rfl
        intro i _
        simp [f, i.isLt]
      rw [hL, Fin.sum_univ_eq_sum_range f n]
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < n := Finset.mem_range.mp hj
      simp [f, X, hjlt]
    have hXtend : ∀ j, n ≤ j → X j R = 0 := by
      intro j hj
      simp [X, not_lt.mpr hj]
    calc
      S t R = ∑ j ∈ Finset.range n, if j < t then X j R else 0 := hS_range
      _ = ∑ j ∈ Finset.range t, X j R := sum_range_ite_eq_sum_range (fun j => X j R) hXtend
      _ = M (t - 1) R := by
        simp [M, Nat.sub_add_cancel ht]
  let Eint : Set Ω := {R | ∃ a b : ℕ, l ≤
    |∑ i ∈ Finset.univ.filter (fun i : Fin n => a ≤ (i : ℕ) ∧ (i : ℕ) < b), c i (R i)|}
  have hEmax : Eint ⊆ MaxSet := by
    intro R hR
    rcases hR with ⟨a, b, hlab⟩
    let I : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => a ≤ (i : ℕ) ∧ (i : ℕ) < b)
    have hne : I.Nonempty := by
      by_contra h
      have hI : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have hlab' : l ≤ |∑ i ∈ I, c i (R i)| := by simpa [I] using hlab
      rw [hI] at hlab'
      simp at hlab'
      linarith
    rcases hne with ⟨i₀, hi₀⟩
    have hi₀' : a ≤ (i₀ : ℕ) ∧ (i₀ : ℕ) < b := by simpa [I] using hi₀
    have hlt_an : a < n := lt_of_le_of_lt hi₀'.1 i₀.isLt
    have hlt_ab : a < b := lt_of_le_of_lt hi₀'.1 hi₀'.2
    let b' : ℕ := min b n
    have hlt_ab' : a < b' := by
      simp only [b']
      omega
    have hIco : (∑ i ∈ I, c i (R i)) = S b' R - S a R := by
      rw [show I = Finset.univ.filter (fun i : Fin n => a ≤ (i : ℕ) ∧ (i : ℕ) < b)
        from rfl]
      rw [Finset.sum_filter]
      simp only [S]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hi := i.isLt
      have hbi : (i : ℕ) < b' ↔ (i : ℕ) < b := by
        simp only [b']
        omega
      have hb'ite : (if (i : ℕ) < b' then c i (R i) else 0) =
          (if (i : ℕ) < b then c i (R i) else 0) := by
        simp only [hbi]
      rw [hb'ite]
      by_cases hia : (i : ℕ) < a
      · have hib : (i : ℕ) < b := lt_trans hia hlt_ab
        have hna : ¬ a ≤ (i : ℕ) := not_le.mpr hia
        simp [hia, hib, hna]
      · have hai : a ≤ (i : ℕ) := le_of_not_gt hia
        by_cases hib : (i : ℕ) < b <;> simp [hai, hib, hia]
    have hdiff : l ≤ |S b' R - S a R| := by
      rw [← hIco]
      exact hlab
    have htri : |S b' R - S a R| ≤ |S b' R| + |S a R| := by
      simpa using abs_sub_le (S b' R) 0 (S a R)
    have hhalf : l / 2 ≤ |S b' R| ∨ l / 2 ≤ |S a R| := by
      by_contra h
      push Not at h
      linarith
    have hgoal : (l / 2) ^ 2 ≤
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun m => (M m R) ^ 2 := by
      rcases hhalf with hleft | hright
      · have hb1 : 1 ≤ b' := by omega
        have hb'n : b' ≤ n := by simp [b']
        have hSb : S b' R = M (b' - 1) R := by rw [hS_M b' hb1]
        have hk : b' - 1 ∈ Finset.range (n + 1) := by
          simp only [Finset.mem_range]
          omega
        have hsq : (l / 2) ^ 2 ≤ (M (b' - 1) R) ^ 2 := by
          rw [← sq_abs (M (b' - 1) R)]
          exact pow_le_pow_left₀ (by positivity) (by simpa [hSb] using hleft) 2
        exact le_trans hsq (Finset.le_sup' (fun m => (M m R) ^ 2) hk)
      · by_cases ha0 : a = 0
        · subst a
          simp only [S, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, abs_zero] at hright
          linarith
        · have ha1 : 1 ≤ a := by omega
          have han : a ≤ n := le_of_lt hlt_an
          have hSa : S a R = M (a - 1) R := by rw [hS_M a ha1]
          have hk : a - 1 ∈ Finset.range (n + 1) := by
            simp only [Finset.mem_range]
            omega
          have hsq : (l / 2) ^ 2 ≤ (M (a - 1) R) ^ 2 := by
            rw [← sq_abs (M (a - 1) R)]
            exact pow_le_pow_left₀ (by positivity) (by simpa [hSa] using hright) 2
          exact le_trans hsq (Finset.le_sup' (fun m => (M m R) ^ 2) hk)
    simp only [MaxSet, Set.mem_ofPred_eq, hεcoebe]
    exact hgoal
  have hMmean : ∫ R, M n R ∂P = 0 := by
    have hsumint : ∫ R, M n R ∂P =
        ∑ i ∈ Finset.range (n + 1), ∫ R, X i R ∂P := by
      simp only [M]
      exact integral_finsetSum _ (fun i _ => (hXmem i).integrable (by norm_num))
    rw [hsumint]
    simp [hXzero]
  have hMint_sq : ∫ R, (M n R) ^ 2 ∂P = Var[M n; P] := by
    rw [variance_eq_integral (hMmem n).aemeasurable, hMmean]
    simp
  have hMn_eq : M n = fun R => ∑ i : Fin n, c i (R i) := by
    funext R
    have h1 : M n R = ∑ j ∈ Finset.range n, X j R := by
      simp only [M, Finset.sum_range_succ]
      have hXn : X n R = 0 := by simp [X]
      rw [hXn, add_zero]
    rw [h1, ← Fin.sum_univ_eq_sum_range (fun j => X j R) n]
    apply Finset.sum_congr rfl
    intro i _
    simp [X, i.isLt]
  have hvar_Mn : Var[M n; P] = ∑ i : Fin n, Var[c i; μ i] := by
    have hc_memLp : ∀ i : Fin n, MemLp (c i) 2 (μ i) := fun i => memLp_finite_real (c i)
    have hfun : (∑ i : Fin n, (fun R : Ω => c i (R i))) =
        fun R => ∑ i : Fin n, c i (R i) := by
      funext R
      exact Finset.sum_apply _ _ _
    rw [hMn_eq, ← hfun]
    simpa [P] using variance_sum_pi (μ := μ) (X := c) hc_memLp
  have hvar_c_le : ∀ i : Fin n, Var[c i; μ i] ≤ 2 * (B : ℝ) * ((k i : ℝ) - 1) := by
    intro i
    by_cases hki : k i = 1
    · have hcz : c i = fun _ => 0 := by
        funext x
        exact hc_zero i hki x
      have hvar0 : Var[fun _ : Fin (k i) => (0 : ℝ); μ i] = 0 := by
        convert variance_zero (μ i) using 1
      have hRHS0 : 2 * (B : ℝ) * ((k i : ℝ) - 1) = 0 := by
        rw [hki]
        norm_num
      rw [hcz, hvar0, hRHS0]
    · have hki2 : 2 ≤ k i := by have := hk i; omega
      have hbound_ae : ∀ᵐ x ∂(μ i), c i x ∈ Set.Icc (-(k i : ℝ)) (k i : ℝ) := by
        filter_upwards with x
        have hx := hc_bound i x
        exact ⟨(abs_le.mp hx).1, (abs_le.mp hx).2⟩
      have hvarb := variance_le_sub_mul_sub (μ := μ i) hbound_ae
        (measurable_of_finite (c i)).aemeasurable
      have hmean0 : ∫ x, c i x ∂(μ i) = 0 := by
        change ∫ x, c i x ∂(uniformOn (univ : Set (Fin (k i)))) = 0
        rw [integral_uniformOn_fin (k i) (c i), hc_center i]
        simp
      have hvarsq : Var[c i; μ i] ≤ (k i : ℝ) ^ 2 := by
        simpa [hmean0, sq] using hvarb
      have hBge : (k i : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB i
      have hkiR : (2 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hki2
      have hk1 : 0 ≤ (k i : ℝ) - 1 := by linarith
      have h1 : (k i : ℝ) * (k i : ℝ) ≤ 2 * (k i : ℝ) * ((k i : ℝ) - 1) := by
        nlinarith
      have h2 : 2 * (k i : ℝ) * ((k i : ℝ) - 1) ≤
          2 * (B : ℝ) * ((k i : ℝ) - 1) := by
        nlinarith [hBge, hk1]
      linarith
  have hsum_var_le : (∑ i : Fin n, Var[c i; μ i]) ≤
      2 * (B : ℝ) * (∑ i, ((k i : ℝ) - 1)) := by
    calc
      ∑ i, Var[c i; μ i] ≤ ∑ i, 2 * (B : ℝ) * ((k i : ℝ) - 1) :=
        Finset.sum_le_sum (fun i _ => hvar_c_le i)
      _ = 2 * (B : ℝ) * (∑ i, ((k i : ℝ) - 1)) := by rw [Finset.mul_sum]
  have hvar_Mn_le : Var[M n; P] ≤ 2 * (B : ℝ) * (∑ i, ((k i : ℝ) - 1)) := by
    rw [hvar_Mn]
    exact hsum_var_le
  have hmax := maximal_ineq hMsub (fun _ _ => sq_nonneg _) (n := n) (ε := εnn)
  have hint_nonneg : 0 ≤ ∫ ω in MaxSet, (M n ω) ^ 2 ∂P :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hmax_real : εR * (P MaxSet).toReal ≤ ∫ ω in MaxSet, (M n ω) ^ 2 ∂P := by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmax
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hint_nonneg] at hto
    simpa [MaxSet, hεcoebe] using hto
  have hset_int_le : (∫ ω in MaxSet, (M n ω) ^ 2 ∂P) ≤ Var[M n; P] := by
    rw [← hMint_sq]
    exact setIntegral_le_integral ((hMmem n).integrable_sq)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hPmax_real : (P MaxSet).toReal ≤
      8 * (B : ℝ) * (∑ i, ((k i : ℝ) - 1)) / l ^ 2 := by
    have hεpos : 0 < εR := by dsimp [εR]; positivity
    have h1 : (P MaxSet).toReal ≤ Var[M n; P] / εR := by
      rw [le_div_iff₀ hεpos]
      calc
        (P MaxSet).toReal * εR = εR * (P MaxSet).toReal := by ring
        _ ≤ ∫ ω in MaxSet, (M n ω) ^ 2 ∂P := hmax_real
        _ ≤ Var[M n; P] := hset_int_le
    calc
      (P MaxSet).toReal ≤ Var[M n; P] / εR := h1
      _ = 4 * Var[M n; P] / l ^ 2 := by
        dsimp [εR]
        field_simp
        ring
      _ ≤ 4 * (2 * (B : ℝ) * (∑ i, ((k i : ℝ) - 1))) / l ^ 2 := by
        apply div_le_div_of_nonneg_right
        · nlinarith [hvar_Mn_le]
        · positivity
      _ = 8 * (B : ℝ) * (∑ i, ((k i : ℝ) - 1)) / l ^ 2 := by ring
  have hA_nonneg : 0 ≤ ∑ i, ((k i : ℝ) - 1) := by
    apply Finset.sum_nonneg
    intro i _
    have hi : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hk i
    linarith
  have hB_nonneg : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
  have hRHS_nonneg : 0 ≤ 8 * (B : ℝ) * (∑ i, ((k i : ℝ) - 1)) / l ^ 2 := by
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) hB_nonneg) hA_nonneg
    · positivity
  have hPmax_le : P MaxSet ≤
      ENNReal.ofReal (8 * B * (∑ i, ((k i : ℝ) - 1)) / l ^ 2) :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P MaxSet) hRHS_nonneg).2 hPmax_real
  calc
    P Eint ≤ P MaxSet := measure_mono hEmax
    _ ≤ ENNReal.ofReal (8 * B * (∑ i, ((k i : ℝ) - 1)) / l ^ 2) := hPmax_le


private lemma sum_fin_val (k : ℕ) :
    ∑ r : Fin k, ((r : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp [ih]
      ring

private lemma sum_fin_val_sq (k : ℕ) :
    ∑ r : Fin k, (((r : ℕ) : ℝ)) ^ 2 =
      (k : ℝ) * ((k : ℝ) - 1) * (2 * (k : ℝ) - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp [ih]
      ring

private lemma sum_fin_val_mul_sub (k : ℕ) :
    ∑ r : Fin k, ((r : ℕ) : ℝ) * ((k : ℝ) - ((r : ℕ) : ℝ)) =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) + 1) / 6 := by
  have hterm : ∀ r : Fin k,
      ((r : ℕ) : ℝ) * ((k : ℝ) - ((r : ℕ) : ℝ)) =
        (k : ℝ) * ((r : ℕ) : ℝ) - (((r : ℕ) : ℝ)) ^ 2 := by
    intro r
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fin_val, sum_fin_val_sq]
  ring

private lemma sum_fin_varianceCost (k : ℕ) :
    ∑ r : Fin k,
      (((r : ℕ) : ℝ) * ((k : ℝ) - (r : ℕ)) / ((k : ℝ) + 1) - ((r : ℕ) : ℝ) / 3) = 0 := by
  have hterm : ∀ r : Fin k,
      (((r : ℕ) : ℝ) * ((k : ℝ) - (r : ℕ)) / ((k : ℝ) + 1) - ((r : ℕ) : ℝ) / 3) =
        (1 / ((k : ℝ) + 1)) * (((r : ℕ) : ℝ) * ((k : ℝ) - (r : ℕ))) -
          (1 / 3) * ((r : ℕ) : ℝ) := by
    intro r
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_fin_val_mul_sub, sum_fin_val]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hk1]
  ring

private lemma abs_varianceCost_le (k : ℕ) (hk : 1 ≤ k) (r : Fin k) :
    |(((r : ℕ) : ℝ) * ((k : ℝ) - (r : ℕ)) / ((k : ℝ) + 1) - ((r : ℕ) : ℝ) / 3)| ≤
      (k : ℝ) := by
  set x : ℝ := ((r : ℕ) : ℝ) with hxdef
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hxk : x ≤ (k : ℝ) := by
    rw [hxdef]
    exact_mod_cast (le_of_lt r.isLt)
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : 0 < (k : ℝ) + 1 := by linarith
  have hkx0 : 0 ≤ (k : ℝ) - x := by linarith
  have hprod0 : 0 ≤ x * ((k : ℝ) - x) := mul_nonneg hx0 hkx0
  have hprod_le : x * ((k : ℝ) - x) ≤ (k : ℝ) * (k : ℝ) := by
    calc
      x * ((k : ℝ) - x) ≤ x * (k : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hx0
      _ ≤ (k : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hxk (by linarith)
  have hterm0 : 0 ≤ x * ((k : ℝ) - x) / ((k : ℝ) + 1) :=
    div_nonneg hprod0 (le_of_lt hkpos)
  have hterm_le : x * ((k : ℝ) - x) / ((k : ℝ) + 1) ≤ (k : ℝ) := by
    calc
      x * ((k : ℝ) - x) / ((k : ℝ) + 1) ≤ (k : ℝ) * (k : ℝ) / ((k : ℝ) + 1) := by
        gcongr
      _ ≤ (k : ℝ) := by
        rw [div_le_iff₀ hkpos]
        nlinarith
  have hr2 : x / 3 ≤ (k : ℝ) := by linarith
  have hr20 : 0 ≤ x / 3 := by positivity
  rw [abs_le]
  constructor <;> linarith

private lemma varianceCost_eq_zero_of_one {k : ℕ} (hk : k = 1) (r : Fin k) :
    (((r : ℕ) : ℝ) * ((k : ℝ) - (r : ℕ)) / ((k : ℝ) + 1) - ((r : ℕ) : ℝ) / 3) = 0 := by
  subst k
  simp

/-- The variance costs `R (k - R) / (k + 1)` are close to `R / 3` on all intervals simultaneously. -/
theorem measure_varianceCost_uniformRanks_le {n B : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hB : ∀ i, k i ≤ B) {l : ℝ} (hl : 0 < l) :
    uniformOn (univ : Set (∀ i, Fin (k i)))
      {R | ∃ a b : ℕ, l ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin n => a ≤ (i : ℕ) ∧ (i : ℕ) < b),
        (((R i : ℕ) : ℝ) * (k i - (R i : ℕ)) / (k i + 1) - ((R i : ℕ) : ℝ) / 3)|} ≤
      ENNReal.ofReal (8 * B * (∑ i, ((k i : ℝ) - 1)) / l ^ 2) := by
  let c : ∀ i : Fin n, Fin (k i) → ℝ := fun i r =>
    (((r : ℕ) : ℝ) * (k i - (r : ℕ)) / (k i + 1) - ((r : ℕ) : ℝ) / 3)
  have hcenter : ∀ i, ∑ x : Fin (k i), c i x = 0 := by
    intro i
    exact sum_fin_varianceCost (k i)
  have hbound : ∀ i x, |c i x| ≤ (k i : ℝ) := by
    intro i x
    exact abs_varianceCost_le (k i) (hk i) x
  have hzero : ∀ i, k i = 1 → ∀ x, c i x = 0 := by
    intro i hi x
    exact varianceCost_eq_zero_of_one hi x
  exact measure_intervalCost_le k hk hB hl c hcenter hbound hzero

/-- The mean of `min R (k - R) - R / 2` for `R` uniform on `{0, …, k - 1}`. -/
def distanceBias (k : ℕ) : ℝ := ((k ^ 2 / 4 : ℕ) : ℝ) / k - ((k : ℝ) - 1) / 4


private lemma sq_div_four_even (m : ℕ) : (2 * m) ^ 2 / 4 = m ^ 2 := by
  rw [show (2 * m) ^ 2 = 4 * m ^ 2 by ring]
  exact Nat.mul_div_right (m ^ 2) (by norm_num)

private lemma sq_div_four_odd (m : ℕ) : (2 * m + 1) ^ 2 / 4 = m ^ 2 + m := by
  rw [show (2 * m + 1) ^ 2 = 1 + 4 * (m ^ 2 + m) by ring]
  rw [Nat.add_mul_div_left 1 (m ^ 2 + m) (by norm_num : 0 < 4)]
  simp

private lemma distanceBias_even {m : ℕ} (hm : 1 ≤ m) :
    distanceBias (2 * m) = 1 / 4 := by
  unfold distanceBias
  rw [sq_div_four_even m]
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h2m : (2 : ℝ) * (m : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [h2m]
  ring

private lemma distanceBias_odd (m : ℕ) :
    distanceBias (2 * m + 1) = (m : ℝ) / (2 * ((2 * m + 1 : ℕ) : ℝ)) := by
  unfold distanceBias
  rw [sq_div_four_odd m]
  have hpos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * m + 1 by omega)
  have hne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos
  push_cast
  field_simp [hne]
  ring


theorem distanceBias_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ distanceBias k := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hm : 1 ≤ m := by omega
    rw [distanceBias_even hm]
    norm_num
  · rw [distanceBias_odd m]
    have hden : (0 : ℝ) < 2 * ((2 * m + 1 : ℕ) : ℝ) := by
      have h : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 2 * m + 1 by omega)
      positivity
    exact div_nonneg (Nat.cast_nonneg m) hden.le

theorem distanceBias_le {k : ℕ} (hk : 1 ≤ k) : distanceBias k ≤ 1 / 4 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hm : 1 ≤ m := by omega
    rw [distanceBias_even hm]
  · rw [distanceBias_odd m]
    have hden : (0 : ℝ) < 2 * ((2 * m + 1 : ℕ) : ℝ) := by
      have h : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 2 * m + 1 by omega)
      positivity
    rw [div_le_iff₀ hden]
    push_cast
    linarith

theorem distanceBias_one : distanceBias 1 = 0 := by
  simp [distanceBias]


private lemma sum_range_min_val_succ_succ (k : ℕ) :
    ∑ r ∈ Finset.range (k + 2), min r (k + 2 - r) =
      (∑ r ∈ Finset.range k, min r (k - r)) + k + 1 := by
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.zero_min, add_zero]
  have hterm : ∀ r ∈ Finset.range (k + 1),
      min (r + 1) (k + 2 - (r + 1)) = min r (k - r) + 1 := by
    intro r hr
    have hle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hsub : k + 2 - (r + 1) = (k - r) + 1 := by omega
    rw [hsub]
    by_cases h : r ≤ k - r
    · rw [min_eq_left (by omega : r + 1 ≤ (k - r) + 1), min_eq_left h]
    · have hle' : k - r ≤ r := le_of_not_ge h
      rw [min_eq_right (by omega : (k - r) + 1 ≤ r + 1), min_eq_right hle']
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_id]
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.min_zero, add_zero]
  omega

private lemma sum_range_min_val_nat (k : ℕ) :
    ∑ r ∈ Finset.range k, min r (k - r) = k ^ 2 / 4 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      calc
        ∑ r ∈ Finset.range (k + 2), min r (k + 2 - r)
            = (∑ r ∈ Finset.range k, min r (k - r)) + k + 1 :=
                sum_range_min_val_succ_succ k
        _ = k ^ 2 / 4 + k + 1 := by rw [ih k (by omega)]
        _ = (k + 2) ^ 2 / 4 := by
              rw [show (k + 2) ^ 2 = k ^ 2 + 4 * (k + 1) by ring]
              rw [Nat.add_mul_div_left (k ^ 2) (k + 1) (by norm_num : 0 < 4)]
              omega

private lemma sum_fin_min (k : ℕ) :
    ∑ r : Fin k, min ((r : ℕ) : ℝ) ((k : ℝ) - ((r : ℕ) : ℝ)) = ((k ^ 2 / 4 : ℕ) : ℝ) := by
  have hterm : ∀ r : Fin k,
      min ((r : ℕ) : ℝ) ((k : ℝ) - ((r : ℕ) : ℝ)) =
        ((min (r : ℕ) (k - (r : ℕ)) : ℕ) : ℝ) := by
    intro r
    have hr : (r : ℕ) ≤ k := le_of_lt r.isLt
    have hcast : ((k - (r : ℕ) : ℕ) : ℝ) = (k : ℝ) - ((r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hr]
    rw [← hcast, Nat.cast_min]
  calc
    ∑ r : Fin k, min ((r : ℕ) : ℝ) ((k : ℝ) - ((r : ℕ) : ℝ))
        = ∑ r : Fin k, ((min (r : ℕ) (k - (r : ℕ)) : ℕ) : ℝ) :=
            Finset.sum_congr rfl (fun r _ => hterm r)
    _ = ∑ j ∈ Finset.range k, ((min j (k - j) : ℕ) : ℝ) :=
            Fin.sum_univ_eq_sum_range (fun j : ℕ => ((min j (k - j) : ℕ) : ℝ)) k
    _ = ((∑ r ∈ Finset.range k, min r (k - r) : ℕ) : ℝ) :=
            (Nat.cast_sum (s := Finset.range k) (f := fun r => min r (k - r))).symm
    _ = ((k ^ 2 / 4 : ℕ) : ℝ) :=
            congrArg (fun n : ℕ => (n : ℝ)) (sum_range_min_val_nat k)

private lemma sum_fin_distanceCost (k : ℕ) (hk : 1 ≤ k) :
    ∑ r : Fin k,
      (min ((r : ℕ) : ℝ) ((k : ℝ) - (r : ℕ)) - ((r : ℕ) : ℝ) / 2 - distanceBias k) = 0 := by
  have hdiv : ∑ r : Fin k, ((r : ℕ) : ℝ) / 2 = (∑ r : Fin k, ((r : ℕ) : ℝ)) / 2 := by
    rw [Finset.sum_div]
  have hbias : ∑ _r : Fin k, distanceBias k = (k : ℝ) * distanceBias k := by simp
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_fin_min, hdiv, sum_fin_val, hbias]
  unfold distanceBias
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp [hk0]
  ring

private lemma abs_distanceCost_le (k : ℕ) (hk : 1 ≤ k) (r : Fin k) :
    |(min ((r : ℕ) : ℝ) ((k : ℝ) - (r : ℕ)) - ((r : ℕ) : ℝ) / 2 - distanceBias k)| ≤
      (k : ℝ) := by
  set x : ℝ := ((r : ℕ) : ℝ) with hxdef
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hxk : x ≤ (k : ℝ) := by
    rw [hxdef]
    exact_mod_cast (le_of_lt r.isLt)
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmin0 : 0 ≤ min x ((k : ℝ) - x) := le_min hx0 (by linarith)
  have hmin_le : min x ((k : ℝ) - x) ≤ (k : ℝ) / 2 := by
    have h1 : min x ((k : ℝ) - x) ≤ x := min_le_left _ _
    have h2 : min x ((k : ℝ) - x) ≤ (k : ℝ) - x := min_le_right _ _
    linarith
  have hb0 : 0 ≤ distanceBias k := distanceBias_nonneg hk
  have hb1 : distanceBias k ≤ 1 / 4 := distanceBias_le hk
  have hx2le : x / 2 ≤ (k : ℝ) / 2 := by linarith
  rw [abs_le]
  constructor <;> linarith

private lemma distanceCost_eq_zero_of_one {k : ℕ} (hk : k = 1) (r : Fin k) :
    (min ((r : ℕ) : ℝ) ((k : ℝ) - (r : ℕ)) - ((r : ℕ) : ℝ) / 2 - distanceBias k) = 0 := by
  subst k
  simp [distanceBias_one]

/-- The distance costs `min R (k - R)` are close to `R / 2`, up to their bias, on all intervals
simultaneously. -/
theorem measure_distanceCost_uniformRanks_le {n B : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i)
    (hB : ∀ i, k i ≤ B) {l : ℝ} (hl : 0 < l) :
    uniformOn (univ : Set (∀ i, Fin (k i)))
      {R | ∃ a b : ℕ, l ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin n => a ≤ (i : ℕ) ∧ (i : ℕ) < b),
        (min ((R i : ℕ) : ℝ) (k i - (R i : ℕ)) - ((R i : ℕ) : ℝ) / 2 - distanceBias (k i))|} ≤
      ENNReal.ofReal (8 * B * (∑ i, ((k i : ℝ) - 1)) / l ^ 2) := by
  let c : ∀ i : Fin n, Fin (k i) → ℝ := fun i r =>
    (min ((r : ℕ) : ℝ) (k i - (r : ℕ)) - ((r : ℕ) : ℝ) / 2 - distanceBias (k i))
  have hcenter : ∀ i, ∑ x : Fin (k i), c i x = 0 := by
    intro i
    exact sum_fin_distanceCost (k i) (hk i)
  have hbound : ∀ i x, |c i x| ≤ (k i : ℝ) := by
    intro i x
    exact abs_distanceCost_le (k i) (hk i) x
  have hzero : ∀ i, k i = 1 → ∀ x, c i x = 0 := by
    intro i hi x
    exact distanceCost_eq_zero_of_one hi x
  exact measure_intervalCost_le k hk hB hl c hcenter hbound hzero

end LevyMaps
