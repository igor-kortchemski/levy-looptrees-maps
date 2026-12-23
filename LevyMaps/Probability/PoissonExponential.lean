module

public import BGW.Probability.PoissonRandomMeasure
public import BGW.Fragmentation.BrownianMarkedCutsAux
public import Mathlib.Probability.Independence.InfinitePi
public import LevyMaps.Probability.PoissonMGF
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Poisson random measures of sigma-finite intensity and the exponential formula
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Probability
open scoped ENNReal NNReal

universe u

/-- A finite-intensity Poisson random measure, with its witness discarded. -/
private lemma exists_isPoissonRandomMeasure_finite {M : Type u} [MeasurableSpace M]
    (η : Measure M) [IsFiniteMeasure η] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Ω → Measure M), IsPoissonRandomMeasure P ξ η := by
  obtain ⟨Ω, mΩ, P, hP, ξ, _, _, hξ, _⟩ := exists_isPoissonRandomMeasure η
  exact ⟨Ω, mΩ, P, hP, ξ, hξ⟩

private noncomputable def listCount {M : Type*} (A : Set M) (points : List M) : ℕ := by
  classical
  exact (points.filter (fun x => decide (x ∈ A))).length

private lemma list_dirac_mass {M : Type*} [MeasurableSpace M]
    (points : List M) {A : Set M} (hA : MeasurableSet A) :
    (points.map Measure.dirac).sum A = listCount A points := by
  classical
  induction points with
  | nil => simp [listCount]
  | cons a points ih =>
    by_cases ha : a ∈ A <;>
      simp [Measure.add_apply, Measure.dirac_apply' _ hA, ha, ih, listCount, Nat.cast_add, add_comm]

private noncomputable def poissonCount {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (A : Set M) : ℕ :=
  ⌊ENNReal.toNNReal (μ A)⌋₊

private lemma ae_count_cast {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} {ξ : Ω → Measure M} {A : Set M} (hA : MeasurableSet A)
    (hc : ∀ᵐ ω ∂P, ∃ L : List M, (ξ ω).restrict A = (L.map Measure.dirac).sum) :
    ∀ᵐ ω ∂P, (poissonCount (ξ ω) A : ℝ≥0∞) = ξ ω A := by
  filter_upwards [hc] with ω hω
  obtain ⟨points, hpoints⟩ := hω
  have hmass := congrArg (fun μ : Measure M => μ A) hpoints
  rw [Measure.restrict_apply hA, Set.inter_self, list_dirac_mass _ hA] at hmass
  rw [poissonCount, hmass]
  simp

private lemma ae_poissonCount_cast {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} {ξ : Ω → Measure M} {η : Measure M}
    (hξ : IsPoissonRandomMeasure P ξ η) {A : Set M} (hA : MeasurableSet A)
    (hfin : η A < ⊤) : ∀ᵐ ω ∂P, (poissonCount (ξ ω) A : ℝ≥0∞) = ξ ω A :=
  ae_count_cast hA (hξ.counting A hA hfin)

private lemma measurable_poissonCount {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} {ξ : Ω → Measure M} {η : Measure M}
    (hξ : IsPoissonRandomMeasure P ξ η) {A : Set M} (hA : MeasurableSet A) :
    Measurable (fun ω => poissonCount (ξ ω) A) :=
  Measurable.nat_floor ((Measure.measurable_coe hA).comp hξ.measurable).ennreal_toNNReal

private lemma iIndepFun_poissonCount {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} {ξ : Ω → Measure M} {η : Measure M}
    (hξ : IsPoissonRandomMeasure P ξ η) {ι : Type*} [Fintype ι] (A : ι → Set M)
    (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, η (A i) < ⊤)
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    iIndepFun (fun i ω => poissonCount (ξ ω) (A i)) P := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h := hξ.indep (Fintype.card ι) (fun j => A (e.symm j))
    (fun j => hA (e.symm j)) (fun j => hfin (e.symm j))
    (fun i j hij => hd (fun h => hij (e.symm.injective h)))
  simpa only [Equiv.symm_apply_apply, poissonCount] using h.precomp e.injective

/-- The extended exponential `a ↦ e^{-a}`, with value `0` at infinity. -/
private noncomputable def expNegENNReal (a : ℝ≥0∞) : ℝ :=
  if a = ⊤ then 0 else Real.exp (-a.toReal)

private lemma expNegENNReal_of_ne_top {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    expNegENNReal a = Real.exp (-a.toReal) := by
  simp [expNegENNReal, ha]

@[simp] private lemma expNegENNReal_zero : expNegENNReal 0 = 1 := by
  simp [expNegENNReal]

@[simp] private lemma expNegENNReal_top : expNegENNReal ⊤ = 0 := by
  simp [expNegENNReal]

private lemma expNegENNReal_nonneg (a : ℝ≥0∞) : 0 ≤ expNegENNReal a := by
  by_cases ha : a = ⊤
  · simp [ha, expNegENNReal]
  · rw [expNegENNReal_of_ne_top ha]
    exact (Real.exp_pos _).le

private lemma expNegENNReal_le_one (a : ℝ≥0∞) : expNegENNReal a ≤ 1 := by
  by_cases ha : a = ⊤
  · simp [ha, expNegENNReal]
  · rw [expNegENNReal_of_ne_top ha]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)

private lemma expNegENNReal_add (a b : ℝ≥0∞) :
    expNegENNReal (a + b) = expNegENNReal a * expNegENNReal b := by
  by_cases ha : a = ⊤
  · simp [ha, expNegENNReal]
  by_cases hb : b = ⊤
  · simp [hb, expNegENNReal]
  have hab : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha, hb⟩
  rw [expNegENNReal_of_ne_top hab, expNegENNReal_of_ne_top ha, expNegENNReal_of_ne_top hb,
    ENNReal.toReal_add ha hb, neg_add, Real.exp_add]

private lemma expNegENNReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    expNegENNReal (∑ i ∈ s, f i) = ∏ i ∈ s, expNegENNReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, expNegENNReal_add, ih]

private lemma expNegENNReal_mul_nat (a : ℝ≥0∞) (n : ℕ) :
    expNegENNReal (a * (n : ℝ≥0∞)) = expNegENNReal a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, expNegENNReal_add, ih, pow_succ]

private lemma tendsto_expNegENNReal_iSup {a : ℕ → ℝ≥0∞} (ha : Monotone a) :
    Tendsto (fun n => expNegENNReal (a n)) atTop
      (𝓝 (expNegENNReal (⨆ n, a n))) := by
  have hlim : Tendsto a atTop (𝓝 (⨆ n, a n)) := tendsto_atTop_iSup ha
  by_cases hsupTop : (⨆ n, a n) = ⊤
  · rw [hsupTop, expNegENNReal_top]
    by_cases hex : ∃ n, a n = ⊤
    · obtain ⟨n0, hn0⟩ := hex
      have hev : ∀ᶠ n in atTop, a n = ⊤ := by
        filter_upwards [eventually_ge_atTop n0] with n hn
        exact top_le_iff.mp (hn0 ▸ ha hn)
      have hzero : (fun n => expNegENNReal (a n)) =ᶠ[atTop] fun _ => 0 :=
        hev.mono fun n hn => by simp [hn, expNegENNReal]
      exact tendsto_const_nhds.congr' hzero.symm
    · have hne : ∀ n, a n ≠ ⊤ := fun n hn => hex ⟨n, hn⟩
      have htop : Tendsto a atTop (𝓝 ⊤) := by simpa [hsupTop] using hlim
      have htoReal : Tendsto (fun n => (a n).toReal) atTop atTop := by
        rw [tendsto_atTop]
        intro R
        let r : ℝ≥0 := ⟨max R 0 + 1, by
          exact add_nonneg (le_max_right R 0) zero_le_one⟩
        have hgt : ∀ᶠ n in atTop, (r : ℝ≥0∞) < a n :=
          (ENNReal.tendsto_nhds_top_iff_nnreal.mp htop) r
        filter_upwards [hgt] with n hn
        have hnCoe : (r : ℝ≥0∞) < ((a n).toNNReal : ℝ≥0∞) := by
          simpa only [ENNReal.coe_toNNReal (hne n)] using hn
        have hn' : (r : ℝ≥0) < (a n).toNNReal := ENNReal.coe_lt_coe.mp hnCoe
        have hn'' : (r : ℝ) < (a n).toReal := by
          simpa only [ENNReal.coe_toNNReal_eq_toReal] using NNReal.coe_lt_coe.mpr hn'
        have hrR : R < (r : ℝ) := by
          change R < max R 0 + 1
          linarith [le_max_left R 0]
        exact le_of_lt (lt_trans hrR hn'')
      have hexp : Tendsto (fun n => Real.exp (-(a n).toReal)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htoReal)
      refine hexp.congr' (Filter.Eventually.of_forall fun n => ?_)
      exact (expNegENNReal_of_ne_top (hne n)).symm
  · have hsupNe : (⨆ n, a n) ≠ ⊤ := hsupTop
    have hne : ∀ n, a n ≠ ⊤ := by
      intro n hn
      exact hsupTop (top_le_iff.mp (hn ▸ le_iSup a n))
    have hto : Tendsto (fun n => (a n).toReal) atTop (𝓝 ((⨆ n, a n).toReal)) :=
      (ENNReal.tendsto_toReal hsupNe).comp hlim
    have hexp : Tendsto (fun n => Real.exp (-(a n).toReal)) atTop
        (𝓝 (Real.exp (-(⨆ n, a n).toReal))) :=
      (Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp hto
    have hfun : (fun n => Real.exp (-(a n).toReal)) = (fun n => expNegENNReal (a n)) := by
      funext n
      exact (expNegENNReal_of_ne_top (hne n)).symm
    rw [hfun, ← expNegENNReal_of_ne_top hsupNe] at hexp
    exact hexp

private lemma lintegral_sum_indicator {M : Type*} [MeasurableSpace M] {ι : Type*} [Fintype ι]
    (μ : Measure M) (A : ι → Set M) (hA : ∀ i, MeasurableSet (A i)) (c : ι → ℝ≥0∞) :
    ∫⁻ p, (∑ i, (A i).indicator (fun _ => c i) p) ∂μ = ∑ i, c i * μ (A i) := by
  have hmeas : ∀ i, Measurable (fun p : M => (A i).indicator (fun _ => c i) p) := fun i =>
    measurable_const.indicator (hA i)
  rw [lintegral_finsetSum Finset.univ (fun i _ => hmeas i)]
  apply Finset.sum_congr rfl
  intro i _
  exact lintegral_indicator_const (hA i) (c i)

private lemma finite_partition_formula {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure M} {η : Measure M}
    (hξ : IsPoissonRandomMeasure P ξ η) {ι : Type*} [Fintype ι]
    (A : ι → Set M) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, η (A i) < ⊤)
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (c : ι → ℝ≥0∞) :
    ∫ ω, expNegENNReal (∫⁻ p, (∑ i, (A i).indicator (fun _ => c i) p) ∂ξ ω) ∂P =
      expNegENNReal (∫⁻ p, ENNReal.ofReal (1 - expNegENNReal
        (∑ i, (A i).indicator (fun _ => c i) p)) ∂η) := by
  classical
  let F : M → ℝ≥0∞ := fun p => ∑ i, (A i).indicator (fun _ => c i) p
  have hFmeas : Measurable F := by
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.indicator (hA i)
  have hFint (μ : Measure M) : ∫⁻ p, F p ∂μ = ∑ i, c i * μ (A i) :=
    lintegral_sum_indicator μ A hA c
  let MCount : ι → Ω → ℕ := fun i ω => poissonCount (ξ ω) (A i)
  have hMmeas : ∀ i, Measurable (MCount i) := fun i => measurable_poissonCount hξ (hA i)
  have hMind : iIndepFun MCount P := iIndepFun_poissonCount hξ A hA hfin hd
  have hcount : ∀ᵐ ω ∂P, ∀ i, (MCount i ω : ℝ≥0∞) = ξ ω (A i) := by
    rw [ae_all_iff]
    exact fun i => ae_poissonCount_cast hξ (hA i) (hfin i)
  let z : ι → ℝ := fun i => expNegENNReal (c i)
  let Y : ι → Ω → ℝ := fun i ω => z i ^ MCount i ω
  have hYmeas : ∀ i, Measurable (Y i) := by
    intro i
    exact (Measurable.of_discrete (f := fun n : ℕ => z i ^ n)).comp (hMmeas i)
  have hYeq : ∀ᵐ ω ∂P, expNegENNReal (∫⁻ p, F p ∂ξ ω) = ∏ i, Y i ω := by
    filter_upwards [hcount] with ω hω
    calc
      expNegENNReal (∫⁻ p, F p ∂ξ ω)
          = expNegENNReal (∑ i, c i * (MCount i ω : ℝ≥0∞)) := by
              rw [hFint]
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              rw [hω i]
      _ = ∏ i, expNegENNReal (c i * (MCount i ω : ℝ≥0∞)) :=
            expNegENNReal_sum Finset.univ (fun i => c i * (MCount i ω : ℝ≥0∞))
      _ = ∏ i, Y i ω := by
            apply Finset.prod_congr rfl
            intro i _
            exact expNegENNReal_mul_nat (c i) (MCount i ω)
  have hYind : iIndepFun Y P := by
    have h := hMind.comp (fun (i : ι) (n : ℕ) => z i ^ n) (fun i => Measurable.of_discrete)
    simpa only [Y, Function.comp_def] using h
  have hYint : ∫ ω, ∏ i, Y i ω ∂P = ∏ i, ∫ ω, Y i ω ∂P :=
    hYind.integral_fun_prod_eq_prod_integral
      (fun i => (hYmeas i).aestronglyMeasurable)
  have hIntY (i : ι) : ∫ ω, Y i ω ∂P =
      Real.exp (((η (A i)).toNNReal : ℝ) * (z i - 1)) := by
    have hm := hMmeas i
    have hgd : AEStronglyMeasurable (fun n : ℕ => z i ^ n)
        (P.map (MCount i)) := (Measurable.of_discrete).aestronglyMeasurable
    calc
      ∫ ω, Y i ω ∂P = ∫ ω, (fun n : ℕ => z i ^ n) (MCount i ω) ∂P := rfl
      _ = ∫ n, z i ^ n ∂(P.map (MCount i)) := by
            rw [integral_map hm.aemeasurable hgd]
      _ = ∫ n, z i ^ n ∂poissonMeasure ((η (A i)).toNNReal) := by
            have hmapM : P.map (MCount i) = poissonMeasure ((η (A i)).toNNReal) := by
              simpa only [MCount, poissonCount] using hξ.poisson (A i) (hA i) (hfin i)
            rw [hmapM]
      _ = Real.exp (((η (A i)).toNNReal : ℝ) * (z i - 1)) :=
            LevyMaps.PoissonMGF.integral_power ((η (A i)).toNNReal) (z i)
              (expNegENNReal_nonneg (c i))
  have hLHS : ∫ ω, expNegENNReal (∫⁻ p, F p ∂ξ ω) ∂P =
      Real.exp (∑ i, ((η (A i)).toNNReal : ℝ) * (z i - 1)) := by
    calc
      ∫ ω, expNegENNReal (∫⁻ p, F p ∂ξ ω) ∂P = ∫ ω, ∏ i, Y i ω ∂P := by
        rw [← integral_congr_ae hYeq]
      _ = ∏ i, ∫ ω, Y i ω ∂P := hYint
      _ = ∏ i, Real.exp (((η (A i)).toNNReal : ℝ) * (z i - 1)) := by
        apply Finset.prod_congr rfl
        intro i _
        exact hIntY i
      _ = Real.exp (∑ i, ((η (A i)).toNNReal : ℝ) * (z i - 1)) := by
        rw [Real.exp_sum]
  let w : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (1 - z i)
  have hRfun : (fun p => ENNReal.ofReal (1 - expNegENNReal (F p))) =
      (fun p => ∑ i, (A i).indicator (fun _ => w i) p) := by
    funext p
    by_cases hp : ∃ i, p ∈ A i
    · obtain ⟨j, hpj⟩ := hp
      have hFp : F p = c j := by
        have h0 : (∑ i, (A i).indicator (fun _ => c i) p) =
            (A j).indicator (fun _ => c j) p := by
          refine Finset.sum_eq_single (s := Finset.univ)
            (f := fun i => (A i).indicator (fun _ => c i) p) j ?_ ?_
          · intro i _ hij
            have hnot : p ∉ A i := fun h => Set.disjoint_left.mp (hd hij) h hpj
            simp [hnot]
          · intro hj
            exact (hj (Finset.mem_univ j)).elim
        simpa [F, hpj] using h0
      have hsum : (∑ i, (A i).indicator (fun _ => w i) p) = w j := by
        have h0 : (∑ i, (A i).indicator (fun _ => w i) p) =
            (A j).indicator (fun _ => w j) p := by
          refine Finset.sum_eq_single (s := Finset.univ)
            (f := fun i => (A i).indicator (fun _ => w i) p) j ?_ ?_
          · intro i _ hij
            have hnot : p ∉ A i := fun h => Set.disjoint_left.mp (hd hij) h hpj
            simp [hnot]
          · intro hj
            exact (hj (Finset.mem_univ j)).elim
        simpa [hpj] using h0
      rw [hFp, hsum]
    · push Not at hp
      have hFp : F p = 0 := by
        change (∑ i, (A i).indicator (fun _ => c i) p) = 0
        apply Finset.sum_eq_zero
        intro i _
        have hnot := hp i
        simp [hnot]
      have hsum : (∑ i, (A i).indicator (fun _ => w i) p) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hnot := hp i
        simp [hnot]
      rw [hFp, hsum]
      simp
  have hRlin : ∫⁻ p, ENNReal.ofReal (1 - expNegENNReal (F p)) ∂η =
      ∑ i, w i * η (A i) := by
    rw [hRfun]
    exact lintegral_sum_indicator η A hA w
  have hterm (i : ι) : expNegENNReal (w i * η (A i)) =
      Real.exp (((η (A i)).toNNReal : ℝ) * (z i - 1)) := by
    have hwtop : w i ≠ ⊤ := ENNReal.ofReal_ne_top
    have hprodtop : w i * η (A i) ≠ ⊤ := ENNReal.mul_ne_top hwtop (hfin i).ne
    have hnonneg : 0 ≤ 1 - z i := sub_nonneg.mpr (by
      dsimp [z]
      exact expNegENNReal_le_one (c i))
    rw [expNegENNReal_of_ne_top hprodtop, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hnonneg]
    have hcoeeq : ((η (A i)).toReal) = ((η (A i)).toNNReal : ℝ) := rfl
    rw [hcoeeq]
    congr 1
    ring
  have hRHS : expNegENNReal (∫⁻ p, ENNReal.ofReal (1 - expNegENNReal (F p)) ∂η) =
      Real.exp (∑ i, ((η (A i)).toNNReal : ℝ) * (z i - 1)) := by
    rw [hRlin]
    calc
      expNegENNReal (∑ i, w i * η (A i))
          = ∏ i, expNegENNReal (w i * η (A i)) :=
              expNegENNReal_sum Finset.univ (fun i => w i * η (A i))
      _ = ∏ i, Real.exp (((η (A i)).toNNReal : ℝ) * (z i - 1)) := by
            apply Finset.prod_congr rfl
            intro i _
            exact hterm i
      _ = Real.exp (∑ i, ((η (A i)).toNNReal : ℝ) * (z i - 1)) := by
            rw [Real.exp_sum]
  change ∫ ω, expNegENNReal (∫⁻ p, F p ∂ξ ω) ∂P =
    expNegENNReal (∫⁻ p, ENNReal.ofReal (1 - expNegENNReal (F p)) ∂η)
  rw [hLHS, hRHS]

private lemma simpleFunc_formula {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure M} {η : Measure M}
    (hξ : IsPoissonRandomMeasure P ξ η) (h : SimpleFunc M ℝ≥0∞)
    (hfin : η (Function.support (fun p => h p)) < ⊤) :
    ∫ ω, expNegENNReal (∫⁻ p, h p ∂ξ ω) ∂P =
      expNegENNReal (∫⁻ p, ENNReal.ofReal (1 - expNegENNReal (h p)) ∂η) := by
  classical
  let s : Finset ℝ≥0∞ := h.range.filter (fun c => c ≠ 0)
  let ι := {c : ℝ≥0∞ // c ∈ s}
  let A : ι → Set M := fun i => h ⁻¹' {i.1}
  let c : ι → ℝ≥0∞ := fun i => i.1
  have hA (i : ι) : MeasurableSet (A i) := h.measurableSet_preimage {i.1}
  have hηA (i : ι) : η (A i) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono ?_) hfin
    intro p hp
    exact Function.mem_support.mpr (by
      have hi : i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
      intro hzero
      exact hi (hp.symm.trans hzero))
  have hd : Pairwise fun i j : ι => Disjoint (A i) (A j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hpi hpj
    apply hij
    apply Subtype.ext
    have hpi' : h p = i.1 := hpi
    have hpj' : h p = j.1 := hpj
    exact hpi'.symm.trans hpj'
  have hrep : ∀ p : M, h p = ∑ i : ι, (A i).indicator (fun _ => c i) p := by
    intro p
    by_cases hp0 : h p = 0
    · rw [hp0]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hi0 : i.1 ≠ 0 := (Finset.mem_filter.mp i.2).2
      have hnot : p ∉ A i := by
        intro hmem
        apply hi0
        rw [← hmem]
        exact hp0
      simp [hnot]
    · let j : ι := ⟨h p, Finset.mem_filter.mpr ⟨h.mem_range_self p, hp0⟩⟩
      have h0 : (∑ i : ι, (A i).indicator (fun _ => c i) p) =
          (A j).indicator (fun _ => c j) p := by
        refine Finset.sum_eq_single (s := Finset.univ)
          (f := fun i : ι => (A i).indicator (fun _ => c i) p) j ?_ ?_
        · intro i _ hij
          have hnot : p ∉ A i := by
            intro hmem
            have hEq : h p = i.1 := hmem
            apply hij
            apply Subtype.ext
            exact hEq.symm.trans rfl
          simp [hnot]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      have hpj : p ∈ A j := rfl
      simpa [A, c, j, hpj] using h0.symm
  calc
    ∫ ω, expNegENNReal (∫⁻ p, h p ∂ξ ω) ∂P
        = ∫ ω, expNegENNReal
            (∫⁻ p, (∑ i : ι, (A i).indicator (fun _ => c i) p) ∂ξ ω) ∂P := by
          congr 1 with ω
          rw [show (fun p => h p) = (fun p => ∑ i : ι, (A i).indicator (fun _ => c i) p)
            from funext hrep]
    _ = expNegENNReal (∫⁻ p, ENNReal.ofReal
          (1 - expNegENNReal (∑ i : ι, (A i).indicator (fun _ => c i) p)) ∂η) :=
        finite_partition_formula hξ A hA hηA hd c
    _ = expNegENNReal (∫⁻ p, ENNReal.ofReal (1 - expNegENNReal (h p)) ∂η) := by
        apply congrArg expNegENNReal
        apply lintegral_congr
        intro p
        rw [hrep p]

private lemma expNegENNReal_anti {a b : ℝ≥0∞} (hab : a ≤ b) :
    expNegENNReal b ≤ expNegENNReal a := by
  by_cases hb : b = ⊤
  · rw [hb, expNegENNReal_top]
    exact expNegENNReal_nonneg a
  have ha : a ≠ ⊤ := fun ha => hb (top_le_iff.mp (ha ▸ hab))
  rw [expNegENNReal_of_ne_top ha, expNegENNReal_of_ne_top hb]
  exact Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono hb hab))

private lemma measurable_expNegENNReal : Measurable expNegENNReal := by
  have hset : MeasurableSet ({⊤} : Set ℝ≥0∞) := measurableSet_singleton _
  have hexp : Measurable (fun a : ℝ≥0∞ => Real.exp (-a.toReal)) :=
    Real.measurable_exp.comp (measurable_neg.comp ENNReal.measurable_toReal)
  change Measurable (fun x : ℝ≥0∞ =>
    if x ∈ ({⊤} : Set ℝ≥0∞) then (0 : ℝ) else Real.exp (-x.toReal))
  exact Measurable.ite hset measurable_const hexp

private lemma formula_of_finite_exhaustion {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure M} {η : Measure M}
    (hξ : IsPoissonRandomMeasure P ξ η) {f : M → ℝ≥0∞} (hf : Measurable f)
    {S : ℕ → Set M} (hSmeas : ∀ n, MeasurableSet (S n)) (hSmono : Monotone S)
    (hSfin : ∀ n, η (S n) < ⊤) (hcov : ∀ p, f p ≠ 0 → ∃ n, p ∈ S n) :
    ∫ ω, expNegENNReal (∫⁻ p, f p ∂ξ ω) ∂P =
      expNegENNReal (∫⁻ p, ENNReal.ofReal (1 - expNegENNReal (f p)) ∂η) := by
  classical
  let f_n : ℕ → SimpleFunc M ℝ≥0∞ := fun n => (SimpleFunc.eapprox f n).restrict (S n)
  have hfn_coe (n : ℕ) (p : M) : f_n n p = (S n).indicator (fun p => SimpleFunc.eapprox f n p) p := by
    dsimp [f_n]
    rw [SimpleFunc.coe_restrict _ (hSmeas n)]
  have hfn_mono_p (p : M) : Monotone (fun n => f_n n p) := by
    intro a b hab
    change f_n a p ≤ f_n b p
    rw [hfn_coe a p, hfn_coe b p]
    by_cases hp : p ∈ S a
    · have hpb : p ∈ S b := hSmono hab hp
      simp only [Set.indicator_of_mem hp, Set.indicator_of_mem hpb]
      exact SimpleFunc.monotone_eapprox f hab p
    · simp only [Set.indicator_of_notMem hp]
      exact bot_le
  have hfn_le_f (n : ℕ) (p : M) : f_n n p ≤ f p := by
    rw [hfn_coe n p]
    by_cases hp : p ∈ S n
    · rw [Set.indicator_of_mem hp]
      rw [← SimpleFunc.iSup_eapprox_apply hf p]
      exact le_iSup (fun k => SimpleFunc.eapprox f k p) n
    · rw [Set.indicator_of_notMem hp]
      exact bot_le
  have hfn_sup (p : M) : ⨆ n, f_n n p = f p := by
    apply le_antisymm
    · exact iSup_le fun n => hfn_le_f n p
    · by_cases hp0 : f p = 0
      · simp [hp0]
      · obtain ⟨n0, hn0⟩ := hcov p hp0
        rw [← SimpleFunc.iSup_eapprox_apply hf p]
        apply iSup_le
        intro n
        let m := max n n0
        have hpm : p ∈ S m := hSmono (le_max_right n n0) hn0
        have hm : f_n m p = SimpleFunc.eapprox f m p := by
          rw [hfn_coe m p, Set.indicator_of_mem hpm]
        have hle : SimpleFunc.eapprox f n p ≤ f_n m p := by
          rw [hm]
          exact SimpleFunc.monotone_eapprox f (le_max_left n n0) p
        exact hle.trans (le_iSup (fun k => f_n k p) m)
  have hfn_tend (p : M) : Tendsto (fun n => f_n n p) atTop (𝓝 (f p)) := by
    have h := tendsto_atTop_iSup (hfn_mono_p p)
    simpa only [hfn_sup p] using h
  have hfn_meas (n : ℕ) : Measurable (fun p => f_n n p) := (f_n n).measurable
  have hSNSupp (n : ℕ) : η (Function.support (fun p => f_n n p)) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono ?_) (hSfin n)
    intro p hp
    change f_n n p ≠ 0 at hp
    by_contra hpS
    exact hp (by rw [hfn_coe n p, Set.indicator_of_notMem hpS])
  have hsimple (n : ℕ) :
      ∫ ω, expNegENNReal (∫⁻ p, f_n n p ∂ξ ω) ∂P =
        expNegENNReal (∫⁻ p, ENNReal.ofReal (1 - expNegENNReal (f_n n p)) ∂η) :=
    simpleFunc_formula hξ (f_n n) (hSNSupp n)
  let Z : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ p, f_n n p ∂ξ ω
  let Zlim : Ω → ℝ≥0∞ := fun ω => ∫⁻ p, f p ∂ξ ω
  have hZmeas (n : ℕ) : Measurable (Z n) :=
    (Measure.measurable_lintegral (hfn_meas n)).comp hξ.measurable
  have hZmono : Monotone Z := by
    intro a b hab ω
    exact lintegral_mono fun p => hfn_mono_p p hab
  have hZtend (ω : Ω) : Tendsto (fun n => Z n ω) atTop (𝓝 (Zlim ω)) := by
    exact lintegral_tendsto_of_tendsto_of_monotone (μ := ξ ω)
      (fun n => (hfn_meas n).aemeasurable)
      (Filter.Eventually.of_forall (fun p => hfn_mono_p p))
      (Filter.Eventually.of_forall (fun p => hfn_tend p))
  have hZsup (ω : Ω) : ⨆ n, Z n ω = Zlim ω := by
    exact tendsto_nhds_unique (tendsto_atTop_iSup (fun a b hab => hZmono hab ω)) (hZtend ω)
  have hZtendφ (ω : Ω) :
      Tendsto (fun n => expNegENNReal (Z n ω)) atTop (𝓝 (expNegENNReal (Zlim ω))) := by
    simpa only [hZsup ω] using tendsto_expNegENNReal_iSup (fun a b hab => hZmono hab ω)
  let A : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ p, ENNReal.ofReal (1 - expNegENNReal (f_n n p)) ∂η
  let Alim : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (1 - expNegENNReal (f p)) ∂η
  let g : ℕ → M → ℝ≥0∞ := fun n p => ENNReal.ofReal (1 - expNegENNReal (f_n n p))
  let glim : M → ℝ≥0∞ := fun p => ENNReal.ofReal (1 - expNegENNReal (f p))
  have hg_meas (n : ℕ) : Measurable (g n) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (measurable_expNegENNReal.comp (hfn_meas n)))))
  have hglim_meas : Measurable glim :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.sub (measurable_expNegENNReal.comp hf))
  have hg_mono_p (p : M) : Monotone (fun n => g n p) := by
    intro a b hab
    have hsub : 1 - expNegENNReal (f_n b p) ≥ 1 - expNegENNReal (f_n a p) := by
      have hle : expNegENNReal (f_n b p) ≤ expNegENNReal (f_n a p) := by
        -- φ is antitone
        by_cases htop : f_n a p = ⊤
        · have : f_n a p ≤ f_n b p := hfn_mono_p p hab
          have htopb : f_n b p = ⊤ := top_le_iff.mp (htop ▸ this)
          simp [htop, htopb, expNegENNReal]
        · have hsup : Tendsto (fun k => f_n k p) atTop (𝓝 (f p)) := hfn_tend p
          have hle_val : f_n a p ≤ f_n b p := hfn_mono_p p hab
          exact expNegENNReal_anti hle_val
      linarith
    exact ENNReal.ofReal_le_ofReal hsub
  have hg_tend (p : M) : Tendsto (fun n => g n p) atTop (𝓝 (glim p)) := by
    have hφ : Tendsto (fun n => expNegENNReal (f_n n p)) atTop
        (𝓝 (expNegENNReal (f p))) := by
      have hsupf : ⨆ n, f_n n p = f p := hfn_sup p
      simpa only [hsupf] using tendsto_expNegENNReal_iSup (hfn_mono_p p)
    have hsub : Tendsto (fun n => 1 - expNegENNReal (f_n n p)) atTop
        (𝓝 (1 - expNegENNReal (f p))) := tendsto_const_nhds.sub hφ
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
  have hAtend : Tendsto A atTop (𝓝 Alim) := by
    exact lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hg_meas n).aemeasurable)
      (Filter.Eventually.of_forall hg_mono_p)
      (Filter.Eventually.of_forall hg_tend)
  have hAmono : Monotone A := by
    intro a b hab
    exact lintegral_mono fun p => hg_mono_p p hab
  have hAsup : ⨆ n, A n = Alim :=
    tendsto_nhds_unique (tendsto_atTop_iSup hAmono) hAtend
  have hAtendφ : Tendsto (fun n => expNegENNReal (A n)) atTop
      (𝓝 (expNegENNReal Alim)) := by
    simpa only [hAsup] using tendsto_expNegENNReal_iSup hAmono
  have hLtend : Tendsto (fun n => ∫ ω, expNegENNReal (Z n ω) ∂P) atTop
      (𝓝 (∫ ω, expNegENNReal (Zlim ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : Ω => (1 : ℝ))
      (fun n => ((measurable_expNegENNReal.comp (hZmeas n)).aestronglyMeasurable))
      (integrable_const 1)
      (fun n => Filter.Eventually.of_forall fun ω => ?_)
      (Filter.Eventually.of_forall hZtendφ)
    rw [Real.norm_eq_abs, abs_of_nonneg (expNegENNReal_nonneg _)]
    exact expNegENNReal_le_one _
  have hLtend' : Tendsto (fun n => expNegENNReal (A n)) atTop
      (𝓝 (∫ ω, expNegENNReal (Zlim ω) ∂P)) := by
    have hEq : (fun n => ∫ ω, expNegENNReal (Z n ω) ∂P) =
        (fun n => expNegENNReal (A n)) := by
      funext n
      exact hsimple n
    rwa [hEq] at hLtend
  have hlimEq : expNegENNReal Alim = ∫ ω, expNegENNReal (Zlim ω) ∂P :=
    tendsto_nhds_unique hAtendφ hLtend'
  exact hlimEq.symm

private lemma one_sub_exp_neg_le_min_one {t : ℝ} (_ht : 0 ≤ t) :
    1 - Real.exp (-t) ≤ min (1 : ℝ) t := by
  apply le_min
  · linarith [Real.exp_pos (-t)]
  · have h := Real.add_one_le_exp (-t)
    linarith

private lemma finite_exhaustion_of_min_one_lintegral {M : Type*} [MeasurableSpace M]
    {η : Measure M} {g : M → ℝ≥0} (hg : Measurable g)
    (hfin : ∫⁻ p, ((min 1 (g p) : ℝ≥0) : ℝ≥0∞) ∂η < ⊤) :
    ∃ S : ℕ → Set M, (∀ n, MeasurableSet (S n)) ∧ Monotone S ∧
      (∀ n, η (S n) < ⊤) ∧ ∀ p, (g p : ℝ≥0∞) ≠ 0 → ∃ n, p ∈ S n := by
  classical
  let S : ℕ → Set M := fun n => {p | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (g p : ℝ≥0∞)}
  have hSmeas : ∀ n, MeasurableSet (S n) := fun n =>
    measurableSet_le measurable_const hg.coe_nnreal_ennreal
  have hSmono : Monotone S := by
    intro n m hnm p hp
    have hcast : ((n + 1 : ℕ) : ℝ≥0∞) ≤ ((m + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast Nat.succ_le_succ hnm
    exact le_trans (ENNReal.inv_le_inv' hcast) hp
  have hSfin : ∀ n, η (S n) < ⊤ := by
    intro n
    let c : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
    have hc0 : c ≠ 0 := by simp [c]
    have hc1 : c ≤ 1 := by
      dsimp [c]
      rw [ENNReal.inv_le_one]
      exact_mod_cast Nat.succ_pos n
    have hbound : c * η (S n) ≤
        ∫⁻ p, ((min 1 (g p) : ℝ≥0) : ℝ≥0∞) ∂η := by
      rw [← lintegral_indicator_const (hSmeas n) c]
      apply lintegral_mono
      intro p
      by_cases hp : p ∈ S n
      · rw [Set.indicator_of_mem hp]
        have hp' : c ≤ (g p : ℝ≥0∞) := hp
        have hmin : c ≤ min (1 : ℝ≥0∞) (g p : ℝ≥0∞) := le_min hc1 hp'
        simpa only [ENNReal.coe_min, ENNReal.coe_one] using hmin
      · rw [Set.indicator_of_notMem hp]
        exact bot_le
    have hprodlt : c * η (S n) < ⊤ := lt_of_le_of_lt hbound hfin
    have hne : η (S n) ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top hc0] at hprodlt
      exact (lt_irrefl _ hprodlt)
    exact lt_top_iff_ne_top.mpr hne
  have hcov : ∀ p, (g p : ℝ≥0∞) ≠ 0 → ∃ n, p ∈ S n := by
    intro p hp
    let r : ℝ≥0 := g p
    have hrpos : 0 < (r : ℝ) := by
      have hrne : r ≠ 0 := by
        intro hzero
        exact hp (by simp [r, hzero])
      exact_mod_cast pos_iff_ne_zero.mpr hrne
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r : ℝ))
    refine ⟨N, ?_⟩
    have hrN : 1 ≤ (N + 1 : ℝ) * (r : ℝ) := by
      have hN' : (1 : ℝ) / (r : ℝ) < N + 1 := lt_trans hN (by norm_num)
      have := (div_lt_iff₀ hrpos).mp hN'
      linarith
    let rN : ℝ≥0 := (N + 1 : ℕ)
    have hrNN : (1 : ℝ≥0) ≤ rN * r := by
      apply NNReal.coe_le_coe.mp
      simpa [rN] using hrN
    have hinv : rN⁻¹ ≤ r := NNReal.inv_le_of_le_mul hrNN
    have hcast : ((rN : ℝ≥0∞)⁻¹) ≤ (g p : ℝ≥0∞) := by
      rw [← ENNReal.coe_inv (show rN ≠ 0 by simp [rN])]
      exact ENNReal.coe_le_coe.mpr (by simpa [r] using hinv)
    change ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (g p : ℝ≥0∞)
    simpa [rN] using hcast
  exact ⟨S, hSmeas, hSmono, hSfin, hcov⟩

/-- There is a Poisson random measure of any sigma-finite intensity. -/
theorem exists_isPoissonRandomMeasure_sigmaFinite {M : Type u} [MeasurableSpace M] (η : Measure M) [SigmaFinite η] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ : Ω → Measure M),
      IsPoissonRandomMeasure P ξ η := by
  classical
  let S : ℕ → Set M := fun n => disjointed (spanningSets η) n
  have hSmeas : ∀ n, MeasurableSet (S n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets η)
  have hSfin : ∀ n, η (S n) < ⊤ := fun n =>
    (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top η n)
  let ηi : ℕ → Measure M := fun n => η.restrict (S n)
  have hηiFin : ∀ n, IsFiniteMeasure (ηi n) := fun n => ⟨by
    rw [Measure.restrict_apply_univ]
    exact hSfin n⟩
  let : ∀ n, IsFiniteMeasure (ηi n) := hηiFin
  have hex : ∀ n, ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ξ : Ω → Measure M),
      IsPoissonRandomMeasure P ξ (ηi n) := fun n =>
    exists_isPoissonRandomMeasure_finite (ηi n)
  choose Ω mΩ P hP ξ hξ using hex
  let : ∀ n, MeasurableSpace (Ω n) := mΩ
  let : ∀ n, IsProbabilityMeasure (P n) := hP
  let Ωall := ∀ n, Ω n
  let Pall := Measure.infinitePi P
  let ζ : Ωall → ℕ → Measure M := fun ω n => ξ n (ω n)
  have hζ : ∀ n, IsPoissonRandomMeasure Pall (fun ω => ζ ω n) (ηi n) := by
    intro n
    have hmap : Pall.map (fun ω : Ωall => ω n) = P n := Measure.infinitePi_map_eval P n
    exact BGW.Fragmentation.MarkedPoissonCuts.prm_comp_of_map_eq
      (measurable_pi_apply n) hmap (hξ n)
  have hindep : iIndepFun (fun n ω => ζ ω n) Pall :=
    iIndepFun_infinitePi (P := P) (X := ξ) (fun n => (hξ n).measurable)
  have hsum := BGW.Fragmentation.MarkedPoissonCuts.independent_sum_prm
    (P := Pall) (ζ := ζ) (η := ηi) hζ hindep
  have hηsum : Measure.sum ηi = η := by
    simpa [ηi, S] using (MeasureTheory.sum_restrict_disjointed_spanningSets η η)
  refine ⟨Ωall, inferInstance, Pall, inferInstance, fun ω => Measure.sum fun n => ζ ω n, ?_⟩
  rw [hηsum] at hsum
  exact hsum

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : Ω → Measure M} {η : Measure M}

/-- The integral of `g` against a Poisson random measure is finite almost surely if `min 1 g` is integrable against the
intensity. -/
theorem ae_lintegral_poisson_lt_top (hξ : IsPoissonRandomMeasure P ξ η) {g : M → ℝ≥0} (hg : Measurable g)
    (hfin : ∫⁻ p, ((min 1 (g p) : ℝ≥0) : ℝ≥0∞) ∂η < ∞) : ∀ᵐ ω ∂P, ∫⁻ p, (g p : ℝ≥0∞) ∂ξ ω < ∞ := by
  classical
  have hgE : Measurable (fun p : M => (g p : ℝ≥0∞)) := hg.coe_nnreal_ennreal
  let X : Ω → ℝ≥0∞ := fun ω => ∫⁻ p, (g p : ℝ≥0∞) ∂ξ ω
  have hXmeas : Measurable X :=
    (Measure.measurable_lintegral hgE).comp hξ.measurable
  let E : Set Ω := {ω | X ω < ⊤}
  have hEmeas : MeasurableSet E := measurableSet_lt hXmeas measurable_const
  obtain ⟨S, hSmeas, hSmono, hSfin, hcov⟩ :=
    finite_exhaustion_of_min_one_lintegral (η := η) hg hfin
  let lam : ℕ → ℝ≥0∞ := fun n => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hlam0 : ∀ n, lam n ≠ 0 := fun n => by simp [lam]
  have hlamTop : ∀ n, lam n ≠ ⊤ := fun n => by simp [lam]
  have hlamLe : ∀ n, lam n ≤ 1 := fun n => by
    dsimp [lam]
    rw [ENNReal.inv_le_one]
    exact_mod_cast Nat.succ_pos n
  have hlamTend : Tendsto lam atTop (𝓝 0) := by
    simpa only [Function.comp_def, lam, Nat.cast_add, Nat.cast_one] using
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hlamReal : Tendsto (fun n => (lam n).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (f := lam) (hf := hlamTop)).mpr hlamTend
  let L : ℕ → ℝ := fun n => ∫ ω, expNegENNReal (lam n * X ω) ∂P
  let A : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ p, ENNReal.ofReal (1 - expNegENNReal (lam n * (g p : ℝ≥0∞))) ∂η
  have hform (n : ℕ) : L n = expNegENNReal (A n) := by
    have hmeasn : Measurable (fun p : M => lam n * (g p : ℝ≥0∞)) :=
      measurable_const.mul hgE
    have hcovn : ∀ p, lam n * (g p : ℝ≥0∞) ≠ 0 → ∃ m, p ∈ S m := by
      intro p hp
      apply hcov p
      intro hg0
      exact hp (by simp [hg0])
    have h := formula_of_finite_exhaustion hξ hmeasn hSmeas hSmono hSfin hcovn
    simpa only [L, A, X, lintegral_const_mul (lam n) hgE] using h
  have hpointL (ω : Ω) :
      Tendsto (fun n => expNegENNReal (lam n * X ω)) atTop
        (𝓝 (if X ω < ⊤ then (1 : ℝ) else 0)) := by
    by_cases hX : X ω < ⊤
    · rw [show (if X ω < ⊤ then (1 : ℝ) else 0) = 1 by simp [hX]]
      have hprod_top (n : ℕ) : lam n * X ω ≠ ⊤ := ENNReal.mul_ne_top (hlamTop n) hX.ne
      have hfun : (fun n => expNegENNReal (lam n * X ω)) =
          (fun n => Real.exp (-(lam n * X ω).toReal)) := by
        funext n
        rw [expNegENNReal_of_ne_top (hprod_top n)]
      rw [hfun]
      have htoReal : Tendsto (fun n => (lam n * X ω).toReal) atTop (𝓝 0) := by
        have h := hlamReal.mul_const (X ω).toReal
        simpa only [ENNReal.toReal_mul, zero_mul] using h
      have hneg : Tendsto (fun n => -(lam n * X ω).toReal) atTop (𝓝 0) := by
        simpa using htoReal.neg
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.continuousAt.tendsto.comp hneg)
    · rw [show (if X ω < ⊤ then (1 : ℝ) else 0) = 0 by simp [hX]]
      have htop : X ω = ⊤ := top_le_iff.mp (le_of_not_gt hX)
      have hconst : (fun n => expNegENNReal (lam n * X ω)) = fun _ => (0 : ℝ) := by
        funext n
        rw [htop, ENNReal.mul_top (hlam0 n)]
        simp
      rw [hconst]
      exact tendsto_const_nhds
  have hLtend : Tendsto L atTop
      (𝓝 (∫ ω, (if X ω < ⊤ then (1 : ℝ) else 0) ∂P)) := by
    have hmeasL (n : ℕ) : AEStronglyMeasurable (fun ω => expNegENNReal (lam n * X ω)) P :=
      (measurable_expNegENNReal.comp (measurable_const.mul hXmeas)).aestronglyMeasurable
    exact tendsto_integral_of_dominated_convergence (μ := P)
      (f := fun ω => if X ω < ⊤ then (1 : ℝ) else 0) (fun _ : Ω => (1 : ℝ))
      hmeasL (integrable_const 1)
      (fun n => Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (expNegENNReal_nonneg _)]
        exact expNegENNReal_le_one _)
      (Filter.Eventually.of_forall hpointL)
  let bound : M → ℝ := fun p => ((min 1 (g p) : ℝ≥0) : ℝ)
  have hbound_meas : Measurable bound :=
    measurable_coe_nnreal_real.comp (measurable_const.min hg)
  have hbound_nonneg : ∀ᵐ p ∂η, 0 ≤ bound p :=
    Filter.Eventually.of_forall fun p => (min 1 (g p)).coe_nonneg
  have hbound_ne_top : (∫⁻ p, ENNReal.ofReal (bound p) ∂η) ≠ ⊤ := by
    have hEq : (fun p => ENNReal.ofReal (bound p)) =
        (fun p => ((min 1 (g p) : ℝ≥0) : ℝ≥0∞)) := by
      funext p
      exact ENNReal.ofReal_coe_nnreal
    rw [hEq]
    exact hfin.ne
  have hbound_int : Integrable bound η :=
    (lintegral_ofReal_ne_top_iff_integrable
      hbound_meas.aestronglyMeasurable hbound_nonneg).mp hbound_ne_top
  let psi : ℕ → M → ℝ := fun n p => 1 - expNegENNReal (lam n * (g p : ℝ≥0∞))
  have hpsi_meas (n : ℕ) : Measurable (psi n) :=
    measurable_const.sub (measurable_expNegENNReal.comp (measurable_const.mul hgE))
  have hprod_finite (n : ℕ) (p : M) : lam n * (g p : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (hlamTop n) ENNReal.coe_ne_top
  have hpsi_nonneg (n : ℕ) (p : M) : 0 ≤ psi n p := by
    dsimp [psi]
    rw [expNegENNReal_of_ne_top (hprod_finite n p)]
    have hx : 0 ≤ (lam n * (g p : ℝ≥0∞)).toReal := ENNReal.toReal_nonneg
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
  have hpsi_le_bound (n : ℕ) (p : M) : psi n p ≤ bound p := by
    have hx : 0 ≤ (lam n * (g p : ℝ≥0∞)).toReal := ENNReal.toReal_nonneg
    have hineq := one_sub_exp_neg_le_min_one (t := (lam n * (g p : ℝ≥0∞)).toReal) hx
    have hψeq : psi n p = 1 - Real.exp (-(lam n * (g p : ℝ≥0∞)).toReal) := by
      dsimp [psi]
      rw [expNegENNReal_of_ne_top (hprod_finite n p)]
    have hlam1 : (lam n).toReal ≤ 1 := by
      have := ENNReal.toReal_mono (a := lam n) (b := 1) (by simp) (hlamLe n)
      simpa using this
    have hprod_le : (lam n * (g p : ℝ≥0∞)).toReal ≤ (g p : ℝ) := by
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
      calc
        (lam n).toReal * (g p : ℝ) ≤ 1 * (g p : ℝ) :=
          mul_le_mul_of_nonneg_right hlam1 (g p).coe_nonneg
        _ = (g p : ℝ) := one_mul _
    have hbound_eq : bound p = min (1 : ℝ) (g p : ℝ) := by
      dsimp [bound]
      rw [NNReal.coe_min, NNReal.coe_one]
    calc
      psi n p = 1 - Real.exp (-(lam n * (g p : ℝ≥0∞)).toReal) := hψeq
      _ ≤ min (1 : ℝ) (lam n * (g p : ℝ≥0∞)).toReal := hineq
      _ ≤ min (1 : ℝ) (g p : ℝ) := min_le_min (le_refl 1) hprod_le
      _ = bound p := hbound_eq.symm
  have hA_finite (n : ℕ) : A n < ⊤ := by
    have hle : A n ≤ ∫⁻ p, ((min 1 (g p) : ℝ≥0) : ℝ≥0∞) ∂η := by
      apply lintegral_mono
      intro p
      calc
        ENNReal.ofReal (psi n p)
            ≤ ENNReal.ofReal (bound p) := ENNReal.ofReal_le_ofReal (hpsi_le_bound n p)
        _ = ((min 1 (g p) : ℝ≥0) : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    exact lt_of_le_of_lt hle hfin
  let I : ℕ → ℝ := fun n => ∫ p, psi n p ∂η
  have hA_toReal (n : ℕ) : (A n).toReal = I n := by
    have h := integral_eq_lintegral_of_nonneg_ae (μ := η) (f := psi n)
      (Filter.Eventually.of_forall (hpsi_nonneg n)) (hpsi_meas n).aestronglyMeasurable
    change I n = (A n).toReal at h
    exact h.symm
  have hpsi_tend (p : M) : Tendsto (fun n => psi n p) atTop (𝓝 0) := by
    have htoReal : Tendsto (fun n => (lam n * (g p : ℝ≥0∞)).toReal) atTop (𝓝 0) := by
      have h := hlamReal.mul_const (g p : ℝ≥0∞).toReal
      simpa only [ENNReal.toReal_mul, zero_mul] using h
    have hφ : Tendsto (fun n => expNegENNReal (lam n * (g p : ℝ≥0∞))) atTop (𝓝 1) := by
      have hfun : (fun n => expNegENNReal (lam n * (g p : ℝ≥0∞))) =
          (fun n => Real.exp (-(lam n * (g p : ℝ≥0∞)).toReal)) := by
        funext n
        rw [expNegENNReal_of_ne_top (hprod_finite n p)]
      rw [hfun]
      have hneg : Tendsto (fun n => -(lam n * (g p : ℝ≥0∞)).toReal) atTop (𝓝 0) := by
        simpa using htoReal.neg
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.continuousAt.tendsto.comp hneg)
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
    have h := hconst.sub hφ
    simpa [psi] using h
  have hItend : Tendsto I atTop (𝓝 0) := by
    have h : Tendsto I atTop (𝓝 (∫ p, (0 : ℝ) ∂η)) := by
      refine tendsto_integral_of_dominated_convergence (μ := η)
        (f := fun _ : M => (0 : ℝ)) bound ?_ hbound_int ?_ ?_
      · intro n
        exact (hpsi_meas n).aestronglyMeasurable
      · intro n
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_of_nonneg (hpsi_nonneg n p)]
        exact hpsi_le_bound n p
      · filter_upwards with p
        exact hpsi_tend p
    simpa using h
  have hReq (n : ℕ) : expNegENNReal (A n) = Real.exp (-I n) := by
    rw [expNegENNReal_of_ne_top (hA_finite n).ne, hA_toReal n]
  have hRtend : Tendsto (fun n => expNegENNReal (A n)) atTop (𝓝 1) := by
    have hfun : (fun n => expNegENNReal (A n)) = fun n => Real.exp (-I n) := funext hReq
    rw [hfun]
    have hneg : Tendsto (fun n => -I n) atTop (𝓝 0) := by
      simpa using hItend.neg
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.continuousAt.tendsto.comp hneg)
  have hLtendOne : Tendsto L atTop (𝓝 1) := by
    have hfun : L = fun n => expNegENNReal (A n) := funext hform
    rw [hfun]
    exact hRtend
  have hintOne : (∫ ω, (if X ω < ⊤ then (1 : ℝ) else 0) ∂P) = 1 :=
    tendsto_nhds_unique hLtend hLtendOne
  have hIndic : (∫ ω, (if X ω < ⊤ then (1 : ℝ) else 0) ∂P) =
      ∫ ω, E.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P := by
    congr 1
    funext ω
    by_cases h : X ω < ⊤ <;> simp [E, h]
  have hIntone : (∫ ω, E.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P) = P.real E :=
    integral_indicator_one (μ := P) hEmeas
  rw [hIndic, hIntone] at hintOne
  have hPE : P E = 1 := by
    have hPE_lt : P E < ⊤ := measure_lt_top P E
    have hreal : (P E).toReal = 1 := by simpa [measureReal_def] using hintOne
    have hof := ENNReal.ofReal_toReal hPE_lt.ne
    rw [hreal] at hof
    simpa using hof.symm
  have hPEc : P Eᶜ = 0 := by
    rw [measure_compl hEmeas (measure_lt_top P E).ne, hPE]
    simp
  rw [ae_iff]
  have hset : {ω : Ω | ¬ X ω < ⊤} = Eᶜ := by
    ext ω
    simp [E]
  rw [hset]
  exact hPEc

/-- **Exponential formula.** `E[exp(-∫ g dξ)] = exp(-∫ (1 - e^{-g}) dη)` for a Poisson random measure `ξ` of intensity
`η`. -/
theorem integral_exp_neg_lintegral_poisson (hξ : IsPoissonRandomMeasure P ξ η) {g : M → ℝ≥0} (hg : Measurable g)
    (hfin : ∫⁻ p, ((min 1 (g p) : ℝ≥0) : ℝ≥0∞) ∂η < ∞) :
    ∫ ω, Real.exp (-(∫⁻ p, (g p : ℝ≥0∞) ∂ξ ω).toReal) ∂P = Real.exp (-∫ p, (1 - Real.exp (-(g p : ℝ))) ∂η) := by
  classical
  have hgE : Measurable (fun p : M => (g p : ℝ≥0∞)) := hg.coe_nnreal_ennreal
  obtain ⟨S, hSmeas, hSmono, hSfin, hcov⟩ :=
    finite_exhaustion_of_min_one_lintegral (η := η) hg hfin
  have hformula := formula_of_finite_exhaustion hξ hgE hSmeas hSmono hSfin hcov
  have hphi_g (p : M) : expNegENNReal (g p : ℝ≥0∞) = Real.exp (-(g p : ℝ)) := by
    have htop : (g p : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    rw [expNegENNReal_of_ne_top htop, ENNReal.coe_toReal]
  have hphi_eq : (fun p : M => ENNReal.ofReal (1 - expNegENNReal (g p : ℝ≥0∞))) =
      (fun p : M => ENNReal.ofReal (1 - Real.exp (-(g p : ℝ)))) := by
    funext p
    rw [hphi_g p]
  let EtaInt : ℝ≥0∞ :=
    ∫⁻ p, ENNReal.ofReal (1 - Real.exp (-(g p : ℝ))) ∂η
  have hEta_le : EtaInt ≤ ∫⁻ p, ((min 1 (g p) : ℝ≥0) : ℝ≥0∞) ∂η := by
    apply lintegral_mono
    intro p
    have hnonneg : 0 ≤ (g p : ℝ) := (g p).coe_nonneg
    have hleR : 1 - Real.exp (-(g p : ℝ)) ≤ (min 1 (g p) : ℝ≥0) := by
      have h := one_sub_exp_neg_le_min_one (t := (g p : ℝ)) hnonneg
      simpa using h
    calc
      ENNReal.ofReal (1 - Real.exp (-(g p : ℝ)))
          ≤ ENNReal.ofReal ((min 1 (g p) : ℝ≥0) : ℝ) := ENNReal.ofReal_le_ofReal hleR
      _ = ((min 1 (g p) : ℝ≥0) : ℝ≥0∞) := by
            rw [ENNReal.ofReal_coe_nnreal]
  have hEta_lt_top : EtaInt < ⊤ := lt_of_le_of_lt hEta_le hfin
  have hEta_ne_top : EtaInt ≠ ⊤ := hEta_lt_top.ne
  have hψ_meas : Measurable (fun p : M => 1 - Real.exp (-(g p : ℝ))) := by
    exact measurable_const.sub
      (Real.measurable_exp.comp (measurable_neg.comp (measurable_coe_nnreal_real.comp hg)))
  have hψ_nonneg : ∀ᵐ p ∂η, 0 ≤ 1 - Real.exp (-(g p : ℝ)) := by
    filter_upwards with p
    have hnonneg : 0 ≤ (g p : ℝ) := (g p).coe_nonneg
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnonneg)]
  have hint_eq : (∫ p, (1 - Real.exp (-(g p : ℝ))) ∂η) = EtaInt.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hψ_nonneg hψ_meas.aestronglyMeasurable]
  have hae := ae_lintegral_poisson_lt_top hξ hg hfin
  have hLHS : ∫ ω, expNegENNReal (∫⁻ p, (g p : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω, Real.exp (-(∫⁻ p, (g p : ℝ≥0∞) ∂ξ ω).toReal) ∂P := by
    apply integral_congr_ae
    filter_upwards [hae] with ω hω
    exact expNegENNReal_of_ne_top hω.ne
  have hRHS : expNegENNReal
      (∫⁻ p, ENNReal.ofReal (1 - expNegENNReal (g p : ℝ≥0∞)) ∂η) =
      Real.exp (-∫ p, (1 - Real.exp (-(g p : ℝ))) ∂η) := by
    rw [hphi_eq]
    change expNegENNReal EtaInt = _
    rw [expNegENNReal_of_ne_top hEta_ne_top, hint_eq]
  rw [hLHS, hRHS] at hformula
  exact hformula

end LevyMaps
