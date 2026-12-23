module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Metrizable.Uniformity

/-!
# From random points to fixed points
-/

@[expose] public section

namespace LevyMaps

open Filter Topology MeasureTheory

private noncomputable def boxKernel {K : Type*} [PseudoMetricSpace K] {q : ℕ} (z : Fin q → K)
    (δ : ℝ) (u : Fin q → K) : ℝ :=
  ∏ j, max 0 (1 - dist (u j) (z j) / δ)

private lemma boxKernel_nonneg {K : Type*} [PseudoMetricSpace K] {q : ℕ} {z : Fin q → K}
    {δ : ℝ} (_hδ : 0 < δ) (u : Fin q → K) : 0 ≤ boxKernel z δ u := by
  unfold boxKernel
  refine Finset.prod_nonneg fun j _ => ?_
  exact le_max_left _ _

private lemma boxKernel_le_one {K : Type*} [PseudoMetricSpace K] {q : ℕ} {z : Fin q → K}
    {δ : ℝ} (hδ : 0 < δ) (u : Fin q → K) : boxKernel z δ u ≤ 1 := by
  unfold boxKernel
  refine Finset.prod_le_one₀ (fun j _ => le_max_left _ _) fun j _ => ?_
  refine max_le zero_le_one ?_
  have h : 0 ≤ dist (u j) (z j) / δ := div_nonneg dist_nonneg hδ.le
  linarith

private lemma boxKernel_continuous {K : Type*} [PseudoMetricSpace K] {q : ℕ} (z : Fin q → K)
    (δ : ℝ) : Continuous (boxKernel z δ) := by
  unfold boxKernel
  refine continuous_finsetProd Finset.univ fun j _ => ?_
  have h : Continuous (fun u : Fin q → K => dist (u j) (z j)) :=
    (continuous_apply j).dist continuous_const
  exact continuous_const.max (continuous_const.sub (h.div_const δ))

private lemma boxKernel_self {K : Type*} [PseudoMetricSpace K] {q : ℕ} (z : Fin q → K)
    (δ : ℝ) : boxKernel z δ z = 1 := by
  unfold boxKernel
  refine Finset.prod_eq_one fun j _ => ?_
  simp

private lemma boxKernel_pos_imp {K : Type*} [PseudoMetricSpace K] {q : ℕ} {z : Fin q → K}
    {δ : ℝ} (hδ : 0 < δ) {u : Fin q → K} (hpos : 0 < boxKernel z δ u) :
    ∀ j, dist (u j) (z j) < δ := by
  intro j
  have hfac_pos : 0 < max 0 (1 - dist (u j) (z j) / δ) := by
    by_contra hnot
    have hle : max 0 (1 - dist (u j) (z j) / δ) = 0 :=
      le_antisymm (le_of_not_gt hnot) (le_max_left _ _)
    have hprod_zero : boxKernel z δ u = 0 := by
      unfold boxKernel
      exact Finset.prod_eq_zero (Finset.mem_univ j) hle
    linarith
  have hlt1 : 0 < 1 - dist (u j) (z j) / δ := by
    by_contra hnot
    have hle : 1 - dist (u j) (z j) / δ ≤ 0 := le_of_not_gt hnot
    have hzero : max 0 (1 - dist (u j) (z j) / δ) = 0 := max_eq_left hle
    linarith
  have hdiv : dist (u j) (z j) / δ < 1 := by linarith
  exact (div_lt_one hδ).mp hdiv

private lemma with_secondCountable_and_openPos {E K : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [TopologicalSpace K] [MeasurableSpace K] {ρ : Measure K}
    [Measure.IsOpenPosMeasure ρ] {P : Prop} (h : P) : P := h

variable {K : Type*} [MetricSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  {ρ : Measure K} [IsProbabilityMeasure ρ] [ρ.IsOpenPosMeasure]
  {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {B : Type*} [Fintype B]

/-- If finitely many random functions `c n b` on `K` have values at independent random points of law `ρ`
that converge in law jointly with `X n` and with these points, and if they are asymptotically
equicontinuous in probability, then their values at fixed points converge in law jointly with `X n`. -/
theorem tendstoInDistribution_fixedPoints {X : ∀ n, Ω n → E} {c : ∀ n, Ω n → B → K → ℝ} {X' : Ω' → E}
    {c' : Ω' → B → K → ℝ} (hX : ∀ n, AEMeasurable (X n) (μ n)) (hX' : AEMeasurable X' μ')
    (hc : ∀ n b z, AEMeasurable (fun ω => c n ω b z) (μ n)) (hc' : ∀ b z, AEMeasurable (fun ω => c' ω b z) μ')
    (hcont : ∀ᵐ ω ∂μ', ∀ b, Continuous (c' ω b)) (q : ℕ)
    (hrand : TendstoInDistribution
      (fun n (p : Ω n × (Fin q → K)) => (X n p.1, p.2, fun b j => c n p.1 b (p.2 j))) atTop
      (fun p : Ω' × (Fin q → K) => (X' p.1, p.2, fun b j => c' p.1 b (p.2 j)))
      (fun n => (μ n).prod (Measure.pi fun _ => ρ)) (μ'.prod (Measure.pi fun _ => ρ)))
    (hmod : ∀ b, ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      μ n {ω | ∃ x y, dist x y ≤ δ ∧ ε < |c n ω b x - c n ω b y|} ≤ ENNReal.ofReal η)
    (z : Fin q → K) :
    TendstoInDistribution (fun n ω => (X n ω, fun b j => c n ω b (z j))) atTop
      (fun ω => (X' ω, fun b j => c' ω b (z j))) μ μ' := by
  refine with_secondCountable_and_openPos (E := E) (K := K) (ρ := ρ) ?_
  classical
  let randomTimesEMetric : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  let π : Measure (Fin q → K) := Measure.pi fun _ => ρ
  have randomTimesPiProb : IsProbabilityMeasure π := inferInstance
  have randomTimesPiOpen : Measure.IsOpenPosMeasure π := inferInstance
  let R : ∀ n, Ω n × (Fin q → K) → E × (Fin q → K) × (B → Fin q → ℝ) := fun n p =>
    (X n p.1, p.2, fun b j => c n p.1 b (p.2 j))
  let R' : Ω' × (Fin q → K) → E × (Fin q → K) × (B → Fin q → ℝ) := fun p =>
    (X' p.1, p.2, fun b j => c' p.1 b (p.2 j))
  have hrand' : TendstoInDistribution R atTop R' (fun n => (μ n).prod π) (μ'.prod π) := by
    simpa only [R, R', π] using hrand
  have hR_meas : ∀ n, AEMeasurable (R n) ((μ n).prod π) := hrand'.forall_aemeasurable
  have hR'_meas : AEMeasurable R' (μ'.prod π) := hrand'.aemeasurable_limit
  let P : ∀ n, Ω n → E × (B → Fin q → ℝ) := fun n ω =>
    (X n ω, fun b j => c n ω b (z j))
  let P' : Ω' → E × (B → Fin q → ℝ) := fun ω =>
    (X' ω, fun b j => c' ω b (z j))
  let Q : ∀ n, Ω n × (Fin q → K) → E × (B → Fin q → ℝ) := fun n p =>
    (X n p.1, fun b j => c n p.1 b (p.2 j))
  let Q' : Ω' × (Fin q → K) → E × (B → Fin q → ℝ) := fun p =>
    (X' p.1, fun b j => c' p.1 b (p.2 j))
  have hP_meas : ∀ n, AEMeasurable (P n) (μ n) := by
    intro n
    refine (hX n).prodMk ?_
    exact aemeasurable_pi_iff.mpr fun b => aemeasurable_pi_iff.mpr fun j => hc n b (z j)
  have hP'_meas : AEMeasurable P' μ' := by
    refine hX'.prodMk ?_
    exact aemeasurable_pi_iff.mpr fun b => aemeasurable_pi_iff.mpr fun j => hc' b (z j)
  refine ⟨hP_meas, hP'_meas, ?_⟩
  apply (tendsto_iff_forall_lipschitz_integral_tendsto (Ω := E × (B → Fin q → ℝ))).mpr
  intro F hF_bounded hF_lip
  obtain ⟨M0, hM0⟩ := hF_bounded
  obtain ⟨L, hL⟩ := hF_lip
  let B0 : ℝ := max M0 0
  have hB0_nonneg : 0 ≤ B0 := le_max_right _ _
  have hB0_bound : ∀ x y, dist (F x) (F y) ≤ B0 := fun x y => (hM0 x y).trans (le_max_left _ _)
  have hΩ' : Nonempty Ω' := nonempty_of_isProbabilityMeasure μ'
  let ω0' : Ω' := Classical.choice hΩ'
  let z0 : E × (B → Fin q → ℝ) := P' ω0'
  let Cabs : ℝ := |F z0| + B0
  have hCabs_nonneg : 0 ≤ Cabs := by
    dsimp [Cabs]
    exact add_nonneg (abs_nonneg _) hB0_nonneg
  have hF_abs_bound : ∀ x : E × (B → Fin q → ℝ), ‖F x‖ ≤ Cabs := by
    intro x
    have hdist : |F x - F z0| ≤ B0 := by
      simpa [Real.dist_eq] using hB0_bound x z0
    calc
      ‖F x‖ = |F x| := Real.norm_eq_abs _
      _ = |(F x - F z0) + F z0| := by congr 1; ring
      _ ≤ |F x - F z0| + |F z0| := abs_add_le _ _
      _ ≤ B0 + |F z0| := by linarith
      _ = Cabs := by dsimp [Cabs]; ring
  let w : ℝ → ℝ := fun δ => ∫ u, boxKernel z δ u ∂π
  have hw_pos : ∀ {δ : ℝ}, 0 < δ → 0 < w δ := by
    intro δ hδ
    dsimp [w]
    refine integral_pos_of_integrable_nonneg_nonzero (x := z) (boxKernel_continuous z δ) ?_ ?_ ?_
    · exact Integrable.of_bound (boxKernel_continuous z δ).aestronglyMeasurable 1
        (Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (boxKernel_nonneg hδ u)]
          exact boxKernel_le_one hδ u)
    · exact fun u => boxKernel_nonneg hδ u
    · rw [boxKernel_self z]
      norm_num
  have hgoal : Tendsto (fun n => ∫ ω, F (P n ω) ∂μ n) atTop
      (𝓝 (∫ ω, F (P' ω) ∂μ')) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ε1 : ℝ := ε / (8 * ((L : ℝ) + 1))
    let η : ℝ := ε / (8 * (2 * Cabs + 1))
    let η0 : ℝ := η / ((Fintype.card B : ℝ) + 1)
    have hε1 : 0 < ε1 := by dsimp [ε1]; positivity
    have hη : 0 < η := by dsimp [η]; positivity
    have hη0 : 0 < η0 := by dsimp [η0]; positivity
    have hLε1 : (L : ℝ) * ε1 ≤ ε / 8 := by
      have hden : (0 : ℝ) < 8 * ((L : ℝ) + 1) := by positivity
      dsimp [ε1]
      rw [← mul_div_assoc, div_le_iff₀ hden]
      nlinarith [hε.le]
    have hCη : 2 * Cabs * η ≤ ε / 8 := by
      have hden : (0 : ℝ) < 8 * (2 * Cabs + 1) := by positivity
      dsimp [η]
      have hEq : 2 * Cabs * (ε / (8 * (2 * Cabs + 1))) =
          (2 * Cabs * ε) / (8 * (2 * Cabs + 1)) := by ring
      rw [hEq, div_le_iff₀ hden]
      nlinarith [hε.le]
    have hsmall : (L : ℝ) * ε1 + 2 * Cabs * η < ε / 2 := by
      linarith
    let δb : B → ℝ := fun b => Classical.choose (hmod b ε1 hε1 η0 hη0)
    have hδb_pos : ∀ b, 0 < δb b := fun b =>
      (Classical.choose_spec (hmod b ε1 hε1 η0 hη0)).1
    have hδb_ev : ∀ b, ∀ᶠ n in atTop,
        μ n {ω | ∃ x y, dist x y ≤ δb b ∧ ε1 < |c n ω b x - c n ω b y|} ≤
          ENNReal.ofReal η0 := fun b =>
      (Classical.choose_spec (hmod b ε1 hε1 η0 hη0)).2
    let δmod : ℝ := if hB : Nonempty B then
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hB) δb else 1
    have hδmod_pos : 0 < δmod := by
      dsimp [δmod]
      split_ifs with hB
      · exact (Finset.lt_inf'_iff (s := Finset.univ) (f := δb) (a := 0)
          (Finset.univ_nonempty_iff.mpr hB)).mpr fun b _ => hδb_pos b
      · norm_num
    have hδmod_le : ∀ b, δmod ≤ δb b := by
      intro b
      dsimp [δmod]
      split_ifs with hB
      · exact (Finset.inf'_le_iff (s := Finset.univ) (f := δb) (a := δb b)
          (Finset.univ_nonempty_iff.mpr hB)).mpr ⟨b, Finset.mem_univ b, le_rfl⟩
      · exact (hB ⟨b⟩).elim
    have hmod_ev : ∀ᶠ n in atTop, ∀ b : B,
        μ n {ω | ∃ x y, dist x y ≤ δmod ∧ ε1 < |c n ω b x - c n ω b y|} ≤
          ENNReal.ofReal η0 := by
      rw [Filter.eventually_all]
      intro b
      filter_upwards [hδb_ev b] with n hn
      refine (measure_mono ?_).trans hn
      intro ω ⟨x, y, hxy, hgt⟩
      exact ⟨x, y, hxy.trans (hδmod_le b), hgt⟩
    have hbox_int : ∀ {δ : ℝ}, 0 < δ → Integrable (boxKernel z δ) π := by
      intro δ hδ
      refine Integrable.of_bound (boxKernel_continuous z δ).aestronglyMeasurable 1
        (Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (boxKernel_nonneg hδ u)]
      exact boxKernel_le_one hδ u
    let δk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hδk_pos : ∀ k, 0 < δk k := fun k => by dsimp [δk]; positivity
    have hδk_tendsto : Tendsto δk atTop (𝓝 0) := by
      dsimp [δk]
      exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hQ'_cont_proj : Continuous (fun t : E × (Fin q → K) × (B → Fin q → ℝ) =>
        F (t.1, t.2.2)) :=
      hL.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have hf_aestrong_Q' : ∀ δ : ℝ, AEStronglyMeasurable
        (fun p : Ω' × (Fin q → K) => F (Q' p) * boxKernel z δ p.2) (μ'.prod π) := by
      intro δ
      have hcont : Continuous (fun t : E × (Fin q → K) × (B → Fin q → ℝ) =>
          F (t.1, t.2.2) * boxKernel z δ t.2.1) :=
        hQ'_cont_proj.mul ((boxKernel_continuous z δ).comp (continuous_fst.comp continuous_snd))
      have hma : AEMeasurable
          (fun p : Ω' × (Fin q → K) => F (Q' p) * boxKernel z δ p.2) (μ'.prod π) := by
        have h := hcont.measurable.comp_aemeasurable hR'_meas
        simpa [Q', R', Function.comp_def] using h
      exact hma.aestronglyMeasurable
    let g : ℕ → Ω' → ℝ := fun k ω =>
      (w (δk k))⁻¹ * ∫ u, F (Q' (ω, u)) * boxKernel z (δk k) u ∂π
    let A : ℝ → ℝ := fun δ =>
      (w δ)⁻¹ * ∫ p, F (Q' p) * boxKernel z δ p.2 ∂(μ'.prod π)
    have hQ'_int : ∀ k : ℕ, Integrable
        (fun p : Ω' × (Fin q → K) => F (Q' p) * boxKernel z (δk k) p.2) (μ'.prod π) := by
      intro k
      refine Integrable.of_bound (hf_aestrong_Q' (δk k)) Cabs (Eventually.of_forall fun p => ?_)
      rw [norm_mul, Real.norm_of_nonneg (boxKernel_nonneg (hδk_pos k) p.2)]
      have hFb : ‖F (Q' p)‖ ≤ Cabs := hF_abs_bound (Q' p)
      calc ‖F (Q' p)‖ * boxKernel z (δk k) p.2
          ≤ Cabs * 1 := mul_le_mul hFb (boxKernel_le_one (hδk_pos k) p.2)
              (boxKernel_nonneg (hδk_pos k) p.2) hCabs_nonneg
        _ = Cabs := mul_one Cabs
    have hA_eq : ∀ k : ℕ, A (δk k) = ∫ ω, g k ω ∂μ' := by
      intro k
      dsimp [A, g]
      rw [integral_prod _ (hQ'_int k), integral_const_mul]
    have hg_aestrong : ∀ k : ℕ, AEStronglyMeasurable (g k) μ' := by
      intro k
      have hinner : AEStronglyMeasurable
          (fun ω => ∫ u, F (Q' (ω, u)) * boxKernel z (δk k) u ∂π) μ' :=
        (hf_aestrong_Q' (δk k)).integral_prod_right'
      exact hinner.const_mul _
    have hg_bound_ae : ∀ k : ℕ, ∀ᵐ ω ∂μ', ‖g k ω‖ ≤ Cabs := by
      intro k
      filter_upwards [(hf_aestrong_Q' (δk k)).prodMk_left] with ω hω
      have hint : Integrable (fun u => F (Q' (ω, u)) * boxKernel z (δk k) u) π := by
        refine Integrable.of_bound hω Cabs (Eventually.of_forall fun u => ?_)
        rw [norm_mul, Real.norm_of_nonneg (boxKernel_nonneg (hδk_pos k) u)]
        have hFb : ‖F (Q' (ω, u))‖ ≤ Cabs := hF_abs_bound (Q' (ω, u))
        calc ‖F (Q' (ω, u))‖ * boxKernel z (δk k) u
            ≤ Cabs * 1 := mul_le_mul hFb (boxKernel_le_one (hδk_pos k) u)
                (boxKernel_nonneg (hδk_pos k) u) hCabs_nonneg
          _ = Cabs := mul_one Cabs
      have hCψ_int : Integrable (fun u => Cabs * boxKernel z (δk k) u) π :=
        (hbox_int (hδk_pos k)).const_mul Cabs
      have hbound : |∫ u, F (Q' (ω, u)) * boxKernel z (δk k) u ∂π| ≤ Cabs * w (δk k) := by
        calc
          |∫ u, F (Q' (ω, u)) * boxKernel z (δk k) u ∂π|
              ≤ ∫ u, ‖F (Q' (ω, u)) * boxKernel z (δk k) u‖ ∂π := by
                simpa only [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun u => F (Q' (ω, u)) * boxKernel z (δk k) u)
          _ ≤ ∫ u, Cabs * boxKernel z (δk k) u ∂π := by
                refine integral_mono hint.norm hCψ_int fun u => ?_
                rw [norm_mul, Real.norm_of_nonneg (boxKernel_nonneg (hδk_pos k) u)]
                have hFb : ‖F (Q' (ω, u))‖ ≤ Cabs := hF_abs_bound (Q' (ω, u))
                exact mul_le_mul_of_nonneg_right hFb (boxKernel_nonneg (hδk_pos k) u)
          _ = Cabs * w (δk k) := by
                rw [integral_const_mul]
      rw [Real.norm_eq_abs]
      dsimp [g]
      rw [abs_mul, abs_inv, abs_of_pos (hw_pos (hδk_pos k))]
      have hwne : w (δk k) ≠ 0 := (hw_pos (hδk_pos k)).ne'
      calc (w (δk k))⁻¹ * |∫ u, F (Q' (ω, u)) * boxKernel z (δk k) u ∂π|
          ≤ (w (δk k))⁻¹ * (Cabs * w (δk k)) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (hw_pos (hδk_pos k)).le)
        _ = Cabs := by
            calc (w (δk k))⁻¹ * (Cabs * w (δk k))
                = Cabs * ((w (δk k))⁻¹ * w (δk k)) := by ring
              _ = Cabs := by rw [inv_mul_cancel₀ hwne, mul_one]
    have hg_lim_ae : ∀ᵐ ω ∂μ', Tendsto (fun k => g k ω) atTop (𝓝 (F (P' ω))) := by
      have hmeas_all : ∀ᵐ ω ∂μ', ∀ k, AEStronglyMeasurable
          (fun u => F (Q' (ω, u)) * boxKernel z (δk k) u) π :=
        eventually_countable_forall.mpr fun k => (hf_aestrong_Q' (δk k)).prodMk_left
      filter_upwards [hcont, hmeas_all] with ω hω_cont hω_meas
      rw [Metric.tendsto_nhds]
      intro ε' hε'
      let ε2 : ℝ := ε' / (2 * ((L : ℝ) + 1))
      have hε2 : 0 < ε2 := by dsimp [ε2]; positivity
      let Φ : (Fin q → K) → (B → Fin q → ℝ) := fun u b j => c' ω b (u j)
      have hΦ_cont : Continuous Φ :=
        continuous_pi fun b => continuous_pi fun j => (hω_cont b).comp (continuous_apply j)
      have hΦ_at : Tendsto Φ (𝓝 z) (𝓝 (Φ z)) := hΦ_cont.continuousAt
      have hball_mem : Φ ⁻¹' Metric.ball (Φ z) ε2 ∈ 𝓝 z :=
        hΦ_at (Metric.ball_mem_nhds (Φ z) hε2)
      obtain ⟨δc, hδc_pos, hδc_sub⟩ := Metric.mem_nhds_iff.mp hball_mem
      have hδk_ev : ∀ᶠ k in atTop, δk k < δc :=
        hδk_tendsto.eventually (Iio_mem_nhds hδc_pos)
      filter_upwards [hδk_ev] with k hk
      have hbox_pos : 0 < δk k := hδk_pos k
      have hint : Integrable (fun u => F (Q' (ω, u)) * boxKernel z (δk k) u) π :=
        Integrable.of_bound (hω_meas k) Cabs (Eventually.of_forall fun u => by
          rw [norm_mul, Real.norm_of_nonneg (boxKernel_nonneg hbox_pos u)]
          have hFb : ‖F (Q' (ω, u))‖ ≤ Cabs := hF_abs_bound (Q' (ω, u))
          calc ‖F (Q' (ω, u))‖ * boxKernel z (δk k) u
              ≤ Cabs * 1 := mul_le_mul hFb (boxKernel_le_one hbox_pos u)
                  (boxKernel_nonneg hbox_pos u) hCabs_nonneg
            _ = Cabs := mul_one Cabs)
      have hFP_int : Integrable (fun u => F (P' ω) * boxKernel z (δk k) u) π :=
        (hbox_int hbox_pos).const_mul (F (P' ω))
      have hdiff_eq : (∫ u, F (Q' (ω, u)) * boxKernel z (δk k) u ∂π) -
          F (P' ω) * w (δk k)
            = ∫ u, (F (Q' (ω, u)) - F (P' ω)) * boxKernel z (δk k) u ∂π := by
        have hI2 : ∫ u, F (P' ω) * boxKernel z (δk k) u ∂π = F (P' ω) * w (δk k) := by
          rw [integral_const_mul]
        rw [← hI2, ← integral_sub hint hFP_int]
        congr 1
        ext u
        ring
      have hpoint : ∀ u, ‖(F (Q' (ω, u)) - F (P' ω)) * boxKernel z (δk k) u‖
          ≤ ((L : ℝ) * ε2) * boxKernel z (δk k) u := by
        intro u
        by_cases hψ : boxKernel z (δk k) u = 0
        · simp [hψ]
        · have hψpos : 0 < boxKernel z (δk k) u :=
            lt_of_le_of_ne (boxKernel_nonneg hbox_pos u) (Ne.symm hψ)
          have hdist_j : ∀ j, dist (u j) (z j) < δk k := boxKernel_pos_imp hbox_pos hψpos
          have hdist_uz : dist u z < δk k := (dist_pi_lt_iff hbox_pos).mpr hdist_j
          have hdist_ball : dist u z < δc := hdist_uz.trans hk
          have hdist_Φ : dist (fun b j => c' ω b (u j)) (fun b j => c' ω b (z j)) < ε2 := by
            have h := hδc_sub (hdist_ball : u ∈ Metric.ball z δc)
            simpa [Metric.mem_ball, Φ] using h
          have hdist_Q : dist (Q' (ω, u)) (P' ω) < ε2 := by
            dsimp [Q', P']
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
            exact hdist_Φ
          have hFclose : ‖F (Q' (ω, u)) - F (P' ω)‖ ≤ (L : ℝ) * ε2 := by
            have h := hL.dist_le_mul (Q' (ω, u)) (P' ω)
            calc ‖F (Q' (ω, u)) - F (P' ω)‖
                = dist (F (Q' (ω, u))) (F (P' ω)) := by
                  rw [Real.dist_eq]
                  exact Real.norm_eq_abs _
              _ ≤ (L : ℝ) * dist (Q' (ω, u)) (P' ω) := h
              _ ≤ (L : ℝ) * ε2 := mul_le_mul_of_nonneg_left hdist_Q.le L.coe_nonneg
          rw [norm_mul, Real.norm_of_nonneg (boxKernel_nonneg hbox_pos u)]
          exact mul_le_mul_of_nonneg_right hFclose (boxKernel_nonneg hbox_pos u)
      have hbound_int : |∫ u, (F (Q' (ω, u)) - F (P' ω)) * boxKernel z (δk k) u ∂π|
          ≤ ((L : ℝ) * ε2) * w (δk k) := by
        have hdiff_int : Integrable
            (fun u => (F (Q' (ω, u)) - F (P' ω)) * boxKernel z (δk k) u) π := by
          convert hint.sub hFP_int using 1
          ext u
          simp only [Pi.sub_apply]
          ring
        have hCψ_int : Integrable (fun u => ((L : ℝ) * ε2) * boxKernel z (δk k) u) π :=
          (hbox_int hbox_pos).const_mul ((L : ℝ) * ε2)
        calc
          |∫ u, (F (Q' (ω, u)) - F (P' ω)) * boxKernel z (δk k) u ∂π|
              ≤ ∫ u, ‖(F (Q' (ω, u)) - F (P' ω)) * boxKernel z (δk k) u‖ ∂π := by
                simpa only [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm
                    (fun u => (F (Q' (ω, u)) - F (P' ω)) * boxKernel z (δk k) u)
          _ ≤ ∫ u, ((L : ℝ) * ε2) * boxKernel z (δk k) u ∂π :=
                integral_mono hdiff_int.norm hCψ_int hpoint
          _ = ((L : ℝ) * ε2) * w (δk k) := by
                rw [integral_const_mul]
      have hg_sub : g k ω - F (P' ω)
          = (w (δk k))⁻¹ * ((∫ u, F (Q' (ω, u)) * boxKernel z (δk k) u ∂π) -
              F (P' ω) * w (δk k)) := by
        dsimp [g]
        have hwne : w (δk k) ≠ 0 := (hw_pos hbox_pos).ne'
        calc (w (δk k))⁻¹ * ∫ u, F (Q' (ω, u)) * boxKernel z (δk k) u ∂π - F (P' ω)
            = (w (δk k))⁻¹ * ∫ u, F (Q' (ω, u)) * boxKernel z (δk k) u ∂π -
                F (P' ω) * ((w (δk k))⁻¹ * w (δk k)) := by
              rw [inv_mul_cancel₀ hwne, mul_one]
          _ = (w (δk k))⁻¹ * ((∫ u, F (Q' (ω, u)) * boxKernel z (δk k) u ∂π) -
                F (P' ω) * w (δk k)) := by ring
      rw [Real.dist_eq]
      change |g k ω - F (P' ω)| < ε'
      rw [hg_sub, abs_mul, abs_inv, abs_of_pos (hw_pos hbox_pos), hdiff_eq]
      calc (w (δk k))⁻¹ * |∫ u, (F (Q' (ω, u)) - F (P' ω)) * boxKernel z (δk k) u ∂π|
          ≤ (w (δk k))⁻¹ * (((L : ℝ) * ε2) * w (δk k)) :=
            mul_le_mul_of_nonneg_left hbound_int (inv_nonneg.mpr (hw_pos hbox_pos).le)
        _ = (L : ℝ) * ε2 := by
            have hwne : w (δk k) ≠ 0 := (hw_pos hbox_pos).ne'
            calc (w (δk k))⁻¹ * (((L : ℝ) * ε2) * w (δk k))
                = ((L : ℝ) * ε2) * ((w (δk k))⁻¹ * w (δk k)) := by ring
              _ = (L : ℝ) * ε2 := by rw [inv_mul_cancel₀ hwne, mul_one]
        _ < ε' := by
            dsimp [ε2]
            have hden : (0 : ℝ) < 2 * ((L : ℝ) + 1) := by positivity
            have hEq : (L : ℝ) * (ε' / (2 * ((L : ℝ) + 1))) =
                ((L : ℝ) * ε') / (2 * ((L : ℝ) + 1)) := by ring
            rw [hEq, div_lt_iff₀ hden]
            nlinarith [hε'.le]
    have hA_lim : Tendsto (fun k => A (δk k)) atTop (𝓝 (∫ ω, F (P' ω) ∂μ')) := by
      have h := tendsto_integral_of_dominated_convergence (μ := μ') (F := g)
        (f := fun ω => F (P' ω)) (fun _ => Cabs)
        hg_aestrong (integrable_const Cabs) hg_bound_ae hg_lim_ae
      simpa only [← hA_eq] using h
    have hk_ev : ∀ᶠ k in atTop,
        δk k < δmod ∧ dist (A (δk k)) (∫ ω, F (P' ω) ∂μ') < ε / 4 :=
      (hδk_tendsto.eventually (Iio_mem_nhds hδmod_pos)).and
        (hA_lim.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 4)))
    obtain ⟨k, hk_lt, hk_near⟩ := hk_ev.exists
    let δ : ℝ := δk k
    have hδ_pos : 0 < δ := hδk_pos k
    have hδ_le : δ ≤ δmod := hk_lt.le
    have hH_abs : ∀ t : E × (Fin q → K) × (B → Fin q → ℝ),
        |F (t.1, t.2.2) * boxKernel z δ t.2.1| ≤ Cabs := by
      intro t
      rw [abs_mul, abs_of_nonneg (boxKernel_nonneg hδ_pos t.2.1)]
      have hFb : |F (t.1, t.2.2)| ≤ Cabs := hF_abs_bound (t.1, t.2.2)
      calc |F (t.1, t.2.2)| * boxKernel z δ t.2.1
          ≤ Cabs * 1 := mul_le_mul hFb (boxKernel_le_one hδ_pos t.2.1)
              (boxKernel_nonneg hδ_pos t.2.1) hCabs_nonneg
        _ = Cabs := mul_one Cabs
    let Hδ : BoundedContinuousFunction (E × (Fin q → K) × (B → Fin q → ℝ)) ℝ :=
      { toFun := fun t => F (t.1, t.2.2) * boxKernel z δ t.2.1
        continuous_toFun := by
          have hcont_psi : Continuous (fun t : E × (Fin q → K) × (B → Fin q → ℝ) =>
              boxKernel z δ t.2.1) :=
            (boxKernel_continuous z δ).comp (continuous_fst.comp continuous_snd)
          exact hQ'_cont_proj.mul hcont_psi
        map_bounded' := by
          refine ⟨2 * Cabs, fun x y => ?_⟩
          have hx := hH_abs x
          have hy := hH_abs y
          calc dist (F (x.1, x.2.2) * boxKernel z δ x.2.1)
                  (F (y.1, y.2.2) * boxKernel z δ y.2.1)
              = |F (x.1, x.2.2) * boxKernel z δ x.2.1 -
                  F (y.1, y.2.2) * boxKernel z δ y.2.1| := Real.dist_eq _ _
            _ ≤ |F (x.1, x.2.2) * boxKernel z δ x.2.1| +
                  |F (y.1, y.2.2) * boxKernel z δ y.2.1| := abs_sub _ _
            _ ≤ Cabs + Cabs := add_le_add hx hy
            _ = 2 * Cabs := by ring }
    have hH_tendsto : Tendsto (fun n => ∫ p : Ω n × (Fin q → K),
        F (Q n p) * boxKernel z δ p.2 ∂((μ n).prod π)) atTop
        (𝓝 (∫ p : Ω' × (Fin q → K),
          F (Q' p) * boxKernel z δ p.2 ∂(μ'.prod π))) := by
      have hH := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hrand'.tendsto) Hδ
      simp_rw [ProbabilityMeasure.coe_mk] at hH
      have hHn : ∀ n, ∫ t, Hδ t ∂(Measure.map (R n) ((μ n).prod π))
          = ∫ p, F (Q n p) * boxKernel z δ p.2 ∂((μ n).prod π) := by
        intro n
        rw [integral_map (hR_meas n) Hδ.continuous.aestronglyMeasurable]
        rfl
      have hH' : ∫ t, Hδ t ∂(Measure.map R' (μ'.prod π))
          = ∫ p, F (Q' p) * boxKernel z δ p.2 ∂(μ'.prod π) := by
        rw [integral_map hR'_meas Hδ.continuous.aestronglyMeasurable]
        rfl
      simpa only [hHn, hH'] using hH
    have hA_tendsto : Tendsto (fun n =>
        (w δ)⁻¹ * ∫ p : Ω n × (Fin q → K), F (Q n p) * boxKernel z δ p.2
          ∂((μ n).prod π)) atTop (𝓝 (A δ)) := by
      have hmul : Continuous (fun x : ℝ => (w δ)⁻¹ * x) :=
        continuous_const.mul continuous_id
      have h := (hmul.tendsto (∫ p : Ω' × (Fin q → K),
        F (Q' p) * boxKernel z δ p.2 ∂(μ'.prod π))).comp hH_tendsto
      simpa [A, Function.comp_def] using h
    have hA_near : ∀ᶠ n in atTop,
        dist ((w δ)⁻¹ * ∫ p : Ω n × (Fin q → K), F (Q n p) * boxKernel z δ p.2
          ∂((μ n).prod π)) (A δ) < ε / 4 :=
      hA_tendsto.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 4))
    filter_upwards [hmod_ev, hA_near] with n hmodn hAnear
    let An : ℝ := (w δ)⁻¹ * ∫ p : Ω n × (Fin q → K),
      F (Q n p) * boxKernel z δ p.2 ∂((μ n).prod π)
    have hAnear' : dist An (A δ) < ε / 4 := by simpa [An] using hAnear
    let A_set : Set (Ω n) :=
      {ω | ∃ b : B, ∃ x y : K, dist x y ≤ δ ∧ ε1 < |c n ω b x - c n ω b y|}
    let A' : Set (Ω n) := toMeasurable (μ n) A_set
    have hA_subset : A_set ⊆ A' := subset_toMeasurable (μ n) A_set
    have hA'_meas : MeasurableSet A' := measurableSet_toMeasurable (μ n) A_set
    have hAb : ∀ b : B,
        μ n {ω | ∃ x y, dist x y ≤ δ ∧ ε1 < |c n ω b x - c n ω b y|} ≤
          ENNReal.ofReal η0 := by
      intro b
      refine (measure_mono ?_).trans (hmodn b)
      intro ω ⟨x, y, hxy, hgt⟩
      exact ⟨x, y, hxy.trans hδ_le, hgt⟩
    have hA_union : A_set =
        ⋃ b : B, {ω | ∃ x y, dist x y ≤ δ ∧ ε1 < |c n ω b x - c n ω b y|} := by
      ext ω
      simp [A_set]
    have hcard_le : (Fintype.card B : ℝ) * η0 ≤ η := by
      have hcard1 : (0 : ℝ) < (Fintype.card B : ℝ) + 1 := by positivity
      have hratio : (Fintype.card B : ℝ) / ((Fintype.card B : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hcard1]
        linarith
      have hEq : (Fintype.card B : ℝ) * η0 =
          (Fintype.card B : ℝ) / ((Fintype.card B : ℝ) + 1) * η := by
        dsimp [η0]
        ring
      rw [hEq]
      exact (mul_le_mul_of_nonneg_right hratio hη.le).trans (one_mul η).le
    have hsum_enn : ∑ b : B, ENNReal.ofReal η0 =
        ENNReal.ofReal ((Fintype.card B : ℝ) * η0) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast (Fintype.card B)]
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg (Fintype.card B))]
    have hA_measure : μ n A_set ≤ ENNReal.ofReal η := by
      rw [hA_union]
      calc
        μ n (⋃ b : B, {ω | ∃ x y, dist x y ≤ δ ∧ ε1 < |c n ω b x - c n ω b y|})
            ≤ ∑ b : B, μ n {ω | ∃ x y, dist x y ≤ δ ∧ ε1 < |c n ω b x - c n ω b y|} :=
              measure_iUnion_fintype_le (μ n) _
        _ ≤ ∑ b : B, ENNReal.ofReal η0 := Finset.sum_le_sum fun b _ => hAb b
        _ = ENNReal.ofReal ((Fintype.card B : ℝ) * η0) := hsum_enn
        _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hcard_le
    have hA_measure' : μ n A' ≤ ENNReal.ofReal η := by
      change μ n (toMeasurable (μ n) A_set) ≤ ENNReal.ofReal η
      rwa [measure_toMeasurable]
    have hA_real : (μ n).real A' ≤ η := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA_measure'
      simpa [Measure.real, ENNReal.toReal_ofReal hη.le] using hto
    have hpoint (ω : Ω n) (u : Fin q → K) :
        ‖F (P n ω) - F (Q n (ω, u))‖ * boxKernel z δ u
          ≤ ((L : ℝ) * ε1 + A'.indicator (fun _ => 2 * Cabs) ω) *
              boxKernel z δ u := by
      by_cases hω : ω ∈ A'
      · rw [Set.indicator_of_mem hω]
        have hdiff : ‖F (P n ω) - F (Q n (ω, u))‖ ≤ 2 * Cabs := by
          calc ‖F (P n ω) - F (Q n (ω, u))‖
              ≤ ‖F (P n ω)‖ + ‖F (Q n (ω, u))‖ := norm_sub_le _ _
            _ ≤ Cabs + Cabs := add_le_add (hF_abs_bound _) (hF_abs_bound _)
            _ = 2 * Cabs := by ring
        have hLε1_nonneg : 0 ≤ (L : ℝ) * ε1 := mul_nonneg L.coe_nonneg hε1.le
        have hle : ‖F (P n ω) - F (Q n (ω, u))‖ ≤ (L : ℝ) * ε1 + 2 * Cabs := by
          linarith
        exact mul_le_mul_of_nonneg_right hle (boxKernel_nonneg hδ_pos u)
      · rw [Set.indicator_of_notMem hω, add_zero]
        by_cases hψzero : boxKernel z δ u = 0
        · simp [hψzero]
        · have hψpos : 0 < boxKernel z δ u :=
            lt_of_le_of_ne (boxKernel_nonneg hδ_pos u) (Ne.symm hψzero)
          have hdist_j : ∀ j, dist (u j) (z j) < δ := boxKernel_pos_imp hδ_pos hψpos
          have hclose : ∀ b j, |c n ω b (u j) - c n ω b (z j)| ≤ ε1 := by
            intro b j
            by_contra hgt
            have hmem : ω ∈ A_set :=
              ⟨b, u j, z j, (hdist_j j).le, lt_of_not_ge hgt⟩
            exact hω (hA_subset hmem)
          have hdist_b : ∀ b, dist (fun j => c n ω b (u j))
              (fun j => c n ω b (z j)) ≤ ε1 := by
            intro b
            rw [dist_pi_le_iff hε1.le]
            intro j
            simpa [Real.dist_eq] using hclose b j
          have hdist_coord : dist (fun b j => c n ω b (u j))
              (fun b j => c n ω b (z j)) ≤ ε1 := by
            rw [dist_pi_le_iff hε1.le]
            exact hdist_b
          have hdist_Q : dist (Q n (ω, u)) (P n ω) ≤ ε1 := by
            dsimp [Q, P]
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
            exact hdist_coord
          have hFclose : ‖F (P n ω) - F (Q n (ω, u))‖ ≤ (L : ℝ) * ε1 := by
            have h := hL.dist_le_mul (P n ω) (Q n (ω, u))
            have hd : dist (P n ω) (Q n (ω, u)) ≤ ε1 := by
              simpa [dist_comm] using hdist_Q
            calc ‖F (P n ω) - F (Q n (ω, u))‖
                = dist (F (P n ω)) (F (Q n (ω, u))) := by
                  rw [Real.dist_eq]
                  exact Real.norm_eq_abs _
              _ ≤ (L : ℝ) * dist (P n ω) (Q n (ω, u)) := h
              _ ≤ (L : ℝ) * ε1 := mul_le_mul_of_nonneg_left hd L.coe_nonneg
          exact mul_le_mul_of_nonneg_right hFclose (boxKernel_nonneg hδ_pos u)
    let Fpψ : Ω n × (Fin q → K) → ℝ := fun p =>
      F (P n p.1) * boxKernel z δ p.2
    let Fqψ : Ω n × (Fin q → K) → ℝ := fun p =>
      F (Q n p) * boxKernel z δ p.2
    have hFp_meas : AEStronglyMeasurable (fun ω => F (P n ω)) (μ n) :=
      (hL.continuous.measurable.comp_aemeasurable (hP_meas n)).aestronglyMeasurable
    have hFpψ_meas : AEStronglyMeasurable Fpψ ((μ n).prod π) := by
      have h1 : AEStronglyMeasurable (fun p : Ω n × (Fin q → K) =>
          F (P n p.1)) ((μ n).prod π) :=
        hFp_meas.comp_fst
      have h2 : AEStronglyMeasurable (fun p : Ω n × (Fin q → K) =>
          boxKernel z δ p.2) ((μ n).prod π) :=
        ((boxKernel_continuous z δ).measurable.comp measurable_snd).aestronglyMeasurable
      exact h1.mul h2
    have hFqψ_meas : AEStronglyMeasurable Fqψ ((μ n).prod π) := by
      have hcont : Continuous (fun t : E × (Fin q → K) × (B → Fin q → ℝ) =>
          F (t.1, t.2.2) * boxKernel z δ t.2.1) :=
        hQ'_cont_proj.mul ((boxKernel_continuous z δ).comp (continuous_fst.comp continuous_snd))
      have hma : AEMeasurable Fqψ ((μ n).prod π) := by
        have h := hcont.measurable.comp_aemeasurable (hR_meas n)
        simpa [Fqψ, Q, R, Function.comp_def] using h
      exact hma.aestronglyMeasurable
    have hFpψ_int : Integrable Fpψ ((μ n).prod π) := by
      refine Integrable.of_bound hFpψ_meas Cabs (Eventually.of_forall fun p => ?_)
      rw [norm_mul, Real.norm_of_nonneg (boxKernel_nonneg hδ_pos p.2)]
      have hFb : ‖F (P n p.1)‖ ≤ Cabs := hF_abs_bound (P n p.1)
      calc ‖F (P n p.1)‖ * boxKernel z δ p.2
          ≤ Cabs * 1 := mul_le_mul hFb (boxKernel_le_one hδ_pos p.2)
              (boxKernel_nonneg hδ_pos p.2) hCabs_nonneg
        _ = Cabs := mul_one Cabs
    have hFqψ_int : Integrable Fqψ ((μ n).prod π) := by
      refine Integrable.of_bound hFqψ_meas Cabs (Eventually.of_forall fun p => ?_)
      rw [norm_mul, Real.norm_of_nonneg (boxKernel_nonneg hδ_pos p.2)]
      have hFb : ‖F (Q n p)‖ ≤ Cabs := hF_abs_bound (Q n p)
      calc ‖F (Q n p)‖ * boxKernel z δ p.2
          ≤ Cabs * 1 := mul_le_mul hFb (boxKernel_le_one hδ_pos p.2)
              (boxKernel_nonneg hδ_pos p.2) hCabs_nonneg
        _ = Cabs := mul_one Cabs
    have hFp_prod : ∫ p, Fpψ p ∂((μ n).prod π) =
        (∫ ω, F (P n ω) ∂μ n) * w δ := by
      rw [integral_prod _ hFpψ_int]
      dsimp only [Fpψ]
      have hinner : ∀ ω : Ω n,
          ∫ u, F (P n ω) * boxKernel z δ u ∂π = F (P n ω) * w δ := by
        intro ω
        rw [integral_const_mul]
      simp_rw [hinner]
      rw [integral_mul_const]
    have hFp_eq : ∫ ω, F (P n ω) ∂μ n =
        (w δ)⁻¹ * ∫ p, Fpψ p ∂((μ n).prod π) := by
      have hwne : w δ ≠ 0 := (hw_pos hδ_pos).ne'
      have h1 : (∫ ω, F (P n ω) ∂μ n) * (w δ * (w δ)⁻¹) =
          ∫ ω, F (P n ω) ∂μ n := by
        rw [mul_inv_cancel₀ hwne, mul_one]
      calc ∫ ω, F (P n ω) ∂μ n
          = (∫ ω, F (P n ω) ∂μ n) * (w δ * (w δ)⁻¹) := h1.symm
        _ = (w δ)⁻¹ * ((∫ ω, F (P n ω) ∂μ n) * w δ) := by ring
        _ = (w δ)⁻¹ * ∫ p, Fpψ p ∂((μ n).prod π) := by rw [hFp_prod]
    have hdiff_int : Integrable
        (fun p : Ω n × (Fin q → K) =>
          (F (P n p.1) - F (Q n p)) * boxKernel z δ p.2) ((μ n).prod π) := by
      have hEq : (fun p : Ω n × (Fin q → K) =>
          (F (P n p.1) - F (Q n p)) * boxKernel z δ p.2) = Fpψ - Fqψ := by
        ext p
        dsimp [Fpψ, Fqψ]
        ring
      rw [hEq]
      exact hFpψ_int.sub hFqψ_int
    have hAn_eq : ∫ ω, F (P n ω) ∂μ n - An =
        (w δ)⁻¹ * ∫ p : Ω n × (Fin q → K),
          (F (P n p.1) - F (Q n p)) * boxKernel z δ p.2 ∂((μ n).prod π) := by
      have hEq : (fun p : Ω n × (Fin q → K) =>
          (F (P n p.1) - F (Q n p)) * boxKernel z δ p.2) = Fpψ - Fqψ := by
        ext p
        dsimp [Fpψ, Fqψ]
        ring
      have hIntegral : ∫ p : Ω n × (Fin q → K),
          (F (P n p.1) - F (Q n p)) * boxKernel z δ p.2 ∂((μ n).prod π) =
          ∫ p, Fpψ p ∂((μ n).prod π) - ∫ p, Fqψ p ∂((μ n).prod π) := by
        rw [hEq]
        rw [integral_sub' hFpψ_int hFqψ_int]
      rw [hIntegral]
      dsimp [An, Fqψ]
      rw [hFp_eq]
      ring
    have hbound_pointwise : ∀ p : Ω n × (Fin q → K),
        ‖(F (P n p.1) - F (Q n p)) * boxKernel z δ p.2‖
          ≤ ((L : ℝ) * ε1 + A'.indicator (fun _ => 2 * Cabs) p.1) *
              boxKernel z δ p.2 := by
      intro p
      rw [norm_mul, Real.norm_of_nonneg (boxKernel_nonneg hδ_pos p.2)]
      exact hpoint p.1 p.2
    have hbound_meas : AEStronglyMeasurable (fun p : Ω n × (Fin q → K) =>
        ((L : ℝ) * ε1 + A'.indicator (fun _ => 2 * Cabs) p.1) *
          boxKernel z δ p.2) ((μ n).prod π) := by
      have hCmeas : Measurable (fun p : Ω n × (Fin q → K) =>
          (L : ℝ) * ε1 + A'.indicator (fun _ => 2 * Cabs) p.1) := by
        refine measurable_const.add ?_
        exact (measurable_const.indicator hA'_meas).comp measurable_fst
      have hψ_meas : Measurable (fun p : Ω n × (Fin q → K) => boxKernel z δ p.2) :=
        (boxKernel_continuous z δ).measurable.comp measurable_snd
      exact (hCmeas.mul hψ_meas).aestronglyMeasurable
    have hbound_intble : Integrable (fun p : Ω n × (Fin q → K) =>
        ((L : ℝ) * ε1 + A'.indicator (fun _ => 2 * Cabs) p.1) *
          boxKernel z δ p.2) ((μ n).prod π) := by
      refine Integrable.of_bound hbound_meas ((L : ℝ) * ε1 + 2 * Cabs)
        (Eventually.of_forall fun p => ?_)
      rw [norm_mul, Real.norm_of_nonneg (boxKernel_nonneg hδ_pos p.2)]
      have hC_nonneg : 0 ≤ (L : ℝ) * ε1 + A'.indicator (fun _ => 2 * Cabs) p.1 := by
        by_cases hmem : p.1 ∈ A'
        · rw [Set.indicator_of_mem hmem]
          exact add_nonneg (mul_nonneg L.coe_nonneg hε1.le)
            (mul_nonneg (by norm_num) hCabs_nonneg)
        · rw [Set.indicator_of_notMem hmem, add_zero]
          exact mul_nonneg L.coe_nonneg hε1.le
      have hC_le : (L : ℝ) * ε1 + A'.indicator (fun _ => 2 * Cabs) p.1 ≤
          (L : ℝ) * ε1 + 2 * Cabs := by
        by_cases hmem : p.1 ∈ A'
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem, add_zero]
          linarith [mul_nonneg L.coe_nonneg hε1.le]
      rw [Real.norm_of_nonneg hC_nonneg]
      calc ((L : ℝ) * ε1 + A'.indicator (fun _ => 2 * Cabs) p.1) *
              boxKernel z δ p.2
          ≤ ((L : ℝ) * ε1 + 2 * Cabs) * boxKernel z δ p.2 :=
            mul_le_mul_of_nonneg_right hC_le (boxKernel_nonneg hδ_pos p.2)
        _ ≤ ((L : ℝ) * ε1 + 2 * Cabs) * 1 :=
            mul_le_mul_of_nonneg_left (boxKernel_le_one hδ_pos p.2)
              (by positivity)
        _ = (L : ℝ) * ε1 + 2 * Cabs := mul_one _
    have hbound_int :
        |∫ p : Ω n × (Fin q → K),
          (F (P n p.1) - F (Q n p)) * boxKernel z δ p.2 ∂((μ n).prod π)|
          ≤ w δ * ((L : ℝ) * ε1 + 2 * Cabs * (μ n).real A') := by
      have hAbs1 : |∫ p : Ω n × (Fin q → K),
          (F (P n p.1) - F (Q n p)) * boxKernel z δ p.2 ∂((μ n).prod π)|
            ≤ ∫ p, ‖(F (P n p.1) - F (Q n p)) * boxKernel z δ p.2‖
                ∂((μ n).prod π) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun p : Ω n × (Fin q → K) =>
              (F (P n p.1) - F (Q n p)) * boxKernel z δ p.2)
      have hAbs2 : ∫ p, ‖(F (P n p.1) - F (Q n p)) * boxKernel z δ p.2‖
          ∂((μ n).prod π)
            ≤ ∫ p, ((L : ℝ) * ε1 + A'.indicator (fun _ => 2 * Cabs) p.1) *
                boxKernel z δ p.2 ∂((μ n).prod π) :=
        integral_mono hdiff_int.norm hbound_intble hbound_pointwise
      have hCint : ∫ ω : Ω n,
          ((L : ℝ) * ε1 + A'.indicator (fun _ => 2 * Cabs) ω) ∂μ n =
          (L : ℝ) * ε1 + 2 * Cabs * (μ n).real A' := by
        rw [integral_add (integrable_const _)
          ((integrable_const (2 * Cabs)).indicator hA'_meas)]
        rw [integral_const, integral_indicator_const _ hA'_meas]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul]
        ring
      have hBoundInt_eq : ∫ p : Ω n × (Fin q → K),
          ((L : ℝ) * ε1 + A'.indicator (fun _ => 2 * Cabs) p.1) *
            boxKernel z δ p.2 ∂((μ n).prod π)
          = w δ * ((L : ℝ) * ε1 + 2 * Cabs * (μ n).real A') := by
        rw [integral_prod _ hbound_intble]
        dsimp only
        have hinner : ∀ ω : Ω n,
            ∫ u, ((L : ℝ) * ε1 + A'.indicator (fun _ => 2 * Cabs) ω) *
              boxKernel z δ u ∂π =
            ((L : ℝ) * ε1 + A'.indicator (fun _ => 2 * Cabs) ω) * w δ := by
          intro ω
          rw [integral_const_mul]
        simp_rw [hinner]
        rw [integral_mul_const, hCint]
        ring
      exact (hAbs1.trans hAbs2).trans hBoundInt_eq.le
    have hdiff_abs : |∫ ω, F (P n ω) ∂μ n - An| ≤
        (L : ℝ) * ε1 + 2 * Cabs * (μ n).real A' := by
      rw [hAn_eq, abs_mul, abs_inv, abs_of_pos (hw_pos hδ_pos)]
      calc (w δ)⁻¹ * |∫ p : Ω n × (Fin q → K),
          (F (P n p.1) - F (Q n p)) * boxKernel z δ p.2 ∂((μ n).prod π)|
          ≤ (w δ)⁻¹ * (w δ * ((L : ℝ) * ε1 + 2 * Cabs * (μ n).real A')) :=
            mul_le_mul_of_nonneg_left hbound_int (inv_nonneg.mpr (hw_pos hδ_pos).le)
        _ = (L : ℝ) * ε1 + 2 * Cabs * (μ n).real A' := by
            have hwne : w δ ≠ 0 := (hw_pos hδ_pos).ne'
            calc (w δ)⁻¹ * (w δ * ((L : ℝ) * ε1 + 2 * Cabs * (μ n).real A'))
                = ((L : ℝ) * ε1 + 2 * Cabs * (μ n).real A') *
                    ((w δ)⁻¹ * w δ) := by ring
              _ = (L : ℝ) * ε1 + 2 * Cabs * (μ n).real A' := by
                    rw [inv_mul_cancel₀ hwne, mul_one]
    have hstep2 : dist (∫ ω, F (P n ω) ∂μ n) An < ε / 2 := by
      rw [Real.dist_eq]
      have h1 : |∫ ω, F (P n ω) ∂μ n - An| ≤
          (L : ℝ) * ε1 + 2 * Cabs * η := by
        refine hdiff_abs.trans ?_
        have hle : 2 * Cabs * (μ n).real A' ≤ 2 * Cabs * η :=
          mul_le_mul_of_nonneg_left hA_real (mul_nonneg (by norm_num) hCabs_nonneg)
        linarith
      exact h1.trans_lt hsmall
    have htri : dist (∫ ω, F (P n ω) ∂μ n) (∫ ω, F (P' ω) ∂μ')
        ≤ dist (∫ ω, F (P n ω) ∂μ n) An + dist An (A δ) +
            dist (A δ) (∫ ω, F (P' ω) ∂μ') := by
      have h1 := dist_triangle (∫ ω, F (P n ω) ∂μ n) An (∫ ω, F (P' ω) ∂μ')
      have h2 := dist_triangle An (A δ) (∫ ω, F (P' ω) ∂μ')
      linarith
    linarith [hstep2, hAnear', hk_near, htri]
  simp_rw [ProbabilityMeasure.coe_mk]
  have hP_eq : ∀ n,
      (∫ z, F z ∂(Measure.map (P n) (μ n))) = ∫ ω, F (P n ω) ∂μ n := by
    intro n
    exact integral_map (hP_meas n) hL.continuous.aestronglyMeasurable
  have hP'_eq : (∫ z, F z ∂(Measure.map P' μ')) = ∫ ω, F (P' ω) ∂μ' :=
    integral_map hP'_meas hL.continuous.aestronglyMeasurable
  simpa only [hP_eq, hP'_eq, P, P'] using hgoal

end LevyMaps
