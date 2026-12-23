module

public import LevyMaps.Proofs.Theorem12.ReflectedTimes
public import LevyMaps.Statements.Theorem62
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# The law of the looptree is invariant under reflection
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal unitInterval BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}

/-! ### Auxiliary lemmas -/

private instance reflectionLaw_openPosMeasureI : Measure.IsOpenPosMeasure (volume : Measure I) := by
  constructor
  intro U hU hne
  obtain ⟨x, hxU⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  let a : I := ⟨max 0 ((x : ℝ) - δ), le_max_left _ _, by
    have hsub : (x : ℝ) - δ ≤ 1 := by linarith [x.2.2, hδ]
    exact max_le zero_le_one hsub⟩
  let b : I := ⟨min 1 ((x : ℝ) + δ),
    le_min (by norm_num) (by linarith [x.2.1, hδ.le]),
    min_le_left _ _⟩
  have hab : a < b := by
    refine Subtype.mk_lt_mk.mpr ?_
    dsimp [a, b, δ]
    rw [max_lt_iff]
    constructor
    · rw [lt_min_iff]
      exact ⟨by norm_num, by linarith [x.2.1, hδ]⟩
    · rw [lt_min_iff]
      exact ⟨by linarith [x.2.2, hδ], by linarith [x.2.1, hδ]⟩
  have hIcc_sub : Icc a b ⊆ Metric.ball x ε := by
    intro t ht
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have ht_ge : (x : ℝ) - δ ≤ (t : ℝ) :=
      le_trans (le_max_right _ _) (Subtype.coe_le_coe.mpr ht.1)
    have ht_le : (t : ℝ) ≤ (x : ℝ) + δ :=
      le_trans (Subtype.coe_le_coe.mpr ht.2) (min_le_right _ _)
    have habs : |(t : ℝ) - (x : ℝ)| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith
    have hlt : δ < ε := by dsimp [δ]; linarith
    exact lt_of_le_of_lt habs hlt
  have hvol_le : volume (Icc a b) ≤ volume U :=
    measure_mono (hIcc_sub.trans hball)
  have hvol_pos : (0 : ℝ≥0∞) < volume (Icc a b) := by
    rw [unitInterval.volume_Icc]
    have : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (Subtype.mk_lt_mk.mp hab)
    exact ENNReal.ofReal_pos.mpr this
  exact ne_of_gt (lt_of_lt_of_le hvol_pos hvol_le)

private noncomputable def reflectionLaw_boxKernel {K : Type*} [PseudoMetricSpace K] {q : ℕ}
    (z : Fin q → K) (δ : ℝ) (u : Fin q → K) : ℝ :=
  ∏ j, max 0 (1 - dist (u j) (z j) / δ)

private lemma reflectionLaw_boxKernel_nonneg {K : Type*} [PseudoMetricSpace K] {q : ℕ}
    {z : Fin q → K} {δ : ℝ} (u : Fin q → K) : 0 ≤ reflectionLaw_boxKernel z δ u := by
  unfold reflectionLaw_boxKernel
  refine Finset.prod_nonneg fun j _ => ?_
  exact le_max_left _ _

private lemma reflectionLaw_boxKernel_le_one {K : Type*} [PseudoMetricSpace K] {q : ℕ}
    {z : Fin q → K} {δ : ℝ} (hδ : 0 < δ) (u : Fin q → K) :
    reflectionLaw_boxKernel z δ u ≤ 1 := by
  unfold reflectionLaw_boxKernel
  refine Finset.prod_le_one₀ (fun j _ => le_max_left _ _) fun j _ => ?_
  refine max_le zero_le_one ?_
  have : 0 ≤ dist (u j) (z j) / δ := div_nonneg dist_nonneg hδ.le
  linarith

private lemma reflectionLaw_boxKernel_continuous {K : Type*} [PseudoMetricSpace K] {q : ℕ}
    (z : Fin q → K) (δ : ℝ) : Continuous (reflectionLaw_boxKernel z δ) := by
  unfold reflectionLaw_boxKernel
  refine continuous_finsetProd Finset.univ fun j _ => ?_
  have h : Continuous (fun u : Fin q → K => dist (u j) (z j)) :=
    (continuous_apply j).dist continuous_const
  exact continuous_const.max (continuous_const.sub (h.div_const δ))

private lemma reflectionLaw_boxKernel_self {K : Type*} [PseudoMetricSpace K] {q : ℕ}
    (z : Fin q → K) (δ : ℝ) : reflectionLaw_boxKernel z δ z = 1 := by
  unfold reflectionLaw_boxKernel
  refine Finset.prod_eq_one fun j _ => ?_
  simp

private lemma reflectionLaw_boxKernel_pos_imp {K : Type*} [PseudoMetricSpace K] {q : ℕ}
    {z : Fin q → K} {δ : ℝ} (hδ : 0 < δ) {u : Fin q → K}
    (hpos : 0 < reflectionLaw_boxKernel z δ u) : ∀ j, dist (u j) (z j) < δ := by
  intro j
  have hfac_pos : 0 < max 0 (1 - dist (u j) (z j) / δ) := by
    by_contra hnot
    have hle : max 0 (1 - dist (u j) (z j) / δ) = 0 :=
      le_antisymm (le_of_not_gt hnot) (le_max_left _ _)
    have hprod_zero : reflectionLaw_boxKernel z δ u = 0 := by
      unfold reflectionLaw_boxKernel
      exact Finset.prod_eq_zero (Finset.mem_univ j) hle
    linarith
  have hlt1 : 0 < 1 - dist (u j) (z j) / δ := by
    by_contra hnot
    have hle : 1 - dist (u j) (z j) / δ ≤ 0 := le_of_not_gt hnot
    have hzero : max 0 (1 - dist (u j) (z j) / δ) = 0 := max_eq_left hle
    linarith
  have hdiv : dist (u j) (z j) / δ < 1 := by linarith
  exact (div_lt_one hδ).mp hdiv

private lemma reflectionLaw_boxKernel_dist_lt {K : Type*} [PseudoMetricSpace K] {q : ℕ}
    {z : Fin q → K} {δ : ℝ} (hδ : 0 < δ) {u : Fin q → K}
    (hpos : 0 < reflectionLaw_boxKernel z δ u) : dist u z < δ :=
  (dist_pi_lt_iff hδ).mpr (reflectionLaw_boxKernel_pos_imp hδ hpos)

private lemma reflectionLaw_boxKernel_integral_tendsto {K : Type*} [MetricSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {q : ℕ}
    {π : Measure (Fin q → K)}
    [IsProbabilityMeasure π] [π.IsOpenPosMeasure] {z : Fin q → K}
    {G : (Fin q → K) → ℝ} (hG : Continuous G)
    (hG_bdd : ∃ C, ∀ u, |G u| ≤ C) :
    Tendsto (fun δ : ℝ =>
      (∫ u, G u * reflectionLaw_boxKernel z δ u ∂π) /
        (∫ u, reflectionLaw_boxKernel z δ u ∂π))
      (𝓝[>] 0) (𝓝 (G z)) := by
  obtain ⟨C, hC⟩ := hG_bdd
  have hC_nonneg : 0 ≤ C := (abs_nonneg (G z)).trans (hC z)
  have hK_int : ∀ {δ : ℝ}, 0 < δ →
      Integrable (fun u : Fin q → K => reflectionLaw_boxKernel z δ u) π := by
    intro δ hδ
    refine Integrable.of_bound (reflectionLaw_boxKernel_continuous z δ).aestronglyMeasurable
      1 (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (reflectionLaw_boxKernel_nonneg u)]
    exact reflectionLaw_boxKernel_le_one hδ u
  have hw_pos : ∀ {δ : ℝ}, 0 < δ →
      0 < ∫ u, reflectionLaw_boxKernel z δ u ∂π := by
    intro δ hδ
    refine integral_pos_of_integrable_nonneg_nonzero (x := z)
      (reflectionLaw_boxKernel_continuous z δ) (hK_int hδ) ?_ ?_
    · intro u
      exact reflectionLaw_boxKernel_nonneg u
    · rw [reflectionLaw_boxKernel_self]
      norm_num
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δc, hδc, hball⟩ :=
    Metric.continuousAt_iff.mp hG.continuousAt (ε / 2) (by positivity)
  have hIoo : Ioo (0 : ℝ) δc ∈ 𝓝[>] (0 : ℝ) := by
    have h3 : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
    have h4 : Iio δc ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds hδc)
    have hset : Ioo (0 : ℝ) δc = Ioi (0 : ℝ) ∩ Iio δc := by
      ext x
      simp [Set.Ioo, Set.Ioi, Set.Iio]
    rw [hset]
    exact Filter.inter_mem h3 h4
  filter_upwards [hIoo] with δ hδmem
  obtain ⟨hδ, hδlt⟩ := hδmem
  let w : ℝ := ∫ u, reflectionLaw_boxKernel z δ u ∂π
  have hw : 0 < w := hw_pos hδ
  let Kδ : (Fin q → K) → ℝ := fun u => reflectionLaw_boxKernel z δ u
  have hKθ_int : Integrable Kδ π := hK_int hδ
  have hK_meas : AEStronglyMeasurable Kδ π :=
    (reflectionLaw_boxKernel_continuous z δ).aestronglyMeasurable
  have hG_meas : AEStronglyMeasurable G π := hG.aestronglyMeasurable
  have hGK_meas : AEStronglyMeasurable (fun u : Fin q → K => G u * Kδ u) π :=
    hG_meas.mul hK_meas
  have hGK_int : Integrable (fun u : Fin q → K => G u * Kδ u) π := by
    refine Integrable.of_bound hGK_meas C (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (reflectionLaw_boxKernel_nonneg u)]
    have hGu : |G u| ≤ C := hC u
    have hKu : Kδ u ≤ 1 := reflectionLaw_boxKernel_le_one hδ u
    calc |G u| * Kδ u ≤ C * 1 :=
          mul_le_mul hGu hKu (reflectionLaw_boxKernel_nonneg u) hC_nonneg
      _ = C := mul_one C
  have hconst_int : Integrable (fun u : Fin q → K => G z * Kδ u) π :=
    hKθ_int.const_mul (G z)
  have hdiff_meas : AEStronglyMeasurable
      (fun u : Fin q → K => (G u - G z) * Kδ u) π :=
    (hG_meas.sub aestronglyMeasurable_const).mul hK_meas
  have hdiff_int : Integrable (fun u : Fin q → K => (G u - G z) * Kδ u) π := by
    refine Integrable.of_bound hdiff_meas (C + |G z|) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (reflectionLaw_boxKernel_nonneg u)]
    have hdiff : |G u - G z| ≤ C + |G z| := by
      calc |G u - G z| ≤ |G u| + |G z| := abs_sub _ _
        _ ≤ C + |G z| := by linarith [hC u]
    have hKu : Kδ u ≤ 1 := reflectionLaw_boxKernel_le_one hδ u
    calc |G u - G z| * Kδ u ≤ (C + |G z|) * 1 :=
          mul_le_mul hdiff hKu (reflectionLaw_boxKernel_nonneg u)
            (by linarith [abs_nonneg (G z)])
      _ = C + |G z| := mul_one _
  have hsub : (∫ u, G u * reflectionLaw_boxKernel z δ u ∂π) / w - G z =
      (∫ u, (G u - G z) * reflectionLaw_boxKernel z δ u ∂π) / w := by
    have hsub_int : ∫ u, (G u - G z) * reflectionLaw_boxKernel z δ u ∂π =
        (∫ u, G u * reflectionLaw_boxKernel z δ u ∂π) - G z * w := by
      have hfun : (fun u : Fin q → K => (G u - G z) * Kδ u) =
          (fun u => G u * Kδ u - G z * Kδ u) := by
        funext u
        ring
      rw [hfun, integral_sub hGK_int hconst_int, integral_const_mul]
    rw [hsub_int]
    field_simp [hw.ne']
  have hbound : |(∫ u, (G u - G z) * Kδ u ∂π) / w| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    calc |∫ u, (G u - G z) * Kδ u ∂π|
        ≤ ∫ u, |(G u - G z) * Kδ u| ∂π := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun u : Fin q → K => (G u - G z) * Kδ u)
      _ = ∫ u, |G u - G z| * Kδ u ∂π := by
          congr 1
          ext u
          rw [abs_mul, abs_of_nonneg (reflectionLaw_boxKernel_nonneg u)]
      _ ≤ ∫ u, (ε / 2) * Kδ u ∂π := by
          refine integral_mono ?_ ?_ fun u => ?_
          · refine hdiff_int.norm.congr (Eventually.of_forall fun u => ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (reflectionLaw_boxKernel_nonneg u)]
          · exact hKθ_int.const_mul (ε / 2)
          · by_cases hK : Kδ u = 0
            · simp [hK]
            · have hKpos : 0 < Kδ u :=
                lt_of_le_of_ne (reflectionLaw_boxKernel_nonneg u) (Ne.symm hK)
              have hdu : dist u z < δ := reflectionLaw_boxKernel_dist_lt hδ hKpos
              have hGdiff : |G u - G z| < ε / 2 := by
                have hd := hball (hdu.trans hδlt)
                simpa [Real.dist_eq] using hd
              exact mul_le_mul_of_nonneg_right hGdiff.le (reflectionLaw_boxKernel_nonneg u)
      _ = (ε / 2) * w := by rw [integral_const_mul]
  rw [Real.dist_eq]
  change |(∫ u, G u * reflectionLaw_boxKernel z δ u ∂π) / w - G z| < ε
  rw [hsub]
  exact lt_of_le_of_lt hbound (half_lt_self hε)

private lemma reflectionLaw_loopCode_eq_pathLoopDist {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ}
    (hf : NoNegJump f) (s t : I) :
    loopCode a f (s, t) = pathLoopDist a f s t := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (a := a) hf ha
  have hdist : (pathLoopPseudometric a f).distance = pathLoopDist a f := by
    unfold pathLoopPseudometric
    split_ifs with h
    · exact h.choose_spec
    · exact absurd ⟨d, hd⟩ h
  change (pathLoopPseudometric a f).distance s t = pathLoopDist a f s t
  rw [hdist]

private lemma reflectionLaw_exists_interpolation {K : Type*} [MetricSpace K] [CompactSpace K]
    {Z : Set K} (hZ : Dense Z) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : ℕ) (z : Fin q → K) (φ : Fin q → C(K, ℝ)),
      (∀ j, z j ∈ Z) ∧
      (∀ x, ∃ j, dist x (z j) < δ) ∧
      (∀ j x, 0 ≤ φ j x) ∧
      (∀ x, ∑ j, φ j x = 1) ∧
      (∀ j x, δ ≤ dist x (z j) → φ j x = 0) := by
  have hcover : (Set.univ : Set K) ⊆ ⋃ z : Z, Metric.ball (z : K) δ := by
    intro x _
    obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.mp (hZ x) δ hδ
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, by simpa [Metric.mem_ball] using hxz⟩
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set K)).elim_finite_subcover
    (fun z : Z => Metric.ball (z : K) δ) (fun _ => Metric.isOpen_ball) hcover
  let e := t.equivFin
  let zZ : Fin t.card → Z := fun j => (e.symm j : Z)
  let z : Fin t.card → K := fun j => (zZ j : K)
  have hzZ : ∀ j, z j ∈ Z := fun j => (zZ j).2
  have hzcover : ∀ x : K, ∃ j, dist x (z j) < δ := by
    intro x
    have hx := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨i, hit, hxball⟩ := hx
    let j : Fin t.card := e ⟨i, hit⟩
    refine ⟨j, ?_⟩
    have hzj : z j = (i : K) := by
      simp [z, zZ, j, e]
    simpa [hzj, Metric.mem_ball] using hxball
  let ψ : Fin t.card → C(K, ℝ) := fun j =>
    ⟨fun x => max 0 (δ - dist x (z j)), by fun_prop⟩
  have hψ_nonneg : ∀ j x, 0 ≤ ψ j x := fun j x => le_max_left _ _
  let S : C(K, ℝ) := ∑ j, ψ j
  have hSpos : ∀ x, 0 < S x := by
    intro x
    obtain ⟨j0, hj0⟩ := hzcover x
    have hψpos : 0 < ψ j0 x := by
      simp [ψ, max_eq_right (sub_pos.mpr hj0).le, sub_pos.mpr hj0]
    have hsum_eq : S x = ∑ j, ψ j x := by simp [S]
    rw [hsum_eq]
    exact lt_of_lt_of_le hψpos
      (Finset.single_le_sum (fun j _ => hψ_nonneg j x) (Finset.mem_univ j0))
  let φ : Fin t.card → C(K, ℝ) := fun j =>
    ⟨fun x => ψ j x / S x, by
      exact (ψ j).continuous.div S.continuous (fun x => (hSpos x).ne')⟩
  refine ⟨t.card, z, φ, hzZ, hzcover, ?_, ?_, ?_⟩
  · intro j x
    exact div_nonneg (hψ_nonneg j x) (hSpos x).le
  · intro x
    change ∑ j, ψ j x / S x = 1
    rw [← Finset.sum_div]
    have hSx : S x = ∑ j, ψ j x := by simp [S]
    rw [← hSx, div_self (hSpos x).ne']
  · intro j x hdist
    change ψ j x / S x = 0
    have hle : δ - dist x (z j) ≤ 0 := sub_nonpos.mpr hdist
    have hψzero : ψ j x = 0 := by simp [ψ, max_eq_left hle]
    simp [hψzero]

private lemma reflectionLaw_continuous_finset_sum_smul_continuousMap {K : Type*}
    [MetricSpace K] [CompactSpace K] {q : ℕ} (φ : Fin q → C(K, ℝ))
    (hφ_nonneg : ∀ j x, 0 ≤ φ j x) (hφ_sum : ∀ x, ∑ j, φ j x = 1) :
    Continuous (fun v : Fin q → ℝ => ∑ j, v j • φ j) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨ε / ((q : ℝ) + 1), by positivity, fun w hw => ?_⟩
  rw [dist_comm w v] at hw
  have hnorm : ‖(∑ j, w j • φ j) - (∑ j, v j • φ j)‖ ≤ (q : ℝ) * dist v w := by
    rw [ContinuousMap.norm_le _ (mul_nonneg (Nat.cast_nonneg q) dist_nonneg)]
    intro x
    change ‖(∑ j, w j • φ j) x - (∑ j, v j • φ j) x‖ ≤ (q : ℝ) * dist v w
    have hval : ((∑ j, w j • φ j) x - (∑ j, v j • φ j) x)
        = ∑ j, (w j - v j) * φ j x := by
      simp [Finset.sum_apply, sub_mul, Finset.sum_sub_distrib]
    rw [hval, Real.norm_eq_abs]
    calc
      |∑ j, (w j - v j) * φ j x| ≤ ∑ j, |(w j - v j) * φ j x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin q, dist v w := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have hvj : |w j - v j| ≤ dist v w := by
          have hd := dist_le_pi_dist v w j
          simpa [Real.dist_eq, abs_sub_comm] using hd
        have hφle : |φ j x| ≤ 1 := by
          rw [abs_of_nonneg (hφ_nonneg j x)]
          exact (Finset.single_le_sum (fun i _ => hφ_nonneg i x)
            (Finset.mem_univ j)).trans_eq (hφ_sum x)
        calc
          |w j - v j| * |φ j x| ≤ dist v w * 1 := by gcongr
          _ = dist v w := mul_one _
      _ = (q : ℝ) * dist v w := by simp
  have hlt : (q : ℝ) * dist v w < ε := by
    have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hmain : (q : ℝ) * (ε / ((q : ℝ) + 1)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ hq1]
      nlinarith
    exact (mul_le_mul_of_nonneg_left hw.le (Nat.cast_nonneg q)).trans_lt hmain
  rw [dist_eq_norm]
  exact hnorm.trans_lt hlt

private lemma reflectionLaw_norm_interpolation_approx {K : Type*}
    [MetricSpace K] [CompactSpace K] {q : ℕ} {z : Fin q → K} {φ : Fin q → C(K, ℝ)}
    {δ ε : ℝ} (hε : 0 ≤ ε)
    (hφ_nonneg : ∀ j x, 0 ≤ φ j x) (hφ_sum : ∀ x, ∑ j, φ j x = 1)
    (hφ_zero : ∀ j x, δ ≤ dist x (z j) → φ j x = 0)
    {f : C(K, ℝ)} (hf : ∀ x y, dist x y ≤ δ → |f x - f y| ≤ ε) :
    ‖(∑ j, f (z j) • φ j) - f‖ ≤ ε := by
  rw [ContinuousMap.norm_le _ hε]
  intro x
  have hval : (∑ j, f (z j) • φ j) x - f x
      = ∑ j, φ j x * (f (z j) - f x) := by
    have h1 : (∑ j, f (z j) • φ j) x = ∑ j, f (z j) * φ j x := by
      simp [Finset.sum_apply]
    have h2 : f x = ∑ j, φ j x * f x := by
      calc
        f x = (∑ j, φ j x) * f x := by rw [hφ_sum x, one_mul]
        _ = ∑ j, φ j x * f x := by rw [Finset.sum_mul]
    calc
      (∑ j, f (z j) • φ j) x - f x
          = (∑ j, f (z j) * φ j x) - f x := by rw [h1]
      _ = (∑ j, f (z j) * φ j x) - ∑ j, φ j x * f x := by rw [← h2]
      _ = ∑ j, (f (z j) * φ j x - φ j x * f x) := by rw [Finset.sum_sub_distrib]
      _ = ∑ j, φ j x * (f (z j) - f x) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
  change ‖(∑ j, f (z j) • φ j) x - f x‖ ≤ ε
  rw [hval, Real.norm_eq_abs]
  calc
    |∑ j, φ j x * (f (z j) - f x)| ≤ ∑ j, |φ j x * (f (z j) - f x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, φ j x * ε := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hd : dist x (z j) ≤ δ
      · rw [abs_mul, abs_of_nonneg (hφ_nonneg j x)]
        exact mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using hf x (z j) hd)
          (hφ_nonneg j x)
      · have hge : δ ≤ dist x (z j) := le_of_not_ge hd
        have h0 : φ j x = 0 := hφ_zero j x hge
        simp [h0]
    _ = (∑ j, φ j x) * ε := by rw [Finset.sum_mul]
    _ = ε := by rw [hφ_sum x, one_mul]

private lemma reflectionLaw_aemeasurable_loopCode_of_ae_noNegJump {a : ℝ} (ha : 0 ≤ a)
    {Q : Measure (D 1 ℝ)} (hjump : ∀ᵐ f ∂Q, NoNegJump f) :
    AEMeasurable (fun f : D 1 ℝ => loopCode a f) Q := by
  classical
  let δk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδk_pos : ∀ k, 0 < δk k := fun k => by dsimp [δk]; positivity
  have hδk_tendsto : Tendsto δk atTop (𝓝 0) := by
    dsimp [δk]
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose q z φ hq using fun k : ℕ =>
    reflectionLaw_exists_interpolation (K := I × I) (Z := Set.univ) dense_univ (hδk_pos k)
  have hφ_nonneg : ∀ k j x, 0 ≤ φ k j x := fun k j x => (hq k).2.2.1 j x
  have hφ_sum : ∀ k x, ∑ j, φ k j x = 1 := fun k x => (hq k).2.2.2.1 x
  have hφ_zero : ∀ k j x, δk k ≤ dist x (z k j) → φ k j x = 0 :=
    fun k j x => (hq k).2.2.2.2 j x
  let T : ∀ k, (Fin (q k) → ℝ) → C(I × I, ℝ) := fun k v => ∑ j, v j • φ k j
  have hT_cont : ∀ k, Continuous (T k) := fun k =>
    reflectionLaw_continuous_finset_sum_smul_continuousMap (φ k) (hφ_nonneg k) (hφ_sum k)
  have hloop_coord_ae : ∀ x : I × I,
      ∀ᵐ f ∂Q, loopCode a f x =
        (exists_measurable_pathLoopDist a x.1 x.2).choose f := by
    intro x
    filter_upwards [hjump] with f hf
    rw [reflectionLaw_loopCode_eq_pathLoopDist ha hf x.1 x.2]
    exact (exists_measurable_pathLoopDist a x.1 x.2).choose_spec.2 f hf
  have hloop_coord : ∀ x : I × I,
      AEMeasurable (fun f : D 1 ℝ => loopCode a f x) Q := by
    intro x
    have hGmeas : Measurable
        ((exists_measurable_pathLoopDist a x.1 x.2).choose : D 1 ℝ → ℝ) :=
      (exists_measurable_pathLoopDist a x.1 x.2).choose_spec.1
    have hsymm : ∀ᵐ f ∂Q, (exists_measurable_pathLoopDist a x.1 x.2).choose f =
        loopCode a f x := by
      filter_upwards [hloop_coord_ae x] with f hf
      exact hf.symm
    exact hGmeas.aemeasurable.congr hsymm
  let F : ℕ → D 1 ℝ → C(I × I, ℝ) := fun k f =>
    T k (fun j : Fin (q k) => loopCode a f (z k j))
  have hF_meas : ∀ k, AEMeasurable (F k) Q := by
    intro k
    have hv : AEMeasurable
        (fun f : D 1 ℝ => fun j : Fin (q k) => loopCode a f (z k j)) Q := by
      rw [aemeasurable_pi_iff]
      intro j
      exact hloop_coord (z k j)
    exact (hT_cont k).measurable.comp_aemeasurable hv
  have hF_tendsto : ∀ f : D 1 ℝ,
      Tendsto (fun k => F k f) atTop (𝓝 (loopCode a f)) := by
    intro f
    have huc : UniformContinuous (loopCode a f) :=
      CompactSpace.uniformContinuous_of_continuous (loopCode a f).continuous
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δu, hδu, hmod⟩ :=
      Metric.uniformContinuous_iff.mp huc (ε / 2) (by positivity)
    filter_upwards [hδk_tendsto.eventually (Iio_mem_nhds hδu)] with k hk
    have hosc : ∀ x y : I × I, dist x y ≤ δk k →
        |(loopCode a f) x - (loopCode a f) y| ≤ ε / 2 := by
      intro x y hxy
      have hd := hmod (hxy.trans_lt hk)
      rw [Real.dist_eq] at hd
      exact hd.le
    have hnorm := reflectionLaw_norm_interpolation_approx
      (K := I × I) (q := q k) (z := z k) (φ := φ k) (δ := δk k) (ε := ε / 2)
      (by positivity) (hφ_nonneg k) (hφ_sum k) (hφ_zero k) hosc
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hnorm (half_lt_self hε)
  exact aemeasurable_of_tendsto_metrizable_ae'
    (f := F) (g := fun f : D 1 ℝ => loopCode a f) hF_meas
    (Filter.Eventually.of_forall hF_tendsto)

private lemma reflectionLaw_aemeasurable_loopCode
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    AEMeasurable (fun f : D 1 ℝ => loopCode 1 (vervaatD f)) Q := by
  have hjumpQ : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), NoNegJump (vervaatD f) :=
    hQ.ae_noNegJump_vervaatD hT hX hint
  have hjump_map : ∀ᵐ g ∂((Q : Measure (D 1 ℝ)).map vervaatD), NoNegJump g :=
    (ae_map_iff measurable_vervaatD.aemeasurable measurableSet_noNegJump).mpr hjumpQ
  have hmeas_g : AEMeasurable (fun g : D 1 ℝ => loopCode 1 g)
      ((Q : Measure (D 1 ℝ)).map vervaatD) :=
    reflectionLaw_aemeasurable_loopCode_of_ae_noNegJump (by norm_num : (0 : ℝ) ≤ 1) hjump_map
  exact hmeas_g.comp_quasiMeasurePreserving
    (measurable_vervaatD.quasiMeasurePreserving (Q : Measure (D 1 ℝ)))

private abbrev reflectionLaw_sigmaK : I × I → I × I :=
  Prod.map unitInterval.symm unitInterval.symm

private lemma reflectionLaw_sigmaK_apply (p : I × I) :
    reflectionLaw_sigmaK p = (unitInterval.symm p.1, unitInterval.symm p.2) := by
  rw [reflectionLaw_sigmaK, Prod.map_apply']

private lemma reflectionLaw_sigmaK_symm (p : I × I) :
    reflectionLaw_sigmaK (reflectionLaw_sigmaK p) = p := by
  ext <;> simp [reflectionLaw_sigmaK]

private abbrev reflectionLaw_sigmaPi {q : ℕ} : (Fin q → I × I) → (Fin q → I × I) :=
  fun u j => reflectionLaw_sigmaK (u j)

private lemma reflectionLaw_sigmaPi_symm {q : ℕ} (u : Fin q → I × I) :
    reflectionLaw_sigmaPi (reflectionLaw_sigmaPi u) = u := by
  funext j
  exact reflectionLaw_sigmaK_symm (u j)

private lemma reflectionLaw_dist_unitInterval_symm (x y : I) :
    dist (unitInterval.symm x) (unitInterval.symm y) = dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [unitInterval.coe_symm_eq]
  have h : (1 - (x : ℝ)) - (1 - (y : ℝ)) = -((x : ℝ) - (y : ℝ)) := by ring
  rw [h, abs_neg]

private lemma reflectionLaw_dist_sigmaK (p q : I × I) :
    dist (reflectionLaw_sigmaK p) (reflectionLaw_sigmaK q) = dist p q := by
  simp only [reflectionLaw_sigmaK_apply, Prod.dist_eq]
  rw [reflectionLaw_dist_unitInterval_symm, reflectionLaw_dist_unitInterval_symm]

private lemma reflectionLaw_dist_sigmaK_center (p z : I × I) :
    dist (reflectionLaw_sigmaK p) z = dist p (reflectionLaw_sigmaK z) := by
  have h := reflectionLaw_dist_sigmaK p (reflectionLaw_sigmaK z)
  rw [reflectionLaw_sigmaK_symm] at h
  exact h

private lemma reflectionLaw_boxKernel_sigma {q : ℕ} (z u : Fin q → I × I) (δ : ℝ) :
    reflectionLaw_boxKernel z δ (reflectionLaw_sigmaPi u) =
      reflectionLaw_boxKernel (reflectionLaw_sigmaPi z) δ u := by
  unfold reflectionLaw_boxKernel
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [reflectionLaw_sigmaPi, reflectionLaw_dist_sigmaK_center]

private lemma reflectionLaw_boxKernel_sigma_sigma {q : ℕ} (z u : Fin q → I × I) (δ : ℝ) :
    reflectionLaw_boxKernel (reflectionLaw_sigmaPi z) δ (reflectionLaw_sigmaPi u) =
      reflectionLaw_boxKernel z δ u := by
  rw [reflectionLaw_boxKernel_sigma (reflectionLaw_sigmaPi z) u δ,
    reflectionLaw_sigmaPi_symm z]

private lemma reflectionLaw_measurePreserving_sigmaK :
    MeasurePreserving reflectionLaw_sigmaK (volume : Measure (I × I)) (volume : Measure (I × I)) := by
  change MeasurePreserving (Prod.map unitInterval.symm unitInterval.symm)
    ((volume : Measure I).prod (volume : Measure I))
    ((volume : Measure I).prod (volume : Measure I))
  exact MeasurePreserving.prod
    (unitInterval.measurePreserving_symm)
    (unitInterval.measurePreserving_symm)

private lemma reflectionLaw_measurePreserving_sigmaPi {q : ℕ} :
    MeasurePreserving (reflectionLaw_sigmaPi (q := q))
      (Measure.pi fun _ : Fin q => (volume : Measure (I × I)))
      (Measure.pi fun _ : Fin q => (volume : Measure (I × I))) := by
  change MeasurePreserving (fun (u : Fin q → I × I) (j : Fin q) => reflectionLaw_sigmaK (u j))
    (Measure.pi fun _ : Fin q => (volume : Measure (I × I)))
    (Measure.pi fun _ : Fin q => (volume : Measure (I × I)))
  exact measurePreserving_pi
    (fun _ : Fin q => (volume : Measure (I × I)))
    (fun _ : Fin q => (volume : Measure (I × I)))
    (f := fun _ => reflectionLaw_sigmaK)
    (fun _ => reflectionLaw_measurePreserving_sigmaK)

private lemma reflectionLaw_boxKernel_integral_pos {K : Type*} [MetricSpace K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {q : ℕ}
    {π : Measure (Fin q → K)}
    [IsProbabilityMeasure π] [π.IsOpenPosMeasure] {z : Fin q → K} {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ u, reflectionLaw_boxKernel z δ u ∂π := by
  have hK_int : Integrable (fun u : Fin q → K => reflectionLaw_boxKernel z δ u) π := by
    refine Integrable.of_bound (reflectionLaw_boxKernel_continuous z δ).aestronglyMeasurable
      1 (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (reflectionLaw_boxKernel_nonneg u)]
    exact reflectionLaw_boxKernel_le_one hδ u
  refine integral_pos_of_integrable_nonneg_nonzero (x := z)
    (reflectionLaw_boxKernel_continuous z δ) hK_int ?_ ?_
  · intro u
    exact reflectionLaw_boxKernel_nonneg u
  · rw [reflectionLaw_boxKernel_self]
    norm_num

private lemma reflectionLaw_boxKernel_integral_sigma {q : ℕ} (z : Fin q → I × I) (δ : ℝ) :
    (∫ u : Fin q → I × I,
      reflectionLaw_boxKernel (reflectionLaw_sigmaPi z) δ u
        ∂(Measure.pi fun _ : Fin q => (volume : Measure (I × I))))
      = ∫ u : Fin q → I × I,
        reflectionLaw_boxKernel z δ u
          ∂(Measure.pi fun _ : Fin q => (volume : Measure (I × I))) := by
  let π : Measure (Fin q → I × I) := Measure.pi fun _ : Fin q => (volume : Measure (I × I))
  have hmp : MeasurePreserving (reflectionLaw_sigmaPi (q := q)) π π :=
    reflectionLaw_measurePreserving_sigmaPi
  have hK_meas : AEStronglyMeasurable
      (fun u : Fin q → I × I => reflectionLaw_boxKernel z δ u) π :=
    (reflectionLaw_boxKernel_continuous z δ).aestronglyMeasurable
  have hK_meas' : AEStronglyMeasurable
      (fun u : Fin q → I × I => reflectionLaw_boxKernel z δ u)
      (Measure.map (reflectionLaw_sigmaPi (q := q)) π) := by
    rw [hmp.map_eq]
    exact hK_meas
  have hchange : ∫ u : Fin q → I × I,
      reflectionLaw_boxKernel z δ (reflectionLaw_sigmaPi u) ∂π =
      ∫ u : Fin q → I × I, reflectionLaw_boxKernel z δ u ∂π := by
    have hm := integral_map (μ := π) (φ := reflectionLaw_sigmaPi)
      hmp.measurable.aemeasurable hK_meas'
    rw [hmp.map_eq] at hm
    exact hm.symm
  calc
    (∫ u, reflectionLaw_boxKernel (reflectionLaw_sigmaPi z) δ u ∂π)
        = ∫ u, reflectionLaw_boxKernel z δ (reflectionLaw_sigmaPi u) ∂π := by
          congr 1
          ext u
          exact (reflectionLaw_boxKernel_sigma z u δ).symm
    _ = ∫ u, reflectionLaw_boxKernel z δ u ∂π := hchange

private lemma reflectionLaw_aestronglyMeasurable_eval {q : ℕ} {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q] {c : D 1 ℝ → C(I × I, ℝ)} (hc : AEMeasurable c Q)
    (F : (Fin q → ℝ) →ᵇ ℝ) :
    AEStronglyMeasurable
      (fun p : D 1 ℝ × (Fin q → I × I) => F (fun j => c p.1 (p.2 j)))
      (Q.prod (Measure.pi fun _ : Fin q => (volume : Measure (I × I)))) := by
  let π : Measure (Fin q → I × I) := Measure.pi fun _ : Fin q => (volume : Measure (I × I))
  have hc_prod : AEMeasurable
      (fun p : D 1 ℝ × (Fin q → I × I) => c p.1) (Q.prod π) :=
    hc.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hpair : AEMeasurable
      (fun p : D 1 ℝ × (Fin q → I × I) => (c p.1, p.2)) (Q.prod π) :=
    hc_prod.prodMk measurable_snd.aemeasurable
  have hcont : Continuous
      (fun p : C(I × I, ℝ) × (Fin q → I × I) => F (fun j => p.1 (p.2 j))) := by
    exact F.continuous.comp (continuous_pi fun j =>
      continuous_eval.comp (continuous_fst.prodMk
        ((continuous_apply j).comp continuous_snd)))
  have hm : AEMeasurable
      (fun p : D 1 ℝ × (Fin q → I × I) => F (fun j => c p.1 (p.2 j))) (Q.prod π) :=
    hcont.measurable.comp_aemeasurable hpair
  simpa [π] using hm.aestronglyMeasurable

private lemma reflectionLaw_aestronglyMeasurable_prod {q : ℕ} {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q] {c : D 1 ℝ → C(I × I, ℝ)} (hc : AEMeasurable c Q)
    (F : (Fin q → ℝ) →ᵇ ℝ) (z : Fin q → I × I) (δ : ℝ) :
    AEStronglyMeasurable
      (fun p : D 1 ℝ × (Fin q → I × I) =>
        F (fun j => c p.1 (p.2 j)) * reflectionLaw_boxKernel z δ p.2)
      (Q.prod (Measure.pi fun _ : Fin q => (volume : Measure (I × I)))) := by
  have hA := reflectionLaw_aestronglyMeasurable_eval (Q := Q) (c := c) hc F
  have hK : AEStronglyMeasurable
      (fun p : D 1 ℝ × (Fin q → I × I) => reflectionLaw_boxKernel z δ p.2)
      (Q.prod (Measure.pi fun _ : Fin q => (volume : Measure (I × I)))) :=
    ((reflectionLaw_boxKernel_continuous z δ).comp continuous_snd).aestronglyMeasurable
  exact hA.mul hK

private lemma reflectionLaw_integral_reflect_times {q : ℕ} {Q : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q] {c : D 1 ℝ → C(I × I, ℝ)} (hc : AEMeasurable c Q)
    (F : (Fin q → ℝ) →ᵇ ℝ) (z : Fin q → I × I) (δ : ℝ) :
    (∫ p : D 1 ℝ × (Fin q → I × I),
      F (fun j => c p.1 (reflectionLaw_sigmaK (p.2 j))) *
        reflectionLaw_boxKernel z δ p.2
      ∂(Q.prod (Measure.pi fun _ : Fin q => (volume : Measure (I × I)))))
     = ∫ p : D 1 ℝ × (Fin q → I × I),
      F (fun j => c p.1 (p.2 j)) *
        reflectionLaw_boxKernel (reflectionLaw_sigmaPi z) δ p.2
      ∂(Q.prod (Measure.pi fun _ : Fin q => (volume : Measure (I × I)))) := by
  let π : Measure (Fin q → I × I) := Measure.pi fun _ : Fin q => (volume : Measure (I × I))
  let T : D 1 ℝ × (Fin q → I × I) → D 1 ℝ × (Fin q → I × I) :=
    Prod.map id (reflectionLaw_sigmaPi (q := q))
  have hT : MeasurePreserving T (Q.prod π) (Q.prod π) :=
    (MeasurePreserving.id (Q : Measure (D 1 ℝ))).prod
      (reflectionLaw_measurePreserving_sigmaPi)
  let H : D 1 ℝ × (Fin q → I × I) → ℝ := fun p =>
    F (fun j => c p.1 (p.2 j)) * reflectionLaw_boxKernel (reflectionLaw_sigmaPi z) δ p.2
  have hH_meas : AEStronglyMeasurable H (Q.prod π) :=
    reflectionLaw_aestronglyMeasurable_prod (Q := Q) (c := c) hc F (reflectionLaw_sigmaPi z) δ
  have hH_meas_target : AEStronglyMeasurable H (Measure.map T (Q.prod π)) := by
    rw [hT.map_eq]
    exact hH_meas
  have hmap_int : ∫ p, H p ∂(Q.prod π) = ∫ p, H (T p) ∂(Q.prod π) := by
    have hm := integral_map (μ := Q.prod π) (φ := T) hT.measurable.aemeasurable
      (f := H) hH_meas_target
    rw [hT.map_eq] at hm
    exact hm
  have hHeq : ∀ p : D 1 ℝ × (Fin q → I × I), H (T p) =
      F (fun j => c p.1 (reflectionLaw_sigmaK (p.2 j))) *
        reflectionLaw_boxKernel z δ p.2 := by
    intro p
    have hTp : T p = (p.1, reflectionLaw_sigmaPi p.2) := by
      simp only [T, Prod.map_apply', id_eq]
    rw [hTp]
    simp only [H]
    have hk : reflectionLaw_boxKernel (reflectionLaw_sigmaPi z) δ
        (reflectionLaw_sigmaPi p.2) =
        reflectionLaw_boxKernel z δ p.2 :=
      reflectionLaw_boxKernel_sigma_sigma z p.2 δ
    rw [hk]
  calc
    (∫ p : D 1 ℝ × (Fin q → I × I),
      F (fun j => c p.1 (reflectionLaw_sigmaK (p.2 j))) *
        reflectionLaw_boxKernel z δ p.2 ∂(Q.prod π))
        = ∫ p, H (T p) ∂(Q.prod π) :=
          integral_congr_ae (Eventually.of_forall fun p => (hHeq p).symm)
    _ = ∫ p, H p ∂(Q.prod π) := hmap_int.symm
    _ = ∫ p : D 1 ℝ × (Fin q → I × I),
      F (fun j => c p.1 (p.2 j)) *
        reflectionLaw_boxKernel (reflectionLaw_sigmaPi z) δ p.2 ∂(Q.prod π) := rfl

private lemma reflectionLaw_tendsto_boxKernel_quotient {q : ℕ}
    {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q] {c : D 1 ℝ → C(I × I, ℝ)}
    (hc : AEMeasurable c Q) (F : (Fin q → ℝ) →ᵇ ℝ) (z : Fin q → I × I) :
    Tendsto (fun δ : ℝ =>
      (∫ p : D 1 ℝ × (Fin q → I × I),
        F (fun j => c p.1 (p.2 j)) * reflectionLaw_boxKernel z δ p.2
        ∂(Q.prod (Measure.pi fun _ : Fin q => (volume : Measure (I × I))))) /
        (∫ u : Fin q → I × I, reflectionLaw_boxKernel z δ u
          ∂(Measure.pi fun _ : Fin q => (volume : Measure (I × I)))))
      (𝓝[>] 0)
      (𝓝 (∫ f : D 1 ℝ, F (fun j => c f (z j)) ∂Q)) := by
  let π : Measure (Fin q → I × I) := Measure.pi fun _ : Fin q => (volume : Measure (I × I))
  have hπ_prob : IsProbabilityMeasure π := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin q => (volume : Measure (I × I)))
    infer_instance
  have hIprod_open : (volume : Measure (I × I)).IsOpenPosMeasure := by
    change ((volume : Measure I).prod (volume : Measure I)).IsOpenPosMeasure
    exact Measure.prod.instIsOpenPosMeasure
  have hπ_open : π.IsOpenPosMeasure := by
    change Measure.IsOpenPosMeasure (Measure.pi fun _ : Fin q => (volume : Measure (I × I)))
    exact Measure.pi.isOpenPosMeasure (μ := fun _ : Fin q => (volume : Measure (I × I)))
  let w : ℝ → ℝ := fun δ => ∫ u : Fin q → I × I, reflectionLaw_boxKernel z δ u ∂π
  let A : D 1 ℝ × (Fin q → I × I) → ℝ := fun p => F (fun j => c p.1 (p.2 j))
  let L : ℝ → D 1 ℝ × (Fin q → I × I) → ℝ := fun δ p =>
    A p * reflectionLaw_boxKernel z δ p.2
  have hA_meas : AEStronglyMeasurable A (Q.prod π) :=
    reflectionLaw_aestronglyMeasurable_eval (Q := Q) (c := c) hc F
  have hK_meas : ∀ δ, AEStronglyMeasurable
      (fun p : D 1 ℝ × (Fin q → I × I) => reflectionLaw_boxKernel z δ p.2) (Q.prod π) :=
    fun δ => ((reflectionLaw_boxKernel_continuous z δ).comp continuous_snd).aestronglyMeasurable
  have hL_int : ∀ {δ : ℝ}, 0 < δ → Integrable (L δ) (Q.prod π) := by
    intro δ hδ
    have hL_meas : AEStronglyMeasurable (L δ) (Q.prod π) := by
      have hmul : AEStronglyMeasurable
          ((fun p : D 1 ℝ × (Fin q → I × I) => A p) *
            (fun p : D 1 ℝ × (Fin q → I × I) => reflectionLaw_boxKernel z δ p.2))
          (Q.prod π) := hA_meas.mul (hK_meas δ)
      rw [show ((fun p : D 1 ℝ × (Fin q → I × I) => A p) *
            (fun p : D 1 ℝ × (Fin q → I × I) => reflectionLaw_boxKernel z δ p.2)) =
          (fun p => A p * reflectionLaw_boxKernel z δ p.2) by funext p; rfl] at hmul
      simpa [L] using hmul
    refine Integrable.of_bound hL_meas ‖F‖ (Eventually.of_forall fun p => ?_)
    have hFb : ‖A p‖ ≤ ‖F‖ := F.norm_coe_le_norm _
    have hKb : ‖reflectionLaw_boxKernel z δ p.2‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (reflectionLaw_boxKernel_nonneg _)]
      exact reflectionLaw_boxKernel_le_one hδ _
    rw [show L δ p = A p * reflectionLaw_boxKernel z δ p.2 from rfl, norm_mul]
    exact (mul_le_mul hFb hKb (norm_nonneg _) (norm_nonneg _)).trans (by rw [mul_one])
  have hK_int : ∀ {δ : ℝ}, 0 < δ → Integrable
      (fun u : Fin q → I × I => reflectionLaw_boxKernel z δ u) π := by
    intro δ hδ
    refine Integrable.of_bound (reflectionLaw_boxKernel_continuous z δ).aestronglyMeasurable 1
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (reflectionLaw_boxKernel_nonneg u)]
    exact reflectionLaw_boxKernel_le_one hδ u
  have hprod_eq : ∀ δ : ℝ, 0 < δ →
      (∫ p, L δ p ∂(Q.prod π)) / w δ =
      ∫ f : D 1 ℝ, (∫ u : Fin q → I × I, L δ (f, u) ∂π) / w δ ∂Q := by
    intro δ hδ
    have hLdiv : Integrable
        (fun p : D 1 ℝ × (Fin q → I × I) => L δ p / w δ) (Q.prod π) := by
      simpa [div_eq_mul_inv] using (hL_int hδ).mul_const (w δ)⁻¹
    calc
      (∫ p, L δ p ∂(Q.prod π)) / w δ
          = ∫ p, L δ p / w δ ∂(Q.prod π) := (integral_div (w δ) (L δ)).symm
      _ = ∫ f : D 1 ℝ, ∫ u : Fin q → I × I, L δ (f, u) / w δ ∂π ∂Q :=
            integral_prod (fun p => L δ p / w δ) hLdiv
      _ = ∫ f : D 1 ℝ, (∫ u : Fin q → I × I, L δ (f, u) ∂π) / w δ ∂Q := by
            congr 1
            ext f
            exact integral_div (w δ) (fun u => L δ (f, u))
  have hAf_cont : ∀ f : D 1 ℝ, Continuous
      (fun u : Fin q → I × I => A (f, u)) := by
    intro f
    exact F.continuous.comp (continuous_pi fun j =>
      (c f).continuous.comp (continuous_apply j))
  have hAf_bdd : ∀ f : D 1 ℝ, ∃ C, ∀ u : Fin q → I × I, |A (f, u)| ≤ C := by
    intro f
    refine ⟨‖F‖, fun u => ?_⟩
    have := F.norm_coe_le_norm (fun j => c f (u j))
    simpa [A, Real.norm_eq_abs] using this
  have hlim_f : ∀ f : D 1 ℝ, Tendsto
      (fun δ : ℝ => (∫ u : Fin q → I × I, L δ (f, u) ∂π) / w δ)
      (𝓝[>] 0) (𝓝 (A (f, z))) := by
    intro f
    simpa [L, w] using reflectionLaw_boxKernel_integral_tendsto
      (π := π) (z := z) (G := fun u => A (f, u)) (hAf_cont f) (hAf_bdd f)
  have hbound : ∀ (f : D 1 ℝ) (δ : ℝ), 0 < δ →
      ‖(∫ u : Fin q → I × I, L δ (f, u) ∂π) / w δ‖ ≤ ‖F‖ := by
    intro f δ hδ
    have hw : 0 < w δ := reflectionLaw_boxKernel_integral_pos hδ
    have hLf_cont : Continuous (fun u : Fin q → I × I => L δ (f, u)) :=
      (hAf_cont f).mul (reflectionLaw_boxKernel_continuous z δ)
    have hLf_meas : AEStronglyMeasurable (fun u : Fin q → I × I => L δ (f, u)) π :=
      hLf_cont.aestronglyMeasurable
    have hLf_int : Integrable (fun u : Fin q → I × I => L δ (f, u)) π := by
      refine Integrable.of_bound hLf_meas ‖F‖ (Eventually.of_forall fun u => ?_)
      have hFb : ‖A (f, u)‖ ≤ ‖F‖ := F.norm_coe_le_norm _
      have hKb : ‖reflectionLaw_boxKernel z δ u‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (reflectionLaw_boxKernel_nonneg _)]
        exact reflectionLaw_boxKernel_le_one hδ _
      rw [show L δ (f, u) = A (f, u) * reflectionLaw_boxKernel z δ u from rfl, norm_mul]
      exact (mul_le_mul hFb hKb (norm_nonneg _) (norm_nonneg _)).trans (by rw [mul_one])
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hw, div_le_iff₀ hw]
    calc |∫ u : Fin q → I × I, L δ (f, u) ∂π|
        ≤ ∫ u : Fin q → I × I, |L δ (f, u)| ∂π := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun u : Fin q → I × I => L δ (f, u))
      _ ≤ ∫ u : Fin q → I × I, ‖F‖ * reflectionLaw_boxKernel z δ u ∂π := by
          refine integral_mono ?_ ?_ fun u => ?_
          · simpa [Real.norm_eq_abs] using hLf_int.norm
          · exact (hK_int hδ).const_mul ‖F‖
          · simp only [L]
            rw [abs_mul, abs_of_nonneg (reflectionLaw_boxKernel_nonneg u)]
            have hFb : |A (f, u)| ≤ ‖F‖ := by
              have := F.norm_coe_le_norm (fun j => c f (u j))
              simpa [A, Real.norm_eq_abs] using this
            exact mul_le_mul_of_nonneg_right hFb (reflectionLaw_boxKernel_nonneg u)
      _ = ‖F‖ * w δ := by rw [integral_const_mul]
  have hmeas_fun : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun f : D 1 ℝ => (∫ u : Fin q → I × I, L δ (f, u) ∂π) / w δ) Q := by
    refine Filter.Eventually.of_forall fun δ => ?_
    have hLδ_meas : AEStronglyMeasurable (L δ) (Q.prod π) := by
      have hmul : AEStronglyMeasurable
          ((fun p : D 1 ℝ × (Fin q → I × I) => A p) *
            (fun p : D 1 ℝ × (Fin q → I × I) => reflectionLaw_boxKernel z δ p.2))
          (Q.prod π) := hA_meas.mul (hK_meas δ)
      rw [show ((fun p : D 1 ℝ × (Fin q → I × I) => A p) *
            (fun p : D 1 ℝ × (Fin q → I × I) => reflectionLaw_boxKernel z δ p.2)) =
          (fun p => A p * reflectionLaw_boxKernel z δ p.2) by funext p; rfl] at hmul
      simpa [L] using hmul
    have hInt_meas : AEStronglyMeasurable
        (fun f : D 1 ℝ => ∫ u : Fin q → I × I, L δ (f, u) ∂π) Q := by
      simpa [L] using (hLδ_meas.integral_prod_right' (μ := Q) (ν := π))
    simpa [div_eq_mul_inv] using hInt_meas.mul_const (w δ)⁻¹
  have hlim_int : Tendsto
      (fun δ : ℝ => ∫ f : D 1 ℝ,
        (∫ u : Fin q → I × I, L δ (f, u) ∂π) / w δ ∂Q)
      (𝓝[>] 0)
      (𝓝 (∫ f : D 1 ℝ, A (f, z) ∂Q)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[>] (0 : ℝ))
      (F := fun δ f => (∫ u : Fin q → I × I, L δ (f, u) ∂π) / w δ)
      (f := fun f : D 1 ℝ => A (f, z))
      (bound := fun _ : D 1 ℝ => ‖F‖)
      hmeas_fun ?_ (integrable_const ‖F‖) (Eventually.of_forall hlim_f)
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact Eventually.of_forall fun f => hbound f δ hδ
  have hlim_final := hlim_int.congr' (by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hprod_eq δ hδ).symm)
  simpa [A] using hlim_final

private lemma reflectionLaw_identDistrib_eval
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ (q : ℕ) (z : Fin q → I × I),
    IdentDistrib
      (fun f : D 1 ℝ => fun j : Fin q => loopCode 1 (vervaatD f) (z j))
      (fun f : D 1 ℝ => fun j : Fin q =>
        loopCode 1 (vervaatD f) (reflectionLaw_sigmaK (z j)))
      (Q : Measure (D 1 ℝ)) (Q : Measure (D 1 ℝ)) := by
  intro q z
  classical
  let π : Measure (Fin q → I × I) :=
    Measure.pi fun _ : Fin q => (volume : Measure (I × I))
  let c : D 1 ℝ → C(I × I, ℝ) := fun f => loopCode 1 (vervaatD f)
  have hc : AEMeasurable c Q := reflectionLaw_aemeasurable_loopCode hT hX hint hQ
  have hU := IsBridgeLaw.identDistrib_pathLoopDist_uniform_reflect hT hX hint hQ q
  have hF_eq : ∀ F : (Fin q → ℝ) →ᵇ ℝ,
      ∫ f : D 1 ℝ, F (fun j => c f (z j)) ∂Q =
      ∫ f : D 1 ℝ, F (fun j => c f (reflectionLaw_sigmaPi z j)) ∂Q := by
    intro F
    let w : ℝ → ℝ := fun δ =>
      ∫ u : Fin q → I × I, reflectionLaw_boxKernel z δ u ∂π
    let L : ℝ → D 1 ℝ × (Fin q → I × I) → ℝ := fun δ p =>
      F (fun j => loopCode 1 (vervaatD p.1) (p.2 j)) *
        reflectionLaw_boxKernel z δ p.2
    let R : ℝ → D 1 ℝ × (Fin q → I × I) → ℝ := fun δ p =>
      F (fun j => loopCode 1 (vervaatD p.1) (reflectionLaw_sigmaK (p.2 j))) *
        reflectionLaw_boxKernel z δ p.2
    have hLR : ∀ δ : ℝ,
        ∫ p, L δ p ∂((Q : Measure (D 1 ℝ)).prod π) =
        ∫ p, R δ p ∂((Q : Measure (D 1 ℝ)).prod π) := by
      intro δ
      let Ψ : (Fin q → I × I) × (Fin q → ℝ) → ℝ :=
        fun p => F p.2 * reflectionLaw_boxKernel z δ p.1
      have hΨ : Measurable Ψ := by
        have hbox : Measurable
            (fun p : (Fin q → I × I) × (Fin q → ℝ) =>
              reflectionLaw_boxKernel z δ p.1) :=
          (reflectionLaw_boxKernel_continuous z δ).measurable.comp measurable_fst
        have hF' : Measurable
            (fun p : (Fin q → I × I) × (Fin q → ℝ) => F p.2) :=
          F.continuous.measurable.comp measurable_snd
        exact hF'.mul hbox
      have hcomp := hU.comp hΨ
      have hint := hcomp.integral_eq
      simpa [Function.comp_def, Ψ, L, R, reflectionLaw_sigmaK_apply] using hint
    have hlimL : Tendsto (fun δ =>
        (∫ p, L δ p ∂((Q : Measure (D 1 ℝ)).prod π)) / w δ)
        (𝓝[>] 0) (𝓝 (∫ f : D 1 ℝ, F (fun j => c f (z j)) ∂Q)) := by
      simpa [L, w, π] using
        reflectionLaw_tendsto_boxKernel_quotient (Q := Q) (c := c) hc F z
    have hlimR0 : Tendsto (fun δ =>
        (∫ p : D 1 ℝ × (Fin q → I × I),
          F (fun j => c p.1 (p.2 j)) *
            reflectionLaw_boxKernel (reflectionLaw_sigmaPi z) δ p.2
            ∂((Q : Measure (D 1 ℝ)).prod π)) /
          (∫ u : Fin q → I × I,
            reflectionLaw_boxKernel (reflectionLaw_sigmaPi z) δ u ∂π))
        (𝓝[>] 0)
        (𝓝 (∫ f : D 1 ℝ, F (fun j => c f (reflectionLaw_sigmaPi z j)) ∂Q)) := by
      simpa [π] using
        reflectionLaw_tendsto_boxKernel_quotient (Q := Q) (c := c) hc F
          (reflectionLaw_sigmaPi z)
    have hR_eq : ∀ δ : ℝ, ∫ p, R δ p ∂((Q : Measure (D 1 ℝ)).prod π) =
        ∫ p : D 1 ℝ × (Fin q → I × I),
          F (fun j => loopCode 1 (vervaatD p.1) (p.2 j)) *
            reflectionLaw_boxKernel (reflectionLaw_sigmaPi z) δ p.2
            ∂((Q : Measure (D 1 ℝ)).prod π) := by
      intro δ
      simpa [R, c, π] using
        reflectionLaw_integral_reflect_times (Q := Q) (c := c) hc F z δ
    have hlimR : Tendsto (fun δ =>
        (∫ p, R δ p ∂((Q : Measure (D 1 ℝ)).prod π)) / w δ)
        (𝓝[>] 0)
        (𝓝 (∫ f : D 1 ℝ, F (fun j => c f (reflectionLaw_sigmaPi z j)) ∂Q)) := by
      have hw_eq : ∀ δ : ℝ,
          (∫ u : Fin q → I × I,
            reflectionLaw_boxKernel (reflectionLaw_sigmaPi z) δ u ∂π) = w δ := by
        intro δ
        simpa [w, π] using reflectionLaw_boxKernel_integral_sigma z δ
      have hlimR0' : Tendsto (fun δ =>
          (∫ p : D 1 ℝ × (Fin q → I × I),
            F (fun j => c p.1 (p.2 j)) *
              reflectionLaw_boxKernel (reflectionLaw_sigmaPi z) δ p.2
              ∂((Q : Measure (D 1 ℝ)).prod π)) / w δ)
          (𝓝[>] 0)
          (𝓝 (∫ f : D 1 ℝ, F (fun j => c f (reflectionLaw_sigmaPi z j)) ∂Q)) := by
        refine hlimR0.congr' ?_
        filter_upwards with δ
        rw [hw_eq δ]
      refine hlimR0'.congr' ?_
      filter_upwards with δ
      rw [hR_eq δ]
    have hlim_eq : (∫ f : D 1 ℝ, F (fun j => c f (z j)) ∂Q) =
        ∫ f : D 1 ℝ, F (fun j => c f (reflectionLaw_sigmaPi z j)) ∂Q := by
      have hlimL' : Tendsto (fun δ =>
          (∫ p, R δ p ∂((Q : Measure (D 1 ℝ)).prod π)) / w δ)
          (𝓝[>] 0)
          (𝓝 (∫ f : D 1 ℝ, F (fun j => c f (z j)) ∂Q)) :=
        hlimL.congr' (Filter.Eventually.of_forall fun δ => by rw [hLR δ])
      exact tendsto_nhds_unique hlimL' hlimR
    simpa [c, reflectionLaw_sigmaPi, reflectionLaw_sigmaK] using hlim_eq
  let A : D 1 ℝ → (Fin q → ℝ) := fun f j => c f (z j)
  let B : D 1 ℝ → (Fin q → ℝ) := fun f j => c f (reflectionLaw_sigmaPi z j)
  have hA : AEMeasurable A Q := by
    rw [aemeasurable_pi_iff]
    intro j
    exact (ContinuousMap.measurable_eval (z j)).comp_aemeasurable hc
  have hB : AEMeasurable B Q := by
    rw [aemeasurable_pi_iff]
    intro j
    exact (ContinuousMap.measurable_eval (reflectionLaw_sigmaPi z j)).comp_aemeasurable hc
  have hmap : (Q : Measure (D 1 ℝ)).map A = (Q : Measure (D 1 ℝ)).map B := by
    have : IsProbabilityMeasure ((Q : Measure (D 1 ℝ)).map A) :=
      (Measure.isProbabilityMeasure_map_iff hA).mpr inferInstance
    have : IsProbabilityMeasure ((Q : Measure (D 1 ℝ)).map B) :=
      (Measure.isProbabilityMeasure_map_iff hB).mpr inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure ?_
    intro F
    rw [integral_map hA F.continuous.measurable.aestronglyMeasurable,
      integral_map hB F.continuous.measurable.aestronglyMeasurable]
    exact hF_eq F
  have hres : IdentDistrib A B (Q : Measure (D 1 ℝ)) (Q : Measure (D 1 ℝ)) :=
    ⟨hA, hB, hmap⟩
  simpa [A, B, c, reflectionLaw_sigmaPi, reflectionLaw_sigmaK_apply] using hres

private lemma reflectionLaw_eq_of_finite_eval {K : Type*} [MetricSpace K] [CompactSpace K]
    [LocallyCompactSpace K] [SecondCountableTopology K]
    {μ ν : Measure C(K, ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (q : ℕ) (z : Fin q → K),
      μ.map (fun g : C(K, ℝ) => fun j : Fin q => g (z j)) =
      ν.map (fun g : C(K, ℝ) => fun j : Fin q => g (z j))) :
    μ = ν := by
  classical
  let Cyl : Set (Set C(K, ℝ)) :=
    {s | ∃ (F : Finset K) (B : K → Set ℝ),
      (∀ x ∈ F, MeasurableSet (B x)) ∧ s = {g | ∀ x ∈ F, g x ∈ B x}}
  have hCyl_pi : IsPiSystem Cyl := by
    intro s hs t ht hne
    obtain ⟨F, B, hB, rfl⟩ := hs
    obtain ⟨F', B', hB', rfl⟩ := ht
    dsimp [Cyl]
    let D : K → Set ℝ := fun x =>
      (if x ∈ F then B x else Set.univ) ∩ (if x ∈ F' then B' x else Set.univ)
    refine ⟨F ∪ F', D, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_union] at hx
      refine MeasurableSet.inter ?_ ?_
      · by_cases hxF : x ∈ F
        · simpa [D, hxF] using hB x hxF
        · simp [hxF]
      · by_cases hxF' : x ∈ F'
        · simpa [D, hxF'] using hB' x hxF'
        · simp [hxF']
    · ext g
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, D]
      constructor
      · rintro ⟨hg, hg'⟩ x hx
        rcases hx with hxF | hxF'
        · by_cases hxF' : x ∈ F'
          · simp [hxF, hxF', hg x hxF, hg' x hxF']
          · simp [hxF, hxF', hg x hxF]
        · by_cases hxF : x ∈ F
          · simp [hxF, hxF', hg x hxF, hg' x hxF']
          · simp [hxF, hxF', hg' x hxF']
      · intro hg
        constructor
        · intro x hxF
          have hx : g x ∈ D x := hg x (Or.inl hxF)
          rw [Set.mem_inter_iff] at hx
          by_cases hxF' : x ∈ F'
          · simp [hxF, hxF'] at hx
            exact hx.1
          · simp [hxF, hxF'] at hx
            exact hx
        · intro x hxF'
          have hx : g x ∈ D x := hg x (Or.inr hxF')
          rw [Set.mem_inter_iff] at hx
          by_cases hxF : x ∈ F
          · simp [hxF, hxF'] at hx
            exact hx.2
          · simp [hxF, hxF'] at hx
            exact hx
  have hgen : (inferInstance : MeasurableSpace C(K, ℝ)) =
      MeasurableSpace.generateFrom Cyl := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      refine iSup_le fun x => ?_
      rw [MeasurableSpace.comap_eq_generateFrom]
      refine MeasurableSpace.generateFrom_mono ?_
      rintro t ⟨B, hB, rfl⟩
      refine ⟨{x}, fun y => if y = x then B else Set.univ, ?_, ?_⟩
      · intro y hy
        have hyx : y = x := by simpa using hy
        simpa [hyx] using hB
      · ext g
        simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro s ⟨F, B, hB, rfl⟩
      have hset : {g : C(K, ℝ) | ∀ x ∈ F, g x ∈ B x} =
          ⋂ x ∈ (F : Set K), {g : C(K, ℝ) | g x ∈ B x} := by
        ext g
        simp
      rw [hset]
      refine MeasurableSet.biInter F.countable_toSet fun x hx => ?_
      exact (ContinuousMap.measurable_eval x) (hB x hx)
  have hμν : ∀ s ∈ Cyl, μ s = ν s := by
    rintro s ⟨F, B, hB, rfl⟩
    let e := F.equivFin
    let z : Fin F.card → K := fun j => (e.symm j : K)
    let ev : C(K, ℝ) → (Fin F.card → ℝ) := fun g j => g (z j)
    have hev : Measurable ev := by
      rw [measurable_pi_iff]
      intro j
      change Measurable (fun g : C(K, ℝ) => g (z j))
      exact ContinuousMap.measurable_eval (Y := ℝ) (z j)
    have hs_eq : {g : C(K, ℝ) | ∀ x ∈ F, g x ∈ B x} =
        ev ⁻¹' (Set.univ.pi fun j : Fin F.card => B (z j)) := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, ev]
      constructor
      · intro hg j
        exact hg (z j) (e.symm j).2
      · intro hg x hx
        have hx' : x = z (e ⟨x, hx⟩) := by
          simp [z, e]
        rw [hx']
        exact hg (e ⟨x, hx⟩)
    have hmeas_pi : MeasurableSet (Set.univ.pi fun j : Fin F.card => B (z j)) :=
      MeasurableSet.univ_pi fun j => hB (z j) (e.symm j).2
    have hmap : μ.map ev = ν.map ev := h F.card z
    have hpre : μ (ev ⁻¹' (Set.univ.pi fun j : Fin F.card => B (z j))) =
        ν (ev ⁻¹' (Set.univ.pi fun j : Fin F.card => B (z j))) := by
      have hmap' := congrArg (fun m : Measure (Fin F.card → ℝ) =>
        m (Set.univ.pi fun j : Fin F.card => B (z j))) hmap
      rw [Measure.map_apply hev hmeas_pi, Measure.map_apply hev hmeas_pi] at hmap'
      exact hmap'
    rw [hs_eq]
    exact hpre
  exact ext_of_generate_finite Cyl hgen hCyl_pi hμν (by simp)

private lemma reflectionLaw_loopCode_eq_looptreeDist_ae
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ∀ s t : I,
      loopCode 1 (vervaatD f) (s, t) = looptreeDist 1 (vervaatD f) s t := by
  have hpos : 0 < transitionDensity X P 1 0 := transitionDensity_one_pos hT hX hint 0
  have hsup := ae_runSup_pos hT hX
  have hexc := hQ.ae_isLoopExcursion hT hX hint hpos hsup
  filter_upwards [hexc] with f hf
  intro s t
  rw [reflectionLaw_loopCode_eq_pathLoopDist (by norm_num : (0 : ℝ) ≤ 1) hf.2.2.2 s t]
  refine pathLoopDist_eq_looptreeDist hf.2.2.2 ?_ 1 s t
  intro u
  simpa [hf.1] using hf.2.2.1 u

private lemma reflectionLaw_measurable_ballVolume (u : I) :
    Measurable (fun c : C(I × I, ℝ) =>
      fun r : ℝ≥0 => volume {t : I | t ≤ u ∧ c (u, t) ≤ (r : ℝ)}) := by
  rw [measurable_pi_iff]
  intro r
  let S : Set (C(I × I, ℝ) × I) :=
    {p | p.2 ≤ u ∧ p.1 (u, p.2) ≤ (r : ℝ)}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {p : C(I × I, ℝ) × I | p.2 ≤ u} := by
      have hle : {p : C(I × I, ℝ) × I | p.2 ≤ u} =
          {p : C(I × I, ℝ) × I | (p.2 : ℝ) ≤ (u : ℝ)} := by
        ext p
        exact Subtype.coe_le_coe
      rw [hle]
      exact measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_const
    have hcont : Continuous (fun p : C(I × I, ℝ) × I => p.1 (u, p.2)) := by
      have hpair : Continuous (fun p : C(I × I, ℝ) × I => (p.1, (u, p.2))) :=
        continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
      exact continuous_eval.comp hpair
    have h2 : MeasurableSet {p : C(I × I, ℝ) × I | p.1 (u, p.2) ≤ (r : ℝ)} :=
      measurableSet_le hcont.measurable measurable_const
    exact h1.inter h2
  have hmeas : Measurable (fun c : C(I × I, ℝ) => volume (Prod.mk c ⁻¹' S)) :=
    measurable_measure_prodMk_left hS
  simpa [S] using hmeas

private lemma reflectionLaw_ballVolume_comp_sigma (c : C(I × I, ℝ)) (u : I) (r : ℝ≥0) :
    volume {t : I | t ≤ u ∧ c (unitInterval.symm u, unitInterval.symm t) ≤ (r : ℝ)} =
    volume {t : I | unitInterval.symm u ≤ t ∧
      c (unitInterval.symm u, t) ≤ (r : ℝ)} := by
  let A : Set I := {s : I | unitInterval.symm u ≤ s ∧
    c (unitInterval.symm u, s) ≤ (r : ℝ)}
  have hA : MeasurableSet A := by
    have h1 : IsClosed {s : I | unitInterval.symm u ≤ s} := by
      have hset : {s : I | unitInterval.symm u ≤ s} =
          {s : I | (unitInterval.symm u : ℝ) ≤ (s : ℝ)} := by
        ext s
        exact Subtype.coe_le_coe
      rw [hset]
      exact isClosed_le continuous_const continuous_subtype_val
    have h2 : IsClosed {s : I | c (unitInterval.symm u, s) ≤ (r : ℝ)} := by
      have hcont : Continuous (fun s : I => c (unitInterval.symm u, s)) :=
        c.continuous.comp (continuous_const.prodMk continuous_id)
      exact isClosed_le hcont continuous_const
    exact (h1.measurableSet).inter (h2.measurableSet)
  have hpre : {t : I | t ≤ u ∧ c (unitInterval.symm u, unitInterval.symm t) ≤ (r : ℝ)} =
      unitInterval.symm ⁻¹' A := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, A]
    rw [unitInterval.symm_le_symm]
  calc
    volume {t : I | t ≤ u ∧ c (unitInterval.symm u, unitInterval.symm t) ≤ (r : ℝ)}
        = volume (unitInterval.symm ⁻¹' A) := by rw [hpre]
    _ = (volume.map unitInterval.symm) A :=
          (Measure.map_apply unitInterval.measurable_symm hA).symm
    _ = volume A := by rw [unitInterval.measurePreserving_symm.map_eq]

/-- The law of the looptree distance of the excursion is invariant under reflection of the times. -/
theorem IsBridgeLaw.identDistrib_loopCode_symm
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    IdentDistrib
      (fun f => loopCode 1 (vervaatD f))
      (fun f => (loopCode 1 (vervaatD f)).comp
        ⟨fun p => (unitInterval.symm p.1, unitInterval.symm p.2),
          (unitInterval.symmHomeomorph.prodCongr unitInterval.symmHomeomorph).continuous⟩)
      (Q : Measure (D 1 ℝ)) (Q : Measure (D 1 ℝ)) := by
  classical
  let c : D 1 ℝ → C(I × I, ℝ) := fun f => loopCode 1 (vervaatD f)
  let σC : C(I × I, I × I) :=
    ⟨fun p => (unitInterval.symm p.1, unitInterval.symm p.2),
      (unitInterval.symmHomeomorph.prodCongr unitInterval.symmHomeomorph).continuous⟩
  let c_ref : D 1 ℝ → C(I × I, ℝ) := fun f => (c f).comp σC
  have hc : AEMeasurable c Q := reflectionLaw_aemeasurable_loopCode hT hX hint hQ
  have hσC_apply : ∀ p : I × I, σC p = reflectionLaw_sigmaK p := fun p => rfl
  have hcomp_meas : Measurable (fun g : C(I × I, ℝ) => g.comp σC) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro x
    simpa [ContinuousMap.comp_apply] using (ContinuousMap.measurable_eval (σC x))
  have hcref : AEMeasurable c_ref Q := hcomp_meas.comp_aemeasurable hc
  have hmap : (Q : Measure (D 1 ℝ)).map c = (Q : Measure (D 1 ℝ)).map c_ref := by
    have : IsProbabilityMeasure ((Q : Measure (D 1 ℝ)).map c) :=
      (Measure.isProbabilityMeasure_map_iff hc).mpr inferInstance
    have : IsProbabilityMeasure ((Q : Measure (D 1 ℝ)).map c_ref) :=
      (Measure.isProbabilityMeasure_map_iff hcref).mpr inferInstance
    refine reflectionLaw_eq_of_finite_eval (μ := (Q : Measure (D 1 ℝ)).map c)
      (ν := (Q : Measure (D 1 ℝ)).map c_ref) ?_
    intro q z
    let ev : C(I × I, ℝ) → (Fin q → ℝ) := fun g j => g (z j)
    have hev : Measurable ev := by
      rw [measurable_pi_iff]
      intro j
      change Measurable (fun g : C(I × I, ℝ) => g (z j))
      exact ContinuousMap.measurable_eval (Y := ℝ) (z j)
    have h1 : ((Q : Measure (D 1 ℝ)).map c).map ev =
        (Q : Measure (D 1 ℝ)).map (ev ∘ c) := by
      exact AEMeasurable.map_map_of_aemeasurable hev.aemeasurable hc
    have h2 : ((Q : Measure (D 1 ℝ)).map c_ref).map ev =
        (Q : Measure (D 1 ℝ)).map (ev ∘ c_ref) := by
      exact AEMeasurable.map_map_of_aemeasurable hev.aemeasurable hcref
    have hident := reflectionLaw_identDistrib_eval hT hX hint hQ q z
    have hm : (Q : Measure (D 1 ℝ)).map (ev ∘ c) =
        (Q : Measure (D 1 ℝ)).map (ev ∘ c_ref) := by
      simpa [ev, c, c_ref, ContinuousMap.comp_apply, Function.comp_def,
        hσC_apply, reflectionLaw_sigmaK_apply] using hident.map_eq
    rw [h1, h2, hm]
  exact ⟨hc, hcref, hmap⟩

/-- The volumes of the balls on the left of `u` have the same law as those on the right of `1 - u`. -/
theorem IsBridgeLaw.identDistrib_ballVolumes_symm
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (u : I) :
    IdentDistrib
      (fun (f : D 1 ℝ) (r : ℝ≥0) =>
        volume {t : I | t ≤ u ∧ looptreeDist 1 (vervaatD f) u t ≤ (r : ℝ)})
      (fun (f : D 1 ℝ) (r : ℝ≥0) =>
        volume {t : I | unitInterval.symm u ≤ t ∧
          looptreeDist 1 (vervaatD f) (unitInterval.symm u) t ≤ (r : ℝ)})
      (Q : Measure (D 1 ℝ)) (Q : Measure (D 1 ℝ)) := by
  classical
  let c : D 1 ℝ → C(I × I, ℝ) := fun f => loopCode 1 (vervaatD f)
  let σC : C(I × I, I × I) :=
    ⟨fun p => (unitInterval.symm p.1, unitInterval.symm p.2),
      (unitInterval.symmHomeomorph.prodCongr unitInterval.symmHomeomorph).continuous⟩
  let c_ref : D 1 ℝ → C(I × I, ℝ) := fun f => (c f).comp σC
  have hσC_apply : ∀ p : I × I, σC p = reflectionLaw_sigmaK p := fun p => rfl
  let Φ : C(I × I, ℝ) → (ℝ≥0 → ℝ≥0∞) := fun c₀ r =>
    volume {t : I | t ≤ u ∧ c₀ (u, t) ≤ (r : ℝ)}
  have hΦ : Measurable Φ := reflectionLaw_measurable_ballVolume u
  have h1 := IsBridgeLaw.identDistrib_loopCode_symm hT hX hint hQ
  have hcomp : IdentDistrib (fun f => Φ (c f)) (fun f => Φ (c_ref f))
      (Q : Measure (D 1 ℝ)) (Q : Measure (D 1 ℝ)) := by
    have h := h1.comp hΦ
    simpa [c, c_ref, σC, Function.comp_def] using h
  let left : D 1 ℝ → (ℝ≥0 → ℝ≥0∞) := fun f r =>
    volume {t : I | t ≤ u ∧ looptreeDist 1 (vervaatD f) u t ≤ (r : ℝ)}
  let right : D 1 ℝ → (ℝ≥0 → ℝ≥0∞) := fun f r =>
    volume {t : I | unitInterval.symm u ≤ t ∧
      looptreeDist 1 (vervaatD f) (unitInterval.symm u) t ≤ (r : ℝ)}
  have hloop_ae := reflectionLaw_loopCode_eq_looptreeDist_ae hT hX hint hQ
  have hleft_ae : (fun f => Φ (c f)) =ᵐ[(Q : Measure (D 1 ℝ))] left := by
    filter_upwards [hloop_ae] with f hf
    funext r
    dsimp [Φ, c, left]
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq]
    rw [hf u t]
  have hright_ae : (fun f => Φ (c_ref f)) =ᵐ[(Q : Measure (D 1 ℝ))] right := by
    filter_upwards [hloop_ae] with f hf
    funext r
    simp only [Φ, c_ref, c, ContinuousMap.comp_apply, right, hσC_apply,
      reflectionLaw_sigmaK_apply]
    rw [reflectionLaw_ballVolume_comp_sigma (loopCode 1 (vervaatD f)) u r]
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq]
    rw [hf (unitInterval.symm u) t]
  have hA : AEMeasurable left Q := hcomp.aemeasurable_fst.congr hleft_ae
  have hB : AEMeasurable right Q := hcomp.aemeasurable_snd.congr hright_ae
  have hmap : (Q : Measure (D 1 ℝ)).map left = (Q : Measure (D 1 ℝ)).map right := by
    have hml : (Q : Measure (D 1 ℝ)).map left =
        (Q : Measure (D 1 ℝ)).map (fun f => Φ (c f)) :=
      (Measure.map_congr hleft_ae).symm
    have hmr : (Q : Measure (D 1 ℝ)).map right =
        (Q : Measure (D 1 ℝ)).map (fun f => Φ (c_ref f)) :=
      (Measure.map_congr hright_ae).symm
    rw [hml, hmr]
    exact hcomp.map_eq
  exact ⟨hA, hB, hmap⟩

end LevyMaps
