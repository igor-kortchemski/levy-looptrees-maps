module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Bases
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Convergence in law through functions that preserve convergent sequences
-/

@[expose] public section

namespace LevyMaps.Palomar

open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

/-- `Φ` is bounded and preserves the convergence `Conv` of sequences. -/
def IsTest {S : Type*} (Conv : (ℕ → S) → S → Prop) (Φ : S → ℝ) : Prop :=
  (∃ C, ∀ x, |Φ x| ≤ C) ∧ ∀ x y, Conv x y → Tendsto (fun k => Φ (x k)) atTop (𝓝 (Φ y))

variable {S E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {Conv : (ℕ → S) → S → Prop}
  {G : Set S} {π : S → E} {ι : E → S} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {Y : ∀ k, Ω k → S} {Ω' : Type*}
  [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y' : Ω' → S}

omit [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma isTest_comp_pi
    (h1 : ∀ x y, Conv x y → Tendsto (fun k => π (x k)) atTop (𝓝 (π y)))
    (φ : E →ᵇ ℝ) : IsTest Conv (fun s => φ (π s)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨‖φ‖, fun s => ?_⟩
    simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm (π s)
  · intro x y hxy
    exact (φ.continuous.tendsto (π y)).comp (h1 x y hxy)

private lemma aemeasurable_comp_pi
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → S}
    (h1 : ∀ x y, Conv x y → Tendsto (fun k => π (x k)) atTop (𝓝 (π y)))
    (hmeas : ∀ Φ, IsTest Conv Φ → AEMeasurable (fun ω => Φ (X ω)) μ) :
    AEMeasurable (fun ω => π (X ω)) μ := by
  classical
  let palomarConvergencePseudoMetric : PseudoMetricSpace E :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  obtain ⟨D, -, hDd⟩ := TopologicalSpace.exists_countable_dense (α := E)
  let B : Set (Set E) :=
    {s | ∃ x ∈ D, ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧ s = Metric.ball x (q : ℝ)}
  have hB : TopologicalSpace.IsTopologicalBasis B := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro u hu
      dsimp only [B] at hu
      rcases hu with ⟨x, -, q, -, -, rfl⟩
      exact Metric.isOpen_ball
    · intro a u hua huopen
      obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp huopen a hua
      set δ : ℝ := min (ε / 2) (1 / 2)
      have hδpos : 0 < δ := lt_min (half_pos hεpos) (by norm_num)
      obtain ⟨x, hxD, hxa⟩ := Metric.mem_closure_iff.mp (hDd a) δ hδpos
      have hxa_half : dist a x < 1 / 2 := hxa.trans_le (min_le_right _ _)
      have hxa_eps : dist a x < ε / 2 := hxa.trans_le (min_le_left _ _)
      have hbpos : dist a x < min 1 (ε - dist a x) := by
        rw [lt_min_iff]
        exact ⟨by linarith, by linarith⟩
      obtain ⟨q, hqx, hqb⟩ := exists_rat_btwn hbpos
      have hq0 : 0 < (q : ℝ) := lt_of_le_of_lt dist_nonneg hqx
      have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le hqb (min_le_left _ _)
      have hqeps : (q : ℝ) + dist a x < ε := by
        have : (q : ℝ) < ε - dist a x := lt_of_lt_of_le hqb (min_le_right _ _)
        linarith
      refine ⟨Metric.ball x (q : ℝ), ⟨x, hxD, q, hq0, hq1, rfl⟩, ?_, ?_⟩
      · exact Metric.mem_ball.mpr hqx
      · intro y hy
        apply hεsub
        rw [Metric.mem_ball]
        calc dist y a ≤ dist y x + dist x a := dist_triangle y x a
          _ = dist y x + dist a x := by rw [dist_comm x a]
          _ < (q : ℝ) + dist a x := add_lt_add_left (Metric.mem_ball.mp hy) _
          _ < ε := hqeps
  have hpreB : ∀ t ∈ B, NullMeasurableSet ((fun ω => π (X ω)) ⁻¹' t) μ := by
    intro t ht
    dsimp only [B] at ht
    rcases ht with ⟨x, hxD, q, hq0, hq1, rfl⟩
    let Φx : S → ℝ := fun s => min (dist (π s) x) 1
    have hΦx : IsTest Conv Φx := by
      refine ⟨?_, ?_⟩
      · refine ⟨1, fun s => ?_⟩
        exact abs_le.mpr ⟨le_min (by linarith [(dist_nonneg : 0 ≤ dist (π s) x)]) (by norm_num),
          min_le_right _ _⟩
      · intro x' y' hxy
        have hcont : Continuous (fun e : E => min (dist e x) 1) :=
          (continuous_id.dist continuous_const).min continuous_const
        exact (hcont.tendsto (π y')).comp (h1 x' y' hxy)
    have hpre : NullMeasurableSet ((fun ω => Φx (X ω)) ⁻¹' Set.Iio (q : ℝ)) μ :=
      (hmeas Φx hΦx).nullMeasurableSet_preimage measurableSet_Iio
    have hset : ((fun ω => Φx (X ω)) ⁻¹' Set.Iio (q : ℝ)) =
        (fun ω => π (X ω)) ⁻¹' Metric.ball x (q : ℝ) := by
      ext ω
      change min (dist (π (X ω)) x) 1 < (q : ℝ) ↔ dist (π (X ω)) x < (q : ℝ)
      constructor
      · intro h
        by_contra hge
        have : (q : ℝ) ≤ min (dist (π (X ω)) x) 1 := le_min (not_lt.mp hge) (le_of_lt hq1)
        linarith
      · intro h
        exact lt_of_le_of_lt (min_le_left _ _) h
    rw [← hset]
    exact hpre
  have hNM : NullMeasurable (fun ω => π (X ω)) μ := by
    intro s hs
    have hgen : (inferInstance : MeasurableSpace E) = MeasurableSpace.generateFrom B := by
      rw [BorelSpace.measurable_eq (α := E)]
      exact hB.borel_eq_generateFrom
    have hs' : @MeasurableSet E (MeasurableSpace.generateFrom B) s := by
      rw [← hgen]
      exact hs
    exact @measurable_generateFrom Ω E NullMeasurableSpace.instMeasurableSpace B
      (fun ω => π (X ω)) hpreB s hs'
  exact hNM.aemeasurable

omit [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma isTest_apply_eq_iota_pi
    (hι : ∀ e, ι e ∈ G ∧ π (ι e) = e)
    (h2 : ∀ x y, (∀ k, x k ∈ G) → y ∈ G → Tendsto (fun k => π (x k)) atTop (𝓝 (π y)) → Conv x y)
    {Φ : S → ℝ} (hΦ : IsTest Conv Φ) {s : S} (hs : s ∈ G) :
    Φ s = Φ (ι (π s)) := by
  have hconv : Conv (fun _ : ℕ => s) (ι (π s)) := by
    apply h2
    · intro k
      exact hs
    · exact (hι (π s)).1
    · have hpt : π (ι (π s)) = π s := (hι (π s)).2
      simpa [hpt] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => π s) atTop (𝓝 (π s)))
  have hlim := hΦ.2 (fun _ : ℕ => s) (ι (π s)) hconv
  have hconst : Tendsto (fun _ : ℕ => Φ s) atTop (𝓝 (Φ s)) := tendsto_const_nhds
  exact tendsto_nhds_unique hconst hlim

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private noncomputable def testToBCF
    (hι : ∀ e, ι e ∈ G ∧ π (ι e) = e)
    (h2 : ∀ x y, (∀ k, x k ∈ G) → y ∈ G → Tendsto (fun k => π (x k)) atTop (𝓝 (π y)) → Conv x y)
    (Φ : S → ℝ) (hΦ : IsTest Conv Φ) : E →ᵇ ℝ :=
  { toFun := fun e => Φ (ι e)
    continuous_toFun := by
      rw [continuous_iff_seqContinuous]
      intro x y hx
      have hconv : Conv (fun k => ι (x k)) (ι y) := by
        apply h2
        · intro k
          exact (hι (x k)).1
        · exact (hι y).1
        · have hfun : (fun k => π (ι (x k))) = x := funext fun k => (hι (x k)).2
          have hpt : π (ι y) = y := (hι y).2
          rwa [hfun, hpt]
      exact hΦ.2 _ _ hconv
    map_bounded' := by
      rcases hΦ.1 with ⟨C, hC⟩
      refine ⟨2 * C, fun e₁ e₂ => ?_⟩
      rw [Real.dist_eq]
      calc |Φ (ι e₁) - Φ (ι e₂)| ≤ |Φ (ι e₁)| + |Φ (ι e₂)| := abs_sub _ _
        _ ≤ C + C := add_le_add (hC _) (hC _)
        _ = 2 * C := by ring }

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma testToBCF_apply
    (hι : ∀ e, ι e ∈ G ∧ π (ι e) = e)
    (h2 : ∀ x y, (∀ k, x k ∈ G) → y ∈ G → Tendsto (fun k => π (x k)) atTop (𝓝 (π y)) → Conv x y)
    (Φ : S → ℝ) (hΦ : IsTest Conv Φ) (e : E) :
    testToBCF hι h2 Φ hΦ e = Φ (ι e) := rfl

/-- If the convergence `Conv` on `S` comes from the topology of `E`, through a map `π` with a section `ι`,
for points in a set `G` that contains almost surely the random elements, then convergence in law of random
elements of `S`, tested on functions which preserve `Conv`, is convergence in distribution in `E`. -/
theorem convergesInLaw_iff (hι : ∀ e, ι e ∈ G ∧ π (ι e) = e)
    (h1 : ∀ x y, Conv x y → Tendsto (fun k => π (x k)) atTop (𝓝 (π y)))
    (h2 : ∀ x y, (∀ k, x k ∈ G) → y ∈ G → Tendsto (fun k => π (x k)) atTop (𝓝 (π y)) → Conv x y)
    (hY : ∀ k, ∀ᵐ ω ∂P k, Y k ω ∈ G) (hY' : ∀ᵐ ω ∂P', Y' ω ∈ G) :
    ((∀ Φ, IsTest Conv Φ → ∀ k, AEMeasurable (fun ω => Φ (Y k ω)) (P k)) ∧
      (∀ Φ, IsTest Conv Φ → AEMeasurable (fun ω => Φ (Y' ω)) P') ∧
      ∀ Φ, IsTest Conv Φ →
        Tendsto (fun k => ∫ ω, Φ (Y k ω) ∂P k) atTop (𝓝 (∫ ω, Φ (Y' ω) ∂P'))) ↔
      TendstoInDistribution (fun k ω => π (Y k ω)) atTop (fun ω => π (Y' ω)) P P' := by
  constructor
  · intro h
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ ?_ ?_).mpr ?_
    · intro k
      exact aemeasurable_comp_pi h1 (fun Φ hΦ => h.1 Φ hΦ k)
    · exact aemeasurable_comp_pi h1 (fun Φ hΦ => h.2.1 Φ hΦ)
    · intro f
      exact h.2.2 _ (isTest_comp_pi h1 f)
  · intro hconv
    refine ⟨?_, ?_, ?_⟩
    · intro Φ hΦ k
      let φ : E →ᵇ ℝ := testToBCF hι h2 Φ hΦ
      have hmeas : AEMeasurable (fun ω => φ (π (Y k ω))) (P k) :=
        φ.continuous.measurable.comp_aemeasurable (hconv.forall_aemeasurable k)
      refine hmeas.congr ?_
      filter_upwards [hY k] with ω hω
      exact (testToBCF_apply hι h2 Φ hΦ (π (Y k ω))).trans
        (isTest_apply_eq_iota_pi hι h2 hΦ hω).symm
    · intro Φ hΦ
      let φ : E →ᵇ ℝ := testToBCF hι h2 Φ hΦ
      have hmeas : AEMeasurable (fun ω => φ (π (Y' ω))) P' :=
        φ.continuous.measurable.comp_aemeasurable hconv.aemeasurable_limit
      refine hmeas.congr ?_
      filter_upwards [hY'] with ω hω
      exact (testToBCF_apply hι h2 Φ hΦ (π (Y' ω))).trans
        (isTest_apply_eq_iota_pi hι h2 hΦ hω).symm
    · intro Φ hΦ
      let φ : E →ᵇ ℝ := testToBCF hι h2 Φ hΦ
      have hint := ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
        hconv.forall_aemeasurable hconv.aemeasurable_limit).mp hconv) φ
      have hY_eq : (fun k => ∫ ω, Φ (Y k ω) ∂P k) =
          fun k => ∫ ω, φ (π (Y k ω)) ∂P k := by
        funext k
        apply integral_congr_ae
        filter_upwards [hY k] with ω hω
        exact (isTest_apply_eq_iota_pi hι h2 hΦ hω).trans
          (testToBCF_apply hι h2 Φ hΦ (π (Y k ω))).symm
      have hY'_eq : (∫ ω, Φ (Y' ω) ∂P') = ∫ ω, φ (π (Y' ω)) ∂P' := by
        apply integral_congr_ae
        filter_upwards [hY'] with ω hω
        exact (isTest_apply_eq_iota_pi hι h2 hΦ hω).trans
          (testToBCF_apply hι h2 Φ hΦ (π (Y' ω))).symm
      rwa [hY_eq, hY'_eq]

end LevyMaps.Palomar
