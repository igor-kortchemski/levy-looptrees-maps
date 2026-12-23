module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Joint convergence in law of a random variable and a random continuous function
-/

@[expose] public section

namespace LevyMaps

open Filter Topology MeasureTheory

variable {K : Type*} [MetricSpace K] [CompactSpace K]
  {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']

private lemma exists_interpolation {Z : Set K} (hZ : Dense Z) {δ : ℝ} (hδ : 0 < δ) :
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


private lemma isOpen_setOf_exists_dist_le_lt_abs_sub {δ ε : ℝ} :
    IsOpen {f : C(K, ℝ) | ∃ x y : K, dist x y ≤ δ ∧ ε < |f x - f y|} := by
  rw [Metric.isOpen_iff]
  intro f hf
  obtain ⟨x, y, hxy, hεf⟩ := hf
  have hεdist : ε < dist (f x) (f y) := by simpa [Real.dist_eq] using hεf
  let r : ℝ := (dist (f x) (f y) - ε) / 3
  have hr : 0 < r := by dsimp [r]; linarith
  refine ⟨r, hr, fun g hg => ?_⟩
  rw [Metric.mem_ball] at hg
  have hgf : dist f g < r := by simpa [dist_comm] using hg
  have hgx : dist (f x) (g x) < r :=
    (ContinuousMap.dist_apply_le_dist (f := f) (g := g) x).trans_lt hgf
  have hgy' : dist (f y) (g y) < r :=
    (ContinuousMap.dist_apply_le_dist (f := f) (g := g) y).trans_lt hgf
  have hgy : dist (g y) (f y) < r := by simpa [dist_comm] using hgy'
  have htri : dist (f x) (f y) ≤
      dist (f x) (g x) + dist (g x) (g y) + dist (g y) (f y) := by
    calc
      dist (f x) (f y) ≤ dist (f x) (g x) + dist (g x) (f y) := dist_triangle _ _ _
      _ ≤ dist (f x) (g x) + (dist (g x) (g y) + dist (g y) (f y)) := by
        gcongr
        exact dist_triangle _ _ _
      _ = _ := by ring
  refine ⟨x, y, hxy, ?_⟩
  rw [← Real.dist_eq]
  dsimp [r] at hgx hgy
  linarith

private lemma continuous_finset_sum_smul_continuousMap
    {q : ℕ} (φ : Fin q → C(K, ℝ))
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

private lemma norm_interpolation_approx
    {q : ℕ} {z : Fin q → K} {φ : Fin q → C(K, ℝ)} {δ ε : ℝ}
    (hε : 0 ≤ ε)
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

/-- If the values of random continuous functions `c n` at finitely many points of a dense set converge in
law jointly with `X n`, and if the functions `c n` are asymptotically equicontinuous in probability, then the
pairs `(X n, c n)` converge in law for the uniform topology. -/
theorem tendstoInDistribution_prodMk_continuousMap {Z : Set K} (hZ : Dense Z) {X : ∀ n, Ω n → E}
    {c : ∀ n, Ω n → C(K, ℝ)} {X' : Ω' → E} {c' : Ω' → C(K, ℝ)}
    (hX : ∀ n, AEMeasurable (X n) (μ n)) (hc : ∀ n, AEMeasurable (c n) (μ n))
    (hX' : AEMeasurable X' μ') (hc' : AEMeasurable c' μ')
    (hfin : ∀ (m : ℕ) (z : Fin m → K), (∀ j, z j ∈ Z) →
      TendstoInDistribution (fun n ω => (X n ω, fun j => c n ω (z j))) atTop
        (fun ω => (X' ω, fun j => c' ω (z j))) μ μ')
    (hmod : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      μ n {ω | ∃ x y, dist x y ≤ δ ∧ ε < |c n ω x - c n ω y|} ≤ ENNReal.ofReal η) :
    TendstoInDistribution (fun n ω => (X n ω, c n ω)) atTop (fun ω => (X' ω, c' ω)) μ μ' := by
  classical
  have _ : SecondCountableTopology E := inferInstance
  let _ : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  refine ⟨fun n => (hX n).prodMk (hc n), hX'.prodMk hc', ?_⟩
  apply (tendsto_iff_forall_lipschitz_integral_tendsto).mpr
  intro F hF_bounded hF_lip
  obtain ⟨M0, hM0⟩ := hF_bounded
  obtain ⟨L, hL⟩ := hF_lip
  let B : ℝ := max M0 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hB_bound : ∀ x y, dist (F x) (F y) ≤ B :=
    fun x y => (hM0 x y).trans (le_max_left _ _)
  let P : ∀ n, Ω n → E × C(K, ℝ) := fun n ω => (X n ω, c n ω)
  let P' : Ω' → E × C(K, ℝ) := fun ω => (X' ω, c' ω)
  have hP_meas : ∀ n, AEMeasurable (P n) (μ n) := fun n => (hX n).prodMk (hc n)
  have hP'_meas : AEMeasurable P' μ' := hX'.prodMk hc'
  let Φ : BoundedContinuousFunction (E × C(K, ℝ)) ℝ :=
    { toFun := F
      continuous_toFun := hL.continuous
      map_bounded' := ⟨M0, hM0⟩ }
  have hIntP : ∀ n, Integrable (fun ω => F (P n ω)) (μ n) := fun n =>
    (Φ.integrable ((μ n).map (P n))).comp_aemeasurable (hP_meas n)
  have hIntP' : Integrable (fun ω => F (P' ω)) μ' :=
    (Φ.integrable (μ'.map P')).comp_aemeasurable hP'_meas
  let δk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδk_pos : ∀ k, 0 < δk k := fun k => by dsimp [δk]; positivity
  have hδk_tendsto : Tendsto δk atTop (𝓝 0) := by
    dsimp [δk]
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose q z φ hq using fun k : ℕ => exists_interpolation hZ (hδk_pos k)
  have hzZ : ∀ k j, z k j ∈ Z := fun k j => (hq k).1 j
  have hφ_nonneg : ∀ k j x, 0 ≤ φ k j x := fun k j x => (hq k).2.2.1 j x
  have hφ_sum : ∀ k x, ∑ j, φ k j x = 1 := fun k x => (hq k).2.2.2.1 x
  have hφ_zero : ∀ k j x, δk k ≤ dist x (z k j) → φ k j x = 0 :=
    fun k j x => (hq k).2.2.2.2 j x
  let T : ∀ k, (Fin (q k) → ℝ) → C(K, ℝ) := fun k v => ∑ j, v j • φ k j
  have hT_cont : ∀ k, Continuous (T k) := fun k =>
    continuous_finset_sum_smul_continuousMap (φ k) (hφ_nonneg k) (hφ_sum k)
  let Q : (k : ℕ) → (n : ℕ) → Ω n → E × C(K, ℝ) := fun k n ω =>
    (X n ω, T k (fun j => c n ω (z k j)))
  let Q' : ℕ → Ω' → E × C(K, ℝ) := fun k ω =>
    (X' ω, T k (fun j => c' ω (z k j)))
  have hQ'_meas : ∀ k, AEMeasurable (Q' k) μ' := by
    intro k
    refine hX'.prodMk ?_
    refine (hT_cont k).measurable.comp_aemeasurable ?_
    exact aemeasurable_pi_iff.mpr fun j =>
      (ContinuousMap.measurable_eval (z k j)).comp_aemeasurable hc'
  have hQ_meas : ∀ k n, AEMeasurable (Q k n) (μ n) := by
    intro k n
    refine (hX n).prodMk ?_
    refine (hT_cont k).measurable.comp_aemeasurable ?_
    exact aemeasurable_pi_iff.mpr fun j =>
      (ContinuousMap.measurable_eval (z k j)).comp_aemeasurable (hc n)
  have hIntQ : ∀ k n, Integrable (fun ω => F (Q k n ω)) (μ n) := fun k n =>
    (Φ.integrable ((μ n).map (Q k n))).comp_aemeasurable (hQ_meas k n)
  have hIntQ' : ∀ k, Integrable (fun ω => F (Q' k ω)) μ' := fun k =>
    (Φ.integrable (μ'.map (Q' k))).comp_aemeasurable (hQ'_meas k)
  have hΩ' : Nonempty Ω' := nonempty_of_isProbabilityMeasure μ'
  let ω0' : Ω' := Classical.choice hΩ'
  let z0 : E × C(K, ℝ) := P' ω0'
  let Cabs : ℝ := |F z0| + B
  have hF_abs_bound : ∀ z : E × C(K, ℝ), ‖F z‖ ≤ Cabs := by
    intro z
    have hdist : |F z - F z0| ≤ B := by
      simpa [Real.dist_eq] using hB_bound z z0
    calc
      ‖F z‖ = |F z| := Real.norm_eq_abs _
      _ = |(F z - F z0) + F z0| := by congr 1; ring
      _ ≤ |F z - F z0| + |F z0| := abs_add_le _ _
      _ ≤ B + |F z0| := by linarith
      _ = Cabs := by dsimp [Cabs]; ring
  have hQ'_tendsto (ω : Ω') : Tendsto (fun k => Q' k ω) atTop (𝓝 (P' ω)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ε' : ℝ := ε / 2
    have hε' : 0 < ε' := by dsimp [ε']; positivity
    have huc : UniformContinuous (c' ω) :=
      CompactSpace.uniformContinuous_of_continuous (c' ω).continuous
    rw [Metric.uniformContinuous_iff_le] at huc
    obtain ⟨δu, hδu, hmodu⟩ := huc ε' hε'
    filter_upwards [hδk_tendsto.eventually (Iio_mem_nhds hδu)] with k hk
    have hmod_c : ∀ x y : K, dist x y ≤ δk k → |c' ω x - c' ω y| ≤ ε' := by
      intro x y hxy
      have hd := hmodu (hxy.trans_lt hk).le
      simpa [Real.dist_eq] using hd
    have hnorm : ‖T k (fun j => c' ω (z k j)) - c' ω‖ ≤ ε' :=
      norm_interpolation_approx (q := q k) (z := z k) (φ := φ k) (δ := δk k) (ε := ε')
        hε'.le (hφ_nonneg k) (hφ_sum k) (hφ_zero k) hmod_c
    dsimp [Q', P']
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    have hsecond : dist (T k (fun j => c' ω (z k j))) (c' ω) ≤ ε' := by
      simpa [T, dist_eq_norm] using hnorm
    dsimp [ε'] at hsecond ⊢
    linarith
  have hF_tendsto (ω : Ω') :
      Tendsto (fun k => F (Q' k ω)) atTop (𝓝 (F (P' ω))) :=
    (hL.continuous.tendsto (P' ω)).comp (hQ'_tendsto ω)
  have hQ'_aestrong : ∀ k, AEStronglyMeasurable (fun ω => F (Q' k ω)) μ' := fun k =>
    (hL.continuous.measurable.comp_aemeasurable (hQ'_meas k)).aestronglyMeasurable
  have hQ'lim : Tendsto (fun k => ∫ ω, F (Q' k ω) ∂μ') atTop
      (𝓝 (∫ ω, F (P' ω) ∂μ')) :=
    tendsto_integral_of_dominated_convergence (fun _ : Ω' => Cabs)
      hQ'_aestrong (integrable_const Cabs)
      (fun k => Eventually.of_forall fun ω => hF_abs_bound (Q' k ω))
      (Eventually.of_forall fun ω => hF_tendsto ω)
  have hgoal : Tendsto (fun n => ∫ ω, F (P n ω) ∂μ n) atTop
      (𝓝 (∫ ω, F (P' ω) ∂μ')) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let ε1 : ℝ := ε / (8 * ((L : ℝ) + 1))
    let η : ℝ := ε / (8 * (B + 1))
    have hε1 : 0 < ε1 := by dsimp [ε1]; positivity
    have hη : 0 < η := by dsimp [η]; positivity
    have hsmall : (L : ℝ) * ε1 + B * η < ε / 2 := by
      have hLpart : (L : ℝ) * ε1 ≤ ε / 8 := by
        dsimp [ε1]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * ((L : ℝ) + 1))]
        nlinarith [hε.le]
      have hBpart : B * η ≤ ε / 8 := by
        dsimp [η]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (B + 1))]
        nlinarith [hε.le, hB_nonneg]
      linarith
    obtain ⟨δmod, hδmod_pos, hmod_ev⟩ := hmod ε1 hε1 η hη
    have hδ_event : ∀ᶠ k in atTop, δk k < δmod :=
      hδk_tendsto.eventually (Iio_mem_nhds hδmod_pos)
    have hlim_event : ∀ᶠ k in atTop,
        dist (∫ ω, F (Q' k ω) ∂μ') (∫ ω, F (P' ω) ∂μ') < ε / 4 :=
      hQ'lim.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 4))
    have hk_event : ∀ᶠ k in atTop,
        δk k < δmod ∧ dist (∫ ω, F (Q' k ω) ∂μ') (∫ ω, F (P' ω) ∂μ') < ε / 4 :=
      hδ_event.and hlim_event
    obtain ⟨k, hk_lt, hk_near⟩ := hk_event.exists
    let δ : ℝ := δk k
    have hδ : 0 < δ := hδk_pos k
    have hδ_le : δ ≤ δmod := hk_lt.le
    have hQ_dist : TendstoInDistribution (fun n ω => Q k n ω) atTop
        (fun ω => Q' k ω) μ μ' := by
      have hg : Continuous (fun p : E × (Fin (q k) → ℝ) => (p.1, T k p.2)) :=
        continuous_fst.prodMk ((hT_cont k).comp continuous_snd)
      have h := (hfin (q k) (z k) (hzZ k)).continuous_comp hg
      simpa [Q, Q', T, Function.comp_def] using h
    have hQ_int_PM := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hQ_dist.tendsto)
      F ⟨M0, hM0⟩ ⟨L, hL⟩
    simp_rw [ProbabilityMeasure.coe_mk] at hQ_int_PM
    have hQ_n_eq : ∀ n,
        (∫ z, F z ∂(Measure.map (Q k n) (μ n))) = ∫ ω, F (Q k n ω) ∂μ n := by
      intro n
      exact integral_map (hQ_meas k n) hL.continuous.aestronglyMeasurable
    have hQ'_eq :
        (∫ z, F z ∂(Measure.map (Q' k) μ')) = ∫ ω, F (Q' k ω) ∂μ' := by
      exact integral_map (hQ'_meas k) hL.continuous.aestronglyMeasurable
    have hQ_int : Tendsto (fun n => ∫ ω, F (Q k n ω) ∂μ n) atTop
        (𝓝 (∫ ω, F (Q' k ω) ∂μ')) := by
      simpa only [hQ_n_eq, hQ'_eq] using hQ_int_PM
    have hQ_near : ∀ᶠ n in atTop,
        dist (∫ ω, F (Q k n ω) ∂μ n) (∫ ω, F (Q' k ω) ∂μ') < ε / 4 :=
      hQ_int.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 4))
    filter_upwards [hQ_near, hmod_ev] with n hQnear hmodn
    let A : Set (Ω n) :=
      {ω | ∃ x y : K, dist x y ≤ δ ∧ ε1 < |c n ω x - c n ω y|}
    let Amod : Set (Ω n) :=
      {ω | ∃ x y : K, dist x y ≤ δmod ∧ ε1 < |c n ω x - c n ω y|}
    have hA_sub : A ⊆ Amod := by
      intro ω hω
      obtain ⟨x, y, hxy, hgt⟩ := hω
      exact ⟨x, y, hxy.trans hδ_le, hgt⟩
    have hmodn' : μ n Amod ≤ ENNReal.ofReal η := by simpa [Amod] using hmodn
    have hA_measure : μ n A ≤ ENNReal.ofReal η :=
      (measure_mono hA_sub).trans hmodn'
    have hA_null : NullMeasurableSet A (μ n) := by
      have hopen := isOpen_setOf_exists_dist_le_lt_abs_sub (K := K) (δ := δ) (ε := ε1)
      have hpre : NullMeasurableSet
          ((c n) ⁻¹' {f : C(K, ℝ) | ∃ x y : K, dist x y ≤ δ ∧ ε1 < |f x - f y|}) (μ n) :=
        (hc n).nullMeasurableSet_preimage hopen.measurableSet
      simpa [A] using hpre
    have hA_real : (μ n).real A ≤ η := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA_measure
      simpa [Measure.real, ENNReal.toReal_ofReal hη.le] using hto
    have hbound_integral :
        |(∫ ω, F (P n ω) ∂μ n) - (∫ ω, F (Q k n ω) ∂μ n)|
          ≤ (L : ℝ) * ε1 + B * (μ n).real A := by
      have hI : Integrable (fun ω => (L : ℝ) * ε1 + A.indicator (fun _ => B) ω) (μ n) :=
        (integrable_const _).add ((integrable_const B).indicator₀ hA_null)
      have hpt (ω : Ω n) :
          ‖F (P n ω) - F (Q k n ω)‖ ≤
            (L : ℝ) * ε1 + A.indicator (fun _ => B) ω := by
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]
          have hb : ‖F (P n ω) - F (Q k n ω)‖ ≤ B := by
            simpa [Real.dist_eq, Real.norm_eq_abs] using hB_bound (P n ω) (Q k n ω)
          exact hb.trans (le_add_of_nonneg_left (mul_nonneg L.coe_nonneg hε1.le))
        · rw [Set.indicator_of_notMem hω, add_zero]
          have hmod_c : ∀ x y : K, dist x y ≤ δ →
              |c n ω x - c n ω y| ≤ ε1 := by
            intro x y hxy
            by_contra hnot
            exact hω ⟨x, y, hxy, lt_of_not_ge hnot⟩
          have hnorm : ‖T k (fun j => c n ω (z k j)) - c n ω‖ ≤ ε1 :=
            norm_interpolation_approx (q := q k) (z := z k) (φ := φ k) (δ := δ) (ε := ε1)
              hε1.le (hφ_nonneg k) (hφ_sum k) (hφ_zero k) hmod_c
          have hd : dist (P n ω) (Q k n ω) ≤ ε1 := by
            dsimp [P, Q]
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
            simpa [T, dist_eq_norm, norm_sub_rev] using hnorm
          calc
            ‖F (P n ω) - F (Q k n ω)‖ = dist (F (P n ω)) (F (Q k n ω)) := by
              rw [Real.dist_eq, Real.norm_eq_abs]
            _ ≤ (L : ℝ) * dist (P n ω) (Q k n ω) := hL.dist_le_mul (P n ω) (Q k n ω)
            _ ≤ (L : ℝ) * ε1 := mul_le_mul_of_nonneg_left hd L.coe_nonneg
      calc
        |(∫ ω, F (P n ω) ∂μ n) - (∫ ω, F (Q k n ω) ∂μ n)|
            = ‖∫ ω, (F (P n ω) - F (Q k n ω)) ∂μ n‖ := by
          rw [integral_sub (hIntP n) (hIntQ k n), Real.norm_eq_abs]
        _ ≤ ∫ ω, ‖F (P n ω) - F (Q k n ω)‖ ∂μ n :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ ω, ((L : ℝ) * ε1 + A.indicator (fun _ => B) ω) ∂μ n :=
          integral_mono ((hIntP n).sub (hIntQ k n)).norm hI hpt
        _ = (L : ℝ) * ε1 + B * (μ n).real A := by
          rw [integral_add (integrable_const _) ((integrable_const B).indicator₀ hA_null),
            integral_indicator₀ hA_null, setIntegral_const]
          simp [smul_eq_mul, mul_comm]
    have hbound_real :
        |(∫ ω, F (P n ω) ∂μ n) - (∫ ω, F (Q k n ω) ∂μ n)| ≤ (L : ℝ) * ε1 + B * η :=
      hbound_integral.trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hA_real hB_nonneg) ((L : ℝ) * ε1))
    have h1 : |(∫ ω, F (P n ω) ∂μ n) - (∫ ω, F (Q k n ω) ∂μ n)| < ε / 2 :=
      hbound_real.trans_lt hsmall
    have h2 : |(∫ ω, F (Q k n ω) ∂μ n) - (∫ ω, F (Q' k ω) ∂μ')| < ε / 4 := by
      simpa [Real.dist_eq] using hQnear
    have h3 : |(∫ ω, F (Q' k ω) ∂μ') - (∫ ω, F (P' ω) ∂μ')| < ε / 4 := by
      simpa [Real.dist_eq] using hk_near
    have h23 : |(∫ ω, F (Q k n ω) ∂μ n) - (∫ ω, F (P' ω) ∂μ')| < ε / 2 := by
      have htri := abs_sub_le (∫ ω, F (Q k n ω) ∂μ n) (∫ ω, F (Q' k ω) ∂μ')
        (∫ ω, F (P' ω) ∂μ')
      linarith
    rw [Real.dist_eq]
    have htri := abs_sub_le (∫ ω, F (P n ω) ∂μ n) (∫ ω, F (Q k n ω) ∂μ n)
      (∫ ω, F (P' ω) ∂μ')
    linarith
  simp_rw [ProbabilityMeasure.coe_mk]
  have hP_eq : ∀ n,
      (∫ z, F z ∂(Measure.map (P n) (μ n))) = ∫ ω, F (P n ω) ∂μ n := by
    intro n
    exact integral_map (hP_meas n) hL.continuous.aestronglyMeasurable
  have hP'_eq :
      (∫ z, F z ∂(Measure.map P' μ')) = ∫ ω, F (P' ω) ∂μ' := by
    exact integral_map hP'_meas hL.continuous.aestronglyMeasurable
  simpa only [hP_eq, hP'_eq, P, P'] using hgoal


end LevyMaps
