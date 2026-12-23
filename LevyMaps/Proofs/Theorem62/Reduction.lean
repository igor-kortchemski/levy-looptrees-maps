module

public import LevyMaps.Proofs.Theorem62.LabelFiniteLaws
public import LevyMaps.Proofs.Theorem62.LabelModulus
public import LevyMaps.Proofs.Levy.JointCodeConvergence

/-!
# Reduction of Theorem 6.2 to finitely many times
-/

@[expose] public section

namespace LevyMaps

open Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval

private lemma reduction_loopCode_eq_pathLoopDist {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ}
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

private lemma reduction_exists_interpolation {K : Type*} [MetricSpace K] [CompactSpace K]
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

private lemma reduction_continuous_finset_sum_smul_continuousMap {K : Type*}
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

private lemma reduction_norm_interpolation_approx {K : Type*}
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

private lemma reduction_aemeasurable_loopCode_of_ae_noNegJump {a : ℝ} (ha : 0 ≤ a)
    {Q : Measure (D 1 ℝ)} (hjump : ∀ᵐ f ∂Q, NoNegJump f) :
    AEMeasurable (fun f : D 1 ℝ => loopCode a f) Q := by
  classical
  let δk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδk_pos : ∀ k, 0 < δk k := fun k => by dsimp [δk]; positivity
  have hδk_tendsto : Tendsto δk atTop (𝓝 0) := by
    dsimp [δk]
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose q z φ hq using fun k : ℕ =>
    reduction_exists_interpolation (K := I × I) (Z := Set.univ) dense_univ (hδk_pos k)
  have hφ_nonneg : ∀ k j x, 0 ≤ φ k j x := fun k j x => (hq k).2.2.1 j x
  have hφ_sum : ∀ k x, ∑ j, φ k j x = 1 := fun k x => (hq k).2.2.2.1 x
  have hφ_zero : ∀ k j x, δk k ≤ dist x (z k j) → φ k j x = 0 :=
    fun k j x => (hq k).2.2.2.2 j x
  let T : ∀ k, (Fin (q k) → ℝ) → C(I × I, ℝ) := fun k v => ∑ j, v j • φ k j
  have hT_cont : ∀ k, Continuous (T k) := fun k =>
    reduction_continuous_finset_sum_smul_continuousMap (φ k) (hφ_nonneg k) (hφ_sum k)
  have hloop_coord_ae : ∀ x : I × I,
      ∀ᵐ f ∂Q, loopCode a f x =
        (exists_measurable_pathLoopDist a x.1 x.2).choose f := by
    intro x
    filter_upwards [hjump] with f hf
    rw [reduction_loopCode_eq_pathLoopDist ha hf x.1 x.2]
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
    have hnorm := reduction_norm_interpolation_approx
      (K := I × I) (q := q k) (z := z k) (φ := φ k) (δ := δk k) (ε := ε / 2)
      (by positivity) (hφ_nonneg k) (hφ_sum k) (hφ_zero k) hosc
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hnorm (half_lt_self hε)
  exact aemeasurable_of_tendsto_metrizable_ae'
    (f := F) (g := fun f : D 1 ℝ => loopCode a f) hF_meas
    (Filter.Eventually.of_forall hF_tendsto)

private lemma reduction_IsLabelledLaw_fst_eq {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw a Q L) : L.fst = Q := by
  obtain ⟨κ, hκ, hEq, -⟩ := hL
  have : IsMarkovKernel κ := hκ
  rw [hEq]
  exact Measure.fst_compProd Q κ

private lemma reduction_IsLabelledLaw_quasiMeasurePreserving_fst {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw a Q L) :
    QuasiMeasurePreserving Prod.fst L Q := by
  refine ⟨measurable_fst, ?_⟩
  change L.fst ≪ Q
  rw [reduction_IsLabelledLaw_fst_eq hL]

private lemma reduction_IsLabelledLaw_ae_noNegJump {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw a Q L)
    (hjump : ∀ᵐ f ∂Q, NoNegJump f) :
    ∀ᵐ p ∂L, NoNegJump p.1 :=
  (reduction_IsLabelledLaw_quasiMeasurePreserving_fst hL).ae hjump

private lemma reduction_aemeasurable_loopCode_fst {a b : ℝ} (ha : 0 ≤ a)
    {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q] {L : Measure (D 1 ℝ × C(I, ℝ))}
    (hL : IsLabelledLaw b Q L) (hjump : ∀ᵐ f ∂Q, NoNegJump f) :
    AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) => loopCode a p.1) L :=
  (reduction_aemeasurable_loopCode_of_ae_noNegJump ha hjump).comp_quasiMeasurePreserving
    (reduction_IsLabelledLaw_quasiMeasurePreserving_fst hL)

private noncomputable def reductionSplitTimes {q m : ℕ} (w : Fin q → I)
    (z : Fin m → I × I) : Fin (q + (m + m)) → I :=
  Fin.append w (Fin.append (fun j => (z j).1) (fun j => (z j).2))

@[simp] private lemma reductionSplitTimes_w {q m : ℕ} (w : Fin q → I)
    (z : Fin m → I × I) (j : Fin q) :
    reductionSplitTimes w z (Fin.castAdd (m + m) j) = w j := by
  simp only [reductionSplitTimes, Fin.append_left]

@[simp] private lemma reductionSplitTimes_fst {q m : ℕ} (w : Fin q → I)
    (z : Fin m → I × I) (j : Fin m) :
    reductionSplitTimes w z (Fin.natAdd q (Fin.castAdd m j)) = (z j).1 := by
  simp only [reductionSplitTimes, Fin.append_left, Fin.append_right]

@[simp] private lemma reductionSplitTimes_snd {q m : ℕ} (w : Fin q → I)
    (z : Fin m → I × I) (j : Fin m) :
    reductionSplitTimes w z (Fin.natAdd q (Fin.natAdd m j)) = (z j).2 := by
  simp only [reductionSplitTimes, Fin.append_right]

/-- If the paths have uniformly many pieces of small oscillation, and if the path, the looptree distances
and the covariances of the labels at finitely many times of a dense set converge jointly in law, then the
paths, their looptrees and their labels converge jointly in law. -/
theorem labelledLooptreesConverge_of_codes {Q : ℕ → Measure (D 1 ℝ)} {Q' : Measure (D 1 ℝ)}
    [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure Q']
    (hjump : ∀ n, ∀ᵐ f ∂Q n, NoNegJump f) (hjump' : ∀ᵐ f ∂Q', NoNegJump f) {K : ℝ}
    (hcover : ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ 1 → ∀ m : ℕ, 0 < m →
      Q n {f | ¬ OscCover f r (2 * m + 4)} ≤ ENNReal.ofReal (K / (m * r ^ 2)))
    {S : Set I} (hS : Dense S)
    (hconv : ∀ (q : ℕ) (z : Fin q → I), (∀ j, z j ∈ S) → TendstoInDistribution
      (fun _ f => (f, (fun i j : Fin q => pathLoopDist (1 / 2) f (z i) (z j)),
        fun i j : Fin q => labelCovariance (1 / 3) f (z i) (z j))) atTop
      (fun f => (f, (fun i j : Fin q => pathLoopDist (1 / 2) f (z i) (z j)),
        fun i j : Fin q => labelCovariance (1 / 3) f (z i) (z j))) Q Q') :
    LabelledLooptreesConverge atTop Q Q' := by
  classical
  unfold LabelledLooptreesConverge
  intro L L' _ _ hL hL'
  have hconvL : ∀ (q : ℕ) (z : Fin q → I), (∀ j, z j ∈ S) →
      TendstoInDistribution
        (fun _ (p : D 1 ℝ × C(I, ℝ)) =>
          ((p.1, fun i j : Fin q => pathLoopDist (1 / 2) p.1 (z i) (z j)),
           fun j : Fin q => p.2 (z j)))
        atTop
        (fun p => ((p.1, fun i j : Fin q => pathLoopDist (1 / 2) p.1 (z i) (z j)),
           fun j : Fin q => p.2 (z j))) L L' := by
    intro q z hz
    have h0 := hconv q z hz
    let leftAssoc :
        (D 1 ℝ × ((Fin q → Fin q → ℝ) × (Fin q → Fin q → ℝ))) →
          (D 1 ℝ × (Fin q → Fin q → ℝ)) × (Fin q → Fin q → ℝ) :=
      fun p => ((p.1, p.2.1), p.2.2)
    have hleftAssoc : Continuous leftAssoc := by
      refine Continuous.prodMk ?_ ?_
      · exact Continuous.prodMk continuous_fst (continuous_fst.comp continuous_snd)
      · exact continuous_snd.comp continuous_snd
    have h0' : TendstoInDistribution
        (fun _ (f : D 1 ℝ) =>
          ((f, fun i j : Fin q => pathLoopDist (1 / 2) f (z i) (z j)),
           fun i j : Fin q => labelCovariance (1 / 3) f (z i) (z j)))
        atTop
        (fun f => ((f, fun i j : Fin q => pathLoopDist (1 / 2) f (z i) (z j)),
           fun i j : Fin q => labelCovariance (1 / 3) f (z i) (z j))) Q Q' := by
      have hcomp := h0.continuous_comp hleftAssoc
      simpa [leftAssoc, Function.comp_def] using hcomp
    exact tendstoInDistribution_labels (a := 1 / 3) hL hL' z h0'
  have hPath : TendstoInDistribution (fun _ (f : D 1 ℝ) => f) atTop (fun f => f) Q Q' := by
    have h0 := hconv 0 Fin.elim0 (fun j => j.elim0)
    have hcomp := h0.continuous_comp
      (continuous_fst : Continuous (Prod.fst : (D 1 ℝ ×
        ((Fin 0 → Fin 0 → ℝ) × (Fin 0 → Fin 0 → ℝ))) → D 1 ℝ))
    simpa [Function.comp_def] using hcomp
  have hFirst : ∀ {q : ℕ} (w : Fin q → I), (∀ j, w j ∈ S) →
      TendstoInDistribution
        (fun _ (p : D 1 ℝ × C(I, ℝ)) =>
          ((p.1, fun j : Fin q => p.2 (w j)), loopCode (1 / 2) p.1))
        atTop
        (fun p => ((p.1, fun j : Fin q => p.2 (w j)), loopCode (1 / 2) p.1)) L L' := by
    intro q w hw
    have hmodLoop : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop,
        L n {p : D 1 ℝ × C(I, ℝ) |
          ∃ x y : I × I, dist x y ≤ δ ∧
            ε < |loopCode (1 / 2) p.1 x - loopCode (1 / 2) p.1 y|} ≤
          ENNReal.ofReal η := by
      intro ε hε η hη
      obtain ⟨δ, hδ, hevQ⟩ := exists_eventually_measure_loopCode_le hjump hPath
        (a := 1 / 2) (by norm_num) hε hη
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [hevQ] with n hn
      have hmap : (L n).map Prod.fst = Q n := by
        simpa only [Measure.fst] using reduction_IsLabelledLaw_fst_eq (hL n)
      calc
        L n {p : D 1 ℝ × C(I, ℝ) | ∃ x y : I × I, dist x y ≤ δ ∧
              ε < |loopCode (1 / 2) p.1 x - loopCode (1 / 2) p.1 y|}
            = L n (Prod.fst ⁻¹' {f : D 1 ℝ | ∃ x y : I × I, dist x y ≤ δ ∧
                ε < |loopCode (1 / 2) f x - loopCode (1 / 2) f y|}) := rfl
        _ ≤ (L n).map Prod.fst {f : D 1 ℝ | ∃ x y : I × I, dist x y ≤ δ ∧
                ε < |loopCode (1 / 2) f x - loopCode (1 / 2) f y|} :=
              Measure.le_map_apply measurable_fst.aemeasurable _
        _ = Q n {f : D 1 ℝ | ∃ x y : I × I, dist x y ≤ δ ∧
                ε < |loopCode (1 / 2) f x - loopCode (1 / 2) f y|} := by rw [hmap]
        _ ≤ ENNReal.ofReal η := hn
    have hX_L : ∀ n, AEMeasurable
        (fun p : D 1 ℝ × C(I, ℝ) => (p.1, fun j : Fin q => p.2 (w j))) (L n) := by
      intro n
      refine AEMeasurable.prodMk measurable_fst.aemeasurable ?_
      rw [aemeasurable_pi_iff]
      intro j
      exact ((continuous_eval_const (w j)).comp continuous_snd).measurable.aemeasurable
    have hX_L' : AEMeasurable
        (fun p : D 1 ℝ × C(I, ℝ) => (p.1, fun j : Fin q => p.2 (w j))) L' := by
      refine AEMeasurable.prodMk measurable_fst.aemeasurable ?_
      rw [aemeasurable_pi_iff]
      intro j
      exact ((continuous_eval_const (w j)).comp continuous_snd).measurable.aemeasurable
    have hc_L : ∀ n, AEMeasurable
        (fun p : D 1 ℝ × C(I, ℝ) => loopCode (1 / 2) p.1) (L n) :=
      fun n => reduction_aemeasurable_loopCode_fst (by norm_num) (hL n) (hjump n)
    have hc_L' : AEMeasurable
        (fun p : D 1 ℝ × C(I, ℝ) => loopCode (1 / 2) p.1) L' :=
      reduction_aemeasurable_loopCode_fst (by norm_num) hL' hjump'
    have hfin : ∀ (m : ℕ) (z : Fin m → I × I), (∀ j, z j ∈ S ×ˢ S) →
        TendstoInDistribution
          (fun _ (p : D 1 ℝ × C(I, ℝ)) =>
            ((p.1, fun j : Fin q => p.2 (w j)),
             fun j : Fin m => loopCode (1 / 2) p.1 (z j)))
          atTop
          (fun p => ((p.1, fun j : Fin q => p.2 (w j)),
             fun j : Fin m => loopCode (1 / 2) p.1 (z j))) L L' := by
      intro m z hz
      let ζ := reductionSplitTimes w z
      have hzζ : ∀ i, ζ i ∈ S := by
        intro i
        change reductionSplitTimes w z i ∈ S
        refine Fin.addCases ?_ ?_ i
        · intro j
          simpa using hw j
        · intro k
          refine Fin.addCases ?_ ?_ k
          · intro l
            simpa using (hz l).1
          · intro l
            simpa only [reductionSplitTimes, Fin.append_left, Fin.append_right] using (hz l).2
      have h0 := hconv (q + (m + m)) ζ hzζ
      let leftAssoc :
          (D 1 ℝ × ((Fin (q + (m + m)) → Fin (q + (m + m)) → ℝ) ×
              (Fin (q + (m + m)) → Fin (q + (m + m)) → ℝ))) →
            (D 1 ℝ × (Fin (q + (m + m)) → Fin (q + (m + m)) → ℝ)) ×
              (Fin (q + (m + m)) → Fin (q + (m + m)) → ℝ) :=
        fun p => ((p.1, p.2.1), p.2.2)
      have hleftAssoc : Continuous leftAssoc := by
        refine Continuous.prodMk ?_ ?_
        · exact Continuous.prodMk continuous_fst (continuous_fst.comp continuous_snd)
        · exact continuous_snd.comp continuous_snd
      have h0' : TendstoInDistribution
          (fun _ (f : D 1 ℝ) =>
            ((f, fun i j : Fin (q + (m + m)) => pathLoopDist (1 / 2) f (ζ i) (ζ j)),
             fun i j : Fin (q + (m + m)) => labelCovariance (1 / 3) f (ζ i) (ζ j)))
          atTop
          (fun f => ((f, fun i j : Fin (q + (m + m)) => pathLoopDist (1 / 2) f (ζ i) (ζ j)),
             fun i j : Fin (q + (m + m)) => labelCovariance (1 / 3) f (ζ i) (ζ j))) Q Q' := by
        have hcomp := h0.continuous_comp hleftAssoc
        simpa [leftAssoc, Function.comp_def] using hcomp
      have hLabel := tendstoInDistribution_labels (a := 1 / 3) hL hL' ζ h0'
      let ψ : ((D 1 ℝ × (Fin (q + (m + m)) → Fin (q + (m + m)) → ℝ)) ×
            (Fin (q + (m + m)) → ℝ)) →
          ((D 1 ℝ × (Fin q → ℝ)) × (Fin m → ℝ)) := fun p =>
        ((p.1.1, fun j : Fin q => p.2 (Fin.castAdd (m + m) j)),
         fun j : Fin m => p.1.2 (Fin.natAdd q (Fin.castAdd m j))
           (Fin.natAdd q (Fin.natAdd m j)))
      have hψ_cont : Continuous ψ := by
        refine Continuous.prodMk ?_ ?_
        · refine Continuous.prodMk (continuous_fst.comp continuous_fst) ?_
          exact continuous_pi fun j =>
            (continuous_apply (Fin.castAdd (m + m) j)).comp continuous_snd
        · exact continuous_pi fun j =>
            (continuous_apply_apply (Fin.natAdd q (Fin.castAdd m j))
              (Fin.natAdd q (Fin.natAdd m j))).comp
              (continuous_snd.comp continuous_fst)
      have hbefore := hLabel.continuous_comp hψ_cont
      have hbefore' : TendstoInDistribution
          (fun _ (p : D 1 ℝ × C(I, ℝ)) =>
            ((p.1, fun j : Fin q => p.2 (w j)),
             fun j : Fin m => pathLoopDist (1 / 2) p.1 (z j).1 (z j).2))
          atTop
          (fun p => ((p.1, fun j : Fin q => p.2 (w j)),
             fun j : Fin m => pathLoopDist (1 / 2) p.1 (z j).1 (z j).2)) L L' := by
        simpa only [ψ, ζ, reductionSplitTimes, Function.comp_def, Fin.append_left, Fin.append_right] using hbefore
      have hpt (p : D 1 ℝ × C(I, ℝ)) (hp : NoNegJump p.1) :
          ((p.1, fun j : Fin q => p.2 (w j)),
             fun j : Fin m => pathLoopDist (1 / 2) p.1 (z j).1 (z j).2) =
          ((p.1, fun j : Fin q => p.2 (w j)),
             fun j : Fin m => loopCode (1 / 2) p.1 (z j)) := by
        congr 1
        funext j
        exact (reduction_loopCode_eq_pathLoopDist (by norm_num : (0 : ℝ) ≤ 1 / 2)
          hp (z j).1 (z j).2).symm
      exact hbefore'.congr
        (fun n => by
          filter_upwards [reduction_IsLabelledLaw_ae_noNegJump (hL n) (hjump n)] with p hp
          exact hpt p hp)
        (by
          filter_upwards [reduction_IsLabelledLaw_ae_noNegJump hL' hjump'] with p hp
          exact hpt p hp)
    exact tendstoInDistribution_prodMk_continuousMap
      (K := I × I) (E := D 1 ℝ × (Fin q → ℝ))
      (hZ := hS.prod hS)
      (X := fun _ (p : D 1 ℝ × C(I, ℝ)) => (p.1, fun j : Fin q => p.2 (w j)))
      (c := fun _ (p : D 1 ℝ × C(I, ℝ)) => loopCode (1 / 2) p.1)
      (X' := fun p : D 1 ℝ × C(I, ℝ) => (p.1, fun j : Fin q => p.2 (w j)))
      (c' := fun p : D 1 ℝ × C(I, ℝ) => loopCode (1 / 2) p.1)
      hX_L hc_L hX_L' hc_L' hfin hmodLoop
  have hX2_L : ∀ n, AEMeasurable
      (fun p : D 1 ℝ × C(I, ℝ) => (p.1, loopCode (1 / 2) p.1)) (L n) := by
    intro n
    exact measurable_fst.aemeasurable.prodMk
      (reduction_aemeasurable_loopCode_fst (by norm_num) (hL n) (hjump n))
  have hX2_L' : AEMeasurable
      (fun p : D 1 ℝ × C(I, ℝ) => (p.1, loopCode (1 / 2) p.1)) L' :=
    measurable_fst.aemeasurable.prodMk
      (reduction_aemeasurable_loopCode_fst (by norm_num) hL' hjump')
  have hc2_L : ∀ n, AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) => p.2) (L n) :=
    fun _ => measurable_snd.aemeasurable
  have hc2_L' : AEMeasurable (fun p : D 1 ℝ × C(I, ℝ) => p.2) L' :=
    measurable_snd.aemeasurable
  have hfin2 : ∀ (m : ℕ) (z : Fin m → I), (∀ j, z j ∈ S) →
      TendstoInDistribution
        (fun _ (p : D 1 ℝ × C(I, ℝ)) =>
          ((p.1, loopCode (1 / 2) p.1), fun j : Fin m => p.2 (z j)))
        atTop
        (fun p => ((p.1, loopCode (1 / 2) p.1), fun j : Fin m => p.2 (z j))) L L' := by
    intro m z hz
    let swap : ((D 1 ℝ × (Fin m → ℝ)) × C(I × I, ℝ)) →
        ((D 1 ℝ × C(I × I, ℝ)) × (Fin m → ℝ)) := fun p => ((p.1.1, p.2), p.1.2)
    have hswap_cont : Continuous swap := by
      refine Continuous.prodMk ?_ ?_
      · exact Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd
      · exact continuous_snd.comp continuous_fst
    have h := (hFirst z hz).continuous_comp hswap_cont
    simpa [swap, Function.comp_def] using h
  have hmodLabel : ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      L n {p : D 1 ℝ × C(I, ℝ) |
        ∃ s t : I, dist s t ≤ δ ∧ ε < |p.2 s - p.2 t|} ≤ ENNReal.ofReal η := by
    intro ε hε η hη
    exact exists_eventually_measure_labels_le hjump hPath hcover
      (a := 1 / 3) (by norm_num) hL hε hη
  have hSecond : TendstoInDistribution
      (fun _ (p : D 1 ℝ × C(I, ℝ)) =>
        ((p.1, loopCode (1 / 2) p.1), p.2))
      atTop
      (fun p => ((p.1, loopCode (1 / 2) p.1), p.2)) L L' := by
    exact tendstoInDistribution_prodMk_continuousMap
      (K := I) (E := D 1 ℝ × C(I × I, ℝ))
      (hZ := hS)
      (X := fun _ (p : D 1 ℝ × C(I, ℝ)) => (p.1, loopCode (1 / 2) p.1))
      (c := fun _ (p : D 1 ℝ × C(I, ℝ)) => p.2)
      (X' := fun p : D 1 ℝ × C(I, ℝ) => (p.1, loopCode (1 / 2) p.1))
      (c' := fun p : D 1 ℝ × C(I, ℝ) => p.2)
      hX2_L hc2_L hX2_L' hc2_L' hfin2 hmodLabel
  let reassoc : ((D 1 ℝ × C(I × I, ℝ)) × C(I, ℝ)) →
      D 1 ℝ × C(I × I, ℝ) × C(I, ℝ) := fun p => (p.1.1, p.1.2, p.2)
  have hreassoc : Continuous reassoc := by
    refine Continuous.prodMk (continuous_fst.comp continuous_fst) ?_
    exact Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd
  have hCode := hSecond.continuous_comp hreassoc
  have hCode' : TendstoInDistribution
      (fun _ (p : D 1 ℝ × C(I, ℝ)) =>
        (p.1, loopCode (1 / 2) p.1, p.2))
      atTop
      (fun p => (p.1, loopCode (1 / 2) p.1, p.2)) L L' := by
    simpa [reassoc, Function.comp_def] using hCode
  exact tendstoInDistribution_labelledLooptree hCode'

end LevyMaps
