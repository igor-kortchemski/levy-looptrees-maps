module

public import LevyMaps.Proofs.Theorem62.CodeToLooptree
public import LevyMaps.Proofs.Looptree.CodeModulus
public import LevyMaps.Proofs.Looptree.PathCover
public import LevyMaps.Proofs.Labels.Chaining
public import LevyMaps.Proofs.Levy.CoverMeasurability
public import LevyMaps.Proofs.Labels.Covariance
public import LevyMaps.Proofs.Labels.Measurability
public import LevyMaps.Proofs.Levy.NoNegJump
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Equicontinuity in probability of the looptree distances and of the labels
-/

@[expose] public section

namespace LevyMaps

open Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval NNReal

section Helpers

variable {Q : ℕ → Measure (D 1 ℝ)} {Q' : Measure (D 1 ℝ)} [∀ n, IsProbabilityMeasure (Q n)]
  [IsProbabilityMeasure Q']

private noncomputable def denseTime : ℕ → I := TopologicalSpace.denseSeq I

private lemma denseRange_denseTime : DenseRange denseTime :=
  TopologicalSpace.denseRange_denseSeq I

private lemma dist_I_eq (s t : I) : dist s t = |(s : ℝ) - (t : ℝ)| := by
  rw [Subtype.dist_eq, Real.dist_eq]

private noncomputable def pathLoopDistMeas (a : ℝ) (s t : I) : D 1 ℝ → ℝ :=
  (exists_measurable_pathLoopDist a s t).choose

private lemma measurable_pathLoopDistMeas (a : ℝ) (s t : I) :
    Measurable (pathLoopDistMeas a s t) :=
  (exists_measurable_pathLoopDist a s t).choose_spec.1

private lemma pathLoopDistMeas_eq (a : ℝ) {s t : I} {f : D 1 ℝ} (hf : NoNegJump f) :
    pathLoopDistMeas a s t f = pathLoopDist a f s t :=
  ((exists_measurable_pathLoopDist a s t).choose_spec.2 f hf).symm

private def pathLoopGood (a : ℝ) (δ ε : ℝ) : Set (D 1 ℝ) :=
  {f | NoNegJump f ∧ ∀ i j : ℕ, dist (denseTime i) (denseTime j) < δ →
    pathLoopDistMeas a (denseTime i) (denseTime j) f ≤ ε}

private lemma measurableSet_pathLoopGood (a : ℝ) (δ ε : ℝ) :
    MeasurableSet (pathLoopGood a δ ε) := by
  have hset : pathLoopGood a δ ε =
      {f : D 1 ℝ | NoNegJump f} ∩
        ⋂ i : ℕ, ⋂ j : ℕ,
          {f : D 1 ℝ | dist (denseTime i) (denseTime j) < δ →
            pathLoopDistMeas a (denseTime i) (denseTime j) f ≤ ε} := by
    ext f
    simp [pathLoopGood, Set.mem_iInter]
  rw [hset]
  refine measurableSet_noNegJump.inter ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hd : dist (denseTime i) (denseTime j) < δ
  · have hset' : {f : D 1 ℝ | dist (denseTime i) (denseTime j) < δ →
        pathLoopDistMeas a (denseTime i) (denseTime j) f ≤ ε} =
        {f : D 1 ℝ | pathLoopDistMeas a (denseTime i) (denseTime j) f ≤ ε} := by
      ext f; simp [hd]
    rw [hset']
    exact measurableSet_le (measurable_pathLoopDistMeas a _ _) measurable_const
  · have hset' : {f : D 1 ℝ | dist (denseTime i) (denseTime j) < δ →
        pathLoopDistMeas a (denseTime i) (denseTime j) f ≤ ε} = Set.univ := by
      ext f; simp [hd]
    rw [hset']
    exact MeasurableSet.univ

private lemma exists_denseTime_pair_mem_open {O : Set (I × I)} (hO : IsOpen O) {p : I × I}
    (hp : p ∈ O) : ∃ i j : ℕ, (denseTime i, denseTime j) ∈ O := by
  rw [Metric.isOpen_iff] at hO
  obtain ⟨r, hr, hball⟩ := hO p hp
  obtain ⟨i, hi⟩ := denseRange_denseTime.exists_dist_lt p.1 (half_pos hr)
  obtain ⟨j, hj⟩ := denseRange_denseTime.exists_dist_lt p.2 (half_pos hr)
  refine ⟨i, j, hball ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  exact max_lt
    (lt_of_lt_of_le (by simpa [dist_comm] using hi) (by linarith))
    (lt_of_lt_of_le (by simpa [dist_comm] using hj) (by linarith))

private lemma pathLoop_le_of_dense_lt {a : ℝ} (ha : 0 ≤ a) {δ ε : ℝ} (_hδ : 0 < δ)
    {f : D 1 ℝ} (hf : NoNegJump f)
    (hdense : ∀ i j : ℕ, dist (denseTime i) (denseTime j) < δ →
      pathLoopDist a f (denseTime i) (denseTime j) ≤ ε) :
    ∀ s t : I, dist s t < δ → pathLoopDist a f s t ≤ ε := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (a := a) hf ha
  intro s t hst
  by_contra hle
  have hgt : ε < d.distance s t := by
    rw [hd]
    exact lt_of_not_ge hle
  let O : Set (I × I) := {p | dist p.1 p.2 < δ ∧ ε < d.distance p.1 p.2}
  have hOopen : IsOpen O := by
    have h1 : IsOpen {p : I × I | dist p.1 p.2 < δ} :=
      isOpen_lt continuous_dist continuous_const
    have h2 : IsOpen {p : I × I | ε < d.distance p.1 p.2} :=
      isOpen_lt continuous_const d.continuous_distance
    exact h1.inter h2
  have hp : (s, t) ∈ O := ⟨hst, hgt⟩
  obtain ⟨i, j, hijO⟩ := exists_denseTime_pair_mem_open hOopen hp
  have hle' : d.distance (denseTime i) (denseTime j) ≤ ε := by
    rw [hd]
    exact hdense i j hijO.1
  exact not_lt_of_ge hle' hijO.2

private lemma exists_I_convex_combo {s t : I} {δ : ℝ} (hδ : 0 < δ) (hst : dist s t ≤ δ) :
    ∃ tseq : ℕ → I, (∀ n, dist s (tseq n) < δ) ∧ Tendsto tseq atTop (𝓝 t) := by
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hc_pos : ∀ n, 0 < c n := fun n => by dsimp [c]; positivity
  have hc_le_one : ∀ n, c n ≤ 1 := fun n => by
    dsimp [c]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  let tseq : ℕ → I := fun n =>
    ⟨(1 - c n) * (t : ℝ) + c n * (s : ℝ), by
      constructor
      · have h1 : 0 ≤ 1 - c n := sub_nonneg.mpr (hc_le_one n)
        have h2 : 0 ≤ c n := (hc_pos n).le
        nlinarith [s.2.1, t.2.1]
      · have h1 : 0 ≤ 1 - c n := sub_nonneg.mpr (hc_le_one n)
        have h2 : 0 ≤ c n := (hc_pos n).le
        nlinarith [s.2.2, t.2.2]⟩
  have hdist_lt : ∀ n, dist s (tseq n) < δ := by
    intro n
    rw [dist_I_eq]
    have hcoeeq : (s : ℝ) - (tseq n : ℝ) = (1 - c n) * ((s : ℝ) - (t : ℝ)) := by
      dsimp [tseq]
      ring
    rw [hcoeeq, abs_mul]
    have h1 : 0 ≤ 1 - c n := sub_nonneg.mpr (hc_le_one n)
    have h2 : |1 - c n| = 1 - c n := abs_of_nonneg h1
    rw [h2]
    have hle_dist : |(s : ℝ) - (t : ℝ)| ≤ δ := by
      rw [← dist_I_eq]
      exact hst
    have hltc : 1 - c n < 1 := by linarith [hc_pos n]
    calc (1 - c n) * |(s : ℝ) - (t : ℝ)|
        ≤ (1 - c n) * δ := mul_le_mul_of_nonneg_left hle_dist h1
      _ < 1 * δ := by
        apply mul_lt_mul_of_pos_right hltc hδ
      _ = δ := one_mul δ
  have htend_tseq : Tendsto tseq atTop (𝓝 t) := by
    rw [tendsto_subtype_rng]
    have hc_tend : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hgoal : Tendsto (fun n => (1 - c n) * (t : ℝ) + c n * (s : ℝ)) atTop (𝓝 (t : ℝ)) := by
      have h1 : Tendsto (fun n => 1 - c n) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hc_tend
      have h2 := h1.mul_const (t : ℝ)
      have h3 := hc_tend.mul_const (s : ℝ)
      have h4 := h2.add h3
      simpa using h4
    exact hgoal
  exact ⟨tseq, hdist_lt, htend_tseq⟩

private lemma pathLoop_le_of_dense_lt_le {a : ℝ} (ha : 0 ≤ a) {δ ε : ℝ} (hδ : 0 < δ)
    {f : D 1 ℝ} (hf : NoNegJump f)
    (hlt : ∀ s t : I, dist s t < δ → pathLoopDist a f s t ≤ ε) :
    ∀ s t : I, dist s t ≤ δ → pathLoopDist a f s t ≤ ε := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (a := a) hf ha
  intro s t hst
  obtain ⟨tseq, hdist_lt, htend_tseq⟩ := exists_I_convex_combo hδ hst
  have hle_n : ∀ n, d.distance s (tseq n) ≤ ε := by
    intro n
    rw [hd]
    exact hlt s (tseq n) (hdist_lt n)
  have hcont_fix : Continuous (fun x : I => d.distance s x) :=
    d.continuous_distance.comp (continuous_const.prodMk continuous_id)
  have hd_tend : Tendsto (fun n => d.distance s (tseq n)) atTop (𝓝 (d.distance s t)) :=
    (hcont_fix.tendsto t).comp htend_tseq
  have hfinal : d.distance s t ≤ ε := le_of_tendsto hd_tend (Filter.Eventually.of_forall hle_n)
  rwa [hd] at hfinal

private lemma exists_I_dist_lt_and_abs_gt {z : C(I, ℝ)} {s t : I} {δ ε : ℝ}
    (hδ : 0 < δ) (hst : dist s t ≤ δ) (habs : ε < |z s - z t|) :
    ∃ t' : I, dist s t' < δ ∧ ε < |z s - z t'| := by
  obtain ⟨tseq, hdist_lt, htend_tseq⟩ := exists_I_convex_combo hδ hst
  have hcont : Continuous (fun x : I => |z s - z x|) :=
    continuous_abs.comp (continuous_const.sub z.continuous)
  have htend_abs : Tendsto (fun n => |z s - z (tseq n)|) atTop (𝓝 |z s - z t|) :=
    (hcont.tendsto t).comp htend_tseq
  have hev : ∀ᶠ n in atTop, ε < |z s - z (tseq n)| :=
    htend_abs.eventually (Ioi_mem_nhds habs)
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨tseq n, hdist_lt n, hn⟩

private lemma exists_denseTime_pair_label_gt {z : C(I, ℝ)} {δ ε : ℝ} (hδ : 0 < δ)
    {s t : I} (hst : dist s t ≤ δ) (habs : ε < |z s - z t|) :
    ∃ i j : ℕ, dist (denseTime i) (denseTime j) < δ ∧
      ε < |z (denseTime i) - z (denseTime j)| := by
  obtain ⟨t', hst', habs'⟩ := exists_I_dist_lt_and_abs_gt hδ hst habs
  let O : Set (I × I) := {p | dist p.1 p.2 < δ ∧ ε < |z p.1 - z p.2|}
  have hOopen : IsOpen O := by
    have hcont : Continuous (fun p : I × I => |z p.1 - z p.2|) :=
      continuous_abs.comp ((z.continuous.comp continuous_fst).sub
        (z.continuous.comp continuous_snd))
    exact (isOpen_lt continuous_dist continuous_const).inter
      (isOpen_lt continuous_const hcont)
  obtain ⟨i, j, hij⟩ := exists_denseTime_pair_mem_open hOopen (p := (s, t')) ⟨hst', habs'⟩
  exact ⟨i, j, hij.1, hij.2⟩

private lemma labelOsc_eq_iUnion {δ ε : ℝ} (hδ : 0 < δ) :
    {z : C(I, ℝ) | ∃ s t : I, dist s t ≤ δ ∧ ε < |z s - z t|} =
      ⋃ i : ℕ, ⋃ j : ℕ, {z : C(I, ℝ) | dist (denseTime i) (denseTime j) < δ ∧
        ε < |z (denseTime i) - z (denseTime j)|} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨s, t, hst, habs⟩
    obtain ⟨i, j, hij, hijabs⟩ := exists_denseTime_pair_label_gt hδ hst habs
    exact ⟨i, j, hij, hijabs⟩
  · rintro ⟨i, j, hij, hijabs⟩
    exact ⟨denseTime i, denseTime j, hij.le, hijabs⟩

private lemma measurable_labelOsc {δ ε : ℝ} (hδ : 0 < δ) :
    MeasurableSet {z : C(I, ℝ) | ∃ s t : I, dist s t ≤ δ ∧ ε < |z s - z t|} := by
  rw [labelOsc_eq_iUnion hδ]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  by_cases hd : dist (denseTime i) (denseTime j) < δ
  · have hset : {z : C(I, ℝ) | dist (denseTime i) (denseTime j) < δ ∧
        ε < |z (denseTime i) - z (denseTime j)|} =
        {z : C(I, ℝ) | ε < |z (denseTime i) - z (denseTime j)|} := by
      ext z; simp [hd]
    rw [hset]
    have hcont : Continuous (fun z : C(I, ℝ) => |z (denseTime i) - z (denseTime j)|) :=
      continuous_abs.comp ((continuous_eval_const (denseTime i)).sub
        (continuous_eval_const (denseTime j)))
    exact (isOpen_lt continuous_const hcont).measurableSet
  · have hset : {z : C(I, ℝ) | dist (denseTime i) (denseTime j) < δ ∧
        ε < |z (denseTime i) - z (denseTime j)|} = ∅ := by
      ext z; simp [hd]
    rw [hset]
    exact MeasurableSet.empty

private lemma exists_denseTime_pair_of_pathLoop_le {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ}
    (hf : NoNegJump f) {z : C(I, ℝ)} {η ε : ℝ} (hη : 0 < η)
    {s t : I} (hρ : pathLoopDist a f s t ≤ η) (habs : ε < |z s - z t|) :
    ∃ i j : ℕ, pathLoopDist a f (denseTime i) (denseTime j) ≤ 2 * η ∧
      ε < |z (denseTime i) - z (denseTime j)| := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (a := a) hf ha
  let O : Set (I × I) := {p | d.distance p.1 p.2 < 2 * η ∧ ε < |z p.1 - z p.2|}
  have hOopen : IsOpen O := by
    have hcont : Continuous (fun p : I × I => |z p.1 - z p.2|) :=
      continuous_abs.comp ((z.continuous.comp continuous_fst).sub
        (z.continuous.comp continuous_snd))
    exact (isOpen_lt d.continuous_distance continuous_const).inter
      (isOpen_lt continuous_const hcont)
  have hp : (s, t) ∈ O := by
    refine ⟨?_, habs⟩
    change d.distance s t < 2 * η
    rw [hd]
    linarith
  obtain ⟨i, j, hij⟩ := exists_denseTime_pair_mem_open hOopen hp
  refine ⟨i, j, ?_, hij.2⟩
  have hlt : d.distance (denseTime i) (denseTime j) < 2 * η := hij.1
  rw [hd] at hlt
  exact le_of_lt hlt

private lemma pathLoopGood_spec {a : ℝ} (ha : 0 ≤ a) {δ ε : ℝ} (hδ : 0 < δ)
    {f : D 1 ℝ} (hf : f ∈ pathLoopGood a δ ε) :
    NoNegJump f ∧ ∀ s t : I, dist s t ≤ δ → pathLoopDist a f s t ≤ ε := by
  have hfno : NoNegJump f := hf.1
  refine ⟨hfno, ?_⟩
  have hdense : ∀ i j : ℕ, dist (denseTime i) (denseTime j) < δ →
      pathLoopDist a f (denseTime i) (denseTime j) ≤ ε := by
    intro i j hij
    have := hf.2 i j hij
    rwa [pathLoopDistMeas_eq a hfno] at this
  exact pathLoop_le_of_dense_lt_le ha hδ hfno
    (pathLoop_le_of_dense_lt ha hδ hfno hdense)

private lemma mem_pathLoopGood_of_forall_le {a : ℝ} {δ ε : ℝ} {f : D 1 ℝ} (hf : NoNegJump f)
    (h : ∀ s t : I, dist s t ≤ δ → pathLoopDist a f s t ≤ ε) :
    f ∈ pathLoopGood a δ ε := by
  refine ⟨hf, fun i j hij => ?_⟩
  rw [pathLoopDistMeas_eq a hf]
  exact h _ _ hij.le

private lemma pathLoopPseudometric_distance_eq {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ}
    (hf : NoNegJump f) :
    (pathLoopPseudometric a f).distance = pathLoopDist a f := by
  unfold pathLoopPseudometric
  have hex : ∃ d : CodedMetricMeasure.ContinuousPseudometric I, d.distance = pathLoopDist a f :=
    NoNegJump.exists_pathLoopDist hf ha
  rw [dite_eq_left hex]
  exact hex.choose_spec

private lemma abs_pathLoopDist_sub_le {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ} (hf : NoNegJump f)
    (s t s' t' : I) :
    |pathLoopDist a f s t - pathLoopDist a f s' t'| ≤
      pathLoopDist a f s s' + pathLoopDist a f t t' := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (a := a) hf ha
  have htri' : ∀ x y z : I, pathLoopDist a f x z ≤
      pathLoopDist a f x y + pathLoopDist a f y z := by
    intro x y z
    simpa [hd] using d.triangle x y z
  have hcomm' : ∀ x y : I, pathLoopDist a f x y = pathLoopDist a f y x := by
    intro x y
    simpa [hd] using d.comm x y
  have hleft : pathLoopDist a f s t - pathLoopDist a f s' t' ≤
      pathLoopDist a f s s' + pathLoopDist a f t t' := by
    have hA : pathLoopDist a f s t ≤ pathLoopDist a f s s' + pathLoopDist a f s' t' +
        pathLoopDist a f t t' := by
      calc pathLoopDist a f s t ≤ pathLoopDist a f s s' + pathLoopDist a f s' t := htri' s s' t
        _ ≤ pathLoopDist a f s s' + (pathLoopDist a f s' t' + pathLoopDist a f t' t) :=
          add_le_add (le_refl _) (htri' s' t' t)
        _ = pathLoopDist a f s s' + pathLoopDist a f s' t' + pathLoopDist a f t t' := by
          rw [hcomm' t' t]; ring
    linarith
  have hright : pathLoopDist a f s' t' - pathLoopDist a f s t ≤
      pathLoopDist a f s s' + pathLoopDist a f t t' := by
    have hA : pathLoopDist a f s' t' ≤ pathLoopDist a f s s' + pathLoopDist a f s t +
        pathLoopDist a f t t' := by
      calc pathLoopDist a f s' t' ≤ pathLoopDist a f s' s + pathLoopDist a f s t' :=
            htri' s' s t'
        _ ≤ pathLoopDist a f s' s + (pathLoopDist a f s t + pathLoopDist a f t t') :=
          add_le_add (le_refl _) (htri' s t t')
        _ = pathLoopDist a f s s' + pathLoopDist a f s t + pathLoopDist a f t t' := by
          rw [hcomm' s' s]; ring
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma increment_law_of_gaussian {a : ℝ} (_ha : 0 ≤ a) {f : D 1 ℝ}
    (hf : NoNegJump f) {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ)
    (hmean : ∀ t, ∫ z, z t ∂μ = 0)
    (hcov : ∀ s t, ∫ z, z s * z t ∂μ = labelCovariance a f s t)
    (s t : I) :
    ∃ w : ℝ≥0, (w : ℝ) ≤ pathLoopDist a f s t ∧
      μ.map (fun z : C(I, ℝ) => z s - z t) = gaussianReal 0 w := by
  have hs : HasGaussianLaw (fun z : C(I, ℝ) => z s) μ := hGP.hasGaussianLaw_eval s
  have ht : HasGaussianLaw (fun z : C(I, ℝ) => z t) μ := hGP.hasGaussianLaw_eval t
  have hsub : HasGaussianLaw (fun z : C(I, ℝ) => z s - z t) μ :=
    (hGP.hasGaussianLaw_prodMk (s := s) (t := t)).fun_sub
  have hint : ∫ z, (z s - z t) ∂μ = 0 := by
    rw [integral_sub hs.integrable ht.integrable, hmean s, hmean t, sub_self]
  have hcov_st : covariance (fun z : C(I, ℝ) => z s) (fun z => z t) μ =
      labelCovariance a f s t := by
    rw [covariance_eq_sub hs.memLp_two ht.memLp_two]
    simp only [Pi.mul_apply]
    rw [hcov s t, hmean s, hmean t]
    ring
  have hvar_s : variance (fun z : C(I, ℝ) => z s) μ = labelCovariance a f s s := by
    rw [← covariance_self hs.aemeasurable]
    rw [covariance_eq_sub hs.memLp_two hs.memLp_two]
    simp only [Pi.mul_apply]
    rw [hcov s s, hmean s]
    ring
  have hvar_t : variance (fun z : C(I, ℝ) => z t) μ = labelCovariance a f t t := by
    rw [← covariance_self ht.aemeasurable]
    rw [covariance_eq_sub ht.memLp_two ht.memLp_two]
    simp only [Pi.mul_apply]
    rw [hcov t t, hmean t]
    ring
  have hvar_sub : variance (fun z : C(I, ℝ) => z s - z t) μ = pathLabelVar a f s t := by
    rw [variance_fun_sub hs.memLp_two ht.memLp_two, hvar_s, hvar_t, hcov_st,
      ← NoNegJump.labelCovariance_increment hf a s t]
    ring
  have hnonneg : 0 ≤ pathLabelVar a f s t := by
    rw [← hvar_sub]
    exact variance_nonneg _ _
  let w : ℝ≥0 := ⟨pathLabelVar a f s t, hnonneg⟩
  refine ⟨w, ?_, ?_⟩
  · exact NoNegJump.pathLabelVar_le_pathLoopDist hf a s t
  · rw [hsub.map_eq_gaussianReal, hint]
    have hw : (variance (fun z : C(I, ℝ) => z s - z t) μ).toNNReal = w := by
      apply NNReal.coe_inj.mp
      rw [hvar_sub, Real.coe_toNNReal', max_eq_left hnonneg]
      rfl
    rw [hw]

private lemma chaining_prob_uniform
    {a : ℝ} (ha : 0 ≤ a) {A : ℝ} (hA : 1 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ {f : D 1 ℝ} {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ],
      NoNegJump f →
      (∀ k : ℕ, OscCover f ((2 : ℝ)⁻¹ ^ k) (2 * Nat.ceil (A * 8 ^ k) + 4)) →
      IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ →
      (∀ t, ∫ z, z t ∂μ = 0) →
      (∀ s t, ∫ z, z s * z t ∂μ = labelCovariance a f s t) →
      ∀ k : ℕ,
        μ {z : C(I, ℝ) | ∃ i j : ℕ,
          pathLoopDist a f (denseTime i) (denseTime j) ≤ (2 : ℝ)⁻¹ ^ k ∧
          ε < |z (denseTime i) - z (denseTime j)|} ≤
          ENNReal.ofReal (M * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
  classical
  let A' : ℝ := 9 * A
  let B : ℝ := 4 * max 1 a
  obtain ⟨K, hKpos, hK⟩ := exists_lintegral_iSup_increment_le A' B
  refine ⟨K / ε, div_pos hKpos hε, ?_⟩
  intro f μ _ hf hcov hGP hmean hvar k
  let m : ℕ → ℕ := fun k => Nat.ceil (A * 8 ^ k)
  let ρu : ℕ → ℕ → ℝ := fun i j => pathLoopDist a f (denseTime i) (denseTime j)
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (a := a) hf ha
  have hρ_self : ∀ i, ρu i i = 0 := by
    intro i
    dsimp [ρu]
    rw [← hd]
    exact d.self _
  have hρ_symm : ∀ i j, ρu i j = ρu j i := by
    intro i j
    dsimp [ρu]
    rw [← hd]
    exact d.comm _ _
  have hρ_tri : ∀ i j l, ρu i l ≤ ρu i j + ρu j l := by
    intro i j l
    dsimp [ρu]
    rw [← hd]
    exact d.triangle _ _ _
  have hcov_cover : ∀ j : ℕ, ∃ n : ℕ, (n : ℝ) ≤ A' * 8 ^ j ∧
      ∃ c : Fin n → Set ℕ, (⋃ i, c i) = Set.univ ∧
        ∀ i, ∀ s ∈ c i, ∀ t ∈ c i, ρu s t ≤ B * (2 : ℝ)⁻¹ ^ j := by
    intro j
    let n : ℕ := 2 * m j + 5
    have hcover_j : OscCover f ((2 : ℝ)⁻¹ ^ j) (2 * m j + 4) := hcov j
    obtain ⟨C, hCuniv, hCdiam⟩ :=
      OscCover.exists_pathLoopDist_cover hf ha hcover_j
    refine ⟨n, ?_, fun i => denseTime ⁻¹' C i, ?_, ?_⟩
    · have hA8 : (1 : ℝ) ≤ A * 8 ^ j := by
        have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        exact one_le_mul_of_one_le_of_one_le hA h8
      have hm_lt : (m j : ℝ) < A * 8 ^ j + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hn_eq : (n : ℝ) = 2 * (m j : ℝ) + 5 := by
        dsimp [n]
        push_cast
        ring
      dsimp [A']
      rw [hn_eq]
      nlinarith
    · ext s
      simp only [Set.mem_iUnion, Set.mem_preimage]
      have hs : denseTime s ∈ ⋃ i, C i := by rw [hCuniv]; exact Set.mem_univ _
      exact ⟨fun _ => Set.mem_univ s, fun _ => Set.mem_iUnion.mp hs⟩
    · intro i s hs t ht
      dsimp [ρu, B]
      exact hCdiam i (denseTime s) hs (denseTime t) ht
  have hinc_law : ∀ i j : ℕ, ∃ w : ℝ≥0, (w : ℝ) ≤ ρu i j ∧
      μ.map (fun z : C(I, ℝ) => z (denseTime i) - z (denseTime j)) = gaussianReal 0 w :=
    fun i j => increment_law_of_gaussian ha hf hGP hmean hvar (denseTime i) (denseTime j)
  have hW_bound : ∀ r : ℕ,
      ∫⁻ z, (⨆ (i : ℕ) (j : ℕ) (_ : ρu i j ≤ (2 : ℝ)⁻¹ ^ r),
        ENNReal.ofReal |z (denseTime i) - z (denseTime j)|) ∂μ ≤
        ENNReal.ofReal (K * (2 : ℝ) ^ (-(r : ℝ) / 4)) := by
    intro r
    exact hK ρu hρ_self hρ_symm hρ_tri hcov_cover μ
      (fun (i : ℕ) (z : C(I, ℝ)) => z (denseTime i))
      (fun i => (continuous_eval_const (denseTime i)).measurable)
      hinc_law r
  let W : ℕ → C(I, ℝ) → ENNReal := fun r z =>
    ⨆ (i : ℕ) (j : ℕ) (_ : ρu i j ≤ (2 : ℝ)⁻¹ ^ r),
      ENNReal.ofReal |z (denseTime i) - z (denseTime j)|
  have hW_meas : ∀ r, Measurable (W r) := by
    intro r
    have hterm : ∀ i j : ℕ, Measurable (fun z : C(I, ℝ) =>
        ⨆ (_ : ρu i j ≤ (2 : ℝ)⁻¹ ^ r),
          ENNReal.ofReal |z (denseTime i) - z (denseTime j)|) := by
      intro i j
      by_cases hij : ρu i j ≤ (2 : ℝ)⁻¹ ^ r
      · have hij' : ρu i j ≤ ((2 : ℝ) ^ r)⁻¹ := by simpa using hij
        have hfun : (fun z : C(I, ℝ) =>
            ⨆ (_ : ρu i j ≤ (2 : ℝ)⁻¹ ^ r),
              ENNReal.ofReal |z (denseTime i) - z (denseTime j)|) =
            fun z => ENNReal.ofReal |z (denseTime i) - z (denseTime j)| := by
          funext z; simp [hij']
        rw [hfun]
        exact ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp
            ((continuous_eval_const (denseTime i)).sub
              (continuous_eval_const (denseTime j))).measurable)
      · have hij' : ¬ ρu i j ≤ ((2 : ℝ) ^ r)⁻¹ := by simpa using hij
        have hfun : (fun z : C(I, ℝ) =>
            ⨆ (_ : ρu i j ≤ (2 : ℝ)⁻¹ ^ r),
              ENNReal.ofReal |z (denseTime i) - z (denseTime j)|) = fun _ => 0 := by
          funext z; simp [hij']
        rw [hfun]
        exact measurable_const
    change Measurable (fun z : C(I, ℝ) => ⨆ (i : ℕ), ⨆ (j : ℕ),
      ⨆ (_ : ρu i j ≤ (2 : ℝ)⁻¹ ^ r),
        ENNReal.ofReal |z (denseTime i) - z (denseTime j)|)
    exact Measurable.iSup fun i => Measurable.iSup fun j => hterm i j
  have hsub : {z : C(I, ℝ) | ∃ i j : ℕ,
      ρu i j ≤ (2 : ℝ)⁻¹ ^ k ∧ ε < |z (denseTime i) - z (denseTime j)|} ⊆
      {z : C(I, ℝ) | ENNReal.ofReal ε ≤ W k z} := by
    rintro z ⟨i, j, hij, habs⟩
    refine le_trans ?_ (le_iSup (fun i' : ℕ => ⨆ (j' : ℕ)
      (_ : ρu i' j' ≤ (2 : ℝ)⁻¹ ^ k),
        ENNReal.ofReal |z (denseTime i') - z (denseTime j')|) i)
    refine le_trans ?_ (le_iSup (fun j' : ℕ => ⨆
      (_ : ρu i j' ≤ (2 : ℝ)⁻¹ ^ k),
        ENNReal.ofReal |z (denseTime i) - z (denseTime j')|) j)
    exact le_trans (ENNReal.ofReal_le_ofReal habs.le)
      (le_iSup (fun _ : ρu i j ≤ (2 : ℝ)⁻¹ ^ k =>
        ENNReal.ofReal |z (denseTime i) - z (denseTime j)|) hij)
  have hmarkov : μ {z : C(I, ℝ) | ENNReal.ofReal ε ≤ W k z} ≤
      ENNReal.ofReal ((K / ε) * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
    have hmd : μ {z : C(I, ℝ) | ENNReal.ofReal ε ≤ W k z} ≤
        (∫⁻ z, W k z ∂μ) / ENNReal.ofReal ε :=
      meas_ge_le_lintegral_div (hW_meas k).aemeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr hε) ENNReal.ofReal_ne_top
    calc μ {z : C(I, ℝ) | ENNReal.ofReal ε ≤ W k z}
        ≤ (∫⁻ z, W k z ∂μ) / ENNReal.ofReal ε := hmd
      _ ≤ ENNReal.ofReal (K * (2 : ℝ) ^ (-(k : ℝ) / 4)) / ENNReal.ofReal ε :=
          ENNReal.div_le_div_right (hW_bound k) _
      _ = ENNReal.ofReal ((K / ε) * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
          rw [← ENNReal.ofReal_div_of_pos hε]
          congr 1
          ring
  exact (measure_mono hsub).trans hmarkov

omit [∀ n, IsProbabilityMeasure (Q n)] in
private lemma exists_cover_good_set
    (hjump : ∀ n, ∀ᵐ f ∂Q n, NoNegJump f)
    {K : ℝ}
    (hcover : ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ 1 → ∀ m : ℕ, 0 < m →
      Q n {f | ¬ OscCover f r (2 * m + 4)} ≤ ENNReal.ofReal (K / (m * r ^ 2)))
    {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ GA : Set (D 1 ℝ), MeasurableSet GA ∧
      (∀ n, Q n GAᶜ ≤ ENNReal.ofReal η) ∧
      (∀ f ∈ GA, NoNegJump f ∧ ∀ k : ℕ,
        OscCover f ((2 : ℝ)⁻¹ ^ k) (2 * Nat.ceil (A * 8 ^ k) + 4)) := by
  classical
  let Kp : ℝ := max K 0
  have hKp_nonneg : 0 ≤ Kp := le_max_right K 0
  let A : ℝ := max 1 (6 * Kp / η + 1)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hA_ge : 6 * Kp / η ≤ A := by
    have h1 : 6 * Kp / η ≤ 6 * Kp / η + 1 := le_add_of_nonneg_right zero_le_one
    exact le_trans h1 (le_max_right _ _)
  have h2 : 2 * Kp / A ≤ η / 3 := by
    rw [div_le_iff₀ hApos]
    have hη3 : 0 ≤ η / 3 := by positivity
    calc 2 * Kp ≤ (η / 3) * (6 * Kp / η) := by
          field_simp [hη.ne']
          linarith
      _ ≤ (η / 3) * A := mul_le_mul_of_nonneg_left hA_ge hη3
  let GA : Set (D 1 ℝ) :=
    {f | NoNegJump f ∧ ∀ k : ℕ, OscCover f ((2 : ℝ)⁻¹ ^ k) (2 * Nat.ceil (A * 8 ^ k) + 4)}
  have hGA_meas : MeasurableSet GA := by
    have hset : GA = {f : D 1 ℝ | NoNegJump f} ∩
        ⋂ k : ℕ, {f : D 1 ℝ | OscCover f ((2 : ℝ)⁻¹ ^ k)
          (2 * Nat.ceil (A * 8 ^ k) + 4)} := by
      ext f; simp [GA]
    rw [hset]
    exact measurableSet_noNegJump.inter
      (MeasurableSet.iInter fun k => measurableSet_oscCover (by norm_num : (0:ℝ) < 1) _ _)
  refine ⟨A, hA1, GA, hGA_meas, ?_, ?_⟩
  · intro n
    have hsubset : GAᶜ ⊆ {f : D 1 ℝ | ¬ NoNegJump f} ∪
        ⋃ k : ℕ, {f : D 1 ℝ | ¬ OscCover f ((2 : ℝ)⁻¹ ^ k)
          (2 * Nat.ceil (A * 8 ^ k) + 4)} := by
      intro f hf
      by_cases hno : NoNegJump f
      · right
        by_contra h
        have hall : ∀ k : ℕ, OscCover f ((2 : ℝ)⁻¹ ^ k)
            (2 * Nat.ceil (A * 8 ^ k) + 4) := by
          intro k
          by_contra hk
          exact h (Set.mem_iUnion.mpr ⟨k, hk⟩)
        exact hf ⟨hno, hall⟩
      · left
        exact hno
    have hzero : Q n {f : D 1 ℝ | ¬ NoNegJump f} = 0 :=
      ae_iff.mp (hjump n)
    have hterm : ∀ k : ℕ,
        Q n {f : D 1 ℝ | ¬ OscCover f ((2 : ℝ)⁻¹ ^ k)
          (2 * Nat.ceil (A * 8 ^ k) + 4)} ≤
          ENNReal.ofReal (Kp / (A * (2 : ℝ) ^ k)) := by
      intro k
      have hpow_eq : (8 : ℝ) ^ k * ((2 : ℝ)⁻¹ ^ k) ^ 2 = (2 : ℝ) ^ k := by
        have h2kpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have h1 : (8 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 3 := by
          calc (8 : ℝ) ^ k = ((2 : ℝ) ^ 3) ^ k := by norm_num
            _ = (2 : ℝ) ^ (3 * k) := by rw [pow_mul]
            _ = (2 : ℝ) ^ (k * 3) := by rw [mul_comm]
            _ = ((2 : ℝ) ^ k) ^ 3 := by rw [pow_mul]
        have h2 : ((2 : ℝ)⁻¹ ^ k) = ((2 : ℝ) ^ k)⁻¹ := by rw [inv_pow]
        rw [h1, h2, inv_pow]
        field_simp [h2kpos.ne']
      have hm_pos : 0 < Nat.ceil (A * 8 ^ k) := by
        have h1 : 1 ≤ Nat.ceil (A * 8 ^ k) := Nat.one_le_ceil_iff.mpr (by positivity)
        omega
      have hdenom_ge : A * (2 : ℝ) ^ k ≤
          (Nat.ceil (A * 8 ^ k) : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ 2 := by
        have hm_ge : A * 8 ^ k ≤ (Nat.ceil (A * 8 ^ k) : ℝ) := Nat.le_ceil _
        have hnonneg : 0 ≤ ((2 : ℝ)⁻¹ ^ k) ^ 2 := sq_nonneg _
        calc A * (2 : ℝ) ^ k
            = (A * 8 ^ k) * ((2 : ℝ)⁻¹ ^ k) ^ 2 := by rw [mul_assoc, hpow_eq]
          _ ≤ (Nat.ceil (A * 8 ^ k) : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ 2 :=
              mul_le_mul_of_nonneg_right hm_ge hnonneg
      have hdenom_pos : 0 < A * (2 : ℝ) ^ k := by positivity
      have hstep : K / ((Nat.ceil (A * 8 ^ k) : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ 2) ≤
          Kp / (A * (2 : ℝ) ^ k) := by
        by_cases hK : K ≤ 0
        · have hKp0 : Kp = 0 := max_eq_right hK
          have hdenom_pos' : 0 < (Nat.ceil (A * 8 ^ k) : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ 2 := by
            have hmpos : (0 : ℝ) < (Nat.ceil (A * 8 ^ k) : ℝ) := by exact_mod_cast hm_pos
            positivity
          have hleft : K / ((Nat.ceil (A * 8 ^ k) : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ 2) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hK hdenom_pos'.le
          rw [hKp0]
          simpa using hleft
        · have hKpos : 0 < K := lt_of_not_ge hK
          have hKpeq : Kp = K := max_eq_left hKpos.le
          rw [hKpeq]
          exact div_le_div_of_nonneg_left hKpos.le hdenom_pos hdenom_ge
      calc Q n {f : D 1 ℝ | ¬ OscCover f ((2 : ℝ)⁻¹ ^ k)
              (2 * Nat.ceil (A * 8 ^ k) + 4)}
          ≤ ENNReal.ofReal (K / ((Nat.ceil (A * 8 ^ k) : ℝ) * ((2 : ℝ)⁻¹ ^ k) ^ 2)) :=
            hcover n ((2 : ℝ)⁻¹ ^ k) (by positivity)
              (pow_le_one₀ (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹ ≤ 1))
              (Nat.ceil (A * 8 ^ k)) hm_pos
        _ ≤ ENNReal.ofReal (Kp / (A * (2 : ℝ) ^ k)) := ENNReal.ofReal_le_ofReal hstep
    have hsum_le : ∑' k : ℕ, ENNReal.ofReal (Kp / (A * (2 : ℝ) ^ k)) =
        ENNReal.ofReal (2 * Kp / A) := by
      have hsummable : Summable (fun k : ℕ => Kp / (A * (2 : ℝ) ^ k)) := by
        have hgeom : Summable (fun k : ℕ => (Kp / A) * ((2 : ℝ)⁻¹) ^ k) :=
          (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)
            (by norm_num : (2:ℝ)⁻¹ < 1)).mul_left (Kp / A)
        refine hgeom.congr fun k => ?_
        rw [inv_pow]
        field_simp
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k => by positivity : ∀ k, 0 ≤ Kp / (A * (2 : ℝ) ^ k)) hsummable]
      congr 1
      calc ∑' k : ℕ, Kp / (A * (2 : ℝ) ^ k)
          = ∑' k : ℕ, (Kp / A) * ((2 : ℝ)⁻¹) ^ k := by
              apply tsum_congr
              intro k
              rw [inv_pow]
              field_simp
        _ = (Kp / A) * ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ k := tsum_mul_left
        _ = (Kp / A) * 2 := by
              rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)
                (by norm_num : (2:ℝ)⁻¹ < 1)]
              norm_num
        _ = 2 * Kp / A := by ring
    calc Q n GAᶜ
        ≤ Q n ({f : D 1 ℝ | ¬ NoNegJump f} ∪
            ⋃ k : ℕ, {f : D 1 ℝ | ¬ OscCover f ((2 : ℝ)⁻¹ ^ k)
              (2 * Nat.ceil (A * 8 ^ k) + 4)}) := measure_mono hsubset
      _ ≤ Q n {f : D 1 ℝ | ¬ NoNegJump f} +
            Q n (⋃ k : ℕ, {f : D 1 ℝ | ¬ OscCover f ((2 : ℝ)⁻¹ ^ k)
              (2 * Nat.ceil (A * 8 ^ k) + 4)}) := measure_union_le _ _
      _ = Q n (⋃ k : ℕ, {f : D 1 ℝ | ¬ OscCover f ((2 : ℝ)⁻¹ ^ k)
            (2 * Nat.ceil (A * 8 ^ k) + 4)}) := by rw [hzero, zero_add]
      _ ≤ ∑' k : ℕ, Q n {f : D 1 ℝ | ¬ OscCover f ((2 : ℝ)⁻¹ ^ k)
            (2 * Nat.ceil (A * 8 ^ k) + 4)} := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (Kp / (A * (2 : ℝ) ^ k)) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (2 * Kp / A) := hsum_le
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (le_trans h2 (by linarith))
  · intro f hf
    exact hf

private lemma exists_eventually_good_pathLoop_measure
    (hjump : ∀ n, ∀ᵐ f ∂Q n, NoNegJump f)
    (h : TendstoInDistribution (fun _ f => f) atTop (fun f => f) Q Q') {a : ℝ} (ha : 0 ≤ a)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, Q n (pathLoopGood a δ ε)ᶜ ≤ ENNReal.ofReal η := by
  classical
  by_cases hη1 : 1 ≤ η
  · refine ⟨1, by norm_num, ?_⟩
    refine Filter.Eventually.of_forall fun n => ?_
    have hprob : Q n (pathLoopGood a 1 ε)ᶜ ≤ 1 := by
      calc Q n (pathLoopGood a 1 ε)ᶜ ≤ Q n Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hle : (1 : ENNReal) ≤ ENNReal.ofReal η := by
      calc (1 : ENNReal) = ENNReal.ofReal 1 := by simp
        _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hη1
    exact hprob.trans hle
  let P : ℕ → ProbabilityMeasure (D 1 ℝ) := fun n =>
    ⟨(Q n).map (fun f => f), inferInstance⟩
  let Qp : ProbabilityMeasure (D 1 ℝ) := ⟨Q'.map (fun f => f), inferInstance⟩
  have hlim : Tendsto P atTop (𝓝 Qp) := h.tendsto
  obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ := exists_tendsto_ae_of_tendsto_D hlim
  have hXlaw' : ∀ n, Measure.map (X n) (volume : Measure unitInterval) = Q n := by
    intro n
    rw [hXlaw n]
    change (Q n).map (fun f => f) = Q n
    simp
  have hXjump : ∀ n, ∀ᵐ ω ∂(volume : Measure unitInterval), NoNegJump (X n ω) := by
    intro n
    have hn := hjump n
    rw [← hXlaw' n] at hn
    exact (ae_map_iff (hXm n).aemeasurable measurableSet_noNegJump).mp hn
  have hXjumpAll : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ n, NoNegJump (X n ω) :=
    ae_all_iff.mpr hXjump
  have hgood : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)) ∧ ∀ n, NoNegJump (X n ω) :=
    hXY.and hXjumpAll
  let δm : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hδm_pos : ∀ m, 0 < δm m := fun m => by dsimp [δm]; positivity
  let A : ℕ → Set unitInterval := fun m =>
    {ω | ∀ n, m ≤ n → X n ω ∈ pathLoopGood a (δm m) ε}
  have hA_meas : ∀ m, MeasurableSet (A m) := by
    intro m
    have hset : A m = ⋂ n : ℕ, ⋂ (_ : m ≤ n), X n ⁻¹' pathLoopGood a (δm m) ε := by
      ext ω; simp [A]
    rw [hset]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      (hXm n) (measurableSet_pathLoopGood a (δm m) ε)
  have hA_mono : Monotone A := by
    intro m m' hmm' ω hω n hn
    have hnm : m ≤ n := le_trans hmm' hn
    have hmem := hω n hnm
    have hle : δm m' ≤ δm m := by
      dsimp [δm]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hmm' 1
    exact mem_pathLoopGood_of_forall_le hmem.1 (fun s t hst =>
      (pathLoopGood_spec ha (hδm_pos m) hmem).2 s t (le_trans hst hle))
  have hgood_subset : ∀ᵐ ω ∂(volume : Measure unitInterval), ω ∈ ⋃ m, A m := by
    filter_upwards [hgood] with ω hω
    obtain ⟨htend, hjall⟩ := hω
    obtain ⟨δ, hδpos, hδev⟩ :=
      exists_eventually_pathLoopDist_le (g := fun n => X n ω) (f := Y ω) htend hjall ha hε
    rw [Filter.eventually_atTop] at hδev
    obtain ⟨N, hN⟩ := hδev
    have hδm_ev : ∀ᶠ m : ℕ in atTop, δm m ≤ δ :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iic_mem_nhds hδpos)
    rw [Filter.eventually_atTop] at hδm_ev
    obtain ⟨M0, hM0⟩ := hδm_ev
    refine Set.mem_iUnion.mpr ⟨max N M0, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hmδ : δm (max N M0) ≤ δ := hM0 (max N M0) (le_max_right _ _)
    refine mem_pathLoopGood_of_forall_le (hjall n) ?_
    intro s t hst
    have hst' : |(s : ℝ) - (t : ℝ)| ≤ δ := by
      rw [← dist_I_eq]
      exact le_trans hst hmδ
    exact hN n hnN s t hst'
  have hUnion_meas : MeasurableSet (⋃ m, A m) := MeasurableSet.iUnion hA_meas
  have hcover_all : volume (⋃ m, A m) = 1 := by
    have hcompl_zero : volume {ω : unitInterval | ω ∉ ⋃ m, A m} = 0 := by
      exact (ae_iff.mp hgood_subset)
    have hsum := measure_add_measure_compl (μ := (volume : Measure unitInterval)) hUnion_meas
    rw [measure_univ] at hsum
    have hcompl_eq : volume ((⋃ m, A m)ᶜ) = 0 := by
      simpa only [Set.compl_def] using hcompl_zero
    rw [hcompl_eq, add_zero] at hsum
    exact hsum
  have hUnion_sup : volume (⋃ m, A m) = ⨆ m, volume (A m) := hA_mono.measure_iUnion
  have hlt_sup : ENNReal.ofReal (1 - η) < ⨆ m, volume (A m) := by
    rw [← hUnion_sup, hcover_all]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  obtain ⟨m, hm⟩ := lt_iSup_iff.mp hlt_sup
  refine ⟨δm m, hδm_pos m, ?_⟩
  have hAc : volume ((A m)ᶜ) ≤ ENNReal.ofReal η := by
    have hsum := measure_add_measure_compl (μ := (volume : Measure unitInterval)) (hA_meas m)
    rw [measure_univ] at hsum
    have hsum_prod : ENNReal.ofReal (1 - η) + ENNReal.ofReal η = 1 := by
      rw [← ENNReal.ofReal_add (by linarith : 0 ≤ 1 - η) hη.le,
        show 1 - η + η = 1 by ring, ENNReal.ofReal_one]
    have hcancel :
        volume ((A m)ᶜ) + ENNReal.ofReal (1 - η) ≤
          ENNReal.ofReal η + ENNReal.ofReal (1 - η) := by
      calc volume ((A m)ᶜ) + ENNReal.ofReal (1 - η)
          ≤ volume ((A m)ᶜ) + volume (A m) := add_le_add (le_refl _) hm.le
        _ = 1 := by rw [add_comm, hsum]
        _ = ENNReal.ofReal η + ENNReal.ofReal (1 - η) := by rw [add_comm, hsum_prod]
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hcancel
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  have hsub : A m ⊆ X n ⁻¹' pathLoopGood a (δm m) ε := by
    intro ω hω
    exact hω n hn
  have hmapcompl : Q n (pathLoopGood a (δm m) ε)ᶜ =
      volume (X n ⁻¹' (pathLoopGood a (δm m) ε)ᶜ) := by
    rw [← hXlaw' n]
    exact Measure.map_apply (hXm n) (measurableSet_pathLoopGood a (δm m) ε).compl
  calc Q n (pathLoopGood a (δm m) ε)ᶜ
      = volume (X n ⁻¹' (pathLoopGood a (δm m) ε)ᶜ) := hmapcompl
    _ = volume (X n ⁻¹' pathLoopGood a (δm m) ε)ᶜ := by rw [Set.preimage_compl]
    _ ≤ volume ((A m)ᶜ) := measure_mono (Set.compl_subset_compl.mpr hsub)
    _ ≤ ENNReal.ofReal η := hAc

end Helpers

variable {Q : ℕ → Measure (D 1 ℝ)} {Q' : Measure (D 1 ℝ)} [∀ n, IsProbabilityMeasure (Q n)]
  [IsProbabilityMeasure Q']

/-- If the paths converge in law, their looptree distances are asymptotically equicontinuous in
probability. -/
theorem exists_eventually_measure_loopCode_le (hjump : ∀ n, ∀ᵐ f ∂Q n, NoNegJump f)
    (h : TendstoInDistribution (fun _ f => f) atTop (fun f => f) Q Q') {a : ℝ} (ha : 0 ≤ a) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, Q n {f | ∃ x y : I × I, dist x y ≤ δ ∧ ε < |loopCode a f x - loopCode a f y|} ≤
      ENNReal.ofReal η := by
  obtain ⟨δ, hδpos, hδev⟩ :=
    exists_eventually_good_pathLoop_measure hjump h ha (ε := ε / 2) (η := η)
      (by positivity) hη
  refine ⟨δ, hδpos, ?_⟩
  filter_upwards [hδev] with n hn
  have hsub : {f : D 1 ℝ | ∃ x y : I × I, dist x y ≤ δ ∧
      ε < |loopCode a f x - loopCode a f y|} ⊆ (pathLoopGood a δ (ε / 2))ᶜ := by
    intro f hf
    change ¬ f ∈ pathLoopGood a δ (ε / 2)
    intro hgood
    obtain ⟨hfno, hmod⟩ := pathLoopGood_spec ha hδpos hgood
    obtain ⟨x, y, hxy, habs⟩ := hf
    have hx1 : dist x.1 y.1 ≤ δ := (max_le_iff.mp (by rwa [Prod.dist_eq] at hxy)).1
    have hx2 : dist x.2 y.2 ≤ δ := (max_le_iff.mp (by rwa [Prod.dist_eq] at hxy)).2
    have hd1 : pathLoopDist a f x.1 y.1 ≤ ε / 2 := hmod x.1 y.1 hx1
    have hd2 : pathLoopDist a f x.2 y.2 ≤ ε / 2 := hmod x.2 y.2 hx2
    have hdist_eq := pathLoopPseudometric_distance_eq ha hfno
    have hloopx : loopCode a f x = pathLoopDist a f x.1 x.2 := by
      change (pathLoopPseudometric a f).distance x.1 x.2 = pathLoopDist a f x.1 x.2
      rw [hdist_eq]
    have hloopy : loopCode a f y = pathLoopDist a f y.1 y.2 := by
      change (pathLoopPseudometric a f).distance y.1 y.2 = pathLoopDist a f y.1 y.2
      rw [hdist_eq]
    have hdiff : |loopCode a f x - loopCode a f y| ≤ ε := by
      rw [hloopx, hloopy]
      calc |pathLoopDist a f x.1 x.2 - pathLoopDist a f y.1 y.2|
          ≤ pathLoopDist a f x.1 y.1 + pathLoopDist a f x.2 y.2 :=
            abs_pathLoopDist_sub_le ha hfno _ _ _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add hd1 hd2
        _ = ε := by ring
    linarith
  calc Q n {f : D 1 ℝ | ∃ x y : I × I, dist x y ≤ δ ∧
        ε < |loopCode a f x - loopCode a f y|}
      ≤ Q n (pathLoopGood a δ (ε / 2))ᶜ := measure_mono hsub
    _ ≤ ENNReal.ofReal η := hn

/-- If moreover the paths have uniformly many pieces of small oscillation, the labels are asymptotically
equicontinuous in probability. -/
theorem exists_eventually_measure_labels_le (hjump : ∀ n, ∀ᵐ f ∂Q n, NoNegJump f)
    (h : TendstoInDistribution (fun _ f => f) atTop (fun f => f) Q Q') {K : ℝ}
    (hcover : ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ 1 → ∀ m : ℕ, 0 < m →
      Q n {f | ¬ OscCover f r (2 * m + 4)} ≤ ENNReal.ofReal (K / (m * r ^ 2)))
    {a : ℝ} (ha : 0 ≤ a) {L : ℕ → Measure (D 1 ℝ × C(I, ℝ))} (hL : ∀ n, IsLabelledLaw a (Q n) (L n))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, L n {p | ∃ s t : I, dist s t ≤ δ ∧ ε < |p.2 s - p.2 t|} ≤
      ENNReal.ofReal η := by
  classical
  let κ : ∀ n, Kernel (D 1 ℝ) C(I, ℝ) := fun n => (hL n).choose
  have hκ_markov : ∀ n, IsMarkovKernel (κ n) := fun n => (hL n).choose_spec.1
  have hL_eq : ∀ n, L n = Q n ⊗ₘ κ n := fun n => (hL n).choose_spec.2.1
  have hκ_ae : ∀ n, ∀ᵐ f ∂Q n,
      IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (κ n f) ∧
      (∀ t, ∫ z, z t ∂κ n f = 0) ∧
      ∀ s t, ∫ z, z s * z t ∂κ n f = labelCovariance a f s t :=
    fun n => (hL n).choose_spec.2.2
  obtain ⟨A, hA1, GA, hGA_meas, hGA_bound, hGA_good⟩ :=
    exists_cover_good_set hjump hcover (η := η / 3) (by positivity)
  obtain ⟨M, hMpos, hMbound⟩ := chaining_prob_uniform ha hA1 hε
  have hpow_tendsto : Tendsto (fun k : ℕ => M * (2 : ℝ) ^ (-(k : ℝ) / 4)) atTop (𝓝 0) := by
    let r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 4)
    have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hgeom : Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have hfun : (fun k : ℕ => M * (2 : ℝ) ^ (-(k : ℝ) / 4)) = fun k => M * r ^ k := by
      funext k
      congr 1
      dsimp [r]
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-(1 : ℝ) / 4) k]
      congr 1
      ring
    rw [hfun]
    simpa using hgeom.const_mul M
  obtain ⟨k, hk_lt⟩ :=
    (hpow_tendsto.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / 3))).exists
  have hMk_le : M * (2 : ℝ) ^ (-(k : ℝ) / 4) ≤ η / 3 := le_of_lt hk_lt
  obtain ⟨δ, hδpos, hδev⟩ :=
    exists_eventually_good_pathLoop_measure hjump h ha
      (ε := (2 : ℝ)⁻¹ ^ (k + 1)) (η := η / 3)
      (by positivity) (by positivity)
  refine ⟨δ, hδpos, ?_⟩
  filter_upwards [hδev] with n hgood_bound
  have : IsMarkovKernel (κ n) := hκ_markov n
  let Good : Set (D 1 ℝ) := pathLoopGood a δ ((2 : ℝ)⁻¹ ^ (k + 1))
  let T : Set (C(I, ℝ)) := {z | ∃ s t : I, dist s t ≤ δ ∧ ε < |z s - z t|}
  have hT_meas : MeasurableSet T := measurable_labelOsc hδpos
  have hS_eq : {p : D 1 ℝ × C(I, ℝ) |
        ∃ s t : I, dist s t ≤ δ ∧ ε < |p.2 s - p.2 t|} = Set.univ ×ˢ T := by
    ext p
    simp [T]
  have hL_apply : L n {p : D 1 ℝ × C(I, ℝ) |
        ∃ s t : I, dist s t ≤ δ ∧ ε < |p.2 s - p.2 t|} = ∫⁻ f, κ n f T ∂Q n := by
    rw [hS_eq, hL_eq n]
    rw [Measure.compProd_apply_prod MeasurableSet.univ hT_meas]
    simp
  let A1 : Set (D 1 ℝ) := Good ∩ GA
  have hA1_meas : MeasurableSet A1 :=
    (measurableSet_pathLoopGood a δ _).inter hGA_meas
  have hA1_le_one : Q n A1 ≤ 1 := by
    calc Q n A1 ≤ Q n Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hA1_compl_le : Q n A1ᶜ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := by
    have hcompl : A1ᶜ = Goodᶜ ∪ GAᶜ := by rw [Set.compl_inter]
    rw [hcompl]
    exact (measure_union_le (μ := Q n) Goodᶜ GAᶜ).trans
      (add_le_add hgood_bound (hGA_bound n))
  let H : Set (D 1 ℝ) := {f |
      IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (κ n f) ∧
      (∀ t, ∫ z, z t ∂κ n f = 0) ∧
      ∀ s t, ∫ z, z s * z t ∂κ n f = labelCovariance a f s t}
  have hpoint : ∀ f ∈ A1, f ∈ H →
      κ n f T ≤ ENNReal.ofReal (M * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
    intro f hfA1 hfH
    have hfGood : f ∈ Good := hfA1.1
    have hfGA : f ∈ GA := hfA1.2
    obtain ⟨hfno, hmod⟩ := pathLoopGood_spec ha hδpos hfGood
    obtain ⟨_, hcov_f⟩ := hGA_good f hfGA
    have hM_bound := hMbound (f := f) (μ := κ n f) hfno hcov_f hfH.1 hfH.2.1 hfH.2.2 k
    refine le_trans (measure_mono ?_) hM_bound
    rintro z ⟨s, t, hst, habs⟩
    have hρ : pathLoopDist a f s t ≤ (2 : ℝ)⁻¹ ^ (k + 1) := hmod s t hst
    have hηpos : 0 < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    obtain ⟨i, j, hle, hgt⟩ :=
      exists_denseTime_pair_of_pathLoop_le ha hfno hηpos hρ habs
    refine ⟨i, j, ?_, hgt⟩
    have hpow_succ : 2 * ((2 : ℝ)⁻¹ ^ (k + 1)) = (2 : ℝ)⁻¹ ^ k := by
      rw [pow_succ]
      field_simp
    rwa [hpow_succ] at hle
  have hInt_good : ∫⁻ f in A1, κ n f T ∂Q n ≤ ENNReal.ofReal (η / 3) := by
    have hpoint_ae : ∀ᵐ f ∂Q n, f ∈ A1 →
        κ n f T ≤ ENNReal.ofReal (M * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
      filter_upwards [hκ_ae n] with f hfH hfA1
      exact hpoint f hfA1 hfH
    have hmono : ∫⁻ f in A1, κ n f T ∂Q n ≤
        ∫⁻ f in A1, ENNReal.ofReal (M * (2 : ℝ) ^ (-(k : ℝ) / 4)) ∂Q n := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hpoint_ae, ae_restrict_mem hA1_meas] with f hf hmem
      exact hf hmem
    calc ∫⁻ f in A1, κ n f T ∂Q n
        ≤ ∫⁻ f in A1, ENNReal.ofReal (M * (2 : ℝ) ^ (-(k : ℝ) / 4)) ∂Q n := hmono
      _ = ENNReal.ofReal (M * (2 : ℝ) ^ (-(k : ℝ) / 4)) * Q n A1 := by
            rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (M * (2 : ℝ) ^ (-(k : ℝ) / 4)) * 1 := by
            gcongr
      _ = ENNReal.ofReal (M * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by rw [mul_one]
      _ ≤ ENNReal.ofReal (η / 3) := ENNReal.ofReal_le_ofReal hMk_le
  have hInt_bad : ∫⁻ f in A1ᶜ, κ n f T ∂Q n ≤
      ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := by
    have hle1 : ∫⁻ f in A1ᶜ, κ n f T ∂Q n ≤ ∫⁻ f in A1ᶜ, (1 : ENNReal) ∂Q n := by
      apply lintegral_mono
      intro f
      calc κ n f T ≤ κ n f Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    calc ∫⁻ f in A1ᶜ, κ n f T ∂Q n
        ≤ ∫⁻ f in A1ᶜ, (1 : ENNReal) ∂Q n := hle1
      _ = Q n A1ᶜ := by rw [setLIntegral_one]
      _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) := hA1_compl_le
  have hInt_total : ∫⁻ f, κ n f T ∂Q n ≤ ENNReal.ofReal η := by
    have hsplit := lintegral_add_compl (μ := Q n) (fun f => κ n f T) hA1_meas
    rw [← hsplit]
    calc ∫⁻ f in A1, κ n f T ∂Q n + ∫⁻ f in A1ᶜ, κ n f T ∂Q n
        ≤ ENNReal.ofReal (η / 3) +
            (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) :=
          add_le_add hInt_good hInt_bad
      _ = ENNReal.ofReal η := by
            have hη3_nonneg : 0 ≤ η / 3 := by positivity
            have hη3_sum : 0 ≤ η / 3 + η / 3 := by positivity
            rw [← ENNReal.ofReal_add hη3_nonneg hη3_nonneg,
              ← ENNReal.ofReal_add hη3_nonneg hη3_sum]
            congr 1
            ring
  calc L n {p : D 1 ℝ × C(I, ℝ) |
        ∃ s t : I, dist s t ≤ δ ∧ ε < |p.2 s - p.2 t|}
      = ∫⁻ f, κ n f T ∂Q n := hL_apply
    _ ≤ ENNReal.ofReal η := hInt_total

end LevyMaps
