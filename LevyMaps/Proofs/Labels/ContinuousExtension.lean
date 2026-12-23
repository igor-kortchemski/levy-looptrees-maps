module

public import LevyMaps.Proofs.Labels.Chaining
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Continuous extension of a Gaussian process

A Gaussian process on a dense sequence of times extends to a continuous process on `[0,1]`, by a measurable
map that does not depend on its covariance.
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory Filter
open scoped unitInterval
open scoped NNReal ENNReal Topology

private noncomputable def approxIndex (u : ℕ → I) (hu : DenseRange u) (t : I) (n : ℕ) : ℕ :=
  Classical.choose (hu.exists_dist_lt t (pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) n))

private lemma approxIndex_dist_lt (u : ℕ → I) (hu : DenseRange u) (t : I) (n : ℕ) :
    dist (u (approxIndex u hu t n)) t < (2 : ℝ)⁻¹ ^ n := by
  have h := Classical.choose_spec (hu.exists_dist_lt t (pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) n))
  rwa [dist_comm] at h

private lemma tendsto_u_approxIndex (u : ℕ → I) (hu : DenseRange u) (t : I) :
    Tendsto (fun n => u (approxIndex u hu t n)) atTop (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => (approxIndex_dist_lt u hu t n).le) ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)

private def uniformlyContinuousAlong (u : ℕ → I) : Set (ℕ → ℝ) :=
  {z | ∀ ε : ℚ, 0 < (ε : ℝ) → ∃ δ : ℚ, 0 < (δ : ℝ) ∧
    ∀ i j : ℕ, dist (u i) (u j) < (δ : ℝ) → |z i - z j| ≤ (ε : ℝ)}

private lemma measurableSet_uniformlyContinuousAlong (u : ℕ → I) :
    MeasurableSet (uniformlyContinuousAlong u) := by
  let S := {q : ℚ // 0 < (q : ℝ)}
  have hEq : uniformlyContinuousAlong u =
      ⋂ ε : S, ⋃ δ : S, ⋂ i : ℕ, ⋂ j : ℕ,
        {z : ℕ → ℝ | dist (u i) (u j) < (δ.1 : ℝ) → |z i - z j| ≤ (ε.1 : ℝ)} := by
    ext z
    simp only [uniformlyContinuousAlong, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hz ε
      obtain ⟨δ, hδ, hle⟩ := hz ε.1 ε.2
      exact ⟨⟨δ, hδ⟩, fun i j => hle i j⟩
    · intro hz ε hε
      obtain ⟨δ, hle⟩ := hz ⟨ε, hε⟩
      exact ⟨δ.1, δ.2, fun i j => hle i j⟩
  rw [hEq]
  refine MeasurableSet.iInter fun ε => MeasurableSet.iUnion fun δ => ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have hmeas : Measurable (fun z : ℕ → ℝ => |z i - z j|) :=
    continuous_abs.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have hset : {z : ℕ → ℝ | dist (u i) (u j) < (δ.1 : ℝ) → |z i - z j| ≤ (ε.1 : ℝ)} =
      if dist (u i) (u j) < (δ.1 : ℝ) then {z : ℕ → ℝ | |z i - z j| ≤ (ε.1 : ℝ)} else univ := by
    by_cases hd : dist (u i) (u j) < (δ.1 : ℝ) <;> simp [hd]
  rw [hset]
  split_ifs with hd
  · exact measurableSet_le hmeas measurable_const
  · exact MeasurableSet.univ

private lemma eq_of_mem_uniformlyContinuousAlong {u : ℕ → I} {z : ℕ → ℝ}
    (hz : z ∈ uniformlyContinuousAlong u) {i j : ℕ} (hij : u i = u j) : z i = z j := by
  have hdist : dist (u i) (u j) = 0 := by rw [hij, dist_self]
  have hle0 : |z i - z j| ≤ 0 := by
    by_contra h
    have hpos : 0 < |z i - z j| := lt_of_not_ge h
    obtain ⟨q, hq0, hqx⟩ := exists_rat_btwn hpos
    obtain ⟨δ, hδ0, hδ⟩ := hz q hq0
    have hlt : dist (u i) (u j) < (δ : ℝ) := by rw [hdist]; exact hδ0
    have hle := hδ i j hlt
    linarith
  have hzero : |z i - z j| = 0 := le_antisymm hle0 (abs_nonneg _)
  have hsub : z i - z j = 0 := abs_eq_zero.mp hzero
  linarith

private lemma uniformContinuous_rangeFactorization {u : ℕ → I} {z : ℕ → ℝ}
    (hz : z ∈ uniformlyContinuousAlong u) :
    UniformContinuous (fun x : Set.range u => z (Function.invFun u x.1)) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (half_pos hε)
  obtain ⟨δ, hδ0, hδ⟩ := hz q hq0
  refine ⟨(δ : ℝ), hδ0, ?_⟩
  intro x y hxy
  let i := Function.invFun u x.1
  let j := Function.invFun u y.1
  have hux : u i = x.1 := Function.invFun_eq x.2
  have huy : u j = y.1 := Function.invFun_eq y.2
  have hxy' : dist x.1 y.1 < (δ : ℝ) := by simpa [Subtype.dist_eq] using hxy
  have hdist : dist (u i) (u j) < (δ : ℝ) := by
    rw [hux, huy]
    exact hxy'
  have hle := hδ i j hdist
  change dist (z i) (z j) < ε
  rw [Real.dist_eq]
  linarith


private noncomputable def continuousExtensionCandidate (u : ℕ → I) (hu : DenseRange u) :
    (ℕ → ℝ) → C(I, ℝ) := by
  classical
  exact fun z =>
    if hz : z ∈ uniformlyContinuousAlong u then
      let f : Set.range u → ℝ := fun x => z (Function.invFun u x.1)
      ⟨hu.extend f, (hu.uniformContinuous_extend (uniformContinuous_rangeFactorization hz)).continuous⟩
    else 0

private lemma continuousExtensionCandidate_eval_of_mem (u : ℕ → I) (hu : DenseRange u)
    {z : ℕ → ℝ} (hz : z ∈ uniformlyContinuousAlong u) (i : ℕ) :
    continuousExtensionCandidate u hu z (u i) = z i := by
  classical
  let f : Set.range u → ℝ := fun x => z (Function.invFun u x.1)
  have hf : UniformContinuous f := uniformContinuous_rangeFactorization hz
  have hval : hu.extend f (u i) = f ⟨u i, mem_range_self i⟩ :=
    hu.extend_of_ind hf ⟨u i, mem_range_self i⟩
  have hinv : u (Function.invFun u (u i)) = u i :=
    Function.invFun_eq (mem_range_self i)
  have hz_eq : z (Function.invFun u (u i)) = z i :=
    eq_of_mem_uniformlyContinuousAlong hz hinv
  simp [continuousExtensionCandidate, hz, hval, f, hz_eq]

private lemma continuousExtensionCandidate_tendsto_of_mem (u : ℕ → I) (hu : DenseRange u)
    {z : ℕ → ℝ} (hz : z ∈ uniformlyContinuousAlong u) (t : I) :
    Tendsto (fun n => z (approxIndex u hu t n)) atTop
      (𝓝 (continuousExtensionCandidate u hu z t)) := by
  classical
  let f : Set.range u → ℝ := fun x => z (Function.invFun u x.1)
  have hf : UniformContinuous f := uniformContinuous_rangeFactorization hz
  have hspec : Tendsto f (comap ((↑) : Set.range u → I) (𝓝 t)) (𝓝 (hu.extend f t)) :=
    hu.extend_spec hf t
  have hseq : Tendsto (fun n => (⟨u (approxIndex u hu t n), mem_range_self _⟩ : Set.range u))
      atTop (comap ((↑) : Set.range u → I) (𝓝 t)) := by
    rw [tendsto_comap_iff]
    simpa [Function.comp_def] using tendsto_u_approxIndex u hu t
  have hcomp : Tendsto (fun n => f ⟨u (approxIndex u hu t n), mem_range_self _⟩)
      atTop (𝓝 (hu.extend f t)) := hspec.comp hseq
  have hval : ∀ n, f ⟨u (approxIndex u hu t n), mem_range_self _⟩ =
      z (approxIndex u hu t n) := by
    intro n
    dsimp [f]
    have hinv : u (Function.invFun u (u (approxIndex u hu t n))) = u (approxIndex u hu t n) :=
      Function.invFun_eq (mem_range_self _)
    exact eq_of_mem_uniformlyContinuousAlong hz hinv
  simpa [continuousExtensionCandidate, hz, hval] using hcomp

private lemma measurable_continuousExtensionCandidate (u : ℕ → I) (hu : DenseRange u) :
    Measurable (continuousExtensionCandidate u hu) := by
  classical
  have hG_meas : MeasurableSet (uniformlyContinuousAlong u) :=
    measurableSet_uniformlyContinuousAlong u
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  let A : ℕ → (ℕ → ℝ) → ℝ := fun n z =>
    if z ∈ uniformlyContinuousAlong u then z (approxIndex u hu t n) else 0
  have hA_meas : ∀ n, Measurable (A n) := by
    intro n
    change Measurable (fun z : ℕ → ℝ =>
      if z ∈ uniformlyContinuousAlong u then z (approxIndex u hu t n) else 0)
    exact Measurable.ite hG_meas (measurable_pi_apply _) measurable_const
  have hA_tendsto : Tendsto A atTop
      (𝓝 (fun z => continuousExtensionCandidate u hu z t)) := by
    rw [tendsto_pi_nhds]
    intro z
    by_cases hz : z ∈ uniformlyContinuousAlong u
    · simpa [A, hz] using continuousExtensionCandidate_tendsto_of_mem u hu hz t
    · have hzero : (fun n => A n z) = fun _ => (0 : ℝ) := by
        funext n
        simp [A, hz]
      rw [hzero]
      simp [continuousExtensionCandidate, hz]
  exact measurable_of_tendsto_metrizable hA_meas hA_tendsto


private lemma exists_delta_rho_le {ρ : I → I → ℝ}
    (hρc : Continuous (Function.uncurry ρ)) (hρd : ∀ s, ρ s s = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : I, dist s t < δ → ρ s t ≤ η := by
  have huc : UniformContinuous (Function.uncurry ρ) :=
    CompactSpace.uniformContinuous_of_continuous hρc
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc η hη
  refine ⟨δ, hδpos, fun s t hst => ?_⟩
  have hts : dist t s < δ := by simpa [dist_comm] using hst
  have hpair : dist ((s, t) : I × I) (s, s) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (by simpa using hδpos) hts
  have hreal : dist (ρ s t) (ρ s s) < η := hδ hpair
  rw [hρd s, Real.dist_eq, sub_zero] at hreal
  exact le_of_lt (abs_lt.mp hreal).2

private lemma kernel_diag_nonneg {c : I → I → ℝ}
    (hc_pos : ∀ (S : Finset I) (w : I → ℝ), 0 ≤ ∑ s ∈ S, ∑ t ∈ S, w s * w t * c s t)
    (s : I) : 0 ≤ c s s := by
  have h := hc_pos {s} (fun _ => 1)
  simpa using h

private lemma quad_form_nonneg {c : I → I → ℝ}
    (hc_symm : ∀ s t, c s t = c t s)
    (hc_pos : ∀ (S : Finset I) (w : I → ℝ), 0 ≤ ∑ s ∈ S, ∑ t ∈ S, w s * w t * c s t)
    (x z y : I) (a : ℝ) :
    0 ≤ (c x x + c z z - 2 * c x z) + 2 * a * (c x y - c z y) + a ^ 2 * c y y := by
  classical
  have hsum2 : ∀ (p q : I), p ≠ q → ∀ f : I → ℝ,
      ∑ s ∈ ({p, q} : Finset I), f s = f p + f q := by
    intro p q hpq f
    rw [Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]
  have hsum3 : ∀ (p q r : I), p ≠ q → p ≠ r → q ≠ r → ∀ f : I → ℝ,
      ∑ s ∈ ({p, q, r} : Finset I), f s = f p + f q + f r := by
    intro p q r hpq hpr hqr f
    rw [show ({p, q, r} : Finset I) = insert p (insert q {r}) from rfl]
    rw [Finset.sum_insert (by simp [hpq, hpr]),
      Finset.sum_insert (by simp [hqr]), Finset.sum_singleton]
    ring
  by_cases hxz : x = z
  · subst z
    have hcy := kernel_diag_nonneg hc_pos y
    have h1 : c x x + c x x - 2 * c x x = 0 := by ring
    have h2 : c x y - c x y = 0 := by ring
    rw [h1, h2]
    have : 0 ≤ a ^ 2 * c y y := mul_nonneg (sq_nonneg a) hcy
    linarith
  by_cases hxy : x = y
  · subst y
    let w : I → ℝ := fun s => if s = x then 1 + a else if s = z then -1 else 0
    have hzx : z ≠ x := fun h => hxz h.symm
    have h := hc_pos {x, z} w
    have hsum : ∑ s ∈ ({x, z} : Finset I), ∑ t ∈ ({x, z} : Finset I), w s * w t * c s t =
        (c x x + c z z - 2 * c x z) + 2 * a * (c x x - c z x) + a ^ 2 * c x x := by
      rw [hsum2 x z hxz (fun s => ∑ t ∈ ({x, z} : Finset I), w s * w t * c s t)]
      rw [hsum2 x z hxz (fun t => w x * w t * c x t),
        hsum2 x z hxz (fun t => w z * w t * c z t)]
      simp [w, hzx, hc_symm x z]
      ring
    rw [hsum] at h
    exact h
  by_cases hyz : y = z
  · subst z
    let w : I → ℝ := fun s => if s = x then 1 else if s = y then -1 + a else 0
    have hyx : y ≠ x := fun h => hxy h.symm
    have h := hc_pos {x, y} w
    have hsum : ∑ s ∈ ({x, y} : Finset I), ∑ t ∈ ({x, y} : Finset I), w s * w t * c s t =
        (c x x + c y y - 2 * c x y) + 2 * a * (c x y - c y y) + a ^ 2 * c y y := by
      rw [hsum2 x y hxy (fun s => ∑ t ∈ ({x, y} : Finset I), w s * w t * c s t)]
      rw [hsum2 x y hxy (fun t => w x * w t * c x t),
        hsum2 x y hxy (fun t => w y * w t * c y t)]
      simp [w, hyx, hc_symm y x]
      ring
    rw [hsum] at h
    exact h
  have hzx : z ≠ x := fun h => hxz h.symm
  have hyx : y ≠ x := fun h => hxy h.symm
  have hzy : z ≠ y := fun h => hyz h.symm
  let w : I → ℝ := fun s =>
    (if s = x then (1 : ℝ) else 0) - (if s = z then 1 else 0) + (if s = y then a else 0)
  have h := hc_pos {x, z, y} w
  have hsum : ∑ s ∈ ({x, z, y} : Finset I), ∑ t ∈ ({x, z, y} : Finset I), w s * w t * c s t =
      (c x x + c z z - 2 * c x z) + 2 * a * (c x y - c z y) + a ^ 2 * c y y := by
    rw [hsum3 x z y hxz hxy hzy (fun s => ∑ t ∈ ({x, z, y} : Finset I), w s * w t * c s t)]
    rw [hsum3 x z y hxz hxy hzy (fun t => w x * w t * c x t),
      hsum3 x z y hxz hxy hzy (fun t => w z * w t * c z t),
      hsum3 x z y hxz hxy hzy (fun t => w y * w t * c y t)]
    simp [w, hxz, hzx, hxy, hyx, hyz, hzy, hc_symm]
    ring
  rw [hsum] at h
  exact h

private lemma sq_le_of_quad_nonneg {A B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a : ℝ, 0 ≤ A + 2 * B * a + C * a ^ 2) : B ^ 2 ≤ A * C := by
  have hA : 0 ≤ A := by simpa using h 0
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hB
      have h1 := h (-(A + 1) / (2 * B))
      have hcalc : A + 2 * B * (-(A + 1) / (2 * B)) + C * (-(A + 1) / (2 * B)) ^ 2 = -1 := by
        rw [← hC0]
        field_simp [hB]
        ring
      linarith
    subst hB0
    rw [← hC0]
    simp
  · have h1 := h (-B / C)
    have hcalc : A + 2 * B * (-B / C) + C * (-B / C) ^ 2 = A - B ^ 2 / C := by
      field_simp [hCpos.ne']
      ring
    rw [hcalc] at h1
    have h2 : 0 ≤ (A - B ^ 2 / C) * C := mul_nonneg h1 hCpos.le
    have h3 : (A - B ^ 2 / C) * C = A * C - B ^ 2 := by
      field_simp [hCpos.ne']
    linarith

private lemma kernel_diff_sq_le {c : I → I → ℝ}
    (hc_symm : ∀ s t, c s t = c t s)
    (hc_pos : ∀ (S : Finset I) (w : I → ℝ), 0 ≤ ∑ s ∈ S, ∑ t ∈ S, w s * w t * c s t)
    (x z y : I) :
    (c x y - c z y) ^ 2 ≤ (c x x + c z z - 2 * c x z) * c y y := by
  have hC := kernel_diag_nonneg hc_pos y
  refine sq_le_of_quad_nonneg hC ?_
  intro a
  simpa [mul_comm, mul_left_comm, mul_assoc] using quad_form_nonneg hc_symm hc_pos x z y a

private lemma kernel_diff_abs_le {c : I → I → ℝ}
    (hc_symm : ∀ s t, c s t = c t s)
    (hc_pos : ∀ (S : Finset I) (w : I → ℝ), 0 ≤ ∑ s ∈ S, ∑ t ∈ S, w s * w t * c s t)
    (x z y : I) :
    |c x y - c z y| ≤ Real.sqrt (c x x + c z z - 2 * c x z) * Real.sqrt (c y y) := by
  have hA : 0 ≤ c x x + c z z - 2 * c x z := by
    simpa using quad_form_nonneg hc_symm hc_pos x z y 0
  have hsq := kernel_diff_sq_le hc_symm hc_pos x z y
  have h1 : |c x y - c z y| ≤ Real.sqrt ((c x x + c z z - 2 * c x z) * c y y) :=
    Real.abs_le_sqrt hsq
  rwa [Real.sqrt_mul hA] at h1

private lemma kernel_diff_abs_le_rho {c ρ : I → I → ℝ}
    (hc_symm : ∀ s t, c s t = c t s)
    (hc_pos : ∀ (S : Finset I) (w : I → ℝ), 0 ≤ ∑ s ∈ S, ∑ t ∈ S, w s * w t * c s t)
    (hinc : ∀ s t, c s s + c t t - 2 * c s t ≤ ρ s t)
    (x z y : I) :
    |c x y - c z y| ≤ Real.sqrt (ρ x z) * Real.sqrt (c y y) := by
  have h1 := kernel_diff_abs_le hc_symm hc_pos x z y
  have hA : 0 ≤ c x x + c z z - 2 * c x z := by
    simpa using quad_form_nonneg hc_symm hc_pos x z y 0
  have hle : Real.sqrt (c x x + c z z - 2 * c x z) ≤ Real.sqrt (ρ x z) :=
    Real.sqrt_le_sqrt (hinc x z)
  exact h1.trans (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))

private lemma tendsto_kernel {c ρ : I → I → ℝ}
    (hc_symm : ∀ s t, c s t = c t s)
    (hc_pos : ∀ (S : Finset I) (w : I → ℝ), 0 ≤ ∑ s ∈ S, ∑ t ∈ S, w s * w t * c s t)
    (hρc : Continuous (Function.uncurry ρ)) (hρd : ∀ s, ρ s s = 0)
    (hρ_symm : ∀ s t, ρ s t = ρ t s) (hρ_tri : ∀ s t r, ρ s r ≤ ρ s t + ρ t r)
    (hinc : ∀ s t, c s s + c t t - 2 * c s t ≤ ρ s t)
    {x y : ℕ → I} {t s : I} (hx : Tendsto x atTop (𝓝 t)) (hy : Tendsto y atTop (𝓝 s)) :
    Tendsto (fun n => c (x n) (y n)) atTop (𝓝 (c t s)) := by
  have hρ_nonneg : ∀ a b, 0 ≤ ρ a b := by
    intro a b
    have h0 := hρ_tri a b a
    have hsym := hρ_symm a b
    have hda := hρd a
    linarith
  have hρx : Tendsto (fun n => ρ (x n) t) atTop (𝓝 0) := by
    have hpair : Tendsto (fun n => (x n, t)) atTop (𝓝 (t, t)) :=
      hx.prodMk_nhds tendsto_const_nhds
    have := (hρc.tendsto (t, t)).comp hpair
    simpa [Function.comp_def, Function.uncurry, hρd t] using this
  have hρy : Tendsto (fun n => ρ (y n) s) atTop (𝓝 0) := by
    have hpair : Tendsto (fun n => (y n, s)) atTop (𝓝 (s, s)) :=
      hy.prodMk_nhds tendsto_const_nhds
    have := (hρc.tendsto (s, s)).comp hpair
    simpa [Function.comp_def, Function.uncurry, hρd s] using this
  have hy_diag : Tendsto (fun n => c (y n) (y n)) atTop (𝓝 (c s s)) := by
    have hdiff_le : ∀ n, |c (y n) (y n) - c s s| ≤
        ρ (y n) s + 2 * (Real.sqrt (ρ (y n) s) * Real.sqrt (c s s)) := by
      intro n
      have hdiff := kernel_diff_abs_le_rho hc_symm hc_pos hinc (y n) s s
      have hA_nonneg : 0 ≤ c (y n) (y n) + c s s - 2 * c (y n) s := by
        simpa using quad_form_nonneg hc_symm hc_pos (y n) s s 0
      calc
        |c (y n) (y n) - c s s|
          = |((c (y n) (y n) + c s s - 2 * c (y n) s) +
              2 * (c (y n) s - c s s))| := by ring_nf
        _ ≤ |(c (y n) (y n) + c s s - 2 * c (y n) s)| + |2 * (c (y n) s - c s s)| :=
            abs_add_le _ _
        _ = (c (y n) (y n) + c s s - 2 * c (y n) s) + 2 * |c (y n) s - c s s| := by
            rw [abs_of_nonneg hA_nonneg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ ρ (y n) s + 2 * (Real.sqrt (ρ (y n) s) * Real.sqrt (c s s)) :=
            add_le_add (hinc (y n) s) (mul_le_mul_of_nonneg_left hdiff (by norm_num))
    have hRHS : Tendsto (fun n => ρ (y n) s +
        2 * (Real.sqrt (ρ (y n) s) * Real.sqrt (c s s))) atTop (𝓝 0) := by
      have h1 := hρy
      have h2 := hρy.sqrt.mul_const (Real.sqrt (c s s))
      have h3 := h2.const_mul 2
      simpa using h1.add h3
    have hdist : Tendsto (fun n => |c (y n) (y n) - c s s|) atTop (𝓝 0) :=
      squeeze_zero (fun n => abs_nonneg _) hdiff_le hRHS
    rw [tendsto_iff_dist_tendsto_zero]
    simpa [Real.dist_eq] using hdist
  have hdist : Tendsto (fun n => |c (x n) (y n) - c t s|) atTop (𝓝 0) := by
    have hdiff_le : ∀ n, |c (x n) (y n) - c t s| ≤
        Real.sqrt (ρ (x n) t) * Real.sqrt (c (y n) (y n)) +
          Real.sqrt (ρ (y n) s) * Real.sqrt (c t t) := by
      intro n
      have h1 := kernel_diff_abs_le_rho hc_symm hc_pos hinc (x n) t (y n)
      have h2 := kernel_diff_abs_le_rho hc_symm hc_pos hinc (y n) s t
      have h2' : |c t (y n) - c t s| ≤ Real.sqrt (ρ (y n) s) * Real.sqrt (c t t) := by
        rw [← hc_symm (y n) t, ← hc_symm s t]
        exact h2
      calc
        |c (x n) (y n) - c t s|
          = |(c (x n) (y n) - c t (y n)) + (c t (y n) - c t s)| := by ring_nf
        _ ≤ |c (x n) (y n) - c t (y n)| + |c t (y n) - c t s| := abs_add_le _ _
        _ ≤ Real.sqrt (ρ (x n) t) * Real.sqrt (c (y n) (y n)) +
              Real.sqrt (ρ (y n) s) * Real.sqrt (c t t) := add_le_add h1 h2'
    have hterm1 : Tendsto (fun n => Real.sqrt (ρ (x n) t) * Real.sqrt (c (y n) (y n)))
        atTop (𝓝 0) := by
      have h1 := hρx.sqrt
      have h2 := hy_diag.sqrt
      simpa using h1.mul h2
    have hterm2 : Tendsto (fun n => Real.sqrt (ρ (y n) s) * Real.sqrt (c t t))
        atTop (𝓝 0) := by
      have h1 := hρy.sqrt
      simpa using h1.mul_const (Real.sqrt (c t t))
    have hRHS : Tendsto (fun n => Real.sqrt (ρ (x n) t) * Real.sqrt (c (y n) (y n)) +
        Real.sqrt (ρ (y n) s) * Real.sqrt (c t t)) atTop (𝓝 0) := by
      simpa using hterm1.add hterm2
    exact squeeze_zero (fun n => abs_nonneg _) hdiff_le hRHS
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Real.dist_eq] using hdist


private lemma ae_mem_uniformlyContinuousAlong (u : ℕ → I) (_hu : DenseRange u)
    (c ρ : I → I → ℝ) (A B : ℝ)
    (_hc_symm : ∀ s t, c s t = c t s)
    (_hc_pos : ∀ (S : Finset I) (w : I → ℝ), 0 ≤ ∑ s ∈ S, ∑ t ∈ S, w s * w t * c s t)
    (hρ_cont : Continuous (Function.uncurry ρ))
    (hρ_diag : ∀ s, ρ s s = 0)
    (hρ_symm : ∀ s t, ρ s t = ρ t s)
    (hρ_tri : ∀ s t r, ρ s r ≤ ρ s t + ρ t r)
    (hcov : ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧ ∃ C : Fin m → Set I,
      (⋃ i, C i) = univ ∧ ∀ i, ∀ s ∈ C i, ∀ t ∈ C i, ρ s t ≤ B * (2 : ℝ)⁻¹ ^ k)
    (hinc : ∀ s t, c s s + c t t - 2 * c s t ≤ ρ s t)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (i : ℕ) (z : ℕ → ℝ) => z i) μ)
    (hmean : ∀ i, ∫ z, z i ∂μ = 0)
    (hcov_int : ∀ i j, ∫ z, z i * z j ∂μ = c (u i) (u j)) :
    ∀ᵐ z ∂μ, z ∈ uniformlyContinuousAlong u := by
  classical
  let ρu : ℕ → ℕ → ℝ := fun i j => ρ (u i) (u j)
  have hρu_diag : ∀ i, ρu i i = 0 := fun i => by simp [ρu, hρ_diag]
  have hρu_symm : ∀ i j, ρu i j = ρu j i := fun i j => by simp [ρu, hρ_symm]
  have hρu_tri : ∀ i j l, ρu i l ≤ ρu i j + ρu j l := fun i j l => hρ_tri _ _ _
  have hcov_u : ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
      ∃ C : Fin m → Set ℕ, (⋃ i, C i) = univ ∧
        ∀ i, ∀ s ∈ C i, ∀ t ∈ C i, ρu s t ≤ B * (2 : ℝ)⁻¹ ^ k := by
    intro k
    obtain ⟨m, hm, C, hCuniv, hCdiam⟩ := hcov k
    refine ⟨m, hm, fun i => u ⁻¹' C i, ?_, ?_⟩
    · ext s
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      have hs : u s ∈ ⋃ i, C i := by rw [hCuniv]; exact Set.mem_univ _
      exact Set.mem_iUnion.mp hs
    · intro i s hs t ht
      exact hCdiam i (u s) hs (u t) ht
  have hinc_law : ∀ i j : ℕ, ∃ w : ℝ≥0, (w : ℝ) ≤ ρu i j ∧
      μ.map (fun z : ℕ → ℝ => z i - z j) = gaussianReal 0 w := by
    intro i j
    have hi : HasGaussianLaw (fun z : ℕ → ℝ => z i) μ := hGP.hasGaussianLaw_eval i
    have hj : HasGaussianLaw (fun z : ℕ → ℝ => z j) μ := hGP.hasGaussianLaw_eval j
    have hsub : HasGaussianLaw (fun z : ℕ → ℝ => z i - z j) μ :=
      (hGP.hasGaussianLaw_prodMk (s := i) (t := j)).fun_sub
    have hint : ∫ z, (z i - z j) ∂μ = 0 := by
      rw [integral_sub hi.integrable hj.integrable, hmean i, hmean j, sub_self]
    have hcov_ij : covariance (fun z : ℕ → ℝ => z i) (fun z => z j) μ =
        c (u i) (u j) := by
      rw [covariance_eq_sub hi.memLp_two hj.memLp_two]
      simp only [Pi.mul_apply]
      rw [hcov_int, hmean i, hmean j]
      ring
    have hvar_i : variance (fun z : ℕ → ℝ => z i) μ = c (u i) (u i) := by
      rw [← covariance_self hi.aemeasurable]
      rw [covariance_eq_sub hi.memLp_two hi.memLp_two]
      simp only [Pi.mul_apply]
      rw [hcov_int, hmean i]
      ring
    have hvar_j : variance (fun z : ℕ → ℝ => z j) μ = c (u j) (u j) := by
      rw [← covariance_self hj.aemeasurable]
      rw [covariance_eq_sub hj.memLp_two hj.memLp_two]
      simp only [Pi.mul_apply]
      rw [hcov_int, hmean j]
      ring
    have hvar_sub : variance (fun z : ℕ → ℝ => z i - z j) μ =
        c (u i) (u i) + c (u j) (u j) - 2 * c (u i) (u j) := by
      rw [variance_fun_sub hi.memLp_two hj.memLp_two, hvar_i, hvar_j, hcov_ij]
      ring
    have hnonneg : 0 ≤ c (u i) (u i) + c (u j) (u j) - 2 * c (u i) (u j) := by
      rw [← hvar_sub]
      exact variance_nonneg _ _
    let w : ℝ≥0 := ⟨c (u i) (u i) + c (u j) (u j) - 2 * c (u i) (u j), hnonneg⟩
    refine ⟨w, ?_, ?_⟩
    · show c (u i) (u i) + c (u j) (u j) - 2 * c (u i) (u j) ≤ ρu i j
      exact hinc (u i) (u j)
    · rw [hsub.map_eq_gaussianReal, hint]
      have hw : (variance (fun z : ℕ → ℝ => z i - z j) μ).toNNReal = w := by
        apply NNReal.coe_inj.mp
        rw [hvar_sub, Real.coe_toNNReal', max_eq_left hnonneg]
        rfl
      rw [hw]
  obtain ⟨K, hKpos, hK⟩ := exists_lintegral_iSup_increment_le A B
  have hW_bound : ∀ k : ℕ,
      ∫⁻ z, (⨆ (i : ℕ) (j : ℕ) (_ : ρu i j ≤ (2 : ℝ)⁻¹ ^ k),
        ENNReal.ofReal |z i - z j|) ∂μ ≤
        ENNReal.ofReal (K * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
    intro k
    exact hK ρu hρu_diag hρu_symm hρu_tri hcov_u μ (fun (i : ℕ) (z : ℕ → ℝ) => z i)
      (fun i => measurable_pi_apply i) (fun i j => hinc_law i j) k
  let W : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun k z =>
    ⨆ (i : ℕ) (j : ℕ) (_ : ρu i j ≤ (2 : ℝ)⁻¹ ^ k), ENNReal.ofReal |z i - z j|
  have hW_meas : ∀ k, Measurable (W k) := by
    intro k
    have hterm : ∀ i j : ℕ, Measurable (fun z : ℕ → ℝ =>
        ⨆ (_ : ρu i j ≤ (2 : ℝ)⁻¹ ^ k), ENNReal.ofReal |z i - z j|) := by
      intro i j
      by_cases hij : ρu i j ≤ (2 : ℝ)⁻¹ ^ k
      · have hij' : ρu i j ≤ (2 ^ k)⁻¹ := by simpa using hij
        have hfun : (fun z : ℕ → ℝ =>
            ⨆ (_ : ρu i j ≤ (2 : ℝ)⁻¹ ^ k), ENNReal.ofReal |z i - z j|) =
            fun z => ENNReal.ofReal |z i - z j| := by
          funext z; simp [hij']
        rw [hfun]
        exact ENNReal.measurable_ofReal.comp
          (continuous_abs.measurable.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))
      · have hij' : ¬ ρu i j ≤ (2 ^ k)⁻¹ := by simpa using hij
        have hfun : (fun z : ℕ → ℝ =>
            ⨆ (_ : ρu i j ≤ (2 : ℝ)⁻¹ ^ k), ENNReal.ofReal |z i - z j|) = fun _ => 0 := by
          funext z; simp [hij']
        rw [hfun]
        exact measurable_const
    change Measurable (fun z : ℕ → ℝ => ⨆ (i : ℕ), ⨆ (j : ℕ), ⨆ (_ : ρu i j ≤ (2 : ℝ)⁻¹ ^ k),
      ENNReal.ofReal |z i - z j|)
    exact Measurable.iSup fun i => Measurable.iSup fun j => hterm i j
  let Ssum : (ℕ → ℝ) → ℝ≥0∞ := fun z => ∑' k, W k z
  have hS_meas : Measurable Ssum := Measurable.tsum hW_meas
  have hsum_real : Summable (fun k : ℕ => K * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
    have hr : (2 : ℝ) ^ (-(1 : ℝ) / 4) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by norm_num)
    have hrnonneg : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 4) :=
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    have hgeom : Summable (fun k : ℕ => ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k) :=
      summable_geometric_of_lt_one hrnonneg hr
    refine (hgeom.mul_left K).congr ?_
    intro k
    have hpow : (2 : ℝ) ^ (-(k : ℝ) / 4) = ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-(1 : ℝ) / 4) k]
      congr 1
      ring
    rw [hpow]
  have hS_fin : ∫⁻ z, Ssum z ∂μ < ∞ := by
    dsimp [Ssum]
    calc
      ∫⁻ z, ∑' k, W k z ∂μ = ∑' k, ∫⁻ z, W k z ∂μ :=
        lintegral_tsum (fun k => (hW_meas k).aemeasurable)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (K * (2 : ℝ) ^ (-(k : ℝ) / 4)) :=
        ENNReal.tsum_le_tsum hW_bound
      _ = ENNReal.ofReal (∑' k : ℕ, K * (2 : ℝ) ^ (-(k : ℝ) / 4)) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun k => mul_nonneg hKpos.le (Real.rpow_nonneg (by norm_num) _)) hsum_real).symm
      _ < ∞ := ENNReal.ofReal_lt_top
  have hS_ae_lt_top : ∀ᵐ z ∂μ, Ssum z < ∞ := ae_lt_top hS_meas hS_fin.ne
  have hW_tendsto : ∀ᵐ z ∂μ, Tendsto (fun k => W k z) atTop (𝓝 0) := by
    filter_upwards [hS_ae_lt_top] with z hz
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_of_lt hz)
  filter_upwards [hW_tendsto] with z hWz
  intro ε hε
  have hε' : 0 < (ε : ℝ) := hε
  have hεpos_enn : 0 < ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_pos.mpr hε'
  obtain ⟨k, hk⟩ := (hWz.eventually (Iio_mem_nhds hεpos_enn)).exists
  have hηpos : 0 < (2 : ℝ)⁻¹ ^ k := pow_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) k
  obtain ⟨δr, hδr_pos, hδr⟩ := exists_delta_rho_le hρ_cont hρ_diag hηpos
  obtain ⟨δq, hδq_pos, hδq_lt⟩ := exists_rat_btwn hδr_pos
  refine ⟨δq, hδq_pos, ?_⟩
  intro i j hij
  have hρle : ρu i j ≤ (2 : ℝ)⁻¹ ^ k :=
    hδr (u i) (u j) (lt_trans hij hδq_lt)
  have hleW : ENNReal.ofReal |z i - z j| ≤ W k z := by
    dsimp [W]
    refine le_trans ?_ (le_iSup (fun i' : ℕ => ⨆ (j' : ℕ) (_ : ρu i' j' ≤ (2 : ℝ)⁻¹ ^ k),
      ENNReal.ofReal |z i' - z j'|) i)
    refine le_trans ?_ (le_iSup (fun j' : ℕ => ⨆ (_ : ρu i j' ≤ (2 : ℝ)⁻¹ ^ k),
      ENNReal.ofReal |z i - z j'|) j)
    exact le_iSup (fun _ : ρu i j ≤ (2 : ℝ)⁻¹ ^ k => ENNReal.ofReal |z i - z j|) hρle
  have hlt : ENNReal.ofReal |z i - z j| < ENNReal.ofReal (ε : ℝ) := lt_of_le_of_lt hleW hk
  have habs : |z i - z j| < (ε : ℝ) := (ENNReal.ofReal_lt_ofReal_iff hε').mp hlt
  exact le_of_lt habs


private lemma clm_pi_apply_eq_sum {S : Finset I} (L : StrongDual ℝ ((t : S) → ℝ))
    (v : (t : S) → ℝ) :
    L v = ∑ t : S, L (Pi.single t (1 : ℝ)) * v t := by
  classical
  conv_lhs => rw [pi_eq_sum_univ' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul]
  simp [mul_comm]

private lemma map_eq_gaussianReal_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {v : ℝ≥0}
    (hX : ∀ n, HasGaussianLaw (X n) μ)
    (hmean : ∀ n, ∫ ω, X n ω ∂μ = 0)
    (hvar : Tendsto (fun n => variance (X n) μ) atTop (𝓝 (v : ℝ)))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    μ.map Y = gaussianReal 0 v := by
  have hY_ae : AEMeasurable Y μ :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hX n).aemeasurable) hlim
  apply Measure.ext_of_charFun
  funext t
  have hleft : charFun (μ.map Y) t = ∫ ω, Complex.exp (t * Y ω * Complex.I) ∂μ := by
    rw [charFun_apply_real]
    have hcont : Continuous (fun x : ℝ => Complex.exp (t * x * Complex.I)) := by fun_prop
    exact integral_map hY_ae hcont.aestronglyMeasurable
  rw [hleft]
  have hchar_eq (n : ℕ) :
      ∫ ω, Complex.exp (t * X n ω * Complex.I) ∂μ =
        Complex.exp ((-(t ^ 2 * variance (X n) μ / 2) : ℝ) : ℂ) := by
    have hcharX : charFun (μ.map (X n)) t = ∫ ω, Complex.exp (t * X n ω * Complex.I) ∂μ := by
      rw [charFun_apply_real]
      have hcont : Continuous (fun x : ℝ => Complex.exp (t * x * Complex.I)) := by fun_prop
      exact integral_map (hX n).aemeasurable hcont.aestronglyMeasurable
    rw [← hcharX, (hX n).charFun_map_eq t]
    have hint : ∫ ω, inner ℝ t (X n ω) ∂μ = 0 := by
      simp only [Real.inner_apply]
      rw [integral_const_mul]
      simp [hmean n]
    have hvart : variance (fun ω => inner ℝ t (X n ω)) μ =
        t ^ 2 * variance (X n) μ := by
      simp only [Real.inner_apply]
      exact variance_const_mul t (X n) μ
    rw [hint, hvart]
    congr 1
    push_cast
    ring
  have hF_meas : ∀ n, AEStronglyMeasurable (fun ω => Complex.exp (t * X n ω * Complex.I)) μ := by
    intro n
    have hcont : Continuous (fun x : ℝ => Complex.exp (t * x * Complex.I)) := by fun_prop
    exact hcont.comp_aestronglyMeasurable (hX n).aemeasurable.aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ ω ∂μ, ‖Complex.exp (t * X n ω * Complex.I)‖ ≤ (1 : ℝ) := by
    intro n
    filter_upwards with ω
    rw [show (↑t * ↑(X n ω) * Complex.I : ℂ) = ((t * X n ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hlim_exp : ∀ᵐ ω ∂μ,
      Tendsto (fun n => Complex.exp (t * X n ω * Complex.I)) atTop
        (𝓝 (Complex.exp (t * Y ω * Complex.I))) := by
    filter_upwards [hlim] with ω hω
    have hcont : Continuous (fun x : ℝ => Complex.exp (t * x * Complex.I)) := by fun_prop
    exact (hcont.tendsto (Y ω)).comp hω
  have hdom := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n ω => Complex.exp (t * X n ω * Complex.I))
    (f := fun ω => Complex.exp (t * Y ω * Complex.I))
    (bound := fun _ => 1) hF_meas (integrable_const 1) hbound hlim_exp
  have hvar_limit : Tendsto (fun n => Complex.exp ((-(t ^ 2 * variance (X n) μ / 2) : ℝ) : ℂ))
      atTop (𝓝 (Complex.exp ((-(t ^ 2 * (v : ℝ) / 2) : ℝ) : ℂ))) := by
    have hcont : Continuous (fun x : ℝ => Complex.exp ((-(t ^ 2 * x / 2) : ℝ) : ℂ)) := by fun_prop
    exact (hcont.tendsto (v : ℝ)).comp hvar
  have hlim1 : Tendsto (fun n => ∫ ω, Complex.exp (t * X n ω * Complex.I) ∂μ)
      atTop (𝓝 (Complex.exp ((-(t ^ 2 * (v : ℝ) / 2) : ℝ) : ℂ))) :=
    hvar_limit.congr' (Eventually.of_forall fun n => (hchar_eq n).symm)
  have hval : ∫ ω, Complex.exp (t * Y ω * Complex.I) ∂μ =
      Complex.exp ((-(t ^ 2 * (v : ℝ) / 2) : ℝ) : ℂ) :=
    tendsto_nhds_unique hdom hlim1
  rw [hval, charFun_gaussianReal]
  congr 1
  push_cast
  ring

private lemma hasGaussianLaw_linearForm (S : Finset I)
    (L : StrongDual ℝ ((t : S) → ℝ))
    {μ : Measure (ℕ → ℝ)}
    (hGP : IsGaussianProcess (fun (i : ℕ) (z : ℕ → ℝ) => z i) μ)
    (w : I → ℕ) :
    HasGaussianLaw (fun z : ℕ → ℝ => L (S.restrict (fun t => z (w t)))) μ := by
  classical
  have hY : IsGaussianProcess
      (fun _ : Unit => fun z : ℕ → ℝ => L (S.restrict (fun t => z (w t)))) μ := by
    refine hGP.of_isGaussianProcess ?_
    intro _
    let T : Finset ℕ := S.image (fun t : I => w t)
    let φ : ((i : T) → ℝ) →L[ℝ] ((t : S) → ℝ) :=
      ContinuousLinearMap.pi fun t : S =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => ℝ)
          ⟨w t.1, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩⟩
    refine ⟨T, L.comp φ, ?_⟩
    intro z
    simp [φ, Finset.restrict_def]
  simpa using hY.hasGaussianLaw_eval ()

private lemma integral_linearForm_eq_zero {S : Finset I}
    (L : StrongDual ℝ ((t : S) → ℝ)) (w : I → ℕ)
    {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (i : ℕ) (z : ℕ → ℝ) => z i) μ)
    (hmean : ∀ i, ∫ z, z i ∂μ = 0) :
    ∫ z, L (S.restrict (fun t => z (w t))) ∂μ = 0 := by
  classical
  have hfun : (fun z : ℕ → ℝ => L (S.restrict (fun t => z (w t)))) =
      fun z => ∑ t : S, L (Pi.single t (1 : ℝ)) * z (w t.1) := by
    funext z
    rw [clm_pi_apply_eq_sum]
    rfl
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_eq_zero fun t _ => ?_
    rw [integral_const_mul, hmean]
    simp
  · intro t _
    exact (hGP.hasGaussianLaw_eval (w t.1)).integrable.const_mul _

private lemma variance_linearForm_eq (u : ℕ → I) {S : Finset I}
    (L : StrongDual ℝ ((t : S) → ℝ)) (w : I → ℕ) (c : I → I → ℝ)
    {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (i : ℕ) (z : ℕ → ℝ) => z i) μ)
    (hmean : ∀ i, ∫ z, z i ∂μ = 0)
    (hcov_int : ∀ i j, ∫ z, z i * z j ∂μ = c (u i) (u j)) :
    variance (fun z : ℕ → ℝ => L (S.restrict (fun t => z (w t)))) μ =
      ∑ t : S, ∑ s : S,
        L (Pi.single t (1 : ℝ)) * L (Pi.single s (1 : ℝ)) * c (u (w t.1)) (u (w s.1)) := by
  classical
  let a : S → ℝ := fun t => L (Pi.single t (1 : ℝ))
  let Z : S → (ℕ → ℝ) → ℝ := fun t z => a t * z (w t.1)
  have hfun : (fun z : ℕ → ℝ => L (S.restrict (fun t => z (w t)))) =
      fun z => ∑ t : S, Z t z := by
    funext z
    rw [clm_pi_apply_eq_sum]
    rfl
  rw [hfun]
  have hmem : ∀ t : S, MemLp (Z t) 2 μ := by
    intro t
    exact (hGP.hasGaussianLaw_eval (w t.1)).memLp_two.const_mul (a t)
  rw [variance_fun_sum hmem]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  change covariance (fun z => a t * z (w t.1)) (fun z => a s * z (w s.1)) μ = _
  rw [covariance_const_mul_left, covariance_const_mul_right]
  have hcov_eval : covariance (fun z : ℕ → ℝ => z (w t.1)) (fun z => z (w s.1)) μ =
      c (u (w t.1)) (u (w s.1)) := by
    rw [covariance_eq_sub (hGP.hasGaussianLaw_eval (w t.1)).memLp_two
      (hGP.hasGaussianLaw_eval (w s.1)).memLp_two]
    simp only [Pi.mul_apply]
    rw [hcov_int, hmean, hmean]
    ring
  rw [hcov_eval]
  ring


private lemma law_linearForm_continuousExtension (u : ℕ → I) (hu : DenseRange u)
    (c ρ : I → I → ℝ)
    (hc_symm : ∀ s t, c s t = c t s)
    (hc_pos : ∀ (S : Finset I) (w : I → ℝ), 0 ≤ ∑ s ∈ S, ∑ t ∈ S, w s * w t * c s t)
    (hρ_cont : Continuous (Function.uncurry ρ))
    (hρ_diag : ∀ s, ρ s s = 0)
    (hρ_symm : ∀ s t, ρ s t = ρ t s)
    (hρ_tri : ∀ s t r, ρ s r ≤ ρ s t + ρ t r)
    (hinc : ∀ s t, c s s + c t t - 2 * c s t ≤ ρ s t)
    {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (i : ℕ) (z : ℕ → ℝ) => z i) μ)
    (hmean : ∀ i, ∫ z, z i ∂μ = 0)
    (hcov_int : ∀ i j, ∫ z, z i * z j ∂μ = c (u i) (u j))
    (hG_ae : ∀ᵐ z ∂μ, z ∈ uniformlyContinuousAlong u)
    {S : Finset I} (L : StrongDual ℝ ((t : S) → ℝ)) :
    ∃ v : ℝ≥0, (v : ℝ) =
        ∑ t : S, ∑ s : S, L (Pi.single t (1 : ℝ)) * L (Pi.single s (1 : ℝ)) * c t s ∧
      μ.map (fun z : ℕ → ℝ =>
        L (S.restrict (fun t => continuousExtensionCandidate u hu z t))) = gaussianReal 0 v := by
  classical
  let e := continuousExtensionCandidate u hu
  let a : S → ℝ := fun t => L (Pi.single t (1 : ℝ))
  let X : ℕ → (ℕ → ℝ) → ℝ := fun n z =>
    L (S.restrict (fun t => z (approxIndex u hu t n)))
  let Y : (ℕ → ℝ) → ℝ := fun z => L (S.restrict (fun t => e z t))
  let V : ℝ := ∑ t : S, ∑ s : S, a t * a s * c t s
  have hX_law : ∀ n, HasGaussianLaw (X n) μ := by
    intro n
    exact hasGaussianLaw_linearForm S L hGP (fun t => approxIndex u hu t n)
  have hX_mean : ∀ n, ∫ z, X n z ∂μ = 0 := by
    intro n
    exact integral_linearForm_eq_zero L (fun t => approxIndex u hu t n) hGP hmean
  have hX_var : ∀ n, variance (X n) μ =
      ∑ t : S, ∑ s : S,
        a t * a s * c (u (approxIndex u hu t n)) (u (approxIndex u hu s n)) := by
    intro n
    exact variance_linearForm_eq u L (fun t => approxIndex u hu t n) c hGP hmean hcov_int
  have hvar_tend : Tendsto (fun n => variance (X n) μ) atTop (𝓝 V) := by
    have hsum_tend : Tendsto (fun n => ∑ t : S, ∑ s : S,
        a t * a s * c (u (approxIndex u hu t n)) (u (approxIndex u hu s n)))
        atTop (𝓝 V) := by
      refine tendsto_finsetSum (Finset.univ : Finset S) fun t _ => ?_
      refine tendsto_finsetSum (Finset.univ : Finset S) fun s _ => ?_
      have hc_tend := tendsto_kernel hc_symm hc_pos hρ_cont hρ_diag hρ_symm hρ_tri hinc
        (tendsto_u_approxIndex u hu t.1) (tendsto_u_approxIndex u hu s.1)
      exact hc_tend.const_mul (a t * a s)
    exact (tendsto_congr' (Eventually.of_forall fun n => hX_var n)).mpr hsum_tend
  have hV_nonneg : 0 ≤ V :=
    ge_of_tendsto' hvar_tend (fun n => variance_nonneg (X n) μ)
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun n => X n z) atTop (𝓝 (Y z)) := by
    filter_upwards [hG_ae] with z hz
    have hvec : Tendsto (fun n => S.restrict (fun t => z (approxIndex u hu t n))) atTop
        (𝓝 (S.restrict (fun t => e z t))) := by
      rw [tendsto_pi_nhds]
      intro t
      exact continuousExtensionCandidate_tendsto_of_mem u hu hz t.1
    have hcomp : Tendsto (fun n => L (S.restrict (fun t => z (approxIndex u hu t n)))) atTop
        (𝓝 (L (S.restrict (fun t => e z t)))) :=
      (L.continuous.tendsto _).comp hvec
    simpa [X, Y] using hcomp
  have hmap := map_eq_gaussianReal_of_tendsto hX_law hX_mean hvar_tend hlim
    (v := ⟨V, hV_nonneg⟩)
  refine ⟨⟨V, hV_nonneg⟩, rfl, ?_⟩
  simpa [Y, e] using hmap


private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simp only [integral_id_gaussianReal] at h
  simpa using h

/-- Let `u` be a dense sequence in `[0,1]`. There is a measurable map from sequences to continuous functions
such that, for every covariance `c` whose increments are bounded by a continuous pseudo-distance with at
most `A 8^k` covering sets of diameter `B 2^{-k}`, the image of a centred Gaussian sequence with covariance
`c (u i) (u j)` is a centred Gaussian process on `[0,1]` with covariance `c`. -/
theorem exists_measurable_continuousExtension (u : ℕ → I) (hu : DenseRange u) :
    ∃ e : (ℕ → ℝ) → C(I, ℝ), Measurable e ∧
      ∀ (c ρ : I → I → ℝ) (A B : ℝ), (∀ s t, c s t = c t s) →
        (∀ (S : Finset I) (w : I → ℝ), 0 ≤ ∑ s ∈ S, ∑ t ∈ S, w s * w t * c s t) →
        Continuous (Function.uncurry ρ) → (∀ s, ρ s s = 0) → (∀ s t, ρ s t = ρ t s) →
        (∀ s t r, ρ s r ≤ ρ s t + ρ t r) →
        (∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧ ∃ C : Fin m → Set I, (⋃ i, C i) = univ ∧
          ∀ i, ∀ s ∈ C i, ∀ t ∈ C i, ρ s t ≤ B * (2 : ℝ)⁻¹ ^ k) →
        (∀ s t, c s s + c t t - 2 * c s t ≤ ρ s t) →
        ∀ (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ],
          IsGaussianProcess (fun (i : ℕ) (z : ℕ → ℝ) => z i) μ → (∀ i, ∫ z, z i ∂μ = 0) →
          (∀ i j, ∫ z, z i * z j ∂μ = c (u i) (u j)) →
          IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (μ.map e) ∧
            (∀ t, ∫ z, z t ∂μ.map e = 0) ∧ ∀ s t, ∫ z, z s * z t ∂μ.map e = c s t := by
  classical
  let e : (ℕ → ℝ) → C(I, ℝ) := continuousExtensionCandidate u hu
  have he : Measurable e := measurable_continuousExtensionCandidate u hu
  refine ⟨e, he, ?_⟩
  intro c ρ A B hc_symm hc_pos hρ_cont hρ_diag hρ_symm hρ_tri hcov hinc μ _ hGP hmean hcov_int
  have hG_ae : ∀ᵐ z ∂μ, z ∈ uniformlyContinuousAlong u :=
    ae_mem_uniformlyContinuousAlong u hu c ρ A B hc_symm hc_pos hρ_cont hρ_diag hρ_symm hρ_tri
      hcov hinc μ hGP hmean hcov_int
  have hIsGauss_S : ∀ S : Finset I,
      IsGaussian (μ.map (fun z : ℕ → ℝ => S.restrict (fun t => e z t))) := by
    intro S
    have hW_meas : Measurable (fun z : ℕ → ℝ => S.restrict (fun t => e z t)) := by
      rw [measurable_pi_iff]
      intro t
      simpa [Finset.restrict_def, Function.comp_def] using
        (ContinuousMap.measurable_eval t.1).comp he
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    obtain ⟨v, _, hlaw⟩ := law_linearForm_continuousExtension u hu c ρ hc_symm hc_pos
      hρ_cont hρ_diag hρ_symm hρ_tri hinc hGP hmean hcov_int hG_ae L
    refine ⟨0, v, ?_⟩
    rw [Measure.map_map L.continuous.measurable hW_meas]
    simpa [Function.comp_def] using hlaw
  have hProcess : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (μ.map e) := by
    refine ⟨fun S => ?_⟩
    let F : C(I, ℝ) → ((t : S) → ℝ) := fun f => S.restrict (fun t => f t)
    have hF_meas : Measurable F := by
      rw [measurable_pi_iff]
      intro t
      simpa [F, Finset.restrict_def] using ContinuousMap.measurable_eval t.1
    have hmapFS : (μ.map e).map F =
        μ.map (fun z : ℕ → ℝ => S.restrict (fun t => e z t)) := by
      rw [Measure.map_map hF_meas he]
      rfl
    change HasGaussianLaw F (μ.map e)
    refine { aemeasurable := hF_meas.aemeasurable, isGaussian_map := ?_ }
    rw [hmapFS]
    exact hIsGauss_S S
  have hlaw_eval : ∀ t : I, ∃ v : ℝ≥0, (v : ℝ) = c t t ∧
      μ.map (fun z : ℕ → ℝ => e z t) = gaussianReal 0 v := by
    intro t
    let S : Finset I := {t}
    let j : S := ⟨t, Finset.mem_singleton_self t⟩
    let L : StrongDual ℝ ((s : S) → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) j
    obtain ⟨v, hv, hlaw⟩ := law_linearForm_continuousExtension u hu c ρ hc_symm hc_pos
      hρ_cont hρ_diag hρ_symm hρ_tri hinc hGP hmean hcov_int hG_ae (S := S) L
    refine ⟨v, ?_, ?_⟩
    · rw [hv]
      have hsubsingleton : ∀ u : S, u = j := by
        intro u
        apply Subtype.ext
        have hu : u.1 ∈ ({t} : Finset I) := by simpa only [S] using u.2
        have hut : u.1 = t := Finset.mem_singleton.mp hu
        simpa [j] using hut
      have hdj : (default : S) = j := hsubsingleton default
      simp [L, j, hdj]
    · have hfun : (fun z : ℕ → ℝ => L (S.restrict (fun s => e z s))) =
          fun z : ℕ → ℝ => e z t := by
        funext z
        simp [S, j, L, Finset.restrict_def]
      rwa [hfun] at hlaw
  have hmean_eval : ∀ t : I, ∫ z : ℕ → ℝ, e z t ∂μ = 0 := by
    intro t
    obtain ⟨v, _, hlaw⟩ := hlaw_eval t
    have hX_meas : Measurable (fun z : ℕ → ℝ => e z t) := by
      simpa [e, Function.comp_def] using (ContinuousMap.measurable_eval t).comp he
    have hint_gauss : ∫ x : ℝ, x ∂(gaussianReal 0 v) = 0 := by
      simp
    calc
      ∫ z, e z t ∂μ = ∫ x, x ∂(μ.map (fun z => e z t)) :=
        (integral_map hX_meas.aemeasurable
          (measurable_id.aestronglyMeasurable)).symm
      _ = 0 := by rw [hlaw, hint_gauss]
  have hsq_eval : ∀ t : I, ∫ z : ℕ → ℝ, (e z t) ^ 2 ∂μ = c t t := by
    intro t
    obtain ⟨v, hv, hlaw⟩ := hlaw_eval t
    have hX_meas : Measurable (fun z : ℕ → ℝ => e z t) := by
      simpa [e, Function.comp_def] using (ContinuousMap.measurable_eval t).comp he
    have hcont_sq : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
    calc
      ∫ z, (e z t) ^ 2 ∂μ = ∫ x, x ^ 2 ∂(μ.map (fun z => e z t)) :=
        (integral_map hX_meas.aemeasurable hcont_sq.aestronglyMeasurable).symm
      _ = ∫ x, x ^ 2 ∂(gaussianReal 0 v) := by rw [hlaw]
      _ = (v : ℝ) := integral_sq_gaussianReal_zero v
      _ = c t t := hv
  have hlaw_sum : ∀ s t : I, s ≠ t → ∃ v : ℝ≥0,
      (v : ℝ) = c s s + 2 * c s t + c t t ∧
      μ.map (fun z : ℕ → ℝ => e z s + e z t) = gaussianReal 0 v := by
    intro s t hst
    let S : Finset I := {s, t}
    let js : S := ⟨s, by simp [S]⟩
    let jt : S := ⟨t, by simp [S]⟩
    let L : StrongDual ℝ ((u : S) → ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) js) +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) jt)
    have hjsjt : js ≠ jt := fun h => hst (congrArg Subtype.val h)
    have huniv : (Finset.univ : Finset S) = {js, jt} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hu := u.2
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h
      · left
        exact Subtype.ext h
      · right
        exact Subtype.ext h
    have hsumS : ∀ f : S → ℝ, ∑ j : S, f j = f js + f jt := by
      intro f
      rw [huniv, Finset.sum_insert (by simp [hjsjt]), Finset.sum_singleton]
    obtain ⟨v, hv, hlaw⟩ := law_linearForm_continuousExtension u hu c ρ hc_symm hc_pos
      hρ_cont hρ_diag hρ_symm hρ_tri hinc hGP hmean hcov_int hG_ae (S := S) L
    have hLjs : L (Pi.single js (1 : ℝ)) = 1 := by
      simp [L, hjsjt]
    have hLjt : L (Pi.single jt (1 : ℝ)) = 1 := by
      simp [L, hjsjt.symm]
    refine ⟨v, ?_, ?_⟩
    · rw [hv]
      rw [hsumS (fun j => ∑ k : S, L (Pi.single j (1 : ℝ)) * L (Pi.single k (1 : ℝ)) * c j k)]
      rw [hsumS (fun k => L (Pi.single js (1 : ℝ)) * L (Pi.single k (1 : ℝ)) * c js k),
        hsumS (fun k => L (Pi.single jt (1 : ℝ)) * L (Pi.single k (1 : ℝ)) * c jt k)]
      simp [hLjs, hLjt, js, jt]
      rw [hc_symm t s]
      ring
    · have hfun : (fun z : ℕ → ℝ => L (S.restrict (fun u => e z u))) =
          fun z : ℕ → ℝ => e z s + e z t := by
        funext z
        simp [L, js, jt, Finset.restrict_def]
      rwa [hfun] at hlaw
  have hcov_eval : ∀ s t : I, ∫ z : ℕ → ℝ, e z s * e z t ∂μ = c s t := by
    intro s t
    by_cases hst : s = t
    · subst t
      simpa [sq] using hsq_eval s
    · obtain ⟨v, hv, hlaw_sum'⟩ := hlaw_sum s t hst
      obtain ⟨vs, _, hlaw_s⟩ := hlaw_eval s
      obtain ⟨vt, _, hlaw_t⟩ := hlaw_eval t
      have hmeas_s : Measurable (fun z : ℕ → ℝ => e z s) := by
        simpa [e, Function.comp_def] using (ContinuousMap.measurable_eval s).comp he
      have hmeas_t : Measurable (fun z : ℕ → ℝ => e z t) := by
        simpa [e, Function.comp_def] using (ContinuousMap.measurable_eval t).comp he
      have hmeas_sum : Measurable (fun z : ℕ → ℝ => e z s + e z t) := hmeas_s.add hmeas_t
      have hmem_of_law : ∀ (f : (ℕ → ℝ) → ℝ) (w : ℝ≥0), Measurable f →
          μ.map f = gaussianReal 0 w → MemLp f 2 μ := by
        intro f w hf hlawf
        have hg : MemLp (id : ℝ → ℝ) 2 (μ.map f) := by
          rw [hlawf]
          exact IsGaussian.memLp_two_id
        exact (memLp_map_measure_iff hg.aestronglyMeasurable hf.aemeasurable).mp hg
      have hmems : MemLp (fun z : ℕ → ℝ => e z s) 2 μ :=
        hmem_of_law _ vs hmeas_s hlaw_s
      have hmemt : MemLp (fun z : ℕ → ℝ => e z t) 2 μ :=
        hmem_of_law _ vt hmeas_t hlaw_t
      have hsq_s : Integrable (fun z : ℕ → ℝ => (e z s) ^ 2) μ := hmems.integrable_sq
      have hsq_t : Integrable (fun z : ℕ → ℝ => (e z t) ^ 2) μ := hmemt.integrable_sq
      have hmul_int : Integrable (fun z : ℕ → ℝ => e z s * e z t) μ :=
        hmems.integrable_mul hmemt
      have h2mul : Integrable (fun z : ℕ → ℝ => 2 * (e z s * e z t)) μ :=
        hmul_int.const_mul 2
      have hcont_sq : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
      have hsq_sum : ∫ z : ℕ → ℝ, (e z s + e z t) ^ 2 ∂μ = (v : ℝ) := by
        calc
          ∫ z, (e z s + e z t) ^ 2 ∂μ =
              ∫ x, x ^ 2 ∂(μ.map (fun z => e z s + e z t)) :=
            (integral_map hmeas_sum.aemeasurable hcont_sq.aestronglyMeasurable).symm
          _ = ∫ x, x ^ 2 ∂(gaussianReal 0 v) := by rw [hlaw_sum']
          _ = (v : ℝ) := integral_sq_gaussianReal_zero v
      have hexpand : ∫ z, (e z s + e z t) ^ 2 ∂μ =
          (∫ z, (e z s) ^ 2 ∂μ) + 2 * (∫ z, e z s * e z t ∂μ) +
            (∫ z, (e z t) ^ 2 ∂μ) := by
        have hpoint : (fun z : ℕ → ℝ => (e z s + e z t) ^ 2) =
            fun z => (e z s) ^ 2 + 2 * (e z s * e z t) + (e z t) ^ 2 := by
          funext z
          ring
        rw [hpoint]
        rw [integral_add]
        · rw [integral_add]
          · rw [integral_const_mul]
          · exact hsq_s
          · exact h2mul
        · exact hsq_s.add h2mul
        · exact hsq_t
      have hcross : ∫ z : ℕ → ℝ, e z s * e z t ∂μ = c s t := by
        have h1 := hsq_sum
        rw [hexpand, hsq_eval s, hsq_eval t] at h1
        have h2 := hv
        linarith
      exact hcross
  have h_mean : ∀ t : I, ∫ z : C(I, ℝ), z t ∂μ.map e = 0 := by
    intro t
    have hcont : Continuous (fun f : C(I, ℝ) => f t) := by fun_prop
    calc
      ∫ f, f t ∂μ.map e = ∫ z, e z t ∂μ := by
        rw [integral_map he.aemeasurable hcont.aestronglyMeasurable]
      _ = 0 := hmean_eval t
  have h_cov : ∀ s t : I, ∫ z : C(I, ℝ), z s * z t ∂μ.map e = c s t := by
    intro s t
    have hcont : Continuous (fun f : C(I, ℝ) => f s * f t) := by fun_prop
    calc
      ∫ f, f s * f t ∂μ.map e = ∫ z, e z s * e z t ∂μ := by
        rw [integral_map he.aemeasurable hcont.aestronglyMeasurable]
      _ = c s t := hcov_eval s t
  exact ⟨hProcess, h_mean, h_cov⟩

end LevyMaps
