module

public import LevyMaps.Proofs.Labels.SpineModel

/-!
# Variances of the model of the labels along a spine

The increments of the labels built from Brownian motions have the variances of the labels of the looptree.
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory Filter Topology

namespace SpineLoops

variable {ι : Type*} (S : SpineLoops ι)

open scoped Classical

/-! ### Second moments of the model -/

private instance spineVarianceModelPIsProbability (ι : Type*) : IsProbabilityMeasure (modelP ι) :=
  modelP_isProbability ι

private lemma modelB_memLp_two (k : Option (ι × Bool)) (t : NNReal) :
    MemLp (fun ω => modelB ω k t) 2 (modelP ι) :=
  ((modelB_preBrownian (ι := ι) k).isGaussianProcess.hasGaussianLaw_eval t).memLp_two

private lemma modelB_cov_eq (k l : Option (ι × Bool)) (s t : NNReal) :
    cov[fun ω => modelB ω k s, fun ω => modelB ω l t; modelP ι] =
      if k = l then min (s : ℝ) (t : ℝ) else 0 := by
  by_cases hkl : k = l
  · subst l
    simpa [NNReal.coe_min] using
      (modelB_preBrownian (ι := ι) k).covariance_fun_eval s t
  · have hind := ((modelB_indep (ι := ι)).indepFun hkl).comp
      (measurable_pi_apply s) (measurable_pi_apply t)
    have hzero : cov[fun ω => modelB ω k s, fun ω => modelB ω l t; modelP ι] = 0 := by
      simpa [Function.comp_def] using
        hind.covariance_eq_zero (modelB_memLp_two k s) (modelB_memLp_two l t)
    simpa [hkl] using hzero

private lemma integral_sq_eq_cov_of_mean_zero {X : ModelSpace ι → ℝ}
    (h0 : ∫ ω, X ω ∂(modelP ι) = 0) :
    ∫ ω, X ω ^ 2 ∂(modelP ι) = cov[X, X; modelP ι] := by
  rw [covariance]
  simp only [h0, sub_zero]
  congr with ω
  ring

private lemma integral_sq_add_of_cov_zero {X Y : ModelSpace ι → ℝ}
    (hX : MemLp X 2 (modelP ι)) (hY : MemLp Y 2 (modelP ι))
    (hX0 : ∫ ω, X ω ∂(modelP ι) = 0) (hY0 : ∫ ω, Y ω ∂(modelP ι) = 0)
    (hcov : cov[X, Y; modelP ι] = 0) :
    ∫ ω, (X ω + Y ω) ^ 2 ∂(modelP ι) =
      ∫ ω, X ω ^ 2 ∂(modelP ι) + ∫ ω, Y ω ^ 2 ∂(modelP ι) := by
  have hmean : ∫ ω, (X ω + Y ω) ∂(modelP ι) = 0 := by
    rw [integral_add (hX.integrable one_le_two) (hY.integrable one_le_two), hX0, hY0,
      add_zero]
  have hXc : cov[X, X; modelP ι] = ∫ ω, X ω ^ 2 ∂(modelP ι) :=
    (integral_sq_eq_cov_of_mean_zero hX0).symm
  have hYc : cov[Y, Y; modelP ι] = ∫ ω, Y ω ^ 2 ∂(modelP ι) :=
    (integral_sq_eq_cov_of_mean_zero hY0).symm
  rw [integral_sq_eq_cov_of_mean_zero hmean]
  change cov[X + Y, X + Y; modelP ι] =
    ∫ ω, X ω ^ 2 ∂(modelP ι) + ∫ ω, Y ω ^ 2 ∂(modelP ι)
  rw [covariance_add_left hX hY (hX.add hY),
    covariance_add_right hX hX hY, covariance_add_right hY hX hY,
    covariance_comm Y X, hcov, hXc, hYc]
  ring

private lemma integral_sq_const_mul (c : ℝ) (X : ModelSpace ι → ℝ) :
    ∫ ω, (c * X ω) ^ 2 ∂(modelP ι) = c ^ 2 * ∫ ω, X ω ^ 2 ∂(modelP ι) := by
  simp_rw [mul_pow]
  rw [integral_const_mul]

private lemma modelB_sub_integral_zero (k : Option (ι × Bool)) (s t : NNReal) :
    ∫ ω, (modelB ω k t - modelB ω k s) ∂(modelP ι) = 0 := by
  rw [integral_sub (modelB_integrable k t) (modelB_integrable k s),
    modelB_integral_zero, modelB_integral_zero, sub_zero]

private lemma integral_sq_modelB_sub (k : Option (ι × Bool)) {s t : NNReal} (hst : s ≤ t) :
    ∫ ω, (modelB ω k t - modelB ω k s) ^ 2 ∂(modelP ι) =
      (t : ℝ) - (s : ℝ) := by
  rw [integral_sq_eq_cov_of_mean_zero (modelB_sub_integral_zero k s t)]
  rw [covariance_fun_sub_fun_sub (modelB_memLp_two k t) (modelB_memLp_two k s)
    (modelB_memLp_two k t) (modelB_memLp_two k s)]
  simp only [modelB_cov_eq, ite_true, min_self]
  have hst' : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  rw [min_eq_left hst', min_eq_right hst']
  ring

private lemma covariance_bridge_noise (k : Option (ι × Bool)) (l : NNReal)
    (hl : (l : ℝ) ≠ 0) {u v : NNReal} (hu : u ≤ l) (hv : v ≤ l) :
    cov[fun ω => modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l,
      fun ω => modelB ω k v - ((v : ℝ) / (l : ℝ)) * modelB ω k l;
      modelP ι] =
      min (u : ℝ) (v : ℝ) - (u : ℝ) * (v : ℝ) / (l : ℝ) := by
  rw [covariance_fun_sub_fun_sub (modelB_memLp_two k u)
    ((modelB_memLp_two k l).const_mul ((u : ℝ) / (l : ℝ)))
    (modelB_memLp_two k v)
    ((modelB_memLp_two k l).const_mul ((v : ℝ) / (l : ℝ)))]
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    (modelB_preBrownian (ι := ι) k).covariance_fun_eval, NNReal.coe_min]
  have hu' : (u : ℝ) ≤ (l : ℝ) := by exact_mod_cast hu
  have hv' : (v : ℝ) ≤ (l : ℝ) := by exact_mod_cast hv
  simp only [min_eq_left hu', min_eq_right hv', min_self]
  field_simp [hl]
  ring

private lemma bridge_noise_integral_zero (k : Option (ι × Bool)) (l u : NNReal) :
    ∫ ω, (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l) ∂(modelP ι) = 0 := by
  rw [integral_sub (modelB_integrable k u)
    ((modelB_integrable k l).const_mul ((u : ℝ) / (l : ℝ))),
    modelB_integral_zero, integral_const_mul, modelB_integral_zero]
  simp

private lemma bridge_noise_memLp (k : Option (ι × Bool)) (l u : NNReal) :
    MemLp (fun ω => modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l) 2 (modelP ι) :=
  (modelB_memLp_two k u).sub ((modelB_memLp_two k l).const_mul _)

private lemma integral_sq_bridge_noise (k : Option (ι × Bool)) (l : NNReal)
    (hl : (l : ℝ) ≠ 0) {u : NNReal} (hu : u ≤ l) :
    ∫ ω, (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l) ^ 2 ∂(modelP ι) =
      (u : ℝ) - (u : ℝ) ^ 2 / (l : ℝ) := by
  rw [integral_sq_eq_cov_of_mean_zero (bridge_noise_integral_zero k l u),
    covariance_bridge_noise k l hl hu hu]
  simp only [min_self]
  ring

private lemma integral_sq_bridge_noise_sub (k : Option (ι × Bool)) (l : NNReal)
    (hl : (l : ℝ) ≠ 0) {u v : NNReal} (hu : u ≤ l) (hv : v ≤ l) :
    ∫ ω, ((modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l) -
      (modelB ω k v - ((v : ℝ) / (l : ℝ)) * modelB ω k l)) ^ 2 ∂(modelP ι) =
      |(u : ℝ) - (v : ℝ)| - ((u : ℝ) - (v : ℝ)) ^ 2 / (l : ℝ) := by
  let X : NNReal → ModelSpace ι → ℝ := fun t ω =>
    modelB ω k t - ((t : ℝ) / (l : ℝ)) * modelB ω k l
  have hXmem : ∀ t, MemLp (X t) 2 (modelP ι) := fun t => bridge_noise_memLp k l t
  have hX0 : ∀ t, ∫ ω, X t ω ∂(modelP ι) = 0 := fun t => bridge_noise_integral_zero k l t
  have hmean : ∫ ω, (X u ω - X v ω) ∂(modelP ι) = 0 := by
    rw [integral_sub ((hXmem u).integrable one_le_two) ((hXmem v).integrable one_le_two),
      hX0 u, hX0 v, sub_self]
  change ∫ ω, (X u ω - X v ω) ^ 2 ∂(modelP ι) = _
  rw [integral_sq_eq_cov_of_mean_zero hmean]
  rw [covariance_fun_sub_fun_sub (hXmem u) (hXmem v) (hXmem u) (hXmem v)]
  have hcovEq : ∀ t s : NNReal, t ≤ l → s ≤ l →
      cov[X t, X s; modelP ι] =
        min (t : ℝ) (s : ℝ) - (t : ℝ) * (s : ℝ) / (l : ℝ) :=
    fun t s ht hs => covariance_bridge_noise k l hl ht hs
  rw [hcovEq u u hu hu, hcovEq u v hu hv, hcovEq v u hv hu, hcovEq v v hv hv]
  simp only [min_self]
  rcases le_total (u : ℝ) (v : ℝ) with huv | hvu
  · rw [min_eq_left huv, min_eq_right huv, abs_of_nonpos (sub_nonpos.mpr huv)]
    field_simp [hl]
    ring
  · rw [min_eq_right hvu, min_eq_left hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]
    field_simp [hl]
    ring

private lemma cov_increment_eq_zero {k l : Option (ι × Bool)} {a b c e : NNReal}
    (hab : a ≤ b) (hce : c ≤ e) (hdisj : k ≠ l ∨ b ≤ c ∨ e ≤ a) :
    cov[fun ω => modelB ω k b - modelB ω k a,
      fun ω => modelB ω l e - modelB ω l c; modelP ι] = 0 := by
  rw [covariance_fun_sub_fun_sub (modelB_memLp_two k b) (modelB_memLp_two k a)
    (modelB_memLp_two l e) (modelB_memLp_two l c)]
  simp only [modelB_cov_eq]
  by_cases hkl : k = l
  · subst l
    simp only [ite_true]
    rcases hdisj with hne | hbc | hea
    · exact (hne rfl).elim
    · have hba : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      have hbc' : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast hbc
      have hce' : (c : ℝ) ≤ (e : ℝ) := by exact_mod_cast hce
      rw [min_eq_left (hba.trans (hbc'.trans hce')), min_eq_left (hbc'.trans hce'),
        min_eq_left (hba.trans hbc'), min_eq_left hbc']
      ring
    · have hba : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
      have hce' : (c : ℝ) ≤ (e : ℝ) := by exact_mod_cast hce
      have hea' : (e : ℝ) ≤ (a : ℝ) := by exact_mod_cast hea
      rw [min_eq_right (hea'.trans hba), min_eq_right (hce'.trans (hea'.trans hba)),
        min_eq_right hea', min_eq_right (hce'.trans hea')]
      ring
  · simp [hkl]

private lemma cov_increment_bridge_noise_eq_zero {k l : Option (ι × Bool)} (hkl : k ≠ l)
    (a b u m : NNReal) :
    cov[fun ω => modelB ω k b - modelB ω k a,
      fun ω => modelB ω l u - ((u : ℝ) / (m : ℝ)) * modelB ω l m; modelP ι] = 0 := by
  rw [covariance_fun_sub_fun_sub (modelB_memLp_two k b) (modelB_memLp_two k a)
    (modelB_memLp_two l u) ((modelB_memLp_two l m).const_mul ((u : ℝ) / (m : ℝ)))]
  simp [modelB_cov_eq, hkl, covariance_const_mul_right]

private lemma cov_bridge_noise_eq_zero_of_driver_ne {k l : Option (ι × Bool)} (hkl : k ≠ l)
    (u v m n : NNReal) :
    cov[fun ω => modelB ω k u - ((u : ℝ) / (m : ℝ)) * modelB ω k m,
      fun ω => modelB ω l v - ((v : ℝ) / (n : ℝ)) * modelB ω l n; modelP ι] = 0 := by
  rw [covariance_fun_sub_fun_sub (modelB_memLp_two k u)
    ((modelB_memLp_two k m).const_mul ((u : ℝ) / (m : ℝ)))
    (modelB_memLp_two l v)
    ((modelB_memLp_two l n).const_mul ((v : ℝ) / (n : ℝ)))]
  simp [modelB_cov_eq, hkl, covariance_const_mul_left, covariance_const_mul_right]


/-! ### Elementary position, trunk and algebraic identities -/

private lemma alg_same_side_var {l o u u' v : ℝ} (hl : l ≠ 0) (hlo : l + o ≠ 0)
    (hv : (u - u') ^ 2 = v ^ 2) :
    (u / l - u' / l) ^ 2 * (l * o / (l + o)) + (v - v ^ 2 / l) =
      v - v ^ 2 / (l + o) := by
  rw [← hv]
  field_simp [hl, hlo]
  ring

private lemma alg_loop_noise_var {l o u : ℝ} (hl : l ≠ 0) (hlo : l + o ≠ 0) :
    (u / l) ^ 2 * (l * o / (l + o)) + (u - u ^ 2 / l) =
      u - u ^ 2 / (l + o) := by
  field_simp [hl, hlo]
  ring

private lemma alg_bridge_right_var {w z u : ℝ} (hw : w ≠ 0) (hx : w + z ≠ 0) :
    (1 - u / w) ^ 2 * (w * z / (w + z)) + (u - u ^ 2 / w) =
      (w - u) - (w - u) ^ 2 / (w + z) := by
  field_simp [hw, hx]
  ring

private lemma alg_bridge_left_var {w z u : ℝ} (hz : z ≠ 0) (hx : w + z ≠ 0) :
    (1 - u / z) ^ 2 * (w * z / (w + z)) + (u - u ^ 2 / z) =
      (w + u) - (w + u) ^ 2 / (w + z) := by
  field_simp [hz, hx]
  ring

private lemma alg_cross_var {w z u y : ℝ} (hw : w ≠ 0) (hz : z ≠ 0) (hx : w + z ≠ 0) :
    (u / w - y / z) ^ 2 * (w * z / (w + z)) + (u - u ^ 2 / w) +
      (y - y ^ 2 / z) = (u + y) - (u + y) ^ 2 / (w + z) := by
  field_simp [hw, hz, hx]
  ring

private lemma trunk_inr (i : ι) (y : ℝ) :
    S.trunk (Sum.inr (i, y)) = S.trunk (Sum.inl (S.c i)) := rfl

private lemma trunk_inl_mem_gap {h : ℝ} {i : ι}
    (hs : h ∈ Ioo (S.c i) (S.c i + S.w i)) :
    S.trunk (Sum.inl h) = S.trunk (Sum.inl (S.c i)) := by
  have hset : Icc 0 h \ S.gaps = Icc 0 (S.c i) \ S.gaps := by
    ext x
    constructor
    · rintro ⟨⟨hx0, hxh⟩, hxng⟩
      refine ⟨⟨hx0, ?_⟩, hxng⟩
      by_contra hnot
      have hxgt : S.c i < x := lt_of_not_ge hnot
      have hxi : x ∈ Ioo (S.c i) (S.c i + S.w i) :=
        ⟨hxgt, lt_of_le_of_lt hxh hs.2⟩
      exact hxng (mem_iUnion.mpr ⟨i, hxi⟩)
    · rintro ⟨⟨hx0, hxc⟩, hxng⟩
      exact ⟨⟨hx0, le_trans hxc hs.1.le⟩, hxng⟩
  change volume.real (Icc 0 h \ S.gaps) = volume.real (Icc 0 (S.c i) \ S.gaps)
  rw [hset]

private lemma trunk_sub_trunk {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    S.trunk (Sum.inl b) - S.trunk (Sum.inl a) = volume.real (Ioc a b \ S.gaps) := by
  have h := volumeReal_Icc_inter_sub_eq ha hab S.gapsᶜ (S.gaps_open.measurableSet.compl)
  simpa [Set.sdiff_eq, trunk] using h

private lemma position_inr_self (i : ι) (y : ℝ) :
    S.position i (Sum.inr (i, y)) = S.w i + y := by
  simp [position]

private lemma position_inr_of_ne {i r : ι} (hr : r ≠ i) (y : ℝ) :
    S.position r (Sum.inr (i, y)) = S.position r (Sum.inl (S.c i)) := by
  simp [position, hr]

private lemma position_inl_mem_gap_of_ne {h : ℝ} {i r : ι}
    (hs : h ∈ Ioo (S.c i) (S.c i + S.w i)) (hr : r ≠ i) :
    S.position r (Sum.inl h) = S.position r (Sum.inl (S.c i)) := by
  have hset : Icc 0 h ∩ Ioo (S.c r) (S.c r + S.w r) =
      Icc 0 (S.c i) ∩ Ioo (S.c r) (S.c r + S.w r) := by
    ext x
    constructor
    · rintro ⟨⟨hx0, hxh⟩, hxr⟩
      refine ⟨⟨hx0, ?_⟩, hxr⟩
      by_contra hnot
      have hxgt : S.c i < x := lt_of_not_ge hnot
      have hxi : x ∈ Ioo (S.c i) (S.c i + S.w i) :=
        ⟨hxgt, lt_of_le_of_lt hxh hs.2⟩
      exact (Set.disjoint_left.mp (S.disjoint (Ne.symm hr)) hxi) hxr
    · rintro ⟨⟨hx0, hxc⟩, hxr⟩
      exact ⟨⟨hx0, le_trans hxc hs.1.le⟩, hxr⟩
  dsimp [position]
  rw [hset]

private lemma position_inl_mem_gap_self {h : ℝ} {i : ι}
    (hs : h ∈ Ioo (S.c i) (S.c i + S.w i)) :
    S.position i (Sum.inl h) = S.w i - (h - S.c i) := by
  have hset : Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i) = Ioc (S.c i) h := by
    ext x
    constructor
    · rintro ⟨⟨hx0, hxh⟩, hxi⟩
      exact ⟨hxi.1, hxh⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨⟨le_trans (S.c_nonneg i) hx1.le, hx2⟩, ⟨hx1, lt_of_le_of_lt hx2 hs.2⟩⟩
  dsimp [position]
  rw [hset, Real.volume_real_Ioc_of_le hs.1.le]

private lemma position_inl_eq_w_of_le {h : ℝ} {r : ι} (hle : h ≤ S.c r) :
    S.position r (Sum.inl h) = S.w r := by
  have hempty : Icc 0 h ∩ Ioo (S.c r) (S.c r + S.w r) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hxh⟩, hxr, _⟩
    linarith [hle]
  dsimp [position]
  rw [hempty]
  simp

private lemma position_inl_eq_zero_of_end_le {h : ℝ} {r : ι}
    (hge : S.c r + S.w r ≤ h) :
    S.position r (Sum.inl h) = 0 := by
  have hset : Icc 0 h ∩ Ioo (S.c r) (S.c r + S.w r) =
      Ioo (S.c r) (S.c r + S.w r) := by
    ext x
    constructor
    · rintro ⟨_, hx⟩
      exact hx
    · intro hx
      exact ⟨⟨le_trans (S.c_nonneg r) hx.1.le, le_trans hx.2.le hge⟩, hx⟩
  have hw : S.c r ≤ S.c r + S.w r := by linarith [S.w_pos r]
  dsimp [position]
  rw [hset, Real.volume_real_Ioo_of_le hw]
  ring

/-! ### The base label variance outside the loops -/

private noncomputable def baseTerm (a b : ℝ) (r : ι) : ℝ :=
  |S.position r (Sum.inl a) - S.position r (Sum.inl b)| -
    (S.position r (Sum.inl a) - S.position r (Sum.inl b)) ^ 2 / (S.w r + S.z r)

private lemma baseTerm_eq_indicator [Countable ι] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hna : a ∉ S.gaps) (hnb : b ∉ S.gaps) (r : ι) :
    S.baseTerm a b r =
      if a ≤ S.c r ∧ S.c r + S.w r ≤ b then S.delta r else 0 := by
  have hposdiff : S.position r (Sum.inl a) - S.position r (Sum.inl b) =
      volume.real (Ioc a b ∩ Ioo (S.c r) (S.c r + S.w r)) := by
    dsimp [position]
    have h := volumeReal_Icc_inter_sub_eq ha hab
      (Ioo (S.c r) (S.c r + S.w r)) measurableSet_Ioo
    linarith
  have hvol := S.volumeReal_Ioc_inter_gap (a := a) (b := b) hna hnb (i := r)
  have hsum : 0 < S.w r + S.z r := add_pos (S.w_pos r) (S.z_pos r)
  by_cases hc : a ≤ S.c r ∧ S.c r + S.w r ≤ b
  · have hvolr : volume.real (Ioc a b ∩ Ioo (S.c r) (S.c r + S.w r)) = S.w r := by
      simpa [hc] using hvol
    rw [baseTerm, hposdiff, hvolr, abs_of_nonneg (S.w_pos r).le, ite_eq_left hc]
    dsimp [delta]
    field_simp [hsum.ne']
    ring
  · have hvolr : volume.real (Ioc a b ∩ Ioo (S.c r) (S.c r + S.w r)) = 0 := by
      simpa [hc] using hvol
    rw [baseTerm, hposdiff, hvolr]
    simp [hc]

private lemma summable_baseTerm [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hna : a ∉ S.gaps) (hnb : b ∉ S.gaps) :
    Summable (S.baseTerm a b) := by
  have heq : S.baseTerm a b = fun r =>
      if a ≤ S.c r ∧ S.c r + S.w r ≤ b then S.delta r else 0 :=
    funext (S.baseTerm_eq_indicator ha hab hna hnb)
  rw [heq]
  refine Summable.of_nonneg_of_le (f := S.w) (g := fun r =>
      if a ≤ S.c r ∧ S.c r + S.w r ≤ b then S.delta r else 0) ?_ ?_ (S.summable_w hH hS)
  · intro r
    split_ifs with h
    · exact S.delta_nonneg r
    · exact le_rfl
  · intro r
    split_ifs with h
    · exact S.delta_le_w r
    · exact (S.w_pos r).le

private lemma labelVar_inl_outside [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hna : a ∉ S.gaps) (hnb : b ∉ S.gaps) :
    S.labelVar (Sum.inl a) (Sum.inl b) = S.clockR b - S.clockR a := by
  have htr := S.trunk_sub_trunk ha hab
  have htrnonneg : 0 ≤ S.trunk (Sum.inl b) - S.trunk (Sum.inl a) := by
    rw [htr]
    exact measureReal_nonneg
  have hsum : (∑' r, S.baseTerm a b r) =
      ∑' r, if a ≤ S.c r ∧ S.c r + S.w r ≤ b then S.delta r else 0 := by
    refine tsum_congr fun r => S.baseTerm_eq_indicator ha hab hna hnb r
  have hm := S.clockR_sub_outside hH hS ha hab hna hnb
  change 1 / 3 * |S.trunk (Sum.inl a) - S.trunk (Sum.inl b)| +
      ∑' r, S.baseTerm a b r = S.clockR b - S.clockR a
  rw [abs_sub_comm, abs_of_nonneg htrnonneg, htr, hsum, hm, htr]

/-! ### Adding finitely many terms to a summable series -/

private lemma tsum_eq_add_ite_of_summable {f g : ι → ℝ} (hg : Summable g)
    {i : ι} {A : ℝ}
    (h : ∀ r, f r = g r + (if r = i then A else 0)) :
    ∑' r, f r = (∑' r, g r) + A := by
  have hsi : Summable (fun r => if r = i then A else 0) :=
    (hasSum_ite_eq i A).summable
  have hfg : f = fun r => g r + (if r = i then A else 0) := funext h
  rw [hfg, hg.tsum_add hsi, tsum_ite_eq i (fun _ => A)]

private lemma tsum_eq_add_two_ite_of_summable {f g : ι → ℝ} (hg : Summable g)
    {i j : ι} {A B : ℝ}
    (h : ∀ r, f r = g r + (if r = i then A else 0) + (if r = j then B else 0)) :
    ∑' r, f r = (∑' r, g r) + A + B := by
  have hsi : Summable (fun r => if r = i then A else 0) :=
    (hasSum_ite_eq i A).summable
  have hsj : Summable (fun r => if r = j then B else 0) :=
    (hasSum_ite_eq j B).summable
  have hfg : f = fun r => (g r + (if r = i then A else 0)) +
      (if r = j then B else 0) := funext h
  rw [hfg, (hg.add hsi).tsum_add hsj, hg.tsum_add hsi,
    tsum_ite_eq i (fun _ => A), tsum_ite_eq j (fun _ => B)]


/-! ### Decomposition of the model labels -/

private lemma modelY_inr_decomp {H : ℝ} {i : ι} {y : ℝ}
    (hp : S.Valid H (Sum.inr (i, y))) (ω : ModelSpace ι) :
    modelY S H (fun k t ω => modelB ω k t) (Sum.inr (i, y)) ω =
      modelB ω none (S.gapClock i) +
        (y / S.z i) * (modelB ω none (S.gapClockEnd i) - modelB ω none (S.gapClock i)) +
        (modelB ω (some (i, true)) ⟨y, hp.1⟩ -
          (y / S.z i) * modelB ω (some (i, true)) ⟨S.z i, le_of_lt (S.z_pos i)⟩) := by
  simp only [modelY, dite_eq_left hp, drivenBridge]
  set yN : NNReal := ⟨y, hp.1⟩ with hyNdef
  set zN : NNReal := ⟨S.z i, le_of_lt (S.z_pos i)⟩ with hzNdef
  have hyval : (yN : ℝ) = y := rfl
  have hzval : (zN : ℝ) = S.z i := rfl
  rw [hyval, hzval]
  ring

private lemma modelY_inl_gap_decomp {H : ℝ} {h : ℝ} {i : ι}
    (hp : S.Valid H (Sum.inl h)) (hs : h ∈ Ioo (S.c i) (S.c i + S.w i))
    (ω : ModelSpace ι) :
    modelY S H (fun k t ω => modelB ω k t) (Sum.inl h) ω =
      modelB ω none (S.gapClock i) +
        ((h - S.c i) / S.w i) *
          (modelB ω none (S.gapClockEnd i) - modelB ω none (S.gapClock i)) +
        (modelB ω (some (i, false)) ⟨h - S.c i, le_of_lt (sub_pos.mpr hs.1)⟩ -
          ((h - S.c i) / S.w i) * modelB ω (some (i, false))
            ⟨S.w i, le_of_lt (S.w_pos i)⟩) := by
  have hmem : h ∈ S.gaps := mem_gaps_iff.mpr ⟨i, hs⟩
  have hchoose : Classical.choose (mem_gaps_iff.mp hmem) = i :=
    S.gap_unique (Classical.choose_spec (mem_gaps_iff.mp hmem)) hs
  simp only [modelY, dite_eq_left hp, dite_eq_left hmem, drivenBridge]
  simp only [hchoose]
  set uN : NNReal := ⟨h - S.c i, le_of_lt (sub_pos.mpr hs.1)⟩ with huNdef
  set wN : NNReal := ⟨S.w i, le_of_lt (S.w_pos i)⟩ with hwNdef
  have huval : (uN : ℝ) = h - S.c i := rfl
  have hwval : (wN : ℝ) = S.w i := rfl
  rw [huval, hwval]
  ring


/-! ### Second moments of the loop pieces -/

private lemma integral_sq_sub_of_cov_zero {X Y : ModelSpace ι → ℝ}
    (hX : MemLp X 2 (modelP ι)) (hY : MemLp Y 2 (modelP ι))
    (hX0 : ∫ ω, X ω ∂(modelP ι) = 0) (hY0 : ∫ ω, Y ω ∂(modelP ι) = 0)
    (hcov : cov[X, Y; modelP ι] = 0) :
    ∫ ω, (X ω - Y ω) ^ 2 ∂(modelP ι) =
      ∫ ω, X ω ^ 2 ∂(modelP ι) + ∫ ω, Y ω ^ 2 ∂(modelP ι) := by
  have hnegY : MemLp (fun ω => -Y ω) 2 (modelP ι) := hY.neg
  have hnegY0 : ∫ ω, -Y ω ∂(modelP ι) = 0 := by
    rw [integral_neg, hY0, neg_zero]
  have hcovneg : cov[X, fun ω => -Y ω; modelP ι] = 0 := by
    rw [show (fun ω => -Y ω) = -Y from rfl, covariance_neg_right, hcov, neg_zero]
  have h := integral_sq_add_of_cov_zero hX hnegY hX0 hnegY0 hcovneg
  have hneg2 : ∫ ω, (-Y ω) ^ 2 ∂(modelP ι) = ∫ ω, Y ω ^ 2 ∂(modelP ι) := by
    congr with ω
    ring
  simpa [sub_eq_add_neg, hneg2] using h

private lemma integral_sq_noloop_loop {k : Option (ι × Bool)}
    {ta g d l u : NNReal}
    (hag : ta ≤ g) (hgd : g ≤ d) (hu : u ≤ l) (hl : (l : ℝ) ≠ 0)
    (hk : k ≠ none) :
    ∫ ω, ((modelB ω none g +
        ((u : ℝ) / (l : ℝ)) * (modelB ω none d - modelB ω none g) +
        (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l)) -
        modelB ω none ta) ^ 2 ∂(modelP ι) =
      ((g : ℝ) - (ta : ℝ)) +
        (((u : ℝ) / (l : ℝ)) ^ 2 * ((d : ℝ) - (g : ℝ))) +
        ((u : ℝ) - (u : ℝ) ^ 2 / (l : ℝ)) := by
  let X : ModelSpace ι → ℝ := fun ω => modelB ω none g - modelB ω none ta
  let I : ModelSpace ι → ℝ := fun ω => modelB ω none d - modelB ω none g
  let N : ModelSpace ι → ℝ := fun ω =>
    modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l
  let c : ℝ := (u : ℝ) / (l : ℝ)
  let XI : ModelSpace ι → ℝ := fun ω => c * I ω
  let Y : ModelSpace ι → ℝ := fun ω => XI ω + N ω
  have hX : MemLp X 2 (modelP ι) :=
    (modelB_memLp_two none g).sub (modelB_memLp_two none ta)
  have hI : MemLp I 2 (modelP ι) :=
    (modelB_memLp_two none d).sub (modelB_memLp_two none g)
  have hN : MemLp N 2 (modelP ι) := bridge_noise_memLp k l u
  have hXI : MemLp XI 2 (modelP ι) := hI.const_mul c
  have hY : MemLp Y 2 (modelP ι) := hXI.add hN
  have hX0 : ∫ ω, X ω ∂(modelP ι) = 0 := by
    simpa [X] using modelB_sub_integral_zero none ta g
  have hI0 : ∫ ω, I ω ∂(modelP ι) = 0 := by
    simpa [I] using modelB_sub_integral_zero none g d
  have hN0 : ∫ ω, N ω ∂(modelP ι) = 0 := by
    simpa [N] using bridge_noise_integral_zero k l u
  have hXI0 : ∫ ω, XI ω ∂(modelP ι) = 0 := by
    rw [show XI = fun ω => c * I ω from rfl, integral_const_mul, hI0, mul_zero]
  have hY0 : ∫ ω, Y ω ∂(modelP ι) = 0 := by
    rw [show Y = fun ω => XI ω + N ω from rfl]
    rw [integral_add (hXI.integrable one_le_two) (hN.integrable one_le_two), hXI0, hN0,
      add_zero]
  have hcovXN : cov[X, N; modelP ι] = 0 := by
    simpa [X, N] using cov_increment_bridge_noise_eq_zero (k := none) (l := k)
      (Ne.symm hk) ta g u l
  have hcovXI : cov[X, I; modelP ι] = 0 := by
    simpa [X, I] using cov_increment_eq_zero (k := none) (l := none)
      hag hgd (Or.inr (Or.inl le_rfl))
  have hcovXI_I : cov[X, XI; modelP ι] = 0 := by
    simpa [XI] using (covariance_const_mul_right (X := X) (Y := I) c).trans (by rw [hcovXI, mul_zero])
  have hcovXY : cov[X, Y; modelP ι] = 0 := by
    rw [show Y = XI + N from rfl, covariance_add_right hX hXI hN,
      hcovXI_I, hcovXN, add_zero]
  have hcovXI_N : cov[XI, N; modelP ι] = 0 := by
    have hcovIN : cov[I, N; modelP ι] = 0 := by
      simpa [I, N] using cov_increment_bridge_noise_eq_zero (k := none) (l := k)
        (Ne.symm hk) g d u l
    simpa [XI] using (covariance_const_mul_left c (X := I) (Y := N) (μ := modelP ι)).trans
      (by rw [hcovIN, mul_zero])
  have hYsq : ∫ ω, Y ω ^ 2 ∂(modelP ι) =
      c ^ 2 * ((d : ℝ) - (g : ℝ)) + ((u : ℝ) - (u : ℝ) ^ 2 / (l : ℝ)) := by
    have hYint := integral_sq_add_of_cov_zero hXI hN hXI0 hN0 hcovXI_N
    change ∫ ω, (XI ω + N ω) ^ 2 ∂(modelP ι) = _
    rw [hYint]
    have hXIsq : ∫ ω, XI ω ^ 2 ∂(modelP ι) = c ^ 2 * ((d : ℝ) - (g : ℝ)) := by
      rw [show XI = fun ω => c * I ω from rfl, integral_sq_const_mul]
      congr 1
      simpa [I] using integral_sq_modelB_sub (k := none) hgd
    have hNsq : ∫ ω, N ω ^ 2 ∂(modelP ι) =
        (u : ℝ) - (u : ℝ) ^ 2 / (l : ℝ) := by
      simpa [N] using integral_sq_bridge_noise k l hl hu
    rw [hXIsq, hNsq]
  have heq : (fun ω => ((modelB ω none g +
        ((u : ℝ) / (l : ℝ)) * (modelB ω none d - modelB ω none g) +
        (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l)) -
        modelB ω none ta) ^ 2) = fun ω => (X ω + Y ω) ^ 2 := by
    funext ω
    dsimp [X, Y, XI, I, N, c]
    ring
  rw [heq, integral_sq_add_of_cov_zero hX hY hX0 hY0 hcovXY]
  rw [show (∫ ω, X ω ^ 2 ∂(modelP ι)) = (g : ℝ) - (ta : ℝ) by
    simpa [X] using integral_sq_modelB_sub (k := none) hag]
  rw [hYsq]
  dsimp [c]
  ring


private lemma integral_sq_loop_noloop {k : Option (ι × Bool)}
    {tb g d l u : NNReal}
    (hgd : g ≤ d) (hdt : d ≤ tb) (hu : u ≤ l) (hl : (l : ℝ) ≠ 0)
    (hk : k ≠ none) :
    ∫ ω, (modelB ω none tb -
        (modelB ω none g +
          ((u : ℝ) / (l : ℝ)) * (modelB ω none d - modelB ω none g) +
          (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l))) ^ 2 ∂(modelP ι) =
      ((tb : ℝ) - (d : ℝ)) +
        ((1 - (u : ℝ) / (l : ℝ)) ^ 2 * ((d : ℝ) - (g : ℝ)) +
          ((u : ℝ) - (u : ℝ) ^ 2 / (l : ℝ))) := by
  let A : ModelSpace ι → ℝ := fun ω => modelB ω none tb - modelB ω none d
  let I : ModelSpace ι → ℝ := fun ω => modelB ω none d - modelB ω none g
  let N : ModelSpace ι → ℝ := fun ω =>
    modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l
  let c : ℝ := (u : ℝ) / (l : ℝ)
  let XI : ModelSpace ι → ℝ := fun ω => (1 - c) * I ω
  let Bp : ModelSpace ι → ℝ := fun ω => XI ω - N ω
  have hA : MemLp A 2 (modelP ι) :=
    (modelB_memLp_two none tb).sub (modelB_memLp_two none d)
  have hI : MemLp I 2 (modelP ι) :=
    (modelB_memLp_two none d).sub (modelB_memLp_two none g)
  have hN : MemLp N 2 (modelP ι) := bridge_noise_memLp k l u
  have hXI : MemLp XI 2 (modelP ι) := hI.const_mul (1 - c)
  have hBp : MemLp Bp 2 (modelP ι) := hXI.sub hN
  have hA0 : ∫ ω, A ω ∂(modelP ι) = 0 := by
    simpa [A] using modelB_sub_integral_zero none d tb
  have hI0 : ∫ ω, I ω ∂(modelP ι) = 0 := by
    simpa [I] using modelB_sub_integral_zero none g d
  have hN0 : ∫ ω, N ω ∂(modelP ι) = 0 := by
    simpa [N] using bridge_noise_integral_zero k l u
  have hXI0 : ∫ ω, XI ω ∂(modelP ι) = 0 := by
    rw [show XI = fun ω => (1 - c) * I ω from rfl, integral_const_mul, hI0, mul_zero]
  have hBp0 : ∫ ω, Bp ω ∂(modelP ι) = 0 := by
    rw [show Bp = fun ω => XI ω - N ω from rfl]
    rw [integral_sub (hXI.integrable one_le_two) (hN.integrable one_le_two), hXI0, hN0,
      sub_self]
  have hcovAI : cov[A, I; modelP ι] = 0 := by
    simpa [A, I] using cov_increment_eq_zero (k := none) (l := none)
      hdt hgd (Or.inr (Or.inr le_rfl))
  have hcovAN : cov[A, N; modelP ι] = 0 := by
    simpa [A, N] using cov_increment_bridge_noise_eq_zero (k := none) (l := k)
      (Ne.symm hk) d tb u l
  have hcovAXI : cov[A, XI; modelP ι] = 0 := by
    simpa [XI] using (covariance_const_mul_right (X := A) (Y := I) (1 - c)).trans
      (by rw [hcovAI, mul_zero])
  have hcovABp : cov[A, Bp; modelP ι] = 0 := by
    rw [show Bp = XI - N from rfl, covariance_sub_right hA hXI hN, hcovAXI, hcovAN, sub_zero]
  have hXI_N : cov[XI, N; modelP ι] = 0 := by
    have hIN : cov[I, N; modelP ι] = 0 := by
      simpa [I, N] using cov_increment_bridge_noise_eq_zero (k := none) (l := k)
        (Ne.symm hk) g d u l
    simpa [XI] using (covariance_const_mul_left (1 - c) (X := I) (Y := N)
      (μ := modelP ι)).trans (by rw [hIN, mul_zero])
  have hBpsq : ∫ ω, Bp ω ^ 2 ∂(modelP ι) =
      (1 - c) ^ 2 * ((d : ℝ) - (g : ℝ)) + ((u : ℝ) - (u : ℝ) ^ 2 / (l : ℝ)) := by
    have h := integral_sq_sub_of_cov_zero hXI hN hXI0 hN0 hXI_N
    have heqBp : (fun ω => Bp ω ^ 2) = fun ω => (XI ω - N ω) ^ 2 := by
      funext ω; simp [Bp]
    have heqBp' : (∫ ω, Bp ω ^ 2 ∂(modelP ι)) =
        ∫ ω, (XI ω - N ω) ^ 2 ∂(modelP ι) := congrArg _ heqBp
    rw [heqBp', h]
    have hXIsq : ∫ ω, XI ω ^ 2 ∂(modelP ι) = (1 - c) ^ 2 * ((d : ℝ) - (g : ℝ)) := by
      rw [show XI = fun ω => (1 - c) * I ω from rfl, integral_sq_const_mul]
      congr 1
      simpa [I] using integral_sq_modelB_sub (k := none) hgd
    have hNsq : ∫ ω, N ω ^ 2 ∂(modelP ι) =
        (u : ℝ) - (u : ℝ) ^ 2 / (l : ℝ) := by
      simpa [N] using integral_sq_bridge_noise k l hl hu
    rw [hXIsq, hNsq]
  have heq : (fun ω => (modelB ω none tb -
        (modelB ω none g +
          ((u : ℝ) / (l : ℝ)) * (modelB ω none d - modelB ω none g) +
          (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l))) ^ 2) =
      fun ω => (A ω + Bp ω) ^ 2 := by
    funext ω
    dsimp [A, Bp, XI, I, N, c]
    ring
  have hcovABp' : cov[A, Bp; modelP ι] = 0 := hcovABp
  rw [heq, integral_sq_add_of_cov_zero hA hBp hA0 hBp0 hcovABp']
  rw [show (∫ ω, A ω ^ 2 ∂(modelP ι)) = (tb : ℝ) - (d : ℝ) by
    simpa [A] using integral_sq_modelB_sub (k := none) hdt]
  rw [hBpsq]

private lemma integral_sq_loop_loop {kp kq : Option (ι × Bool)}
    {gi di gj dj lp lq up uq : NNReal}
    (hgi_di : gi ≤ di) (hdi_gj : di ≤ gj) (hgj_dj : gj ≤ dj)
    (hup : up ≤ lp) (huq : uq ≤ lq) (hlp : (lp : ℝ) ≠ 0) (hlq : (lq : ℝ) ≠ 0)
    (hkp : kp ≠ none) (hkq : kq ≠ none) (hkpq : kp ≠ kq) :
    ∫ ω, ((modelB ω none gj +
          ((uq : ℝ) / (lq : ℝ)) * (modelB ω none dj - modelB ω none gj) +
          (modelB ω kq uq - ((uq : ℝ) / (lq : ℝ)) * modelB ω kq lq)) -
        (modelB ω none gi +
          ((up : ℝ) / (lp : ℝ)) * (modelB ω none di - modelB ω none gi) +
          (modelB ω kp up - ((up : ℝ) / (lp : ℝ)) * modelB ω kp lp))) ^ 2 ∂(modelP ι) =
      ((gj : ℝ) - (di : ℝ)) +
        ((1 - (up : ℝ) / (lp : ℝ)) ^ 2 * ((di : ℝ) - (gi : ℝ)) +
          ((up : ℝ) - (up : ℝ) ^ 2 / (lp : ℝ))) +
        (((uq : ℝ) / (lq : ℝ)) ^ 2 * ((dj : ℝ) - (gj : ℝ)) +
          ((uq : ℝ) - (uq : ℝ) ^ 2 / (lq : ℝ))) := by
  let A : ModelSpace ι → ℝ := fun ω => modelB ω none gj - modelB ω none di
  let Ii : ModelSpace ι → ℝ := fun ω => modelB ω none di - modelB ω none gi
  let Ij : ModelSpace ι → ℝ := fun ω => modelB ω none dj - modelB ω none gj
  let Np : ModelSpace ι → ℝ := fun ω =>
    modelB ω kp up - ((up : ℝ) / (lp : ℝ)) * modelB ω kp lp
  let Nq : ModelSpace ι → ℝ := fun ω =>
    modelB ω kq uq - ((uq : ℝ) / (lq : ℝ)) * modelB ω kq lq
  let cp : ℝ := (up : ℝ) / (lp : ℝ)
  let cq : ℝ := (uq : ℝ) / (lq : ℝ)
  let Xp : ModelSpace ι → ℝ := fun ω => (1 - cp) * Ii ω
  let Xq : ModelSpace ι → ℝ := fun ω => cq * Ij ω
  let Bp : ModelSpace ι → ℝ := fun ω => Xp ω - Np ω
  let Cq : ModelSpace ι → ℝ := fun ω => Xq ω + Nq ω
  have hA : MemLp A 2 (modelP ι) :=
    (modelB_memLp_two none gj).sub (modelB_memLp_two none di)
  have hIi : MemLp Ii 2 (modelP ι) :=
    (modelB_memLp_two none di).sub (modelB_memLp_two none gi)
  have hIj : MemLp Ij 2 (modelP ι) :=
    (modelB_memLp_two none dj).sub (modelB_memLp_two none gj)
  have hNp : MemLp Np 2 (modelP ι) := bridge_noise_memLp kp lp up
  have hNq : MemLp Nq 2 (modelP ι) := bridge_noise_memLp kq lq uq
  have hXp : MemLp Xp 2 (modelP ι) := hIi.const_mul (1 - cp)
  have hXq : MemLp Xq 2 (modelP ι) := hIj.const_mul cq
  have hBp : MemLp Bp 2 (modelP ι) := hXp.sub hNp
  have hCq : MemLp Cq 2 (modelP ι) := hXq.add hNq
  have hA0 : ∫ ω, A ω ∂(modelP ι) = 0 := by
    simpa [A] using modelB_sub_integral_zero none di gj
  have hIi0 : ∫ ω, Ii ω ∂(modelP ι) = 0 := by
    simpa [Ii] using modelB_sub_integral_zero none gi di
  have hIj0 : ∫ ω, Ij ω ∂(modelP ι) = 0 := by
    simpa [Ij] using modelB_sub_integral_zero none gj dj
  have hNp0 : ∫ ω, Np ω ∂(modelP ι) = 0 := by
    simpa [Np] using bridge_noise_integral_zero kp lp up
  have hNq0 : ∫ ω, Nq ω ∂(modelP ι) = 0 := by
    simpa [Nq] using bridge_noise_integral_zero kq lq uq
  have hXp0 : ∫ ω, Xp ω ∂(modelP ι) = 0 := by
    rw [show Xp = fun ω => (1 - cp) * Ii ω from rfl, integral_const_mul, hIi0, mul_zero]
  have hXq0 : ∫ ω, Xq ω ∂(modelP ι) = 0 := by
    rw [show Xq = fun ω => cq * Ij ω from rfl, integral_const_mul, hIj0, mul_zero]
  have hBp0 : ∫ ω, Bp ω ∂(modelP ι) = 0 := by
    rw [show Bp = fun ω => Xp ω - Np ω from rfl,
      integral_sub (hXp.integrable one_le_two) (hNp.integrable one_le_two), hXp0, hNp0,
      sub_self]
  have hCq0 : ∫ ω, Cq ω ∂(modelP ι) = 0 := by
    rw [show Cq = fun ω => Xq ω + Nq ω from rfl,
      integral_add (hXq.integrable one_le_two) (hNq.integrable one_le_two), hXq0, hNq0,
      add_zero]
  have hcovAIi : cov[A, Ii; modelP ι] = 0 := by
    simpa [A, Ii] using cov_increment_eq_zero (k := none) (l := none)
      hdi_gj hgi_di (Or.inr (Or.inr le_rfl))
  have hcovAIj : cov[A, Ij; modelP ι] = 0 := by
    simpa [A, Ij] using cov_increment_eq_zero (k := none) (l := none)
      hdi_gj hgj_dj (Or.inr (Or.inl le_rfl))
  have hcovANp : cov[A, Np; modelP ι] = 0 := by
    simpa [A, Np] using cov_increment_bridge_noise_eq_zero (k := none) (l := kp)
      (Ne.symm hkp) di gj up lp
  have hcovANq : cov[A, Nq; modelP ι] = 0 := by
    simpa [A, Nq] using cov_increment_bridge_noise_eq_zero (k := none) (l := kq)
      (Ne.symm hkq) di gj uq lq
  have hcovAXp : cov[A, Xp; modelP ι] = 0 := by
    simpa [Xp] using (covariance_const_mul_right (X := A) (Y := Ii) (1 - cp)).trans
      (by rw [hcovAIi, mul_zero])
  have hcovAXq : cov[A, Xq; modelP ι] = 0 := by
    simpa [Xq] using (covariance_const_mul_right (X := A) (Y := Ij) cq).trans
      (by rw [hcovAIj, mul_zero])
  have hcovABp : cov[A, Bp; modelP ι] = 0 := by
    rw [show Bp = Xp - Np from rfl, covariance_sub_right hA hXp hNp,
      hcovAXp, hcovANp, sub_zero]
  have hcovACq : cov[A, Cq; modelP ι] = 0 := by
    rw [show Cq = Xq + Nq from rfl, covariance_add_right hA hXq hNq,
      hcovAXq, hcovANq, add_zero]
  have hcovA_BC : cov[A, fun ω => Bp ω + Cq ω; modelP ι] = 0 := by
    rw [show (fun ω => Bp ω + Cq ω) = Bp + Cq from rfl,
      covariance_add_right hA hBp hCq, hcovABp, hcovACq, add_zero]
  have hcovXpXq : cov[Xp, Xq; modelP ι] = 0 := by
    have hIiIj : cov[Ii, Ij; modelP ι] = 0 := by
      simpa [Ii, Ij] using cov_increment_eq_zero (k := none) (l := none)
        hgi_di hgj_dj (Or.inr (Or.inl hdi_gj))
    have h1 : cov[fun ω => (1 - cp) * Ii ω, Ij; modelP ι] = 0 := by
      simpa using (covariance_const_mul_left (1 - cp) (X := Ii) (Y := Ij)
        (μ := modelP ι)).trans (by rw [hIiIj, mul_zero])
    simpa [Xp, Xq] using (covariance_const_mul_right (X := fun ω => (1 - cp) * Ii ω)
      (Y := Ij) cq).trans (by rw [h1, mul_zero])
  have hcovXpNq : cov[Xp, Nq; modelP ι] = 0 := by
    have h1 : cov[Ii, Nq; modelP ι] = 0 := by
      simpa [Ii, Nq] using cov_increment_bridge_noise_eq_zero (k := none) (l := kq)
        (Ne.symm hkq) gi di uq lq
    simpa [Xp] using (covariance_const_mul_left (1 - cp) (X := Ii) (Y := Nq)
      (μ := modelP ι)).trans (by rw [h1, mul_zero])
  have hcovNpXq : cov[Np, Xq; modelP ι] = 0 := by
    have h1 : cov[Np, Ij; modelP ι] = 0 := by
      have h2 : cov[Ij, Np; modelP ι] = 0 := by
        simpa [Ij, Np] using cov_increment_bridge_noise_eq_zero (k := none) (l := kp)
          (Ne.symm hkp) gj dj up lp
      rw [covariance_comm]
      exact h2
    simpa [Xq] using (covariance_const_mul_right (X := Np) (Y := Ij) cq).trans
      (by rw [h1, mul_zero])
  have hcovNpNq : cov[Np, Nq; modelP ι] = 0 := by
    simpa [Np, Nq] using cov_bridge_noise_eq_zero_of_driver_ne hkpq up uq lp lq
  have hcovBpCq : cov[Bp, Cq; modelP ι] = 0 := by
    rw [show Bp = Xp - Np from rfl, show Cq = Xq + Nq from rfl]
    rw [covariance_sub_left hXp hNp (hXq.add hNq)]
    rw [covariance_add_right hXp hXq hNq, covariance_add_right hNp hXq hNq]
    rw [hcovXpXq, hcovXpNq, hcovNpXq, hcovNpNq]
    ring
  have hXpsq : ∫ ω, Xp ω ^ 2 ∂(modelP ι) = (1 - cp) ^ 2 * ((di : ℝ) - (gi : ℝ)) := by
    rw [show Xp = fun ω => (1 - cp) * Ii ω from rfl, integral_sq_const_mul]
    congr 1
    simpa [Ii] using integral_sq_modelB_sub (k := none) hgi_di
  have hNpsq : ∫ ω, Np ω ^ 2 ∂(modelP ι) =
      (up : ℝ) - (up : ℝ) ^ 2 / (lp : ℝ) := by
    simpa [Np] using integral_sq_bridge_noise kp lp hlp hup
  have hXqs : ∫ ω, Xq ω ^ 2 ∂(modelP ι) = cq ^ 2 * ((dj : ℝ) - (gj : ℝ)) := by
    rw [show Xq = fun ω => cq * Ij ω from rfl, integral_sq_const_mul]
    congr 1
    simpa [Ij] using integral_sq_modelB_sub (k := none) hgj_dj
  have hNqs : ∫ ω, Nq ω ^ 2 ∂(modelP ι) =
      (uq : ℝ) - (uq : ℝ) ^ 2 / (lq : ℝ) := by
    simpa [Nq] using integral_sq_bridge_noise kq lq hlq huq
  have hcovXpNp : cov[Xp, Np; modelP ι] = 0 := by
    have h1 : cov[Ii, Np; modelP ι] = 0 := by
      simpa [Ii, Np] using cov_increment_bridge_noise_eq_zero (k := none) (l := kp)
        (Ne.symm hkp) gi di up lp
    simpa [Xp] using (covariance_const_mul_left (1 - cp) (X := Ii) (Y := Np)
      (μ := modelP ι)).trans (by rw [h1, mul_zero])
  have hcovXqNq : cov[Xq, Nq; modelP ι] = 0 := by
    have h1 : cov[Ij, Nq; modelP ι] = 0 := by
      simpa [Ij, Nq] using cov_increment_bridge_noise_eq_zero (k := none) (l := kq)
        (Ne.symm hkq) gj dj uq lq
    simpa [Xq] using (covariance_const_mul_left cq (X := Ij) (Y := Nq)
      (μ := modelP ι)).trans (by rw [h1, mul_zero])
  have hBpsq : ∫ ω, Bp ω ^ 2 ∂(modelP ι) =
      (1 - cp) ^ 2 * ((di : ℝ) - (gi : ℝ)) +
        ((up : ℝ) - (up : ℝ) ^ 2 / (lp : ℝ)) := by
    have h := integral_sq_sub_of_cov_zero hXp hNp hXp0 hNp0 hcovXpNp
    have heq : (∫ ω, Bp ω ^ 2 ∂(modelP ι)) = ∫ ω, (Xp ω - Np ω) ^ 2 ∂(modelP ι) := rfl
    rw [heq, h, hXpsq, hNpsq]
  have hCqsq : ∫ ω, Cq ω ^ 2 ∂(modelP ι) =
      cq ^ 2 * ((dj : ℝ) - (gj : ℝ)) +
        ((uq : ℝ) - (uq : ℝ) ^ 2 / (lq : ℝ)) := by
    have h := integral_sq_add_of_cov_zero hXq hNq hXq0 hNq0 hcovXqNq
    have heq : (∫ ω, Cq ω ^ 2 ∂(modelP ι)) = ∫ ω, (Xq ω + Nq ω) ^ 2 ∂(modelP ι) := rfl
    rw [heq, h, hXqs, hNqs]
  let BC : ModelSpace ι → ℝ := fun ω => Bp ω + Cq ω
  have hBCmem : MemLp BC 2 (modelP ι) := hBp.add hCq
  have hBC0 : ∫ ω, BC ω ∂(modelP ι) = 0 := by
    rw [show BC = fun ω => Bp ω + Cq ω from rfl,
      integral_add (hBp.integrable one_le_two) (hCq.integrable one_le_two),
      hBp0, hCq0, add_zero]
  have hcovABC : cov[A, BC; modelP ι] = 0 := hcovA_BC
  have hBCsq : ∫ ω, BC ω ^ 2 ∂(modelP ι) =
      ∫ ω, Bp ω ^ 2 ∂(modelP ι) + ∫ ω, Cq ω ^ 2 ∂(modelP ι) := by
    simpa [BC] using integral_sq_add_of_cov_zero hBp hCq hBp0 hCq0 hcovBpCq
  have heq : (fun ω => ((modelB ω none gj +
          ((uq : ℝ) / (lq : ℝ)) * (modelB ω none dj - modelB ω none gj) +
          (modelB ω kq uq - ((uq : ℝ) / (lq : ℝ)) * modelB ω kq lq)) -
        (modelB ω none gi +
          ((up : ℝ) / (lp : ℝ)) * (modelB ω none di - modelB ω none gi) +
          (modelB ω kp up - ((up : ℝ) / (lp : ℝ)) * modelB ω kp lp))) ^ 2) =
      fun ω => (A ω + BC ω) ^ 2 := by
    funext ω
    dsimp [A, BC, Bp, Cq, Xp, Xq, Ii, Ij, Np, Nq, cp, cq]
    ring
  have hAsq : ∫ ω, A ω ^ 2 ∂(modelP ι) = (gj : ℝ) - (di : ℝ) := by
    simpa [A] using integral_sq_modelB_sub (k := none) hdi_gj
  rw [heq, integral_sq_add_of_cov_zero hA hBCmem hA0 hBC0 hcovABC]
  rw [hAsq, hBCsq, hBpsq, hCqsq]
  dsimp [cp, cq]
  ring

private lemma integral_sq_same_loop_same_side {k : Option (ι × Bool)}
    {g d l u v : NNReal}
    (hgd : g ≤ d) (hu : u ≤ l) (hv : v ≤ l) (hl : (l : ℝ) ≠ 0) (hk : k ≠ none) :
    ∫ ω, ((modelB ω none g +
          ((u : ℝ) / (l : ℝ)) * (modelB ω none d - modelB ω none g) +
          (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l)) -
        (modelB ω none g +
          ((v : ℝ) / (l : ℝ)) * (modelB ω none d - modelB ω none g) +
          (modelB ω k v - ((v : ℝ) / (l : ℝ)) * modelB ω k l))) ^ 2 ∂(modelP ι) =
      ((u : ℝ) / (l : ℝ) - (v : ℝ) / (l : ℝ)) ^ 2 * ((d : ℝ) - (g : ℝ)) +
        (|(u : ℝ) - (v : ℝ)| - ((u : ℝ) - (v : ℝ)) ^ 2 / (l : ℝ)) := by
  let I : ModelSpace ι → ℝ := fun ω => modelB ω none d - modelB ω none g
  let Nu : ModelSpace ι → ℝ := fun ω =>
    modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l
  let Nv : ModelSpace ι → ℝ := fun ω =>
    modelB ω k v - ((v : ℝ) / (l : ℝ)) * modelB ω k l
  let c : ℝ := (u : ℝ) / (l : ℝ) - (v : ℝ) / (l : ℝ)
  let X : ModelSpace ι → ℝ := fun ω => c * I ω
  let Y : ModelSpace ι → ℝ := fun ω => Nu ω - Nv ω
  have hI : MemLp I 2 (modelP ι) :=
    (modelB_memLp_two none d).sub (modelB_memLp_two none g)
  have hNu : MemLp Nu 2 (modelP ι) := bridge_noise_memLp k l u
  have hNv : MemLp Nv 2 (modelP ι) := bridge_noise_memLp k l v
  have hX : MemLp X 2 (modelP ι) := hI.const_mul c
  have hY : MemLp Y 2 (modelP ι) := hNu.sub hNv
  have hI0 : ∫ ω, I ω ∂(modelP ι) = 0 := by
    simpa [I] using modelB_sub_integral_zero none g d
  have hNu0 : ∫ ω, Nu ω ∂(modelP ι) = 0 := by
    simpa [Nu] using bridge_noise_integral_zero k l u
  have hNv0 : ∫ ω, Nv ω ∂(modelP ι) = 0 := by
    simpa [Nv] using bridge_noise_integral_zero k l v
  have hX0 : ∫ ω, X ω ∂(modelP ι) = 0 := by
    rw [show X = fun ω => c * I ω from rfl, integral_const_mul, hI0, mul_zero]
  have hY0 : ∫ ω, Y ω ∂(modelP ι) = 0 := by
    rw [show Y = fun ω => Nu ω - Nv ω from rfl,
      integral_sub (hNu.integrable one_le_two) (hNv.integrable one_le_two), hNu0, hNv0,
      sub_self]
  have hcovINu : cov[I, Nu; modelP ι] = 0 := by
    simpa [I, Nu] using cov_increment_bridge_noise_eq_zero (k := none) (l := k)
      (Ne.symm hk) g d u l
  have hcovINv : cov[I, Nv; modelP ι] = 0 := by
    simpa [I, Nv] using cov_increment_bridge_noise_eq_zero (k := none) (l := k)
      (Ne.symm hk) g d v l
  have hcovIV : cov[I, Y; modelP ι] = 0 := by
    rw [show Y = Nu - Nv from rfl, covariance_sub_right hI hNu hNv,
      hcovINu, hcovINv, sub_zero]
  have hcovXY : cov[X, Y; modelP ι] = 0 := by
    simpa [X] using (covariance_const_mul_left c (X := I) (Y := Y)
      (μ := modelP ι)).trans (by rw [hcovIV, mul_zero])
  have hXsq : ∫ ω, X ω ^ 2 ∂(modelP ι) = c ^ 2 * ((d : ℝ) - (g : ℝ)) := by
    rw [show X = fun ω => c * I ω from rfl, integral_sq_const_mul]
    congr 1
    simpa [I] using integral_sq_modelB_sub (k := none) hgd
  have hYsq : ∫ ω, Y ω ^ 2 ∂(modelP ι) =
      |(u : ℝ) - (v : ℝ)| - ((u : ℝ) - (v : ℝ)) ^ 2 / (l : ℝ) := by
    have heq : (∫ ω, Y ω ^ 2 ∂(modelP ι)) =
        ∫ ω, ((modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l) -
          (modelB ω k v - ((v : ℝ) / (l : ℝ)) * modelB ω k l)) ^ 2 ∂(modelP ι) := rfl
    rw [heq, integral_sq_bridge_noise_sub k l hl hu hv]
  have heq : (fun ω => ((modelB ω none g +
          ((u : ℝ) / (l : ℝ)) * (modelB ω none d - modelB ω none g) +
          (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l)) -
        (modelB ω none g +
          ((v : ℝ) / (l : ℝ)) * (modelB ω none d - modelB ω none g) +
          (modelB ω k v - ((v : ℝ) / (l : ℝ)) * modelB ω k l))) ^ 2) =
      fun ω => (X ω + Y ω) ^ 2 := by
    funext ω
    dsimp [X, Y, I, Nu, Nv, c]
    ring
  rw [heq, integral_sq_add_of_cov_zero hX hY hX0 hY0 hcovXY, hXsq, hYsq]

private lemma integral_sq_same_loop_diff_side {kp kq : Option (ι × Bool)}
    {g d lp lq up uq : NNReal}
    (hgd : g ≤ d) (hup : up ≤ lp) (huq : uq ≤ lq)
    (hlp : (lp : ℝ) ≠ 0) (hlq : (lq : ℝ) ≠ 0)
    (hkp : kp ≠ none) (hkq : kq ≠ none) (hkpq : kp ≠ kq) :
    ∫ ω, ((modelB ω none g +
          ((up : ℝ) / (lp : ℝ)) * (modelB ω none d - modelB ω none g) +
          (modelB ω kp up - ((up : ℝ) / (lp : ℝ)) * modelB ω kp lp)) -
        (modelB ω none g +
          ((uq : ℝ) / (lq : ℝ)) * (modelB ω none d - modelB ω none g) +
          (modelB ω kq uq - ((uq : ℝ) / (lq : ℝ)) * modelB ω kq lq))) ^ 2 ∂(modelP ι) =
      ((up : ℝ) / (lp : ℝ) - (uq : ℝ) / (lq : ℝ)) ^ 2 * ((d : ℝ) - (g : ℝ)) +
        ((up : ℝ) - (up : ℝ) ^ 2 / (lp : ℝ)) +
        ((uq : ℝ) - (uq : ℝ) ^ 2 / (lq : ℝ)) := by
  let I : ModelSpace ι → ℝ := fun ω => modelB ω none d - modelB ω none g
  let Np : ModelSpace ι → ℝ := fun ω =>
    modelB ω kp up - ((up : ℝ) / (lp : ℝ)) * modelB ω kp lp
  let Nq : ModelSpace ι → ℝ := fun ω =>
    modelB ω kq uq - ((uq : ℝ) / (lq : ℝ)) * modelB ω kq lq
  let c : ℝ := (up : ℝ) / (lp : ℝ) - (uq : ℝ) / (lq : ℝ)
  let X : ModelSpace ι → ℝ := fun ω => c * I ω
  let Y : ModelSpace ι → ℝ := fun ω => Np ω - Nq ω
  have hI : MemLp I 2 (modelP ι) :=
    (modelB_memLp_two none d).sub (modelB_memLp_two none g)
  have hNp : MemLp Np 2 (modelP ι) := bridge_noise_memLp kp lp up
  have hNq : MemLp Nq 2 (modelP ι) := bridge_noise_memLp kq lq uq
  have hX : MemLp X 2 (modelP ι) := hI.const_mul c
  have hY : MemLp Y 2 (modelP ι) := hNp.sub hNq
  have hI0 : ∫ ω, I ω ∂(modelP ι) = 0 := by
    simpa [I] using modelB_sub_integral_zero none g d
  have hNp0 : ∫ ω, Np ω ∂(modelP ι) = 0 := by
    simpa [Np] using bridge_noise_integral_zero kp lp up
  have hNq0 : ∫ ω, Nq ω ∂(modelP ι) = 0 := by
    simpa [Nq] using bridge_noise_integral_zero kq lq uq
  have hX0 : ∫ ω, X ω ∂(modelP ι) = 0 := by
    rw [show X = fun ω => c * I ω from rfl, integral_const_mul, hI0, mul_zero]
  have hY0 : ∫ ω, Y ω ∂(modelP ι) = 0 := by
    rw [show Y = fun ω => Np ω - Nq ω from rfl,
      integral_sub (hNp.integrable one_le_two) (hNq.integrable one_le_two), hNp0, hNq0,
      sub_self]
  have hcovINp : cov[I, Np; modelP ι] = 0 := by
    simpa [I, Np] using cov_increment_bridge_noise_eq_zero (k := none) (l := kp)
      (Ne.symm hkp) g d up lp
  have hcovINq : cov[I, Nq; modelP ι] = 0 := by
    simpa [I, Nq] using cov_increment_bridge_noise_eq_zero (k := none) (l := kq)
      (Ne.symm hkq) g d uq lq
  have hcovIY : cov[I, Y; modelP ι] = 0 := by
    rw [show Y = Np - Nq from rfl, covariance_sub_right hI hNp hNq,
      hcovINp, hcovINq, sub_zero]
  have hcovXY : cov[X, Y; modelP ι] = 0 := by
    simpa [X] using (covariance_const_mul_left c (X := I) (Y := Y)
      (μ := modelP ι)).trans (by rw [hcovIY, mul_zero])
  have hXsq : ∫ ω, X ω ^ 2 ∂(modelP ι) = c ^ 2 * ((d : ℝ) - (g : ℝ)) := by
    rw [show X = fun ω => c * I ω from rfl, integral_sq_const_mul]
    congr 1
    simpa [I] using integral_sq_modelB_sub (k := none) hgd
  have hNsq : ∫ ω, Np ω ^ 2 ∂(modelP ι) =
      (up : ℝ) - (up : ℝ) ^ 2 / (lp : ℝ) := by
    simpa [Np] using integral_sq_bridge_noise kp lp hlp hup
  have hNqsq : ∫ ω, Nq ω ^ 2 ∂(modelP ι) =
      (uq : ℝ) - (uq : ℝ) ^ 2 / (lq : ℝ) := by
    simpa [Nq] using integral_sq_bridge_noise kq lq hlq huq
  have hcovNpNq : cov[Np, Nq; modelP ι] = 0 := by
    simpa [Np, Nq] using cov_bridge_noise_eq_zero_of_driver_ne hkpq up uq lp lq
  have hYsq : ∫ ω, Y ω ^ 2 ∂(modelP ι) =
      ((up : ℝ) - (up : ℝ) ^ 2 / (lp : ℝ)) +
        ((uq : ℝ) - (uq : ℝ) ^ 2 / (lq : ℝ)) := by
    have h := integral_sq_sub_of_cov_zero hNp hNq hNp0 hNq0 hcovNpNq
    have heq : (∫ ω, Y ω ^ 2 ∂(modelP ι)) = ∫ ω, (Np ω - Nq ω) ^ 2 ∂(modelP ι) := rfl
    rw [heq, h, hNsq, hNqsq]
  have heq : (fun ω => ((modelB ω none g +
          ((up : ℝ) / (lp : ℝ)) * (modelB ω none d - modelB ω none g) +
          (modelB ω kp up - ((up : ℝ) / (lp : ℝ)) * modelB ω kp lp)) -
        (modelB ω none g +
          ((uq : ℝ) / (lq : ℝ)) * (modelB ω none d - modelB ω none g) +
          (modelB ω kq uq - ((uq : ℝ) / (lq : ℝ)) * modelB ω kq lq))) ^ 2) =
      fun ω => (X ω + Y ω) ^ 2 := by
    funext ω
    dsimp [X, Y, I, Np, Nq, c]
    ring
  rw [heq, integral_sq_add_of_cov_zero hX hY hX0 hY0 hcovXY, hXsq, hYsq]
  dsimp [c]
  ring


/-! ### Variance terms and comparisons with the base points -/

private noncomputable def varTerm (p q : ℝ ⊕ ι × ℝ) (r : ι) : ℝ :=
  |S.position r p - S.position r q| -
    (S.position r p - S.position r q) ^ 2 / (S.w r + S.z r)

private lemma labelVar_eq_trunk_add_varTerm (p q : ℝ ⊕ ι × ℝ) :
    S.labelVar p q = 1 / 3 * |S.trunk p - S.trunk q| + ∑' r, S.varTerm p q r := rfl

private lemma labelVar_same_loop [Countable ι] {p q : ℝ ⊕ ι × ℝ} {i : ι}
    {pi qi : ℝ}
    (htr_p : S.trunk p = S.trunk (Sum.inl (S.c i)))
    (htr_q : S.trunk q = S.trunk (Sum.inl (S.c i)))
    (hpos_p : ∀ r, r ≠ i → S.position r p = S.position r (Sum.inl (S.c i)))
    (hpos_q : ∀ r, r ≠ i → S.position r q = S.position r (Sum.inl (S.c i)))
    (hpos_ip : S.position i p = pi) (hpos_iq : S.position i q = qi) :
    S.labelVar p q = |pi - qi| - (pi - qi) ^ 2 / (S.w i + S.z i) := by
  have hsum : (∑' r, S.varTerm p q r) = S.varTerm p q i := by
    rw [tsum_eq_single i]
    intro r hr
    dsimp [varTerm]
    rw [hpos_p r hr, hpos_q r hr]
    simp
  rw [S.labelVar_eq_trunk_add_varTerm, htr_p, htr_q, hsum]
  dsimp [varTerm]
  rw [hpos_ip, hpos_iq, sub_self, abs_zero]
  simp

private lemma labelVar_loop_inl_after [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {p : ℝ ⊕ ι × ℝ} {i : ι} {b posI : ℝ}
    (htr : S.trunk p = S.trunk (Sum.inl (S.c i)))
    (hpos_other : ∀ r, r ≠ i → S.position r p = S.position r (Sum.inl (S.c i)))
    (hpos_i : S.position i p = posI) (hpos_nonneg : 0 ≤ posI)
    (hb : S.c i + S.w i ≤ b) (hnb : b ∉ S.gaps) :
    S.labelVar p (Sum.inl b) =
      (S.clockR b - S.clockR (S.c i + S.w i)) +
        (posI - posI ^ 2 / (S.w i + S.z i)) := by
  have hci0 : 0 ≤ S.c i := S.c_nonneg i
  have hcib : S.c i ≤ b := le_trans (by linarith [S.w_pos i]) hb
  have hna : S.c i ∉ S.gaps := S.c_not_mem_gaps i
  have hbase := S.labelVar_inl_outside hH hS hci0 hcib hna hnb
  let term : ℝ := posI - posI ^ 2 / (S.w i + S.z i)
  have hsumm := S.summable_baseTerm hH hS hci0 hcib hna hnb
  have hpt : ∀ r, S.varTerm p (Sum.inl b) r =
      S.baseTerm (S.c i) b r + (if r = i then term - S.delta i else 0) := by
    intro r
    by_cases hr : r = i
    · subst r
      have hposq : S.position i (Sum.inl b) = 0 := S.position_inl_eq_zero_of_end_le hb
      have hbasei : S.baseTerm (S.c i) b i = S.delta i := by
        have hcond : S.c i ≤ S.c i ∧ S.c i + S.w i ≤ b := ⟨le_rfl, hb⟩
        have h := S.baseTerm_eq_indicator hci0 hcib hna hnb i
        simpa [hcond] using h
      dsimp [varTerm]
      rw [hpos_i, hposq, sub_zero, hbasei]
      simp [term, abs_of_nonneg hpos_nonneg]
    · dsimp [varTerm, baseTerm]
      rw [hpos_other r hr]
      simp [hr]
  have htsum := tsum_eq_add_ite_of_summable hsumm hpt
  have hbase_var : (∑' r, S.varTerm (Sum.inl (S.c i)) (Sum.inl b) r) =
      ∑' r, S.baseTerm (S.c i) b r := by
    refine tsum_congr fun r => ?_
    rfl
  have hdecomp : S.labelVar p (Sum.inl b) =
      S.labelVar (Sum.inl (S.c i)) (Sum.inl b) + (term - S.delta i) := by
    rw [S.labelVar_eq_trunk_add_varTerm, S.labelVar_eq_trunk_add_varTerm,
      htr, htsum, hbase_var]
    ring
  have hdelta : S.clockR (S.c i + S.w i) - S.clockR (S.c i) = S.delta i :=
    S.clockR_gap_diff hH hS i
  have hclockend : S.clockR (S.c i + S.w i) = S.clockR (S.c i) + S.delta i := by
    linarith
  rw [hdecomp, hbase, hclockend]
  dsimp [term]
  ring

private lemma labelVar_inl_loop_before [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {a : ℝ} {q : ℝ ⊕ ι × ℝ} {j : ι}
    {posJ v : ℝ}
    (htr_q : S.trunk q = S.trunk (Sum.inl (S.c j)))
    (hpos_other_q : ∀ r, r ≠ j → S.position r q = S.position r (Sum.inl (S.c j)))
    (hpos_j : S.position j q = posJ)
    (hv : v = |S.w j - posJ|)
    (ha0 : 0 ≤ a) (haj : a ≤ S.c j) (hna : a ∉ S.gaps) :
    S.labelVar (Sum.inl a) q =
      (S.clockR (S.c j) - S.clockR a) +
        (v - v ^ 2 / (S.w j + S.z j)) := by
  have hncj : S.c j ∉ S.gaps := S.c_not_mem_gaps j
  have hbase := S.labelVar_inl_outside hH hS ha0 haj hna hncj
  let term : ℝ := v - v ^ 2 / (S.w j + S.z j)
  have hsumm := S.summable_baseTerm hH hS ha0 haj hna hncj
  have hsq : (S.w j - posJ) ^ 2 = v ^ 2 := by
    rw [← sq_abs, hv]
  have hpt : ∀ r, S.varTerm (Sum.inl a) q r =
      S.baseTerm a (S.c j) r + (if r = j then term else 0) := by
    intro r
    by_cases hr : r = j
    · subst r
      have hpj : S.position j (Sum.inl a) = S.w j := S.position_inl_eq_w_of_le haj
      have hpcj : S.position j (Sum.inl (S.c j)) = S.w j :=
        S.position_inl_eq_w_of_le le_rfl
      have hbasej : S.baseTerm a (S.c j) j = 0 := by
        dsimp [baseTerm]
        rw [hpj, hpcj, sub_self, abs_zero, zero_pow two_ne_zero, zero_div, sub_zero]
      dsimp [varTerm]
      rw [hpj, hpos_j, hbasej]
      simp only [zero_add, ite_true]
      dsimp [term]
      rw [← hsq, ← hv]
    · dsimp [varTerm, baseTerm]
      rw [hpos_other_q r hr]
      simp [hr]
  have htsum := tsum_eq_add_ite_of_summable hsumm hpt
  have hbase_var : (∑' r, S.varTerm (Sum.inl a) (Sum.inl (S.c j)) r) =
      ∑' r, S.baseTerm a (S.c j) r := by
    refine tsum_congr fun r => ?_
    rfl
  have hdecomp : S.labelVar (Sum.inl a) q =
      S.labelVar (Sum.inl a) (Sum.inl (S.c j)) + term := by
    rw [S.labelVar_eq_trunk_add_varTerm, S.labelVar_eq_trunk_add_varTerm,
      htr_q, htsum, hbase_var]
    ring
  rw [hdecomp, hbase]

private lemma labelVar_loop_loop_after [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {p q : ℝ ⊕ ι × ℝ} {i j : ι}
    {posIp posJq v : ℝ}
    (htr_p : S.trunk p = S.trunk (Sum.inl (S.c i)))
    (hpos_other_p : ∀ r, r ≠ i → S.position r p = S.position r (Sum.inl (S.c i)))
    (hpos_ip : S.position i p = posIp) (hpos_ip_nonneg : 0 ≤ posIp)
    (htr_q : S.trunk q = S.trunk (Sum.inl (S.c j)))
    (hpos_other_q : ∀ r, r ≠ j → S.position r q = S.position r (Sum.inl (S.c j)))
    (hpos_jq : S.position j q = posJq)
    (hv : v = |S.w j - posJq|)
    (hle : S.c i + S.w i ≤ S.c j) :
    S.labelVar p q =
      (S.clockR (S.c j) - S.clockR (S.c i + S.w i)) +
        (posIp - posIp ^ 2 / (S.w i + S.z i)) +
        (v - v ^ 2 / (S.w j + S.z j)) := by
  have hij : i ≠ j := by
    intro h
    subst h
    linarith [S.w_pos i, hle]
  have hci_cj : S.c i ≤ S.c j := le_trans (by linarith [S.w_pos i]) hle
  have hci0 : 0 ≤ S.c i := S.c_nonneg i
  have hcni : S.c i ∉ S.gaps := S.c_not_mem_gaps i
  have hcnj : S.c j ∉ S.gaps := S.c_not_mem_gaps j
  have hbase := S.labelVar_inl_outside hH hS hci0 hci_cj hcni hcnj
  let term_i : ℝ := posIp - posIp ^ 2 / (S.w i + S.z i)
  let term_j : ℝ := v - v ^ 2 / (S.w j + S.z j)
  have hsumm := S.summable_baseTerm hH hS hci0 hci_cj hcni hcnj
  have hsq : (S.w j - posJq) ^ 2 = v ^ 2 := by
    rw [← sq_abs, hv]
  have hpt : ∀ r, S.varTerm p q r =
      S.baseTerm (S.c i) (S.c j) r +
        (if r = i then term_i - S.delta i else 0) +
        (if r = j then term_j else 0) := by
    intro r
    by_cases hri : r = i
    · subst r
      have hposq : S.position i q = 0 := by
        rw [hpos_other_q i hij]
        exact S.position_inl_eq_zero_of_end_le hle
      have hbasei : S.baseTerm (S.c i) (S.c j) i = S.delta i := by
        have hcond : S.c i ≤ S.c i ∧ S.c i + S.w i ≤ S.c j := ⟨le_rfl, hle⟩
        have h := S.baseTerm_eq_indicator hci0 hci_cj hcni hcnj i
        simpa [hcond] using h
      dsimp [varTerm]
      rw [hpos_ip, hposq, sub_zero, hbasei]
      simp [term_i, hij, abs_of_nonneg hpos_ip_nonneg]
    · by_cases hrj : r = j
      · subst r
        have hpp : S.position j p = S.w j := by
          rw [hpos_other_p j (Ne.symm hij)]
          exact S.position_inl_eq_w_of_le hci_cj
        have hbasej : S.baseTerm (S.c i) (S.c j) j = 0 := by
          dsimp [baseTerm]
          rw [S.position_inl_eq_w_of_le hci_cj, S.position_inl_eq_w_of_le le_rfl,
            sub_self, abs_zero, zero_pow two_ne_zero, zero_div, sub_zero]
        dsimp [varTerm]
        rw [hpp, hpos_jq, hbasej]
        have hji : j ≠ i := Ne.symm hij
        simp [hji]
        dsimp [term_j]
        rw [← hsq, ← hv]
      · have hnei : r ≠ i := hri
        have hnej : r ≠ j := hrj
        dsimp [varTerm, baseTerm]
        rw [hpos_other_p r hnei, hpos_other_q r hnej]
        simp [hnei, hnej]
  have htsum := tsum_eq_add_two_ite_of_summable hsumm hpt
  have hbase_var : (∑' r, S.varTerm (Sum.inl (S.c i)) (Sum.inl (S.c j)) r) =
      ∑' r, S.baseTerm (S.c i) (S.c j) r := by
    refine tsum_congr fun r => ?_
    rfl
  have hdecomp : S.labelVar p q =
      S.labelVar (Sum.inl (S.c i)) (Sum.inl (S.c j)) + (term_i - S.delta i) + term_j := by
    rw [S.labelVar_eq_trunk_add_varTerm, S.labelVar_eq_trunk_add_varTerm,
      htr_p, htr_q, htsum, hbase_var]
    ring
  have hdelta : S.clockR (S.c i + S.w i) - S.clockR (S.c i) = S.delta i :=
    S.clockR_gap_diff hH hS i
  have hclockend : S.clockR (S.c i + S.w i) = S.clockR (S.c i) + S.delta i := by
    linarith
  rw [hdecomp, hbase, hclockend]
  dsimp [term_i, term_j]
  ring


/-! ### Integral identities for the cases -/

private lemma integral_loop_noloop_case {H : ℝ} {p q : ℝ ⊕ ι × ℝ} {i : ι}
    {tb : NNReal} {k : Option (ι × Bool)} {l u : NNReal} {posI : ℝ}
    (hgd : S.gapClock i ≤ S.gapClockEnd i) (hdt : S.gapClockEnd i ≤ tb)
    (hu : u ≤ l) (hl : (l : ℝ) ≠ 0) (hk : k ≠ none)
    (hmodelp : ∀ ω, modelY S H (fun k t ω => modelB ω k t) p ω =
      modelB ω none (S.gapClock i) +
        ((u : ℝ) / (l : ℝ)) * (modelB ω none (S.gapClockEnd i) -
          modelB ω none (S.gapClock i)) +
        (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l))
    (hmodelq : ∀ ω, modelY S H (fun k t ω => modelB ω k t) q ω =
      modelB ω none tb)
    (hvar : (1 - (u : ℝ) / (l : ℝ)) ^ 2 *
          ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
        ((u : ℝ) - (u : ℝ) ^ 2 / (l : ℝ)) =
      posI - posI ^ 2 / (S.w i + S.z i)) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) p ω -
        modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2 ∂(modelP ι) =
      ((tb : ℝ) - (S.gapClockEnd i : ℝ)) +
        (posI - posI ^ 2 / (S.w i + S.z i)) := by
  have hfun : (fun ω => (modelY S H (fun k t ω => modelB ω k t) p ω -
      modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2) =
      fun ω => (modelB ω none tb -
        (modelB ω none (S.gapClock i) +
          ((u : ℝ) / (l : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l))) ^ 2 := by
    funext ω
    rw [hmodelp ω, hmodelq ω]
    ring
  rw [show (∫ ω, (modelY S H (fun k t ω => modelB ω k t) p ω -
        modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2 ∂(modelP ι)) =
      ∫ ω, (modelB ω none tb -
        (modelB ω none (S.gapClock i) +
          ((u : ℝ) / (l : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l))) ^ 2 ∂(modelP ι)
      from congrArg _ hfun]
  rw [integral_sq_loop_noloop hgd hdt hu hl hk, hvar]

private lemma integral_noloop_loop_case {H : ℝ} {p q : ℝ ⊕ ι × ℝ} {i : ι}
    {ta : NNReal} {k : Option (ι × Bool)} {l u : NNReal} {v : ℝ}
    (htag : ta ≤ S.gapClock i) (hgd : S.gapClock i ≤ S.gapClockEnd i)
    (hu : u ≤ l) (hl : (l : ℝ) ≠ 0) (hk : k ≠ none)
    (hmodelp : ∀ ω, modelY S H (fun k t ω => modelB ω k t) p ω =
      modelB ω none ta)
    (hmodelq : ∀ ω, modelY S H (fun k t ω => modelB ω k t) q ω =
      modelB ω none (S.gapClock i) +
        ((u : ℝ) / (l : ℝ)) * (modelB ω none (S.gapClockEnd i) -
          modelB ω none (S.gapClock i)) +
        (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l))
    (hvar : ((u : ℝ) / (l : ℝ)) ^ 2 *
          ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
        ((u : ℝ) - (u : ℝ) ^ 2 / (l : ℝ)) =
      v - v ^ 2 / (S.w i + S.z i)) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) p ω -
        modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2 ∂(modelP ι) =
      ((S.gapClock i : ℝ) - (ta : ℝ)) +
        (v - v ^ 2 / (S.w i + S.z i)) := by
  have hfun : (fun ω => (modelY S H (fun k t ω => modelB ω k t) p ω -
      modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2) =
      fun ω => ((modelB ω none (S.gapClock i) +
          ((u : ℝ) / (l : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l)) -
        modelB ω none ta) ^ 2 := by
    funext ω
    rw [hmodelp ω, hmodelq ω]
    ring
  rw [show (∫ ω, (modelY S H (fun k t ω => modelB ω k t) p ω -
        modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2 ∂(modelP ι)) =
      ∫ ω, ((modelB ω none (S.gapClock i) +
          ((u : ℝ) / (l : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l)) -
        modelB ω none ta) ^ 2 ∂(modelP ι) from congrArg _ hfun]
  rw [integral_sq_noloop_loop htag hgd hu hl hk]
  linarith [hvar]

private lemma integral_loop_loop_case {H : ℝ} {p q : ℝ ⊕ ι × ℝ} {i j : ι}
    {kp kq : Option (ι × Bool)} {lp lq up uq : NNReal} {posI v : ℝ}
    (hgi_di : S.gapClock i ≤ S.gapClockEnd i)
    (hdi_gj : S.gapClockEnd i ≤ S.gapClock j)
    (hgj_dj : S.gapClock j ≤ S.gapClockEnd j)
    (hup : up ≤ lp) (huq : uq ≤ lq) (hlp : (lp : ℝ) ≠ 0) (hlq : (lq : ℝ) ≠ 0)
    (hkp : kp ≠ none) (hkq : kq ≠ none) (hkpq : kp ≠ kq)
    (hmodelp : ∀ ω, modelY S H (fun k t ω => modelB ω k t) p ω =
      modelB ω none (S.gapClock i) +
        ((up : ℝ) / (lp : ℝ)) * (modelB ω none (S.gapClockEnd i) -
          modelB ω none (S.gapClock i)) +
        (modelB ω kp up - ((up : ℝ) / (lp : ℝ)) * modelB ω kp lp))
    (hmodelq : ∀ ω, modelY S H (fun k t ω => modelB ω k t) q ω =
      modelB ω none (S.gapClock j) +
        ((uq : ℝ) / (lq : ℝ)) * (modelB ω none (S.gapClockEnd j) -
          modelB ω none (S.gapClock j)) +
        (modelB ω kq uq - ((uq : ℝ) / (lq : ℝ)) * modelB ω kq lq))
    (hvarp : (1 - (up : ℝ) / (lp : ℝ)) ^ 2 *
          ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
        ((up : ℝ) - (up : ℝ) ^ 2 / (lp : ℝ)) =
      posI - posI ^ 2 / (S.w i + S.z i))
    (hvarq : ((uq : ℝ) / (lq : ℝ)) ^ 2 *
          ((S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ)) +
        ((uq : ℝ) - (uq : ℝ) ^ 2 / (lq : ℝ)) =
      v - v ^ 2 / (S.w j + S.z j)) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) p ω -
        modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2 ∂(modelP ι) =
      ((S.gapClock j : ℝ) - (S.gapClockEnd i : ℝ)) +
        (posI - posI ^ 2 / (S.w i + S.z i)) +
        (v - v ^ 2 / (S.w j + S.z j)) := by
  have hfun : (fun ω => (modelY S H (fun k t ω => modelB ω k t) p ω -
      modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2) =
      fun ω => ((modelB ω none (S.gapClock j) +
          ((uq : ℝ) / (lq : ℝ)) * (modelB ω none (S.gapClockEnd j) -
            modelB ω none (S.gapClock j)) +
          (modelB ω kq uq - ((uq : ℝ) / (lq : ℝ)) * modelB ω kq lq)) -
        (modelB ω none (S.gapClock i) +
          ((up : ℝ) / (lp : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω kp up - ((up : ℝ) / (lp : ℝ)) * modelB ω kp lp))) ^ 2 := by
    funext ω
    rw [hmodelp ω, hmodelq ω]
    ring
  rw [show (∫ ω, (modelY S H (fun k t ω => modelB ω k t) p ω -
        modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2 ∂(modelP ι)) =
      ∫ ω, ((modelB ω none (S.gapClock j) +
          ((uq : ℝ) / (lq : ℝ)) * (modelB ω none (S.gapClockEnd j) -
            modelB ω none (S.gapClock j)) +
          (modelB ω kq uq - ((uq : ℝ) / (lq : ℝ)) * modelB ω kq lq)) -
        (modelB ω none (S.gapClock i) +
          ((up : ℝ) / (lp : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω kp up - ((up : ℝ) / (lp : ℝ)) * modelB ω kp lp))) ^ 2 ∂(modelP ι)
      from congrArg _ hfun]
  rw [integral_sq_loop_loop hgi_di hdi_gj hgj_dj hup huq hlp hlq hkp hkq hkpq,
    hvarp, hvarq]

private lemma integral_same_loop_same_side_case {H : ℝ} {p q : ℝ ⊕ ι × ℝ} {i : ι}
    {k : Option (ι × Bool)} {l u v : NNReal} {pi qi : ℝ}
    (hgd : S.gapClock i ≤ S.gapClockEnd i) (hu : u ≤ l) (hv : v ≤ l)
    (hl : (l : ℝ) ≠ 0) (hk : k ≠ none)
    (hmodelp : ∀ ω, modelY S H (fun k t ω => modelB ω k t) p ω =
      modelB ω none (S.gapClock i) +
        ((u : ℝ) / (l : ℝ)) * (modelB ω none (S.gapClockEnd i) -
          modelB ω none (S.gapClock i)) +
        (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l))
    (hmodelq : ∀ ω, modelY S H (fun k t ω => modelB ω k t) q ω =
      modelB ω none (S.gapClock i) +
        ((v : ℝ) / (l : ℝ)) * (modelB ω none (S.gapClockEnd i) -
          modelB ω none (S.gapClock i)) +
        (modelB ω k v - ((v : ℝ) / (l : ℝ)) * modelB ω k l))
    (hvar : ((u : ℝ) / (l : ℝ) - (v : ℝ) / (l : ℝ)) ^ 2 *
          ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
        (|(u : ℝ) - (v : ℝ)| - ((u : ℝ) - (v : ℝ)) ^ 2 / (l : ℝ)) =
      |pi - qi| - (pi - qi) ^ 2 / (S.w i + S.z i)) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) p ω -
        modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2 ∂(modelP ι) =
      |pi - qi| - (pi - qi) ^ 2 / (S.w i + S.z i) := by
  have hfun : (fun ω => (modelY S H (fun k t ω => modelB ω k t) p ω -
      modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2) =
      fun ω => ((modelB ω none (S.gapClock i) +
          ((u : ℝ) / (l : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l)) -
        (modelB ω none (S.gapClock i) +
          ((v : ℝ) / (l : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω k v - ((v : ℝ) / (l : ℝ)) * modelB ω k l))) ^ 2 := by
    funext ω; rw [hmodelp ω, hmodelq ω]
  rw [show (∫ ω, (modelY S H (fun k t ω => modelB ω k t) p ω -
        modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2 ∂(modelP ι)) =
      ∫ ω, ((modelB ω none (S.gapClock i) +
          ((u : ℝ) / (l : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω k u - ((u : ℝ) / (l : ℝ)) * modelB ω k l)) -
        (modelB ω none (S.gapClock i) +
          ((v : ℝ) / (l : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω k v - ((v : ℝ) / (l : ℝ)) * modelB ω k l))) ^ 2 ∂(modelP ι)
      from congrArg _ hfun]
  rw [integral_sq_same_loop_same_side hgd hu hv hl hk, hvar]

private lemma integral_same_loop_diff_side_case {H : ℝ} {p q : ℝ ⊕ ι × ℝ} {i : ι}
    {kp kq : Option (ι × Bool)} {lp lq up uq : NNReal} {pi qi : ℝ}
    (hgd : S.gapClock i ≤ S.gapClockEnd i) (hup : up ≤ lp) (huq : uq ≤ lq)
    (hlp : (lp : ℝ) ≠ 0) (hlq : (lq : ℝ) ≠ 0)
    (hkp : kp ≠ none) (hkq : kq ≠ none) (hkpq : kp ≠ kq)
    (hmodelp : ∀ ω, modelY S H (fun k t ω => modelB ω k t) p ω =
      modelB ω none (S.gapClock i) +
        ((up : ℝ) / (lp : ℝ)) * (modelB ω none (S.gapClockEnd i) -
          modelB ω none (S.gapClock i)) +
        (modelB ω kp up - ((up : ℝ) / (lp : ℝ)) * modelB ω kp lp))
    (hmodelq : ∀ ω, modelY S H (fun k t ω => modelB ω k t) q ω =
      modelB ω none (S.gapClock i) +
        ((uq : ℝ) / (lq : ℝ)) * (modelB ω none (S.gapClockEnd i) -
          modelB ω none (S.gapClock i)) +
        (modelB ω kq uq - ((uq : ℝ) / (lq : ℝ)) * modelB ω kq lq))
    (hvar : ((up : ℝ) / (lp : ℝ) - (uq : ℝ) / (lq : ℝ)) ^ 2 *
          ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
        ((up : ℝ) - (up : ℝ) ^ 2 / (lp : ℝ)) +
        ((uq : ℝ) - (uq : ℝ) ^ 2 / (lq : ℝ)) =
      |pi - qi| - (pi - qi) ^ 2 / (S.w i + S.z i)) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) p ω -
        modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2 ∂(modelP ι) =
      |pi - qi| - (pi - qi) ^ 2 / (S.w i + S.z i) := by
  have hfun : (fun ω => (modelY S H (fun k t ω => modelB ω k t) p ω -
      modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2) =
      fun ω => ((modelB ω none (S.gapClock i) +
          ((up : ℝ) / (lp : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω kp up - ((up : ℝ) / (lp : ℝ)) * modelB ω kp lp)) -
        (modelB ω none (S.gapClock i) +
          ((uq : ℝ) / (lq : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω kq uq - ((uq : ℝ) / (lq : ℝ)) * modelB ω kq lq))) ^ 2 := by
    funext ω; rw [hmodelp ω, hmodelq ω]
  rw [show (∫ ω, (modelY S H (fun k t ω => modelB ω k t) p ω -
        modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2 ∂(modelP ι)) =
      ∫ ω, ((modelB ω none (S.gapClock i) +
          ((up : ℝ) / (lp : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω kp up - ((up : ℝ) / (lp : ℝ)) * modelB ω kp lp)) -
        (modelB ω none (S.gapClock i) +
          ((uq : ℝ) / (lq : ℝ)) * (modelB ω none (S.gapClockEnd i) -
            modelB ω none (S.gapClock i)) +
          (modelB ω kq uq - ((uq : ℝ) / (lq : ℝ)) * modelB ω kq lq))) ^ 2 ∂(modelP ι)
      from congrArg _ hfun]
  rw [integral_sq_same_loop_diff_side hgd hup huq hlp hlq hkp hkq hkpq, hvar]


private lemma modelY_right_decomp {H : ℝ} {i : ι} {u : ℝ}
    (hp : S.Valid H (Sum.inl (S.c i + u))) (hu0 : 0 < u) (huw : u < S.w i)
    (ω : ModelSpace ι) :
    modelY S H (fun k t ω => modelB ω k t) (Sum.inl (S.c i + u)) ω =
      modelB ω none (S.gapClock i) +
        (u / S.w i) * (modelB ω none (S.gapClockEnd i) -
          modelB ω none (S.gapClock i)) +
        (modelB ω (some (i, false)) ⟨u, hu0.le⟩ -
          (u / S.w i) * modelB ω (some (i, false)) ⟨S.w i, (S.w_pos i).le⟩) := by
  have hs : S.c i + u ∈ Ioo (S.c i) (S.c i + S.w i) := ⟨by linarith, by linarith⟩
  have h := S.modelY_inl_gap_decomp (H := H) hp hs ω
  rw [h]
  set uN : NNReal := ⟨S.c i + u - S.c i, le_of_lt (sub_pos.mpr hs.1)⟩ with huNdef
  set wN : NNReal := ⟨S.w i, le_of_lt (S.w_pos i)⟩ with hwNdef
  have huN_eq : uN = ⟨u, hu0.le⟩ := by
    apply Subtype.ext
    dsimp [uN]
    ring
  have hwN_eq : wN = ⟨S.w i, (S.w_pos i).le⟩ := by
    apply Subtype.ext
    rfl
  rw [huN_eq, hwN_eq]
  rw [show S.c i + u - S.c i = u by ring]

private lemma modelY_sub_sq_symm {H : ℝ} (p q : ℝ ⊕ ι × ℝ) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) p ω -
        modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2 ∂(modelP ι) =
      ∫ ω, (modelY S H (fun k t ω => modelB ω k t) q ω -
        modelY S H (fun k t ω => modelB ω k t) p ω) ^ 2 ∂(modelP ι) := by
  congr with ω
  ring

private lemma labelVar_comm (p q : ℝ ⊕ ι × ℝ) : S.labelVar p q = S.labelVar q p := by
  dsimp [labelVar]
  congr 1
  · rw [abs_sub_comm]
  · refine tsum_congr fun r => ?_
    rw [abs_sub_comm]
    ring


private lemma clock_mono_le [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {x y : ℝ} (hx0 : 0 ≤ x)
    (hy0 : 0 ≤ y) (hxy : x ≤ y) :
    S.clock ⟨x, hx0⟩ ≤ S.clock ⟨y, hy0⟩ := by
  rcases lt_or_eq_of_le hxy with hlt | heq
  · exact le_of_lt ((S.clock_lt_iff hH hS _ _).mpr (by exact_mod_cast hlt))
  · subst heq
    rfl

private lemma case_same_loop_right [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {i : ι} {u v : ℝ}
    (hu0 : 0 < u) (huw : u < S.w i) (hv0 : 0 < v) (hvw : v < S.w i)
    (hp : S.Valid H (Sum.inl (S.c i + u)))
    (hq : S.Valid H (Sum.inl (S.c i + v))) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) (Sum.inl (S.c i + u)) ω -
        modelY S H (fun k t ω => modelB ω k t) (Sum.inl (S.c i + v)) ω) ^ 2 ∂(modelP ι) =
      S.labelVar (Sum.inl (S.c i + u)) (Sum.inl (S.c i + v)) := by
  let uN : NNReal := ⟨u, hu0.le⟩
  let vN : NNReal := ⟨v, hv0.le⟩
  let wN : NNReal := ⟨S.w i, (S.w_pos i).le⟩
  have hgd : S.gapClock i ≤ S.gapClockEnd i := (S.gapClock_lt_gapClockEnd hH hS i).le
  have hdelta : (S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ) = S.delta i := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS i
  have hw : S.w i ≠ 0 := (S.w_pos i).ne'
  have hx : S.w i + S.z i ≠ 0 := by linarith [S.w_pos i, S.z_pos i]
  have h_alg := alg_same_side_var (l := S.w i) (o := S.z i) (u := u) (u' := v)
    (v := |u - v|) hw hx (by rw [sq_abs])
  have h_alg' := h_alg
  rw [sq_abs] at h_alg'
  have hs_p : S.c i + u ∈ Ioo (S.c i) (S.c i + S.w i) := ⟨by linarith, by linarith⟩
  have hs_q : S.c i + v ∈ Ioo (S.c i) (S.c i + S.w i) := ⟨by linarith, by linarith⟩
  have hpi : S.position i (Sum.inl (S.c i + u)) = S.w i - u := by
    have h := S.position_inl_mem_gap_self hs_p
    rwa [show S.c i + u - S.c i = u by ring] at h
  have hqi : S.position i (Sum.inl (S.c i + v)) = S.w i - v := by
    have h := S.position_inl_mem_gap_self hs_q
    rwa [show S.c i + v - S.c i = v by ring] at h
  have hpiq : (S.w i - u) - (S.w i - v) = -(u - v) := by ring
  have hvar : ((uN : ℝ) / (wN : ℝ) - (vN : ℝ) / (wN : ℝ)) ^ 2 *
        ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
      (|(uN : ℝ) - (vN : ℝ)| - ((uN : ℝ) - (vN : ℝ)) ^ 2 / (wN : ℝ)) =
      |(S.w i - u) - (S.w i - v)| -
        ((S.w i - u) - (S.w i - v)) ^ 2 / (S.w i + S.z i) := by
    rw [hdelta]
    dsimp [delta, uN, vN, wN]
    rw [hpiq, abs_neg, show (-(u - v)) ^ 2 = (u - v) ^ 2 by ring]
    exact h_alg'
  have hmp := S.modelY_right_decomp (H := H) hp hu0 huw
  have hmq := S.modelY_right_decomp (H := H) hq hv0 hvw
  have hint := S.integral_same_loop_same_side_case hgd huw.le hvw.le
    (by change S.w i ≠ 0; exact hw) (by simp)
    (fun ω => hmp ω) (fun ω => hmq ω) hvar
  have hlabel := S.labelVar_same_loop
    (p := Sum.inl (S.c i + u)) (q := Sum.inl (S.c i + v)) (i := i)
    (pi := S.w i - u) (qi := S.w i - v)
    (S.trunk_inl_mem_gap hs_p) (S.trunk_inl_mem_gap hs_q)
    (fun r hr => S.position_inl_mem_gap_of_ne hs_p hr)
    (fun r hr => S.position_inl_mem_gap_of_ne hs_q hr) hpi hqi
  rw [hint, hlabel]

private lemma case_same_loop_left [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {i : ι} {u v : ℝ}
    (hp : S.Valid H (Sum.inr (i, u))) (hq : S.Valid H (Sum.inr (i, v))) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) (Sum.inr (i, u)) ω -
        modelY S H (fun k t ω => modelB ω k t) (Sum.inr (i, v)) ω) ^ 2 ∂(modelP ι) =
      S.labelVar (Sum.inr (i, u)) (Sum.inr (i, v)) := by
  let uN : NNReal := ⟨u, hp.1⟩
  let vN : NNReal := ⟨v, hq.1⟩
  let zN : NNReal := ⟨S.z i, le_of_lt (S.z_pos i)⟩
  have hgd : S.gapClock i ≤ S.gapClockEnd i := (S.gapClock_lt_gapClockEnd hH hS i).le
  have hdelta : (S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ) = S.delta i := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS i
  have hz : S.z i ≠ 0 := (S.z_pos i).ne'
  have hx' : S.z i + S.w i ≠ 0 := by linarith [S.w_pos i, S.z_pos i]
  have h_alg := alg_same_side_var (l := S.z i) (o := S.w i) (u := u) (u' := v)
    (v := |u - v|) hz hx' (by rw [sq_abs])
  have h_alg' := h_alg
  rw [sq_abs] at h_alg'
  have h_alg'' : ((u / S.z i - v / S.z i) ^ 2 * (S.w i * S.z i / (S.w i + S.z i)) +
      (|u - v| - (u - v) ^ 2 / S.z i)) =
      |u - v| - (u - v) ^ 2 / (S.w i + S.z i) := by
    simpa [mul_comm, add_comm] using h_alg'
  have hpi : S.position i (Sum.inr (i, u)) = S.w i + u := S.position_inr_self i u
  have hqi : S.position i (Sum.inr (i, v)) = S.w i + v := S.position_inr_self i v
  have hdiff : (S.w i + u) - (S.w i + v) = u - v := by ring
  have hvar : ((uN : ℝ) / (zN : ℝ) - (vN : ℝ) / (zN : ℝ)) ^ 2 *
        ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
      (|(uN : ℝ) - (vN : ℝ)| - ((uN : ℝ) - (vN : ℝ)) ^ 2 / (zN : ℝ)) =
      |(S.w i + u) - (S.w i + v)| -
        ((S.w i + u) - (S.w i + v)) ^ 2 / (S.w i + S.z i) := by
    rw [hdelta]
    dsimp [delta, uN, vN, zN]
    rw [hdiff]
    exact h_alg''
  have hint := S.integral_same_loop_same_side_case (p := Sum.inr (i, u)) (q := Sum.inr (i, v))
    (i := i) (k := some (i, true)) (l := zN) (u := uN) (v := vN)
    (pi := S.w i + u) (qi := S.w i + v)
    hgd (by change u ≤ S.z i; exact hp.2) (by change v ≤ S.z i; exact hq.2)
    (by change S.z i ≠ 0; exact (S.z_pos i).ne') (by simp)
    (fun ω => S.modelY_inr_decomp hp ω) (fun ω => S.modelY_inr_decomp hq ω) hvar
  have hlabel := S.labelVar_same_loop
    (p := Sum.inr (i, u)) (q := Sum.inr (i, v)) (i := i)
    (pi := S.w i + u) (qi := S.w i + v)
    (S.trunk_inr i u) (S.trunk_inr i v)
    (fun r hr => S.position_inr_of_ne hr u) (fun r hr => S.position_inr_of_ne hr v) hpi hqi
  rw [hint, hlabel]


private lemma case_same_loop_right_left [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {i : ι} {u y : ℝ}
    (hu0 : 0 < u) (huw : u < S.w i)
    (hp : S.Valid H (Sum.inl (S.c i + u)))
    (hq : S.Valid H (Sum.inr (i, y))) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) (Sum.inl (S.c i + u)) ω -
        modelY S H (fun k t ω => modelB ω k t) (Sum.inr (i, y)) ω) ^ 2 ∂(modelP ι) =
      S.labelVar (Sum.inl (S.c i + u)) (Sum.inr (i, y)) := by
  let uN : NNReal := ⟨u, hu0.le⟩
  let wN : NNReal := ⟨S.w i, (S.w_pos i).le⟩
  let yN : NNReal := ⟨y, hq.1⟩
  let zN : NNReal := ⟨S.z i, le_of_lt (S.z_pos i)⟩
  have hgd : S.gapClock i ≤ S.gapClockEnd i := (S.gapClock_lt_gapClockEnd hH hS i).le
  have hdelta : (S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ) = S.delta i := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS i
  have hw : S.w i ≠ 0 := (S.w_pos i).ne'
  have hz : S.z i ≠ 0 := (S.z_pos i).ne'
  have hx : S.w i + S.z i ≠ 0 := by linarith [S.w_pos i, S.z_pos i]
  have h_alg := alg_cross_var (w := S.w i) (z := S.z i) (u := u) (y := y) hw hz hx
  have hs_p : S.c i + u ∈ Ioo (S.c i) (S.c i + S.w i) := ⟨by linarith, by linarith⟩
  have hpi : S.position i (Sum.inl (S.c i + u)) = S.w i - u := by
    have h := S.position_inl_mem_gap_self hs_p
    rwa [show S.c i + u - S.c i = u by ring] at h
  have hqi : S.position i (Sum.inr (i, y)) = S.w i + y := S.position_inr_self i y
  have hdiff : (S.w i - u) - (S.w i + y) = -(u + y) := by ring
  have hvar : (u / S.w i - y / S.z i) ^ 2 *
        ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
      (u - u ^ 2 / S.w i) + (y - y ^ 2 / S.z i) =
      |(S.w i - u) - (S.w i + y)| -
        ((S.w i - u) - (S.w i + y)) ^ 2 / (S.w i + S.z i) := by
    rw [hdelta]
    dsimp [delta]
    rw [hdiff, abs_neg, show (-(u + y)) ^ 2 = (u + y) ^ 2 by ring,
      abs_of_nonneg (by linarith [hu0, hq.1])]
    exact h_alg
  have hint := S.integral_same_loop_diff_side_case (p := Sum.inl (S.c i + u))
    (q := Sum.inr (i, y)) (i := i) (kp := some (i, false)) (kq := some (i, true))
    (lp := wN) (lq := zN) (up := uN) (uq := yN)
    (pi := S.w i - u) (qi := S.w i + y)
    hgd (by change u ≤ S.w i; exact huw.le) (by change y ≤ S.z i; exact hq.2)
    (by change S.w i ≠ 0; exact hw) (by change S.z i ≠ 0; exact hz)
    (by simp) (by simp) (by simp)
    (fun ω => S.modelY_right_decomp hp hu0 huw ω)
    (fun ω => S.modelY_inr_decomp hq ω) hvar
  have hlabel := S.labelVar_same_loop
    (p := Sum.inl (S.c i + u)) (q := Sum.inr (i, y)) (i := i)
    (pi := S.w i - u) (qi := S.w i + y)
    (S.trunk_inl_mem_gap hs_p) (S.trunk_inr i y)
    (fun r hr => S.position_inl_mem_gap_of_ne hs_p hr)
    (fun r hr => S.position_inr_of_ne hr y) hpi hqi
  rw [hint, hlabel]

private lemma case_loop_right_noloop [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {i : ι} {u b : ℝ}
    (hu0 : 0 < u) (huw : u < S.w i) (hb : S.c i + S.w i ≤ b) (hnb : b ∉ S.gaps)
    (hp : S.Valid H (Sum.inl (S.c i + u)))
    (hq : S.Valid H (Sum.inl b)) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) (Sum.inl (S.c i + u)) ω -
        modelY S H (fun k t ω => modelB ω k t) (Sum.inl b) ω) ^ 2 ∂(modelP ι) =
      S.labelVar (Sum.inl (S.c i + u)) (Sum.inl b) := by
  let uN : NNReal := ⟨u, hu0.le⟩
  let wN : NNReal := ⟨S.w i, (S.w_pos i).le⟩
  let tb : NNReal := S.clock ⟨b, hq.1⟩
  have hgd : S.gapClock i ≤ S.gapClockEnd i := (S.gapClock_lt_gapClockEnd hH hS i).le
  have hdelta : (S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ) = S.delta i := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS i
  have hdt : S.gapClockEnd i ≤ tb := by
    have h := S.clock_mono_le hH hS
      (x := S.c i + S.w i) (y := b)
      (by linarith [S.c_nonneg i, S.w_pos i]) hq.1 hb
    change S.clock ⟨S.c i + S.w i, by linarith [S.c_nonneg i, S.w_pos i]⟩ ≤ tb
    simpa [tb] using h
  have hw : S.w i ≠ 0 := (S.w_pos i).ne'
  have hx : S.w i + S.z i ≠ 0 := by linarith [S.w_pos i, S.z_pos i]
  have h_alg := alg_bridge_right_var (w := S.w i) (z := S.z i) (u := u) hw hx
  have hs_p : S.c i + u ∈ Ioo (S.c i) (S.c i + S.w i) := ⟨by linarith, by linarith⟩
  have hpi : S.position i (Sum.inl (S.c i + u)) = S.w i - u := by
    have h := S.position_inl_mem_gap_self hs_p
    rwa [show S.c i + u - S.c i = u by ring] at h
  have hvar : (1 - (uN : ℝ) / (wN : ℝ)) ^ 2 *
        ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
      ((uN : ℝ) - (uN : ℝ) ^ 2 / (wN : ℝ)) =
      (S.w i - u) - (S.w i - u) ^ 2 / (S.w i + S.z i) := by
    rw [hdelta]
    dsimp [delta, uN, wN]
    exact h_alg
  have hmp : ∀ ω, modelY S H (fun k t ω => modelB ω k t) (Sum.inl (S.c i + u)) ω =
      modelB ω none (S.gapClock i) +
        (u / S.w i) * (modelB ω none (S.gapClockEnd i) - modelB ω none (S.gapClock i)) +
        (modelB ω (some (i, false)) uN - (u / S.w i) * modelB ω (some (i, false)) wN) := by
    intro ω
    simpa [uN, wN] using S.modelY_right_decomp hp hu0 huw ω
  have hmq : ∀ ω, modelY S H (fun k t ω => modelB ω k t) (Sum.inl b) ω =
      modelB ω none tb := by
    intro ω
    exact S.modelY_eq_outside (B := fun k t ω => modelB ω k t) hq hnb ω
  have hint := S.integral_loop_noloop_case (p := Sum.inl (S.c i + u)) (q := Sum.inl b)
    (i := i) (tb := tb) (k := some (i, false)) (l := wN) (u := uN) (posI := S.w i - u)
    hgd hdt (by change u ≤ S.w i; exact huw.le)
    (by change S.w i ≠ 0; exact hw) (by simp) hmp hmq hvar
  have hlabel := S.labelVar_loop_inl_after (H := H) hH hS
    (p := Sum.inl (S.c i + u)) (i := i) (b := b) (posI := S.w i - u)
    (S.trunk_inl_mem_gap hs_p)
    (fun r hr => S.position_inl_mem_gap_of_ne hs_p hr)
    hpi (by linarith [huw]) hb hnb
  have htbv : ((tb : NNReal) : ℝ) = S.clockR b := rfl
  have hgev : (S.gapClockEnd i : ℝ) = S.clockR (S.c i + S.w i) := rfl
  rw [hint, hlabel, htbv, hgev]

private lemma case_loop_left_noloop [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {i : ι} {y b : ℝ}
    (hb : S.c i + S.w i ≤ b) (hnb : b ∉ S.gaps)
    (hp : S.Valid H (Sum.inr (i, y)))
    (hq : S.Valid H (Sum.inl b)) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) (Sum.inr (i, y)) ω -
        modelY S H (fun k t ω => modelB ω k t) (Sum.inl b) ω) ^ 2 ∂(modelP ι) =
      S.labelVar (Sum.inr (i, y)) (Sum.inl b) := by
  let yN : NNReal := ⟨y, hp.1⟩
  let zN : NNReal := ⟨S.z i, le_of_lt (S.z_pos i)⟩
  let tb : NNReal := S.clock ⟨b, hq.1⟩
  have hgd : S.gapClock i ≤ S.gapClockEnd i := (S.gapClock_lt_gapClockEnd hH hS i).le
  have hdelta : (S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ) = S.delta i := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS i
  have hdt : S.gapClockEnd i ≤ tb := by
    have h := S.clock_mono_le hH hS
      (x := S.c i + S.w i) (y := b)
      (by linarith [S.c_nonneg i, S.w_pos i]) hq.1 hb
    change S.clock ⟨S.c i + S.w i, by linarith [S.c_nonneg i, S.w_pos i]⟩ ≤ tb
    simpa [tb] using h
  have hz : S.z i ≠ 0 := (S.z_pos i).ne'
  have hx : S.w i + S.z i ≠ 0 := by linarith [S.w_pos i, S.z_pos i]
  have h_alg := alg_bridge_left_var (w := S.w i) (z := S.z i) (u := y) hz hx
  have hpos_i : S.position i (Sum.inr (i, y)) = S.w i + y := S.position_inr_self i y
  have hvar : (1 - (yN : ℝ) / (zN : ℝ)) ^ 2 *
        ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
      ((yN : ℝ) - (yN : ℝ) ^ 2 / (zN : ℝ)) =
      (S.w i + y) - (S.w i + y) ^ 2 / (S.w i + S.z i) := by
    rw [hdelta]
    dsimp [delta, yN, zN]
    exact h_alg
  have hmp : ∀ ω, modelY S H (fun k t ω => modelB ω k t) (Sum.inr (i, y)) ω =
      modelB ω none (S.gapClock i) +
        (y / S.z i) * (modelB ω none (S.gapClockEnd i) - modelB ω none (S.gapClock i)) +
        (modelB ω (some (i, true)) yN -
          (y / S.z i) * modelB ω (some (i, true)) zN) := by
    intro ω
    simpa [yN, zN] using S.modelY_inr_decomp hp ω
  have hmq : ∀ ω, modelY S H (fun k t ω => modelB ω k t) (Sum.inl b) ω =
      modelB ω none tb := by
    intro ω
    exact S.modelY_eq_outside (B := fun k t ω => modelB ω k t) hq hnb ω
  have hint := S.integral_loop_noloop_case (p := Sum.inr (i, y)) (q := Sum.inl b)
    (i := i) (tb := tb) (k := some (i, true)) (l := zN) (u := yN) (posI := S.w i + y)
    hgd hdt (by change y ≤ S.z i; exact hp.2)
    (by change S.z i ≠ 0; exact hz) (by simp) hmp hmq hvar
  have hlabel := S.labelVar_loop_inl_after (H := H) hH hS
    (p := Sum.inr (i, y)) (i := i) (b := b) (posI := S.w i + y) (S.trunk_inr i y)
    (fun r hr => S.position_inr_of_ne hr y) hpos_i (by linarith [S.w_pos i, hp.1]) hb hnb
  have htbv : ((tb : NNReal) : ℝ) = S.clockR b := rfl
  have hgev : (S.gapClockEnd i : ℝ) = S.clockR (S.c i + S.w i) := rfl
  rw [hint, hlabel, htbv, hgev]

private lemma case_noloop_loop_right [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {j : ι} {a u : ℝ}
    (hu0 : 0 < u) (huw : u < S.w j) (haj : a ≤ S.c j) (hna : a ∉ S.gaps)
    (hp : S.Valid H (Sum.inl a))
    (hq : S.Valid H (Sum.inl (S.c j + u))) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) (Sum.inl a) ω -
        modelY S H (fun k t ω => modelB ω k t) (Sum.inl (S.c j + u)) ω) ^ 2 ∂(modelP ι) =
      S.labelVar (Sum.inl a) (Sum.inl (S.c j + u)) := by
  let uN : NNReal := ⟨u, hu0.le⟩
  let wN : NNReal := ⟨S.w j, (S.w_pos j).le⟩
  let ta : NNReal := S.clock ⟨a, hp.1⟩
  have hgd : S.gapClock j ≤ S.gapClockEnd j := (S.gapClock_lt_gapClockEnd hH hS j).le
  have hdelta : (S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ) = S.delta j := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS j
  have htag : ta ≤ S.gapClock j := by
    have h := S.clock_mono_le hH hS (x := a) (y := S.c j) hp.1 (S.c_nonneg j) haj
    change ta ≤ S.clock ⟨S.c j, S.c_nonneg j⟩
    simpa [ta] using h
  have hw : S.w j ≠ 0 := (S.w_pos j).ne'
  have hx : S.w j + S.z j ≠ 0 := by linarith [S.w_pos j, S.z_pos j]
  have h_alg := alg_loop_noise_var (l := S.w j) (o := S.z j) (u := u) hw hx
  have hs_q : S.c j + u ∈ Ioo (S.c j) (S.c j + S.w j) := ⟨by linarith, by linarith⟩
  have hpos_j : S.position j (Sum.inl (S.c j + u)) = S.w j - u := by
    have h := S.position_inl_mem_gap_self hs_q
    rwa [show S.c j + u - S.c j = u by ring] at h
  have hvar : ((uN : ℝ) / (wN : ℝ)) ^ 2 *
        ((S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ)) +
      ((uN : ℝ) - (uN : ℝ) ^ 2 / (wN : ℝ)) =
      u - u ^ 2 / (S.w j + S.z j) := by
    rw [hdelta]
    dsimp [delta, uN, wN]
    exact h_alg
  have hmp : ∀ ω, modelY S H (fun k t ω => modelB ω k t) (Sum.inl a) ω =
      modelB ω none ta := by
    intro ω
    exact S.modelY_eq_outside (B := fun k t ω => modelB ω k t) hp hna ω
  have hmq : ∀ ω, modelY S H (fun k t ω => modelB ω k t) (Sum.inl (S.c j + u)) ω =
      modelB ω none (S.gapClock j) +
        (u / S.w j) * (modelB ω none (S.gapClockEnd j) - modelB ω none (S.gapClock j)) +
        (modelB ω (some (j, false)) uN - (u / S.w j) * modelB ω (some (j, false)) wN) := by
    intro ω
    simpa [uN, wN] using S.modelY_right_decomp hq hu0 huw ω
  have hint := S.integral_noloop_loop_case (p := Sum.inl a) (q := Sum.inl (S.c j + u))
    (i := j) (ta := ta) (k := some (j, false)) (l := wN) (u := uN) (v := u)
    htag hgd (by change u ≤ S.w j; exact huw.le)
    (by change S.w j ≠ 0; exact hw) (by simp) hmp hmq hvar
  have hv : u = |S.w j - (S.w j - u)| := by
    rw [show S.w j - (S.w j - u) = u by ring, abs_of_pos hu0]
  have hlabel := S.labelVar_inl_loop_before (H := H) hH hS
    (a := a) (q := Sum.inl (S.c j + u)) (j := j) (posJ := S.w j - u) (v := u)
    (S.trunk_inl_mem_gap hs_q)
    (fun r hr => S.position_inl_mem_gap_of_ne hs_q hr) hpos_j hv hp.1 haj hna
  have htagv : ((ta : NNReal) : ℝ) = S.clockR a := rfl
  have hgjv : (S.gapClock j : ℝ) = S.clockR (S.c j) := rfl
  rw [hint, hlabel, htagv, hgjv]

private lemma case_noloop_loop_left [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {j : ι} {a y : ℝ}
    (haj : a ≤ S.c j) (hna : a ∉ S.gaps)
    (hp : S.Valid H (Sum.inl a))
    (hq : S.Valid H (Sum.inr (j, y))) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) (Sum.inl a) ω -
        modelY S H (fun k t ω => modelB ω k t) (Sum.inr (j, y)) ω) ^ 2 ∂(modelP ι) =
      S.labelVar (Sum.inl a) (Sum.inr (j, y)) := by
  let yN : NNReal := ⟨y, hq.1⟩
  let zN : NNReal := ⟨S.z j, le_of_lt (S.z_pos j)⟩
  let ta : NNReal := S.clock ⟨a, hp.1⟩
  have hgd : S.gapClock j ≤ S.gapClockEnd j := (S.gapClock_lt_gapClockEnd hH hS j).le
  have hdelta : (S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ) = S.delta j := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS j
  have htag : ta ≤ S.gapClock j := by
    have h := S.clock_mono_le hH hS (x := a) (y := S.c j) hp.1 (S.c_nonneg j) haj
    change ta ≤ S.clock ⟨S.c j, S.c_nonneg j⟩
    simpa [ta] using h
  have hz : S.z j ≠ 0 := (S.z_pos j).ne'
  have hx : S.z j + S.w j ≠ 0 := by linarith [S.w_pos j, S.z_pos j]
  have h_alg := alg_loop_noise_var (l := S.z j) (o := S.w j) (u := y) hz hx
  have h_alg' : (y / S.z j) ^ 2 * (S.w j * S.z j / (S.w j + S.z j)) +
      (y - y ^ 2 / S.z j) = y - y ^ 2 / (S.w j + S.z j) := by
    simpa [mul_comm, add_comm] using h_alg
  have hpos_j : S.position j (Sum.inr (j, y)) = S.w j + y := S.position_inr_self j y
  have hvar : ((yN : ℝ) / (zN : ℝ)) ^ 2 *
        ((S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ)) +
      ((yN : ℝ) - (yN : ℝ) ^ 2 / (zN : ℝ)) =
      y - y ^ 2 / (S.w j + S.z j) := by
    rw [hdelta]
    dsimp [delta, yN, zN]
    exact h_alg'
  have hmp : ∀ ω, modelY S H (fun k t ω => modelB ω k t) (Sum.inl a) ω =
      modelB ω none ta := by
    intro ω
    exact S.modelY_eq_outside (B := fun k t ω => modelB ω k t) hp hna ω
  have hmq : ∀ ω, modelY S H (fun k t ω => modelB ω k t) (Sum.inr (j, y)) ω =
      modelB ω none (S.gapClock j) +
        (y / S.z j) * (modelB ω none (S.gapClockEnd j) - modelB ω none (S.gapClock j)) +
        (modelB ω (some (j, true)) yN - (y / S.z j) * modelB ω (some (j, true)) zN) := by
    intro ω
    simpa [yN, zN] using S.modelY_inr_decomp hq ω
  have hint := S.integral_noloop_loop_case (p := Sum.inl a) (q := Sum.inr (j, y))
    (i := j) (ta := ta) (k := some (j, true)) (l := zN) (u := yN) (v := y)
    htag hgd (by change y ≤ S.z j; exact hq.2)
    (by change S.z j ≠ 0; exact hz) (by simp) hmp hmq hvar
  have hv : y = |S.w j - (S.w j + y)| := by
    rw [show S.w j - (S.w j + y) = -y by ring, abs_neg, abs_of_nonneg hq.1]
  have hlabel := S.labelVar_inl_loop_before (H := H) hH hS
    (a := a) (q := Sum.inr (j, y)) (j := j) (posJ := S.w j + y) (v := y)
    (S.trunk_inr j y) (fun r hr => S.position_inr_of_ne hr y) hpos_j hv hp.1 haj hna
  have htagv : ((ta : NNReal) : ℝ) = S.clockR a := rfl
  have hgjv : (S.gapClock j : ℝ) = S.clockR (S.c j) := rfl
  rw [hint, hlabel, htagv, hgjv]

private lemma case_loop_loop_generic [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {p q : ℝ ⊕ ι × ℝ} {i j : ι}
    {kp kq : Option (ι × Bool)} {lp lq up uq : NNReal}
    {posIp posJq v : ℝ}
    (hgi_di : S.gapClock i ≤ S.gapClockEnd i)
    (hdi_gj : S.gapClockEnd i ≤ S.gapClock j)
    (hgj_dj : S.gapClock j ≤ S.gapClockEnd j)
    (hup : up ≤ lp) (huq : uq ≤ lq) (hlp : (lp : ℝ) ≠ 0) (hlq : (lq : ℝ) ≠ 0)
    (hkp : kp ≠ none) (hkq : kq ≠ none) (hkpq : kp ≠ kq)
    (hmodelp : ∀ ω, modelY S H (fun k t ω => modelB ω k t) p ω =
      modelB ω none (S.gapClock i) +
        ((up : ℝ) / (lp : ℝ)) * (modelB ω none (S.gapClockEnd i) -
          modelB ω none (S.gapClock i)) +
        (modelB ω kp up - ((up : ℝ) / (lp : ℝ)) * modelB ω kp lp))
    (hmodelq : ∀ ω, modelY S H (fun k t ω => modelB ω k t) q ω =
      modelB ω none (S.gapClock j) +
        ((uq : ℝ) / (lq : ℝ)) * (modelB ω none (S.gapClockEnd j) -
          modelB ω none (S.gapClock j)) +
        (modelB ω kq uq - ((uq : ℝ) / (lq : ℝ)) * modelB ω kq lq))
    (hvarp : (1 - (up : ℝ) / (lp : ℝ)) ^ 2 *
          ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
        ((up : ℝ) - (up : ℝ) ^ 2 / (lp : ℝ)) =
      posIp - posIp ^ 2 / (S.w i + S.z i))
    (hvarq : ((uq : ℝ) / (lq : ℝ)) ^ 2 *
          ((S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ)) +
        ((uq : ℝ) - (uq : ℝ) ^ 2 / (lq : ℝ)) =
      v - v ^ 2 / (S.w j + S.z j))
    (htr_p : S.trunk p = S.trunk (Sum.inl (S.c i)))
    (hpos_other_p : ∀ r, r ≠ i → S.position r p = S.position r (Sum.inl (S.c i)))
    (hpos_ip : S.position i p = posIp) (hpos_ip_nonneg : 0 ≤ posIp)
    (htr_q : S.trunk q = S.trunk (Sum.inl (S.c j)))
    (hpos_other_q : ∀ r, r ≠ j → S.position r q = S.position r (Sum.inl (S.c j)))
    (hpos_jq : S.position j q = posJq)
    (hv : v = |S.w j - posJq|)
    (hle : S.c i + S.w i ≤ S.c j) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) p ω -
        modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2 ∂(modelP ι) =
      S.labelVar p q := by
  have hint := S.integral_loop_loop_case (p := p) (q := q) (i := i) (j := j)
    (kp := kp) (kq := kq) (lp := lp) (lq := lq) (up := up) (uq := uq)
    (posI := posIp) (v := v) hgi_di hdi_gj hgj_dj hup huq hlp hlq hkp hkq hkpq
    hmodelp hmodelq hvarp hvarq
  have hlabel := S.labelVar_loop_loop_after (H := H) hH hS
    (p := p) (q := q) (i := i) (j := j) (posIp := posIp) (posJq := posJq) (v := v)
    htr_p hpos_other_p hpos_ip hpos_ip_nonneg htr_q hpos_other_q hpos_jq hv hle
  rw [hint, hlabel]
  simp only [S.gapClock_coe, S.gapClockEnd_coe]


private lemma c_eq_imp_eq {i j : ι} (h : S.c i = S.c j) : i = j := by
  by_contra hij
  have hw : 0 < min (S.w i) (S.w j) := lt_min (S.w_pos i) (S.w_pos j)
  set t : ℝ := S.c i + min (S.w i) (S.w j) / 2
  have hti : t ∈ Ioo (S.c i) (S.c i + S.w i) := by
    constructor
    · dsimp [t]; linarith
    · dsimp [t]; linarith [min_le_left (S.w i) (S.w j), hw]
  have htj : t ∈ Ioo (S.c j) (S.c j + S.w j) := by
    rw [← h]
    constructor
    · dsimp [t]; linarith
    · dsimp [t]; linarith [min_le_right (S.w i) (S.w j), hw]
  exact (Set.disjoint_left.mp (S.disjoint hij) hti) htj

private lemma loop_order {i j : ι} (hij : i ≠ j) :
    S.c i + S.w i ≤ S.c j ∨ S.c j + S.w j ≤ S.c i := by
  rcases le_total (S.c i) (S.c j) with hle | hle
  · left
    by_contra hnot
    have hci_lt : S.c i < S.c j := lt_of_le_of_ne hle (fun heq => hij (S.c_eq_imp_eq heq))
    have hcj_lt : S.c j < S.c i + S.w i := lt_of_not_ge hnot
    exact S.c_not_mem_gaps j (mem_iUnion.mpr ⟨i, hci_lt, hcj_lt⟩)
  · right
    by_contra hnot
    have hcj_lt : S.c j < S.c i :=
      lt_of_le_of_ne hle (fun heq => hij (S.c_eq_imp_eq heq.symm))
    have hci_lt : S.c i < S.c j + S.w j := lt_of_not_ge hnot
    exact S.c_not_mem_gaps i (mem_iUnion.mpr ⟨j, hcj_lt, hci_lt⟩)

private lemma outside_vs_loop {h : ℝ} {i : ι} (hng : h ∉ S.gaps) :
    h ≤ S.c i ∨ S.c i + S.w i ≤ h := by
  by_cases hle : h ≤ S.c i
  · exact Or.inl hle
  · right
    have hci_lt : S.c i < h := lt_of_not_ge hle
    by_contra hnot
    exact hng (mem_iUnion.mpr ⟨i, hci_lt, lt_of_not_ge hnot⟩)

private lemma gapEnd_le_gapClock [Countable ι] {H : ℝ} (hH : 0 < H) (hS : ∀ i, S.c i + S.w i ≤ H)
    {i j : ι} (hle : S.c i + S.w i ≤ S.c j) :
    S.gapClockEnd i ≤ S.gapClock j := by
  have h := S.clock_mono_le hH hS (x := S.c i + S.w i) (y := S.c j)
    (by linarith [S.c_nonneg i, S.w_pos i]) (S.c_nonneg j) hle
  change S.clock ⟨S.c i + S.w i, by linarith [S.c_nonneg i, S.w_pos i]⟩ ≤
    S.clock ⟨S.c j, S.c_nonneg j⟩
  simpa using h

private lemma case_loop_loop_right_right [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {i j : ι} {u v : ℝ}
    (hu0 : 0 < u) (huw : u < S.w i) (hv0 : 0 < v) (hvw : v < S.w j)
    (hle : S.c i + S.w i ≤ S.c j)
    (hp : S.Valid H (Sum.inl (S.c i + u)))
    (hq : S.Valid H (Sum.inl (S.c j + v))) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) (Sum.inl (S.c i + u)) ω -
        modelY S H (fun k t ω => modelB ω k t) (Sum.inl (S.c j + v)) ω) ^ 2 ∂(modelP ι) =
      S.labelVar (Sum.inl (S.c i + u)) (Sum.inl (S.c j + v)) := by
  let uN : NNReal := ⟨u, hu0.le⟩
  let vN : NNReal := ⟨v, hv0.le⟩
  let wi : NNReal := ⟨S.w i, (S.w_pos i).le⟩
  let wj : NNReal := ⟨S.w j, (S.w_pos j).le⟩
  have hij : i ≠ j := by
    intro h
    subst h
    linarith [S.w_pos i, hle]
  have hgi_di : S.gapClock i ≤ S.gapClockEnd i := (S.gapClock_lt_gapClockEnd hH hS i).le
  have hgj_dj : S.gapClock j ≤ S.gapClockEnd j := (S.gapClock_lt_gapClockEnd hH hS j).le
  have hdi_gj : S.gapClockEnd i ≤ S.gapClock j := S.gapEnd_le_gapClock hH hS hle
  have hdelta_i : (S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ) = S.delta i := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS i
  have hdelta_j : (S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ) = S.delta j := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS j
  have hwi : S.w i ≠ 0 := (S.w_pos i).ne'
  have hwj : S.w j ≠ 0 := (S.w_pos j).ne'
  have hxi : S.w i + S.z i ≠ 0 := by linarith [S.w_pos i, S.z_pos i]
  have hxj : S.w j + S.z j ≠ 0 := by linarith [S.w_pos j, S.z_pos j]
  have hs_p : S.c i + u ∈ Ioo (S.c i) (S.c i + S.w i) := ⟨by linarith, by linarith⟩
  have hs_q : S.c j + v ∈ Ioo (S.c j) (S.c j + S.w j) := ⟨by linarith, by linarith⟩
  have hpi : S.position i (Sum.inl (S.c i + u)) = S.w i - u := by
    have h := S.position_inl_mem_gap_self hs_p
    rwa [show S.c i + u - S.c i = u by ring] at h
  have hpj : S.position j (Sum.inl (S.c j + v)) = S.w j - v := by
    have h := S.position_inl_mem_gap_self hs_q
    rwa [show S.c j + v - S.c j = v by ring] at h
  have hvarp : (1 - (uN : ℝ) / (wi : ℝ)) ^ 2 *
        ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
      ((uN : ℝ) - (uN : ℝ) ^ 2 / (wi : ℝ)) =
      (S.w i - u) - (S.w i - u) ^ 2 / (S.w i + S.z i) := by
    rw [hdelta_i]
    dsimp [delta, uN, wi]
    exact alg_bridge_right_var (w := S.w i) (z := S.z i) (u := u) hwi hxi
  have hvarq : ((vN : ℝ) / (wj : ℝ)) ^ 2 *
        ((S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ)) +
      ((vN : ℝ) - (vN : ℝ) ^ 2 / (wj : ℝ)) =
      v - v ^ 2 / (S.w j + S.z j) := by
    rw [hdelta_j]
    dsimp [delta, vN, wj]
    exact alg_loop_noise_var (l := S.w j) (o := S.z j) (u := v) hwj hxj
  have hvq : v = |S.w j - (S.w j - v)| := by
    rw [show S.w j - (S.w j - v) = v by ring, abs_of_pos hv0]
  exact S.case_loop_loop_generic (H := H) hH hS
    (p := Sum.inl (S.c i + u)) (q := Sum.inl (S.c j + v)) (i := i) (j := j)
    (kp := some (i, false)) (kq := some (j, false)) (lp := wi) (lq := wj)
    (up := uN) (uq := vN) (posIp := S.w i - u) (posJq := S.w j - v) (v := v)
    hgi_di hdi_gj hgj_dj (by change u ≤ S.w i; exact huw.le)
    (by change v ≤ S.w j; exact hvw.le)
    (by change S.w i ≠ 0; exact hwi) (by change S.w j ≠ 0; exact hwj)
    (by simp) (by simp) (by simp [hij])
    (fun ω => S.modelY_right_decomp hp hu0 huw ω)
    (fun ω => S.modelY_right_decomp hq hv0 hvw ω)
    hvarp hvarq
    (S.trunk_inl_mem_gap hs_p)
    (fun r hr => S.position_inl_mem_gap_of_ne hs_p hr) hpi (by linarith [huw])
    (S.trunk_inl_mem_gap hs_q)
    (fun r hr => S.position_inl_mem_gap_of_ne hs_q hr) hpj hvq hle


private lemma case_loop_loop_right_left [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {i j : ι} {u v : ℝ}
    (hu0 : 0 < u) (huw : u < S.w i)
    (hle : S.c i + S.w i ≤ S.c j)
    (hp : S.Valid H (Sum.inl (S.c i + u)))
    (hq : S.Valid H (Sum.inr (j, v))) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) (Sum.inl (S.c i + u)) ω -
        modelY S H (fun k t ω => modelB ω k t) (Sum.inr (j, v)) ω) ^ 2 ∂(modelP ι) =
      S.labelVar (Sum.inl (S.c i + u)) (Sum.inr (j, v)) := by
  let uN : NNReal := ⟨u, hu0.le⟩
  let vN : NNReal := ⟨v, hq.1⟩
  let wi : NNReal := ⟨S.w i, (S.w_pos i).le⟩
  let zj : NNReal := ⟨S.z j, le_of_lt (S.z_pos j)⟩
  have hij : i ≠ j := by
    intro h; subst h; linarith [S.w_pos i, hle]
  have hgi_di : S.gapClock i ≤ S.gapClockEnd i := (S.gapClock_lt_gapClockEnd hH hS i).le
  have hgj_dj : S.gapClock j ≤ S.gapClockEnd j := (S.gapClock_lt_gapClockEnd hH hS j).le
  have hdi_gj : S.gapClockEnd i ≤ S.gapClock j := S.gapEnd_le_gapClock hH hS hle
  have hdelta_i : (S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ) = S.delta i := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS i
  have hdelta_j : (S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ) = S.delta j := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS j
  have hwi : S.w i ≠ 0 := (S.w_pos i).ne'
  have hzj : S.z j ≠ 0 := (S.z_pos j).ne'
  have hxi : S.w i + S.z i ≠ 0 := by linarith [S.w_pos i, S.z_pos i]
  have hxj : S.z j + S.w j ≠ 0 := by linarith [S.w_pos j, S.z_pos j]
  have hs_p : S.c i + u ∈ Ioo (S.c i) (S.c i + S.w i) := ⟨by linarith, by linarith⟩
  have hpi : S.position i (Sum.inl (S.c i + u)) = S.w i - u := by
    have h := S.position_inl_mem_gap_self hs_p
    rwa [show S.c i + u - S.c i = u by ring] at h
  have hpos_jq : S.position j (Sum.inr (j, v)) = S.w j + v := S.position_inr_self j v
  have hvq : v = |S.w j - (S.w j + v)| := by
    rw [show S.w j - (S.w j + v) = -v by ring, abs_neg, abs_of_nonneg hq.1]
  have hvarp : (1 - (uN : ℝ) / (wi : ℝ)) ^ 2 *
        ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
      ((uN : ℝ) - (uN : ℝ) ^ 2 / (wi : ℝ)) =
      (S.w i - u) - (S.w i - u) ^ 2 / (S.w i + S.z i) := by
    rw [hdelta_i]
    dsimp [delta, uN, wi]
    exact alg_bridge_right_var (w := S.w i) (z := S.z i) (u := u) hwi hxi
  have hvarq : (v / S.z j) ^ 2 *
        ((S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ)) +
      (v - v ^ 2 / S.z j) =
      v - v ^ 2 / (S.w j + S.z j) := by
    rw [hdelta_j]
    dsimp [delta]
    have h_alg := alg_loop_noise_var (l := S.z j) (o := S.w j) (u := v) hzj hxj
    simpa [mul_comm, add_comm] using h_alg
  exact S.case_loop_loop_generic (H := H) hH hS
    (p := Sum.inl (S.c i + u)) (q := Sum.inr (j, v)) (i := i) (j := j)
    (kp := some (i, false)) (kq := some (j, true)) (lp := wi) (lq := zj)
    (up := uN) (uq := vN) (posIp := S.w i - u) (posJq := S.w j + v) (v := v)
    hgi_di hdi_gj hgj_dj (by change u ≤ S.w i; exact huw.le)
    (by change v ≤ S.z j; exact hq.2)
    (by change S.w i ≠ 0; exact hwi) (by change S.z j ≠ 0; exact hzj)
    (by simp) (by simp) (by simp [hij])
    (fun ω => S.modelY_right_decomp hp hu0 huw ω)
    (fun ω => S.modelY_inr_decomp hq ω)
    hvarp hvarq
    (S.trunk_inl_mem_gap hs_p)
    (fun r hr => S.position_inl_mem_gap_of_ne hs_p hr) hpi (by linarith [huw])
    (S.trunk_inr j v) (fun r hr => S.position_inr_of_ne hr v) hpos_jq hvq hle

private lemma case_loop_loop_left_left [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {i j : ι} {u v : ℝ}
    (hle : S.c i + S.w i ≤ S.c j)
    (hp : S.Valid H (Sum.inr (i, u)))
    (hq : S.Valid H (Sum.inr (j, v))) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) (Sum.inr (i, u)) ω -
        modelY S H (fun k t ω => modelB ω k t) (Sum.inr (j, v)) ω) ^ 2 ∂(modelP ι) =
      S.labelVar (Sum.inr (i, u)) (Sum.inr (j, v)) := by
  let uN : NNReal := ⟨u, hp.1⟩
  let vN : NNReal := ⟨v, hq.1⟩
  let zi : NNReal := ⟨S.z i, le_of_lt (S.z_pos i)⟩
  let zj : NNReal := ⟨S.z j, le_of_lt (S.z_pos j)⟩
  have hij : i ≠ j := by
    intro h; subst h; linarith [S.w_pos i, hle]
  have hgi_di : S.gapClock i ≤ S.gapClockEnd i := (S.gapClock_lt_gapClockEnd hH hS i).le
  have hgj_dj : S.gapClock j ≤ S.gapClockEnd j := (S.gapClock_lt_gapClockEnd hH hS j).le
  have hdi_gj : S.gapClockEnd i ≤ S.gapClock j := S.gapEnd_le_gapClock hH hS hle
  have hdelta_i : (S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ) = S.delta i := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS i
  have hdelta_j : (S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ) = S.delta j := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS j
  have hzi : S.z i ≠ 0 := (S.z_pos i).ne'
  have hzj : S.z j ≠ 0 := (S.z_pos j).ne'
  have hxi : S.w i + S.z i ≠ 0 := by linarith [S.w_pos i, S.z_pos i]
  have hxj : S.z j + S.w j ≠ 0 := by linarith [S.w_pos j, S.z_pos j]
  have hpos_ip : S.position i (Sum.inr (i, u)) = S.w i + u := S.position_inr_self i u
  have hpos_jq : S.position j (Sum.inr (j, v)) = S.w j + v := S.position_inr_self j v
  have hvq : v = |S.w j - (S.w j + v)| := by
    rw [show S.w j - (S.w j + v) = -v by ring, abs_neg, abs_of_nonneg hq.1]
  have hvarp : (1 - (uN : ℝ) / (zi : ℝ)) ^ 2 *
        ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
      ((uN : ℝ) - (uN : ℝ) ^ 2 / (zi : ℝ)) =
      (S.w i + u) - (S.w i + u) ^ 2 / (S.w i + S.z i) := by
    rw [hdelta_i]
    dsimp [delta, uN, zi]
    exact alg_bridge_left_var (w := S.w i) (z := S.z i) (u := u) hzi hxi
  have hvarq : (v / S.z j) ^ 2 *
        ((S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ)) +
      (v - v ^ 2 / S.z j) =
      v - v ^ 2 / (S.w j + S.z j) := by
    rw [hdelta_j]
    dsimp [delta]
    have h_alg := alg_loop_noise_var (l := S.z j) (o := S.w j) (u := v) hzj hxj
    simpa [mul_comm, add_comm] using h_alg
  exact S.case_loop_loop_generic (H := H) hH hS
    (p := Sum.inr (i, u)) (q := Sum.inr (j, v)) (i := i) (j := j)
    (kp := some (i, true)) (kq := some (j, true)) (lp := zi) (lq := zj)
    (up := uN) (uq := vN) (posIp := S.w i + u) (posJq := S.w j + v) (v := v)
    hgi_di hdi_gj hgj_dj (by change u ≤ S.z i; exact hp.2)
    (by change v ≤ S.z j; exact hq.2)
    (by change S.z i ≠ 0; exact hzi) (by change S.z j ≠ 0; exact hzj)
    (by simp) (by simp) (by simp [hij])
    (fun ω => S.modelY_inr_decomp hp ω)
    (fun ω => S.modelY_inr_decomp hq ω)
    hvarp hvarq
    (S.trunk_inr i u) (fun r hr => S.position_inr_of_ne hr u) hpos_ip
    (by linarith [S.w_pos i, hp.1])
    (S.trunk_inr j v) (fun r hr => S.position_inr_of_ne hr v) hpos_jq hvq hle


private lemma case_noloop_noloop [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hna : a ∉ S.gaps) (hnb : b ∉ S.gaps)
    (hp : S.Valid H (Sum.inl a)) (hq : S.Valid H (Sum.inl b)) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) (Sum.inl a) ω -
        modelY S H (fun k t ω => modelB ω k t) (Sum.inl b) ω) ^ 2 ∂(modelP ι) =
      S.labelVar (Sum.inl a) (Sum.inl b) := by
  let ta : NNReal := S.clock ⟨a, hp.1⟩
  let tb : NNReal := S.clock ⟨b, hq.1⟩
  have htab : ta ≤ tb := by
    have h := S.clock_mono_le hH hS (x := a) (y := b) hp.1 hq.1 hab
    change ta ≤ tb
    simpa [ta, tb] using h
  have hfun : (fun ω => (modelY S H (fun k t ω => modelB ω k t) (Sum.inl a) ω -
      modelY S H (fun k t ω => modelB ω k t) (Sum.inl b) ω) ^ 2) =
      fun ω => (modelB ω none tb - modelB ω none ta) ^ 2 := by
    funext ω
    rw [S.modelY_eq_outside (B := fun k t ω => modelB ω k t) hp hna ω,
      S.modelY_eq_outside (B := fun k t ω => modelB ω k t) hq hnb ω]
    ring
  rw [show (∫ ω, (modelY S H (fun k t ω => modelB ω k t) (Sum.inl a) ω -
      modelY S H (fun k t ω => modelB ω k t) (Sum.inl b) ω) ^ 2 ∂(modelP ι)) =
      ∫ ω, (modelB ω none tb - modelB ω none ta) ^ 2 ∂(modelP ι) from congrArg _ hfun,
    integral_sq_modelB_sub none htab]
  have hbase := S.labelVar_inl_outside hH hS ha0 hab hna hnb
  have htv : (tb : ℝ) = S.clockR b := rfl
  have hav : (ta : ℝ) = S.clockR a := rfl
  rw [hbase, htv, hav]

private lemma case_loop_loop_left_right [Countable ι] {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {i j : ι} {u v : ℝ}
    (hv0 : 0 < v) (hvw : v < S.w j)
    (hle : S.c i + S.w i ≤ S.c j)
    (hp : S.Valid H (Sum.inr (i, u)))
    (hq : S.Valid H (Sum.inl (S.c j + v))) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) (Sum.inr (i, u)) ω -
        modelY S H (fun k t ω => modelB ω k t) (Sum.inl (S.c j + v)) ω) ^ 2 ∂(modelP ι) =
      S.labelVar (Sum.inr (i, u)) (Sum.inl (S.c j + v)) := by
  let uN : NNReal := ⟨u, hp.1⟩
  let vN : NNReal := ⟨v, hv0.le⟩
  let zi : NNReal := ⟨S.z i, le_of_lt (S.z_pos i)⟩
  let wj : NNReal := ⟨S.w j, (S.w_pos j).le⟩
  have hij : i ≠ j := by
    intro h; subst h; linarith [S.w_pos i, hle]
  have hgi_di : S.gapClock i ≤ S.gapClockEnd i := (S.gapClock_lt_gapClockEnd hH hS i).le
  have hgj_dj : S.gapClock j ≤ S.gapClockEnd j := (S.gapClock_lt_gapClockEnd hH hS j).le
  have hdi_gj : S.gapClockEnd i ≤ S.gapClock j := S.gapEnd_le_gapClock hH hS hle
  have hdelta_i : (S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ) = S.delta i := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS i
  have hdelta_j : (S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ) = S.delta j := by
    simpa [gapClockEnd_coe, gapClock_coe] using S.clockR_gap_diff hH hS j
  have hzi : S.z i ≠ 0 := (S.z_pos i).ne'
  have hwj : S.w j ≠ 0 := (S.w_pos j).ne'
  have hxi : S.w i + S.z i ≠ 0 := by linarith [S.w_pos i, S.z_pos i]
  have hxj : S.w j + S.z j ≠ 0 := by linarith [S.w_pos j, S.z_pos j]
  have hs_q : S.c j + v ∈ Ioo (S.c j) (S.c j + S.w j) := ⟨by linarith, by linarith⟩
  have hpos_ip : S.position i (Sum.inr (i, u)) = S.w i + u := S.position_inr_self i u
  have hpos_jq : S.position j (Sum.inl (S.c j + v)) = S.w j - v := by
    have h := S.position_inl_mem_gap_self hs_q
    rwa [show S.c j + v - S.c j = v by ring] at h
  have hvq : v = |S.w j - (S.w j - v)| := by
    rw [show S.w j - (S.w j - v) = v by ring, abs_of_pos hv0]
  have hvarp : (1 - (uN : ℝ) / (zi : ℝ)) ^ 2 *
        ((S.gapClockEnd i : ℝ) - (S.gapClock i : ℝ)) +
      ((uN : ℝ) - (uN : ℝ) ^ 2 / (zi : ℝ)) =
      (S.w i + u) - (S.w i + u) ^ 2 / (S.w i + S.z i) := by
    rw [hdelta_i]
    dsimp [delta, uN, zi]
    exact alg_bridge_left_var (w := S.w i) (z := S.z i) (u := u) hzi hxi
  have hvarq : (v / S.w j) ^ 2 *
        ((S.gapClockEnd j : ℝ) - (S.gapClock j : ℝ)) +
      (v - v ^ 2 / S.w j) =
      v - v ^ 2 / (S.w j + S.z j) := by
    rw [hdelta_j]
    dsimp [delta]
    exact alg_loop_noise_var (l := S.w j) (o := S.z j) (u := v) hwj hxj
  exact S.case_loop_loop_generic (H := H) hH hS
    (p := Sum.inr (i, u)) (q := Sum.inl (S.c j + v)) (i := i) (j := j)
    (kp := some (i, true)) (kq := some (j, false)) (lp := zi) (lq := wj)
    (up := uN) (uq := vN) (posIp := S.w i + u) (posJq := S.w j - v) (v := v)
    hgi_di hdi_gj hgj_dj (by change u ≤ S.z i; exact hp.2)
    (by change v ≤ S.w j; exact hvw.le)
    (by change S.z i ≠ 0; exact hzi) (by change S.w j ≠ 0; exact hwj)
    (by simp) (by simp) (by simp [hij])
    (fun ω => S.modelY_inr_decomp hp ω)
    (fun ω => S.modelY_right_decomp hq hv0 hvw ω)
    hvarp hvarq
    (S.trunk_inr i u) (fun r hr => S.position_inr_of_ne hr u) hpos_ip
    (by linarith [S.w_pos i, hp.1])
    (S.trunk_inl_mem_gap hs_q)
    (fun r hr => S.position_inl_mem_gap_of_ne hs_q hr) hpos_jq hvq hle

/-- The variance of the difference of two labels of the model. -/
theorem integral_modelY_sub_sq [Countable ι] {H : ℝ} (hH : 0 < H) (hS : ∀ i, S.c i + S.w i ≤ H) {p q : ℝ ⊕ ι × ℝ}
    (hp : S.Valid H p) (hq : S.Valid H q) :
    ∫ ω, (modelY S H (fun k t ω => modelB ω k t) p ω - modelY S H (fun k t ω => modelB ω k t) q ω) ^ 2 ∂modelP ι =
      S.labelVar p q := by
  classical
  rcases p with h | ⟨i, y⟩
  · rcases q with k | ⟨j, z⟩
    · by_cases hgh : h ∈ S.gaps
      · obtain ⟨i, hs⟩ := mem_gaps_iff.mp hgh
        set u : ℝ := h - S.c i with hu_def
        have hform : h = S.c i + u := by
          dsimp [u]
          ring
        have hu0 : 0 < u := by dsimp [u]; linarith [hs.1]
        have huw : u < S.w i := by dsimp [u]; linarith [hs.2]
        rw [hform] at hp ⊢
        by_cases hgk : k ∈ S.gaps
        · obtain ⟨j, ht⟩ := mem_gaps_iff.mp hgk
          set v : ℝ := k - S.c j with hv_def
          have kform : k = S.c j + v := by
            dsimp [v]
            ring
          have hv0 : 0 < v := by dsimp [v]; linarith [ht.1]
          have hvw : v < S.w j := by dsimp [v]; linarith [ht.2]
          rw [kform] at hq ⊢
          by_cases hji : j = i
          · subst j
            exact S.case_same_loop_right hH hS hu0 huw hv0 hvw hp hq
          · have hij : i ≠ j := Ne.symm hji
            rcases S.loop_order hij with hle | hle
            · exact S.case_loop_loop_right_right hH hS hu0 huw hv0 hvw hle hp hq
            · have hsw := S.case_loop_loop_right_right hH hS hv0 hvw hu0 huw hle hq hp
              rw [S.modelY_sub_sq_symm (Sum.inl (S.c i + u)) (Sum.inl (S.c j + v)),
                S.labelVar_comm]
              exact hsw
        · rcases S.outside_vs_loop hgk (i := i) with hk_le | hle
          · have hsw := S.case_noloop_loop_right hH hS hu0 huw hk_le hgk hq hp
            rw [S.modelY_sub_sq_symm (Sum.inl (S.c i + u)) (Sum.inl k), S.labelVar_comm]
            exact hsw
          · exact S.case_loop_right_noloop hH hS hu0 huw hle hgk hp hq
      · by_cases hgk : k ∈ S.gaps
        · obtain ⟨j, ht⟩ := mem_gaps_iff.mp hgk
          set v : ℝ := k - S.c j with hv_def
          have kform : k = S.c j + v := by
            dsimp [v]
            ring
          have hv0 : 0 < v := by dsimp [v]; linarith [ht.1]
          have hvw : v < S.w j := by dsimp [v]; linarith [ht.2]
          rw [kform] at hq ⊢
          rcases S.outside_vs_loop hgh (i := j) with hh_le | hle
          · exact S.case_noloop_loop_right hH hS hv0 hvw hh_le hgh hp hq
          · have hsw := S.case_loop_right_noloop hH hS hv0 hvw hle hgh hq hp
            rw [S.modelY_sub_sq_symm (Sum.inl h) (Sum.inl (S.c j + v)), S.labelVar_comm]
            exact hsw
        · by_cases hkle : k ≤ h
          · have hsw := S.case_noloop_noloop hH hS hq.1 hkle hgk hgh hq hp
            rw [S.modelY_sub_sq_symm (Sum.inl h) (Sum.inl k), S.labelVar_comm]
            exact hsw
          · have hle : h ≤ k := le_of_not_ge hkle
            exact S.case_noloop_noloop hH hS hp.1 hle hgh hgk hp hq
    · by_cases hgh : h ∈ S.gaps
      · obtain ⟨i, hs⟩ := mem_gaps_iff.mp hgh
        set u : ℝ := h - S.c i with hu_def
        have hform : h = S.c i + u := by
          dsimp [u]
          ring
        have hu0 : 0 < u := by dsimp [u]; linarith [hs.1]
        have huw : u < S.w i := by dsimp [u]; linarith [hs.2]
        rw [hform] at hp ⊢
        by_cases hij : i = j
        · subst i
          exact S.case_same_loop_right_left hH hS hu0 huw hp hq
        · rcases S.loop_order hij with hle | hle
          · exact S.case_loop_loop_right_left hH hS hu0 huw hle hp hq
          · have hsw := S.case_loop_loop_left_right hH hS hu0 huw hle hq hp
            rw [S.modelY_sub_sq_symm (Sum.inl (S.c i + u)) (Sum.inr (j, z)),
              S.labelVar_comm]
            exact hsw
      · rcases S.outside_vs_loop hgh (i := j) with hh_le | hle
        · exact S.case_noloop_loop_left hH hS hh_le hgh hp hq
        · have hsw := S.case_loop_left_noloop hH hS hle hgh hq hp
          rw [S.modelY_sub_sq_symm (Sum.inl h) (Sum.inr (j, z)), S.labelVar_comm]
          exact hsw
  · rcases q with k | ⟨j, z⟩
    · by_cases hgk : k ∈ S.gaps
      · obtain ⟨j, ht⟩ := mem_gaps_iff.mp hgk
        set v : ℝ := k - S.c j with hv_def
        have kform : k = S.c j + v := by
          dsimp [v]
          ring
        have hv0 : 0 < v := by dsimp [v]; linarith [ht.1]
        have hvw : v < S.w j := by dsimp [v]; linarith [ht.2]
        rw [kform] at hq ⊢
        by_cases hji : j = i
        · subst j
          have hsw := S.case_same_loop_right_left hH hS hv0 hvw hq hp
          rw [S.modelY_sub_sq_symm (Sum.inr (i, y)) (Sum.inl (S.c i + v)),
            S.labelVar_comm]
          exact hsw
        · have hij : i ≠ j := Ne.symm hji
          rcases S.loop_order hij with hle | hle
          · exact S.case_loop_loop_left_right hH hS hv0 hvw hle hp hq
          · have hsw := S.case_loop_loop_right_left hH hS hv0 hvw hle hq hp
            rw [S.modelY_sub_sq_symm (Sum.inr (i, y)) (Sum.inl (S.c j + v)),
              S.labelVar_comm]
            exact hsw
      · rcases S.outside_vs_loop hgk (i := i) with hk_le | hle
        · have hsw := S.case_noloop_loop_left hH hS hk_le hgk hq hp
          rw [S.modelY_sub_sq_symm (Sum.inr (i, y)) (Sum.inl k), S.labelVar_comm]
          exact hsw
        · exact S.case_loop_left_noloop hH hS hle hgk hp hq
    · by_cases hij : i = j
      · subst i
        exact S.case_same_loop_left hH hS hp hq
      · rcases S.loop_order hij with hle | hle
        · exact S.case_loop_loop_left_left hH hS hle hp hq
        · have hsw := S.case_loop_loop_left_left hH hS hle hq hp
          rw [S.modelY_sub_sq_symm (Sum.inr (i, y)) (Sum.inr (j, z)), S.labelVar_comm]
          exact hsw

end SpineLoops

end LevyMaps
