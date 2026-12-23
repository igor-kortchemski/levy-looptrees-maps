module

public import Mathlib.Probability.BrownianMotion.Basic
public import BrownianMotion.Gaussian.BrownianMotion
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Hitting and exit estimates for Brownian motion
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}


private lemma gaussianReal_Ioo_le {v : ℝ≥0} (hv : v ≠ 0) {a c : ℝ} (hac : a ≤ c) :
    gaussianReal 0 v (Set.Ioo a c) ≤
      ENNReal.ofReal ((c - a) / Real.sqrt (2 * Real.pi * (v : ℝ))) := by
  rw [gaussianReal_apply_eq_integral 0 hv]
  have hdens : ∀ x : ℝ, gaussianPDFReal 0 v x ≤ 1 / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    intro x
    simp only [gaussianPDFReal_def, sub_zero, inv_eq_one_div]
    refine mul_le_of_le_one_right (div_nonneg zero_le_one (Real.sqrt_nonneg _)) ?_
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg x) (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (NNReal.coe_nonneg v)))
  have hint : IntegrableOn (gaussianPDFReal 0 v) (Set.Ioo a c) volume :=
    (integrable_gaussianPDFReal 0 v).restrict
  have hcint : IntegrableOn (fun _ : ℝ => 1 / Real.sqrt (2 * Real.pi * (v : ℝ)))
      (Set.Ioo a c) volume := integrableOn_const (by simp)
  have hle : ∫ x in Set.Ioo a c, gaussianPDFReal 0 v x ≤
      ∫ x in Set.Ioo a c, (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) :=
    setIntegral_mono_on hint hcint measurableSet_Ioo (fun x _ => hdens x)
  have hconst : ∫ x in Set.Ioo a c, (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) =
      (c - a) / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hac]
    ring
  exact ENNReal.ofReal_le_ofReal (hle.trans_eq hconst)

private lemma gaussianReal_Ioc_le {v : ℝ≥0} (hv : v ≠ 0) {a c : ℝ} (hac : a ≤ c) :
    gaussianReal 0 v (Set.Ioc a c) ≤
      ENNReal.ofReal ((c - a) / Real.sqrt (2 * Real.pi * (v : ℝ))) := by
  rw [gaussianReal_apply_eq_integral 0 hv]
  have hdens : ∀ x : ℝ, gaussianPDFReal 0 v x ≤ 1 / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    intro x
    simp only [gaussianPDFReal_def, sub_zero, inv_eq_one_div]
    refine mul_le_of_le_one_right (div_nonneg zero_le_one (Real.sqrt_nonneg _)) ?_
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg x) (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (NNReal.coe_nonneg v)))
  have hint : IntegrableOn (gaussianPDFReal 0 v) (Set.Ioc a c) volume :=
    (integrable_gaussianPDFReal 0 v).restrict
  have hcint : IntegrableOn (fun _ : ℝ => 1 / Real.sqrt (2 * Real.pi * (v : ℝ)))
      (Set.Ioc a c) volume := integrableOn_const (by simp)
  have hle : ∫ x in Set.Ioc a c, gaussianPDFReal 0 v x ≤
      ∫ x in Set.Ioc a c, (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) :=
    setIntegral_mono_on hint hcint measurableSet_Ioc (fun x _ => hdens x)
  have hconst : ∫ x in Set.Ioc a c, (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) =
      (c - a) / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hac]
    ring
  exact ENNReal.ofReal_le_ofReal (hle.trans_eq hconst)

private lemma gaussianReal_Ioc_real_le {v : ℝ≥0} (hv : v ≠ 0) {a c : ℝ} (hac : a ≤ c) :
    (gaussianReal 0 v).real (Set.Ioc a c) ≤
      (c - a) / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
  have hle := gaussianReal_Ioc_le hv hac
  calc (gaussianReal 0 v).real (Set.Ioc a c)
      = (gaussianReal 0 v (Set.Ioc a c)).toReal := rfl
    _ ≤ (ENNReal.ofReal ((c - a) / Real.sqrt (2 * Real.pi * (v : ℝ)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = (c - a) / Real.sqrt (2 * Real.pi * (v : ℝ)) := by
        rw [ENNReal.toReal_ofReal]
        exact div_nonneg (sub_nonneg.mpr hac) (Real.sqrt_nonneg _)

private lemma gaussianReal_Ici_le {v : ℝ≥0} (hv : 0 < v) {t : ℝ} (ht : 0 < t) :
    gaussianReal 0 v (Set.Ici t) ≤
      ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * (v : ℝ)))) := by
  have hvne : v ≠ 0 := ne_of_gt hv
  have hvpos : (0 : ℝ) < (v : ℝ) := hv
  let lam : ℝ := t / (v : ℝ)
  have hlam : 0 < lam := div_pos ht hvpos
  have hfun_meas : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (lam * (x - t))))
      (gaussianReal 0 v) := by
    fun_prop
  have hmarkov : gaussianReal 0 v (Set.Ici t) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (lam * (x - t))) ∂(gaussianReal 0 v) := by
    refine MeasureTheory.meas_le_lintegral₀ hfun_meas ?_
    intro x hx
    rw [Set.mem_Ici] at hx
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have : 0 ≤ lam * (x - t) := mul_nonneg hlam.le (sub_nonneg.mpr hx)
    simpa using this
  have hint : Integrable (fun x : ℝ => Real.exp (lam * (x - t))) (gaussianReal 0 v) := by
    have h := (integrable_exp_mul_gaussianReal (μ := 0) (v := v) lam).const_mul (Real.exp (-(lam * t)))
    convert h using 1
    ext x
    rw [show lam * (x - t) = -(lam * t) + lam * x by ring, Real.exp_add, mul_comm]
  have hnonneg : 0 ≤ᵐ[gaussianReal 0 v] fun x : ℝ => Real.exp (lam * (x - t)) :=
    ae_of_all _ fun _ => (Real.exp_pos _).le
  have hlintegral : ∫⁻ x, ENNReal.ofReal (Real.exp (lam * (x - t))) ∂(gaussianReal 0 v) =
      ENNReal.ofReal (∫ x, Real.exp (lam * (x - t)) ∂(gaussianReal 0 v)) :=
    (ofReal_integral_eq_lintegral_ofReal hint hnonneg).symm
  have hcalc : ∫ x, Real.exp (lam * (x - t)) ∂(gaussianReal 0 v) =
      Real.exp (-(t ^ 2) / (2 * (v : ℝ))) := by
    calc ∫ x, Real.exp (lam * (x - t)) ∂(gaussianReal 0 v)
        = ∫ x, Real.exp (-(lam * t)) * Real.exp (lam * x) ∂(gaussianReal 0 v) := by
            congr 1
            ext x
            rw [show lam * (x - t) = -(lam * t) + lam * x by ring, Real.exp_add]
        _ = Real.exp (-(lam * t)) * ∫ x, Real.exp (lam * x) ∂(gaussianReal 0 v) := by
            rw [integral_const_mul]
        _ = Real.exp (-(lam * t)) * Real.exp ((v : ℝ) * lam ^ 2 / 2) := by
            congr 1
            rw [show ∫ x, Real.exp (lam * x) ∂(gaussianReal 0 v) =
                mgf id (gaussianReal 0 v) lam by rfl, mgf_id_gaussianReal]
            simp
        _ = Real.exp (-(t ^ 2) / (2 * (v : ℝ))) := by
            rw [← Real.exp_add]
            congr 1
            simp only [lam]
            field_simp [hvne]
            ring
  calc gaussianReal 0 v (Set.Ici t)
      ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (lam * (x - t))) ∂(gaussianReal 0 v) := hmarkov
    _ = ENNReal.ofReal (∫ x, Real.exp (lam * (x - t)) ∂(gaussianReal 0 v)) := hlintegral
    _ = ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * (v : ℝ)))) := by rw [hcalc]


private lemma gaussianReal_Ici_real_le {v : ℝ≥0} (hv : 0 < v) {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 v).real (Set.Ici t) ≤ Real.exp (-(t ^ 2) / (2 * (v : ℝ))) := by
  have hle := gaussianReal_Ici_le hv ht
  calc (gaussianReal 0 v).real (Set.Ici t)
      = (gaussianReal 0 v (Set.Ici t)).toReal := rfl
    _ ≤ (ENNReal.ofReal (Real.exp (-(t ^ 2) / (2 * (v : ℝ))))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = Real.exp (-(t ^ 2) / (2 * (v : ℝ))) := by
        rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

private noncomputable def gridTime (H : ℝ≥0) (N k : ℕ) : ℝ≥0 :=
  (min k N : ℝ≥0) * (H / (N : ℝ≥0))

private lemma gaussianReal_abs_ge_real_le {v : ℝ≥0} (hv : 0 < v) {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 v).real {x : ℝ | t ≤ |x|} ≤
      2 * Real.exp (-(t ^ 2) / (2 * (v : ℝ))) := by
  have hset : {x : ℝ | t ≤ |x|} = {x : ℝ | t ≤ x} ∪ {x : ℝ | x ≤ -t} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      by_cases hx : 0 ≤ x
      · exact Or.inl (by rwa [abs_of_nonneg hx] at h)
      · right
        rw [abs_of_neg (lt_of_not_ge hx)] at h
        linarith
    · rintro (h | h)
      · exact le_trans h (le_abs_self x)
      · have hx : x ≤ 0 := by linarith
        rw [abs_of_nonpos hx]
        linarith
  have hsym : (gaussianReal 0 v).real {x : ℝ | x ≤ -t} =
      (gaussianReal 0 v).real (Set.Ici t) := by
    have hnegmap : (gaussianReal 0 v).map (fun x : ℝ => -x) = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := 0) (v := v)
    calc (gaussianReal 0 v).real {x : ℝ | x ≤ -t}
        = (gaussianReal 0 v).real {x : ℝ | t ≤ -x} := by
            congr 1; ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      _ = ((gaussianReal 0 v).map (fun x : ℝ => -x)).real (Set.Ici t) := by
            rw [map_measureReal_apply measurable_neg measurableSet_Ici]
            rfl
      _ = (gaussianReal 0 v).real (Set.Ici t) := by rw [hnegmap]
  have hIci : (gaussianReal 0 v).real (Set.Ici t) ≤
      Real.exp (-(t ^ 2) / (2 * (v : ℝ))) := gaussianReal_Ici_real_le hv ht
  have hleft : (gaussianReal 0 v).real {x : ℝ | t ≤ x} ≤
      Real.exp (-(t ^ 2) / (2 * (v : ℝ))) := by
    simpa [Set.Ici] using hIci
  calc (gaussianReal 0 v).real {x : ℝ | t ≤ |x|}
      ≤ (gaussianReal 0 v).real {x : ℝ | t ≤ x} +
          (gaussianReal 0 v).real {x : ℝ | x ≤ -t} := by
        rw [hset]; exact measureReal_union_le _ _
    _ = (gaussianReal 0 v).real {x : ℝ | t ≤ x} +
          (gaussianReal 0 v).real (Set.Ici t) := by rw [hsym]
    _ ≤ Real.exp (-(t ^ 2) / (2 * (v : ℝ))) +
          Real.exp (-(t ^ 2) / (2 * (v : ℝ))) := add_le_add hleft hIci
    _ = 2 * Real.exp (-(t ^ 2) / (2 * (v : ℝ))) := by ring

private lemma gridTime_mesh_sq {k : ℕ} (hk : 0 < k) :
    (((k : ℝ≥0) : ℝ) / ((k ^ 2 : ℕ) : ℝ)) = 1 / (k : ℝ) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  rw [NNReal.coe_natCast]
  push_cast
  field_simp [hkR]

private lemma gridTime_mono (H : ℝ≥0) (N : ℕ) : Monotone (gridTime H N) := by
  intro k₁ k₂ hk
  simp only [gridTime]
  gcongr

private lemma gridTime_le_endpoint (H : ℝ≥0) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    gridTime H N k ≤ H := by
  have hNne : (N : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  calc gridTime H N k = (min k N : ℝ≥0) * (H / (N : ℝ≥0)) := rfl
    _ ≤ (N : ℝ≥0) * (H / (N : ℝ≥0)) := by
        gcongr
        exact_mod_cast Nat.min_le_right k N
    _ = H := by rw [mul_div_cancel₀ _ hNne]

private lemma gridTime_endpoint (H : ℝ≥0) {N : ℕ} (hN : 0 < N) :
    gridTime H N N = H := by
  have hNne : (N : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  simp [gridTime, mul_div_cancel₀ _ hNne]

private lemma gridTime_zero (H : ℝ≥0) (N : ℕ) : gridTime H N 0 = 0 := by
  simp [gridTime]

private lemma gridTime_step (H : ℝ≥0) {N i : ℕ} (hi : i < N) :
    gridTime H N (i + 1) - gridTime H N i = H / (N : ℝ≥0) := by
  have h1 : min ((i + 1 : ℕ) : ℝ≥0) (N : ℝ≥0) = (i + 1 : ℕ) :=
    min_eq_left (by exact_mod_cast Nat.succ_le_of_lt hi)
  have h0 : min (i : ℝ≥0) (N : ℝ≥0) = (i : ℕ) :=
    min_eq_left (by exact_mod_cast le_of_lt hi)
  rw [gridTime, gridTime, h1, h0, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
    add_tsub_cancel_left]

private lemma exists_gridTime_close {H : ℝ≥0} (hH : 0 < H) {N : ℕ} (hN : 0 < N)
    {s : ℝ≥0} (hs : s ≤ H) :
    ∃ i ∈ Finset.range (N + 1),
      |(gridTime H N i : ℝ) - (s : ℝ)| ≤ (H : ℝ) / (N : ℝ) := by
  let m : ℝ := (H : ℝ) / (N : ℝ)
  have hHreal : 0 < (H : ℝ) := by exact_mod_cast hH
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm_pos : 0 < m := div_pos hHreal hNreal
  let x : ℝ := (s : ℝ) / m
  have hx_nonneg : 0 ≤ x := div_nonneg s.coe_nonneg hm_pos.le
  have hx_le : x ≤ (N : ℝ) := by
    dsimp [x, m]
    rw [div_le_iff₀ hm_pos]
    have hsR : (s : ℝ) ≤ (H : ℝ) := by exact_mod_cast hs
    have hNm : (N : ℝ) * ((H : ℝ) / (N : ℝ)) = (H : ℝ) := by
      field_simp [hNreal.ne']
    rw [hNm]
    exact hsR
  let i : ℕ := Nat.floor x
  have hi_leN : i ≤ N := by
    have : (i : ℝ) ≤ (N : ℝ) := (Nat.floor_le hx_nonneg).trans hx_le
    exact_mod_cast this
  refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi_leN), ?_⟩
  have hi_le_x : (i : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hx_lt_i1 : x < (i : ℝ) + 1 := Nat.lt_floor_add_one x
  have hgrid_coe : (gridTime H N i : ℝ) = (i : ℝ) * m := by
    have himin : min i N = i := Nat.min_eq_left hi_leN
    have hminR : min (i : ℝ≥0) (N : ℝ≥0) = (i : ℝ≥0) := by
      exact_mod_cast himin
    simp only [gridTime, hminR, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div]
    rfl
  have hgrid_le_s : (gridTime H N i : ℝ) ≤ (s : ℝ) := by
    rw [hgrid_coe]
    have hxm : x * m = (s : ℝ) := by dsimp [x]; field_simp [hm_pos.ne']
    have hmul := mul_le_mul_of_nonneg_right hi_le_x hm_pos.le
    simpa [hxm, mul_comm] using hmul
  have hxm : x * m = (s : ℝ) := by dsimp [x]; field_simp [hm_pos.ne']
  have hmul := mul_lt_mul_of_pos_right hx_lt_i1 hm_pos
  have hdiff : (s : ℝ) - (gridTime H N i : ℝ) < m := by
    rw [hgrid_coe]
    nlinarith [hmul, hxm]
  have hnonneg : (0 : ℝ) ≤ (s : ℝ) - (gridTime H N i : ℝ) := sub_nonneg.mpr hgrid_le_s
  rw [abs_sub_comm, abs_of_nonneg hnonneg]
  simpa [m] using le_of_lt hdiff

omit [MeasurableSpace Ω] in
private lemma eventually_grid_hits_above
    {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (W · ω))
    {H : ℝ≥0} (hH : 0 < H) {c ε : ℝ} (hε : 0 < ε) :
    ∀ ω, (∃ s ∈ Set.Icc (0 : ℝ≥0) H, c ≤ W s ω) →
      ∀ᶠ N in atTop, ∃ i ∈ Finset.range (N + 1), c - ε ≤ W (gridTime H N i) ω := by
  intro ω ⟨s, hs_mem, hcs⟩
  have hcompact : IsCompact (Set.Icc (0 : ℝ≥0) H) := isCompact_Icc
  have huc : UniformContinuousOn (fun s : ℝ≥0 => W s ω) (Set.Icc (0 : ℝ≥0) H) :=
    hcompact.uniformContinuousOn_of_continuous (hcont ω).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc ε hε
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  obtain ⟨M, hM⟩ := exists_nat_gt ((H : ℝ) / δ)
  have hMpos : 0 < M := by
    by_contra h
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h
    rw [hM0] at hM
    simp at hM
    exact (div_pos hHpos hδpos).not_gt hM
  refine eventually_atTop.mpr ⟨max M 1, fun N hN => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right M 1) hN)
  have hNM : M ≤ N := le_trans (le_max_left M 1) hN
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNM
  have hHdivM : (H : ℝ) / (M : ℝ) < δ := by
    rw [div_lt_iff₀ (by exact_mod_cast hMpos)]
    calc (H : ℝ) = ((H : ℝ) / δ) * δ := by field_simp [hδpos.ne']
      _ < (M : ℝ) * δ := mul_lt_mul_of_pos_right hM hδpos
      _ = δ * (M : ℝ) := by ring
  have hmesh : (H : ℝ) / (N : ℝ) < δ :=
    (div_le_div_of_nonneg_left hHpos.le (by exact_mod_cast hMpos) hMN).trans_lt hHdivM
  obtain ⟨i, hi_mem, hclose⟩ := exists_gridTime_close hH hNpos hs_mem.2
  have ht_mem : gridTime H N i ∈ Set.Icc (0 : ℝ≥0) H :=
    ⟨by exact zero_le, gridTime_le_endpoint H hNpos i⟩
  have hdist_t : dist (gridTime H N i) s < δ := by
    rw [NNReal.dist_eq]
    exact lt_of_le_of_lt hclose hmesh
  have hd := hδ _ ht_mem _ hs_mem hdist_t
  rw [Real.dist_eq] at hd
  have hW_gt : W s ω - ε < W (gridTime H N i) ω := by
    have := abs_lt.mp hd
    linarith
  exact ⟨i, hi_mem, le_of_lt (by linarith)⟩

omit [MeasurableSpace Ω] in
private lemma eventually_max_grid_increment_lt
    {W : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous (W · ω))
    {H : ℝ≥0} (hH : 0 < H) {η : ℝ} (hη : 0 < η) :
    ∀ ω, ∀ᶠ N in atTop, ∀ i < N,
      |W (gridTime H N (i + 1)) ω - W (gridTime H N i) ω| < η := by
  intro ω
  have hcompact : IsCompact (Set.Icc (0 : ℝ≥0) H) := isCompact_Icc
  have huc : UniformContinuousOn (fun s : ℝ≥0 => W s ω) (Set.Icc (0 : ℝ≥0) H) :=
    hcompact.uniformContinuousOn_of_continuous (hcont ω).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc η hη
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  obtain ⟨M, hM⟩ := exists_nat_gt ((H : ℝ) / δ)
  have hMpos : 0 < M := by
    by_contra h
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h
    rw [hM0] at hM
    simp at hM
    exact (div_pos hHpos hδpos).not_gt hM
  refine eventually_atTop.mpr ⟨max M 1, fun N hN i hi => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right M 1) hN)
  have hNM : M ≤ N := le_trans (le_max_left M 1) hN
  have hdist_t : dist (gridTime H N (i + 1)) (gridTime H N i) < δ := by
    rw [NNReal.dist_eq]
    have hle : gridTime H N i ≤ gridTime H N (i + 1) :=
      gridTime_mono H N (Nat.le_succ i)
    have hleR : (gridTime H N i : ℝ) ≤ (gridTime H N (i + 1) : ℝ) := by exact_mod_cast hle
    rw [abs_of_nonneg (sub_nonneg.mpr hleR)]
    have hstep := gridTime_step H hi
    have hstepR : (gridTime H N (i + 1) : ℝ) - (gridTime H N i : ℝ) =
        ((H : ℝ) / (N : ℝ)) := by
      rw [← NNReal.coe_sub hle, hstep, NNReal.coe_div, NNReal.coe_natCast]
    rw [hstepR]
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNM
    have hHdivM : (H : ℝ) / (M : ℝ) < δ := by
      rw [div_lt_iff₀ (by exact_mod_cast hMpos)]
      calc (H : ℝ) = ((H : ℝ) / δ) * δ := by field_simp [hδpos.ne']
        _ < (M : ℝ) * δ := mul_lt_mul_of_pos_right hM hδpos
        _ = δ * (M : ℝ) := by ring
    have hdiv_mono : (H : ℝ) / (N : ℝ) ≤ (H : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_left hHpos.le (by exact_mod_cast hMpos) hMN
    linarith
  have ht1 : gridTime H N (i + 1) ∈ Set.Icc (0 : ℝ≥0) H :=
    ⟨by exact zero_le, gridTime_le_endpoint H hNpos (i + 1)⟩
  have ht0 : gridTime H N i ∈ Set.Icc (0 : ℝ≥0) H :=
    ⟨by exact zero_le, gridTime_le_endpoint H hNpos i⟩
  have hd := hδ _ ht1 _ ht0 hdist_t
  rwa [Real.dist_eq] at hd

private lemma exists_measureReal_compl_le_of_eventually_mem
    (s : ℕ → Set Ω) (hs : ∀ n, MeasurableSet (s n))
    (h : ∀ ω, ∀ᶠ n in atTop, ω ∈ s n) {ε : ℝ} (hε : 0 < ε) :
    ∃ M, ∀ n ≥ M, P.real (s n)ᶜ ≤ ε := by
  classical
  let A : ℕ → Set Ω := fun M => ⋂ n ∈ Set.Ici M, s n
  have hA_meas : ∀ M, MeasurableSet (A M) := fun M =>
    MeasurableSet.biInter (Set.to_countable (Set.Ici M)) (fun n _ => hs n)
  have hA_mono : Monotone A := by
    intro M L hML
    refine Set.biInter_subset_biInter_left ?_
    exact Set.Ici_subset_Ici.mpr hML
  have hU : (⋃ M, A M) = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    rw [Set.mem_iUnion]
    obtain ⟨M, hM⟩ := eventually_atTop.mp (h ω)
    exact ⟨M, Set.mem_iInter₂.mpr (fun n hn => hM n hn)⟩
  have hlim : Tendsto (fun M => P (A M)) atTop (𝓝 (P Set.univ)) := by
    simpa [hU, Function.comp_def] using (tendsto_measure_iUnion_atTop (μ := P) hA_mono)
  have hlim1 : Tendsto (fun M => P (A M)) atTop (𝓝 1) := by
    simpa [hU] using hlim
  have hreal : Tendsto (fun M => P.real (A M)) atTop (𝓝 1) := by
    have hcont := (ENNReal.tendsto_toReal (a := (1 : ENNReal)) ENNReal.one_ne_top).comp hlim1
    simpa [Measure.real, Function.comp_def] using hcont
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hreal ε hε
  refine ⟨M, fun n hn => ?_⟩
  have hsub : (s n)ᶜ ⊆ (A M)ᶜ := by
    intro ω hω hA
    exact hω (Set.mem_iInter₂.mp hA n hn)
  have hle : P.real (s n)ᶜ ≤ P.real (A M)ᶜ := measureReal_mono hsub
  have hcompl : P.real (A M)ᶜ = P.real Set.univ - P.real (A M) :=
    measureReal_compl (hA_meas M)
  have hclose : |P.real (A M) - 1| < ε := by
    have := hM M le_rfl
    rwa [Real.dist_eq] at this
  have hA_le : P.real (A M) ≤ 1 := by simp
  have hreal_univ : P.real Set.univ = 1 := probReal_univ
  have hnonpos : P.real (A M) - 1 ≤ 0 := by linarith
  rw [abs_of_nonpos hnonpos] at hclose
  linarith

private lemma measureReal_iUnion_le_of_monotone
    {s : ℕ → Set Ω} (hmono : Monotone s) {C : ℝ} (hC : ∀ n, P.real (s n) ≤ C) :
    P.real (⋃ n, s n) ≤ C := by
  have hlim : Tendsto (fun n => P (s n)) atTop (𝓝 (P (⋃ n, s n))) :=
    tendsto_measure_iUnion_atTop (μ := P) hmono
  have hreal : Tendsto (fun n => P.real (s n)) atTop (𝓝 (P.real (⋃ n, s n))) := by
    have hcont := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ n, s n))).comp hlim
    simpa [Measure.real, Function.comp_def] using hcont
  exact le_of_tendsto' hreal hC

private lemma measureReal_le_of_forall_eventually_mem
    {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet (s n)) {A : Set Ω}
    (hA : ∀ ω ∈ A, ∀ᶠ n in atTop, ω ∈ s n) {C : ℝ} (hC : ∀ n, P.real (s n) ≤ C) :
    P.real A ≤ C := by
  classical
  let G : ℕ → Set Ω := fun M => ⋂ N ∈ Set.Ici M, s N
  have hG_meas : ∀ M, MeasurableSet (G M) := fun M =>
    MeasurableSet.biInter (Set.to_countable (Set.Ici M)) fun N _ => hs N
  have hG_mono : Monotone G := by
    intro M L hML
    refine Set.biInter_subset_biInter_left ?_
    exact Set.Ici_subset_Ici.mpr hML
  have hA_sub : A ⊆ ⋃ M, G M := by
    intro ω hω
    rw [Set.mem_iUnion]
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hA ω hω)
    exact ⟨M, Set.mem_iInter₂.mpr fun N hN => hM N hN⟩
  have hG_le : ∀ M, P.real (G M) ≤ C := fun M =>
    (measureReal_mono (Set.biInter_subset_of_mem (Set.mem_Ici.mpr le_rfl)
      (t := s) (s := Set.Ici M))).trans (hC M)
  calc P.real A ≤ P.real (⋃ M, G M) := measureReal_mono hA_sub
    _ ≤ C := measureReal_iUnion_le_of_monotone hG_mono hG_le

private def lowerHitA0 (h : ℝ) (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {v | v ⟨0, Nat.succ_pos m⟩ = 0 ∧
       (∀ j : Fin m, -h < v ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ∧
       v ⟨m, Nat.lt_succ_self m⟩ ≤ -h}

private lemma measurableSet_lowerHitA0 {h : ℝ} (m : ℕ) :
    MeasurableSet (lowerHitA0 h m) := by
  have h0 : MeasurableSet ({v : Fin (m + 1) → ℝ | v ⟨0, Nat.succ_pos m⟩ = 0} :
      Set (Fin (m + 1) → ℝ)) :=
    (measurable_pi_apply (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))) (measurableSet_singleton 0)
  have hprev : MeasurableSet ({v : Fin (m + 1) → ℝ |
      ∀ j : Fin m, -h < v ⟨j.1, Nat.lt_succ_of_lt j.2⟩} : Set (Fin (m + 1) → ℝ)) := by
    rw [show ({v : Fin (m + 1) → ℝ | ∀ j : Fin m, -h < v ⟨j.1, Nat.lt_succ_of_lt j.2⟩} :
        Set (Fin (m + 1) → ℝ)) =
        ⋂ j : Fin m, {v : Fin (m + 1) → ℝ | -h < v ⟨j.1, Nat.lt_succ_of_lt j.2⟩} by
      ext v; simp]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply _) measurableSet_Ioi
  have hlast : MeasurableSet ({v : Fin (m + 1) → ℝ |
      v ⟨m, Nat.lt_succ_self m⟩ ≤ -h} : Set (Fin (m + 1) → ℝ)) :=
    (measurable_pi_apply (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))) measurableSet_Iic
  exact MeasurableSet.inter h0 (MeasurableSet.inter hprev hlast)

private def upperHitA0 (b : ℝ) (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {v | v ⟨0, Nat.succ_pos m⟩ = 0 ∧
       (∀ j : Fin m, v ⟨j.1, Nat.lt_succ_of_lt j.2⟩ < b) ∧
       b ≤ v ⟨m, Nat.lt_succ_self m⟩}

private lemma measurableSet_upperHitA0 {b : ℝ} (m : ℕ) :
    MeasurableSet (upperHitA0 b m) := by
  have h0 : MeasurableSet ({v : Fin (m + 1) → ℝ | v ⟨0, Nat.succ_pos m⟩ = 0} :
      Set (Fin (m + 1) → ℝ)) :=
    (measurable_pi_apply (⟨0, Nat.succ_pos m⟩ : Fin (m + 1))) (measurableSet_singleton 0)
  have hprev : MeasurableSet ({v : Fin (m + 1) → ℝ |
      ∀ j : Fin m, v ⟨j.1, Nat.lt_succ_of_lt j.2⟩ < b} : Set (Fin (m + 1) → ℝ)) := by
    rw [show ({v : Fin (m + 1) → ℝ | ∀ j : Fin m, v ⟨j.1, Nat.lt_succ_of_lt j.2⟩ < b} :
        Set (Fin (m + 1) → ℝ)) =
        ⋂ j : Fin m, {v : Fin (m + 1) → ℝ | v ⟨j.1, Nat.lt_succ_of_lt j.2⟩ < b} by
      ext v; simp]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply _) measurableSet_Iio
  have hlast : MeasurableSet ({v : Fin (m + 1) → ℝ |
      b ≤ v ⟨m, Nat.lt_succ_self m⟩} : Set (Fin (m + 1) → ℝ)) :=
    (measurable_pi_apply (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))) measurableSet_Ici
  exact MeasurableSet.inter h0 (MeasurableSet.inter hprev hlast)

private lemma measureReal_inter_ge_sub_compl (A Z : Set Ω) :
    P.real A - P.real Zᶜ ≤ P.real (A ∩ Z) := by
  have hsub : A ⊆ (A ∩ Z) ∪ Zᶜ := by
    intro ω hω
    by_cases h : ω ∈ Z
    · exact Or.inl ⟨hω, h⟩
    · exact Or.inr h
  have hle : P.real A ≤ P.real (A ∩ Z) + P.real Zᶜ := by
    calc P.real A ≤ P.real ((A ∩ Z) ∪ Zᶜ) := measureReal_mono hsub
      _ ≤ P.real (A ∩ Z) + P.real Zᶜ := measureReal_union_le _ _
  linarith

private lemma measure_preimage_prod_eq
    {β : Type*} [MeasurableSpace β] {X : Ω → β} {Z₁ Z₂ : Ω → ℝ}
    (hX : Measurable X) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hZsym : P.map Z₁ = P.map Z₂)
    (hind₁ : IndepFun X Z₁ P) (hind₂ : IndepFun X Z₂ P)
    {E : Set (β × ℝ)} (hE : MeasurableSet E) :
    P ((fun ω => (X ω, Z₁ ω)) ⁻¹' E) = P ((fun ω => (X ω, Z₂ ω)) ⁻¹' E) := by
  calc P ((fun ω => (X ω, Z₁ ω)) ⁻¹' E)
      = P.map (fun ω => (X ω, Z₁ ω)) E := by
          rw [Measure.map_apply (hX.prodMk hZ₁) hE]
    _ = (P.map X).prod (P.map Z₁) E := by
          rw [hind₁.map_prod_eq_prod_map_map hX.aemeasurable hZ₁.aemeasurable]
    _ = (P.map X).prod (P.map Z₂) E := by rw [hZsym]
    _ = P.map (fun ω => (X ω, Z₂ ω)) E := by
          rw [hind₂.map_prod_eq_prod_map_map hX.aemeasurable hZ₂.aemeasurable]
    _ = P ((fun ω => (X ω, Z₂ ω)) ⁻¹' E) := by
          rw [Measure.map_apply (hX.prodMk hZ₂) hE]

omit [IsProbabilityMeasure P] in
private lemma setIntegral_eq_zero_of_indep_comp
    {β : Type*} [MeasurableSpace β] {X : Ω → β} {Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y P)
    (hYint : ∫ ω, Y ω ∂P = 0) {A0 : Set β} (hA0 : MeasurableSet A0) :
    ∫ ω in X ⁻¹' A0, Y ω ∂P = 0 := by
  let f : Ω → ℝ := (A0.indicator (1 : β → ℝ)) ∘ X
  have hf_meas : Measurable f := (measurable_one.indicator hA0).comp hX
  have hind' : f ⟂ᵢ[P] Y := by
    simpa [f] using hind.comp (measurable_one.indicator hA0) measurable_id
  have hprod : ∫ ω, f ω * Y ω ∂P = 0 := by
    change ∫ ω, (f * Y) ω ∂P = 0
    rw [hind'.integral_mul_eq_mul_integral hf_meas.aestronglyMeasurable hY.aestronglyMeasurable,
      hYint, mul_zero]
  have hA_meas : MeasurableSet (X ⁻¹' A0) := hA0.preimage hX
  rw [← hprod, ← integral_indicator hA_meas]
  congr 1
  ext ω
  by_cases h : X ω ∈ A0 <;> simp [f, Set.indicator, h]

private lemma brownian_grid_reflection_eq
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    {H : ℝ≥0} {N m : ℕ} (hN : 0 < N) (_hmN : m ≤ N)
    {A0 : Set (Fin (m + 1) → ℝ)} (hA0 : MeasurableSet A0)
    {B : Set ℝ} (hB : MeasurableSet B) :
    let t := gridTime H N
    let X : Ω → (Fin (m + 1) → ℝ) := fun ω j => W (t j.1) ω
    P {ω | X ω ∈ A0 ∧ W H ω ∈ B} =
      P {ω | X ω ∈ A0 ∧ (2 * W (t m) ω - W H ω) ∈ B} := by
  intro t X
  let Z : Ω → ℝ := W H - W (t m)
  let Zneg : Ω → ℝ := -Z
  have hX_meas : Measurable X := measurable_pi_iff.2 fun j => hWm (t j.1)
  have hZ_meas : Measurable Z := (hWm H).sub (hWm (t m))
  have hZn_meas : Measurable Zneg := measurable_neg.comp hZ_meas
  have htm_le : t m ≤ H := gridTime_le_endpoint H hN m
  have hZsym : P.map Z = P.map Zneg := by
    have hlaw : HasLaw Z (gaussianReal 0 (nndist (H : ℝ) (t m : ℝ))) P := by
      simpa [Z] using hW.hasLaw_sub H (t m)
    have hlaw_neg : HasLaw Zneg (gaussianReal 0 (nndist (H : ℝ) (t m : ℝ))) P := by
      have h := gaussianReal_neg hlaw
      simpa [Zneg] using h
    rw [hlaw.map_eq, hlaw_neg.map_eq]
  have hZ_indep : IndepFun Z X P := by
    have hshift := hW.indepFun_shift (t m)
    let φ : (ℝ≥0 → ℝ) → ℝ := fun F => F (H - t m)
    let ψ : (Set.Iic (t m) → ℝ) → (Fin (m + 1) → ℝ) :=
      fun v j => v ⟨t j.1, gridTime_mono H N (Nat.lt_succ_iff.mp j.2)⟩
    have hφ : Measurable φ := measurable_pi_apply _
    have hψ : Measurable ψ := measurable_pi_iff.2 fun j => measurable_pi_apply _
    have hcomp := hshift.comp hφ hψ
    refine hcomp.congr ?_ ?_
    · filter_upwards with ω
      simp only [Function.comp_apply, φ, Z, Pi.sub_apply]
      rw [add_tsub_cancel_of_le htm_le]
    · filter_upwards with ω
      rfl
  have hZneg_indep : IndepFun Zneg X P := by
    simpa [Zneg] using hZ_indep.neg_left
  let im : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let E : Set ((Fin (m + 1) → ℝ) × ℝ) :=
    {p | p.1 ∈ A0 ∧ p.1 im + p.2 ∈ B}
  have hE : MeasurableSet E := by
    refine MeasurableSet.inter (hA0.preimage measurable_fst) ?_
    exact hB.preimage (((measurable_pi_apply im).comp measurable_fst).add measurable_snd)
  have hset1 : {ω | X ω ∈ A0 ∧ W H ω ∈ B} = (fun ω => (X ω, Z ω)) ⁻¹' E := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, im, X, Z, Pi.sub_apply]
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨ha, ?_⟩
      have heq : W (gridTime H N m) ω + (W H ω - W (gridTime H N m) ω) = W H ω := by ring
      rwa [heq]
    · rintro ⟨ha, hb⟩
      refine ⟨ha, ?_⟩
      have heq : W (gridTime H N m) ω + (W H ω - W (gridTime H N m) ω) = W H ω := by ring
      rwa [← heq]
  have hset2 : {ω | X ω ∈ A0 ∧ (2 * W (t m) ω - W H ω) ∈ B} =
      (fun ω => (X ω, Zneg ω)) ⁻¹' E := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, im, X, Zneg, Z, Pi.sub_apply, Pi.neg_apply]
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨ha, ?_⟩
      have heq : W (gridTime H N m) ω + -(W H ω - W (gridTime H N m) ω) =
          2 * W (gridTime H N m) ω - W H ω := by ring
      rwa [heq]
    · rintro ⟨ha, hb⟩
      refine ⟨ha, ?_⟩
      have heq : W (gridTime H N m) ω + -(W H ω - W (gridTime H N m) ω) =
          2 * W (gridTime H N m) ω - W H ω := by ring
      rwa [← heq]
  rw [hset1, hset2]
  exact measure_preimage_prod_eq hX_meas hZ_meas hZn_meas hZsym hZ_indep.symm hZneg_indep.symm hE

private def exitSafeA0 (A B : ℝ) (i : ℕ) : Set (Fin i → ℝ) :=
  {v | ∀ j : Fin (i - 1), -A < v ⟨j.1 + 1, by omega⟩ ∧ v ⟨j.1 + 1, by omega⟩ < B}

private lemma measurableSet_exitSafeA0 (A B : ℝ) (i : ℕ) :
    MeasurableSet (exitSafeA0 A B i) := by
  have hset : exitSafeA0 A B i = ⋂ j : Fin (i - 1),
      ((fun v : Fin i → ℝ => v ⟨j.1 + 1, by omega⟩) ⁻¹' Set.Ioi (-A) ∩
        (fun v : Fin i → ℝ => v ⟨j.1 + 1, by omega⟩) ⁻¹' Set.Iio B) := by
    ext v
    simp [exitSafeA0]
  rw [hset]
  exact MeasurableSet.iInter fun j =>
    ((measurable_pi_apply _) measurableSet_Ioi).inter
      ((measurable_pi_apply _) measurableSet_Iio)

omit [MeasurableSpace Ω] in
private lemma exitSafe_eq_preimage {A B : ℝ} {H : ℝ≥0} {N i : ℕ} :
    {ω | ∀ j ∈ Finset.Icc 1 (i - 1),
        -A < W (gridTime H N j) ω ∧ W (gridTime H N j) ω < B} =
      (fun ω (j : Fin i) => W (gridTime H N j.1) ω) ⁻¹'
        exitSafeA0 A B i := by
  ext ω
  constructor
  · intro hω j
    have hjmem : j.1 + 1 ∈ Finset.Icc 1 (i - 1) := by
      rw [Finset.mem_Icc]
      have hlt : j.1 + 1 ≤ i - 1 := by omega
      exact ⟨by omega, hlt⟩
    exact hω (j.1 + 1) hjmem
  · intro hω j hj
    rw [Finset.mem_Icc] at hj
    have hjlt : j - 1 < i - 1 := by omega
    have := hω ⟨j - 1, hjlt⟩
    simpa [Nat.sub_add_cancel hj.1] using this

omit [IsProbabilityMeasure P] in
private lemma brownian_prefix_indep_increment
    (hW : IsPreBrownianReal W P)
    {H : ℝ≥0} {N i : ℕ} (hi1 : 1 ≤ i) :
    IndepFun (fun ω (j : Fin i) => W (gridTime H N j.1) ω)
      (fun ω => W (gridTime H N i) ω - W (gridTime H N (i - 1)) ω) P := by
  let t := gridTime H N
  let pref : Ω → (Fin i → ℝ) := fun ω j => W (t j.1) ω
  let Y : Ω → ℝ := fun ω => W (t i) ω - W (t (i - 1)) ω
  have ht_le : t (i - 1) ≤ t i := gridTime_mono H N (by omega)
  have hshift := hW.indepFun_shift (t (i - 1))
  let φ : (ℝ≥0 → ℝ) → ℝ := fun F => F (t i - t (i - 1))
  let ψ : (Set.Iic (t (i - 1)) → ℝ) → (Fin i → ℝ) :=
    fun v j => v ⟨t j.1, gridTime_mono H N (by omega)⟩
  have hφ : Measurable φ := measurable_pi_apply _
  have hψ : Measurable ψ := measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hcomp := hshift.comp hφ hψ
  have hcomp' : Y ⟂ᵢ[P] pref := by
    refine hcomp.congr ?_ ?_
    · filter_upwards with ω
      simp only [Function.comp_apply, φ, Y]
      rw [add_tsub_cancel_of_le ht_le]
    · filter_upwards with ω
      ext j
      rfl
  exact hcomp'.symm

omit [MeasurableSpace Ω] in
private lemma sum_Icc_one_sub (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, (f i - f (i - 1)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      simp

omit [MeasurableSpace Ω] in
private lemma stopped_sum_all (f : ℕ → ℝ) {N : ℕ} {S : ℕ → Prop} [DecidablePred S]
    (h : ∀ i ∈ Finset.Icc 1 N, S i) :
    f 0 + ∑ i ∈ Finset.Icc 1 N, (if S i then f i - f (i - 1) else 0) = f N := by
  have hsum : ∑ i ∈ Finset.Icc 1 N, (if S i then f i - f (i - 1) else 0) =
      ∑ i ∈ Finset.Icc 1 N, (f i - f (i - 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [h i hi]
  rw [hsum, sum_Icc_one_sub]
  ring

private lemma measurableSet_exitSafeAi (hWm : ∀ t, Measurable (W t))
    {A B : ℝ} {H : ℝ≥0} {N i : ℕ} :
    MeasurableSet {ω | ∀ j ∈ Finset.Icc 1 (i - 1),
      -A < W (gridTime H N j) ω ∧ W (gridTime H N j) ω < B} := by
  have hpref_meas : Measurable (fun ω (j : Fin i) => W (gridTime H N j.1) ω) :=
    measurable_pi_iff.2 fun j => hWm (gridTime H N j.1)
  have hEq := exitSafe_eq_preimage (W := W) (A := A) (B := B) (H := H) (N := N) (i := i)
  rw [hEq]
  exact (measurableSet_exitSafeA0 A B i).preimage hpref_meas

omit [MeasurableSpace Ω] in
private lemma stopped_sum_first (f : ℕ → ℝ) {N i0 : ℕ} (hi0 : i0 ∈ Finset.Icc 1 N)
    {S : ℕ → Prop} [DecidablePred S] (h : ∀ i ∈ Finset.Icc 1 N, S i ↔ i ≤ i0) :
    f 0 + ∑ i ∈ Finset.Icc 1 N, (if S i then f i - f (i - 1) else 0) = f i0 := by
  have hi0N : i0 ≤ N := (Finset.mem_Icc.mp hi0).2
  have hsum : ∑ i ∈ Finset.Icc 1 N, (if S i then f i - f (i - 1) else 0) =
      ∑ i ∈ Finset.Icc 1 i0, (f i - f (i - 1)) := by
    rw [← Finset.sum_filter]
    have hfilter : (Finset.Icc 1 N).filter (fun i => S i) = Finset.Icc 1 i0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hi1, hiN⟩, hSi⟩
        exact ⟨hi1, (h i (Finset.mem_Icc.mpr ⟨hi1, hiN⟩)).mp hSi⟩
      · rintro ⟨hi1, hile⟩
        exact ⟨⟨hi1, le_trans hile hi0N⟩, (h i (Finset.mem_Icc.mpr ⟨hi1, le_trans hile hi0N⟩)).mpr hile⟩
    rw [hfilter]
  rw [hsum, sum_Icc_one_sub]
  ring

omit [IsProbabilityMeasure P] in
private lemma hasLaw_increment (hW : IsPreBrownianReal W P)
    {H : ℝ≥0} {N i : ℕ} :
    HasLaw (fun ω => W (gridTime H N i) ω - W (gridTime H N (i - 1)) ω)
      (gaussianReal 0 (nndist (gridTime H N i : ℝ) (gridTime H N (i - 1) : ℝ))) P := by
  have h := hW.hasLaw_sub (gridTime H N i) (gridTime H N (i - 1))
  convert h using 2
  rfl

omit [IsProbabilityMeasure P] in
private lemma integral_sq_increment (hW : IsPreBrownianReal W P)
    {H : ℝ≥0} {N i : ℕ} :
    ∫ ω, (W (gridTime H N i) ω - W (gridTime H N (i - 1)) ω) ^ 2 ∂P =
      (nndist (gridTime H N i : ℝ) (gridTime H N (i - 1) : ℝ) : ℝ) := by
  let Y : Ω → ℝ := fun ω => W (gridTime H N i) ω - W (gridTime H N (i - 1)) ω
  have hlaw : HasLaw Y (gaussianReal 0 (nndist (gridTime H N i : ℝ) (gridTime H N (i - 1) : ℝ))) P := by
    simpa [Y] using hasLaw_increment (W := W) hW (H := H) (N := N) (i := i)
  have hmean : ∫ ω, Y ω ∂P = 0 := by
    change ∫ ω, (W (gridTime H N i) ω - W (gridTime H N (i - 1)) ω) ∂P = 0
    rw [integral_sub (hW.integrable_eval _) (hW.integrable_eval _),
      hW.integral_eval, hW.integral_eval, sub_zero]
  have hvar : Var[Y; P] = ∫ ω, Y ω ^ 2 ∂P := by
    rw [variance_eq_integral hlaw.aemeasurable]
    simp [hmean]
  rw [← hvar, hlaw.variance_eq]
  simp [variance_id_gaussianReal]

private lemma sum_nndist_gridTime {H : ℝ≥0} {N : ℕ} (hN : 0 < N) :
    ∑ i ∈ Finset.Icc 1 N, (nndist (gridTime H N i : ℝ) (gridTime H N (i - 1) : ℝ) : ℝ) =
      (H : ℝ) := by
  let t := gridTime H N
  have hterm : ∀ i ∈ Finset.Icc 1 N,
      (nndist (t i : ℝ) (t (i - 1) : ℝ) : ℝ) = (t i : ℝ) - (t (i - 1) : ℝ) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hle : t (i - 1) ≤ t i := gridTime_mono H N (by omega)
    have hleR : (t (i - 1) : ℝ) ≤ (t i : ℝ) := by exact_mod_cast hle
    have hnn : nndist (t i : ℝ) (t (i - 1) : ℝ) = t i - t (i - 1) := by
      rw [Real.nndist_eq]
      have hsub : (t i : ℝ) - (t (i - 1) : ℝ) = ((t i - t (i - 1) : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub hle]
      rw [hsub, Real.nnabs_of_nonneg (by positivity : (0 : ℝ) ≤ ((t i - t (i - 1) : ℝ≥0) : ℝ))]
      exact Real.toNNReal_coe
    rw [hnn, NNReal.coe_sub hle]
  have hsum : ∑ i ∈ Finset.Icc 1 N, ((t i : ℝ) - (t (i - 1) : ℝ)) = (H : ℝ) := by
    rw [sum_Icc_one_sub]
    simp [t, gridTime_endpoint H hN, gridTime_zero]
  rw [Finset.sum_congr rfl hterm, hsum]

omit [MeasurableSpace Ω] in
private lemma amgm_indicator_le {M I lam : ℝ} (hlam : 0 < lam) :
    M * I ≤ (lam / 2) * M ^ 2 + (1 / (2 * lam)) * I ^ 2 := by
  have h : (lam / 2) * M ^ 2 + (1 / (2 * lam)) * I ^ 2 - M * I =
      (lam * M - I) ^ 2 / (2 * lam) := by
    field_simp [hlam.ne']
    ring
  have hnonneg : 0 ≤ (lam * M - I) ^ 2 / (2 * lam) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

omit [IsProbabilityMeasure P] in
private lemma brownian_grid_stopped_integral_eq_zero
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    {A B : ℝ} (_hA : 0 < A) (_hB : 0 < B)
    {H : ℝ≥0} {N : ℕ} (_hN : 0 < N) :
    let t := gridTime H N
    let Y : ℕ → Ω → ℝ := fun i ω => W (t i) ω - W (t (i - 1)) ω
    let Ai : ℕ → Set Ω := fun i =>
      {ω | ∀ j ∈ Finset.Icc 1 (i - 1), -A < W (t j) ω ∧ W (t j) ω < B}
    ∫ ω, (W (t 0) ω + ∑ i ∈ Finset.Icc 1 N, (Ai i).indicator (Y i) ω) ∂P = 0 := by
  intro t Y Ai
  have hY_int : ∀ i : ℕ, Integrable (Y i) P := by
    intro i
    exact (hW.integrable_eval (t i)).sub (hW.integrable_eval (t (i - 1)))
  have hAi_eq : ∀ i : ℕ, Ai i =
      (fun ω (j : Fin i) => W (t j.1) ω) ⁻¹' exitSafeA0 A B i := by
    intro i
    simpa [t, Ai] using (exitSafe_eq_preimage (W := W) (A := A) (B := B) (H := H) (N := N) (i := i))
  have hAi_meas : ∀ i : ℕ, MeasurableSet (Ai i) := by
    intro i
    have hpref_meas : Measurable (fun ω (j : Fin i) => W (t j.1) ω) :=
      measurable_pi_iff.2 fun j => hWm (t j.1)
    rw [hAi_eq i]
    exact (measurableSet_exitSafeA0 A B i).preimage hpref_meas
  have hterm_zero : ∀ i ∈ Finset.Icc 1 N,
      ∫ ω, (Ai i).indicator (Y i) ω ∂P = 0 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hpref_meas : Measurable (fun ω (j : Fin i) => W (t j.1) ω) :=
      measurable_pi_iff.2 fun j => hWm (t j.1)
    have hIndep : IndepFun (fun ω (j : Fin i) => W (t j.1) ω) (Y i) P :=
      brownian_prefix_indep_increment (hW := hW) (H := H) (N := N) (i := i) hi1
    have hYint : ∫ ω, Y i ω ∂P = 0 := by
      change ∫ ω, (W (t i) ω - W (t (i - 1)) ω) ∂P = 0
      rw [integral_sub (hW.integrable_eval (t i)) (hW.integrable_eval (t (i - 1))),
        hW.integral_eval, hW.integral_eval, sub_zero]
    have hset_int : ∫ ω in (fun ω (j : Fin i) => W (t j.1) ω) ⁻¹' exitSafeA0 A B i,
        Y i ω ∂P = 0 :=
      setIntegral_eq_zero_of_indep_comp hpref_meas ((hWm (t i)).sub (hWm (t (i - 1))))
        hIndep hYint (measurableSet_exitSafeA0 A B i)
    rw [integral_indicator (hAi_meas i), hAi_eq i]
    exact hset_int
  have hsum_int : Integrable
      (fun ω => ∑ i ∈ Finset.Icc 1 N, (Ai i).indicator (Y i) ω) P := by
    refine integrable_finsetSum (Finset.Icc 1 N) fun i _ => ?_
    exact (hY_int i).indicator (hAi_meas i)
  calc ∫ ω, (W (t 0) ω + ∑ i ∈ Finset.Icc 1 N, (Ai i).indicator (Y i) ω) ∂P
      = ∫ ω, W (t 0) ω ∂P +
          ∫ ω, (∑ i ∈ Finset.Icc 1 N, (Ai i).indicator (Y i) ω) ∂P :=
        integral_add (hW.integrable_eval (t 0)) hsum_int
    _ = ∫ ω, W (t 0) ω ∂P +
          ∑ i ∈ Finset.Icc 1 N, ∫ ω, (Ai i).indicator (Y i) ω ∂P := by
        rw [integral_finsetSum (Finset.Icc 1 N) fun i hi => ?_]
        exact (hY_int i).indicator (hAi_meas i)
    _ = 0 := by
        rw [Finset.sum_eq_zero hterm_zero, add_zero, hW.integral_eval]

omit [IsProbabilityMeasure P] in
private lemma brownian_grid_increment_bad_le
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    {k : ℕ} (hk : 0 < k) {η : ℝ} (hη : 0 < η) :
    P.real {ω | ∃ i < k ^ 2,
        η ≤ |W (gridTime (k : ℝ≥0) (k ^ 2) (i + 1)) ω -
             W (gridTime (k : ℝ≥0) (k ^ 2) i) ω|}
      ≤ 2 * (k ^ 2 : ℝ) * Real.exp (-(η ^ 2) * (k : ℝ) / 2) := by
  let t := gridTime (k : ℝ≥0) (k ^ 2)
  let N := k ^ 2
  have hNpos : 0 < N := by positivity
  have hU_eq : {ω | ∃ i < N,
      η ≤ |W (t (i + 1)) ω - W (t i) ω|} =
      ⋃ i ∈ Finset.Icc 1 N, {ω | η ≤ |W (t i) ω - W (t (i - 1)) ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi, hle⟩
      refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simpa using hle
    · rintro ⟨m, hm, hle⟩
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      refine ⟨m - 1, ?_, ?_⟩
      · rw [Finset.mem_Icc] at hm; omega
      · simpa [Nat.sub_add_cancel hm1] using hle
  have hUnion_le : P.real {ω | ∃ i < N, η ≤ |W (t (i + 1)) ω - W (t i) ω|} ≤
      ∑ m ∈ Finset.Icc 1 N, P.real {ω | η ≤ |W (t m) ω - W (t (m - 1)) ω|} := by
    rw [hU_eq]
    exact measureReal_biUnion_finset_le (μ := P) (Finset.Icc 1 N)
      (fun m => {ω | η ≤ |W (t m) ω - W (t (m - 1)) ω|})
  have hterm : ∀ m ∈ Finset.Icc 1 N,
      P.real {ω | η ≤ |W (t m) ω - W (t (m - 1)) ω|} ≤
        2 * Real.exp (-(η ^ 2) * (k : ℝ) / 2) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    let X : Ω → ℝ := fun ω => W (t m) ω - W (t (m - 1)) ω
    have hX_meas : Measurable X := (hWm (t m)).sub (hWm (t (m - 1)))
    let v : ℝ≥0 := nndist (t m : ℝ) (t (m - 1) : ℝ)
    have hlaw : HasLaw X (gaussianReal 0 v) P := by
      simpa [X, v, t] using
        (hasLaw_increment (W := W) hW (H := (k : ℝ≥0)) (N := k ^ 2) (i := m))
    have hmeasSet : MeasurableSet {x : ℝ | η ≤ |x|} :=
      continuous_abs.measurable measurableSet_Ici
    have hEq : P.real {ω | η ≤ |X ω|} = (gaussianReal 0 v).real {x : ℝ | η ≤ |x|} := by
      calc P.real {ω | η ≤ |X ω|}
          = P.real (X ⁻¹' {x : ℝ | η ≤ |x|}) := rfl
        _ = (P.map X).real {x : ℝ | η ≤ |x|} :=
              (map_measureReal_apply hX_meas hmeasSet).symm
        _ = (gaussianReal 0 v).real {x : ℝ | η ≤ |x|} := by rw [hlaw.map_eq]
    have hvR : (v : ℝ) = 1 / (k : ℝ) := by
      have hle : t (m - 1) ≤ t m := gridTime_mono (k : ℝ≥0) (k ^ 2) (by omega)
      have hnn : v = t m - t (m - 1) := by
        change nndist (t m : ℝ) (t (m - 1) : ℝ) = t m - t (m - 1)
        rw [Real.nndist_eq]
        have hsub : (t m : ℝ) - (t (m - 1) : ℝ) = ((t m - t (m - 1) : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_sub hle]
        rw [hsub, Real.nnabs_of_nonneg (by positivity : (0 : ℝ) ≤ ((t m - t (m - 1) : ℝ≥0) : ℝ))]
        exact Real.toNNReal_coe
      have hmN : m ≤ k ^ 2 := by simpa [N] using (Finset.mem_Icc.mp hm).2
      have hstep : t m - t (m - 1) = (k : ℝ≥0) / (k ^ 2 : ℝ≥0) := by
        have h := gridTime_step (H := (k : ℝ≥0)) (N := k ^ 2) (i := m - 1) (by omega)
        simpa [t, Nat.sub_add_cancel hm1] using h
      rw [hnn, hstep, NNReal.coe_div]
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
      simp only [NNReal.coe_pow, NNReal.coe_natCast]
      change (k : ℝ) / ((k : ℝ) ^ 2) = 1 / (k : ℝ)
      field_simp [hkR]
    have hvpos : 0 < v := by
      rw [← NNReal.coe_pos, hvR]
      positivity
    rw [hEq]
    have hbound := gaussianReal_abs_ge_real_le hvpos hη
    have hexp : -(η ^ 2) / (2 * (v : ℝ)) = -(η ^ 2) * (k : ℝ) / 2 := by
      rw [hvR]
      field_simp
    rw [hexp] at hbound
    exact hbound
  have hsum_le : ∑ m ∈ Finset.Icc 1 N, P.real {ω | η ≤ |W (t m) ω - W (t (m - 1)) ω|} ≤
      ∑ _m ∈ Finset.Icc 1 N, (2 * Real.exp (-(η ^ 2) * (k : ℝ) / 2)) :=
    Finset.sum_le_sum hterm
  have hcard : ∑ _m ∈ Finset.Icc 1 N, (2 * Real.exp (-(η ^ 2) * (k : ℝ) / 2)) =
      2 * (k ^ 2 : ℝ) * Real.exp (-(η ^ 2) * (k : ℝ) / 2) := by
    rw [Finset.sum_const, Nat.card_Icc]
    simp [N]
    ring
  calc P.real {ω | ∃ i < k ^ 2,
        η ≤ |W (gridTime (k : ℝ≥0) (k ^ 2) (i + 1)) ω -
             W (gridTime (k : ℝ≥0) (k ^ 2) i) ω|}
      = P.real {ω | ∃ i < N, η ≤ |W (t (i + 1)) ω - W (t i) ω|} := by rfl
    _ ≤ ∑ m ∈ Finset.Icc 1 N, P.real {ω | η ≤ |W (t m) ω - W (t (m - 1)) ω|} := hUnion_le
    _ ≤ ∑ _m ∈ Finset.Icc 1 N, (2 * Real.exp (-(η ^ 2) * (k : ℝ) / 2)) := hsum_le
    _ = 2 * (k ^ 2 : ℝ) * Real.exp (-(η ^ 2) * (k : ℝ) / 2) := hcard

private lemma grid_exit_eventually_of_continuous_exit
    {f : ℝ≥0 → ℝ} (hf : Continuous f) {a b B : ℝ} (ha : 0 < a) (hB : 0 < B) (hBb : B < b)
    {s0 : ℝ≥0} (hs0pos : 0 < s0) (hbs0 : b ≤ f s0) (hlow : ∀ u ≤ s0, -a < f u) :
    ∀ᶠ k : ℕ in atTop, ∃ i ∈ Finset.Icc 1 (k ^ 2),
      B ≤ f (gridTime (k : ℝ≥0) (k ^ 2) i) ∧
        ∀ j ∈ Finset.Icc 1 (i - 1),
          -a < f (gridTime (k : ℝ≥0) (k ^ 2) j) ∧
            f (gridTime (k : ℝ≥0) (k ^ 2) j) < B := by
  have hdiff : 0 < f s0 - B := by linarith
  have hcontAt : ContinuousAt f s0 := hf.continuousAt
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcontAt (f s0 - B) hdiff
  let X : ℝ := max (s0 + δ / 2) (2 / δ)
  obtain ⟨M, hM⟩ := exists_nat_gt X
  refine eventually_atTop.mpr ⟨M, fun k hk => ?_⟩
  have hMk : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkX : X < (k : ℝ) := lt_of_lt_of_le hM hMk
  have hk_gt_s : (s0 : ℝ) + δ / 2 < (k : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hkX
  have hk_gt_two : 2 / δ < (k : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hkX
  have hkRpos : (0 : ℝ) < (k : ℝ) := by
    have h2δ : 0 < 2 / δ := div_pos (by norm_num) hδpos
    linarith
  have hkpos : 0 < k := by exact_mod_cast hkRpos
  have hHpos : (0 : ℝ≥0) < (k : ℝ≥0) := by exact_mod_cast hkpos
  have hNpos : 0 < k ^ 2 := by positivity
  let s : ℝ≥0 := ⟨(s0 : ℝ) + δ / 2, by positivity⟩
  have hs_le_H : s ≤ (k : ℝ≥0) := by
    change (s0 : ℝ) + δ / 2 ≤ (k : ℝ)
    exact le_of_lt hk_gt_s
  obtain ⟨i, hi_range, hclose⟩ :=
    exists_gridTime_close (H := (k : ℝ≥0)) hHpos (N := k ^ 2) hNpos hs_le_H
  have hmesh : (((k : ℝ≥0) : ℝ) / ((k ^ 2 : ℕ) : ℝ)) = 1 / (k : ℝ) :=
    gridTime_mesh_sq hkpos
  have hclose_le : |(gridTime (k : ℝ≥0) (k ^ 2) i : ℝ) - ((s0 : ℝ) + δ / 2)| ≤ 1 / (k : ℝ) := by
    have hc := hclose
    rw [hmesh] at hc
    rwa [show (s : ℝ) = (s0 : ℝ) + δ / 2 from rfl] at hc
  have hlt_mesh : (1 : ℝ) / (k : ℝ) < δ / 2 := by
    have hδk : 2 < δ * (k : ℝ) := by
      have := mul_lt_mul_of_pos_left hk_gt_two hδpos
      field_simp [hδpos.ne'] at this
      linarith
    rw [div_lt_iff₀ hkRpos]
    linarith
  have hclose_lt : |(gridTime (k : ℝ≥0) (k ^ 2) i : ℝ) - ((s0 : ℝ) + δ / 2)| < δ / 2 :=
    lt_of_le_of_lt hclose_le hlt_mesh
  have habs := abs_lt.mp hclose_lt
  have hti_gt_s0R : (s0 : ℝ) < (gridTime (k : ℝ≥0) (k ^ 2) i : ℝ) := by linarith
  have hti_lt_s0δ : (gridTime (k : ℝ≥0) (k ^ 2) i : ℝ) < (s0 : ℝ) + δ := by linarith
  let ti : ℝ≥0 := gridTime (k : ℝ≥0) (k ^ 2) i
  have hti_gt_s0 : s0 < ti := by exact_mod_cast hti_gt_s0R
  have hti_pos : 0 < ti := lt_trans hs0pos hti_gt_s0
  have hi_ne0 : i ≠ 0 := by
    intro hi0
    have : ti = 0 := by simp [ti, hi0, gridTime_zero]
    exact (ne_of_gt hti_pos) this
  have hi_ge1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi_ne0
  have hi_leN : i ≤ k ^ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_range)
  have hi_mem : i ∈ Finset.Icc 1 (k ^ 2) := Finset.mem_Icc.mpr ⟨hi_ge1, hi_leN⟩
  have hti_gtB : B < f ti := by
    have hleR : (s0 : ℝ) ≤ (ti : ℝ) := by exact_mod_cast le_of_lt hti_gt_s0
    have hdist : dist ti s0 < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hleR)]
      linarith
    have hd := hδ (x := ti) hdist
    rw [Real.dist_eq] at hd
    have := abs_lt.mp hd
    linarith
  have h_all_gt : ∀ j ∈ Finset.Icc 1 (k ^ 2), j ≤ i → -a < f (gridTime (k : ℝ≥0) (k ^ 2) j) := by
    intro j hj hji
    let tj : ℝ≥0 := gridTime (k : ℝ≥0) (k ^ 2) j
    have htj_le_ti : tj ≤ ti := gridTime_mono (k : ℝ≥0) (k ^ 2) hji
    by_cases hle : tj ≤ s0
    · exact hlow tj hle
    · have htj_gt_s0 : s0 < tj := lt_of_not_ge hle
      have htjR_gt : (s0 : ℝ) < (tj : ℝ) := by exact_mod_cast htj_gt_s0
      have htjR_lt : (tj : ℝ) < (s0 : ℝ) + δ := by
        have hleR : (tj : ℝ) ≤ (ti : ℝ) := by exact_mod_cast htj_le_ti
        linarith
      have hleR : (s0 : ℝ) ≤ (tj : ℝ) := by exact_mod_cast le_of_lt htj_gt_s0
      have hdist : dist tj s0 < δ := by
        rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hleR)]
        linarith
      have hd := hδ (x := tj) hdist
      rw [Real.dist_eq] at hd
      have := abs_lt.mp hd
      have hBlt : B < f tj := by linarith
      linarith
  have hi_out : ¬ (-a < f ti ∧ f ti < B) := by
    intro h
    linarith [hti_gtB, h.2]
  have hex : ∃ m ∈ Finset.Icc 1 (k ^ 2), ¬ (-a < f (gridTime (k : ℝ≥0) (k ^ 2) m) ∧
      f (gridTime (k : ℝ≥0) (k ^ 2) m) < B) := ⟨i, hi_mem, hi_out⟩
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_mem : m ∈ Finset.Icc 1 (k ^ 2) := hm_spec.1
  have hm_not : ¬ (-a < f (gridTime (k : ℝ≥0) (k ^ 2) m) ∧
      f (gridTime (k : ℝ≥0) (k ^ 2) m) < B) := hm_spec.2
  have hm_le_i : m ≤ i := by
    by_contra hnot
    have hlt : i < m := Nat.lt_of_not_ge hnot
    exact (Nat.find_min hex hlt) ⟨hi_mem, hi_out⟩
  have hm_gt : -a < f (gridTime (k : ℝ≥0) (k ^ 2) m) :=
    h_all_gt m hm_mem hm_le_i
  have hm_geB : B ≤ f (gridTime (k : ℝ≥0) (k ^ 2) m) := by
    by_contra hnot
    have hlt : f (gridTime (k : ℝ≥0) (k ^ 2) m) < B := lt_of_not_ge hnot
    exact hm_not ⟨hm_gt, hlt⟩
  refine ⟨m, hm_mem, hm_geB, ?_⟩
  intro j hj
  have hjm : j < m := by
    have := (Finset.mem_Icc.mp hj).2
    have hm1 := (Finset.mem_Icc.mp hm_mem).1
    omega
  have hj_mem : j ∈ Finset.Icc 1 (k ^ 2) := by
    rw [Finset.mem_Icc]
    exact ⟨(Finset.mem_Icc.mp hj).1,
      le_trans (le_of_lt hjm) (Finset.mem_Icc.mp hm_mem).2⟩
  by_contra hnotin
  exact (Nat.find_min hex hjm) ⟨hj_mem, hnotin⟩

private lemma brownian_grid_exit_above_le
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hW0 : ∀ᵐ ω ∂P, W 0 ω = 0)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    {H : ℝ≥0} {N : ℕ} (hN : 0 < N)
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) :
    P.real {ω | ∃ i ∈ Finset.Icc 1 N, B ≤ W (gridTime H N i) ω ∧
        ∀ j ∈ Finset.Icc 1 (i - 1), -A < W (gridTime H N j) ω ∧ W (gridTime H N j) ω < B}
      ≤ (A + η + (lam / 2) * (H : ℝ) +
          (1 / (2 * lam)) * P.real {ω | ∃ i < N,
            η ≤ |W (gridTime H N (i + 1)) ω - W (gridTime H N i) ω|}) / (A + B) := by
  classical
  let t := gridTime H N
  let g : ℕ → Ω → ℝ := fun k => W (t k)
  let Y : ℕ → Ω → ℝ := fun i ω => g i ω - g (i - 1) ω
  let Ai : ℕ → Set Ω := fun i =>
    {ω | ∀ j ∈ Finset.Icc 1 (i - 1), -A < g j ω ∧ g j ω < B}
  let T : Ω → ℝ := fun ω => g 0 ω + ∑ i ∈ Finset.Icc 1 N, (Ai i).indicator (Y i) ω
  let Z0 : Set Ω := {ω | g 0 ω = 0}
  have hAi_meas : ∀ i : ℕ, MeasurableSet (Ai i) := by
    intro i
    simpa [Ai, g, t] using
      (measurableSet_exitSafeAi (W := W) hWm (A := A) (B := B) (H := H) (N := N) (i := i))
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k => hWm (t k)
  have hY_meas : ∀ i : ℕ, Measurable (Y i) := fun i => (hg_meas i).sub (hg_meas (i - 1))
  have hY_int : ∀ i : ℕ, Integrable (Y i) P := fun i =>
    (hW.integrable_eval (t i)).sub (hW.integrable_eval (t (i - 1)))
  have hY_sq_int : ∀ i : ℕ, Integrable (fun ω => (Y i ω) ^ 2) P := by
    intro i
    have hmem : MemLp (Y i) 2 P := by
      refine (hasLaw_increment (W := W) hW (H := H) (N := N) (i := i)).memLp ?_
      exact memLp_id_gaussianReal 2
    exact hmem.integrable_sq
  have hIcc_ne : (Finset.Icc 1 N).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let M : Ω → ℝ := fun ω => (Finset.Icc 1 N).sup' hIcc_ne (fun i => |Y i ω|)
  have hsum_ind_int : Integrable
      (fun ω => ∑ i ∈ Finset.Icc 1 N, (Ai i).indicator (Y i) ω) P := by
    refine integrable_finsetSum (Finset.Icc 1 N) fun i _ => ?_
    exact (hY_int i).indicator (hAi_meas i)
  have hT_int : Integrable T P := by
    have h0 : Integrable (g 0) P := hW.integrable_eval (t 0)
    refine (h0.add hsum_ind_int).congr ?_
    filter_upwards with ω
    simp [T]
  have hInt_T : ∫ ω, T ω ∂P = 0 := by
    simpa [T, Y, Ai, g, t] using
      (brownian_grid_stopped_integral_eq_zero (W := W) hW hWm hA hB hN)
  have hZ0_meas : MeasurableSet Z0 := by
    change MeasurableSet (g 0 ⁻¹' {0})
    exact (hg_meas 0) (measurableSet_singleton 0)
  have hZ0_null : P Z0ᶜ = 0 := by
    have h0 : ∀ᵐ ω ∂P, W 0 ω = 0 := hW0
    rw [ae_iff] at h0
    have hset : Z0ᶜ = {ω | ¬ W 0 ω = 0} := by
      ext ω
      simp [Z0, g, t, gridTime_zero]
    rw [hset]
    exact h0
  have hZ0_real : P.real Z0ᶜ = 0 := by simp [Measure.real, hZ0_null]
  let Above : Set Ω := {ω | ω ∈ Z0 ∧ ∃ i ∈ Finset.Icc 1 N, B ≤ g i ω ∧ ω ∈ Ai i}
  let Below : Set Ω := {ω | ω ∈ Z0 ∧ ∃ i ∈ Finset.Icc 1 N, g i ω ≤ -A ∧ ω ∈ Ai i}
  let None : Set Ω := {ω | ω ∈ Z0 ∧ ∀ i ∈ Finset.Icc 1 N, -A < g i ω ∧ g i ω < B}
  have hAbove_meas : MeasurableSet Above := by
    have hU : MeasurableSet (⋃ i ∈ Finset.Icc 1 N, (Ai i ∩ {ω | B ≤ g i ω})) :=
      MeasurableSet.biUnion (Finset.Icc 1 N).countable_toSet fun i _ =>
        (hAi_meas i).inter ((hg_meas i) measurableSet_Ici)
    have heq : Above = Z0 ∩ ⋃ i ∈ Finset.Icc 1 N, (Ai i ∩ {ω | B ≤ g i ω}) := by
      ext ω; simp [Above, and_assoc, and_left_comm, and_comm]
    rw [heq]
    exact hZ0_meas.inter hU
  have hBelow_meas : MeasurableSet Below := by
    have hU : MeasurableSet (⋃ i ∈ Finset.Icc 1 N, (Ai i ∩ {ω | g i ω ≤ -A})) :=
      MeasurableSet.biUnion (Finset.Icc 1 N).countable_toSet fun i _ =>
        (hAi_meas i).inter ((hg_meas i) measurableSet_Iic)
    have heq : Below = Z0 ∩ ⋃ i ∈ Finset.Icc 1 N, (Ai i ∩ {ω | g i ω ≤ -A}) := by
      ext ω; simp [Below, and_assoc, and_left_comm, and_comm]
    rw [heq]
    exact hZ0_meas.inter hU
  have hNone_meas : MeasurableSet None := by
    have hU : MeasurableSet {ω | ∀ i ∈ Finset.Icc 1 N, -A < g i ω ∧ g i ω < B} := by
      rw [show {ω | ∀ i ∈ Finset.Icc 1 N, -A < g i ω ∧ g i ω < B} =
          ⋂ i ∈ Finset.Icc 1 N, ({ω | -A < g i ω} ∩ {ω | g i ω < B}) by ext ω; simp]
      exact MeasurableSet.biInter (Finset.Icc 1 N).countable_toSet fun i _ =>
        ((hg_meas i) measurableSet_Ioi).inter ((hg_meas i) measurableSet_Iio)
    have heq : None = Z0 ∩ {ω | ∀ i ∈ Finset.Icc 1 N, -A < g i ω ∧ g i ω < B} := by
      ext ω; simp [None]
    rw [heq]
    exact hZ0_meas.inter hU
  have first_exit_set : ∀ {ω : Ω} {i0 : ℕ}, i0 ∈ Finset.Icc 1 N → ω ∈ Ai i0 →
      (B ≤ g i0 ω ∨ g i0 ω ≤ -A) →
      ∀ k ∈ Finset.Icc 1 N, (ω ∈ Ai k ↔ k ≤ i0) := by
    intro ω i0 hi0 hAi0 hout k hk
    have hAi0' : ∀ j ∈ Finset.Icc 1 (i0 - 1), -A < g j ω ∧ g j ω < B := by
      simpa [Ai] using hAi0
    constructor
    · intro hAik
      have hAik' : ∀ j ∈ Finset.Icc 1 (k - 1), -A < g j ω ∧ g j ω < B := by
        simpa [Ai] using hAik
      by_contra hnot
      have hlt : i0 < k := lt_of_not_ge hnot
      have hi0mem : i0 ∈ Finset.Icc 1 (k - 1) := by
        rw [Finset.mem_Icc]
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk2 : k ≤ N := (Finset.mem_Icc.mp hk).2
        have hi1 : 1 ≤ i0 := (Finset.mem_Icc.mp hi0).1
        omega
      have hins := hAik' i0 hi0mem
      rcases hout with hup | hdown
      · linarith [hins.2]
      · linarith [hins.1]
    · intro hle j hj
      have hjm : j < i0 := by
        rw [Finset.mem_Icc] at hj
        omega
      have hjmem : j ∈ Finset.Icc 1 (i0 - 1) := by
        rw [Finset.mem_Icc]
        have hi1 : 1 ≤ i0 := (Finset.mem_Icc.mp hi0).1
        rw [Finset.mem_Icc] at hj
        omega
      exact hAi0' j hjmem
  have stopped_eq_of_first : ∀ {ω : Ω} {i0 : ℕ}, i0 ∈ Finset.Icc 1 N → ω ∈ Ai i0 →
      (B ≤ g i0 ω ∨ g i0 ω ≤ -A) → T ω = g i0 ω := by
    intro ω i0 hi0 hAi0 hout
    have hfirst := first_exit_set hi0 hAi0 hout
    have hsum := stopped_sum_first (f := fun k => g k ω) (N := N) (i0 := i0) hi0
      (S := fun k => ω ∈ Ai k) hfirst
    simpa [T, Set.indicator_apply, Y] using hsum
  have hT_above : ∀ ω ∈ Above, B ≤ T ω := by
    intro ω hω
    obtain ⟨hZ0ω, i, hi, hBi, hAi⟩ := hω
    have hT_eq := stopped_eq_of_first hi hAi (Or.inl hBi)
    rw [hT_eq]
    exact hBi
  have hT_below : ∀ ω ∈ Below, -A - M ω ≤ T ω := by
    intro ω hω
    obtain ⟨hZ0ω, i, hi, hleA, hAi⟩ := hω
    have hT_eq := stopped_eq_of_first hi hAi (Or.inr hleA)
    rw [hT_eq]
    have hAi' : ∀ j ∈ Finset.Icc 1 (i - 1), -A < g j ω ∧ g j ω < B := by
      simpa [Ai] using hAi
    have hprev : -A < g (i - 1) ω := by
      by_cases hi1 : i = 1
      · have hsub0 : i - 1 = 0 := by omega
        have hg0 : g 0 ω = 0 := hZ0ω
        have : g (i - 1) ω = 0 := by simp [hsub0, hg0]
        linarith
      · have hi2 : 2 ≤ i := by
          have hi1' := (Finset.mem_Icc.mp hi).1
          omega
        have hmem : i - 1 ∈ Finset.Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        exact (hAi' (i - 1) hmem).1
    have hMem : i ∈ Finset.Icc 1 N := hi
    have hleM : |Y i ω| ≤ M ω := Finset.le_sup' (f := fun k => |Y k ω|) hMem
    have hYge : -|Y i ω| ≤ Y i ω := neg_abs_le _
    have hYdef : g i ω = g (i - 1) ω + Y i ω := by simp [Y]
    linarith
  have hT_none : ∀ ω ∈ None, -A < T ω := by
    intro ω hω
    obtain ⟨hZ0ω, hinside⟩ := hω
    have hS : ∀ k ∈ Finset.Icc 1 N, ω ∈ Ai k := by
      intro k hk
      simp only [Ai, Set.mem_ofPred_eq]
      intro j hj
      have hkj : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      have hjmem : j ∈ Finset.Icc 1 N := by
        rw [Finset.mem_Icc]
        exact ⟨(Finset.mem_Icc.mp hj).1, by omega⟩
      exact hinside j hjmem
    have hsum := stopped_sum_all (f := fun k => g k ω) (N := N)
      (S := fun k => ω ∈ Ai k) hS
    have hTeq : T ω = g N ω := by simpa [T, Set.indicator_apply, Y] using hsum
    rw [hTeq]
    have hNmem : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
    exact (hinside N hNmem).1
  have hZ0_partition : Z0 ⊆ Above ∪ Below ∪ None := by
    intro ω hZ0ω
    by_cases hinside : ∀ i ∈ Finset.Icc 1 N, -A < g i ω ∧ g i ω < B
    · exact Or.inr (by simp only [None, Set.mem_ofPred_eq]; exact ⟨hZ0ω, hinside⟩)
    · have hex : ∃ m ∈ Finset.Icc 1 N, ¬ (-A < g m ω ∧ g m ω < B) := by
        by_contra hnex
        apply hinside
        intro m hm
        by_contra hnot
        exact hnex ⟨m, hm, hnot⟩
      obtain ⟨i, hi, hnot⟩ := hex
      have hout : B ≤ g i ω ∨ g i ω ≤ -A := by
        by_cases hup : B ≤ g i ω
        · exact Or.inl hup
        · refine Or.inr ?_
          have hlt : g i ω < B := lt_of_not_ge hup
          by_contra hdown
          have hlow : -A < g i ω := lt_of_not_ge hdown
          exact hnot ⟨hlow, hlt⟩
      have hex : ∃ m ∈ Finset.Icc 1 N, ¬ (-A < g m ω ∧ g m ω < B) := ⟨i, hi, hnot⟩
      let m := Nat.find hex
      have hm_spec := Nat.find_spec hex
      have hm_mem : m ∈ Finset.Icc 1 N := hm_spec.1
      have hm_not : ¬ (-A < g m ω ∧ g m ω < B) := hm_spec.2
      have hm_min : ∀ j < m, ¬ (j ∈ Finset.Icc 1 N ∧ ¬ (-A < g j ω ∧ g j ω < B)) :=
        fun j hj => Nat.find_min hex hj
      have hAi : ω ∈ Ai m := by
        simp only [Ai, Set.mem_ofPred_eq]
        intro j hj
        have hjm : j < m := by
          have hjle := (Finset.mem_Icc.mp hj).2
          have hm1 := (Finset.mem_Icc.mp hm_mem).1
          omega
        have hjmem : j ∈ Finset.Icc 1 N := by
          rw [Finset.mem_Icc]
          exact ⟨(Finset.mem_Icc.mp hj).1, le_trans (le_of_lt hjm) (Finset.mem_Icc.mp hm_mem).2⟩
        have hnotj := hm_min j hjm
        by_contra hnotin
        exact hnotj ⟨hjmem, hnotin⟩
      have hm_out : B ≤ g m ω ∨ g m ω ≤ -A := by
        by_contra h
        have hup : g m ω < B := lt_of_not_ge (fun hup => h (Or.inl hup))
        have hlow : -A < g m ω := lt_of_not_ge (fun hdown => h (Or.inr hdown))
        exact hm_not ⟨hlow, hup⟩
      rcases hm_out with hup | hdown
      · exact Or.inl (Or.inl (by
          simp only [Above, Set.mem_ofPred_eq]
          exact ⟨hZ0ω, m, hm_mem, hup, hAi⟩))
      · exact Or.inl (Or.inr (by
          simp only [Below, Set.mem_ofPred_eq]
          exact ⟨hZ0ω, m, hm_mem, hdown, hAi⟩))
  have hAbove_sub_Z0 : Above ⊆ Z0 := fun ω hω => hω.1
  have hBelow_sub_Z0 : Below ⊆ Z0 := fun ω hω => hω.1
  have hNone_sub_Z0 : None ⊆ Z0 := fun ω hω => hω.1
  have hZ0_eq : Z0 = (Above ∪ Below) ∪ None := by
    apply Set.Subset.antisymm hZ0_partition
    rintro ω ((hω | hω) | hω)
    · exact hAbove_sub_Z0 hω
    · exact hBelow_sub_Z0 hω
    · exact hNone_sub_Z0 hω
  have hdisj_AB : Disjoint Above Below := by
    refine Set.disjoint_left.mpr ?_
    intro ω hAω hBω
    obtain ⟨_, i, hi, hBi, hAi⟩ := hAω
    obtain ⟨_, j, hj, hleA, hAj⟩ := hBω
    have hT_eq_i := stopped_eq_of_first hi hAi (Or.inl hBi)
    have hT_eq_j := stopped_eq_of_first hj hAj (Or.inr hleA)
    have hgEq : g i ω = g j ω := by rw [← hT_eq_i, ← hT_eq_j]
    linarith
  have hdisj_ABN : Disjoint (Above ∪ Below) None := by
    refine Set.disjoint_left.mpr ?_
    intro ω hABω hNω
    rcases hABω with hAω | hBω
    · obtain ⟨_, i, hi, hBi, _⟩ := hAω
      have hinside := hNω.2 i hi
      linarith [hinside.2]
    · obtain ⟨_, i, hi, hleA, _⟩ := hBω
      have hinside := hNω.2 i hi
      linarith [hinside.1]
  have hM_nonneg : ∀ ω, 0 ≤ M ω := by
    intro ω
    have hmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact le_trans (abs_nonneg _) (Finset.le_sup' (f := fun i => |Y i ω|) hmem)
  have hM_meas : Measurable M := by
    have h := Finset.measurable_sup' (s := Finset.Icc 1 N) hIcc_ne
      (f := fun i ω => |Y i ω|) (fun i _ => continuous_abs.measurable.comp (hY_meas i))
    have heq : M = (Finset.Icc 1 N).sup' hIcc_ne (fun i ω => |Y i ω|) := by
      funext ω
      simp [M, Finset.sup'_apply]
    rwa [heq]
  have hM_le_sum : ∀ ω, M ω ≤ ∑ i ∈ Finset.Icc 1 N, |Y i ω| := by
    intro ω
    refine Finset.sup'_le hIcc_ne _ fun i hi => ?_
    exact Finset.single_le_sum (fun j _ => abs_nonneg (Y j ω)) hi
  have hsum_abs_int : Integrable (fun ω => ∑ i ∈ Finset.Icc 1 N, |Y i ω|) P := by
    refine integrable_finsetSum (Finset.Icc 1 N) fun i _ => ?_
    exact (hY_int i).abs
  have hM_int : Integrable M P :=
    Integrable.mono_nonneg hsum_abs_int hM_meas.aestronglyMeasurable
      (ae_of_all _ hM_nonneg) (ae_of_all _ hM_le_sum)
  have hM2_le_sum : ∀ ω, (M ω) ^ 2 ≤ ∑ i ∈ Finset.Icc 1 N, (Y i ω) ^ 2 := by
    intro ω
    obtain ⟨i0, hi0, hM_eq⟩ := Finset.exists_mem_eq_sup'
      (s := Finset.Icc 1 N) (H := hIcc_ne) (f := fun i => |Y i ω|)
    have hM_eq' : M ω = |Y i0 ω| := by simpa [M] using hM_eq
    rw [hM_eq', sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (Y j ω)) hi0
  have hsum_sq_int : Integrable (fun ω => ∑ i ∈ Finset.Icc 1 N, (Y i ω) ^ 2) P := by
    refine integrable_finsetSum (Finset.Icc 1 N) fun i _ => ?_
    exact hY_sq_int i
  have hM2_meas : Measurable (fun ω => (M ω) ^ 2) := hM_meas.pow_const 2
  have hM2_int : Integrable (fun ω => (M ω) ^ 2) P :=
    Integrable.mono_nonneg hsum_sq_int hM2_meas.aestronglyMeasurable
      (ae_of_all _ fun ω => sq_nonneg _) (ae_of_all _ hM2_le_sum)
  have hM2_integral_le : ∫ ω, (M ω) ^ 2 ∂P ≤ (H : ℝ) := by
    have hmono := integral_mono_ae hM2_int hsum_sq_int (ae_of_all _ hM2_le_sum)
    calc ∫ ω, (M ω) ^ 2 ∂P
        ≤ ∫ ω, ∑ i ∈ Finset.Icc 1 N, (Y i ω) ^ 2 ∂P := hmono
      _ = ∑ i ∈ Finset.Icc 1 N, ∫ ω, (Y i ω) ^ 2 ∂P := by
          rw [integral_finsetSum (Finset.Icc 1 N) fun i _ => hY_sq_int i]
      _ = ∑ i ∈ Finset.Icc 1 N, (nndist (t i : ℝ) (t (i - 1) : ℝ) : ℝ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simpa [Y, g] using (integral_sq_increment (W := W) hW (H := H) (N := N) (i := i))
      _ = (H : ℝ) := by simpa [t] using sum_nndist_gridTime (H := H) hN
  let G : Set Ω := {ω | ∀ i ∈ Finset.Icc 1 N, |Y i ω| < η}
  have hG_meas : MeasurableSet G := by
    rw [show G = ⋂ i ∈ Finset.Icc 1 N, {ω | |Y i ω| < η} by ext ω; simp [G]]
    exact MeasurableSet.biInter (Finset.Icc 1 N).countable_toSet fun i _ =>
      (continuous_abs.measurable.comp (hY_meas i)) measurableSet_Iio
  have hGc_eq : Gᶜ = {ω | ∃ i < N,
      η ≤ |W (gridTime H N (i + 1)) ω - W (gridTime H N i) ω|} := by
    ext ω
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall]
    constructor
    · rintro ⟨i, hi_mem, hnot⟩
      rw [Finset.mem_Icc] at hi_mem
      refine ⟨i - 1, by omega, ?_⟩
      have hi1 : 1 ≤ i := hi_mem.1
      have hYval : Y i ω = W (gridTime H N ((i - 1) + 1)) ω - W (gridTime H N (i - 1)) ω := by
        simp [Y, g, t, Nat.sub_add_cancel hi1]
      have hle : η ≤ |Y i ω| := le_of_not_gt hnot
      simpa [hYval] using hle
    · rintro ⟨i, hi, hle⟩
      have hi1 : 1 ≤ i + 1 := by omega
      have hiN : i + 1 ≤ N := by omega
      refine ⟨i + 1, Finset.mem_Icc.mpr ⟨hi1, hiN⟩, ?_⟩
      have hYval : Y (i + 1) ω = W (gridTime H N (i + 1)) ω - W (gridTime H N i) ω := by
        simp [Y, g, t]
      rw [not_lt]
      simpa [hYval] using hle
  have hM_lt_on_G : ∀ ω ∈ G, M ω < η := by
    intro ω hω
    have hω' : ∀ i ∈ Finset.Icc 1 N, |Y i ω| < η := by simpa [G] using hω
    exact (Finset.sup'_lt_iff (s := Finset.Icc 1 N) (H := hIcc_ne)
      (f := fun i => |Y i ω|) (a := η)).mpr hω'
  have hM_G_le : ∫ ω in G, M ω ∂P ≤ η := by
    have hle : ∫ ω in G, M ω ∂P ≤ ∫ ω in G, η ∂P :=
      setIntegral_mono_on hM_int.integrableOn (integrableOn_const (by simp)) hG_meas
        (fun ω hω => le_of_lt (hM_lt_on_G ω hω))
    have hconst : ∫ ω in G, η ∂P = η * P.real G := by
      rw [setIntegral_const, smul_eq_mul]
      ring
    have hG_le1 : P.real G ≤ 1 := by simp
    calc ∫ ω in G, M ω ∂P ≤ η * P.real G := hle.trans_eq hconst
      _ ≤ η := by simpa [mul_comm] using mul_le_of_le_one_right hη.le hG_le1
  have hM_Gc_le : ∫ ω in Gᶜ, M ω ∂P ≤
      (lam / 2) * ∫ ω, (M ω) ^ 2 ∂P + (1 / (2 * lam)) * P.real Gᶜ := by
    have hGc_meas : MeasurableSet Gᶜ := hG_meas.compl
    have hpt : ∀ ω, Gᶜ.indicator M ω ≤ (lam / 2) * (M ω) ^ 2 +
        (Gᶜ.indicator (fun _ : Ω => 1 / (2 * lam))) ω := by
      intro ω
      by_cases hω : ω ∈ Gᶜ
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        have := amgm_indicator_le (M := M ω) (I := 1) hlam
        simpa using this
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
        positivity
    have hleft_int : Integrable (Gᶜ.indicator M) P := hM_int.indicator hGc_meas
    have hright_int : Integrable (fun ω => (lam / 2) * (M ω) ^ 2 +
        (Gᶜ.indicator (fun _ : Ω => 1 / (2 * lam))) ω) P :=
      (hM2_int.const_mul (lam / 2)).add
        ((integrable_const (1 / (2 * lam))).indicator hGc_meas)
    have hmono := integral_mono_ae hleft_int hright_int (ae_of_all _ hpt)
    rw [integral_indicator hGc_meas] at hmono
    have hright_eval : ∫ ω, ((lam / 2) * (M ω) ^ 2 +
        (Gᶜ.indicator (fun _ : Ω => 1 / (2 * lam))) ω) ∂P =
        (lam / 2) * ∫ ω, (M ω) ^ 2 ∂P + (1 / (2 * lam)) * P.real Gᶜ := by
      rw [integral_add (hM2_int.const_mul (lam / 2))
        ((integrable_const (1 / (2 * lam))).indicator hGc_meas)]
      rw [integral_const_mul, integral_indicator hGc_meas, setIntegral_const, smul_eq_mul]
      ring
    rwa [hright_eval] at hmono
  have hM_int_le : ∫ ω, M ω ∂P ≤ η + (lam / 2) * (H : ℝ) + (1 / (2 * lam)) * P.real Gᶜ := by
    have hsplit := integral_add_compl hG_meas hM_int
    have h2' : ∫ ω in Gᶜ, M ω ∂P ≤ (lam / 2) * (H : ℝ) + (1 / (2 * lam)) * P.real Gᶜ := by
      have hmul : (lam / 2) * ∫ ω, (M ω) ^ 2 ∂P ≤ (lam / 2) * (H : ℝ) :=
        mul_le_mul_of_nonneg_left hM2_integral_le (by positivity)
      linarith [hM_Gc_le]
    linarith [hsplit, hM_G_le, h2']
  have hAbove_int_ge : B * P.real Above ≤ ∫ ω in Above, T ω ∂P := by
    have hconst_int : IntegrableOn (fun _ : Ω => B) Above P := integrableOn_const (by simp)
    have hmono := setIntegral_mono_on hconst_int hT_int.integrableOn hAbove_meas
      (fun ω hω => hT_above ω hω)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hBelow_int_ge : -A * P.real Below - ∫ ω in Below, M ω ∂P ≤ ∫ ω in Below, T ω ∂P := by
    have hconst_int : IntegrableOn (fun _ : Ω => -A) Below P := integrableOn_const (by simp)
    have hfun_int : IntegrableOn (fun ω => -A - M ω) Below P :=
      hconst_int.sub hM_int.integrableOn
    have hmono := setIntegral_mono_on hfun_int hT_int.integrableOn hBelow_meas
      (fun ω hω => hT_below ω hω)
    rw [integral_sub hconst_int hM_int.integrableOn, setIntegral_const, smul_eq_mul] at hmono
    have hrew : P.real Below * (-A) - ∫ ω in Below, M ω ∂P =
        -A * P.real Below - ∫ ω in Below, M ω ∂P := by ring
    rwa [hrew] at hmono
  have hNone_int_ge : -A * P.real None ≤ ∫ ω in None, T ω ∂P := by
    have hconst_int : IntegrableOn (fun _ : Ω => -A) None P := integrableOn_const (by simp)
    have hmono := setIntegral_mono_on hconst_int hT_int.integrableOn hNone_meas
      (fun ω hω => le_of_lt (hT_none ω hω))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hZ0_int_zero : ∫ ω in Z0, T ω ∂P = 0 := by
    have hsplit := integral_add_compl hZ0_meas hT_int
    have hzero : ∫ ω in Z0ᶜ, T ω ∂P = 0 := setIntegral_measure_zero T hZ0_null
    linarith
  have hZ0_int_decomp : ∫ ω in Z0, T ω ∂P =
      ∫ ω in Above, T ω ∂P + ∫ ω in Below, T ω ∂P + ∫ ω in None, T ω ∂P := by
    calc ∫ ω in Z0, T ω ∂P
        = ∫ ω in (Above ∪ Below) ∪ None, T ω ∂P := by rw [hZ0_eq]
      _ = ∫ ω in Above ∪ Below, T ω ∂P + ∫ ω in None, T ω ∂P :=
          setIntegral_union hdisj_ABN hNone_meas hT_int.integrableOn hT_int.integrableOn
      _ = (∫ ω in Above, T ω ∂P + ∫ ω in Below, T ω ∂P) + ∫ ω in None, T ω ∂P := by
          rw [setIntegral_union hdisj_AB hBelow_meas hT_int.integrableOn hT_int.integrableOn]
  have hM_below_le : ∫ ω in Below, M ω ∂P ≤ ∫ ω, M ω ∂P :=
    setIntegral_le_integral hM_int (ae_of_all _ hM_nonneg)
  have hprob_Below_None : P.real Below + P.real None = 1 - P.real Above := by
    have hsum1 : P.real (Above ∪ Below) = P.real Above + P.real Below :=
      measureReal_union hdisj_AB hBelow_meas (measure_ne_top P _) (measure_ne_top P _)
    have hsum2 : P.real ((Above ∪ Below) ∪ None) =
        P.real (Above ∪ Below) + P.real None :=
      measureReal_union hdisj_ABN hNone_meas (measure_ne_top P _) (measure_ne_top P _)
    have hZ0_one : P.real Z0 = 1 := by
      have := measureReal_add_measureReal_compl (μ := P) hZ0_meas
      rw [probReal_univ, hZ0_real] at this
      linarith
    rw [← hZ0_eq] at hsum2
    linarith
  have hAbove_bound : P.real Above ≤
      (A + η + (lam / 2) * (H : ℝ) + (1 / (2 * lam)) * P.real Gᶜ) / (A + B) := by
    have hden : 0 < A + B := add_pos hA hB
    have hineq : B * P.real Above - A * (1 - P.real Above) - ∫ ω, M ω ∂P ≤ 0 := by
      have hsum0 : ∫ ω in Above, T ω ∂P + ∫ ω in Below, T ω ∂P +
          ∫ ω in None, T ω ∂P = 0 := by
        linarith [hZ0_int_zero, hZ0_int_decomp]
      have h5 : B * P.real Above + (-A * P.real Below - ∫ ω in Below, M ω ∂P) +
          (-A * P.real None) ≤ ∫ ω in Above, T ω ∂P + ∫ ω in Below, T ω ∂P +
            ∫ ω in None, T ω ∂P :=
        add_le_add (add_le_add hAbove_int_ge hBelow_int_ge) hNone_int_ge
      nlinarith [h5, hsum0, hprob_Below_None, hM_below_le]
    have hmul : (A + B) * P.real Above ≤ A + ∫ ω, M ω ∂P := by nlinarith
    have := (le_div_iff₀' hden).mpr (by
      calc (A + B) * P.real Above ≤ A + ∫ ω, M ω ∂P := hmul
        _ ≤ A + (η + (lam / 2) * (H : ℝ) + (1 / (2 * lam)) * P.real Gᶜ) := by linarith [hM_int_le]
        _ = A + η + (lam / 2) * (H : ℝ) + (1 / (2 * lam)) * P.real Gᶜ := by ring)
    simpa [mul_comm] using this
  have hTarget_sub : {ω | ∃ i ∈ Finset.Icc 1 N, B ≤ W (gridTime H N i) ω ∧
        ∀ j ∈ Finset.Icc 1 (i - 1), -A < W (gridTime H N j) ω ∧ W (gridTime H N j) ω < B}
      ⊆ Above ∪ Z0ᶜ := by
    intro ω hω
    rcases hω with ⟨i, hi, hBi, hprev⟩
    by_cases hZ0ω : ω ∈ Z0
    · refine Or.inl ?_
      simp only [Above, Set.mem_ofPred_eq]
      refine ⟨hZ0ω, i, hi, ?_, ?_⟩
      · simpa [g, t] using hBi
      · simp only [Ai, Set.mem_ofPred_eq]
        intro j hj
        simpa [g, t] using hprev j hj
    · exact Or.inr hZ0ω
  have hTarget_le : P.real {ω | ∃ i ∈ Finset.Icc 1 N, B ≤ W (gridTime H N i) ω ∧
        ∀ j ∈ Finset.Icc 1 (i - 1), -A < W (gridTime H N j) ω ∧ W (gridTime H N j) ω < B}
      ≤ P.real Above := by
    have h1 : P.real {ω | ∃ i ∈ Finset.Icc 1 N, B ≤ W (gridTime H N i) ω ∧
        ∀ j ∈ Finset.Icc 1 (i - 1), -A < W (gridTime H N j) ω ∧ W (gridTime H N j) ω < B}
        ≤ P.real (Above ∪ Z0ᶜ) :=
      measureReal_mono (μ := P) hTarget_sub (measure_ne_top P _)
    have h2 := measureReal_union_le (μ := P) Above Z0ᶜ
    linarith [hZ0_real]
  calc P.real {ω | ∃ i ∈ Finset.Icc 1 N, B ≤ W (gridTime H N i) ω ∧
        ∀ j ∈ Finset.Icc 1 (i - 1), -A < W (gridTime H N j) ω ∧ W (gridTime H N j) ω < B}
      ≤ P.real Above := hTarget_le
    _ ≤ (A + η + (lam / 2) * (H : ℝ) +
          (1 / (2 * lam)) * P.real Gᶜ) / (A + B) := hAbove_bound
    _ = (A + η + (lam / 2) * (H : ℝ) +
          (1 / (2 * lam)) * P.real {ω | ∃ i < N,
            η ≤ |W (gridTime H N (i + 1)) ω - W (gridTime H N i) ω|}) / (A + B) := by
        rw [hGc_eq]

private lemma brownian_grid_max_ge_le
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hW0 : ∀ᵐ ω ∂P, W 0 ω = 0)
    {b : ℝ} (hb : 0 < b) {H : ℝ≥0} {N : ℕ} (hN : 0 < N) :
    P.real {ω | ∃ i ∈ Finset.range (N + 1), b ≤ W (gridTime H N i) ω} ≤
      2 * P.real {ω | b ≤ W H ω} := by
  classical
  let t := gridTime H N
  let g : ℕ → Ω → ℝ := fun k => W (t k)
  let Z0 : Set Ω := {ω | g 0 ω = 0}
  let Xm : (m : ℕ) → Ω → (Fin (m + 1) → ℝ) := fun m ω j => g j.1 ω
  let Am : ℕ → Set Ω := fun m => Xm m ⁻¹' upperHitA0 b m
  have hZ0_real : P.real Z0ᶜ = 0 := by
    have h0 : ∀ᵐ ω ∂P, W 0 ω = 0 := hW0
    rw [ae_iff] at h0
    have hset : Z0ᶜ = {ω | ¬ W 0 ω = 0} := by
      ext ω
      simp [Z0, g, t, gridTime_zero]
    rw [hset]
    simp [measureReal_def, h0]
  have hAm_meas : ∀ m : ℕ, MeasurableSet (Am m) := by
    intro m
    exact (measurableSet_upperHitA0 m).preimage (measurable_pi_iff.2 fun j => hWm (t j.1))
  have hdisj_lt : ∀ {m m' : ℕ}, m < m' → Disjoint (Am m) (Am m') := by
    intro m m' hlt
    refine Set.disjoint_left.mpr ?_
    intro ω hωm hωm'
    have hm_ge : b ≤ g m ω := by
      have := hωm
      simp only [Am, Set.mem_preimage, upperHitA0, Set.mem_ofPred_eq, Xm] at this
      exact this.2.2
    have hm'_lt : g m ω < b := by
      have := hωm'
      simp only [Am, Set.mem_preimage, upperHitA0, Set.mem_ofPred_eq, Xm] at this
      have hprev := this.2.1 ⟨m, hlt⟩
      simpa using hprev
    linarith
  have hdisj : PairwiseDisjoint (↑(Finset.Icc 1 N) : Set ℕ) Am := by
    intro m _ m' _ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hdisj_lt hlt
    · exact (hdisj_lt hlt).symm
  have href_eq : ∀ m, 1 ≤ m → m ≤ N →
      P.real (Am m ∩ {ω | g N ω < b}) =
        P.real (Am m ∩ {ω | 2 * g m ω - g N ω < b}) := by
    intro m hm1 hmN
    have hle := brownian_grid_reflection_eq (W := W) (H := H) hW hWm hN hmN
      (A0 := upperHitA0 b m) (B := Set.Iio b) (measurableSet_upperHitA0 m) measurableSet_Iio
    dsimp only at hle
    have hgNeq : g N = W H := by
      funext ω
      simp [g, t, gridTime_endpoint H hN]
    have hsetL : Am m ∩ {ω | g N ω < b} =
        {ω | Xm m ω ∈ upperHitA0 b m ∧ W H ω ∈ Set.Iio b} := by
      ext ω
      simp only [Am, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iio]
      rw [show g N ω = W H ω from congrFun hgNeq ω]
    have hsetR : Am m ∩ {ω | 2 * g m ω - g N ω < b} =
        {ω | Xm m ω ∈ upperHitA0 b m ∧ (2 * W (t m) ω - W H ω) ∈ Set.Iio b} := by
      ext ω
      simp only [Am, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iio, Xm]
      rw [show g N ω = W H ω from congrFun hgNeq ω]
    rw [hsetL, hsetR]
    exact congrArg ENNReal.toReal hle
  let Hit : Set Ω := ⋃ m ∈ Finset.Icc 1 N, Am m
  let HitLow : Set Ω := ⋃ m ∈ Finset.Icc 1 N, (Am m ∩ {ω | g N ω < b})
  let HitRefl : Set Ω := ⋃ m ∈ Finset.Icc 1 N, (Am m ∩ {ω | 2 * g m ω - g N ω < b})
  have hHit_meas : MeasurableSet Hit := by
    exact MeasurableSet.biUnion (Finset.Icc 1 N).countable_toSet fun m _ => hAm_meas m
  have hgt_meas : MeasurableSet {ω | g N ω < b} := (hWm (t N)) measurableSet_Iio
  have hHitLow_meas : MeasurableSet HitLow := by
    exact MeasurableSet.biUnion (Finset.Icc 1 N).countable_toSet fun m _ =>
      (hAm_meas m).inter hgt_meas
  have hHitRefl_meas : MeasurableSet HitRefl := by
    refine MeasurableSet.biUnion (Finset.Icc 1 N).countable_toSet fun m _ => ?_
    have hmeas : MeasurableSet {ω | 2 * g m ω - g N ω < b} := by
      have hm : Measurable (fun ω => 2 * g m ω - g N ω) :=
        ((hWm (t m)).const_mul (2 : ℝ)).sub (hWm (t N))
      exact hm measurableSet_Iio
    exact (hAm_meas m).inter hmeas
  have hHitLow_eq_inter : HitLow = Hit ∩ {ω | g N ω < b} := by
    ext ω
    simp only [HitLow, Hit, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨m, hm, hAm, hlt⟩
      exact ⟨⟨m, hm, hAm⟩, hlt⟩
    · rintro ⟨⟨m, hm, hAm⟩, hlt⟩
      exact ⟨m, hm, hAm, hlt⟩
  have hHit_eq : P.real (Hit ∩ {ω | g N ω < b}) = P.real HitRefl := by
    rw [← hHitLow_eq_inter]
    have hsumL := measureReal_biUnion_finset (μ := P) (s := Finset.Icc 1 N)
      (f := fun m => Am m ∩ {ω | g N ω < b})
      (by intro m hm m' hm' hne
          exact (hdisj hm hm' hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun m _ => (hAm_meas m).inter hgt_meas)
      (by intro m hm; finiteness)
    have hsumR := measureReal_biUnion_finset (μ := P) (s := Finset.Icc 1 N)
      (f := fun m => Am m ∩ {ω | 2 * g m ω - g N ω < b})
      (by intro m hm m' hm' hne
          exact (hdisj hm hm' hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun m _ => by
        have hmeas : MeasurableSet {ω | 2 * g m ω - g N ω < b} := by
          have hm : Measurable (fun ω => 2 * g m ω - g N ω) :=
            ((hWm (t m)).const_mul (2 : ℝ)).sub (hWm (t N))
          exact hm measurableSet_Iio
        exact (hAm_meas m).inter hmeas)
      (by intro m hm; finiteness)
    rw [show HitLow = ⋃ m ∈ Finset.Icc 1 N, (Am m ∩ {ω | g N ω < b}) from rfl, hsumL]
    rw [show HitRefl = ⋃ m ∈ Finset.Icc 1 N, (Am m ∩ {ω | 2 * g m ω - g N ω < b}) from rfl, hsumR]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact href_eq m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  have hHitRefl_sub : HitRefl ⊆ {ω | b < g N ω} := by
    intro ω hω
    simp only [HitRefl, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω
    obtain ⟨m, hm, hAm, hrefl⟩ := hω
    have hm_ge : b ≤ g m ω := by
      have := hAm
      simp only [Am, Set.mem_preimage, upperHitA0, Set.mem_ofPred_eq, Xm] at this
      exact this.2.2
    change b < g N ω
    linarith
  have hHit_low_le : P.real Hit ≤ 2 * P.real {ω | b ≤ g N ω} := by
    have hcover : Hit ⊆ (Hit ∩ {ω | g N ω < b}) ∪ {ω | b ≤ g N ω} := by
      intro ω hω
      by_cases hlt : g N ω < b
      · exact Or.inl ⟨hω, hlt⟩
      · exact Or.inr (le_of_not_gt hlt)
    have h1 : P.real Hit ≤ P.real ((Hit ∩ {ω | g N ω < b}) ∪ {ω | b ≤ g N ω}) :=
      measureReal_mono hcover
    have h2 : P.real ((Hit ∩ {ω | g N ω < b}) ∪ {ω | b ≤ g N ω}) ≤
        P.real (Hit ∩ {ω | g N ω < b}) + P.real {ω | b ≤ g N ω} := measureReal_union_le _ _
    have h3 : P.real (Hit ∩ {ω | g N ω < b}) ≤ P.real {ω | b < g N ω} := by
      rw [hHit_eq]
      exact measureReal_mono hHitRefl_sub
    have h4 : P.real {ω | b < g N ω} ≤ P.real {ω | b ≤ g N ω} := by
      refine measureReal_mono ?_
      intro ω hω
      exact le_of_lt (by simpa using hω)
    linarith
  have hEvent_sub : {ω | ∃ i ∈ Finset.range (N + 1), b ≤ g i ω} ⊆ Hit ∪ Z0ᶜ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Finset.mem_range] at hω
    obtain ⟨i, hi, hbi⟩ := hω
    by_cases h0 : ω ∈ Z0
    · have hg0 : g 0 ω = 0 := by simpa [Z0] using h0
      have hi_ge1 : 1 ≤ i := by
        by_contra hnot
        have hi0 : i = 0 := Nat.lt_one_iff.mp (not_le.mp hnot)
        have : g i ω = 0 := by simp [hi0, hg0]
        linarith
      have hi_leN : i ≤ N := Nat.lt_succ_iff.mp hi
      have hex : ∃ m ∈ Finset.Icc 1 N, b ≤ g m ω :=
        ⟨i, Finset.mem_Icc.mpr ⟨hi_ge1, hi_leN⟩, hbi⟩
      let m := Nat.find hex
      have hm_spec := Nat.find_spec hex
      have hm_mem : m ∈ Finset.Icc 1 N := hm_spec.1
      have hm_le : b ≤ g m ω := hm_spec.2
      have hm_min : ∀ j < m, ¬ (j ∈ Finset.Icc 1 N ∧ b ≤ g j ω) := fun j hj =>
        Nat.find_min hex hj
      have hAm : ω ∈ Am m := by
        simp only [Am, Set.mem_preimage, upperHitA0, Set.mem_ofPred_eq, Xm]
        refine ⟨by simpa using hg0, ?_, by simpa using hm_le⟩
        intro j
        by_cases hj0 : j.1 = 0
        · have : g j.1 ω = 0 := by simp [hj0, hg0]
          linarith
        · have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj0
          have hjlt : j.1 < m := j.2
          have hnot := hm_min j.1 hjlt
          have hmem : j.1 ∈ Finset.Icc 1 N :=
            Finset.mem_Icc.mpr ⟨hj1, le_trans (le_of_lt hjlt) (Finset.mem_Icc.mp hm_mem).2⟩
          have : ¬ b ≤ g j.1 ω := fun hle => hnot ⟨hmem, hle⟩
          linarith
      exact Or.inl (Set.mem_biUnion hm_mem hAm)
    · exact Or.inr h0
  have hEvent_le : P.real {ω | ∃ i ∈ Finset.range (N + 1), b ≤ g i ω} ≤ P.real Hit := by
    have h1 : P.real {ω | ∃ i ∈ Finset.range (N + 1), b ≤ g i ω} ≤
        P.real (Hit ∪ Z0ᶜ) := measureReal_mono hEvent_sub
    have h2 : P.real (Hit ∪ Z0ᶜ) ≤ P.real Hit + P.real Z0ᶜ := measureReal_union_le _ _
    linarith [hZ0_real]
  have hgN_eq : g N = W H := by
    funext ω
    simp [g, t, gridTime_endpoint H hN]
  calc P.real {ω | ∃ i ∈ Finset.range (N + 1), b ≤ W (gridTime H N i) ω}
      = P.real {ω | ∃ i ∈ Finset.range (N + 1), b ≤ g i ω} := by
          rfl
    _ ≤ P.real Hit := hEvent_le
    _ ≤ 2 * P.real {ω | b ≤ g N ω} := hHit_low_le
    _ = 2 * P.real {ω | b ≤ W H ω} := by rw [hgN_eq]

private lemma brownian_grid_forall_gt_le
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hW0 : ∀ᵐ ω ∂P, W 0 ω = 0)
    {h : ℝ} (hh : 0 < h) {H : ℝ≥0} (_hH : 0 < H) {η : ℝ} (hη : 0 < η)
    {N : ℕ} (hN : 0 < N) :
    P.real {ω | ∀ i ∈ Finset.range (N + 1), -h < W (gridTime H N i) ω} ≤
      P.real {ω | W H ω ∈ Set.Ioc (-h) (h + 2 * η)} +
        P.real {ω | ∃ i < N, η ≤ |W (gridTime H N (i + 1)) ω - W (gridTime H N i) ω|} := by
  classical
  let t := gridTime H N
  let g : ℕ → Ω → ℝ := fun k => W (t k)
  let Z0 : Set Ω := {ω | g 0 ω = 0}
  let G : Set Ω := {ω | ∀ i < N, |g (i + 1) ω - g i ω| < η}
  let B0 : Set Ω := {ω | g N ω < -h - 2 * η}
  let E : Set Ω := {ω | ∀ i ∈ Finset.range (N + 1), -h < g i ω}
  let Xm : (m : ℕ) → Ω → (Fin (m + 1) → ℝ) := fun m ω j => g j.1 ω
  let Am : ℕ → Set Ω := fun m => Xm m ⁻¹' lowerHitA0 h m
  have hZ0_real : P.real Z0ᶜ = 0 := by
    have h0 : ∀ᵐ ω ∂P, W 0 ω = 0 := hW0
    rw [ae_iff] at h0
    have hset : Z0ᶜ = {ω | ¬ W 0 ω = 0} := by
      ext ω
      simp [Z0, g, t, gridTime_zero]
    rw [hset]
    simp [measureReal_def, h0]
  have hAm_meas : ∀ m : ℕ, MeasurableSet (Am m) := by
    intro m
    exact (measurableSet_lowerHitA0 m).preimage (measurable_pi_iff.2 fun j => hWm (t j.1))
  have hpred_abs : ∀ i : ℕ, Measurable (fun ω => |g (i + 1) ω - g i ω|) := by
    intro i
    exact continuous_abs.measurable.comp ((hWm (t (i + 1))).sub (hWm (t i)))
  have hG_meas : MeasurableSet G := by
    rw [show G = ⋂ i ∈ Finset.range N, {ω | |g (i + 1) ω - g i ω| < η} by
      ext ω; simp [G]]
    exact MeasurableSet.biInter (Finset.range N).countable_toSet fun i _ =>
      (hpred_abs i) measurableSet_Iio
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋂ i ∈ Finset.range (N + 1), {ω | -h < g i ω} by
      ext ω; simp [E]]
    exact MeasurableSet.biInter (Finset.range (N + 1)).countable_toSet fun i _ =>
      (hWm (t i)) measurableSet_Ioi
  have hB0_meas : MeasurableSet B0 := by
    exact (hWm (t N)) measurableSet_Iio
  have hgtN_meas : MeasurableSet {ω | -h < g N ω} := by
    exact (hWm (t N)) measurableSet_Ioi
  have hT_meas : MeasurableSet ({ω : Ω | g 0 ω = 0 ∧ ∀ i ∈ Finset.Icc 1 N, -h < g i ω} :
      Set Ω) := by
    have h0 : MeasurableSet ({ω : Ω | g 0 ω = 0} : Set Ω) := by
      change MeasurableSet (g 0 ⁻¹' ({0} : Set ℝ))
      exact (hWm (t 0)) (measurableSet_singleton 0)
    have hprev : MeasurableSet ({ω : Ω | ∀ i ∈ Finset.Icc 1 N, -h < g i ω} : Set Ω) := by
      have hset : ({ω : Ω | ∀ i ∈ Finset.Icc 1 N, -h < g i ω} : Set Ω) =
          ⋂ i ∈ Finset.Icc 1 N, {ω : Ω | -h < g i ω} := by ext ω; simp
      rw [hset]
      exact MeasurableSet.biInter (Finset.Icc 1 N).countable_toSet fun i _ =>
        (hWm (t i)) measurableSet_Ioi
    exact h0.inter hprev
  have hdisj_lt : ∀ {m m' : ℕ}, m < m' → Disjoint (Am m) (Am m') := by
    intro m m' hlt
    refine Set.disjoint_left.mpr ?_
    intro ω hωm hωm'
    have hm_le : g m ω ≤ -h := by
      have := hωm
      simp only [Am, Set.mem_preimage, lowerHitA0, Set.mem_ofPred_eq, Xm] at this
      exact this.2.2
    have hm'_gt : -h < g m ω := by
      have := hωm'
      simp only [Am, Set.mem_preimage, lowerHitA0, Set.mem_ofPred_eq, Xm] at this
      have hprev := this.2.1 ⟨m, hlt⟩
      simpa using hprev
    linarith
  have hdisj : PairwiseDisjoint (↑(Finset.Icc 1 N) : Set ℕ) Am := by
    intro m _ m' _ hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hdisj_lt hlt
    · exact (hdisj_lt hlt).symm
  have href_eq : ∀ m, 1 ≤ m → m ≤ N →
      P.real (Am m ∩ {ω | -h < g N ω}) =
        P.real (Am m ∩ {ω | -h < 2 * g m ω - g N ω}) := by
    intro m hm1 hmN
    have hle := brownian_grid_reflection_eq (W := W) (H := H) hW hWm hN hmN
      (A0 := lowerHitA0 h m) (B := Set.Ioi (-h)) (measurableSet_lowerHitA0 m) measurableSet_Ioi
    dsimp only at hle
    have hgNeq : g N = W H := by
      funext ω
      simp [g, t, gridTime_endpoint H hN]
    have hsetL : Am m ∩ {ω | -h < g N ω} =
        {ω | Xm m ω ∈ lowerHitA0 h m ∧ W H ω ∈ Set.Ioi (-h)} := by
      ext ω
      simp only [Am, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
      rw [show g N ω = W H ω from congrFun hgNeq ω]
    have hsetR : Am m ∩ {ω | -h < 2 * g m ω - g N ω} =
        {ω | Xm m ω ∈ lowerHitA0 h m ∧ (2 * W (t m) ω - W H ω) ∈ Set.Ioi (-h)} := by
      ext ω
      simp only [Am, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, Xm]
      rw [show g N ω = W H ω from congrFun hgNeq ω]
    rw [hsetL, hsetR]
    exact congrArg ENNReal.toReal hle
  let P0 : Set Ω := {ω | g 0 ω = 0 ∧ -h < g N ω}
  let T : Set Ω := {ω | g 0 ω = 0 ∧ ∀ i ∈ Finset.Icc 1 N, -h < g i ω}
  let HitAbove : Set Ω := ⋃ m ∈ Finset.Icc 1 N, (Am m ∩ {ω | -h < g N ω})
  let HitRefl : Set Ω := ⋃ m ∈ Finset.Icc 1 N, (Am m ∩ {ω | -h < 2 * g m ω - g N ω})
  have hP0_meas : MeasurableSet P0 := by
    refine MeasurableSet.inter ?_ hgtN_meas
    change MeasurableSet (g 0 ⁻¹' {0})
    exact (hWm (t 0)) (measurableSet_singleton 0)
  have hT_meas' : MeasurableSet T := hT_meas
  have hHitAbove_meas : MeasurableSet HitAbove := by
    exact MeasurableSet.biUnion (Finset.Icc 1 N).countable_toSet fun m _ =>
      (hAm_meas m).inter hgtN_meas
  have hHitRefl_meas : MeasurableSet HitRefl := by
    refine MeasurableSet.biUnion (Finset.Icc 1 N).countable_toSet fun m _ => ?_
    have hmeas : MeasurableSet {ω | -h < 2 * g m ω - g N ω} := by
      have hm : Measurable (fun ω => 2 * g m ω - g N ω) :=
        ((hWm (t m)).const_mul (2 : ℝ)).sub (hWm (t N))
      exact hm measurableSet_Ioi
    exact (hAm_meas m).inter hmeas
  have hT_sub_P0 : T ⊆ P0 := by
    intro ω hω
    exact ⟨hω.1, hω.2 N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩
  have hHit_sub_P0 : HitAbove ⊆ P0 := by
    intro ω hω
    simp only [HitAbove, Set.mem_iUnion, Set.mem_inter_iff] at hω
    obtain ⟨m, hm, hAm, hgt⟩ := hω
    have h0 : g 0 ω = 0 := by
      have := hAm
      simp only [Am, Set.mem_preimage, lowerHitA0, Set.mem_ofPred_eq, Xm] at this
      exact this.1
    exact ⟨h0, hgt⟩
  have hP0_sub : P0 ⊆ T ∪ HitAbove := by
    intro ω hω
    rcases hω with ⟨h0, hgtN⟩
    by_cases hex : ∃ m ∈ Finset.Icc 1 N, g m ω ≤ -h
    · let m := Nat.find hex
      have hm_spec := Nat.find_spec hex
      have hm_mem : m ∈ Finset.Icc 1 N := hm_spec.1
      have hm_le : g m ω ≤ -h := hm_spec.2
      have hm_min : ∀ j < m, ¬ (j ∈ Finset.Icc 1 N ∧ g j ω ≤ -h) := fun j hj =>
        Nat.find_min hex hj
      have hAm : ω ∈ Am m := by
        simp only [Am, Set.mem_preimage, lowerHitA0, Set.mem_ofPred_eq, Xm]
        refine ⟨by simpa using h0, ?_, by simpa using hm_le⟩
        intro j
        by_cases hj0 : j.1 = 0
        · have : g j.1 ω = 0 := by simp [hj0, h0]
          linarith
        · have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj0
          have hjlt : j.1 < m := j.2
          have hnot := hm_min j.1 hjlt
          have hmem : j.1 ∈ Finset.Icc 1 N :=
            Finset.mem_Icc.mpr ⟨hj1, le_trans (le_of_lt hjlt) (Finset.mem_Icc.mp hm_mem).2⟩
          have : ¬ g j.1 ω ≤ -h := fun hle => hnot ⟨hmem, hle⟩
          linarith
      exact Or.inr (by
        simp only [HitAbove, Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨m, hm_mem, hAm, hgtN⟩)
    · refine Or.inl ⟨h0, fun i hi => ?_⟩
      exact not_le.mp (fun hle => hex ⟨i, hi, hle⟩)
  have hP0_eq : P0 = T ∪ HitAbove :=
    Set.Subset.antisymm hP0_sub (Set.union_subset hT_sub_P0 hHit_sub_P0)
  have hdisj_T_Hit : Disjoint T HitAbove := by
    refine Set.disjoint_left.mpr ?_
    intro ω hTω hHitω
    simp only [HitAbove, Set.mem_iUnion, Set.mem_inter_iff] at hHitω
    obtain ⟨m, hm, hAm, _⟩ := hHitω
    have hm_le : g m ω ≤ -h := by
      have := hAm
      simp only [Am, Set.mem_preimage, lowerHitA0, Set.mem_ofPred_eq, Xm] at this
      exact this.2.2
    have hm_gt := hTω.2 m hm
    linarith
  have hT_eq : P.real T = P.real P0 - P.real HitAbove := by
    have hsum : P.real P0 = P.real T + P.real HitAbove := by
      rw [hP0_eq]
      exact measureReal_union (μ := P) hdisj_T_Hit hHitAbove_meas (measure_ne_top P _) (measure_ne_top P _)
    linarith
  have hHitAbove_sum : P.real HitAbove =
      ∑ m ∈ Finset.Icc 1 N, P.real (Am m ∩ {ω | -h < g N ω}) := by
    have hsum := measureReal_biUnion_finset (μ := P) (s := Finset.Icc 1 N)
      (f := fun m => Am m ∩ {ω | -h < g N ω})
      (by intro m hm m' hm' hne
          exact (hdisj hm hm' hne).mono Set.inter_subset_left Set.inter_subset_left)
      (fun m _ => (hAm_meas m).inter hgtN_meas)
      (by intro b hb; finiteness)
    simpa [HitAbove] using hsum
  have hHitRefl_sum : P.real HitRefl =
      ∑ m ∈ Finset.Icc 1 N, P.real (Am m ∩ {ω | -h < 2 * g m ω - g N ω}) := by
    have hmeas_all : ∀ m ∈ Finset.Icc 1 N,
        MeasurableSet (Am m ∩ {ω | -h < 2 * g m ω - g N ω}) := by
      intro m hm
      have hmeas : MeasurableSet {ω | -h < 2 * g m ω - g N ω} := by
        have hm' : Measurable (fun ω => 2 * g m ω - g N ω) :=
          ((hWm (t m)).const_mul (2 : ℝ)).sub (hWm (t N))
        exact hm' measurableSet_Ioi
      exact (hAm_meas m).inter hmeas
    have hsum := measureReal_biUnion_finset (μ := P) (s := Finset.Icc 1 N)
      (f := fun m => Am m ∩ {ω | -h < 2 * g m ω - g N ω})
      (by intro m hm m' hm' hne
          exact (hdisj hm hm' hne).mono Set.inter_subset_left Set.inter_subset_left)
      hmeas_all
      (by intro b hb; finiteness)
    simpa [HitRefl] using hsum
  have hHit_eq : P.real HitAbove = P.real HitRefl := by
    rw [hHitAbove_sum, hHitRefl_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact href_eq m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  have hlower_inc : G ∩ B0 ∩ Z0 ⊆ HitRefl := by
    intro ω hω
    rcases hω with ⟨⟨hG, hltN⟩, hZ0ω⟩
    simp only [G, B0, Z0, Set.mem_ofPred_eq] at hG hltN hZ0ω
    have hex : ∃ m ∈ Finset.Icc 1 N, g m ω ≤ -h :=
      ⟨N, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by linarith⟩
    let m := Nat.find hex
    have hm_spec := Nat.find_spec hex
    have hm_mem : m ∈ Finset.Icc 1 N := hm_spec.1
    have hm_le : g m ω ≤ -h := hm_spec.2
    have hm_min : ∀ j < m, ¬ (j ∈ Finset.Icc 1 N ∧ g j ω ≤ -h) := fun j hj =>
      Nat.find_min hex hj
    have hm_ge1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem).1
    have hm_leN : m ≤ N := (Finset.mem_Icc.mp hm_mem).2
    have hAm : ω ∈ Am m := by
      simp only [Am, Set.mem_preimage, lowerHitA0, Set.mem_ofPred_eq, Xm]
      refine ⟨by simpa [Z0] using hZ0ω, ?_, by simpa using hm_le⟩
      intro j
      by_cases hj0 : j.1 = 0
      · have : g j.1 ω = 0 := by simp [hj0, hZ0ω]
        linarith
      · have hj1 : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj0
        have hjlt : j.1 < m := j.2
        have hnot := hm_min j.1 hjlt
        have hmem : j.1 ∈ Finset.Icc 1 N :=
          Finset.mem_Icc.mpr ⟨hj1, le_trans (le_of_lt hjlt) hm_leN⟩
        have : ¬ g j.1 ω ≤ -h := fun hle => hnot ⟨hmem, hle⟩
        linarith
    have hprev_gt : -h < g (m - 1) ω := by
      by_cases hm1 : m - 1 = 0
      · have : g (m - 1) ω = 0 := by simp [hm1, hZ0ω]
        linarith
      · have hge1 : 1 ≤ m - 1 := Nat.one_le_iff_ne_zero.mpr hm1
        have hmem : m - 1 ∈ Finset.Icc 1 N :=
          Finset.mem_Icc.mpr ⟨hge1, by omega⟩
        have hnot := hm_min (m - 1) (by omega)
        have : ¬ g (m - 1) ω ≤ -h := fun hle => hnot ⟨hmem, hle⟩
        linarith
    have hstep : |g m ω - g (m - 1) ω| < η := by
      have hi : m - 1 < N := by omega
      have := hG (m - 1) hi
      simpa [Nat.sub_add_cancel hm_ge1] using this
    have hdiff : -η < g m ω - g (m - 1) ω := by
      have := abs_lt.mp hstep
      linarith
    have hrefl : -h < 2 * g m ω - g N ω := by
      linarith
    simp only [HitRefl, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨m, hm_mem, hAm, hrefl⟩
  have hHit_lower : P.real (G ∩ B0) - P.real Z0ᶜ ≤ P.real HitAbove := by
    have h1 : P.real (G ∩ B0) - P.real Z0ᶜ ≤ P.real ((G ∩ B0) ∩ Z0) :=
      measureReal_inter_ge_sub_compl (G ∩ B0) Z0
    have h2 : P.real ((G ∩ B0) ∩ Z0) ≤ P.real HitRefl :=
      measureReal_mono hlower_inc (measure_ne_top P HitRefl)
    rw [hHit_eq]
    linarith
  have hE_le_T : P.real E ≤ P.real T := by
    have hsub : E ⊆ T ∪ Z0ᶜ := by
      intro ω hω
      by_cases h0 : ω ∈ Z0
      · refine Or.inl ⟨?_, ?_⟩
        · exact h0
        · intro i hi
          exact hω i (Finset.mem_range.mpr (by
            have := (Finset.mem_Icc.mp hi).2
            omega))
      · exact Or.inr h0
    have hle : P.real E ≤ P.real (T ∪ Z0ᶜ) := measureReal_mono hsub
    have hle2 : P.real (T ∪ Z0ᶜ) ≤ P.real T + P.real Z0ᶜ := measureReal_union_le _ _
    linarith
  have hP0_le : P.real P0 ≤ P.real {ω | -h < g N ω} := by
    refine measureReal_mono ?_
    intro ω hω
    exact hω.2
  have hG_intersect : P.real B0 - P.real Gᶜ ≤ P.real (G ∩ B0) := by
    have := measureReal_inter_ge_sub_compl (P := P) B0 G
    simpa [Set.inter_comm] using this
  have hsym : P.real {ω | g N ω < -h - 2 * η} = P.real {ω | h + 2 * η < g N ω} := by
    have hlaw : HasLaw (g N) (gaussianReal 0 (H : ℝ≥0)) P := by
      simpa [g, t, gridTime_endpoint H hN] using hW.hasLaw_eval H
    have hfun : (-g N : Ω → ℝ) = fun ω => -g N ω := by
      ext ω; rfl
    have hlaw_neg : HasLaw (fun ω => -g N ω) (gaussianReal 0 (H : ℝ≥0)) P := by
      have h := gaussianReal_neg hlaw
      rw [show gaussianReal (-(0 : ℝ)) (H : ℝ≥0) = gaussianReal 0 (H : ℝ≥0) by simp] at h
      rwa [hfun] at h
    have hneg_meas : Measurable (fun ω => -g N ω) := by
      have h : Measurable (-g N) := measurable_neg.comp (hWm (t N))
      rwa [hfun] at h
    have hmap : P.map (fun ω => -g N ω) = P.map (g N) := by
      calc P.map (fun ω => -g N ω)
          = (P.map (g N)).map (fun x => -x) := by
              rw [Measure.map_map measurable_neg (hWm (t N))]
              rfl
        _ = (gaussianReal 0 (H : ℝ≥0)).map (fun x => -x) := by rw [hlaw.map_eq]
        _ = gaussianReal 0 (H : ℝ≥0) := by
              simpa using gaussianReal_map_neg (μ := 0) (v := (H : ℝ≥0))
        _ = P.map (g N) := hlaw.map_eq.symm
    have h1 : P.real {ω | g N ω < -h - 2 * η} =
        (P.map (fun ω => -g N ω)).real (Set.Ioi (h + 2 * η)) := by
      rw [map_measureReal_apply hneg_meas measurableSet_Ioi]
      congr 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
      constructor <;> intro hx <;> linarith
    have h2 : P.real {ω | h + 2 * η < g N ω} = (P.map (g N)).real (Set.Ioi (h + 2 * η)) := by
      rw [map_measureReal_apply (hWm (t N)) measurableSet_Ioi]
      rfl
    rw [h1, h2, hmap]
  have hsplit : P.real {ω | -h < g N ω} =
      P.real {ω | g N ω ∈ Set.Ioc (-h) (h + 2 * η)} + P.real {ω | h + 2 * η < g N ω} := by
    let U : Set Ω := {ω | g N ω ∈ Set.Ioc (-h) (h + 2 * η)}
    let V : Set Ω := {ω | h + 2 * η < g N ω}
    have hU_meas : MeasurableSet U := (hWm (t N)) measurableSet_Ioc
    have hV_meas : MeasurableSet V := (hWm (t N)) measurableSet_Ioi
    have hunion : {ω | -h < g N ω} = U ∪ V := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_union, U, V, Set.mem_Ioc]
      constructor
      · intro hx
        by_cases hle : g N ω ≤ h + 2 * η
        · exact Or.inl ⟨hx, hle⟩
        · exact Or.inr (by linarith)
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · linarith
    have hdisj : Disjoint U V := by
      refine Set.disjoint_left.mpr ?_
      intro ω hUω hVω
      simp only [U, V, Set.mem_ofPred_eq, Set.mem_Ioc] at hUω hVω
      linarith
    rw [hunion]
    exact measureReal_union hdisj hV_meas
  have hB0_pos : P.real B0 = P.real {ω | g N ω < -h - 2 * η} := rfl
  have hgN_eq : g N = W H := by
    funext ω
    simp [g, t, gridTime_endpoint H hN]
  have hGc_eq : Gᶜ = {ω | ∃ i < N, η ≤ |g (i + 1) ω - g i ω|} := by
    ext ω
    simp [G]
  have hB0_eq : P.real B0 = P.real {ω | h + 2 * η < g N ω} := by
    simpa [B0] using hsym
  have hHit_ge : P.real (G ∩ B0) ≤ P.real HitAbove := by
    linarith [hHit_lower, hZ0_real]
  calc P.real E
      ≤ P.real T := hE_le_T
    _ = P.real P0 - P.real HitAbove := hT_eq
    _ ≤ P.real {ω | -h < g N ω} - P.real (G ∩ B0) := by
        linarith [hP0_le, hHit_ge]
    _ ≤ P.real {ω | -h < g N ω} - (P.real B0 - P.real Gᶜ) := by
        linarith [hG_intersect]
    _ = P.real {ω | g N ω ∈ Set.Ioc (-h) (h + 2 * η)} + P.real Gᶜ := by
        linarith [hsplit, hB0_eq]
    _ = P.real {ω | W H ω ∈ Set.Ioc (-h) (h + 2 * η)} +
          P.real {ω | ∃ i < N, η ≤ |W (gridTime H N (i + 1)) ω - W (gridTime H N i) ω|} := by
        rw [hgN_eq, hGc_eq]


/-- Brownian motion stays above `-h` until time `H` with probability at most `h / √H`. -/
theorem brownian_measure_forall_gt_le (hW : IsBrownianReal W P) {h : ℝ} (hh : 0 < h) {H : ℝ≥0} (hH : 0 < H) :
    P {ω | ∀ s ≤ H, -h < W s ω} ≤ ENNReal.ofReal (h / √(H : ℝ)) := by
  let Wc : ℝ≥0 → Ω → ℝ := hW.toIsPreBrownianReal.mk W
  have hpre : IsPreBrownianReal Wc P :=
    (IsPreBrownianReal.isBrownianReal_mk hW.toIsPreBrownianReal).toIsPreBrownianReal
  have hWcm : ∀ t, Measurable (Wc t) := fun t =>
    IsPreBrownianReal.measurable_mk hW.toIsPreBrownianReal t
  have hWcc : ∀ ω, Continuous (Wc · ω) := fun ω =>
    IsPreBrownianReal.continuous_mk hW.toIsPreBrownianReal ω
  have hWc0 : ∀ᵐ ω ∂P, Wc 0 ω = 0 := hpre.eval_zero_ae_eq_zero
  have hae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Wc t ω = W t ω := IsBrownianReal.mk_ae_forall_eq hW
  have hmeas_eq : P {ω | ∀ s ≤ H, -h < W s ω} =
      P {ω | ∀ s ≤ H, -h < Wc s ω} := by
    apply measure_congr
    filter_upwards [hae] with ω hω
    refine propext ⟨fun h' s hs => ?_, fun h' s hs => ?_⟩
    · simpa [hω s] using h' s hs
    · simpa [hω s] using h' s hs
  rw [hmeas_eq]
  let η : ℝ := h / 4
  have hη : 0 < η := by positivity
  let S : Set ℝ := Set.Ioc (-h) (h + 2 * η)
  let Q : Set Ω := (Wc H) ⁻¹' S
  have hS_meas : MeasurableSet S := measurableSet_Ioc
  have hQ_meas : MeasurableSet Q := (hWcm H) hS_meas
  have hQ_le : P.real Q ≤ (2 * h + 2 * η) / Real.sqrt (2 * Real.pi * (H : ℝ)) := by
    have hv : (H : ℝ≥0) ≠ 0 := ne_of_gt hH
    have hIoc := gaussianReal_Ioc_real_le (v := H) hv (by linarith [hη, hh] : -h ≤ h + 2 * η)
    have hQeq : P.real Q = (gaussianReal 0 (H : ℝ≥0)).real S := by
      change P.real ((Wc H) ⁻¹' S) = _
      rw [← map_measureReal_apply (hWcm H) hS_meas, (hpre.hasLaw_eval H).map_eq]
    rw [hQeq]
    have hdiff : h + 2 * η - (-h) = 2 * h + 2 * η := by ring
    simpa [S, hdiff] using hIoc
  have hQ_bound : (2 * h + 2 * η) / Real.sqrt (2 * Real.pi * (H : ℝ)) ≤
      h / Real.sqrt (H : ℝ) := by
    have hHreal : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hHsqrt_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hHreal
    have hsqrt2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_ge : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      have hsq : (5 / 2 : ℝ) ^ 2 ≤ 2 * Real.pi := by
        have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
        norm_num at *
        linarith
      calc (5 / 2 : ℝ) = Real.sqrt ((5 / 2 : ℝ) ^ 2) := by
            rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
        _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt hsq
    have hnum : 2 * h + 2 * η = (5 / 2) * h := by simp [η]; ring
    rw [hnum, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hden : 0 < Real.sqrt (2 * Real.pi) * Real.sqrt (H : ℝ) :=
      mul_pos hsqrt2pi_pos hHsqrt_pos
    rw [div_le_div_iff₀ hden hHsqrt_pos]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt_ge hh.le) hHsqrt_pos.le
    nlinarith [hmul]
  let G : ℕ → Set Ω := fun N =>
    {ω | ∀ i < N, |Wc (gridTime H N (i + 1)) ω - Wc (gridTime H N i) ω| < η}
  have hG_meas : ∀ N, MeasurableSet (G N) := by
    intro N
    have hpred : ∀ i : ℕ, Measurable
        (fun ω => |Wc (gridTime H N (i + 1)) ω - Wc (gridTime H N i) ω|) := by
      intro i
      exact continuous_abs.measurable.comp ((hWcm _).sub (hWcm _))
    rw [show G N = ⋂ i ∈ Finset.range N,
        {ω | |Wc (gridTime H N (i + 1)) ω - Wc (gridTime H N i) ω| < η} by
      ext ω; simp [G]]
    exact MeasurableSet.biInter (Finset.range N).countable_toSet fun i _ =>
      (hpred i) measurableSet_Iio
  have hG_event : ∀ ω, ∀ᶠ N in atTop, ω ∈ G N := by
    simpa [G] using eventually_max_grid_increment_lt (W := Wc) hWcc (H := H) hH hη
  have hG_small : ∀ ε > 0, ∃ M, ∀ N ≥ M, P.real (G N)ᶜ ≤ ε := fun ε hε =>
    exists_measureReal_compl_le_of_eventually_mem G hG_meas hG_event hε
  have hA_real_le : P.real {ω | ∀ s ≤ H, -h < Wc s ω} ≤ h / Real.sqrt (H : ℝ) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := hG_small ε hε
    let N : ℕ := max M 1
    have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) (le_max_right M 1)
    have hNM : M ≤ N := le_max_left M 1
    have hsub : {ω | ∀ s ≤ H, -h < Wc s ω} ⊆
        {ω | ∀ i ∈ Finset.range (N + 1), -h < Wc (gridTime H N i) ω} := by
      intro ω hω i hi
      exact hω (gridTime H N i) (gridTime_le_endpoint H hNpos i)
    have hGrid := brownian_grid_forall_gt_le (W := Wc) hpre hWcm hWc0 hh hH hη hNpos
    have hGc : (G N)ᶜ =
        {ω | ∃ i < N, η ≤ |Wc (gridTime H N (i + 1)) ω - Wc (gridTime H N i) ω|} := by
      ext ω; simp [G]
    have hGrid_le : P.real {ω | ∀ i ∈ Finset.range (N + 1),
        -h < Wc (gridTime H N i) ω} ≤ P.real Q + P.real (G N)ᶜ := by
      rw [hGc]
      have hGrid' : P.real {ω | ∀ i ∈ Finset.range (N + 1), -h < Wc (gridTime H N i) ω} ≤
          P.real {ω | Wc H ω ∈ S} + P.real {ω | ∃ i < N,
            η ≤ |Wc (gridTime H N (i + 1)) ω - Wc (gridTime H N i) ω|} := by
        simpa [S] using hGrid
      exact hGrid'.trans (by rw [show Q = {ω | Wc H ω ∈ S} from rfl])
    have hQ_lt : P.real Q ≤ h / Real.sqrt (H : ℝ) := hQ_le.trans hQ_bound
    calc P.real {ω | ∀ s ≤ H, -h < Wc s ω}
        ≤ P.real {ω | ∀ i ∈ Finset.range (N + 1), -h < Wc (gridTime H N i) ω} :=
          measureReal_mono hsub
      _ ≤ P.real Q + P.real (G N)ᶜ := hGrid_le
      _ ≤ h / Real.sqrt (H : ℝ) + ε := add_le_add hQ_lt (hM N hNM)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hA_real_le

/-- Brownian motion leaves `(-b, b)` before time `H` with probability at most `4 exp(-b² / (2H))`. -/
theorem brownian_measure_exists_abs_ge_le (hW : IsBrownianReal W P) {b : ℝ} (hb : 0 < b) {H : ℝ≥0} (hH : 0 < H) :
    P {ω | ∃ s ≤ H, b ≤ |W s ω|} ≤ ENNReal.ofReal (4 * Real.exp (-b ^ 2 / (2 * H))) := by
  let Wc : ℝ≥0 → Ω → ℝ := hW.toIsPreBrownianReal.mk W
  have hpre : IsPreBrownianReal Wc P :=
    (IsPreBrownianReal.isBrownianReal_mk hW.toIsPreBrownianReal).toIsPreBrownianReal
  have hWcm : ∀ t, Measurable (Wc t) := fun t =>
    IsPreBrownianReal.measurable_mk hW.toIsPreBrownianReal t
  have hWcc : ∀ ω, Continuous (Wc · ω) := fun ω =>
    IsPreBrownianReal.continuous_mk hW.toIsPreBrownianReal ω
  have hWc0 : ∀ᵐ ω ∂P, Wc 0 ω = 0 := hpre.eval_zero_ae_eq_zero
  have hae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Wc t ω = W t ω := IsBrownianReal.mk_ae_forall_eq hW
  have hmeas_eq : P {ω | ∃ s ≤ H, b ≤ |W s ω|} =
      P {ω | ∃ s ≤ H, b ≤ |Wc s ω|} := by
    apply measure_congr
    filter_upwards [hae] with ω hω
    refine propext ?_
    constructor
    · rintro ⟨s, hs, hbs⟩
      exact ⟨s, hs, by simpa [hω s] using hbs⟩
    · rintro ⟨s, hs, hbs⟩
      exact ⟨s, hs, by simpa [hω s] using hbs⟩
  rw [hmeas_eq]
  have htail_upper_gen : ∀ {c : ℝ}, 0 < c →
      P.real {ω | c ≤ Wc H ω} ≤ Real.exp (-(c ^ 2) / (2 * (H : ℝ))) := by
    intro c hc
    calc P.real {ω | c ≤ Wc H ω}
        = (P.map (Wc H)).real (Set.Ici c) := by
            rw [map_measureReal_apply (hWcm H) measurableSet_Ici]
            rfl
      _ = (gaussianReal 0 (H : ℝ≥0)).real (Set.Ici c) := by
            rw [(hpre.hasLaw_eval H).map_eq]
      _ ≤ Real.exp (-(c ^ 2) / (2 * (H : ℝ))) := gaussianReal_Ici_real_le hH hc
  have hmap_sym : P.map (Wc H) = P.map (fun ω => -Wc H ω) := by
    have hfun : (-(Wc H) : Ω → ℝ) = fun ω => -Wc H ω := by ext ω; rfl
    calc P.map (Wc H) = gaussianReal 0 (H : ℝ≥0) := (hpre.hasLaw_eval H).map_eq
      _ = (gaussianReal 0 (H : ℝ≥0)).map (fun x => -x) := by
          simpa using (gaussianReal_map_neg (μ := 0) (v := (H : ℝ≥0))).symm
      _ = (P.map (Wc H)).map (fun x => -x) := by rw [(hpre.hasLaw_eval H).map_eq]
      _ = P.map (fun ω => -Wc H ω) := by
          rw [Measure.map_map measurable_neg (hWcm H)]
          rfl
  have hneg_meas : Measurable (fun ω => -Wc H ω) := by
    have hfun : (-(Wc H) : Ω → ℝ) = fun ω => -Wc H ω := by ext ω; rfl
    have h : Measurable (-(Wc H)) := measurable_neg.comp (hWcm H)
    rwa [hfun] at h
  have htail_lower_gen : ∀ {c : ℝ}, 0 < c →
      P.real {ω | Wc H ω ≤ -c} ≤ Real.exp (-(c ^ 2) / (2 * (H : ℝ))) := by
    intro c hc
    have hsym_prob : P.real {ω | Wc H ω ≤ -c} = P.real {ω | c ≤ Wc H ω} := by
      calc P.real {ω | Wc H ω ≤ -c}
          = P.real {ω | c ≤ -Wc H ω} := by
              congr 1; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
        _ = (P.map (fun ω => -Wc H ω)).real (Set.Ici c) := by
              rw [map_measureReal_apply hneg_meas measurableSet_Ici]
              rfl
        _ = (P.map (Wc H)).real (Set.Ici c) := by rw [← hmap_sym]
        _ = P.real {ω | c ≤ Wc H ω} := by
              rw [map_measureReal_apply (hWcm H) measurableSet_Ici]
              rfl
    rw [hsym_prob]
    exact htail_upper_gen hc
  let Wneg : ℝ≥0 → Ω → ℝ := fun t ω => -(Wc t ω)
  have hpre_neg : IsPreBrownianReal Wneg P := by
    refine hpre.neg.congr fun t => ?_
    filter_upwards with ω
    simp [Wneg]
  have hWm_neg : ∀ t, Measurable (Wneg t) := by
    intro t
    convert measurable_neg.comp (hWcm t) using 2
    ext ω
    rfl
  have hWneg0 : ∀ᵐ ω ∂P, Wneg 0 ω = 0 := by
    filter_upwards [hWc0] with ω hω
    simp [Wneg, hω]
  have hWneg_cont : ∀ ω, Continuous (Wneg · ω) := by
    intro ω
    have h : Continuous (fun t : ℝ≥0 => -(Wc t ω)) := (hWcc ω).neg
    simpa [Wneg] using h
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ε < b →
      P.real {ω | ∃ s ≤ H, b ≤ |Wc s ω|} ≤
        4 * Real.exp (-((b - ε) ^ 2) / (2 * (H : ℝ))) := by
    intro ε hε hεb
    let c : ℝ := b - ε
    have hc : 0 < c := sub_pos.mpr hεb
    let U : ℕ → Set Ω := fun N =>
      {ω | ∃ i ∈ Finset.range (N + 1), c ≤ Wc (gridTime H N i) ω}
    let L : ℕ → Set Ω := fun N =>
      {ω | ∃ i ∈ Finset.range (N + 1), Wc (gridTime H N i) ω ≤ -c}
    let F : ℕ → Set Ω := fun N => if N = 0 then ∅ else U N ∪ L N
    have hU_meas : ∀ N, MeasurableSet (U N) := by
      intro N
      rw [show U N = ⋃ i ∈ Finset.range (N + 1),
          {ω | c ≤ Wc (gridTime H N i) ω} by ext ω; simp [U]]
      exact MeasurableSet.biUnion (Finset.range (N + 1)).countable_toSet fun i _ =>
        (hWcm _) measurableSet_Ici
    have hL_meas : ∀ N, MeasurableSet (L N) := by
      intro N
      rw [show L N = ⋃ i ∈ Finset.range (N + 1),
          {ω | Wc (gridTime H N i) ω ≤ -c} by ext ω; simp [L]]
      exact MeasurableSet.biUnion (Finset.range (N + 1)).countable_toSet fun i _ =>
        (hWcm _) measurableSet_Iic
    have hF_meas : ∀ N, MeasurableSet (F N) := by
      intro N
      by_cases hN0 : N = 0
      · simp [F, hN0]
      · simp only [F]
        rw [ite_eq_right hN0]
        exact (hU_meas N).union (hL_meas N)
    have hF_bound : ∀ N, P.real (F N) ≤ 4 * Real.exp (-(c ^ 2) / (2 * (H : ℝ))) := by
      intro N
      by_cases hN0 : N = 0
      · simp [F, hN0]
        positivity
      · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
        have hF_eq : F N = U N ∪ L N := by simp only [F]; rw [ite_eq_right hN0]
        rw [hF_eq]
        have hU_le : P.real (U N) ≤ 2 * Real.exp (-(c ^ 2) / (2 * (H : ℝ))) := by
          have h := brownian_grid_max_ge_le (W := Wc) (H := H) (N := N) hpre hWcm hWc0 hc hNpos
          calc P.real (U N) ≤ 2 * P.real {ω | c ≤ Wc H ω} := h
            _ ≤ 2 * Real.exp (-(c ^ 2) / (2 * (H : ℝ))) := by
                gcongr
                exact htail_upper_gen hc
        have hL_eq_neg : L N =
            {ω | ∃ i ∈ Finset.range (N + 1), c ≤ Wneg (gridTime H N i) ω} := by
          ext ω
          simp only [L, Set.mem_ofPred_eq, Wneg]
          constructor
          · rintro ⟨i, hi, hle⟩
            exact ⟨i, hi, by linarith⟩
          · rintro ⟨i, hi, hle⟩
            exact ⟨i, hi, by linarith⟩
        have hL_le_neg : P.real {ω | ∃ i ∈ Finset.range (N + 1),
            c ≤ Wneg (gridTime H N i) ω} ≤
            2 * P.real {ω | c ≤ Wneg H ω} :=
          brownian_grid_max_ge_le (W := Wneg) (H := H) (N := N) hpre_neg hWm_neg hWneg0 hc hNpos
        have hWnegH_le : P.real {ω | c ≤ Wneg H ω} ≤
            Real.exp (-(c ^ 2) / (2 * (H : ℝ))) := by
          have hset : {ω | c ≤ Wneg H ω} = {ω | Wc H ω ≤ -c} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Wneg]
            constructor <;> intro h <;> linarith
          rw [hset]
          exact htail_lower_gen hc
        have hL_le : P.real (L N) ≤ 2 * Real.exp (-(c ^ 2) / (2 * (H : ℝ))) := by
          rw [hL_eq_neg]
          exact hL_le_neg.trans (by gcongr)
        have hU_union : P.real (U N ∪ L N) ≤ P.real (U N) + P.real (L N) :=
          measureReal_union_le _ _
        linarith
    have hA_event : ∀ ω ∈ {ω | ∃ s ≤ H, b ≤ |Wc s ω|}, ∀ᶠ N in atTop, ω ∈ F N := by
      intro ω hω
      obtain ⟨s, hs, hbs⟩ := hω
      have hs_mem : s ∈ Set.Icc (0 : ℝ≥0) H := ⟨by exact zero_le, hs⟩
      have hNpos_event : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
      by_cases hup : b ≤ Wc s ω
      · have hU_event : ∀ᶠ N in atTop,
            ∃ i ∈ Finset.range (N + 1), c ≤ Wc (gridTime H N i) ω :=
          eventually_grid_hits_above (W := Wc) hWcc hH hε ω
            ⟨s, hs_mem, le_trans (by linarith [hε]) hup⟩
        filter_upwards [hU_event, hNpos_event] with N hUN hN1
        have hN0 : N ≠ 0 := by omega
        have hFN : F N = U N ∪ L N := by simp only [F]; rw [ite_eq_right hN0]
        rw [hFN]
        exact Or.inl hUN
      · have hlt : Wc s ω < b := lt_of_not_ge hup
        have hle_negb : Wc s ω ≤ -b := by
          have h_abs : b ≤ |Wc s ω| := hbs
          rcases lt_or_ge (0 : ℝ) (Wc s ω) with hpos | hneg
          · rw [abs_of_pos hpos] at h_abs
            linarith
          · rcases lt_or_eq_of_le hneg with hlt0 | heq0
            · have habs : |Wc s ω| = -Wc s ω := abs_of_neg hlt0
              rw [habs] at h_abs
              linarith
            · have h_abs0 : |Wc s ω| = 0 := by simp [heq0]
              linarith
        have hL_event : ∀ᶠ N in atTop,
            ∃ i ∈ Finset.range (N + 1), c ≤ Wneg (gridTime H N i) ω :=
          eventually_grid_hits_above (W := Wneg) hWneg_cont hH hε ω
            ⟨s, hs_mem, by simp only [Wneg]; linarith⟩
        filter_upwards [hL_event, hNpos_event] with N hLN hN1
        have hN0 : N ≠ 0 := by omega
        have hFN : F N = U N ∪ L N := by simp only [F]; rw [ite_eq_right hN0]
        rw [hFN]
        refine Or.inr ?_
        rw [show L N = {ω | ∃ i ∈ Finset.range (N + 1), c ≤ Wneg (gridTime H N i) ω} from ?_]
        · exact hLN
        · ext ω
          simp only [L, Set.mem_ofPred_eq, Wneg]
          constructor <;> rintro ⟨i, hi, hle⟩ <;> exact ⟨i, hi, by linarith⟩
    exact measureReal_le_of_forall_eventually_mem (s := F) hF_meas hA_event hF_bound
  have hlim : Tendsto (fun ε : ℝ => 4 * Real.exp (-((b - ε) ^ 2) / (2 * (H : ℝ))))
      (𝓝[>] (0 : ℝ)) (𝓝 (4 * Real.exp (-(b ^ 2) / (2 * (H : ℝ))))) := by
    have hcont : Continuous (fun ε : ℝ => 4 * Real.exp (-((b - ε) ^ 2) / (2 * (H : ℝ)))) := by
      fun_prop
    have ht := hcont.tendsto 0
    simpa [sub_zero] using ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hreal_le : P.real {ω | ∃ s ≤ H, b ≤ |Wc s ω|} ≤
      4 * Real.exp (-(b ^ 2) / (2 * (H : ℝ))) := by
    refine ge_of_tendsto hlim ?_
    have hltb_nhds : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < b :=
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))) (Iio_mem_nhds hb)
    filter_upwards [self_mem_nhdsWithin, hltb_nhds] with ε hεpos hεltb
    exact hbound_eps ε hεpos hεltb
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hreal_le


/-- Brownian motion reaches `b` before `-a` with probability at most `a / (a + b)`. -/
theorem brownian_measure_exit_above_le (hW : IsBrownianReal W P) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    P {ω | ∃ s, b ≤ W s ω ∧ ∀ u ≤ s, -a < W u ω} ≤ ENNReal.ofReal (a / (a + b)) := by
  let Wc : ℝ≥0 → Ω → ℝ := hW.toIsPreBrownianReal.mk W
  have hpre : IsPreBrownianReal Wc P :=
    (IsPreBrownianReal.isBrownianReal_mk hW.toIsPreBrownianReal).toIsPreBrownianReal
  have hWcm : ∀ t, Measurable (Wc t) := fun t =>
    IsPreBrownianReal.measurable_mk hW.toIsPreBrownianReal t
  have hWcc : ∀ ω, Continuous (Wc · ω) := fun ω =>
    IsPreBrownianReal.continuous_mk hW.toIsPreBrownianReal ω
  have hWc0 : ∀ᵐ ω ∂P, Wc 0 ω = 0 := hpre.eval_zero_ae_eq_zero
  have hae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Wc t ω = W t ω := IsBrownianReal.mk_ae_forall_eq hW
  have hmeas_eq : P {ω | ∃ s, b ≤ W s ω ∧ ∀ u ≤ s, -a < W u ω} =
      P {ω | ∃ s, b ≤ Wc s ω ∧ ∀ u ≤ s, -a < Wc u ω} := by
    apply measure_congr
    filter_upwards [hae] with ω hω
    refine propext ?_
    constructor
    · rintro ⟨s, hbs, hlow⟩
      refine ⟨s, by simpa [hω s] using hbs, ?_⟩
      intro u hu
      simpa [hω u] using hlow u hu
    · rintro ⟨s, hbs, hlow⟩
      refine ⟨s, by simpa [hω s] using hbs, ?_⟩
      intro u hu
      simpa [hω u] using hlow u hu
  rw [hmeas_eq]
  let A : Set Ω := {ω | ∃ s, b ≤ Wc s ω ∧ ∀ u ≤ s, -a < Wc u ω}
  let Z0 : Set Ω := {ω | Wc 0 ω = 0}
  have hZ0_meas : MeasurableSet Z0 := by
    change MeasurableSet (Wc 0 ⁻¹' {0})
    exact (hWcm 0) (measurableSet_singleton 0)
  have hZ0_null : P Z0ᶜ = 0 := by
    have h0 : ∀ᵐ ω ∂P, Wc 0 ω = 0 := hWc0
    rw [ae_iff] at h0
    have hset : Z0ᶜ = {ω | ¬ Wc 0 ω = 0} := by ext ω; simp [Z0]
    rw [hset]
    exact h0
  have hZ0_real : P.real Z0ᶜ = 0 := by simp [Measure.real, hZ0_null]
  have hbound_B : ∀ B : ℝ, 0 < B → B < b → P.real A ≤ a / (a + B) := by
    intro B hB hBb
    have hbound_eta : ∀ η : ℝ, 0 < η → P.real A ≤ (a + η) / (a + B) := by
      intro η hη
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      let C : ℝ := (a + η) / (a + B) + δ
      have hABpos : 0 < a + B := add_pos ha hB
      have hC_gt : 0 < δ * (a + B) := mul_pos hδ hABpos
      let c : ℝ := η ^ 2 / 2
      have hcpos : 0 < c := by positivity
      have hpow_lim : Tendsto (fun k : ℕ => (k : ℝ) ^ 4 * Real.exp (-c * (k : ℝ)))
          atTop (𝓝 0) := by
        have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 c hcpos).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
        simpa [Function.comp_def, Real.rpow_natCast, c] using h
      have hinv_lim : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hev_exp : ∀ᶠ k : ℕ in atTop,
          (k : ℝ) ^ 4 * Real.exp (-c * (k : ℝ)) < δ * (a + B) / 2 :=
        hpow_lim.eventually (Iio_mem_nhds (by positivity))
      have hev_inv : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / (k : ℝ) < δ * (a + B) :=
        hinv_lim.eventually (Iio_mem_nhds hC_gt)
      let E : ℕ → Set Ω := fun k =>
        {ω | ∃ i ∈ Finset.Icc 1 (k ^ 2), B ≤ Wc (gridTime (k : ℝ≥0) (k ^ 2) i) ω ∧
          ∀ j ∈ Finset.Icc 1 (i - 1), -a < Wc (gridTime (k : ℝ≥0) (k ^ 2) j) ω ∧
            Wc (gridTime (k : ℝ≥0) (k ^ 2) j) ω < B}
      have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := by
        intro k
        rw [show E k = ⋃ i ∈ Finset.Icc 1 (k ^ 2),
            ({ω | ∀ j ∈ Finset.Icc 1 (i - 1),
                -a < Wc (gridTime (k : ℝ≥0) (k ^ 2) j) ω ∧
                  Wc (gridTime (k : ℝ≥0) (k ^ 2) j) ω < B} ∩
              {ω | B ≤ Wc (gridTime (k : ℝ≥0) (k ^ 2) i) ω}) by
          ext ω
          simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
          constructor
          · rintro ⟨i, hi, hBle, hprev⟩
            exact ⟨i, hi, hprev, hBle⟩
          · rintro ⟨i, hi, hprev, hBle⟩
            exact ⟨i, hi, hBle, hprev⟩]
        exact MeasurableSet.biUnion (Finset.Icc 1 (k ^ 2)).countable_toSet fun i _ =>
          (measurableSet_exitSafeAi (W := Wc) hWcm (A := a) (B := B)
            (H := (k : ℝ≥0)) (N := k ^ 2) (i := i)).inter
            ((hWcm _) measurableSet_Ici)
      have hev_bound : ∀ᶠ k : ℕ in atTop, P.real (E k) ≤ C := by
        filter_upwards [hev_exp, hev_inv, eventually_ge_atTop 1] with k hk_exp hk_inv hk1
        have hkpos : 0 < k := by omega
        have hkRpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
        let lam : ℝ := 1 / ((k : ℝ) ^ 2)
        have hlam : 0 < lam := by positivity
        have hExit := brownian_grid_exit_above_le (W := Wc) hpre hWcm hWc0 ha hB
          (H := (k : ℝ≥0)) (N := k ^ 2) (by positivity) hη hlam
        have hbad := brownian_grid_increment_bad_le (W := Wc) hpre hWcm hkpos hη
        have hExit' : P.real (E k) ≤
            (a + η + (lam / 2) * (k : ℝ) +
              (1 / (2 * lam)) * P.real {ω | ∃ i < k ^ 2,
                η ≤ |Wc (gridTime (k : ℝ≥0) (k ^ 2) (i + 1)) ω -
                     Wc (gridTime (k : ℝ≥0) (k ^ 2) i) ω|}) / (a + B) := by
          simpa [E] using hExit
        have hterm1 : (lam / 2) * (k : ℝ) = 1 / (2 * (k : ℝ)) := by
          simp [lam]
          field_simp [hkRpos.ne']
        have hterm2 : (1 / (2 * lam)) * P.real {ω | ∃ i < k ^ 2,
              η ≤ |Wc (gridTime (k : ℝ≥0) (k ^ 2) (i + 1)) ω -
                   Wc (gridTime (k : ℝ≥0) (k ^ 2) i) ω|} ≤
            (k : ℝ) ^ 4 * Real.exp (-c * (k : ℝ)) := by
          have hmul : (1 / (2 * lam)) = (k : ℝ) ^ 2 / 2 := by
            simp [lam]
            field_simp [hkRpos.ne']
          have hbad' : 2 * (k ^ 2 : ℝ) * Real.exp (-(η ^ 2) * (k : ℝ) / 2) =
              (k : ℝ) ^ 2 * (2 * Real.exp (-c * (k : ℝ))) := by
            simp [c]
            ring_nf
          calc (1 / (2 * lam)) * P.real {ω | ∃ i < k ^ 2,
                η ≤ |Wc (gridTime (k : ℝ≥0) (k ^ 2) (i + 1)) ω -
                     Wc (gridTime (k : ℝ≥0) (k ^ 2) i) ω|}
              ≤ (1 / (2 * lam)) * (2 * (k ^ 2 : ℝ) * Real.exp (-(η ^ 2) * (k : ℝ) / 2)) := by
                  gcongr
              _ = ((k : ℝ) ^ 2 / 2) * (2 * (k ^ 2 : ℝ) * Real.exp (-(η ^ 2) * (k : ℝ) / 2)) := by
                  rw [hmul]
              _ = (k : ℝ) ^ 4 * Real.exp (-c * (k : ℝ)) := by
                  simp [c]
                  field_simp [hkRpos.ne']
        have herr : (lam / 2) * (k : ℝ) + (1 / (2 * lam)) *
            P.real {ω | ∃ i < k ^ 2, η ≤ |Wc (gridTime (k : ℝ≥0) (k ^ 2) (i + 1)) ω -
                     Wc (gridTime (k : ℝ≥0) (k ^ 2) i) ω|} < δ * (a + B) := by
          have h1 : (lam / 2) * (k : ℝ) < δ * (a + B) / 2 := by
            rw [hterm1]
            have : 1 / (2 * (k : ℝ)) = (1 / (k : ℝ)) / 2 := by ring
            rw [this]
            nlinarith
          linarith [hterm2]
        have hnum : a + η + (lam / 2) * (k : ℝ) + (1 / (2 * lam)) *
            P.real {ω | ∃ i < k ^ 2, η ≤ |Wc (gridTime (k : ℝ≥0) (k ^ 2) (i + 1)) ω -
                     Wc (gridTime (k : ℝ≥0) (k ^ 2) i) ω|} ≤
            a + η + δ * (a + B) := by linarith
        calc P.real (E k)
            ≤ (a + η + (lam / 2) * (k : ℝ) + (1 / (2 * lam)) *
                P.real {ω | ∃ i < k ^ 2, η ≤ |Wc (gridTime (k : ℝ≥0) (k ^ 2) (i + 1)) ω -
                     Wc (gridTime (k : ℝ≥0) (k ^ 2) i) ω|}) / (a + B) := hExit'
          _ ≤ (a + η + δ * (a + B)) / (a + B) := by
                exact div_le_div_of_nonneg_right hnum hABpos.le
          _ = C := by
                simp only [C]
                field_simp [hABpos.ne']
      obtain ⟨K, hK⟩ := eventually_atTop.mp hev_bound
      let E' : ℕ → Set Ω := fun k => if k < K then ∅ else E k
      have hE'_meas : ∀ k, MeasurableSet (E' k) := by
        intro k
        by_cases hk : k < K
        · simp [E', hk]
        · simp only [E']; rw [ite_eq_right hk]; exact hE_meas k
      have hE'_bound : ∀ k, P.real (E' k) ≤ C := by
        intro k
        by_cases hk : k < K
        · simp [E', hk]; positivity
        · simp only [E']; rw [ite_eq_right hk]; exact hK k (le_of_not_gt hk)
      let AZ : Set Ω := Z0 ∩ A
      have hE_event : ∀ ω ∈ AZ, ∀ᶠ k in atTop, ω ∈ E' k := by
        intro ω hω
        obtain ⟨hZ0ω, hAω⟩ := hω
        obtain ⟨s0, hbs0, hlow⟩ := hAω
        have hs0pos : 0 < s0 := by
          by_contra hnot
          have h0 : s0 = 0 := by
            apply le_antisymm
            · exact le_of_not_gt hnot
            · exact zero_le
          have : Wc s0 ω = 0 := by
            rw [h0]
            simpa [Z0] using hZ0ω
          linarith [hb, hbs0]
        have hEk_event := grid_exit_eventually_of_continuous_exit
          (f := fun t : ℝ≥0 => Wc t ω) (hWcc ω) ha hB hBb hs0pos hbs0 hlow
        filter_upwards [hEk_event, eventually_ge_atTop K] with k hEk hkK
        have hKle : ¬ k < K := by omega
        simp only [E']
        rw [ite_eq_right hKle]
        exact hEk
      have hAZ_le : P.real AZ ≤ C :=
        measureReal_le_of_forall_eventually_mem (s := E') hE'_meas hE_event hE'_bound
      have hA_le_AZ : P.real A ≤ P.real AZ := by
        have hsub : A ⊆ AZ ∪ Z0ᶜ := by
          intro ω hω
          by_cases hZ : ω ∈ Z0
          · exact Or.inl ⟨hZ, hω⟩
          · exact Or.inr hZ
        have h1 : P.real A ≤ P.real (AZ ∪ Z0ᶜ) := measureReal_mono (μ := P) hsub (measure_ne_top P _)
        have h2 := measureReal_union_le (μ := P) AZ Z0ᶜ
        linarith [hZ0_real]
      exact hA_le_AZ.trans hAZ_le
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hη : 0 < ε * (a + B) := by positivity
    have h := hbound_eta (ε * (a + B)) hη
    have hABpos : 0 < a + B := add_pos ha hB
    have hrew : (a + ε * (a + B)) / (a + B) = a / (a + B) + ε := by
      field_simp [hABpos.ne']
    rwa [hrew] at h
  have hcontB : ContinuousAt (fun B : ℝ => a / (a + B)) b := by
    have hden : a + b ≠ 0 := by linarith
    exact ContinuousAt.div continuousAt_const (continuousAt_const.add continuousAt_id) hden
  have hlimB : Tendsto (fun B : ℝ => a / (a + B)) (𝓝[<] b) (𝓝 (a / (a + b))) :=
    hcontB.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio b))
  have hreal_le : P.real A ≤ a / (a + b) := by
    refine ge_of_tendsto hlimB ?_
    have hBpos : ∀ᶠ B : ℝ in 𝓝[<] b, 0 < B :=
      (nhdsWithin_le_nhds (s := Set.Iio b)) (Ioi_mem_nhds hb)
    filter_upwards [self_mem_nhdsWithin, hBpos] with B hBlt hBpos
    exact hbound_B B hBpos hBlt
  rw [← ENNReal.ofReal_toReal (measure_ne_top P A)]
  exact ENNReal.ofReal_le_ofReal hreal_le

end LevyMaps
