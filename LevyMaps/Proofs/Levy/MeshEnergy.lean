module

public import LevyMaps.Proofs.Levy.SquareCutoff
public import LevyMaps.Proofs.Levy.MeshExchange
public import LevyMaps.Proofs.Levy.BridgePrefix
public import LevyMaps.Proofs.Theorem62.BridgeLaw

/-!
# The truncated energy of a bridge on a fine mesh
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod
open scoped unitInterval NNReal ENNReal Classical

variable {T : LevyTriple}

private lemma squareCutoff_nonneg (ε x : ℝ) : 0 ≤ squareCutoff ε x := by
  unfold squareCutoff
  exact mul_nonneg (sq_nonneg x) (le_max_left _ _)

private lemma squareCutoff_le_sq (ε x : ℝ) : squareCutoff ε x ≤ x ^ 2 := by
  unfold squareCutoff
  have hfac : max 0 (min 1 (2 - |x| / ε)) ≤ 1 :=
    max_le (by norm_num) (min_le_left _ _)
  calc
    x ^ 2 * max 0 (min 1 (2 - |x| / ε)) ≤ x ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hfac (sq_nonneg x)
    _ = x ^ 2 := by ring

private lemma squareCutoff_le_four_sq {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    squareCutoff ε x ≤ 4 * ε ^ 2 := by
  by_cases hx : |x| ≤ 2 * ε
  · have hx2 : x ^ 2 ≤ 4 * ε ^ 2 := by
      have h3 : |x| ^ 2 ≤ (2 * ε) ^ 2 := by nlinarith [abs_nonneg x]
      rw [sq_abs] at h3
      nlinarith
    have hfac : max 0 (min 1 (2 - |x| / ε)) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    calc
      squareCutoff ε x = x ^ 2 * max 0 (min 1 (2 - |x| / ε)) := rfl
      _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hfac (sq_nonneg x)
      _ = x ^ 2 := by ring
      _ ≤ 4 * ε ^ 2 := hx2
  · push Not at hx
    have hdiv : 2 < |x| / ε := by
      rw [lt_div_iff₀ hε]
      nlinarith
    have hfac : max 0 (min 1 (2 - |x| / ε)) = 0 := by
      have hmin : min 1 (2 - |x| / ε) = 2 - |x| / ε := min_eq_right (by linarith)
      rw [hmin, max_eq_left (by linarith)]
    rw [squareCutoff, hfac, mul_zero]
    positivity

private lemma continuous_squareCutoff (ε : ℝ) : Continuous (squareCutoff ε) := by
  unfold squareCutoff
  fun_prop

private lemma measurable_squareCutoff (ε : ℝ) : Measurable (squareCutoff ε) :=
  (continuous_squareCutoff ε).measurable

private lemma squareCutoff_tendsto_zero {x : ℝ} :
    Tendsto (fun ε : ℝ => squareCutoff ε x) (𝓝[>] 0) (𝓝 0) := by
  by_cases hx : x = 0
  · subst x
    have hzero : (fun ε : ℝ => squareCutoff ε 0) = fun _ => 0 := by
      funext ε
      simp [squareCutoff]
    rw [hzero]
    exact tendsto_const_nhds
  · have hxpos : 0 < |x| := abs_pos.mpr hx
    have hdiv : Tendsto (fun ε : ℝ => |x| / ε) (𝓝[>] 0) atTop := by
      have hinv : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
        tendsto_inv_nhdsGT_zero
      have hmul : Tendsto (fun ε : ℝ => |x| * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
        (tendsto_const_nhds (x := |x|)).pos_mul_atTop hxpos hinv
      simpa only [div_eq_mul_inv] using hmul
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), squareCutoff ε x = 0 := by
      filter_upwards [hdiv.eventually (eventually_ge_atTop (2 : ℝ))] with ε hε
      have hmin : min 1 (2 - |x| / ε) = 2 - |x| / ε := min_eq_right (by linarith)
      rw [squareCutoff, hmin, max_eq_left (by linarith), mul_zero]
    exact tendsto_const_nhds.congr' (hev.mono fun ε hε => hε.symm)

private lemma integrable_min_abs_sq (hT : T.Admissible) :
    Integrable (fun r : ℝ => min |r| (r ^ 2)) T.π := by
  refine hT.integrable_min.congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hT.measure_Iic_zero] with r hr
  have hrpos : 0 < r := lt_of_not_ge hr
  simp [abs_of_nonneg hrpos.le]

private lemma squareCutoff_le_min_abs_sq {ε : ℝ} (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (r : ℝ) : squareCutoff ε r ≤ min |r| (r ^ 2) := by
  have hsq : squareCutoff ε r ≤ r ^ 2 := squareCutoff_le_sq ε r
  by_cases hr : |r| ≤ 1
  · have hr2 : r ^ 2 ≤ |r| := by
      have h3 : |r| ^ 2 ≤ |r| := by nlinarith [abs_nonneg r, hr]
      rwa [sq_abs] at h3
    exact le_min (hsq.trans hr2) hsq
  · push Not at hr
    have hdiv : 2 < |r| / ε := by
      rw [lt_div_iff₀ hε]
      nlinarith
    have hzero : squareCutoff ε r = 0 := by
      have hmin : min 1 (2 - |r| / ε) = 2 - |r| / ε := min_eq_right (by linarith)
      rw [squareCutoff, hmin, max_eq_left (by linarith), mul_zero]
    rw [hzero]
    exact le_min (abs_nonneg r) (sq_nonneg r)

private lemma integral_squareCutoff_tendsto_zero (hT : T.Admissible) :
    Tendsto (fun ε : ℝ => ∫ r, squareCutoff ε r ∂T.π) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := T.π) (l := 𝓝[>] (0 : ℝ))
    (F := fun (ε : ℝ) (r : ℝ) => squareCutoff ε r) (f := fun _ : ℝ => (0 : ℝ))
    (fun r : ℝ => min |r| (r ^ 2))
    (by
      filter_upwards [self_mem_nhdsWithin] with ε _
      exact (measurable_squareCutoff ε).aestronglyMeasurable)
    (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      filter_upwards with r
      rw [Real.norm_eq_abs, abs_of_nonneg (squareCutoff_nonneg ε r)]
      exact squareCutoff_le_min_abs_sq hε.1 hε.2.le r)
    (integrable_min_abs_sq hT)
    (Eventually.of_forall fun r => squareCutoff_tendsto_zero)
  simpa using h

/-- The sum of the truncated squares of the increments on the mesh of step `1 / m`. -/
def meshEnergy (ε : ℝ) (m : ℕ) (f : D 1 ℝ) : ℝ :=
  ∑ i : Fin m, squareCutoff ε (meshIncrement m f i)

private lemma measurable_meshEnergy (ε : ℝ) (m : ℕ) : Measurable (meshEnergy ε m) := by
  unfold meshEnergy
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  exact (measurable_squareCutoff ε).comp
    ((measurable_pi_apply i).comp (measurable_meshIncrement m))

private abbrev halfT : ℝ := ((1 / 2 : ℝ≥0) : ℝ)

private lemma halfT_eq : halfT = 1 / 2 := by norm_num [halfT]

private lemma halfT_le_one : halfT ≤ 1 := by norm_num [halfT]

private noncomputable def halfMeshTime (k j : ℕ) : ℝ≥0 :=
  ⟨(j : ℝ) / ((k + k : ℕ) : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

private noncomputable def halfMeshStep (k : ℕ) : ℝ≥0 := halfMeshTime k 1

private lemma halfMeshTime_coe (k j : ℕ) :
    (halfMeshTime k j : ℝ) = (j : ℝ) / ((k + k : ℕ) : ℝ) := rfl

private lemma halfMeshStep_coe (k : ℕ) :
    (halfMeshStep k : ℝ) = 1 / ((k + k : ℕ) : ℝ) := by
  rw [halfMeshStep, halfMeshTime_coe]
  norm_num

private lemma halfMeshTime_succ (k j : ℕ) :
    halfMeshTime k (j + 1) = halfMeshTime k j + halfMeshStep k := by
  apply NNReal.eq
  rw [NNReal.coe_add, halfMeshTime_coe, halfMeshStep_coe, halfMeshTime_coe]
  push_cast
  rw [← add_div]

private lemma halfTime_le_halfT {k : ℕ} (hk : 0 < k) {j : ℕ} (hj : j ≤ k) :
    (j : ℝ) / ((k + k : ℕ) : ℝ) ≤ halfT := by
  rw [halfT_eq]
  have hden : (0 : ℝ) < ((k + k : ℕ) : ℝ) := by
    have hpos : 0 < k + k := Nat.add_pos_left hk k
    exact_mod_cast hpos
  have hcast : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
  calc
    (j : ℝ) / ((k + k : ℕ) : ℝ) ≤ (k : ℝ) / ((k + k : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hcast hden.le
    _ = 1 / 2 := by
      have hkR : (k : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_add]
      field_simp
      ring

private lemma halfTime_succ_le_halfT {k : ℕ} (hk : 0 < k) (i : Fin k) :
    ((i : ℝ) + 1) / ((k + k : ℕ) : ℝ) ≤ halfT := by
  have h := halfTime_le_halfT hk (j := i.val + 1) (Nat.succ_le_of_lt i.isLt)
  simpa only [Nat.cast_add, Nat.cast_one] using h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → DLoc}

private noncomputable def freeIncrement (X : Ω → DLoc) (k j : ℕ) (ω : Ω) : ℝ :=
  DLoc.eval (halfMeshTime k (j + 1)) (X ω) - DLoc.eval (halfMeshTime k j) (X ω)

private noncomputable def freeHalfEnergy (X : Ω → DLoc) (ε : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin k, squareCutoff ε (freeIncrement X k i.val ω)

omit [IsProbabilityMeasure P] in
private lemma measurable_freeIncrement (hX : IsLevyProcess T X P) (k j : ℕ) :
    Measurable (fun ω : Ω => freeIncrement X k j ω) := by
  unfold freeIncrement
  exact ((DLoc.measurable_eval _).comp hX.measurable).sub
    ((DLoc.measurable_eval _).comp hX.measurable)

omit [IsProbabilityMeasure P] in
private lemma measurable_freeHalfEnergy (hX : IsLevyProcess T X P) (ε : ℝ) (k : ℕ) :
    Measurable (freeHalfEnergy X ε k) := by
  unfold freeHalfEnergy
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  exact (measurable_squareCutoff ε).comp (measurable_freeIncrement hX k i.val)

private lemma integrable_squareCutoff_comp {Y : Ω → ℝ} (hY : Measurable Y) {ε : ℝ}
    (hε : 0 < ε) : Integrable (fun ω : Ω => squareCutoff ε (Y ω)) P := by
  refine Integrable.of_bound ((measurable_squareCutoff ε).comp hY).aestronglyMeasurable
    (4 * ε ^ 2) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (squareCutoff_nonneg ε (Y ω))]
  exact squareCutoff_le_four_sq hε (Y ω)

private lemma memLp_squareCutoff_comp {Y : Ω → ℝ} (hY : Measurable Y) {ε : ℝ}
    (hε : 0 < ε) : MemLp (fun ω : Ω => squareCutoff ε (Y ω)) 2 P := by
  refine MemLp.of_bound ((measurable_squareCutoff ε).comp hY).aestronglyMeasurable
    (4 * ε ^ 2) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (squareCutoff_nonneg ε (Y ω))]
  exact squareCutoff_le_four_sq hε (Y ω)

omit [IsProbabilityMeasure P] in
private lemma iIndepFun_squareCutoff_freeIncrement (hX : IsLevyProcess T X P)
    (ε : ℝ) (k : ℕ) :
    iIndepFun (fun (i : Fin k) (ω : Ω) =>
      squareCutoff ε (freeIncrement X k i.val ω)) P := by
  let t : Fin (k + k + 1) → ℝ≥0 := fun j => halfMeshTime k j.val
  have ht : Monotone t := by
    intro j l hjl
    apply NNReal.coe_le_coe.mp
    simp only [t, halfMeshTime]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hjl) (Nat.cast_nonneg _)
  have hind_all := hX.indep (k + k) t ht
  have hind_inc : iIndepFun (fun (i : Fin (k + k)) (ω : Ω) =>
      freeIncrement X k i.val ω) P := by
    simpa only [t, freeIncrement, Fin.val_succ, Fin.val_castSucc] using hind_all
  let g : Fin k → Fin (k + k) := fun i => Fin.castAdd k i
  have hg : Function.Injective g := by
    intro i j hij
    apply Fin.ext
    have := congrArg Fin.val hij
    simpa [g] using this
  have hind_k0 := iIndepFun.precomp (g := g) hg hind_inc
  have hind_k : iIndepFun (fun (i : Fin k) (ω : Ω) =>
      freeIncrement X k i.val ω) P := by
    simpa only [g, Fin.val_castAdd] using hind_k0
  simpa only [Function.comp_def] using
    hind_k.comp (fun _ : Fin k => squareCutoff ε) (fun _ => measurable_squareCutoff ε)

private lemma integral_freeHalfEnergy_eq (hX : IsLevyProcess T X P) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) :
    ∫ ω, freeHalfEnergy X ε k ω ∂P =
      (k : ℝ) * ∫ ω, squareCutoff ε (DLoc.eval (halfMeshStep k) (X ω)) ∂P := by
  have hInt : ∀ i : Fin k, Integrable (fun ω : Ω =>
      squareCutoff ε (freeIncrement X k i.val ω)) P :=
    fun i => integrable_squareCutoff_comp (measurable_freeIncrement hX k i.val) hε
  have hsum : ∫ ω, freeHalfEnergy X ε k ω ∂P =
      ∑ i : Fin k, ∫ ω, squareCutoff ε (freeIncrement X k i.val ω) ∂P := by
    unfold freeHalfEnergy
    exact integral_finsetSum Finset.univ (fun i _ => hInt i)
  rw [hsum]
  have hterm : ∀ i : Fin k, ∫ ω, squareCutoff ε (freeIncrement X k i.val ω) ∂P =
      ∫ ω, squareCutoff ε (DLoc.eval (halfMeshStep k) (X ω)) ∂P := by
    intro i
    have hstat := hX.stationary (halfMeshTime k i.val) (halfMeshStep k)
    have hinc_eq : (fun ω : Ω =>
        DLoc.eval (halfMeshTime k i.val + halfMeshStep k) (X ω) -
          DLoc.eval (halfMeshTime k i.val) (X ω)) =
        fun ω => freeIncrement X k i.val ω := by
      funext ω
      unfold freeIncrement
      rw [← halfMeshTime_succ k i.val]
    have hdist : IdentDistrib (fun ω : Ω => squareCutoff ε (freeIncrement X k i.val ω))
        (fun ω : Ω => squareCutoff ε (DLoc.eval (halfMeshStep k) (X ω))) P P := by
      have h := hstat.comp (measurable_squareCutoff ε)
      simpa only [Function.comp_def, hinc_eq] using h
    exact hdist.integral_eq
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma variance_freeHalfEnergy_eq (hX : IsLevyProcess T X P) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) :
    variance (freeHalfEnergy X ε k) P =
      (k : ℝ) * variance (fun ω : Ω => squareCutoff ε (DLoc.eval (halfMeshStep k) (X ω))) P := by
  let Y : Fin k → Ω → ℝ := fun i ω => squareCutoff ε (freeIncrement X k i.val ω)
  have hYlp : ∀ i : Fin k, MemLp (Y i) 2 P := fun i =>
    memLp_squareCutoff_comp (measurable_freeIncrement hX k i.val) hε
  have hind := iIndepFun_squareCutoff_freeIncrement hX ε k
  have hpair : Set.Pairwise (↑(Finset.univ : Finset (Fin k))) fun i j => Y i ⟂ᵢ[P] Y j := by
    intro i _ j _ hij
    exact hind.indepFun hij
  have hsumEq : freeHalfEnergy X ε k = ∑ i : Fin k, Y i := by
    funext ω
    simp [freeHalfEnergy, Y, Finset.sum_apply]
  have hYlp' : ∀ i ∈ (Finset.univ : Finset (Fin k)), MemLp (Y i) 2 P :=
    fun i _ => hYlp i
  rw [hsumEq, IndepFun.variance_sum (s := Finset.univ) hYlp' hpair]
  have hterm : ∀ i : Fin k, variance (Y i) P =
      variance (fun ω : Ω => squareCutoff ε (DLoc.eval (halfMeshStep k) (X ω))) P := by
    intro i
    have hstat := hX.stationary (halfMeshTime k i.val) (halfMeshStep k)
    have hinc_eq : (fun ω : Ω =>
        DLoc.eval (halfMeshTime k i.val + halfMeshStep k) (X ω) -
          DLoc.eval (halfMeshTime k i.val) (X ω)) =
        fun ω => freeIncrement X k i.val ω := by
      funext ω
      unfold freeIncrement
      rw [← halfMeshTime_succ k i.val]
    have hdist : IdentDistrib (Y i)
        (fun ω : Ω => squareCutoff ε (DLoc.eval (halfMeshStep k) (X ω))) P P := by
      have h := hstat.comp (measurable_squareCutoff ε)
      simpa only [Y, Function.comp_def, hinc_eq] using h
    exact hdist.variance_eq
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma variance_squareCutoff_eval_le (hX : IsLevyProcess T X P) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ≥0) :
    variance (fun ω : Ω => squareCutoff ε (DLoc.eval t (X ω))) P ≤
      4 * ε ^ 2 * ∫ ω, squareCutoff ε (DLoc.eval t (X ω)) ∂P := by
  let Y : Ω → ℝ := fun ω => squareCutoff ε (DLoc.eval t (X ω))
  have hYmeas : Measurable Y :=
    (measurable_squareCutoff ε).comp ((DLoc.measurable_eval t).comp hX.measurable)
  have hYint : Integrable Y P :=
    integrable_squareCutoff_comp ((DLoc.measurable_eval t).comp hX.measurable) hε
  have hY2int : Integrable (fun ω => (Y ω) ^ 2) P := by
    have h4 : (0 : ℝ) ≤ 4 * ε ^ 2 := by positivity
    refine Integrable.of_bound (hYmeas.pow_const 2).aestronglyMeasurable ((4 * ε ^ 2) ^ 2) ?_
    filter_upwards with ω
    have hYnn : 0 ≤ Y ω := squareCutoff_nonneg ε _
    have hYb : Y ω ≤ 4 * ε ^ 2 := squareCutoff_le_four_sq hε _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Y ω))]
    nlinarith
  have hprodint : Integrable (fun ω => 4 * ε ^ 2 * Y ω) P := hYint.const_mul (4 * ε ^ 2)
  have hvar_le := variance_le_expectation_sq (μ := P) (X := Y) hYmeas.aestronglyMeasurable
  have hsq_le : (fun ω => (Y ω) ^ 2) ≤ᵐ[P] fun ω => 4 * ε ^ 2 * Y ω := by
    filter_upwards with ω
    have hYnn : 0 ≤ Y ω := squareCutoff_nonneg ε _
    have hYb : Y ω ≤ 4 * ε ^ 2 := squareCutoff_le_four_sq hε _
    nlinarith
  have hint_le : ∫ ω, (Y ω) ^ 2 ∂P ≤ ∫ ω, 4 * ε ^ 2 * Y ω ∂P :=
    integral_mono_ae hY2int hprodint hsq_le
  calc
    variance Y P ≤ ∫ ω, (Y ω) ^ 2 ∂P := hvar_le
    _ ≤ ∫ ω, 4 * ε ^ 2 * Y ω ∂P := hint_le
    _ = 4 * ε ^ 2 * ∫ ω, Y ω ∂P := integral_const_mul _ _

private lemma half_mul_inv_halfMeshStep_mul {k : ℕ} (hk : 0 < k) (x : ℝ) :
    (1 / 2 : ℝ) * ((halfMeshStep k : ℝ)⁻¹ * x) = (k : ℝ) * x := by
  have hden : ((k + k : ℕ) : ℝ) ≠ 0 := by
    have hpos : 0 < k + k := Nat.add_pos_left hk k
    exact_mod_cast (Nat.ne_of_gt hpos)
  have hinv : ((1 : ℝ) / ((k + k : ℕ) : ℝ))⁻¹ = ((k + k : ℕ) : ℝ) := by
    field_simp [hden]
  rw [halfMeshStep_coe, hinv]
  have hcast : ((k + k : ℕ) : ℝ) = 2 * (k : ℝ) := by
    push_cast
    ring
  rw [hcast]
  ring

private lemma tendsto_halfMeshStep :
    Tendsto (fun k : ℕ => halfMeshStep k) atTop (𝓝[>] (0 : ℝ≥0)) := by
  have hden : Tendsto (fun k : ℕ => ((k + k : ℕ) : ℝ)) atTop atTop := by
    have h2 := tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    convert h2 using 1
    ext k
    push_cast
    ring
  have hstep_R : Tendsto (fun k : ℕ => (halfMeshStep k : ℝ)) atTop (𝓝 0) := by
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
    simpa only [halfMeshStep_coe] using hdiv
  have hstep_NN : Tendsto (fun k : ℕ => halfMeshStep k) atTop (𝓝 (0 : ℝ≥0)) := by
    rw [← NNReal.tendsto_coe]
    simpa using hstep_R
  refine tendsto_nhdsWithin_iff.mpr ⟨hstep_NN, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  change (0 : ℝ≥0) < halfMeshStep k
  rw [← NNReal.coe_pos, halfMeshStep_coe]
  have hdenpos : (0 : ℝ) < ((k + k : ℕ) : ℝ) := by
    have : 0 < k + k := Nat.add_pos_left hk k
    exact_mod_cast this
  exact one_div_pos.mpr hdenpos

private lemma tendsto_integral_freeHalfEnergy (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ => ∫ ω, freeHalfEnergy X ε k ω ∂P) atTop
      (𝓝 (T.β + (1 / 2 : ℝ) * ∫ r, squareCutoff ε r ∂T.π)) := by
  have hbase := (tendsto_inv_mul_integral_squareCutoff hT hX hε).comp tendsto_halfMeshStep
  have hmul := hbase.const_mul (1 / 2 : ℝ)
  have hlimEq : (1 / 2 : ℝ) * (2 * T.β + ∫ r, squareCutoff ε r ∂T.π) =
      T.β + (1 / 2 : ℝ) * ∫ r, squareCutoff ε r ∂T.π := by ring
  rw [hlimEq] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  rw [integral_freeHalfEnergy_eq hX hε k]
  exact half_mul_inv_halfMeshStep_mul hk _

private lemma memLp_freeHalfEnergy (hX : IsLevyProcess T X P) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    MemLp (freeHalfEnergy X ε k) 2 P := by
  have hSmeas := measurable_freeHalfEnergy hX ε k
  have h4 : (0 : ℝ) ≤ 4 * ε ^ 2 := by positivity
  refine MemLp.of_bound hSmeas.aestronglyMeasurable ((k : ℝ) * (4 * ε ^ 2)) ?_
  filter_upwards with ω
  have hnn : 0 ≤ freeHalfEnergy X ε k ω := by
    unfold freeHalfEnergy
    exact Finset.sum_nonneg fun i _ => squareCutoff_nonneg ε _
  have hle : freeHalfEnergy X ε k ω ≤ (k : ℝ) * (4 * ε ^ 2) := by
    unfold freeHalfEnergy
    calc
      ∑ i : Fin k, squareCutoff ε (freeIncrement X k i.val ω)
          ≤ ∑ _i : Fin k, 4 * ε ^ 2 :=
            Finset.sum_le_sum fun i _ => squareCutoff_le_four_sq hε _
      _ = (k : ℝ) * (4 * ε ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

private lemma variance_freeHalfEnergy_le (hX : IsLevyProcess T X P) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) {B : ℝ} (hB : ∫ ω, freeHalfEnergy X ε k ω ∂P ≤ B) :
    variance (freeHalfEnergy X ε k) P ≤ 4 * ε ^ 2 * B := by
  rw [variance_freeHalfEnergy_eq hX hε k]
  have hbase := variance_squareCutoff_eval_le hX hε (halfMeshStep k)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hε4 : (0 : ℝ) ≤ 4 * ε ^ 2 := by positivity
  calc
    (k : ℝ) * variance (fun ω : Ω => squareCutoff ε (DLoc.eval (halfMeshStep k) (X ω))) P
        ≤ (k : ℝ) * (4 * ε ^ 2 *
            ∫ ω, squareCutoff ε (DLoc.eval (halfMeshStep k) (X ω)) ∂P) :=
          mul_le_mul_of_nonneg_left hbase hk0
    _ = 4 * ε ^ 2 * ((k : ℝ) *
          ∫ ω, squareCutoff ε (DLoc.eval (halfMeshStep k) (X ω)) ∂P) := by ring
    _ = 4 * ε ^ 2 * ∫ ω, freeHalfEnergy X ε k ω ∂P := by
          rw [integral_freeHalfEnergy_eq hX hε k]
    _ ≤ 4 * ε ^ 2 * B := mul_le_mul_of_nonneg_left hB hε4

private theorem freeHalfEnergy_close (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {δ η' : ℝ} (hδ : 0 < δ) (hη' : 0 < η') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ᶠ k : ℕ in atTop,
      P {ω : Ω | δ / 2 < |freeHalfEnergy X ε k ω - T.β|} ≤ ENNReal.ofReal η' := by
  let B : ℝ := |T.β| + 1
  have hBpos : 0 < B := by
    dsimp [B]
    positivity
  let Iπ : ℝ → ℝ := fun ε => ∫ r, squareCutoff ε r ∂T.π
  have hπ_lim : Tendsto Iπ (𝓝[>] (0 : ℝ)) (𝓝 0) := integral_squareCutoff_tendsto_zero hT
  have hπ_le_one : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Iπ ε ≤ 1 := by
    filter_upwards [hπ_lim.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))] with ε hε
    have hε' : |Iπ ε| < 1 := by simpa [Real.dist_eq] using hε
    exact (abs_lt.mp hε').2.le
  have hhalf_lim : Tendsto (fun ε : ℝ => (T.β + (1 / 2 : ℝ) * Iπ ε) - T.β)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => (1 / 2 : ℝ) * Iπ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hπ_lim.const_mul (1 / 2 : ℝ)
    refine h1.congr' (Eventually.of_forall fun ε => ?_)
    ring
  have hhalf_abs : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(T.β + (1 / 2 : ℝ) * Iπ ε) - T.β| < δ / 8 := by
    filter_upwards [hhalf_lim.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < δ / 8))] with ε hε
    simpa [Real.dist_eq] using hε
  have hv_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      64 * ε ^ 2 * B / δ ^ 2 ≤ η' := by
    have hcont : Continuous (fun ε : ℝ => 64 * ε ^ 2 * B / δ ^ 2) := by fun_prop
    have h0 : (fun ε : ℝ => 64 * ε ^ 2 * B / δ ^ 2) 0 = 0 := by ring
    have hv_lim : Tendsto (fun ε : ℝ => 64 * ε ^ 2 * B / δ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
      simpa [h0] using h
    filter_upwards [hv_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) hη')] with ε hε
    have hε' : |64 * ε ^ 2 * B / δ ^ 2| < η' := by
      simpa only [Real.dist_eq, sub_zero] using hε
    exact (abs_lt.mp hε').2.le
  have hglob : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ Iπ ε ≤ 1 ∧
        |(T.β + (1 / 2 : ℝ) * Iπ ε) - T.β| ≤ δ / 8 ∧
        64 * ε ^ 2 * B / δ ^ 2 ≤ η' := by
    filter_upwards [self_mem_nhdsWithin, hπ_le_one,
      hhalf_abs.mono fun _ h => h.le, hv_le] with ε hpos hle1 hh hv
    exact ⟨hpos, hle1, hh, hv⟩
  rcases (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hglob with ⟨b, hb, hsub⟩
  refine ⟨b / 2, half_pos hb, ?_⟩
  intro ε hε hεle
  have hεlt : ε < b := lt_of_le_of_lt hεle (half_lt_self hb)
  rcases hsub ⟨hε, hεlt⟩ with ⟨_, hIπ_le_one, hβ_close, hvar_close⟩
  dsimp only [Iπ] at hIπ_le_one hβ_close
  have hExp := tendsto_integral_freeHalfEnergy hT hX hε
  have hInt_le_B : ∀ᶠ k : ℕ in atTop, ∫ ω, freeHalfEnergy X ε k ω ∂P ≤ B := by
    have hball := hExp.eventually
      (Metric.ball_mem_nhds (T.β + (1 / 2 : ℝ) * ∫ r, squareCutoff ε r ∂T.π)
        (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hball] with k hk
    have hk' : |∫ ω, freeHalfEnergy X ε k ω ∂P -
        (T.β + (1 / 2 : ℝ) * ∫ r, squareCutoff ε r ∂T.π)| < 1 / 2 := by
      simpa [Real.dist_eq] using hk
    have hlim_le : T.β + (1 / 2 : ℝ) * ∫ r, squareCutoff ε r ∂T.π ≤ |T.β| + 1 / 2 := by
      have hβ : T.β ≤ |T.β| := le_abs_self T.β
      nlinarith [hIπ_le_one]
    have hup := (abs_lt.mp hk').2
    dsimp [B]
    linarith
  have hE_close : ∀ᶠ k : ℕ in atTop,
      |∫ ω, freeHalfEnergy X ε k ω ∂P - T.β| < δ / 4 := by
    have hball := hExp.eventually
      (Metric.ball_mem_nhds (T.β + (1 / 2 : ℝ) * ∫ r, squareCutoff ε r ∂T.π)
        (by positivity : (0 : ℝ) < δ / 8))
    filter_upwards [hball] with k hk
    have hk' : |∫ ω, freeHalfEnergy X ε k ω ∂P -
        (T.β + (1 / 2 : ℝ) * ∫ r, squareCutoff ε r ∂T.π)| < δ / 8 := by
      simpa [Real.dist_eq] using hk
    have htri : |∫ ω, freeHalfEnergy X ε k ω ∂P - T.β| ≤
        |∫ ω, freeHalfEnergy X ε k ω ∂P -
          (T.β + (1 / 2 : ℝ) * ∫ r, squareCutoff ε r ∂T.π)| +
        |(T.β + (1 / 2 : ℝ) * ∫ r, squareCutoff ε r ∂T.π) - T.β| := by
      have heq : ∫ ω, freeHalfEnergy X ε k ω ∂P - T.β =
          (∫ ω, freeHalfEnergy X ε k ω ∂P -
            (T.β + (1 / 2 : ℝ) * ∫ r, squareCutoff ε r ∂T.π)) +
          ((T.β + (1 / 2 : ℝ) * ∫ r, squareCutoff ε r ∂T.π) - T.β) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith
  filter_upwards [hInt_le_B, hE_close] with k hIntB hEclose
  let S : Ω → ℝ := freeHalfEnergy X ε k
  have hSLp : MemLp S 2 P := memLp_freeHalfEnergy hX hε k
  have hCheb := meas_ge_le_variance_div_sq hSLp (c := δ / 4) (by linarith)
  have hsub : {ω : Ω | δ / 2 < |S ω - T.β|} ⊆
      {ω : Ω | δ / 4 ≤ |S ω - ∫ ω, S ω ∂P|} := by
    intro ω hω
    have hω' : δ / 2 < |S ω - T.β| := hω
    have htri : |S ω - T.β| ≤ |S ω - ∫ ω, S ω ∂P| + |(∫ ω, S ω ∂P) - T.β| := by
      have heq : S ω - T.β = (S ω - ∫ ω, S ω ∂P) + ((∫ ω, S ω ∂P) - T.β) := by
        ring
      rw [heq]
      exact abs_add_le _ _
    have hE : |(∫ ω, S ω ∂P) - T.β| < δ / 4 := by simpa [S] using hEclose
    have : δ / 4 < |S ω - ∫ ω, S ω ∂P| := by linarith
    exact le_of_lt this
  have hVar_le : variance S P ≤ 4 * ε ^ 2 * B :=
    variance_freeHalfEnergy_le hX hε k (by simpa [S] using hIntB)
  have hratio : variance S P / (δ / 4) ^ 2 ≤ η' := by
    have hden : (0 : ℝ) < (δ / 4) ^ 2 := by positivity
    have h1 : variance S P / (δ / 4) ^ 2 ≤ (4 * ε ^ 2 * B) / (δ / 4) ^ 2 :=
      div_le_div_of_nonneg_right hVar_le hden.le
    have h2 : (4 * ε ^ 2 * B) / (δ / 4) ^ 2 = 64 * ε ^ 2 * B / δ ^ 2 := by
      field_simp
      ring
    rw [h2] at h1
    exact le_trans h1 hvar_close
  calc
    P {ω : Ω | δ / 2 < |freeHalfEnergy X ε k ω - T.β|}
        = P {ω : Ω | δ / 2 < |S ω - T.β|} := rfl
    _ ≤ P {ω : Ω | δ / 4 ≤ |S ω - ∫ ω, S ω ∂P|} := measure_mono hsub
    _ ≤ ENNReal.ofReal (variance S P / (δ / 4) ^ 2) := hCheb
    _ ≤ ENNReal.ofReal η' := ENNReal.ofReal_le_ofReal hratio

private noncomputable def halfRestrictEnergy (ε : ℝ) (k : ℕ) (g : D halfT ℝ) : ℝ :=
  ∑ i : Fin k, squareCutoff ε
    (g ⟨((i : ℝ) + 1) / ((k + k : ℕ) : ℝ),
        div_nonneg (by positivity) (Nat.cast_nonneg _),
        halfTime_succ_le_halfT (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) i⟩ -
      g ⟨(i : ℝ) / ((k + k : ℕ) : ℝ),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        halfTime_le_halfT (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) i.isLt.le⟩)

private lemma measurable_halfRestrictEnergy (ε : ℝ) (k : ℕ) :
    Measurable (halfRestrictEnergy ε k) := by
  unfold halfRestrictEnergy
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  have h1 : Measurable (fun g : D halfT ℝ =>
      g ⟨((i : ℝ) + 1) / ((k + k : ℕ) : ℝ),
        div_nonneg (by positivity) (Nat.cast_nonneg _),
        halfTime_succ_le_halfT (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) i⟩) :=
    BGW.Skorokhod.measurable_eval _
  have h0 : Measurable (fun g : D halfT ℝ =>
      g ⟨(i : ℝ) / ((k + k : ℕ) : ℝ),
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        halfTime_le_halfT (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt) i.isLt.le⟩) :=
    BGW.Skorokhod.measurable_eval _
  exact (measurable_squareCutoff ε).comp (h1.sub h0)

private noncomputable def meshFirstHalf (ε : ℝ) (k : ℕ) (f : D 1 ℝ) : ℝ :=
  ∑ i : Fin k, squareCutoff ε (meshIncrement (k + k) f (Fin.castAdd k i))

private noncomputable def meshSecondHalf (ε : ℝ) (k : ℕ) (f : D 1 ℝ) : ℝ :=
  ∑ i : Fin k, squareCutoff ε (meshIncrement (k + k) f (Fin.natAdd k i))

private noncomputable def vectorFirstHalf (ε : ℝ) (k : ℕ) (y : Fin (k + k) → ℝ) : ℝ :=
  ∑ i : Fin k, squareCutoff ε (y (Fin.castAdd k i))

private lemma meshEnergy_two_mul_eq_add (ε : ℝ) (k : ℕ) (f : D 1 ℝ) :
    meshEnergy ε (2 * k) f = meshFirstHalf ε k f + meshSecondHalf ε k f := by
  calc
    meshEnergy ε (2 * k) f = meshEnergy ε (k + k) f := by rw [two_mul k]
    _ = meshFirstHalf ε k f + meshSecondHalf ε k f := by
      unfold meshEnergy meshFirstHalf meshSecondHalf
      rw [Fin.sum_univ_add]

private lemma meshFirstHalf_eq_halfRestrictEnergy (ε : ℝ) (k : ℕ) (f : D 1 ℝ)
    (haT : halfT ≤ 1) :
    meshFirstHalf ε k f = halfRestrictEnergy ε k (BGW.Skorokhod.restrict (a := halfT) haT f) := by
  unfold meshFirstHalf halfRestrictEnergy
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hcast : (((Fin.castAdd k i : Fin (k + k)) : ℕ) : ℝ) = (i : ℝ) := by simp
  have h1le : ((i : ℝ) + 1) / ((k + k : ℕ) : ℝ) ≤ halfT :=
    halfTime_succ_le_halfT hk i
  have h0le : (i : ℝ) / ((k + k : ℕ) : ℝ) ≤ halfT :=
    halfTime_le_halfT hk i.isLt.le
  have h1_0 : (0 : ℝ) ≤ ((i : ℝ) + 1) / ((k + k : ℕ) : ℝ) :=
    div_nonneg (by positivity) (Nat.cast_nonneg _)
  have h0_0 : (0 : ℝ) ≤ (i : ℝ) / ((k + k : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmem1 : ((((Fin.castAdd k i : Fin (k + k)) : ℕ) : ℝ) + 1) /
      ((k + k : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hcast]
    exact ⟨h1_0, le_trans h1le haT⟩
  have hmem0 : ((((Fin.castAdd k i : Fin (k + k)) : ℕ) : ℝ)) /
      ((k + k : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hcast]
    exact ⟨h0_0, le_trans h0le haT⟩
  have hproj1 : Set.projIcc 0 1 zero_le_one
      (((((Fin.castAdd k i : Fin (k + k)) : ℕ) : ℝ) + 1) / ((k + k : ℕ) : ℝ)) =
      (⟨((i : ℝ) + 1) / ((k + k : ℕ) : ℝ), h1_0, le_trans h1le haT⟩ :
        Set.Icc (0 : ℝ) 1) := by
    have h := Set.projIcc_of_mem (a := (0 : ℝ)) (b := (1 : ℝ)) (h := zero_le_one)
      (x := ((((Fin.castAdd k i : Fin (k + k)) : ℕ) : ℝ) + 1) / ((k + k : ℕ) : ℝ)) hmem1
    simpa [hcast] using h
  have hproj0 : Set.projIcc 0 1 zero_le_one
      ((((Fin.castAdd k i : Fin (k + k)) : ℕ) : ℝ) / ((k + k : ℕ) : ℝ)) =
      (⟨(i : ℝ) / ((k + k : ℕ) : ℝ), h0_0, le_trans h0le haT⟩ :
        Set.Icc (0 : ℝ) 1) := by
    have h := Set.projIcc_of_mem (a := (0 : ℝ)) (b := (1 : ℝ)) (h := zero_le_one)
      (x := ((((Fin.castAdd k i : Fin (k + k)) : ℕ) : ℝ)) / ((k + k : ℕ) : ℝ)) hmem0
    simpa [hcast] using h
  simp only [meshIncrement, BGW.Skorokhod.restrict]
  rw [hproj1, hproj0]
  rfl

omit [MeasurableSpace Ω] in
private lemma halfRestrictEnergy_dloc_restrict (X : Ω → DLoc) (ε : ℝ) (k : ℕ) (ω : Ω) :
    halfRestrictEnergy ε k (DLoc.restrict (1 / 2 : ℝ≥0) (X ω)) =
      freeHalfEnergy X ε k ω := by
  unfold halfRestrictEnergy freeHalfEnergy freeIncrement
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have h1le : ((i : ℝ) + 1) / ((k + k : ℕ) : ℝ) ≤ halfT :=
    halfTime_succ_le_halfT hk i
  have h0le : (i : ℝ) / ((k + k : ℕ) : ℝ) ≤ halfT :=
    halfTime_le_halfT hk i.isLt.le
  have h1_0 : (0 : ℝ) ≤ ((i : ℝ) + 1) / ((k + k : ℕ) : ℝ) :=
    div_nonneg (by positivity) (Nat.cast_nonneg _)
  have h0_0 : (0 : ℝ) ≤ (i : ℝ) / ((k + k : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1arg : NNReal.mk (((i : ℝ) + 1) / ((k + k : ℕ) : ℝ)) h1_0 =
      halfMeshTime k (i.val + 1) := by
    apply NNReal.eq
    simp only [NNReal.coe_mk, halfMeshTime_coe]
    push_cast
    ring
  have h0arg : NNReal.mk ((i : ℝ) / ((k + k : ℕ) : ℝ)) h0_0 =
      halfMeshTime k i.val := by
    apply NNReal.eq
    simp only [NNReal.coe_mk, halfMeshTime_coe]
  have h1 : DLoc.restrict (1 / 2 : ℝ≥0) (X ω)
      ⟨((i : ℝ) + 1) / ((k + k : ℕ) : ℝ), h1_0, h1le⟩ =
      DLoc.eval (halfMeshTime k (i.val + 1)) (X ω) := by
    change (X ω).1 (NNReal.mk (((i : ℝ) + 1) / ((k + k : ℕ) : ℝ)) h1_0) =
      (X ω).1 (halfMeshTime k (i.val + 1))
    rw [h1arg]
  have h0 : DLoc.restrict (1 / 2 : ℝ≥0) (X ω)
      ⟨(i : ℝ) / ((k + k : ℕ) : ℝ), h0_0, h0le⟩ =
      DLoc.eval (halfMeshTime k i.val) (X ω) := by
    change (X ω).1 (NNReal.mk ((i : ℝ) / ((k + k : ℕ) : ℝ)) h0_0) =
      (X ω).1 (halfMeshTime k i.val)
    rw [h0arg]
  rw [h1, h0]

private noncomputable def halfPerm (k : ℕ) : Equiv.Perm (Fin (k + k)) :=
  (finSumFinEquiv (m := k) (n := k)).symm.trans
    ((Equiv.sumComm (Fin k) (Fin k)).trans (finSumFinEquiv (m := k) (n := k)))

private lemma halfPerm_castAdd (k : ℕ) (i : Fin k) :
    halfPerm k (Fin.castAdd k i) = Fin.natAdd k i := by
  change finSumFinEquiv (Equiv.sumComm (Fin k) (Fin k)
    (finSumFinEquiv.symm (Fin.castAdd k i))) = Fin.natAdd k i
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

private lemma halfPerm_natAdd (k : ℕ) (i : Fin k) :
    halfPerm k (Fin.natAdd k i) = Fin.castAdd k i := by
  change finSumFinEquiv (Equiv.sumComm (Fin k) (Fin k)
    (finSumFinEquiv.symm (Fin.natAdd k i))) = Fin.castAdd k i
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

private lemma measurable_comp_perm {m : ℕ} (p : Equiv.Perm (Fin m)) :
    Measurable (fun x : Fin m → ℝ => x ∘ p) := by
  rw [measurable_pi_iff]
  intro i
  exact measurable_pi_apply (p i)

private lemma measurable_vectorFirstHalf (ε : ℝ) (k : ℕ) :
    Measurable (vectorFirstHalf ε k) := by
  unfold vectorFirstHalf
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  exact (measurable_squareCutoff ε).comp (measurable_pi_apply (Fin.castAdd k i))

private lemma measurable_meshFirstHalf (ε : ℝ) (k : ℕ) :
    Measurable (meshFirstHalf ε k) := by
  unfold meshFirstHalf
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  exact (measurable_squareCutoff ε).comp
    ((measurable_pi_apply (Fin.castAdd k i)).comp (measurable_meshIncrement (k + k)))

private lemma measurable_meshSecondHalf (ε : ℝ) (k : ℕ) :
    Measurable (meshSecondHalf ε k) := by
  unfold meshSecondHalf
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  exact (measurable_squareCutoff ε).comp
    ((measurable_pi_apply (Fin.natAdd k i)).comp (measurable_meshIncrement (k + k)))

private lemma meshSecondHalf_law {Q : Measure (D 1 ℝ)}
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (ε : ℝ) (k : ℕ) (δ : ℝ) :
    Q {f | δ / 2 < |meshSecondHalf ε k f - T.β|} =
      Q {f | δ / 2 < |meshFirstHalf ε k f - T.β|} := by
  let m := k + k
  let p := halfPerm k
  let V : Set ℝ := {x | δ / 2 < |x - T.β|}
  have hVmeas : MeasurableSet V := by
    have hcont : Continuous (fun x : ℝ => |x - T.β|) :=
      continuous_abs.comp (continuous_id.sub continuous_const)
    exact measurableSet_lt measurable_const hcont.measurable
  have hperm_meas : Measurable (fun f : D 1 ℝ => meshIncrement m f ∘ p) :=
    (measurable_comp_perm p).comp (measurable_meshIncrement m)
  have hHperm := hQ.map_meshIncrement_comp_perm hT hX hint m p
  have hvec : Measurable (vectorFirstHalf ε k) := measurable_vectorFirstHalf ε k
  have hfun : meshSecondHalf ε k =
      vectorFirstHalf ε k ∘ (fun f : D 1 ℝ => meshIncrement m f ∘ p) := by
    funext f
    unfold meshSecondHalf vectorFirstHalf
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    simp only [Function.comp_apply]
    rw [show p (Fin.castAdd k i) = Fin.natAdd k i from halfPerm_castAdd k i]
  have hfirst_fun : meshFirstHalf ε k = vectorFirstHalf ε k ∘ meshIncrement m := by
    funext f
    rfl
  have hmap_second : Q.map (meshSecondHalf ε k) = Q.map (meshFirstHalf ε k) := by
    calc
      Q.map (meshSecondHalf ε k)
          = Q.map (vectorFirstHalf ε k ∘ (fun f : D 1 ℝ => meshIncrement m f ∘ p)) := by
            rw [hfun]
      _ = (Q.map (fun f : D 1 ℝ => meshIncrement m f ∘ p)).map (vectorFirstHalf ε k) :=
            (Measure.map_map hvec hperm_meas).symm
      _ = (Q.map (meshIncrement m)).map (vectorFirstHalf ε k) := by rw [hHperm]
      _ = Q.map (vectorFirstHalf ε k ∘ meshIncrement m) :=
            Measure.map_map hvec (measurable_meshIncrement m)
      _ = Q.map (meshFirstHalf ε k) := by rw [hfirst_fun]
  have hmeasSecond : Measurable (meshSecondHalf ε k) := measurable_meshSecondHalf ε k
  have hmeasFirst : Measurable (meshFirstHalf ε k) := measurable_meshFirstHalf ε k
  calc
    Q {f | δ / 2 < |meshSecondHalf ε k f - T.β|}
        = (Q.map (meshSecondHalf ε k)) V := by
          rw [Measure.map_apply hmeasSecond hVmeas]
          rfl
    _ = (Q.map (meshFirstHalf ε k)) V := by rw [hmap_second]
    _ = Q {f | δ / 2 < |meshFirstHalf ε k f - T.β|} := by
          rw [Measure.map_apply hmeasFirst hVmeas]
          rfl

omit [IsProbabilityMeasure P] in
private lemma bridge_firstHalf_le {Q : Measure (D 1 ℝ)}
    (hX : IsLevyProcess T X P) (hQ : IsBridgeLaw X P Q)
    {M : ℝ≥0}
    (hM : ∀ a : ℝ≥0, 0 < a → a ≤ (1 / 2 : ℝ≥0) →
      bridgePrefixLaw X P a ≤ (M : ℝ≥0∞) • P.map fun ω => DLoc.restrict a (X ω))
    (ε : ℝ) (k : ℕ) (δ : ℝ) :
    Q {f | δ / 2 < |meshFirstHalf ε k f - T.β|} ≤
      (M : ℝ≥0∞) * P {ω | δ / 2 < |freeHalfEnergy X ε k ω - T.β|} := by
  have ha_pos : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have ha_lt : ((1 / 2 : ℝ≥0) : ℝ) < 1 := by norm_num
  have haT : halfT ≤ 1 := ha_lt.le
  let R : D 1 ℝ → D halfT ℝ := fun f =>
    BGW.Skorokhod.restrict (a := halfT) haT f
  have hRmeas : Measurable R := by
    have h := BGW.Skorokhod.measurable_restrict (T := (1 : ℝ)) (a := halfT) haT
    simpa [R] using h
  let S : Set (D halfT ℝ) := {g | δ / 2 < |halfRestrictEnergy ε k g - T.β|}
  have hSmeas : MeasurableSet S := by
    have hfun : Measurable (fun g : D halfT ℝ =>
        |halfRestrictEnergy ε k g - T.β|) :=
      continuous_abs.measurable.comp ((measurable_halfRestrictEnergy ε k).sub_const T.β)
    exact measurableSet_lt measurable_const hfun
  have hA_preimage : {f : D 1 ℝ | δ / 2 < |meshFirstHalf ε k f - T.β|} = R ⁻¹' S := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, R, S]
    rw [meshFirstHalf_eq_halfRestrictEnergy ε k f haT]
  have hQ_prefix : Q.map R = bridgePrefixLaw X P (1 / 2 : ℝ≥0) := by
    have h := hQ.prefix_law (1 / 2 : ℝ≥0) ha_lt ha_pos
    rw [show bridgePrefixLaw X P (1 / 2 : ℝ≥0) =
      (P.withDensity (bridgeWeight X P (1 / 2 : ℝ≥0))).map
        (fun ω => DLoc.restrict (1 / 2 : ℝ≥0) (X ω)) from rfl]
    exact h
  have hpre : (fun ω : Ω => DLoc.restrict (1 / 2 : ℝ≥0) (X ω)) ⁻¹' S =
      {ω | δ / 2 < |freeHalfEnergy X ε k ω - T.β|} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
    rw [halfRestrictEnergy_dloc_restrict X ε k ω]
  have hF_meas : Measurable (fun ω : Ω => DLoc.restrict (1 / 2 : ℝ≥0) (X ω)) :=
    (DLoc.measurable_restrict (1 / 2 : ℝ≥0)).comp hX.measurable
  have hDom := hM (1 / 2 : ℝ≥0) ha_pos le_rfl
  calc
    Q {f | δ / 2 < |meshFirstHalf ε k f - T.β|}
        = (Q.map R) S := by
          rw [hA_preimage]
          exact (Measure.map_apply hRmeas hSmeas).symm
    _ = bridgePrefixLaw X P (1 / 2 : ℝ≥0) S := by rw [hQ_prefix]
    _ ≤ ((M : ℝ≥0∞) • P.map (fun ω : Ω => DLoc.restrict (1 / 2 : ℝ≥0) (X ω))) S :=
          hDom S
    _ = (M : ℝ≥0∞) * P {ω | δ / 2 < |freeHalfEnergy X ε k ω - T.β|} := by
          rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hF_meas hSmeas, hpre]

/-- For a small cutoff and a fine mesh, the truncated energy of the bridge is close to `2 β` in
probability. -/
theorem IsBridgeLaw.meshEnergy_close {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
    {Q : Measure (D 1 ℝ)} (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ᶠ k : ℕ in atTop,
      Q {f | δ < |meshEnergy ε (2 * k) f - 2 * T.β|} ≤ ENNReal.ofReal η := by
  have hpos : 0 < transitionDensity X P 1 0 := transitionDensity_one_pos hT hX hint 0
  obtain ⟨M, hM⟩ := exists_bridgePrefixLaw_le hX hint hpos (s := (1 / 2 : ℝ≥0)) (by norm_num)
  let η' : ℝ := η / (4 * ((M : ℝ) + 1))
  have hη'def : η' = η / (4 * ((M : ℝ) + 1)) := rfl
  have hMlo : (0 : ℝ) ≤ (M : ℝ) := M.2
  have hdenpos : (0 : ℝ) < 4 * ((M : ℝ) + 1) := by linarith
  have hη'pos : 0 < η' := by
    rw [hη'def]
    exact div_pos hη hdenpos
  obtain ⟨ε₀, hε₀pos, hε₀⟩ := freeHalfEnergy_close (X := X) hT hX hδ hη'pos
  refine ⟨ε₀, hε₀pos, ?_⟩
  intro ε hε hεle
  have hfree : ∀ᶠ k : ℕ in atTop,
      P {ω : Ω | δ / 2 < |freeHalfEnergy X ε k ω - T.β|} ≤ ENNReal.ofReal η' :=
    hε₀ ε hε hεle
  filter_upwards [hfree] with k hk
  let firstSet : Set (D 1 ℝ) := {f | δ / 2 < |meshFirstHalf ε k f - T.β|}
  let secondSet : Set (D 1 ℝ) := {f | δ / 2 < |meshSecondHalf ε k f - T.β|}
  have hfirst : Q firstSet ≤
      (M : ℝ≥0∞) * P {ω : Ω | δ / 2 < |freeHalfEnergy X ε k ω - T.β|} :=
    bridge_firstHalf_le (Q := Q) (X := X) hX hQ hM ε k δ
  have hsecond_eq : Q secondSet = Q firstSet :=
    meshSecondHalf_law (Q := Q) (X := X) hT hX hint hQ ε k δ
  have hfirst' : Q firstSet ≤ (M : ℝ≥0∞) * ENNReal.ofReal η' := by
    refine hfirst.trans ?_
    gcongr
  have hsecond' : Q secondSet ≤ (M : ℝ≥0∞) * ENNReal.ofReal η' := by
    rw [hsecond_eq]
    exact hfirst'
  have hsub : {f : D 1 ℝ | δ < |meshEnergy ε (2 * k) f - 2 * T.β|} ⊆
      firstSet ∪ secondSet := by
    intro f hf
    have hf' : δ < |meshEnergy ε (2 * k) f - 2 * T.β| := hf
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    have h1 : |meshFirstHalf ε k f - T.β| ≤ δ / 2 := by
      have hnot1 : ¬ δ / 2 < |meshFirstHalf ε k f - T.β| := by
        intro h
        exact hnot.1 (by simpa [firstSet] using h)
      exact le_of_not_gt hnot1
    have h2 : |meshSecondHalf ε k f - T.β| ≤ δ / 2 := by
      have hnot2 : ¬ δ / 2 < |meshSecondHalf ε k f - T.β| := by
        intro h
        exact hnot.2 (by simpa [secondSet] using h)
      exact le_of_not_gt hnot2
    have hsum : meshEnergy ε (2 * k) f - 2 * T.β =
        (meshFirstHalf ε k f - T.β) + (meshSecondHalf ε k f - T.β) := by
      rw [meshEnergy_two_mul_eq_add]
      ring
    have htri : |meshEnergy ε (2 * k) f - 2 * T.β| ≤
        |meshFirstHalf ε k f - T.β| + |meshSecondHalf ε k f - T.β| := by
      rw [hsum]
      exact abs_add_le _ _
    linarith
  have h2Mη'le : 2 * ((M : ℝ) * η') ≤ η := by
    have hfactor : 2 * (M : ℝ) / (4 * ((M : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one hdenpos]
      nlinarith [hMlo]
    calc
      2 * ((M : ℝ) * η') = (2 * (M : ℝ) / (4 * ((M : ℝ) + 1))) * η := by
        rw [hη'def]
        field_simp [hdenpos]
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right hfactor hη.le
      _ = η := one_mul η
  have hMη'eq : (M : ℝ≥0∞) * ENNReal.ofReal η' =
      ENNReal.ofReal ((M : ℝ) * η') := by
    rw [← ENNReal.ofReal_coe_nnreal (p := M), ENNReal.ofReal_mul hMlo]
  have hbound : (M : ℝ≥0∞) * ENNReal.ofReal η' + (M : ℝ≥0∞) * ENNReal.ofReal η' ≤
      ENNReal.ofReal η := by
    calc
      (M : ℝ≥0∞) * ENNReal.ofReal η' + (M : ℝ≥0∞) * ENNReal.ofReal η'
          = 2 * ((M : ℝ≥0∞) * ENNReal.ofReal η') := (two_mul _).symm
      _ = ENNReal.ofReal (2 * ((M : ℝ) * η')) := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, hMη'eq,
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal h2Mη'le
  calc
    Q {f : D 1 ℝ | δ < |meshEnergy ε (2 * k) f - 2 * T.β|}
        ≤ Q (firstSet ∪ secondSet) := measure_mono hsub
    _ ≤ Q firstSet + Q secondSet := measure_union_le _ _
    _ ≤ (M : ℝ≥0∞) * ENNReal.ofReal η' + (M : ℝ≥0∞) * ENNReal.ofReal η' :=
          add_le_add hfirst' hsecond'
    _ ≤ ENNReal.ofReal η := hbound

end LevyMaps
