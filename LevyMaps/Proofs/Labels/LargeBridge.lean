module

public import LevyMaps.Proofs.Labels.DiscreteBridge
public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussian
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Probability.Distributions.Geometric
public import BGW.ContinuumTrees.BrownianD
public import BGW.Probability.WeakConvergence
public import BGW.Skorokhod.Restrict
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Large uniform label bridges

A uniform label bridge of length `k`, divided by `k^{1/2}`, converges as `k` tends to infinity to a
Brownian bridge of variance `2`, in the sense of finite-dimensional laws at converging times.
-/

@[expose] public section

namespace LevyMaps

open Filter Topology BGW.RandomMaps
open scoped BGW.RandomMaps.LabelBridge

private noncomputable def geomPMF : PMF ℕ :=
  (ProbabilityTheory.geometricMeasure
    (⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ : unitInterval)).toPMF

private lemma geomPMF_apply (k : ℕ) :
    geomPMF k = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
  rw [geomPMF, MeasureTheory.Measure.toPMF_apply]
  have hp : (⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ : unitInterval) ≠ 0 := by
    intro h
    have hv := congrArg Subtype.val h
    norm_num at hv
  rw [ProbabilityTheory.geometricMeasure_singleton hp]
  congr 1
  have h1 : ((1 : ℝ) - (⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ : unitInterval) : ℝ) =
      1 / 2 := by norm_num
  rw [h1, pow_succ]

private lemma geomPMF_toReal (k : ℕ) :
    (geomPMF k).toReal = (1 / 2 : ℝ) ^ (k + 1) := by
  rw [geomPMF_apply, ENNReal.toReal_ofReal (by positivity)]

private lemma geomPMF_pos (k : ℕ) : geomPMF k ≠ 0 := by
  rw [geomPMF_apply]
  exact (by positivity : (0 : ENNReal) < ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1))).ne'

private lemma geomStepWeights (k : ℕ) :
    BGW.Probability.BridgeConvergence.stepWeights geomPMF k = (1 / 2 : NNReal) ^ (k + 1) := by
  apply NNReal.coe_injective
  simp only [BGW.Probability.BridgeConvergence.stepWeights]
  rw [ENNReal.coe_toNNReal_eq_toReal, geomPMF_toReal]
  norm_cast

private lemma geomStepWeights_pos (k : ℕ) :
    0 < BGW.Probability.BridgeConvergence.stepWeights geomPMF k := by
  rw [geomStepWeights]
  exact pow_pos (by norm_num) (k + 1)

private lemma geom_stepMean :
    BGW.Probability.BridgeConvergence.stepMean geomPMF = 1 := by
  unfold BGW.Probability.BridgeConvergence.stepMean
  have hsum := HasSum.mul_left (1 / 2 : ℝ)
    (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num))
  have hf : HasSum (fun k : ℕ => (k : ℝ) * (geomPMF k).toReal)
      ((1 / 2 : ℝ) * ((1 / 2 : ℝ) / (1 - 1 / 2 : ℝ) ^ 2)) := by
    refine HasSum.congr_fun hsum ?_
    intro k
    rw [geomPMF_toReal, pow_succ]
    ring
  have hval : (1 / 2 : ℝ) * ((1 / 2 : ℝ) / (1 - 1 / 2 : ℝ) ^ 2) = 1 := by norm_num
  exact (hval ▸ hf).tsum_eq

private lemma geom_stepSecondMoment :
    BGW.Probability.BridgeConvergence.stepSecondMoment geomPMF = 3 := by
  unfold BGW.Probability.BridgeConvergence.stepSecondMoment
  have hsum := HasSum.mul_left (1 / 2 : ℝ)
    (hasSum_pow_mul_geometric_of_norm_lt_one (k := 2) (r := (1 / 2 : ℝ)) (by norm_num))
  have hval : (∑ j ∈ Finset.range (2 + 1),
      (Nat.stirlingSecond 2 j : ℝ) * (j.factorial : ℝ) * (1 / 2 : ℝ) ^ j /
        (1 - 1 / 2 : ℝ) ^ (j + 1)) = 6 := by
    norm_num [Finset.sum_range_succ, Nat.stirlingSecond]
  have hf : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * (geomPMF k).toReal)
      ((1 / 2 : ℝ) * (∑ j ∈ Finset.range (2 + 1),
        (Nat.stirlingSecond 2 j : ℝ) * (j.factorial : ℝ) * (1 / 2 : ℝ) ^ j /
          (1 - 1 / 2 : ℝ) ^ (j + 1))) := by
    refine HasSum.congr_fun hsum ?_
    intro k
    rw [geomPMF_toReal, pow_succ]
    ring
  rw [hval] at hf
  norm_num at hf
  exact hf.tsum_eq

private lemma geom_stepVariance :
    BGW.Probability.BridgeConvergence.stepVariance geomPMF = 2 := by
  unfold BGW.Probability.BridgeConvergence.stepVariance
  rw [geom_stepSecondMoment, geom_stepMean]
  norm_num

private lemma geom_hasExpMomentNeighborhood :
    ∃ η : ℝ, BGW.Probability.BridgeConvergence.HasExponentialMomentNeighborhood geomPMF η := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro θ hθ
  have hθle : θ ≤ 1 / 4 := (Set.mem_Icc.mp hθ).2
  have hexp : Real.exp θ ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hθle
  have hexp_lt : Real.exp (1 / 4) < 2 := by
    have hlog : (1 / 4 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h := Real.exp_lt_exp.mpr hlog
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
  have hratio : Real.exp θ / 2 < 1 := by linarith [Real.exp_pos θ]
  have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) * (Real.exp θ / 2) ^ k) := by
    have hnorm : ‖Real.exp θ / 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hratio
    exact (summable_geometric_of_norm_lt_one hnorm).mul_left (1 / 2)
  convert hgeom using 1
  funext k
  rw [geomPMF_toReal, mul_comm θ (k : ℝ), Real.exp_nat_mul]
  rw [show Real.exp θ / 2 = Real.exp θ * (1 / 2 : ℝ) by ring, mul_pow, pow_succ]
  ring

private noncomputable def bridgeUnit (k : ℕ) :
    BGW.Probability.WeightedBridge.Bridge k k :=
  ⟨fun i => if i.1 = 0 then k else 0, by
    by_cases hk : k = 0
    · subst k
      simp
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      let i0 : Fin k := ⟨0, hkpos⟩
      rw [Finset.sum_eq_single (s := Finset.univ) i0]
      · simp [i0]
      · intro b _ hb
        have hb0 : b.1 ≠ 0 := by
          intro h
          apply hb
          apply Fin.ext
          simpa [i0] using h
        simp [hb0]
      · intro h
        exact (h (Finset.mem_univ i0)).elim⟩

private lemma card_bridge_pos (k : ℕ) :
    0 < Fintype.card (BGW.Probability.WeightedBridge.Bridge k k) := by
  exact Fintype.card_pos_iff.mpr ⟨bridgeUnit k⟩

private lemma weight_stepWeights_geom (k : ℕ)
    (p : BGW.Probability.WeightedBridge.Bridge k k) :
    BGW.Probability.WeightedBridge.weight
        (BGW.Probability.BridgeConvergence.stepWeights geomPMF) p =
      (1 / 2 : NNReal) ^ (2 * k) := by
  unfold BGW.Probability.WeightedBridge.weight
  simp_rw [geomStepWeights]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum : (∑ i : Fin k, p.val i) = k := p.property
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hsum]
  simp
  omega

private lemma normalizer_stepWeights_geom (k : ℕ) :
    BGW.Probability.WeightedBridge.normalizer
        (BGW.Probability.BridgeConvergence.stepWeights geomPMF) k k =
      (Fintype.card (BGW.Probability.WeightedBridge.Bridge k k) : NNReal) *
        (1 / 2 : NNReal) ^ (2 * k) := by
  unfold BGW.Probability.WeightedBridge.normalizer
  simp_rw [weight_stepWeights_geom]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma normalizer_stepWeights_geom_pos (k : ℕ) :
    0 < BGW.Probability.WeightedBridge.normalizer
        (BGW.Probability.BridgeConvergence.stepWeights geomPMF) k k := by
  rw [normalizer_stepWeights_geom]
  exact mul_pos (by exact_mod_cast card_bridge_pos k) (pow_pos (by norm_num) (2 * k))

private def lbIncrement {k : ℕ} (b : LabelBridge k) (i : Fin k) : ℕ :=
  Int.toNat (b.value i.succ - b.value i.castSucc + 1)

private def lbIncrementNat {k : ℕ} (b : LabelBridge k) (j : ℕ) : ℕ :=
  if hj : j < k then lbIncrement b ⟨j, hj⟩ else 0

private theorem lbIncrement_cast {k : ℕ} (b : LabelBridge k) (i : Fin k) :
    (lbIncrement b i : ℤ) = b.value i.succ - b.value i.castSucc + 1 := by
  apply Int.toNat_of_nonneg
  have h := b.step i
  omega

private theorem lbValue_eq_prefix {k : ℕ} (b : LabelBridge k) (i : Fin (k + 1)) :
    b.value i = (∑ j ∈ Finset.range i.1, (lbIncrementNat b j : ℤ)) - i.1 := by
  induction i using Fin.induction with
  | zero => simp [b.start]
  | succ i ih =>
    have hiFin : (⟨i.1, i.isLt⟩ : Fin k) = i := rfl
    simp only [Fin.val_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
      lbIncrementNat, i.isLt, dite_eq_left, lbIncrement_cast, Fin.val_castSucc,
      hiFin] at *
    omega

private theorem lbLabelBridge_ext_values {k : ℕ} {b c : LabelBridge k}
    (h : b.value = c.value) : b = c := by
  cases b
  cases c
  cases h
  rfl

private noncomputable def lbBridgeEquiv (k : ℕ) :
    LabelBridge k ≃ BGW.Probability.WeightedBridge.Bridge k k where
  toFun b := ⟨lbIncrement b, by
    have h := lbValue_eq_prefix b (Fin.last k)
    simp only [Fin.val_last, b.finish] at h
    have hsum : ∑ i ∈ Finset.range k, (lbIncrementNat b i : ℤ) = k := by omega
    have hcast : ((∑ i : Fin k, lbIncrement b i : ℕ) : ℤ) =
        ∑ i ∈ Finset.range k, (lbIncrementNat b i : ℤ) := by
      rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (lbIncrementNat b i : ℤ)) k]
      apply Finset.sum_congr rfl
      intro i _
      simp only [lbIncrementNat, i.isLt, dite_eq_left]
    have hnat : ((∑ i : Fin k, lbIncrement b i : ℕ) : ℤ) = (k : ℤ) := by
      exact hcast.trans hsum
    exact Nat.cast_injective hnat⟩
  invFun p :=
    { value := fun i =>
        (∑ j ∈ Finset.range i.1, (if hj : j < k then (p.val ⟨j, hj⟩ : ℤ) else 0)) - i.1
      start := by simp
      finish := by
        simp only [Fin.val_last, sub_eq_zero]
        have hsum : (∑ j ∈ Finset.range k,
            (if hj : j < k then (p.val ⟨j, hj⟩ : ℤ) else 0)) =
            (∑ j : Fin k, (p.val j : ℤ)) := by
          rw [← Fin.sum_univ_eq_sum_range
            (fun j => if hj : j < k then (p.val ⟨j, hj⟩ : ℤ) else 0) k]
          simp
        rw [hsum]
        exact_mod_cast p.property
      step := fun i => by
        simp only [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ]
        have hi : i.1 < k := i.isLt
        simp only [hi, dite_eq_left]
        omega }
  left_inv b := by
    apply lbLabelBridge_ext_values
    funext i
    simp only [lbValue_eq_prefix b i]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_lt_succ i.isLt)
    simp [lbIncrementNat, hjk]
  right_inv p := by
    apply Subtype.ext
    funext i
    change Int.toNat
      (((∑ j ∈ Finset.range i.succ.1,
          (if hj : j < k then (p.val ⟨j, hj⟩ : ℤ) else 0)) - i.succ.1) -
        ((∑ j ∈ Finset.range i.castSucc.1,
          (if hj : j < k then (p.val ⟨j, hj⟩ : ℤ) else 0)) - i.castSucc.1) + 1) =
      p.val i
    have hsucc : i.succ.1 = i.1 + 1 := rfl
    have hcast : i.castSucc.1 = i.1 := rfl
    rw [hsucc, hcast, Finset.sum_range_succ]
    have hi : i.1 < k := i.isLt
    simp only [hi, dite_eq_left]
    have hval : (((∑ j ∈ Finset.range i.1,
        (if hj : j < k then (p.val ⟨j, hj⟩ : ℤ) else 0)) + (p.val ⟨i.1, i.isLt⟩ : ℤ) -
        ((i.1 + 1 : ℕ) : ℤ)) -
        ((∑ j ∈ Finset.range i.1,
          (if hj : j < k then (p.val ⟨j, hj⟩ : ℤ) else 0)) - (i.1 : ℤ)) + 1) =
        (p.val i : ℤ) := by
      push_cast
      ring
    rw [hval]
    exact Int.toNat_natCast _

private lemma prefixSum_lbBridgeEquiv {k : ℕ} (b : LabelBridge k) (m : ℕ) (hm : m ≤ k) :
    (∑ i : Fin m,
      (((lbBridgeEquiv k b).val ⟨i.1, lt_of_lt_of_le i.2 hm⟩ : ℕ) : ℝ)) - (m : ℝ)
      = (b.value ⟨m, Nat.lt_succ_of_le hm⟩ : ℝ) := by
  have hsum : (∑ i : Fin m,
      (((lbBridgeEquiv k b).val ⟨i.1, lt_of_lt_of_le i.2 hm⟩ : ℕ) : ℝ))
      = ∑ j ∈ Finset.range m, (lbIncrementNat b j : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (lbIncrementNat b j : ℝ)) m]
    apply Finset.sum_congr rfl
    intro i _
    have hik : i.1 < k := lt_of_lt_of_le i.2 hm
    change ((lbIncrement b ⟨i.1, lt_of_lt_of_le i.2 hm⟩ : ℕ) : ℝ) =
      (lbIncrementNat b i.1 : ℝ)
    simp only [lbIncrementNat, hik, dite_eq_left]
  have hb := lbValue_eq_prefix b ⟨m, Nat.lt_succ_of_le hm⟩
  have hbR : (b.value ⟨m, Nat.lt_succ_of_le hm⟩ : ℝ) =
      (∑ j ∈ Finset.range m, (lbIncrementNat b j : ℝ)) - (m : ℝ) := by
    exact_mod_cast hb
  rw [hsum, ← hbR]

private lemma nat_floor_mul_le {k : ℕ} (t : Set.Icc (0 : ℝ) 1) :
    ⌊(k : ℝ) * (t : ℝ)⌋₊ ≤ k := by
  have hle : (k : ℝ) * (t : ℝ) ≤ (k : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg k)
  calc
    ⌊(k : ℝ) * (t : ℝ)⌋₊ ≤ ⌊(k : ℝ)⌋₊ := Nat.floor_mono hle
    _ = k := Nat.floor_natCast k

private lemma bulkNorm_sqrt_two_eq (k : ℕ) :
    BGW.Probability.BridgeConvergence.bulkNorm (√2) k = √2 * √(k : ℝ) := by
  rw [BGW.Probability.BridgeConvergence.bulkNorm]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [h2, mul_comm (k : ℝ) 2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

private lemma movingWalkPath_extendIncrements_apply {k : ℕ}
    (p : BGW.Probability.WeightedBridge.Bridge k k)
    (t : Set.Icc (0 : ℝ) 1) (B : ℝ) :
    BGW.Probability.BridgeConvergence.movingWalkPath k B k
        (BGW.Probability.BridgeConvergence.extendIncrements p.val) t =
      ((∑ i : Fin ⌊(k : ℝ) * (t : ℝ)⌋₊,
          (p.val ⟨i.1, lt_of_lt_of_le i.2 (nat_floor_mul_le (k := k) t)⟩ : ℝ))
        - (k : ℝ) * (t : ℝ)) / B := by
  set m : ℕ := ⌊(k : ℝ) * (t : ℝ)⌋₊ with hm_def
  have hm : m ≤ k := by
    rw [hm_def]
    exact nat_floor_mul_le (k := k) t
  have hformula : BGW.Probability.BridgeConvergence.movingWalkPath k B k
      (BGW.Probability.BridgeConvergence.extendIncrements p.val) t =
      BGW.Probability.RealWalk.partialSum
        (fun i => (BGW.Probability.BridgeConvergence.extendIncrements p.val i : ℝ)) m / B -
        (k : ℝ) / B * (t : ℝ) := rfl
  rw [hformula, BGW.Probability.RealWalk.partialSum]
  have hsum : (∑ i ∈ Finset.range m,
        (BGW.Probability.BridgeConvergence.extendIncrements p.val i : ℝ))
      = ∑ i : Fin m, (p.val ⟨i.1, lt_of_lt_of_le i.2 hm⟩ : ℝ) := by
    let f : ℕ → ℝ := fun i => if hi : i < k then (p.val ⟨i, hi⟩ : ℝ) else 0
    have hleft : (∑ i ∈ Finset.range m,
          (BGW.Probability.BridgeConvergence.extendIncrements p.val i : ℝ))
        = ∑ i ∈ Finset.range m, f i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i < k
      · simp [f, BGW.Probability.BridgeConvergence.extendIncrements, hi]
      · simp [f, BGW.Probability.BridgeConvergence.extendIncrements, hi]
    rw [hleft, ← Fin.sum_univ_eq_sum_range f m]
    apply Finset.sum_congr rfl
    intro i _
    have hik : i.1 < k := lt_of_lt_of_le i.2 hm
    simp [f, hik]
  rw [hsum]
  rw [show (∑ i : Fin m, (p.val ⟨i.1, lt_of_lt_of_le i.2 hm⟩ : ℝ)) / B -
      (k : ℝ) / B * (t : ℝ) =
      ((∑ i : Fin m, (p.val ⟨i.1, lt_of_lt_of_le i.2 hm⟩ : ℝ)) - (k : ℝ) * (t : ℝ)) / B
    by ring]

private lemma law_geom_apply_toReal {m : ℕ}
    (hpos : 0 < BGW.Probability.WeightedBridge.normalizer
      (BGW.Probability.BridgeConvergence.stepWeights geomPMF) m m)
    (p : BGW.Probability.WeightedBridge.Bridge m m) :
    (BGW.Probability.WeightedBridge.law
      (BGW.Probability.BridgeConvergence.stepWeights geomPMF) m m hpos p).toReal =
      1 / (Fintype.card (BGW.Probability.WeightedBridge.Bridge m m) : ℝ) := by
  rw [BGW.Probability.WeightedBridge.law_apply]
  have hcard : (Fintype.card (BGW.Probability.WeightedBridge.Bridge m m) : ℝ) ≠ 0 := by
    exact_mod_cast (card_bridge_pos m).ne'
  have hc0 : (1 / 2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have hnn : ((BGW.Probability.WeightedBridge.weight
        (BGW.Probability.BridgeConvergence.stepWeights geomPMF) p /
      BGW.Probability.WeightedBridge.normalizer
        (BGW.Probability.BridgeConvergence.stepWeights geomPMF) m m : NNReal) : ℝ)
      = 1 / (Fintype.card (BGW.Probability.WeightedBridge.Bridge m m) : ℝ) := by
    rw [NNReal.coe_div]
    have hw : ((BGW.Probability.WeightedBridge.weight
          (BGW.Probability.BridgeConvergence.stepWeights geomPMF) p : NNReal) : ℝ) =
        (1 / 2 : ℝ) ^ (2 * m) := by
      rw [weight_stepWeights_geom]
      simp
    have hn : ((BGW.Probability.WeightedBridge.normalizer
          (BGW.Probability.BridgeConvergence.stepWeights geomPMF) m m : NNReal) : ℝ) =
        (Fintype.card (BGW.Probability.WeightedBridge.Bridge m m) : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
      rw [normalizer_stepWeights_geom]
      simp [NNReal.coe_mul, NNReal.coe_pow]
    rw [hw, hn]
    field_simp [hcard, hc0]
  simpa [ENNReal.toReal] using hnn

private lemma integral_movingBridgeLaw_geom (m : ℕ)
    (hpos : 0 < BGW.Probability.WeightedBridge.normalizer
      (BGW.Probability.BridgeConvergence.stepWeights geomPMF) m m)
    (Φ : BGW.Skorokhod.D 1 ℝ → ℂ) (hΦ : Measurable Φ) :
    ∫ x : BGW.Skorokhod.D 1 ℝ, Φ x
      ∂(BGW.Probability.BridgeConvergence.movingBridgeLaw geomPMF (fun n => n)
        (BGW.Probability.BridgeConvergence.bulkNorm (√2)) m hpos : MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ))
    = ((1 / (Fintype.card (BGW.Probability.WeightedBridge.Bridge m m) : ℝ) : ℝ) : ℂ) *
      ∑ p : BGW.Probability.WeightedBridge.Bridge m m,
        Φ (BGW.Probability.BridgeConvergence.movingWalkPath m
          (BGW.Probability.BridgeConvergence.bulkNorm (√2) m) m
          (BGW.Probability.BridgeConvergence.extendIncrements p.val)) := by
  let _ : MeasurableSpace (BGW.Probability.WeightedBridge.Bridge m m) := ⊤
  let φ : BGW.Probability.WeightedBridge.Bridge m m → BGW.Skorokhod.D 1 ℝ := fun p =>
    BGW.Probability.BridgeConvergence.movingWalkPath m
      (BGW.Probability.BridgeConvergence.bulkNorm (√2) m) m
      (BGW.Probability.BridgeConvergence.extendIncrements p.val)
  have hdef : (BGW.Probability.BridgeConvergence.movingBridgeLaw geomPMF (fun n => n)
        (BGW.Probability.BridgeConvergence.bulkNorm (√2)) m hpos : MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ))
      = (BGW.Probability.WeightedBridge.law
        (BGW.Probability.BridgeConvergence.stepWeights geomPMF) m m hpos).toMeasure.map φ := rfl
  rw [hdef]
  rw [MeasureTheory.integral_map (measurable_of_finite φ).aemeasurable hΦ.aestronglyMeasurable]
  rw [PMF.integral_eq_sum]
  simp_rw [law_geom_apply_toReal hpos]
  simp only [Complex.real_smul, ← Finset.mul_sum]
  rfl

private noncomputable def gridPoint {J : Type*} [Fintype J] (m : ℕ)
    (t : J → Set.Icc (0 : ℝ) 1) (j : J) : Fin (m + 1) :=
  ⟨⌊(m : ℝ) * (t j : ℝ)⌋₊, Nat.lt_succ_of_le (nat_floor_mul_le (k := m) (t j))⟩

private noncomputable def gridDrift {J : Type*} [Fintype J] (m : ℕ)
    (t : J → Set.Icc (0 : ℝ) 1) (u : J → ℝ) : ℝ :=
  ∑ j, u j * (((gridPoint m t j : ℕ) : ℝ) - (m : ℝ) * (t j : ℝ)) / √(m : ℝ)

private noncomputable def gridAvg {J : Type*} [Fintype J] (m : ℕ)
    (t : J → Set.Icc (0 : ℝ) 1) (u : J → ℝ) : ℂ :=
  (∑ b : LabelBridge m,
    Complex.exp (((∑ j, u j * (b.value (gridPoint m t j) : ℝ) / √(m : ℝ) : ℝ) : ℂ) *
      Complex.I)) / (Fintype.card (LabelBridge m) : ℂ)

private lemma sqrt_two_mul_div_bulkNorm {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    √2 * (x / BGW.Probability.BridgeConvergence.bulkNorm (√2) m) = x / √(m : ℝ) := by
  have hsqrt2 : (√2 : ℝ) ≠ 0 := by positivity
  have hsqrtm : √(m : ℝ) ≠ 0 := by
    exact (Real.sqrt_pos_of_pos (by exact_mod_cast hm)).ne'
  rw [bulkNorm_sqrt_two_eq]
  field_simp [hsqrt2, hsqrtm]

private lemma movingBridgeLaw_integral_eq_gridAvg {J : Type*} [Fintype J] {m : ℕ}
    (hm : 1 ≤ m) (t : J → Set.Icc (0 : ℝ) 1) (u : J → ℝ) :
    (∫ x : BGW.Skorokhod.D 1 ℝ,
      Complex.exp (((∑ j, (u j * √2) * x (t j) : ℝ) : ℂ) * Complex.I)
      ∂(BGW.Probability.BridgeConvergence.movingBridgeLaw geomPMF (fun n => n)
        (BGW.Probability.BridgeConvergence.bulkNorm (√2)) m
        (normalizer_stepWeights_geom_pos m) : MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ)))
    = Complex.exp (((gridDrift m t u : ℝ) : ℂ) * Complex.I) * gridAvg m t u := by
  let Φ : BGW.Skorokhod.D 1 ℝ → ℂ := fun x =>
    Complex.exp (((∑ j, (u j * √2) * x (t j) : ℝ) : ℂ) * Complex.I)
  have hΦ : Measurable Φ := by
    apply Complex.continuous_exp.measurable.comp
    apply Measurable.mul_const
    apply Complex.continuous_ofReal.measurable.comp
    exact Finset.measurable_sum Finset.univ (fun j _ =>
      measurable_const.mul (BGW.Skorokhod.measurable_eval (E := ℝ) (t j)))
  let B : ℝ := BGW.Probability.BridgeConvergence.bulkNorm (√2) m
  have hsqrtm : √(m : ℝ) ≠ 0 := by
    exact (Real.sqrt_pos_of_pos (by exact_mod_cast hm)).ne'
  have hpval : ∀ p : BGW.Probability.WeightedBridge.Bridge m m,
      Φ (BGW.Probability.BridgeConvergence.movingWalkPath m B m
        (BGW.Probability.BridgeConvergence.extendIncrements p.val)) =
      Complex.exp (((∑ j, u j *
        ((∑ i : Fin (gridPoint m t j).1,
          (p.val ⟨i.1, lt_of_lt_of_le i.2 (nat_floor_mul_le (k := m) (t j))⟩ : ℝ)) -
          (m : ℝ) * (t j : ℝ)) / √(m : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro p
    have hsum : (∑ j, (u j * √2) *
        (BGW.Probability.BridgeConvergence.movingWalkPath m B m
          (BGW.Probability.BridgeConvergence.extendIncrements p.val) (t j))) =
        ∑ j, u j * (((∑ i : Fin (gridPoint m t j).1,
          (p.val ⟨i.1, lt_of_lt_of_le i.2 (nat_floor_mul_le (k := m) (t j))⟩ : ℝ)) -
          (m : ℝ) * (t j : ℝ)) / √(m : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [movingWalkPath_extendIncrements_apply p (t j) B]
      have h := sqrt_two_mul_div_bulkNorm hm
        ((∑ i : Fin (gridPoint m t j).1,
          (p.val ⟨i.1, lt_of_lt_of_le i.2 (nat_floor_mul_le (k := m) (t j))⟩ : ℝ)) -
          (m : ℝ) * (t j : ℝ))
      calc
        (u j * √2) * (((∑ i : Fin (gridPoint m t j).1,
            (p.val ⟨i.1, lt_of_lt_of_le i.2 (nat_floor_mul_le (k := m) (t j))⟩ : ℝ)) -
            (m : ℝ) * (t j : ℝ)) / B)
            = u j * (√2 * (((∑ i : Fin (gridPoint m t j).1,
                (p.val ⟨i.1, lt_of_lt_of_le i.2 (nat_floor_mul_le (k := m) (t j))⟩ : ℝ)) -
                (m : ℝ) * (t j : ℝ)) / B)) := by ring
        _ = u j * (((∑ i : Fin (gridPoint m t j).1,
                (p.val ⟨i.1, lt_of_lt_of_le i.2 (nat_floor_mul_le (k := m) (t j))⟩ : ℝ)) -
                (m : ℝ) * (t j : ℝ)) / √(m : ℝ)) := by rw [h]
    change Complex.exp (((∑ j, (u j * √2) *
      (BGW.Probability.BridgeConvergence.movingWalkPath m B m
        (BGW.Probability.BridgeConvergence.extendIncrements p.val) (t j)) : ℝ) : ℂ) *
      Complex.I) = _
    rw [hsum]
    congr 1
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_div_assoc']
  have hG_eq : ∀ b : LabelBridge m,
      Φ (BGW.Probability.BridgeConvergence.movingWalkPath m B m
        (BGW.Probability.BridgeConvergence.extendIncrements (lbBridgeEquiv m b).val)) =
        Complex.exp (((gridDrift m t u : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((∑ j, u j * (b.value (gridPoint m t j) : ℝ) / √(m : ℝ) : ℝ) : ℂ) *
            Complex.I) := by
    intro b
    rw [hpval (lbBridgeEquiv m b)]
    have hreal : (∑ j, u j *
        ((∑ i : Fin (gridPoint m t j).1,
          (((lbBridgeEquiv m b).val ⟨i.1,
            lt_of_lt_of_le i.2 (nat_floor_mul_le (k := m) (t j))⟩ : ℕ) : ℝ)) -
          (m : ℝ) * (t j : ℝ)) / √(m : ℝ))
        = gridDrift m t u +
          ∑ j, u j * (b.value (gridPoint m t j) : ℝ) / √(m : ℝ) := by
      unfold gridDrift
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have h := prefixSum_lbBridgeEquiv b (gridPoint m t j).1
        (nat_floor_mul_le (k := m) (t j))
      have h'' : (∑ i : Fin (gridPoint m t j).1,
          (((lbBridgeEquiv m b).val ⟨i.1,
            lt_of_lt_of_le i.2 (nat_floor_mul_le (k := m) (t j))⟩ : ℕ) : ℝ)) -
          (m : ℝ) * (t j : ℝ) =
          (b.value (gridPoint m t j) : ℝ) +
            (((gridPoint m t j : ℕ) : ℝ) - (m : ℝ) * (t j : ℝ)) := by
        linarith
      rw [h'']
      ring
    rw [hreal, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hsum_eq :
      (∑ p : BGW.Probability.WeightedBridge.Bridge m m,
        Φ (BGW.Probability.BridgeConvergence.movingWalkPath m B m
          (BGW.Probability.BridgeConvergence.extendIncrements p.val))) =
      Complex.exp (((gridDrift m t u : ℝ) : ℂ) * Complex.I) *
        ∑ b : LabelBridge m,
          Complex.exp (((∑ j, u j * (b.value (gridPoint m t j) : ℝ) / √(m : ℝ) : ℝ) : ℂ) *
            Complex.I) := by
    rw [← Equiv.sum_comp (lbBridgeEquiv m)
      (fun p : BGW.Probability.WeightedBridge.Bridge m m =>
        Φ (BGW.Probability.BridgeConvergence.movingWalkPath m B m
          (BGW.Probability.BridgeConvergence.extendIncrements p.val)))]
    simp_rw [hG_eq]
    rw [← Finset.mul_sum]
  change (∫ x : BGW.Skorokhod.D 1 ℝ, Φ x
      ∂(BGW.Probability.BridgeConvergence.movingBridgeLaw geomPMF (fun n => n)
        (BGW.Probability.BridgeConvergence.bulkNorm (√2)) m
        (normalizer_stepWeights_geom_pos m) : MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ))) =
    Complex.exp (((gridDrift m t u : ℝ) : ℂ) * Complex.I) * gridAvg m t u
  rw [integral_movingBridgeLaw_geom m (normalizer_stepWeights_geom_pos m) Φ hΦ, hsum_eq]
  have hcard : Fintype.card (BGW.Probability.WeightedBridge.Bridge m m) =
      Fintype.card (LabelBridge m) := (Fintype.card_congr (lbBridgeEquiv m)).symm
  rw [hcard]
  unfold gridAvg
  have hscalar : (((1 / (Fintype.card (LabelBridge m) : ℝ) : ℝ) : ℂ)) =
      (Fintype.card (LabelBridge m) : ℂ)⁻¹ := by
    rw [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hscalar, div_eq_mul_inv]
  ring


private lemma charFun_one_map_real {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.ProbabilityMeasure Ω) (G : Ω → ℝ) (hG : Measurable G) :
    MeasureTheory.charFun ((P.map G : MeasureTheory.ProbabilityMeasure ℝ) :
        MeasureTheory.Measure ℝ) 1 =
      ∫ x : Ω, Complex.exp (((G x : ℝ) : ℂ) * Complex.I)
        ∂(P : MeasureTheory.Measure Ω) := by
  rw [MeasureTheory.ProbabilityMeasure.toMeasure_map, MeasureTheory.charFun_apply_real]
  rw [MeasureTheory.integral_map hG.aemeasurable]
  · simp
  · have hcont : Continuous (fun x : ℝ => Complex.exp (1 * x * Complex.I)) := by fun_prop
    exact hcont.measurable.aestronglyMeasurable

private lemma bridgeD_combo_integral {J : Type*} [Fintype J]
    (t : J → Set.Icc (0 : ℝ) 1) (u : J → ℝ) :
    ∫ f : BGW.Skorokhod.D 1 ℝ,
        Complex.exp (((∑ j, (u j * √2) * f (t j) : ℝ) : ℂ) * Complex.I)
        ∂(BGW.ContinuumTrees.BrownianD.bridgeD 1 :
          MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ))
      = Complex.exp
          ((-∑ j, ∑ j', u j * u j' *
            (min (t j : ℝ) (t j') - (t j : ℝ) * (t j' : ℝ)) : ℝ) : ℂ) := by
  let P : MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ) :=
    (BGW.ContinuumTrees.BrownianD.bridgeD 1 :
      MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ))
  let Y : BGW.Skorokhod.D 1 ℝ → ℝ := fun f => ∑ j, (u j * √2) * f (t j)
  have hYmeas : Measurable Y := by
    apply Finset.measurable_sum
    intro j _
    exact measurable_const.mul (BGW.Skorokhod.measurable_eval (E := ℝ) (t j))
  have hproc : ProbabilityTheory.IsGaussianProcess
      (fun (τ : Set.Icc (0 : ℝ) 1) (f : BGW.Skorokhod.D 1 ℝ) => f τ) P :=
    BGW.ContinuumTrees.BrownianD.isGaussianProcess_eval_bridgeD 1
  let I : Finset (Set.Icc (0 : ℝ) 1) := Finset.univ.image t
  have hI : ProbabilityTheory.HasGaussianLaw
      (fun f : BGW.Skorokhod.D 1 ℝ => I.restrict (fun τ => f τ)) P :=
    hproc.hasGaussianLaw I
  let M : ((τ : I) → ℝ) →L[ℝ] ℝ :=
    ∑ j : J, (u j * √2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ)
      ⟨t j, by simp [I]⟩
  have hM : ∀ f : BGW.Skorokhod.D 1 ℝ, M (I.restrict (fun τ => f τ)) = Y f := by
    intro f
    simp [M, Y, Finset.restrict]
  have hY : ProbabilityTheory.HasGaussianLaw Y P := by
    have hmap := hI.map M
    have heq : (M ∘ fun f : BGW.Skorokhod.D 1 ℝ => I.restrict (fun τ => f τ)) = Y := by
      funext f
      exact hM f
    rwa [heq] at hmap
  have hmean : ∫ f : BGW.Skorokhod.D 1 ℝ, Y f ∂P = 0 := by
    change ∫ f : BGW.Skorokhod.D 1 ℝ,
      ∑ j ∈ Finset.univ, (u j * √2) * f (t j) ∂
        (BGW.ContinuumTrees.BrownianD.bridgeD 1 :
          MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ)) = 0
    rw [MeasureTheory.integral_finsetSum]
    · simp only [MeasureTheory.integral_const_mul,
        BGW.ContinuumTrees.BrownianD.integral_eval_bridgeD 1, mul_zero, Finset.sum_const_zero]
    · intro j _
      exact (hproc.hasGaussianLaw_eval (t j)).integrable.const_mul (u j * √2)
  have hvar : ProbabilityTheory.variance Y P =
      ∑ j, ∑ j', (u j * √2) * (u j' * √2) *
        (min (t j : ℝ) (t j') - (t j : ℝ) * (t j' : ℝ)) := by
    change ProbabilityTheory.variance (fun f : BGW.Skorokhod.D 1 ℝ => ∑ j, (u j * √2) * f (t j)) P = _
    rw [ProbabilityTheory.variance_fun_sum]
    · apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro j' _
      rw [ProbabilityTheory.covariance_const_mul_left,
        ProbabilityTheory.covariance_const_mul_right,
        BGW.ContinuumTrees.BrownianD.covariance_eval_bridgeD 1 (t j) (t j')]
      norm_num
      ring
    · intro j
      exact ((hproc.hasGaussianLaw_eval (t j)).memLp_two).const_mul (u j * √2)
  have hvar2 : ProbabilityTheory.variance Y P = 2 * (∑ j, ∑ j', u j * u j' *
      (min (t j : ℝ) (t j') - (t j : ℝ) * (t j' : ℝ))) := by
    rw [hvar, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j' _
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      (u j * √2) * (u j' * √2) *
          (min (t j : ℝ) (t j') - (t j : ℝ) * (t j' : ℝ))
          = (u j * u j' * (min (t j : ℝ) (t j') - (t j : ℝ) * (t j' : ℝ))) *
            (√2 : ℝ) ^ 2 := by ring
      _ = 2 * (u j * u j' * (min (t j : ℝ) (t j') - (t j : ℝ) * (t j' : ℝ))) := by
        rw [h2]; ring
  have hchar := hY.charFun_map_eq (1 : ℝ)
  simp only [Real.inner_apply, one_mul] at hchar
  rw [hmean, hvar2] at hchar
  have hexp : (Complex.ofReal (0 : ℝ) * Complex.I -
      Complex.ofReal (2 * (∑ j, ∑ j', u j * u j' *
        (min (t j : ℝ) (t j') - (t j : ℝ) * (t j' : ℝ)) : ℝ)) / 2) =
      Complex.ofReal (-∑ j, ∑ j', u j * u j' *
        (min (t j : ℝ) (t j') - (t j : ℝ) * (t j' : ℝ)) : ℝ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]
    norm_num
  rw [hexp] at hchar
  have hint : ∫ f : BGW.Skorokhod.D 1 ℝ,
      Complex.exp (((Y f : ℝ) : ℂ) * Complex.I) ∂P
      = MeasureTheory.charFun (P.map Y) 1 :=
    (charFun_one_map_real (BGW.ContinuumTrees.BrownianD.bridgeD 1) Y hYmeas).symm
  rw [← hint] at hchar
  simpa [P, Y] using hchar

private lemma tendsto_grid_integral {J : Type*} [Fintype J]
    (t : J → Set.Icc (0 : ℝ) 1) (u : J → ℝ) :
    Tendsto (fun m : ℕ =>
      ∫ x : BGW.Skorokhod.D 1 ℝ,
        Complex.exp (((∑ j, (u j * √2) * x (t j) : ℝ) : ℂ) * Complex.I)
        ∂(BGW.Probability.BridgeConvergence.movingBridgeLaw geomPMF (fun n => n)
          (BGW.Probability.BridgeConvergence.bulkNorm (√2)) m
          (normalizer_stepWeights_geom_pos m) :
            MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ))) atTop
      (𝓝 (Complex.exp
        ((-∑ j, ∑ j', u j * u j' *
          (min (t j : ℝ) (t j') - (t j : ℝ) * (t j' : ℝ)) : ℝ) : ℂ))) := by
  have hμ0 : geomPMF 0 ≠ 0 := geomPMF_pos 0
  have hμ1 : geomPMF 1 ≠ 0 := geomPMF_pos 1
  have hμexp : ∃ η : ℝ,
      BGW.Probability.BridgeConvergence.HasExponentialMomentNeighborhood geomPMF η :=
    geom_hasExpMomentNeighborhood
  have hθ : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hθsum : ∀ n : ℕ, Summable (fun k : ℕ =>
      Real.exp ((fun _ : ℕ => (0 : ℝ)) n * (k : ℝ)) * (geomPMF k).toReal) := by
    intro n
    simpa using ENNReal.summable_toReal (f := geomPMF) geomPMF.tsum_coe_ne_top
  have hσ : (0 : ℝ) < √2 := by positivity
  have hvar : BGW.Probability.BridgeConvergence.stepVariance geomPMF = (√2) ^ 2 := by
    rw [geom_stepVariance, Real.sq_sqrt (by norm_num)]
  have hmean_step : BGW.Probability.BridgeConvergence.stepMean geomPMF = 1 := geom_stepMean
  have hend : Tendsto (fun n : ℕ =>
      (((n : ℝ) - (n : ℝ) * BGW.Probability.BridgeConvergence.stepMean
        (BGW.Probability.BridgeConvergence.movingStepLaw geomPMF (fun _ => 0) hθsum n)) /
        Real.sqrt (n : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    have hzero : BGW.Probability.BridgeConvergence.movingStepLaw geomPMF (fun _ => 0) hθsum =
        fun _ => geomPMF := by
      funext n
      exact BGW.Probability.BridgeConvergence.tiltedStepLaw_zero geomPMF (hθsum n)
    simp_rw [hzero, hmean_step]
    simp
  have hpos : ∀ n, 0 < BGW.Probability.WeightedBridge.normalizer
      (BGW.Probability.BridgeConvergence.stepWeights geomPMF) n n :=
    fun n => normalizer_stepWeights_geom_pos n
  have hbulk := BGW.Probability.BridgeConvergence.bulkMovingBridge_tendsto
    geomPMF (fun _ : ℕ => 0) (fun n => n) hμ0 hμ1 hμexp hθ hθsum hσ hvar hend hpos
  let G : BGW.Skorokhod.D 1 ℝ → ℝ := fun x => ∑ j, (u j * √2) * x (t j)
  have hGmeas : Measurable G := by
    apply Finset.measurable_sum
    intro j _
    exact measurable_const.mul (BGW.Skorokhod.measurable_eval (E := ℝ) (t j))
  have hGcont : ∀ᵐ x ∂(BGW.ContinuumTrees.BrownianD.bridgeD 1 :
        MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ)), ContinuousAt G x := by
    filter_upwards [BGW.ContinuumTrees.BrownianD.ae_mem_range_ofContinuous_bridgeD 1] with x hx
    rcases hx with ⟨g, rfl⟩
    change Tendsto (fun y : BGW.Skorokhod.D 1 ℝ => ∑ j, (u j * √2) * y (t j))
      (𝓝 (BGW.Skorokhod.ofContinuous g))
      (𝓝 (∑ j, (u j * √2) * (BGW.Skorokhod.ofContinuous g) (t j)))
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    exact tendsto_const_nhds.mul
      (BGW.Skorokhod.continuousAt_eval (f := BGW.Skorokhod.ofContinuous g)
        (show ContinuousAt (BGW.Skorokhod.ofContinuous g) (t j) by
          simpa [BGW.Skorokhod.ofContinuous] using g.continuous.continuousAt)).tendsto
  have hconv : Tendsto (fun m : ℕ =>
      (BGW.Probability.BridgeConvergence.movingBridgeLaw geomPMF (fun n => n)
        (BGW.Probability.BridgeConvergence.bulkNorm (√2)) m
        (normalizer_stepWeights_geom_pos m)).map G) atTop
      (𝓝 ((BGW.ContinuumTrees.BrownianD.bridgeD 1).map G)) := by
    apply BGW.Probability.tendsto_map_of_ae_continuousAt hbulk
    · intro m
      exact hGmeas.aemeasurable
    · exact hGcont
  have hchar := (MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hconv) 1
  have hm : ∀ m : ℕ, MeasureTheory.charFun
      (((BGW.Probability.BridgeConvergence.movingBridgeLaw geomPMF (fun n => n)
        (BGW.Probability.BridgeConvergence.bulkNorm (√2)) m
        (normalizer_stepWeights_geom_pos m)).map G :
          MeasureTheory.ProbabilityMeasure ℝ) : MeasureTheory.Measure ℝ) 1 =
      ∫ x : BGW.Skorokhod.D 1 ℝ,
        Complex.exp (((G x : ℝ) : ℂ) * Complex.I)
        ∂(BGW.Probability.BridgeConvergence.movingBridgeLaw geomPMF (fun n => n)
          (BGW.Probability.BridgeConvergence.bulkNorm (√2)) m
          (normalizer_stepWeights_geom_pos m) :
            MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ)) := by
    intro m
    exact charFun_one_map_real (BGW.Probability.BridgeConvergence.movingBridgeLaw geomPMF
      (fun n => n) (BGW.Probability.BridgeConvergence.bulkNorm (√2)) m
      (normalizer_stepWeights_geom_pos m)) G hGmeas
  have hlim : MeasureTheory.charFun
      (((BGW.ContinuumTrees.BrownianD.bridgeD 1).map G :
        MeasureTheory.ProbabilityMeasure ℝ) : MeasureTheory.Measure ℝ) 1 =
      ∫ x : BGW.Skorokhod.D 1 ℝ,
        Complex.exp (((G x : ℝ) : ℂ) * Complex.I)
        ∂(BGW.ContinuumTrees.BrownianD.bridgeD 1 :
          MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ)) :=
    charFun_one_map_real (BGW.ContinuumTrees.BrownianD.bridgeD 1) G hGmeas
  simp_rw [hm] at hchar
  rw [hlim] at hchar
  have hGlim : (∫ x : BGW.Skorokhod.D 1 ℝ,
        Complex.exp (((G x : ℝ) : ℂ) * Complex.I)
        ∂(BGW.ContinuumTrees.BrownianD.bridgeD 1 :
          MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ))) =
      Complex.exp
        ((-∑ j, ∑ j', u j * u j' *
          (min (t j : ℝ) (t j') - (t j : ℝ) * (t j' : ℝ)) : ℝ) : ℂ) := by
    simpa [G] using bridgeD_combo_integral t u
  rw [hGlim] at hchar
  simpa [G] using hchar


private lemma mean_abs_le_sqrt_mean_sq {α : Type*} [Fintype α] (f : α → ℝ)
    (hcard : 0 < (Fintype.card α : ℝ)) :
    (1 / (Fintype.card α : ℝ)) * ∑ a, |f a| ≤
      Real.sqrt ((1 / (Fintype.card α : ℝ)) * ∑ a, f a ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun _ => (1 : ℝ)) (fun a => |f a|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hcs' : (∑ a, |f a|) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ a, f a ^ 2 := by
    simpa [sq_abs] using hcs
  have hsq : ((1 / (Fintype.card α : ℝ)) * ∑ a, |f a|) ^ 2 ≤
      (1 / (Fintype.card α : ℝ)) * ∑ a, f a ^ 2 := by
    have hc2 : 0 ≤ 1 / (Fintype.card α : ℝ) ^ 2 := by positivity
    calc
      ((1 / (Fintype.card α : ℝ)) * ∑ a, |f a|) ^ 2
          = (1 / (Fintype.card α : ℝ) ^ 2) * (∑ a, |f a|) ^ 2 := by ring
      _ ≤ (1 / (Fintype.card α : ℝ) ^ 2) *
            ((Fintype.card α : ℝ) * ∑ a, f a ^ 2) := by
          exact mul_le_mul_of_nonneg_left hcs' hc2
      _ = (1 / (Fintype.card α : ℝ)) * ∑ a, f a ^ 2 := by
          field_simp [hcard.ne']
  exact Real.le_sqrt_of_sq_le hsq

private lemma mean_sq_labelBridge_increment_le_of_le {m : ℕ} (hm : 1 ≤ m)
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    (1 / (Fintype.card (LabelBridge m) : ℝ)) *
      ∑ b : LabelBridge m, (((b.value j : ℝ) - b.value i) ^ 2 / (m : ℝ))
    ≤ 2 * ((j : ℝ) - (i : ℝ)) / (m : ℝ) := by
  have hcard0 : 0 < (Fintype.card (LabelBridge m) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨LabelBridge.zero m⟩
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsum : (∑ b : LabelBridge m, (((b.value j : ℝ) - b.value i) ^ 2 / (m : ℝ))) =
      (∑ b : LabelBridge m, ((b.value j : ℝ) - b.value i) ^ 2) / (m : ℝ) := by
    rw [Finset.sum_div]
  rw [hsum, sum_labelBridge_increment_sq hij]
  let h : ℝ := (j : ℝ) - (i : ℝ)
  have hh0 : 0 ≤ h := by
    dsimp [h]
    exact sub_nonneg.mpr (by exact_mod_cast hij)
  have hle : h ≤ (m : ℝ) := by
    dsimp [h]
    have hj : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  have hcalc : (1 / (Fintype.card (LabelBridge m) : ℝ)) *
        ((Fintype.card (LabelBridge m) : ℝ) *
          (2 * ((j : ℝ) - (i : ℝ)) * ((m : ℝ) - ((j : ℝ) - (i : ℝ))) /
            ((m : ℝ) + 1)) / (m : ℝ))
      = 2 * h * ((m : ℝ) - h) / (((m : ℝ) + 1) * (m : ℝ)) := by
    dsimp [h]
    field_simp [hcard0.ne', hmpos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
  rw [hcalc]
  have hden : 0 < (((m : ℝ) + 1) * (m : ℝ)) := by positivity
  have hnum_le : 2 * h * ((m : ℝ) - h) ≤ 2 * h * ((m : ℝ) + 1) := by
    have h2h : 0 ≤ 2 * h := by linarith
    apply mul_le_mul_of_nonneg_left _ h2h
    linarith
  have h1 : 2 * h * ((m : ℝ) - h) / (((m : ℝ) + 1) * (m : ℝ)) ≤
      2 * h * ((m : ℝ) + 1) / (((m : ℝ) + 1) * (m : ℝ)) :=
    div_le_div_of_nonneg_right hnum_le hden.le
  have h2 : 2 * h * ((m : ℝ) + 1) / (((m : ℝ) + 1) * (m : ℝ)) = 2 * h / (m : ℝ) := by
    field_simp [hmpos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
  rw [h2] at h1
  exact h1

private lemma mean_sq_labelBridge_increment_le {m : ℕ} (hm : 1 ≤ m)
    (i j : Fin (m + 1)) :
    (1 / (Fintype.card (LabelBridge m) : ℝ)) *
      ∑ b : LabelBridge m, (((b.value i : ℝ) - b.value j) ^ 2 / (m : ℝ))
    ≤ 2 * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| / (m : ℝ) := by
  rcases le_total i j with hij | hji
  · have hsym : (∑ b : LabelBridge m, (((b.value i : ℝ) - b.value j) ^ 2 / (m : ℝ))) =
        ∑ b : LabelBridge m, (((b.value j : ℝ) - b.value i) ^ 2 / (m : ℝ)) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [hsym]
    have hbound := mean_sq_labelBridge_increment_le_of_le hm hij
    have habs : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| = ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij))]
      ring
    simpa [habs] using hbound
  · have hbound := mean_sq_labelBridge_increment_le_of_le hm hji
    have habs : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| = ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hji))]
    simpa [habs] using hbound

private lemma norm_exp_mul_I_sub_exp_I_mul_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hfactor : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) *
        (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfactor, norm_mul,
    show (y : ℂ) * Complex.I = Complex.I * (y : ℂ) by ring,
    Complex.norm_exp_I_mul_ofReal, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)
  rw [show (((x - y : ℝ) : ℂ) * Complex.I) = Complex.I * ((x - y : ℝ) : ℂ) by ring]
  simpa [Real.norm_eq_abs] using h

private lemma norm_gridAvg_le_one {J : Type*} [Fintype J] (m : ℕ)
    (t : J → Set.Icc (0 : ℝ) 1) (u : J → ℝ) :
    ‖gridAvg m t u‖ ≤ 1 := by
  have hcard0 : 0 < (Fintype.card (LabelBridge m) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨LabelBridge.zero m⟩
  unfold gridAvg
  rw [norm_div]
  have hnormcard : ‖(Fintype.card (LabelBridge m) : ℂ)‖ =
      (Fintype.card (LabelBridge m) : ℝ) := by simp
  rw [hnormcard, div_le_one hcard0]
  calc
    ‖∑ b : LabelBridge m,
        Complex.exp (((∑ j, u j * (b.value (gridPoint m t j) : ℝ) / √(m : ℝ) : ℝ) : ℂ) *
          Complex.I)‖
        ≤ ∑ b : LabelBridge m,
            ‖Complex.exp (((∑ j, u j * (b.value (gridPoint m t j) : ℝ) / √(m : ℝ) : ℝ) : ℂ) *
              Complex.I)‖ := norm_sum_le _ _
    _ = ∑ b : LabelBridge m, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [show ((∑ j, u j * (b.value (gridPoint m t j) : ℝ) / √(m : ℝ) : ℝ) : ℂ) *
              Complex.I =
            Complex.I * ((∑ j, u j * (b.value (gridPoint m t j) : ℝ) / √(m : ℝ) : ℝ) : ℂ) by ring,
          Complex.norm_exp_I_mul_ofReal]
    _ = (Fintype.card (LabelBridge m) : ℝ) := by simp

private lemma abs_gridDrift_le {J : Type*} [Fintype J] {m : ℕ} (hm : 1 ≤ m)
    (t : J → Set.Icc (0 : ℝ) 1) (u : J → ℝ) :
    |gridDrift m t u| ≤ (∑ j, |u j|) / √(m : ℝ) := by
  unfold gridDrift
  have hsqrtpos : 0 < √(m : ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hm)
  calc
    |∑ j, u j * (((gridPoint m t j : ℕ) : ℝ) - (m : ℝ) * (t j : ℝ)) / √(m : ℝ)|
        ≤ ∑ j, |u j * (((gridPoint m t j : ℕ) : ℝ) - (m : ℝ) * (t j : ℝ)) / √(m : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |u j| / √(m : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_div, abs_mul, abs_of_pos hsqrtpos]
        have hfloor : |((gridPoint m t j : ℕ) : ℝ) - (m : ℝ) * (t j : ℝ)| ≤ 1 := by
          have hpt : ((gridPoint m t j : ℕ) : ℝ) = ⌊(m : ℝ) * (t j : ℝ)⌋₊ := rfl
          rw [hpt]
          exact Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg m) (t j).2.1)
        have h1 : |u j| * |((gridPoint m t j : ℕ) : ℝ) - (m : ℝ) * (t j : ℝ)| ≤ |u j| * 1 :=
          mul_le_mul_of_nonneg_left hfloor (abs_nonneg _)
        calc
          |u j| * |((gridPoint m t j : ℕ) : ℝ) - (m : ℝ) * (t j : ℝ)| / √(m : ℝ)
              ≤ |u j| * 1 / √(m : ℝ) := div_le_div_of_nonneg_right h1 hsqrtpos.le
          _ = |u j| / √(m : ℝ) := by ring
    _ = (∑ j, |u j|) / √(m : ℝ) := by rw [Finset.sum_div]

private lemma tendsto_gridDrift_zero {J : Type*} [Fintype J]
    (t : J → Set.Icc (0 : ℝ) 1) (u : J → ℝ)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => gridDrift (k n) t u) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n in atTop,
      |gridDrift (k n) t u| ≤ (∑ j, |u j|) / √(k n : ℝ) := by
    filter_upwards [hk.eventually_ge_atTop 1] with n hn
    exact abs_gridDrift_le hn t u
  have hlim : Tendsto (fun n : ℕ => (∑ j, |u j|) / √(k n : ℝ)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ => √(k n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)
    exact hsqrt.const_div_atTop (∑ j, |u j|)
  have hnorm : Tendsto (fun n => |gridDrift (k n) t u|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) hbound hlim
  have hnorm' : Tendsto (fun n => ‖gridDrift (k n) t u‖) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using hnorm
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private lemma norm_movingAvg_sub_gridAvg_le {J : Type*} [Fintype J] {m : ℕ} (hm : 1 ≤ m)
    (t : J → Set.Icc (0 : ℝ) 1) (u : J → ℝ) (i : J → Fin (m + 1)) :
    ‖(∑ b : LabelBridge m,
        Complex.exp (((∑ j, u j * (b.value (i j) : ℝ) / √(m : ℝ) : ℝ) : ℂ) * Complex.I)) /
          (Fintype.card (LabelBridge m) : ℂ)
      - gridAvg m t u‖
    ≤ Real.sqrt ((∑ j, u j ^ 2) *
      ∑ j, (2 * |((i j : ℕ) : ℝ) - ((gridPoint m t j : ℕ) : ℝ)| / (m : ℝ))) := by
  have hcard0 : 0 < (Fintype.card (LabelBridge m) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨LabelBridge.zero m⟩
  let A : LabelBridge m → ℝ := fun b =>
    ∑ j, u j * (b.value (i j) : ℝ) / √(m : ℝ)
  let G : LabelBridge m → ℝ := fun b =>
    ∑ j, u j * (b.value (gridPoint m t j) : ℝ) / √(m : ℝ)
  let Δ : J → LabelBridge m → ℝ := fun j b =>
    ((b.value (i j) : ℝ) - (b.value (gridPoint m t j) : ℝ)) / √(m : ℝ)
  have hdiff : (∑ b : LabelBridge m,
        Complex.exp (((A b : ℝ) : ℂ) * Complex.I)) /
          (Fintype.card (LabelBridge m) : ℂ) - gridAvg m t u =
      (∑ b : LabelBridge m,
        (Complex.exp (((A b : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((G b : ℝ) : ℂ) * Complex.I))) /
        (Fintype.card (LabelBridge m) : ℂ) := by
    change (∑ b : LabelBridge m, Complex.exp (((A b : ℝ) : ℂ) * Complex.I)) /
        (Fintype.card (LabelBridge m) : ℂ) -
        (∑ b : LabelBridge m, Complex.exp (((G b : ℝ) : ℂ) * Complex.I)) /
          (Fintype.card (LabelBridge m) : ℂ) = _
    rw [← sub_div, ← Finset.sum_sub_distrib]
  have hstep1 : ‖(∑ b : LabelBridge m,
        (Complex.exp (((A b : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((G b : ℝ) : ℂ) * Complex.I)))‖ ≤
      ∑ b : LabelBridge m, |A b - G b| := by
    calc
      ‖∑ b : LabelBridge m, (Complex.exp (((A b : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((G b : ℝ) : ℂ) * Complex.I))‖
          ≤ ∑ b : LabelBridge m, ‖Complex.exp (((A b : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((G b : ℝ) : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ b : LabelBridge m, |A b - G b| := by
          apply Finset.sum_le_sum
          intro b _
          exact norm_exp_mul_I_sub_exp_I_mul_le (A b) (G b)
  have h1 : ‖(∑ b : LabelBridge m,
        Complex.exp (((∑ j, u j * (b.value (i j) : ℝ) / √(m : ℝ) : ℝ) : ℂ) * Complex.I)) /
          (Fintype.card (LabelBridge m) : ℂ) - gridAvg m t u‖ ≤
      (1 / (Fintype.card (LabelBridge m) : ℝ)) * ∑ b : LabelBridge m, |A b - G b| := by
    change ‖(∑ b : LabelBridge m,
        Complex.exp (((A b : ℝ) : ℂ) * Complex.I)) /
          (Fintype.card (LabelBridge m) : ℂ) - gridAvg m t u‖ ≤ _
    rw [hdiff, norm_div]
    have hcardnorm : ‖(Fintype.card (LabelBridge m) : ℂ)‖ =
        (Fintype.card (LabelBridge m) : ℝ) := by simp
    rw [hcardnorm]
    calc
      ‖∑ b : LabelBridge m, (Complex.exp (((A b : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((G b : ℝ) : ℂ) * Complex.I))‖ /
          (Fintype.card (LabelBridge m) : ℝ)
          ≤ (∑ b : LabelBridge m, |A b - G b|) /
              (Fintype.card (LabelBridge m) : ℝ) :=
            div_le_div_of_nonneg_right hstep1 hcard0.le
      _ = (1 / (Fintype.card (LabelBridge m) : ℝ)) * ∑ b : LabelBridge m, |A b - G b| := by
            ring
  have h2 : (1 / (Fintype.card (LabelBridge m) : ℝ)) * ∑ b : LabelBridge m, |A b - G b| ≤
      Real.sqrt ((1 / (Fintype.card (LabelBridge m) : ℝ)) *
        ∑ b : LabelBridge m, (A b - G b) ^ 2) :=
    mean_abs_le_sqrt_mean_sq (fun b => A b - G b) hcard0
  have h3 : (1 / (Fintype.card (LabelBridge m) : ℝ)) *
        ∑ b : LabelBridge m, (A b - G b) ^ 2 ≤
      (∑ j, u j ^ 2) *
        ∑ j, (2 * |((i j : ℕ) : ℝ) - ((gridPoint m t j : ℕ) : ℝ)| / (m : ℝ)) := by
    have hsub : ∀ b, A b - G b = ∑ j, u j * Δ j b := by
      intro b
      simp only [A, G, Δ]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    calc
      (1 / (Fintype.card (LabelBridge m) : ℝ)) *
          ∑ b : LabelBridge m, (A b - G b) ^ 2
          = (1 / (Fintype.card (LabelBridge m) : ℝ)) *
              ∑ b : LabelBridge m, (∑ j, u j * Δ j b) ^ 2 := by
              simp_rw [hsub]
      _ ≤ (1 / (Fintype.card (LabelBridge m) : ℝ)) *
              ∑ b : LabelBridge m,
                ((∑ j, u j ^ 2) * ∑ j, (Δ j b) ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Finset.sum_le_sum
              intro b _
              exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun j => Δ j b)
      _ = (1 / (Fintype.card (LabelBridge m) : ℝ)) *
              ∑ b : LabelBridge m, ∑ j,
                ((∑ j, u j ^ 2) * (Δ j b) ^ 2) := by
              congr 1
              apply Finset.sum_congr rfl
              intro b _
              rw [Finset.mul_sum]
      _ = (1 / (Fintype.card (LabelBridge m) : ℝ)) *
              ∑ j, ∑ b : LabelBridge m,
                ((∑ j, u j ^ 2) * (Δ j b) ^ 2) := by
              rw [Finset.sum_comm]
      _ = (1 / (Fintype.card (LabelBridge m) : ℝ)) *
              ∑ j, (∑ j, u j ^ 2) * ∑ b : LabelBridge m, (Δ j b) ^ 2 := by
              congr 1
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.mul_sum]
      _ = (1 / (Fintype.card (LabelBridge m) : ℝ)) *
              ((∑ j, u j ^ 2) * ∑ j, ∑ b : LabelBridge m, (Δ j b) ^ 2) := by
              congr 1
              rw [← Finset.mul_sum]
      _ = (∑ j, u j ^ 2) *
              ((1 / (Fintype.card (LabelBridge m) : ℝ)) *
                ∑ j, ∑ b : LabelBridge m, (Δ j b) ^ 2) := by ring
      _ = (∑ j, u j ^ 2) *
              ∑ j, ((1 / (Fintype.card (LabelBridge m) : ℝ)) *
                ∑ b : LabelBridge m, (Δ j b) ^ 2) := by
              congr 1
              rw [← Finset.mul_sum]
      _ ≤ (∑ j, u j ^ 2) *
              ∑ j, (2 * |((i j : ℕ) : ℝ) - ((gridPoint m t j : ℕ) : ℝ)| / (m : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun j _ => sq_nonneg (u j))
              apply Finset.sum_le_sum
              intro j _
              have hdel : ∀ b : LabelBridge m, (Δ j b) ^ 2 =
                  (((b.value (i j) : ℝ) - b.value (gridPoint m t j)) ^ 2) / (m : ℝ) := by
                intro b
                simp only [Δ, div_pow]
                rw [Real.sq_sqrt (Nat.cast_nonneg m)]
              simp_rw [hdel]
              exact mean_sq_labelBridge_increment_le hm (i j) (gridPoint m t j)
  calc
    ‖(∑ b : LabelBridge m,
        Complex.exp (((∑ j, u j * (b.value (i j) : ℝ) / √(m : ℝ) : ℝ) : ℂ) * Complex.I)) /
          (Fintype.card (LabelBridge m) : ℂ) - gridAvg m t u‖
        ≤ (1 / (Fintype.card (LabelBridge m) : ℝ)) * ∑ b : LabelBridge m, |A b - G b| := h1
    _ ≤ Real.sqrt ((1 / (Fintype.card (LabelBridge m) : ℝ)) *
          ∑ b : LabelBridge m, (A b - G b) ^ 2) := h2
    _ ≤ Real.sqrt ((∑ j, u j ^ 2) *
          ∑ j, (2 * |((i j : ℕ) : ℝ) - ((gridPoint m t j : ℕ) : ℝ)| / (m : ℝ))) :=
        Real.sqrt_le_sqrt h3

private lemma tendsto_time_diff_div_zero {J : Type*} [Fintype J]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (t : J → Set.Icc (0 : ℝ) 1) {i : ∀ n, J → Fin (k n + 1)}
    (hs : ∀ j, Tendsto (fun n => ((i n j : ℕ) : ℝ) / k n) atTop (𝓝 (t j : ℝ)))
    (j : J) :
    Tendsto (fun n => |((i n j : ℕ) : ℝ) - ((gridPoint (k n) t j : ℕ) : ℝ)| / (k n : ℝ))
      atTop (𝓝 0) := by
  have hle : ∀ n, |((i n j : ℕ) : ℝ) - ((gridPoint (k n) t j : ℕ) : ℝ)| / (k n : ℝ) ≤
      |((i n j : ℕ) : ℝ) / (k n : ℝ) - (t j : ℝ)| + 1 / (k n : ℝ) := by
    intro n
    by_cases hk0 : k n = 0
    · simp [hk0]
    · have hkpos : 0 < (k n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hg : |((gridPoint (k n) t j : ℕ) : ℝ) - (k n : ℝ) * (t j : ℝ)| ≤ 1 := by
        have hpt : ((gridPoint (k n) t j : ℕ) : ℝ) = ⌊(k n : ℝ) * (t j : ℝ)⌋₊ := rfl
        rw [hpt]
        exact Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg _) (t j).2.1)
      have h1 : |((i n j : ℕ) : ℝ) - ((gridPoint (k n) t j : ℕ) : ℝ)| ≤
          |((i n j : ℕ) : ℝ) - (k n : ℝ) * (t j : ℝ)| + 1 := by
        have htri := dist_triangle (((i n j : ℕ) : ℝ)) ((k n : ℝ) * (t j : ℝ))
          (((gridPoint (k n) t j : ℕ) : ℝ))
        rw [Real.dist_eq, Real.dist_eq, Real.dist_eq] at htri
        have hg' : |(k n : ℝ) * (t j : ℝ) - ((gridPoint (k n) t j : ℕ) : ℝ)| ≤ 1 := by
          simpa [abs_sub_comm] using hg
        linarith
      have h2 : |((i n j : ℕ) : ℝ) - (k n : ℝ) * (t j : ℝ)| / (k n : ℝ) =
          |((i n j : ℕ) : ℝ) / (k n : ℝ) - (t j : ℝ)| := by
        have hkne : (k n : ℝ) ≠ 0 := hkpos.ne'
        rw [show ((i n j : ℕ) : ℝ) / (k n : ℝ) - (t j : ℝ) =
            (((i n j : ℕ) : ℝ) - (k n : ℝ) * (t j : ℝ)) / (k n : ℝ) by
          field_simp [hkne]]
        rw [abs_div, abs_of_pos hkpos]
      calc
        |((i n j : ℕ) : ℝ) - ((gridPoint (k n) t j : ℕ) : ℝ)| / (k n : ℝ)
            ≤ (|((i n j : ℕ) : ℝ) - (k n : ℝ) * (t j : ℝ)| + 1) / (k n : ℝ) :=
              div_le_div_of_nonneg_right h1 hkpos.le
        _ = |((i n j : ℕ) : ℝ) - (k n : ℝ) * (t j : ℝ)| / (k n : ℝ) + 1 / (k n : ℝ) := by
              rw [add_div]
        _ = |((i n j : ℕ) : ℝ) / (k n : ℝ) - (t j : ℝ)| + 1 / (k n : ℝ) := by rw [h2]
  have hlim1 : Tendsto (fun n => |((i n j : ℕ) : ℝ) / (k n : ℝ) - (t j : ℝ)|)
      atTop (𝓝 0) := by
    have h := ((hs j).sub_const (t j : ℝ)).abs
    simpa [abs_zero] using h
  have hlim2 : Tendsto (fun n => (1 : ℝ) / (k n : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk
  have hlimsum : Tendsto (fun n =>
      |((i n j : ℕ) : ℝ) / (k n : ℝ) - (t j : ℝ)| + 1 / (k n : ℝ)) atTop (𝓝 0) := by
    simpa using hlim1.add hlim2
  exact squeeze_zero'
    (Eventually.of_forall fun n => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (Eventually.of_forall hle) hlimsum

private lemma tendsto_labelBridge_bound_zero {J : Type*} [Fintype J]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (t : J → Set.Icc (0 : ℝ) 1) (u : J → ℝ) {i : ∀ n, J → Fin (k n + 1)}
    (hs : ∀ j, Tendsto (fun n => ((i n j : ℕ) : ℝ) / k n) atTop (𝓝 (t j : ℝ))) :
    Tendsto (fun n => Real.sqrt ((∑ j, u j ^ 2) *
      ∑ j, (2 * |((i n j : ℕ) : ℝ) - ((gridPoint (k n) t j : ℕ) : ℝ)| / (k n : ℝ))))
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun n => ∑ j,
      (2 * |((i n j : ℕ) : ℝ) - ((gridPoint (k n) t j : ℕ) : ℝ)| / (k n : ℝ)))
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun j _ =>
      (tendsto_time_diff_div_zero hk t hs j).const_mul 2)
    simpa [mul_div_assoc'] using h
  have hprod : Tendsto (fun n => (∑ j, u j ^ 2) *
      ∑ j, (2 * |((i n j : ℕ) : ℝ) - ((gridPoint (k n) t j : ℕ) : ℝ)| / (k n : ℝ)))
      atTop (𝓝 0) := by
    simpa using hsum.const_mul (∑ j, u j ^ 2)
  have hsqrt : Tendsto (fun n => Real.sqrt ((∑ j, u j ^ 2) *
      ∑ j, (2 * |((i n j : ℕ) : ℝ) - ((gridPoint (k n) t j : ℕ) : ℝ)| / (k n : ℝ))))
      atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hprod
  simpa using hsqrt

/-- The characteristic functions of a uniform label bridge at finitely many times, rescaled, converge to
those of a Brownian bridge of variance `2`. -/
theorem tendsto_charFun_labelBridge {J : Type*} [Fintype J] {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {i : ∀ n, J → Fin (k n + 1)} {s : J → ℝ}
    (hs : ∀ j, Tendsto (fun n => ((i n j : ℕ) : ℝ) / k n) atTop (𝓝 (s j))) (u : J → ℝ) :
    Tendsto (fun n => (∑ b : LabelBridge (k n),
        Complex.exp (((∑ j, u j * b.value (i n j) / √(k n) : ℝ) : ℂ) * Complex.I)) /
          Fintype.card (LabelBridge (k n))) atTop
      (𝓝 (Complex.exp ((-∑ j, ∑ j', u j * u j' * (min (s j) (s j') - s j * s j') : ℝ) : ℂ))) := by
  have hs_mem : ∀ j, s j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    refine isClosed_Icc.mem_of_tendsto (hs j) (Eventually.of_forall ?_)
    intro n
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · rcases Nat.eq_zero_or_pos (k n) with hk0 | hkpos
      · simp [hk0]
      · rw [div_le_one (by exact_mod_cast hkpos)]
        exact_mod_cast Nat.le_of_lt_succ (i n j).isLt
  let t : J → Set.Icc (0 : ℝ) 1 := fun j => ⟨s j, hs_mem j⟩
  let L : ℂ := Complex.exp
    ((-∑ j, ∑ j', u j * u j' * (min (s j) (s j') - s j * s j') : ℝ) : ℂ)
  let I : ℕ → ℂ := fun m =>
    ∫ x : BGW.Skorokhod.D 1 ℝ,
      Complex.exp (((∑ j, (u j * √2) * x (t j) : ℝ) : ℂ) * Complex.I)
      ∂(BGW.Probability.BridgeConvergence.movingBridgeLaw geomPMF (fun n => n)
        (BGW.Probability.BridgeConvergence.bulkNorm (√2)) m
        (normalizer_stepWeights_geom_pos m) :
          MeasureTheory.Measure (BGW.Skorokhod.D 1 ℝ))
  have hI_tend : Tendsto (fun n => I (k n)) atTop (𝓝 L) := by
    have h := (tendsto_grid_integral t u).comp hk
    simp only [Function.comp_def] at h
    simpa [I, t, L] using h
  have hI_grid : Tendsto (fun n => I (k n) - gridAvg (k n) t u) atTop (𝓝 0) := by
    have hbound : ∀ᶠ n in atTop,
        ‖I (k n) - gridAvg (k n) t u‖ ≤ |gridDrift (k n) t u| := by
      filter_upwards [hk.eventually_ge_atTop 1] with n hn
      dsimp only [I]
      rw [movingBridgeLaw_integral_eq_gridAvg hn t u]
      rw [show Complex.exp (((gridDrift (k n) t u : ℝ) : ℂ) * Complex.I) *
            gridAvg (k n) t u - gridAvg (k n) t u =
          (Complex.exp (((gridDrift (k n) t u : ℝ) : ℂ) * Complex.I) - 1) *
            gridAvg (k n) t u by ring]
      rw [norm_mul]
      have hexp : ‖Complex.exp (((gridDrift (k n) t u : ℝ) : ℂ) * Complex.I) - 1‖ ≤
          |gridDrift (k n) t u| := by
        simpa using norm_exp_mul_I_sub_exp_I_mul_le (gridDrift (k n) t u) 0
      calc
        ‖Complex.exp (((gridDrift (k n) t u : ℝ) : ℂ) * Complex.I) - 1‖ *
            ‖gridAvg (k n) t u‖
            ≤ |gridDrift (k n) t u| * 1 :=
              mul_le_mul hexp (norm_gridAvg_le_one (k n) t u) (norm_nonneg _) (abs_nonneg _)
        _ = |gridDrift (k n) t u| := mul_one _
    have hdrift : Tendsto (fun n => |gridDrift (k n) t u|) atTop (𝓝 0) := by
      simpa [abs_zero] using (tendsto_gridDrift_zero t u hk).abs
    have hnorm : Tendsto (fun n => ‖I (k n) - gridAvg (k n) t u‖) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hbound hdrift
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  let movingAvg : ℕ → ℂ := fun n =>
    (∑ b : LabelBridge (k n),
      Complex.exp (((∑ j, u j * (b.value (i n j) : ℝ) / √(k n : ℝ) : ℝ) : ℂ) * Complex.I)) /
      (Fintype.card (LabelBridge (k n)) : ℂ)
  have hgrid_moving : Tendsto (fun n => gridAvg (k n) t u - movingAvg n) atTop (𝓝 0) := by
    have hbound : ∀ᶠ n in atTop,
        ‖gridAvg (k n) t u - movingAvg n‖ ≤
          Real.sqrt ((∑ j, u j ^ 2) *
            ∑ j, (2 * |((i n j : ℕ) : ℝ) -
              ((gridPoint (k n) t j : ℕ) : ℝ)| / (k n : ℝ))) := by
      filter_upwards [hk.eventually_ge_atTop 1] with n hn
      rw [norm_sub_rev]
      exact norm_movingAvg_sub_gridAvg_le hn t u (i n)
    have hbound_lim := tendsto_labelBridge_bound_zero hk t u hs
    have hnorm : Tendsto (fun n => ‖gridAvg (k n) t u - movingAvg n‖) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hbound hbound_lim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hDsum : Tendsto (fun n =>
      (I (k n) - gridAvg (k n) t u) + (gridAvg (k n) t u - movingAvg n)) atTop (𝓝 0) := by
    simpa using hI_grid.add hgrid_moving
  have hfinal : Tendsto (fun n => I (k n) -
      ((I (k n) - gridAvg (k n) t u) + (gridAvg (k n) t u - movingAvg n))) atTop (𝓝 L) := by
    simpa using hI_tend.sub hDsum
  have hmove_eq : (fun n => I (k n) -
      ((I (k n) - gridAvg (k n) t u) + (gridAvg (k n) t u - movingAvg n))) = movingAvg := by
    funext n
    ring
  rw [hmove_eq] at hfinal
  simpa [movingAvg, L] using hfinal

end LevyMaps
