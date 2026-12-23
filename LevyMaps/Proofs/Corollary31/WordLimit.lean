module

public import LevyMaps.Proofs.Corollary31.WordDefinitions
public import LevyMaps.Proofs.Corollary31.Factorization
public import LevyMaps.Proofs.Corollary31.RetainedLaw
public import LevyMaps.Proofs.Corollary31.Parameters
public import LevyMaps.Proofs.Corollary31.BridgeLimit
public import LevyMaps.Proofs.Corollary31.RetainedCount
public import LevyMaps.Proofs.Corollary31.Insertion
public import BGW.Skorokhod.Separable
public import BGW.Skorokhod.CompleteMetricCompleteness
public import BGW.Skorokhod.Continuous
public import BGW.Skorokhod.Measurable
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The biconditioned bridge
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

namespace Cor31

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open BGW.Probability.BridgeConvergence (prefixLaw endValue)

open BGW.Probability.RealWalk

private instance cor31TimeChangeOneNonempty : Nonempty (TimeChange 1) :=
  ⟨OrderIso.refl _⟩

private lemma j1Dist_nonneg' (f g : D 1 ℝ) : 0 ≤ j1Dist f g := by
  rw [← dist_eq_j1Dist]
  exact dist_nonneg

private lemma cor31Scale_pos' {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c) {n : ℕ}
    (hn : 1 ≤ n) : 0 < cor31Scale α c n := by
  unfold cor31Scale
  apply Real.rpow_pos_of_pos
  have hΓ : 0 < Real.Gamma (-α) :=
    BGW.Analysis.StableKernel.Gamma_neg_pos hα.1 hα.2
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

private lemma isProbabilityMeasure_negativePositionsLaw {N l : ℕ} (hl : l ≤ N) :
    IsProbabilityMeasure (negativePositionsLaw N l) := by
  unfold negativePositionsLaw
  apply ProbabilityTheory.isProbabilityMeasure_uniformOn'
  · exact Set.toFinite _
  · have hcard : l ≤ (Finset.univ : Finset (Fin N)).card := by simpa using hl
    obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N))) hcard
    exact ⟨t, by simpa using ht⟩
  · exact MeasurableSet.of_discrete

private lemma tendsto_addLinear {ι : Type*} {l : Filter ι} {u : ι → D 1 ℝ} {f : D 1 ℝ}
    (c : ℝ) (hu : Tendsto u l (𝓝 f)) :
    Tendsto (fun i => addLinear c (u i)) l (𝓝 (addLinear c f)) := by
  obtain ⟨τ, hdisp, hpath⟩ := tendsto_iff_exists_timeChange.mp hu
  apply tendsto_iff_exists_timeChange.mpr
  refine ⟨τ, hdisp, ?_⟩
  have hbound (i : ι) :
      (⨆ t : Set.Icc (0 : ℝ) 1, dist (addLinear c (u i) (τ i t)) (addLinear c f t)) ≤
        (⨆ t : Set.Icc (0 : ℝ) 1, dist (u i (τ i t)) (f t)) +
          |c| * (⨆ t : Set.Icc (0 : ℝ) 1, |((τ i t : ℝ)) - t|) := by
    refine ciSup_le fun t => ?_
    have h1 : dist (addLinear c (u i) (τ i t)) (addLinear c f t) =
        |(u i (τ i t) + c * (τ i t : ℝ)) - (f t + c * (t : ℝ))| := by
      rw [Real.dist_eq]
      rfl
    rw [h1]
    have h2 : |(u i (τ i t) + c * (τ i t : ℝ)) - (f t + c * (t : ℝ))| ≤
        |u i (τ i t) - f t| + |c| * |(τ i t : ℝ) - (t : ℝ)| := by
      calc
        |(u i (τ i t) + c * (τ i t : ℝ)) - (f t + c * (t : ℝ))|
            = |(u i (τ i t) - f t) + c * ((τ i t : ℝ) - (t : ℝ))| := by ring_nf
        _ ≤ |u i (τ i t) - f t| + |c * ((τ i t : ℝ) - (t : ℝ))| := abs_add_le _ _
        _ = |u i (τ i t) - f t| + |c| * |(τ i t : ℝ) - (t : ℝ)| := by
          rw [abs_mul]
    have h3 : |u i (τ i t) - f t| = dist (u i (τ i t)) (f t) := by
      rw [Real.dist_eq]
    have h4 : |u i (τ i t) - f t| ≤ ⨆ s : Set.Icc (0 : ℝ) 1, dist (u i (τ i s)) (f s) := by
      rw [h3]
      exact le_ciSup (bddAbove_comp_dist zero_le_one (u i) f (τ i)) t
    have h5 : |(τ i t : ℝ) - (t : ℝ)| ≤
        ⨆ s : Set.Icc (0 : ℝ) 1, |((τ i s : ℝ)) - s| :=
      le_ciSup (bddAbove_displacement zero_le_one (τ i)) t
    have h6 : |c| * |(τ i t : ℝ) - (t : ℝ)| ≤
        |c| * (⨆ s : Set.Icc (0 : ℝ) 1, |((τ i s : ℝ)) - s|) :=
      mul_le_mul_of_nonneg_left h5 (abs_nonneg c)
    linarith
  have hlim : Tendsto (fun i => (⨆ t : Set.Icc (0 : ℝ) 1,
        dist (u i (τ i t)) (f t)) +
      |c| * (⨆ t : Set.Icc (0 : ℝ) 1, |((τ i t : ℝ)) - t|)) l (𝓝 0) := by
    have h := hpath.add (hdisp.const_mul |c|)
    simpa using h
  exact squeeze_zero (fun i => Real.iSup_nonneg fun t => dist_nonneg) hbound hlim

private lemma continuous_addLinear (c : ℝ) :
    Continuous (fun f : D 1 ℝ => addLinear c f) := by
  apply continuous_iff_seqContinuous.mpr
  intro u f hu
  exact tendsto_addLinear c hu

private lemma dist_addLinear_le (c : ℝ) (f g : D 1 ℝ) :
    dist (addLinear c f) (addLinear c g) ≤ (1 + |c|) * dist f g := by
  rw [dist_eq_j1Dist, dist_eq_j1Dist]
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (2 * (1 + |c|))
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  have hfg_lt : j1Dist f g < j1Dist f g + δ := lt_add_of_pos_right _ hδpos
  obtain ⟨τ, hτ⟩ := exists_lt_of_ciInf_lt (f := fun τ : TimeChange 1 =>
      max (⨆ t : Set.Icc (0 : ℝ) 1, |((τ t : ℝ)) - t|)
        (⨆ t : Set.Icc (0 : ℝ) 1, dist (f t) (g (τ t)))) hfg_lt
  have hdisp : (⨆ t : Set.Icc (0 : ℝ) 1, |((τ t : ℝ)) - t|) < j1Dist f g + δ :=
    lt_of_le_of_lt (le_max_left _ _) hτ
  have hpath : (⨆ t : Set.Icc (0 : ℝ) 1, dist (f t) (g (τ t))) < j1Dist f g + δ :=
    lt_of_le_of_lt (le_max_right _ _) hτ
  have hcost_add :
      max (⨆ t : Set.Icc (0 : ℝ) 1, |((τ t : ℝ)) - t|)
        (⨆ t : Set.Icc (0 : ℝ) 1, dist (addLinear c f t) (addLinear c g (τ t))) ≤
      (1 + |c|) * (j1Dist f g + δ) := by
    apply max_le
    · have hpos : 0 ≤ j1Dist f g + δ := by linarith [j1Dist_nonneg' f g]
      calc
        (⨆ t : Set.Icc (0 : ℝ) 1, |((τ t : ℝ)) - t|) ≤ j1Dist f g + δ := hdisp.le
        _ ≤ (1 + |c|) * (j1Dist f g + δ) := by nlinarith [abs_nonneg c, hpos]
    · refine ciSup_le fun t => ?_
      have hterm : dist (addLinear c f t) (addLinear c g (τ t)) ≤
          dist (f t) (g (τ t)) + |c| * |(t : ℝ) - (τ t : ℝ)| := by
        change |(f t + c * (t : ℝ)) - (g (τ t) + c * (τ t : ℝ))| ≤ _
        rw [Real.dist_eq]
        calc
          |(f t + c * (t : ℝ)) - (g (τ t) + c * (τ t : ℝ))|
              = |(f t - g (τ t)) + c * ((t : ℝ) - (τ t : ℝ))| := by ring_nf
          _ ≤ |f t - g (τ t)| + |c * ((t : ℝ) - (τ t : ℝ))| := abs_add_le _ _
          _ = dist (f t) (g (τ t)) + |c| * |(t : ℝ) - (τ t : ℝ)| := by
            rw [abs_mul, Real.dist_eq]
      have hbdd_path : BddAbove (Set.range fun s : Set.Icc (0 : ℝ) 1 =>
          dist (f s) (g (τ s))) := by
        simpa only [dist_comm] using bddAbove_comp_dist zero_le_one g f τ
      have h1 : dist (f t) (g (τ t)) ≤ ⨆ s : Set.Icc (0 : ℝ) 1, dist (f s) (g (τ s)) :=
        le_ciSup hbdd_path t
      have h2 : |(t : ℝ) - (τ t : ℝ)| ≤
          ⨆ s : Set.Icc (0 : ℝ) 1, |((τ s : ℝ)) - s| := by
        simpa only [abs_sub_comm] using
          le_ciSup (bddAbove_displacement zero_le_one τ) t
      have h3 : dist (f t) (g (τ t)) ≤ j1Dist f g + δ := h1.trans hpath.le
      have h4 : |c| * |(t : ℝ) - (τ t : ℝ)| ≤ |c| * (j1Dist f g + δ) :=
        mul_le_mul_of_nonneg_left (h2.trans hdisp.le) (abs_nonneg c)
      calc
        dist (addLinear c f t) (addLinear c g (τ t))
            ≤ dist (f t) (g (τ t)) + |c| * |(t : ℝ) - (τ t : ℝ)| := hterm
        _ ≤ (j1Dist f g + δ) + |c| * (j1Dist f g + δ) := add_le_add h3 h4
        _ = (1 + |c|) * (j1Dist f g + δ) := by ring
  have hbdd : BddBelow (Set.range fun τ : TimeChange 1 =>
      max (⨆ t : Set.Icc (0 : ℝ) 1, |((τ t : ℝ)) - t|)
        (⨆ t : Set.Icc (0 : ℝ) 1, dist (addLinear c f t) (addLinear c g (τ t)))) := by
    refine ⟨0, ?_⟩
    rintro x ⟨τ, rfl⟩
    exact (displacement_nonneg τ zero_le_one).trans (le_max_left _ _)
  calc
    j1Dist (addLinear c f) (addLinear c g)
        ≤ max (⨆ t : Set.Icc (0 : ℝ) 1, |((τ t : ℝ)) - t|)
            (⨆ t : Set.Icc (0 : ℝ) 1, dist (addLinear c f t) (addLinear c g (τ t))) := by
          rw [j1Dist]
          exact ciInf_le hbdd τ
    _ ≤ (1 + |c|) * (j1Dist f g + δ) := hcost_add
    _ = (1 + |c|) * j1Dist f g + ε / 2 := by
          dsimp [δ]
          field_simp [show (1 + |c|) ≠ 0 by positivity]
    _ ≤ (1 + |c|) * j1Dist f g + ε := by linarith

private noncomputable def smulPath1 (k : ℝ) (f : D 1 ℝ) : D 1 ℝ where
  toFun t := k * f t
  isCadlag' := (isCadlag f).continuous_comp (continuous_const_mul k)

private lemma dist_smulPath1_self_le (k : ℝ) (f : D 1 ℝ) :
    dist (smulPath1 k f) f ≤ |k - 1| * (⨆ t : Set.Icc (0 : ℝ) 1, |f t|) := by
  refine (dist_le_iSup_dist (smulPath1 k f) f).trans ?_
  have hterm (t : Set.Icc (0 : ℝ) 1) : dist (smulPath1 k f t) (f t) = |k - 1| * |f t| := by
    change dist (k * f t) (f t) = _
    rw [Real.dist_eq]
    have : k * f t - f t = (k - 1) * f t := by ring
    rw [this, abs_mul]
  have hsup : (⨆ t : Set.Icc (0 : ℝ) 1, dist (smulPath1 k f t) (f t)) =
      |k - 1| * (⨆ t : Set.Icc (0 : ℝ) 1, |f t|) := by
    simp_rw [hterm]
    exact (Real.mul_iSup_of_nonneg (abs_nonneg (k - 1))
      (fun t : Set.Icc (0 : ℝ) 1 => |f t|)).symm
  rw [hsup]

private noncomputable def zeroPath : D 1 ℝ where
  toFun _ := 0
  isCadlag' := IsCadlag.const

private lemma dist_zeroPath_eq_iSup_abs (f : D 1 ℝ) :
    dist f zeroPath = ⨆ t : Set.Icc (0 : ℝ) 1, |f t| := by
  rw [dist_eq_j1Dist]
  unfold j1Dist
  have hbd : BddBelow (Set.range fun τ : TimeChange 1 =>
      max (⨆ t : Set.Icc (0 : ℝ) 1, |((τ t : ℝ)) - t|)
        (⨆ t : Set.Icc (0 : ℝ) 1, dist (f t) (zeroPath (τ t)))) := by
    refine ⟨0, ?_⟩
    rintro x ⟨τ, rfl⟩
    exact le_max_of_le_left (displacement_nonneg τ zero_le_one)
  apply le_antisymm
  · have hrefl : (⨆ t : Set.Icc (0 : ℝ) 1, |((OrderIso.refl (Set.Icc (0 : ℝ) 1) t : ℝ)) - t|) = 0 := by
      simp
    calc
      (⨅ τ : TimeChange 1, max (⨆ t : Set.Icc (0 : ℝ) 1, |((τ t : ℝ)) - t|)
          (⨆ t : Set.Icc (0 : ℝ) 1, dist (f t) (zeroPath (τ t))))
          ≤ max (⨆ t : Set.Icc (0 : ℝ) 1,
              |((OrderIso.refl (Set.Icc (0 : ℝ) 1) t : ℝ)) - t|)
            (⨆ t : Set.Icc (0 : ℝ) 1,
              dist (f t) (zeroPath (OrderIso.refl (Set.Icc (0 : ℝ) 1) t))) :=
            ciInf_le hbd (OrderIso.refl (Set.Icc (0 : ℝ) 1))
      _ = ⨆ t : Set.Icc (0 : ℝ) 1, |f t| := by
            rw [hrefl]
            have hdist : (⨆ t : Set.Icc (0 : ℝ) 1,
                dist (f t) (zeroPath (OrderIso.refl (Set.Icc (0 : ℝ) 1) t))) =
                ⨆ t : Set.Icc (0 : ℝ) 1, |f t| := by
              congr 1
              funext t
              change dist (f t) 0 = |f t|
              rw [Real.dist_eq, sub_zero]
            rw [hdist, max_eq_right (Real.iSup_nonneg fun t => abs_nonneg (f t))]
  · refine le_ciInf fun τ => ?_
    have hdist : (⨆ t : Set.Icc (0 : ℝ) 1, dist (f t) (zeroPath (τ t))) =
        ⨆ t : Set.Icc (0 : ℝ) 1, |f t| := by
      congr 1
      funext t
      change dist (f t) 0 = |f t|
      rw [Real.dist_eq, sub_zero]
    rw [hdist]
    exact le_max_right _ _

private lemma measurableSet_windowExceed_sub {T c r z : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    MeasurableSet {x : D T ℝ | ∃ t : Set.Icc (0 : ℝ) T, c ≤ (t : ℝ) ∧ r < |x t - z|} := by
  let J : Set (Set.Icc (0 : ℝ) T) := Ici ⟨c, hc0, hcT⟩
  have hJ : J.OrdConnected := ordConnected_Ici
  obtain ⟨K, hKc, hK⟩ := exists_countable_detecting_times hJ
  let KT := {q : J // q ∈ K}
  let _ : Countable KT := hKc.to_subtype
  have heq : {x : D T ℝ | ∃ t : Set.Icc (0 : ℝ) T, c ≤ (t : ℝ) ∧ r < |x t - z|} =
      ⋃ q : KT, {x | r < |x q.val.val - z|} := by
    ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      have htJ : t ∈ J := ht
      obtain ⟨q, hq, hxq⟩ := hK ℝ x {w | r < |w - z|}
        (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
        ⟨t, htJ⟩ hx
      exact mem_iUnion.mpr ⟨⟨q, hq⟩, hxq⟩
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact ⟨q.val.val, q.val.property, hq⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_eval (E := ℝ) q.val.val).sub measurable_const))

private lemma last_two_steps_bound {m : ℕ} (hm4 : 4 ≤ m) {μ a r ϑ ε δ : ℝ}
    (ha : 0 < a) (har : a ≤ 2 * r) (hε : 0 < ε)
    (hδ : 2 / (m : ℝ) ≤ δ) {y : Fin m → ℤ}
    (hwin : ∀ t : Set.Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) →
      |centeredPath μ a y t - ϑ| ≤ ε / 8) :
    ∀ i : Fin m, (i : ℕ) + 2 ≥ m → |(y i : ℝ) - μ| ≤ ε * r := by
  intro i hi
  have hmposNat : 0 < m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmposNat
  have hδpos : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hdelta_le : 1 - δ ≤ ((m - 2 : ℕ) : ℝ) / (m : ℝ) := by
    have hsub : 1 - δ ≤ 1 - 2 / (m : ℝ) := by linarith
    have heq : 1 - 2 / (m : ℝ) = ((m - 2 : ℕ) : ℝ) / (m : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ m)]
      push_cast
      field_simp [hmpos.ne']
    rwa [heq] at hsub
  let tq (q : ℕ) (hq : q ≤ m) : Set.Icc (0 : ℝ) 1 :=
    ⟨(q : ℝ) / (m : ℝ), by positivity, by
      rw [div_le_one hmpos]
      exact_mod_cast hq⟩
  have hval (q : ℕ) (hq : q ≤ m) :
      centeredPath μ a y (tq q hq) = partialSum (centeredIncrements μ y) q / a := by
    unfold centeredPath
    rw [BGW.Skorokhod.realStepPath_apply]
    have hfl : ⌊(m : ℝ) * ((q : ℝ) / (m : ℝ))⌋₊ = q := by
      have hmul : (m : ℝ) * ((q : ℝ) / (m : ℝ)) = (q : ℝ) := by
        field_simp [hmpos.ne']
      rw [hmul, Nat.floor_natCast]
    have hfl' : ⌊(m : ℝ) * ((tq q hq : Set.Icc (0 : ℝ) 1) : ℝ)⌋₊ = q := by
      simpa only [tq] using hfl
    rw [hfl']
  have hge_m2 : 1 - δ ≤ ((tq (m - 2) (by omega) : Set.Icc (0 : ℝ) 1) : ℝ) := by
    simpa only [tq] using hdelta_le
  have hge_m1 : 1 - δ ≤ ((tq (m - 1) (by omega) : Set.Icc (0 : ℝ) 1) : ℝ) := by
    have hle : ((m - 2 : ℕ) : ℝ) / (m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : m - 2 ≤ m - 1)) hmpos.le
    exact hdelta_le.trans hle
  have hge_m : 1 - δ ≤ ((tq m le_rfl : Set.Icc (0 : ℝ) 1) : ℝ) := by
    have h1 : ((tq m le_rfl : Set.Icc (0 : ℝ) 1) : ℝ) = 1 := by
      simp only [tq]
      field_simp [hmpos.ne']
    rw [h1]
    linarith
  have hi_cases : (i : ℕ) = m - 1 ∨ (i : ℕ) = m - 2 := by omega
  have hstep_bound : ∀ (q_hi q_lo : ℕ) (hhi : q_hi ≤ m) (hlo : q_lo ≤ m)
      (hq_eq : q_hi = q_lo + 1) (hq_lo : (⟨q_lo, by omega⟩ : Fin m) = i)
      (hge_hi : 1 - δ ≤ ((tq q_hi hhi : Set.Icc (0 : ℝ) 1) : ℝ))
      (hge_lo : 1 - δ ≤ ((tq q_lo hlo : Set.Icc (0 : ℝ) 1) : ℝ)),
      |(y i : ℝ) - μ| ≤ ε * r := by
    intro q_hi q_lo hhi hlo hq_eq hq_lo hge_hi hge_lo
    have hdiff : partialSum (centeredIncrements μ y) q_hi -
        partialSum (centeredIncrements μ y) q_lo = (y i : ℝ) - μ := by
      rw [hq_eq]
      unfold partialSum
      rw [Finset.sum_range_succ]
      have hlt_lo : q_lo < m := by omega
      have hval_lo : centeredIncrements μ y q_lo = (y ⟨q_lo, hlt_lo⟩ : ℝ) - μ := by
        simp [centeredIncrements, hlt_lo]
      rw [hval_lo]
      have hfin : (⟨q_lo, hlt_lo⟩ : Fin m) = i := hq_lo
      rw [hfin]
      ring
    have hdiff_path : centeredPath μ a y (tq q_hi hhi) - centeredPath μ a y (tq q_lo hlo) =
        ((y i : ℝ) - μ) / a := by
      rw [hval q_hi hhi, hval q_lo hlo, ← sub_div, hdiff]
    have h1 := hwin (tq q_hi hhi) hge_hi
    have h2 := hwin (tq q_lo hlo) hge_lo
    have hpath_bound : |centeredPath μ a y (tq q_hi hhi) -
        centeredPath μ a y (tq q_lo hlo)| ≤ ε / 4 := by
      calc
        |centeredPath μ a y (tq q_hi hhi) - centeredPath μ a y (tq q_lo hlo)|
            = |(centeredPath μ a y (tq q_hi hhi) - ϑ) -
                (centeredPath μ a y (tq q_lo hlo) - ϑ)| := by ring_nf
        _ ≤ |centeredPath μ a y (tq q_hi hhi) - ϑ| +
              |centeredPath μ a y (tq q_lo hlo) - ϑ| := abs_sub _ _
        _ ≤ ε / 8 + ε / 8 := add_le_add h1 h2
        _ = ε / 4 := by ring
    have hstep_eq : (y i : ℝ) - μ = a * (centeredPath μ a y (tq q_hi hhi) -
        centeredPath μ a y (tq q_lo hlo)) := by
      rw [hdiff_path]
      field_simp [ha.ne']
    rw [hstep_eq, abs_mul, abs_of_pos ha]
    calc
      a * |centeredPath μ a y (tq q_hi hhi) - centeredPath μ a y (tq q_lo hlo)|
          ≤ a * (ε / 4) := mul_le_mul_of_nonneg_left hpath_bound ha.le
      _ ≤ (2 * r) * (ε / 4) := mul_le_mul_of_nonneg_right har (by positivity)
      _ = ε * r / 2 := by ring
      _ ≤ ε * r := by nlinarith [hε]
  rcases hi_cases with hlast | hprev
  · have hq_eq : m = (m - 1) + 1 := by omega
    have hq_lo : (⟨m - 1, by omega⟩ : Fin m) = i := by
      ext
      exact hlast.symm
    exact hstep_bound m (m - 1) le_rfl (by omega) hq_eq hq_lo hge_m hge_m1
  · have hq_eq : m - 1 = (m - 2) + 1 := by omega
    have hq_lo : (⟨m - 2, by omega⟩ : Fin m) = i := by
      ext
      exact hprev.symm
    exact hstep_bound (m - 1) (m - 2) (by omega) (by omega) hq_eq hq_lo hge_m1 hge_m2

private lemma measure_ball_compl_le_of_probabilityMeasure
    (Q : ProbabilityMeasure (D 1 ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ R > 0, (Q : Measure (D 1 ℝ)) {f | R ≤ dist f zeroPath} ≤ ENNReal.ofReal η := by
  have htight : IsTightMeasureSet {(Q : Measure (D 1 ℝ))} := isTightMeasureSet_singleton
  obtain ⟨K, hKcompact, hKle⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight (ENNReal.ofReal η)
      (ENNReal.ofReal_pos.mpr hη)
  have hQK : (Q : Measure (D 1 ℝ)) Kᶜ ≤ ENNReal.ofReal η := by
    simpa using hKle (Q : Measure (D 1 ℝ)) (Set.mem_singleton _)
  obtain ⟨R, hRpos, hKsub⟩ := hKcompact.isBounded.subset_ball_lt 0 zeroPath
  refine ⟨R, hRpos, ?_⟩
  have hsub : {f : D 1 ℝ | R ≤ dist f zeroPath} ⊆ Kᶜ := by
    intro f hf hfK
    change R ≤ dist f zeroPath at hf
    have hball : dist f zeroPath < R := by
      simpa only [Metric.mem_ball] using hKsub hfK
    exact not_lt_of_ge hf hball
  exact (measure_mono hsub).trans hQK

private lemma sup_norm_tight_of_tendsto
    {Q : ℕ → ProbabilityMeasure (D 1 ℝ)} {Qlim : ProbabilityMeasure (D 1 ℝ)}
    (hQ : Tendsto Q atTop (𝓝 Qlim)) {η : ℝ} (hη : 0 < η) :
    ∃ R > 0, ∀ᶠ k in atTop,
      (Q k : Measure (D 1 ℝ)) {f | R < dist f zeroPath} < ENNReal.ofReal η := by
  obtain ⟨R, hRpos, hRle⟩ := measure_ball_compl_le_of_probabilityMeasure Qlim (half_pos hη)
  let F : Set (D 1 ℝ) := {f | R ≤ dist f zeroPath}
  have hFclosed : IsClosed F :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hlimsup : atTop.limsup (fun k => (Q k : Measure (D 1 ℝ)) F) ≤
      (Qlim : Measure (D 1 ℝ)) F :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ hFclosed
  have hlt : atTop.limsup (fun k => (Q k : Measure (D 1 ℝ)) F) < ENNReal.ofReal η := by
    calc
      atTop.limsup (fun k => (Q k : Measure (D 1 ℝ)) F) ≤ (Qlim : Measure (D 1 ℝ)) F := hlimsup
      _ ≤ ENNReal.ofReal (η / 2) := hRle
      _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr (by linarith)
  have hbdd : atTop.IsBoundedUnder (fun x1 x2 : ℝ≥0∞ => x2 ≥ x1)
      (fun k => (Q k : Measure (D 1 ℝ)) F) := by
    refine ⟨1, ?_⟩
    rw [Filter.eventually_map]
    exact Filter.Eventually.of_forall fun k => by
      calc
        (Q k : Measure (D 1 ℝ)) F ≤ (Q k : Measure (D 1 ℝ)) Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
  have hev := eventually_lt_of_limsup_lt hlt hbdd
  refine ⟨R, hRpos, ?_⟩
  filter_upwards [hev] with k hk
  exact lt_of_le_of_lt (measure_mono (fun f hf => le_of_lt (by simpa using hf))) hk

private lemma scale_error_prob_tendsto
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, ProbabilityMeasure (Ω k))
    (f : ∀ k, Ω k → D 1 ℝ) (Q : ℕ → ProbabilityMeasure (D 1 ℝ))
    (Qlim : ProbabilityMeasure (D 1 ℝ))
    (hQ : Tendsto Q atTop (𝓝 Qlim))
    (hPf : ∀ k, (P k).map (f k) = Q k)
    (hmeas : ∀ k, Measurable (f k))
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop (𝓝 1)) (c : ℝ) :
    ∀ ε > 0, Tendsto (fun k => (P k : Measure (Ω k)).real
      {ω | ε < dist (addLinear c (smulPath1 (lam k) (f k ω))) (addLinear c (f k ω))})
      atTop (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨R, hRpos, hR⟩ := sup_norm_tight_of_tendsto hQ (half_pos hη)
  have hcoef : Tendsto (fun k => (1 + |c|) * |lam k - 1| * R) atTop (𝓝 0) := by
    have h := ((hlam.sub_const 1).abs.mul_const (1 + |c|)).mul_const R
    have h0 : |(1 : ℝ) - 1| * (1 + |c|) * R = 0 := by simp
    rw [h0] at h
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  have hsmall : ∀ᶠ k in atTop, (1 + |c|) * |lam k - 1| * R < ε := by
    have h := (Metric.tendsto_atTop.mp hcoef) ε hε
    filter_upwards [Filter.eventually_atTop.mpr h] with k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  have hsubset (k : ℕ) (hk : (1 + |c|) * |lam k - 1| * R < ε) :
      {ω : Ω k | ε < dist (addLinear c (smulPath1 (lam k) (f k ω)))
          (addLinear c (f k ω))} ⊆
        {ω : Ω k | R < dist (f k ω) zeroPath} := by
    intro ω hω
    by_contra hle
    have hle' : dist (f k ω) zeroPath ≤ R := not_lt.mp hle
    have hbound : dist (addLinear c (smulPath1 (lam k) (f k ω))) (addLinear c (f k ω)) ≤
        (1 + |c|) * |lam k - 1| * dist (f k ω) zeroPath := by
      calc
        dist (addLinear c (smulPath1 (lam k) (f k ω))) (addLinear c (f k ω))
            ≤ (1 + |c|) * dist (smulPath1 (lam k) (f k ω)) (f k ω) :=
              dist_addLinear_le c _ _
        _ ≤ (1 + |c|) * (|lam k - 1| * (⨆ t : Set.Icc (0 : ℝ) 1, |f k ω t|)) :=
              mul_le_mul_of_nonneg_left (dist_smulPath1_self_le (lam k) (f k ω)) (by positivity)
        _ = (1 + |c|) * |lam k - 1| * dist (f k ω) zeroPath := by
              rw [dist_zeroPath_eq_iSup_abs]
              ring
    have hle'' : (1 + |c|) * |lam k - 1| * dist (f k ω) zeroPath ≤
        (1 + |c|) * |lam k - 1| * R :=
      mul_le_mul_of_nonneg_left hle' (by positivity)
    have hlt : (1 + |c|) * |lam k - 1| * dist (f k ω) zeroPath < ε :=
      lt_of_le_of_lt hle'' hk
    exact not_lt_of_ge (hbound.trans hlt.le) hω
  have hmeas_set : MeasurableSet {g : D 1 ℝ | R < dist g zeroPath} :=
    measurableSet_lt measurable_const ((continuous_id.dist continuous_const).measurable)
  have hev : ∀ᶠ k in atTop,
      (P k : Measure (Ω k)).real
        {ω | ε < dist (addLinear c (smulPath1 (lam k) (f k ω))) (addLinear c (f k ω))} < η := by
    filter_upwards [hsmall, hR] with k hk hRk
    calc
      (P k : Measure (Ω k)).real
          {ω | ε < dist (addLinear c (smulPath1 (lam k) (f k ω))) (addLinear c (f k ω))}
          ≤ (P k : Measure (Ω k)).real {ω | R < dist (f k ω) zeroPath} :=
            measureReal_mono (hsubset k hk) (measure_ne_top _ _)
      _ = (Q k : Measure (D 1 ℝ)).real {g | R < dist g zeroPath} := by
            rw [measureReal_def, measureReal_def]
            have hmap := hPf k
            have hpre : (Q k : Measure (D 1 ℝ)) {g | R < dist g zeroPath} =
                (P k : Measure (Ω k)) {ω | R < dist (f k ω) zeroPath} := by
              rw [← hmap]
              exact Measure.map_apply (hmeas k) hmeas_set
            rw [hpre]
      _ < η := by
            rw [measureReal_def]
            have hlt : (Q k : Measure (D 1 ℝ)) {g | R < dist g zeroPath} < ENNReal.ofReal η :=
              lt_of_lt_of_le hRk (ENNReal.ofReal_le_ofReal (by linarith))
            exact ENNReal.toReal_lt_of_lt_ofReal hlt
  have hev' : ∀ᶠ k in atTop,
      dist ((P k : Measure (Ω k)).real
        {ω | ε < dist (addLinear c (smulPath1 (lam k) (f k ω))) (addLinear c (f k ω))}) 0 < η := by
    filter_upwards [hev] with k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact Filter.eventually_atTop.mp hev'

private lemma centeredBridgeLaw_toMeasure_eq (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (m : ℕ) (b : ℤ) (a : ℝ) (h : intIncrementLaw ν m (endpointEvent m b) ≠ 0) :
    (centeredBridgeLaw ν m b a h).toMeasure =
      (endpointLaw ν m b).map (fun y : Fin m → ℤ => centeredPath (mean ν) a y) := by
  unfold centeredBridgeLaw centeredPath
  rfl

private noncomputable def defaultFinset (N l : ℕ) (hl : l ≤ N) : Finset (Fin N) :=
  Classical.choose (Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
    (by simpa using hl))

private lemma defaultFinset_card (N l : ℕ) (hl : l ≤ N) :
    (defaultFinset N l hl).card = l := by
  unfold defaultFinset
  have h := Classical.choose_spec (Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin N))) (by simpa using hl))
  simpa using h.2

private lemma exists_subseq_summable
    {u : ℕ → ℕ} (hu : StrictMono u)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k))
    (bad : ∀ k, ℕ → Set (Ω k))
    (hbad_zero : ∀ j, Tendsto (fun k => P k (bad k j)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∑' j, P (u (φ j)) (bad (u (φ j)) j)) ≠ ∞ := by
  have hnext : ∀ j b : ℕ, ∃ n : ℕ, b < n ∧
      P (u n) (bad (u n) j) < (2⁻¹ : ℝ≥0∞) ^ j := by
    intro j b
    have hcomp : Tendsto (fun n => P (u n) (bad (u n) j)) atTop (𝓝 0) :=
      (hbad_zero j).comp hu.tendsto_atTop
    have hpos : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ j :=
      ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 2⁻¹) j
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hcomp.eventually (Iio_mem_nhds hpos))
    refine ⟨max N (b + 1), ?_, hN (max N (b + 1)) (le_max_left _ _)⟩
    omega
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hnext 0 0))
    (fun j prev => Classical.choose (hnext (j + 1) prev))
  have hφ0_bd : P (u (φ 0)) (bad (u (φ 0)) 0) < (2⁻¹ : ℝ≥0∞) ^ 0 :=
    (Classical.choose_spec (hnext 0 0)).2
  have hφ_succ_lt (j : ℕ) : φ j < φ (j + 1) :=
    (Classical.choose_spec (hnext (j + 1) (φ j))).1
  have hφ_succ_bd (j : ℕ) :
      P (u (φ (j + 1))) (bad (u (φ (j + 1))) (j + 1)) < (2⁻¹ : ℝ≥0∞) ^ (j + 1) :=
    (Classical.choose_spec (hnext (j + 1) (φ j))).2
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_succ_lt
  refine ⟨φ, hφ_mono, ?_⟩
  have hbd (j : ℕ) : P (u (φ j)) (bad (u (φ j)) j) ≤ (2⁻¹ : ℝ≥0∞) ^ j := by
    cases j with
    | zero => exact hφ0_bd.le
    | succ j => exact (hφ_succ_bd j).le
  have hle : (∑' j, P (u (φ j)) (bad (u (φ j)) j)) ≤ ∑' j, (2⁻¹ : ℝ≥0∞) ^ j :=
    ENNReal.tsum_le_tsum hbd
  refine ne_top_of_le_ne_top ?_ hle
  rw [ENNReal.tsum_geometric_two]
  norm_num

private lemma tendsto_scale_sq_plus_one {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun k => ((N k : ℝ) + 1) / (cor31Scale α c (N k)) ^ 2) atTop (𝓝 0) := by
  have has := scale_asymptotics hα hc
  have h1 : Tendsto (fun k => (N k : ℝ) / (cor31Scale α c (N k)) ^ 2) atTop (𝓝 0) :=
    has.2.2.1.comp hN
  have hrtop : Tendsto (fun k => cor31Scale α c (N k)) atTop atTop := has.2.1.comp hN
  have hr2top : Tendsto (fun k => (cor31Scale α c (N k)) ^ 2) atTop atTop := by
    have h := (tendsto_rpow_atTop (y := 2) (by norm_num)).comp hrtop
    convert h using 1
    ext k
    simp
  have h2 : Tendsto (fun k => 1 / (cor31Scale α c (N k)) ^ 2) atTop (𝓝 0) :=
    hr2top.const_div_atTop 1
  have hsum := h1.add h2
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards with k
  ring

private lemma clock_measure_tendsto
    {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c)
    {N l : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hl : ∀ k, l k ≤ N k) :
    ∀ ε > 0, Tendsto (fun k => (negativePositionsLaw (N k + 1) (l k)).real
      {J | ∃ j ≤ N k + 1, ε * cor31Scale α c (N k) <
        |(retainedCount J j : ℝ) - ((N k + 1 - l k : ℕ) : ℝ) * (j : ℝ) / ((N k + 1 : ℕ) : ℝ)|})
      atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨C, hCpos, hC⟩ := retainedCount_max_bound
  have hscale := tendsto_scale_sq_plus_one hα hc hN
  have hmul : Tendsto (fun k => (C / ε ^ 2) * (((N k : ℝ) + 1) /
      (cor31Scale α c (N k)) ^ 2)) atTop (𝓝 0) := by
    have := hscale.const_mul (C / ε ^ 2)
    simpa using this
  have hNpos : ∀ᶠ k in atTop, 1 ≤ N k := hN.eventually (eventually_ge_atTop 1)
  have hbound : ∀ᶠ k in atTop,
      (negativePositionsLaw (N k + 1) (l k)).real
        {J | ∃ j ≤ N k + 1, ε * cor31Scale α c (N k) <
          |(retainedCount J j : ℝ) - ((N k + 1 - l k : ℕ) : ℝ) * (j : ℝ) / ((N k + 1 : ℕ) : ℝ)|} ≤
        (C / ε ^ 2) * (((N k : ℝ) + 1) / (cor31Scale α c (N k)) ^ 2) := by
    filter_upwards [hNpos] with k hNk
    have hrpos : 0 < cor31Scale α c (N k) := cor31Scale_pos' hα hc hNk
    have hx : 0 < ε * cor31Scale α c (N k) := mul_pos hε hrpos
    have h := hC (N k + 1) (l k) (Nat.le_succ_of_le (hl k)) (ε * cor31Scale α c (N k)) hx
    refine h.trans_eq ?_
    push_cast
    field_simp [hε.ne', hrpos.ne']
  exact squeeze_zero' (Filter.Eventually.of_forall fun k => measureReal_nonneg) hbound hmul

private lemma last_bad_endpointLaw_tendsto
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {α : ℝ} {A : ℕ → ℝ} (hA_mono : Monotone A)
    (hint : Integrable (fun j : ℤ => (j : ℝ)) ν) (hspan : ¬ IsLatticeLaw ν)
    (hAtt : IsStableAttracted ν α (mean ν) A)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {b : ℕ → ℤ}
    {r : ℕ → ℝ} {ϑ : ℝ}
    (hr_pos : ∀ k, 0 < r k)
    (hz : Tendsto (fun k => ((b k : ℝ) - m k * mean ν) / A (m k)) atTop (𝓝 ϑ))
    (hb : ∀ k, intIncrementLaw ν (m k) (endpointEvent (m k) (b k)) ≠ 0)
    (ha_pos : ∀ k, 0 < A (m k))
    (ha_ratio : Tendsto (fun k => A (m k) / r k) atTop (𝓝 1)) :
    ∀ ε > 0, Tendsto (fun k => (endpointLaw ν (m k) (b k)).real
      {y | ∃ i : Fin (m k), (i : ℕ) + 2 ≥ m k ∧ ε * r k < |(y i : ℝ) - mean ν|})
      atTop (𝓝 0) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro η hη
  have hε8 : 0 < ε / 8 := by positivity
  obtain ⟨δ, hδmem, hterm⟩ :=
    centeredBridge_terminal ν hA_mono hint hspan hAtt hm hz hb (ε / 8) (η / 2) hε8 (half_pos hη)
  have hδpos : 0 < δ := hδmem.1
  have hδ1 : δ < 1 := hδmem.2
  have hm_ge : ∀ᶠ k in atTop, 2 / δ ≤ (m k : ℝ) := by
    have hmtopR : Tendsto (fun k => (m k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hm
    exact hmtopR.eventually (eventually_ge_atTop (2 / δ))
  have hm4 : ∀ᶠ k in atTop, 4 ≤ m k := hm.eventually (eventually_ge_atTop 4)
  have hle2 : ∀ᶠ k in atTop, A (m k) ≤ 2 * r k := by
    have hlt : ∀ᶠ k in atTop, A (m k) / r k < 2 :=
      ha_ratio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [hlt] with k hk
    have h := (div_lt_iff₀ (hr_pos k)).mp hk
    linarith
  have hev : ∀ᶠ k in atTop,
      (endpointLaw ν (m k) (b k)).real
        {y | ∃ i : Fin (m k), (i : ℕ) + 2 ≥ m k ∧ ε * r k < |(y i : ℝ) - mean ν|} < η := by
    filter_upwards [hterm, hm_ge, hm4, hle2] with k hterm_k hmge hm4k hle2k
    have hmpos : (0 : ℝ) < (m k : ℝ) := by
      exact_mod_cast (by omega : 0 < m k)
    have hδk : 2 / (m k : ℝ) ≤ δ := by
      have h := (div_le_iff₀ hδpos).mp hmge
      rw [div_le_iff₀ hmpos]
      linarith
    let W : Set (D 1 ℝ) := {f | ∃ t : Set.Icc (0 : ℝ) 1,
      1 - δ ≤ (t : ℝ) ∧ ε / 8 < |f t - ϑ|}
    have hwin_meas : MeasurableSet W :=
      measurableSet_windowExceed_sub (by linarith) (by linarith)
    have hsubset : {y : Fin (m k) → ℤ | ∃ i : Fin (m k), (i : ℕ) + 2 ≥ m k ∧
        ε * r k < |(y i : ℝ) - mean ν|} ⊆
        (fun y : Fin (m k) → ℤ => centeredPath (mean ν) (A (m k)) y) ⁻¹' W := by
      intro y hy
      by_contra hnot
      have hwin : ∀ t : Set.Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) →
          |centeredPath (mean ν) (A (m k)) y t - ϑ| ≤ ε / 8 := by
        intro t ht
        exact le_of_not_gt (fun hgt => hnot ⟨t, ht, hgt⟩)
      obtain ⟨i, hi, hbad⟩ := hy
      exact not_lt_of_ge (last_two_steps_bound hm4k (ha_pos k) hle2k hε hδk hwin i hi) hbad
    have hmap : (centeredBridgeLaw ν (m k) (b k) (A (m k)) (hb k)).toMeasure W =
        (endpointLaw ν (m k) (b k))
          ((fun y : Fin (m k) → ℤ => centeredPath (mean ν) (A (m k)) y) ⁻¹' W) := by
      rw [centeredBridgeLaw_toMeasure_eq]
      exact Measure.map_apply Measurable.of_discrete hwin_meas
    have hbridge_real : (endpointLaw ν (m k) (b k)).real
        ((fun y : Fin (m k) → ℤ => centeredPath (mean ν) (A (m k)) y) ⁻¹' W) =
        (centeredBridgeLaw ν (m k) (b k) (A (m k)) (hb k)).toMeasure.real W := by
      rw [measureReal_def, measureReal_def, hmap]
    have hlt : (centeredBridgeLaw ν (m k) (b k) (A (m k)) (hb k)).toMeasure.real W < η := by
      rw [measureReal_def]
      have hlt0 : (centeredBridgeLaw ν (m k) (b k) (A (m k)) (hb k)).toMeasure W <
          ENNReal.ofReal η :=
        lt_of_lt_of_le hterm_k (ENNReal.ofReal_le_ofReal (by linarith))
      exact ENNReal.toReal_lt_of_lt_ofReal hlt0
    have hprobEnd : IsProbabilityMeasure (endpointLaw ν (m k) (b k)) := by
      unfold endpointLaw
      exact cond_isProbabilityMeasure (hb k)
    have hfin : (endpointLaw ν (m k) (b k)) Set.univ ≠ ∞ := by
      rw [hprobEnd.measure_univ]
      exact ENNReal.one_ne_top
    have hne : (endpointLaw ν (m k) (b k))
        ((fun y : Fin (m k) → ℤ => centeredPath (mean ν) (A (m k)) y) ⁻¹' W) ≠ ∞ :=
      ne_top_of_le_ne_top hfin (measure_mono (Set.subset_univ _))
    calc
      (endpointLaw ν (m k) (b k)).real
          {y | ∃ i : Fin (m k), (i : ℕ) + 2 ≥ m k ∧ ε * r k < |(y i : ℝ) - mean ν|}
          ≤ (endpointLaw ν (m k) (b k)).real
              ((fun y : Fin (m k) → ℤ => centeredPath (mean ν) (A (m k)) y) ⁻¹' W) :=
            measureReal_mono hsubset hne
      _ = (centeredBridgeLaw ν (m k) (b k) (A (m k)) (hb k)).toMeasure.real W := hbridge_real
      _ < η := hlt
  have hev_dist : ∀ᶠ k in atTop, dist ((endpointLaw ν (m k) (b k)).real
      {y | ∃ i : Fin (m k), (i : ℕ) + 2 ≥ m k ∧ ε * r k < |(y i : ℝ) - mean ν|}) 0 < η := by
    filter_upwards [hev] with k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact Filter.eventually_atTop.mp hev_dist

private lemma centeredPath_scale_smul (μ : ℝ) {m : ℕ} {a r : ℝ} (ha : a ≠ 0) (hr : r ≠ 0)
    (y : Fin m → ℤ) :
    centeredPath μ r y = smulPath1 (a / r) (centeredPath μ a y) := by
  ext t
  change (BGW.Skorokhod.realStepPath 1 m r (centeredIncrements μ y)) t =
    (a / r) * ((BGW.Skorokhod.realStepPath 1 m a (centeredIncrements μ y)) t)
  rw [BGW.Skorokhod.realStepPath_apply, BGW.Skorokhod.realStepPath_apply]
  field_simp [ha, hr]

/-- For step laws in the mass-asymptotic regime of Corollary 3.1 the biconditioned
invariance principle is a walk theorem. It uses no map weights. The probability
law is formed only at positive conditioning events, with the printed clock. -/
theorem tendsto_bicondBridgeWord (ν : PMF ℤ)
    (hskip : ∀ j < (-1 : ℤ), ν j = 0)
    (hint : Integrable (fun j : ℤ => (j : ℝ)) ν.toMeasure) (hcrit : mean ν.toMeasure = 0)
    {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c)
    (htail : Tendsto (fun j : ℕ => (ν (j : ℤ)).toReal * (j : ℝ) ^ (1 + α)) atTop (𝓝 c))
    {N K : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {ϑ : ℝ}
    (hK : Tendsto (fun k => ((K k : ℝ) - (ν (-1)).toReal * N k) /
      (cor31Scale α c (N k) * (1 - (ν (-1)).toReal))) atTop (𝓝 ϑ))
    (hpos : ∀ k, intIncrementLaw ν.toMeasure (N k + 1) (bicondBridgeEvent (N k) (K k)) ≠ 0) :
    Tendsto (fun k =>
      ProbabilityMeasure.map
        (⟨bicondBridgeWordLaw ν (N k) (K k), cond_isProbabilityMeasure (hpos k)⟩ :
          ProbabilityMeasure (Fin (N k + 1) → ℤ))
        (bridgePath (N k) (cor31Scale α c (N k))))
      atTop (𝓝 (stableDriftBridgeLaw α ϑ)) := by
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp (hN.eventually (eventually_ge_atTop 1))
  let N' : ℕ → ℕ := fun k => N (k + K0)
  let K' : ℕ → ℕ := fun k => K (k + K0)
  let p : ℝ := (ν (-1)).toReal
  let nuPlus : Measure ℤ := nonnegativeLaw ν.toMeasure
  let μ : ℝ := p / (1 - p)
  let l : ℕ → ℕ := fun k => K' k - 1
  let m : ℕ → ℕ := fun k => N' k + 1 - l k
  let b : ℕ → ℤ := fun k => (K' k : ℤ) - 2
  let r : ℕ → ℝ := fun k => cor31Scale α c (N' k)
  let A : ℕ → ℝ := cor31Scale α (c / (1 - p))
  let a : ℕ → ℝ := fun k => A (m k)

  have hN' : Tendsto N' atTop atTop := (tendsto_add_atTop_iff_nat K0).mpr hN
  have hK' : Tendsto (fun k => ((K' k : ℝ) - p * N' k) /
      (cor31Scale α c (N' k) * (1 - p))) atTop (𝓝 ϑ) := by
    have h := (tendsto_add_atTop_iff_nat K0).mpr hK
    simpa only [N', K', p] using h
  have hN'_ge1 : ∀ k, 1 ≤ N' k := fun k => hK0 (k + K0) (by omega)

  obtain ⟨hp_pos, hp_lt_one, hProbPlus, hintPlus, hmean, hspanPlus, hAtt⟩ :=
    retained_attraction ν hskip hint hcrit hα hc htail
  have nuPlusProb : IsProbabilityMeasure nuPlus := hProbPlus
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp_pos, hp_lt_one⟩
  have hmean' : mean nuPlus = μ := hmean
  have hcplus : 0 < c / (1 - p) := div_pos hc (by linarith [hp_lt_one])

  have hfac : ∀ k, 2 ≤ K' k ∧ K' k ≤ N' k + 1 ∧
      intIncrementLaw nuPlus (m k) (endpointEvent (m k) (b k)) ≠ 0 ∧
      bicondBridgeWordLaw ν (N' k) (K' k) =
        ((negativePositionsLaw (N' k + 1) (l k)).prod (endpointLaw nuPlus (m k) (b k))).map
          (fun q => insertNegative (l := l k) q.1 q.2) := by
    intro k
    have h := bicondBridge_factorization ν (n := N' k) (K := K' k) (hN'_ge1 k) hskip (hpos (k + K0))
    dsimp only at h
    obtain ⟨hK2, hKle, -, -, hb_k, hfac_k⟩ := h
    refine ⟨hK2, hKle, ?_, ?_⟩
    · simpa only [m, b, nuPlus] using hb_k
    · simpa only [l, m, b, nuPlus] using hfac_k
  have hK_ge2 : ∀ k, 2 ≤ K' k := fun k => (hfac k).1
  have hK_le : ∀ k, K' k ≤ N' k + 1 := fun k => (hfac k).2.1
  have hb : ∀ k, intIncrementLaw nuPlus (m k) (endpointEvent (m k) (b k)) ≠ 0 :=
    fun k => (hfac k).2.2.1
  have hfactor : ∀ k, bicondBridgeWordLaw ν (N' k) (K' k) =
      ((negativePositionsLaw (N' k + 1) (l k)).prod (endpointLaw nuPlus (m k) (b k))).map
        (fun q => insertNegative (l := l k) q.1 q.2) := fun k => (hfac k).2.2.2
  have hl_N : ∀ k, l k ≤ N' k := by
    intro k; have h2 := hK_ge2 k; have h3 := hK_le k; simp only [l]; omega
  have hl_le : ∀ k, l k ≤ N' k + 1 := fun k => Nat.le_succ_of_le (hl_N k)
  have hm_ge1 : ∀ k, 1 ≤ m k := by
    intro k; have h2 := hl_N k; simp only [m]; omega

  have hcounts : ∀ᶠ k in atTop, 2 ≤ K' k ∧ K' k ≤ N' k + 1 :=
    Filter.Eventually.of_forall fun k => ⟨hK_ge2 k, hK_le k⟩
  have hparam := retained_parameters hα hc hp_mem hN' hcounts hK'
  dsimp only at hparam
  obtain ⟨hm_ratio, hm_top, ha_over_r, hz, hdrift⟩ := hparam
  have hdrift' : Tendsto (fun k => ((1 + μ) * m k - (N' k + 1)) / r k) atTop (𝓝 (-ϑ)) := hdrift
  have hz' : Tendsto (fun k => ((b k : ℝ) - m k * mean nuPlus) / A (m k)) atTop (𝓝 ϑ) := by
    simpa only [a, A, hmean'] using hz

  have hr_pos : ∀ k, 0 < r k := fun k => cor31Scale_pos' hα hc (hN'_ge1 k)
  have hr_top : Tendsto r atTop atTop := (scale_asymptotics hα hc).2.1.comp hN'
  have hA_mono : Monotone A := (scale_asymptotics hα hcplus).1
  have ha_pos : ∀ k, 0 < a k := fun k => cor31Scale_pos' hα hcplus (hm_ge1 k)
  have ha_div_m : Tendsto (fun k => a k / (m k : ℝ)) atTop (𝓝 0) :=
    ((scale_asymptotics hα hcplus).2.2.2).comp hm_top
  have hr_div_a : Tendsto (fun k => r k / a k) atTop (𝓝 1) := by
    have h := ha_over_r.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr' ?_
    filter_upwards with k
    rw [inv_div]
  have hscale : Tendsto (fun k => r k / (m k : ℕ)) atTop (𝓝 0) := by
    have hmul := hr_div_a.mul ha_div_m
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards with k
    have hmk_ne : ((m k : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one (hm_ge1 k)))
    field_simp [(ha_pos k).ne', hmk_ne]

  let Ω : ℕ → Type _ := fun k => Finset (Fin (N' k + 1)) × (Fin (m k) → ℤ)
  have hProbNeg : ∀ k, IsProbabilityMeasure (negativePositionsLaw (N' k + 1) (l k)) :=
    fun k => isProbabilityMeasure_negativePositionsLaw (hl_le k)
  have hProbEnd : ∀ k, IsProbabilityMeasure (endpointLaw nuPlus (m k) (b k)) := by
    intro k
    unfold endpointLaw
    exact cond_isProbabilityMeasure (hb k)
  have hProbProd : ∀ k, IsProbabilityMeasure
      ((negativePositionsLaw (N' k + 1) (l k)).prod (endpointLaw nuPlus (m k) (b k))) := by
    intro k
    refine ⟨?_⟩
    have h1 : (negativePositionsLaw (N' k + 1) (l k)) Set.univ = 1 := (hProbNeg k).measure_univ
    have h2 : (endpointLaw nuPlus (m k) (b k)) Set.univ = 1 := (hProbEnd k).measure_univ
    have huniv : (Set.univ : Set (Finset (Fin (N' k + 1)) × (Fin (m k) → ℤ))) =
        (Set.univ : Set (Finset (Fin (N' k + 1)))) ×ˢ
          (Set.univ : Set (Fin (m k) → ℤ)) := by
      ext q; simp
    rw [huniv, Measure.prod_prod, h1, h2, mul_one]
  let P : ∀ k, ProbabilityMeasure (Ω k) := fun k =>
    ⟨(negativePositionsLaw (N' k + 1) (l k)).prod (endpointLaw nuPlus (m k) (b k)), hProbProd k⟩

  have hprod_fst (k : ℕ) (A0 : Set (Finset (Fin (N' k + 1)))) :
      (P k : Measure (Ω k)) {ω | ω.1 ∈ A0} = (negativePositionsLaw (N' k + 1) (l k)) A0 := by
    change ((negativePositionsLaw (N' k + 1) (l k)).prod (endpointLaw nuPlus (m k) (b k)))
      {ω : Ω k | ω.1 ∈ A0} = _
    have h1 : {ω : Ω k | ω.1 ∈ A0} = A0 ×ˢ (Set.univ : Set (Fin (m k) → ℤ)) := by
      ext q
      constructor
      · intro hq; exact ⟨hq, Set.mem_univ _⟩
      · intro hq; exact hq.1
    rw [h1, Measure.prod_prod, (hProbEnd k).measure_univ, mul_one]
  have hprod_snd (k : ℕ) (B0 : Set (Fin (m k) → ℤ)) :
      (P k : Measure (Ω k)) {ω | ω.2 ∈ B0} = (endpointLaw nuPlus (m k) (b k)) B0 := by
    change ((negativePositionsLaw (N' k + 1) (l k)).prod (endpointLaw nuPlus (m k) (b k)))
      {ω : Ω k | ω.2 ∈ B0} = _
    have h1 : {ω : Ω k | ω.2 ∈ B0} =
        (Set.univ : Set (Finset (Fin (N' k + 1)))) ×ˢ B0 := by
      ext q
      constructor
      · intro hq; exact ⟨Set.mem_univ _, hq⟩
      · intro hq; exact hq.2
    rw [h1, Measure.prod_prod, (hProbNeg k).measure_univ, one_mul]

  let badClock : ∀ k, ℝ → Set (Ω k) := fun k ε =>
    {ω | ∃ j ≤ N' k + 1, ε * r k < |(retainedCount ω.1 j : ℝ) -
      (m k : ℝ) * (j : ℝ) / ((N' k + 1 : ℕ) : ℝ)|}
  let badLast : ∀ k, ℝ → Set (Ω k) := fun k ε =>
    {ω | ∃ i : Fin (m k), (i : ℕ) + 2 ≥ m k ∧ ε * r k < |(ω.2 i : ℝ) - μ|}
  let badCard : ∀ k, Set (Ω k) := fun k => {ω | (ω.1).card ≠ l k}
  let badAll : ∀ k, ℕ → Set (Ω k) := fun k j =>
    (badClock k (1 / ((j : ℝ) + 1)) ∪ badLast k (1 / ((j : ℝ) + 1))) ∪ badCard k

  have hclock_tendsto (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun k => (P k : Measure (Ω k)).real (badClock k ε)) atTop (𝓝 0) := by
    have h := clock_measure_tendsto hα hc hN' hl_N ε hε
    refine h.congr' ?_
    filter_upwards with k
    have hset : badClock k ε = {ω : Ω k | ω.1 ∈
        {J : Finset (Fin (N' k + 1)) | ∃ j ≤ N' k + 1,
          ε * cor31Scale α c (N' k) < |(retainedCount J j : ℝ) -
            ((N' k + 1 - l k : ℕ) : ℝ) * (j : ℝ) / ((N' k + 1 : ℕ) : ℝ)|}} := rfl
    rw [measureReal_def, measureReal_def, hset, hprod_fst k]
  have hlast_tendsto (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun k => (P k : Measure (Ω k)).real (badLast k ε)) atTop (𝓝 0) := by
    have h := last_bad_endpointLaw_tendsto nuPlus hA_mono hintPlus hspanPlus hAtt hm_top
      (r := r) hr_pos hz' hb ha_pos ha_over_r ε hε
    refine h.congr' ?_
    filter_upwards with k
    have hset : badLast k ε = {ω : Ω k | ω.2 ∈
        {y : Fin (m k) → ℤ | ∃ i : Fin (m k), (i : ℕ) + 2 ≥ m k ∧
          ε * r k < |(y i : ℝ) - mean nuPlus|}} := by
      ext ω; simp only [badLast, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmean']
    rw [measureReal_def, measureReal_def, hset, hprod_snd k]

  have hcard_zero (k : ℕ) : (P k : Measure (Ω k)) (badCard k) = 0 := by
    have hset : badCard k = {ω : Ω k | ω.1 ∈
        {J : Finset (Fin (N' k + 1)) | J.card ≠ l k}} := rfl
    rw [hset, hprod_fst k]
    unfold negativePositionsLaw
    have hs : {J : Finset (Fin (N' k + 1)) | J.card ≠ l k} =
        {J : Finset (Fin (N' k + 1)) | J.card = l k}ᶜ := by ext J; simp
    rw [hs, ProbabilityTheory.uniformOn_eq_zero_iff (Set.toFinite _), Set.inter_compl_self]

  have hbad_zero : ∀ j : ℕ, Tendsto (fun k => (P k : Measure (Ω k)) (badAll k j)) atTop (𝓝 0) := by
    intro j
    let εj : ℝ := 1 / ((j : ℝ) + 1)
    have hεj : 0 < εj := by positivity
    have hc : Tendsto (fun k => (P k : Measure (Ω k)) (badClock k εj)) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal_zero_iff
        (f := fun k => (P k : Measure (Ω k)) (badClock k εj))).mp (by
          simpa only [measureReal_def] using hclock_tendsto εj hεj)
    have hl : Tendsto (fun k => (P k : Measure (Ω k)) (badLast k εj)) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal_zero_iff
        (f := fun k => (P k : Measure (Ω k)) (badLast k εj))).mp (by
          simpa only [measureReal_def] using hlast_tendsto εj hεj)
    have hd : Tendsto (fun k => (P k : Measure (Ω k)) (badCard k)) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0) := tendsto_const_nhds
      refine hconst.congr' ?_
      filter_upwards with k
      exact (hcard_zero k).symm
    have hsum := (hc.add hl).add hd
    rw [add_zero, add_zero] at hsum
    rw [ENNReal.tendsto_atTop_zero]
    intro η hη
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hsum η hη
    refine ⟨N, fun k hk => ?_⟩
    have hsum_k := hN k hk
    change (P k : Measure (Ω k)) ((badClock k εj ∪ badLast k εj) ∪ badCard k) ≤ η
    calc
      (P k : Measure (Ω k)) ((badClock k εj ∪ badLast k εj) ∪ badCard k)
          ≤ (P k : Measure (Ω k)) (badClock k εj ∪ badLast k εj) +
              (P k : Measure (Ω k)) (badCard k) := measure_union_le _ _
      _ ≤ ((P k : Measure (Ω k)) (badClock k εj) + (P k : Measure (Ω k)) (badLast k εj)) +
              (P k : Measure (Ω k)) (badCard k) := by
            gcongr
            exact measure_union_le _ _
      _ ≤ η := hsum_k

  let F : ∀ k, Ω k → D 1 ℝ := fun k ω =>
    bridgePath (N' k) (r k) (insertNegative (l := l k) ω.1 ω.2)
  let Gins : ∀ k, Ω k → D 1 ℝ := fun k ω =>
    addLinear (-ϑ) (centeredPath μ (r k) ω.2)
  have hF_meas : ∀ k, Measurable (F k) := fun _ => Measurable.of_discrete
  have hGins_meas : ∀ k, Measurable (Gins k) := fun _ => Measurable.of_discrete
  have herr_ins : ∀ ε > 0, Tendsto (fun k => (P k : Measure (Ω k)).real
      {ω | ε < dist (F k ω) (Gins k ω)}) atTop (𝓝 0) := by
    intro ε hε
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨δ, hδpos, hfreq⟩ := hnot
    have hfreq_at : ∃ᶠ k in atTop, δ ≤ (P k : Measure (Ω k)).real
        {ω | ε < dist (F k ω) (Gins k ω)} := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, hnd⟩ := hfreq N
      refine ⟨n, hn, ?_⟩
      have hdist : dist ((P n : Measure (Ω n)).real {ω | ε < dist (F n ω) (Gins n ω)}) 0 =
          (P n : Measure (Ω n)).real {ω | ε < dist (F n ω) (Gins n ω)} := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      simpa only [hdist] using hnd
    obtain ⟨u, hu_mono, hu_bad⟩ := extraction_of_frequently_atTop hfreq_at
    obtain ⟨φ, hφ_mono, hsum_ne_top⟩ :=
      exists_subseq_summable hu_mono (fun k => (P k : Measure (Ω k))) badAll hbad_zero
    let v : ℕ → ℕ := u ∘ φ
    have hv_mono : StrictMono v := hu_mono.comp hφ_mono
    have hv_bad : ∀ j, δ ≤ (P (v j) : Measure (Ω (v j))).real
        {ω | ε < dist (F (v j) ω) (Gins (v j) ω)} := fun j => hu_bad (φ j)
    let Ωall := ∀ j : ℕ, Ω (v j)
    let Pall : Measure Ωall := Measure.infinitePi (fun j => (P (v j) : Measure (Ω (v j))))
    have hPall_eval (j : ℕ) {S : Set (Ω (v j))} (hS : MeasurableSet S) :
        Pall {ω : Ωall | ω j ∈ S} = (P (v j) : Measure (Ω (v j))) S := by
      have hmap := Measure.infinitePi_map_eval (μ := fun j => (P (v j) : Measure (Ω (v j)))) j
      rw [← hmap]
      exact (Measure.map_apply (f := fun x : Ωall => x j) (measurable_pi_apply j) hS).symm
    let Sbad : ℕ → Set Ωall := fun j => {ω | ω j ∈ badAll (v j) j}
    have hPallS : ∀ j, Pall (Sbad j) = (P (v j) : Measure (Ω (v j))) (badAll (v j) j) :=
      fun j => hPall_eval j (MeasurableSet.of_discrete)
    have hsumPall : (∑' j, Pall (Sbad j)) ≠ ∞ := by
      simpa only [hPallS, v, Function.comp_apply] using hsum_ne_top
    have hae : ∀ᵐ ω ∂Pall, ∀ᶠ j in atTop, ω j ∉ badAll (v j) j :=
      ae_eventually_notMem hsumPall
    have hdet : ∀ ω : Ωall, (∀ᶠ j in atTop, ω j ∉ badAll (v j) j) →
        Tendsto (fun j => dist (F (v j) (ω j)) (Gins (v j) (ω j))) atTop (𝓝 0) := by
      intro ω hωgood
      have hcard_ev : ∀ᶠ j in atTop, (ω j).1.card = l (v j) := by
        filter_upwards [hωgood] with j hj
        by_contra hne
        have hmem : ω j ∈ badAll (v j) j := by
          change ω j ∈ (badClock (v j) (1 / ((j : ℝ) + 1)) ∪
            badLast (v j) (1 / ((j : ℝ) + 1))) ∪ badCard (v j)
          exact Or.inr hne
        exact hj hmem
      let Jraw : ∀ j, Finset (Fin (N' (v j) + 1)) := fun j => (ω j).1
      let J : ∀ j, Finset (Fin (N' (v j) + 1)) := fun j =>
        if h : (Jraw j).card = l (v j) then Jraw j
        else defaultFinset (N' (v j) + 1) (l (v j)) (hl_le (v j))
      have hJ : ∀ j, (J j).card = l (v j) := by
        intro j
        dsimp only [J, Jraw]
        split_ifs with h
        · exact h
        · exact defaultFinset_card _ _ _
      have hJ_eq : ∀ᶠ j in atTop, J j = Jraw j := by
        filter_upwards [hcard_ev] with j hj
        dsimp only [J, Jraw]
        rw [dite_eq_left hj]
      have hthresh : ∀ ε0 : ℝ, 0 < ε0 → ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) ≤ ε0 := by
        intro ε0 hε0
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (Iio_mem_nhds hε0)
        filter_upwards [h] with j hj
        exact hj.le
      have hclock : ∀ ε0 : ℝ, 0 < ε0 → ∀ᶠ j in atTop, ∀ j' ≤ N' (v j) + 1,
          |(retainedCount (J j) j' : ℝ) -
              ((N' (v j) + 1 - l (v j) : ℕ) : ℝ) * (j' : ℝ) /
                ((N' (v j) + 1 : ℕ) : ℝ)| ≤ ε0 * r (v j) := by
        intro ε0 hε0
        filter_upwards [hωgood, hJ_eq, hthresh ε0 hε0] with j hgood hJeq hle0
        have hnotClock : ω j ∉ badClock (v j) (1 / ((j : ℝ) + 1)) := by
          intro hmem
          have : ω j ∈ badAll (v j) j := by
            change ω j ∈ (badClock (v j) (1 / ((j : ℝ) + 1)) ∪
              badLast (v j) (1 / ((j : ℝ) + 1))) ∪ badCard (v j)
            exact Or.inl (Or.inl hmem)
          exact hgood this
        intro j' hj'
        have hle : |(retainedCount (ω j).1 j' : ℝ) -
              ((N' (v j) + 1 - l (v j) : ℕ) : ℝ) * (j' : ℝ) /
                ((N' (v j) + 1 : ℕ) : ℝ)| ≤
            (1 / ((j : ℝ) + 1)) * r (v j) := by
          by_contra hgt
          apply hnotClock
          exact ⟨j', hj', lt_of_not_ge hgt⟩
        have hJc : retainedCount (J j) j' = retainedCount (ω j).1 j' := by
          rw [hJeq]
        rw [hJc]
        calc
          |(retainedCount (ω j).1 j' : ℝ) -
              ((N' (v j) + 1 - l (v j) : ℕ) : ℝ) * (j' : ℝ) /
                ((N' (v j) + 1 : ℕ) : ℝ)| ≤ (1 / ((j : ℝ) + 1)) * r (v j) := hle
          _ ≤ ε0 * r (v j) := mul_le_mul_of_nonneg_right hle0 (hr_pos (v j)).le
      have hlast : ∀ ε0 : ℝ, 0 < ε0 → ∀ᶠ j in atTop,
          ∀ i : Fin (N' (v j) + 1 - l (v j)), (i : ℕ) + 2 ≥ N' (v j) + 1 - l (v j) →
            |((ω j).2 i : ℝ) - μ| ≤ ε0 * r (v j) := by
        intro ε0 hε0
        filter_upwards [hωgood, hthresh ε0 hε0] with j hgood hle0
        have hnotLast : ω j ∉ badLast (v j) (1 / ((j : ℝ) + 1)) := by
          intro hmem
          have : ω j ∈ badAll (v j) j := by
            change ω j ∈ (badClock (v j) (1 / ((j : ℝ) + 1)) ∪
              badLast (v j) (1 / ((j : ℝ) + 1))) ∪ badCard (v j)
            exact Or.inl (Or.inr hmem)
          exact hgood this
        intro i hi
        have hle : |((ω j).2 i : ℝ) - μ| ≤ (1 / ((j : ℝ) + 1)) * r (v j) := by
          by_contra hgt
          apply hnotLast
          exact ⟨i, hi, lt_of_not_ge hgt⟩
        calc
          |((ω j).2 i : ℝ) - μ| ≤ (1 / ((j : ℝ) + 1)) * r (v j) := hle
          _ ≤ ε0 * r (v j) := mul_le_mul_of_nonneg_right hle0 (hr_pos (v j)).le
      have hlim_raw := insertNegative_distance_tendsto
        (n := fun j => N' (v j)) (l := fun j => l (v j)) (r := fun j => r (v j))
        (μ := μ) (z := ϑ)
        (hN'.comp hv_mono.tendsto_atTop)
        (fun j => hr_pos (v j))
        (hr_top.comp hv_mono.tendsto_atTop)
        (fun j => hl_le (v j))
        J hJ (fun j => (ω j).2)
        (hm_top.comp hv_mono.tendsto_atTop)
        (hscale.comp hv_mono.tendsto_atTop)
        (by simpa only [Nat.cast_add, Nat.cast_one] using hclock) hlast
        (by simpa only [Function.comp_def, m, Nat.cast_add, Nat.cast_one] using
          hdrift'.comp hv_mono.tendsto_atTop)
      refine hlim_raw.congr' ?_
      filter_upwards [hJ_eq] with j hJeq
      simp only [F, Gins]
      rw [hJeq]
    let fseq : ℕ → Ωall → ℝ := fun j ω => dist (F (v j) (ω j)) (Gins (v j) (ω j))
    have hfseq_meas (j : ℕ) : Measurable (fseq j) := by
      have h1 : Measurable (fun ω : Ωall => F (v j) (ω j)) :=
        (hF_meas (v j)).comp (measurable_pi_apply j)
      have h2 : Measurable (fun ω : Ωall => Gins (v j) (ω j)) :=
        (hGins_meas (v j)).comp (measurable_pi_apply j)
      exact h1.dist h2
    have hTIM : TendstoInMeasure Pall fseq atTop (fun _ => 0) :=
      tendstoInMeasure_of_tendsto_ae (fun j => (hfseq_meas j).aestronglyMeasurable)
        (hae.mono fun ω hω => hdet ω hω)
    have hTIM_real := (tendstoInMeasure_iff_measureReal_dist.mp hTIM) (ε / 2) (half_pos hε)
    have hTIM_real' : Tendsto (fun j => Pall.real {ω : Ωall | ε / 2 ≤ fseq j ω}) atTop (𝓝 0) := by
      refine hTIM_real.congr' ?_
      filter_upwards with j
      congr 1
      ext ω
      simp only [fseq, Set.mem_ofPred_eq]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    have hev_small : ∀ᶠ j in atTop, Pall.real {ω : Ωall | ε / 2 ≤ fseq j ω} < δ := by
      have h := (Metric.tendsto_atTop.mp hTIM_real') δ hδpos
      filter_upwards [Filter.eventually_atTop.mpr h] with j hj
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hj
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev_small
    let j0 : ℕ := N0
    have hj0 : Pall.real {ω : Ωall | ε / 2 ≤ fseq j0 ω} < δ := hN0 N0 le_rfl
    have hPallbad : Pall.real {ω : Ωall | ε / 2 ≤ fseq j0 ω} =
        (P (v j0) : Measure (Ω (v j0))).real
          {ωj | ε / 2 ≤ dist (F (v j0) ωj) (Gins (v j0) ωj)} := by
      rw [measureReal_def, measureReal_def]
      congr 1
      have hmap := Measure.infinitePi_map_eval
        (μ := fun j => (P (v j) : Measure (Ω (v j)))) j0
      rw [← hmap, Measure.map_apply (measurable_pi_apply j0) (MeasurableSet.of_discrete)]
      change (Measure.infinitePi (fun j => (P (v j) : Measure (Ω (v j)))))
          {ω : Ωall | ε / 2 ≤ fseq j0 ω} =
        (Measure.infinitePi (fun j => (P (v j) : Measure (Ω (v j)))))
          ((fun x : Ωall => x j0) ⁻¹' {ωj | ε / 2 ≤ dist (F (v j0) ωj) (Gins (v j0) ωj)})
      congr 1
    have hle_bad : (P (v j0) : Measure (Ω (v j0))).real
          {ωj | ε < dist (F (v j0) ωj) (Gins (v j0) ωj)} ≤
        (P (v j0) : Measure (Ω (v j0))).real
          {ωj | ε / 2 ≤ dist (F (v j0) ωj) (Gins (v j0) ωj)} := by
      apply measureReal_mono
      · intro ωj hωj
        exact le_of_lt (lt_trans (half_lt_self hε) hωj)
      · exact measure_ne_top _ _
    have hcontra := hv_bad j0
    rw [hPallbad] at hj0
    linarith

  let f_scale : ∀ k, Ω k → D 1 ℝ := fun k ω => centeredPath μ (a k) ω.2
  let G : ∀ k, Ω k → D 1 ℝ := fun k ω => addLinear (-ϑ) (f_scale k ω)
  let Q : ℕ → ProbabilityMeasure (D 1 ℝ) := fun k =>
    centeredBridgeLaw nuPlus (m k) (b k) (a k) (hb k)
  have hQ : Tendsto Q atTop (𝓝 (stableBridgeAtLaw α ϑ)) := by
    refine centeredBridge_tendsto nuPlus hA_mono hintPlus hspanPlus hAtt hm_top hz' hb
  have hmap_f (k : ℕ) : ProbabilityMeasure.map (P k) (f_scale k) = Q k := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((P k : Measure (Ω k)).map (fun ω => centeredPath μ (a k) ω.2)) =
      (centeredBridgeLaw nuPlus (m k) (b k) (a k) (hb k)).toMeasure
    rw [centeredBridgeLaw_toMeasure_eq]
    simp only [hmean']
    calc
      ((P k : Measure (Ω k)).map (fun ω => centeredPath μ (a k) ω.2))
          = ((P k : Measure (Ω k)).map (centeredPath μ (a k) ∘ Prod.snd)) := rfl
      _ = (((P k : Measure (Ω k)).map Prod.snd).map (centeredPath μ (a k))) := by
            rw [← Measure.map_map (Measurable.of_discrete) measurable_snd]
      _ = (endpointLaw nuPlus (m k) (b k)).map (centeredPath μ (a k)) := by
            have hmap_snd : (P k : Measure (Ω k)).map Prod.snd =
                (endpointLaw nuPlus (m k) (b k)) := by
              change (((negativePositionsLaw (N' k + 1) (l k)).prod
                (endpointLaw nuPlus (m k) (b k))).map Prod.snd) = _
              rw [Measure.map_snd_prod]
              have h1 : (negativePositionsLaw (N' k + 1) (l k)) Set.univ = 1 :=
                (hProbNeg k).measure_univ
              rw [h1, one_smul]
            rw [hmap_snd]
  have hG_meas : ∀ k, Measurable (G k) := fun _ => Measurable.of_discrete
  have herr_scale : ∀ ε > 0, Tendsto (fun k => (P k : Measure (Ω k)).real
      {ω | ε < dist (Gins k ω) (G k ω)}) atTop (𝓝 0) := by
    intro ε hε
    have h := scale_error_prob_tendsto P f_scale Q (stableBridgeAtLaw α ϑ) hQ hmap_f
      (fun k => Measurable.of_discrete) ha_over_r (-ϑ) ε hε
    refine h.congr' ?_
    filter_upwards with k
    have hset : {ω : Ω k | ε < dist (Gins k ω) (G k ω)} =
        {ω : Ω k | ε < dist (addLinear (-ϑ) (smulPath1 (a k / r k) (f_scale k ω)))
          (addLinear (-ϑ) (f_scale k ω))} := by
      ext ω
      simp only [Gins, G, f_scale, Set.mem_ofPred_eq]
      rw [centeredPath_scale_smul μ (ha_pos k).ne' (hr_pos k).ne' (ω.2)]
    rw [hset]

  have herr_FG : ∀ ε > 0, Tendsto (fun k => (P k : Measure (Ω k)).real
      {ω | ε < dist (F k ω) (G k ω)}) atTop (𝓝 0) := by
    intro ε hε
    have h1 := herr_ins (ε / 2) (half_pos hε)
    have h2 := herr_scale (ε / 2) (half_pos hε)
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine squeeze_zero' (Filter.Eventually.of_forall fun k => measureReal_nonneg) ?_ hsum
    filter_upwards with k
    have hsubset : {ω : Ω k | ε < dist (F k ω) (G k ω)} ⊆
        {ω : Ω k | ε / 2 < dist (F k ω) (Gins k ω)} ∪
          {ω : Ω k | ε / 2 < dist (Gins k ω) (G k ω)} := by
      intro ω hω
      change ε < dist (F k ω) (G k ω) at hω
      by_cases h1' : ε / 2 < dist (F k ω) (Gins k ω)
      · exact Or.inl h1'
      · refine Or.inr ?_
        change ε / 2 < dist (Gins k ω) (G k ω)
        have htri : dist (F k ω) (G k ω) ≤
            dist (F k ω) (Gins k ω) + dist (Gins k ω) (G k ω) :=
          dist_triangle _ _ _
        have hle1 : dist (F k ω) (Gins k ω) ≤ ε / 2 := le_of_not_gt h1'
        linarith
    calc
      (P k : Measure (Ω k)).real {ω | ε < dist (F k ω) (G k ω)}
          ≤ (P k : Measure (Ω k)).real
              ({ω : Ω k | ε / 2 < dist (F k ω) (Gins k ω)} ∪
                {ω : Ω k | ε / 2 < dist (Gins k ω) (G k ω)}) :=
            measureReal_mono hsubset (measure_ne_top _ _)
      _ ≤ (P k : Measure (Ω k)).real {ω : Ω k | ε / 2 < dist (F k ω) (Gins k ω)} +
            (P k : Measure (Ω k)).real {ω : Ω k | ε / 2 < dist (Gins k ω) (G k ω)} :=
            measureReal_union_le _ _

  have hlimProd := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    P hF_meas hG_meas herr_FG
    (by
      have hG_eq (k : ℕ) : ProbabilityMeasure.map (P k) (G k) = ProbabilityMeasure.map (Q k) (addLinear (-ϑ)) := by
        apply ProbabilityMeasure.toMeasure_injective
        have hmap_meas : (P k : Measure (Ω k)).map (f_scale k) = (Q k : Measure (D 1 ℝ)) :=
          congrArg ProbabilityMeasure.toMeasure (hmap_f k)
        calc
          ((P k : Measure (Ω k)).map (fun ω => addLinear (-ϑ) (f_scale k ω)))
              = ((P k : Measure (Ω k)).map ((addLinear (-ϑ)) ∘ f_scale k)) := rfl
          _ = (((P k : Measure (Ω k)).map (f_scale k)).map (addLinear (-ϑ))) := by
                rw [← Measure.map_map (continuous_addLinear (-ϑ)).measurable Measurable.of_discrete]
          _ = ((Q k : Measure (D 1 ℝ)).map (addLinear (-ϑ))) := by rw [hmap_meas]
      have hlimQ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Q
        (stableBridgeAtLaw α ϑ) hQ (continuous_addLinear (-ϑ))
      refine hlimQ.congr' ?_
      filter_upwards with k
      exact (hG_eq k).symm)

  have hmapF (k : ℕ) : ProbabilityMeasure.map (P k) (F k) =
      ProbabilityMeasure.map
        (⟨bicondBridgeWordLaw ν (N' k) (K' k), cond_isProbabilityMeasure (hpos (k + K0))⟩ :
          ProbabilityMeasure (Fin (N' k + 1) → ℤ))
        (bridgePath (N' k) (r k)) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((P k : Measure (Ω k)).map (fun ω =>
        bridgePath (N' k) (r k) (insertNegative (l := l k) ω.1 ω.2))) =
      (bicondBridgeWordLaw ν (N' k) (K' k)).map (bridgePath (N' k) (r k))
    have hfac_k := hfactor k
    rw [hfac_k]
    rw [Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete)]
    rfl
  have hlim_shifted : Tendsto (fun k =>
      ProbabilityMeasure.map
        (⟨bicondBridgeWordLaw ν (N' k) (K' k), cond_isProbabilityMeasure (hpos (k + K0))⟩ :
          ProbabilityMeasure (Fin (N' k + 1) → ℤ))
        (bridgePath (N' k) (r k)))
      atTop (𝓝 (stableDriftBridgeLaw α ϑ)) := by
    refine hlimProd.congr' ?_
    filter_upwards with k
    exact hmapF k
  have hgoal_shift : Tendsto (fun k =>
      ProbabilityMeasure.map
        (⟨bicondBridgeWordLaw ν (N (k + K0)) (K (k + K0)),
          cond_isProbabilityMeasure (hpos (k + K0))⟩ :
          ProbabilityMeasure (Fin (N (k + K0) + 1) → ℤ))
        (bridgePath (N (k + K0)) (cor31Scale α c (N (k + K0)))))
      atTop (𝓝 (stableDriftBridgeLaw α ϑ)) := by
    simpa only [N', K', r] using hlim_shifted
  exact (tendsto_add_atTop_iff_nat K0).mp hgoal_shift

end Cor31

end LevyMaps
