module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Statements.JointLimit
public import LevyMaps.Proofs.Theorem23.RadialLimit
public import LevyMaps.Proofs.Theorem23.SampledPairs
public import LevyMaps.Proofs.Theorem12.TreeCodeLimit
public import LevyMaps.Proofs.Theorem12.LeafClock
public import LevyMaps.Proofs.Theorem12.RotatedPaths
public import LevyMaps.Proofs.Theorem12.MapCodeLaw
public import BGW.MetricMeasure.GHPSeparability

/-!
# The joint limits of the maps
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical BoundedContinuousFunction

private noncomputable def jointLimitsCornerD : TreeCode → ℕ → ℕ → ℕ :=
  Classical.choose exists_cornerDist_treeCode

private lemma jointLimitsCornerD_spec (t : TreeCode) (ht : 2 ≤ t.size) :
    t.IsCornerDist (jointLimitsCornerD t) :=
  (Classical.choose_spec exists_cornerDist_treeCode).1 t ht

private lemma jointLimitsCornerD_map (n : ℕ) (m : PointedMap n) :
    jointLimitsCornerD m.treeCode = m.cornerDist :=
  (Classical.choose_spec exists_cornerDist_treeCode).2 n m

private noncomputable def jointLimitsTreeObs (M : ℕ) (r : ℝ) (t : TreeCode) : MapCode :=
  ((wordPath M r t.word, gridPath M fun i => (t.label i : ℝ) / √(2 * r)),
    gridMatrix M fun i l => (jointLimitsCornerD t i l : ℝ) / √(2 * r))

private lemma jointLimitsTreeObs_treeCode {n : ℕ} (r : ℝ) (m : PointedMap n) :
    jointLimitsTreeObs (n + 1) r m.treeCode = PointedMap.code r m := by
  unfold jointLimitsTreeObs PointedMap.code
  rw [jointLimitsCornerD_map]

private noncomputable def jointLimitsClock (M : ℕ) (k : ℕ → ℕ) : ℝ :=
  if zeroCount k M = 0 then 0
  else (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one fun b =>
    |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|

private noncomputable def jointLimitsInvZero (M : ℕ) (k : ℕ → ℕ) : ℝ :=
  1 / (1 + (zeroCount k M : ℝ))

private lemma jointLimitsClock_nonneg (M : ℕ) (k : ℕ → ℕ) :
    0 ≤ jointLimitsClock M k := by
  unfold jointLimitsClock
  split_ifs with h
  · exact le_rfl
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun b => |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) -
        (b : ℝ) / (M : ℝ)|) (Finset.mem_range.mpr (Nat.succ_pos M)))

private lemma jointLimitsInvZero_nonneg (M : ℕ) (k : ℕ → ℕ) :
    0 ≤ jointLimitsInvZero M k := by
  unfold jointLimitsInvZero
  positivity

private lemma jointLimitsClock_gt_imp (M : ℕ) (k : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε)
    (h : ε < jointLimitsClock M k) :
    ∃ b ≤ M, ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)| := by
  by_contra hno
  have hle : ∀ b ∈ Finset.range (M + 1),
      |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)| ≤ ε := by
    intro b hb
    by_contra hb'
    exact hno ⟨b, Nat.le_of_lt_succ (Finset.mem_range.mp hb), lt_of_not_ge hb'⟩
  have hsup : jointLimitsClock M k ≤ ε := by
    unfold jointLimitsClock
    split_ifs with hz
    · linarith
    · exact Finset.sup'_le _ _ hle
  linarith

private lemma jointLimitsInvZero_gt_imp (M : ℕ) (k : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε)
    (h : ε < jointLimitsInvZero M k) :
    zeroCount k M ≤ ⌈1 / ε⌉₊ := by
  unfold jointLimitsInvZero at h
  have hpos : (0 : ℝ) < 1 + (zeroCount k M : ℝ) := by positivity
  have hmul : ε * (1 + (zeroCount k M : ℝ)) < 1 := by
    rwa [lt_div_iff₀ hpos] at h
  have hlt : (zeroCount k M : ℝ) < 1 / ε := by
    rw [lt_div_iff₀ hε]
    nlinarith
  have hceil : (1 / ε) ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hle : (zeroCount k M : ℝ) ≤ (⌈1 / ε⌉₊ : ℝ) := by linarith
  exact_mod_cast hle

private def jointLimitsBadWordSet (M K : ℕ) (ε : ℝ) : Set (ℕ → ℕ) :=
  {k | zeroCount k M ≤ K ∨ ∃ b ≤ M,
    ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|}

private lemma jointLimits_measurable_zeroCount (b : ℕ) :
    Measurable (fun k : ℕ → ℕ => zeroCount k b) := by
  have hsum : (fun k : ℕ → ℕ => zeroCount k b) =
      fun k => ∑ i ∈ Finset.range b, if k i = 0 then (1 : ℕ) else 0 := by
    funext k
    unfold zeroCount
    rw [Finset.card_filter]
  rw [hsum]
  apply Finset.measurable_fun_sum
  intro i _
  exact (Measurable.of_discrete (f := fun z : ℕ => if z = 0 then (1 : ℕ) else 0)).comp
    (measurable_pi_apply i)

private lemma jointLimits_measurable_badWordSet (M K : ℕ) (ε : ℝ) :
    MeasurableSet (jointLimitsBadWordSet M K ε) := by
  have hzM : Measurable (fun k : ℕ → ℕ => (zeroCount k M : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp
      (jointLimits_measurable_zeroCount M)
  have h1 : MeasurableSet {k : ℕ → ℕ | zeroCount k M ≤ K} := by
    change MeasurableSet ((fun k : ℕ → ℕ => zeroCount k M) ⁻¹' {n : ℕ | n ≤ K})
    exact (jointLimits_measurable_zeroCount M) MeasurableSet.of_discrete
  have h2 : MeasurableSet {k : ℕ → ℕ | ∃ b ≤ M,
      ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
    have hfin : ∀ b : ℕ, MeasurableSet {k : ℕ → ℕ |
        ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
      intro b
      have hb : Measurable (fun k : ℕ → ℕ => (zeroCount k b : ℝ)) :=
        (Measurable.of_discrete (f := fun n : ℕ => (n : ℝ))).comp
          (jointLimits_measurable_zeroCount b)
      have hfun : Measurable (fun k : ℕ → ℕ =>
          (zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)) :=
        (hb.div hzM).sub measurable_const
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp hfun)
    have hset : {k : ℕ → ℕ | ∃ b ≤ M,
        ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} =
        ⋃ b ∈ Finset.range (M + 1), {k : ℕ → ℕ |
          ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨b, hb, h⟩
        exact ⟨b, Finset.mem_range.mpr (Nat.lt_succ_of_le hb), h⟩
      · rintro ⟨b, hb, h⟩
        exact ⟨b, Nat.le_of_lt_succ (Finset.mem_range.mp hb), h⟩
    rw [hset]
    exact Finset.measurableSet_biUnion _ (fun b _ => hfin b)
  have hset : jointLimitsBadWordSet M K ε =
      {k : ℕ → ℕ | zeroCount k M ≤ K} ∪ {k : ℕ → ℕ | ∃ b ≤ M,
        ε < |(zeroCount k b : ℝ) / (zeroCount k M : ℝ) - (b : ℝ) / (M : ℝ)|} := by
    ext k; simp [jointLimitsBadWordSet]
  rw [hset]
  exact h1.union h2

private lemma jointLimits_lift_fst_law {C S : Type*} [MeasurableSpace C] [MeasurableSpace S]
    {P : ℕ → ProbabilityMeasure C} {g : ℕ → C → S}
    (hg : ∀ k, Measurable (g k))
    (K : ℕ → unitInterval → C) (X : ℕ → unitInterval → S)
    (hKmeas : ∀ k, Measurable (K k)) (hXmeas : ∀ k, Measurable (X k))
    (hLaw : ∀ k, Measure.map (fun ω => (K k ω, X k ω)) (volume : Measure unitInterval) =
        Measure.map (fun c => (c, g k c)) (P k : Measure C)) :
    ∀ k, Measure.map (K k) (volume : Measure unitInterval) = (P k : Measure C) := by
  intro k
  have h := congrArg (fun μ : Measure (C × S) => μ.map Prod.fst) (hLaw k)
  have hleft : (Measure.map (fun ω => (K k ω, X k ω)) (volume : Measure unitInterval)).map Prod.fst =
      Measure.map (K k) (volume : Measure unitInterval) := by
    rw [Measure.map_map measurable_fst ((hKmeas k).prodMk (hXmeas k))]
    rfl
  have hright : (Measure.map (fun c : C => (c, g k c)) (P k : Measure C) :
        Measure (C × S)).map Prod.fst = (P k : Measure C) := by
    have hf : Measurable (fun c : C => (c, g k c)) := measurable_id.prodMk (hg k)
    rw [Measure.map_map measurable_fst hf]
    have hid : (Prod.fst ∘ fun c : C => (c, g k c)) = id := by funext c; rfl
    rw [hid, Measure.map_id]
  exact hleft.symm.trans (h.trans hright)

private lemma jointLimits_polishSpace_MapCode : PolishSpace MapCode :=
  letI : TopologicalSpace.SeparableSpace MapCode := inferInstance
  letI : TopologicalSpace.IsCompletelyMetrizableSpace MapCode := inferInstance
  inferInstance

private lemma jointLimits_tendstoInMeasure_zero {f : ℕ → unitInterval → ℝ}
    (h0 : ∀ k ω, 0 ≤ f k ω)
    (hbound : ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ k in atTop,
      volume {ω | ε < f k ω} ≤ ENNReal.ofReal η) :
    TendstoInMeasure (volume : Measure unitInterval) f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hdiff : Tendsto (fun k => (volume : Measure unitInterval).real
      {ω | ε / 2 < f k ω}) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hη : 0 < δ / 2 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hbound (ε / 2) (δ / 2) (by positivity) hη)
    refine ⟨N, fun k hk => ?_⟩
    have hb := hN k hk
    have hreal : (volume : Measure unitInterval).real {ω | ε / 2 < f k ω} ≤ δ / 2 := by
      calc
        (volume : Measure unitInterval).real {ω | ε / 2 < f k ω}
            ≤ (ENNReal.ofReal (δ / 2)).toReal :=
              ENNReal.toReal_mono (by simp) hb
        _ = δ / 2 := ENNReal.toReal_ofReal (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    linarith
  refine squeeze_zero (fun k => measureReal_nonneg) (fun k => ?_) hdiff
  refine measureReal_mono ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hdist : dist (f k ω) 0 = f k ω := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 k ω)]
  rw [hdist] at hω
  linarith

private lemma jointLimits_mapDistCirc_comm (z : C(I, ℝ)) (s t : I) :
    mapDistCirc z s t = mapDistCirc z t s := by
  simp [mapDistCirc, uIcc_comm, min_comm, max_comm, add_comm]

private lemma jointLimits_continuous_constContinuousMap :
    Continuous (fun a : ℝ => ContinuousMap.const I a) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun b hb => ?_⟩
  have hle : dist (ContinuousMap.const I b) (ContinuousMap.const I a) ≤ dist b a := by
    rw [ContinuousMap.dist_le dist_nonneg]
    intro t
    simp [Real.dist_eq]
  exact lt_of_le_of_lt hle hb

private lemma jointLimits_continuous_labelsAboveMin :
    Continuous (labelsAboveMin : C(I, ℝ) → C(I, ℝ)) := by
  have hinf : Continuous (fun z : C(I, ℝ) => sInf (Set.range z)) := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun z w => ?_).continuous
    rw [Real.dist_eq]
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have hzmem : sInf (Set.range z) ∈ Set.range z :=
        (isCompact_range z.continuous).sInf_mem ⟨z 0, 0, rfl⟩
      have hwmem : sInf (Set.range w) ∈ Set.range w :=
        (isCompact_range w.continuous).sInf_mem ⟨w 0, 0, rfl⟩
      obtain ⟨tz, htz⟩ := hzmem
      obtain ⟨tw, htw⟩ := hwmem
      have hminz : z tz ≤ z tw := by
        rw [htz]
        exact csInf_le (isCompact_range z.continuous).bddBelow ⟨tw, rfl⟩
      calc
        sInf (Set.range z) - sInf (Set.range w) = z tz - w tw := by rw [htz, htw]
        _ ≤ z tw - w tw := by linarith
        _ ≤ |z tw - w tw| := le_abs_self _
        _ = dist (z tw) (w tw) := (Real.dist_eq _ _).symm
        _ ≤ dist z w := ContinuousMap.dist_apply_le_dist tw
        _ = (1 : ℝ) * dist z w := by simp
    · have hzmem : sInf (Set.range w) ∈ Set.range w :=
        (isCompact_range w.continuous).sInf_mem ⟨w 0, 0, rfl⟩
      have hwmem : sInf (Set.range z) ∈ Set.range z :=
        (isCompact_range z.continuous).sInf_mem ⟨z 0, 0, rfl⟩
      obtain ⟨tw, htw⟩ := hzmem
      obtain ⟨tz, htz⟩ := hwmem
      have hminw : w tw ≤ w tz := by
        rw [htw]
        exact csInf_le (isCompact_range w.continuous).bddBelow ⟨tz, rfl⟩
      calc
        sInf (Set.range w) - sInf (Set.range z) = w tw - z tz := by rw [htw, htz]
        _ ≤ w tz - z tz := by linarith
        _ ≤ |w tz - z tz| := le_abs_self _
        _ = |z tz - w tz| := abs_sub_comm _ _
        _ = dist (z tz) (w tz) := (Real.dist_eq _ _).symm
        _ ≤ dist z w := ContinuousMap.dist_apply_le_dist tz
        _ = (1 : ℝ) * dist z w := by simp
  unfold labelsAboveMin
  exact Continuous.sub continuous_id (jointLimits_continuous_constContinuousMap.comp hinf)

private lemma jointLimits_ae_bound_mapDistCirc {Λ : ProbabilityMeasure MapCode}
    (hx : ∀ᵐ p ∂(Λ : Measure MapCode), p.2 ∈ pseudometricCodes ∧
        (∀ s t : I, s ≤ t → p.2 (s, t) ≤ p.1.2 s + p.1.2 t -
          2 * max (sInf (p.1.2 '' Icc s t)) (sInf (p.1.2 '' (Iic s ∪ Ici t)))) ∧
        Separates p.1.1 p.1.2 fun s t => p.2 (s, t)) :
    ∀ᵐ p ∂(Λ : Measure MapCode), p.2 ∈ pseudometricCodes ∧
      ∀ s t : I, p.2 (s, t) ≤ mapDistCirc p.1.2 s t := by
  filter_upwards [hx] with p hp
  refine ⟨hp.1, fun s t => ?_⟩
  rcases le_total s t with hst | hts
  · have h := hp.2.1 s t hst
    simpa [mapDistCirc, uIcc_of_le hst, min_eq_left hst, max_eq_right hst] using h
  · have hsymm : p.2 (s, t) = p.2 (t, s) := hp.1.2.1 s t
    have h := hp.2.1 t s hts
    rw [hsymm, jointLimits_mapDistCirc_comm]
    simpa [mapDistCirc, uIcc_of_le hts, min_eq_left hts, max_eq_right hts] using h

private lemma jointLimits_tendsto_nat_of_tendsto_one_div_add {a : ℕ → ℕ}
    (h : Tendsto (fun n => (1 : ℝ) / (1 + (a n : ℝ))) atTop (𝓝 0)) :
    Tendsto a atTop atTop := by
  rw [tendsto_atTop]
  intro K
  have hK : (0 : ℝ) < 1 / ((K : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) (1 / ((K : ℝ) + 1)) hK
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero] at hlt
  have hpos : (0 : ℝ) < 1 + (a n : ℝ) := by positivity
  have hposK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hlt' : (1 : ℝ) / (1 + (a n : ℝ)) < 1 / ((K : ℝ) + 1) := by
    rwa [abs_of_pos (div_pos one_pos hpos)] at hlt
  have hlt2 : (K : ℝ) + 1 < 1 + (a n : ℝ) := by
    rw [one_div_lt_one_div hpos hposK] at hlt'
    simpa using hlt'
  have : (K : ℝ) < (a n : ℝ) := by linarith
  exact_mod_cast le_of_lt this

section DiscreteMaps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
  {N : ℕ → ℕ} {μ : ∀ k, Measure (PointedMap (N k))} [∀ k, IsProbabilityMeasure (μ k)]
  {r : ℕ → ℝ}

private lemma jointLimits_mapTwoPointIdentity (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {φ : ℕ → ℕ} {Λ : ProbabilityMeasure MapCode} (hΛ : IsJointMapLimit μ r φ Λ) :
    MapTwoPointIdentity Λ := by
  classical
  have hfin := finiteMapLaws_tendsto hT hX hint hQ hN hμ hr hr' hB hΛ
  let law : Measure (MapCode × (I × I)) :=
    (Λ : Measure MapCode).prod ((volume : Measure I).prod volume)
  have hsecond : ∀ F : ℝ →ᵇ ℝ,
      Tendsto (fun j => ∫ x, F x ∂finiteMapPointLaw (μ (φ j)) (r (φ j))) atTop
        (𝓝 (∫ p : MapCode × (I × I), F (labelsAboveMin p.1.1.2 p.2.1) ∂law)) := by
    intro F
    have hEq : (∫ p : MapCode × (I × I), F (labelsAboveMin p.1.1.2 p.2.1) ∂law) =
        ∫ p : MapCode × I, F (labelsAboveMin p.1.1.2 p.2) ∂
          ((Λ : Measure MapCode).prod (volume : Measure I)) := by
      let g2 : MapCode × (I × I) → MapCode × I := Prod.map id Prod.fst
      have hg2 : Continuous g2 := continuous_id.prodMap continuous_fst
      have htarget : law.map g2 = (Λ : Measure MapCode).prod (volume : Measure I) := by
        dsimp [law]
        rw [← Measure.map_prod_map]
        · simp
        · exact measurable_id
        · exact measurable_fst
      have hpair : Continuous (fun q : MapCode × I =>
          (labelsAboveMin q.1.1.2, q.2)) :=
        (jointLimits_continuous_labelsAboveMin.comp
          (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk continuous_snd
      have hcont : Continuous (fun q : MapCode × I => F (labelsAboveMin q.1.1.2 q.2)) :=
        F.continuous.comp (continuous_eval.comp hpair)
      calc
        (∫ p : MapCode × (I × I), F (labelsAboveMin p.1.1.2 p.2.1) ∂law)
            = ∫ p : MapCode × (I × I),
                (fun q : MapCode × I => F (labelsAboveMin q.1.1.2 q.2)) (g2 p) ∂law := rfl
        _ = ∫ q : MapCode × I, F (labelsAboveMin q.1.1.2 q.2) ∂(law.map g2) :=
              (integral_map hg2.measurable.aemeasurable hcont.aestronglyMeasurable).symm
        _ = ∫ p : MapCode × I, F (labelsAboveMin p.1.1.2 p.2) ∂
              ((Λ : Measure MapCode).prod (volume : Measure I)) := by rw [htarget]
    rw [hEq]
    exact hfin.2 F
  let fpair : MapCode × (I × I) → ℝ := fun p => p.1.2 p.2
  let fpoint : MapCode × (I × I) → ℝ := fun p => labelsAboveMin p.1.1.2 p.2.1
  have hfpair : Continuous fpair := by
    have hpair : Continuous (fun p : MapCode × (I × I) => (p.1.2, p.2)) :=
      (continuous_snd.comp continuous_fst).prodMk continuous_snd
    exact continuous_eval.comp hpair
  have hfpoint : Continuous fpoint := by
    have hpair : Continuous (fun p : MapCode × (I × I) =>
        (labelsAboveMin p.1.1.2, p.2.1)) :=
      (jointLimits_continuous_labelsAboveMin.comp
        (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
        (continuous_fst.comp continuous_snd)
    exact continuous_eval.comp hpair
  have hmap_eq : law.map fpair = law.map fpoint := by
    apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    rw [integral_map hfpair.measurable.aemeasurable F.continuous.aestronglyMeasurable,
      integral_map hfpoint.measurable.aemeasurable F.continuous.aestronglyMeasurable]
    have hpair_pt : (fun j => ∫ x, F x ∂finiteMapPairLaw (μ (φ j)) (r (φ j))) =
        fun j => ∫ x, F x ∂finiteMapPointLaw (μ (φ j)) (r (φ j)) := by
      funext j
      rw [finiteMapPairLaw_eq_pointLaw (μ (φ j)) (hμ (φ j)) (r (φ j))]
    have hsecond_pair : Tendsto
        (fun j => ∫ x, F x ∂finiteMapPairLaw (μ (φ j)) (r (φ j))) atTop
        (𝓝 (∫ p : MapCode × (I × I), F (labelsAboveMin p.1.1.2 p.2.1) ∂law)) := by
      rw [hpair_pt]
      exact hsecond F
    exact tendsto_nhds_unique (hfin.1 F) hsecond_pair
  exact ⟨hfpair.measurable.aemeasurable, hfpoint.measurable.aemeasurable, hmap_eq⟩

private lemma jointLimitsTreeCodeSpace_eq_rescaled {m K : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (hr : 0 < r) (T : LabelledMobileCell m K) (ε : Bool) :
    TreeCode.space r ⟨T.1, ε⟩ =
      MeasuredGHSpace.scale (√(2 * r))⁻¹
        (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos hr)))
        (mapSpace (bdgjsMap hm T ε).1) := by
  obtain ⟨L, hsize, hK⟩ := T
  subst m
  subst K
  have hcond : 2 ≤ (⟨L, ε⟩ : TreeCode).tree.tree.size ∧ 0 < r := ⟨hm, hr⟩
  simp only [TreeCode.space, dite_eq_left hcond]

private lemma jointLimitsTreeCodeSpace_eq {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (m : PointedMap n) :
    TreeCode.space r m.treeCode =
      MeasuredGHSpace.scale (√(2 * r))⁻¹
        (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos hr))) (mapSpace m) := by
  let hN : 2 ≤ n + 1 := Nat.succ_le_succ hn
  let M := m.cell
  let T := bdgjsTree hN M
  let ε := bdgjsSign hN M
  have hcode : m.treeCode = ⟨T.1, ε⟩ := rfl
  have hMT : bdgjsMap hN T ε = M := bdgjsMap_bdgjsTree hN M
  rw [hcode, jointLimitsTreeCodeSpace_eq_rescaled hN hr T ε, hMT]
  rfl

private abbrev jointLimitsTriple := MapCode × C(I, ℝ) × MeasuredGHSpace.{0}

private noncomputable instance jointLimitsTopProbabilityMeasureProduct :
    TopologicalSpace (ProbabilityMeasure jointLimitsTriple) :=
  (ProbabilityMeasure.instTopologicalSpace : TopologicalSpace (ProbabilityMeasure jointLimitsTriple))

private lemma jointLimits_one_le_pointedMap {n : ℕ} (μ : Measure (PointedMap n))
    [IsProbabilityMeasure μ] : 1 ≤ n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  have hempty : (Set.univ : Set (PointedMap 0)) = ∅ := by
    ext m
    exact ⟨fun _ => by have := m.one_le_edges; omega, fun h => h.elim⟩
  have h1 : μ (Set.univ : Set (PointedMap 0)) = 1 := measure_univ
  rw [hempty, measure_empty] at h1
  exact zero_ne_one h1

private lemma jointLimits_clock_setup (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hNtop : Tendsto N atTop atTop) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    ∃ (ν : ∀ k, Measure (Fin (N k + 1) → ℕ)),
      (∀ k, IsProbabilityMeasure (ν k)) ∧
      (∀ k, ∀ᵐ x ∂ν k, ∑ i, x i + 1 = N k + 1) ∧
      (∀ k, (μ k).map (fun m => (m.treeCode.word, m.treeCode.label)) =
        (labelledWordLaw (ν k) minIndex).map
          (fun w => (rotatedWord minIndex w.1, fun i => if i < N k + 1 then w.2 i else 0))) ∧
      (∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ k in atTop,
        ((μ k).map PointedMap.treeCode) {t : TreeCode |
          ε < jointLimitsClock (N k + 1) t.word} ≤ ENNReal.ofReal η) ∧
      (∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ k in atTop,
        ((μ k).map PointedMap.treeCode) {t : TreeCode |
          ε < jointLimitsInvZero (N k + 1) t.word} ≤ ENNReal.ofReal η) := by
  classical
  have hNge1 : ∀ k, 1 ≤ N k := fun k => jointLimits_one_le_pointedMap (μ k)
  have hMtop : Tendsto (fun k => N k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ (N k)) hNtop
  have htree : ∀ k : ℕ, ∃ ν : Measure (Fin (N k + 1) → ℕ),
      IsProbabilityMeasure ν ∧
      (∀ᵐ x ∂ν, ∑ i, x i + 1 = N k + 1) ∧
      (∀ rr : ℝ, (bridgePathLaw (μ k) rr : Measure _) =
        (arrangedLaw ν).map fun ω => bridgePath (N k) rr fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) ∧
      ((μ k).map (fun m => (m.treeCode.word, m.treeCode.label)) =
        (labelledWordLaw ν minIndex).map
          (fun w => (rotatedWord minIndex w.1, fun i => if i < N k + 1 then w.2 i else 0))) := by
    intro k
    obtain ⟨ν, hνprob, hsum, hbridge, -, hjoint, -⟩ :=
      DependsOnFaceDegrees.exists_law_treeCode (hNge1 k) (μ k) (hμ k)
    exact ⟨ν, hνprob, hsum, hbridge, hjoint⟩
  choose ν hνprob hsum hbridge hjoint using htree
  refine (letI : ∀ k, IsProbabilityMeasure (ν k) := hνprob
    ?_)
  have hdist_bridge : TendstoInDistribution
      (fun k (ω : (Fin (N k + 1) → ℕ) × Equiv.Perm (Fin (N k + 1))) =>
        bridgePath (N k) (r k) (fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1))
      atTop (fun f : D 1 ℝ => f) (fun k => arrangedLaw (ν k)) (Q : Measure (D 1 ℝ)) := by
    refine ⟨fun k => (measurable_of_countable _).aemeasurable, measurable_id.aemeasurable, ?_⟩
    have hcongr : (fun k => bridgePathLaw (μ k) (r k)) = fun k =>
        (⟨(arrangedLaw (ν k)).map (fun ω => bridgePath (N k) (r k)
          (fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)), inferInstance⟩ :
          ProbabilityMeasure (D 1 ℝ)) := by
      funext k
      apply ProbabilityMeasure.toMeasure_injective
      simpa only [ProbabilityMeasure.coe_mk] using hbridge k (r k)
    rw [hcongr] at hB
    have hQmap : (⟨(Q : Measure (D 1 ℝ)).map (fun f : D 1 ℝ => f), inferInstance⟩ :
        ProbabilityMeasure (D 1 ℝ)) = Q := by
      apply ProbabilityMeasure.toMeasure_injective
      simp
    rw [hQmap]
    exact hB
  have h_arr := (IsBridgeLaw.tendstoInDistribution_rotatedPaths hT hX hint hQ hNtop
    hr hr' hsum hdist_bridge).1
  have hQne : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ∃ t : I, f t ≠ 0 := by
    filter_upwards [IsBridgeLaw.ae_unique_minimum hT hX hint hQ] with f hf
    obtain ⟨huniq, ⟨hpos, -⟩, -⟩ := hf
    by_contra h
    have hz : ∀ t : I, f t = 0 := by
      intro t
      exact not_not.mp (not_exists.mp h t)
    have hinf : (⨅ s : I, f s) = 0 := by
      have hzero' : (fun s : I => f s) = fun _ => (0 : ℝ) := funext hz
      rw [hzero']
      simp
    let t0 : I := ⟨0, le_rfl, zero_le_one⟩
    have hleft0 : Function.leftLim f t0 = f t0 := by
      apply leftLim_eq_of_isBot
      intro u
      change (t0 : ℝ) ≤ (u : ℝ)
      exact u.2.1
    have hmin0 : min (Function.leftLim f t0) (f t0) = ⨅ s, f s := by
      rw [hleft0, hinf]
      simp [hz t0]
    have ht0 := huniq t0 hmin0
    have hval : (vervaatTime f : ℝ) = 0 := by
      have := congrArg (fun x : I => (x : ℝ)) ht0
      simpa [t0] using this.symm
    linarith
  have hfst (k : ℕ) : (labelledWordLaw (ν k) minIndex).map Prod.fst = arrangedLaw (ν k) := by
    change (((arrangedLaw (ν k)) ⊗ₘ labelKernel minIndex)).map Prod.fst = arrangedLaw (ν k)
    exact Measure.fst_compProd _ _
  have hwordlaw (k : ℕ) : ((μ k).map PointedMap.treeCode).map (fun t : TreeCode => t.word) =
      (arrangedLaw (ν k)).map (fun ω => rotatedWord minIndex ω) := by
    have h1 : ((μ k).map PointedMap.treeCode).map (fun t : TreeCode => (t.word, t.label)) =
        (μ k).map (fun m : PointedMap (N k) => (m.treeCode.word, m.treeCode.label)) := by
      rw [Measure.map_map (fun _ _ => MeasurableSpace.measurableSet_top) Measurable.of_discrete]
      rfl
    have h2 : ((labelledWordLaw (ν k) minIndex).map
          (fun w : (((Fin (N k + 1) → ℕ) × Equiv.Perm (Fin (N k + 1))) × (ℕ → ℤ)) =>
            (rotatedWord minIndex w.1, fun i => if i < N k + 1 then w.2 i else 0))).map Prod.fst =
        (arrangedLaw (ν k)).map (fun ω => rotatedWord minIndex ω) := by
      have hrot : Measurable (fun ω : (Fin (N k + 1) → ℕ) ×
          Equiv.Perm (Fin (N k + 1)) => rotatedWord minIndex ω) := measurable_of_countable _
      have htrunc : Measurable (fun L : ℕ → ℤ => fun i => if i < N k + 1 then L i else 0) := by
        apply measurable_pi_iff.mpr
        intro i
        by_cases hi : i < N k + 1
        · simpa [hi] using (measurable_pi_apply i : Measurable (fun L : ℕ → ℤ => L i))
        · simp [hi]
      have hpair : Measurable (fun w : (((Fin (N k + 1) → ℕ) ×
          Equiv.Perm (Fin (N k + 1))) × (ℕ → ℤ)) =>
            (rotatedWord minIndex w.1, fun i => if i < N k + 1 then w.2 i else 0)) :=
        (hrot.comp measurable_fst).prodMk (htrunc.comp measurable_snd)
      calc
        ((labelledWordLaw (ν k) minIndex).map
            (fun w : (((Fin (N k + 1) → ℕ) × Equiv.Perm (Fin (N k + 1))) × (ℕ → ℤ)) =>
              (rotatedWord minIndex w.1, fun i => if i < N k + 1 then w.2 i else 0))).map Prod.fst
            = (labelledWordLaw (ν k) minIndex).map (fun w => rotatedWord minIndex w.1) := by
              rw [Measure.map_map measurable_fst hpair]
              rfl
        _ = ((labelledWordLaw (ν k) minIndex).map Prod.fst).map
              (fun ω => rotatedWord minIndex ω) := by
              rw [Measure.map_map hrot measurable_fst]
              rfl
        _ = (arrangedLaw (ν k)).map (fun ω => rotatedWord minIndex ω) := by rw [hfst k]
    calc
      ((μ k).map PointedMap.treeCode).map (fun t : TreeCode => t.word)
          = (((μ k).map PointedMap.treeCode).map
              (fun t : TreeCode => (t.word, t.label))).map Prod.fst := by
            rw [Measure.map_map measurable_fst (measurable_of_countable _)]
            rfl
      _ = ((μ k).map (fun m : PointedMap (N k) => (m.treeCode.word, m.treeCode.label))).map Prod.fst := by
            rw [h1]
      _ = ((labelledWordLaw (ν k) minIndex).map
            (fun w => (rotatedWord minIndex w.1, fun i => if i < N k + 1 then w.2 i else 0))).map
              Prod.fst := by
            rw [hjoint k]
      _ = (arrangedLaw (ν k)).map (fun ω => rotatedWord minIndex ω) := h2
  have hbadTree (k : ℕ) (K : ℕ) (ε : ℝ) :
      ((μ k).map PointedMap.treeCode)
          {t : TreeCode | t.word ∈ jointLimitsBadWordSet (N k + 1) K ε} =
        (arrangedLaw (ν k))
          {ω | rotatedWord minIndex ω ∈ jointLimitsBadWordSet (N k + 1) K ε} := by
    have hmeas : MeasurableSet (jointLimitsBadWordSet (N k + 1) K ε) :=
      jointLimits_measurable_badWordSet (N k + 1) K ε
    calc
      ((μ k).map PointedMap.treeCode)
          {t : TreeCode | t.word ∈ jointLimitsBadWordSet (N k + 1) K ε}
          = (((μ k).map PointedMap.treeCode).map (fun t : TreeCode => t.word))
              (jointLimitsBadWordSet (N k + 1) K ε) :=
            (Measure.map_apply (measurable_of_countable _) hmeas).symm
      _ = ((arrangedLaw (ν k)).map (fun ω => rotatedWord minIndex ω))
              (jointLimitsBadWordSet (N k + 1) K ε) := by rw [hwordlaw k]
      _ = (arrangedLaw (ν k))
              ((fun ω => rotatedWord minIndex ω) ⁻¹'
                jointLimitsBadWordSet (N k + 1) K ε) :=
            Measure.map_apply (measurable_of_countable _) hmeas
      _ = (arrangedLaw (ν k))
              {ω | rotatedWord minIndex ω ∈ jointLimitsBadWordSet (N k + 1) K ε} := rfl
  have h_clock_prob : ∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ k in atTop,
      ((μ k).map PointedMap.treeCode) {t : TreeCode |
        ε < jointLimitsClock (N k + 1) t.word} ≤ ENNReal.ofReal η := by
    intro ε η hε hη
    have hbad := eventually_measure_zeroCount_le (N := fun k => N k + 1) (r := r) (ν := ν)
      hr' hsum hQne h_arr (fun k => @minIndex (N k + 1)) 0 hε hη
    filter_upwards [hbad] with k hk
    have hk' : (arrangedLaw (ν k))
        {ω | rotatedWord minIndex ω ∈ jointLimitsBadWordSet (N k + 1) 0 ε} ≤
        ENNReal.ofReal η := by
      simpa only [jointLimitsBadWordSet, Set.mem_ofPred_eq] using hk
    calc
      ((μ k).map PointedMap.treeCode) {t : TreeCode |
          ε < jointLimitsClock (N k + 1) t.word}
          ≤ ((μ k).map PointedMap.treeCode) {t : TreeCode |
              t.word ∈ jointLimitsBadWordSet (N k + 1) 0 ε} := by
            refine measure_mono ?_
            intro t ht
            simp only [Set.mem_ofPred_eq] at ht ⊢
            exact Or.inr (jointLimitsClock_gt_imp (N k + 1) t.word hε ht)
      _ = (arrangedLaw (ν k))
            {ω | rotatedWord minIndex ω ∈ jointLimitsBadWordSet (N k + 1) 0 ε} :=
            hbadTree k 0 ε
      _ ≤ ENNReal.ofReal η := hk'
  have h_inv_prob : ∀ (ε η : ℝ), 0 < ε → 0 < η → ∀ᶠ k in atTop,
      ((μ k).map PointedMap.treeCode) {t : TreeCode |
        ε < jointLimitsInvZero (N k + 1) t.word} ≤ ENNReal.ofReal η := by
    intro ε η hε hη
    have hbad := eventually_measure_zeroCount_le (N := fun k => N k + 1) (r := r) (ν := ν)
      hr' hsum hQne h_arr (fun k => @minIndex (N k + 1)) ⌈1 / ε⌉₊ hε hη
    filter_upwards [hbad] with k hk
    have hk' : (arrangedLaw (ν k))
        {ω | rotatedWord minIndex ω ∈ jointLimitsBadWordSet (N k + 1) ⌈1 / ε⌉₊ ε} ≤
        ENNReal.ofReal η := by
      simpa only [jointLimitsBadWordSet, Set.mem_ofPred_eq] using hk
    calc
      ((μ k).map PointedMap.treeCode) {t : TreeCode |
          ε < jointLimitsInvZero (N k + 1) t.word}
          ≤ ((μ k).map PointedMap.treeCode) {t : TreeCode |
              t.word ∈ jointLimitsBadWordSet (N k + 1) ⌈1 / ε⌉₊ ε} := by
            refine measure_mono ?_
            intro t ht
            simp only [Set.mem_ofPred_eq] at ht ⊢
            exact Or.inl (jointLimitsInvZero_gt_imp (N k + 1) t.word hε ht)
      _ = (arrangedLaw (ν k))
            {ω | rotatedWord minIndex ω ∈ jointLimitsBadWordSet (N k + 1) ⌈1 / ε⌉₊ ε} :=
            hbadTree k ⌈1 / ε⌉₊ ε
      _ ≤ ENNReal.ofReal η := hk'
  exact ⟨ν, hνprob, hsum, hjoint, h_clock_prob, h_inv_prob⟩

private lemma jointLimits_subseq_code_map_law (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hNtop : Tendsto N atTop atTop) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {Λ : ProbabilityMeasure MapCode}
    (hlim : Tendsto (fun k => mapCodeLaw (μ k) (r k)) atTop (𝓝 Λ))
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD)
      ((Λ : Measure MapCode).map Prod.fst)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ Tendsto
      (fun i => (⟨(μ (χ i)).map (fun m : PointedMap (N (χ i)) =>
          (m.code (r (χ i)), m.pointDistCode (r (χ i)),
            MeasuredGHSpace.scale (√(2 * r (χ i)))⁻¹
              (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hr (χ i))))) (mapSpace m))),
          inferInstance⟩ : ProbabilityMeasure jointLimitsTriple)) atTop
      (@nhds (ProbabilityMeasure jointLimitsTriple)
        jointLimitsTopProbabilityMeasureProduct
        (Λ.map fun p : MapCode => (p, labelsAboveMin p.1.2, codeSpace p.2) :
          ProbabilityMeasure jointLimitsTriple)) := by
  classical
  obtain ⟨ν, hνprob, hsum, hjoint, hclock_b, hinv_b⟩ :=
    jointLimits_clock_setup hT hX hint hQ hNtop hμ hr hr' hB
  let P : ℕ → ProbabilityMeasure TreeCode := fun k =>
    ⟨(μ k).map PointedMap.treeCode, inferInstance⟩
  let g : ℕ → TreeCode → MapCode := fun k => jointLimitsTreeObs (N k + 1) (r k)
  have hg_meas : ∀ k, Measurable (g k) := fun k => measurable_of_countable _
  have hlaw_eq (k : ℕ) : (P k).map (g k) = mapCodeLaw (μ k) (r k) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((μ k).map PointedMap.treeCode).map (jointLimitsTreeObs (N k + 1) (r k)) =
      (μ k).map (PointedMap.code (r k))
    rw [Measure.map_map (measurable_of_countable _) Measurable.of_discrete]
    apply Measure.map_congr
    filter_upwards with m
    exact jointLimitsTreeObs_treeCode (r k) m
  have hmapCodeLaw : Tendsto (fun k => (P k).map (g k)) atTop (𝓝 Λ) :=
    hlim.congr (fun k => (hlaw_eq k).symm)
  let : PolishSpace MapCode := jointLimits_polishSpace_MapCode
  let : SecondCountableTopology MapCode := jointLimits_polishSpace_MapCode.toSecondCountableTopology
  obtain ⟨K, X, Y, hKmeas, hXmeas, hYmeas, hLaw, hYlaw, hconv⟩ :=
    BGW.Probability.exists_tendsto_ae_observed_lift P g hg_meas Λ hmapCodeLaw
  have hKlaw : ∀ k, Measure.map (K k) (volume : Measure unitInterval) =
      (P k : Measure TreeCode) :=
    jointLimits_lift_fst_law (P := P) (g := g) hg_meas K X hKmeas hXmeas hLaw
  have hclock_inMeasure : TendstoInMeasure (volume : Measure unitInterval)
      (fun k ω => jointLimitsClock (N k + 1) (K k ω).word) atTop (fun _ => 0) := by
    apply jointLimits_tendstoInMeasure_zero
    · intro k ω
      exact jointLimitsClock_nonneg (N k + 1) (K k ω).word
    · intro ε η hε hη
      filter_upwards [hclock_b ε η hε hη] with k hk
      have hset : MeasurableSet {t : TreeCode |
          ε < jointLimitsClock (N k + 1) t.word} := trivial
      rw [show (volume : Measure unitInterval)
            {ω | ε < jointLimitsClock (N k + 1) (K k ω).word} =
          Measure.map (K k) (volume : Measure unitInterval)
            {t : TreeCode | ε < jointLimitsClock (N k + 1) t.word} by
        exact (Measure.map_apply (hKmeas k) hset).symm]
      rw [hKlaw k]
      exact hk
  have hinv_inMeasure : TendstoInMeasure (volume : Measure unitInterval)
      (fun k ω => jointLimitsInvZero (N k + 1) (K k ω).word) atTop (fun _ => 0) := by
    apply jointLimits_tendstoInMeasure_zero
    · intro k ω
      exact jointLimitsInvZero_nonneg (N k + 1) (K k ω).word
    · intro ε η hε hη
      filter_upwards [hinv_b ε η hε hη] with k hk
      have hset : MeasurableSet {t : TreeCode |
          ε < jointLimitsInvZero (N k + 1) t.word} := trivial
      rw [show (volume : Measure unitInterval)
            {ω | ε < jointLimitsInvZero (N k + 1) (K k ω).word} =
          Measure.map (K k) (volume : Measure unitInterval)
            {t : TreeCode | ε < jointLimitsInvZero (N k + 1) t.word} by
        exact (Measure.map_apply (hKmeas k) hset).symm]
      rw [hKlaw k]
      exact hk
  obtain ⟨χ₁, hχ₁, hcl₁⟩ := hclock_inMeasure.exists_seq_tendsto_ae
  obtain ⟨χ₂, hχ₂, hinv₂⟩ := (hinv_inMeasure.comp hχ₁.tendsto_atTop).exists_seq_tendsto_ae
  let χ : ℕ → ℕ := χ₁ ∘ χ₂
  have hχ : StrictMono χ := hχ₁.comp hχ₂
  have hcl_ae : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun i => jointLimitsClock (N (χ i) + 1) (K (χ i) ω).word) atTop (𝓝 0) := by
    filter_upwards [hcl₁] with ω hω
    simpa [χ, Function.comp_def] using hω.comp hχ₂.tendsto_atTop
  have hinv_ae : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun i => jointLimitsInvZero (N (χ i) + 1) (K (χ i) ω).word) atTop (𝓝 0) := by
    simpa [χ, Function.comp_def] using hinv₂
  have hYreg : ∀ᵐ ω ∂(volume : Measure unitInterval), RegularExcursion (Y ω).1.1 := by
    have hΛreg : ∀ᵐ p ∂(Λ : Measure MapCode), RegularExcursion p.1.1 := by
      have h1 : ∀ᵐ p ∂((Λ : Measure MapCode).map Prod.fst), RegularExcursion p.1 :=
        mapLimit_ae_regularExcursion_L hT hX hint hQ hL
      have h2 := ae_of_ae_map measurable_fst.aemeasurable h1
      filter_upwards [h2] with p hp
      simpa only [Prod.fst] using hp
    have h3 := ae_of_ae_map (μ := (volume : Measure unitInterval))
      hYmeas.aemeasurable (p := fun p : MapCode => RegularExcursion p.1.1)
      (by rw [hYlaw]; exact hΛreg)
    filter_upwards [h3] with ω hω
    simpa only [Function.comp_def] using hω
  have hsizeK : ∀ᵐ ω ∂(volume : Measure unitInterval),
      ∀ k, (K k ω).size = N k + 1 := by
    rw [ae_all_iff]
    intro k
    rw [ae_iff]
    change (volume : Measure unitInterval)
        ((K k) ⁻¹' {t : TreeCode | ¬ t.size = N k + 1}) = 0
    have hmeas : MeasurableSet {t : TreeCode | ¬ t.size = N k + 1} := trivial
    rw [← Measure.map_apply (hKmeas k) hmeas, hKlaw k]
    change ((μ k).map PointedMap.treeCode) {t : TreeCode | ¬ t.size = N k + 1} = 0
    rw [Measure.map_apply Measurable.of_discrete hmeas]
    have hempty : (fun m : PointedMap (N k) => m.treeCode) ⁻¹'
        {t : TreeCode | ¬ t.size = N k + 1} = ∅ := by
      ext m
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact m.size_treeCode
    rw [hempty, measure_empty]
  have hconvχ : ∀ᵐ ω ∂(volume : Measure unitInterval),
      (∀ i, X (χ i) ω = g (χ i) (K (χ i) ω)) ∧
        Tendsto (fun i => X (χ i) ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hconv] with ω hω
    exact ⟨fun i => hω.1 (χ i), hω.2.comp hχ.tendsto_atTop⟩
  let Mfun : ℕ → ℕ := fun i => N (χ i) + 1
  let rfun : ℕ → ℝ := fun i => r (χ i)
  have hMtop : Tendsto Mfun atTop atTop :=
    (tendsto_atTop_mono (fun k => Nat.le_succ (N k)) hNtop).comp hχ.tendsto_atTop
  have hrtop : Tendsto rfun atTop atTop := hr'.comp hχ.tendsto_atTop
  let good : Set unitInterval := {ω |
    (∀ i, (K (χ i) ω).size = Mfun i) ∧
    (∀ i, X (χ i) ω = jointLimitsTreeObs (Mfun i) (rfun i) (K (χ i) ω)) ∧
    Tendsto (fun i => X (χ i) ω) atTop (𝓝 (Y ω)) ∧
    Tendsto (fun i => jointLimitsClock (Mfun i) (K (χ i) ω).word) atTop (𝓝 0) ∧
    Tendsto (fun i => jointLimitsInvZero (Mfun i) (K (χ i) ω).word) atTop (𝓝 0) ∧
    RegularExcursion (Y ω).1.1}
  have hgood_ae : ∀ᵐ ω ∂(volume : Measure unitInterval), good ω := by
    filter_upwards [hsizeK, hconvχ, hcl_ae, hinv_ae, hYreg] with ω hs hc hcl hinv hreg
    exact ⟨fun i => hs (χ i), hc.1, hc.2, hcl, hinv, hreg⟩
  have hstep (ω : unitInterval) (hω : good ω) :
      Tendsto (fun i => (jointLimitsTreeObs (Mfun i) (rfun i) (K (χ i) ω),
        labelsAboveMin (jointLimitsTreeObs (Mfun i) (rfun i) (K (χ i) ω)).1.2 +
          ContinuousMap.const I (1 / √(2 * rfun i)),
        TreeCode.space (rfun i) (K (χ i) ω))) atTop
        (𝓝 (Y ω, labelsAboveMin (Y ω).1.2, codeSpace (Y ω).2)) := by
    obtain ⟨hsizeω, hXeq, hXlim, hcllim, hinvlim, hregω⟩ := hω
    let t : ℕ → TreeCode := fun i => K (χ i) ω
    let d : ℕ → ℕ → ℕ → ℕ := fun i => jointLimitsCornerD (t i)
    have hobslim : Tendsto (fun i => jointLimitsTreeObs (Mfun i) (rfun i) (t i)) atTop
        (𝓝 (Y ω)) := by
      refine hXlim.congr (fun i => ?_)
      simpa only [t, Mfun, rfun] using hXeq i
    have hpath : Tendsto (fun i => wordPath (Mfun i) (rfun i) (t i).word) atTop
        (𝓝 (Y ω).1.1) := by
      have hp := ((continuous_fst.comp continuous_fst :
        Continuous (fun p : MapCode => p.1.1)).tendsto (Y ω)).comp hobslim
      simpa only [Function.comp_def, jointLimitsTreeObs] using hp
    have hz : Tendsto (fun i => gridPath (Mfun i) fun k =>
        ((t i).label k : ℝ) / √(2 * rfun i)) atTop (𝓝 (Y ω).1.2) := by
      have hp := ((continuous_snd.comp continuous_fst :
        Continuous (fun p : MapCode => p.1.2)).tendsto (Y ω)).comp hobslim
      simpa only [Function.comp_def, jointLimitsTreeObs] using hp
    have hc : Tendsto (fun i => gridMatrix (Mfun i) fun k l =>
        (d i k l : ℝ) / √(2 * rfun i)) atTop (𝓝 (Y ω).2) := by
      have hp := ((continuous_snd :
        Continuous (fun p : MapCode => p.2)).tendsto (Y ω)).comp hobslim
      simpa only [Function.comp_def, jointLimitsTreeObs, d, t] using hp
    have hzero : Tendsto (fun i => zeroCount (t i).word (Mfun i)) atTop atTop := by
      apply jointLimits_tendsto_nat_of_tendsto_one_div_add
      simpa [jointLimitsInvZero, t] using hinvlim
    have hclock : ∀ ε > 0, ∀ᶠ i in atTop, ∀ b ≤ Mfun i,
        |(zeroCount (t i).word b : ℝ) / (zeroCount (t i).word (Mfun i) : ℝ) -
          (b : ℝ) / (Mfun i : ℝ)| ≤ ε := by
      intro ε hε
      have hcl_abs : Tendsto (fun i => |jointLimitsClock (Mfun i) (t i).word|)
          atTop (𝓝 0) := by
        simpa only [abs_zero] using hcllim.abs
      have hcl : ∀ᶠ i in atTop, |jointLimitsClock (Mfun i) (t i).word| < ε :=
        hcl_abs.eventually (eventually_lt_nhds hε)
      have hzpos : ∀ᶠ i in atTop, 0 < zeroCount (t i).word (Mfun i) :=
        hzero.eventually (eventually_gt_atTop 0)
      filter_upwards [hcl, hzpos] with i hci hzi
      intro b hb
      unfold jointLimitsClock at hci
      rw [ite_eq_right (Nat.ne_of_gt hzi)] at hci
      have hsup := abs_lt.mp hci
      have hle : |(zeroCount (t i).word b : ℝ) /
            (zeroCount (t i).word (Mfun i) : ℝ) -
          (b : ℝ) / (Mfun i : ℝ)| ≤
          (Finset.range (Mfun i + 1)).sup' Finset.nonempty_range_add_one
            (fun b => |(zeroCount (t i).word b : ℝ) /
              (zeroCount (t i).word (Mfun i) : ℝ) -
              (b : ℝ) / (Mfun i : ℝ)|) :=
        Finset.le_sup' (f := fun b => |(zeroCount (t i).word b : ℝ) /
          (zeroCount (t i).word (Mfun i) : ℝ) -
          (b : ℝ) / (Mfun i : ℝ)|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hb))
      exact le_of_lt (lt_of_le_of_lt hle hsup.2)
    have hd : ∀ i, (t i).IsCornerDist (d i) := by
      intro i
      apply jointLimitsCornerD_spec
      rw [hsizeω i]
      have hNge1 := jointLimits_one_le_pointedMap (μ (χ i))
      dsimp [Mfun]
      omega
    obtain ⟨-, -, -, hspace⟩ :=
      TreeCode.limit (f := (Y ω).1.1) (z := (Y ω).1.2) (c := (Y ω).2) hregω
        (M := Mfun) (r := rfun) (t := t) (d := d) hMtop hrtop hsizeω hd
        hpath hz hc hclock hzero
    have hc0 : Tendsto (fun i => 1 / √(2 * rfun i)) atTop (𝓝 0) := by
      have h2r : Tendsto (fun i => 2 * rfun i) atTop atTop :=
        hrtop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      have hsqrt : Tendsto (fun i => √(2 * rfun i)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp h2r
      have hinv : Tendsto (fun i => (√(2 * rfun i))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hsqrt
      simpa [one_div] using hinv
    have hlabop : Continuous (fun p : MapCode => labelsAboveMin p.1.2) :=
      jointLimits_continuous_labelsAboveMin.comp (continuous_snd.comp continuous_fst)
    have hlabels0 := (hlabop.tendsto (Y ω)).comp hobslim
    have hlabels_c : Tendsto (fun i => ContinuousMap.const I (1 / √(2 * rfun i)))
        atTop (𝓝 (0 : C(I, ℝ))) := by
      have h := jointLimits_continuous_constContinuousMap.tendsto (0 : ℝ)
      have hconst0 : (ContinuousMap.const I (0 : ℝ) : C(I, ℝ)) = 0 := by
        ext t
        simp
      simpa [Function.comp_def, hconst0] using h.comp hc0
    have hlabels : Tendsto (fun i =>
        labelsAboveMin (jointLimitsTreeObs (Mfun i) (rfun i) (t i)).1.2 +
          ContinuousMap.const I (1 / √(2 * rfun i))) atTop
        (𝓝 (labelsAboveMin (Y ω).1.2)) := by
      have hadd := hlabels0.add hlabels_c
      simpa using hadd
    exact Tendsto.prodMk_nhds hobslim (Tendsto.prodMk_nhds hlabels hspace)
  let W : ℕ → unitInterval → jointLimitsTriple := fun i ω =>
    (jointLimitsTreeObs (Mfun i) (rfun i) (K (χ i) ω),
      labelsAboveMin (jointLimitsTreeObs (Mfun i) (rfun i) (K (χ i) ω)).1.2 +
        ContinuousMap.const I (1 / √(2 * rfun i)),
      TreeCode.space (rfun i) (K (χ i) ω))
  let Wlim : unitInterval → jointLimitsTriple := fun ω =>
    (Y ω, labelsAboveMin (Y ω).1.2, codeSpace (Y ω).2)
  have hW_ae : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun i => W i ω) atTop (𝓝 (Wlim ω)) := by
    filter_upwards [hgood_ae] with ω hω
    exact hstep ω hω
  have hWmeas : ∀ i, Measurable (W i) := by
    intro i
    have hF : Measurable (fun t : TreeCode =>
        (jointLimitsTreeObs (Mfun i) (rfun i) t,
          labelsAboveMin (jointLimitsTreeObs (Mfun i) (rfun i) t).1.2 +
            ContinuousMap.const I (1 / √(2 * rfun i)),
          TreeCode.space (rfun i) t)) := measurable_of_countable _
    exact hF.comp (hKmeas (χ i))
  have hWlim_meas : Measurable Wlim := by
    have hlabel : Measurable (fun p : MapCode => labelsAboveMin p.1.2) :=
      jointLimits_continuous_labelsAboveMin.measurable.comp (measurable_snd.comp measurable_fst)
    have hcode : Measurable (fun p : MapCode => codeSpace p.2) :=
      measurable_codeSpace.comp measurable_snd
    exact hYmeas.prodMk ((hlabel.comp hYmeas).prodMk (hcode.comp hYmeas))
  have hdistW := tendstoInDistribution_of_ae_tendsto (X := W) (Z := Wlim)
    (μ' := (volume : Measure unitInterval)) (l := atTop)
    (fun i => (hWmeas i).aemeasurable) hWlim_meas.aemeasurable hW_ae
  have hsource_eq (i : ℕ) :
      (⟨(volume : Measure unitInterval).map (W i), inferInstance⟩ :
        ProbabilityMeasure jointLimitsTriple) =
      (⟨(μ (χ i)).map (fun m : PointedMap (N (χ i)) =>
          (m.code (r (χ i)), m.pointDistCode (r (χ i)),
            MeasuredGHSpace.scale (√(2 * r (χ i)))⁻¹
              (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hr (χ i))))) (mapSpace m))),
          inferInstance⟩ : ProbabilityMeasure jointLimitsTriple) := by
    apply ProbabilityMeasure.toMeasure_injective
    let F : TreeCode → jointLimitsTriple := fun t =>
      (jointLimitsTreeObs (Mfun i) (rfun i) t,
        labelsAboveMin (jointLimitsTreeObs (Mfun i) (rfun i) t).1.2 +
          ContinuousMap.const I (1 / √(2 * rfun i)),
        TreeCode.space (rfun i) t)
    have hFmeas : Measurable F := measurable_of_countable _
    change Measure.map (fun ω => F (K (χ i) ω)) (volume : Measure unitInterval) =
      Measure.map (fun m : PointedMap (N (χ i)) =>
        (m.code (r (χ i)), m.pointDistCode (r (χ i)),
          MeasuredGHSpace.scale (√(2 * r (χ i)))⁻¹
            (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hr (χ i))))) (mapSpace m)))
        (μ (χ i))
    calc
      Measure.map (fun ω => F (K (χ i) ω)) (volume : Measure unitInterval)
          = (Measure.map (K (χ i)) (volume : Measure unitInterval)).map F := by
            rw [Measure.map_map hFmeas (hKmeas (χ i))]
            rfl
      _ = ((μ (χ i)).map PointedMap.treeCode).map F := by
            rw [hKlaw (χ i)]; rfl
      _ = (μ (χ i)).map (F ∘ PointedMap.treeCode) := by
            rw [Measure.map_map hFmeas Measurable.of_discrete]
      _ = Measure.map (fun m : PointedMap (N (χ i)) =>
          (m.code (r (χ i)), m.pointDistCode (r (χ i)),
            MeasuredGHSpace.scale (√(2 * r (χ i)))⁻¹
              (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hr (χ i))))) (mapSpace m)))
          (μ (χ i)) := by
            apply Measure.map_congr
            filter_upwards with m
            apply Prod.ext
            · exact jointLimitsTreeObs_treeCode (r (χ i)) m
            · apply Prod.ext
              · dsimp only [F, Function.comp_def, Mfun, rfun]
                rw [jointLimitsTreeObs_treeCode (r (χ i)) m]
                exact (PointedMap.pointDistCode_eq (r := r (χ i)) m (hr (χ i))).symm
              · exact jointLimitsTreeCodeSpace_eq (jointLimits_one_le_pointedMap (μ (χ i)))
                  (hr (χ i)) m
  have hlimit_eq :
      (⟨(volume : Measure unitInterval).map Wlim, inferInstance⟩ :
        ProbabilityMeasure jointLimitsTriple) =
      (Λ.map fun p : MapCode => (p, labelsAboveMin p.1.2, codeSpace p.2) :
        ProbabilityMeasure jointLimitsTriple) := by
    apply ProbabilityMeasure.toMeasure_injective
    let G : MapCode → jointLimitsTriple := fun p =>
      (p, labelsAboveMin p.1.2, codeSpace p.2)
    have hlabel : Measurable (fun p : MapCode => labelsAboveMin p.1.2) :=
      jointLimits_continuous_labelsAboveMin.measurable.comp (measurable_snd.comp measurable_fst)
    have hcode : Measurable (fun p : MapCode => codeSpace p.2) :=
      measurable_codeSpace.comp measurable_snd
    have hGmeas : Measurable G := measurable_id.prodMk (hlabel.prodMk hcode)
    change Measure.map (fun ω => G (Y ω)) (volume : Measure unitInterval) =
      Measure.map G (Λ : Measure MapCode)
    calc
      Measure.map (fun ω => G (Y ω)) (volume : Measure unitInterval)
          = (Measure.map Y (volume : Measure unitInterval)).map G := by
            rw [Measure.map_map hGmeas hYmeas]
            rfl
      _ = Measure.map G (Λ : Measure MapCode) := by rw [hYlaw]
  have hten := hdistW.tendsto
  rw [hlimit_eq] at hten
  exact ⟨χ, hχ, hten.congr hsource_eq⟩

private lemma jointLimits_code_map_law (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hNtop : Tendsto N atTop atTop) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {Λ : ProbabilityMeasure MapCode}
    (hlim : Tendsto (fun k => mapCodeLaw (μ k) (r k)) atTop (𝓝 Λ))
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD)
      ((Λ : Measure MapCode).map Prod.fst)) :
    Tendsto
      (fun k => (⟨(μ k).map (fun m : PointedMap (N k) =>
          (m.code (r k), m.pointDistCode (r k),
            MeasuredGHSpace.scale (√(2 * r k))⁻¹
              (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hr k)))) (mapSpace m))),
          inferInstance⟩ : ProbabilityMeasure jointLimitsTriple)) atTop
      (@nhds (ProbabilityMeasure jointLimitsTriple)
        jointLimitsTopProbabilityMeasureProduct
        (Λ.map fun p : MapCode => (p, labelsAboveMin p.1.2, codeSpace p.2) :
          ProbabilityMeasure jointLimitsTriple)) := by
  refine Filter.tendsto_of_subseq_tendsto fun ψ hψ => ?_
  have hNtop' : Tendsto (N ∘ ψ) atTop atTop := hNtop.comp hψ
  have hμ' : ∀ j, DependsOnFaceDegrees ((fun k => μ k) (ψ j)) := fun j => hμ (ψ j)
  have hr0' : ∀ j, 0 < (r ∘ ψ) j := fun j => hr (ψ j)
  have hr' : Tendsto (r ∘ ψ) atTop atTop := hr'.comp hψ
  have hB' : Tendsto (fun j => bridgePathLaw (μ (ψ j)) (r (ψ j))) atTop (𝓝 Q) :=
    hB.comp hψ
  have hlim' : Tendsto (fun j => mapCodeLaw (μ (ψ j)) (r (ψ j))) atTop (𝓝 Λ) :=
    hlim.comp hψ
  obtain ⟨χ, hχ, hten⟩ :=
    jointLimits_subseq_code_map_law hT hX hint hQ hNtop' hμ' hr0' hr' hB' hlim' hL
  exact ⟨χ, hten⟩

/-- Theorem 2.3(1)–(4). -/
theorem reduction_jointMapLimit_theorem23 (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode),
      StrictMono χ ∧ IsJointMapLimit μ r (φ ∘ χ) Λ) ∧
    ∀ (φ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode), IsJointMapLimit μ r φ Λ →
      IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) ((Λ : Measure MapCode).map Prod.fst) ∧
      (∀ᵐ p ∂(Λ : Measure MapCode), p.2 ∈ pseudometricCodes ∧
        ∀ s t : I, p.2 (s, t) ≤ mapDistCirc p.1.2 s t) ∧
      TendstoInDistribution
        (fun j (m : PointedMap (N (φ j))) =>
          (m.code (r (φ j)), m.pointDistCode (r (φ j)),
            MeasuredGHSpace.scale (√(2 * r (φ j)))⁻¹
              (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hr (φ j))))) (mapSpace m)))
        atTop (fun p => (p, labelsAboveMin p.1.2, codeSpace p.2))
        (fun j => μ (φ j)) (Λ : Measure MapCode) ∧
      Tendsto (fun j => rescaledMapLaw (μ (φ j)) (r (φ j)) (hr (φ j))) atTop
        (𝓝 (Λ.map fun p => codeSpace p.2)) ∧
      MapTwoPointIdentity Λ := by
  have hspec := jointMapLimit_spec hT hX hint hQ hN μ hμ hr hr' hB
  refine ⟨hspec.1, fun φ Λ hΛ => ?_⟩
  obtain ⟨hL, hx, hrescaled⟩ := hspec.2 φ Λ hΛ
  have hx' := jointLimits_ae_bound_mapDistCirc (Λ := Λ) hx
  have hNtop' : Tendsto (fun j => N (φ j)) atTop atTop :=
    (hN.comp hΛ.1).tendsto_atTop
  have hμ' : ∀ j, DependsOnFaceDegrees (μ (φ j)) := fun j => hμ (φ j)
  have hrpos' : ∀ j, 0 < r (φ j) := fun j => hr (φ j)
  have hrtop' : Tendsto (fun j => r (φ j)) atTop atTop :=
    hr'.comp hΛ.1.tendsto_atTop
  have hB' : Tendsto (fun j => bridgePathLaw (μ (φ j)) (r (φ j))) atTop (𝓝 Q) :=
    hB.comp hΛ.1.tendsto_atTop
  have htriple_law := jointLimits_code_map_law
    (N := fun j => N (φ j)) (μ := fun j => μ (φ j)) (r := fun j => r (φ j))
    hT hX hint hQ hNtop' hμ' hrpos' hrtop' hB' hΛ.2 hL
  have hlabel_meas : Measurable (fun p : MapCode => labelsAboveMin p.1.2) :=
    jointLimits_continuous_labelsAboveMin.measurable.comp (measurable_snd.comp measurable_fst)
  have hcode_meas : Measurable (fun p : MapCode => codeSpace p.2) :=
    measurable_codeSpace.comp measurable_snd
  have hlimit_meas : AEMeasurable
      (fun p : MapCode => (p, labelsAboveMin p.1.2, codeSpace p.2))
      (Λ : Measure MapCode) :=
    (measurable_id.prodMk (hlabel_meas.prodMk hcode_meas)).aemeasurable
  have htriple : TendstoInDistribution
      (fun j (m : PointedMap (N (φ j))) =>
        (m.code (r (φ j)), m.pointDistCode (r (φ j)),
          MeasuredGHSpace.scale (√(2 * r (φ j)))⁻¹
            (inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos (hr (φ j))))) (mapSpace m)))
      atTop (fun p => (p, labelsAboveMin p.1.2, codeSpace p.2))
      (fun j => μ (φ j)) (Λ : Measure MapCode) :=
    { forall_aemeasurable := fun j => Measurable.of_discrete.aemeasurable
      aemeasurable_limit := hlimit_meas
      tendsto := htriple_law }
  exact ⟨hL, hx', htriple, hrescaled,
    jointLimits_mapTwoPointIdentity hT hX hint hQ hN hμ hr hr' hB hΛ⟩

end DiscreteMaps

end LevyMaps
