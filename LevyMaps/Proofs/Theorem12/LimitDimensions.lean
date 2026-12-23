module

public import LevyMaps.Proofs.Theorem12.SpinePairs
public import LevyMaps.Proofs.Theorem12.RightBallInterval
public import LevyMaps.Proofs.Theorem12.LabelHolder
public import LevyMaps.Proofs.Theorem12.MapCover
public import LevyMaps.Proofs.Theorem12.DimensionScale
public import LevyMaps.Proofs.Levy.NoNegJump
public import LevyMaps.Proofs.Levy.BridgeOscillation
public import LevyMaps.Proofs.Levy.VervaatCover
public import LevyMaps.Proofs.Levy.CoverMeasurability
public import BGW.Skorokhod.VervaatMeasurable

/-!
# The dimensions of a limiting map, from its bounds and its separation property
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory Filter Topology ProbabilityTheory BlumenthalGetoor BGW BGW.Skorokhod
open scoped NNReal ENNReal unitInterval Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

private lemma limitDim_inv_two_pow_eq (n : ℕ) :
    (2 : ℝ)⁻¹ ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) n]
  rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma limitDim_dist_I_eq (s t : I) : dist s t = |(s : ℝ) - (t : ℝ)| := by
  rw [Subtype.dist_eq, Real.dist_eq]

private lemma limitDim_exists_one_div_add_two_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) < δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
  refine ⟨k, ?_⟩
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  have hkδ : 1 < δ * (k : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hk hδ
    rwa [mul_inv_cancel₀ hδ.ne'] at hmul
  nlinarith

private lemma eventually_rpow_two_ge {b L : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, L ≤ (2 : ℝ) ^ ((n : ℝ) * b) := by
  have hbase : 1 < (2 : ℝ) ^ b := Real.one_lt_rpow (by norm_num) hb
  have hgeom : Tendsto (fun n : ℕ => ((2 : ℝ) ^ b) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hbase
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) * b)) atTop atTop := by
    refine hgeom.congr fun n => ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ b) n]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  exact hlim.eventually (eventually_ge_atTop L)

private lemma eventually_floor_mul_one_sub_ge {ε δ : ℝ} (hε0 : 0 ≤ ε)
    (hεδ : ε < δ / 4) (_hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ n : ℕ in atTop,
      ((Nat.floor (2 * (n : ℝ) * (1 - ε)) - 1 : ℕ) : ℝ) * (1 - ε) ≥
        2 * (n : ℝ) * (1 - δ) := by
  have hε1 : ε < 1 := by linarith
  have hgap : 0 < (1 - ε) ^ 2 - (1 - δ) := by
    nlinarith [sq_nonneg ε]
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((1 - ε) / ((1 - ε) ^ 2 - (1 - δ)))
  refine eventually_atTop.2 ⟨max N0 1, ?_⟩
  intro n hn
  have hn0 : 1 ≤ n := le_trans (le_max_right N0 1) hn
  have hnmul : 1 - ε < (n : ℝ) * ((1 - ε) ^ 2 - (1 - δ)) := by
    have hnN : (1 - ε) / ((1 - ε) ^ 2 - (1 - δ)) < (n : ℝ) := by
      have hN0le : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N0 1) hn
      exact lt_of_lt_of_le hN0 hN0le
    have := mul_lt_mul_of_pos_right hnN hgap
    rwa [div_mul_cancel₀ _ hgap.ne'] at this
  let x : ℝ := 2 * (n : ℝ) * (1 - ε)
  let m : ℕ := Nat.floor x - 1
  have hxpos : 0 < x := by
    dsimp [x]
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h1 : 0 < 1 - ε := by linarith
    positivity
  have hm_ge : x - 2 ≤ (m : ℝ) := by
    dsimp [m]
    by_cases hfloor : Nat.floor x = 0
    · rw [hfloor]
      have hxlt : x < 1 := by
        have := Nat.lt_floor_add_one x
        simpa [hfloor] using this
      norm_num
      linarith
    · have hpos : 0 < Nat.floor x := Nat.pos_of_ne_zero hfloor
      have hcast : ((Nat.floor x - 1 : ℕ) : ℝ) = (Nat.floor x : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor x)]
        norm_num
      rw [hcast]
      have hgt : x - 1 < (Nat.floor x : ℝ) := by
        have := Nat.lt_floor_add_one x
        linarith
      linarith
  have hstep : x - 2 ≤ (m : ℝ) := hm_ge
  have hmul : (x - 2) * (1 - ε) ≤ (m : ℝ) * (1 - ε) :=
    mul_le_mul_of_nonneg_right hstep (by linarith : 0 ≤ 1 - ε)
  have hrearr : 2 * (n : ℝ) * (1 - δ) ≤ 2 * (n : ℝ) * (1 - ε) ^ 2 - 2 * (1 - ε) := by
    nlinarith
  have hxeq : (x - 2) * (1 - ε) = 2 * (n : ℝ) * (1 - ε) ^ 2 - 2 * (1 - ε) := by
    dsimp [x]
    ring
  rw [hxeq] at hmul
  linarith

private noncomputable def ratI (q : ℚ) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ)

private lemma ratI_coe_of_mem {q : ℚ} (hq : (q : ℝ) ∈ Icc (0 : ℝ) 1) :
    (ratI q : ℝ) = (q : ℝ) := by
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ) : ℝ) = (q : ℝ)
  rw [Set.projIcc_of_mem zero_le_one hq]

private lemma exists_rat_gt_lt_one {t : I} (ht1 : (t : ℝ) < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ q : ℚ, (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 ∧ (q : ℝ) < (t : ℝ) + ρ := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min ht1 (lt_add_of_pos_right (t : ℝ) hρ))
  exact ⟨q, hq1, (lt_min_iff.mp hq2).1, (lt_min_iff.mp hq2).2⟩

private noncomputable def pldAt (q i : I) (g : D 1 ℝ) : ℝ :=
  if NoNegJump g then (exists_measurable_pathLoopDist (1 : ℝ) i q).choose g else 0

private lemma pldAt_eq_pathLoopDist {g : D 1 ℝ} (hg : NoNegJump g) (q i : I) :
    pldAt q i g = pathLoopDist 1 g i q := by
  unfold pldAt
  rw [ite_eq_left hg]
  exact ((exists_measurable_pathLoopDist (1 : ℝ) i q).choose_spec.2 g hg).symm

private lemma measurable_pldAt (q i : I) : Measurable fun g : D 1 ℝ => pldAt q i g := by
  unfold pldAt
  exact Measurable.ite measurableSet_noNegJump
    ((exists_measurable_pathLoopDist (1 : ℝ) i q).choose_spec.1) measurable_const

private lemma continuous_pldAt (q : I) (g : D 1 ℝ) :
    Continuous (fun i : I => pldAt q i g) := by
  by_cases hg : NoNegJump g
  · have hfun : (fun i : I => pldAt q i g) = fun i : I => pathLoopDist 1 g i q := by
      funext i
      exact pldAt_eq_pathLoopDist hg q i
    rw [hfun]
    obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := g) (a := 1) hg (by norm_num)
    have hcont : Continuous (fun i : I => d.distance i q) :=
      d.continuous_distance.comp (continuous_id.prodMk continuous_const)
    have hpd : (fun i : I => pathLoopDist 1 g i q) = fun i : I => d.distance i q := by
      funext i
      rw [← hd]
    rwa [hpd]
  · have hfun : (fun i : I => pldAt q i g) = fun _ : I => (0 : ℝ) := by
      funext i
      simp [pldAt, hg]
    rw [hfun]
    exact continuous_const

private lemma measurable_pldAt_uncurry (q : I) :
    Measurable (fun p : I × D 1 ℝ => pldAt q p.1 p.2) :=
  measurable_uncurry_of_continuous_of_measurable
    (α := D 1 ℝ) (β := ℝ) (ι := I)
    (u := fun (i : I) (g : D 1 ℝ) => pldAt q i g)
    (fun g => continuous_pldAt q g)
    (fun i => measurable_pldAt q i)

private lemma measurable_pldAt_prod (q : I) :
    Measurable (fun p : D 1 ℝ × I => pldAt q p.2 p.1) := by
  refine (measurable_swap_iff (α := D 1 ℝ) (β := I) (γ := ℝ)
    (f := fun p : D 1 ℝ × I => pldAt q p.2 p.1)).mp ?_
  simpa only [Function.comp_def, Prod.swap] using (measurable_pldAt_uncurry q)

private noncomputable def subGoodPair (T : LevyTriple) (k n : ℕ) : Set (D 1 ℝ × I) :=
  {p | ∀ q : ℚ,
    ¬ ((p.2 : ℝ) < (ratI q : ℝ) ∧
      pldAt (ratI q) p.2 p.1 < (2 : ℝ) ^ (-(n : ℝ))) ∨
    ((ratI q : ℝ) - (p.2 : ℝ) ≤
      (T.psi ((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / ((k : ℝ) + 2)))))⁻¹)}

private lemma measurableSet_subGoodPair (T : LevyTriple) (k n : ℕ) :
    MeasurableSet (subGoodPair T k n) := by
  have hval : Measurable (fun p : D 1 ℝ × I => (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  let c : ℝ := (2 : ℝ) ^ (-(n : ℝ))
  let b : ℝ := (T.psi ((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / ((k : ℝ) + 2)))))⁻¹
  have hset : subGoodPair T k n =
      ⋂ q : ℚ, ({p : D 1 ℝ × I |
        (p.2 : ℝ) < (ratI q : ℝ) ∧ pldAt (ratI q) p.2 p.1 < c}ᶜ ∪
        {p : D 1 ℝ × I | (ratI q : ℝ) - (p.2 : ℝ) ≤ b}) := by
    ext p
    simp only [subGoodPair, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, c, b]
  rw [hset]
  apply MeasurableSet.iInter
  intro q
  have h1 : MeasurableSet {p : D 1 ℝ × I |
      (p.2 : ℝ) < (ratI q : ℝ) ∧ pldAt (ratI q) p.2 p.1 < c} := by
    exact (measurableSet_lt hval measurable_const).inter
      (measurableSet_lt (measurable_pldAt_prod (ratI q)) measurable_const)
  have h2 : MeasurableSet {p : D 1 ℝ × I | (ratI q : ℝ) - (p.2 : ℝ) ≤ b} :=
    measurableSet_le (measurable_const.sub hval) measurable_const
  exact h1.compl.union h2

private noncomputable def subGoodEventually (T : LevyTriple) (k : ℕ) : Set (D 1 ℝ × I) :=
  {p | ∀ᶠ n : ℕ in atTop, p ∈ subGoodPair T k n}

private lemma measurableSet_subGoodEventually (T : LevyTriple) (k : ℕ) :
    MeasurableSet (subGoodEventually T k) := by
  have hset : subGoodEventually T k =
      ⋃ N : ℕ, ⋂ n : {n : ℕ // N ≤ n}, subGoodPair T k n.1 := by
    ext p
    simp only [subGoodEventually, mem_ofPred_eq, Filter.eventually_atTop,
      mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨N, hN⟩
      exact ⟨N, fun ⟨n, hn⟩ => hN n hn⟩
    · rintro ⟨N, hN⟩
      exact ⟨N, fun n hn => hN ⟨n, hn⟩⟩
  rw [hset]
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro n
  exact measurableSet_subGoodPair T k n.1

private noncomputable def rightBoundGood (T : LevyTriple) (k : ℕ) : Set (D 1 ℝ) :=
  {e | volume {u : I | (e, u) ∈ (subGoodEventually T k)ᶜ} = 0}

private lemma measurableSet_rightBoundGood (T : LevyTriple) (k : ℕ) :
    MeasurableSet (rightBoundGood T k) := by
  have hS : MeasurableSet (subGoodEventually T k).compl :=
    (measurableSet_subGoodEventually T k).compl
  have hm : Measurable (fun e : D 1 ℝ =>
      volume {u : I | (e, u) ∈ (subGoodEventually T k)ᶜ}) := by
    change Measurable (fun e : D 1 ℝ =>
      volume (Prod.mk e ⁻¹' (subGoodEventually T k)ᶜ))
    exact measurable_measure_prodMk_left (ν := (volume : Measure I)) hS
  exact hm (measurableSet_singleton (0 : ENNReal))

private noncomputable def rightBoundProperty (T : LevyTriple) : Set (D 1 ℝ) :=
  {e | NoNegJump e ∧ ∀ k : ℕ, e ∈ rightBoundGood T k}

private lemma measurableSet_rightBoundProperty (T : LevyTriple) :
    MeasurableSet (rightBoundProperty T) := by
  have hset : rightBoundProperty T =
      {e : D 1 ℝ | NoNegJump e} ∩ ⋂ k : ℕ, rightBoundGood T k := by
    ext e
    simp only [rightBoundProperty, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [hset]
  exact measurableSet_noNegJump.inter
    (MeasurableSet.iInter fun k => measurableSet_rightBoundGood T k)

private lemma subGoodPair_sub_le {T : LevyTriple} {e : D 1 ℝ} (hno : NoNegJump e)
    {k n : ℕ} {u : I} (hp : (e, u) ∈ subGoodPair T k n) :
    ∀ t : I, (u : ℝ) < (t : ℝ) →
      pathLoopDist 1 e u t < (2 : ℝ) ^ (-(n : ℝ)) →
      (t : ℝ) - (u : ℝ) ≤
        (T.psi ((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / ((k : ℝ) + 2)))))⁻¹ := by
  intro t hut hdist
  let c : ℝ := (2 : ℝ) ^ (-(n : ℝ))
  let b : ℝ := (T.psi ((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / ((k : ℝ) + 2)))))⁻¹
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := e) (a := 1) hno (by norm_num)
  have hpath (s t : I) : pathLoopDist 1 e s t = d.distance s t := by
    rw [← hd]
  by_cases ht1 : (t : ℝ) = 1
  · let q : ℚ := 1
    have hqmem : (q : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num [q]
    have hrat : ratI q = (1 : I) := by
      apply Subtype.ext
      simpa [q] using ratI_coe_of_mem hqmem
    have ht_eq : t = (1 : I) := Subtype.ext ht1
    have hqeq : ratI q = t := hrat.trans ht_eq.symm
    have huq : (u : ℝ) < (ratI q : ℝ) := by
      rw [hqeq]
      exact hut
    have hdistq : pathLoopDist 1 e u (ratI q) < c := by
      rw [hqeq]
      exact hdist
    have hpldq : pldAt (ratI q) u e < c := by
      rw [pldAt_eq_pathLoopDist hno]
      exact hdistq
    rcases hp q with hneg | hle
    · exact (hneg ⟨huq, hpldq⟩).elim
    · have hqreal : (ratI q : ℝ) = (q : ℝ) := ratI_coe_of_mem hqmem
      rw [hqreal] at hle
      change (q : ℝ) - (u : ℝ) ≤ b at hle
      have htq : (t : ℝ) = (q : ℝ) := by
        simpa [q] using ht1
      linarith
  · have ht_lt_one : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
    have hdt_lt : d.distance u t < c := by
      have := hdist
      rwa [hpath u t] at this
    have hcont : Continuous (fun q : I => d.distance u q) :=
      d.continuous_distance.comp (continuous_const.prodMk continuous_id)
    obtain ⟨ρ, hρpos, hρ⟩ :=
      Metric.continuousAt_iff.mp hcont.continuousAt ((c - d.distance u t) / 2) (by linarith)
    obtain ⟨q, hqt, hq1, hqplus⟩ := exists_rat_gt_lt_one ht_lt_one hρpos
    have hq0 : 0 ≤ (q : ℝ) := le_trans t.2.1 hqt.le
    have hqmem : (q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hq0, hq1.le⟩
    have hqrat : (ratI q : ℝ) = (q : ℝ) := ratI_coe_of_mem hqmem
    have hqdist : dist (ratI q) t < ρ := by
      rw [limitDim_dist_I_eq]
      rw [hqrat]
      have hqsub : (0 : ℝ) < (q : ℝ) - (t : ℝ) := sub_pos.mpr hqt
      rw [abs_of_pos hqsub]
      linarith
    have hdiff := hρ hqdist
    rw [Real.dist_eq] at hdiff
    have hdiff_upper := (abs_lt.mp hdiff).2
    have hdq_lt : d.distance u (ratI q) < c := by linarith
    have hdistq : pathLoopDist 1 e u (ratI q) < c := by
      rwa [hpath u (ratI q)]
    have hpldq : pldAt (ratI q) u e < c := by
      rw [pldAt_eq_pathLoopDist hno]
      exact hdistq
    have huq : (u : ℝ) < (ratI q : ℝ) := by
      rw [hqrat]
      linarith
    rcases hp q with hneg | hle
    · exact (hneg ⟨huq, hpldq⟩).elim
    · rw [hqrat] at hle
      linarith

private lemma ae_sub_le_of_mem_rightBoundGood {T : LevyTriple} {e : D 1 ℝ}
    (hno : NoNegJump e) {k : ℕ} (hk : e ∈ rightBoundGood T k) :
    ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop, ∀ t : I, (u : ℝ) < (t : ℝ) →
      pathLoopDist 1 e u t < (2 : ℝ) ^ (-(n : ℝ)) →
      (t : ℝ) - (u : ℝ) ≤
        (T.psi ((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / ((k : ℝ) + 2)))))⁻¹ := by
  rw [rightBoundGood] at hk
  change volume {u : I | (e, u) ∈ (subGoodEventually T k)ᶜ} = 0 at hk
  have hu : ∀ᵐ u : I, (e, u) ∈ subGoodEventually T k := by
    rw [ae_iff]
    simpa only [Set.mem_compl_iff] using hk
  filter_upwards [hu] with u hu
  exact hu.mono fun n hn => subGoodPair_sub_le hno hn

private noncomputable def oscCoverSeq (T : LevyTriple) : Set (D 1 ℝ) :=
  {e | ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
    (m : ℝ) + 1 ≤ (2 : ℝ) ^ ((n : ℝ) * (1 / ((k : ℝ) + 2))) * T.psi ((2 : ℝ) ^ n) ∧
    OscCover e ((2 : ℝ)⁻¹ ^ n) m}

private lemma measurableSet_oscCover_at (T : LevyTriple) (k n : ℕ) :
    MeasurableSet {e : D 1 ℝ | ∃ m : ℕ,
      (m : ℝ) + 1 ≤ (2 : ℝ) ^ ((n : ℝ) * (1 / ((k : ℝ) + 2))) * T.psi ((2 : ℝ) ^ n) ∧
      OscCover e ((2 : ℝ)⁻¹ ^ n) m} := by
  let C : ℝ := (2 : ℝ) ^ ((n : ℝ) * (1 / ((k : ℝ) + 2))) * T.psi ((2 : ℝ) ^ n)
  have hset : {e : D 1 ℝ | ∃ m : ℕ, (m : ℝ) + 1 ≤ C ∧ OscCover e ((2 : ℝ)⁻¹ ^ n) m} =
      ⋃ m : ℕ, {e : D 1 ℝ | (m : ℝ) + 1 ≤ C ∧ OscCover e ((2 : ℝ)⁻¹ ^ n) m} := by
    ext e; simp
  rw [hset]
  apply MeasurableSet.iUnion
  intro m
  by_cases hm : (m : ℝ) + 1 ≤ C
  · have hEq : {e : D 1 ℝ | (m : ℝ) + 1 ≤ C ∧ OscCover e ((2 : ℝ)⁻¹ ^ n) m} =
        {e : D 1 ℝ | OscCover e ((2 : ℝ)⁻¹ ^ n) m} := by
      ext e; simp [hm]
    rw [hEq]
    exact measurableSet_oscCover (by norm_num : (0 : ℝ) < 1) _ _
  · have hEq : {e : D 1 ℝ | (m : ℝ) + 1 ≤ C ∧ OscCover e ((2 : ℝ)⁻¹ ^ n) m} = ∅ := by
      ext e; simp [hm]
    rw [hEq]
    exact MeasurableSet.empty

private lemma measurableSet_oscCoverSeq (T : LevyTriple) :
    MeasurableSet (oscCoverSeq T) := by
  have hset : oscCoverSeq T =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : {n : ℕ // N ≤ n},
        {e : D 1 ℝ | ∃ m : ℕ,
          (m : ℝ) + 1 ≤ (2 : ℝ) ^ ((n.1 : ℝ) * (1 / ((k : ℝ) + 2))) *
            T.psi ((2 : ℝ) ^ n.1) ∧
          OscCover e ((2 : ℝ)⁻¹ ^ n.1) m} := by
    ext e
    simp only [oscCoverSeq, mem_ofPred_eq, mem_iInter, mem_iUnion, Filter.eventually_atTop]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun ⟨n, hn⟩ => hN n hn⟩
    · intro h k
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun n hn => hN ⟨n, hn⟩⟩
  rw [hset]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro N
  apply MeasurableSet.iInter
  intro n
  exact measurableSet_oscCover_at T k n.1

private lemma OscCover.mono_r_limit {f : D 1 ℝ} {r r' : ℝ} {m : ℕ}
    (h : OscCover f r m) (hrr : r ≤ r') : OscCover f r' m := by
  rcases h with ⟨τ, hm, h0, hm', hosc⟩
  exact ⟨τ, hm, h0, hm', fun i hi s t hs ht => (hosc i hi s t hs ht).trans (by linarith)⟩

private lemma ae_fst_of_isLabelledLaw {a : ℝ} {R : Measure (D 1 ℝ)} [IsProbabilityMeasure R]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw a R L)
    {S : Set (D 1 ℝ)} (hSmeas : MeasurableSet S) (hS : ∀ᵐ e ∂R, e ∈ S) :
    ∀ᵐ p ∂L, p.1 ∈ S := by
  obtain ⟨κ, hκ, hL_eq, -⟩ := hL
  have hfst : L.map Prod.fst = R := by
    rw [hL_eq]
    simpa only [Measure.fst] using @Measure.fst_compProd _ _ _ _ R _ κ hκ
  have hzero : L (Prod.fst ⁻¹' Sᶜ) = 0 := by
    calc
      L (Prod.fst ⁻¹' Sᶜ) = (L.map Prod.fst) Sᶜ :=
        (Measure.map_apply measurable_fst hSmeas.compl).symm
      _ = R Sᶜ := by rw [hfst]
      _ = 0 := ae_iff.mp hS
  have hzero' : L {p : D 1 ℝ × C(I, ℝ) | p.1 ∈ Sᶜ} = 0 := by
    change L (Prod.fst ⁻¹' Sᶜ) = 0
    exact hzero
  rw [ae_iff]
  simpa only [Set.mem_compl_iff] using hzero'

/-- For almost every excursion `e` with labels `z`, every continuous pseudo-distance `d` on `[0,1]` with
`d(s,t) ≤ z(s) + z(t) - 2 min_{[s,t]} z` and with the separation property codes a space with Hausdorff and lower
Minkowski dimensions `2 γ`, and packing and upper Minkowski dimensions `2 η`. -/
theorem IsBridgeLaw.ae_dimensions_of_separates (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) {L : Measure (D 1 ℝ × C(I, ℝ))}
    (hL : IsLabelledLaw (1 / 3) (Q.map vervaatD) L) :
    ∀ᵐ p ∂L, ∀ d : CodedMetricMeasure.ContinuousPseudometric I,
      (∀ s t : I, s ≤ t → ∀ m : ℝ, (∀ u ∈ Icc s t, m ≤ p.2 u) → d.distance s t ≤ p.2 s + p.2 t - 2 * m) →
      Separates p.1 p.2 d.distance →
      (dimH (univ : Set (CodedMetricMeasure.Space d)) : EReal) = (2 * lowerIndex T.psi : ℝ) ∧
        lowerMinkowskiDim (univ : Set (CodedMetricMeasure.Space d)) = (2 * lowerIndex T.psi : ℝ) ∧
        packingDim (univ : Set (CodedMetricMeasure.Space d)) = (2 * upperIndex T.psi : ℝ) ∧
        upperMinkowskiDim (univ : Set (CodedMetricMeasure.Space d)) = (2 * upperIndex T.psi : ℝ) := by
  let nodeQProb : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let R : Measure (D 1 ℝ) := Q.map vervaatD
  let nodeRProb : IsProbabilityMeasure R := inferInstance
  have hpos : 0 < transitionDensity X P 1 0 :=
    transitionDensity_one_zero_pos hT hX hint fun t _ hl => laplace_eval hX t hl
  obtain ⟨Lψ, hLψ1, hψpos, hψmono⟩ := exists_psi_pos_strictMonoOn hT
  obtain ⟨C, hCpos, hCbound⟩ := exists_psi_le_sq hT

  have hno_Q : ∀ᵐ f : D 1 ℝ ∂Q, NoNegJump (vervaatD f) :=
    hQ.ae_noNegJump_vervaatD hT hX hint
  have hno_R : ∀ᵐ e : D 1 ℝ ∂R, NoNegJump e :=
    (ae_map_iff measurable_vervaatD.aemeasurable measurableSet_noNegJump).mpr hno_Q

  have hdyad_Q : ∀ᵐ f : D 1 ℝ ∂Q,
      ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
        OscCover (vervaatD f) ((2 : ℝ)⁻¹ ^ k) m := by
    have hosc1 := hQ.ae_eventually_oscCover hT hX hint hpos (δ := 1) (by norm_num)
    have hzero := hQ.ae_zero hX
    have hterm := hQ.terminal
    filter_upwards [hosc1, hzero, hterm] with f hf h0 h1
    rw [Filter.eventually_atTop] at hf
    obtain ⟨N, hN⟩ := hf
    have hgoodN : ∀ n ≥ N, ∃ m : ℕ, (m : ℝ) + 1 ≤ C * 8 ^ n ∧
        OscCover (vervaatD f) ((2 : ℝ)⁻¹ ^ n) m := by
      intro n hn
      obtain ⟨m, hm, hosc⟩ := hN n hn
      refine ⟨m + 1, ?_, OscCover.vervaatD h0 h1 hosc⟩
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hpsi : T.psi ((2 : ℝ) ^ n) ≤ C * ((2 : ℝ) ^ n) ^ 2 :=
        hCbound _ hpow1
      have hmul : (2 : ℝ) ^ n * T.psi ((2 : ℝ) ^ n) ≤ C * 8 ^ n := by
        calc
          (2 : ℝ) ^ n * T.psi ((2 : ℝ) ^ n)
              ≤ (2 : ℝ) ^ n * (C * ((2 : ℝ) ^ n) ^ 2) :=
                mul_le_mul_of_nonneg_left hpsi (by positivity)
          _ = C * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ 2) := by ring
          _ = C * 8 ^ n := by
            congr 1
            have hsq : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * n) := by
              rw [sq, ← pow_add]
              congr 1
              omega
            rw [hsq, ← pow_add]
            have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
            rw [h8, ← pow_mul]
            congr 1
            omega
      have hscale : (2 : ℝ) ^ ((n : ℝ) * (1 : ℝ)) = (2 : ℝ) ^ n := by
        rw [mul_one, Real.rpow_natCast]
      calc
        ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
        _ ≤ (2 : ℝ) ^ (n * (1 : ℝ)) * T.psi ((2 : ℝ) ^ n) := by simpa [hscale] using hm
        _ ≤ C * 8 ^ n := by simpa [hscale] using hmul
    obtain ⟨mStar, hmStar, hoscStar⟩ := hgoodN N le_rfl
    let A : ℝ := max C (mStar : ℝ)
    have hA0 : 0 ≤ A := le_trans hCpos.le (le_max_left _ _)
    refine ⟨A, ?_⟩
    intro n
    by_cases hn : n < N
    · have hrmono : ((2 : ℝ)⁻¹) ^ N ≤ ((2 : ℝ)⁻¹) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn.le
      refine ⟨mStar, ?_, (hoscStar.mono_r_limit hrmono)⟩
      have hAstar : (mStar : ℝ) ≤ A := le_max_right _ _
      have h8one : (1 : ℝ) ≤ 8 ^ n := one_le_pow₀ (by norm_num)
      exact hAstar.trans (le_mul_of_one_le_right hA0 h8one)
    · have hNn : N ≤ n := le_of_not_gt hn
      obtain ⟨m, hm, hosc⟩ := hgoodN n hNn
      refine ⟨m, ?_, hosc⟩
      have hCA : C ≤ A := le_max_left _ _
      have h8nonneg : (0 : ℝ) ≤ 8 ^ n := by positivity
      calc
        (m : ℝ) ≤ C * 8 ^ n := by linarith
        _ ≤ A * 8 ^ n := mul_le_mul_of_nonneg_right hCA h8nonneg
  have hdyad_R : ∀ᵐ e : D 1 ℝ ∂R,
      ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ, (m : ℝ) ≤ A * 8 ^ k ∧
        OscCover e ((2 : ℝ)⁻¹ ^ k) m :=
    (ae_map_iff measurable_vervaatD.aemeasurable measurableSet_exists_dyadic_oscCover).mpr hdyad_Q

  have hoscSeq_Q : ∀ᵐ f : D 1 ℝ ∂Q, vervaatD f ∈ oscCoverSeq T := by
    have hosc_each : ∀ k : ℕ, ∀ᵐ f : D 1 ℝ ∂Q,
        ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
          (m : ℝ) + 1 ≤ (2 : ℝ) ^ ((n : ℝ) * (1 / ((k : ℝ) + 2))) * T.psi ((2 : ℝ) ^ n) ∧
          OscCover (vervaatD f) ((2 : ℝ)⁻¹ ^ n) m := by
      intro k
      have hη0 : 0 < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
      have hη1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      filter_upwards [hQ.ae_eventually_oscCover hT hX hint hpos hη0,
        hQ.ae_zero hX, hQ.terminal] with f hf h0 h1
      refine hf.mono ?_
      intro n hn
      obtain ⟨m, hm, hosc⟩ := hn
      refine ⟨m + 1, ?_, OscCover.vervaatD h0 h1 hosc⟩
      push_cast
      linarith
    filter_upwards [ae_all_iff.2 hosc_each] with f hf k
    exact hf k
  have hoscSeq_R : ∀ᵐ e : D 1 ℝ ∂R, e ∈ oscCoverSeq T :=
    (ae_map_iff measurable_vervaatD.aemeasurable (measurableSet_oscCoverSeq T)).mpr hoscSeq_Q

  have hsubQ := hQ.ae_sub_le_of_pathLoopDist_lt hT hX hint
  have hRB_Q : ∀ᵐ f : D 1 ℝ ∂Q, vervaatD f ∈ rightBoundProperty T := by
    have hRB_each : ∀ k : ℕ, ∀ᵐ f : D 1 ℝ ∂Q, vervaatD f ∈ rightBoundGood T k := by
      intro k
      have hη0 : 0 < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
      have hη1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      filter_upwards [hsubQ, hno_Q] with f hf hno
      have hfη := hf (1 / ((k : ℝ) + 2)) hη0 hη1
      have hu : ∀ᵐ u : I, (vervaatD f, u) ∈ subGoodEventually T k := by
        filter_upwards [hfη] with u hu
        refine hu.mono ?_
        intro n hn q
        by_cases huq : (u : ℝ) < (ratI q : ℝ)
        · by_cases hdq : pldAt (ratI q) u (vervaatD f) < (2 : ℝ) ^ (-(n : ℝ))
          · have hdq' : pathLoopDist 1 (vervaatD f) u (ratI q) < (2 : ℝ) ^ (-(n : ℝ)) := by
              rwa [pldAt_eq_pathLoopDist hno] at hdq
            have hle := hn (ratI q) huq hdq'
            exact Or.inr hle
          · exact Or.inl (fun h => hdq h.2)
        · exact Or.inl (fun h => huq h.1)
      have hzero : volume {u : I | (vervaatD f, u) ∈ (subGoodEventually T k)ᶜ} = 0 := by
        have hzero' := ae_iff.mp hu
        change volume {u : I | (vervaatD f, u) ∉ subGoodEventually T k} = 0 at hzero'
        simpa only [Set.mem_compl_iff] using hzero'
      exact hzero
    filter_upwards [hno_Q, ae_all_iff.2 hRB_each] with f hno hall
    exact ⟨hno, hall⟩
  have hRB_R : ∀ᵐ e : D 1 ℝ ∂R, e ∈ rightBoundProperty T :=
    (ae_map_iff measurable_vervaatD.aemeasurable (measurableSet_rightBoundProperty T)).mpr hRB_Q

  have hholder_L : ∀ᵐ p ∂L, ∀ b : ℝ, 0 < b → b < 1 / 2 →
      ∃ K : ℝ, ∀ s t : I, |p.2 s - p.2 t| ≤ K * pathLoopDist (1 / 3) p.1 s t ^ b :=
    hL.ae_exists_holder (by norm_num : (0 : ℝ) ≤ 1 / 3) hno_R hdyad_R
  have hsepPair_L : ∀ᵐ p ∂L, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᵐ u : I,
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ a b : I,
        SeparatingPair p.1 a u b ∧ p.2 a ≤ p.2 u - r ∧ p.2 b ≤ p.2 u - r ∧
          pathLoopDist 1 p.1 u b ≤ r ^ (2 * (1 - ε)) :=
    IsBridgeLaw.ae_exists_separatingPair hT hX hint hQ hL
  have hno_L : ∀ᵐ p ∂L, NoNegJump p.1 :=
    ae_fst_of_isLabelledLaw hL measurableSet_noNegJump hno_R
  have hosc_L : ∀ᵐ p ∂L, p.1 ∈ oscCoverSeq T :=
    ae_fst_of_isLabelledLaw hL (measurableSet_oscCoverSeq T) hoscSeq_R
  have hRB_L : ∀ᵐ p ∂L, p.1 ∈ rightBoundProperty T :=
    ae_fst_of_isLabelledLaw hL (measurableSet_rightBoundProperty T) hRB_R

  filter_upwards [hholder_L, hsepPair_L, hno_L, hosc_L, hRB_L] with p hholder hsepPair hno hosc hRB
  intro d hd hsep
  have hRB_k : ∀ k : ℕ, p.1 ∈ rightBoundGood T k := hRB.2
  have hcov_p : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      (m : ℝ) + 1 ≤ (2 : ℝ) ^ ((n : ℝ) * δ) * T.psi ((2 : ℝ) ^ n) ∧
        OscCover p.1 ((2 : ℝ)⁻¹ ^ n) m := by
    intro δ hδ
    obtain ⟨k, hklt⟩ := limitDim_exists_one_div_add_two_lt hδ
    have hpseq := hosc k
    have hpow_ge : ∀ᶠ n : ℕ in atTop, Lψ ≤ (2 : ℝ) ^ n := by
      have hpow_tendsto : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      exact hpow_tendsto.eventually (eventually_ge_atTop Lψ)
    filter_upwards [hpseq, hpow_ge] with n hn hnL
    obtain ⟨m, hm, hoscn⟩ := hn
    refine ⟨m, ?_, hoscn⟩
    have hmul : (n : ℝ) * (1 / ((k : ℝ) + 2)) ≤ (n : ℝ) * δ :=
      mul_le_mul_of_nonneg_left hklt.le (Nat.cast_nonneg n)
    have hpowle : (2 : ℝ) ^ ((n : ℝ) * (1 / ((k : ℝ) + 2))) ≤ (2 : ℝ) ^ ((n : ℝ) * δ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hmul
    calc
      (m : ℝ) + 1 ≤ (2 : ℝ) ^ ((n : ℝ) * (1 / ((k : ℝ) + 2))) * T.psi ((2 : ℝ) ^ n) := hm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * δ) * T.psi ((2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right hpowle (hψpos _ hnL).le

  have hball_all : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop,
      volume (rightBall d n u) ≤
        ENNReal.ofReal (T.psi ((2 : ℝ) ^ (2 * (n : ℝ) * (1 - δ))))⁻¹ := by
    intro δ hδ0 hδ1
    obtain ⟨k, hklt⟩ := limitDim_exists_one_div_add_two_lt (by positivity : 0 < δ / 4)
    let ε : ℝ := 1 / ((k : ℝ) + 2)
    have hε0 : 0 < ε := by dsimp [ε]; positivity
    have hε1 : ε < 1 := by
      dsimp [ε]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hεδ : ε < δ / 4 := hklt
    have hsep_ev := hsepPair ε hε0 hε1
    have hsub_ev := ae_sub_le_of_mem_rightBoundGood hno (hRB_k k)
    have h_gap_ev := eventually_floor_mul_one_sub_ge hε0.le hεδ hδ0 hδ1
    have h_arg2_ev : ∀ᶠ n : ℕ in atTop,
        Lψ ≤ (2 : ℝ) ^ (2 * (n : ℝ) * (1 - δ)) := by
      have hbpos : 0 < 2 * (1 - δ) := by linarith
      have hbase := eventually_rpow_two_ge (b := 2 * (1 - δ)) (L := Lψ) hbpos
      filter_upwards [hbase] with n hn
      rwa [show (n : ℝ) * (2 * (1 - δ)) = 2 * (n : ℝ) * (1 - δ) by ring] at hn
    have hr_tendsto : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ))) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [limitDim_inv_two_pow_eq] using hpow
    have hr_nhds : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ))) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hr_tendsto (Filter.Eventually.of_forall fun n => by show (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)); positivity)
    filter_upwards [hsep_ev, hsub_ev] with u huse hsubu
    rw [Filter.eventually_atTop] at hsubu
    obtain ⟨Nsub, hNsub⟩ := hsubu
    have hr_ev : ∀ᶠ n : ℕ in atTop, ∃ a b : I,
        SeparatingPair p.1 a u b ∧ p.2 a ≤ p.2 u - (2 : ℝ) ^ (-(n : ℝ)) ∧
          p.2 b ≤ p.2 u - (2 : ℝ) ^ (-(n : ℝ)) ∧
          pathLoopDist 1 p.1 u b ≤ ((2 : ℝ) ^ (-(n : ℝ))) ^ (2 * (1 - ε)) :=
      hr_nhds.eventually huse
    filter_upwards [hr_ev, h_gap_ev, h_arg2_ev, eventually_ge_atTop (max Nsub 3)] with
      n hnsep hgapn harg2_L hnlarge
    obtain ⟨a, b, hpair, hza, hzb, hpath⟩ := hnsep
    let x : ℝ := 2 * (n : ℝ) * (1 - ε)
    let m : ℕ := Nat.floor x - 1
    have hnNsub : Nsub ≤ n := le_trans (le_max_left Nsub 3) hnlarge
    have hn3 : 3 ≤ n := le_trans (le_max_right Nsub 3) hnlarge
    have hn1 : 1 ≤ n := le_trans (by norm_num : 1 ≤ 3) hn3
    have hxpos : 0 < x := by
      dsimp [x]
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have h1 : 0 < 1 - ε := by linarith
      positivity
    have hm_lt : (m : ℝ) < x := by
      dsimp [m]
      by_cases hfloor : Nat.floor x = 0
      · rw [hfloor]
        norm_num
        exact hxpos
      · have hpos : 0 < Nat.floor x := Nat.pos_of_ne_zero hfloor
        have hcast : ((Nat.floor x - 1 : ℕ) : ℝ) = (Nat.floor x : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor x)]
          norm_num
        rw [hcast]
        have hle : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hxpos.le
        linarith
    have hm_ge_n : n ≤ m := by
      have hxgt : (n : ℝ) < x - 1 := by
        dsimp [x]
        have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have hεq : ε < 1 / 4 := by linarith
        nlinarith
      have hfloor_gt : (n : ℝ) < (Nat.floor x : ℝ) := by
        have hlt := Nat.lt_floor_add_one x
        linarith
      have hfloor_nat : n < Nat.floor x := by exact_mod_cast hfloor_gt
      dsimp [m]
      omega
    have hm_ge_Nsub : Nsub ≤ m := le_trans hnNsub hm_ge_n
    have hpow_eq : ((2 : ℝ) ^ (-(n : ℝ))) ^ (2 * (1 - ε)) = (2 : ℝ) ^ (-x) := by
      dsimp [x]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have hdist_ub : pathLoopDist 1 p.1 u b < (2 : ℝ) ^ (-(m : ℝ)) := by
      have hpath' := hpath
      rw [hpow_eq] at hpath'
      have hpow_lt : (2 : ℝ) ^ (-x) < (2 : ℝ) ^ (-(m : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
      exact hpath'.trans_lt hpow_lt
    have hsub_ball : rightBall d n u ⊆ Ioc u b := by
      intro t ht
      refine ⟨ht.1, ?_⟩
      by_contra htb
      have hbt : b < t := lt_of_not_ge htb
      have hlow : (2 : ℝ) ^ (-(n : ℝ)) ≤ d.distance u t := by
        have hsep_le := hsep a u b t hpair (Or.inr hbt)
        have hmax : max (p.2 a) (p.2 b) ≤ p.2 u - (2 : ℝ) ^ (-(n : ℝ)) := max_le hza hzb
        linarith
      exact (not_le_of_gt ht.2) hlow
    have hstep : 2 * (n : ℝ) * (1 - δ) ≤ (m : ℝ) * (1 - ε) := hgapn
    have harg2 : (2 : ℝ) ^ (2 * (n : ℝ) * (1 - δ)) ≤
        (2 : ℝ) ^ ((m : ℝ) * (1 - ε)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hstep
    have harg1_pos : 0 < T.psi ((2 : ℝ) ^ (2 * (n : ℝ) * (1 - δ))) :=
      hψpos _ harg2_L
    have harg2_ge_L : Lψ ≤ (2 : ℝ) ^ ((m : ℝ) * (1 - ε)) := harg2_L.trans harg2
    have hinv_le : (T.psi ((2 : ℝ) ^ ((m : ℝ) * (1 - ε))))⁻¹ ≤
        (T.psi ((2 : ℝ) ^ (2 * (n : ℝ) * (1 - δ))))⁻¹ :=
      inv_anti₀ harg1_pos
        (hψmono.monotoneOn harg2_L harg2_ge_L harg2)
    have hbu_le : (b : ℝ) - (u : ℝ) ≤
        (T.psi ((2 : ℝ) ^ (2 * (n : ℝ) * (1 - δ))))⁻¹ := by
      by_cases hbu : b = u
      · subst b
        have hpos_inv : 0 ≤ (T.psi ((2 : ℝ) ^ (2 * (n : ℝ) * (1 - δ))))⁻¹ := by
          exact le_of_lt (inv_pos.mpr harg1_pos)
        linarith
      · have hub : (u : ℝ) < (b : ℝ) := by
          have hle : u ≤ b := hpair.2.1
          exact Subtype.coe_lt_coe.mpr (lt_of_le_of_ne hle (Ne.symm hbu))
        exact (hNsub m hm_ge_Nsub b hub hdist_ub).trans hinv_le
    calc
      volume (rightBall d n u) ≤ volume (Ioc u b) := measure_mono hsub_ball
      _ = ENNReal.ofReal ((b : ℝ) - (u : ℝ)) := unitInterval.volume_Ioc u b
      _ ≤ ENNReal.ofReal ((T.psi ((2 : ℝ) ^ (2 * (n : ℝ) * (1 - δ))))⁻¹) :=
        ENNReal.ofReal_le_ofReal hbu_le

  have hcover : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n)
        (univ : Set (CodedMetricMeasure.Space d)) : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (n * δ) * T.psi ((2 : ℝ) ^ (2 * n))) := by
    intro δ hδ
    exact coveringNumber_le_of_holder hT hno (by norm_num : (0 : ℝ) ≤ 1 / 3) hcov_p hholder d hd hδ
  exact dimensions_eq_two_mul hT d hball_all hcover

end LevyMaps
