module

public import LevyMaps.Proofs.Looptree.BallVolume
public import LevyMaps.Proofs.Theorem12.SpinePairs
public import LevyMaps.Proofs.Theorem12.CodeSpace
public import LevyMaps.Proofs.Theorem12.Separation

/-!
# Volume of the balls of a pseudo-distance with the separation property
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BlumenthalGetoor
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
  {Q : ProbabilityMeasure (D 1 ℝ)}

private lemma lbv_inv_two_pow_eq (n : ℕ) :
    (2 : ℝ)⁻¹ ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
  rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) n]
  rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma lbv_dist_I_eq (s t : I) : dist s t = |(s : ℝ) - (t : ℝ)| := by
  rw [Subtype.dist_eq, Real.dist_eq]

private lemma lbv_exists_one_div_add_two_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, (1 : ℝ) / ((k : ℝ) + 2) < δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
  refine ⟨k, ?_⟩
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  have hkδ : 1 < δ * (k : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hk hδ
    rwa [mul_inv_cancel₀ hδ.ne'] at hmul
  nlinarith

private lemma lbv_eventually_rpow_two_ge {b L : ℝ} (hb : 0 < b) :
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

private lemma lbv_eventually_floor_sub_mul_ge {c ε δ : ℝ}
    (hε1 : ε < 1) (hδ1 : δ < 1)
    (hgt : c < (1 - ε) * (1 - δ)) :
    ∀ᶠ n : ℕ in atTop,
      ((Nat.floor (2 * (n : ℝ) * (1 - ε)) - 4 : ℕ) : ℝ) * (1 - δ) ≥ 2 * (n : ℝ) * c := by
  let r : ℝ := (1 - ε) * (1 - δ) - c
  have hr : 0 < r := by dsimp [r]; linarith
  have h1ε : 0 < 1 - ε := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (5 / (2 * (1 - ε))) (5 * (1 - δ) / (2 * r)))
  refine eventually_atTop.2 ⟨max N 1, ?_⟩
  intro n hn
  have hnN : (N : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_max_left N 1) hn
  let x : ℝ := 2 * (n : ℝ) * (1 - ε)
  have hx5 : 5 ≤ x := by
    have hltN : 5 / (2 * (1 - ε)) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have hlt : 5 / (2 * (1 - ε)) < (n : ℝ) := lt_of_lt_of_le hltN hnN
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - ε))).mp hlt
    dsimp [x]
    nlinarith
  have hfloor5 : 5 ≤ Nat.floor x := by
    by_contra h
    have hle : Nat.floor x ≤ 4 := by omega
    have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    have hleR : ((Nat.floor x : ℝ) + 1) ≤ 5 := by
      exact_mod_cast (show Nat.floor x + 1 ≤ 5 by omega)
    linarith
  have hcast : ((Nat.floor x - 4 : ℕ) : ℝ) = (Nat.floor x : ℝ) - 4 := by
    rw [Nat.cast_sub (by omega : 4 ≤ Nat.floor x)]
    norm_num
  have hfloor_gt : x - 1 < (Nat.floor x : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hstep : x - 5 < ((Nat.floor x - 4 : ℕ) : ℝ) := by
    rw [hcast]
    linarith
  have hmul : (x - 5) * (1 - δ) ≤ ((Nat.floor x - 4 : ℕ) : ℝ) * (1 - δ) :=
    mul_le_mul_of_nonneg_right hstep.le h1δ.le
  have hn_gt : 5 * (1 - δ) / (2 * r) < (n : ℝ) := by
    have hltN : 5 * (1 - δ) / (2 * r) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    exact lt_of_lt_of_le hltN hnN
  have h2nr : 5 * (1 - δ) < 2 * (n : ℝ) * r := by
    have hm := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mp hn_gt
    linarith
  have hxmul : x * (1 - δ) = 2 * (n : ℝ) * c + 2 * (n : ℝ) * r := by
    dsimp [x, r]
    ring
  have hgoal : 2 * (n : ℝ) * c ≤ (x - 5) * (1 - δ) := by
    have hxsplit : x * (1 - δ) = (x - 5) * (1 - δ) + 5 * (1 - δ) := by ring
    linarith
  exact hgoal.trans hmul

private noncomputable def lbv_ratI (q : ℚ) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ)

private lemma lbv_ratI_coe_of_mem {q : ℚ} (hq : (q : ℝ) ∈ Icc (0 : ℝ) 1) :
    (lbv_ratI q : ℝ) = (q : ℝ) := by
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ) : ℝ) = (q : ℝ)
  rw [Set.projIcc_of_mem zero_le_one hq]

private lemma lbv_exists_rat_gt_lt_one {t : I} (ht1 : (t : ℝ) < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ q : ℚ, (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 ∧ (q : ℝ) < (t : ℝ) + ρ := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min ht1 (lt_add_of_pos_right (t : ℝ) hρ))
  exact ⟨q, hq1, (lt_min_iff.mp hq2).1, (lt_min_iff.mp hq2).2⟩

open scoped Classical in
private noncomputable def lbv_pldAt (q i : I) (g : D 1 ℝ) : ℝ :=
  if NoNegJump g then (exists_measurable_pathLoopDist (1 : ℝ) i q).choose g else 0

private lemma lbv_pldAt_eq_pathLoopDist {g : D 1 ℝ} (hg : NoNegJump g) (q i : I) :
    lbv_pldAt q i g = pathLoopDist 1 g i q := by
  unfold lbv_pldAt
  rw [ite_eq_left hg]
  exact ((exists_measurable_pathLoopDist (1 : ℝ) i q).choose_spec.2 g hg).symm

private lemma lbv_measurable_pldAt (q i : I) : Measurable fun g : D 1 ℝ => lbv_pldAt q i g := by
  unfold lbv_pldAt
  exact Measurable.ite measurableSet_noNegJump
    ((exists_measurable_pathLoopDist (1 : ℝ) i q).choose_spec.1) measurable_const

private lemma lbv_continuous_pldAt (q : I) (g : D 1 ℝ) :
    Continuous (fun i : I => lbv_pldAt q i g) := by
  by_cases hg : NoNegJump g
  · have hfun : (fun i : I => lbv_pldAt q i g) = fun i : I => pathLoopDist 1 g i q := by
      funext i
      exact lbv_pldAt_eq_pathLoopDist hg q i
    rw [hfun]
    obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := g) (a := 1) hg (by norm_num)
    have hcont : Continuous (fun i : I => d.distance i q) :=
      d.continuous_distance.comp (continuous_id.prodMk continuous_const)
    have hpd : (fun i : I => pathLoopDist 1 g i q) = fun i : I => d.distance i q := by
      funext i
      rw [← hd]
    rwa [hpd]
  · have hfun : (fun i : I => lbv_pldAt q i g) = fun _ : I => (0 : ℝ) := by
      funext i
      simp [lbv_pldAt, hg]
    rw [hfun]
    exact continuous_const

private lemma lbv_measurable_pldAt_uncurry (q : I) :
    Measurable (fun p : I × D 1 ℝ => lbv_pldAt q p.1 p.2) :=
  measurable_uncurry_of_continuous_of_measurable
    (α := D 1 ℝ) (β := ℝ) (ι := I)
    (u := fun (i : I) (g : D 1 ℝ) => lbv_pldAt q i g)
    (fun g => lbv_continuous_pldAt q g)
    (fun i => lbv_measurable_pldAt q i)

private lemma lbv_measurable_pldAt_prod (q : I) :
    Measurable (fun p : D 1 ℝ × I => lbv_pldAt q p.2 p.1) := by
  refine (measurable_swap_iff (α := D 1 ℝ) (β := I) (γ := ℝ)
    (f := fun p : D 1 ℝ × I => lbv_pldAt q p.2 p.1)).mp ?_
  simpa only [Function.comp_def, Prod.swap] using (lbv_measurable_pldAt_uncurry q)

private noncomputable def lbv_subGoodPair (T : LevyTriple) (k n : ℕ) : Set (D 1 ℝ × I) :=
  {p | ∀ q : ℚ,
    ¬ ((p.2 : ℝ) < (lbv_ratI q : ℝ) ∧
      lbv_pldAt (lbv_ratI q) p.2 p.1 < (2 : ℝ) ^ (-(n : ℝ))) ∨
    ((lbv_ratI q : ℝ) - (p.2 : ℝ) ≤
      (T.psi ((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / ((k : ℝ) + 2)))))⁻¹)}

private lemma lbv_measurableSet_subGoodPair (T : LevyTriple) (k n : ℕ) :
    MeasurableSet (lbv_subGoodPair T k n) := by
  have hval : Measurable (fun p : D 1 ℝ × I => (p.2 : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  let c : ℝ := (2 : ℝ) ^ (-(n : ℝ))
  let b : ℝ := (T.psi ((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / ((k : ℝ) + 2)))))⁻¹
  have hset : lbv_subGoodPair T k n =
      ⋂ q : ℚ, ({p : D 1 ℝ × I |
        (p.2 : ℝ) < (lbv_ratI q : ℝ) ∧ lbv_pldAt (lbv_ratI q) p.2 p.1 < c}ᶜ ∪
        {p : D 1 ℝ × I | (lbv_ratI q : ℝ) - (p.2 : ℝ) ≤ b}) := by
    ext p
    simp only [lbv_subGoodPair, mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, c, b]
  rw [hset]
  apply MeasurableSet.iInter
  intro q
  have h1 : MeasurableSet {p : D 1 ℝ × I |
      (p.2 : ℝ) < (lbv_ratI q : ℝ) ∧ lbv_pldAt (lbv_ratI q) p.2 p.1 < c} := by
    exact (measurableSet_lt hval measurable_const).inter
      (measurableSet_lt (lbv_measurable_pldAt_prod (lbv_ratI q)) measurable_const)
  have h2 : MeasurableSet {p : D 1 ℝ × I | (lbv_ratI q : ℝ) - (p.2 : ℝ) ≤ b} :=
    measurableSet_le (measurable_const.sub hval) measurable_const
  exact h1.compl.union h2

private noncomputable def lbv_subGoodEventually (T : LevyTriple) (k : ℕ) : Set (D 1 ℝ × I) :=
  {p | ∀ᶠ n : ℕ in atTop, p ∈ lbv_subGoodPair T k n}

private lemma lbv_measurableSet_subGoodEventually (T : LevyTriple) (k : ℕ) :
    MeasurableSet (lbv_subGoodEventually T k) := by
  have hset : lbv_subGoodEventually T k =
      ⋃ N : ℕ, ⋂ n : {n : ℕ // N ≤ n}, lbv_subGoodPair T k n.1 := by
    ext p
    simp only [lbv_subGoodEventually, mem_ofPred_eq, Filter.eventually_atTop,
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
  exact lbv_measurableSet_subGoodPair T k n.1

private noncomputable def lbv_rightBoundGood (T : LevyTriple) (k : ℕ) : Set (D 1 ℝ) :=
  {e | volume {u : I | (e, u) ∈ (lbv_subGoodEventually T k)ᶜ} = 0}

private lemma lbv_measurableSet_rightBoundGood (T : LevyTriple) (k : ℕ) :
    MeasurableSet (lbv_rightBoundGood T k) := by
  have hS : MeasurableSet (lbv_subGoodEventually T k).compl :=
    (lbv_measurableSet_subGoodEventually T k).compl
  have hm : Measurable (fun e : D 1 ℝ =>
      volume {u : I | (e, u) ∈ (lbv_subGoodEventually T k)ᶜ}) := by
    change Measurable (fun e : D 1 ℝ =>
      volume (Prod.mk e ⁻¹' (lbv_subGoodEventually T k)ᶜ))
    exact measurable_measure_prodMk_left (ν := (volume : Measure I)) hS
  exact hm (measurableSet_singleton (0 : ENNReal))

private noncomputable def lbv_rightBoundProperty (T : LevyTriple) : Set (D 1 ℝ) :=
  {e | NoNegJump e ∧ ∀ k : ℕ, e ∈ lbv_rightBoundGood T k}

private lemma lbv_measurableSet_rightBoundProperty (T : LevyTriple) :
    MeasurableSet (lbv_rightBoundProperty T) := by
  have hset : lbv_rightBoundProperty T =
      {e : D 1 ℝ | NoNegJump e} ∩ ⋂ k : ℕ, lbv_rightBoundGood T k := by
    ext e
    simp only [lbv_rightBoundProperty, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [hset]
  exact measurableSet_noNegJump.inter
    (MeasurableSet.iInter fun k => lbv_measurableSet_rightBoundGood T k)

private lemma lbv_subGoodPair_sub_le {T : LevyTriple} {e : D 1 ℝ} (hno : NoNegJump e)
    {k n : ℕ} {u : I} (hp : (e, u) ∈ lbv_subGoodPair T k n) :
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
    have hrat : lbv_ratI q = (1 : I) := by
      apply Subtype.ext
      simpa [q] using lbv_ratI_coe_of_mem hqmem
    have ht_eq : t = (1 : I) := Subtype.ext ht1
    have hqeq : lbv_ratI q = t := hrat.trans ht_eq.symm
    have huq : (u : ℝ) < (lbv_ratI q : ℝ) := by
      rw [hqeq]
      exact hut
    have hdistq : pathLoopDist 1 e u (lbv_ratI q) < c := by
      rw [hqeq]
      exact hdist
    have hpldq : lbv_pldAt (lbv_ratI q) u e < c := by
      rw [lbv_pldAt_eq_pathLoopDist hno]
      exact hdistq
    rcases hp q with hneg | hle
    · exact (hneg ⟨huq, hpldq⟩).elim
    · have hqreal : (lbv_ratI q : ℝ) = (q : ℝ) := lbv_ratI_coe_of_mem hqmem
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
    obtain ⟨q, hqt, hq1, hqplus⟩ := lbv_exists_rat_gt_lt_one ht_lt_one hρpos
    have hq0 : 0 ≤ (q : ℝ) := le_trans t.2.1 hqt.le
    have hqmem : (q : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hq0, hq1.le⟩
    have hqrat : (lbv_ratI q : ℝ) = (q : ℝ) := lbv_ratI_coe_of_mem hqmem
    have hqdist : dist (lbv_ratI q) t < ρ := by
      rw [lbv_dist_I_eq]
      rw [hqrat]
      have hqsub : (0 : ℝ) < (q : ℝ) - (t : ℝ) := sub_pos.mpr hqt
      rw [abs_of_pos hqsub]
      linarith
    have hdiff := hρ hqdist
    rw [Real.dist_eq] at hdiff
    have hdiff_upper := (abs_lt.mp hdiff).2
    have hdq_lt : d.distance u (lbv_ratI q) < c := by linarith
    have hdistq : pathLoopDist 1 e u (lbv_ratI q) < c := by
      rwa [hpath u (lbv_ratI q)]
    have hpldq : lbv_pldAt (lbv_ratI q) u e < c := by
      rw [lbv_pldAt_eq_pathLoopDist hno]
      exact hdistq
    have huq : (u : ℝ) < (lbv_ratI q : ℝ) := by
      rw [hqrat]
      linarith
    rcases hp q with hneg | hle
    · exact (hneg ⟨huq, hpldq⟩).elim
    · rw [hqrat] at hle
      linarith

private lemma lbv_ae_sub_le_of_mem_rightBoundGood {T : LevyTriple} {e : D 1 ℝ}
    (hno : NoNegJump e) {k : ℕ} (hk : e ∈ lbv_rightBoundGood T k) :
    ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop, ∀ t : I, (u : ℝ) < (t : ℝ) →
      pathLoopDist 1 e u t < (2 : ℝ) ^ (-(n : ℝ)) →
      (t : ℝ) - (u : ℝ) ≤
        (T.psi ((2 : ℝ) ^ ((n : ℝ) * (1 - 1 / ((k : ℝ) + 2)))))⁻¹ := by
  rw [lbv_rightBoundGood] at hk
  change volume {u : I | (e, u) ∈ (lbv_subGoodEventually T k)ᶜ} = 0 at hk
  have hu : ∀ᵐ u : I, (e, u) ∈ lbv_subGoodEventually T k := by
    rw [ae_iff]
    simpa only [Set.mem_compl_iff] using hk
  filter_upwards [hu] with u hu
  exact hu.mono fun n hn => lbv_subGoodPair_sub_le hno hn

private lemma lbv_ae_fst_of_isLabelledLaw {a : ℝ} {R : Measure (D 1 ℝ)} [IsProbabilityMeasure R]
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

private lemma lbv_rpow_three_mul_lt_two_pow {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {n m : ℕ} (hm : (m : ℝ) ≤ 2 * (n : ℝ) * (1 - ε) - 4) :
    (3 * (2 : ℝ) ^ (-(n : ℝ))) ^ (2 * (1 - ε)) < (2 : ℝ) ^ (-(m : ℝ)) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h3pos : (0 : ℝ) ≤ 3 := by norm_num
  have h2npos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ)) := by positivity
  have hexp0 : 0 < 2 * (1 - ε) := by linarith
  have hsplit : (3 * (2 : ℝ) ^ (-(n : ℝ))) ^ (2 * (1 - ε)) =
      3 ^ (2 * (1 - ε)) * ((2 : ℝ) ^ (-(n : ℝ))) ^ (2 * (1 - ε)) := by
    rw [Real.mul_rpow h3pos h2npos]
  have h2neg : ((2 : ℝ) ^ (-(n : ℝ))) ^ (2 * (1 - ε)) =
      (2 : ℝ) ^ (-2 * (n : ℝ) * (1 - ε)) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ))]
    congr 1
    ring
  have h3 : 3 ^ (2 * (1 - ε)) < (2 : ℝ) ^ 4 := by
    have h34 : (3 : ℝ) ^ (2 * (1 - ε)) < (4 : ℝ) ^ (2 * (1 - ε)) :=
      Real.rpow_lt_rpow h3pos (by norm_num) hexp0
    have h4 : (4 : ℝ) ^ (2 * (1 - ε)) = (2 : ℝ) ^ (4 * (1 - ε)) := by
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (2 : ℝ))]
      congr 1
      ring
    have hlt : (2 : ℝ) ^ (4 * (1 - ε)) < (2 : ℝ) ^ 4 := by
      have hraw : (2 : ℝ) ^ (4 * (1 - ε)) < (2 : ℝ) ^ (4 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
      have h4r : (2 : ℝ) ^ (4 : ℝ) = (2 : ℝ) ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hraw.trans_eq h4r
    exact h34.trans (h4.trans_lt hlt)
  have hcomb : (2 : ℝ) ^ 4 * (2 : ℝ) ^ (-2 * (n : ℝ) * (1 - ε)) =
      (2 : ℝ) ^ (4 + (-2 * (n : ℝ) * (1 - ε))) := by
    rw [show (2 : ℝ) ^ 4 = (2 : ℝ) ^ ((4 : ℕ) : ℝ) from (Real.rpow_natCast (2 : ℝ) 4).symm]
    rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num]
    rw [← Real.rpow_add h2pos]
  have hexp_le : 4 + (-2 * (n : ℝ) * (1 - ε)) ≤ -(m : ℝ) := by
    have hneg := neg_le_neg hm
    have hrew : -(2 * (n : ℝ) * (1 - ε) - 4) = 4 + (-2 * (n : ℝ) * (1 - ε)) := by ring
    linarith
  have hle : (2 : ℝ) ^ (4 + (-2 * (n : ℝ) * (1 - ε))) ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
  calc
    (3 * (2 : ℝ) ^ (-(n : ℝ))) ^ (2 * (1 - ε))
        = 3 ^ (2 * (1 - ε)) * ((2 : ℝ) ^ (-(n : ℝ))) ^ (2 * (1 - ε)) := hsplit
    _ = 3 ^ (2 * (1 - ε)) * (2 : ℝ) ^ (-2 * (n : ℝ) * (1 - ε)) := by rw [h2neg]
    _ < (2 : ℝ) ^ 4 * (2 : ℝ) ^ (-2 * (n : ℝ) * (1 - ε)) := by
      exact mul_lt_mul_of_pos_right h3 (by positivity)
    _ = (2 : ℝ) ^ (4 + (-2 * (n : ℝ) * (1 - ε))) := hcomb
    _ ≤ (2 : ℝ) ^ (-(m : ℝ)) := hle

/-- For a random pseudo-distance with the separation property, defined jointly with the excursion and its labels, the balls
around a typical point have the volume bound of Proposition 4.2. -/
theorem IsBridgeLaw.ae_volume_ball_lt_of_separates (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {Λ : ProbabilityMeasure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))}
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) ((Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))).map Prod.fst))
    (hsep : ∀ᵐ x ∂(Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))), x.2 ∈ pseudometricCodes ∧
      Separates x.1.1 x.1.2 fun s t => x.2 (s, t)) :
    ∀ᵐ x ∂(Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))), ∀ᵐ u : I, ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ᶠ n : ℕ in atTop, volume {t : I | x.2 (u, t) ≤ (2 : ℝ) ^ (-(n : ℝ))} <
        ENNReal.ofReal (T.psi ((2 : ℝ) ^ (2 * (n : ℝ) * (1 - δ))))⁻¹ := by
  let L : Measure (D 1 ℝ × C(I, ℝ)) :=
    (Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))).map Prod.fst
  let R : Measure (D 1 ℝ) := (Q : Measure (D 1 ℝ)).map vervaatD
  have hno_Q : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), NoNegJump (vervaatD f) :=
    hQ.ae_noNegJump_vervaatD hT hX hint
  have hsubQ := hQ.ae_sub_le_of_pathLoopDist_lt hT hX hint
  have hRB_Q : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), vervaatD f ∈ lbv_rightBoundProperty T := by
    have hRB_each : ∀ k : ℕ, ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), vervaatD f ∈ lbv_rightBoundGood T k := by
      intro k
      have hη0 : 0 < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
      have hη1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      filter_upwards [hsubQ, hno_Q] with f hf hno
      have hfη := hf (1 / ((k : ℝ) + 2)) hη0 hη1
      have hu : ∀ᵐ u : I, (vervaatD f, u) ∈ lbv_subGoodEventually T k := by
        filter_upwards [hfη] with u hu
        refine hu.mono ?_
        intro n hn q
        by_cases huq : (u : ℝ) < (lbv_ratI q : ℝ)
        · by_cases hdq : lbv_pldAt (lbv_ratI q) u (vervaatD f) < (2 : ℝ) ^ (-(n : ℝ))
          · have hdq' : pathLoopDist 1 (vervaatD f) u (lbv_ratI q) < (2 : ℝ) ^ (-(n : ℝ)) := by
              rwa [lbv_pldAt_eq_pathLoopDist hno] at hdq
            have hle := hn (lbv_ratI q) huq hdq'
            exact Or.inr hle
          · exact Or.inl (fun h => hdq h.2)
        · exact Or.inl (fun h => huq h.1)
      have hzero : volume {u : I | (vervaatD f, u) ∈ (lbv_subGoodEventually T k)ᶜ} = 0 := by
        have hzero' := ae_iff.mp hu
        change volume {u : I | (vervaatD f, u) ∉ lbv_subGoodEventually T k} = 0 at hzero'
        simpa only [Set.mem_compl_iff] using hzero'
      exact hzero
    filter_upwards [hno_Q, ae_all_iff.2 hRB_each] with f hno hall
    exact ⟨hno, hall⟩
  have hRB_R : ∀ᵐ e : D 1 ℝ ∂R, e ∈ lbv_rightBoundProperty T :=
    (ae_map_iff measurable_vervaatD.aemeasurable (lbv_measurableSet_rightBoundProperty T)).mpr hRB_Q
  have hRB_L : ∀ᵐ p ∂L, p.1 ∈ lbv_rightBoundProperty T :=
    lbv_ae_fst_of_isLabelledLaw hL (lbv_measurableSet_rightBoundProperty T) hRB_R
  have hsepPair_L : ∀ᵐ p ∂L, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᵐ u : I,
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ a b : I,
        SeparatingPair p.1 a u b ∧ p.2 a ≤ p.2 u - r ∧ p.2 b ≤ p.2 u - r ∧
          pathLoopDist 1 p.1 u b ≤ r ^ (2 * (1 - ε)) :=
    IsBridgeLaw.ae_exists_separatingPair hT hX hint hQ hL
  have hprop_L : ∀ᵐ p ∂L,
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᵐ u : I,
        ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ a b : I,
          SeparatingPair p.1 a u b ∧ p.2 a ≤ p.2 u - r ∧ p.2 b ≤ p.2 u - r ∧
            pathLoopDist 1 p.1 u b ≤ r ^ (2 * (1 - ε))) ∧
      p.1 ∈ lbv_rightBoundProperty T := by
    filter_upwards [hsepPair_L, hRB_L] with p hp hrb
    exact ⟨hp, hrb⟩
  have hprop_Λ : ∀ᵐ x ∂(Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))),
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᵐ u : I,
        ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ a b : I,
          SeparatingPair x.1.1 a u b ∧ x.1.2 a ≤ x.1.2 u - r ∧ x.1.2 b ≤ x.1.2 u - r ∧
            pathLoopDist 1 x.1.1 u b ≤ r ^ (2 * (1 - ε))) ∧
      x.1.1 ∈ lbv_rightBoundProperty T :=
    ae_of_ae_map measurable_fst.aemeasurable hprop_L
  filter_upwards [hsep, hprop_Λ] with x hx hxprop
  let D : CodedMetricMeasure.ContinuousPseudometric I := codePseudometric x.2 hx.1
  have hae : ∀ c : ℝ, 0 < c → c < 1 → ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop, ∀ t : I, u < t →
      D.distance u t ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) →
      (t : ℝ) - u ≤ (T.psi ((2 : ℝ) ^ (2 * (n : ℝ) * c)))⁻¹ := by
    intro c hc0 hc1
    obtain ⟨Lψ, hLψ1, hψpos, hψmono⟩ := exists_psi_pos_strictMonoOn hT
    let ε : ℝ := (1 - c) / 4
    have hε0 : 0 < ε := by dsimp [ε]; linarith
    have hε1 : ε < 1 := by dsimp [ε]; linarith
    have hεq : ε < 1 / 4 := by dsimp [ε]; linarith
    obtain ⟨j, hjlt⟩ := lbv_exists_one_div_add_two_lt (δ := (1 - c) / 4) (by linarith)
    let δj : ℝ := 1 / ((j : ℝ) + 2)
    have hδj_pos : 0 < δj := by dsimp [δj]; positivity
    have hδj_lt1 : δj < 1 := by dsimp [δj]; linarith
    have hprod_gt : c < (1 - ε) * (1 - δj) := by
      have h1ε : 1 - ε = (3 + c) / 4 := by dsimp [ε]; ring
      have h1δ : (3 + c) / 4 < 1 - δj := by dsimp [δj]; linarith
      have hpos : 0 < (3 + c) / 4 := by linarith
      have hmul : ((3 + c) / 4) * ((3 + c) / 4) < (1 - ε) * (1 - δj) := by
        rw [h1ε]
        exact mul_lt_mul_of_pos_left h1δ hpos
      have hsquare : c < ((3 + c) / 4) * ((3 + c) / 4) := by
        have hdiff : ((3 + c) / 4) * ((3 + c) / 4) - c = ((1 - c) * (9 - c)) / 16 := by ring
        have hpos2 : 0 < ((1 - c) * (9 - c)) / 16 := by
          apply div_pos
          · exact mul_pos (by linarith) (by linarith)
          · norm_num
        linarith
      linarith
    have hpair_ev := hxprop.1 ε hε0 hε1
    have hRBj : x.1.1 ∈ lbv_rightBoundGood T j := hxprop.2.2 j
    have hno_e : NoNegJump x.1.1 := hxprop.2.1
    have hsub_ev := lbv_ae_sub_le_of_mem_rightBoundGood (T := T) hno_e hRBj
    filter_upwards [hpair_ev, hsub_ev] with u hpair_u hsub_u
    have hgap_ev := lbv_eventually_floor_sub_mul_ge (c := c) (ε := ε) (δ := δj)
      hε1 hδj_lt1 hprod_gt
    have harg_ev : ∀ᶠ n : ℕ in atTop, Lψ ≤ (2 : ℝ) ^ (2 * (n : ℝ) * c) := by
      have hb := lbv_eventually_rpow_two_ge (b := 2 * c) (L := Lψ) (by linarith : 0 < 2 * c)
      filter_upwards [hb] with n hn
      rwa [show (n : ℝ) * (2 * c) = 2 * (n : ℝ) * c by ring] at hn
    have hr_tendsto : Tendsto (fun n : ℕ => 3 * (2 : ℝ) ^ (-(n : ℝ))) atTop (𝓝[>] (0 : ℝ)) := by
      have hpow : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hpow' : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ))) atTop (𝓝 0) := by
        simpa only [lbv_inv_two_pow_eq] using hpow
      have h3 : Tendsto (fun n : ℕ => 3 * (2 : ℝ) ^ (-(n : ℝ))) atTop (𝓝 (3 * 0)) :=
        tendsto_const_nhds.mul hpow'
      rw [mul_zero] at h3
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h3
        (Filter.Eventually.of_forall fun n => by
          show (0 : ℝ) < 3 * (2 : ℝ) ^ (-(n : ℝ))
          positivity)
    rw [Filter.eventually_atTop] at hsub_u
    obtain ⟨Nsub, hNsub⟩ := hsub_u
    have hr_ev : ∀ᶠ n : ℕ in atTop, ∃ a b : I,
        SeparatingPair x.1.1 a u b ∧
          x.1.2 a ≤ x.1.2 u - (3 * (2 : ℝ) ^ (-(n : ℝ))) ∧
          x.1.2 b ≤ x.1.2 u - (3 * (2 : ℝ) ^ (-(n : ℝ))) ∧
          pathLoopDist 1 x.1.1 u b ≤ (3 * (2 : ℝ) ^ (-(n : ℝ))) ^ (2 * (1 - ε)) :=
      hr_tendsto.eventually hpair_u
    filter_upwards [hr_ev, hgap_ev, harg_ev, eventually_ge_atTop (max Nsub 10)] with
      n hnsep hgapn harg_L hnlarge
    obtain ⟨a, b, hpair, hza, hzb, hpath⟩ := hnsep
    let xexp : ℝ := 2 * (n : ℝ) * (1 - ε)
    let m : ℕ := Nat.floor xexp - 4
    have hnNsub : Nsub ≤ n := le_trans (le_max_left Nsub 10) hnlarge
    have hn10 : 10 ≤ n := le_trans (le_max_right Nsub 10) hnlarge
    have hm_ge_n : n ≤ m := by
      have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
      have hx_ge : (n : ℝ) + 4 ≤ xexp := by
        dsimp [xexp]
        nlinarith
      have hfloor_ge : n + 4 ≤ Nat.floor xexp := by
        apply Nat.le_floor
        push_cast
        exact hx_ge
      dsimp [m]
      omega
    have hm_ge_Nsub : Nsub ≤ m := le_trans hnNsub hm_ge_n
    have hmle : (m : ℝ) ≤ 2 * (n : ℝ) * (1 - ε) - 4 := by
      have hfloor_le : (Nat.floor xexp : ℝ) ≤ xexp :=
        Nat.floor_le (by dsimp [xexp]; positivity)
      have hfloor_ge4 : 4 ≤ Nat.floor xexp := by
        have : 4 ≤ n + 4 := by omega
        exact le_trans this (by
          have hfloor_ge : n + 4 ≤ Nat.floor xexp := by
            apply Nat.le_floor
            push_cast
            have hnR : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
            have hx_ge : (n : ℝ) + 4 ≤ xexp := by
              dsimp [xexp]
              nlinarith
            exact hx_ge
          exact hfloor_ge)
      have hmcast : (m : ℝ) = (Nat.floor xexp : ℝ) - 4 := by
        dsimp [m]
        rw [Nat.cast_sub hfloor_ge4]
        norm_num
      rw [hmcast]
      dsimp [xexp] at hfloor_le
      linarith
    have hdist_ub : pathLoopDist 1 x.1.1 u b < (2 : ℝ) ^ (-(m : ℝ)) :=
      hpath.trans_lt (lbv_rpow_three_mul_lt_two_pow hε0 hε1 hmle)
    have hsub_ball : (t : I) → u < t → D.distance u t ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) →
        (t : ℝ) - u ≤ (T.psi ((2 : ℝ) ^ (2 * (n : ℝ) * c)))⁻¹ := by
      intro t hut hdist
      have hsub_b : t ≤ b := by
        by_contra htb
        have hbt : b < t := lt_of_not_ge htb
        have hsep_le := hx.2 a u b t hpair (Or.inr hbt)
        have hsep_le' : x.1.2 u - max (x.1.2 a) (x.1.2 b) ≤ D.distance u t := hsep_le
        have hmax : max (x.1.2 a) (x.1.2 b) ≤ x.1.2 u - (3 * (2 : ℝ) ^ (-(n : ℝ))) :=
          max_le hza hzb
        have hlow : (3 * (2 : ℝ) ^ (-(n : ℝ))) ≤ D.distance u t := by linarith
        have hdist_lt_r : D.distance u t ≤ 2 * (2 : ℝ) ^ (-(n : ℝ)) := hdist
        have h2lt3 : 2 * (2 : ℝ) ^ (-(n : ℝ)) < 3 * (2 : ℝ) ^ (-(n : ℝ)) := by
          have hpowpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
          linarith
        linarith
      have hub : (u : ℝ) < (b : ℝ) := lt_of_lt_of_le hut hsub_b
      have hbu := hNsub m hm_ge_Nsub b hub hdist_ub
      have hgapn' : (m : ℝ) * (1 - δj) ≥ 2 * (n : ℝ) * c := hgapn
      have harg2 : (2 : ℝ) ^ (2 * (n : ℝ) * c) ≤ (2 : ℝ) ^ ((m : ℝ) * (1 - δj)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hgapn'
      have harg1_pos : 0 < T.psi ((2 : ℝ) ^ (2 * (n : ℝ) * c)) := hψpos _ harg_L
      have harg2_ge_L : Lψ ≤ (2 : ℝ) ^ ((m : ℝ) * (1 - δj)) := harg_L.trans harg2
      have hinv_le : (T.psi ((2 : ℝ) ^ ((m : ℝ) * (1 - δj))))⁻¹ ≤
          (T.psi ((2 : ℝ) ^ (2 * (n : ℝ) * c)))⁻¹ :=
        inv_anti₀ harg1_pos (hψmono.monotoneOn harg_L harg2_ge_L harg2)
      have hbu_le : (b : ℝ) - (u : ℝ) ≤ (T.psi ((2 : ℝ) ^ (2 * (n : ℝ) * c)))⁻¹ :=
        hbu.trans hinv_le
      have htbR : (t : ℝ) ≤ (b : ℝ) := by exact_mod_cast hsub_b
      have htu : (t : ℝ) - (u : ℝ) ≤ (b : ℝ) - (u : ℝ) := by linarith
      exact htu.trans hbu_le
    exact hsub_ball
  have hball := ae_volume_closedBall_lt_inv_psi (p := 2) hT D
    (by norm_num : (0 : ℝ) < 2) hae
  simpa only [D, codePseudometric] using hball

end LevyMaps
