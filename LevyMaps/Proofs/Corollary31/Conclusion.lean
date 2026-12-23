module

public import LevyMaps.Proofs.Corollary31.DriftBridge
public import LevyMaps.Proofs.Corollary31.ContinuousRecord
public import LevyMaps.Proofs.Corollary31.FiniteCoding
public import LevyMaps.Proofs.Corollary31.Parameters
public import LevyMaps.Proofs.Theorem21.LooptreeLimit
public import LevyMaps.Proofs.Corollary31.WordLimit

/-!
# The two steps of Corollary 3.1
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

private noncomputable instance cor31ConclusionPointedMapFinite (n : ℕ) : Finite (PointedMap n) :=
  BGW.RandomMaps.OrientedRootedPointedBipartiteMap.instFinite n

private noncomputable instance cor31ConclusionPointedMapFintype (n : ℕ) : Fintype (PointedMap n) :=
  Fintype.ofFinite _

private instance cor31ConclusionListIntMeasurableSpace : MeasurableSpace (List ℤ) := ⊤

private lemma cor31_dependsOnFaceDegrees (R : Cor31Regime) (k : ℕ) :
    DependsOnFaceDegrees (R.mapLaw k).toMeasure := by
  exact (Cor31.finiteCodingLaw R k).1

private lemma cor31_intIncrement_ne_zero (R : Cor31Regime) (k : ℕ) :
    intIncrementLaw R.ν.toMeasure (R.N k + 1) (bicondBridgeEvent (R.N k) (R.K k)) ≠ 0 := by
  exact (Cor31.finiteCodingLaw R k).2.1

private lemma cor31_mapBridgeWordLaw_eq_bicond (R : Cor31Regime) (k : ℕ) :
    Cor31.mapBridgeWordLaw (n := R.N k) (R.mapLaw k).toMeasure =
      bicondBridgeWordLaw R.ν (R.N k) (R.K k) := by
  exact (Cor31.finiteCodingLaw R k).2.2.1

private lemma cor31_increments_law_eq (R : Cor31Regime) (k : ℕ) :
    letI _cor31ListMeasurableSpace : MeasurableSpace (List ℤ) := ⊤
    (R.mapLaw k).toMeasure.map (fun M => M.treeCode.tree.tree.increments) =
      (bicondBridgeWordLaw R.ν (R.N k) (R.K k)).map
        (fun x => let w := List.ofFn x; w.rotate (vervaatIndex w)) := by
  exact (Cor31.finiteCodingLaw R k).2.2.2

private def cor31BicondLaw (R : Cor31Regime) (k : ℕ) :
    ProbabilityMeasure (Fin (R.N k + 1) → ℤ) :=
  ⟨bicondBridgeWordLaw R.ν (R.N k) (R.K k),
    ProbabilityTheory.cond_isProbabilityMeasure (cor31_intIncrement_ne_zero R k)⟩

private def cor31Degree (R : Cor31Regime) (k : ℕ) :
    (Fin (R.N k + 1) → ℤ) → (Fin (R.N k + 1) → ℕ) :=
  fun y i => Int.toNat (y i + 1)

private def cor31DegreeLaw (R : Cor31Regime) (k : ℕ) :
    ProbabilityMeasure (Fin (R.N k + 1) → ℕ) :=
  (cor31BicondLaw R k).map (cor31Degree R k)

private lemma cor31_bicondBridgeEvent_precomp_iff {n K : ℕ} (x : Fin (n + 1) → ℤ)
    (p : Equiv.Perm (Fin (n + 1))) :
    (fun i => x (p i)) ∈ bicondBridgeEvent n K ↔ x ∈ bicondBridgeEvent n K := by
  simp only [bicondBridgeEvent, Set.mem_ofPred_eq]
  have hsum : (∑ i, (fun i => x (p i)) i) = ∑ i, x i :=
    Equiv.sum_comp p (fun i => x i)
  have hcard : (Finset.univ.filter fun i : Fin (n + 1) => (fun i => x (p i)) i = -1).card =
      (Finset.univ.filter fun i : Fin (n + 1) => x i = -1).card := by
    refine Finset.card_nbij (fun i : Fin (n + 1) => p i) ?_ ?_ ?_
    · intro i hi
      simpa using hi
    · intro i₁ _ i₂ _ h
      exact p.injective h
    · intro j hj
      refine ⟨p.symm j, ?_, p.apply_symm_apply j⟩
      simpa using hj
  rw [hsum, hcard]

private lemma cor31_bicondBridgeWordLaw_perm (R : Cor31Regime) (k : ℕ)
    (p : Equiv.Perm (Fin (R.N k + 1))) :
    (bicondBridgeWordLaw R.ν (R.N k) (R.K k)).map (fun y i => y (p i)) =
      bicondBridgeWordLaw R.ν (R.N k) (R.K k) := by
  classical
  let n := R.N k
  let N := n + 1
  let E := bicondBridgeEvent n (R.K k)
  let μ := intIncrementLaw R.ν.toMeasure N
  have hE : MeasurableSet E := (Set.to_countable _).measurableSet
  have hpos : μ E ≠ 0 := cor31_intIncrement_ne_zero R k
  have hμsing : ∀ z : Fin N → ℤ, μ {z} = ∏ i, R.ν (z i) := by
    intro z
    dsimp [μ, intIncrementLaw]
    rw [Measure.pi_singleton]
    apply Finset.prod_congr rfl
    intro i _
    exact PMF.toMeasure_apply_singleton R.ν (z i) (measurableSet_singleton _)
  apply Measure.ext_of_singleton
  intro y
  let P : (Fin N → ℤ) → (Fin N → ℤ) := fun x i => x (p i)
  have hP : Measurable P := measurable_of_countable _
  have hpre : P ⁻¹' {y} = {fun i => y (p.symm i)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, P]
    constructor
    · intro hx
      funext i
      have := congrFun hx (p.symm i)
      simpa [p.apply_symm_apply] using this
    · intro hx
      funext i
      have := congrFun hx (p i)
      simpa [p.symm_apply_apply] using this
  rw [Measure.map_apply hP (measurableSet_singleton y), hpre]
  change ProbabilityTheory.cond μ E {fun i => y (p.symm i)} =
    ProbabilityTheory.cond μ E {y}
  rw [ProbabilityTheory.cond_apply hE (μ := μ), ProbabilityTheory.cond_apply hE (μ := μ)]
  by_cases hy : y ∈ E
  · have hy' : (fun i => y (p.symm i)) ∈ E :=
      (cor31_bicondBridgeEvent_precomp_iff y p.symm).mpr hy
    have h1 : E ∩ {fun i => y (p.symm i)} = {fun i => y (p.symm i)} := by
      ext z; simp [hy']
    have h2 : E ∩ {y} = {y} := by ext z; simp [hy]
    rw [h1, h2]
    congr 1
    rw [hμsing (fun i => y (p.symm i)), hμsing y]
    exact Equiv.prod_comp p.symm (fun j => R.ν (y j))
  · have hy' : (fun i => y (p.symm i)) ∉ E := by
      intro h
      exact hy ((cor31_bicondBridgeEvent_precomp_iff y p.symm).mp h)
    have h1 : E ∩ {fun i => y (p.symm i)} = ∅ := by ext z; simp [hy']
    have h2 : E ∩ {y} = ∅ := by ext z; simp [hy]
    simp [h1, h2]

private lemma cor31DegreeLaw_perm (R : Cor31Regime) (k : ℕ)
    (p : Equiv.Perm (Fin (R.N k + 1))) :
    (cor31DegreeLaw R k).map (fun x => x ∘ p) = cor31DegreeLaw R k := by
  apply ProbabilityMeasure.toMeasure_injective
  change (((cor31BicondLaw R k).map (cor31Degree R k)).map (fun x => x ∘ p)).toMeasure =
    ((cor31BicondLaw R k).map (cor31Degree R k)).toMeasure
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rw [show (fun x => x ∘ p) ∘ (cor31Degree R k) =
      (cor31Degree R k) ∘ (fun y : Fin (R.N k + 1) → ℤ => fun i => y (p i)) by rfl]
  rw [← Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have hperm : ((cor31BicondLaw R k : Measure (Fin (R.N k + 1) → ℤ)).map
      (fun y i => y (p i))) = (cor31BicondLaw R k : Measure (Fin (R.N k + 1) → ℤ)) :=
    cor31_bicondBridgeWordLaw_perm R k p
  rw [hperm]

private lemma cor31_nu_ae_ge (R : Cor31Regime) :
    ∀ᵐ z ∂R.ν.toMeasure, (-1 : ℤ) ≤ z := by
  rw [ae_iff]
  have hset : {z : ℤ | ¬ (-1 : ℤ) ≤ z} = Iio (-1 : ℤ) := by
    ext z; simp
  rw [hset]
  rw [show Iio (-1 : ℤ) = ⋃ j : {j : ℤ // j < -1}, ({j.1} : Set ℤ) by
    ext z; simp]
  apply measure_iUnion_null
  intro j
  rw [PMF.toMeasure_apply_singleton R.ν j.1 (measurableSet_singleton _)]
  exact R.skipFree j.1 j.2

private lemma cor31_bicondLaw_ae_event (R : Cor31Regime) (k : ℕ) :
    ∀ᵐ y ∂bicondBridgeWordLaw R.ν (R.N k) (R.K k),
      y ∈ bicondBridgeEvent (R.N k) (R.K k) := by
  unfold bicondBridgeWordLaw
  exact ProbabilityTheory.ae_cond_mem (Set.to_countable _).measurableSet

private lemma cor31_bicondLaw_ae_ge (R : Cor31Regime) (k : ℕ) :
    ∀ᵐ y ∂bicondBridgeWordLaw R.ν (R.N k) (R.K k), ∀ i, (-1 : ℤ) ≤ y i := by
  let N := R.N k + 1
  have hraw : ∀ᵐ y ∂Measure.pi (fun _ : Fin N => R.ν.toMeasure),
      ∀ i, (-1 : ℤ) ≤ y i := by
    exact eventually_all.2 fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => R.ν.toMeasure)).eventually
        (cor31_nu_ae_ge R)
  unfold bicondBridgeWordLaw intIncrementLaw
  exact Measure.ae_smul_measure (ae_restrict_of_ae hraw) _

private lemma cor31DegreeLaw_sum (R : Cor31Regime) (k : ℕ) :
    ∀ᵐ x ∂(cor31DegreeLaw R k : Measure (Fin (R.N k + 1) → ℕ)),
      ∑ i, x i = R.N k := by
  have hEvent := cor31_bicondLaw_ae_event R k
  have hge := cor31_bicondLaw_ae_ge R k
  have hbad : ∀ᵐ y ∂bicondBridgeWordLaw R.ν (R.N k) (R.K k),
      ∑ i, cor31Degree R k y i = R.N k := by
    filter_upwards [hEvent, hge] with y hyE hyge
    have hcast : ∀ i, ((cor31Degree R k y i : ℕ) : ℤ) = y i + 1 := by
      intro i
      dsimp [cor31Degree]
      exact Int.toNat_of_nonneg (by have := hyge i; omega)
    apply Nat.cast_injective (R := ℤ)
    push_cast
    calc
      ∑ i, ((cor31Degree R k y i : ℕ) : ℤ) = ∑ i, (y i + 1) :=
        Finset.sum_congr rfl (fun i _ => hcast i)
      _ = (∑ i, y i) + ((R.N k + 1 : ℕ) : ℤ) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = -1 + ((R.N k + 1 : ℕ) : ℤ) := by rw [hyE.1]
      _ = (R.N k : ℤ) := by omega
  change ∀ᵐ x ∂(bicondBridgeWordLaw R.ν (R.N k) (R.K k)).map (cor31Degree R k),
      ∑ i, x i = R.N k
  rw [MeasureTheory.ae_map_iff (measurable_of_countable (cor31Degree R k)).aemeasurable
    ((Set.to_countable _).measurableSet : MeasurableSet {x : Fin (R.N k + 1) → ℕ | ∑ i, x i = R.N k})]
  exact hbad

private lemma cor31_indices (R : Cor31Regime) :
    BlumenthalGetoor.lowerIndex (stableDriftTriple R.α R.ϑ).psi = R.α ∧
      BlumenthalGetoor.upperIndex (stableDriftTriple R.α R.ϑ).psi = R.α := by
  have hpsi : ∀ l : ℝ, 0 ≤ l →
      (stableDriftTriple R.α R.ϑ).psi l = l ^ R.α + R.ϑ * l :=
    (Cor31.reduction_stableDriftBridge_spec.{0} (α := R.α) (ϑ := R.ϑ) R.alpha_mem).2.1
  have hlim : Tendsto (fun x : ℝ => (stableDriftTriple R.α R.ϑ).psi x / x ^ R.α)
      atTop (𝓝 1) := by
    have hbase := LevyMaps.BlumenthalGetoorBounds.tendsto_power_add_linear_div
      R.alpha_mem.1 R.ϑ
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hpsi x hx.le]
  exact LevyMaps.BlumenthalGetoorBounds.indices_eq_of_power_limit
    (zero_lt_one.trans R.alpha_mem.1) zero_lt_one hlim

private noncomputable def cor31WordLooptreeOfList (r : ℝ) (hr : 0 < r) (l : List ℤ) :
    MeasuredGHSpace.{0} :=
  let t : BGW.PlaneTree :=
    if h : ∃ t : BGW.PlaneTree, t.increments = l then h.choose else BGW.PlaneTree.leaf
  MeasuredGHSpace.scale r⁻¹ (inv_pos.mpr hr) (discreteLooptree t)

private lemma cor31WordLooptreeOfList_increments (r : ℝ) (hr : 0 < r) (t : BGW.PlaneTree) :
    cor31WordLooptreeOfList r hr t.increments =
      MeasuredGHSpace.scale r⁻¹ (inv_pos.mpr hr) (discreteLooptree t) := by
  have h : ∃ s : BGW.PlaneTree, s.increments = t.increments := ⟨t, rfl⟩
  dsimp [cor31WordLooptreeOfList]
  rw [dite_eq_left h, BGW.PlaneTree.increments_injective h.choose_spec]

private lemma cor31_rescaledWordLooptree_eq (n : ℕ) (r : ℝ) (hr : 0 < r) (w : ℕ → ℕ) :
    rescaledWordLooptree n r hr w =
      cor31WordLooptreeOfList r hr (List.ofFn fun i : Fin (n + 1) => (w i : ℤ) - 1) := rfl

private lemma cor31_finRotate_val {n : ℕ} (i : Fin n) :
    ((finRotate n i : Fin n) : ℕ) = ((i : ℕ) + 1) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    rcases i with ⟨k, hk⟩
    by_cases h : k < n
    · rw [finRotate_of_lt h]
      exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ h)).symm
    · have hk' : k = n := by omega
      have hi : (⟨k, hk⟩ : Fin (n + 1)) = Fin.last n := by
        apply Fin.ext; simp [Fin.last, hk']
      rw [hi, finRotate_last]
      simp [Fin.last]

private lemma cor31_finRotate_pow_val (n m : ℕ) (i : Fin n) :
    ((finRotate n ^ m) i : ℕ) = ((i : ℕ) + m) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, cor31_finRotate_val, ih]
      rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma cor31_rotate_ofFn_sub_one {M : ℕ} (x : Fin M → ℕ) (p : Equiv.Perm (Fin M))
    (m : ℕ) :
    (List.ofFn fun i : Fin M => (x (p i) : ℤ) - 1).rotate m =
      List.ofFn fun i : Fin M => (arrangedWord x (rotatePerm p m) i : ℤ) - 1 := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    rw [List.getElem_rotate]
    simp only [List.length_ofFn, List.getElem_ofFn]
    have hkM : k < M := by simpa using hk'
    have hM : 0 < M := by omega
    have hfin : ((finRotate M ^ m) ⟨k, hkM⟩ : Fin M) =
        ⟨(k + m) % M, Nat.mod_lt _ hM⟩ := by
      apply Fin.ext
      simp only [cor31_finRotate_pow_val]
    simp only [rotatePerm, Equiv.Perm.mul_apply, hfin, arrangedWord, hkM, dite_eq_left]

private lemma cor31WordLooptreeOfList_rotate_eq {n : ℕ} (x : Fin (n + 1) → ℕ)
    (y : Fin (n + 1) → ℤ) (hy : ∀ i, y i = (x i : ℤ) - 1)
    (r : ℝ) (hr : 0 < r) :
    cor31WordLooptreeOfList r hr ((List.ofFn y).rotate (vervaatIndex (List.ofFn y))) =
      rescaledWordLooptree n r hr (bridgeExcursionWord x) := by
  let m := vervaatIndex (List.ofFn y)
  have hlist : (List.ofFn fun i : Fin (n + 1) => (x i : ℤ) - 1) = List.ofFn y := by
    exact congrArg List.ofFn (funext fun i => (hy i).symm)
  have hmin : minIndex x 1 = m := by
    unfold minIndex m
    exact congrArg vervaatIndex (by simpa using hlist)
  have hbridge : bridgeExcursionWord x = arrangedWord x (rotatePerm 1 m) := by
    simp [bridgeExcursionWord, rotatedWord, hmin]
  rw [cor31_rescaledWordLooptree_eq, hbridge]
  have hrot := cor31_rotate_ofFn_sub_one x 1 m
  simp only [Equiv.Perm.one_apply] at hrot
  rw [hlist] at hrot
  rw [hrot]

private lemma cor31_bridgePathLaw_eq_bicond (R : Cor31Regime) (k : ℕ) :
    (bridgePathLaw (n := R.N k) (R.mapLaw k).toMeasure (cor31Scale R.α R.c (R.N k)) :
        Measure (D 1 ℝ)) =
      (bicondBridgeWordLaw R.ν (R.N k) (R.K k)).map
        (fun y : Fin (R.N k + 1) → ℤ =>
          bridgePath (R.N k) (cor31Scale R.α R.c (R.N k)) y) := by
  let n := R.N k
  let r := cor31Scale R.α R.c n
  have hmap : (bridgePathLaw (n := n) (R.mapLaw k).toMeasure r : Measure (D 1 ℝ)) =
      (Cor31.mapBridgeWordLaw (n := n) (R.mapLaw k).toMeasure).map
        (fun y => bridgePath n r y) := by
    change ((R.mapLaw k).toMeasure.prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))))).map
        (fun p : PointedMap n × Equiv.Perm (Fin (n + 1)) =>
          bridgePath n r (arrangedSteps p.1 p.2)) = _
    dsimp [Cor31.mapBridgeWordLaw]
    rw [Measure.map_map (Measurable.of_discrete) (measurable_of_countable _)]
    rfl
  rw [hmap]
  exact congrArg (fun μ : Measure (Fin (n + 1) → ℤ) => μ.map (fun y => bridgePath n r y))
    (cor31_mapBridgeWordLaw_eq_bicond R k)

private lemma goodLabelledBridgeLaw_map_fst {n : ℕ} (ν : ProbabilityMeasure (Fin (n + 1) → ℕ)) :
    (goodLabelledBridgeLaw ν : Measure ((Fin (n + 1) → ℕ) × (Fin (n + 1) → ℤ))).map Prod.fst =
      (ν : Measure (Fin (n + 1) → ℕ)) := by
  classical
  let K : Kernel (Fin (n + 1) → ℕ) (Fin (n + 1) → ℤ) :=
    Kernel.ofFunOfCountable fun x : Fin (n + 1) → ℕ =>
      Measure.uniformOfFinset (goodLabellings n (bridgeExcursionWord x))
  have hK : IsMarkovKernel K := by
    constructor
    intro x
    constructor
    change Measure.uniformOfFinset (goodLabellings n (bridgeExcursionWord x)) univ = 1
    have h : (0 : Fin (n + 1) → ℤ) ∈ goodLabellings n (bridgeExcursionWord x) := by
      simp [goodLabellings, Finset.mem_Icc, Pi.le_def]
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by exact_mod_cast (Finset.card_ne_zero.mpr ⟨_, h⟩)) (by simp)
  have hmeasure : (goodLabelledBridgeLaw ν : Measure _) = (ν : Measure _) ⊗ₘ K := rfl
  rw [hmeasure]
  simpa [Measure.fst] using Measure.fst_compProd (ν : Measure (Fin (n + 1) → ℕ)) K

private lemma continuousPseudometric_eq_of_distance_eq
    (d e : CodedMetricMeasure.ContinuousPseudometric I)
    (h : ∀ s t : I, d.distance s t = e.distance s t) : d = e := by
  cases d with
  | mk dDist dSelf dComm dTri dCont =>
    cases e with
    | mk eDist eSelf eComm eTri eCont =>
      have hd : dDist = eDist := by funext s t; exact h s t
      simp only [hd]

private lemma nullMeasurable_of_forall_eval {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y] [LocallyCompactSpace X]
    [RegularSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] {μ : Measure Z}
    {g : Z → C(X, Y)} (h : ∀ x : X, NullMeasurable (fun z => g z x) μ) :
    NullMeasurable g μ := by
  refine (nullMeasurable_iff_eventuallyMeasurable g).mpr ?_
  unfold EventuallyMeasurable
  change @Measurable Z C(X, Y)
    (eventuallyMeasurableSpace (inferInstance : MeasurableSpace Z) (ae μ)) _ g
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, measurable_iff_comap_le]
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun x => ?_
  rw [MeasurableSpace.comap_comp]
  have hx : @Measurable Z Y
      (eventuallyMeasurableSpace (inferInstance : MeasurableSpace Z) (ae μ)) _
      (fun z => g z x) :=
    (nullMeasurable_iff_eventuallyMeasurable (fun z => g z x)).mp (h x)
  simpa [Function.comp_def] using (measurable_iff_comap_le.mp hx)

private lemma loopCode_eq_pathLoopDist_of_noNegJump {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ}
    (hf : NoNegJump f) (s t : I) :
    loopCode a f (s, t) = pathLoopDist a f s t := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist hf ha
  have hdist : (pathLoopPseudometric a f).distance = pathLoopDist a f := by
    unfold pathLoopPseudometric
    split_ifs with h
    · exact h.choose_spec
    · exact absurd ⟨d, hd⟩ h
  change (pathLoopPseudometric a f).distance s t = pathLoopDist a f s t
  rw [hdist]

private lemma aemeasurable_loopCode_of_ae_noNegJump {a : ℝ} (ha : 0 ≤ a)
    {Q : Measure (D 1 ℝ)} (hjump : ∀ᵐ f ∂Q, NoNegJump f) :
    AEMeasurable (loopCode a) Q := by
  have hcoord : ∀ x : I × I, AEMeasurable (fun f : D 1 ℝ => loopCode a f x) Q := by
    intro x
    obtain ⟨G, hG, hGeq⟩ := exists_measurable_pathLoopDist a x.1 x.2
    refine hG.aemeasurable.congr ?_
    filter_upwards [hjump] with f hf
    rw [loopCode_eq_pathLoopDist_of_noNegJump ha hf x.1 x.2]
    exact (hGeq f hf).symm
  have hnull : NullMeasurable (loopCode a) Q :=
    nullMeasurable_of_forall_eval (fun x => (hcoord x).nullMeasurable)
  exact hnull.aemeasurable

private lemma codeSpace_loopCode {a : ℝ} (f : D 1 ℝ) :
    codeSpace (loopCode a f) = measuredPathLooptree a f := by
  have hc : loopCode a f ∈ pseudometricCodes := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      exact (pathLoopPseudometric a f).self s
    · intro s t
      exact (pathLoopPseudometric a f).comm s t
    · intro s t u
      exact (pathLoopPseudometric a f).triangle s t u
  have hd : codePseudometric (loopCode a f) hc = pathLoopPseudometric a f := by
    apply continuousPseudometric_eq_of_distance_eq
    intro s t
    rfl
  unfold codeSpace measuredPathLooptree quotientSpace
  rw [dite_eq_left hc, hd]

private lemma aemeasurable_measuredPathLooptree_of_ae_noNegJump {a : ℝ} (ha : 0 ≤ a)
    {Q : Measure (D 1 ℝ)} (hjump : ∀ᵐ f ∂Q, NoNegJump f) :
    AEMeasurable (measuredPathLooptree a) Q := by
  have hloop := aemeasurable_loopCode_of_ae_noNegJump ha hjump
  have hcomp := measurable_codeSpace.comp_aemeasurable hloop
  exact hcomp.congr (Eventually.of_forall fun f => codeSpace_loopCode (a := a) f)

private lemma measuredPathLooptree_half_eq_one_of_continuousPart_eq_zero
    {f : D 1 ℝ} (hf : ∀ t : I, continuousPart f t = 0) :
    measuredPathLooptree (1 / 2) f = measuredPathLooptree 1 f := by
  have hcp : ∀ s t : I, continuousPartDist f s t = 0 := by
    intro s t
    unfold continuousPartDist
    have h0 : continuousPart f '' uIcc s t = {0} := by
      ext y
      constructor
      · rintro ⟨u, -, rfl⟩
        simp [hf]
      · intro hy
        simp only [Set.mem_singleton_iff] at hy
        subst y
        exact ⟨s, left_mem_uIcc, hf s⟩
    rw [hf s, hf t, h0]
    simp
  have hdist : pathLoopDist (1 / 2) f = pathLoopDist 1 f := by
    funext s t
    unfold pathLoopDist
    rw [hcp s t]
    ring
  have hiff : (∃ d : CodedMetricMeasure.ContinuousPseudometric I,
        d.distance = pathLoopDist (1 / 2) f) ↔
      (∃ d : CodedMetricMeasure.ContinuousPseudometric I, d.distance = pathLoopDist 1 f) := by
    simp only [hdist]
  have hpseudo : pathLoopPseudometric (1 / 2) f = pathLoopPseudometric 1 f := by
    unfold pathLoopPseudometric
    by_cases h1 : ∃ d : CodedMetricMeasure.ContinuousPseudometric I,
        d.distance = pathLoopDist (1 / 2) f
    · have h2 : ∃ d : CodedMetricMeasure.ContinuousPseudometric I,
          d.distance = pathLoopDist 1 f := hiff.mp h1
      rw [dite_eq_left h1, dite_eq_left h2]
      apply continuousPseudometric_eq_of_distance_eq
      intro s t
      rw [h1.choose_spec, h2.choose_spec]
      simpa using congrFun (congrFun hdist s) t
    · have h2 : ¬ ∃ d : CodedMetricMeasure.ContinuousPseudometric I,
          d.distance = pathLoopDist 1 f := fun h2 => h1 (hiff.mpr h2)
      rw [dite_eq_right h1, dite_eq_right h2]
  have hloop : loopCode (1 / 2) f = loopCode 1 f := by
    apply ContinuousMap.ext
    intro p
    change (pathLoopPseudometric (1 / 2) f).distance p.1 p.2 =
      (pathLoopPseudometric 1 f).distance p.1 p.2
    rw [hpseudo]
  calc
    measuredPathLooptree (1 / 2) f = codeSpace (loopCode (1 / 2) f) :=
      (codeSpace_loopCode f).symm
    _ = codeSpace (loopCode 1 f) := by rw [hloop]
    _ = measuredPathLooptree 1 f := codeSpace_loopCode f

private noncomputable def cor31DenseTime : ℕ → I := TopologicalSpace.denseSeq I

private noncomputable def cor31ContinuousPartMeas (t : I) : D 1 ℝ → ℝ :=
  (exists_measurable_continuousPart t).choose

private lemma cor31ContinuousPartMeas_measurable (t : I) :
    Measurable (cor31ContinuousPartMeas t) :=
  (exists_measurable_continuousPart t).choose_spec.1

private lemma cor31ContinuousPartMeas_eq (t : I) {f : D 1 ℝ} (hf : NoNegJump f) :
    cor31ContinuousPartMeas t f = continuousPart f t :=
  ((exists_measurable_continuousPart t).choose_spec.2 f hf).symm

private noncomputable def cor31Good : Set (D 1 ℝ) :=
  {f | NoNegJump f} ∩ ⋂ q : ℕ, {f | cor31ContinuousPartMeas (cor31DenseTime q) f = 0}

private lemma cor31Good_measurable : MeasurableSet cor31Good := by
  unfold cor31Good
  refine measurableSet_noNegJump.inter ?_
  exact MeasurableSet.iInter fun q =>
    measurableSet_eq_fun (cor31ContinuousPartMeas_measurable _) measurable_const

private lemma cor31Good_continuousPart_eq_zero {f : D 1 ℝ} (hf : f ∈ cor31Good) :
    ∀ t : I, continuousPart f t = 0 := by
  intro t
  have hfno : NoNegJump f := hf.1
  have hcont : Continuous (continuousPart f) := NoNegJump.continuous_continuousPart hfno
  have hdense : DenseRange (cor31DenseTime) := TopologicalSpace.denseRange_denseSeq I
  have heq : continuousPart f ∘ cor31DenseTime =
      (fun _ => (0 : ℝ)) ∘ cor31DenseTime := by
    funext q
    have hmem : f ∈ ⋂ q : ℕ, {f | cor31ContinuousPartMeas (cor31DenseTime q) f = 0} := hf.2
    have hzero : cor31ContinuousPartMeas (cor31DenseTime q) f = 0 :=
      Set.mem_iInter.mp hmem q
    exact (cor31ContinuousPartMeas_eq (cor31DenseTime q) hfno).symm.trans hzero
  have hfun : continuousPart f = fun _ => (0 : ℝ) :=
    hdense.equalizer hcont continuous_const heq
  exact congrFun hfun t

private lemma cor31_stableDrift_excursion_ae_good (R : Cor31Regime)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → DLoc}
    (hT : (stableDriftTriple R.α R.ϑ).Admissible)
    (hX : IsLevyProcess (stableDriftTriple R.α R.ϑ) X P)
    (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P ((stableDriftBridgeLaw R.α R.ϑ : ProbabilityMeasure (D 1 ℝ)) :
      Measure (D 1 ℝ))) :
    ∀ᵐ g ∂(((stableDriftBridgeLaw R.α R.ϑ : ProbabilityMeasure (D 1 ℝ)) :
        Measure (D 1 ℝ)).map vervaatD), g ∈ cor31Good := by
  have hcont := Cor31.stableDriftExcursion_continuousPart_eq_zero (α := R.α) (ϑ := R.ϑ)
    R.alpha_mem
  have hjump := hQ.ae_noNegJump_vervaatD hT hX hint
  have hsrc : ∀ᵐ f ∂((stableDriftBridgeLaw R.α R.ϑ : ProbabilityMeasure (D 1 ℝ)) :
      Measure (D 1 ℝ)), vervaatD f ∈ cor31Good := by
    filter_upwards [hcont, hjump] with f hfcont hfjump
    refine ⟨hfjump, ?_⟩
    refine Set.mem_iInter.mpr fun q => ?_
    change cor31ContinuousPartMeas (cor31DenseTime q) (vervaatD f) = 0
    rw [cor31ContinuousPartMeas_eq _ hfjump]
    exact hfcont (cor31DenseTime q)
  exact (MeasureTheory.ae_map_iff measurable_vervaatD.aemeasurable cor31Good_measurable).2 hsrc

private lemma cor31_rescaledLooptreeLaw_eq (R : Cor31Regime) (k : ℕ) :
    (cor31RescaledLooptreeLaw (R.mapLaw k) (cor31Scale R.α R.c (R.N k)) (R.scale_pos k) :
        Measure MeasuredGHSpace.{0}) =
      (cor31DegreeLaw R k : Measure (Fin (R.N k + 1) → ℕ)).map
        (fun x => rescaledWordLooptree (R.N k) (cor31Scale R.α R.c (R.N k))
          (R.scale_pos k) (bridgeExcursionWord x)) := by
  classical
  let n := R.N k
  let r := cor31Scale R.α R.c n
  let hr := R.scale_pos k
  let G := cor31WordLooptreeOfList r hr
  let inc : PointedMap n → List ℤ := fun M => M.treeCode.tree.tree.increments
  let rot : (Fin (n + 1) → ℤ) → List ℤ :=
    fun y => let w := List.ofFn y; w.rotate (vervaatIndex w)
  let deg : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℕ) := fun y i => Int.toNat (y i + 1)
  let H : (Fin (n + 1) → ℕ) → MeasuredGHSpace.{0} :=
    fun x => rescaledWordLooptree n r hr (bridgeExcursionWord x)
  have hGmeas : Measurable G := measurable_of_countable G
  have hHmeas : Measurable H := measurable_of_countable H
  have hrotmeas : Measurable rot := measurable_of_countable rot
  have hdegmeas : Measurable deg := measurable_of_countable deg
  have hL : (cor31RescaledLooptreeLaw (R.mapLaw k) r hr : Measure MeasuredGHSpace.{0}) =
      (R.mapLaw k).toMeasure.map (G ∘ inc) := by
    change (R.mapLaw k).toMeasure.map (fun M =>
      MeasuredGHSpace.scale r⁻¹ (inv_pos.mpr hr) (discreteLooptree M.treeCode.tree.tree)) = _
    apply Measure.map_congr
    filter_upwards with M
    exact (cor31WordLooptreeOfList_increments r hr M.treeCode.tree.tree).symm
  have hL2 : (R.mapLaw k).toMeasure.map (G ∘ inc) =
      ((R.mapLaw k).toMeasure.map inc).map G := by
    rw [Measure.map_map hGmeas (measurable_of_countable inc)]
  have hinc : (R.mapLaw k).toMeasure.map inc =
      (bicondBridgeWordLaw R.ν n (R.K k)).map rot := by
    simpa [inc, rot, n] using cor31_increments_law_eq R k
  have hLHS : (cor31RescaledLooptreeLaw (R.mapLaw k) r hr : Measure MeasuredGHSpace.{0}) =
      (bicondBridgeWordLaw R.ν n (R.K k)).map (G ∘ rot) := by
    rw [hL, hL2, hinc, Measure.map_map hGmeas hrotmeas]
  have hRHS : (cor31DegreeLaw R k : Measure (Fin (n + 1) → ℕ)).map H =
      (bicondBridgeWordLaw R.ν n (R.K k)).map (H ∘ deg) := by
    change (((bicondBridgeWordLaw R.ν n (R.K k)).map deg)).map H = _
    rw [Measure.map_map hHmeas hdegmeas]
  rw [hLHS, hRHS]
  apply Measure.map_congr
  have hEvent := cor31_bicondLaw_ae_event R k
  have hge := cor31_bicondLaw_ae_ge R k
  filter_upwards [hEvent, hge] with y hyE hyge
  dsimp [G, H, rot, deg]
  have hy : ∀ i, y i = ((cor31Degree R k y i : ℕ) : ℤ) - 1 := by
    intro i
    have hnonneg : 0 ≤ y i + 1 := by have := hyge i; omega
    dsimp [cor31Degree]
    rw [Int.toNat_of_nonneg hnonneg]
    ring
  exact cor31WordLooptreeOfList_rotate_eq (n := n)
    (x := cor31Degree R k y) (y := y) hy r hr

private lemma labelledLaw_map_measuredPathLooptree_eq
    {Q : ProbabilityMeasure (D 1 ℝ)} {L : Measure (D 1 ℝ × C(I, ℝ))}
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hgood : ∀ᵐ g ∂((Q : Measure (D 1 ℝ)).map vervaatD), g ∈ cor31Good) :
    L.map (fun p : D 1 ℝ × C(I, ℝ) => measuredPathLooptree (1 / 2) p.1) =
      ((Q : Measure (D 1 ℝ)).map (measuredPathLooptree 1 ∘ vervaatD)) := by
  classical
  obtain ⟨κ, hκ, hLeq, -⟩ := hL
  have hLprob : IsProbabilityMeasure L := by
    rw [hLeq]
    infer_instance
  have hLtop : ∀ s : Set (D 1 ℝ × C(I, ℝ)), L s ≠ ∞ := fun s =>
    ne_top_of_le_ne_top (by rw [hLprob.measure_univ]; exact ENNReal.one_ne_top)
      (measure_mono (subset_univ s))
  have hLfst : L.map Prod.fst = (Q : Measure (D 1 ℝ)).map vervaatD := by
    rw [hLeq]
    simpa [Measure.fst] using Measure.fst_compProd ((Q : Measure (D 1 ℝ)).map vervaatD) κ
  have hQgood : ((Q : Measure (D 1 ℝ)).map vervaatD) cor31Good = 1 := by
    have hbad : ((Q : Measure (D 1 ℝ)).map vervaatD) cor31Goodᶜ = 0 := ae_iff.1 hgood
    have hsum := measure_add_measure_compl
      (μ := ((Q : Measure (D 1 ℝ)).map vervaatD)) cor31Good_measurable
    rw [hbad, measure_univ, add_zero] at hsum
    exact hsum
  have hLgood : L (Prod.fst ⁻¹' cor31Good) = 1 := by
    rw [← Measure.map_apply measurable_fst cor31Good_measurable, hLfst, hQgood]
  have hhalf : L.map (fun p : D 1 ℝ × C(I, ℝ) => measuredPathLooptree (1 / 2) p.1) =
      L.map (fun p : D 1 ℝ × C(I, ℝ) => measuredPathLooptree 1 p.1) := by
    apply Measure.map_congr
    rw [Filter.EventuallyEq]
    rw [ae_iff]
    refine measure_mono_null (t := (Prod.fst ⁻¹' cor31Good)ᶜ) ?_ ?_
    · intro p hp hmem
      exact hp (measuredPathLooptree_half_eq_one_of_continuousPart_eq_zero
        (cor31Good_continuousPart_eq_zero hmem))
    · rw [measure_compl (measurable_fst cor31Good_measurable) (hLtop _), hLgood]
      simp
  have hmeasQ : AEMeasurable (measuredPathLooptree 1) ((Q : Measure (D 1 ℝ)).map vervaatD) :=
    aemeasurable_measuredPathLooptree_of_ae_noNegJump (by norm_num)
      (hgood.mono fun g hg => hg.1)
  have hL1 : L.map (fun p : D 1 ℝ × C(I, ℝ) => measuredPathLooptree 1 p.1) =
      ((Q : Measure (D 1 ℝ)).map vervaatD).map (measuredPathLooptree 1) := by
    have h := AEMeasurable.map_map_of_aemeasurable (μ := L) (f := Prod.fst)
      (g := measuredPathLooptree 1) (by rwa [hLfst]) measurable_fst.aemeasurable
    rw [hLfst] at h
    exact h.symm
  have hQmap : (((Q : Measure (D 1 ℝ)).map vervaatD).map (measuredPathLooptree 1)) =
      ((Q : Measure (D 1 ℝ)).map (measuredPathLooptree 1 ∘ vervaatD)) :=
    AEMeasurable.map_map_of_aemeasurable (μ := (Q : Measure (D 1 ℝ))) (f := vervaatD)
      (g := measuredPathLooptree 1) hmeasQ measurable_vervaatD.aemeasurable
  rw [hhalf, hL1, hQmap]

private lemma cor31_seqCompact_closure_of_subseq
    (f : ℕ → ProbabilityMeasure MeasuredGHSpace.{0})
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MeasuredGHSpace.{0}), StrictMono χ ∧
        Tendsto (f ∘ φ ∘ χ) atTop (𝓝 Λ)) :
    IsCompact (closure (range f)) := by
  classical
  let _ : PseudoMetricSpace (ProbabilityMeasure MeasuredGHSpace.{0}) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  have hchoose : ∀ n, ∃ k : ℕ, dist (x n) (f k) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp (hx n) (1 / ((n : ℝ) + 1)) (by positivity)
    rcases hy with ⟨k, rfl⟩
    exact ⟨k, hdist⟩
  choose k hk using hchoose
  by_cases hconst : ∃ b, ∀ N, ∃ n > N, k n = b
  · rcases hconst with ⟨b, hb⟩
    obtain ⟨φ, hφm, hφb⟩ := Nat.exists_strictMono_subsequence hb
    refine ⟨f b, subset_closure ⟨b, rfl⟩, φ, hφm, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have hφtop : Tendsto φ atTop atTop := hφm.tendsto_atTop
    have hbound : ∀ n, dist (x (φ n)) (f b) ≤ 1 / ((φ n : ℝ) + 1) := by
      intro n
      have h := (hk (φ n)).le
      have hkb : k (φ n) = b := hφb n
      simpa [hkb, dist_comm] using h
    have hzero : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφtop
    exact squeeze_zero (fun n => dist_nonneg) hbound hzero
  · have hfin : ∀ b, {n | k n = b}.Finite := by
      intro b
      by_contra hinf
      refine hconst ⟨b, fun N => ?_⟩
      by_contra hno
      push Not at hno
      apply hinf
      refine (Finset.finite_toSet (Finset.range (N + 1))).subset ?_
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn
      simp only [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      exact hno n (by omega) hn
    have hk_tendsto : Tendsto k atTop atTop := by
      rw [tendsto_atTop]
      intro B
      have hset : {n | k n ≤ B}.Finite := by
        have hsubs : {n | k n ≤ B} ⊆ ⋃ b ∈ Finset.range (B + 1), {n | k n = b} := by
          intro n hn
          simp only [Set.mem_ofPred_eq] at hn
          exact Set.mem_iUnion₂.mpr
            ⟨k n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩
        exact ((Finset.finite_toSet (Finset.range (B + 1))).biUnion
          (fun b _ => hfin b)).subset hsubs
      obtain ⟨N, hN⟩ := hset.bddAbove
      refine eventually_atTop.mpr ⟨N + 1, fun n hn => ?_⟩
      by_contra hlt
      have hmem : k n ≤ B := le_of_lt (lt_of_not_ge hlt)
      have hleN : n ≤ N := hN (a := n) hmem
      exact (not_le_of_gt (by omega : N < n)) hleN
    obtain ⟨φ, hφm, hψm⟩ := strictMono_subseq_of_tendsto_atTop hk_tendsto
    let ψ : ℕ → ℕ := k ∘ φ
    have hψ : StrictMono ψ := hψm
    obtain ⟨χ, Λ, hχm, hlim⟩ := hsub ψ hψ
    refine ⟨Λ, ?_, φ ∘ χ, hφm.comp hχm, ?_⟩
    · refine isClosed_closure.mem_of_tendsto hlim ?_
      filter_upwards with n
      exact subset_closure ⟨ψ (χ n), rfl⟩
    · have hφχ_top : Tendsto (fun n => φ (χ n)) atTop atTop :=
        (hφm.comp hχm).tendsto_atTop
      have hdist0 : Tendsto (fun n => dist (f (ψ (χ n))) (x (φ (χ n)))) atTop (𝓝 0) := by
        have hsmall : Tendsto (fun n => 1 / ((φ (χ n) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφχ_top
        refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hsmall
        have h := (hk (φ (χ n))).le
        dsimp [ψ]
        simpa [dist_comm] using h
      exact hlim.congr_dist hdist0

private lemma cor31_tightness_of_subseq
    (f : ℕ → ProbabilityMeasure MeasuredGHSpace.{0})
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MeasuredGHSpace.{0}), StrictMono χ ∧
        Tendsto (f ∘ φ ∘ χ) atTop (𝓝 Λ)) :
    IsTightMeasureSet (range fun k => (f k : Measure MeasuredGHSpace.{0})) := by
  have hcomp := cor31_seqCompact_closure_of_subseq f hsub
  have hset : (range fun k => (f k : Measure MeasuredGHSpace.{0})) =
      {((μ : ProbabilityMeasure MeasuredGHSpace.{0}) : Measure MeasuredGHSpace.{0}) |
        μ ∈ (range f : Set (ProbabilityMeasure MeasuredGHSpace.{0}))} := by
    ext x
    simp [Set.mem_range]
  rw [hset]
  exact MeasureTheory.isTightMeasureSet_of_isCompact_closure (𝓧 := MeasuredGHSpace.{0})
    (S := range f) hcomp

private lemma cor31DegreeLaw_bridgePathLaw_eq (R : Cor31Regime) (k : ℕ) :
    (cor31DegreeLaw R k).map
        (fun x : Fin (R.N k + 1) → ℕ =>
          bridgePath (R.N k) (cor31Scale R.α R.c (R.N k)) (fun i => (x i : ℤ) - 1)) =
      bridgePathLaw (n := R.N k) (R.mapLaw k).toMeasure
        (cor31Scale R.α R.c (R.N k)) := by
  classical
  let n := R.N k
  let r := cor31Scale R.α R.c n
  let F : (Fin (n + 1) → ℕ) → D 1 ℝ :=
    fun x => bridgePath n r (fun i => (x i : ℤ) - 1)
  let B : (Fin (n + 1) → ℤ) → D 1 ℝ := fun y => bridgePath n r y
  let deg : (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℕ) := fun y i => Int.toNat (y i + 1)
  have hFmeas : Measurable F := measurable_of_countable F
  have hBmeas : Measurable B := measurable_of_countable B
  have hdegmeas : Measurable deg := measurable_of_countable deg
  apply ProbabilityMeasure.toMeasure_injective
  change (cor31DegreeLaw R k : Measure (Fin (n + 1) → ℕ)).map F =
    (bridgePathLaw (n := n) (R.mapLaw k).toMeasure r : Measure (D 1 ℝ))
  have hLHS : (cor31DegreeLaw R k : Measure (Fin (n + 1) → ℕ)).map F =
      (bicondBridgeWordLaw R.ν n (R.K k)).map (F ∘ deg) := by
    change (((bicondBridgeWordLaw R.ν n (R.K k)).map deg)).map F = _
    rw [Measure.map_map hFmeas hdegmeas]
  have hRHS : (bridgePathLaw (n := n) (R.mapLaw k).toMeasure r : Measure (D 1 ℝ)) =
      (bicondBridgeWordLaw R.ν n (R.K k)).map B := by
    simpa [B, n, r] using cor31_bridgePathLaw_eq_bicond R k
  rw [hLHS, hRHS]
  apply Measure.map_congr
  have hge := cor31_bicondLaw_ae_ge R k
  filter_upwards [hge] with y hyge
  dsimp [F, B, deg]
  congr 1
  funext i
  have hnonneg : 0 ≤ y i + 1 := by have := hyge i; omega
  rw [Int.toNat_of_nonneg hnonneg]
  ring

private lemma cor31_goodLabelledBridgeLaw_third_eq (R : Cor31Regime) (k : ℕ) :
    ((⟨(goodLabelledBridgeLaw (cor31DegreeLaw R k) :
        Measure ((Fin (R.N k + 1) → ℕ) × (Fin (R.N k + 1) → ℤ))).map
        (fun p => rescaledWordLooptree (R.N k) (cor31Scale R.α R.c (R.N k))
          (R.scale_pos k) (bridgeExcursionWord p.1)), inferInstance⟩ :
      ProbabilityMeasure MeasuredGHSpace.{0}) : Measure MeasuredGHSpace.{0}) =
      (cor31RescaledLooptreeLaw (R.mapLaw k) (cor31Scale R.α R.c (R.N k)) (R.scale_pos k) :
        Measure MeasuredGHSpace.{0}) := by
  classical
  let H : (Fin (R.N k + 1) → ℕ) → MeasuredGHSpace.{0} :=
    fun x => rescaledWordLooptree (R.N k) (cor31Scale R.α R.c (R.N k)) (R.scale_pos k)
      (bridgeExcursionWord x)
  have hHmeas : Measurable H := measurable_of_countable H
  have hfst := goodLabelledBridgeLaw_map_fst (cor31DegreeLaw R k)
  change (goodLabelledBridgeLaw (cor31DegreeLaw R k) :
      Measure ((Fin (R.N k + 1) → ℕ) × (Fin (R.N k + 1) → ℤ))).map (fun p => H p.1) =
    (cor31RescaledLooptreeLaw (R.mapLaw k) (cor31Scale R.α R.c (R.N k)) (R.scale_pos k) :
      Measure MeasuredGHSpace.{0})
  rw [show (fun p : (Fin (R.N k + 1) → ℕ) × (Fin (R.N k + 1) → ℤ) => H p.1) =
      H ∘ Prod.fst by rfl]
  rw [← Measure.map_map hHmeas measurable_fst, hfst]
  exact (cor31_rescaledLooptreeLaw_eq R k).symm

/-- Corollary 3.1 under the convergence of the coding bridges. -/
theorem reduction_corollary31_conditional (R : Cor31Regime) (hB : R.BridgesConverge) :
    R.Conclusions := by
  classical
  let T := stableDriftTriple R.α R.ϑ
  let Q : ProbabilityMeasure (D 1 ℝ) := stableDriftBridgeLaw R.α R.ϑ
  have hspec := Cor31.reduction_stableDriftBridge_spec.{0} (α := R.α) (ϑ := R.ϑ) R.alpha_mem
  have hT : T.Admissible := hspec.1
  have hpsi : ∀ l : ℝ, 0 ≤ l → T.psi l = l ^ R.α + R.ϑ * l := hspec.2.1
  obtain ⟨P, hP, hX⟩ := exists_isLevyProcess (T := T) hT
  let Pp : ProbabilityMeasure DLoc := ⟨P, hP⟩
  have hXp : IsLevyProcess T id (Pp : Measure DLoc) := by simpa [Pp] using hX
  obtain ⟨hint, hQ⟩ := hspec.2.2 (Ω := DLoc) (P := (Pp : Measure DLoc)) (X := id) hXp
  have hQ' : IsBridgeLaw id (Pp : Measure DLoc) (Q : Measure (D 1 ℝ)) := by
    simpa [Q] using hQ
  have hidx : BlumenthalGetoor.lowerIndex T.psi = R.α ∧
      BlumenthalGetoor.upperIndex T.psi = R.α := by
    simpa [T] using cor31_indices R
  have hdim_looptree : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)),
      cor31HasDimensions (Looptree (vervaatD f)) R.α := by
    have h := looptree_dimensions hT hXp hint hQ'
    filter_upwards [h] with f hf
    rcases hf with ⟨hdim, hlow, hpack, hup⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [hidx.1] using hdim
    · simpa [hidx.2] using hpack
    · simpa [hidx.1] using hlow
    · simpa [hidx.2] using hup
  let r : ℕ → ℝ := fun k => cor31Scale R.α R.c (R.N k)
  have hr : ∀ k, 0 < r k := fun k => R.scale_pos k
  have hr_top : Tendsto r atTop atTop := by
    obtain ⟨_, hscale, _, _⟩ := Cor31.scale_asymptotics R.alpha_mem R.c_pos
    exact hscale.comp R.edges_increasing.tendsto_atTop
  let μ : ∀ k, Measure (PointedMap (R.N k)) := fun k => (R.mapLaw k).toMeasure
  have hμdeg : ∀ k, DependsOnFaceDegrees (μ k) := fun k => cor31_dependsOnFaceDegrees R k
  have hB' : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q) := by
    simpa [Cor31Regime.BridgesConverge, μ, r, Q] using hB
  have hsubseq : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MeasuredGHSpace.{0}), StrictMono χ ∧
        Tendsto ((fun k => rescaledMapLaw (μ k) (r k) (hr k)) ∘ φ ∘ χ) atTop (𝓝 Λ) := by
    intro φ hφ
    exact exists_subseq_tendsto_rescaledMapLaw hT hXp hint hQ' R.edges_increasing μ hμdeg
      hr hr_top hB' hφ
  have hlimdim : ∀ (φ : ℕ → ℕ) (Λ : ProbabilityMeasure MeasuredGHSpace.{0}), StrictMono φ →
      Tendsto ((fun k => rescaledMapLaw (μ k) (r k) (hr k)) ∘ φ) atTop (𝓝 Λ) →
      ∀ᵐ M ∂(Λ : Measure MeasuredGHSpace.{0}), ∀ E : CompactMeasuredSpace.{0},
        toMeasuredGHSpace E = M → cor31HasDimensions E (2 * R.α) := by
    intro φ Λ hφ hΛ
    have h := levyMap_dimensions hT hXp hint hQ' R.edges_increasing μ hμdeg
      hr hr_top hB' hφ hΛ
    filter_upwards [h] with M hM
    intro E hE
    rcases hM E hE with ⟨hdim, hlow, hpack, hup⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [hidx.1] using hdim
    · simpa [hidx.2] using hpack
    · simpa [hidx.1] using hlow
    · simpa [hidx.2] using hup
  have htight : IsTightMeasureSet
      (range fun k => (rescaledMapLaw (μ k) (r k) (hr k) : Measure MeasuredGHSpace.{0})) :=
    cor31_tightness_of_subseq (fun k => rescaledMapLaw (μ k) (r k) (hr k)) hsubseq
  obtain ⟨-, L, hL, -⟩ := labelledLooptree_spec hT hXp hint
    (Q := (Q : Measure (D 1 ℝ)).map vervaatD) (Or.inr (Or.inr ⟨Q, hQ', rfl⟩))
  have hLprob : IsProbabilityMeasure L := by
    rcases hL with ⟨κ, hκ, hLeq, -⟩
    rw [hLeq]
    infer_instance
  let Lp : ProbabilityMeasure (D 1 ℝ × C(I, ℝ)) := ⟨L, hLprob⟩
  have hLp : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD)
      (Lp : Measure (D 1 ℝ × C(I, ℝ))) := hL
  let ν : ∀ k, ProbabilityMeasure (Fin (R.N k + 1) → ℕ) := fun k => cor31DegreeLaw R k
  have hN_top : Tendsto R.N atTop atTop := R.edges_increasing.tendsto_atTop
  have hexch : ∀ (k : ℕ) (p : Equiv.Perm (Fin (R.N k + 1))),
      (ν k : Measure (Fin (R.N k + 1) → ℕ)).map (fun x => x ∘ p) =
        (ν k : Measure (Fin (R.N k + 1) → ℕ)) := by
    intro k p
    exact congrArg (fun μ : ProbabilityMeasure (Fin (R.N k + 1) → ℕ) =>
      (μ : Measure (Fin (R.N k + 1) → ℕ))) (cor31DegreeLaw_perm R k p)
  have hsum : ∀ k, ∀ᵐ x ∂(ν k : Measure (Fin (R.N k + 1) → ℕ)),
      ∑ i, x i = R.N k := by
    intro k
    exact cor31DegreeLaw_sum R k
  have hB_tid : TendstoInDistribution
      (fun k (x : Fin (R.N k + 1) → ℕ) =>
        bridgePath (R.N k) (r k) (fun i => (x i : ℤ) - 1))
      atTop id (fun k => (ν k : Measure (Fin (R.N k + 1) → ℕ))) (Q : Measure (D 1 ℝ)) := by
    refine ⟨fun k => (measurable_of_countable _).aemeasurable, measurable_id.aemeasurable, ?_⟩
    have hcongr : (fun k => (⟨(ν k : Measure (Fin (R.N k + 1) → ℕ)).map
          (fun x : Fin (R.N k + 1) → ℕ =>
            bridgePath (R.N k) (r k) (fun i => (x i : ℤ) - 1)), inferInstance⟩ :
          ProbabilityMeasure (D 1 ℝ))) =
        fun k => bridgePathLaw (n := R.N k) (R.mapLaw k).toMeasure (r k) := by
      funext k
      change (cor31DegreeLaw R k).map
        (fun x : Fin (R.N k + 1) → ℕ =>
          bridgePath (R.N k) (r k) (fun i => (x i : ℤ) - 1)) =
        bridgePathLaw (n := R.N k) (R.mapLaw k).toMeasure (r k)
      simpa [r] using cor31DegreeLaw_bridgePathLaw_eq R k
    have hQid : (⟨(Q : Measure (D 1 ℝ)).map id, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ)) = Q := by
      apply ProbabilityMeasure.toMeasure_injective
      simp
    rw [hcongr, hQid]
    exact hB
  have hodd : ∀ ε : ℝ, 0 < ε → Tendsto (fun k =>
      (ν k : Measure (Fin (R.N k + 1) → ℕ))
        {x | ε < |((Finset.univ.filter fun i => Even (x i)).card : ℝ) /
          (r k) ^ 2 - 2 * (0 : ℝ) * T.β|}) atTop (𝓝 0) := by
    intro ε hε
    have hNsq : Tendsto (fun k => (R.N k : ℝ) / (r k) ^ 2) atTop (𝓝 0) := by
      obtain ⟨_, _, hNsq, _⟩ := Cor31.scale_asymptotics R.alpha_mem R.c_pos
      simpa [r, Function.comp_def] using hNsq.comp R.edges_increasing.tendsto_atTop
    have hinv : Tendsto (fun k => 1 / (r k) ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun k => (r k) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (α := ℝ) (by norm_num : (2 : ℕ) ≠ 0)).comp hr_top
      exact tendsto_const_nhds.div_atTop hsq
    have hsum' : Tendsto (fun k => ((R.N k : ℝ) + 1) / (r k) ^ 2) atTop (𝓝 0) := by
      have h := hNsq.add hinv
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards with k
      have hrk : r k ≠ 0 := (hr k).ne'
      field_simp [hrk]
    have hev : ∀ᶠ k in atTop, ((R.N k : ℝ) + 1) / (r k) ^ 2 < ε :=
      hsum'.eventually (Iio_mem_nhds hε)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with k hk
    have hempty : {x : Fin (R.N k + 1) → ℕ | ε <
        |((Finset.univ.filter fun i => Even (x i)).card : ℝ) / (r k) ^ 2 -
          2 * (0 : ℝ) * T.β|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hnonneg : 0 ≤ ((Finset.univ.filter fun i => Even (x i)).card : ℝ) /
          (r k) ^ 2 := by positivity
      have hle : ((Finset.univ.filter fun i => Even (x i)).card : ℝ) / (r k) ^ 2 ≤
          ((R.N k : ℝ) + 1) / (r k) ^ 2 := by
        gcongr
        have hcard : (Finset.univ.filter fun i : Fin (R.N k + 1) => Even (x i)).card ≤
            R.N k + 1 := by
          simpa using Finset.card_le_univ
            (Finset.univ.filter fun i : Fin (R.N k + 1) => Even (x i))
        exact_mod_cast hcard
      have habs : |((Finset.univ.filter fun i => Even (x i)).card : ℝ) / (r k) ^ 2 -
          2 * (0 : ℝ) * T.β| =
          ((Finset.univ.filter fun i => Even (x i)).card : ℝ) / (r k) ^ 2 := by
        rw [show 2 * (0 : ℝ) * T.β = 0 by ring, sub_zero, abs_of_nonneg hnonneg]
      rw [habs]
      exact not_lt.mpr (hle.trans hk.le)
    rw [hempty, measure_empty]
  obtain ⟨-, hTID⟩ := labelledBridge_looptree_converges_array (T := T) (X := id)
    (P := (Pp : Measure DLoc)) (Q := Q) (L := Lp) (N := R.N) (ν := ν) (r := r)
    hT hXp hint hQ' hLp hN_top hexch hsum hr hr_top hB_tid
    (a := 0) (ha := le_rfl) (ha0 := fun _ => rfl) hodd
  let Sfun : ℕ → ProbabilityMeasure MeasuredGHSpace.{0} := fun k =>
    ⟨(goodLabelledBridgeLaw (ν k) :
        Measure ((Fin (R.N k + 1) → ℕ) × (Fin (R.N k + 1) → ℤ))).map
      (fun p => rescaledWordLooptree (R.N k) (r k) (hr k) (bridgeExcursionWord p.1)),
      inferInstance⟩
  let Tprob : ProbabilityMeasure MeasuredGHSpace.{0} :=
    ⟨(Lp : Measure (D 1 ℝ × C(I, ℝ))).map
      (fun p => measuredPathLooptree (1 / 2) p.1), inferInstance⟩
  have hthird_tend' : Tendsto Sfun atTop (𝓝 Tprob) := by
    have h := hTID.continuous_comp
      (g := fun q : (D 1 ℝ × C(I, ℝ)) × (C(I × I, ℝ) × MeasuredGHSpace.{0}) => q.2.2)
      (by fun_prop)
    simpa [Sfun, Tprob, Function.comp_def] using h.tendsto
  have hsource_eq : Sfun =
      fun k => cor31RescaledLooptreeLaw (R.mapLaw k) (r k) (hr k) := by
    funext k
    apply ProbabilityMeasure.toMeasure_injective
    simpa [Sfun, ν, r, hr] using cor31_goodLabelledBridgeLaw_third_eq R k
  have htarget_eq : Tprob = Q.map (measuredPathLooptree 1 ∘ vervaatD) := by
    apply ProbabilityMeasure.toMeasure_injective
    have hgood := cor31_stableDrift_excursion_ae_good R hT hXp hint hQ'
    have hgood' : ∀ᵐ g ∂((Q : Measure (D 1 ℝ)).map vervaatD), g ∈ cor31Good := by
      simpa [Q] using hgood
    change (Lp : Measure (D 1 ℝ × C(I, ℝ))).map
      (fun p => measuredPathLooptree (1 / 2) p.1) =
      (Q : Measure (D 1 ℝ)).map (measuredPathLooptree 1 ∘ vervaatD)
    exact labelledLaw_map_measuredPathLooptree_eq hLp hgood'
  have hconv : Tendsto (fun k => cor31RescaledLooptreeLaw (R.mapLaw k) (r k) (hr k))
      atTop (𝓝 (Q.map (measuredPathLooptree 1 ∘ vervaatD))) := by
    rw [hsource_eq, htarget_eq] at hthird_tend'
    exact hthird_tend'
  let maps : ℕ → ProbabilityMeasure MeasuredGHSpace.{0} :=
    fun k => rescaledMapLaw (μ k) (r k) (hr k)
  have htight_maps : IsTightMeasureSet
      (range fun k => (maps k : Measure MeasuredGHSpace.{0})) :=
    cor31_tightness_of_subseq maps hsubseq
  have hsubseq_maps : ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∃ (χ : ℕ → ℕ) (Λ : ProbabilityMeasure MeasuredGHSpace.{0}), StrictMono χ ∧
        Tendsto (maps ∘ φ ∘ χ) atTop (𝓝 Λ) := hsubseq
  have hlimdim_maps : ∀ (φ : ℕ → ℕ) (Λ : ProbabilityMeasure MeasuredGHSpace.{0}), StrictMono φ →
      Tendsto (maps ∘ φ) atTop (𝓝 Λ) →
      ∀ᵐ M ∂(Λ : Measure MeasuredGHSpace.{0}), ∀ E : CompactMeasuredSpace.{0},
        toMeasuredGHSpace E = M → cor31HasDimensions E (2 * R.α) := hlimdim
  dsimp only [Cor31Regime.Conclusions]
  exact ⟨hconv, hdim_looptree, htight_maps, hsubseq_maps, hlimdim_maps⟩

/-- The convergence of the coding bridges. -/
theorem reduction_corollary31_bridges_converge (R : Cor31Regime) : R.BridgesConverge := by
  classical
  have hpos : ∀ k, intIncrementLaw R.ν.toMeasure (R.N k + 1)
      (bicondBridgeEvent (R.N k) (R.K k)) ≠ 0 := fun k => cor31_intIncrement_ne_zero R k
  have hlim := Cor31.tendsto_bicondBridgeWord R.ν R.skipFree R.integrable R.critical
    R.alpha_mem R.c_pos R.mass_tail R.edges_increasing.tendsto_atTop R.regime hpos
  have hcongr : (fun k => bridgePathLaw (n := R.N k) (R.mapLaw k).toMeasure
        (cor31Scale R.α R.c (R.N k))) =
      fun k => (cor31BicondLaw R k).map
        (bridgePath (R.N k) (cor31Scale R.α R.c (R.N k))) := by
    funext k
    apply ProbabilityMeasure.toMeasure_injective
    change (bridgePathLaw (n := R.N k) (R.mapLaw k).toMeasure
        (cor31Scale R.α R.c (R.N k)) : Measure (D 1 ℝ)) =
      (bicondBridgeWordLaw R.ν (R.N k) (R.K k)).map
        (fun y => bridgePath (R.N k) (cor31Scale R.α R.c (R.N k)) y)
    exact cor31_bridgePathLaw_eq_bicond R k
  change Tendsto (fun k => bridgePathLaw (n := R.N k) (R.mapLaw k).toMeasure
      (cor31Scale R.α R.c (R.N k))) atTop (𝓝 (stableDriftBridgeLaw R.α R.ϑ))
  rw [hcongr]
  exact hlim

end LevyMaps
