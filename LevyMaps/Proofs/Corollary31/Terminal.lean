module

public import LevyMaps.Proofs.Corollary31.WordDefinitions
public import LevyMaps.Proofs.Corollary31.PrefixDensity
public import LevyMaps.Proofs.Corollary31.MovingRatio
public import BGW.StableTrees.RealWalkTightness
public import BGW.StableTrees.RealAttraction
public import BGW.Probability.RealWalkExitCount
public import BGW.Probability.BridgeConvergence.Basic

/-!
# The end of a walk bridge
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

/-- The real step law obtained by centering the cast integer step law at `c`. -/
private noncomputable def centeredRealLaw (ν : Measure ℤ) [IsProbabilityMeasure ν] (c : ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨ν.map (fun z : ℤ => (z : ℝ) - c), inferInstance⟩

private theorem sumLaw_centeredRealLaw (ν : Measure ℤ) [IsProbabilityMeasure ν] (c : ℝ) (m : ℕ) :
    (sumLaw (centeredRealLaw ν c) m : Measure ℝ) =
      (intWalk ν m).map (fun z : ℤ => (z : ℝ) - (m : ℝ) * c) := by
  let f : ℤ → ℝ := fun z => (z : ℝ) - c
  let P : Measure (Fin m → ℤ) := Measure.pi fun _ : Fin m => ν
  let s : (Fin m → ℝ) → ℝ := fun x => ∑ i, x i
  have hs : Measurable s := by fun_prop
  have hP : P = intIncrementLaw ν m := rfl
  have hsum_int : P.map (fun y : Fin m → ℤ => ∑ i, y i) = intWalk ν m := by
    change (Measure.pi (fun _ : Fin m => ν)).map
      (fun y : Fin m → ℤ => ∑ i, y i) = intWalk ν m
    exact map_sum_pi_eq_intWalk ν m
  have hcast : P.map (fun y : Fin m → ℤ => ∑ i, (y i : ℝ)) =
      (intWalk ν m).map (fun z : ℤ => (z : ℝ)) := by
    calc
      P.map (fun y : Fin m → ℤ => ∑ i, (y i : ℝ)) =
          P.map ((fun z : ℤ => (z : ℝ)) ∘ (fun y : Fin m → ℤ => ∑ i, y i)) := by
        congr 1
        funext y
        simp [Int.cast_sum]
      _ = (P.map (fun y : Fin m → ℤ => ∑ i, y i)).map (fun z : ℤ => (z : ℝ)) := by
        rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
      _ = (intWalk ν m).map (fun z : ℤ => (z : ℝ)) := by
        rw [hsum_int]
  have hpi : Measure.pi (fun _ : Fin m => (centeredRealLaw ν c : Measure ℝ)) =
      P.map (fun y : Fin m → ℤ => fun i : Fin m => f (y i)) := by
    change Measure.pi (fun _ : Fin m => ν.map f) =
      P.map (fun y : Fin m → ℤ => fun i : Fin m => f (y i))
    rw [← Measure.pi_map_pi (μ := fun _ : Fin m => ν)
      (f := fun _ : Fin m => f) (fun _ => (measurable_of_countable f).aemeasurable)]
  have hpartial : (fun ω : ℕ → ℝ => partialSum ω m) = s ∘ prefixVec m := by
    funext ω
    change partialSum ω m = ∑ i : Fin m, ω i
    exact (Fin.sum_univ_eq_sum_range (fun i => ω i) m).symm
  have hcoord : Measurable (fun y : Fin m → ℤ => fun i : Fin m => f (y i)) :=
    measurable_of_countable _
  have hsumf : (fun y : Fin m → ℤ => s (fun i : Fin m => f (y i))) =
      (fun y : Fin m → ℤ => (∑ i, (y i : ℝ)) - (m : ℝ) * c) := by
    funext y
    simp [s, f, Finset.sum_sub_distrib]
  have hsub : Measurable (fun x : ℝ => x - (m : ℝ) * c) := by
    simpa only [id_eq] using measurable_id.sub_const ((m : ℝ) * c)
  have hsubcast : P.map (fun y : Fin m → ℤ => (∑ i, (y i : ℝ)) - (m : ℝ) * c) =
      (P.map (fun y : Fin m → ℤ => ∑ i, (y i : ℝ))).map
        (fun x : ℝ => x - (m : ℝ) * c) := by
    exact (Measure.map_map hsub
      (measurable_of_countable (fun y : Fin m → ℤ => ∑ i, (y i : ℝ)))).symm
  calc
    (sumLaw (centeredRealLaw ν c) m : Measure ℝ) =
        Measure.map (fun ω : ℕ → ℝ => partialSum ω m)
          (iidLaw (centeredRealLaw ν c) : Measure (ℕ → ℝ)) := by rw [coe_sumLaw]
    _ = Measure.map s (Measure.pi
          (fun _ : Fin m => (centeredRealLaw ν c : Measure ℝ))) := by
      rw [hpartial, ← Measure.map_map hs (measurable_prefixVec m), iidLaw_map_prefix]
    _ = Measure.map s (P.map (fun y : Fin m → ℤ => fun i : Fin m => f (y i))) := by
      rw [hpi]
    _ = P.map (fun y : Fin m → ℤ => s (fun i : Fin m => f (y i))) := by
      exact Measure.map_map hs hcoord
    _ = P.map (fun y : Fin m → ℤ => (∑ i, (y i : ℝ)) - (m : ℝ) * c) := by
      rw [hsumf]
    _ = (P.map (fun y : Fin m → ℤ => ∑ i, (y i : ℝ))).map
          (fun x : ℝ => x - (m : ℝ) * c) := hsubcast
    _ = ((intWalk ν m).map (fun z : ℤ => (z : ℝ))).map
          (fun x : ℝ => x - (m : ℝ) * c) := by rw [hcast]
    _ = (intWalk ν m).map (fun z : ℤ => (z : ℝ) - (m : ℝ) * c) :=
      Measure.map_map hsub (measurable_of_countable (fun z : ℤ => (z : ℝ)))

private theorem IsStableAttracted.isRealStableAttracted_centered
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {α c : ℝ} {a : ℕ → ℝ}
    (h : IsStableAttracted ν α c a) :
    IsRealStableAttracted (centeredRealLaw ν c) α a := by
  obtain ⟨X, hX, hL, hconv⟩ := h.converges
  have hXeq : X = (stableLaw α : Measure ℝ) :=
    eq_stableLaw_of_laplace h.alpha_mem hL
  refine ⟨h.alpha_mem, ?_, ?_⟩
  · exact eventually_atTop.mpr h.pos
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have hφ := hconv φ
    rw [hXeq] at hφ
    refine hφ.congr' ?_
    filter_upwards [] with n
    have hscaled : (scaledSumLaw (centeredRealLaw ν c) a n : Measure ℝ) =
        (intWalk ν n).map (fun z : ℤ => ((z : ℝ) - (n : ℝ) * c) / a n) := by
      change Measure.map (fun x : ℝ => x / a n)
          (sumLaw (centeredRealLaw ν c) n : Measure ℝ) = _
      rw [sumLaw_centeredRealLaw]
      rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
      rfl
    rw [hscaled]

private lemma measurable_centeredIncrements (m : ℕ) (c : ℝ) :
    Measurable (centeredIncrements (m := m) c) := by
  refine Measurable.of_eval ?_
  intro j
  by_cases hj : j < m
  · simp only [centeredIncrements, hj, dite_true]
    exact measurable_of_countable _
  · simp only [centeredIncrements, hj, dite_false]
    exact measurable_const

private lemma measurable_centeredPath (m : ℕ) (c r : ℝ) :
    Measurable (fun y : Fin m → ℤ => centeredPath c r y) :=
  (measurable_realStepPath 1 m r).comp (measurable_centeredIncrements m c)

private lemma map_ctr_infinitePi_int (ν : Measure ℤ) [IsProbabilityMeasure ν] (c : ℝ) :
    ((Measure.infinitePi (fun _ : ℕ => ν)).map
      (fun ω : ℕ → ℤ => fun i : ℕ => (ω i : ℝ) - c)) =
    (iidLaw (centeredRealLaw ν c) : Measure (ℕ → ℝ)) := by
  change (Measure.infinitePi (fun _ : ℕ => ν)).map
        (fun ω : ℕ → ℤ => fun i : ℕ => (ω i : ℝ) - c) =
      Measure.infinitePi (fun _ : ℕ => ν.map (fun z : ℤ => (z : ℝ) - c))
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => ν)
    (f := fun _ (z : ℤ) => (z : ℝ) - c)
    (fun _ => measurable_of_countable (fun z : ℤ => (z : ℝ) - c))

private lemma map_prefix_infinitePi_int (ν : Measure ℤ) [IsProbabilityMeasure ν] (m : ℕ) :
    ((Measure.infinitePi (fun _ : ℕ => ν)).map
      (fun ω : ℕ → ℤ => fun i : Fin m => ω i)) = intIncrementLaw ν m := by
  change Measure.map (fun ω : ℕ → ℤ => fun i : Fin m => ω (i : ℕ))
    (Measure.infinitePi (fun _ : ℕ => ν)) = Measure.pi (fun _ : Fin m => ν)
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin m => (i : ℕ))
    Fin.val_injective, Measure.infinitePi_eq_pi]

private theorem freePathLaw_eq_stepPathLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (c r : ℝ) (m : ℕ) :
    ((intIncrementLaw ν m).map (fun y : Fin m → ℤ => centeredPath c r y)) =
      (stepPathLaw (centeredRealLaw ν c) 1 (fun _ : ℕ => r) m : Measure (D 1 ℝ)) := by
  let PZ : Measure (ℕ → ℤ) := Measure.infinitePi (fun _ : ℕ => ν)
  let F : (ℕ → ℤ) → (Fin m → ℤ) := fun ω i => ω i
  let ctr : (ℕ → ℤ) → (ℕ → ℝ) := fun ω i => (ω i : ℝ) - c
  have hF : Measurable F := by
    refine Measurable.of_eval ?_
    intro i
    simpa only [F] using (measurable_pi_apply (i : ℕ))
  have hctr : Measurable ctr :=
    Measurable.of_eval fun i =>
      (measurable_of_countable (fun z : ℤ => (z : ℝ) - c)).comp (measurable_pi_apply i)
  have hmapF : PZ.map F = intIncrementLaw ν m := map_prefix_infinitePi_int ν m
  have hdep (ω : ℕ → ℤ) :
      centeredPath c r (F ω) = realStepPath 1 m r (ctr ω) := by
    ext t
    rw [centeredPath, realStepPath_apply, realStepPath_apply]
    congr 1
    unfold partialSum centeredIncrements
    let k := ⌊(m : ℝ) * (t : ℝ)⌋₊
    have hk : k ≤ m :=
      Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg m) t.2.2)
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < m := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
    simp [F, ctr, hjlt]
  calc
    ((intIncrementLaw ν m).map (fun y : Fin m → ℤ => centeredPath c r y))
      = (PZ.map F).map (fun y : Fin m → ℤ => centeredPath c r y) := by rw [hmapF]
    _ = PZ.map ((fun y : Fin m → ℤ => centeredPath c r y) ∘ F) := by
      exact Measure.map_map (measurable_centeredPath m c r) hF
    _ = PZ.map (realStepPath 1 m r ∘ ctr) := by
      congr 1
      funext ω
      exact hdep ω
    _ = (PZ.map ctr).map (realStepPath 1 m r) := by
      exact (Measure.map_map (measurable_realStepPath 1 m r) hctr).symm
    _ = (iidLaw (centeredRealLaw ν c) : Measure (ℕ → ℝ)).map
          (realStepPath 1 m r) := by
      rw [map_ctr_infinitePi_int ν c]
    _ = (stepPathLaw (centeredRealLaw ν c) 1 (fun _ : ℕ => r) m : Measure (D 1 ℝ)) := rfl

private def reverseIntVec {m : ℕ} (y : Fin m → ℤ) : Fin m → ℤ := fun i => y i.rev

private lemma measurable_reverseIntVec (m : ℕ) : Measurable (reverseIntVec (m := m)) :=
  measurable_of_countable _

private lemma reverseIntVec_preimage_endpointEvent (m : ℕ) (b : ℤ) :
    reverseIntVec ⁻¹' endpointEvent m b = endpointEvent m b := by
  ext y
  simp only [Set.mem_preimage, endpointEvent, Set.mem_ofPred_eq, reverseIntVec]
  have hsum' : (∑ i : Fin m, y i.rev) = ∑ i : Fin m, y i := by
    simpa using Equiv.sum_comp (Fin.revPerm (n := m)) y
  rw [hsum']

private lemma map_reverseIntVec_intIncrementLaw (ν : Measure ℤ) [IsProbabilityMeasure ν] (m : ℕ) :
    ((intIncrementLaw ν m).map reverseIntVec) = intIncrementLaw ν m := by
  have hp := Measure.pi_map_piCongrLeft (Fin.revPerm (n := m))
    (fun _ : Fin m => ν)
  change (Measure.pi fun _ : Fin m => ν).map reverseIntVec =
    Measure.pi fun _ : Fin m => ν
  have hf : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℤ) Fin.revPerm) =
      reverseIntVec := by
    funext ω i
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin m => ℤ)
      Fin.revPerm ω i.rev
    simpa [reverseIntVec] using hh
  rw [hf] at hp
  exact hp

private lemma map_reverseIntVec_endpointLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (m : ℕ) (b : ℤ) :
    ((endpointLaw ν m b).map reverseIntVec) = endpointLaw ν m b := by
  have hb := reverseIntVec_preimage_endpointEvent m b
  have hm : (ProbabilityTheory.cond (intIncrementLaw ν m)
        (reverseIntVec ⁻¹' endpointEvent m b)).map reverseIntVec =
      ProbabilityTheory.cond ((intIncrementLaw ν m).map reverseIntVec) (endpointEvent m b) := by
    ext S hS
    rw [Measure.map_apply (measurable_reverseIntVec m) hS,
      cond_apply' ((measurable_reverseIntVec m) hS), cond_apply' hS,
      Measure.map_apply (measurable_reverseIntVec m) (Set.to_countable _).measurableSet,
      Measure.map_apply (measurable_reverseIntVec m)
        ((Set.to_countable _).measurableSet.inter hS),
      preimage_inter]
  simpa only [hb, map_reverseIntVec_intIncrementLaw, endpointLaw] using hm

private noncomputable def revTime (m : ℕ) (hm : 0 < m) (t : Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 :=
  let k := ⌊(m : ℝ) * (t : ℝ)⌋₊
  ⟨((m - k : ℕ) : ℝ) / (m : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg m),
    by
      have hk : k ≤ m :=
        Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg m) t.2.2)
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      exact (div_le_one hmR).mpr (by exact_mod_cast Nat.sub_le m k)⟩

private lemma floor_mul_revTime (m : ℕ) (hm : 0 < m) (t : Set.Icc (0 : ℝ) 1) :
    ⌊(m : ℝ) * (revTime m hm t : ℝ)⌋₊ = m - ⌊(m : ℝ) * (t : ℝ)⌋₊ := by
  change ⌊(m : ℝ) * (((m - ⌊(m : ℝ) * (t : ℝ)⌋₊ : ℕ) : ℝ) / (m : ℝ))⌋₊ = _
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mul_div_cancel₀ _ hmR, Nat.floor_natCast]

private lemma centeredPath_reverseIntVec_apply {m : ℕ} (hm : 0 < m) (c r : ℝ)
    (y : Fin m → ℤ) (t : Set.Icc (0 : ℝ) 1) :
    centeredPath c r (reverseIntVec y) (revTime m hm t) =
      (((∑ i, (y i : ℝ)) - (m : ℝ) * c) / r) - centeredPath c r y t := by
  let k := ⌊(m : ℝ) * (t : ℝ)⌋₊
  let f : ℕ → ℝ := centeredIncrements c y
  have hk_le : k ≤ m :=
    Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg m) t.2.2)
  have hrev_eq : ∀ j < m - k,
      centeredIncrements c (reverseIntVec y) j = f (m - 1 - j) := by
    intro j hj
    have hjm : j < m := lt_of_lt_of_le hj (Nat.sub_le m k)
    have hlt : m - 1 - j < m := by omega
    have hval : reverseIntVec y ⟨j, hjm⟩ = y ⟨m - 1 - j, hlt⟩ := by
      apply congrArg y
      apply Fin.ext
      simp [Fin.val_rev]
      omega
    simp only [centeredIncrements, hjm, dite_true]
    change (reverseIntVec y ⟨j, hjm⟩ : ℝ) - c = f (m - 1 - j)
    rw [hval]
    simp [f, centeredIncrements, hlt]
  have hsum_rev : partialSum (centeredIncrements c (reverseIntVec y)) (m - k) =
      ∑ j ∈ Finset.range (m - k), f (m - 1 - j) := by
    unfold partialSum
    apply Finset.sum_congr rfl
    intro j hj
    exact hrev_eq j (Finset.mem_range.mp hj)
  have h1 : ∑ j ∈ Finset.range (m - k), f (m - 1 - j) =
      ∑ j ∈ Finset.range (m - k), f (k + (m - k - 1 - j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show k + (m - k - 1 - j) = m - 1 - j by omega]
  have h2 := Finset.sum_range_reflect (fun j => f (k + j)) (m - k)
  have h3 := Finset.sum_range_add f k (m - k)
  rw [Nat.add_sub_cancel' hk_le] at h3
  have htotal : ∑ i ∈ Finset.range m, f i = (∑ i, (y i : ℝ)) - (m : ℝ) * c := by
    rw [← Fin.sum_univ_eq_sum_range f m]
    have hfi : ∀ i : Fin m, f i = (y i : ℝ) - c := by
      intro i
      simp [f, centeredIncrements, i.isLt]
    calc
      ∑ i : Fin m, f i = ∑ i : Fin m, ((y i : ℝ) - c) :=
        Finset.sum_congr rfl (fun i _ => hfi i)
      _ = (∑ i : Fin m, (y i : ℝ)) - (m : ℝ) * c := by
        rw [Finset.sum_sub_distrib]
        simp
  have hsuffix : ∑ j ∈ Finset.range (m - k), f (k + j) =
      (∑ i ∈ Finset.range m, f i) - ∑ i ∈ Finset.range k, f i := by
    linarith
  have hpart : partialSum (centeredIncrements c (reverseIntVec y)) (m - k) =
      (∑ i, (y i : ℝ)) - (m : ℝ) * c - partialSum (centeredIncrements c y) k := by
    rw [hsum_rev, h1, h2, hsuffix, htotal]
    rfl
  rw [centeredPath, centeredPath, realStepPath_apply, realStepPath_apply,
    floor_mul_revTime]
  rw [hpart]
  ring

private noncomputable def shiftConstantPath (c : ℝ) (f : D 1 ℝ) : D 1 ℝ where
  toFun t := f t + c
  isCadlag' := by
    have hconst : IsCadlag (fun _ : Set.Icc (0 : ℝ) 1 => c) :=
      (continuous_const (y := c)).isCadlag
    change IsCadlag ((f : Set.Icc (0 : ℝ) 1 → ℝ) + fun _ => c)
    exact (isCadlag f).add hconst

private lemma shiftConstantPath_apply (c : ℝ) (f : D 1 ℝ) (t : Set.Icc (0 : ℝ) 1) :
    shiftConstantPath c f t = f t + c := rfl

private lemma measurable_shiftConstantPath (c : ℝ) : Measurable (shiftConstantPath c) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (shiftConstantPath c)
      (inferInstance : MeasurableSpace (D 1 ℝ)) ≤
    (inferInstance : MeasurableSpace (D 1 ℝ))
  rw [measurableSpace_eq_iSup_comap_eval (T := (1 : ℝ)) (E := ℝ) (S := Set.univ)
    dense_univ (by norm_num) (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def, Set.mem_univ, iSup_true]
  intro t
  have hcomp : (fun f : D 1 ℝ => shiftConstantPath c f t) =
      (fun x : ℝ => x + c) ∘ (fun f : D 1 ℝ => f t) := by
    funext f
    rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact le_trans
    (MeasurableSpace.comap_mono (measurable_id.add_const c).comap_le)
    (le_iSup_of_le t le_rfl)

private lemma restrict_restrict_path {a b : ℝ} (hba : b ≤ a) (ha1 : a ≤ 1) (f : D 1 ℝ) :
    BGW.Skorokhod.restrict (T := a) (E := ℝ) (a := b) hba
        (BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ) (a := a) ha1 f) =
      BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ) (a := b) (le_trans hba ha1) f := by
  ext t
  rfl

private lemma restrict_realStepPath (m : ℕ) (r a : ℝ) (ha1 : a ≤ 1) (ω : ℕ → ℝ) :
    BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ) (a := a) ha1
        (BGW.Skorokhod.realStepPath 1 m r ω) =
      BGW.Skorokhod.realStepPath a m r ω := by
  ext t
  rfl

private lemma free_restrict_eq_stepPathLaw
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (c r : ℝ) (m : ℕ) {a : ℝ} (ha : a ≤ 1) :
    ((intIncrementLaw ν m).map
      (fun y : Fin m → ℤ => BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ)
        (a := a) ha (centeredPath c r y))) =
    (stepPathLaw (centeredRealLaw ν c) a (fun _ : ℕ => r) m : Measure (D a ℝ)) := by
  let Y : (Fin m → ℤ) → D 1 ℝ := fun y => centeredPath c r y
  have hY : Measurable Y := measurable_centeredPath m c r
  have hres : Measurable (BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ)
      (a := a) ha) := BGW.Skorokhod.measurable_restrict (T := (1 : ℝ)) (a := a) ha
  calc
    ((intIncrementLaw ν m).map
        (fun y : Fin m → ℤ => BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ)
          (a := a) ha (centeredPath c r y)))
      = ((intIncrementLaw ν m).map Y).map
          (BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ) (a := a) ha) := by
        simpa only [Function.comp_def, Y] using (Measure.map_map hres hY).symm
    _ = ((stepPathLaw (centeredRealLaw ν c) 1 (fun _ : ℕ => r) m :
          Measure (D 1 ℝ))).map
          (BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ) (a := a) ha) := by
        change ((intIncrementLaw ν m).map (fun y => centeredPath c r y)).map _ = _
        rw [freePathLaw_eq_stepPathLaw ν c r m]
    _ = (iidLaw (centeredRealLaw ν c) : Measure (ℕ → ℝ)).map
          (fun ω : ℕ → ℝ => BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ)
            (a := a) ha (realStepPath 1 m r ω)) := by
        rw [coe_stepPathLaw]
        simpa only [Function.comp_def] using
          Measure.map_map hres (measurable_realStepPath 1 m r)
    _ = (iidLaw (centeredRealLaw ν c) : Measure (ℕ → ℝ)).map
          (realStepPath a m r) := by
        apply congrArg (fun g : (ℕ → ℝ) → D a ℝ =>
          Measure.map g (iidLaw (centeredRealLaw ν c) : Measure (ℕ → ℝ)))
        funext ω
        exact restrict_realStepPath m r a ha ω
    _ = (stepPathLaw (centeredRealLaw ν c) a (fun _ : ℕ => r) m : Measure (D a ℝ)) :=
      (coe_stepPathLaw (centeredRealLaw ν c) a (fun _ : ℕ => r) m).symm

private lemma centeredBridge_terminal_le_prefix
    (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {m : ℕ} (hm : 0 < m) {b : ℤ} {r : ℝ}
    (hb : intIncrementLaw ν m (endpointEvent m b) ≠ 0)
    {δ ε z : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (_hε : 0 < ε)
    (hshift : |((b : ℝ) - (m : ℝ) * mean ν) / r - z| < ε / 2)
    (hb1 : δ + 1 / (m : ℝ) ≤ 1) :
    (centeredBridgeLaw ν m b r hb).toMeasure
        {f | ∃ t : Set.Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧ ε < |f t - z|} ≤
      (centeredBridgeLaw ν m b r hb).toMeasure
        (BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ)
          (a := δ + 1 / (m : ℝ)) hb1 ⁻¹'
          BGW.Probability.BridgeConvergence.windowExceed
            (T := δ + 1 / (m : ℝ)) 0 (ε / 2)) := by
  classical
  let c : ℝ := δ + 1 / (m : ℝ)
  let Y : (Fin m → ℤ) → D 1 ℝ := fun y => centeredPath (mean ν) r y
  let Eterm : Set (D 1 ℝ) :=
    {f | ∃ t : Set.Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧ ε < |f t - z|}
  let Eearly : Set (D 1 ℝ) :=
    BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ) (a := c) hb1 ⁻¹'
      BGW.Probability.BridgeConvergence.windowExceed (T := c) 0 (ε / 2)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  have hc1 : c ≤ 1 := hb1
  have hY : Measurable Y := measurable_centeredPath m (mean ν) r
  have hWterm : MeasurableSet
      (BGW.Probability.BridgeConvergence.windowExceed (T := (1 : ℝ)) (1 - δ) ε) :=
    BGW.Probability.BridgeConvergence.measurableSet_windowExceed
      (by linarith) (by linarith)
  have hEterm_meas : MeasurableSet Eterm := by
    have heq : Eterm = (shiftConstantPath (-z)) ⁻¹'
        BGW.Probability.BridgeConvergence.windowExceed (T := (1 : ℝ)) (1 - δ) ε := by
      ext f
      simp [Eterm, shiftConstantPath, BGW.Probability.BridgeConvergence.windowExceed,
        sub_eq_add_neg, add_comm]
    rw [heq]
    exact hWterm.preimage (measurable_shiftConstantPath (-z))
  have hWearly : MeasurableSet
      (BGW.Probability.BridgeConvergence.windowExceed (T := c) 0 (ε / 2)) :=
    BGW.Probability.BridgeConvergence.measurableSet_windowExceed le_rfl hc0
  have hEearly_meas : MeasurableSet Eearly :=
    hWearly.preimage (BGW.Skorokhod.measurable_restrict (T := (1 : ℝ)) (a := c) hc1)
  change (Measure.map Y (endpointLaw ν m b)) Eterm ≤
    (Measure.map Y (endpointLaw ν m b)) Eearly
  rw [Measure.map_apply hY hEterm_meas, Measure.map_apply hY hEearly_meas]
  let Sset : Set (Fin m → ℤ) := endpointEvent m b
  have hSmeas : MeasurableSet Sset := (Set.to_countable _).measurableSet
  have hAmeas : MeasurableSet (Y ⁻¹' Eterm) := hY hEterm_meas
  have hBmeas : MeasurableSet (Y ⁻¹' Eearly) := hY hEearly_meas
  have hcond : (endpointLaw ν m b) (Y ⁻¹' Eterm) =
      (endpointLaw ν m b) (Sset ∩ Y ⁻¹' Eterm) := by
    change (ProbabilityTheory.cond (intIncrementLaw ν m) Sset) (Y ⁻¹' Eterm) =
      (ProbabilityTheory.cond (intIncrementLaw ν m) Sset) (Sset ∩ Y ⁻¹' Eterm)
    rw [cond_apply' hAmeas, cond_apply' (hSmeas.inter hAmeas)]
    congr 1
    rw [← Set.inter_assoc, Set.inter_self]
  have hsub : Sset ∩ Y ⁻¹' Eterm ⊆ reverseIntVec ⁻¹' (Y ⁻¹' Eearly) := by
    rintro y ⟨hyS, hyTerm⟩
    have hySum : (∑ i, y i) = b := hyS
    obtain ⟨t, htlow, htabs⟩ := hyTerm
    let k := ⌊(m : ℝ) * (t : ℝ)⌋₊
    let u := revTime m hm t
    have hu : (u : ℝ) ≤ c := by
      have hkgt : (m : ℝ) * (t : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_le : k ≤ m :=
        Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg m) t.2.2)
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have hlow : (1 - δ) ≤ (t : ℝ) := htlow
      have hjreal : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hk_le
      have hlt : ((m - k : ℕ) : ℝ) < (m : ℝ) * δ + 1 := by
        have hmul := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
        nlinarith
      have hdiv : (((m - k : ℕ) : ℝ) / (m : ℝ)) < ((m : ℝ) * δ + 1) / (m : ℝ) :=
        div_lt_div_of_pos_right hlt hmR
      have hrhs : ((m : ℝ) * δ + 1) / (m : ℝ) = δ + 1 / (m : ℝ) := by
        field_simp [hmR.ne']
      have hu_val : (u : ℝ) = ((m - k : ℕ) : ℝ) / (m : ℝ) := rfl
      rw [hu_val]
      change ((m - k : ℕ) : ℝ) / (m : ℝ) ≤ δ + 1 / (m : ℝ)
      rw [← hrhs]
      exact hdiv.le
    have hgval := centeredPath_reverseIntVec_apply hm (mean ν) r y t
    have hsum_real : (∑ i, (y i : ℝ)) = (b : ℝ) := by exact_mod_cast hySum
    have heq : centeredPath (mean ν) r y t - z =
        (((b : ℝ) - (m : ℝ) * mean ν) / r - z) -
          centeredPath (mean ν) r (reverseIntVec y) u := by
      rw [hgval, hsum_real]
      ring
    rw [heq] at htabs
    have htri := abs_sub_le
      (((b : ℝ) - (m : ℝ) * mean ν) / r - z) (0 : ℝ)
      (centeredPath (mean ν) r (reverseIntVec y) u)
    simp only [sub_zero, zero_sub, abs_neg] at htri
    have hgabs : ε / 2 < |centeredPath (mean ν) r (reverseIntVec y) u| := by
      linarith
    change reverseIntVec y ∈ Y ⁻¹' Eearly
    simp only [Eearly, Y, Set.mem_preimage,
      BGW.Probability.BridgeConvergence.windowExceed, Set.mem_ofPred_eq]
    refine ⟨⟨(u : ℝ), u.2.1, hu⟩, u.2.1, ?_⟩
    have hidx : (⟨(u : ℝ), u.2.1, hu.trans hc1⟩ : Set.Icc (0 : ℝ) 1) = u := by
      apply Subtype.ext
      rfl
    change ε / 2 < |centeredPath (mean ν) r (reverseIntVec y)
      ⟨(u : ℝ), u.2.1, hu.trans hc1⟩|
    rw [hidx]
    exact hgabs
  calc
    (endpointLaw ν m b) (Y ⁻¹' Eterm)
      = (endpointLaw ν m b) (Sset ∩ Y ⁻¹' Eterm) := hcond
    _ ≤ (endpointLaw ν m b) (reverseIntVec ⁻¹' (Y ⁻¹' Eearly)) :=
      measure_mono hsub
    _ = ((endpointLaw ν m b).map reverseIntVec) (Y ⁻¹' Eearly) :=
      (Measure.map_apply (measurable_reverseIntVec m) hBmeas).symm
    _ = (endpointLaw ν m b) (Y ⁻¹' Eearly) := by
      rw [map_reverseIntVec_endpointLaw]

/-- Endpoint control for the centered conditioned walks. Reversal transfers the
last window to an initial window controlled by a bounded prefix density. -/
theorem centeredBridge_terminal (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {α : ℝ} {a : ℕ → ℝ} (ha : Monotone a)
    (hint : Integrable (fun j : ℤ => (j : ℝ)) ν) (hspan : ¬ IsLatticeLaw ν)
    (h : IsStableAttracted ν α (mean ν) a)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {b : ℕ → ℤ} {z : ℝ}
    (hz : Tendsto (fun k => ((b k : ℝ) - m k * mean ν) / a (m k)) atTop (𝓝 z))
    (hb : ∀ k, intIncrementLaw ν (m k) (endpointEvent (m k) (b k)) ≠ 0) :
    ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ k in atTop,
        (centeredBridgeLaw ν (m k) (b k) (a (m k)) (hb k)).toMeasure
          {f | ∃ t : I, 1 - δ ≤ (t : ℝ) ∧ ε < |f t - z|} < ENNReal.ofReal η := by
  intro ε η hε hη
  have hReal : IsRealStableAttracted (centeredRealLaw ν (mean ν)) α a :=
    IsStableAttracted.isRealStableAttracted_centered ν h
  let a0 : ℝ≥0 := 1 / 4
  have ha0 : a0 ∈ Ioo (0 : ℝ≥0) 1 := by norm_num [a0]
  have ha0le1 : (a0 : ℝ) ≤ 1 := by norm_num [a0]
  obtain ⟨⟨C, hC⟩, _⟩ :=
    movingRatio_limit ν ha hint hspan h hm hz (s := (a0 : ℝ)) (by norm_num [a0])
  let Cpos : ℝ := max C 1
  have hCpos : 0 < Cpos := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hqpos : 0 < η / (2 * Cpos) :=
    div_pos hη (mul_pos two_pos hCpos)
  obtain ⟨d, hdpos, Nsmall, hsmall⟩ :=
    hReal.small_block_max (ε / 2) (half_pos hε) (η / (2 * Cpos)) hqpos
  let δ : ℝ := min (d / 4) (1 / 16)
  have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδd : δ ≤ d / 4 := min_le_left _ _
  have hδ16 : δ ≤ 1 / 16 := min_le_right _ _
  obtain ⟨Npos, hNpos⟩ := h.pos
  obtain ⟨Kz, hKz⟩ := Metric.tendsto_atTop.mp hz (ε / 2) (half_pos hε)
  refine ⟨δ, ⟨hδpos, hδ1⟩, ?_⟩
  filter_upwards [hC, hm.eventually (eventually_ge_atTop (max Nsmall 8)),
    hm.eventually (eventually_ge_atTop Npos), eventually_ge_atTop Kz] with k hCk hmBig ham hkz
  have hmN : Nsmall ≤ m k := (le_max_left Nsmall 8).trans hmBig
  have hm8 : 8 ≤ m k := (le_max_right Nsmall 8).trans hmBig
  have hmm : 0 < m k := lt_of_lt_of_le (by norm_num) hm8
  have hmR : (8 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hm8
  have hmposR : (0 : ℝ) < (m k : ℝ) := by exact_mod_cast hmm
  let rnorm : ℝ := a (m k)
  have hrnorm : 0 < rnorm := hNpos (m k) ham
  let c : ℝ := δ + 1 / (m k : ℝ)
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  have hc0 : 0 ≤ c := hcpos.le
  have hc_le_a0 : c ≤ (a0 : ℝ) := by
    have h1m : 1 / (m k : ℝ) ≤ 1 / 8 :=
      one_div_le_one_div_of_le (by norm_num) hmR
    have ha0val : (a0 : ℝ) = 1 / 4 := by norm_num [a0]
    dsimp [c]
    rw [ha0val]
    linarith
  have hc_le_1 : c ≤ 1 := hc_le_a0.trans ha0le1
  have hshift : |((b k : ℝ) - (m k : ℝ) * mean ν) / a (m k) - z| < ε / 2 := by
    have h := hKz k hkz
    rwa [Real.dist_eq] at h
  let B := centeredBridgeLaw ν (m k) (b k) (a (m k)) (hb k)
  let Eterm : Set (D 1 ℝ) :=
    {f | ∃ t : Set.Icc (0 : ℝ) 1, 1 - δ ≤ (t : ℝ) ∧ ε < |f t - z|}
  let Wc : Set (D c ℝ) :=
    BGW.Probability.BridgeConvergence.windowExceed (T := c) 0 (ε / 2)
  let Ea0 : Set (D (a0 : ℝ) ℝ) :=
    BGW.Skorokhod.restrict (T := (a0 : ℝ)) (E := ℝ) (a := c) hc_le_a0 ⁻¹' Wc
  let Eearly : Set (D 1 ℝ) :=
    BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ) (a := c) hc_le_1 ⁻¹' Wc
  have hterm : B.toMeasure Eterm ≤ B.toMeasure Eearly :=
    centeredBridge_terminal_le_prefix ν hmm (hb k) hδpos hδ1 hε hshift hc_le_1
  have hres0 : Measurable (BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ)
      (a := (a0 : ℝ)) ha0le1) :=
    BGW.Skorokhod.measurable_restrict (T := (1 : ℝ)) (a := (a0 : ℝ)) ha0le1
  have hWc_meas : MeasurableSet Wc :=
    BGW.Probability.BridgeConvergence.measurableSet_windowExceed le_rfl hc0
  have hEa0_meas : MeasurableSet Ea0 :=
    hWc_meas.preimage (BGW.Skorokhod.measurable_restrict (T := (a0 : ℝ)) (a := c) hc_le_a0)
  have hpre_eq : (BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ)
      (a := (a0 : ℝ)) ha0le1) ⁻¹' Ea0 = Eearly := by
    ext f
    simp only [Set.mem_preimage, Eearly, Ea0]
    rw [restrict_restrict_path hc_le_a0 ha0le1 f]
  have hprefix_map : (prefixLaw B a0 ha0.2.le).toMeasure Ea0 =
      B.toMeasure (BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ)
        (a := (a0 : ℝ)) ha0le1 ⁻¹' Ea0) := by
    change ((B.toMeasure).map (BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ)
      (a := (a0 : ℝ)) ha0le1)) Ea0 = _
    exact Measure.map_apply hres0 hEa0_meas
  have hprefix_eq : B.toMeasure Eearly = (prefixLaw B a0 ha0.2.le).toMeasure Ea0 := by
    rw [← hpre_eq]
    exact hprefix_map.symm
  have hPrefixDens := centeredBridge_prefix_density ν (m := m k) (b := b k)
    (r := a (m k)) hrnorm (hb k) a0 ha0
  let freeFull : Measure (D (a0 : ℝ) ℝ) :=
    (intIncrementLaw ν (m k)).map
      (fun y : Fin (m k) → ℤ => BGW.Skorokhod.restrict (T := (1 : ℝ)) (E := ℝ)
        (a := (a0 : ℝ)) ha0le1 (centeredPath (mean ν) (a (m k)) y))
  have hdens : (prefixLaw B a0 ha0.2.le).toMeasure Ea0 =
      ∫⁻ x in Ea0, ENNReal.ofReal
        (movingRatio ν (m k) (b k) (a (m k)) (a0 : ℝ) (endValue a0 x)) ∂freeFull := by
    change (prefixLaw (centeredBridgeLaw ν (m k) (b k) (a (m k)) (hb k)) a0 ha0.2.le).toMeasure Ea0 = _
    rw [hPrefixDens]
    exact withDensity_apply _ hEa0_meas
  have hratio_le : ∀ x : D (a0 : ℝ) ℝ,
      movingRatio ν (m k) (b k) (a (m k)) (a0 : ℝ) (endValue a0 x) ≤ Cpos := by
    intro x
    exact (hCk (endValue a0 x)).2.trans (le_max_left C 1)
  have hlintegral_le :
      (∫⁻ x in Ea0, ENNReal.ofReal
        (movingRatio ν (m k) (b k) (a (m k)) (a0 : ℝ) (endValue a0 x)) ∂freeFull) ≤
      ENNReal.ofReal Cpos * freeFull Ea0 := by
    calc
      (∫⁻ x in Ea0, ENNReal.ofReal
          (movingRatio ν (m k) (b k) (a (m k)) (a0 : ℝ) (endValue a0 x)) ∂freeFull)
        ≤ ∫⁻ x in Ea0, ENNReal.ofReal Cpos ∂freeFull := by
          apply lintegral_mono
          intro x
          exact ENNReal.ofReal_le_ofReal (hratio_le x)
      _ = ENNReal.ofReal Cpos * freeFull Ea0 := by simp
  have hfree_eq : freeFull =
      (stepPathLaw (centeredRealLaw ν (mean ν)) (a0 : ℝ) (fun _ : ℕ => a (m k)) (m k) :
        Measure (D (a0 : ℝ) ℝ)) := by
    exact free_restrict_eq_stepPathLaw ν (mean ν) (a (m k)) (m k) ha0le1
  let ρ : ProbabilityMeasure ℝ := centeredRealLaw ν (mean ν)
  have hresC : Measurable (BGW.Skorokhod.restrict (T := (a0 : ℝ)) (E := ℝ)
      (a := c) hc_le_a0) :=
    BGW.Skorokhod.measurable_restrict (T := (a0 : ℝ)) (a := c) hc_le_a0
  have hstep_restrict :
      ((stepPathLaw ρ (a0 : ℝ) (fun _ : ℕ => a (m k)) (m k) :
          Measure (D (a0 : ℝ) ℝ))).map
        (BGW.Skorokhod.restrict (T := (a0 : ℝ)) (E := ℝ) (a := c) hc_le_a0) =
      (stepPathLaw ρ c (fun _ : ℕ => a (m k)) (m k) : Measure (D c ℝ)) := by
    rw [coe_stepPathLaw, coe_stepPathLaw]
    rw [Measure.map_map hresC (measurable_realStepPath (a0 : ℝ) (m k) (a (m k)))]
    congr 1
  have hfree_step :
      freeFull Ea0 = (stepPathLaw ρ c (fun _ : ℕ => a (m k)) (m k) :
        Measure (D c ℝ)) Wc := by
    rw [hfree_eq]
    calc
      (stepPathLaw ρ (a0 : ℝ) (fun _ : ℕ => a (m k)) (m k) :
          Measure (D (a0 : ℝ) ℝ)) Ea0
        = ((stepPathLaw ρ (a0 : ℝ) (fun _ : ℕ => a (m k)) (m k) :
            Measure (D (a0 : ℝ) ℝ))).map
            (BGW.Skorokhod.restrict (T := (a0 : ℝ)) (E := ℝ) (a := c) hc_le_a0) Wc := by
          exact (Measure.map_apply hresC hWc_meas).symm
      _ = (stepPathLaw ρ c (fun _ : ℕ => a (m k)) (m k) : Measure (D c ℝ)) Wc := by
          rw [hstep_restrict]
  have hWle :
      (stepPathLaw ρ c (fun _ : ℕ => a (m k)) (m k) : Measure (D c ℝ)) Wc ≤
        (stepPathLaw ρ c (fun _ : ℕ => a (m k)) (m k) : Measure (D c ℝ))
          {f | ∃ t, f t ∉ Set.Icc (-(ε / 2)) (ε / 2)} := by
    apply measure_mono
    rintro f ⟨t, _, ht⟩
    refine ⟨t, ?_⟩
    intro hmem
    have habs : |f t| ≤ ε / 2 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
    exact (not_lt_of_ge habs) ht
  have hlen : ((⌊(m k : ℝ) * c⌋₊ : ℕ) : ℝ) ≤ d * (m k : ℝ) + 2 := by
    have hmc_nonneg : 0 ≤ (m k : ℝ) * c := mul_nonneg hmposR.le hc0
    have hfloor : ((⌊(m k : ℝ) * c⌋₊ : ℕ) : ℝ) ≤ (m k : ℝ) * c :=
      Nat.floor_le hmc_nonneg
    have hmδ : (m k : ℝ) * δ ≤ (m k : ℝ) * (d / 4) :=
      mul_le_mul_of_nonneg_left hδd hmposR.le
    have hquarter : (m k : ℝ) * (d / 4) ≤ (m k : ℝ) * d := by
      nlinarith [hmposR.le, hdpos]
    have hmc : (m k : ℝ) * c = (m k : ℝ) * δ + 1 := by
      dsimp [c]
      field_simp [hmposR.ne']
    nlinarith
  have hsmall_k : maxTail ρ (⌊(m k : ℝ) * c⌋₊) ((ε / 2) * a (m k)) ≤
      η / (2 * Cpos) :=
    hsmall (m k) hmN (⌊(m k : ℝ) * c⌋₊) hlen
  have hfree_bound : freeFull Ea0 ≤ ENNReal.ofReal (η / (2 * Cpos)) := by
    calc
      freeFull Ea0 = (stepPathLaw ρ c (fun _ : ℕ => a (m k)) (m k) :
          Measure (D c ℝ)) Wc := hfree_step
      _ ≤ (stepPathLaw ρ c (fun _ : ℕ => a (m k)) (m k) : Measure (D c ℝ))
            {f | ∃ t, f t ∉ Set.Icc (-(ε / 2)) (ε / 2)} := hWle
      _ ≤ ENNReal.ofReal (maxTail ρ (⌊(m k : ℝ) * c⌋₊) ((ε / 2) * a (m k))) :=
        stepPathLaw_not_mem_Icc_le ρ hcpos (fun _ : ℕ => a (m k)) (m k) hrnorm (ε / 2)
      _ ≤ ENNReal.ofReal (η / (2 * Cpos)) := ENNReal.ofReal_le_ofReal hsmall_k
  have hmul_eq : ENNReal.ofReal Cpos * ENNReal.ofReal (η / (2 * Cpos)) =
      ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_mul hCpos.le]
    congr 1
    field_simp [hCpos.ne']
  calc
    B.toMeasure Eterm
      ≤ B.toMeasure Eearly := hterm
    _ = (prefixLaw B a0 ha0.2.le).toMeasure Ea0 := hprefix_eq
    _ = ∫⁻ x in Ea0, ENNReal.ofReal
          (movingRatio ν (m k) (b k) (a (m k)) (a0 : ℝ) (endValue a0 x)) ∂freeFull := hdens
    _ ≤ ENNReal.ofReal Cpos * freeFull Ea0 := hlintegral_le
    _ ≤ ENNReal.ofReal Cpos * ENNReal.ofReal (η / (2 * Cpos)) :=
      mul_le_mul_right hfree_bound _
    _ = ENNReal.ofReal (η / 2) := hmul_eq
    _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)

end Cor31

end LevyMaps
