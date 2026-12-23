module

public import BGW.Skorokhod.MeasurableJumps
public import BGW.Skorokhod.JumpStopping
public import BGW.Skorokhod.JumpEnumeration
public import Mathlib.Topology.UnitInterval

/-!
# The sizes of the jumps of a random path
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod
open Set Filter Topology
open scoped unitInterval NNReal

private theorem leftLim_extendToDLoc_one (f : D 1 ℝ) (t : I) (ht : 0 < t) :
    Function.leftLim (extendToDLoc 1 f).1 ⟨t, t.2.1⟩ = Function.leftLim f t := by
  let κ : ℝ≥0 → I := fun u => ⟨min (u : ℝ) (1 : ℝ), le_min u.2 zero_le_one, min_le_right _ _⟩
  have hc : Continuous κ :=
    (continuous_subtype_val.min continuous_const).subtype_mk _
  have he : κ ⟨t, t.2.1⟩ = t := by
    apply Subtype.ext
    exact min_eq_left t.2.2
  have hmap : MapsTo κ (Set.Iio (⟨t, t.2.1⟩ : ℝ≥0)) (Set.Iio t) := by
    intro u hu
    change min (u : ℝ) 1 < (t : ℝ)
    exact (min_le_left _ _).trans_lt hu
  have hlim : Tendsto κ (𝓝[Set.Iio (⟨t, t.2.1⟩ : ℝ≥0)] ⟨t, t.2.1⟩) (𝓝[Set.Iio t] t) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h := hc.tendsto (⟨t, t.2.1⟩ : ℝ≥0)
      rw [he] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact hmap hu
  have ht' : (0 : ℝ≥0) < ⟨t, t.2.1⟩ := ht
  have hne : NeBot (𝓝[Set.Iio (⟨t, t.2.1⟩ : ℝ≥0)] (⟨t, t.2.1⟩ : ℝ≥0)) :=
    nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, ht'⟩
  exact tendsto_nhds_unique' hne
    ((extendToDLoc 1 f).2.tendsto_nhdsLT_leftLim (⟨t, t.2.1⟩ : ℝ≥0))
    (((isCadlag f).tendsto_nhdsLT_leftLim t).comp hlim)

private lemma finite_setOf_jumpSize_gt_one (f : D 1 ℝ) {a : ℝ} (ha : 0 < a) :
    {t : I | a < |f t - Function.leftLim f t|}.Finite := by
  classical
  let x : ℝ≥0 → ℝ := (extendToDLoc 1 f).1
  have hx : IsCadlag x := (extendToDLoc 1 f).2
  let F : Set ℝ≥0 := {t : ℝ≥0 | t ≤ 1 ∧ a < jumpSize x t}
  have hF : F.Finite := finite_setOf_jump_gt_cadlag hx ha 1
  let emb : I → ℝ≥0 := fun t => ⟨t, t.2.1⟩
  have hinj : Set.InjOn emb (emb ⁻¹' F) := by
    intro t₁ _ t₂ _ h
    exact Subtype.ext (congrArg (fun u : ℝ≥0 => (u : ℝ)) h)
  have hsub : {t : I | a < |f t - Function.leftLim f t|} ⊆ emb ⁻¹' F := by
    intro t ht
    have hle := t.2.2
    have hpos : 0 < t := by
      by_contra hnot
      have hzero : (t : ℝ) = 0 := le_antisymm (le_of_not_gt hnot) t.2.1
      have hbot : IsBot t := by
        intro s
        change (t : ℝ) ≤ (s : ℝ)
        rw [hzero]
        exact s.2.1
      have hlim : Function.leftLim f t = f t := leftLim_eq_of_isBot hbot
      have hneg : a < 0 := by simpa [hlim] using ht
      exact not_lt_of_ge ha.le hneg
    have heval : x (emb t) = f t := by
      dsimp only [x, emb, extendToDLoc]
      change f ⟨min (t : ℝ) (1 : ℝ), le_min t.2.1 zero_le_one, min_le_right _ _⟩ = f t
      congr 1
      exact Subtype.ext (min_eq_left hle)
    have hleft : Function.leftLim x (emb t) = Function.leftLim f t :=
      leftLim_extendToDLoc_one f t hpos
    change emb t ≤ 1 ∧ a < jumpSize x (emb t)
    constructor
    · exact hle
    · rw [jumpSize, heval, hleft]
      exact ht
  exact (hF.preimage hinj).subset hsub

private lemma finite_pointFiber (f : D 1 ℝ) {a : ℝ} (ha : 0 < a) :
    {ε : {ε : ℝ // a < ε} | ∃ t : I, f t - Function.leftLim f t = ε.val}.Finite := by
  classical
  let S : Set I := {t | a < |f t - Function.leftLim f t|}
  have hS : S.Finite := finite_setOf_jumpSize_gt_one f ha
  let g : I → ℝ := fun t => f t - Function.leftLim f t
  have himg : (g '' S).Finite := hS.image g
  have hsub : {ε : {ε : ℝ // a < ε} | ∃ t : I, f t - Function.leftLim f t = ε.val} ⊆
      Subtype.val ⁻¹' (g '' S) := by
    rintro ⟨ε, hε⟩ ⟨t, ht⟩
    have hpos : 0 < g t := by
      dsimp [g]
      rw [ht]
      exact ha.trans hε
    have htS : t ∈ S := by
      change a < |g t|
      rw [abs_of_pos hpos]
      dsimp only [g]
      rw [ht]
      exact hε
    exact ⟨t, htS, ht⟩
  exact (himg.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset hsub

/-- A random path has a jump of a given positive size with probability zero, except for countably many
sizes. -/
theorem countable_setOf_measure_jumpSize_ne_zero (Q : Measure (D 1 ℝ)) [IsProbabilityMeasure Q] :
    {ε : ℝ | 0 < ε ∧ Q {f | ∃ t : I, f t - Function.leftLim f t = ε} ≠ 0}.Countable := by
  classical
  let J : ℝ → Set (D 1 ℝ) := fun ε => {f | ∃ t : I, f t - Function.leftLim f t = ε}
  have hJmeas : ∀ ε : ℝ, ε ≠ 0 → MeasurableSet (J ε) := by
    intro ε hε
    have hfun : ∀ n : ℕ, Measurable (fun f : D 1 ℝ =>
        f (unitJumpTimeCover n f) - Function.leftLim f (unitJumpTimeCover n f)) := by
      intro n
      have hpair : Measurable (fun f : D 1 ℝ => (f, unitJumpTimeCover n f)) :=
        measurable_id.prodMk (unitJumpTimeCover_spec.1 n)
      exact (measurable_eval₂.comp hpair).sub (measurable_unitLeftLim.comp hpair)
    have heq : J ε = ⋃ n, {f : D 1 ℝ |
        f (unitJumpTimeCover n f) - Function.leftLim f (unitJumpTimeCover n f) = ε} := by
      ext f
      simp only [J, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨t, ht⟩
        have hne : f t ≠ Function.leftLim f t := by
          intro h
          apply hε
          rw [← ht, h, sub_self]
        obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 f t hne
        exact ⟨n, by rw [hn]; exact ht⟩
      · rintro ⟨n, hn⟩
        exact ⟨unitJumpTimeCover n f, hn⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n => measurableSet_eq_fun (hfun n) measurable_const
  have hcount : ∀ k : ℕ,
      {i : {ε : ℝ // 1 / (k + 1 : ℝ) < ε} | Q (J i.val) ≠ 0}.Countable := by
    intro k
    have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    let A : {ε : ℝ // 1 / (k + 1 : ℝ) < ε} → Set (D 1 ℝ) := fun i => J i.val
    have hA : ∀ i, MeasurableSet (A i) := fun i =>
      hJmeas i.val (ne_of_gt (hpos.trans i.property))
    have hfin : ∀ f : D 1 ℝ, {i | f ∈ A i}.Finite := fun f =>
      finite_pointFiber f hpos
    exact countable_measure_ne_zero_of_point_finite Q A hA hfin
  have hUnion : {ε : ℝ | 0 < ε ∧ Q (J ε) ≠ 0} ⊆
      ⋃ k : ℕ, Subtype.val ''
        {i : {ε : ℝ // 1 / (k + 1 : ℝ) < ε} | Q (J i.val) ≠ 0} := by
    intro ε hε
    obtain ⟨hpos, hQ⟩ := hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    exact ⟨⟨ε, hk⟩, hQ, rfl⟩
  exact (Set.countable_iUnion fun k => (hcount k).image Subtype.val).mono hUnion

end LevyMaps
