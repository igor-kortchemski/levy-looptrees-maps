module

public import LevyMaps.Proofs.Theorem12.SeparatingPair
public import LevyMaps.Proofs.Theorem12.SpineCoordinates
public import LevyMaps.Proofs.Theorem12.AnalyticMeasurable
public import LevyMaps.Statements.LabelledLooptree
public import LevyMaps.Statements.Definitions
public import LevyMaps.Proofs.Labels.SpineLabels
public import LevyMaps.Proofs.Theorem12.LabelHolder
public import LevyMaps.Proofs.Looptree.PathVariance
public import LevyMaps.Proofs.Looptree.PathDistance
public import LevyMaps.Proofs.Levy.NoNegJump
public import LevyMaps.Proofs.Levy.Record
public import LevyMaps.Proofs.Levy.Occupation
public import LevyMaps.Proofs.Levy.FirstPassage
public import LevyMaps.Proofs.Levy.DyadicScales
public import LevyMaps.Proofs.Levy.DyadicCover
public import LevyMaps.Proofs.Levy.CoverMeasurability
public import LevyMaps.Proofs.Levy.BridgeMinimum
public import LevyMaps.Proofs.Theorem11.LocalPaths
public import LevyMaps.Proofs.Theorem11.BallEstimate
public import LevyMaps.Proofs.Theorem11.Density
public import LevyMaps.Proofs.Levy.ExponentGrowth
public import LevyMaps.Proofs.Labels.Measurability
public import BGW.Skorokhod.VervaatMeasurable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Separating intervals with small labels around almost every point
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory Filter Topology ProbabilityTheory BGW.Skorokhod
open scoped unitInterval NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

/-! ### Elementary estimates for the looptree distance and the variance -/

private lemma sp_pathImage_bddBelow {f : D 1 ℝ} (s t : I) : BddBelow (f '' Icc s t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨f 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (f u) (f 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma sp_pathInf_le {f : D 1 ℝ} {s t u : I} (hu : u ∈ Icc s t) :
    pathInf f s t ≤ f u := by
  unfold pathInf
  exact csInf_le (sp_pathImage_bddBelow s t) ⟨u, hu, rfl⟩

private lemma sp_pathInf_self {f : D 1 ℝ} (t : I) : pathInf f t t = f t := by
  apply le_antisymm
  · exact sp_pathInf_le ⟨le_rfl, le_rfl⟩
  · refine le_csInf ⟨f t, t, ⟨le_rfl, le_rfl⟩, rfl⟩ ?_
    rintro y ⟨u, hu, rfl⟩
    have hu' : u = t := le_antisymm hu.2 hu.1
    rw [hu']

private lemma sp_residual_nonneg {f : D 1 ℝ} (hf : NoNegJump f) (r t : I) :
    0 ≤ residual f r t := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · exact sub_nonneg.mpr hprec.2
    · subst r
      rw [sp_pathInf_self]
      exact sub_nonneg.mpr (hf t)
  · exact le_rfl

private lemma sp_residual_le_jump {f : D 1 ℝ} (hf : NoNegJump f) (r t : I) :
    residual f r t ≤ f r - Function.leftLim f r := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · have hle : pathInf f r t ≤ f r := sp_pathInf_le ⟨le_rfl, hprec.1.le⟩
      linarith
    · subst r
      rw [sp_pathInf_self]
  · exact sub_nonneg.mpr (hf r)

private lemma sp_residual_mem_Icc {f : D 1 ℝ} (hf : NoNegJump f) (r t : I) :
    residual f r t ∈ Icc 0 (f r - Function.leftLim f r) :=
  ⟨sp_residual_nonneg hf r t, sp_residual_le_jump hf r t⟩

private lemma sp_abs_sub_le_of_mem_Icc {x p q : ℝ} (hp : p ∈ Icc 0 x) (hq : q ∈ Icc 0 x) :
    |p - q| ≤ x := by
  rw [abs_le]
  exact ⟨by linarith [hp.1, hp.2, hq.1, hq.2], by linarith [hp.1, hp.2, hq.1, hq.2]⟩

private lemma sp_pathLabelTerm_nonneg {x h : ℝ} (hx : 0 ≤ x) (hh0 : 0 ≤ h) (hhx : h ≤ x) :
    0 ≤ h - h ^ 2 / x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hh0' : h = 0 := le_antisymm hhx hh0
    simp [hh0']
  · have hmul : 0 ≤ x * (h - h ^ 2 / x) := by
      have hrew : x * (h - h ^ 2 / x) = h * (x - h) := by
        rw [mul_sub, mul_div_cancel₀ (h ^ 2) hxpos.ne']
        ring
      rw [hrew]
      exact mul_nonneg hh0 (sub_nonneg.mpr hhx)
    exact (mul_nonneg_iff_of_pos_left hxpos).mp hmul

private lemma sp_cycleDist_le_two_var {x h : ℝ} (hx : 0 ≤ x) (hh0 : 0 ≤ h) (hhx : h ≤ x) :
    min h (x - h) ≤ 2 * (h - h ^ 2 / x) := by
  by_cases hx0 : x = 0
  · subst x
    have h0 : h = 0 := le_antisymm hhx hh0
    subst h
    simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hrew : 2 * (h - h ^ 2 / x) = (2 * (h * (x - h))) / x := by
      field_simp [hxpos.ne']
    rw [hrew, le_div_iff₀ hxpos]
    rcases le_total h (x / 2) with hle | hge
    · have hmin : min h (x - h) = h := min_eq_left (by linarith)
      rw [hmin]
      nlinarith [mul_nonneg hh0 (show 0 ≤ x - 2 * h by linarith)]
    · have hmin : min h (x - h) = x - h := min_eq_right (by linarith)
      rw [hmin]
      have hxh : 0 ≤ x - h := sub_nonneg.mpr hhx
      nlinarith [mul_nonneg hxh (show 0 ≤ 2 * h - x by linarith)]

private lemma continuousPartDist_nonneg (f : D 1 ℝ) (s t : I) :
    0 ≤ continuousPartDist f s t := by
  unfold continuousPartDist
  have hbdd : BddBelow (continuousPart f '' uIcc s t) := ⟨0, by
    rintro y ⟨q, _, rfl⟩
    exact measureReal_nonneg⟩
  have hs : sInf (continuousPart f '' uIcc s t) ≤ continuousPart f s :=
    csInf_le hbdd ⟨s, left_mem_uIcc, rfl⟩
  have ht : sInf (continuousPart f '' uIcc s t) ≤ continuousPart f t :=
    csInf_le hbdd ⟨t, right_mem_uIcc, rfl⟩
  linarith

private lemma pathLabelVar_triangle_le {f : D 1 ℝ} (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a)
    (s t u : I) :
    pathLabelVar a f s u ≤ pathLabelVar a f s t + pathLabelVar a f t u := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLabelVar hf ha
  have h := d.triangle s t u
  simpa [hd] using h

private lemma pathLabelVar_nonneg {f : D 1 ℝ} (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a)
    (s t : I) : 0 ≤ pathLabelVar a f s t := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLabelVar hf ha
  have h : pathLabelVar a f s s ≤ pathLabelVar a f s t + pathLabelVar a f t s := by
    simpa [hd] using d.triangle s t s
  have hself : pathLabelVar a f s s = 0 := by
    rw [← hd]
    exact d.self s
  have hcomm : pathLabelVar a f t s = pathLabelVar a f s t := by
    rw [← hd]
    exact d.comm t s
  rw [hself, hcomm] at h
  linarith

private lemma pathLoopDist_nonneg {f : D 1 ℝ} (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a)
    (s t : I) : 0 ≤ pathLoopDist a f s t := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist hf ha
  have h : pathLoopDist a f s s ≤ pathLoopDist a f s t + pathLoopDist a f t s := by
    simpa [hd] using d.triangle s t s
  have hself : pathLoopDist a f s s = 0 := by
    rw [← hd]
    exact d.self s
  have hcomm : pathLoopDist a f t s = pathLoopDist a f s t := by
    rw [← hd]
    exact d.comm t s
  rw [hself, hcomm] at h
  linarith

private lemma sp_pathLoopDist_le_three_pathLabelVar {f : D 1 ℝ} (hf : NoNegJump f) (s t : I) :
    pathLoopDist 1 f s t ≤ 3 * pathLabelVar (1 / 3) f s t := by
  let F : I → ℝ := fun r => |residual f r s - residual f r t| -
    |residual f r s - residual f r t| ^ 2 / (f r - Function.leftLim f r)
  have hFsum : Summable F := NoNegJump.summable_pathLabelVar hf s t
  have hFnonneg : ∀ r : I, 0 ≤ F r := by
    intro r
    have hx : 0 ≤ f r - Function.leftLim f r := sub_nonneg.mpr (hf r)
    have hh0 : 0 ≤ |residual f r s - residual f r t| := abs_nonneg _
    have hhx : |residual f r s - residual f r t| ≤ f r - Function.leftLim f r :=
      sp_abs_sub_le_of_mem_Icc (sp_residual_mem_Icc hf r s) (sp_residual_mem_Icc hf r t)
    exact sp_pathLabelTerm_nonneg hx hh0 hhx
  have hterm : ∀ r : I, cycleDist f r (residual f r s) (residual f r t) ≤ 2 * F r := by
    intro r
    have hx : 0 ≤ f r - Function.leftLim f r := sub_nonneg.mpr (hf r)
    have hh0 : 0 ≤ |residual f r s - residual f r t| := abs_nonneg _
    have hhx : |residual f r s - residual f r t| ≤ f r - Function.leftLim f r :=
      sp_abs_sub_le_of_mem_Icc (sp_residual_mem_Icc hf r s) (sp_residual_mem_Icc hf r t)
    simpa [cycleDist, F] using sp_cycleDist_le_two_var hx hh0 hhx
  have hcycle_nonneg : ∀ r : I, 0 ≤ cycleDist f r (residual f r s) (residual f r t) := by
    intro r
    have hhx : |residual f r s - residual f r t| ≤ f r - Function.leftLim f r :=
      sp_abs_sub_le_of_mem_Icc (sp_residual_mem_Icc hf r s) (sp_residual_mem_Icc hf r t)
    exact le_min (abs_nonneg _) (sub_nonneg.mpr hhx)
  have hcycle_sum : Summable fun r : I => cycleDist f r (residual f r s) (residual f r t) :=
    (hFsum.mul_left 2).of_nonneg_of_le hcycle_nonneg hterm
  have htsum := hcycle_sum.tsum_le_tsum hterm (hFsum.mul_left 2)
  have htsum' : (∑' r : I, cycleDist f r (residual f r s) (residual f r t)) ≤
      2 * (∑' r : I, F r) := by
    rw [← tsum_mul_left]
    exact htsum
  have hFtsum_nonneg : 0 ≤ ∑' r : I, F r := tsum_nonneg hFnonneg
  have hc := continuousPartDist_nonneg f s t
  unfold pathLoopDist pathLabelVar
  linarith

private lemma sp_pathLoopDist_third_le_one {f : D 1 ℝ} (_hf : NoNegJump f) (s t : I) :
    pathLoopDist (1 / 3) f s t ≤ pathLoopDist 1 f s t := by
  have hc := continuousPartDist_nonneg f s t
  unfold pathLoopDist
  nlinarith

private lemma sp_pathLoopDist_third_eq_zero {f : D 1 ℝ} (hf : NoNegJump f) (s t : I)
    (hzero : pathLabelVar (1 / 3) f s t = 0) :
    pathLoopDist (1 / 3) f s t = 0 := by
  have h1 : pathLoopDist 1 f s t ≤ 0 := by
    have h := sp_pathLoopDist_le_three_pathLabelVar hf s t
    rw [hzero, mul_zero] at h
    exact h
  have hle := sp_pathLoopDist_third_le_one hf s t
  have hnonneg := pathLoopDist_nonneg hf (by norm_num : (0 : ℝ) ≤ 1 / 3) s t
  linarith

private lemma sp_pathLoopDist_one_eq_zero_of_pathLabelVar_zero {f : D 1 ℝ} (hf : NoNegJump f)
    {s t : I} (hzero : pathLabelVar (1 / 3) f s t = 0) :
    pathLoopDist 1 f s t = 0 := by
  have h := sp_pathLoopDist_le_three_pathLabelVar hf s t
  rw [hzero, mul_zero] at h
  exact le_antisymm h (pathLoopDist_nonneg hf (by norm_num : (0 : ℝ) ≤ 1) s t)

private lemma sp_pathLoopDist_triangle_le {f : D 1 ℝ} (hf : NoNegJump f) (s t u : I) :
    pathLoopDist 1 f s u ≤ pathLoopDist 1 f s t + pathLoopDist 1 f t u := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist hf (by norm_num : (0 : ℝ) ≤ 1)
  simpa [hd] using d.triangle s t u

private lemma sp_pathLoopDist_comm {f : D 1 ℝ} (hf : NoNegJump f) (s t : I) :
    pathLoopDist 1 f s t = pathLoopDist 1 f t s := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist hf (by norm_num : (0 : ℝ) ≤ 1)
  simpa [hd] using d.comm s t

private lemma sp_pathLoopDist_le_of_labelVar_zero {f : D 1 ℝ} (hf : NoNegJump f) {u a b : I} {R : ℝ}
    (hzero : pathLabelVar (1 / 3) f a b = 0) (hub : pathLoopDist 1 f u b ≤ R) :
    pathLoopDist 1 f u a ≤ R := by
  have hba : pathLoopDist 1 f b a = 0 := by
    rw [sp_pathLoopDist_comm hf]
    exact sp_pathLoopDist_one_eq_zero_of_pathLabelVar_zero hf hzero
  have htri := sp_pathLoopDist_triangle_le hf u b a
  rw [hba, add_zero] at htri
  exact htri.trans hub

/-! ### Geometry of the spine loops -/

private lemma sp_measureReal_eq_of_subset_singleton {s t : Set ℝ} (hst : s ⊆ t) {a : ℝ}
    (h : t \ s ⊆ {a}) : volume.real t = volume.real s := by
  have hnull : volume (t \ s) = 0 := measure_mono_null h Real.volume_singleton
  have hvol : volume t = volume s := (measure_eq_measure_of_null_sdiff hst hnull).symm
  change (volume t).toReal = (volume s).toReal
  rw [hvol]

private lemma sp_spine_volume_trunk_shift {ι : Type*} (S : SpineLoops ι) (i : ι) {t : ℝ}
    (ht0 : 0 ≤ t) (htw : t ≤ S.w i) :
    volume.real (Icc (0 : ℝ) (S.c i + t) \ S.gaps) =
      volume.real (Icc (0 : ℝ) (S.c i) \ S.gaps) := by
  apply sp_measureReal_eq_of_subset_singleton (a := S.c i + S.w i)
  · intro x hx
    exact ⟨⟨hx.1.1, le_trans hx.1.2 (by linarith)⟩, hx.2⟩
  · intro x hx
    rcases hx with ⟨hbig, hnotsmall⟩
    have hx0 : 0 ≤ x := hbig.1.1
    have hxle : x ≤ S.c i + t := hbig.1.2
    have hxnotgap : x ∉ S.gaps := hbig.2
    have hgt : S.c i < x := by
      by_contra hle
      exact hnotsmall ⟨⟨hx0, le_of_not_gt hle⟩, hxnotgap⟩
    have hxle2 : x ≤ S.c i + S.w i := by linarith
    have hnotlt : ¬ x < S.c i + S.w i := by
      intro hlt
      exact hxnotgap (Set.mem_iUnion.mpr ⟨i, ⟨hgt, hlt⟩⟩)
    exact le_antisymm hxle2 (le_of_not_gt hnotlt)

private lemma sp_spine_volume_inter_gap_shift {ι : Type*} (S : SpineLoops ι) {i r : ι}
    (hri : r ≠ i) {t : ℝ} (ht0 : 0 ≤ t) (htw : t ≤ S.w i) :
    volume.real (Icc (0 : ℝ) (S.c i + t) ∩ Ioo (S.c r) (S.c r + S.w r)) =
      volume.real (Icc (0 : ℝ) (S.c i) ∩ Ioo (S.c r) (S.c r + S.w r)) := by
  apply sp_measureReal_eq_of_subset_singleton (a := S.c i + S.w i)
  · intro x hx
    exact ⟨⟨hx.1.1, le_trans hx.1.2 (by linarith)⟩, hx.2⟩
  · intro x hx
    rcases hx with ⟨hbig, hnotsmall⟩
    have hx0 : 0 ≤ x := hbig.1.1
    have hxle : x ≤ S.c i + t := hbig.1.2
    have hxr : x ∈ Ioo (S.c r) (S.c r + S.w r) := hbig.2
    have hgt : S.c i < x := by
      by_contra hle
      exact hnotsmall ⟨⟨hx0, le_of_not_gt hle⟩, hxr⟩
    have hxle2 : x ≤ S.c i + S.w i := by linarith
    have hnotlt : ¬ x < S.c i + S.w i := by
      intro hlt
      have hxi : x ∈ Ioo (S.c i) (S.c i + S.w i) := ⟨hgt, hlt⟩
      exact Set.disjoint_left.mp (S.disjoint hri) hxr hxi
    exact le_antisymm hxle2 (le_of_not_gt hnotlt)

private lemma sp_spine_self_gap_volume {ι : Type*} (S : SpineLoops ι) (i : ι) {t : ℝ}
    (ht0 : 0 ≤ t) (htw : t ≤ S.w i) :
    volume.real (Icc (0 : ℝ) (S.c i + t) ∩ Ioo (S.c i) (S.c i + S.w i)) = t := by
  have hci : 0 ≤ S.c i := S.c_nonneg i
  by_cases hlt : t < S.w i
  · have hset : Icc (0 : ℝ) (S.c i + t) ∩ Ioo (S.c i) (S.c i + S.w i) =
        Ioc (S.c i) (S.c i + t) := by
      ext x
      constructor
      · rintro ⟨⟨_, hxle⟩, hxci, _⟩
        exact ⟨hxci, hxle⟩
      · rintro ⟨hxci, hxle⟩
        exact ⟨⟨le_trans hci (le_of_lt hxci), hxle⟩, hxci, by linarith⟩
    rw [hset, Real.volume_real_Ioc_of_le (by linarith)]
    ring
  · have htw' : t = S.w i := le_antisymm htw (le_of_not_gt hlt)
    subst t
    have hset : Icc (0 : ℝ) (S.c i + S.w i) ∩ Ioo (S.c i) (S.c i + S.w i) =
        Ioo (S.c i) (S.c i + S.w i) := by
      ext x
      constructor
      · rintro ⟨_, h⟩
        exact h
      · intro h
        exact ⟨⟨le_trans hci (le_of_lt h.1), le_of_lt h.2⟩, h⟩
    rw [hset, Real.volume_real_Ioo_of_le (by linarith [S.w_pos i])]
    ring

private lemma sp_spine_labelVar_inl_shift_le {ι : Type*} (S : SpineLoops ι) (i : ι) {t : ℝ}
    (ht0 : 0 ≤ t) (htw : t ≤ S.w i) :
    S.labelVar (.inl (S.c i)) (.inl (S.c i + t)) ≤ t := by
  have htrunk : S.trunk (.inl (S.c i)) = S.trunk (.inl (S.c i + t)) :=
    (sp_spine_volume_trunk_shift S i ht0 htw).symm
  have hterm_zero : ∀ r : ι, r ≠ i →
      |S.position r (.inl (S.c i)) - S.position r (.inl (S.c i + t))| -
        (S.position r (.inl (S.c i)) - S.position r (.inl (S.c i + t))) ^ 2 /
          (S.w r + S.z r) = 0 := by
    intro r hr
    have hpos : S.position r (.inl (S.c i)) = S.position r (.inl (S.c i + t)) := by
      simp only [SpineLoops.position]
      rw [sp_spine_volume_inter_gap_shift S hr ht0 htw]
    rw [hpos, sub_self, abs_zero]
    simp
  have hpos_i : S.position i (.inl (S.c i)) - S.position i (.inl (S.c i + t)) = t := by
    have hvol0 : volume.real (Icc (0 : ℝ) (S.c i) ∩
        Ioo (S.c i) (S.c i + S.w i)) = 0 := by
      have hset : Icc (0 : ℝ) (S.c i) ∩ Ioo (S.c i) (S.c i + S.w i) = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_empty_iff_false]
        constructor
        · rintro ⟨⟨_, hxle⟩, hxgt, _⟩
          linarith
        · intro h
          exact h.elim
      rw [hset]
      simp
    simp only [SpineLoops.position]
    rw [sp_spine_self_gap_volume S i ht0 htw, hvol0]
    ring
  have hterm_i : |S.position i (.inl (S.c i)) - S.position i (.inl (S.c i + t))| -
      (S.position i (.inl (S.c i)) - S.position i (.inl (S.c i + t))) ^ 2 /
        (S.w i + S.z i) ≤ t := by
    rw [hpos_i, abs_of_nonneg ht0]
    have hden : 0 < S.w i + S.z i := add_pos (S.w_pos i) (S.z_pos i)
    have hdiv : 0 ≤ t ^ 2 / (S.w i + S.z i) := div_nonneg (sq_nonneg t) hden.le
    linarith
  unfold SpineLoops.labelVar
  rw [htrunk, sub_self, abs_zero, mul_zero, zero_add]
  rw [tsum_eq_single i (fun r hr => hterm_zero r hr)]
  exact hterm_i

private lemma sp_spine_labelVar_inr_z_inl_w_eq_zero {ι : Type*} (S : SpineLoops ι) (i : ι) :
    S.labelVar (.inr (i, S.z i)) (.inl (S.c i + S.w i)) = 0 := by
  have htrunk : S.trunk (.inr (i, S.z i)) = S.trunk (.inl (S.c i + S.w i)) :=
    (sp_spine_volume_trunk_shift S i (t := S.w i) (S.w_pos i).le le_rfl).symm
  have hdenpos : 0 < S.w i + S.z i := add_pos (S.w_pos i) (S.z_pos i)
  have hterm_zero : ∀ r : ι,
      |S.position r (.inr (i, S.z i)) - S.position r (.inl (S.c i + S.w i))| -
        (S.position r (.inr (i, S.z i)) - S.position r (.inl (S.c i + S.w i))) ^ 2 /
          (S.w r + S.z r) = 0 := by
    intro r
    by_cases hri : r = i
    · subst r
      have hpi : S.position i (.inr (i, S.z i)) = S.w i + S.z i := by
        simp [SpineLoops.position]
      have hqi : S.position i (.inl (S.c i + S.w i)) = 0 := by
        simp only [SpineLoops.position]
        rw [sp_spine_self_gap_volume S i (t := S.w i) (S.w_pos i).le le_rfl]
        ring
      rw [hpi, hqi, sub_zero, abs_of_pos hdenpos]
      field_simp [hdenpos.ne']
      ring
    · have hpos : S.position r (.inr (i, S.z i)) =
          S.position r (.inl (S.c i + S.w i)) := by
        simp only [SpineLoops.position, hri, ite_false]
        rw [sp_spine_volume_inter_gap_shift S hri (t := S.w i) (S.w_pos i).le le_rfl]
      rw [hpos, sub_self, abs_zero]
      simp
  unfold SpineLoops.labelVar
  rw [htrunk, sub_self, abs_zero, mul_zero, zero_add]
  rw [tsum_congr hterm_zero, tsum_zero]



private lemma sp_spine_left_endpoint_not_mem_gap {ι : Type*} (S : SpineLoops ι) (i : ι) :
    S.c i ∉ S.gaps := by
  intro hg
  unfold SpineLoops.gaps at hg
  rw [Set.mem_iUnion] at hg
  obtain ⟨r, hr⟩ := hg
  by_cases hri : r = i
  · subst r
    exact (lt_irrefl _) hr.1
  · have hleft : S.c i < min (S.c i + S.w i) (S.c r + S.w r) :=
      lt_min (by linarith [S.w_pos i]) hr.2
    obtain ⟨y, hy1, hy2⟩ := exists_between hleft
    have hyi : y ∈ Ioo (S.c i) (S.c i + S.w i) :=
      ⟨hy1, hy2.trans_le (min_le_left _ _)⟩
    have hyr : y ∈ Ioo (S.c r) (S.c r + S.w r) :=
      ⟨lt_trans hr.1 hy1, hy2.trans_le (min_le_right _ _)⟩
    exact Set.disjoint_left.mp (S.disjoint hri) hyr hyi

private lemma sp_spine_right_endpoint_not_mem_gap {ι : Type*} (S : SpineLoops ι) (i : ι) :
    S.c i + S.w i ∉ S.gaps := by
  intro hg
  unfold SpineLoops.gaps at hg
  rw [Set.mem_iUnion] at hg
  obtain ⟨r, hr⟩ := hg
  by_cases hri : r = i
  · subst r
    exact (lt_irrefl _) hr.2
  · have hleft : max (S.c i) (S.c r) < S.c i + S.w i :=
      max_lt (by linarith [S.w_pos i]) hr.1
    obtain ⟨y, hy1, hy2⟩ := exists_between hleft
    have hyi : y ∈ Ioo (S.c i) (S.c i + S.w i) :=
      ⟨lt_of_le_of_lt (le_max_left _ _) hy1, hy2⟩
    have hyr : y ∈ Ioo (S.c r) (S.c r + S.w r) :=
      ⟨lt_of_le_of_lt (le_max_right _ _) hy1, lt_trans hy2 hr.2⟩
    exact Set.disjoint_left.mp (S.disjoint hri) hyr hyi

private lemma sp_spine_labelVar_inl_shift_w_le_z {ι : Type*} (S : SpineLoops ι) (i : ι) :
    S.labelVar (.inl (S.c i)) (.inl (S.c i + S.w i)) ≤ S.z i := by
  have htrunk : S.trunk (.inl (S.c i)) = S.trunk (.inl (S.c i + S.w i)) :=
    (sp_spine_volume_trunk_shift S i (t := S.w i) (S.w_pos i).le le_rfl).symm
  have hterm_zero : ∀ r : ι, r ≠ i →
      |S.position r (.inl (S.c i)) - S.position r (.inl (S.c i + S.w i))| -
        (S.position r (.inl (S.c i)) - S.position r (.inl (S.c i + S.w i))) ^ 2 /
          (S.w r + S.z r) = 0 := by
    intro r hr
    have hpos : S.position r (.inl (S.c i)) =
        S.position r (.inl (S.c i + S.w i)) := by
      simp only [SpineLoops.position]
      rw [sp_spine_volume_inter_gap_shift S hr (t := S.w i) (S.w_pos i).le le_rfl]
    rw [hpos, sub_self, abs_zero]
    simp
  have hpos_i : S.position i (.inl (S.c i)) -
      S.position i (.inl (S.c i + S.w i)) = S.w i := by
    have hvol0 : volume.real (Icc (0 : ℝ) (S.c i) ∩
        Ioo (S.c i) (S.c i + S.w i)) = 0 := by
      have hset : Icc (0 : ℝ) (S.c i) ∩ Ioo (S.c i) (S.c i + S.w i) = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_empty_iff_false]
        constructor
        · rintro ⟨⟨_, hxle⟩, hxgt, _⟩
          linarith
        · intro h
          exact h.elim
      rw [hset]
      simp
    simp only [SpineLoops.position]
    rw [sp_spine_self_gap_volume S i (t := S.w i) (S.w_pos i).le le_rfl, hvol0]
    ring
  have hterm_i : |S.position i (.inl (S.c i)) -
      S.position i (.inl (S.c i + S.w i))| -
      (S.position i (.inl (S.c i)) - S.position i (.inl (S.c i + S.w i))) ^ 2 /
        (S.w i + S.z i) ≤ S.z i := by
    rw [hpos_i, abs_of_nonneg (S.w_pos i).le]
    have hdenpos : 0 < S.w i + S.z i := add_pos (S.w_pos i) (S.z_pos i)
    have hrew : S.w i - S.w i ^ 2 / (S.w i + S.z i) =
        S.w i * S.z i / (S.w i + S.z i) := by
      field_simp [hdenpos.ne']
      ring
    rw [hrew, div_le_iff₀ hdenpos]
    nlinarith [sq_nonneg (S.z i)]
  unfold SpineLoops.labelVar
  rw [htrunk, sub_self, abs_zero, mul_zero, zero_add]
  rw [tsum_eq_single i (fun r hr => hterm_zero r hr)]
  exact hterm_i

private lemma sp_spine_position_inl_mem {ι : Type*} (S : SpineLoops ι) (r : ι) (h : ℝ) :
    0 ≤ S.position r (.inl h) ∧ S.position r (.inl h) ≤ S.w r := by
  have hnonneg : 0 ≤ volume.real (Icc (0 : ℝ) h ∩ Ioo (S.c r) (S.c r + S.w r)) :=
    measureReal_nonneg
  have hle : volume.real (Icc (0 : ℝ) h ∩ Ioo (S.c r) (S.c r + S.w r)) ≤ S.w r := by
    have hle' : volume.real (Ioo (S.c r) (S.c r + S.w r)) = S.w r := by
      rw [Real.volume_real_Ioo_of_le (by linarith [S.w_pos r])]
      ring
    have hfin : volume (Ioo (S.c r) (S.c r + S.w r)) ≠ ⊤ :=
      ne_top_of_le_ne_top (SpineLoops.volume_Icc_ne_top (S.c r) (S.c r + S.w r))
        (measure_mono Set.Ioo_subset_Icc_self)
    have hmono := measureReal_mono (Set.inter_subset_right :
      Icc (0 : ℝ) h ∩ Ioo (S.c r) (S.c r + S.w r) ⊆ Ioo (S.c r) (S.c r + S.w r)) hfin
    rwa [hle'] at hmono
  simp only [SpineLoops.position]
  constructor <;> linarith

private noncomputable def sp_spine_baseTerm {ι : Type*} (S : SpineLoops ι) (a b : ℝ) (r : ι) : ℝ :=
  |S.position r (.inl a) - S.position r (.inl b)| -
    (S.position r (.inl a) - S.position r (.inl b)) ^ 2 / (S.w r + S.z r)

private lemma sp_spine_summable_baseTerm {ι : Type*} (S : SpineLoops ι)
    {H : ℝ} (hH : 0 < H) (hS : ∀ i, S.c i + S.w i ≤ H) (a b : ℝ) :
    Summable (sp_spine_baseTerm S a b) := by
  refine Summable.of_nonneg_of_le (f := S.w) ?_ ?_ (S.summable_w hH hS)
  · intro r
    have ha := sp_spine_position_inl_mem S r a
    have hb := sp_spine_position_inl_mem S r b
    have hd : |S.position r (.inl a) - S.position r (.inl b)| ≤ S.w r := by
      rw [abs_le]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have hden : 0 < S.w r + S.z r := add_pos (S.w_pos r) (S.z_pos r)
    have hsq : (S.position r (.inl a) - S.position r (.inl b)) ^ 2 / (S.w r + S.z r) ≤
        |S.position r (.inl a) - S.position r (.inl b)| := by
      have hrew : (S.position r (.inl a) - S.position r (.inl b)) ^ 2 =
          |S.position r (.inl a) - S.position r (.inl b)| ^ 2 := by
        rw [sq_abs]
      rw [hrew, div_le_iff₀ hden]
      nlinarith [abs_nonneg (S.position r (.inl a) - S.position r (.inl b)), S.z_pos r]
    dsimp [sp_spine_baseTerm]
    linarith
  · intro r
    have ha := sp_spine_position_inl_mem S r a
    have hb := sp_spine_position_inl_mem S r b
    have hd : |S.position r (.inl a) - S.position r (.inl b)| ≤ S.w r := by
      rw [abs_le]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have hden : 0 < S.w r + S.z r := add_pos (S.w_pos r) (S.z_pos r)
    have hsq : 0 ≤ (S.position r (.inl a) - S.position r (.inl b)) ^ 2 / (S.w r + S.z r) :=
      div_nonneg (sq_nonneg _) hden.le
    dsimp [sp_spine_baseTerm]
    linarith

private lemma sp_tsum_eq_add_ite_of_summable {ι : Type*} [DecidableEq ι] {f g : ι → ℝ}
    (hg : Summable g) {i : ι} {A : ℝ}
    (h : ∀ r, f r = g r + (if r = i then A else 0)) :
    ∑' r, f r = (∑' r, g r) + A := by
  have hsi : Summable (fun r => if r = i then A else 0) :=
    (hasSum_ite_eq i A).summable
  have hfg : f = fun r => g r + (if r = i then A else 0) := funext h
  rw [hfg, hg.tsum_add hsi, tsum_ite_eq i (fun _ => A)]

private lemma sp_spine_labelVar_inl0_inr_le {ι : Type*} [Countable ι] (S : SpineLoops ι)
    {H : ℝ} (hH : 0 < H) (hSH : ∀ i, S.c i + S.w i ≤ H) (i : ι) {y : ℝ}
    (hy0 : 0 ≤ y) :
    S.labelVar (.inl 0) (.inr (i, y)) ≤ S.labelVar (.inl 0) (.inl (S.c i)) + y := by
  classical
  let term : ι → ℝ := fun r =>
    |S.position r (.inl 0) - S.position r (.inr (i, y))| -
      (S.position r (.inl 0) - S.position r (.inr (i, y))) ^ 2 / (S.w r + S.z r)
  let A : ℝ := y - y ^ 2 / (S.w i + S.z i)
  have hsumm : Summable (sp_spine_baseTerm S 0 (S.c i)) :=
    sp_spine_summable_baseTerm S hH hSH 0 (S.c i)
  have hterm : ∀ r, term r = sp_spine_baseTerm S 0 (S.c i) r + (if r = i then A else 0) := by
    intro r
    by_cases hri : r = i
    · subst i
      have hpos0 : S.position r (.inl 0) = S.w r := S.position_inl_zero r
      have hposb : S.position r (.inl (S.c r)) = S.w r := by
        have hvol := sp_spine_self_gap_volume S r (t := 0) le_rfl (S.w_pos r).le
        simp only [add_zero] at hvol
        simp only [SpineLoops.position]
        rw [hvol]
        ring
      have hpos2 : S.position r (.inr (r, y)) = S.w r + y := by
        simp [SpineLoops.position]
      have hterm_i : term r = A := by
        dsimp [term, A]
        rw [hpos0, hpos2]
        have hsub : S.w r - (S.w r + y) = -y := by ring
        rw [hsub, abs_neg, abs_of_nonneg hy0]
        ring
      have hbase_i : sp_spine_baseTerm S 0 (S.c r) r = 0 := by
        dsimp [sp_spine_baseTerm]
        rw [hpos0, hposb]
        simp
      rw [hterm_i, hbase_i]
      simp
    · have hpos : S.position r (.inr (i, y)) = S.position r (.inl (S.c i)) := by
        simp [SpineLoops.position, hri]
      dsimp [term, sp_spine_baseTerm]
      rw [hpos]
      simp [hri]
  have htsum := sp_tsum_eq_add_ite_of_summable hsumm hterm
  have htsum' : (∑' r, (|S.position r (.inl 0) - S.position r (.inr (i, y))| -
      (S.position r (.inl 0) - S.position r (.inr (i, y))) ^ 2 / (S.w r + S.z r))) =
      (∑' r, sp_spine_baseTerm S 0 (S.c i) r) + A := by
    simpa [term] using htsum
  have htsum_base : (∑' r, (|S.position r (.inl 0) - S.position r (.inl (S.c i))| -
      (S.position r (.inl 0) - S.position r (.inl (S.c i))) ^ 2 / (S.w r + S.z r))) =
      ∑' r, sp_spine_baseTerm S 0 (S.c i) r :=
    tsum_congr fun r => rfl
  have hA : A ≤ y := by
    dsimp [A]
    have hden : 0 < S.w i + S.z i := add_pos (S.w_pos i) (S.z_pos i)
    have hnn : 0 ≤ y ^ 2 / (S.w i + S.z i) := div_nonneg (sq_nonneg _) hden.le
    linarith
  have hlabel : S.labelVar (.inl 0) (.inr (i, y)) = S.labelVar (.inl 0) (.inl (S.c i)) + A := by
    unfold SpineLoops.labelVar
    have htr : S.trunk (.inr (i, y)) = S.trunk (.inl (S.c i)) := rfl
    rw [htr, htsum', htsum_base]
    ring
  calc S.labelVar (.inl 0) (.inr (i, y)) = S.labelVar (.inl 0) (.inl (S.c i)) + A := hlabel
    _ ≤ S.labelVar (.inl 0) (.inl (S.c i)) + y := by linarith

private noncomputable def sp_radius (n : ℕ) : ℝ := ((1 / 2 : ℝ) ^ n)

private lemma sp_radius_pos (n : ℕ) : 0 < sp_radius n := by
  dsimp [sp_radius]
  positivity

private lemma tendsto_sp_radius_zero : Tendsto sp_radius atTop (𝓝 (0 : ℝ)) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma tendsto_sp_radius_nhdsGT :
    Tendsto sp_radius atTop (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_sp_radius_zero, Eventually.of_forall sp_radius_pos⟩

private def DyadicGood (f : D 1 ℝ) (z : C(I, ℝ)) (u : I) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ a b : I, SeparatingPair f a u b ∧ z a ≤ z u - sp_radius n ∧
    z b ≤ z u - sp_radius n ∧
    pathLoopDist 1 f u a ≤ (sp_radius n) ^ (2 * (1 - δ)) ∧
    pathLoopDist 1 f u b ≤ (sp_radius n) ^ (2 * (1 - δ))

private lemma exists_inv_nat_succ_lt {a : ℝ} (ha : 0 < a) :
    ∃ k : ℕ, ((k : ℝ) + 1)⁻¹ < a := by
  obtain ⟨j, hj⟩ := exists_nat_gt a⁻¹
  exact ⟨j, inv_lt_of_inv_lt₀ ha (by linarith)⟩

private lemma sp_integral_sq_sub {f : D 1 ℝ} (hf : NoNegJump f)
    {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ)
    (hmean : ∀ t, ∫ z, z t ∂μ = 0)
    (hcov : ∀ s t, ∫ z, z s * z t ∂μ = labelCovariance (1 / 3) f s t)
    (s t : I) : ∫ z, (z s - z t) ^ 2 ∂μ = pathLabelVar (1 / 3) f s t := by
  have hs : HasGaussianLaw (fun z : C(I, ℝ) => z s) μ := hGP.hasGaussianLaw_eval s
  have ht : HasGaussianLaw (fun z : C(I, ℝ) => z t) μ := hGP.hasGaussianLaw_eval t
  have hsub : HasGaussianLaw (fun z : C(I, ℝ) => z s - z t) μ :=
    (hGP.hasGaussianLaw_prodMk (s := s) (t := t)).fun_sub
  have hint : ∫ z, (z s - z t) ∂μ = 0 := by
    rw [integral_sub hs.integrable ht.integrable, hmean s, hmean t, sub_self]
  have hcov_st : covariance (fun z : C(I, ℝ) => z s) (fun z => z t) μ =
      labelCovariance (1 / 3) f s t := by
    rw [covariance_eq_sub hs.memLp_two ht.memLp_two]
    simp only [Pi.mul_apply]
    rw [hcov s t, hmean s, hmean t]
    ring
  have hvar_s : variance (fun z : C(I, ℝ) => z s) μ = labelCovariance (1 / 3) f s s := by
    rw [← covariance_self hs.aemeasurable]
    rw [covariance_eq_sub hs.memLp_two hs.memLp_two]
    simp only [Pi.mul_apply]
    rw [hcov s s, hmean s]
    ring
  have hvar_t : variance (fun z : C(I, ℝ) => z t) μ = labelCovariance (1 / 3) f t t := by
    rw [← covariance_self ht.aemeasurable]
    rw [covariance_eq_sub ht.memLp_two ht.memLp_two]
    simp only [Pi.mul_apply]
    rw [hcov t t, hmean t]
    ring
  have hvar_sub : variance (fun z : C(I, ℝ) => z s - z t) μ = pathLabelVar (1 / 3) f s t := by
    rw [variance_fun_sub hs.memLp_two ht.memLp_two, hvar_s, hvar_t, hcov_st,
      ← NoNegJump.labelCovariance_increment hf (1 / 3) s t]
    ring
  calc
    ∫ z, (z s - z t) ^ 2 ∂μ = ∫ z, ((z s - z t) - ∫ z, (z s - z t) ∂μ) ^ 2 ∂μ := by
      rw [hint]
      simp
    _ = variance (fun z : C(I, ℝ) => z s - z t) μ := by
      rw [variance_eq_integral hsub.aemeasurable]
    _ = pathLabelVar (1 / 3) f s t := hvar_sub

private lemma sp_label_eq_of_pathLabelVar_zero {f : D 1 ℝ} (hf : NoNegJump f)
    {z : C(I, ℝ)} (hHolder : ∀ b : ℝ, 0 < b → b < 1 / 2 → ∃ K : ℝ,
      ∀ s t : I, |z s - z t| ≤ K * pathLoopDist (1 / 3) f s t ^ b)
    {a b : I} (hzero : pathLabelVar (1 / 3) f a b = 0) : z a = z b := by
  have hL0 : pathLoopDist (1 / 3) f a b = 0 := sp_pathLoopDist_third_eq_zero hf a b hzero
  obtain ⟨K, hK⟩ := hHolder (1 / 4) (by norm_num) (by norm_num)
  have hle := hK a b
  rw [hL0, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), mul_zero] at hle
  have habs : |z a - z b| = 0 := le_antisymm hle (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)


private lemma sp_six_mul_rpow_le {δ : ℝ} (_hδ0 : 0 < δ) {n : ℕ}
    (hn : 6 * (sp_radius n) ^ δ ≤ 1) :
    6 * (sp_radius n) ^ (2 * (1 - δ / 2)) ≤ (sp_radius n) ^ (2 * (1 - δ)) := by
  have hpos : 0 < sp_radius n := sp_radius_pos n
  have hsplit : (sp_radius n) ^ (2 * (1 - δ / 2)) =
      (sp_radius n) ^ δ * (sp_radius n) ^ (2 * (1 - δ)) := by
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  rw [hsplit]
  have hT : 0 ≤ (sp_radius n) ^ (2 * (1 - δ)) := Real.rpow_nonneg hpos.le _
  calc
    6 * ((sp_radius n) ^ δ * (sp_radius n) ^ (2 * (1 - δ)))
        = (6 * (sp_radius n) ^ δ) * (sp_radius n) ^ (2 * (1 - δ)) := by ring
    _ ≤ 1 * (sp_radius n) ^ (2 * (1 - δ)) := mul_le_mul_of_nonneg_right hn hT
    _ = (sp_radius n) ^ (2 * (1 - δ)) := one_mul _

private lemma sp_dyadicGood_of_spineEvent
    {ι : Type*} [Countable ι] {f : D 1 ℝ} {z : C(I, ℝ)} {u : I}
    (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hSH : ∀ i, S.c i + S.w i ≤ H)
    (time : ℝ ⊕ ι × ℝ → I) (htime0 : time (.inl 0) = u)
    (hvalid : ∀ p q, S.Valid H p → S.Valid H q →
      pathLabelVar (1 / 3) f (time p) (time q) = S.labelVar p q)
    (houtside : ∀ h, 0 ≤ h → h ≤ H → h ∉ S.gaps →
      ∃ a, SeparatingPair f a u (time (.inl h)) ∧
        pathLabelVar (1 / 3) f a (time (.inl h)) = 0)
    (hloop : ∀ i y y', 0 ≤ y → y < S.z i → 0 < y' → y' < S.w i →
      SeparatingPair f (time (.inr (i, y))) u (time (.inl (S.c i + y'))))
    (hfno : NoNegJump f)
    (hHolder : ∀ b : ℝ, 0 < b → b < 1 / 2 → ∃ K : ℝ,
      ∀ s t : I, |z s - z t| ≤ K * pathLoopDist (1 / 3) f s t ^ b)
    {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1) {n : ℕ}
    (hn : 6 * (sp_radius n) ^ δ ≤ 1)
    (hevent : (∃ h, 0 ≤ h ∧ h ≤ H ∧ h ∉ S.gaps ∧
        S.labelVar (.inl 0) (.inl h) ≤ (sp_radius n) ^ (2 * (1 - δ / 2)) ∧
        z (time (.inl h)) ≤ z u - sp_radius n) ∨
      ∃ i, ∃ y ∈ Icc 0 (S.z i), ∃ y' ∈ Icc 0 (S.w i),
        S.labelVar (.inl 0) (.inl (S.c i)) ≤ (sp_radius n) ^ (2 * (1 - δ / 2)) ∧
        y ≤ (sp_radius n) ^ (2 * (1 - δ / 2)) ∧
        y' ≤ (sp_radius n) ^ (2 * (1 - δ / 2)) ∧
        z (time (.inr (i, y))) ≤ z u - sp_radius n ∧
        z (time (.inl (S.c i + y'))) ≤ z u - sp_radius n) :
    DyadicGood f z u δ n := by
  let r : ℝ := sp_radius n
  let r0 : ℝ := r ^ (2 * (1 - δ / 2))
  have hrpos : 0 < r := sp_radius_pos n
  have hr0_nonneg : 0 ≤ r0 := Real.rpow_nonneg hrpos.le _
  have hboundC : 6 * r0 ≤ r ^ (2 * (1 - δ)) := sp_six_mul_rpow_le hδ0 hn
  have hdist_bound : ∀ b : I, pathLabelVar (1 / 3) f u b ≤ 2 * r0 →
      pathLoopDist 1 f u b ≤ r ^ (2 * (1 - δ)) := by
    intro b hb
    have h3 := sp_pathLoopDist_le_three_pathLabelVar hfno u b
    linarith
  rcases hevent with ⟨h, hh0, hhH, hhgap, hlab, hzl⟩ | ⟨i, y, hy, y', hy', hlab, hyle, hy'le, hzy, hzy'⟩
  · obtain ⟨a, hsep, hzero⟩ := houtside h hh0 hhH hhgap
    have hz_eq : z a = z (time (.inl h)) :=
      sp_label_eq_of_pathLabelVar_zero hfno hHolder hzero
    have hvalid0 : S.Valid H (.inl 0) := ⟨le_rfl, hH.le⟩
    have hvalidh : S.Valid H (.inl h) := ⟨hh0, hhH⟩
    have hv := hvalid (.inl 0) (.inl h) hvalid0 hvalidh
    rw [htime0] at hv
    have hvar_le : pathLabelVar (1 / 3) f u (time (.inl h)) ≤ r0 := by
      rw [hv]
      exact hlab
    have hdist : pathLoopDist 1 f u (time (.inl h)) ≤ r ^ (2 * (1 - δ)) :=
      hdist_bound _ (by linarith [hvar_le, hr0_nonneg])
    refine ⟨a, time (.inl h), hsep, ?_, hzl, ?_, hdist⟩
    · rw [hz_eq]
      exact hzl
    · exact sp_pathLoopDist_le_of_labelVar_zero hfno hzero hdist
  · have hvalid0 : S.Valid H (.inl 0) := ⟨le_rfl, hH.le⟩
    have hvalid_pci : S.Valid H (.inl (S.c i)) := by
      constructor
      · exact S.c_nonneg i
      · linarith [S.w_pos i, hSH i]
    have hv0ci := hvalid (.inl 0) (.inl (S.c i)) hvalid0 hvalid_pci
    rw [htime0] at hv0ci
    have hvar_to_ci : pathLabelVar (1 / 3) f u (time (.inl (S.c i))) ≤ r0 := by
      rw [hv0ci]
      exact hlab
    have hvalid_pcy : S.Valid H (.inl (S.c i + y')) := by
      constructor
      · linarith [S.c_nonneg i, hy'.1]
      · linarith [hy'.2, hSH i]
    have hv_pci_pcy := hvalid (.inl (S.c i)) (.inl (S.c i + y')) hvalid_pci hvalid_pcy
    have hvar_pci_pcy : pathLabelVar (1 / 3) f (time (.inl (S.c i)))
        (time (.inl (S.c i + y'))) ≤ r0 := by
      rw [hv_pci_pcy]
      exact (sp_spine_labelVar_inl_shift_le S i hy'.1 hy'.2).trans hy'le
    have hvar_to_pcy : pathLabelVar (1 / 3) f u (time (.inl (S.c i + y'))) ≤ 2 * r0 := by
      have htri := pathLabelVar_triangle_le hfno (by norm_num : (0 : ℝ) ≤ 1 / 3)
        u (time (.inl (S.c i))) (time (.inl (S.c i + y')))
      linarith
    have hvalid_pcw : S.Valid H (.inl (S.c i + S.w i)) := by
      constructor
      · linarith [S.c_nonneg i, (S.w_pos i).le]
      · exact hSH i
    have hv_pci_pcw := hvalid (.inl (S.c i)) (.inl (S.c i + S.w i)) hvalid_pci hvalid_pcw
    have hvar_pci_pcw_w : pathLabelVar (1 / 3) f (time (.inl (S.c i)))
        (time (.inl (S.c i + S.w i))) ≤ S.w i := by
      rw [hv_pci_pcw]
      exact sp_spine_labelVar_inl_shift_le S i (S.w_pos i).le le_rfl
    have hvar_pci_pcw_z : pathLabelVar (1 / 3) f (time (.inl (S.c i)))
        (time (.inl (S.c i + S.w i))) ≤ S.z i := by
      rw [hv_pci_pcw]
      exact sp_spine_labelVar_inl_shift_w_le_z S i
    by_cases hy'zero : y' = 0
    · have hzy_ci : z (time (.inl (S.c i))) ≤ z u - sp_radius n := by
        simpa [hy'zero] using hzy'
      have hciH : S.c i ≤ H := by linarith [S.w_pos i, hSH i]
      obtain ⟨a, hsep, hzero⟩ := houtside (S.c i) (S.c_nonneg i) hciH
        (sp_spine_left_endpoint_not_mem_gap S i)
      have hz_eq : z a = z (time (.inl (S.c i))) :=
        sp_label_eq_of_pathLabelVar_zero hfno hHolder hzero
      have hdist : pathLoopDist 1 f u (time (.inl (S.c i))) ≤ r ^ (2 * (1 - δ)) :=
        hdist_bound _ (by linarith [hvar_to_ci, hr0_nonneg])
      refine ⟨a, time (.inl (S.c i)), hsep, ?_, hzy_ci, ?_, hdist⟩
      · rw [hz_eq]
        exact hzy_ci
      · exact sp_pathLoopDist_le_of_labelVar_zero hfno hzero hdist
    · have hy'pos : 0 < y' := lt_of_le_of_ne hy'.1 (Ne.symm hy'zero)
      by_cases hy'w : y' = S.w i
      · have hzy_w : z (time (.inl (S.c i + S.w i))) ≤ z u - sp_radius n := by
          simpa [hy'w] using hzy'
        have hwi_le : S.w i ≤ r0 := by simpa [hy'w] using hy'le
        have hvar_to_pcw : pathLabelVar (1 / 3) f u (time (.inl (S.c i + S.w i))) ≤
            2 * r0 := by
          have htri := pathLabelVar_triangle_le hfno (by norm_num : (0 : ℝ) ≤ 1 / 3)
            u (time (.inl (S.c i))) (time (.inl (S.c i + S.w i)))
          linarith
        obtain ⟨a, hsep, hzero⟩ := houtside (S.c i + S.w i)
          (by linarith [S.c_nonneg i, (S.w_pos i).le]) (hSH i)
          (sp_spine_right_endpoint_not_mem_gap S i)
        have hz_eq : z a = z (time (.inl (S.c i + S.w i))) :=
          sp_label_eq_of_pathLabelVar_zero hfno hHolder hzero
        refine ⟨a, time (.inl (S.c i + S.w i)), hsep, ?_, hzy_w, ?_,
          hdist_bound _ hvar_to_pcw⟩
        · rw [hz_eq]
          exact hzy_w
        · exact sp_pathLoopDist_le_of_labelVar_zero hfno hzero (hdist_bound _ hvar_to_pcw)
      · have hy'ltw : y' < S.w i := lt_of_le_of_ne hy'.2 hy'w
        by_cases hyzi : y = S.z i
        · have hvalid_inr : S.Valid H (.inr (i, S.z i)) := ⟨(S.z_pos i).le, le_rfl⟩
          have hv_inr_w := hvalid (.inr (i, S.z i)) (.inl (S.c i + S.w i))
            hvalid_inr hvalid_pcw
          have hzero_inr_w : pathLabelVar (1 / 3) f (time (.inr (i, S.z i)))
              (time (.inl (S.c i + S.w i))) = 0 := by
            rw [hv_inr_w]
            exact sp_spine_labelVar_inr_z_inl_w_eq_zero S i
          have hz_inr_eq : z (time (.inr (i, S.z i))) =
              z (time (.inl (S.c i + S.w i))) :=
            sp_label_eq_of_pathLabelVar_zero hfno hHolder hzero_inr_w
          have hzy_inr : z (time (.inr (i, S.z i))) ≤ z u - sp_radius n := by
            simpa [hyzi] using hzy
          have hzy_w : z (time (.inl (S.c i + S.w i))) ≤ z u - sp_radius n := by
            rw [← hz_inr_eq]
            exact hzy_inr
          have hzi_le : S.z i ≤ r0 := by simpa [hyzi] using hyle
          have hvar_to_pcw : pathLabelVar (1 / 3) f u (time (.inl (S.c i + S.w i))) ≤
              2 * r0 := by
            have htri := pathLabelVar_triangle_le hfno (by norm_num : (0 : ℝ) ≤ 1 / 3)
              u (time (.inl (S.c i))) (time (.inl (S.c i + S.w i)))
            linarith
          obtain ⟨a, hsep, hzero⟩ := houtside (S.c i + S.w i)
            (by linarith [S.c_nonneg i, (S.w_pos i).le]) (hSH i)
            (sp_spine_right_endpoint_not_mem_gap S i)
          have hz_eq : z a = z (time (.inl (S.c i + S.w i))) :=
            sp_label_eq_of_pathLabelVar_zero hfno hHolder hzero
          refine ⟨a, time (.inl (S.c i + S.w i)), hsep, ?_, hzy_w, ?_,
            hdist_bound _ hvar_to_pcw⟩
          · rw [hz_eq]
            exact hzy_w
          · exact sp_pathLoopDist_le_of_labelVar_zero hfno hzero (hdist_bound _ hvar_to_pcw)
        · have hyltz : y < S.z i := lt_of_le_of_ne hy.2 hyzi
          have hsep := hloop i y y' hy.1 hyltz hy'pos hy'ltw
          have hvalid_inr : S.Valid H (.inr (i, y)) := ⟨hy.1, hy.2⟩
          have hv0inr := hvalid (.inl 0) (.inr (i, y)) hvalid0 hvalid_inr
          rw [htime0] at hv0inr
          have hlab_inr : S.labelVar (.inl 0) (.inr (i, y)) ≤ 2 * r0 := by
            have hle := sp_spine_labelVar_inl0_inr_le S hH hSH i hy.1
            linarith [hle, hlab, hyle]
          have hvar_to_inr : pathLabelVar (1 / 3) f u (time (.inr (i, y))) ≤ 2 * r0 := by
            rw [hv0inr]
            exact hlab_inr
          refine ⟨time (.inr (i, y)), time (.inl (S.c i + y')), hsep, hzy, hzy',
            hdist_bound _ hvar_to_inr, hdist_bound _ hvar_to_pcy⟩


/-! ### Local minima, the bridge rotation and the local good set -/

private noncomputable def probeK (j : ℕ) : ℝ≥0 := ((j : ℝ≥0) + 2)⁻¹

private lemma probeK_pos (j : ℕ) : 0 < probeK j := by
  dsimp [probeK]
  positivity

private lemma probeK_coe (j : ℕ) : ((probeK j : ℝ≥0) : ℝ) = ((j : ℝ) + 2)⁻¹ := by
  dsimp [probeK]
  push_cast
  ring

private lemma tendsto_probeK_zero : Tendsto (fun j : ℕ => (probeK j : ℝ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnat
  exact hinv.congr (fun j => (probeK_coe j).symm)

private lemma exists_probeK_lt {a : ℝ} (ha : 0 < a) : ∃ j : ℕ, (probeK j : ℝ) < a :=
  (tendsto_probeK_zero.eventually (Iio_mem_nhds ha)).exists

private lemma tendsto_psi_two_rpow (hT : T.Admissible) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * b)) atTop atTop ∧
      Tendsto (fun n : ℕ => T.psi ((2 : ℝ) ^ (n * b))) atTop atTop := by
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * b)) atTop atTop := by
    have h := tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hb)
    refine h.congr fun n => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  refine ⟨h2, Tendsto.comp (g := T.psi) ?_ h2⟩
  refine ((tendsto_psi_div_atTop hT).atTop_mul_atTop₀ tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact div_mul_cancel₀ _ hl.ne'

private lemma tendsto_inv_psi_two_rpow (hT : T.Admissible) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => (T.psi ((2 : ℝ) ^ (n * b)))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_psi_two_rpow hT hb).2

private def sp_Aneg : Set DLoc :=
  {g | DLoc.eval 0 g = 0 ∧ ∀ j : ℕ, ∃ s : ℝ≥0, s ≤ probeK j ∧ DLoc.eval s g < 0}

private def sp_Apos : Set DLoc :=
  {g | DLoc.eval 0 g = 0 ∧ ∀ j : ℕ, 0 < runSup g (probeK j)}

private lemma ae_mem_sp_Apos (hT : T.Admissible) (hX : IsLevyProcess T X P) :
    ∀ᵐ g ∂P.map X, g ∈ sp_Apos := by
  have hY := hX.id_map
  have hstart : ∀ᵐ g ∂P.map X, DLoc.eval 0 g = 0 := by
    have hm : MeasurableSet {g : DLoc | DLoc.eval 0 g = 0} :=
      measurableSet_eq_fun (DLoc.measurable_eval 0) measurable_const
    rw [ae_map_iff hX.measurable.aemeasurable hm]
    exact hX.start
  have hsup : ∀ᵐ g ∂P.map X, ∀ j : ℕ, 0 < runSup g (probeK j) := by
    exact ae_all_iff.2 fun j => ae_runSup_pos hT hY (probeK j) (probeK_pos j)
  filter_upwards [hstart, hsup] with g hg0 hgj
  exact ⟨hg0, hgj⟩

private lemma ae_mem_sp_Aneg (hT : T.Admissible) (hX : IsLevyProcess T X P) :
    ∀ᵐ g ∂P.map X, g ∈ sp_Aneg := by
  have hY := hX.id_map
  have hsplit : ∀ᵐ g ∂P.map X, ∀ᶠ n : ℕ in atTop, ∃ s : ℝ≥0,
      (s : ℝ) ≤ (T.psi ((2 : ℝ) ^ (n * (1 - (1 / 2 : ℝ)))))⁻¹ ∧
        DLoc.eval s g < -(2 * (2 : ℝ) ^ (-(n * (1 - (1 / 2 : ℝ) / 2)))) :=
    ae_eventually_exists_lt (P := P.map X) (X := (id : DLoc → DLoc)) hT
      (fun l x hl hψ hx v => measure_forall_ge_le hT hY hl hψ hx v)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
  have hstart : ∀ᵐ g ∂P.map X, DLoc.eval 0 g = 0 := by
    have hm : MeasurableSet {g : DLoc | DLoc.eval 0 g = 0} :=
      measurableSet_eq_fun (DLoc.measurable_eval 0) measurable_const
    rw [ae_map_iff hX.measurable.aemeasurable hm]
    exact hX.start
  filter_upwards [hsplit, hstart] with g hg hg0
  refine ⟨hg0, fun j => ?_⟩
  have htime : ∀ᶠ n : ℕ in atTop,
      (T.psi ((2 : ℝ) ^ (n * (1 - (1 / 2 : ℝ)))))⁻¹ ≤ (probeK j : ℝ) :=
    (tendsto_inv_psi_two_rpow hT (by norm_num : (0 : ℝ) < 1 - 1 / 2)).eventually
      (ge_mem_nhds (probeK_pos j))
  rcases eventually_atTop.1 (hg.and htime) with ⟨N, hN⟩
  obtain ⟨⟨s, hsn, hsval⟩, htimeN⟩ := hN N le_rfl
  refine ⟨s, hsn.trans htimeN, ?_⟩
  have hpos : (0 : ℝ) < 2 * (2 : ℝ) ^ (-(N * (1 - (1 / 2 : ℝ) / 2))) := by positivity
  linarith

private lemma sp_runSup_bddAbove (f : DLoc) (t : ℝ≥0) :
    BddAbove ((fun s => DLoc.eval s f) '' Icc 0 t) :=
  (isBounded_image_of_isCadlag_of_isCompact f.2 isCompact_Icc).bddAbove

private lemma sp_exists_eval_pos_of_runSup_pos {f : DLoc} {K : ℝ≥0} (h : 0 < runSup f K) :
    ∃ s : ℝ≥0, s ≤ K ∧ 0 < DLoc.eval s f := by
  have hbdd := sp_runSup_bddAbove f K
  have hne : ((fun s => DLoc.eval s f) '' Icc 0 K).Nonempty :=
    ⟨DLoc.eval 0 f, 0, ⟨le_rfl, bot_le⟩, rfl⟩
  obtain ⟨y, hy, hcy⟩ := (lt_csSup_iff hbdd hne).mp h
  rcases hy with ⟨s, hs, rfl⟩
  exact ⟨s, hs.2, hcy⟩

private def LocalMinBoth (f : D 1 ℝ) (v : I) : Prop :=
  0 < (v : ℝ) ∧ (v : ℝ) < 1 ∧
    (∀ s : I, s < v → ∃ t : I, s < t ∧ t < v ∧ f t < f v) ∧
    (∀ s : I, v < s → ∃ t : I, v < t ∧ t < s ∧ f t < f v)

private lemma IsBridgeLaw.ae_ae_localMinBoth (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, ∀ᵐ v : I, LocalMinBoth f v := by
  have hpos : 0 < transitionDensity X P 1 0 :=
    transitionDensity_one_zero_pos hT hX hint fun t _ hl => laplace_eval hX t hl
  have hApos := ae_mem_sp_Apos hT hX
  have hAneg := ae_mem_sp_Aneg hT hX
  have hprobePos : ∀ᵐ f : D 1 ℝ ∂Q, ∀ j : ℕ, ∀ᵐ v : I,
      (probeK j : ℝ) < (v : ℝ) → (v : ℝ) + (probeK j : ℝ) < 1 →
      ∃ Y ∈ sp_Apos, ∀ r ≤ probeK j, ∀ q : I, (q : ℝ) = (v : ℝ) - (r : ℝ) →
        DLoc.eval r Y = f v - Function.leftLim f q := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [hQ.ae_ae_exists_local hT hX hint hpos hApos (probeK_pos j)] with f hf
    filter_upwards [hf] with v hv
    exact fun hvK hvK1 => (hv hvK hvK1).1
  have hprobeNeg : ∀ᵐ f : D 1 ℝ ∂Q, ∀ j : ℕ, ∀ᵐ v : I,
      (probeK j : ℝ) < (v : ℝ) → (v : ℝ) + (probeK j : ℝ) < 1 →
      ∃ Y ∈ sp_Aneg, ∀ r ≤ probeK j, ∀ q : I, (q : ℝ) = (v : ℝ) + (r : ℝ) →
        DLoc.eval r Y = f q - f v := by
    refine ae_all_iff.2 fun j => ?_
    filter_upwards [hQ.ae_ae_exists_local hT hX hint hpos hAneg (probeK_pos j)] with f hf
    filter_upwards [hf] with v hv
    exact fun hvK hvK1 => (hv hvK hvK1).2
  have hv_not_end : ∀ᵐ v : I, (0 : ℝ) < (v : ℝ) ∧ (v : ℝ) < 1 := by
    have h0 : ∀ᵐ v : I, v ≠ (0 : I) := by
      rw [ae_iff]
      simp
    have h1 : ∀ᵐ v : I, v ≠ (1 : I) := by
      rw [ae_iff]
      simp
    filter_upwards [h0, h1] with v hv0 hv1
    exact ⟨unitInterval.pos_iff_ne_zero.mpr hv0, unitInterval.lt_one_iff_ne_one.mpr hv1⟩
  filter_upwards [hprobePos, hprobeNeg] with f hfPos hfNeg
  filter_upwards [ae_all_iff.2 hfPos, ae_all_iff.2 hfNeg, hv_not_end] with v hvPos hvNeg hv0v
  refine ⟨hv0v.1, hv0v.2, ?_, ?_⟩
  · intro s hs
    have hsv : (s : ℝ) < (v : ℝ) := hs
    let r0 : ℝ := ((v : ℝ) - (s : ℝ)) / 2
    have hr0 : 0 < r0 := by dsimp [r0]; linarith
    obtain ⟨j, hj⟩ := exists_probeK_lt
      (lt_min hv0v.1 (lt_min (show (0 : ℝ) < 1 - (v : ℝ) by linarith [hv0v.2]) hr0))
    rw [lt_min_iff, lt_min_iff] at hj
    obtain ⟨hKv, hK1, hKr⟩ := hj
    have hKr' : (probeK j : ℝ) < ((v : ℝ) - (s : ℝ)) / 2 := by simpa [r0] using hKr
    obtain ⟨Y, hYA, hY⟩ := hvPos j hKv (by linarith)
    obtain ⟨s0, hs0K, hs0pos⟩ := sp_exists_eval_pos_of_runSup_pos (hYA.2 j)
    have hs0ne : s0 ≠ 0 := by
      intro hzero
      rw [hzero] at hs0pos
      change (0 : ℝ) < DLoc.eval 0 Y at hs0pos
      rw [hYA.1] at hs0pos
      exact lt_irrefl _ hs0pos
    have hs0pos_real : (0 : ℝ) < (s0 : ℝ) := by
      exact_mod_cast (bot_lt_iff_ne_bot.mpr hs0ne : (0 : ℝ≥0) < s0)
    have hs0le : (s0 : ℝ) ≤ (probeK j : ℝ) := hs0K
    have hq0 : 0 ≤ (v : ℝ) - (s0 : ℝ) := by linarith
    have hq1 : (v : ℝ) - (s0 : ℝ) ≤ 1 := by linarith [v.2.2]
    let q : I := ⟨(v : ℝ) - (s0 : ℝ), hq0, hq1⟩
    have hval : DLoc.eval s0 Y = f v - Function.leftLim f q := hY s0 hs0K q rfl
    have hleftlim : Function.leftLim f q < f v := by linarith
    have hsq : s < q := by
      change (s : ℝ) < (v : ℝ) - (s0 : ℝ)
      linarith [hs0le, hKr']
    have hqpos : (0 : I) < q := lt_of_le_of_lt s.2.1 hsq
    have : NeBot (𝓝[<] q) := nhdsLT_neBot_of_exists_lt ⟨(0 : I), hqpos⟩
    have hev : ∀ᶠ t : I in 𝓝[<] q, s < t ∧ t < q ∧ f t < f v := by
      have hlim := (isCadlag f).tendsto_nhdsLT_leftLim q
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hsq),
        (self_mem_nhdsWithin : Iio q ∈ 𝓝[<] q),
        hlim.eventually (Iio_mem_nhds hleftlim)] with t hst htq hft
      exact ⟨hst, htq, hft⟩
    obtain ⟨t, hst, htq, hft⟩ := hev.exists
    have htqv : t < v := by
      change (t : ℝ) < (v : ℝ)
      have hqv : (q : ℝ) < (v : ℝ) := by dsimp [q]; linarith
      exact lt_trans htq hqv
    exact ⟨t, hst, htqv, hft⟩
  · intro s hs
    have hvs : (v : ℝ) < (s : ℝ) := hs
    let r0 : ℝ := ((s : ℝ) - (v : ℝ)) / 2
    have hr0 : 0 < r0 := by dsimp [r0]; linarith
    obtain ⟨j, hj⟩ := exists_probeK_lt
      (lt_min hv0v.1 (lt_min (show (0 : ℝ) < 1 - (v : ℝ) by linarith [hv0v.2]) hr0))
    rw [lt_min_iff, lt_min_iff] at hj
    obtain ⟨hKv, hK1, hKr⟩ := hj
    have hKr' : (probeK j : ℝ) < ((s : ℝ) - (v : ℝ)) / 2 := by simpa [r0] using hKr
    obtain ⟨Y, hYA, hY⟩ := hvNeg j hKv (by linarith)
    obtain ⟨s0, hs0K, hs0neg⟩ := hYA.2 j
    have hs0ne : s0 ≠ 0 := by
      intro hzero
      rw [hzero] at hs0neg
      change DLoc.eval 0 Y < 0 at hs0neg
      rw [hYA.1] at hs0neg
      exact lt_irrefl _ hs0neg
    have hs0pos_real : (0 : ℝ) < (s0 : ℝ) := by
      exact_mod_cast (bot_lt_iff_ne_bot.mpr hs0ne : (0 : ℝ≥0) < s0)
    have hs0le : (s0 : ℝ) ≤ (probeK j : ℝ) := hs0K
    have hq0 : 0 ≤ (v : ℝ) + (s0 : ℝ) := by linarith [v.2.1, hs0pos_real]
    have hq1 : (v : ℝ) + (s0 : ℝ) ≤ 1 := by linarith [hK1, hs0le]
    let q : I := ⟨(v : ℝ) + (s0 : ℝ), hq0, hq1⟩
    have hqpos : v < q := by
      change (v : ℝ) < (v : ℝ) + (s0 : ℝ)
      linarith
    have hqs : q < s := by
      change (v : ℝ) + (s0 : ℝ) < (s : ℝ)
      linarith [hs0le, hKr']
    have hqval : f q < f v := by
      have hval := hY s0 hs0K q rfl
      linarith
    exact ⟨q, hqpos, hqs, hqval⟩


/-! ### Rotation of the local minima to the excursion -/

private noncomputable def ratTime (q : ℚ) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ)

private lemma ratTime_eq_of_mem {q : ℚ} (h0 : (0 : ℝ) ≤ (q : ℝ)) (h1 : (q : ℝ) ≤ 1) :
    ratTime q = ⟨(q : ℝ), h0, h1⟩ := by
  exact Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩

private lemma sp_vervaatD_apply_of_lt (f : D 1 ℝ) {t q : I}
    (hq : (q : ℝ) = vervaatTime f + t) (ht : (vervaatTime f : ℝ) + t ≤ 1) :
    vervaatD f t = f q - ⨅ s, f s := by
  have hmem : (vervaatTime f : ℝ) + t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hq]
    exact q.2
  have hproj : Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t) = q := by
    apply Subtype.ext
    rw [Set.projIcc_of_mem zero_le_one hmem]
    exact hq.symm
  change (if (vervaatTime f : ℝ) + t ≤ 1 then
    f (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t)) - ⨅ s, f s else _) = _
  rw [ite_eq_left ht, hproj]

private lemma sp_vervaatD_apply_of_gt (f : D 1 ℝ) (h0 : f 0 = 0) (h1 : f 1 = 0)
    {t q : I} (hq : (q : ℝ) = vervaatTime f + t - 1)
    (ht : 1 < (vervaatTime f : ℝ) + t) : vervaatD f t = f q - ⨅ s, f s := by
  have hmem : (vervaatTime f : ℝ) + t - 1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hq]
    exact q.2
  have hproj : Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t - 1) = q := by
    apply Subtype.ext
    rw [Set.projIcc_of_mem zero_le_one hmem]
    exact hq.symm
  change (if (vervaatTime f : ℝ) + t ≤ 1 then _ else
    f (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t - 1)) +
      f 1 - (⨅ s, f s) - f 0) = _
  rw [ite_eq_right (not_le_of_gt ht), hproj, h0, h1]
  ring

private lemma sp_vervaatD_near_formula {f : D 1 ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0)
    {u v : I} (huv : (v : ℝ) = vervaatTime f + u ∨ (v : ℝ) = vervaatTime f + u - 1)
    {t : I} (ht0 : 0 < (v : ℝ) + ((t : ℝ) - (u : ℝ)))
    (ht1 : (v : ℝ) + ((t : ℝ) - (u : ℝ)) < 1) :
    ∃ q : I, (q : ℝ) = (v : ℝ) + ((t : ℝ) - (u : ℝ)) ∧
      vervaatD f t = f q - ⨅ s, f s := by
  let q : I := ⟨(v : ℝ) + ((t : ℝ) - (u : ℝ)), ht0.le, ht1.le⟩
  refine ⟨q, rfl, ?_⟩
  rcases huv with hleft | hright
  · have hq : (q : ℝ) = vervaatTime f + t := by
      change (v : ℝ) + ((t : ℝ) - (u : ℝ)) = vervaatTime f + t
      rw [hleft]
      ring
    have htle : (vervaatTime f : ℝ) + t ≤ 1 := by
      rw [← hq]
      exact ht1.le
    exact sp_vervaatD_apply_of_lt f hq htle
  · have hq : (q : ℝ) = vervaatTime f + t - 1 := by
      change (v : ℝ) + ((t : ℝ) - (u : ℝ)) = vervaatTime f + t - 1
      rw [hright]
      ring
    have htgt : 1 < (vervaatTime f : ℝ) + t := by
      have hq' := hq.symm
      linarith
    exact sp_vervaatD_apply_of_gt f h0 h1 hq htgt

private def LocalGood (f : D 1 ℝ) (u : I) : Prop :=
  0 < (u : ℝ) ∧ (u : ℝ) < 1 ∧ Function.leftLim f u = f u ∧
    ∀ k : ℕ, ∃ q r : ℚ,
      (u : ℝ) - ((k : ℝ) + 1)⁻¹ < (q : ℝ) ∧ (q : ℝ) < (u : ℝ) ∧
      (u : ℝ) < (r : ℝ) ∧ (r : ℝ) < (u : ℝ) + ((k : ℝ) + 1)⁻¹ ∧
      f (ratTime q) < f u ∧ f (ratTime r) < f u

private lemma sp_exists_rat_right_lt {g : D 1 ℝ} {a b : I} (hab : a < b)
    {c : ℝ} (hgt : g a < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, (a : ℝ) < (q : ℝ) ∧ (q : ℝ) < (b : ℝ) ∧ (q : ℝ) < (a : ℝ) + ε ∧
      g (ratTime q) < c := by
  have hnear : ∀ᶠ x : I in 𝓝[>] a, g x < c :=
    ((isCadlag g).isRightContinuous a).eventually (Iio_mem_nhds hgt)
  rw [Filter.eventually_iff, mem_nhdsGT_iff_exists_Ioo_subset' hab] at hnear
  obtain ⟨d, had, hsub⟩ := hnear
  have hminpos : (a : ℝ) < min (min (d : ℝ) (b : ℝ)) ((a : ℝ) + ε) := by
    apply lt_min
    · exact lt_min had hab
    · linarith
  obtain ⟨q, hqa, hqm⟩ := exists_rat_btwn hminpos
  have hqd : (q : ℝ) < (d : ℝ) :=
    lt_of_lt_of_le hqm (le_trans (min_le_left _ _) (min_le_left _ _))
  have hqb : (q : ℝ) < (b : ℝ) :=
    lt_of_lt_of_le hqm (le_trans (min_le_left _ _) (min_le_right _ _))
  have hqeps : (q : ℝ) < (a : ℝ) + ε := lt_of_lt_of_le hqm (min_le_right _ _)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt a.2.1 hqa)
  have hq1 : (q : ℝ) ≤ 1 := le_trans hqb.le b.2.2
  have hqI : ratTime q = ⟨(q : ℝ), hq0, hq1⟩ := ratTime_eq_of_mem hq0 hq1
  have hmem : (⟨(q : ℝ), hq0, hq1⟩ : I) ∈ Ioo a d := by
    constructor
    · change (a : ℝ) < (q : ℝ)
      exact hqa
    · change (q : ℝ) < (d : ℝ)
      exact hqd
  have hlt : g (⟨(q : ℝ), hq0, hq1⟩ : I) < c := hsub hmem
  refine ⟨q, hqa, hqb, hqeps, ?_⟩
  rwa [hqI]

private lemma sp_localGood_of_bridge_local {f : D 1 ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0)
    {u v : I} (huv : (v : ℝ) = vervaatTime f + u ∨ (v : ℝ) = vervaatTime f + u - 1)
    (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hvm : v ≠ vervaatTime f)
    (hmin : LocalMinBoth f v) (hgcont : Function.leftLim (vervaatD f) u = vervaatD f u) :
    LocalGood (vervaatD f) u := by
  set g := vervaatD f
  set m := vervaatTime f
  have hvv0 : 0 < (v : ℝ) := hmin.1
  have hvv1 : (v : ℝ) < 1 := hmin.2.1
  have hu0 : 0 < (u : ℝ) := by
    rcases huv with hleft | hright
    · have hune : u ≠ 0 := by
        intro hu_eq
        apply hvm
        apply Subtype.ext
        rw [hleft, hu_eq]
        norm_num
      have hune_real : (0 : ℝ) ≠ (u : ℝ) := by
        intro h0
        exact hune (Subtype.ext h0.symm)
      exact lt_of_le_of_ne u.2.1 hune_real
    · by_contra hnot
      have hu_eq : u = 0 := Subtype.ext (le_antisymm (le_of_not_gt hnot) u.2.1)
      apply hv0
      apply Subtype.ext
      rw [hright, hu_eq]
      have hm1 : (m : ℝ) = 1 := by linarith [v.2.1, m.2.2]
      rw [hm1]
      norm_num
  have hu1 : (u : ℝ) < 1 := by
    rcases huv with hleft | hright
    · have hule : (u : ℝ) ≤ 1 := by linarith [m.2.1, v.2.2]
      refine lt_of_le_of_ne hule ?_
      intro hu_eq
      have hm0 : (m : ℝ) = 0 := by
        have hmle : (m : ℝ) ≤ 0 := by linarith [v.2.2, hleft, hu_eq]
        exact le_antisymm hmle m.2.1
      apply hv1
      apply Subtype.ext
      rw [hleft]
      change (m : ℝ) + (u : ℝ) = 1
      rw [hm0, hu_eq]
      norm_num
    · refine lt_of_le_of_ne u.2.2 ?_
      intro hu_eq
      apply hvm
      apply Subtype.ext
      rw [hright, hu_eq]
      ring
  have hgu : g u = f v - ⨅ s, f s := by
    obtain ⟨q, hq, hgq⟩ := sp_vervaatD_near_formula h0 h1 huv (t := u)
      (by linarith)
      (by linarith)
    have hqv : q = v := Subtype.ext (by simpa using hq)
    simpa [g, hqv] using hgq
  refine ⟨hu0, hu1, hgcont, ?_⟩
  intro k
  let e : ℝ := ((k : ℝ) + 1)⁻¹
  have he : 0 < e := by dsimp [e]; positivity
  let δ : ℝ := min e (min (u : ℝ) (min (1 - (u : ℝ)) (min (v : ℝ) (1 - (v : ℝ)))))
  have hδpos : 0 < δ := by
    dsimp [δ]
    refine lt_min he (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))
    · linarith [hu0]
    · linarith [hu1]
    · linarith [hvv0]
    · linarith [hvv1]
  have hδe : δ ≤ e := by dsimp [δ]; exact min_le_left _ _
  have hδu : δ ≤ (u : ℝ) := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ1u : δ ≤ 1 - (u : ℝ) := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδv : δ ≤ (v : ℝ) := by
    dsimp [δ]
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ1v : δ ≤ 1 - (v : ℝ) := by
    dsimp [δ]
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  -- left rational point
  let sb : I := ⟨(v : ℝ) - δ / 2, by constructor <;> linarith [hvv0, hvv1, hδv]⟩
  have hsb_lt_v : sb < v := by
    change (v : ℝ) - δ / 2 < (v : ℝ)
    linarith [hδpos]
  obtain ⟨t, hsbt, htv, hft⟩ := hmin.2.2.1 sb hsb_lt_v
  have hsb0 : 0 < (sb : ℝ) := by
    dsimp [sb]
    linarith [hvv0, hδv]
  have htpos : 0 < (t : ℝ) := lt_trans hsb0 (by exact hsbt)
  have ht_gt : (v : ℝ) - δ / 2 < (t : ℝ) := hsbt
  have htv' : (t : ℝ) < (v : ℝ) := htv
  let tu : I := ⟨(u : ℝ) + ((t : ℝ) - (v : ℝ)),
    by constructor <;> linarith [hu0, hu1, hδu, ht_gt, htv']⟩
  have htu_u : (tu : ℝ) - (u : ℝ) = (t : ℝ) - (v : ℝ) := by dsimp [tu]; ring
  have hqr : (v : ℝ) + ((tu : ℝ) - (u : ℝ)) = (t : ℝ) := by rw [htu_u]; ring
  have hq0' : 0 < (v : ℝ) + ((tu : ℝ) - (u : ℝ)) := by rw [hqr]; exact htpos
  have hq1' : (v : ℝ) + ((tu : ℝ) - (u : ℝ)) < 1 := by rw [hqr]; linarith [htv', hvv1]
  obtain ⟨qb, hqb, hgqb⟩ := sp_vervaatD_near_formula h0 h1 huv (t := tu) hq0' hq1'
  have hqbt : qb = t := Subtype.ext (by rw [hqb, hqr])
  have hgtu : g tu = f t - ⨅ s, f s := by simpa [g, hqbt] using hgqb
  have hgtu_lt_gu : g tu < g u := by rw [hgtu, hgu]; linarith [hft]
  have htu_lt_u : tu < u := by
    change (tu : ℝ) < (u : ℝ)
    rw [show (tu : ℝ) = (u : ℝ) + ((t : ℝ) - (v : ℝ)) by rfl]
    linarith [htv']
  obtain ⟨q, htuq, hqu, -, hgq⟩ := sp_exists_rat_right_lt (g := g) (a := tu) (b := u)
    htu_lt_u hgtu_lt_gu (ε := e) he
  have htu_gt : (u : ℝ) - e < (tu : ℝ) := by
    rw [show (tu : ℝ) = (u : ℝ) + ((t : ℝ) - (v : ℝ)) by rfl]
    linarith [ht_gt, hδe]
  have hqleft : (u : ℝ) - e < (q : ℝ) := lt_trans htu_gt htuq
  -- right rational point
  let sb' : I := ⟨(v : ℝ) + δ / 2, by constructor <;> linarith [hvv0, hvv1, hδ1v]⟩
  have hsb'_gt_v : v < sb' := by
    change (v : ℝ) < (v : ℝ) + δ / 2
    linarith [hδpos]
  obtain ⟨t', hvt', ht'sb', hft'⟩ := hmin.2.2.2 sb' hsb'_gt_v
  have ht'lt : (t' : ℝ) < (v : ℝ) + δ / 2 := ht'sb'
  have ht'gt : (v : ℝ) < (t' : ℝ) := hvt'
  let tu' : I := ⟨(u : ℝ) + ((t' : ℝ) - (v : ℝ)),
    by constructor <;> linarith [hu0, hu1, hδ1u, ht'gt, ht'lt]⟩
  have htu'_u : (tu' : ℝ) - (u : ℝ) = (t' : ℝ) - (v : ℝ) := by dsimp [tu']; ring
  have hqr' : (v : ℝ) + ((tu' : ℝ) - (u : ℝ)) = (t' : ℝ) := by rw [htu'_u]; ring
  have hq0'' : 0 < (v : ℝ) + ((tu' : ℝ) - (u : ℝ)) := by rw [hqr']; linarith [ht'gt, hvv0]
  have hq1'' : (v : ℝ) + ((tu' : ℝ) - (u : ℝ)) < 1 := by rw [hqr']; linarith [ht'lt, hδ1v]
  obtain ⟨qb', hqb', hgqb'⟩ := sp_vervaatD_near_formula h0 h1 huv (t := tu') hq0'' hq1''
  have hqb't : qb' = t' := Subtype.ext (by rw [hqb', hqr'])
  have hgtu' : g tu' = f t' - ⨅ s, f s := by simpa [g, hqb't] using hgqb'
  have hgtu'_lt_gu : g tu' < g u := by rw [hgtu', hgu]; linarith [hft']
  let ub : I := ⟨min 1 ((u : ℝ) + e),
    ⟨le_min zero_le_one (by linarith [hu0, he]), min_le_left _ _⟩⟩
  have htu'_lt_ub : tu' < ub := by
    change (tu' : ℝ) < min 1 ((u : ℝ) + e)
    apply lt_min
    · have : (tu' : ℝ) < (u : ℝ) + δ / 2 := by
        rw [show (tu' : ℝ) = (u : ℝ) + ((t' : ℝ) - (v : ℝ)) by rfl]
        linarith [ht'lt]
      have hδ2 : δ / 2 < 1 - (u : ℝ) := by linarith [hδ1u]
      linarith [hu1]
    · rw [show (tu' : ℝ) = (u : ℝ) + ((t' : ℝ) - (v : ℝ)) by rfl]
      have : (t' : ℝ) - (v : ℝ) < δ / 2 := by linarith [ht'lt]
      have hδ2 : δ / 2 ≤ e := by linarith [hδe]
      linarith
  obtain ⟨r, htur, hrub, -, hgr⟩ := sp_exists_rat_right_lt (g := g) (a := tu') (b := ub)
    htu'_lt_ub hgtu'_lt_gu (ε := e) he
  have hru : (u : ℝ) < (r : ℝ) := by
    have htu'_gt_u : (u : ℝ) < (tu' : ℝ) := by
      rw [show (tu' : ℝ) = (u : ℝ) + ((t' : ℝ) - (v : ℝ)) by rfl]
      linarith [ht'gt]
    exact lt_trans htu'_gt_u htur
  have hrright : (r : ℝ) < (u : ℝ) + e :=
    lt_of_lt_of_le hrub (le_trans (min_le_right _ _) le_rfl)
  exact ⟨q, r, hqleft, hqu, hru, hrright, hgq, hgr⟩

private lemma LocalGood.exists_localMin {f : D 1 ℝ} {u : I} (hloc : LocalGood f u) :
    (∀ s : I, s < u → ∃ t : I, s < t ∧ t < u ∧ f t < f u) ∧
      (∀ s : I, u < s → ∃ t : I, u < t ∧ t < s ∧ f t < f u) := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hgap : 0 < (u : ℝ) - (s : ℝ) := sub_pos.mpr hs
    obtain ⟨k, hk⟩ := exists_inv_nat_succ_lt hgap
    obtain ⟨q, r, hq, hqu, hru, hr, hfq, hfr⟩ := hloc.2.2.2 k
    have hqpos : 0 ≤ (q : ℝ) := by
      linarith [hq, hk, s.2.1]
    have hq1 : (q : ℝ) ≤ 1 := le_of_lt (lt_trans hqu hloc.2.1)
    let t : I := ratTime q
    have htq : (t : ℝ) = (q : ℝ) := by
      have hqI := ratTime_eq_of_mem hqpos hq1
      change ((ratTime q : I) : ℝ) = (q : ℝ)
      rw [hqI]
    have hst : s < t := by
      change (s : ℝ) < (t : ℝ)
      rw [htq]
      linarith
    have htu : t < u := by
      change (t : ℝ) < (u : ℝ)
      rw [htq]
      exact hqu
    exact ⟨t, hst, htu, hfq⟩
  · have hgap : 0 < (s : ℝ) - (u : ℝ) := sub_pos.mpr hs
    obtain ⟨k, hk⟩ := exists_inv_nat_succ_lt hgap
    obtain ⟨q, r, hq, hqu, hru, hr, hfq, hfr⟩ := hloc.2.2.2 k
    have hr0 : 0 ≤ (r : ℝ) := le_of_lt (lt_trans hloc.1 hru)
    have hr1 : (r : ℝ) ≤ 1 := by
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      linarith [hr, hk, hs1]
    let t : I := ratTime r
    have htr : (t : ℝ) = (r : ℝ) := by
      have hrI := ratTime_eq_of_mem hr0 hr1
      change ((ratTime r : I) : ℝ) = (r : ℝ)
      rw [hrI]
    have hut : u < t := by
      change (u : ℝ) < (t : ℝ)
      rw [htr]
      exact hru
    have hts : t < s := by
      change (t : ℝ) < (s : ℝ)
      rw [htr]
      linarith [hr, hk]
    exact ⟨t, hut, hts, hfr⟩

private lemma sp_spine_ae_dyadicGood {f : D 1 ℝ} {u : I}
    (hreg : RegularExcursion f) (hloc : LocalGood f u)
    {μ : Measure (C(I, ℝ))} [IsProbabilityMeasure μ]
    (hGP : IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) μ)
    (hmean : ∀ t, ∫ z, z t ∂μ = 0)
    (hcov : ∀ s t, ∫ z, z s * z t ∂μ = labelCovariance (1 / 3) f s t)
    (hHolder : ∀ᵐ z ∂μ, ∀ b : ℝ, 0 < b → b < 1 / 2 → ∃ K : ℝ,
      ∀ s t : I, |z s - z t| ≤ K * pathLoopDist (1 / 3) f s t ^ b) :
    ∀ᵐ z ∂μ, ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ N : ℕ, ∀ n ≥ N, DyadicGood f z u δ n := by
  have hno : NoNegJump f := fun t => hreg.leftLim_le t
  obtain ⟨hleft, hright⟩ := LocalGood.exists_localMin hloc
  obtain ⟨ι, hcount, S, H, time, hH, hSH, htime0, hvalid, houtside, hloop⟩ :=
    RegularExcursion.exists_spineLoops hreg hloc.1 hloc.2.1 hloc.2.2.1 hleft hright
  let _ : Countable ι := hcount
  let X : ℝ ⊕ ι × ℝ → C(I, ℝ) → ℝ := fun p z => z (time p)
  have hGPX : IsGaussianProcess X μ := hGP.comp_right time
  have hmeanX : ∀ p, ∫ z, X p z ∂μ = 0 := fun p => hmean (time p)
  have hvarX : ∀ p q, S.Valid H p → S.Valid H q →
      ∫ z, (X p z - X q z) ^ 2 ∂μ = S.labelVar p q := by
    intro p q hp hq
    calc
      ∫ z, (X p z - X q z) ^ 2 ∂μ =
          pathLabelVar (1 / 3) f (time p) (time q) :=
        sp_integral_sq_sub hno hGP hmean hcov (time p) (time q)
      _ = S.labelVar p q := hvalid p q hp hq
  have hspine := SpineLoops.ae_eventually_exists_le S hH hSH hGPX hmeanX hvarX
  filter_upwards [hspine, hHolder] with z hz hhz
  intro δ hδ0 hδ1
  have hε : 0 < δ / 2 := by linarith
  have hev := hz (δ / 2) hε
  have hevN : ∀ᶠ n : ℕ in atTop,
      (∃ h, 0 ≤ h ∧ h ≤ H ∧ h ∉ S.gaps ∧
          S.labelVar (.inl 0) (.inl h) ≤ (sp_radius n) ^ (2 * (1 - δ / 2)) ∧
          X (.inl h) z ≤ X (.inl 0) z - sp_radius n) ∨
        ∃ i, ∃ y ∈ Icc 0 (S.z i), ∃ y' ∈ Icc 0 (S.w i),
          S.labelVar (.inl 0) (.inl (S.c i)) ≤ (sp_radius n) ^ (2 * (1 - δ / 2)) ∧
          y ≤ (sp_radius n) ^ (2 * (1 - δ / 2)) ∧
          y' ≤ (sp_radius n) ^ (2 * (1 - δ / 2)) ∧
          X (.inr (i, y)) z ≤ X (.inl 0) z - sp_radius n ∧
          X (.inl (S.c i + y')) z ≤ X (.inl 0) z - sp_radius n :=
    tendsto_sp_radius_nhdsGT.eventually hev
  rcases eventually_atTop.1 hevN with ⟨N₁, hN₁⟩
  have hpowlim : Tendsto (fun n : ℕ => (sp_radius n) ^ δ) atTop (𝓝 (0 : ℝ)) := by
    have hc : Tendsto (fun x : ℝ => x ^ δ) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ δ)) :=
      (Real.continuous_rpow_const hδ0.le).tendsto 0
    have h0d : (0 : ℝ) ^ δ = 0 := Real.zero_rpow hδ0.ne'
    simpa [Function.comp_def, h0d] using hc.comp tendsto_sp_radius_zero
  have hsmall : ∀ᶠ n : ℕ in atTop, 6 * (sp_radius n) ^ δ ≤ 1 := by
    filter_upwards [hpowlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))]
      with n hn
    linarith
  rcases eventually_atTop.1 hsmall with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hsmallN : 6 * (sp_radius n) ^ δ ≤ 1 := hN₂ n hn2
  have hevent := hN₁ n hn1
  have hevent' : (∃ h, 0 ≤ h ∧ h ≤ H ∧ h ∉ S.gaps ∧
        S.labelVar (.inl 0) (.inl h) ≤ (sp_radius n) ^ (2 * (1 - δ / 2)) ∧
        z (time (.inl h)) ≤ z u - sp_radius n) ∨
      ∃ i, ∃ y ∈ Icc 0 (S.z i), ∃ y' ∈ Icc 0 (S.w i),
        S.labelVar (.inl 0) (.inl (S.c i)) ≤ (sp_radius n) ^ (2 * (1 - δ / 2)) ∧
        y ≤ (sp_radius n) ^ (2 * (1 - δ / 2)) ∧
        y' ≤ (sp_radius n) ^ (2 * (1 - δ / 2)) ∧
        z (time (.inr (i, y))) ≤ z u - sp_radius n ∧
        z (time (.inl (S.c i + y'))) ≤ z u - sp_radius n := by
    simpa [X, htime0] using hevent
  exact sp_dyadicGood_of_spineEvent S hH hSH time htime0 hvalid houtside hloop
    hno hhz hδ0 hδ1 hsmallN hevent'


/-! ### Countable descriptions of the separating pairs -/

private def SamePointRat (f : D 1 ℝ) (a b : I) : Prop :=
  (f a = f b ∧ ∀ q : ℚ, (a : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ (b : ℝ) →
    f a ≤ f (ratTime q)) ∨
    (Function.leftLim f a < f a ∧ a < b ∧ f b = Function.leftLim f a ∧
      ∀ s : ℚ, (a : ℝ) ≤ (s : ℝ) → (s : ℝ) < (b : ℝ) →
        ∃ n : ℕ, 0 < n ∧ ∀ r : ℚ, (a : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ (s : ℝ) →
          Function.leftLim f a + (n : ℝ)⁻¹ ≤ f (ratTime r))

private def SameLoopRat (f : D 1 ℝ) (j a b : I) : Prop :=
  j < a ∧ Function.leftLim f a < f j ∧ Function.leftLim f b < Function.leftLim f a ∧
    Function.leftLim f j < Function.leftLim f b ∧
    (∀ q : ℚ, (j : ℝ) ≤ (q : ℝ) → (q : ℝ) < (a : ℝ) →
      Function.leftLim f a ≤ f (ratTime q)) ∧
    (∀ q : ℚ, (j : ℝ) ≤ (q : ℝ) → (q : ℝ) < (b : ℝ) →
      Function.leftLim f b ≤ f (ratTime q))

private lemma sp_eventually_lt_of_lt_min (f : D 1 ℝ) (t : I) {c : ℝ}
    (hc : c < min (Function.leftLim f t) (f t)) :
    ∀ᶠ s : I in 𝓝 t, c < f s := by
  rw [← nhdsLT_sup_nhdsGE t, eventually_sup]
  constructor
  · exact ((isCadlag f).tendsto_nhdsLT_leftLim t).eventually
      (eventually_gt_nhds (lt_min_iff.mp hc).1)
  · have hge : ContinuousWithinAt f (Ici t) t := by
      rw [ContinuousWithinAt, ← nhdsGT_sup_nhdsWithin_singleton t, tendsto_sup]
      exact ⟨(isCadlag f).isRightContinuous t,
        by simpa only [nhdsWithin_singleton] using tendsto_pure_nhds f t⟩
    exact hge.eventually (eventually_gt_nhds (lt_min_iff.mp hc).2)

private lemma sp_lowerSemicontinuous_min_leftLim (f : D 1 ℝ) :
    LowerSemicontinuous (fun t : I => min (Function.leftLim f t) (f t)) := by
  intro t c hc
  obtain ⟨b, hcb, hbt⟩ := exists_between hc
  have he := sp_eventually_lt_of_lt_min f t hbt
  have he' := eventually_eventually_nhds.mpr he
  filter_upwards [he, he'] with s hs hsn
  apply lt_min
  · have hlim : b ≤ Function.leftLim f s :=
      isClosed_Ici.mem_of_mapClusterPt
        ((mapClusterPt_leftLim f s).mono nhdsWithin_le_nhds)
        (hsn.mono fun _ h => h.le)
    exact hcb.trans_le hlim
  · exact hcb.trans hs

private lemma sp_exists_margin_of_strict_regular {f : D 1 ℝ} (hreg : RegularExcursion f)
    {a s : I} (has : a ≤ s) {c : ℝ}
    (hstrict : ∀ t : I, a ≤ t → t ≤ s → c < f t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : I, a ≤ t → t ≤ s → c + ε ≤ f t := by
  by_cases haeq : a = s
  · subst s
    refine ⟨(f a - c) / 2, by linarith [hstrict a le_rfl le_rfl], ?_⟩
    intro t hat hts
    have hta : t = a := le_antisymm hts hat
    subst t
    linarith [hstrict a le_rfl le_rfl]
  · have hlt : a < s := lt_of_le_of_ne has haeq
    have hfa : c < f a := hstrict a le_rfl has
    let c1 : ℝ := (c + f a) / 2
    have hc1c : c < c1 := by dsimp [c1]; linarith
    have hc1a : c1 < f a := by dsimp [c1]; linarith
    have hnear : ∀ᶠ t : I in 𝓝[>] a, c1 < f t :=
      ((isCadlag f).isRightContinuous a).eventually (Ioi_mem_nhds hc1a)
    rw [Filter.eventually_iff, mem_nhdsGT_iff_exists_Ioo_subset' hlt] at hnear
    obtain ⟨d, had, hdsub⟩ := hnear
    have hmin : a < min s d := lt_min hlt had
    obtain ⟨a'_real, ha'_gt, ha'_lt_min⟩ := exists_between hmin
    let a' : I := ⟨a'_real, le_of_lt (lt_of_le_of_lt a.2.1 ha'_gt),
      le_trans (le_of_lt ha'_lt_min) (le_trans (min_le_left _ _) s.2.2)⟩
    have ha'gt : a < a' := ha'_gt
    have ha'le : a' ≤ s := le_trans (le_of_lt ha'_lt_min) (min_le_left _ _)
    have ha'd : a' < d := lt_of_lt_of_le ha'_lt_min (min_le_right _ _)
    have hc1_on : ∀ t : I, a ≤ t → t ≤ a' → c1 < f t := by
      intro t hat hta'
      rcases eq_or_lt_of_le hat with hta | hltat
      · subst t
        exact hc1a
      · exact hdsub ⟨hltat, lt_of_le_of_lt hta' ha'd⟩
    by_contra hnot
    push Not at hnot
    have hF_lsc : LowerSemicontinuous (fun t : I => min (Function.leftLim f t) (f t)) :=
      sp_lowerSemicontinuous_min_leftLim f
    have hne : (Icc a' s).Nonempty := ⟨a', left_mem_Icc.mpr ha'le⟩
    obtain ⟨r, hr_mem, hr_min⟩ :=
      (hF_lsc.lowerSemicontinuousOn (Icc a' s)).exists_isMinOn hne isCompact_Icc
    have hr_gt_a : a < r := lt_of_lt_of_le ha'gt hr_mem.1
    have hr_le_s : r ≤ s := hr_mem.2
    have hFr_le : min (Function.leftLim f r) (f r) ≤ c := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_inv_nat_succ_lt (lt_min hε (sub_pos.mpr hc1c))
      have hn_lt_c1 : ((n : ℝ) + 1)⁻¹ < c1 - c := lt_of_lt_of_le hn (min_le_right _ _)
      have hn_lt_ε : ((n : ℝ) + 1)⁻¹ < ε := lt_of_lt_of_le hn (min_le_left _ _)
      obtain ⟨t, hat, hts, hft_lt⟩ := hnot (((n : ℝ) + 1)⁻¹) (by positivity)
      have hle_lt : f t < c + ((n : ℝ) + 1)⁻¹ := hft_lt
      have ha't : a' < t := by
        by_contra hle
        have hta' : t ≤ a' := le_of_not_gt hle
        have hc1t := hc1_on t hat hta'
        linarith
      have hFr_t : min (Function.leftLim f r) (f r) ≤
          min (Function.leftLim f t) (f t) := hr_min ⟨le_of_lt ha't, hts⟩
      have hmin_le : min (Function.leftLim f t) (f t) ≤ f t := min_le_right _ _
      linarith
    have hfr_gt : c < f r := hstrict r (le_trans (le_of_lt ha'gt) hr_mem.1) hr_le_s
    have hll_le_c : Function.leftLim f r ≤ c := by
      by_contra hgt
      have : c < min (Function.leftLim f r) (f r) := lt_min (lt_of_not_ge hgt) hfr_gt
      linarith
    have hll_lt_fr : Function.leftLim f r < f r := lt_of_le_of_lt hll_le_c hfr_gt
    obtain ⟨q, haq, hqr, hfq⟩ := hreg.exists_lt_before r hll_lt_fr a hr_gt_a
    have hcq : c < f q := hstrict q (le_of_lt haq) (le_trans (le_of_lt hqr) hr_le_s)
    linarith

private lemma sp_samePointRat_of_samePoint {f : D 1 ℝ} (hreg : RegularExcursion f)
    {a b : I} (hp : SamePoint f a b) : SamePointRat f a b := by
  rcases hp with ⟨hab, hmin⟩ | ⟨hlt, hab, hfb, hstrict⟩
  · left
    refine ⟨hab, fun q haq hqb => ?_⟩
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_trans a.2.1 haq
    have hq1 : (q : ℝ) ≤ 1 := le_trans hqb b.2.2
    have htime : (ratTime q : ℝ) = (q : ℝ) := by
      have hqI := ratTime_eq_of_mem hq0 hq1
      change ((ratTime q : I) : ℝ) = (q : ℝ)
      rw [hqI]
    have hle : a ≤ ratTime q := by
      change (a : ℝ) ≤ (ratTime q : ℝ)
      rw [htime]
      exact haq
    have hle2 : ratTime q ≤ b := by
      change (ratTime q : ℝ) ≤ (b : ℝ)
      rw [htime]
      exact hqb
    exact hmin (ratTime q) hle hle2
  · right
    refine ⟨hlt, hab, hfb, fun s has hsb => ?_⟩
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := le_trans a.2.1 has
    have hs1 : (s : ℝ) ≤ 1 := le_trans (le_of_lt hsb) b.2.2
    let sI : I := ⟨(s : ℝ), hs0, hs1⟩
    have hsI_lt_b : sI < b := hsb
    have hbound := sp_exists_margin_of_strict_regular hreg (a := a) (s := sI) has
      (fun t hat hts => hstrict t hat (lt_of_le_of_lt hts hsI_lt_b))
    rcases hbound with ⟨ε, hεpos, hmargin⟩
    obtain ⟨n, hn⟩ := exists_inv_nat_succ_lt hεpos
    refine ⟨n + 1, Nat.succ_pos n, fun r har hrs => ?_⟩
    have hn' : ((n : ℝ) + 1)⁻¹ = ((n + 1 : ℕ) : ℝ)⁻¹ := by push_cast; rfl
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := le_trans a.2.1 har
    have hr1 : (r : ℝ) ≤ 1 := le_trans hrs hs1
    have hrI : ratTime r = ⟨(r : ℝ), hr0, hr1⟩ := ratTime_eq_of_mem hr0 hr1
    have hmem : ratTime r ∈ Icc a sI := by
      constructor
      · change (a : ℝ) ≤ (ratTime r : ℝ)
        rw [hrI]
        exact har
      · change (ratTime r : ℝ) ≤ (sI : ℝ)
        rw [hrI]
        exact hrs
    have hb := hmargin (ratTime r) hmem.1 hmem.2
    change Function.leftLim f a + ((n + 1 : ℕ) : ℝ)⁻¹ ≤ f (ratTime r)
    rw [← hn']
    linarith [hb]

private lemma sp_exists_sameLoopRat_of_sameLoop {f : D 1 ℝ} {a b : I}
    (hp : SameLoop f a b) : ∃ j : I, SameLoopRat f j a b := by
  rcases hp with ⟨j, hja, hlta, hltb, hltj, hm1, hm2⟩
  refine ⟨j, hja, hlta, hltb, hltj, ?_, ?_⟩
  · intro q hjq hqa
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_trans j.2.1 hjq
    have hq1 : (q : ℝ) ≤ 1 := le_trans (le_of_lt hqa) a.2.2
    have hqI := ratTime_eq_of_mem hq0 hq1
    have hq_le_a : ratTime q < a := by
      change (ratTime q : ℝ) < (a : ℝ)
      rw [hqI]
      exact hqa
    have hjq' : j ≤ ratTime q := by
      change (j : ℝ) ≤ (ratTime q : ℝ)
      rw [hqI]
      exact hjq
    exact hm1 (ratTime q) hjq' hq_le_a
  · intro q hjq hqb
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_trans j.2.1 hjq
    have hq1 : (q : ℝ) ≤ 1 := le_trans (le_of_lt hqb) b.2.2
    have hqI := ratTime_eq_of_mem hq0 hq1
    have hq_le_b : ratTime q < b := by
      change (ratTime q : ℝ) < (b : ℝ)
      rw [hqI]
      exact hqb
    have hjq' : j ≤ ratTime q := by
      change (j : ℝ) ≤ (ratTime q : ℝ)
      rw [hqI]
      exact hjq
    exact hm2 (ratTime q) hjq' hq_le_b

private lemma sp_rat_sequence_tendsto (t b : I) (htb : t < b) :
    ∃ q : ℕ → ℚ, (∀ n, (t : ℝ) < (q n : ℝ) ∧ (q n : ℝ) < (b : ℝ)) ∧
      Tendsto (fun n : ℕ => (q n : ℝ)) atTop (𝓝 (t : ℝ)) := by
  have hstep : ∀ n : ℕ, ∃ q : ℚ,
      (t : ℝ) < (q : ℝ) ∧ (q : ℝ) < min (b : ℝ) ((t : ℝ) + ((n : ℝ) + 1)⁻¹) := by
    intro n
    apply exists_rat_btwn
    exact lt_min htb (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity])
  choose q hq using hstep
  refine ⟨q, fun n => ⟨(hq n).1, (hq n).2.trans_le (min_le_left _ _)⟩, ?_⟩
  have hbound : ∀ n : ℕ, |(q n : ℝ) - (t : ℝ)| ≤ ((n : ℝ) + 1)⁻¹ := by
    intro n
    rw [abs_of_pos (sub_pos.mpr (hq n).1)]
    have hlt := (hq n).2.trans_le (min_le_right _ _)
    linarith
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hnat
  have hnorm : Tendsto (fun n : ℕ => ‖(q n : ℝ) - (t : ℝ)‖) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by simpa [Real.norm_eq_abs] using hbound n) hinv
  have hsub : Tendsto (fun n : ℕ => (q n : ℝ) - (t : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hsum := hsub.add_const (t : ℝ)
  simpa using hsum

private lemma sp_ge_of_rat_right {f : D 1 ℝ} {c : ℝ} {t b : I} (htb : t < b)
    {lower : I} (hlower : lower ≤ t)
    (hfa : ∀ q : ℚ, (lower : ℝ) ≤ (q : ℝ) → (q : ℝ) < (b : ℝ) →
      c ≤ f (ratTime q)) : c ≤ f t := by
  obtain ⟨q, hq, hqt⟩ := sp_rat_sequence_tendsto t b htb
  have hI_tend : Tendsto (fun n : ℕ => ratTime (q n)) atTop (𝓝 t) := by
    have hproj : Tendsto (fun n : ℕ => Set.projIcc 0 1 zero_le_one ((q n : ℝ))) atTop
        (𝓝 (Set.projIcc 0 1 zero_le_one (t : ℝ))) :=
      ((continuous_projIcc (a := (0 : ℝ)) (b := (1 : ℝ)) (h := zero_le_one)).tendsto (t : ℝ)).comp hqt
    have htproj : Set.projIcc 0 1 zero_le_one (t : ℝ) = t :=
      Set.projIcc_of_mem zero_le_one t.2
    simpa [ratTime, htproj] using hproj
  have hI_mem : ∀ᶠ n : ℕ in atTop, ratTime (q n) ∈ Ioi t := by
    filter_upwards with n
    have hn := (hq n).1
    have hq0 : (0 : ℝ) ≤ (q n : ℝ) := le_trans t.2.1 (le_of_lt hn)
    have hq1 : (q n : ℝ) ≤ 1 := le_trans (le_of_lt (hq n).2) b.2.2
    have hqI := ratTime_eq_of_mem hq0 hq1
    change t < ratTime (q n)
    change (t : ℝ) < (ratTime (q n) : ℝ)
    rw [hqI]
    exact hn
  have hI_nhds : Tendsto (fun n : ℕ => ratTime (q n)) atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hI_tend, hI_mem⟩
  have hftend : Tendsto (fun n : ℕ => f (ratTime (q n))) atTop (𝓝 (f t)) :=
    ((isCadlag f).isRightContinuous t).tendsto.comp hI_nhds
  refine ge_of_tendsto hftend (Eventually.of_forall fun n => ?_)
  apply hfa (q n)
  · have hq0 : (0 : ℝ) ≤ (q n : ℝ) := le_trans t.2.1 (le_of_lt (hq n).1)
    have hq1 : (q n : ℝ) ≤ 1 := le_trans (le_of_lt (hq n).2) b.2.2
    have hqI := ratTime_eq_of_mem hq0 hq1
    change (lower : ℝ) ≤ (q n : ℝ)
    exact le_trans hlower (le_of_lt (hq n).1)
  · exact (hq n).2

private lemma sp_samePoint_of_samePointRat {f : D 1 ℝ} {a b : I}
    (hp : SamePointRat f a b) : SamePoint f a b := by
  rcases hp with ⟨hab, hrat⟩ | ⟨hlt, hab, hfb, hrat⟩
  · left
    refine ⟨hab, fun t hat htb => ?_⟩
    by_cases hb : t = b
    · subst t
      rw [hab]
    · have htlt : t < b := lt_of_le_of_ne htb hb
      have hfa : ∀ q : ℚ, (a : ℝ) ≤ (q : ℝ) → (q : ℝ) < (b : ℝ) →
          f a ≤ f (ratTime q) := fun q haq hqb => hrat q haq hqb.le
      exact sp_ge_of_rat_right htlt hat hfa
  · right
    refine ⟨hlt, hab, hfb, fun t hat htb => ?_⟩
    obtain ⟨s, hts, hsb⟩ := exists_rat_btwn (show (t : ℝ) < (b : ℝ) from htb)
    have hsa : (a : ℝ) ≤ (s : ℝ) := le_trans hat (le_of_lt hts)
    obtain ⟨n, hnpos, hn⟩ := hrat s hsa hsb
    let sI : I := ⟨(s : ℝ), le_trans a.2.1 hsa, le_trans hsb.le b.2.2⟩
    obtain ⟨q, hq, hqt⟩ := sp_rat_sequence_tendsto t sI (by change (t : ℝ) < (s : ℝ); exact hts)
    have hI_tend : Tendsto (fun k : ℕ => ratTime (q k)) atTop (𝓝 t) := by
      have hproj : Tendsto (fun k : ℕ => Set.projIcc 0 1 zero_le_one ((q k : ℝ))) atTop
          (𝓝 (Set.projIcc 0 1 zero_le_one (t : ℝ))) :=
        ((continuous_projIcc (a := (0 : ℝ)) (b := (1 : ℝ)) (h := zero_le_one)).tendsto (t : ℝ)).comp hqt
      have htproj : Set.projIcc 0 1 zero_le_one (t : ℝ) = t :=
        Set.projIcc_of_mem zero_le_one t.2
      simpa [ratTime, htproj] using hproj
    have hI_mem : ∀ᶠ k : ℕ in atTop, ratTime (q k) ∈ Ioi t := by
      filter_upwards with k
      have hk := (hq k).1
      have hq0 : (0 : ℝ) ≤ (q k : ℝ) := le_trans t.2.1 (le_of_lt hk)
      have hq1 : (q k : ℝ) ≤ 1 := le_trans (le_of_lt (hq k).2) sI.2.2
      have hqI := ratTime_eq_of_mem hq0 hq1
      change (t : ℝ) < (ratTime (q k) : ℝ)
      rw [hqI]
      exact hk
    have hI_nhds : Tendsto (fun k : ℕ => ratTime (q k)) atTop (𝓝[>] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨hI_tend, hI_mem⟩
    have hftend : Tendsto (fun k : ℕ => f (ratTime (q k))) atTop (𝓝 (f t)) :=
      ((isCadlag f).isRightContinuous t).tendsto.comp hI_nhds
    have hle_lim : Function.leftLim f a + (n : ℝ)⁻¹ ≤ f t := by
      refine ge_of_tendsto hftend (Eventually.of_forall fun k => ?_)
      apply hn (q k)
      · exact le_trans hat (le_of_lt (hq k).1)
      · have hks : ((q k : ℝ)) < (s : ℝ) := by simpa [sI] using (hq k).2
        exact le_of_lt hks
    have hinvpos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hnpos)
    linarith

private lemma sp_sameLoop_of_sameLoopRat {f : D 1 ℝ} {j a b : I}
    (hp : SameLoopRat f j a b) : SameLoop f a b := by
  rcases hp with ⟨hja, hlta, hltb, hltj, hm1, hm2⟩
  refine ⟨j, hja, hlta, hltb, hltj, ?_, ?_⟩
  · intro t hjt hta
    have hfa : ∀ q : ℚ, (j : ℝ) ≤ (q : ℝ) → (q : ℝ) < (a : ℝ) →
        Function.leftLim f a ≤ f (ratTime q) := hm1
    exact sp_ge_of_rat_right hta hjt hfa
  · intro t hjt htb
    exact sp_ge_of_rat_right htb hjt hm2


private noncomputable def loopDistMeasRat (q r : ℚ) : D 1 ℝ → ℝ :=
  (exists_measurable_pathLoopDist 1 (ratTime q) (ratTime r)).choose

private lemma measurable_loopDistMeasRat (q r : ℚ) : Measurable (loopDistMeasRat q r) :=
  (exists_measurable_pathLoopDist 1 (ratTime q) (ratTime r)).choose_spec.1

private lemma loopDistMeasRat_eq (q r : ℚ) {f : D 1 ℝ} (hf : NoNegJump f) :
    loopDistMeasRat q r f = pathLoopDist 1 f (ratTime q) (ratTime r) :=
  ((exists_measurable_pathLoopDist 1 (ratTime q) (ratTime r)).choose_spec.2 f hf).symm

private def LoopDistRatLe (f : D 1 ℝ) (u b : I) (c : ℝ) : Prop :=
  ∀ k : ℕ, ∃ q r : ℚ,
    |(q : ℝ) - (u : ℝ)| < ((k : ℝ) + 1)⁻¹ ∧
    |(r : ℝ) - (b : ℝ)| < ((k : ℝ) + 1)⁻¹ ∧
    loopDistMeasRat q r f ≤ c + ((k : ℝ) + 1)⁻¹

private lemma sp_exists_rat_near_unit {x : I} {d : ℝ} (hd : 0 < d) :
    ∃ q : ℚ, (q : ℝ) ∈ Ioo (max 0 ((x : ℝ) - d)) (min 1 ((x : ℝ) + d)) := by
  have hlt : max 0 ((x : ℝ) - d) < min 1 ((x : ℝ) + d) := by
    apply lt_min
    · exact max_lt (by norm_num) (by linarith [x.2.2, hd])
    · exact max_lt (by linarith [x.2.1, hd]) (by linarith [hd])
  exact exists_rat_btwn hlt

private lemma sp_loopDistRatLe_of_le {f : D 1 ℝ} (hf : NoNegJump f) {u b : I} {c : ℝ}
    (hle : pathLoopDist 1 f u b ≤ c) : LoopDistRatLe f u b c := by
  intro k
  let e : ℝ := ((k : ℝ) + 1)⁻¹
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist hf (by norm_num : (0 : ℝ) ≤ 1)
  have hcont : Continuous (fun x : I × I => pathLoopDist 1 f x.1 x.2) := by
    simpa [hd] using d.continuous_distance
  have hc := hcont.continuousAt (x := (u, b))
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδpos, hδ⟩ := hc e he
  let dlt : ℝ := min δ e
  have hdlt : 0 < dlt := lt_min hδpos he
  obtain ⟨q, hq⟩ := sp_exists_rat_near_unit (x := u) hdlt
  obtain ⟨r, hr⟩ := sp_exists_rat_near_unit (x := b) hdlt
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq.1)
  have hq1 : (q : ℝ) ≤ 1 := le_of_lt (lt_of_lt_of_le hq.2 (min_le_left _ _))
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hr.1)
  have hr1 : (r : ℝ) ≤ 1 := le_of_lt (lt_of_lt_of_le hr.2 (min_le_left _ _))
  have hqI : ratTime q = ⟨(q : ℝ), hq0, hq1⟩ := ratTime_eq_of_mem hq0 hq1
  have hrI : ratTime r = ⟨(r : ℝ), hr0, hr1⟩ := ratTime_eq_of_mem hr0 hr1
  have hql : (u : ℝ) - dlt < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq.1
  have hqu : (q : ℝ) < (u : ℝ) + dlt := lt_of_lt_of_le hq.2 (min_le_right _ _)
  have hrl : (b : ℝ) - dlt < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hr.1
  have hru : (r : ℝ) < (b : ℝ) + dlt := lt_of_lt_of_le hr.2 (min_le_right _ _)
  have hqd : |(q : ℝ) - (u : ℝ)| < dlt := by
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hrd : |(r : ℝ) - (b : ℝ)| < dlt := by
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hqd' : dist (ratTime q) u < dlt := by
    have hv : (ratTime q : ℝ) = (q : ℝ) := by rw [hqI]
    rw [Subtype.dist_eq, Real.dist_eq, hv]
    exact hqd
  have hrd' : dist (ratTime r) b < dlt := by
    have hv : (ratTime r : ℝ) = (r : ℝ) := by rw [hrI]
    rw [Subtype.dist_eq, Real.dist_eq, hv]
    exact hrd
  have hprod : dist (ratTime q, ratTime r) (u, b) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le hqd' (min_le_left _ _))
      (lt_of_lt_of_le hrd' (min_le_left _ _))
  have hdelta := hδ hprod
  rw [Real.dist_eq, abs_lt] at hdelta
  have hG_eq : loopDistMeasRat q r f = pathLoopDist 1 f (ratTime q) (ratTime r) :=
    loopDistMeasRat_eq q r hf
  refine ⟨q, r, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hqd (min_le_right _ _)
  · exact lt_of_lt_of_le hrd (min_le_right _ _)
  · rw [hG_eq]
    linarith

private lemma sp_tendsto_ratTime_of_abs {q : ℕ → ℚ} {u : I}
    (h : ∀ k : ℕ, |(q k : ℝ) - (u : ℝ)| < ((k : ℝ) + 1)⁻¹) :
    Tendsto (fun k : ℕ => ratTime (q k)) atTop (𝓝 u) := by
  have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have hnat : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp hnat
  have hnorm : Tendsto (fun k : ℕ => ‖(q k : ℝ) - (u : ℝ)‖) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; exact le_of_lt (h k)) hinv
  have hreal : Tendsto (fun k : ℕ => (q k : ℝ)) atTop (𝓝 (u : ℝ)) := by
    have hsub : Tendsto (fun k : ℕ => (q k : ℝ) - (u : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    have hsum := hsub.add_const (u : ℝ)
    simpa using hsum
  have hproj : Tendsto (fun k : ℕ => Set.projIcc 0 1 zero_le_one ((q k : ℝ))) atTop
      (𝓝 (Set.projIcc 0 1 zero_le_one (u : ℝ))) :=
    ((continuous_projIcc (a := (0 : ℝ)) (b := (1 : ℝ)) (h := zero_le_one)).tendsto (u : ℝ)).comp hreal
  have hu : Set.projIcc 0 1 zero_le_one (u : ℝ) = u :=
    Set.projIcc_of_mem zero_le_one u.2
  simpa [ratTime, hu] using hproj

private lemma sp_le_of_loopDistRatLe {f : D 1 ℝ} (hf : NoNegJump f) {u b : I} {c : ℝ}
    (h : LoopDistRatLe f u b c) : pathLoopDist 1 f u b ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let ε2 : ℝ := ε / 2
  have hε2 : 0 < ε2 := by dsimp [ε2]; linarith
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist hf (by norm_num : (0 : ℝ) ≤ 1)
  have hcont : Continuous (fun x : I × I => pathLoopDist 1 f x.1 x.2) := by
    simpa [hd] using d.continuous_distance
  have hc := hcont.continuousAt (x := (u, b))
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδpos, hδ⟩ := hc ε2 hε2
  obtain ⟨k, hk⟩ := exists_inv_nat_succ_lt (lt_min hδpos hε2)
  have hkδ : ((k : ℝ) + 1)⁻¹ < δ := lt_of_lt_of_le hk (min_le_left _ _)
  have hkε : ((k : ℝ) + 1)⁻¹ < ε2 := lt_of_lt_of_le hk (min_le_right _ _)
  obtain ⟨q, r, hqdist, hrdist, hGle⟩ := h k
  have hqI : dist (ratTime q) u ≤ |(q : ℝ) - (u : ℝ)| := by
    have h := (LipschitzWith.projIcc (a := (0 : ℝ)) (b := (1 : ℝ)) zero_le_one).dist_le_mul
      (q : ℝ) (u : ℝ)
    have hu : Set.projIcc 0 1 zero_le_one (u : ℝ) = u :=
      Set.projIcc_of_mem zero_le_one u.2
    simpa [ratTime, hu, Real.dist_eq, one_mul] using h
  have hrI : dist (ratTime r) b ≤ |(r : ℝ) - (b : ℝ)| := by
    have h := (LipschitzWith.projIcc (a := (0 : ℝ)) (b := (1 : ℝ)) zero_le_one).dist_le_mul
      (r : ℝ) (b : ℝ)
    have hb : Set.projIcc 0 1 zero_le_one (b : ℝ) = b :=
      Set.projIcc_of_mem zero_le_one b.2
    simpa [ratTime, hb, Real.dist_eq, one_mul] using h
  have hprod : dist (ratTime q, ratTime r) (u, b) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (lt_of_le_of_lt hqI (lt_trans hqdist hkδ))
      (lt_of_le_of_lt hrI (lt_trans hrdist hkδ))
  have hclose := hδ hprod
  rw [Real.dist_eq, abs_lt] at hclose
  have hEq : pathLoopDist 1 f (ratTime q) (ratTime r) = loopDistMeasRat q r f :=
    (loopDistMeasRat_eq q r hf).symm
  rw [hEq] at hclose
  have hpl : pathLoopDist 1 f (u, b).1 (u, b).2 = pathLoopDist 1 f u b := rfl
  have hε2ε : ε2 = ε / 2 := rfl
  linarith [hclose.1, hpl, hGle, hkε, hε2ε]

private abbrev SpEnv := (D 1 ℝ × C(I, ℝ)) × I
private abbrev SpPairData := SpEnv × I × I × I

private def PairPredRat (f : D 1 ℝ) (z : C(I, ℝ)) (u a b j : I) (δ : ℝ) (n : ℕ) : Prop :=
  NoNegJump f ∧ a ≤ u ∧ u ≤ b ∧ (SamePointRat f a b ∨ SameLoopRat f j a b) ∧
    z a ≤ z u - sp_radius n ∧ z b ≤ z u - sp_radius n ∧
    LoopDistRatLe f u a ((sp_radius n) ^ (2 * (1 - δ))) ∧
    LoopDistRatLe f u b ((sp_radius n) ^ (2 * (1 - δ)))

private def DyadicGoodRat (f : D 1 ℝ) (z : C(I, ℝ)) (u : I) (δ : ℝ) (n : ℕ) : Prop :=
  ∃ a b j : I, PairPredRat f z u a b j δ n

private lemma sp_dyadicGood_iff_rat {f : D 1 ℝ} (hreg : RegularExcursion f)
    {z : C(I, ℝ)} {u : I} {δ : ℝ} {n : ℕ} :
    DyadicGood f z u δ n ↔ DyadicGoodRat f z u δ n := by
  constructor
  · rintro ⟨a, b, hsep, hza, hzb, hdista, hdistb⟩
    rcases hsep with ⟨hau, hub, hsp⟩
    have hno : NoNegJump f := fun t => hreg.leftLim_le t
    have hrat_a := sp_loopDistRatLe_of_le hno hdista
    have hrat_b := sp_loopDistRatLe_of_le hno hdistb
    rcases hsp with hpoint | hloop
    · refine ⟨a, b, 0, hno, hau, hub, Or.inl ?_, hza, hzb, hrat_a, hrat_b⟩
      exact sp_samePointRat_of_samePoint hreg hpoint
    · obtain ⟨j, hj⟩ := sp_exists_sameLoopRat_of_sameLoop hloop
      refine ⟨a, b, j, hno, hau, hub, Or.inr hj, hza, hzb, hrat_a, hrat_b⟩
  · rintro ⟨a, b, j, hno, hau, hub, hsp, hza, hzb, hdista, hdistb⟩
    refine ⟨a, b, ⟨hau, hub, ?_⟩, hza, hzb,
      sp_le_of_loopDistRatLe hno hdista, sp_le_of_loopDistRatLe hno hdistb⟩
    rcases hsp with hpoint | hloop
    · exact Or.inl (sp_samePoint_of_samePointRat hpoint)
    · exact Or.inr (sp_sameLoop_of_sameLoopRat hloop)

private lemma IsBridgeLaw.ae_ae_localGood_vervaatD (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, ∀ᵐ u : I, LocalGood (vervaatD f) u := by
  have hmin := hQ.ae_ae_localMinBoth hT hX hint
  have hzero := hQ.ae_zero hX
  have hterm := hQ.terminal
  filter_upwards [hmin, hzero, hterm] with f hminf hf0 hf1
  set m := vervaatTime f
  have hsingle : ∀ a : I, ∀ᵐ v : I, v ≠ a := by
    intro a
    rw [ae_iff]
    simp
  have hv : ∀ᵐ v : I, LocalMinBoth f v ∧ v ≠ 0 ∧ v ≠ 1 ∧ v ≠ m := by
    filter_upwards [hminf, hsingle 0, hsingle 1, hsingle m] with v hvm hv0 hv1 hvmm
    exact ⟨hvm, hv0, hv1, hvmm⟩
  have hrot := ae_forall_rotate hv m
  have hcont := ae_leftLim_eq (vervaatD f)
  have hpre : ∀ u : I, ∃ v : I, (v : ℝ) = (m : ℝ) + (u : ℝ) ∨
      (v : ℝ) = (m : ℝ) + (u : ℝ) - 1 := by
    intro u
    rcases le_total ((m : ℝ) + (u : ℝ)) 1 with hle | hgt
    · refine ⟨⟨(m : ℝ) + (u : ℝ), ⟨by linarith [m.2.1, u.2.1], hle⟩⟩, Or.inl rfl⟩
    · refine ⟨⟨(m : ℝ) + (u : ℝ) - 1,
        ⟨by linarith [hgt], by linarith [m.2.2, u.2.2]⟩⟩, Or.inr rfl⟩
  filter_upwards [hrot, hcont] with u hrotu hcontu
  obtain ⟨v, hvpre⟩ := hpre u
  have hp := hrotu v hvpre
  exact sp_localGood_of_bridge_local hf0 hf1 hvpre hp.2.1 hp.2.2.1 hp.2.2.2 hp.1 hcontu

private lemma sp_actual_of_rat {f : D 1 ℝ} {z : C(I, ℝ)} {u : I} {δ : ℝ} {n : ℕ}
    (h : DyadicGoodRat f z u δ n) : DyadicGood f z u δ n := by
  rcases h with ⟨a, b, j, hno, hau, hub, hsp, hza, hzb, hdista, hdistb⟩
  refine ⟨a, b, ⟨hau, hub, ?_⟩, hza, hzb,
    sp_le_of_loopDistRatLe hno hdista, sp_le_of_loopDistRatLe hno hdistb⟩
  rcases hsp with hpoint | hloop
  · exact Or.inl (sp_samePoint_of_samePointRat hpoint)
  · exact Or.inr (sp_sameLoop_of_sameLoopRat hloop)

private lemma sp_measurable_leftLim_eval₂_D1 :
    Measurable (fun p : D 1 ℝ × I => Function.leftLim p.1 p.2) := by
  let s : ℕ → D 1 ℝ × I → I := fun n p =>
    ⟨max 0 ((p.2 : ℝ) - (n + 1 : ℝ)⁻¹), by
      constructor
      · exact le_max_left _ _
      · refine max_le zero_le_one ?_
        have hnonneg : 0 ≤ (n + 1 : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
        linarith [p.2.2.2, hnonneg]⟩
  have hs_meas (n : ℕ) : Measurable (s n) := by
    apply Measurable.subtype_mk
    have hv : Measurable (fun p : D 1 ℝ × I => (p.2 : ℝ)) :=
      measurable_subtype_coe.comp measurable_snd
    exact measurable_const.max (hv.sub_const ((n + 1 : ℝ)⁻¹))
  have htendsto : ∀ p : D 1 ℝ × I,
      Tendsto (fun n => p.1 (s n p)) atTop (𝓝 (Function.leftLim p.1 p.2)) := by
    intro p
    by_cases hp0 : (p.2 : ℝ) = 0
    · have hbot : IsBot p.2 := by
        intro u
        change (p.2 : ℝ) ≤ (u : ℝ)
        rw [hp0]
        exact u.2.1
      have hval0 : ∀ n, s n p = 0 := by
        intro n
        apply Subtype.ext
        change max 0 ((p.2 : ℝ) - (n + 1 : ℝ)⁻¹) = 0
        rw [hp0]
        have hnonneg : 0 ≤ (n + 1 : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
        rw [zero_sub, max_eq_left (neg_nonpos.mpr hnonneg)]
      have hleft : Function.leftLim p.1 p.2 = p.1 p.2 := leftLim_eq_of_isBot hbot
      have hzero : (0 : I) = p.2 := Subtype.ext hp0.symm
      rw [hleft, ← hzero]
      simp [hval0]
    · have hp_pos : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.2.1 (Ne.symm hp0)
      have hc : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
        have hn : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop := by
          simpa using tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
        exact tendsto_inv_atTop_zero.comp hn
      have hsub : Tendsto (fun n : ℕ => (p.2 : ℝ) - (n + 1 : ℝ)⁻¹) atTop (𝓝 (p.2 : ℝ)) := by
        have hconst : Tendsto (fun _ : ℕ => (p.2 : ℝ)) atTop (𝓝 (p.2 : ℝ)) := tendsto_const_nhds
        simpa using hconst.sub hc
      have hval : Tendsto (fun n : ℕ => max 0 ((p.2 : ℝ) - (n + 1 : ℝ)⁻¹)) atTop
          (𝓝 (p.2 : ℝ)) := by
        have hcont : Continuous (fun x : ℝ => max 0 x) :=
          continuous_const.max continuous_id
        simpa [Function.comp_def, max_eq_right p.2.2.1] using (hcont.tendsto (p.2 : ℝ)).comp hsub
      have hs_tendsto : Tendsto (fun n => s n p) atTop (𝓝 p.2) :=
        tendsto_subtype_rng.mpr hval
      have hs_lt : ∀ᶠ n : ℕ in atTop, s n p < p.2 := by
        have hlt : ∀ᶠ n : ℕ in atTop, (n + 1 : ℝ)⁻¹ < (p.2 : ℝ) :=
          hc.eventually (Iio_mem_nhds hp_pos)
        filter_upwards [hlt] with n hn
        apply Subtype.coe_lt_coe.mpr
        change max 0 ((p.2 : ℝ) - (n + 1 : ℝ)⁻¹) < (p.2 : ℝ)
        have hpos : 0 < (p.2 : ℝ) - (n + 1 : ℝ)⁻¹ := sub_pos.mpr hn
        rw [max_eq_right hpos.le]
        have hinv : 0 < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
        linarith
      have hlim := (p.1.2.tendsto_nhdsLT_leftLim p.2).comp
        (tendsto_nhdsWithin_iff.mpr ⟨hs_tendsto, hs_lt⟩)
      exact hlim
  have hmeas_seq (n : ℕ) : Measurable (fun p : D 1 ℝ × I => p.1 (s n p)) := by
    have hpair : Measurable (fun p : D 1 ℝ × I => (p.1, s n p)) :=
      measurable_fst.prodMk (hs_meas n)
    exact (BGW.Skorokhod.measurable_eval₂ (T := (1 : ℝ)) (E := ℝ)).comp hpair
  exact measurable_of_tendsto_metrizable hmeas_seq (tendsto_pi_nhds.mpr htendsto)

private lemma sp_measurable_eval_f_at {X : Type*} [MeasurableSpace X]
    {F : X → D 1 ℝ} {A : X → I} (hF : Measurable F) (hA : Measurable A) :
    Measurable (fun x : X => F x (A x)) :=
  (BGW.Skorokhod.measurable_eval₂ (T := (1 : ℝ)) (E := ℝ)).comp (hF.prodMk hA)

private lemma sp_measurable_leftLim_at {X : Type*} [MeasurableSpace X]
    {F : X → D 1 ℝ} {A : X → I} (hF : Measurable F) (hA : Measurable A) :
    Measurable (fun x : X => Function.leftLim (F x) (A x)) :=
  sp_measurable_leftLim_eval₂_D1.comp (hF.prodMk hA)

private lemma sp_measurable_z_at {X : Type*} [MeasurableSpace X]
    {Z : X → C(I, ℝ)} {A : X → I} (hZ : Measurable Z) (hA : Measurable A) :
    Measurable (fun x : X => Z x (A x)) :=
  continuous_eval.measurable.comp (hZ.prodMk hA)

private lemma sp_measurable_f_pair : Measurable (fun p : SpPairData => p.1.1.1) :=
  measurable_fst.comp (measurable_fst.comp measurable_fst)

private lemma sp_measurable_z_pair : Measurable (fun p : SpPairData => p.1.1.2) :=
  measurable_snd.comp (measurable_fst.comp measurable_fst)

private lemma sp_measurable_u_pair : Measurable (fun p : SpPairData => p.1.2) :=
  measurable_snd.comp measurable_fst

private lemma sp_measurable_a_pair : Measurable (fun p : SpPairData => p.2.1) :=
  measurable_fst.comp measurable_snd

private lemma sp_measurable_b_pair : Measurable (fun p : SpPairData => p.2.2.1) :=
  measurable_fst.comp (measurable_snd.comp measurable_snd)

private lemma sp_measurable_j_pair : Measurable (fun p : SpPairData => p.2.2.2) :=
  measurable_snd.comp (measurable_snd.comp measurable_snd)

private lemma sp_measurable_f_env : Measurable (fun e : SpEnv => e.1.1) :=
  measurable_fst.comp measurable_fst

private lemma sp_measurable_z_env : Measurable (fun e : SpEnv => e.1.2) :=
  measurable_snd.comp measurable_fst

private lemma sp_measurable_u_env : Measurable (fun e : SpEnv => e.2) := measurable_snd

private lemma measurableSet_samePointRat_pair :
    MeasurableSet {p : SpPairData | SamePointRat p.1.1.1 p.2.1 p.2.2.1} := by
  classical
  have hf := sp_measurable_f_pair
  have hfa : Measurable (fun p : SpPairData => p.1.1.1 p.2.1) :=
    sp_measurable_eval_f_at hf sp_measurable_a_pair
  have hfb : Measurable (fun p : SpPairData => p.1.1.1 p.2.2.1) :=
    sp_measurable_eval_f_at hf sp_measurable_b_pair
  have hla : Measurable (fun p : SpPairData => Function.leftLim p.1.1.1 p.2.1) :=
    sp_measurable_leftLim_at hf sp_measurable_a_pair
  have haR : Measurable (fun p : SpPairData => (p.2.1 : ℝ)) :=
    measurable_subtype_coe.comp sp_measurable_a_pair
  have hbR : Measurable (fun p : SpPairData => (p.2.2.1 : ℝ)) :=
    measurable_subtype_coe.comp sp_measurable_b_pair
  have hrat (q : ℚ) : Measurable (fun p : SpPairData => p.1.1.1 (ratTime q)) :=
    sp_measurable_eval_f_at hf measurable_const
  have hpart1 : MeasurableSet {p : SpPairData |
      p.1.1.1 p.2.1 = p.1.1.1 p.2.2.1 ∧
        ∀ q : ℚ, (p.2.1 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ (p.2.2.1 : ℝ) →
          p.1.1.1 p.2.1 ≤ p.1.1.1 (ratTime q)} := by
    have heq : MeasurableSet {p : SpPairData | p.1.1.1 p.2.1 = p.1.1.1 p.2.2.1} :=
      measurableSet_eq_fun hfa hfb
    have hall : MeasurableSet {p : SpPairData |
        ∀ q : ℚ, (p.2.1 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ (p.2.2.1 : ℝ) →
          p.1.1.1 p.2.1 ≤ p.1.1.1 (ratTime q)} := by
      rw [show {p : SpPairData | ∀ q : ℚ, (p.2.1 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ (p.2.2.1 : ℝ) →
          p.1.1.1 p.2.1 ≤ p.1.1.1 (ratTime q)} =
          ⋂ q : ℚ, {p : SpPairData | ((p.2.1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.2.2.1 : ℝ)) →
            p.1.1.1 p.2.1 ≤ p.1.1.1 (ratTime q)} by
        ext p; simp]
      apply MeasurableSet.iInter
      intro q
      have hA : MeasurableSet {p : SpPairData |
          (p.2.1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.2.2.1 : ℝ)} :=
        (measurableSet_le haR measurable_const).inter
          (measurableSet_le measurable_const hbR)
      have hB : MeasurableSet {p : SpPairData |
          p.1.1.1 p.2.1 ≤ p.1.1.1 (ratTime q)} := measurableSet_le hfa (hrat q)
      rw [show {p : SpPairData | ((p.2.1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.2.2.1 : ℝ)) →
          p.1.1.1 p.2.1 ≤ p.1.1.1 (ratTime q)} =
          {p : SpPairData | (p.2.1 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (p.2.2.1 : ℝ)}ᶜ ∪
            {p : SpPairData | p.1.1.1 p.2.1 ≤ p.1.1.1 (ratTime q)} by
        ext p; simp [imp_iff_not_or]]
      exact hA.compl.union hB
    exact heq.inter hall
  have hpart2 : MeasurableSet {p : SpPairData |
      Function.leftLim p.1.1.1 p.2.1 < p.1.1.1 p.2.1 ∧ p.2.1 < p.2.2.1 ∧
        p.1.1.1 p.2.2.1 = Function.leftLim p.1.1.1 p.2.1 ∧
        ∀ s : ℚ, (p.2.1 : ℝ) ≤ (s : ℝ) → (s : ℝ) < (p.2.2.1 : ℝ) →
          ∃ n : ℕ, 0 < n ∧ ∀ r : ℚ, (p.2.1 : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ (s : ℝ) →
            Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤ p.1.1.1 (ratTime r)} := by
    have h1 : MeasurableSet {p : SpPairData |
        Function.leftLim p.1.1.1 p.2.1 < p.1.1.1 p.2.1} := measurableSet_lt hla hfa
    have h2 : MeasurableSet {p : SpPairData | p.2.1 < p.2.2.1} :=
      measurableSet_lt sp_measurable_a_pair sp_measurable_b_pair
    have h3 : MeasurableSet {p : SpPairData |
        p.1.1.1 p.2.2.1 = Function.leftLim p.1.1.1 p.2.1} := measurableSet_eq_fun hfb hla
    have h4 : MeasurableSet {p : SpPairData |
        ∀ s : ℚ, (p.2.1 : ℝ) ≤ (s : ℝ) → (s : ℝ) < (p.2.2.1 : ℝ) →
          ∃ n : ℕ, 0 < n ∧ ∀ r : ℚ, (p.2.1 : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ (s : ℝ) →
            Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤ p.1.1.1 (ratTime r)} := by
      rw [show {p : SpPairData | ∀ s : ℚ, (p.2.1 : ℝ) ≤ (s : ℝ) → (s : ℝ) < (p.2.2.1 : ℝ) →
          ∃ n : ℕ, 0 < n ∧ ∀ r : ℚ, (p.2.1 : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ (s : ℝ) →
            Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤ p.1.1.1 (ratTime r)} =
          ⋂ s : ℚ, {p : SpPairData | ((p.2.1 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) < (p.2.2.1 : ℝ)) →
            ∃ n : ℕ, 0 < n ∧ ∀ r : ℚ, (p.2.1 : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ (s : ℝ) →
              Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤ p.1.1.1 (ratTime r)} by
        ext p; simp]
      apply MeasurableSet.iInter
      intro s
      have hA : MeasurableSet {p : SpPairData |
          (p.2.1 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) < (p.2.2.1 : ℝ)} :=
        (measurableSet_le haR measurable_const).inter
          (measurableSet_lt measurable_const hbR)
      have hB : MeasurableSet {p : SpPairData |
          ∃ n : ℕ, 0 < n ∧ ∀ r : ℚ, (p.2.1 : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ (s : ℝ) →
            Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤ p.1.1.1 (ratTime r)} := by
        have hinner : ∀ n : ℕ, MeasurableSet {p : SpPairData |
            ∀ r : ℚ, (p.2.1 : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ (s : ℝ) →
              Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤ p.1.1.1 (ratTime r)} := by
          intro n
          rw [show {p : SpPairData | ∀ r : ℚ, (p.2.1 : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ (s : ℝ) →
              Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤ p.1.1.1 (ratTime r)} =
              ⋂ r : ℚ, {p : SpPairData | ((p.2.1 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (s : ℝ)) →
                Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤ p.1.1.1 (ratTime r)} by
            ext p; simp]
          apply MeasurableSet.iInter
          intro r
          have hAr : MeasurableSet {p : SpPairData |
              (p.2.1 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (s : ℝ)} :=
            (measurableSet_le haR measurable_const).inter
              (MeasurableSet.const ((r : ℝ) ≤ (s : ℝ)) : MeasurableSet {p : SpPairData | (r : ℝ) ≤ (s : ℝ)})
          have hBr : MeasurableSet {p : SpPairData |
              Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤ p.1.1.1 (ratTime r)} :=
            measurableSet_le (hla.add measurable_const) (hrat r)
          rw [show {p : SpPairData | ((p.2.1 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (s : ℝ)) →
              Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤ p.1.1.1 (ratTime r)} =
              {p : SpPairData | (p.2.1 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (s : ℝ)}ᶜ ∪
                {p : SpPairData | Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤
                  p.1.1.1 (ratTime r)} by
            ext p; simp [imp_iff_not_or]]
          exact hAr.compl.union hBr
        rw [show {p : SpPairData | ∃ n : ℕ, 0 < n ∧ ∀ r : ℚ, (p.2.1 : ℝ) ≤ (r : ℝ) →
            (r : ℝ) ≤ (s : ℝ) → Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤
              p.1.1.1 (ratTime r)} =
            ⋃ n : ℕ, ({p : SpPairData | 0 < n} ∩ {p : SpPairData |
              ∀ r : ℚ, (p.2.1 : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ (s : ℝ) →
                Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤ p.1.1.1 (ratTime r)}) by
          ext p; simp]
        apply MeasurableSet.iUnion
        intro n
        exact MeasurableSet.const (0 < n) |>.inter (hinner n)
      rw [show {p : SpPairData | ((p.2.1 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) < (p.2.2.1 : ℝ)) →
          ∃ n : ℕ, 0 < n ∧ ∀ r : ℚ, (p.2.1 : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ (s : ℝ) →
            Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤ p.1.1.1 (ratTime r)} =
          {p : SpPairData | (p.2.1 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) < (p.2.2.1 : ℝ)}ᶜ ∪
            {p : SpPairData | ∃ n : ℕ, 0 < n ∧ ∀ r : ℚ, (p.2.1 : ℝ) ≤ (r : ℝ) →
              (r : ℝ) ≤ (s : ℝ) → Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤
                p.1.1.1 (ratTime r)} by
        ext p; simp [imp_iff_not_or]]
      exact hA.compl.union hB
    exact h1.inter (h2.inter (h3.inter h4))
  rw [show {p : SpPairData | SamePointRat p.1.1.1 p.2.1 p.2.2.1} =
      {p : SpPairData | p.1.1.1 p.2.1 = p.1.1.1 p.2.2.1 ∧
        ∀ q : ℚ, (p.2.1 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ (p.2.2.1 : ℝ) →
          p.1.1.1 p.2.1 ≤ p.1.1.1 (ratTime q)} ∪
      {p : SpPairData | Function.leftLim p.1.1.1 p.2.1 < p.1.1.1 p.2.1 ∧ p.2.1 < p.2.2.1 ∧
        p.1.1.1 p.2.2.1 = Function.leftLim p.1.1.1 p.2.1 ∧
        ∀ s : ℚ, (p.2.1 : ℝ) ≤ (s : ℝ) → (s : ℝ) < (p.2.2.1 : ℝ) →
          ∃ n : ℕ, 0 < n ∧ ∀ r : ℚ, (p.2.1 : ℝ) ≤ (r : ℝ) → (r : ℝ) ≤ (s : ℝ) →
            Function.leftLim p.1.1.1 p.2.1 + (n : ℝ)⁻¹ ≤ p.1.1.1 (ratTime r)} by
    ext p; simp [SamePointRat]]
  exact hpart1.union hpart2

private lemma measurableSet_sameLoopRat_pair :
    MeasurableSet {p : SpPairData | SameLoopRat p.1.1.1 p.2.2.2 p.2.1 p.2.2.1} := by
  classical
  have hf := sp_measurable_f_pair
  have hlj : Measurable (fun p : SpPairData => Function.leftLim p.1.1.1 p.2.2.2) :=
    sp_measurable_leftLim_at hf sp_measurable_j_pair
  have hla : Measurable (fun p : SpPairData => Function.leftLim p.1.1.1 p.2.1) :=
    sp_measurable_leftLim_at hf sp_measurable_a_pair
  have hlb : Measurable (fun p : SpPairData => Function.leftLim p.1.1.1 p.2.2.1) :=
    sp_measurable_leftLim_at hf sp_measurable_b_pair
  have hfj : Measurable (fun p : SpPairData => p.1.1.1 p.2.2.2) :=
    sp_measurable_eval_f_at hf sp_measurable_j_pair
  have haR : Measurable (fun p : SpPairData => (p.2.1 : ℝ)) :=
    measurable_subtype_coe.comp sp_measurable_a_pair
  have hbR : Measurable (fun p : SpPairData => (p.2.2.1 : ℝ)) :=
    measurable_subtype_coe.comp sp_measurable_b_pair
  have hjR : Measurable (fun p : SpPairData => (p.2.2.2 : ℝ)) :=
    measurable_subtype_coe.comp sp_measurable_j_pair
  have hrat (q : ℚ) : Measurable (fun p : SpPairData => p.1.1.1 (ratTime q)) :=
    sp_measurable_eval_f_at hf measurable_const
  have huniv : ∀ (up : SpPairData → I) (hup : Measurable up) (c : SpPairData → ℝ) (hc : Measurable c),
      MeasurableSet {p : SpPairData | ∀ q : ℚ, (p.2.2.2 : ℝ) ≤ (q : ℝ) → (q : ℝ) < (up p : ℝ) →
        c p ≤ p.1.1.1 (ratTime q)} := by
    intro up hup c hc
    rw [show {p : SpPairData | ∀ q : ℚ, (p.2.2.2 : ℝ) ≤ (q : ℝ) → (q : ℝ) < (up p : ℝ) →
        c p ≤ p.1.1.1 (ratTime q)} =
        ⋂ q : ℚ, {p : SpPairData | ((p.2.2.2 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < (up p : ℝ)) →
          c p ≤ p.1.1.1 (ratTime q)} by
      ext p; simp]
    apply MeasurableSet.iInter
    intro q
    have hupR : Measurable (fun p : SpPairData => (up p : ℝ)) :=
      measurable_subtype_coe.comp hup
    have hA : MeasurableSet {p : SpPairData |
        (p.2.2.2 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < (up p : ℝ)} :=
      (measurableSet_le hjR measurable_const).inter
        (measurableSet_lt measurable_const hupR)
    have hB : MeasurableSet {p : SpPairData | c p ≤ p.1.1.1 (ratTime q)} :=
      measurableSet_le hc (hrat q)
    rw [show {p : SpPairData | ((p.2.2.2 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < (up p : ℝ)) →
        c p ≤ p.1.1.1 (ratTime q)} =
        {p : SpPairData | (p.2.2.2 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < (up p : ℝ)}ᶜ ∪
          {p : SpPairData | c p ≤ p.1.1.1 (ratTime q)} by
      ext p; simp [imp_iff_not_or]]
    exact hA.compl.union hB
  have h1 : MeasurableSet {p : SpPairData | p.2.2.2 < p.2.1} :=
    measurableSet_lt sp_measurable_j_pair sp_measurable_a_pair
  have h2 : MeasurableSet {p : SpPairData | Function.leftLim p.1.1.1 p.2.1 < p.1.1.1 p.2.2.2} :=
    measurableSet_lt hla hfj
  have h3 : MeasurableSet {p : SpPairData |
      Function.leftLim p.1.1.1 p.2.2.1 < Function.leftLim p.1.1.1 p.2.1} :=
    measurableSet_lt hlb hla
  have h4 : MeasurableSet {p : SpPairData |
      Function.leftLim p.1.1.1 p.2.2.2 < Function.leftLim p.1.1.1 p.2.2.1} :=
    measurableSet_lt hlj hlb
  have h5 := huniv (fun p => p.2.1) sp_measurable_a_pair
    (fun p => Function.leftLim p.1.1.1 p.2.1) hla
  have h6 := huniv (fun p => p.2.2.1) sp_measurable_b_pair
    (fun p => Function.leftLim p.1.1.1 p.2.2.1) hlb
  rw [show {p : SpPairData | SameLoopRat p.1.1.1 p.2.2.2 p.2.1 p.2.2.1} =
      {p | p.2.2.2 < p.2.1} ∩ {p | Function.leftLim p.1.1.1 p.2.1 < p.1.1.1 p.2.2.2} ∩
      {p | Function.leftLim p.1.1.1 p.2.2.1 < Function.leftLim p.1.1.1 p.2.1} ∩
      {p | Function.leftLim p.1.1.1 p.2.2.2 < Function.leftLim p.1.1.1 p.2.2.1} ∩
      {p | ∀ q : ℚ, (p.2.2.2 : ℝ) ≤ (q : ℝ) → (q : ℝ) < (p.2.1 : ℝ) →
        Function.leftLim p.1.1.1 p.2.1 ≤ p.1.1.1 (ratTime q)} ∩
      {p | ∀ q : ℚ, (p.2.2.2 : ℝ) ≤ (q : ℝ) → (q : ℝ) < (p.2.2.1 : ℝ) →
        Function.leftLim p.1.1.1 p.2.2.1 ≤ p.1.1.1 (ratTime q)} by
    ext p; simp [SameLoopRat, and_assoc]]
  exact (((((h1.inter h2).inter h3).inter h4).inter h5).inter h6)

private lemma sp_measurable_abs_const_sub {f : SpPairData → ℝ} (hf : Measurable f)
    (c : ℝ) : Measurable (fun p : SpPairData => |c - f p|) :=
  continuous_abs.measurable.comp (measurable_const.sub hf)

private lemma measurableSet_loopDistRatLe_pair (c : ℝ) :
    MeasurableSet {p : SpPairData | LoopDistRatLe p.1.1.1 p.1.2 p.2.2.1 c} := by
  classical
  have hf := sp_measurable_f_pair
  have huR : Measurable (fun p : SpPairData => (p.1.2 : ℝ)) :=
    measurable_subtype_coe.comp sp_measurable_u_pair
  have hbR : Measurable (fun p : SpPairData => (p.2.2.1 : ℝ)) :=
    measurable_subtype_coe.comp sp_measurable_b_pair
  have hset : {p : SpPairData | LoopDistRatLe p.1.1.1 p.1.2 p.2.2.1 c} =
      ⋂ k : ℕ, ⋃ q : ℚ, ⋃ r : ℚ, {p : SpPairData |
        |(q : ℝ) - (p.1.2 : ℝ)| < ((k : ℝ) + 1)⁻¹ ∧
        |(r : ℝ) - (p.2.2.1 : ℝ)| < ((k : ℝ) + 1)⁻¹ ∧
        loopDistMeasRat q r p.1.1.1 ≤ c + ((k : ℝ) + 1)⁻¹} := by
    ext p
    simp only [LoopDistRatLe, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [hset]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro r
  have h1 : MeasurableSet {p : SpPairData |
      |(q : ℝ) - (p.1.2 : ℝ)| < ((k : ℝ) + 1)⁻¹} :=
    measurableSet_lt (sp_measurable_abs_const_sub huR (q : ℝ)) measurable_const
  have h2 : MeasurableSet {p : SpPairData |
      |(r : ℝ) - (p.2.2.1 : ℝ)| < ((k : ℝ) + 1)⁻¹} :=
    measurableSet_lt (sp_measurable_abs_const_sub hbR (r : ℝ)) measurable_const
  have h3 : MeasurableSet {p : SpPairData |
      loopDistMeasRat q r p.1.1.1 ≤ c + ((k : ℝ) + 1)⁻¹} :=
    measurableSet_le ((measurable_loopDistMeasRat q r).comp hf) measurable_const
  exact h1.inter (h2.inter h3)

private lemma measurableSet_loopDistRatLe_pair_a (c : ℝ) :
    MeasurableSet {p : SpPairData | LoopDistRatLe p.1.1.1 p.1.2 p.2.1 c} := by
  classical
  have hf := sp_measurable_f_pair
  have huR : Measurable (fun p : SpPairData => (p.1.2 : ℝ)) :=
    measurable_subtype_coe.comp sp_measurable_u_pair
  have haR : Measurable (fun p : SpPairData => (p.2.1 : ℝ)) :=
    measurable_subtype_coe.comp sp_measurable_a_pair
  have hset : {p : SpPairData | LoopDistRatLe p.1.1.1 p.1.2 p.2.1 c} =
      ⋂ k : ℕ, ⋃ q : ℚ, ⋃ r : ℚ, {p : SpPairData |
        |(q : ℝ) - (p.1.2 : ℝ)| < ((k : ℝ) + 1)⁻¹ ∧
        |(r : ℝ) - (p.2.1 : ℝ)| < ((k : ℝ) + 1)⁻¹ ∧
        loopDistMeasRat q r p.1.1.1 ≤ c + ((k : ℝ) + 1)⁻¹} := by
    ext p
    simp only [LoopDistRatLe, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [hset]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro r
  have h1 : MeasurableSet {p : SpPairData |
      |(q : ℝ) - (p.1.2 : ℝ)| < ((k : ℝ) + 1)⁻¹} :=
    measurableSet_lt (sp_measurable_abs_const_sub huR (q : ℝ)) measurable_const
  have h2 : MeasurableSet {p : SpPairData |
      |(r : ℝ) - (p.2.1 : ℝ)| < ((k : ℝ) + 1)⁻¹} :=
    measurableSet_lt (sp_measurable_abs_const_sub haR (r : ℝ)) measurable_const
  have h3 : MeasurableSet {p : SpPairData |
      loopDistMeasRat q r p.1.1.1 ≤ c + ((k : ℝ) + 1)⁻¹} :=
    measurableSet_le ((measurable_loopDistMeasRat q r).comp hf) measurable_const
  exact h1.inter (h2.inter h3)

private lemma measurableSet_pairPredRat (δ : ℝ) (n : ℕ) :
    MeasurableSet {p : SpPairData |
      PairPredRat p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2 δ n} := by
  classical
  have hf := sp_measurable_f_pair
  have hz := sp_measurable_z_pair
  have hno : MeasurableSet {p : SpPairData | NoNegJump p.1.1.1} :=
    measurableSet_noNegJump.preimage hf
  have h1 : MeasurableSet {p : SpPairData | p.2.1 ≤ p.1.2} :=
    measurableSet_le sp_measurable_a_pair sp_measurable_u_pair
  have h2 : MeasurableSet {p : SpPairData | p.1.2 ≤ p.2.2.1} :=
    measurableSet_le sp_measurable_u_pair sp_measurable_b_pair
  have hsp : MeasurableSet {p : SpPairData |
      SamePointRat p.1.1.1 p.2.1 p.2.2.1 ∨ SameLoopRat p.1.1.1 p.2.2.2 p.2.1 p.2.2.1} :=
    measurableSet_samePointRat_pair.union measurableSet_sameLoopRat_pair
  have hza : Measurable (fun p : SpPairData => p.1.1.2 p.2.1) :=
    sp_measurable_z_at hz sp_measurable_a_pair
  have hzb : Measurable (fun p : SpPairData => p.1.1.2 p.2.2.1) :=
    sp_measurable_z_at hz sp_measurable_b_pair
  have hzu : Measurable (fun p : SpPairData => p.1.1.2 p.1.2) :=
    sp_measurable_z_at hz sp_measurable_u_pair
  have h3 : MeasurableSet {p : SpPairData |
      p.1.1.2 p.2.1 ≤ p.1.1.2 p.1.2 - sp_radius n} :=
    measurableSet_le hza (hzu.sub measurable_const)
  have h4 : MeasurableSet {p : SpPairData |
      p.1.1.2 p.2.2.1 ≤ p.1.1.2 p.1.2 - sp_radius n} :=
    measurableSet_le hzb (hzu.sub measurable_const)
  have h5a := measurableSet_loopDistRatLe_pair_a ((sp_radius n) ^ (2 * (1 - δ)))
  have h5b := measurableSet_loopDistRatLe_pair ((sp_radius n) ^ (2 * (1 - δ)))
  rw [show {p : SpPairData |
      PairPredRat p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2 δ n} =
      {p | NoNegJump p.1.1.1} ∩ {p | p.2.1 ≤ p.1.2} ∩ {p | p.1.2 ≤ p.2.2.1} ∩
      {p | SamePointRat p.1.1.1 p.2.1 p.2.2.1 ∨ SameLoopRat p.1.1.1 p.2.2.2 p.2.1 p.2.2.1} ∩
      {p | p.1.1.2 p.2.1 ≤ p.1.1.2 p.1.2 - sp_radius n} ∩
      {p | p.1.1.2 p.2.2.1 ≤ p.1.1.2 p.1.2 - sp_radius n} ∩
      {p | LoopDistRatLe p.1.1.1 p.1.2 p.2.1 ((sp_radius n) ^ (2 * (1 - δ)))} ∩
      {p | LoopDistRatLe p.1.1.1 p.1.2 p.2.2.1 ((sp_radius n) ^ (2 * (1 - δ)))} by
    ext p; simp [PairPredRat, and_assoc]]
  exact (((((((hno.inter h1).inter h2).inter hsp).inter h3).inter h4).inter h5a).inter h5b)

private lemma analyticSet_dyadicGoodRat (δ : ℝ) (n : ℕ) :
    AnalyticSet {e : SpEnv | DyadicGoodRat e.1.1 e.1.2 e.2 δ n} := by
  have : PolishSpace (D 1 ℝ) := BGW.Skorokhod.polishSpace_D
  have : PolishSpace (C(I, ℝ)) := inferInstance
  have hBorel := measurableSet_pairPredRat δ n
  have himg : Prod.fst '' {p : SpPairData |
      PairPredRat p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2 δ n} =
      {e : SpEnv | DyadicGoodRat e.1.1 e.1.2 e.2 δ n} := by
    ext e
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2.1, p.2.2.1, p.2.2.2, hp⟩
    · rintro ⟨a, b, j, h⟩
      exact ⟨⟨e, ⟨a, ⟨b, j⟩⟩⟩, h, rfl⟩
  rw [← himg]
  exact hBorel.analyticSet.image_of_continuous continuous_fst

private def DGood (e : SpEnv) : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    DyadicGoodRat e.1.1 e.1.2 e.2 (1 / ((k : ℝ) + 2)) n

private lemma analyticSet_DGood : AnalyticSet {e : SpEnv | DGood e} := by
  classical
  let P : ℕ → ℕ → Set SpEnv := fun k n =>
    {e : SpEnv | DyadicGoodRat e.1.1 e.1.2 e.2 (1 / ((k : ℝ) + 2)) n}
  have hP : ∀ k n, AnalyticSet (P k n) := fun k n => analyticSet_dyadicGoodRat _ n
  let T : ℕ → ℕ → ℕ → Set SpEnv := fun k N n =>
    if n < N then (Set.univ : Set SpEnv) else P k n
  have hT : ∀ k N n, AnalyticSet (T k N n) := by
    intro k N n
    dsimp only [T]
    split_ifs with h
    · exact (MeasurableSet.univ : MeasurableSet (Set.univ : Set SpEnv)).analyticSet
    · exact hP k n
  have hset : {e : SpEnv | DGood e} = ⋂ k, ⋃ N, ⋂ n, T k N n := by
    ext e
    simp only [DGood, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h k
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun n => ?_⟩
      dsimp only [T]
      split_ifs with hn
      · exact Set.mem_univ e
      · exact hN n (le_of_not_gt hn)
    · intro h k
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun n hn => ?_⟩
      have hnot : ¬ n < N := not_lt.mpr hn
      have hmemT : e ∈ T k N n := hN n
      dsimp only [T] at hmemT
      by_cases h : n < N
      · exact absurd h hnot
      · change e ∈ P k n
        simpa only [h, ↓reduceIte] using hmemT
  rw [hset]
  exact AnalyticSet.iInter fun k => AnalyticSet.iUnion fun N =>
    AnalyticSet.iInter fun n => hT k N n

private lemma measurableSet_localGood_env :
    MeasurableSet {e : SpEnv | LocalGood e.1.1 e.2} := by
  classical
  have hf := sp_measurable_f_env
  have hu := sp_measurable_u_env
  have huR : Measurable (fun e : SpEnv => (e.2 : ℝ)) := measurable_subtype_coe.comp hu
  have hfe : Measurable (fun e : SpEnv => e.1.1 e.2) := sp_measurable_eval_f_at hf hu
  have hle : Measurable (fun e : SpEnv => Function.leftLim e.1.1 e.2) :=
    sp_measurable_leftLim_at hf hu
  have hrat (q : ℚ) : Measurable (fun e : SpEnv => e.1.1 (ratTime q)) :=
    sp_measurable_eval_f_at hf measurable_const
  have hset : {e : SpEnv | LocalGood e.1.1 e.2} =
      {e : SpEnv | (0 : ℝ) < (e.2 : ℝ)} ∩ {e : SpEnv | (e.2 : ℝ) < 1} ∩
      {e : SpEnv | Function.leftLim e.1.1 e.2 = e.1.1 e.2} ∩
      ⋂ k : ℕ, {e : SpEnv | ∃ q r : ℚ,
        (e.2 : ℝ) - ((k : ℝ) + 1)⁻¹ < (q : ℝ) ∧ (q : ℝ) < (e.2 : ℝ) ∧
        (e.2 : ℝ) < (r : ℝ) ∧ (r : ℝ) < (e.2 : ℝ) + ((k : ℝ) + 1)⁻¹ ∧
        e.1.1 (ratTime q) < e.1.1 e.2 ∧ e.1.1 (ratTime r) < e.1.1 e.2} := by
    ext e; simp only [LocalGood, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; tauto
  rw [hset]
  have h0 : MeasurableSet {e : SpEnv | (0 : ℝ) < (e.2 : ℝ)} :=
    measurableSet_lt measurable_const huR
  have h1 : MeasurableSet {e : SpEnv | (e.2 : ℝ) < 1} :=
    measurableSet_lt huR measurable_const
  have h2 : MeasurableSet {e : SpEnv | Function.leftLim e.1.1 e.2 = e.1.1 e.2} :=
    measurableSet_eq_fun hle hfe
  have h3 : MeasurableSet (⋂ k : ℕ, {e : SpEnv | ∃ q r : ℚ,
        (e.2 : ℝ) - ((k : ℝ) + 1)⁻¹ < (q : ℝ) ∧ (q : ℝ) < (e.2 : ℝ) ∧
        (e.2 : ℝ) < (r : ℝ) ∧ (r : ℝ) < (e.2 : ℝ) + ((k : ℝ) + 1)⁻¹ ∧
        e.1.1 (ratTime q) < e.1.1 e.2 ∧ e.1.1 (ratTime r) < e.1.1 e.2}) := by
    apply MeasurableSet.iInter
    intro k
    have hinner : MeasurableSet {e : SpEnv | ∃ q r : ℚ,
        (e.2 : ℝ) - ((k : ℝ) + 1)⁻¹ < (q : ℝ) ∧ (q : ℝ) < (e.2 : ℝ) ∧
        (e.2 : ℝ) < (r : ℝ) ∧ (r : ℝ) < (e.2 : ℝ) + ((k : ℝ) + 1)⁻¹ ∧
        e.1.1 (ratTime q) < e.1.1 e.2 ∧ e.1.1 (ratTime r) < e.1.1 e.2} := by
      rw [show {e : SpEnv | ∃ q r : ℚ,
          (e.2 : ℝ) - ((k : ℝ) + 1)⁻¹ < (q : ℝ) ∧ (q : ℝ) < (e.2 : ℝ) ∧
          (e.2 : ℝ) < (r : ℝ) ∧ (r : ℝ) < (e.2 : ℝ) + ((k : ℝ) + 1)⁻¹ ∧
          e.1.1 (ratTime q) < e.1.1 e.2 ∧ e.1.1 (ratTime r) < e.1.1 e.2} =
          ⋃ q : ℚ, ⋃ r : ℚ, {e : SpEnv |
            (e.2 : ℝ) - ((k : ℝ) + 1)⁻¹ < (q : ℝ) ∧ (q : ℝ) < (e.2 : ℝ) ∧
            (e.2 : ℝ) < (r : ℝ) ∧ (r : ℝ) < (e.2 : ℝ) + ((k : ℝ) + 1)⁻¹ ∧
            e.1.1 (ratTime q) < e.1.1 e.2 ∧ e.1.1 (ratTime r) < e.1.1 e.2} by
        ext e; simp]
      apply MeasurableSet.iUnion
      intro q
      apply MeasurableSet.iUnion
      intro r
      exact (measurableSet_lt (huR.sub measurable_const) measurable_const).inter
        ((measurableSet_lt measurable_const huR).inter
          ((measurableSet_lt huR measurable_const).inter
            ((measurableSet_lt measurable_const (huR.add measurable_const)).inter
              ((measurableSet_lt (hrat q) hfe).inter (measurableSet_lt (hrat r) hfe)))))
    exact hinner
  exact ((h0.inter h1).inter h2).inter h3


private lemma analyticSet_localGood_and_DGood :
    AnalyticSet {e : SpEnv | LocalGood e.1.1 e.2 ∧ DGood e} := by
  classical
  have : PolishSpace (D 1 ℝ) := BGW.Skorokhod.polishSpace_D
  have : PolishSpace (C(I, ℝ)) := inferInstance
  have h1 : AnalyticSet {e : SpEnv | LocalGood e.1.1 e.2} :=
    measurableSet_localGood_env.analyticSet
  have h2 : AnalyticSet {e : SpEnv | DGood e} := analyticSet_DGood
  let A : Bool → Set SpEnv := fun b =>
    if b then {e : SpEnv | LocalGood e.1.1 e.2} else {e : SpEnv | DGood e}
  have hA : ∀ b, AnalyticSet (A b) := by
    intro b
    cases b
    · simpa [A] using h2
    · simpa [A] using h1
  have hset : {e : SpEnv | LocalGood e.1.1 e.2 ∧ DGood e} = ⋂ b : Bool, A b := by
    ext e
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, A]
    constructor
    · intro h b
      cases b
      · simpa using h.2
      · simpa using h.1
    · intro h
      exact ⟨by simpa using h true, by simpa using h false⟩
  rw [hset]
  exact AnalyticSet.iInter hA

private lemma sp_dyadic_factor {δ ε : ℝ} (hδε : δ < ε) (_hε1 : ε < 1) :
    ∃ N : ℕ, ∀ n ≥ N, (sp_radius n) ^ (2 * (1 - δ)) ≤
      (sp_radius n / 2) ^ (2 * (1 - ε)) := by
  have hpos : 0 < ε - δ := sub_pos.mpr hδε
  have hlim : Tendsto (fun n : ℕ => (sp_radius n) ^ (2 * (ε - δ))) atTop (𝓝 (0 : ℝ)) := by
    have hc : Tendsto (fun x : ℝ => x ^ (2 * (ε - δ))) (𝓝 (0 : ℝ))
        (𝓝 ((0 : ℝ) ^ (2 * (ε - δ)))) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ 2 * (ε - δ))).tendsto 0
    have h0 : (0 : ℝ) ^ (2 * (ε - δ)) = 0 := Real.zero_rpow (by linarith)
    simpa [Function.comp_def, h0] using hc.comp tendsto_sp_radius_zero
  have hbpos : 0 < (1 / 2 : ℝ) ^ (2 * (1 - ε)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hev := hlim.eventually (Iio_mem_nhds hbpos)
  rcases eventually_atTop.1 hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hr : 0 < sp_radius n := sp_radius_pos n
  have hsmall : (sp_radius n) ^ (2 * (ε - δ)) ≤ (1 / 2 : ℝ) ^ (2 * (1 - ε)) :=
    le_of_lt (hN n hn)
  have hsplit : (sp_radius n) ^ (2 * (1 - δ)) =
      (sp_radius n) ^ (2 * (1 - ε)) * (sp_radius n) ^ (2 * (ε - δ)) := by
    rw [← Real.rpow_add hr]
    congr 1
    ring
  have hdiv : (sp_radius n / 2) ^ (2 * (1 - ε)) =
      (sp_radius n) ^ (2 * (1 - ε)) * (1 / 2 : ℝ) ^ (2 * (1 - ε)) := by
    rw [show sp_radius n / 2 = sp_radius n * (1 / 2) by ring]
    exact Real.mul_rpow hr.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hsplit, hdiv]
  exact mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg hr.le _)

private lemma sp_exists_dyadic_index {r : ℝ} {N : ℕ} (hr0 : 0 < r) (hrN : r ≤ sp_radius N) :
    ∃ n : ℕ, N ≤ n ∧ sp_radius (n + 1) < r ∧ r ≤ sp_radius n := by
  have hex : ∃ n : ℕ, sp_radius n < r :=
    (tendsto_sp_radius_zero.eventually (Iio_mem_nhds hr0)).exists
  let m := Nat.find hex
  have hm : sp_radius m < r := Nat.find_spec hex
  have hanti : Antitone sp_radius := antitone_nat_of_succ_le fun n => by
    dsimp [sp_radius]
    exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.le_succ n)
  have hm_gt_N : N < m := by
    by_contra hle
    have hle' : m ≤ N := le_of_not_gt hle
    have : sp_radius N ≤ sp_radius m := hanti hle'
    linarith
  have hmne : m ≠ 0 := by omega
  obtain ⟨n, hmn⟩ := Nat.exists_eq_succ_of_ne_zero hmne
  have hm_eq : Nat.find hex = n + 1 := by simpa [m] using hmn
  refine ⟨n, by omega, ?_, ?_⟩
  · rw [← hm_eq]
    exact hm
  · have hmin := Nat.find_min hex (by omega : n < Nat.find hex)
    exact le_of_not_gt hmin

/-- Almost surely, around almost every point `u` of the excursion and for all small `r`, there is a separating
interval whose two ends have labels at most `Z_u - r` and are at distance at most `r^{2(1-ε)}` from `u` in the looptree. -/
theorem IsBridgeLaw.ae_exists_separatingPair_both (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) {L : Measure (D 1 ℝ × C(I, ℝ))}
    (hL : IsLabelledLaw (1 / 3) (Q.map vervaatD) L) :
    ∀ᵐ p ∂L, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᵐ u : I, ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ a b : I,
      SeparatingPair p.1 a u b ∧ p.2 a ≤ p.2 u - r ∧ p.2 b ≤ p.2 u - r ∧
        pathLoopDist 1 p.1 u a ≤ r ^ (2 * (1 - ε)) ∧ pathLoopDist 1 p.1 u b ≤ r ^ (2 * (1 - ε)) := by
  classical
  obtain ⟨κ, hκ_markov, hL_eq, hκ_ae⟩ := hL
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hL_rebuilt : IsLabelledLaw (1 / 3) (Q.map vervaatD) L :=
    ⟨κ, hκ_markov, hL_eq, hκ_ae⟩
  have : IsProbabilityMeasure L := by
    rw [hL_eq]
    infer_instance
  let κ' : Kernel (D 1 ℝ) (C(I, ℝ)) :=
    κ.comp (Kernel.deterministic vervaatD BGW.Skorokhod.measurable_vervaatD)
  have hκ'_apply (g : D 1 ℝ) : κ' g = κ (vervaatD g) := by
    simp only [κ', Kernel.comp_apply, Kernel.deterministic_apply]
    exact Measure.dirac_bind (Kernel.measurable κ) (vervaatD g)
  let η : Kernel (D 1 ℝ × C(I, ℝ)) I := Kernel.const (D 1 ℝ × C(I, ℝ)) volume
  let κpi : Kernel (D 1 ℝ) (C(I, ℝ) × I) := κ' ⊗ₖ η
  have hκpi_apply (g : D 1 ℝ) : κpi g = (κ' g).prod volume := by
    ext s hs
    rw [Kernel.compProd_apply hs]
    simp only [η, Kernel.const_apply]
    rw [Measure.prod_apply hs]
  let F : D 1 ℝ × C(I, ℝ) → D 1 ℝ × C(I, ℝ) := Prod.map vervaatD id
  have hFmeas : Measurable F := BGW.Skorokhod.measurable_vervaatD.prodMap measurable_id
  have hLmap : L = (Q ⊗ₘ κ').map F := by
    rw [hL_eq]
    ext s hs
    have hsec : Measurable (fun y : D 1 ℝ => κ y (Prod.mk y ⁻¹' s)) :=
      Kernel.measurable_kernel_prodMk_left hs
    have hFpre : MeasurableSet (F ⁻¹' s) := hFmeas hs
    calc
      ((Q.map vervaatD) ⊗ₘ κ) s =
          ∫⁻ y, κ y (Prod.mk y ⁻¹' s) ∂(Q.map vervaatD) :=
        Measure.compProd_apply hs
      _ = ∫⁻ g, κ (vervaatD g) (Prod.mk (vervaatD g) ⁻¹' s) ∂Q := by
        rw [lintegral_map hsec BGW.Skorokhod.measurable_vervaatD]
      _ = ∫⁻ g, κ' g (Prod.mk g ⁻¹' (F ⁻¹' s)) ∂Q := by
        apply lintegral_congr
        intro g
        rw [hκ'_apply g]
        congr 1
      _ = ((Q ⊗ₘ κ').map F) s := by
        rw [Measure.map_apply hFmeas hs, Measure.compProd_apply hFpre]
  have hjumpQ' : ∀ᵐ f ∂(Q.map vervaatD), NoNegJump f := by
    rw [ae_map_iff BGW.Skorokhod.measurable_vervaatD.aemeasurable measurableSet_noNegJump]
    exact hQ.ae_noNegJump_vervaatD hT hX hint
  have hcovQ' : ∀ᵐ f ∂(Q.map vervaatD), ∃ A : ℝ, ∀ k : ℕ, ∃ m : ℕ,
      (m : ℝ) ≤ A * 8 ^ k ∧ OscCover f ((2 : ℝ)⁻¹ ^ k) m := by
    rw [ae_map_iff BGW.Skorokhod.measurable_vervaatD.aemeasurable measurableSet_exists_dyadic_oscCover]
    exact IsBridgeLaw.ae_exists_dyadic_oscCover_vervaatD hT hX hint hQ
  have hHolderL : ∀ᵐ p ∂L, ∀ b : ℝ, 0 < b → b < 1 / 2 → ∃ K : ℝ,
      ∀ s t : I, |p.2 s - p.2 t| ≤ K * pathLoopDist (1 / 3) p.1 s t ^ b :=
    IsLabelledLaw.ae_exists_holder (a := (1 / 3 : ℝ)) (by norm_num) hL_rebuilt hjumpQ' hcovQ'
  have hHolderProd : ∀ᵐ p ∂(Q ⊗ₘ κ'), ∀ b : ℝ, 0 < b → b < 1 / 2 → ∃ K : ℝ,
      ∀ s t : I, |p.2 s - p.2 t| ≤
        K * pathLoopDist (1 / 3) (vervaatD p.1) s t ^ b := by
    have hsource : ∀ᵐ p ∂(Q ⊗ₘ κ').map F, ∀ b : ℝ, 0 < b → b < 1 / 2 → ∃ K : ℝ,
        ∀ s t : I, |p.2 s - p.2 t| ≤ K * pathLoopDist (1 / 3) p.1 s t ^ b := by
      rw [← hLmap]
      exact hHolderL
    have h := ae_of_ae_map hFmeas.aemeasurable hsource
    simpa [F] using h
  have hHolderGZ : ∀ᵐ g ∂Q, ∀ᵐ z ∂κ' g, ∀ b : ℝ, 0 < b → b < 1 / 2 → ∃ K : ℝ,
      ∀ s t : I, |z s - z t| ≤ K * pathLoopDist (1 / 3) (vervaatD g) s t ^ b :=
    Measure.ae_ae_of_ae_compProd hHolderProd
  have hκY : ∀ᵐ g ∂Q, IsGaussianProcess (fun (t : I) (z : C(I, ℝ)) => z t) (κ' g) ∧
      (∀ t, ∫ z, z t ∂κ' g = 0) ∧
      ∀ s t, ∫ z, z s * z t ∂κ' g = labelCovariance (1 / 3) (vervaatD g) s t := by
    have h := ae_of_ae_map BGW.Skorokhod.measurable_vervaatD.aemeasurable hκ_ae
    filter_upwards [h] with g hg
    simpa [hκ'_apply g] using hg
  have hRegQ : ∀ᵐ g ∂Q, RegularExcursion (vervaatD g) :=
    hQ.ae_regularExcursion hT hX hint
  have hLocQ : ∀ᵐ g ∂Q, ∀ᵐ u : I, LocalGood (vervaatD g) u :=
    hQ.ae_ae_localGood_vervaatD hT hX hint
  have hFiber : ∀ᵐ g ∂Q, ∀ᵐ w ∂κpi g,
      LocalGood (vervaatD g) w.2 ∧ DGood ((vervaatD g, w.1), w.2) := by
    filter_upwards [hLocQ, hκY, hRegQ, hHolderGZ] with g hloc hκg hreg hholder
    -- first put the volume first, then swap it to the right
    have hspU : ∀ᵐ u : I, ∀ᵐ z ∂κ' g,
        LocalGood (vervaatD g) u ∧ DGood ((vervaatD g, z), u) := by
      filter_upwards [hloc] with u hlu
      have hsp := sp_spine_ae_dyadicGood hreg hlu hκg.1 hκg.2.1 hκg.2.2 hholder
      filter_upwards [hsp] with z hz
      refine ⟨hlu, fun k => ?_⟩
      have hlt : 1 / ((k : ℝ) + 2) < 1 := by
        have hk : (1 : ℝ) < (k : ℝ) + 2 := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          linarith
        simpa [one_div] using inv_lt_one_of_one_lt₀ hk
      obtain ⟨N, hN⟩ := hz (1 / ((k : ℝ) + 2)) (by positivity) hlt
      refine ⟨N, fun n hn => ?_⟩
      exact (sp_dyadicGood_iff_rat hreg).mp (hN n hn)
    let Cset : Set SpEnv := {e : SpEnv | LocalGood e.1.1 e.2 ∧ DGood e}
    let emb : I × C(I, ℝ) → SpEnv := fun q => ((vervaatD g, q.2), q.1)
    have hemb : Continuous emb :=
      (continuous_const.prodMk continuous_snd).prodMk continuous_fst
    have hC_analytic : AnalyticSet Cset := analyticSet_localGood_and_DGood
    have : PolishSpace I := (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).isClosed.polishSpace
    have : PolishSpace (C(I, ℝ)) := inferInstance
    let Pset : Set (I × C(I, ℝ)) := emb ⁻¹' Cset
    have hslice : AnalyticSet Pset := hC_analytic.preimage hemb
    have hnull_prod : NullMeasurableSet Pset (volume.prod (κ' g)) :=
      nullMeasurableSet_of_analyticSet hslice (volume.prod (κ' g))
    have hnull : NullMeasurableSet Pset
        (volume ⊗ₘ Kernel.const I (κ' g)) := by
      rw [Measure.compProd_const]
      exact hnull_prod
    have hprodIC : ∀ᵐ x ∂(volume ⊗ₘ Kernel.const I (κ' g)), x ∈ Pset := by
      refine ae_compProd_of_ae_ae_of_nullMeasurableSet hnull ?_
      filter_upwards [hspU] with u hu
      filter_upwards [hu] with z hz
      simpa [Pset, emb, Cset] using hz
    have hprodIC' : ∀ᵐ x ∂volume.prod (κ' g),
        LocalGood (vervaatD g) x.1 ∧ DGood ((vervaatD g, x.2), x.1) := by
      rw [Measure.compProd_const] at hprodIC
      filter_upwards [hprodIC] with x hx
      simpa [Pset, emb, Cset] using hx
    have hNullP : NullMeasurableSet Pset (volume.prod (κ' g)) := hnull_prod
    obtain ⟨T, hPT, hTmeas, hTeq⟩ := hNullP.exists_measurable_superset_ae_eq
    have hT_ae : ∀ᵐ x ∂volume.prod (κ' g), x ∈ T := by
      filter_upwards [hprodIC'] with x hx
      exact hPT hx
    have hqmp_swap : QuasiMeasurePreserving Prod.swap
        ((volume : Measure I).prod (κ' g)) ((κ' g).prod (volume : Measure I)) := by
      refine ⟨measurable_swap, ?_⟩
      rw [Measure.prod_swap]
    have hpreT : ∀ᵐ q ∂(((volume : Measure I).prod (κ' g)).map Prod.swap),
        Prod.swap q ∈ T :=
      (ae_map_iff measurable_swap.aemeasurable (hTmeas.preimage measurable_swap)).mpr hT_ae
    rw [Measure.prod_swap] at hpreT
    have hqmp_swap' : QuasiMeasurePreserving Prod.swap
        ((κ' g).prod (volume : Measure I)) ((volume : Measure I).prod (κ' g)) := by
      refine ⟨measurable_swap, ?_⟩
      rw [Measure.prod_swap]
    have hTeq' : Prod.swap ⁻¹' T =ᵐ[(κ' g).prod volume] Prod.swap ⁻¹' Pset :=
      hqmp_swap'.preimage_ae_eq hTeq
    have hprodCI : ∀ᵐ q ∂(κ' g).prod volume,
        LocalGood (vervaatD g) q.2 ∧ DGood ((vervaatD g, q.1), q.2) := by
      filter_upwards [hpreT, hTeq'] with q hqT hqEq
      have hqP : q ∈ Prod.swap ⁻¹' Pset := hqEq.mp hqT
      simpa [Pset, emb, Cset] using hqP
    rw [hκpi_apply g]
    exact hprodCI
  let μL : Measure SpEnv := (Q ⊗ₘ κ') ⊗ₘ η
  have hμL_eq : μL = (Q ⊗ₘ κ').prod volume := Measure.compProd_const
  let F3 : SpEnv → SpEnv := fun x => ((vervaatD x.1.1, x.1.2), x.2)
  have hF3meas : Measurable F3 :=
    ((BGW.Skorokhod.measurable_vervaatD.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hLprod_eq : L.prod volume = μL.map F3 := by
    rw [hLmap, hμL_eq]
    have h := Measure.map_prod_map (Q ⊗ₘ κ') (volume : Measure I) hFmeas measurable_id
    have hfun : Prod.map (Prod.map vervaatD id) id = F3 := by
      funext x
      rfl
    rw [hfun] at h
    simpa using h
  let Cset : Set SpEnv := {e : SpEnv | LocalGood e.1.1 e.2 ∧ DGood e}
  have hC_null_L : NullMeasurableSet Cset (L.prod volume) :=
    nullMeasurableSet_of_analyticSet analyticSet_localGood_and_DGood (L.prod volume)
  have hqmpF3 : QuasiMeasurePreserving F3 μL (L.prod volume) := by
    have h := hF3meas.quasiMeasurePreserving μL
    rwa [← hLprod_eq] at h
  let Aleft : Set SpEnv := F3 ⁻¹' Cset
  have hAleft_null : NullMeasurableSet Aleft μL := hC_null_L.preimage hqmpF3
  let μR : Measure (D 1 ℝ × (C(I, ℝ) × I)) := Q ⊗ₘ κpi
  have hmap_assoc : μL.map (MeasurableEquiv.prodAssoc : SpEnv ≃ᵐ D 1 ℝ × (C(I, ℝ) × I)) = μR := by
    simp [μL, μR, κpi]
  let Aright : Set (D 1 ℝ × (C(I, ℝ) × I)) :=
    (MeasurableEquiv.prodAssoc.symm : (D 1 ℝ × (C(I, ℝ) × I)) ≃ᵐ SpEnv) ⁻¹' Aleft
  have hAright_null : NullMeasurableSet Aright μR := by
    have hqmp := MeasurableEquiv.quasiMeasurePreserving_symm μL MeasurableEquiv.prodAssoc
    rw [hmap_assoc] at hqmp
    exact hAleft_null.preimage hqmp
  have hAright_ae : ∀ᵐ x ∂(Q ⊗ₘ κpi), x ∈ Aright := by
    refine ae_compProd_of_ae_ae_of_nullMeasurableSet hAright_null ?_
    filter_upwards [hFiber] with g hg
    filter_upwards [hg] with w hw
    change ((vervaatD g, w.1), w.2) ∈ Cset
    exact hw
  have hAleft_ae : ∀ᵐ x ∂μL, x ∈ Aleft := by
    have hAright_ae' : ∀ᵐ x ∂ μL.map MeasurableEquiv.prodAssoc, x ∈ Aright := by
      rwa [hmap_assoc]
    have h := ae_of_ae_map MeasurableEquiv.prodAssoc.measurable.aemeasurable hAright_ae'
    filter_upwards [h] with x hx
    simpa [Aright] using hx
  have hAleft_ae_prod : ∀ᵐ x ∂(Q ⊗ₘ κ').prod volume, x ∈ Aleft := by
    rwa [hμL_eq] at hAleft_ae
  obtain ⟨S, hCS, hSmeas, hSae⟩ := hC_null_L.exists_measurable_superset_ae_eq
  have hsourceS : ∀ᵐ x ∂(Q ⊗ₘ κ').prod volume, F3 x ∈ S := by
    filter_upwards [hAleft_ae_prod] with x hx
    exact hCS (by simpa [Aleft] using hx)
  have hLprod_eq' : L.prod volume = ((Q ⊗ₘ κ').prod volume).map F3 := by
    rw [hLprod_eq, hμL_eq]
  have htargetS : ∀ᵐ y ∂L.prod volume, y ∈ S := by
    rw [hLprod_eq']
    exact (ae_map_iff hF3meas.aemeasurable hSmeas).mpr hsourceS
  have htargetC : ∀ᵐ y ∂L.prod volume, y ∈ Cset := by
    filter_upwards [htargetS, hSae] with y hyS hyae
    exact hyae.mp hyS
  filter_upwards [Measure.ae_ae_of_ae_prod htargetC] with p hp
  intro ε hε0 hε1
  filter_upwards [hp] with u hu
  obtain ⟨k, hk⟩ := (tendsto_probeK_zero.eventually (Iio_mem_nhds hε0)).exists
  let δ : ℝ := 1 / ((k : ℝ) + 2)
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδlt : δ < ε := by
    dsimp [δ]
    simpa [one_div, probeK_coe] using hk
  have hδ1 : δ < 1 := lt_trans hδlt hε1
  obtain ⟨N1, hN1⟩ := hu.2 k
  obtain ⟨N2, hN2⟩ := sp_dyadic_factor hδlt hε1
  let N : ℕ := max N1 N2
  filter_upwards [Ioo_mem_nhdsGT (sp_radius_pos N)] with r hr
  obtain ⟨n, hnN, hrn1, hrn⟩ :=
    sp_exists_dyadic_index (N := N) hr.1 (le_of_lt hr.2)
  have hBn : DyadicGoodRat p.1 p.2 u δ n :=
    hN1 n (le_trans (le_max_left _ _) hnN)
  obtain ⟨a, b, hsep, hza, hzb, hdista, hdistb⟩ := sp_actual_of_rat hBn
  have hscale : (sp_radius n) ^ (2 * (1 - δ)) ≤ r ^ (2 * (1 - ε)) := by
    have hfac := hN2 n (le_trans (le_max_right _ _) hnN)
    have hstep : sp_radius (n + 1) = sp_radius n / 2 := by
      dsimp [sp_radius]
      rw [pow_succ]
      ring
    have hexp : 0 ≤ 2 * (1 - ε) := by linarith
    have hpow : (sp_radius (n + 1)) ^ (2 * (1 - ε)) ≤ r ^ (2 * (1 - ε)) :=
      Real.rpow_le_rpow (sp_radius_pos (n + 1)).le (le_of_lt hrn1) hexp
    rw [hstep] at hpow
    exact hfac.trans hpow
  refine ⟨a, b, hsep, ?_, ?_, hdista.trans hscale, hdistb.trans hscale⟩
  · linarith
  · linarith


/-- Almost surely, around almost every point `u` of the excursion and for all small `r`, there is a separating
interval whose ends have labels at most `Z_u - r` and whose right end is at distance at most `r^{2(1-ε)}` from
`u` in the looptree. -/
theorem IsBridgeLaw.ae_exists_separatingPair (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) {L : Measure (D 1 ℝ × C(I, ℝ))}
    (hL : IsLabelledLaw (1 / 3) (Q.map vervaatD) L) :
    ∀ᵐ p ∂L, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᵐ u : I, ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ a b : I,
      SeparatingPair p.1 a u b ∧ p.2 a ≤ p.2 u - r ∧ p.2 b ≤ p.2 u - r ∧
        pathLoopDist 1 p.1 u b ≤ r ^ (2 * (1 - ε)) := by
  filter_upwards [IsBridgeLaw.ae_exists_separatingPair_both hT hX hint hQ hL] with p hp
  intro ε hε0 hε1
  filter_upwards [hp ε hε0 hε1] with u hu
  filter_upwards [hu] with r hr
  obtain ⟨a, b, hsep, hza, hzb, _, hdb⟩ := hr
  exact ⟨a, b, hsep, hza, hzb, hdb⟩

end LevyMaps
