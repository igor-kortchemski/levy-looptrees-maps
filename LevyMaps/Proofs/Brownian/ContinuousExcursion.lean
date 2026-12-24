module

public import LevyMaps.Statements.LabelledLooptree
public import LevyMaps.Proofs.Looptree.PathDistance
public import BGW.ContinuumTrees.Coding

/-!
# The looptree coded by a continuous excursion
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.ContinuumTrees
open scoped unitInterval NNReal ENNReal Classical

private lemma ofContinuous_apply {e : C(I, ℝ)} (t : I) :
    (ofContinuous (T := 1) e) t = e t := rfl

private lemma leftLim_ofContinuous {e : C(I, ℝ)} (t : I) :
    Function.leftLim (ofContinuous (T := 1) e) t = e t :=
  (show ContinuousWithinAt (ofContinuous (T := 1) e) (Iic t) t from
    e.continuous.continuousWithinAt).leftLim_eq

private lemma pathInf_ofContinuous_le_left {e : C(I, ℝ)} {s t : I} (hst : s ≤ t) :
    pathInf (ofContinuous (T := 1) e) s t ≤ e s := by
  unfold pathInf
  have hbdd : BddBelow ((ofContinuous (T := 1) e) '' Icc s t) :=
    (isBounded_range (ofContinuous (T := 1) e)).bddBelow.mono
      (Set.image_subset_range (ofContinuous (T := 1) e) (Icc s t))
  exact csInf_le hbdd ⟨s, ⟨le_rfl, hst⟩, rfl⟩

private lemma pathInf_ofContinuous_zero_left {e : C(I, ℝ)} (h0 : e 0 = 0)
    (hnonneg : ∀ t, 0 ≤ e t) (t : I) :
    pathInf (ofContinuous (T := 1) e) 0 t = 0 := by
  apply le_antisymm
  · exact (pathInf_ofContinuous_le_left (e := e) (s := 0) (t := t) bot_le).trans_eq h0
  · unfold pathInf
    refine le_csInf ?_ ?_
    · exact ⟨e 0, ⟨0, ⟨le_rfl, bot_le⟩, rfl⟩⟩
    · rintro y ⟨u, -, rfl⟩
      exact hnonneg u

private lemma residual_ofContinuous_eq_zero {e : C(I, ℝ)} (r t : I) :
    residual (ofContinuous (T := 1) e) r t = 0 := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · have hleft := leftLim_ofContinuous (e := e) r
      have hle := pathInf_ofContinuous_le_left (e := e) (s := r) (t := t) hprec.1.le
      have hge : e r ≤ pathInf (ofContinuous (T := 1) e) r t := by
        simpa [hleft] using hprec.2
      rw [hleft]
      exact sub_eq_zero.mpr (le_antisymm hle hge)
    · subst r
      have hpath : pathInf (ofContinuous (T := 1) e) t t = e t := by
        unfold pathInf
        rw [Icc_self, Set.image_singleton, csInf_singleton]
        rfl
      rw [hpath, leftLim_ofContinuous t, sub_self]
  · rfl

private lemma cycleDist_ofContinuous_eq_zero {e : C(I, ℝ)} (r : I) :
    cycleDist (ofContinuous (T := 1) e) r 0 0 = 0 := by
  unfold cycleDist
  rw [leftLim_ofContinuous r, ofContinuous_apply r, sub_self]
  simp

private lemma branchLength_ofContinuous_eq_zero {e : C(I, ℝ)} (u t : I) :
    branchLength (ofContinuous (T := 1) e) u t = 0 := by
  unfold branchLength
  have hterm : ∀ r : I,
      (if Prec (ofContinuous (T := 1) e) u r ∧
          Prec (ofContinuous (T := 1) e) r t then
        cycleDist (ofContinuous (T := 1) e) r 0
          (residual (ofContinuous (T := 1) e) r t)
      else 0) = 0 := by
    intro r
    split_ifs with _
    · rw [residual_ofContinuous_eq_zero (e := e) r t,
        cycleDist_ofContinuous_eq_zero (e := e) r]
    · rfl
  rw [tsum_congr hterm, tsum_zero]

/-- A continuous nonnegative path started at `0` is its own continuous part. -/
theorem continuousPart_ofContinuous {e : C(I, ℝ)} (h0 : e 0 = 0) (hnonneg : ∀ t, 0 ≤ e t) (t : I) :
    continuousPart (ofContinuous (T := 1) e) t = e t := by
  have hf : NoNegJump (ofContinuous (T := 1) e) := fun s => by
    rw [leftLim_ofContinuous s, ofContinuous_apply s]
  have htsum : (∑' r : I, residual (ofContinuous (T := 1) e) r t) = 0 := by
    rw [tsum_congr (fun r => residual_ofContinuous_eq_zero (e := e) r t), tsum_zero]
  have hsum := NoNegJump.continuousPart_add_tsum_residual (f := ofContinuous (T := 1) e) hf t
  rw [htsum, add_zero, pathInf_ofContinuous_zero_left h0 hnonneg t, sub_zero] at hsum
  exact hsum

/-- The covariance of the labels on a continuous nonnegative path started at `0`. -/
theorem labelCovariance_ofContinuous {e : C(I, ℝ)} (h0 : e 0 = 0) (hnonneg : ∀ t, 0 ≤ e t)
    (a : ℝ) (s t : I) :
    labelCovariance a (ofContinuous (T := 1) e) s t = a * Coding.intervalMin e s t := by
  have hC : continuousPart (ofContinuous (T := 1) e) = (e : I → ℝ) :=
    funext (continuousPart_ofContinuous h0 hnonneg)
  have hterm : ∀ r : I,
      min (residual (ofContinuous (T := 1) e) r s)
          (residual (ofContinuous (T := 1) e) r t) -
        residual (ofContinuous (T := 1) e) r s *
          residual (ofContinuous (T := 1) e) r t /
          (ofContinuous (T := 1) e r - Function.leftLim (ofContinuous (T := 1) e) r) = 0 := by
    intro r
    rw [residual_ofContinuous_eq_zero (e := e) r s,
      residual_ofContinuous_eq_zero (e := e) r t]
    simp
  have htsum : (∑' r : I,
      (min (residual (ofContinuous (T := 1) e) r s)
          (residual (ofContinuous (T := 1) e) r t) -
        residual (ofContinuous (T := 1) e) r s *
          residual (ofContinuous (T := 1) e) r t /
          (ofContinuous (T := 1) e r - Function.leftLim (ofContinuous (T := 1) e) r))) = 0 := by
    rw [tsum_congr hterm, tsum_zero]
  unfold labelCovariance
  rw [hC, htsum, add_zero]
  unfold Coding.intervalMin
  rfl

/-- The looptree coded by a continuous nonnegative path started at `0` is the tree coded by it. -/
theorem looptreeDist_ofContinuous {e : C(I, ℝ)} (h0 : e 0 = 0) (hnonneg : ∀ t, 0 ≤ e t)
    (a : ℝ) (s t : I) :
    looptreeDist a (ofContinuous (T := 1) e) s t = a * Coding.codingDist e s t := by
  have hC : continuousPart (ofContinuous (T := 1) e) = (e : I → ℝ) :=
    funext (continuousPart_ofContinuous h0 hnonneg)
  let u := lastCommonAncestor (ofContinuous (T := 1) e) s t
  have hcycle : cycleDist (ofContinuous (T := 1) e) u
      (residual (ofContinuous (T := 1) e) u s)
      (residual (ofContinuous (T := 1) e) u t) = 0 := by
    rw [residual_ofContinuous_eq_zero (e := e) u s,
      residual_ofContinuous_eq_zero (e := e) u t,
      cycleDist_ofContinuous_eq_zero (e := e) u]
  unfold looptreeDist continuousPartDist
  rw [branchLength_ofContinuous_eq_zero (e := e) u s,
    branchLength_ofContinuous_eq_zero (e := e) u t, hcycle, hC]
  unfold Coding.codingDist Coding.intervalMin
  simp only [zero_add, add_zero]

end LevyMaps
