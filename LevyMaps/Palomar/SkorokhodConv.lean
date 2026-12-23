module

public import BGW.Skorokhod.Basic
public import BGW.Skorokhod.Continuous
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.UnitInterval

/-!
# Skorokhod convergence of paths on `[0,1]` through changes of time
-/

@[expose] public section

namespace LevyMaps.Palomar

open Filter Topology BGW.Skorokhod
open scoped unitInterval

/-- A sequence converges in `D 1 ℝ` if and only if it converges uniformly after changes of time that converge
uniformly to the identity. -/
theorem tendsto_D_iff {f : ℕ → D 1 ℝ} {g : D 1 ℝ} :
    Tendsto f atTop (𝓝 g) ↔ ∃ τ : ℕ → I ≃o I,
      TendstoUniformly (fun k t => (τ k t : ℝ)) (fun t => (t : ℝ)) atTop ∧
        TendstoUniformly (fun k t => f k (τ k t)) g atTop := by
  constructor
  · intro h
    obtain ⟨e, hdisp, hpath⟩ :=
      (BGW.Skorokhod.tendsto_iff_exists_timeChange (T := 1) (E := ℝ) (l := atTop)
        (u := f) (f := g)).1 h
    refine ⟨e, ?_, ?_⟩
    · rw [Metric.tendstoUniformly_iff]
      intro ε hε
      refine ((tendsto_order.1 hdisp).2 ε hε).mono ?_
      intro k hk t
      have hle : |((e k t : ℝ)) - t| ≤
          ⨆ s : Set.Icc (0 : ℝ) 1, |((e k s : ℝ)) - s| :=
        le_ciSup_of_le (bddAbove_displacement zero_le_one (e k)) t le_rfl
      calc
        dist (t : ℝ) ((e k t : ℝ)) = |((e k t : ℝ)) - (t : ℝ)| := by
          rw [Real.dist_eq, abs_sub_comm]
        _ < ε := lt_of_le_of_lt hle hk
    · rw [Metric.tendstoUniformly_iff]
      intro ε hε
      refine ((tendsto_order.1 hpath).2 ε hε).mono ?_
      intro k hk t
      have hle : dist (f k (e k t)) (g t) ≤
          ⨆ s : Set.Icc (0 : ℝ) 1, dist (f k (e k s)) (g s) :=
        le_ciSup_of_le (bddAbove_comp_dist zero_le_one (f k) g (e k)) t le_rfl
      calc
        dist (g t) (f k (e k t)) = dist (f k (e k t)) (g t) := dist_comm _ _
        _ < ε := lt_of_le_of_lt hle hk
  · rintro ⟨τ, hτdisp, hτpath⟩
    apply (BGW.Skorokhod.tendsto_iff_exists_timeChange (T := 1) (E := ℝ) (l := atTop)
      (u := f) (f := g)).2
    refine ⟨τ, ?_, ?_⟩
    · rw [tendsto_order]
      constructor
      · intro a ha
        exact Filter.Eventually.of_forall fun k =>
          lt_of_lt_of_le ha (Real.iSup_nonneg fun t => abs_nonneg _)
      · intro a ha
        have hpos : 0 < a / 2 := by linarith
        refine ((Metric.tendstoUniformly_iff.1 hτdisp) (a / 2) hpos).mono ?_
        intro k hk
        calc
          (⨆ t : Set.Icc (0 : ℝ) 1, |((τ k t : ℝ)) - t|) ≤ a / 2 := by
            refine ciSup_le fun t => ?_
            have hdist : |((τ k t : ℝ)) - t| = dist (t : ℝ) ((τ k t : ℝ)) := by
              rw [Real.dist_eq, abs_sub_comm]
            exact hdist.le.trans (hk t).le
          _ < a := by linarith
    · rw [tendsto_order]
      constructor
      · intro a ha
        exact Filter.Eventually.of_forall fun k =>
          lt_of_lt_of_le ha (Real.iSup_nonneg fun t => dist_nonneg)
      · intro a ha
        have hpos : 0 < a / 2 := by linarith
        refine ((Metric.tendstoUniformly_iff.1 hτpath) (a / 2) hpos).mono ?_
        intro k hk
        calc
          (⨆ t : Set.Icc (0 : ℝ) 1, dist (f k (τ k t)) (g t)) ≤ a / 2 := by
            refine ciSup_le fun t => ?_
            have hdist : dist (f k (τ k t)) (g t) = dist (g t) (f k (τ k t)) :=
              dist_comm _ _
            exact hdist.le.trans (hk t).le
          _ < a := by linarith

end LevyMaps.Palomar
