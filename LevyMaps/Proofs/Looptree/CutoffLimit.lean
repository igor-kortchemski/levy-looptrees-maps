module

public import LevyMaps.Proofs.Theorem12.CutoffCodes
public import LevyMaps.Proofs.Looptree.LargeJumps
public import LevyMaps.Proofs.Looptree.PathVariance
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Order.OrderClosed

/-!
# Cutoff of the small jumps in the codes of a path
-/

@[expose] public section

namespace LevyMaps

open Filter Topology BGW.Skorokhod
open scoped unitInterval

variable {f : D 1 ℝ} {s t : I}

private lemma cutoff_pathImage_bddBelow (p : D 1 ℝ) (s t : I) :
    BddBelow (p '' Set.Icc s t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range p)
  refine ⟨p 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (p u) (p 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma cutoff_pathInf_le (p : D 1 ℝ) {s t u : I} (hu : u ∈ Set.Icc s t) :
    pathInf p s t ≤ p u := by
  unfold pathInf
  exact csInf_le (cutoff_pathImage_bddBelow p s t) ⟨u, hu, rfl⟩

private lemma cutoff_pathInf_self (p : D 1 ℝ) (t : I) : pathInf p t t = p t := by
  apply le_antisymm
  · exact cutoff_pathInf_le p ⟨le_rfl, le_rfl⟩
  · refine le_csInf (s := p '' Set.Icc t t) ?_ ?_
    · exact ⟨p t, t, ⟨le_rfl, le_rfl⟩, rfl⟩
    · rintro y ⟨u, hu, rfl⟩
      have : u = t := le_antisymm hu.2 hu.1
      rw [this]

private lemma cutoff_residual_nonneg (hf : NoNegJump f) (r t : I) : 0 ≤ residual f r t := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · exact sub_nonneg.mpr hprec.2
    · subst r
      rw [cutoff_pathInf_self]
      exact sub_nonneg.mpr (hf t)
  · exact le_rfl

private lemma cutoff_residual_le_jump (hf : NoNegJump f) (r t : I) :
    residual f r t ≤ f r - Function.leftLim f r := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · have hle : pathInf f r t ≤ f r := cutoff_pathInf_le f ⟨le_rfl, hprec.1.le⟩
      linarith
    · subst r
      rw [cutoff_pathInf_self]
  · exact sub_nonneg.mpr (hf r)

private lemma cutoff_residual_mem_Icc (hf : NoNegJump f) (r t : I) :
    residual f r t ∈ Set.Icc 0 (f r - Function.leftLim f r) :=
  ⟨cutoff_residual_nonneg hf r t, cutoff_residual_le_jump hf r t⟩

private lemma cutoff_abs_sub_le_of_mem_Icc {x p q : ℝ} (hp : p ∈ Set.Icc 0 x)
    (hq : q ∈ Set.Icc 0 x) : |p - q| ≤ x := by
  rw [abs_le]
  constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]

private lemma cutoff_abs_sub_residual_le (hf : NoNegJump f) (r s t : I) :
    |residual f r s - residual f r t| ≤ f r - Function.leftLim f r :=
  cutoff_abs_sub_le_of_mem_Icc (cutoff_residual_mem_Icc hf r s) (cutoff_residual_mem_Icc hf r t)

private lemma cutoff_abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h := abs_add_le a (-b)
  simpa only [sub_eq_add_neg, abs_neg] using h

private lemma cutoff_abs_distCost_le {h Δ : ℝ} (hh0 : 0 ≤ h) (hhΔ : h ≤ Δ) :
    |distCost h Δ| ≤ h := by
  unfold distCost
  rw [abs_of_nonneg (le_min hh0 (sub_nonneg.mpr hhΔ))]
  exact min_le_left _ _

private lemma cutoff_varCost_nonneg {x h : ℝ} (hx : 0 ≤ x) (hh0 : 0 ≤ h) (hhx : h ≤ x) :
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

private lemma cutoff_varCost_le {x h : ℝ} (hx : 0 ≤ x) :
    h - h ^ 2 / x ≤ h := by
  have hdiv : 0 ≤ h ^ 2 / x := div_nonneg (sq_nonneg h) hx
  linarith

private lemma cutoff_abs_varCost_le {h Δ : ℝ} (hh0 : 0 ≤ h) (hhΔ : h ≤ Δ) :
    |varCost h Δ| ≤ h := by
  unfold varCost
  have hx : 0 ≤ Δ := le_trans hh0 hhΔ
  rw [abs_of_nonneg (cutoff_varCost_nonneg hx hh0 hhΔ)]
  exact cutoff_varCost_le hx

private lemma cutoffCode_eq_sum (hf : NoNegJump f) {s t : I} (hst : s ≤ t) (a : ℝ)
    (c : ℝ → ℝ → ℝ) (hc : ∀ h Δ : ℝ, 0 ≤ h → h ≤ Δ → |c h Δ| ≤ h) (ε : ℝ) :
    cutoffCode c a ε f s t =
      (∑' r : I, if ε < f r - Function.leftLim f r then
        c |residual f r s - residual f r t| (f r - Function.leftLim f r)
        else a * |residual f r s - residual f r t|) +
      a * continuousPartDist f s t := by
  classical
  have hh_sum : Summable (fun r : I => |residual f r s - residual f r t|) :=
    ((NoNegJump.summable_residual hf s).sub
      (NoNegJump.summable_residual hf t)).abs
  have hbound_sum : Summable (fun r : I =>
      (1 + |a|) * |residual f r s - residual f r t|) :=
    hh_sum.mul_left (1 + |a|)
  have hPH : pathHeight f s t =
      continuousPartDist f s t + ∑' r : I, |residual f r s - residual f r t| := by
    rw [pathHeight, ← NoNegJump.continuousPartDist_add_tsum hf hst]
  have hS_sum : Summable (fun r : I =>
      if ε < f r - Function.leftLim f r then
        c |residual f r s - residual f r t| (f r - Function.leftLim f r) -
          a * |residual f r s - residual f r t|
      else 0) := by
    refine hbound_sum.of_norm_bounded ?_
    intro r
    rw [Real.norm_eq_abs]
    set hres : ℝ := |residual f r s - residual f r t| with hhres
    set Δ : ℝ := f r - Function.leftLim f r with hΔ
    have hres0 : 0 ≤ hres := by
      rw [hhres]
      exact abs_nonneg _
    by_cases hc' : ε < Δ
    · rw [ite_eq_left hc']
      have hle : hres ≤ Δ := by
        rw [hhres, hΔ]
        exact cutoff_abs_sub_residual_le hf r s t
      have hc_le : abs (c hres Δ) ≤ hres := hc hres Δ hres0 hle
      calc
        abs (c hres Δ - a * hres)
            ≤ abs (c hres Δ) + abs (a * hres) := cutoff_abs_sub_le_add _ _
        _ = abs (c hres Δ) + |a| * hres := by
              rw [abs_mul, abs_of_nonneg hres0]
        _ ≤ hres + |a| * hres := by linarith
        _ = (1 + |a|) * hres := by ring
    · rw [ite_eq_right hc', abs_zero]
      exact mul_nonneg (by positivity) hres0
  have h_a_sum : Summable (fun r : I => a * |residual f r s - residual f r t|) :=
    hh_sum.mul_left a
  have hcombine : (∑' r : I, if ε < f r - Function.leftLim f r then
        c |residual f r s - residual f r t| (f r - Function.leftLim f r) -
          a * |residual f r s - residual f r t|
      else 0) +
      (∑' r : I, a * |residual f r s - residual f r t|) =
      ∑' r : I, (if ε < f r - Function.leftLim f r then
        c |residual f r s - residual f r t| (f r - Function.leftLim f r)
        else a * |residual f r s - residual f r t|) := by
    rw [← hS_sum.tsum_add h_a_sum]
    apply tsum_congr
    intro r
    by_cases hc' : ε < f r - Function.leftLim f r
    · rw [ite_eq_left hc', ite_eq_left hc']
      ring
    · rw [ite_eq_right hc', ite_eq_right hc', zero_add]
  unfold cutoffCode
  rw [hPH, mul_add, ← tsum_mul_left]
  rw [← hcombine]
  ring

private lemma tendsto_cutoffCode_general (hf : NoNegJump f) {s t : I} (hst : s ≤ t) (a : ℝ)
    (c : ℝ → ℝ → ℝ) (hc : ∀ h Δ : ℝ, 0 ≤ h → h ≤ Δ → |c h Δ| ≤ h) :
    Tendsto (fun ε => cutoffCode c a ε f s t) (𝓝[>] (0 : ℝ))
      (𝓝 ((∑' r : I, c |residual f r s - residual f r t|
          (f r - Function.leftLim f r)) + a * continuousPartDist f s t)) := by
  classical
  let term : ℝ → I → ℝ := fun ε r =>
    if ε < f r - Function.leftLim f r then
      c |residual f r s - residual f r t| (f r - Function.leftLim f r)
    else a * |residual f r s - residual f r t|
  have hh_sum : Summable (fun r : I => |residual f r s - residual f r t|) :=
    ((NoNegJump.summable_residual hf s).sub
      (NoNegJump.summable_residual hf t)).abs
  have hbound_sum : Summable (fun r : I =>
      (1 + |a|) * |residual f r s - residual f r t|) :=
    hh_sum.mul_left (1 + |a|)
  have hrewrite : ∀ ε : ℝ, cutoffCode c a ε f s t =
      (∑' r : I, term ε r) + a * continuousPartDist f s t := by
    intro ε
    exact cutoffCode_eq_sum hf hst a c hc ε
  have hterm : Tendsto (fun ε => ∑' r : I, term ε r) (𝓝[>] (0 : ℝ))
      (𝓝 (∑' r : I, c |residual f r s - residual f r t|
          (f r - Function.leftLim f r))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := term)
      (g := fun r : I => c |residual f r s - residual f r t|
        (f r - Function.leftLim f r))
      (bound := fun r : I => (1 + |a|) * |residual f r s - residual f r t|)
      hbound_sum ?_ ?_
    · intro r
      by_cases hΔ : 0 < f r - Function.leftLim f r
      · have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < f r - Function.leftLim f r :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hΔ)
        refine (tendsto_const_nhds (x := c |residual f r s - residual f r t|
            (f r - Function.leftLim f r))).congr' ?_
        filter_upwards [hev] with ε hε
        dsimp only [term]
        rw [ite_eq_left hε]
      · have hΔ0 : f r - Function.leftLim f r = 0 :=
          le_antisymm (le_of_not_gt hΔ) (sub_nonneg.mpr (hf r))
        have hres0 : |residual f r s - residual f r t| = 0 := by
          have hs0 : residual f r s = 0 := by
            have hmem := cutoff_residual_mem_Icc hf r s
            rw [hΔ0] at hmem
            exact le_antisymm hmem.2 hmem.1
          have ht0 : residual f r t = 0 := by
            have hmem := cutoff_residual_mem_Icc hf r t
            rw [hΔ0] at hmem
            exact le_antisymm hmem.2 hmem.1
          rw [hs0, ht0, sub_self, abs_zero]
        have hc00 : c 0 0 = 0 := by
          have h := hc 0 0 le_rfl le_rfl
          exact abs_eq_zero.mp (le_antisymm h (abs_nonneg (c 0 0)))
        have hconst : ∀ᶠ ε in 𝓝[>] (0 : ℝ), term ε r = 0 := by
          filter_upwards [self_mem_nhdsWithin] with ε hε
          dsimp only [term]
          rw [hΔ0, ite_eq_right (not_lt.mpr hε.le), hres0, mul_zero]
        have hval : c |residual f r s - residual f r t| (f r - Function.leftLim f r) = 0 := by
          rw [hres0, hΔ0, hc00]
        rw [hval]
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
        filter_upwards [hconst] with ε hε
        exact hε.symm
    · filter_upwards with ε
      intro r
      dsimp only [term]
      have hh0 : 0 ≤ |residual f r s - residual f r t| := abs_nonneg _
      have hle : |residual f r s - residual f r t| ≤ f r - Function.leftLim f r :=
        cutoff_abs_sub_residual_le hf r s t
      by_cases hc' : ε < f r - Function.leftLim f r
      · rw [ite_eq_left hc', Real.norm_eq_abs]
        have h1 : |c |residual f r s - residual f r t| (f r - Function.leftLim f r)| ≤
            |residual f r s - residual f r t| := hc _ _ hh0 hle
        have h1a : 0 ≤ 1 + |a| := by positivity
        nlinarith [abs_nonneg a]
      · rw [ite_eq_right hc', Real.norm_eq_abs, abs_mul, abs_abs]
        have h1a : 0 ≤ 1 + |a| := by positivity
        nlinarith [abs_nonneg a]
  have hlim := hterm.add (tendsto_const_nhds (x := a * continuousPartDist f s t))
  refine hlim.congr' ?_
  filter_upwards with ε
  exact (hrewrite ε).symm

theorem NoNegJump.tendsto_cutoffCode_dist (hf : NoNegJump f) (hst : s ≤ t) (a : ℝ) :
    Tendsto (fun ε => cutoffCode distCost a ε f s t) (𝓝[>] 0) (𝓝 (pathLoopDist a f s t)) := by
  have h := tendsto_cutoffCode_general hf hst a distCost
    (fun h Δ hh0 hhΔ => cutoff_abs_distCost_le hh0 hhΔ)
  have hEq : (∑' r : I, distCost |residual f r s - residual f r t|
      (f r - Function.leftLim f r)) + a * continuousPartDist f s t = pathLoopDist a f s t := by
    simp only [pathLoopDist, cycleDist, distCost]
  rw [hEq] at h
  exact h

theorem NoNegJump.tendsto_cutoffCode_var (hf : NoNegJump f) (hst : s ≤ t) (a : ℝ) :
    Tendsto (fun ε => cutoffCode varCost a ε f s t) (𝓝[>] 0) (𝓝 (pathLabelVar a f s t)) := by
  have h := tendsto_cutoffCode_general hf hst a varCost
    (fun h Δ hh0 hhΔ => cutoff_abs_varCost_le hh0 hhΔ)
  have hEq : (∑' r : I, varCost |residual f r s - residual f r t|
      (f r - Function.leftLim f r)) + a * continuousPartDist f s t = pathLabelVar a f s t := by
    simp only [pathLabelVar, varCost]
  rw [hEq] at h
  exact h

private lemma cutoff_continuousAt_zero (p : D 1 ℝ) : ContinuousAt p (0 : I) := by
  have hright : ContinuousWithinAt p (Set.Ioi (0 : I)) (0 : I) :=
    (isCadlag p).isRightContinuous (0 : I)
  rw [continuousWithinAt_Ioi_iff_Ici] at hright
  have huniv : Set.Ici (0 : I) = Set.univ := by
    ext x
    exact ⟨fun _ => Set.mem_univ x, fun _ => x.2.1⟩
  rw [huniv, continuousWithinAt_univ] at hright
  exact hright

private lemma cutoff_tendsto_pathHeight {g : ℕ → D 1 ℝ} {p : D 1 ℝ}
    (hg : Tendsto g atTop (𝓝 p)) {s t : I} (hst : s ≤ t)
    (hs : ContinuousAt p s) (ht : ContinuousAt p t) :
    Tendsto (fun n => pathHeight (g n) s t) atTop (𝓝 (pathHeight p s t)) := by
  have h0 : ContinuousAt p (0 : I) := cutoff_continuousAt_zero p
  have hinf0 : Tendsto (fun n => pathInf (g n) 0 s) atTop (𝓝 (pathInf p 0 s)) :=
    tendsto_pathInf hg (show (0 : I) ≤ s from s.2.1) h0 hs
  have hinf : Tendsto (fun n => pathInf (g n) s t) atTop (𝓝 (pathInf p s t)) :=
    tendsto_pathInf hg hst hs ht
  have hgs : Tendsto (fun n => g n s) atTop (𝓝 (p s)) :=
    (continuousAt_eval hs).tendsto.comp hg
  have hgt : Tendsto (fun n => g n t) atTop (𝓝 (p t)) :=
    (continuousAt_eval ht).tendsto.comp hg
  have hmax : Tendsto (fun n => max (pathInf (g n) 0 s) (pathInf (g n) s t)) atTop
      (𝓝 (max (pathInf p 0 s) (pathInf p s t))) :=
    hinf0.max hinf
  have h1 : Tendsto (fun n => g n s - max (pathInf (g n) 0 s) (pathInf (g n) s t))
      atTop (𝓝 (p s - max (pathInf p 0 s) (pathInf p s t))) :=
    hgs.sub hmax
  have h2 : Tendsto (fun n => g n t - pathInf (g n) s t) atTop
      (𝓝 (p t - pathInf p s t)) :=
    hgt.sub hinf
  unfold pathHeight
  exact h1.add h2

private lemma cutoff_continuous_distCost_prod :
    Continuous (fun p : ℝ × ℝ => distCost p.1 p.2) := by
  unfold distCost
  exact continuous_fst.min (continuous_snd.sub continuous_fst)

private lemma cutoff_continuous_distCost_fst (a : ℝ) :
    Continuous (fun x : ℝ × ℝ × ℝ =>
      distCost |x.1 - x.2.1| x.2.2 - a * |x.1 - x.2.1|) := by
  have hx1 : Continuous (fun x : ℝ × ℝ × ℝ => x.1) := continuous_fst
  have hx2 : Continuous (fun x : ℝ × ℝ × ℝ => x.2.1) :=
    continuous_fst.comp continuous_snd
  have hx3 : Continuous (fun x : ℝ × ℝ × ℝ => x.2.2) :=
    continuous_snd.comp continuous_snd
  have hh : Continuous (fun x : ℝ × ℝ × ℝ => |x.1 - x.2.1|) :=
    continuous_abs.comp (hx1.sub hx2)
  have hdc : Continuous (fun x : ℝ × ℝ × ℝ =>
      distCost |x.1 - x.2.1| x.2.2) :=
    cutoff_continuous_distCost_prod.comp (hh.prodMk hx3)
  exact hdc.sub (continuous_const.mul hh)

private lemma cutoff_continuous_varCost_max (a ε : ℝ) (hε : 0 < ε) :
    Continuous (fun x : ℝ × ℝ × ℝ =>
      |x.1 - x.2.1| - |x.1 - x.2.1| ^ 2 / max x.2.2 ε - a * |x.1 - x.2.1|) := by
  have hx1 : Continuous (fun x : ℝ × ℝ × ℝ => x.1) := continuous_fst
  have hx2 : Continuous (fun x : ℝ × ℝ × ℝ => x.2.1) :=
    continuous_fst.comp continuous_snd
  have hx3 : Continuous (fun x : ℝ × ℝ × ℝ => x.2.2) :=
    continuous_snd.comp continuous_snd
  have hh : Continuous (fun x : ℝ × ℝ × ℝ => |x.1 - x.2.1|) :=
    continuous_abs.comp (hx1.sub hx2)
  have hden : Continuous (fun x : ℝ × ℝ × ℝ => max x.2.2 ε) :=
    hx3.max continuous_const
  have hne : ∀ x : ℝ × ℝ × ℝ, max x.2.2 ε ≠ 0 := by
    intro x
    have hle : ε ≤ max x.2.2 ε := le_max_right _ _
    linarith
  have hdiv : Continuous (fun x : ℝ × ℝ × ℝ =>
      |x.1 - x.2.1| ^ 2 / max x.2.2 ε) :=
    (hh.pow 2).div hden hne
  exact (hh.sub hdiv).sub (continuous_const.mul hh)

/-- The code with cutoff `ε` is continuous along a sequence converging to `f` if `s` and `t` are continuity
times of `f` and if `f` has no jump of size `ε`. The paths `g n` may have negative jumps. -/
theorem tendsto_cutoffCode_dist_path {g : ℕ → D 1 ℝ} (hg : Tendsto g atTop (𝓝 f)) (hst : s ≤ t)
    (hs : ContinuousAt f s) (ht : ContinuousAt f t) {ε : ℝ} (hε : 0 < ε)
    (hjump : ∀ r : I, f r - Function.leftLim f r ≠ ε) (a : ℝ) :
    Tendsto (fun n => cutoffCode distCost a ε (g n) s t) atTop (𝓝 (cutoffCode distCost a ε f s t)) := by
  let F : ℝ × ℝ × ℝ → ℝ := fun x =>
    distCost |x.1 - x.2.1| x.2.2 - a * |x.1 - x.2.1|
  have hF : Continuous F := cutoff_continuous_distCost_fst a
  have hsum := tendsto_tsum_largeJumps hg hs ht hε hjump hF
  have hph := cutoff_tendsto_pathHeight hg hst hs ht
  have hlim : Tendsto (fun n =>
      (∑' r : I, if ε < g n r - Function.leftLim (g n) r then
        F (residual (g n) r s, residual (g n) r t,
          g n r - Function.leftLim (g n) r) else 0) +
      a * pathHeight (g n) s t) atTop
      (𝓝 ((∑' r : I, if ε < f r - Function.leftLim f r then
        F (residual f r s, residual f r t,
          f r - Function.leftLim f r) else 0) +
      a * pathHeight f s t)) :=
    hsum.add ((tendsto_const_nhds (x := a)).mul hph)
  dsimp only [F] at hlim
  simpa only [cutoffCode] using hlim

/-- The code with cutoff `ε` is continuous along a sequence converging to `f` if `s` and `t` are continuity
times of `f` and if `f` has no jump of size `ε`. The paths `g n` may have negative jumps. -/
theorem tendsto_cutoffCode_var_path {g : ℕ → D 1 ℝ} (hg : Tendsto g atTop (𝓝 f)) (hst : s ≤ t)
    (hs : ContinuousAt f s) (ht : ContinuousAt f t) {ε : ℝ} (hε : 0 < ε)
    (hjump : ∀ r : I, f r - Function.leftLim f r ≠ ε) (a : ℝ) :
    Tendsto (fun n => cutoffCode varCost a ε (g n) s t) atTop (𝓝 (cutoffCode varCost a ε f s t)) := by
  classical
  let F : ℝ × ℝ × ℝ → ℝ := fun x =>
    |x.1 - x.2.1| - |x.1 - x.2.1| ^ 2 / max x.2.2 ε - a * |x.1 - x.2.1|
  have hF : Continuous F := cutoff_continuous_varCost_max a ε hε
  have hsum := tendsto_tsum_largeJumps hg hs ht hε hjump hF
  have hph := cutoff_tendsto_pathHeight hg hst hs ht
  have hlim : Tendsto (fun n =>
      (∑' r : I, if ε < g n r - Function.leftLim (g n) r then
        F (residual (g n) r s, residual (g n) r t,
          g n r - Function.leftLim (g n) r) else 0) +
      a * pathHeight (g n) s t) atTop
      (𝓝 ((∑' r : I, if ε < f r - Function.leftLim f r then
        F (residual f r s, residual f r t,
          f r - Function.leftLim f r) else 0) +
      a * pathHeight f s t)) :=
    hsum.add ((tendsto_const_nhds (x := a)).mul hph)
  have hcode : ∀ p : D 1 ℝ, cutoffCode varCost a ε p s t =
      (∑' r : I, if ε < p r - Function.leftLim p r then
        F (residual p r s, residual p r t, p r - Function.leftLim p r) else 0) +
      a * pathHeight p s t := by
    intro p
    unfold cutoffCode
    have hsum' : (∑' r : I, if ε < p r - Function.leftLim p r then
        varCost |residual p r s - residual p r t| (p r - Function.leftLim p r) -
          a * |residual p r s - residual p r t| else 0) =
        ∑' r : I, if ε < p r - Function.leftLim p r then
          F (residual p r s, residual p r t, p r - Function.leftLim p r) else 0 := by
      apply tsum_congr
      intro r
      by_cases hc' : ε < p r - Function.leftLim p r
      · rw [ite_eq_left hc', ite_eq_left hc']
        dsimp only [F, varCost]
        rw [max_eq_left hc'.le]
      · rw [ite_eq_right hc', ite_eq_right hc']
    rw [hsum']
  rw [← hcode f] at hlim
  refine hlim.congr' ?_
  filter_upwards with n
  exact (hcode (g n)).symm

end LevyMaps
