module

public import LevyMaps.Proofs.Looptree.PathDistance

/-!
# The variance of the label increments

Given the path, the variance of `Z^a_s - Z^a_t`: the sum over all jumps of the variances of the increments
of Brownian bridges, plus `a` times the tree distance of the continuous part.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory BGW.Skorokhod
open scoped unitInterval Classical

/-- The variance of `Z^a_s - Z^a_t` given the path `f`: the sum over the jumps `Δ_r` of `h - h² / Δ_r`,
where `h = |R_r^s - R_r^t|`, plus `a d_C(s,t)`. -/
def pathLabelVar (a : ℝ) (f : D 1 ℝ) (s t : I) : ℝ :=
  (∑' r : I, (|residual f r s - residual f r t| -
    |residual f r s - residual f r t| ^ 2 / (f r - Function.leftLim f r))) + a * continuousPartDist f s t

variable {f : D 1 ℝ}

/-! ### Elementary bounds for one jump -/

private lemma pathImage_bddBelow (s t : I) : BddBelow (f '' Icc s t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨f 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (f u) (f 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma pathInf_le {s t u : I} (hu : u ∈ Icc s t) : pathInf f s t ≤ f u := by
  unfold pathInf
  exact csInf_le (pathImage_bddBelow s t) ⟨u, hu, rfl⟩

private lemma pathInf_self (t : I) : pathInf f t t = f t := by
  apply le_antisymm
  · exact pathInf_le ⟨le_rfl, le_rfl⟩
  · refine le_csInf (s := f '' Icc t t) ?_ ?_
    · exact ⟨f t, t, ⟨le_rfl, le_rfl⟩, rfl⟩
    · rintro y ⟨u, hu, rfl⟩
      have : u = t := le_antisymm hu.2 hu.1
      rw [this]

private lemma residual_nonneg (hf : NoNegJump f) (r t : I) : 0 ≤ residual f r t := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · exact sub_nonneg.mpr hprec.2
    · subst r
      rw [pathInf_self]
      exact sub_nonneg.mpr (hf t)
  · exact le_rfl

private lemma residual_le_jump (hf : NoNegJump f) (r t : I) :
    residual f r t ≤ f r - Function.leftLim f r := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · have hle : pathInf f r t ≤ f r := pathInf_le ⟨le_rfl, hprec.1.le⟩
      linarith
    · subst r
      rw [pathInf_self]
  · exact sub_nonneg.mpr (hf r)

private lemma residual_mem_Icc (hf : NoNegJump f) (r t : I) :
    residual f r t ∈ Icc 0 (f r - Function.leftLim f r) :=
  ⟨residual_nonneg hf r t, residual_le_jump hf r t⟩

private lemma abs_sub_le_of_mem_Icc {x p q : ℝ} (hp : p ∈ Icc 0 x) (hq : q ∈ Icc 0 x) :
    |p - q| ≤ x := by
  rw [abs_le]
  constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]

private lemma pathLabelTerm_nonneg {x h : ℝ} (hx : 0 ≤ x) (hh0 : 0 ≤ h) (hhx : h ≤ x) :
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

private lemma pathLabelTerm_le_abs {x h : ℝ} (hx : 0 ≤ x) :
    h - h ^ 2 / x ≤ h := by
  have hdiv : 0 ≤ h ^ 2 / x := div_nonneg (sq_nonneg h) hx
  linarith

private lemma pathLabelTerm_le_cycleDist (x h : ℝ) (hx : 0 ≤ x) (hh0 : 0 ≤ h) (hhx : h ≤ x) :
    h - h ^ 2 / x ≤ min h (x - h) := by
  apply le_min
  · exact pathLabelTerm_le_abs hx
  · rcases eq_or_lt_of_le hx with rfl | hxpos
    · have hh0' : h = 0 := le_antisymm hhx hh0
      simp [hh0']
    · have hmul : x * (h - h ^ 2 / x) ≤ x * (x - h) := by
        rw [mul_sub, mul_div_cancel₀ (h ^ 2) hxpos.ne']
        nlinarith [sq_nonneg (x - h)]
      exact (mul_le_mul_iff_of_pos_left hxpos).mp hmul

private lemma pathLabelTerm_triangle (x u v w : ℝ) (hx : 0 ≤ x)
    (hu : u ∈ Icc 0 x) (hv : v ∈ Icc 0 x) (hw : w ∈ Icc 0 x) :
    |u - w| - |u - w| ^ 2 / x ≤
      (|u - v| - |u - v| ^ 2 / x) + (|v - w| - |v - w| ^ 2 / x) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hu0 : u = 0 := le_antisymm hu.2 hu.1
    have hv0 : v = 0 := le_antisymm hv.2 hv.1
    have hw0 : w = 0 := le_antisymm hw.2 hw.1
    subst u
    subst v
    subst w
    simp
  · have hxterm : ∀ h : ℝ, x * (h - h ^ 2 / x) = x * h - h ^ 2 := by
      intro h
      rw [mul_sub, mul_div_cancel₀ (h ^ 2) hxpos.ne']
    suffices hscaled :
        x * (|u - w| - |u - w| ^ 2 / x) ≤
          x * ((|u - v| - |u - v| ^ 2 / x) +
            (|v - w| - |v - w| ^ 2 / x)) by
      exact le_of_mul_le_mul_left hscaled hxpos
    rw [mul_add]
    simp only [hxterm]
    rcases le_total u v with huv | hvu <;> rcases le_total v w with hvw | hwv
    · rw [abs_of_nonpos (sub_nonpos.mpr huv),
        abs_of_nonpos (sub_nonpos.mpr hvw),
        abs_of_nonpos (sub_nonpos.mpr (huv.trans hvw))]
      have h1 : 0 ≤ v - u := sub_nonneg.mpr huv
      have h2 : 0 ≤ w - v := sub_nonneg.mpr hvw
      nlinarith [mul_nonneg h1 h2]
    · rcases le_total u w with huw | hwu
      · rw [abs_of_nonpos (sub_nonpos.mpr huv),
          abs_of_nonneg (sub_nonneg.mpr hwv),
          abs_of_nonpos (sub_nonpos.mpr huw)]
        have h1 : 0 ≤ v - w := sub_nonneg.mpr hwv
        have h2 : 0 ≤ x - (v - u) := by linarith [hv.2, hu.1]
        nlinarith [mul_nonneg h1 h2]
      · rw [abs_of_nonpos (sub_nonpos.mpr huv),
          abs_of_nonneg (sub_nonneg.mpr hwv),
          abs_of_nonneg (sub_nonneg.mpr hwu)]
        have h1 : 0 ≤ v - u := sub_nonneg.mpr huv
        have h2 : 0 ≤ x - (v - w) := by linarith [hv.2, hw.1]
        nlinarith [mul_nonneg h1 h2]
    · rcases le_total u w with huw | hwu
      · rw [abs_of_nonneg (sub_nonneg.mpr hvu),
          abs_of_nonpos (sub_nonpos.mpr hvw),
          abs_of_nonpos (sub_nonpos.mpr huw)]
        have h1 : 0 ≤ u - v := sub_nonneg.mpr hvu
        have h2 : 0 ≤ x - (w - v) := by linarith [hw.2, hv.1]
        nlinarith [mul_nonneg h1 h2]
      · rw [abs_of_nonneg (sub_nonneg.mpr hvu),
          abs_of_nonpos (sub_nonpos.mpr hvw),
          abs_of_nonneg (sub_nonneg.mpr hwu)]
        have h1 : 0 ≤ w - v := sub_nonneg.mpr hvw
        have h2 : 0 ≤ x - (u - v) := by linarith [hu.2, hv.1]
        nlinarith [mul_nonneg h1 h2]
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu),
        abs_of_nonneg (sub_nonneg.mpr hwv),
        abs_of_nonneg (sub_nonneg.mpr (hwv.trans hvu))]
      have h1 : 0 ≤ u - v := sub_nonneg.mpr hvu
      have h2 : 0 ≤ v - w := sub_nonneg.mpr hwv
      nlinarith [mul_nonneg h1 h2]

private lemma pathLabelTerm_eq_pair (x p q : ℝ) :
    |p - q| - |p - q| ^ 2 / x =
      (p - p ^ 2 / x) + (q - q ^ 2 / x) -
        2 * (min p q - p * q / x) := by
  rcases le_total p q with hpq | hqp
  · simp only [min_eq_left hpq, abs_of_nonpos (sub_nonpos.mpr hpq), div_eq_mul_inv]
    ring
  · simp only [min_eq_right hqp, abs_of_nonneg (sub_nonneg.mpr hqp), div_eq_mul_inv]
    ring

private lemma summable_residual_var (hf : NoNegJump f) (t : I) :
    Summable fun r : I =>
      residual f r t - residual f r t ^ 2 / (f r - Function.leftLim f r) := by
  have hsum := NoNegJump.summable_residual hf t
  refine hsum.of_nonneg_of_le ?_ ?_
  · intro r
    exact pathLabelTerm_nonneg (sub_nonneg.mpr (hf r))
      (residual_nonneg hf r t) (residual_le_jump hf r t)
  · intro r
    exact pathLabelTerm_le_abs (sub_nonneg.mpr (hf r))

private lemma summable_cycleDist_term (hf : NoNegJump f) (s t : I) :
    Summable fun r : I => cycleDist f r (residual f r s) (residual f r t) := by
  have habs : Summable fun r : I => |residual f r s - residual f r t| :=
    ((NoNegJump.summable_residual hf s).sub
      (NoNegJump.summable_residual hf t)).abs
  refine habs.of_nonneg_of_le ?_ ?_
  · intro r
    have hhx : |residual f r s - residual f r t| ≤ f r - Function.leftLim f r :=
      abs_sub_le_of_mem_Icc (residual_mem_Icc hf r s) (residual_mem_Icc hf r t)
    simpa [cycleDist] using le_min (abs_nonneg (residual f r s - residual f r t))
      (sub_nonneg.mpr hhx)
  · intro r
    simp [cycleDist]

private lemma min_sub_mul_div_nonneg {x p q : ℝ} (hx : 0 ≤ x)
    (hp : p ∈ Icc 0 x) (hq : q ∈ Icc 0 x) :
    0 ≤ min p q - p * q / x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hp0 : p = 0 := le_antisymm hp.2 hp.1
    have hq0 : q = 0 := le_antisymm hq.2 hq.1
    simp [hp0, hq0]
  · rcases le_total p q with hpq | hqp
    · rw [min_eq_left hpq]
      have hpq_le : p * q / x ≤ p := by
        rw [div_le_iff₀ hxpos]
        exact mul_le_mul_of_nonneg_left hq.2 hp.1
      linarith
    · rw [min_eq_right hqp]
      have hpq_le : p * q / x ≤ q := by
        rw [div_le_iff₀ hxpos]
        have hle : q * p ≤ q * x := mul_le_mul_of_nonneg_left hp.2 hq.1
        simpa [mul_comm] using hle
      linarith

private lemma min_sub_mul_div_le_left {x p q : ℝ} (hx : 0 ≤ x)
    (hp : p ∈ Icc 0 x) (hq : q ∈ Icc 0 x) :
    min p q - p * q / x ≤ p := by
  have hdiv : 0 ≤ p * q / x := div_nonneg (mul_nonneg hp.1 hq.1) hx
  have hmin : min p q ≤ p := min_le_left _ _
  linarith

private lemma summable_min_var (hf : NoNegJump f) (s t : I) :
    Summable fun r : I =>
      min (residual f r s) (residual f r t) -
        residual f r s * residual f r t / (f r - Function.leftLim f r) := by
  have hsum := NoNegJump.summable_residual hf s
  refine hsum.of_nonneg_of_le ?_ ?_
  · intro r
    exact min_sub_mul_div_nonneg (sub_nonneg.mpr (hf r))
      (residual_mem_Icc hf r s) (residual_mem_Icc hf r t)
  · intro r
    exact min_sub_mul_div_le_left (sub_nonneg.mpr (hf r))
      (residual_mem_Icc hf r s) (residual_mem_Icc hf r t)

private lemma continuousPartDist_self (s : I) : continuousPartDist f s s = 0 := by
  unfold continuousPartDist
  have himg : continuousPart f '' uIcc s s = {continuousPart f s} := by
    rw [uIcc_self]
    ext y
    simp
  rw [himg, csInf_singleton]
  ring

private lemma continuousPartDist_comm (s t : I) :
    continuousPartDist f s t = continuousPartDist f t s := by
  unfold continuousPartDist
  rw [uIcc_comm s t]
  ring

private lemma continuousPartDist_triangle (hf : NoNegJump f) (s t u : I) :
    continuousPartDist f s u ≤ continuousPartDist f s t + continuousPartDist f t u := by
  let C : ContinuousMap I ℝ := ⟨continuousPart f, NoNegJump.continuous_continuousPart hf⟩
  have h := TreeCoding.treeDist_triangle C s t u
  have hsu : TreeCoding.treeDist C s u = continuousPartDist f s u := rfl
  have hst : TreeCoding.treeDist C s t = continuousPartDist f s t := rfl
  have htu : TreeCoding.treeDist C t u = continuousPartDist f t u := rfl
  rwa [hsu, hst, htu] at h

/-- The variances over the jumps are summable. -/
theorem NoNegJump.summable_pathLabelVar (hf : NoNegJump f) (s t : I) :
    Summable fun r : I => |residual f r s - residual f r t| -
      |residual f r s - residual f r t| ^ 2 / (f r - Function.leftLim f r) := by
  have habs : Summable fun r : I => |residual f r s - residual f r t| :=
    ((NoNegJump.summable_residual hf s).sub
      (NoNegJump.summable_residual hf t)).abs
  refine habs.of_nonneg_of_le ?_ ?_
  · intro r
    exact pathLabelTerm_nonneg (sub_nonneg.mpr (hf r))
      (abs_nonneg (residual f r s - residual f r t))
      (abs_sub_le_of_mem_Icc (residual_mem_Icc hf r s) (residual_mem_Icc hf r t))
  · intro r
    exact pathLabelTerm_le_abs (sub_nonneg.mpr (hf r))

/-- The variance of a label increment is at most the looptree distance. -/
theorem NoNegJump.pathLabelVar_le_pathLoopDist (hf : NoNegJump f) (a : ℝ) (s t : I) :
    pathLabelVar a f s t ≤ pathLoopDist a f s t := by
  have hsum_var := NoNegJump.summable_pathLabelVar hf s t
  have hsum_cycle := summable_cycleDist_term hf s t
  have hterm : ∀ r : I,
      |residual f r s - residual f r t| -
        |residual f r s - residual f r t| ^ 2 / (f r - Function.leftLim f r) ≤
      cycleDist f r (residual f r s) (residual f r t) := by
    intro r
    have hx : 0 ≤ f r - Function.leftLim f r := sub_nonneg.mpr (hf r)
    have hh0 : 0 ≤ |residual f r s - residual f r t| :=
      abs_nonneg (residual f r s - residual f r t)
    have hhx : |residual f r s - residual f r t| ≤ f r - Function.leftLim f r :=
      abs_sub_le_of_mem_Icc (residual_mem_Icc hf r s) (residual_mem_Icc hf r t)
    simpa [cycleDist] using pathLabelTerm_le_cycleDist (f r - Function.leftLim f r)
      |residual f r s - residual f r t| hx hh0 hhx
  have htsum := hsum_var.tsum_le_tsum hterm hsum_cycle
  unfold pathLabelVar pathLoopDist
  exact add_le_add htsum le_rfl

private lemma pathLabelVar_self (a : ℝ) (s : I) : pathLabelVar a f s s = 0 := by
  unfold pathLabelVar
  have hterm : ∀ r : I,
      |residual f r s - residual f r s| -
        |residual f r s - residual f r s| ^ 2 / (f r - Function.leftLim f r) = 0 := by
    intro r
    simp
  rw [tsum_congr hterm, tsum_zero, continuousPartDist_self s]
  ring

private lemma pathLabelVar_comm (a : ℝ) (s t : I) :
    pathLabelVar a f s t = pathLabelVar a f t s := by
  unfold pathLabelVar
  have hterm : ∀ r : I,
      |residual f r s - residual f r t| -
        |residual f r s - residual f r t| ^ 2 / (f r - Function.leftLim f r) =
      |residual f r t - residual f r s| -
        |residual f r t - residual f r s| ^ 2 / (f r - Function.leftLim f r) := by
    intro r
    rw [abs_sub_comm (residual f r s) (residual f r t)]
  rw [tsum_congr hterm, continuousPartDist_comm s t]

private lemma pathLabelVar_triangle (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a) (s t u : I) :
    pathLabelVar a f s u ≤ pathLabelVar a f s t + pathLabelVar a f t u := by
  have hsum_su := NoNegJump.summable_pathLabelVar hf s u
  have hsum_st := NoNegJump.summable_pathLabelVar hf s t
  have hsum_tu := NoNegJump.summable_pathLabelVar hf t u
  have hterm : ∀ r : I,
      |residual f r s - residual f r u| -
        |residual f r s - residual f r u| ^ 2 / (f r - Function.leftLim f r) ≤
      (|residual f r s - residual f r t| -
        |residual f r s - residual f r t| ^ 2 / (f r - Function.leftLim f r)) +
      (|residual f r t - residual f r u| -
        |residual f r t - residual f r u| ^ 2 / (f r - Function.leftLim f r)) := by
    intro r
    exact pathLabelTerm_triangle (f r - Function.leftLim f r)
      (residual f r s) (residual f r t) (residual f r u)
      (sub_nonneg.mpr (hf r))
      (residual_mem_Icc hf r s) (residual_mem_Icc hf r t) (residual_mem_Icc hf r u)
  have htsum :
      (∑' r : I, (|residual f r s - residual f r u| -
        |residual f r s - residual f r u| ^ 2 / (f r - Function.leftLim f r))) ≤
      (∑' r : I, (|residual f r s - residual f r t| -
        |residual f r s - residual f r t| ^ 2 / (f r - Function.leftLim f r))) +
      (∑' r : I, (|residual f r t - residual f r u| -
        |residual f r t - residual f r u| ^ 2 / (f r - Function.leftLim f r))) := by
    calc
      (∑' r : I, (|residual f r s - residual f r u| -
          |residual f r s - residual f r u| ^ 2 / (f r - Function.leftLim f r))) ≤
          ∑' r : I,
            ((|residual f r s - residual f r t| -
              |residual f r s - residual f r t| ^ 2 / (f r - Function.leftLim f r)) +
            (|residual f r t - residual f r u| -
              |residual f r t - residual f r u| ^ 2 /
                (f r - Function.leftLim f r))) :=
        hsum_su.tsum_le_tsum hterm (hsum_st.add hsum_tu)
      _ = (∑' r : I, (|residual f r s - residual f r t| -
            |residual f r s - residual f r t| ^ 2 / (f r - Function.leftLim f r))) +
          (∑' r : I, (|residual f r t - residual f r u| -
            |residual f r t - residual f r u| ^ 2 / (f r - Function.leftLim f r))) :=
        hsum_st.tsum_add hsum_tu
  have htree := continuousPartDist_triangle hf s t u
  have htree' : a * continuousPartDist f s u ≤
      a * continuousPartDist f s t + a * continuousPartDist f t u := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left htree ha
  unfold pathLabelVar
  linarith

private lemma continuous_pathLabelVar (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a) :
    Continuous (fun p : I × I => pathLabelVar a f p.1 p.2) := by
  obtain ⟨dL, hdL⟩ := NoNegJump.exists_pathLoopDist hf ha
  have hLcont : Continuous (fun p : I × I => pathLoopDist a f p.1 p.2) := by
    have h := dL.continuous_distance
    rwa [hdL] at h
  have hLself : ∀ s : I, pathLoopDist a f s s = 0 := by
    intro s
    have h := congrFun (congrFun hdL s) s
    rw [← h]
    exact dL.self s
  have hVle : ∀ x y : I, pathLabelVar a f x y ≤ pathLoopDist a f x y :=
    fun x y => NoNegJump.pathLabelVar_le_pathLoopDist hf a x y
  rw [continuous_iff_continuousAt]
  rintro ⟨s0, t0⟩
  have hla : Tendsto (fun p : I × I => pathLoopDist a f p.1 s0) (𝓝 (s0, t0)) (𝓝 0) := by
    have hcont : Continuous (fun p : I × I => pathLoopDist a f p.1 s0) :=
      hLcont.comp (continuous_fst.prodMk continuous_const)
    simpa [hLself s0] using (hcont.continuousAt (x := (s0, t0))).tendsto
  have hlb : Tendsto (fun p : I × I => pathLoopDist a f p.2 t0) (𝓝 (s0, t0)) (𝓝 0) := by
    have hcont : Continuous (fun p : I × I => pathLoopDist a f p.2 t0) :=
      hLcont.comp (continuous_snd.prodMk continuous_const)
    simpa [hLself t0] using (hcont.continuousAt (x := (s0, t0))).tendsto
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) (by simpa using hla.add hlb)
  rw [Real.dist_eq]
  have hbound : |pathLabelVar a f p.1 p.2 - pathLabelVar a f s0 t0| ≤
      pathLabelVar a f p.1 s0 + pathLabelVar a f p.2 t0 := by
    have h1 := pathLabelVar_triangle hf ha p.1 s0 p.2
    have h2 := pathLabelVar_triangle hf ha s0 t0 p.2
    rw [pathLabelVar_comm a t0 p.2] at h2
    have h3 := pathLabelVar_triangle hf ha s0 p.1 t0
    have h4 := pathLabelVar_triangle hf ha p.1 p.2 t0
    rw [pathLabelVar_comm a s0 p.1] at h3
    have hleft : pathLabelVar a f p.1 p.2 - pathLabelVar a f s0 t0 ≤
        pathLabelVar a f p.1 s0 + pathLabelVar a f p.2 t0 := by linarith
    have hright : pathLabelVar a f s0 t0 - pathLabelVar a f p.1 p.2 ≤
        pathLabelVar a f p.1 s0 + pathLabelVar a f p.2 t0 := by linarith
    exact abs_le.mpr ⟨by linarith [hright], hleft⟩
  calc
    |pathLabelVar a f p.1 p.2 - pathLabelVar a f s0 t0| ≤
        pathLabelVar a f p.1 s0 + pathLabelVar a f p.2 t0 := hbound
    _ ≤ pathLoopDist a f p.1 s0 + pathLoopDist a f p.2 t0 :=
      add_le_add (hVle _ _) (hVle _ _)

/-- The variance is a continuous pseudo-distance on `[0,1]`. -/
theorem NoNegJump.exists_pathLabelVar (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a) :
    ∃ d : CodedMetricMeasure.ContinuousPseudometric I, d.distance = pathLabelVar a f := by
  exact ⟨
    { distance := pathLabelVar a f
      self := fun s => pathLabelVar_self a s
      comm := fun s t => pathLabelVar_comm a s t
      triangle := fun s t u => pathLabelVar_triangle hf ha s t u
      continuous_distance := continuous_pathLabelVar hf ha },
    rfl⟩

/-- The variance of an increment in terms of the covariances. -/
theorem NoNegJump.pathLabelVar_eq (hf : NoNegJump f) (a : ℝ) (s t : I) :
    pathLabelVar a f s t =
      a * continuousPartDist f s t +
      ((∑' r : I, (residual f r s - residual f r s ^ 2 / (f r - Function.leftLim f r))) +
        (∑' r : I, (residual f r t - residual f r t ^ 2 / (f r - Function.leftLim f r))) -
        2 * ∑' r : I, (min (residual f r s) (residual f r t) -
          residual f r s * residual f r t / (f r - Function.leftLim f r))) := by
  let F : I → ℝ := fun r =>
    |residual f r s - residual f r t| -
      |residual f r s - residual f r t| ^ 2 / (f r - Function.leftLim f r)
  let A : I → ℝ := fun r =>
    residual f r s - residual f r s ^ 2 / (f r - Function.leftLim f r)
  let B : I → ℝ := fun r =>
    residual f r t - residual f r t ^ 2 / (f r - Function.leftLim f r)
  let M : I → ℝ := fun r =>
    min (residual f r s) (residual f r t) -
      residual f r s * residual f r t / (f r - Function.leftLim f r)
  have hF : Summable F := NoNegJump.summable_pathLabelVar hf s t
  have hA : Summable A := summable_residual_var hf s
  have hB : Summable B := summable_residual_var hf t
  have hM : Summable M := summable_min_var hf s t
  have hsum : (∑' r : I, F r) =
      (∑' r : I, A r) + (∑' r : I, B r) - 2 * ∑' r : I, M r := by
    calc
      (∑' r : I, F r) = ∑' r : I, (A r + B r - 2 * M r) := by
        apply tsum_congr
        intro r
        exact pathLabelTerm_eq_pair (f r - Function.leftLim f r)
          (residual f r s) (residual f r t)
      _ = (∑' r : I, (A r + B r)) - ∑' r : I, 2 * M r :=
        (hA.add hB).tsum_sub (hM.mul_left 2)
      _ = ((∑' r : I, A r) + ∑' r : I, B r) - 2 * ∑' r : I, M r := by
        rw [hA.tsum_add hB, ← tsum_mul_left]
  unfold pathLabelVar
  change (∑' r : I, F r) + a * continuousPartDist f s t =
    a * continuousPartDist f s t +
      ((∑' r : I, A r) + (∑' r : I, B r) - 2 * ∑' r : I, M r)
  rw [hsum]
  ring

end LevyMaps
