module

public import LevyMaps.Proofs.Looptree.PathDistance
public import LevyMaps.Proofs.Looptree.PathDistanceAgreement
public import LevyMaps.Proofs.Theorem12.RegularBridge
public import LevyMaps.Proofs.Theorem12.SeparatingPair

/-!
# Times at distance zero in the looptree
-/

set_option autoImplicit false

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
open scoped NNReal ENNReal unitInterval

private lemma zeroDist_pathImage_nonempty {f : D 1 ℝ} {s t : I} (hst : s ≤ t) :
    (f '' Icc s t).Nonempty :=
  ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩

private lemma zeroDist_pathImage_bddBelow (f : D 1 ℝ) (s t : I) :
    BddBelow (f '' Icc s t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨f 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (f u) (f 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma zeroDist_pathInf_le {f : D 1 ℝ} {s t u : I} (hu : u ∈ Icc s t) :
    pathInf f s t ≤ f u := by
  unfold pathInf
  exact csInf_le (zeroDist_pathImage_bddBelow f s t) ⟨u, hu, rfl⟩

private lemma zeroDist_le_pathInf {f : D 1 ℝ} {s t : I} (hst : s ≤ t) {c : ℝ}
    (hc : ∀ u ∈ Icc s t, c ≤ f u) : c ≤ pathInf f s t := by
  unfold pathInf
  apply le_csInf (zeroDist_pathImage_nonempty hst)
  rintro y ⟨u, hu, rfl⟩
  exact hc u hu

private lemma zeroDist_pathInf_self (f : D 1 ℝ) (t : I) : pathInf f t t = f t := by
  apply le_antisymm
  · exact zeroDist_pathInf_le ⟨le_rfl, le_rfl⟩
  · exact zeroDist_le_pathInf le_rfl fun u hu => by
      have : u = t := le_antisymm hu.2 hu.1
      rw [this]

private lemma zeroDist_residual_nonneg {f : D 1 ℝ} (hf : NoNegJump f) (r t : I) : 0 ≤ residual f r t := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · exact sub_nonneg.mpr hprec.2
    · subst r
      rw [zeroDist_pathInf_self]
      exact sub_nonneg.mpr (hf t)
  · exact le_rfl

private lemma zeroDist_residual_le_jump {f : D 1 ℝ} (hf : NoNegJump f) (r t : I) :
    residual f r t ≤ f r - Function.leftLim f r := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · have hle : pathInf f r t ≤ f r := zeroDist_pathInf_le ⟨le_rfl, hprec.1.le⟩
      linarith
    · subst r
      rw [zeroDist_pathInf_self]
  · exact sub_nonneg.mpr (hf r)

private lemma zeroDist_residual_mem_Icc {f : D 1 ℝ} (hf : NoNegJump f) (r t : I) :
    residual f r t ∈ Icc 0 (f r - Function.leftLim f r) :=
  ⟨zeroDist_residual_nonneg hf r t, zeroDist_residual_le_jump hf r t⟩

private lemma zeroDist_residual_eq_zero_of_lt {f : D 1 ℝ} {r t : I} (htr : t < r) :
    residual f r t = 0 := by
  unfold residual
  have hprec : ¬ Prec f r t := fun h => (not_lt_of_gt htr) h.1
  have hne : r ≠ t := htr.ne'
  rw [ite_eq_right (by simp [hprec, hne])]

private lemma zeroDist_residual_self (f : D 1 ℝ) (r : I) :
    residual f r r = f r - Function.leftLim f r := by
  unfold residual
  rw [ite_eq_left (Or.inr rfl), zeroDist_pathInf_self]

private lemma zeroDist_residual_lt_jump_of_ne {f : D 1 ℝ} (hf : RegularExcursion f)
    {r v : I} (hr : Function.leftLim f r < f r) (hv : v ≠ r) :
    residual f r v < f r - Function.leftLim f r := by
  rcases lt_or_gt_of_ne hv with hvr | hrv
  · rw [zeroDist_residual_eq_zero_of_lt hvr]
    linarith
  · obtain ⟨q, hrq, hqv, hfq⟩ := hf.exists_lt_after r hr v hrv
    have hmin : pathInf f r v ≤ f q := zeroDist_pathInf_le ⟨hrq.le, hqv.le⟩
    have hminlt : pathInf f r v < f r := lt_of_le_of_lt hmin hfq
    unfold residual
    split_ifs with h
    · linarith
    · linarith

private lemma zeroDist_cycleDist_nonneg {f : D 1 ℝ} (hf : NoNegJump f) (r s t : I) :
    0 ≤ cycleDist f r (residual f r s) (residual f r t) := by
  have hΔ : 0 ≤ f r - Function.leftLim f r := sub_nonneg.mpr (hf r)
  have hs := zeroDist_residual_mem_Icc hf r s
  have ht := zeroDist_residual_mem_Icc hf r t
  have hq : |residual f r s - residual f r t| ≤ f r - Function.leftLim f r := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  unfold cycleDist
  exact le_min (abs_nonneg _) (sub_nonneg.mpr hq)

private lemma zeroDist_cycleDist_le_abs (f : D 1 ℝ) (r s t : I) :
    cycleDist f r (residual f r s) (residual f r t) ≤
      |residual f r s - residual f r t| := by
  unfold cycleDist
  exact min_le_left _ _

private lemma zeroDist_summable_loopTerm {f : D 1 ℝ} (hf : NoNegJump f) (s t : I) :
    Summable (fun r : I =>
      cycleDist f r (residual f r s) (residual f r t)) := by
  have habs : Summable (fun r : I => |residual f r s - residual f r t|) :=
    ((NoNegJump.summable_residual hf s).sub
      (NoNegJump.summable_residual hf t)).abs
  exact habs.of_nonneg_of_le
    (fun r => zeroDist_cycleDist_nonneg hf r s t)
    (fun r => zeroDist_cycleDist_le_abs f r s t)

private lemma zeroDist_continuousPartDist_nonneg (f : D 1 ℝ) (s t : I) :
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

private lemma zeroDist_eq_zero_of_tsum_eq_zero {g : I → ℝ} (hs : Summable g)
    (hgn : ∀ r, 0 ≤ g r) (h0 : (∑' r : I, g r) = 0) (r : I) : g r = 0 := by
  have hsplit := hs.tsum_eq_add_tsum_ite r
  have hrest_nonneg : 0 ≤ ∑' k : I, (if k = r then 0 else g k) :=
    tsum_nonneg (fun k => by
      split_ifs with h
      · exact le_rfl
      · exact hgn k)
  have hr_le : g r ≤ 0 := by linarith
  exact le_antisymm hr_le (hgn r)

private lemma zeroDist_tsum_eq_two_of_eq_zero_of_ne {g : I → ℝ} {s t : I} (hst : s ≠ t)
    (hzero : ∀ r, r ≠ s → r ≠ t → g r = 0) :
    (∑' r : I, g r) = g s + g t := by
  classical
  have hfun : g = fun r : I =>
      (if r = s then g s else 0) + (if r = t then g t else 0) := by
    funext r
    by_cases hrs : r = s
    · subst r
      simp [hst]
    · by_cases hrt : r = t
      · subst r
        simp [hrs]
      · simp [hrs, hrt, hzero r hrs hrt]
  calc
    (∑' r : I, g r) = ∑' r : I,
        ((if r = s then g s else 0) + (if r = t then g t else 0)) :=
      tsum_congr (fun r => congr_fun hfun r)
    _ = g s + g t :=
      ((hasSum_ite_eq s (g s)).add (hasSum_ite_eq t (g t))).tsum_eq

private lemma zeroDist_abs_eq_zero_or_jump_of_cycleDist_eq_zero {f : D 1 ℝ}
    (r s t : I) (h : cycleDist f r (residual f r s) (residual f r t) = 0) :
    |residual f r s - residual f r t| = 0 ∨
      |residual f r s - residual f r t| = f r - Function.leftLim f r := by
  unfold cycleDist at h
  rcases le_total (|residual f r s - residual f r t|)
      (f r - Function.leftLim f r - |residual f r s - residual f r t|) with hle | hle
  · rw [min_eq_left hle] at h
    exact Or.inl h
  · rw [min_eq_right hle] at h
    exact Or.inr (by linarith)


/-- A regular excursion stays above its starting point. -/
theorem RegularExcursion.apply_zero_le {f : D 1 ℝ} (hf : RegularExcursion f) (u : I) : f 0 ≤ f u := by
  rcases eq_or_lt_of_le (show (0 : I) ≤ u from bot_le) with h0u | h0u
  · rw [h0u]
  · rcases eq_or_lt_of_le (show u ≤ (1 : I) from le_top) with hu1 | hu1
    · rw [hu1, hf.one, hf.zero]
    · have hpos := hf.pos u h0u hu1
      have hle := hf.leftLim_le u
      rw [hf.zero]
      linarith

/-- In the looptree of a regular excursion, two times are at distance zero if and only if they code the same point. -/
theorem RegularExcursion.looptreeDist_eq_zero_iff {f : D 1 ℝ} (hf : RegularExcursion f) {a : ℝ} (ha : 0 < a) {s t : I}
    (hst : s < t) : looptreeDist a f s t = 0 ↔ SamePoint f s t := by
  have hno : NoNegJump f := hf.leftLim_le
  have hbase : ∀ u : I, f 0 ≤ f u := hf.apply_zero_le
  have hpath : looptreeDist a f s t = pathLoopDist a f s t :=
    (NoNegJump.pathLoopDist_eq_looptreeDist hno hbase a s t).symm
  let m := pathInf f s t
  have hpathInf0 : pathInf f 0 s = 0 := by
    apply le_antisymm
    · have h := zeroDist_pathInf_le (f := f) (s := (0 : I)) (t := s) (u := (0 : I))
        ⟨le_rfl, bot_le⟩
      simpa [hf.zero] using h
    · apply zeroDist_le_pathInf bot_le
      intro u _
      simpa [hf.zero] using hbase u
  have hm_nonneg : 0 ≤ m := by
    dsimp [m]
    have h := zeroDist_le_pathInf (f := f) (s := s) (t := t) hst.le (c := f 0)
      (fun u _ => hbase u)
    simpa [hf.zero] using h
  have hm_le_fs : m ≤ f s := zeroDist_pathInf_le (f := f) (s := s) (t := t) ⟨le_rfl, hst.le⟩
  have hm_le_ft : m ≤ f t := zeroDist_pathInf_le (f := f) (s := s) (t := t) ⟨hst.le, le_rfl⟩
  let Rs : I → ℝ := fun r => residual f r s
  let Rt : I → ℝ := fun r => residual f r t
  let x : I → ℝ := fun r => |Rs r - Rt r|
  have hsum_x : Summable x := by
    dsimp [x, Rs, Rt]
    exact ((NoNegJump.summable_residual hno s).sub
      (NoNegJump.summable_residual hno t)).abs
  have hx_nonneg : ∀ r, 0 ≤ x r := fun r => abs_nonneg _
  have hE : continuousPartDist f s t + (∑' r : I, x r) =
      (f s - m) + (f t - m) := by
    have hraw := NoNegJump.continuousPartDist_add_tsum hno hst.le
    rw [hpathInf0, max_eq_right hm_nonneg] at hraw
    simpa [x, Rs, Rt, m] using hraw
  constructor
  · intro hzeroDist
    have hzeroPL : pathLoopDist a f s t = 0 := by
      rw [← hpath]
      exact hzeroDist
    unfold pathLoopDist at hzeroPL
    let cyc : I → ℝ := fun r => cycleDist f r (Rs r) (Rt r)
    change (∑' r : I, cyc r) + a * continuousPartDist f s t = 0 at hzeroPL
    have hcyc_nonneg : ∀ r, 0 ≤ cyc r := fun r => zeroDist_cycleDist_nonneg hno r s t
    have hcyc_sum : Summable cyc := by
      simpa [cyc, Rs, Rt] using zeroDist_summable_loopTerm hno s t
    have hcyc_tsum_nonneg : 0 ≤ ∑' r : I, cyc r := tsum_nonneg hcyc_nonneg
    have hdc_nonneg : 0 ≤ continuousPartDist f s t := zeroDist_continuousPartDist_nonneg f s t
    have hmul_nonneg : 0 ≤ a * continuousPartDist f s t := mul_nonneg ha.le hdc_nonneg
    have hcyc_tsum_zero : (∑' r : I, cyc r) = 0 := by linarith
    have hdc_zero : continuousPartDist f s t = 0 := by
      have hmul : a * continuousPartDist f s t = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt ha)
    have hcyc_each : ∀ r, cyc r = 0 := fun r =>
      zeroDist_eq_zero_of_tsum_eq_zero hcyc_sum hcyc_nonneg hcyc_tsum_zero r
    have hx_other : ∀ r, r ≠ s → r ≠ t → x r = 0 := by
      intro r hrs hrt
      by_cases hΔ0 : f r - Function.leftLim f r = 0
      · have hRs_mem := zeroDist_residual_mem_Icc hno r s
        have hRt_mem := zeroDist_residual_mem_Icc hno r t
        have hRs0 : residual f r s = 0 := le_antisymm (by linarith [hRs_mem.2]) hRs_mem.1
        have hRt0 : residual f r t = 0 := le_antisymm (by linarith [hRt_mem.2]) hRt_mem.1
        simp [x, Rs, Rt, hRs0, hRt0]
      · have hΔ_nonneg : 0 ≤ f r - Function.leftLim f r := sub_nonneg.mpr (hno r)
        have hjump : Function.leftLim f r < f r := by
          have hpos : 0 < f r - Function.leftLim f r := lt_of_le_of_ne hΔ_nonneg (Ne.symm hΔ0)
          linarith
        have hRs_lt : residual f r s < f r - Function.leftLim f r :=
          zeroDist_residual_lt_jump_of_ne hf hjump (Ne.symm hrs)
        have hRt_lt : residual f r t < f r - Function.leftLim f r :=
          zeroDist_residual_lt_jump_of_ne hf hjump (Ne.symm hrt)
        have hRs_mem := zeroDist_residual_mem_Icc hno r s
        have hRt_mem := zeroDist_residual_mem_Icc hno r t
        have habs_lt : |residual f r s - residual f r t| < f r - Function.leftLim f r := by
          rw [abs_lt]
          constructor <;> linarith [hRs_lt, hRt_lt, hRs_mem.1, hRt_mem.1]
        have hcyc0 := hcyc_each r
        rcases zeroDist_abs_eq_zero_or_jump_of_cycleDist_eq_zero (f := f) r s t hcyc0 with h0 | hj
        · exact h0
        · exfalso
          linarith
    have hx_t : x t = f t - Function.leftLim f t := by
      have h0 : residual f t s = 0 := zeroDist_residual_eq_zero_of_lt hst
      have hself : residual f t t = f t - Function.leftLim f t := zeroDist_residual_self f t
      simp only [x, Rs, Rt]
      rw [h0, hself, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr (hno t))]
    have hs_data : x s = f s - Function.leftLim f s ∧ residual f s t = 0 := by
      by_cases hsjump : Function.leftLim f s < f s
      · have hRst_lt : residual f s t < f s - Function.leftLim f s :=
          zeroDist_residual_lt_jump_of_ne hf hsjump hst.ne'
        have hRss := zeroDist_residual_self f s
        have hxs_eq : x s = f s - Function.leftLim f s - residual f s t := by
          simp only [x, Rs, Rt]
          rw [hRss, abs_of_nonneg (by linarith [hRst_lt, zeroDist_residual_mem_Icc hno s t])]
        rcases zeroDist_abs_eq_zero_or_jump_of_cycleDist_eq_zero (f := f) s s t (hcyc_each s) with h0 | hΔ
        · exfalso
          linarith
        · have hq : residual f s t = 0 := by linarith
          exact ⟨hΔ, hq⟩
      · have hle : Function.leftLim f s = f s := le_antisymm (hno s) (le_of_not_gt hsjump)
        have hΔ0 : f s - Function.leftLim f s = 0 := by linarith
        have hq : residual f s t = 0 := by
          have hmem := zeroDist_residual_mem_Icc hno s t
          exact le_antisymm (by linarith [hmem.2]) hmem.1
        have hxs : x s = 0 := by
          simp only [x, Rs, Rt]
          rw [zeroDist_residual_self f s, hq, sub_zero, abs_of_nonneg (sub_nonneg.mpr (hno s))]
          linarith
        exact ⟨by rw [hxs, hΔ0], hq⟩
    have hsum_x_eq : (∑' r : I, x r) =
        (f s - Function.leftLim f s) + (f t - Function.leftLim f t) := by
      have htwo := zeroDist_tsum_eq_two_of_eq_zero_of_ne (g := x) hst.ne hx_other
      rw [htwo, hs_data.1, hx_t]
    have hEq : (f s - Function.leftLim f s) + (f t - Function.leftLim f t) =
        (f s - m) + (f t - m) := by
      have h := hE
      rw [hsum_x_eq, hdc_zero, zero_add] at h
      exact h
    have htjump_false : ¬ Function.leftLim f t < f t := by
      intro htjump
      obtain ⟨q, hsq, hqt, hfq⟩ := hf.exists_lt_before t htjump s hst
      have hm_lt : m < Function.leftLim f t := by
        calc m ≤ f q := zeroDist_pathInf_le ⟨hsq.le, hqt.le⟩
          _ < Function.leftLim f t := hfq
      have hfsm_nonneg : 0 ≤ f s - m := sub_nonneg.mpr hm_le_fs
      have hftm_gt : f t - Function.leftLim f t < f t - m := by linarith
      have hDs_gt : f s - m < f s - Function.leftLim f s := by linarith
      have hsjump : Function.leftLim f s < f s := by
        by_contra hnot
        have hle : Function.leftLim f s = f s := le_antisymm (hno s) (le_of_not_gt hnot)
        have hΔs0 : f s - Function.leftLim f s = 0 := by linarith
        linarith
      have hm_gt_lim : Function.leftLim f s < m := by linarith
      have hprec : Prec f s t := ⟨hst, hm_gt_lim.le⟩
      have hRst_pos : 0 < residual f s t := by
        unfold residual
        rw [ite_eq_left (Or.inl hprec)]
        exact sub_pos.mpr hm_gt_lim
      linarith [hs_data.2, hRst_pos]
    have htlim_eq : Function.leftLim f t = f t :=
      le_antisymm (hno t) (le_of_not_gt htjump_false)
    have hΔt0 : f t - Function.leftLim f t = 0 := by linarith
    by_cases hsjump_s : Function.leftLim f s < f s
    · have hlim_le_m : Function.leftLim f s ≤ m := by linarith
      have hlim_eq_m : Function.leftLim f s = m := by
        apply le_antisymm hlim_le_m
        by_contra hnot
        have hLltm : Function.leftLim f s < m := lt_of_not_ge hnot
        have hprec : Prec f s t := ⟨hst, hLltm.le⟩
        have hRpos : 0 < residual f s t := by
          unfold residual
          rw [ite_eq_left (Or.inl hprec)]
          exact sub_pos.mpr hLltm
        linarith [hs_data.2, hRpos]
      have hftm : f t = m := by linarith
      refine Or.inr ⟨hsjump_s, hst, ?_, ?_⟩
      · rw [hftm, hlim_eq_m]
      · intro v hsv hvt
        have hm_le_fv : m ≤ f v := zeroDist_pathInf_le ⟨hsv, hvt.le⟩
        rw [hlim_eq_m]
        by_contra hnot
        have hfv_le : f v ≤ m := le_of_not_gt hnot
        have hfv_eq : f v = m := le_antisymm hfv_le hm_le_fv
        have hsne_v : s ≠ v := by
          intro heq
          rw [← heq] at hfv_eq
          linarith
        have hsv_lt : s < v := lt_of_le_of_ne hsv hsne_v
        have hv_lt_one : v < (1 : I) := lt_of_lt_of_le hvt le_top
        have hloc : IsLocalMin f v := by
          change ∀ᶠ u in 𝓝 v, f v ≤ f u
          filter_upwards [Ioo_mem_nhds hsv_lt hvt] with u hu
          rw [hfv_eq]
          exact zeroDist_pathInf_le ⟨hu.1.le, hu.2.le⟩
        exact (hf.leftLim_ne_localMin s v hsjump_s hsv_lt hv_lt_one hloc)
          (by rw [hfv_eq, hlim_eq_m])
    · have hslim_eq : Function.leftLim f s = f s := le_antisymm (hno s) (le_of_not_gt hsjump_s)
      have hΔs0 : f s - Function.leftLim f s = 0 := by linarith
      have hfsm_nonneg : 0 ≤ f s - m := sub_nonneg.mpr hm_le_fs
      have hftm_nonneg : 0 ≤ f t - m := sub_nonneg.mpr hm_le_ft
      have hfsm0 : f s - m = 0 := by linarith [hEq, hΔs0, hΔt0]
      have hftm0 : f t - m = 0 := by linarith [hEq, hΔs0, hΔt0]
      have hms : m = f s := by linarith
      refine Or.inl ⟨?_, ?_⟩
      · linarith
      · intro v hsv hvt
        rw [← hms]
        exact zeroDist_pathInf_le ⟨hsv, hvt⟩
  · intro hsp
    rcases hsp with hfirst | hsecond
    · rcases hfirst with ⟨hfsft, hmin⟩
      have hm_eq_fs : m = f s := by
        apply le_antisymm hm_le_fs
        apply zeroDist_le_pathInf hst.le
        intro u hu
        exact hmin u hu.1 hu.2
      have hm_eq_ft : m = f t := by rw [hm_eq_fs, hfsft]
      have hrhs0 : (f s - m) + (f t - m) = 0 := by linarith
      have hdc_nonneg : 0 ≤ continuousPartDist f s t := zeroDist_continuousPartDist_nonneg f s t
      have hsum_x_nonneg : 0 ≤ ∑' r : I, x r := tsum_nonneg hx_nonneg
      have hdc0 : continuousPartDist f s t = 0 := by linarith [hE, hrhs0]
      have hsumx0 : (∑' r : I, x r) = 0 := by linarith [hE, hrhs0]
      have hx_zero : ∀ r, x r = 0 := fun r =>
        zeroDist_eq_zero_of_tsum_eq_zero hsum_x hx_nonneg hsumx0 r
      have hcyc_zero : ∀ r, cycleDist f r (Rs r) (Rt r) = 0 := by
        intro r
        have hle : cycleDist f r (Rs r) (Rt r) ≤ x r :=
          zeroDist_cycleDist_le_abs f r s t
        have hnonneg := zeroDist_cycleDist_nonneg hno r s t
        rw [hx_zero r] at hle
        exact le_antisymm hle hnonneg
      have hcyc_tsum0 : (∑' r : I, cycleDist f r (Rs r) (Rt r)) = 0 := by
        rw [tsum_congr hcyc_zero]
        simp
      have hpathzero : pathLoopDist a f s t = 0 := by
        unfold pathLoopDist
        change (∑' r : I, cycleDist f r (Rs r) (Rt r)) +
          a * continuousPartDist f s t = 0
        rw [hcyc_tsum0, hdc0]
        ring
      rw [hpath]
      exact hpathzero
    · rcases hsecond with ⟨hls_lt_fs, _hst2, hft_lim, hstrict⟩
      have hm_eq_lim : m = Function.leftLim f s := by
        apply le_antisymm
        · calc m ≤ f t := hm_le_ft
            _ = Function.leftLim f s := hft_lim
        · apply zeroDist_le_pathInf hst.le
          intro v hv
          rcases eq_or_lt_of_le hv.2 with hvt | hvt
          · rw [hvt, hft_lim]
          · exact (hstrict v hv.1 hvt).le
      have hRss : residual f s s = f s - Function.leftLim f s := zeroDist_residual_self f s
      have hprec : Prec f s t := ⟨hst, by change Function.leftLim f s ≤ m; rw [hm_eq_lim]⟩
      have hRst : residual f s t = 0 := by
        have hm' : pathInf f s t = Function.leftLim f s := by simpa [m] using hm_eq_lim
        unfold residual
        rw [ite_eq_left (Or.inl hprec), hm', sub_self]
      have hx_s : x s = f s - Function.leftLim f s := by
        have hΔ_nonneg : 0 ≤ f s - Function.leftLim f s := sub_nonneg.mpr (hno s)
        simp only [x, Rs, Rt]
        rw [hRss, hRst, sub_zero, abs_of_nonneg hΔ_nonneg]
      let gx : I → ℝ := fun r => if r = s then 0 else x r
      have hgx_nonneg : ∀ r, 0 ≤ gx r := by
        intro r
        by_cases h : r = s
        · simp [gx, h]
        · simp [gx, h, hx_nonneg r]
      have hgx_le : ∀ r, gx r ≤ x r := by
        intro r
        by_cases h : r = s
        · subst r
          simpa [gx] using hx_nonneg s
        · simp [gx, h]
      have hsum_gx : Summable gx := hsum_x.of_nonneg_of_le hgx_nonneg hgx_le
      have hsplit_x : (∑' r : I, x r) = x s + ∑' r : I, gx r := by
        simpa [gx] using hsum_x.tsum_eq_add_tsum_ite s
      have hrhs : (f s - m) + (f t - m) = f s - Function.leftLim f s := by
        rw [hm_eq_lim, hft_lim]
        ring
      have hE' := hE
      rw [hsplit_x, hx_s, hrhs] at hE'
      have hrest_nonneg : 0 ≤ ∑' r : I, gx r := tsum_nonneg hgx_nonneg
      have hdc_nonneg : 0 ≤ continuousPartDist f s t := zeroDist_continuousPartDist_nonneg f s t
      have hdc0 : continuousPartDist f s t = 0 := by linarith
      have hrest0 : (∑' r : I, gx r) = 0 := by linarith
      have hx_zero_other : ∀ r, r ≠ s → x r = 0 := by
        intro r hrs
        have hr := zeroDist_eq_zero_of_tsum_eq_zero hsum_gx hgx_nonneg hrest0 r
        simpa [gx, hrs] using hr
      have hcyc_s : cycleDist f s (Rs s) (Rt s) = 0 := by
        have hΔ_nonneg : 0 ≤ f s - Function.leftLim f s := sub_nonneg.mpr (hno s)
        simp only [Rs, Rt]
        unfold cycleDist
        rw [hRss, hRst, sub_zero, abs_of_nonneg hΔ_nonneg, sub_self]
        exact min_eq_right hΔ_nonneg
      have hcyc_other : ∀ r, r ≠ s → cycleDist f r (Rs r) (Rt r) = 0 := by
        intro r hrs
        have hle : cycleDist f r (Rs r) (Rt r) ≤ x r :=
          zeroDist_cycleDist_le_abs f r s t
        have hnonneg := zeroDist_cycleDist_nonneg hno r s t
        rw [hx_zero_other r hrs] at hle
        exact le_antisymm hle hnonneg
      have hcyc_zero_all : ∀ r, cycleDist f r (Rs r) (Rt r) = 0 := by
        intro r
        by_cases hrs : r = s
        · subst r
          exact hcyc_s
        · exact hcyc_other r hrs
      have hcyc_tsum0 : (∑' r : I, cycleDist f r (Rs r) (Rt r)) = 0 := by
        rw [tsum_congr hcyc_zero_all]
        simp
      have hpathzero : pathLoopDist a f s t = 0 := by
        unfold pathLoopDist
        change (∑' r : I, cycleDist f r (Rs r) (Rt r)) +
          a * continuousPartDist f s t = 0
        rw [hcyc_tsum0, hdc0]
        ring
      rw [hpath]
      exact hpathzero


/-- The looptree distance is symmetric. -/
theorem looptreeDist_comm (a : ℝ) (f : D 1 ℝ) (s t : I) : looptreeDist a f s t = looptreeDist a f t s := by
  have hanc : lastCommonAncestor f s t = lastCommonAncestor f t s := by
    simp only [lastCommonAncestor, and_comm]
  have hC : continuousPartDist f s t = continuousPartDist f t s := by
    unfold continuousPartDist
    rw [uIcc_comm, add_comm]
  unfold looptreeDist
  rw [hC, hanc]
  simp only [cycleDist]
  rw [abs_sub_comm]
  ring

end LevyMaps
