module

public import LevyMaps.Proofs.Looptree.CutoffLimit
public import BGW.Skorokhod.ScalingTimeChange
public import Mathlib.Topology.Sequences

/-!
# Joint continuity in the path and the times of the codes with a cutoff
-/

@[expose] public section

namespace LevyMaps

open Filter Topology BGW.Skorokhod
open scoped unitInterval

private lemma cutoffMoving_bddBelow_path_image (p : D 1 ℝ) (s t : I) :
    BddBelow (p '' Set.Icc s t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range p)
  refine ⟨p 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (p u) (p 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma cutoffMoving_abs_sub_le_add_abs_sub (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
  have h := abs_add_le (a - b) (b - c)
  have heq : (a - b) + (b - c) = a - c := by ring
  rwa [heq] at h

private lemma cutoffMoving_abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h := abs_add_le a (-b)
  simpa only [sub_eq_add_neg, abs_neg] using h

private lemma cutoffMoving_between_abs_sub_le {a b x : ℝ}
    (h : (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)) : |x - a| ≤ |b - a| := by
  rcases h with ⟨hax, hxb⟩ | ⟨hbx, hxa⟩
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

private lemma cutoffMoving_abs_sInf_image_sub_le {A : Set I} {h f : I → ℝ} {M : ℝ}
    (hA : A.Nonempty) (hbdd_h : BddBelow (h '' A)) (hbdd_f : BddBelow (f '' A))
    (hclose : ∀ v ∈ A, |h v - f v| ≤ M) :
    |sInf (h '' A) - sInf (f '' A)| ≤ M := by
  have hhA : (h '' A).Nonempty := hA.image h
  have hfA : (f '' A).Nonempty := hA.image f
  rw [abs_le]
  constructor
  · have hlb : sInf (f '' A) - M ≤ sInf (h '' A) := by
      refine le_csInf hhA ?_
      rintro y ⟨v, hv, rfl⟩
      have h1 : sInf (f '' A) ≤ f v := csInf_le hbdd_f ⟨v, hv, rfl⟩
      have h2 : f v - h v ≤ |h v - f v| := by
        have := neg_le_abs (h v - f v)
        linarith
      have h3 : |h v - f v| ≤ M := hclose v hv
      linarith
    linarith
  · have hlb : sInf (h '' A) - M ≤ sInf (f '' A) := by
      refine le_csInf hfA ?_
      rintro y ⟨v, hv, rfl⟩
      have h1 : sInf (h '' A) ≤ h v := csInf_le hbdd_h ⟨v, hv, rfl⟩
      have h2 : h v - f v ≤ |h v - f v| := le_abs_self _
      have h3 : |h v - f v| ≤ M := hclose v hv
      linarith
    linarith

private lemma cutoffMoving_finite_signed_jump_gt (p : D 1 ℝ) {ε : ℝ} (hε : 0 < ε) :
    {r : I | ε < p r - Function.leftLim p r}.Finite := by
  classical
  refine (finite_setOf_jump_gt p hε).subset ?_
  intro r hr
  simp only [Set.mem_ofPred_eq] at hr ⊢
  have hpos : 0 < p r - Function.leftLim p r := lt_trans hε hr
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos hpos]
  exact hr

private lemma cutoffMoving_pathInf_le (p : D 1 ℝ) {s t u : I} (hu : u ∈ Set.Icc s t) :
    pathInf p s t ≤ p u := by
  unfold pathInf
  exact csInf_le (cutoffMoving_bddBelow_path_image p s t) ⟨u, hu, rfl⟩

private lemma cutoffMoving_pathInf_self (p : D 1 ℝ) (t : I) : pathInf p t t = p t := by
  apply le_antisymm
  · exact cutoffMoving_pathInf_le p ⟨le_rfl, le_rfl⟩
  · refine le_csInf (s := p '' Set.Icc t t) ?_ ?_
    · exact ⟨p t, t, ⟨le_rfl, le_rfl⟩, rfl⟩
    · rintro y ⟨u, hu, rfl⟩
      have : u = t := le_antisymm hu.2 hu.1
      rw [this]

private lemma cutoffMoving_tendsto_pathInf_right {f : D 1 ℝ} {r s : I} (hrs : r < s)
    (hs : ContinuousAt f s) {u : ℕ → I} (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => pathInf f r (u n)) atTop (𝓝 (pathInf f r s)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δc, hδc, hfc⟩ := Metric.continuousAt_iff.mp hs (ε / 8) (by positivity)
  have hsr : (0 : ℝ) < (s : ℝ) - (r : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hrs)
  let δ : ℝ := min (δc / 2) (((s : ℝ) - (r : ℝ)) / 2)
  have hδpos : 0 < δ := lt_min (half_pos hδc) (half_pos hsr)
  have hδc' : δ < δc := (min_le_left _ _).trans_lt (half_lt_self hδc)
  have hδr : δ < (s : ℝ) - (r : ℝ) := (min_le_right _ _).trans_lt (half_lt_self hsr)
  have hev : ∀ᶠ n in atTop, dist (u n) s < δ := Metric.tendsto_nhds.mp hu δ hδpos
  filter_upwards [hev] with n hn
  rw [Real.dist_eq]
  let A : Set I := Set.Icc r s
  let An : Set I := Set.Icc r (u n)
  change |sInf (f '' An) - sInf (f '' A)| < ε
  have hu_gt_r : r < u n := by
    have hdist : |(u n : ℝ) - (s : ℝ)| < δ := by
      simpa only [Subtype.dist_eq, Real.dist_eq] using hn
    have hsub : (s : ℝ) - (u n : ℝ) ≤ |(u n : ℝ) - (s : ℝ)| := by
      have := neg_le_abs ((u n : ℝ) - (s : ℝ))
      linarith
    have hlt : (s : ℝ) - (u n : ℝ) < (s : ℝ) - (r : ℝ) :=
      hsub.trans_lt (hdist.trans hδr)
    have hreal : (r : ℝ) < (u n : ℝ) := by linarith
    exact Subtype.coe_lt_coe.mpr hreal
  have hAn_nonempty : An.Nonempty := ⟨u n, hu_gt_r.le, le_rfl⟩
  have hA_nonempty : A.Nonempty := ⟨s, hrs.le, le_rfl⟩
  have hbdd_A : BddBelow (f '' A) := cutoffMoving_bddBelow_path_image f r s
  have hbdd_An : BddBelow (f '' An) := cutoffMoving_bddBelow_path_image f r (u n)
  have hclose : ∀ v : I, (u n ≤ v ∧ v ≤ s) ∨ (s ≤ v ∧ v ≤ u n) →
      |f v - f s| < ε / 8 := by
    intro v hv
    have hdist_v : dist v s < δc := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have h1 : |(v : ℝ) - (s : ℝ)| ≤ |(u n : ℝ) - (s : ℝ)| :=
        cutoffMoving_between_abs_sub_le (by
          rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨Subtype.coe_le_coe.mp h1, Subtype.coe_le_coe.mp h2⟩
          · exact Or.inl ⟨Subtype.coe_le_coe.mp h1, Subtype.coe_le_coe.mp h2⟩)
      have h2 : |(u n : ℝ) - (s : ℝ)| < δ := by
        simpa only [Subtype.dist_eq, Real.dist_eq] using hn
      exact h1.trans_lt (h2.trans hδc')
    have hfcv := hfc hdist_v
    rwa [Real.dist_eq] at hfcv
  by_cases hle : u n ≤ s
  · have hlow : sInf (f '' A) ≤ sInf (f '' An) := by
      refine le_csInf (hAn_nonempty.image f) ?_
      rintro y ⟨v, hv, rfl⟩
      exact csInf_le hbdd_A ⟨v, ⟨hv.1, hv.2.trans hle⟩, rfl⟩
    obtain ⟨y, hy, hy_lt⟩ := exists_lt_of_csInf_lt (hA_nonempty.image f)
      (show sInf (f '' A) < sInf (f '' A) + ε / 2 by linarith)
    obtain ⟨v, hvA, rfl⟩ := hy
    have hup : sInf (f '' An) < sInf (f '' A) + ε := by
      by_cases hvu : v ≤ u n
      · have hmem : f v ∈ f '' An := ⟨v, ⟨hvA.1, hvu⟩, rfl⟩
        have h1 : sInf (f '' An) ≤ f v := csInf_le hbdd_An hmem
        linarith
      · have huv : u n < v := lt_of_not_ge hvu
        have hfv := hclose v (Or.inl ⟨huv.le, hvA.2⟩)
        have hfu := hclose (u n) (Or.inl ⟨le_rfl, hle⟩)
        have hmem_u : f (u n) ∈ f '' An := ⟨u n, ⟨hu_gt_r.le, le_rfl⟩, rfl⟩
        have hfu_le : sInf (f '' An) ≤ f (u n) := csInf_le hbdd_An hmem_u
        have hfs_lt : f s < f v + ε / 8 := by
          have := (abs_lt.mp hfv).1
          linarith
        have hfu_lt : f (u n) < f s + ε / 8 := by
          have := (abs_lt.mp hfu).2
          linarith
        linarith
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hsle : s ≤ u n := le_of_not_ge hle
    have hup : sInf (f '' An) ≤ sInf (f '' A) := by
      refine le_csInf (hA_nonempty.image f) ?_
      rintro y ⟨v, hv, rfl⟩
      exact csInf_le hbdd_An ⟨v, ⟨hv.1, hv.2.trans hsle⟩, rfl⟩
    have hlow : sInf (f '' A) - ε / 2 ≤ sInf (f '' An) := by
      refine le_csInf (hAn_nonempty.image f) ?_
      rintro y ⟨v, hvAn, rfl⟩
      by_cases hvs : v ≤ s
      · have hvA : v ∈ A := ⟨hvAn.1, hvs⟩
        have h1 : sInf (f '' A) ≤ f v := csInf_le hbdd_A ⟨v, hvA, rfl⟩
        linarith
      · have hsv : s < v := lt_of_not_ge hvs
        have hfv := hclose v (Or.inr ⟨hsv.le, hvAn.2⟩)
        have hmem_s : f s ∈ f '' A := ⟨s, ⟨hrs.le, le_rfl⟩, rfl⟩
        have hfs : sInf (f '' A) ≤ f s := csInf_le hbdd_A hmem_s
        have h1 : f s - ε / 8 < f v := by
          have := (abs_lt.mp hfv).1
          linarith
        linarith
    have hle0 : sInf (f '' An) - sInf (f '' A) ≤ 0 := by linarith
    rw [abs_of_nonpos hle0]
    linarith

private lemma cutoffMoving_tendsto_pathInf_zero_right {f : D 1 ℝ} {s : I}
    (hs : ContinuousAt f s) {u : ℕ → I} (hu : Tendsto u atTop (𝓝 s)) :
    Tendsto (fun n => pathInf f 0 (u n)) atTop (𝓝 (pathInf f 0 s)) := by
  by_cases hs0 : s = 0
  · subst s
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δc, hδc, hfc⟩ := Metric.continuousAt_iff.mp hs (ε / 2) (by positivity)
    have hev : ∀ᶠ n in atTop, dist (u n) (0 : I) < δc :=
      Metric.tendsto_nhds.mp hu δc hδc
    filter_upwards [hev] with n hn
    rw [cutoffMoving_pathInf_self, Real.dist_eq]
    let A : Set I := Set.Icc 0 (u n)
    have hA : A.Nonempty := ⟨0, le_rfl, (u n).2.1⟩
    have hbdd : BddBelow (f '' A) := cutoffMoving_bddBelow_path_image f 0 (u n)
    have hclose : ∀ v ∈ A, |f v - f 0| < ε / 2 := by
      intro v hv
      have hdist : dist v (0 : I) < δc := by
        have hvn : (v : ℝ) ≤ (u n : ℝ) := hv.2
        have hun : |(u n : ℝ)| < δc := by
          simpa only [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero] using hn
        have hle_abs : |(v : ℝ)| ≤ |(u n : ℝ)| := by
          rw [abs_of_nonneg v.2.1, abs_of_nonneg (u n).2.1]
          exact hvn
        rw [Subtype.dist_eq, Real.dist_eq]
        simpa only [Set.Icc.coe_zero, sub_zero] using hle_abs.trans_lt hun
      have hfcv := hfc hdist
      rwa [Real.dist_eq] at hfcv
    have hlo : f 0 - ε / 2 ≤ sInf (f '' A) := by
      refine le_csInf (hA.image f) ?_
      rintro y ⟨v, hv, rfl⟩
      have hlt := (abs_lt.mp (hclose v hv)).1
      linarith
    have hhi : sInf (f '' A) ≤ f 0 :=
      csInf_le hbdd ⟨0, ⟨le_rfl, (u n).2.1⟩, rfl⟩
    change |sInf (f '' A) - f 0| < ε
    rw [abs_lt]
    constructor <;> linarith
  · have h0s : (0 : I) < s := bot_lt_iff_ne_bot.mpr hs0
    exact cutoffMoving_tendsto_pathInf_right h0s hs hu

private lemma cutoffMoving_tendsto_pathInf_moving {f : D 1 ℝ} {s t : I} (hst : s ≤ t)
    (hs : ContinuousAt f s) (ht : ContinuousAt f t)
    {u v : ℕ → I} (huv : ∀ n, u n ≤ v n)
    (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t)) :
    Tendsto (fun n => pathInf f (u n) (v n)) atTop (𝓝 (pathInf f s t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δs, hδs, hfs⟩ := Metric.continuousAt_iff.mp hs (ε / 8) (by positivity)
  obtain ⟨δt, hδt, hft⟩ := Metric.continuousAt_iff.mp ht (ε / 8) (by positivity)
  have hevu : ∀ᶠ n in atTop, dist (u n) s < δs := Metric.tendsto_nhds.mp hu δs hδs
  have hevv : ∀ᶠ n in atTop, dist (v n) t < δt := Metric.tendsto_nhds.mp hv δt hδt
  filter_upwards [hevu, hevv] with n hnu hnv
  rw [Real.dist_eq]
  let A : Set I := Set.Icc s t
  let An : Set I := Set.Icc (u n) (v n)
  change |sInf (f '' An) - sInf (f '' A)| < ε
  have hA_nonempty : A.Nonempty := ⟨s, le_rfl, hst⟩
  have hAn_nonempty : An.Nonempty := ⟨u n, le_rfl, huv n⟩
  have hbdd_A : BddBelow (f '' A) := cutoffMoving_bddBelow_path_image f s t
  have hbdd_An : BddBelow (f '' An) := cutoffMoving_bddBelow_path_image f (u n) (v n)
  have hclose_s : ∀ w : I, u n ≤ w → w ≤ s → |f w - f s| < ε / 8 := by
    intro w huw hws
    have hdist_w : dist w s < δs := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have h1 : |(w : ℝ) - (s : ℝ)| ≤ |(u n : ℝ) - (s : ℝ)| := by
        refine cutoffMoving_between_abs_sub_le (Or.inr ⟨?_, ?_⟩)
        · exact Subtype.coe_le_coe.mp huw
        · exact Subtype.coe_le_coe.mp hws
      have h2 : |(u n : ℝ) - (s : ℝ)| < δs := by
        simpa only [Subtype.dist_eq, Real.dist_eq] using hnu
      exact h1.trans_lt h2
    have hh := hfs hdist_w
    rwa [Real.dist_eq] at hh
  have hclose_t : ∀ w : I, t ≤ w → w ≤ v n → |f w - f t| < ε / 8 := by
    intro w htw hwv
    have hdist_w : dist w t < δt := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have h1 : |(w : ℝ) - (t : ℝ)| ≤ |(v n : ℝ) - (t : ℝ)| := by
        refine cutoffMoving_between_abs_sub_le (Or.inl ⟨?_, ?_⟩)
        · exact Subtype.coe_le_coe.mp htw
        · exact Subtype.coe_le_coe.mp hwv
      have h2 : |(v n : ℝ) - (t : ℝ)| < δt := by
        simpa only [Subtype.dist_eq, Real.dist_eq] using hnv
      exact h1.trans_lt h2
    have hh := hft hdist_w
    rwa [Real.dist_eq] at hh
  have hlower : sInf (f '' A) - ε / 2 ≤ sInf (f '' An) := by
    refine le_csInf (hAn_nonempty.image f) ?_
    rintro y ⟨w, hwAn, rfl⟩
    by_cases hws : w < s
    · have h1 := hclose_s w hwAn.1 hws.le
      have hfs_le : sInf (f '' A) ≤ f s :=
        csInf_le hbdd_A ⟨s, ⟨le_rfl, hst⟩, rfl⟩
      linarith [(abs_lt.mp h1).1]
    · by_cases hwt : t < w
      · have h1 := hclose_t w hwt.le hwAn.2
        have hft_le : sInf (f '' A) ≤ f t :=
          csInf_le hbdd_A ⟨t, ⟨hst, le_rfl⟩, rfl⟩
        linarith [(abs_lt.mp h1).1]
      · have hwA : w ∈ A := ⟨le_of_not_gt hws, le_of_not_gt hwt⟩
        have h1 : sInf (f '' A) ≤ f w := csInf_le hbdd_A ⟨w, hwA, rfl⟩
        linarith
  have hupper : sInf (f '' An) < sInf (f '' A) + ε := by
    obtain ⟨y, hy, hy_lt⟩ := exists_lt_of_csInf_lt (hA_nonempty.image f)
      (show sInf (f '' A) < sInf (f '' A) + ε / 8 by linarith)
    obtain ⟨w₀, hw₀A, rfl⟩ := hy
    have hw₀_lower : sInf (f '' A) ≤ f w₀ := csInf_le hbdd_A ⟨w₀, hw₀A, rfl⟩
    by_cases hcase : w₀ < u n
    · have hu_mem : f (u n) ∈ f '' An := ⟨u n, ⟨le_rfl, huv n⟩, rfl⟩
      have h1 : sInf (f '' An) ≤ f (u n) := csInf_le hbdd_An hu_mem
      have hu_near : |f (u n) - f s| < ε / 8 := by
        have hdist_u : dist (u n) s < δs := by
          simpa only [Subtype.dist_eq, Real.dist_eq] using hnu
        have hh := hfs hdist_u
        rwa [Real.dist_eq] at hh
      have hw₀_near : |f w₀ - f s| < ε / 8 := by
        have hws : s ≤ w₀ := hw₀A.1
        have hdist_w : dist w₀ s < δs := by
          rw [Subtype.dist_eq, Real.dist_eq]
          have h1 : |(w₀ : ℝ) - (s : ℝ)| ≤ |(u n : ℝ) - (s : ℝ)| := by
            refine cutoffMoving_between_abs_sub_le (Or.inl ⟨?_, ?_⟩)
            · exact Subtype.coe_le_coe.mp hws
            · exact Subtype.coe_le_coe.mp hcase.le
          have h2 : |(u n : ℝ) - (s : ℝ)| < δs := by
            simpa only [Subtype.dist_eq, Real.dist_eq] using hnu
          exact h1.trans_lt h2
        have hh := hfs hdist_w
        rwa [Real.dist_eq] at hh
      have hdiff : |f (u n) - f w₀| < ε / 4 := by
        have h1 := cutoffMoving_abs_sub_le_add_abs_sub (f (u n)) (f s) (f w₀)
        have h2 : |f s - f w₀| < ε / 8 := by rwa [abs_sub_comm]
        linarith
      linarith [(abs_lt.mp hdiff).2]
    · by_cases hin : w₀ ≤ v n
      · have hmem : f w₀ ∈ f '' An := ⟨w₀, ⟨le_of_not_gt hcase, hin⟩, rfl⟩
        have h1 : sInf (f '' An) ≤ f w₀ := csInf_le hbdd_An hmem
        linarith
      · have hvn_lt : v n < w₀ := lt_of_not_ge hin
        have hv_mem : f (v n) ∈ f '' An := ⟨v n, ⟨huv n, le_rfl⟩, rfl⟩
        have h1 : sInf (f '' An) ≤ f (v n) := csInf_le hbdd_An hv_mem
        have hv_near : |f (v n) - f t| < ε / 8 := by
          have hdist_v : dist (v n) t < δt := by
            simpa only [Subtype.dist_eq, Real.dist_eq] using hnv
          have hh := hft hdist_v
          rwa [Real.dist_eq] at hh
        have hw₀_near : |f w₀ - f t| < ε / 8 := by
          have hwt : w₀ ≤ t := hw₀A.2
          have hdist_w : dist w₀ t < δt := by
            rw [Subtype.dist_eq, Real.dist_eq]
            have h2 : |(v n : ℝ) - (t : ℝ)| < δt := by
              simpa only [Subtype.dist_eq, Real.dist_eq] using hnv
            have h1 : |(w₀ : ℝ) - (t : ℝ)| ≤ |(v n : ℝ) - (t : ℝ)| := by
              refine cutoffMoving_between_abs_sub_le (Or.inr ⟨?_, ?_⟩)
              · exact Subtype.coe_le_coe.mp hvn_lt.le
              · exact Subtype.coe_le_coe.mp hwt
            exact h1.trans_lt h2
          have hh := hft hdist_w
          rwa [Real.dist_eq] at hh
        have hdiff : |f (v n) - f w₀| < ε / 4 := by
          have h1 := cutoffMoving_abs_sub_le_add_abs_sub (f (v n)) (f t) (f w₀)
          have h2 : |f t - f w₀| < ε / 8 := by rwa [abs_sub_comm]
          linarith
        linarith [(abs_lt.mp hdiff).2]
  have hle0 : sInf (f '' An) - sInf (f '' A) < ε := by linarith
  rw [abs_lt]
  constructor <;> linarith

private lemma cutoffMoving_abs_pathInf_sub_le {p q : D 1 ℝ} {s t : I} (hst : s ≤ t)
    {M : ℝ} (hclose : ∀ v : I, |p v - q v| ≤ M) :
    |pathInf p s t - pathInf q s t| ≤ M := by
  let A : Set I := Set.Icc s t
  have hA : A.Nonempty := ⟨s, le_rfl, hst⟩
  exact cutoffMoving_abs_sInf_image_sub_le hA
    (cutoffMoving_bddBelow_path_image p s t)
    (cutoffMoving_bddBelow_path_image q s t)
    (fun v _ => hclose v)

private lemma cutoffMoving_leftLim_abs_le (u f : D 1 ℝ) {M : ℝ}
    (hclose : ∀ t : I, |u t - f t| ≤ M) (t : I) :
    |Function.leftLim u t - Function.leftLim f t| ≤ M := by
  by_cases ht : t = 0
  · subst t
    simp only [leftLim_eq_of_isBot (a := (0 : I)) isBot_bot]
    exact hclose 0
  · have ht0 : (0 : I) < t := bot_lt_iff_ne_bot.mpr ht
    have largeJumpsNeBot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    have hu := (isCadlag u).tendsto_nhdsLT_leftLim t
    have hf := (isCadlag f).tendsto_nhdsLT_leftLim t
    exact le_of_tendsto (hu.sub hf).abs (Eventually.of_forall fun s => hclose s)

private lemma cutoffMoving_tendsto_at_fixed {h : ℕ → D 1 ℝ} {f : D 1 ℝ} {M : ℕ → ℝ}
    (hM : Tendsto M atTop (𝓝 0)) (hbound : ∀ n r, |h n r - f r| ≤ M n) (r : I) :
    Tendsto (fun n => h n r) atTop (𝓝 (f r)) := by
  have habs : Tendsto (fun n => |h n r - f r|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun n => hbound n r) hM
  have hdiff : Tendsto (fun n => h n r - f r) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  have hsum := hdiff.add (tendsto_const_nhds (x := f r))
  simpa only [sub_add_cancel, zero_add] using hsum

private lemma cutoffMoving_tendsto_leftLim_at_fixed {h : ℕ → D 1 ℝ} {f : D 1 ℝ}
    {M : ℕ → ℝ} (hM : Tendsto M atTop (𝓝 0))
    (hbound : ∀ n r, |h n r - f r| ≤ M n) (r : I) :
    Tendsto (fun n => Function.leftLim (h n) r) atTop (𝓝 (Function.leftLim f r)) := by
  have habs : Tendsto (fun n => |Function.leftLim (h n) r - Function.leftLim f r|)
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun n =>
        cutoffMoving_leftLim_abs_le (h n) f (fun v => hbound n v) r) hM
  have hdiff : Tendsto (fun n => Function.leftLim (h n) r - Function.leftLim f r)
      atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  have hsum := hdiff.add (tendsto_const_nhds (x := Function.leftLim f r))
  simpa only [sub_add_cancel, zero_add] using hsum

private lemma cutoffMoving_tendsto_pathInf_zero_uniform {h : ℕ → D 1 ℝ} {f : D 1 ℝ} {s : I}
    {u : ℕ → I} (hu : Tendsto u atTop (𝓝 s)) (hs : ContinuousAt f s)
    {M : ℕ → ℝ} (hM : Tendsto M atTop (𝓝 0))
    (hbound : ∀ n r, |h n r - f r| ≤ M n) :
    Tendsto (fun n => pathInf (h n) 0 (u n)) atTop (𝓝 (pathInf f 0 s)) := by
  have hlim_f := cutoffMoving_tendsto_pathInf_zero_right hs hu
  have hdiff : Tendsto (fun n => |pathInf (h n) 0 (u n) - pathInf f 0 (u n)|)
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun n =>
        cutoffMoving_abs_pathInf_sub_le (u n).2.1 (fun r => hbound n r)) hM
  have hdiff' : Tendsto (fun n => pathInf (h n) 0 (u n) - pathInf f 0 (u n))
      atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 hdiff
  have hsum := hdiff'.add hlim_f
  simpa only [sub_add_cancel, zero_add] using hsum

private lemma cutoffMoving_tendsto_pathInf_uniform {h : ℕ → D 1 ℝ} {f : D 1 ℝ} {s t : I}
    (hst : s ≤ t) {u v : ℕ → I} (huv : ∀ n, u n ≤ v n)
    (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t))
    (hs : ContinuousAt f s) (ht : ContinuousAt f t)
    {M : ℕ → ℝ} (hM : Tendsto M atTop (𝓝 0))
    (hbound : ∀ n r, |h n r - f r| ≤ M n) :
    Tendsto (fun n => pathInf (h n) (u n) (v n)) atTop (𝓝 (pathInf f s t)) := by
  have hlim_f := cutoffMoving_tendsto_pathInf_moving hst hs ht huv hu hv
  have hdiff : Tendsto (fun n => |pathInf (h n) (u n) (v n) - pathInf f (u n) (v n)|)
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun n =>
        cutoffMoving_abs_pathInf_sub_le (huv n) (fun r => hbound n r)) hM
  have hdiff' : Tendsto (fun n => pathInf (h n) (u n) (v n) - pathInf f (u n) (v n))
      atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).2 hdiff
  have hsum := hdiff'.add hlim_f
  simpa only [sub_add_cancel, zero_add] using hsum

private lemma cutoffMoving_tendsto_pathHeight {h : ℕ → D 1 ℝ} {f : D 1 ℝ} {s t : I}
    (hst : s ≤ t) {u v : ℕ → I} (huv : ∀ n, u n ≤ v n)
    (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t))
    (hs : ContinuousAt f s) (ht : ContinuousAt f t)
    {M : ℕ → ℝ} (hM : Tendsto M atTop (𝓝 0))
    (hbound : ∀ n r, |h n r - f r| ≤ M n) :
    Tendsto (fun n => pathHeight (h n) (u n) (v n)) atTop (𝓝 (pathHeight f s t)) := by
  have hinf0 := cutoffMoving_tendsto_pathInf_zero_uniform hu hs hM hbound
  have hinf := cutoffMoving_tendsto_pathInf_uniform hst huv hu hv hs ht hM hbound
  have hfu : Tendsto (fun n => h n (u n)) atTop (𝓝 (f s)) := by
    have hclose : Tendsto (fun n => h n (u n) - f (u n)) atTop (𝓝 0) := by
      have habs : Tendsto (fun n => |h n (u n) - f (u n)|) atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun n => hbound n (u n)) hM
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
    have hfval : Tendsto (fun n => f (u n)) atTop (𝓝 (f s)) := hs.tendsto.comp hu
    have hsum := hclose.add hfval
    simpa only [sub_add_cancel, zero_add] using hsum
  have hfv : Tendsto (fun n => h n (v n)) atTop (𝓝 (f t)) := by
    have hclose : Tendsto (fun n => h n (v n) - f (v n)) atTop (𝓝 0) := by
      have habs : Tendsto (fun n => |h n (v n) - f (v n)|) atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall fun n => hbound n (v n)) hM
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
    have hfval : Tendsto (fun n => f (v n)) atTop (𝓝 (f t)) := ht.tendsto.comp hv
    have hsum := hclose.add hfval
    simpa only [sub_add_cancel, zero_add] using hsum
  have hmax := hinf0.max hinf
  have h1 := hfu.sub hmax
  have h2 := hfv.sub hinf
  unfold pathHeight
  exact h1.add h2

private lemma cutoffMoving_residual_eq_max {p : D 1 ℝ} {r s : I} (hrs : r < s) :
    residual p r s = max (pathInf p r s - Function.leftLim p r) 0 := by
  have hne : r ≠ s := hrs.ne
  unfold residual Prec
  by_cases h : Function.leftLim p r ≤ pathInf p r s
  · have hcond : (r < s ∧ Function.leftLim p r ≤ pathInf p r s) ∨ r = s := Or.inl ⟨hrs, h⟩
    rw [ite_eq_left hcond, max_eq_left (sub_nonneg.mpr h)]
  · have hcond : ¬ ((r < s ∧ Function.leftLim p r ≤ pathInf p r s) ∨ r = s) := by
      rintro (⟨_, hh⟩ | hEq)
      · exact h hh
      · exact hne hEq
    rw [ite_eq_right hcond]
    have hneg : pathInf p r s - Function.leftLim p r < 0 := sub_neg.mpr (lt_of_not_ge h)
    rw [max_eq_right hneg.le]

private lemma cutoffMoving_tendsto_residual {h : ℕ → D 1 ℝ} {f : D 1 ℝ} {r q : I}
    {u : ℕ → I} (hne : r ≠ q) (hq : ContinuousAt f q)
    (hu : Tendsto u atTop (𝓝 q))
    {M : ℕ → ℝ} (hM : Tendsto M atTop (𝓝 0))
    (hbound : ∀ n r, |h n r - f r| ≤ M n) :
    Tendsto (fun n => residual (h n) r (u n)) atTop (𝓝 (residual f r q)) := by
  rcases lt_or_gt_of_ne hne with hrq | hqr
  · have hleft := cutoffMoving_tendsto_leftLim_at_fixed hM hbound r
    have hpath : Tendsto (fun n => pathInf (h n) r (u n)) atTop (𝓝 (pathInf f r q)) := by
      have hlim_f := cutoffMoving_tendsto_pathInf_right hrq hq hu
      have hev : ∀ᶠ n in atTop, r < u n := hu.eventually (Ioi_mem_nhds hrq)
      have hdiff : Tendsto (fun n => |pathInf (h n) r (u n) - pathInf f r (u n)|)
          atTop (𝓝 0) :=
        squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
          (hev.mono fun n hn =>
            cutoffMoving_abs_pathInf_sub_le hn.le (fun v => hbound n v)) hM
      have hdiff' : Tendsto (fun n => pathInf (h n) r (u n) - pathInf f r (u n))
          atTop (𝓝 0) :=
        (tendsto_zero_iff_abs_tendsto_zero _).2 hdiff
      have hsum := hdiff'.add hlim_f
      simpa only [sub_add_cancel, zero_add] using hsum
    have hmax := (hpath.sub hleft).max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [cutoffMoving_residual_eq_max hrq]
    refine hmax.congr' ?_
    filter_upwards [hu.eventually (Ioi_mem_nhds hrq)] with n hn
    exact (cutoffMoving_residual_eq_max hn).symm
  · have hzero_f : residual f r q = 0 := by
      have hnot : ¬ (Prec f r q ∨ r = q) := by
        rintro (⟨hlt, -⟩ | heq)
        · exact (not_lt.mpr hqr.le) hlt
        · exact hqr.ne' heq
      unfold residual
      rw [ite_eq_right hnot]
    have heq : (fun _ : ℕ => residual f r q) =ᶠ[atTop]
        (fun n => residual (h n) r (u n)) := by
      filter_upwards [hu.eventually (Iio_mem_nhds hqr)] with n hn
      rw [hzero_f]
      have hnot : ¬ (Prec (h n) r (u n) ∨ r = u n) := by
        rintro (⟨hlt, -⟩ | heq)
        · exact (not_lt.mpr hn.le) hlt
        · exact hn.ne' heq
      unfold residual
      rw [ite_eq_right hnot]
    exact tendsto_const_nhds.congr' heq

private lemma cutoffMoving_tendsto_tsum_largeJumps {h : ℕ → D 1 ℝ} {f : D 1 ℝ} {s t : I}
    {u v : ℕ → I} (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t))
    (hs : ContinuousAt f s) (ht : ContinuousAt f t)
    {M : ℕ → ℝ} (hM : Tendsto M atTop (𝓝 0))
    (hbound : ∀ n r, |h n r - f r| ≤ M n)
    {ε : ℝ} (hε : 0 < ε) (hjump : ∀ r : I, f r - Function.leftLim f r ≠ ε)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun n => ∑' r : I, if ε < h n r - Function.leftLim (h n) r then
        F (residual (h n) r (u n), residual (h n) r (v n),
          h n r - Function.leftLim (h n) r) else 0) atTop
      (𝓝 (∑' r : I, if ε < f r - Function.leftLim f r then
        F (residual f r s, residual f r t, f r - Function.leftLim f r) else 0)) := by
  classical
  let termF : I → ℝ := fun r =>
    if ε < f r - Function.leftLim f r then
      F (residual f r s, residual f r t, f r - Function.leftLim f r) else 0
  let termH : ℕ → I → ℝ := fun n r =>
    if ε < h n r - Function.leftLim (h n) r then
      F (residual (h n) r (u n), residual (h n) r (v n),
        h n r - Function.leftLim (h n) r) else 0
  change Tendsto (fun n => ∑' r : I, termH n r) atTop (𝓝 (∑' r : I, termF r))
  have hSfinite : {r : I | ε < f r - Function.leftLim f r}.Finite :=
    cutoffMoving_finite_signed_jump_gt f hε
  let S : Finset I := hSfinite.toFinset
  have hS_mem : ∀ r : I, r ∈ S ↔ ε < f r - Function.leftLim f r := by
    intro r
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hsuppF : Function.support termF ⊆ Set.range (fun r : S => (r : I)) := by
    intro r hr
    have hgt : ε < f r - Function.leftLim f r := by
      by_contra hnot
      apply hr
      dsimp only [termF]
      rw [ite_eq_right hnot]
    exact ⟨⟨r, (hS_mem r).mpr hgt⟩, rfl⟩
  have hsumF : (∑' r : I, termF r) = ∑ r : S, termF (r : I) := by
    have hinj : Function.Injective (fun r : S => (r : I)) := Subtype.val_injective
    have heq := hinj.tsum_eq hsuppF
    rw [tsum_fintype] at heq
    exact heq.symm
  let T : Set I := {r | ε / 2 < f r - Function.leftLim f r}
  have hTfinite : T.Finite := cutoffMoving_finite_signed_jump_gt f (half_pos hε)
  have hgap : ∃ δ > 0, ∀ r ∈ T, δ ≤ |(f r - Function.leftLim f r) - ε| := by
    by_cases hTne : T.Nonempty
    · obtain ⟨a, haT, hmin⟩ := Set.exists_min_image T
        (fun r : I => |(f r - Function.leftLim f r) - ε|) hTfinite hTne
      have hne : (f a - Function.leftLim f a) - ε ≠ 0 := sub_ne_zero.mpr (hjump a)
      exact ⟨|(f a - Function.leftLim f a) - ε|, abs_pos.mpr hne, fun r hr => hmin r hr⟩
    · exact ⟨1, one_pos, fun r hr => absurd ⟨r, hr⟩ hTne⟩
  obtain ⟨δ, hδpos, hδ⟩ := hgap
  let η₀ : ℝ := min (ε / 2) δ / 2
  have hη₀pos : 0 < η₀ := half_pos (lt_min (half_pos hε) hδpos)
  have hev_small : ∀ᶠ n in atTop, M n < η₀ := hM.eventually (Iio_mem_nhds hη₀pos)
  have h2η₀ : 2 * η₀ = min (ε / 2) δ := by dsimp [η₀]; ring
  have h2η₀_eps : 2 * η₀ ≤ ε / 2 := by rw [h2η₀]; exact min_le_left _ _
  have h2η₀_del : 2 * η₀ ≤ δ := by rw [h2η₀]; exact min_le_right _ _
  have hsuppH : ∀ᶠ n in atTop,
      Function.support (termH n) ⊆ Set.range (fun r : S => (r : I)) := by
    filter_upwards [hev_small] with n hMn r hr
    have hgt : ε < h n r - Function.leftLim (h n) r := by
      by_contra hnot
      apply hr
      dsimp only [termH]
      rw [ite_eq_right hnot]
    have hdiff : |(h n r - Function.leftLim (h n) r) -
        (f r - Function.leftLim f r)| ≤ 2 * M n := by
      calc
        |(h n r - Function.leftLim (h n) r) -
            (f r - Function.leftLim f r)|
            = |(h n r - f r) -
                (Function.leftLim (h n) r - Function.leftLim f r)| := by
                congr 1
                ring
        _ ≤ |h n r - f r| +
              |Function.leftLim (h n) r - Function.leftLim f r| :=
              cutoffMoving_abs_sub_le_abs_add_abs _ _
        _ ≤ M n + M n := add_le_add (hbound n r)
              (cutoffMoving_leftLim_abs_le (h n) f (fun x => hbound n x) r)
        _ = 2 * M n := by ring
    have hdiff_lt : |(h n r - Function.leftLim (h n) r) -
        (f r - Function.leftLim f r)| < 2 * η₀ := by linarith
    have hf_lower : ε - 2 * η₀ < f r - Function.leftLim f r := by
      have := (abs_lt.mp hdiff_lt).2
      linarith
    have hrT : r ∈ T := by
      have hhalf : ε / 2 ≤ ε - 2 * η₀ := by linarith
      exact lt_of_le_of_lt hhalf hf_lower
    have hgapr : δ ≤ |(f r - Function.leftLim f r) - ε| := hδ r hrT
    have hrS : r ∈ S := by
      rw [hS_mem]
      by_contra hle
      have hxle : f r - Function.leftLim f r ≤ ε := le_of_not_gt hle
      have habs : |(f r - Function.leftLim f r) - ε| =
          ε - (f r - Function.leftLim f r) := by
        rw [abs_of_nonpos (by linarith)]
        ring
      have hleδ : f r - Function.leftLim f r ≤ ε - δ := by
        rw [habs] at hgapr
        linarith
      have hupper : h n r - Function.leftLim (h n) r < ε := by
        have hle' : h n r - Function.leftLim (h n) r ≤
            (f r - Function.leftLim f r) + 2 * M n := by
          have := (abs_le.mp (le_of_lt hdiff_lt)).2
          linarith
        linarith
      linarith
    exact ⟨⟨r, hrS⟩, rfl⟩
  have hsumH : ∀ᶠ n in atTop,
      (∑' r : I, termH n r) = ∑ r : S, termH n (r : I) := by
    filter_upwards [hsuppH] with n hn
    have hinj : Function.Injective (fun r : S => (r : I)) := Subtype.val_injective
    have heq := hinj.tsum_eq hn
    rw [tsum_fintype] at heq
    exact heq.symm
  have htermF : ∀ r : S, termF (r : I) =
      F (residual f (r : I) s, residual f (r : I) t,
        f (r : I) - Function.leftLim f (r : I)) := by
    intro r
    have hgt : ε < f (r : I) - Function.leftLim f (r : I) := (hS_mem (r : I)).mp r.2
    dsimp only [termF]
    rw [ite_eq_left hgt]
  have hpoint : ∀ r : S, Tendsto (fun n => termH n (r : I)) atTop (𝓝 (termF (r : I))) := by
    intro r
    let ri : I := (r : I)
    have hgt : ε < f ri - Function.leftLim f ri := (hS_mem ri).mp r.2
    have hne_s : ri ≠ s := by
      intro hEq
      have hgt' : ε < f s - Function.leftLim f s := by
        have h := hgt
        rw [hEq] at h
        exact h
      rw [hs.continuousWithinAt.leftLim_eq, sub_self] at hgt'
      exact (not_lt_of_ge hε.le) hgt'
    have hne_t : ri ≠ t := by
      intro hEq
      have hgt' : ε < f t - Function.leftLim f t := by
        have h := hgt
        rw [hEq] at h
        exact h
      rw [ht.continuousWithinAt.leftLim_eq, sub_self] at hgt'
      exact (not_lt_of_ge hε.le) hgt'
    have hres_s := cutoffMoving_tendsto_residual hne_s hs hu hM hbound
    have hres_t := cutoffMoving_tendsto_residual hne_t ht hv hM hbound
    have hjtend : Tendsto (fun n => h n ri - Function.leftLim (h n) ri)
        atTop (𝓝 (f ri - Function.leftLim f ri)) :=
      (cutoffMoving_tendsto_at_fixed hM hbound ri).sub
        (cutoffMoving_tendsto_leftLim_at_fixed hM hbound ri)
    have hFtend : Tendsto (fun n =>
        F (residual (h n) ri (u n), residual (h n) ri (v n),
          h n ri - Function.leftLim (h n) ri)) atTop
        (𝓝 (F (residual f ri s, residual f ri t,
          f ri - Function.leftLim f ri))) :=
      (hF.continuousAt (x := (residual f ri s, residual f ri t,
        f ri - Function.leftLim f ri))).tendsto.comp
        (hres_s.prodMk_nhds (hres_t.prodMk_nhds hjtend))
    have hev : (fun n => termH n ri) =ᶠ[atTop]
        (fun n => F (residual (h n) ri (u n), residual (h n) ri (v n),
          h n ri - Function.leftLim (h n) ri)) := by
      filter_upwards [hjtend.eventually (Ioi_mem_nhds hgt)] with n hn
      dsimp only [termH]
      rw [ite_eq_left hn]
    rw [htermF r]
    exact hFtend.congr' hev.symm
  have hsum_tend : Tendsto (fun n => ∑ r : S, termH n (r : I)) atTop
      (𝓝 (∑ r : S, termF (r : I))) := by
    apply tendsto_finsetSum Finset.univ
    intro r _
    exact hpoint r
  have hfinal : Tendsto (fun n => ∑' r : I, termH n r) atTop
      (𝓝 (∑' r : I, termF r)) := by
    rw [hsumF]
    refine hsum_tend.congr' ?_
    filter_upwards [hsumH] with n hn
    exact hn.symm
  exact hfinal

private lemma cutoffMoving_tendsto_cutoffCode {c : ℝ → ℝ → ℝ} {a ε : ℝ}
    {F : ℝ × ℝ × ℝ → ℝ} (hF : Continuous F)
    (hcode : ∀ (p : D 1 ℝ) (s t : I),
      cutoffCode c a ε p s t =
        (∑' r : I, if ε < p r - Function.leftLim p r then
          F (residual p r s, residual p r t, p r - Function.leftLim p r) else 0) +
        a * pathHeight p s t)
    {h : ℕ → D 1 ℝ} {f : D 1 ℝ} {s t : I} (hst : s ≤ t)
    {u v : ℕ → I} (huv : ∀ n, u n ≤ v n)
    (hu : Tendsto u atTop (𝓝 s)) (hv : Tendsto v atTop (𝓝 t))
    (hs : ContinuousAt f s) (ht : ContinuousAt f t)
    {M : ℕ → ℝ} (hM : Tendsto M atTop (𝓝 0))
    (hbound : ∀ n r, |h n r - f r| ≤ M n)
    (hε : 0 < ε) (hjump : ∀ r : I, f r - Function.leftLim f r ≠ ε) :
    Tendsto (fun n => cutoffCode c a ε (h n) (u n) (v n)) atTop
      (𝓝 (cutoffCode c a ε f s t)) := by
  have hsum := cutoffMoving_tendsto_tsum_largeJumps hu hv hs ht hM hbound hε hjump hF
  have hph := cutoffMoving_tendsto_pathHeight hst huv hu hv hs ht hM hbound
  have hlim := hsum.add ((tendsto_const_nhds (x := a)).mul hph)
  rw [hcode f s t]
  refine hlim.congr' ?_
  filter_upwards with n
  exact (hcode (h n) (u n) (v n)).symm

private lemma cutoffMoving_leftLim_comp_timeChange (u : D 1 ℝ) (τ : TimeChange 1) (t : I) :
    Function.leftLim u (τ t) = Function.leftLim (fun s => u (τ s)) t := by
  by_cases ht : t = 0
  · subst t
    have hτ : τ (0 : I) = 0 := TimeChange.apply_zero τ zero_le_one
    simp only [leftLim_eq_of_isBot (a := (0 : I)) isBot_bot, hτ]
  · have ht0 : (0 : I) < t := bot_lt_iff_ne_bot.mpr ht
    have largeJumpsNeBot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    symm
    apply leftLim_eq_of_tendsto
    apply ((isCadlag u).tendsto_nhdsLT_leftLim (τ t)).comp
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨τ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact τ.strictMono hs

private lemma cutoffMoving_leftLim_reparam (p : D 1 ℝ) (κ : TimeChange 1) (t : I) :
    Function.leftLim (reparam p κ) (κ.symm t) = Function.leftLim p t := by
  have h := cutoffMoving_leftLim_comp_timeChange p κ (κ.symm t)
  rw [κ.apply_symm_apply] at h
  change Function.leftLim (fun s => p (κ s)) (κ.symm t) = Function.leftLim p t
  exact h.symm

private lemma cutoffMoving_leftLim_reparam_apply (p : D 1 ℝ) (κ : TimeChange 1) (u : I) :
    Function.leftLim (reparam p κ) u = Function.leftLim p (κ u) := by
  have h := cutoffMoving_leftLim_reparam p κ (κ u)
  simpa only [κ.symm_apply_apply] using h

private lemma cutoffMoving_pathInf_reparam (p : D 1 ℝ) (κ : TimeChange 1) (s t : I) :
    pathInf (reparam p κ) (κ.symm s) (κ.symm t) = pathInf p s t := by
  unfold pathInf
  congr 1
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨κ u, ⟨?_, ?_⟩, rfl⟩
    · rw [← κ.apply_symm_apply s]
      exact κ.monotone hu.1
    · rw [← κ.apply_symm_apply t]
      exact κ.monotone hu.2
  · rintro ⟨v, hv, rfl⟩
    refine ⟨κ.symm v, ⟨?_, ?_⟩, ?_⟩
    · exact κ.symm.monotone hv.1
    · exact κ.symm.monotone hv.2
    · simp [reparam]

private lemma cutoffMoving_residual_reparam (p : D 1 ℝ) (κ : TimeChange 1) (s t : I) :
    residual (reparam p κ) (κ.symm s) (κ.symm t) = residual p s t := by
  unfold residual
  have hcond : (Prec (reparam p κ) (κ.symm s) (κ.symm t) ∨ κ.symm s = κ.symm t) ↔
      (Prec p s t ∨ s = t) := by
    unfold Prec
    rw [cutoffMoving_pathInf_reparam p κ s t, cutoffMoving_leftLim_reparam p κ s]
    constructor
    · rintro (⟨hlt, hle⟩ | heq)
      · exact Or.inl ⟨(κ.symm.lt_iff_lt).mp hlt, hle⟩
      · exact Or.inr (κ.symm.injective heq)
    · rintro (⟨hlt, hle⟩ | heq)
      · exact Or.inl ⟨(κ.symm.lt_iff_lt).mpr hlt, hle⟩
      · exact Or.inr (congrArg κ.symm heq)
  by_cases h : Prec p s t ∨ s = t
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h,
      cutoffMoving_pathInf_reparam p κ s t, cutoffMoving_leftLim_reparam p κ s]
  · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h]

private lemma cutoffMoving_pathHeight_reparam (p : D 1 ℝ) (κ : TimeChange 1) (s t : I) :
    pathHeight (reparam p κ) (κ.symm s) (κ.symm t) = pathHeight p s t := by
  have h0 : κ.symm (0 : I) = 0 := TimeChange.apply_zero κ.symm zero_le_one
  have hvs : (reparam p κ) (κ.symm s) = p s := by simp [reparam]
  have hvt : (reparam p κ) (κ.symm t) = p t := by simp [reparam]
  unfold pathHeight
  conv_lhs => rw [← h0]
  rw [cutoffMoving_pathInf_reparam p κ 0 s,
    cutoffMoving_pathInf_reparam p κ s t, hvs, hvt]

private lemma cutoffMoving_cutoffCode_reparam (c : ℝ → ℝ → ℝ) (a ε : ℝ)
    (p : D 1 ℝ) (κ : TimeChange 1) (s t : I) :
    cutoffCode c a ε (reparam p κ) (κ.symm s) (κ.symm t) =
      cutoffCode c a ε p s t := by
  have hph := cutoffMoving_pathHeight_reparam p κ s t
  have hterm : ∀ u : I,
      (if ε < (reparam p κ) u - Function.leftLim (reparam p κ) u then
        c |residual (reparam p κ) u (κ.symm s) - residual (reparam p κ) u (κ.symm t)|
            ((reparam p κ) u - Function.leftLim (reparam p κ) u) -
          a * |residual (reparam p κ) u (κ.symm s) - residual (reparam p κ) u (κ.symm t)|
        else 0) =
      (if ε < p (κ u) - Function.leftLim p (κ u) then
        c |residual p (κ u) s - residual p (κ u) t|
            (p (κ u) - Function.leftLim p (κ u)) -
          a * |residual p (κ u) s - residual p (κ u) t|
        else 0) := by
    intro u
    have hval : (reparam p κ) u = p (κ u) := rfl
    have hl : Function.leftLim (reparam p κ) u = Function.leftLim p (κ u) :=
      cutoffMoving_leftLim_reparam_apply p κ u
    have hrs : residual (reparam p κ) u (κ.symm s) = residual p (κ u) s := by
      simpa only [κ.symm_apply_apply] using cutoffMoving_residual_reparam p κ (κ u) s
    have hrt : residual (reparam p κ) u (κ.symm t) = residual p (κ u) t := by
      simpa only [κ.symm_apply_apply] using cutoffMoving_residual_reparam p κ (κ u) t
    rw [hval, hl, hrs, hrt]
  have hsum : (∑' u : I, if ε < (reparam p κ) u - Function.leftLim (reparam p κ) u then
        c |residual (reparam p κ) u (κ.symm s) - residual (reparam p κ) u (κ.symm t)|
            ((reparam p κ) u - Function.leftLim (reparam p κ) u) -
          a * |residual (reparam p κ) u (κ.symm s) - residual (reparam p κ) u (κ.symm t)|
        else 0) =
      (∑' r : I, if ε < p r - Function.leftLim p r then
        c |residual p r s - residual p r t| (p r - Function.leftLim p r) -
          a * |residual p r s - residual p r t| else 0) := by
    calc
      (∑' u : I, if ε < (reparam p κ) u - Function.leftLim (reparam p κ) u then
          c |residual (reparam p κ) u (κ.symm s) - residual (reparam p κ) u (κ.symm t)|
              ((reparam p κ) u - Function.leftLim (reparam p κ) u) -
            a * |residual (reparam p κ) u (κ.symm s) - residual (reparam p κ) u (κ.symm t)|
          else 0)
          = ∑' u : I, if ε < p (κ u) - Function.leftLim p (κ u) then
              c |residual p (κ u) s - residual p (κ u) t|
                  (p (κ u) - Function.leftLim p (κ u)) -
                a * |residual p (κ u) s - residual p (κ u) t|
              else 0 := by
              exact tsum_congr hterm
      _ = ∑' r : I, if ε < p r - Function.leftLim p r then
            c |residual p r s - residual p r t| (p r - Function.leftLim p r) -
              a * |residual p r s - residual p r t| else 0 :=
            κ.toEquiv.tsum_eq (fun r : I =>
              if ε < p r - Function.leftLim p r then
                c |residual p r s - residual p r t| (p r - Function.leftLim p r) -
                  a * |residual p r s - residual p r t| else 0)
  unfold cutoffCode
  rw [hph, hsum]

private lemma cutoffMoving_continuousAt (c : ℝ → ℝ → ℝ) (a ε : ℝ)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : Continuous F)
    (hcode : ∀ (p : D 1 ℝ) (s t : I),
      cutoffCode c a ε p s t =
        (∑' r : I, if ε < p r - Function.leftLim p r then
          F (residual p r s, residual p r t, p r - Function.leftLim p r) else 0) +
        a * pathHeight p s t)
    {f : D 1 ℝ} {s t : I} (hs : ContinuousAt f s) (ht : ContinuousAt f t)
    (hε : 0 < ε) (hjump : ∀ r : I, f r - Function.leftLim f r ≠ ε) :
    ContinuousAt (fun p : D 1 ℝ × I × I =>
      cutoffCode c a ε p.1 (min p.2.1 p.2.2) (max p.2.1 p.2.2)) (f, s, t) := by
  have hcont_min : ContinuousAt f (min s t) := by
    rcases le_total s t with hle | hle
    · have heq : min s t = s := min_eq_left hle
      rwa [heq]
    · have heq : min s t = t := min_eq_right hle
      rwa [heq]
  have hcont_max : ContinuousAt f (max s t) := by
    rcases le_total s t with hle | hle
    · have heq : max s t = t := max_eq_right hle
      rwa [heq]
    · have heq : max s t = s := max_eq_left hle
      rwa [heq]
  rw [ContinuousAt]
  refine (tendsto_nhds_iff_seq_tendsto).2 ?_
  intro x hx
  let g : ℕ → D 1 ℝ := fun n => (x n).1
  let u : ℕ → I := fun n => (x n).2.1
  let v : ℕ → I := fun n => (x n).2.2
  have hg : Tendsto g atTop (𝓝 f) :=
    (continuous_fst.tendsto (f, s, t)).comp hx
  have hu : Tendsto u atTop (𝓝 s) :=
    ((continuous_fst.comp continuous_snd).tendsto (f, s, t)).comp hx
  have hv : Tendsto v atTop (𝓝 t) :=
    ((continuous_snd.comp continuous_snd).tendsto (f, s, t)).comp hx
  have hmin : Tendsto (fun n => min (u n) (v n)) atTop (𝓝 (min s t)) := hu.min hv
  have hmax : Tendsto (fun n => max (u n) (v n)) atTop (𝓝 (max s t)) := hu.max hv
  obtain ⟨τ, hτ⟩ := exists_jumpAligned hg
  let h : ℕ → D 1 ℝ := fun n => reparam (g n) (τ n)
  let a' : ℕ → I := fun n => (τ n).symm (min (u n) (v n))
  let b' : ℕ → I := fun n => (τ n).symm (max (u n) (v n))
  have ha' : Tendsto a' atTop (𝓝 (min s t)) :=
    jumpAligned_tendsto_comp_symm hτ hmin
  have hb' : Tendsto b' atTop (𝓝 (max s t)) :=
    jumpAligned_tendsto_comp_symm hτ hmax
  have hab' : ∀ n, a' n ≤ b' n := fun n =>
    (τ n).symm.monotone min_le_max
  let M : ℕ → ℝ := fun n => ⨆ r : I, |h n r - f r|
  have hM : Tendsto M atTop (𝓝 0) := by
    have hEq : M = fun n => ⨆ t : I, |g n (τ n t) - f t| := by
      funext n
      dsimp only [M, h, reparam]
      apply iSup_congr
      intro t
      rfl
    simpa only [hEq] using hτ.2
  have hbound : ∀ n r, |h n r - f r| ≤ M n := by
    intro n r
    have hbdd : BddAbove (Set.range fun v : I => |h n v - f v|) := by
      simpa only [Real.dist_eq, OrderIso.refl_apply] using
        (bddAbove_range_dist (h n) f (OrderIso.refl _))
    exact le_ciSup hbdd r
  have hlim := cutoffMoving_tendsto_cutoffCode hF hcode min_le_max hab' ha' hb'
    hcont_min hcont_max hM hbound hε hjump
  change Tendsto (fun n => cutoffCode c a ε (g n) (min (u n) (v n)) (max (u n) (v n)))
    atTop (𝓝 (cutoffCode c a ε f (min s t) (max s t)))
  refine hlim.congr' ?_
  filter_upwards with n
  exact cutoffMoving_cutoffCode_reparam c a ε (g n) (τ n) (min (u n) (v n)) (max (u n) (v n))

/-- The distance code with cutoff `ε` is continuous at `(f, s, t)`, jointly in the path and in the times
`s ≤ t`, if `s` and `t` are continuity times of `f` and if `f` has no jump of size `ε`. -/
theorem continuousAt_cutoffCode_dist {f : D 1 ℝ} {s t : I} (hs : ContinuousAt f s) (ht : ContinuousAt f t)
    {ε : ℝ} (hε : 0 < ε) (hjump : ∀ r : I, f r - Function.leftLim f r ≠ ε) (a : ℝ) :
    ContinuousAt (fun p : D 1 ℝ × I × I => cutoffCode distCost a ε p.1 (min p.2.1 p.2.2) (max p.2.1 p.2.2))
      (f, s, t) := by
  let F : ℝ × ℝ × ℝ → ℝ := fun x =>
    distCost |x.1 - x.2.1| x.2.2 - a * |x.1 - x.2.1|
  have hF : Continuous F := by
    have hx1 : Continuous (fun x : ℝ × ℝ × ℝ => x.1) := continuous_fst
    have hx2 : Continuous (fun x : ℝ × ℝ × ℝ => x.2.1) :=
      continuous_fst.comp continuous_snd
    have hx3 : Continuous (fun x : ℝ × ℝ × ℝ => x.2.2) :=
      continuous_snd.comp continuous_snd
    have hh : Continuous (fun x : ℝ × ℝ × ℝ => |x.1 - x.2.1|) :=
      continuous_abs.comp (hx1.sub hx2)
    have hdc : Continuous (fun x : ℝ × ℝ × ℝ =>
        distCost |x.1 - x.2.1| x.2.2) :=
      (continuous_fst.min (continuous_snd.sub continuous_fst)).comp (hh.prodMk hx3)
    exact hdc.sub (continuous_const.mul hh)
  refine cutoffMoving_continuousAt distCost a ε hF ?_ hs ht hε hjump
  intro p x y
  rfl

/-- The same for the variance code. -/
theorem continuousAt_cutoffCode_var {f : D 1 ℝ} {s t : I} (hs : ContinuousAt f s) (ht : ContinuousAt f t)
    {ε : ℝ} (hε : 0 < ε) (hjump : ∀ r : I, f r - Function.leftLim f r ≠ ε) (a : ℝ) :
    ContinuousAt (fun p : D 1 ℝ × I × I => cutoffCode varCost a ε p.1 (min p.2.1 p.2.2) (max p.2.1 p.2.2))
      (f, s, t) := by
  let F : ℝ × ℝ × ℝ → ℝ := fun x =>
    |x.1 - x.2.1| - |x.1 - x.2.1| ^ 2 / max x.2.2 ε - a * |x.1 - x.2.1|
  have hF : Continuous F := by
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
  refine cutoffMoving_continuousAt varCost a ε hF ?_ hs ht hε hjump
  intro p x y
  unfold cutoffCode
  have hsum : (∑' r : I, if ε < p r - Function.leftLim p r then
        varCost |residual p r x - residual p r y| (p r - Function.leftLim p r) -
          a * |residual p r x - residual p r y| else 0) =
      (∑' r : I, if ε < p r - Function.leftLim p r then
        F (residual p r x, residual p r y, p r - Function.leftLim p r) else 0) := by
    apply tsum_congr
    intro r
    by_cases hgt : ε < p r - Function.leftLim p r
    · rw [ite_eq_left hgt, ite_eq_left hgt]
      dsimp only [F, varCost]
      rw [max_eq_left hgt.le]
    · rw [ite_eq_right hgt, ite_eq_right hgt]
  rw [hsum]

end LevyMaps
