module

public import LevyMaps.Statements.PathLooptree
public import BGW.Skorokhod.JumpMatching
public import BGW.Skorokhod.StepApprox
public import BGW.Skorokhod.PathWindowInf

/-!
# Large jumps along a converging sequence of paths

If paths converge for the Skorokhod topology, the infima between two continuity times of the limit
converge, and so do the sums over the jumps larger than a fixed level.
-/

@[expose] public section

namespace LevyMaps

open Filter Topology BGW.Skorokhod
open scoped unitInterval Classical

private lemma pathInf_eq_windowInf (p : D 1 ℝ) {s t : I} (hst : s ≤ t) :
    pathInf p s t = windowInf p s.2.1 hst t.2.2 := by
  unfold pathInf windowInf
  rw [← sInf_range]
  congr 1
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u.1, hu.1, hu.2⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u.1, s.2.1.trans u.2.1, u.2.2.trans t.2.2⟩, ⟨u.2.1, u.2.2⟩, rfl⟩

private lemma finite_signed_jump_gt (p : D 1 ℝ) {ε : ℝ} (hε : 0 < ε) :
    {r : I | ε < p r - Function.leftLim p r}.Finite := by
  classical
  refine (finite_setOf_jump_gt p hε).subset ?_
  intro r hr
  simp only [Set.mem_ofPred_eq] at hr ⊢
  have hpos : 0 < p r - Function.leftLim p r := lt_trans hε hr
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos hpos]
  exact hr

private lemma bddBelow_path_image (p : D 1 ℝ) (r t : I) :
    BddBelow (p '' Set.Icc r t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range p)
  refine ⟨p 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (p u) (p 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma bddBelow_comp_image (p : D 1 ℝ) (τ : TimeChange 1) (A : Set I) :
    BddBelow ((fun v : I => p (τ v)) '' A) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range p)
  refine ⟨p 0 - C, ?_⟩
  rintro y ⟨v, _, rfl⟩
  have hd : dist (p (τ v)) (p 0) ≤ C := hC (τ v) 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma abs_sub_le_add_abs_sub (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
  have h := abs_add_le (a - b) (b - c)
  have heq : (a - b) + (b - c) = a - c := by ring
  rwa [heq] at h

private lemma abs_sub_le_abs_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have h := abs_add_le a (-b)
  simpa only [sub_eq_add_neg, abs_neg] using h

private lemma between_abs_sub_le {a b x : ℝ}
    (h : (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)) : |x - a| ≤ |b - a| := by
  rcases h with ⟨hax, hxb⟩ | ⟨hbx, hxa⟩
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

private lemma abs_sInf_image_sub_le {A : Set I} {h f : I → ℝ} {M : ℝ} (hA : A.Nonempty)
    (hbdd_h : BddBelow (h '' A)) (hbdd_f : BddBelow (f '' A))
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

private lemma tendsto_pathInf_right {f : D 1 ℝ} {r s : I} (hrs : r < s)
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
  have hbdd_A : BddBelow (f '' A) := bddBelow_path_image f r s
  have hbdd_An : BddBelow (f '' An) := bddBelow_path_image f r (u n)
  have hclose : ∀ v : I, (u n ≤ v ∧ v ≤ s) ∨ (s ≤ v ∧ v ≤ u n) →
      |f v - f s| < ε / 8 := by
    intro v hv
    have hdist_v : dist v s < δc := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have h1 : |(v : ℝ) - (s : ℝ)| ≤ |(u n : ℝ) - (s : ℝ)| :=
        between_abs_sub_le (by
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

private lemma pathInf_timeChange_comp (p : D 1 ℝ) (τ : TimeChange 1) (r s : I) :
    pathInf p (τ r) s =
      sInf ((fun v : I => p (τ v)) '' Set.Icc r (τ.symm s)) := by
  unfold pathInf
  congr 1
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨τ.symm u, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have h1 : τ r ≤ τ (τ.symm u) := by
          simpa only [τ.apply_symm_apply] using hu.1
        exact (τ.le_iff_le).mp h1
      · have h2 : τ (τ.symm u) ≤ τ (τ.symm s) := by
          simpa only [τ.apply_symm_apply] using hu.2
        exact (τ.le_iff_le).mp h2
    · simp only [τ.apply_symm_apply]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨τ v, ⟨?_, ?_⟩, rfl⟩
    · exact (τ.le_iff_le).mpr hv.1
    · have h1 : τ v ≤ τ (τ.symm s) := (τ.le_iff_le).mpr hv.2
      simpa only [τ.apply_symm_apply] using h1

private lemma aligned_bddAbove (u f : D 1 ℝ) (τ : TimeChange 1) :
    BddAbove (Set.range fun t : I => |u (τ t) - f t|) := by
  simpa only [Real.dist_eq, abs_sub_comm] using bddAbove_range_dist f u τ

private lemma leftLim_comp_timeChange (u : D 1 ℝ) (τ : TimeChange 1) (t : I) :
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

private lemma leftLim_aligned_abs_le (u f : D 1 ℝ) (τ : TimeChange 1) (t : I) :
    |Function.leftLim u (τ t) - Function.leftLim f t| ≤
      ⨆ s : I, |u (τ s) - f s| := by
  rw [leftLim_comp_timeChange]
  by_cases ht : t = 0
  · subst t
    simp only [leftLim_eq_of_isBot (a := (0 : I)) isBot_bot]
    exact le_ciSup_of_le (aligned_bddAbove u f τ) 0 le_rfl
  · have ht0 : (0 : I) < t := bot_lt_iff_ne_bot.mpr ht
    have largeJumpsNeBot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
    have hu : Tendsto (fun s => u (τ s)) (𝓝[<] t)
        (𝓝 (Function.leftLim (fun s => u (τ s)) t)) := by
      apply tendsto_leftLim_of_tendsto
      refine ⟨Function.leftLim u (τ t), ?_⟩
      apply ((isCadlag u).tendsto_nhdsLT_leftLim (τ t)).comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨τ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact τ.strictMono hs
    have hf := (isCadlag f).tendsto_nhdsLT_leftLim t
    apply le_of_tendsto (hu.sub hf).abs
    exact Eventually.of_forall fun s =>
      le_ciSup_of_le (aligned_bddAbove u f τ) s le_rfl

private lemma tendsto_pathInf_left_moving {g : ℕ → D 1 ℝ} {f : D 1 ℝ}
    {τ : ℕ → TimeChange 1} (hτ : JumpAligned g f τ) {r s : I} (hrs : r < s)
    (hs : ContinuousAt f s) :
    Tendsto (fun n => pathInf (g n) (τ n r) s) atTop (𝓝 (pathInf f r s)) := by
  have hs_n : Tendsto (fun n => (τ n).symm s) atTop (𝓝 s) :=
    jumpAligned_tendsto_comp_symm hτ (r := fun _ => s) tendsto_const_nhds
  have hlim_f : Tendsto (fun n => pathInf f r ((τ n).symm s)) atTop (𝓝 (pathInf f r s)) :=
    tendsto_pathInf_right hrs hs hs_n
  let M : ℕ → ℝ := fun n => ⨆ v : I, |g n (τ n v) - f v|
  have hM : Tendsto M atTop (𝓝 0) := hτ.2
  have hdiff : ∀ n, r < (τ n).symm s →
      |pathInf (g n) (τ n r) s - pathInf f r s| ≤
        M n + |pathInf f r ((τ n).symm s) - pathInf f r s| := by
    intro n hn
    have hEq := pathInf_timeChange_comp (g n) (τ n) r s
    have hA : (Set.Icc r ((τ n).symm s)).Nonempty := ⟨(τ n).symm s, hn.le, le_rfl⟩
    have hpert : |sInf ((fun v : I => g n (τ n v)) '' Set.Icc r ((τ n).symm s)) -
        sInf (f '' Set.Icc r ((τ n).symm s))| ≤ M n :=
      abs_sInf_image_sub_le (M := M n) hA
        (bddBelow_comp_image (g n) (τ n) _) (bddBelow_path_image f r _)
        (fun v _ => le_ciSup (aligned_bddAbove (g n) f (τ n)) v)
    rw [hEq]
    calc
      |sInf ((fun v : I => g n (τ n v)) '' Set.Icc r ((τ n).symm s)) - pathInf f r s|
          ≤ |sInf ((fun v : I => g n (τ n v)) '' Set.Icc r ((τ n).symm s)) -
                sInf (f '' Set.Icc r ((τ n).symm s))| +
              |sInf (f '' Set.Icc r ((τ n).symm s)) - pathInf f r s| :=
            abs_sub_le_add_abs_sub _ _ _
      _ ≤ M n + |pathInf f r ((τ n).symm s) - pathInf f r s| := by
            exact add_le_add hpert le_rfl
  have hev_r : ∀ᶠ n in atTop, r < (τ n).symm s :=
    hs_n.eventually (Ioi_mem_nhds hrs)
  have h1 : Tendsto (fun n => |pathInf f r ((τ n).symm s) - pathInf f r s|)
      atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => pathInf f r s) atTop (𝓝 (pathInf f r s)) :=
      tendsto_const_nhds
    have h := (hlim_f.sub hconst).abs
    simpa only [sub_self, abs_zero] using h
  have hbound : Tendsto (fun n => M n + |pathInf f r ((τ n).symm s) - pathInf f r s|)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hM.add h1
  have hzero : Tendsto (fun n => |pathInf (g n) (τ n r) s - pathInf f r s|)
      atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (hev_r.mono hdiff) hbound
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [Real.dist_eq] using hzero

private lemma residual_eq_max {p : D 1 ℝ} {r s : I} (hrs : r < s) :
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

private lemma tendsto_residual_at {g : ℕ → D 1 ℝ} {f : D 1 ℝ}
    {τ : ℕ → TimeChange 1} (hτ : JumpAligned g f τ) {r s : I}
    (hs : ContinuousAt f s)
    (hτr : Tendsto (fun n => τ n r) atTop (𝓝 r))
    (hl : Tendsto (fun n => Function.leftLim (g n) (τ n r)) atTop
      (𝓝 (Function.leftLim f r)))
    (hne : r ≠ s) :
    Tendsto (fun n => residual (g n) (τ n r) s) atTop (𝓝 (residual f r s)) := by
  rcases lt_or_gt_of_ne hne with hrs | hsr
  · have hpath : Tendsto (fun n => pathInf (g n) (τ n r) s) atTop (𝓝 (pathInf f r s)) :=
      tendsto_pathInf_left_moving hτ hrs hs
    have hmax : Tendsto (fun n => max (pathInf (g n) (τ n r) s -
        Function.leftLim (g n) (τ n r)) 0) atTop
        (𝓝 (max (pathInf f r s - Function.leftLim f r) 0)) :=
      (hpath.sub hl).max tendsto_const_nhds
    rw [← residual_eq_max hrs] at hmax
    apply hmax.congr'
    filter_upwards [hτr.eventually (Iio_mem_nhds hrs)] with n hn
    exact (residual_eq_max hn).symm
  · have hzero : residual f r s = 0 := by
      have hcond : ¬ ((r < s ∧ Function.leftLim f r ≤ pathInf f r s) ∨ r = s) := by
        rintro (⟨hlt, -⟩ | hEq)
        · exact (not_lt.mpr hsr.le) hlt
        · exact hsr.ne' hEq
      unfold residual Prec
      rw [ite_eq_right hcond]
    have hev : (fun _ : ℕ => residual f r s) =ᶠ[atTop]
        (fun n => residual (g n) (τ n r) s) := by
      filter_upwards [hτr.eventually (Ioi_mem_nhds hsr)] with n hn
      rw [hzero]
      have hcond : ¬ ((τ n r < s ∧
          Function.leftLim (g n) (τ n r) ≤ pathInf (g n) (τ n r) s) ∨ τ n r = s) := by
        rintro (⟨hlt, -⟩ | hEq)
        · exact (not_lt.mpr hn.le) hlt
        · exact hn.ne' hEq
      unfold residual Prec
      rw [ite_eq_right hcond]
    exact tendsto_const_nhds.congr' hev

variable {g : ℕ → D 1 ℝ} {f : D 1 ℝ}

/-- The infima between two continuity times of the limit converge. -/
theorem tendsto_pathInf (hg : Tendsto g atTop (𝓝 f)) {s t : I} (hst : s ≤ t) (hs : ContinuousAt f s)
    (ht : ContinuousAt f t) : Tendsto (fun n => pathInf (g n) s t) atTop (𝓝 (pathInf f s t)) := by
  have hstR : (s : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mp hst
  have hfa : ContinuousAt f (⟨(s : ℝ), s.2.1, hstR.trans t.2.2⟩ : I) := hs
  have hfb : (t : ℝ) = 1 ∨ ContinuousAt f (⟨(t : ℝ), s.2.1.trans hstR, t.2.2⟩ : I) := Or.inr ht
  have hcont : ContinuousAt (fun p : D 1 ℝ => windowInf p s.2.1 hst t.2.2) f :=
    continuousAt_windowInf s.2.1 hst t.2.2 hfa hfb
  have hwin : Tendsto (fun n => windowInf (g n) s.2.1 hst t.2.2) atTop
      (𝓝 (windowInf f s.2.1 hst t.2.2)) := hcont.tendsto.comp hg
  have hEq : ∀ p : D 1 ℝ, pathInf p s t = windowInf p s.2.1 hst t.2.2 :=
    fun p => pathInf_eq_windowInf p hst
  simpa only [hEq] using hwin

/-- Let `s`, `t` be continuity times of the limit `f`, and suppose that no jump of `f` has size exactly
`ε > 0`. For every continuous `F`, the sum over the jumps larger than `ε` of `F` applied to the residuals at
`s` and `t` and to the size of the jump converges. The paths `g n` may have negative jumps. -/
theorem tendsto_tsum_largeJumps (hg : Tendsto g atTop (𝓝 f)) {s t : I} (hs : ContinuousAt f s)
    (ht : ContinuousAt f t) {ε : ℝ} (hε : 0 < ε) (hjump : ∀ r : I, f r - Function.leftLim f r ≠ ε)
    {F : ℝ × ℝ × ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun n => ∑' r : I, if ε < g n r - Function.leftLim (g n) r then
        F (residual (g n) r s, residual (g n) r t, g n r - Function.leftLim (g n) r) else 0) atTop
      (𝓝 (∑' r : I, if ε < f r - Function.leftLim f r then
        F (residual f r s, residual f r t, f r - Function.leftLim f r) else 0)) := by
  classical
  obtain ⟨τ, hτ⟩ := exists_jumpAligned hg
  let termF : I → ℝ := fun r =>
    if ε < f r - Function.leftLim f r then
      F (residual f r s, residual f r t, f r - Function.leftLim f r) else 0
  let termG : ℕ → I → ℝ := fun n r =>
    if ε < g n r - Function.leftLim (g n) r then
      F (residual (g n) r s, residual (g n) r t, g n r - Function.leftLim (g n) r) else 0
  change Tendsto (fun n => ∑' r : I, termG n r) atTop (𝓝 (∑' r : I, termF r))
  have hSfinite : {r : I | ε < f r - Function.leftLim f r}.Finite :=
    finite_signed_jump_gt f hε
  let S : Finset I := hSfinite.toFinset
  have hS_mem : ∀ r : I, r ∈ S ↔ ε < f r - Function.leftLim f r := by
    intro r
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hS_nz : ∀ r ∈ S, pathJump f r ≠ 0 := by
    intro r hr
    have hgt : ε < f r - Function.leftLim f r := (hS_mem r).mp hr
    have hpos : 0 < pathJump f r := lt_trans hε hgt
    exact hpos.ne'
  have hmatch := finite_jump_matching hτ S hS_nz
  have hmatch_tendsto := hmatch.2.1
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
  have htermF : ∀ r : S, termF (r : I) =
      F (residual f (r : I) s, residual f (r : I) t, pathJump f (r : I)) := by
    intro r
    have hgt : ε < f (r : I) - Function.leftLim f (r : I) := (hS_mem (r : I)).mp r.2
    dsimp only [termF]
    rw [ite_eq_left hgt]
    rfl
  let T : Set I := {r | ε / 2 < f r - Function.leftLim f r}
  have hTfinite : T.Finite := finite_signed_jump_gt f (half_pos hε)
  have hgap : ∃ δ > 0, ∀ r ∈ T, δ ≤ |(f r - Function.leftLim f r) - ε| := by
    by_cases hTne : T.Nonempty
    · obtain ⟨a, haT, hmin⟩ := Set.exists_min_image T
        (fun r : I => |(f r - Function.leftLim f r) - ε|) hTfinite hTne
      have hne : (f a - Function.leftLim f a) - ε ≠ 0 := sub_ne_zero.mpr (hjump a)
      exact ⟨|(f a - Function.leftLim f a) - ε|, abs_pos.mpr hne, fun r hr => hmin r hr⟩
    · exact ⟨1, one_pos, fun r hr => absurd ⟨r, hr⟩ hTne⟩
  obtain ⟨δ, hδpos, hδ⟩ := hgap
  let M : ℕ → ℝ := fun n => ⨆ v : I, |g n (τ n v) - f v|
  have hM : Tendsto M atTop (𝓝 0) := hτ.2
  let η₀ : ℝ := min (ε / 2) δ / 2
  have hη₀pos : 0 < η₀ := half_pos (lt_min (half_pos hε) hδpos)
  have hev_small : ∀ᶠ n in atTop, M n < η₀ := hM.eventually (Iio_mem_nhds hη₀pos)
  have hsupp : ∀ᶠ n in atTop,
      Function.support (termG n) ⊆ Set.range (fun r : S => τ n r) := by
    filter_upwards [hev_small] with n hMn r hr
    have hgt : ε < g n r - Function.leftLim (g n) r := by
      by_contra hnot
      apply hr
      dsimp only [termG]
      rw [ite_eq_right hnot]
    let u : I := (τ n).symm r
    have hru : τ n u = r := (τ n).apply_symm_apply r
    have hMbound : |g n r - f u| ≤ M n := by
      rw [← hru]
      exact le_ciSup (aligned_bddAbove (g n) f (τ n)) u
    have hLbound : |Function.leftLim (g n) r - Function.leftLim f u| ≤ M n := by
      rw [← hru]
      exact leftLim_aligned_abs_le (g n) f (τ n) u
    have hdiff : |(g n r - Function.leftLim (g n) r) -
        (f u - Function.leftLim f u)| < 2 * η₀ := by
      calc
        |(g n r - Function.leftLim (g n) r) - (f u - Function.leftLim f u)|
            = |(g n r - f u) - (Function.leftLim (g n) r - Function.leftLim f u)| := by
                congr 1
                ring
        _ ≤ |g n r - f u| + |Function.leftLim (g n) r - Function.leftLim f u| :=
              abs_sub_le_abs_add_abs _ _
        _ ≤ M n + M n := add_le_add hMbound hLbound
        _ = 2 * M n := by ring
        _ < 2 * η₀ := by linarith
    have hfu : ε - 2 * η₀ < f u - Function.leftLim f u := by
      have := (abs_lt.mp hdiff).2
      linarith
    have h2η₀ : 2 * η₀ = min (ε / 2) δ := by dsimp [η₀]; ring
    have h2η₀_eps : 2 * η₀ ≤ ε / 2 := by rw [h2η₀]; exact min_le_left _ _
    have h2η₀_del : 2 * η₀ ≤ δ := by rw [h2η₀]; exact min_le_right _ _
    have huT : u ∈ T := by
      have hεhalf : ε / 2 ≤ ε - 2 * η₀ := by linarith
      exact lt_of_le_of_lt hεhalf hfu
    have hgapu : δ ≤ |(f u - Function.leftLim f u) - ε| := hδ u huT
    have huS : u ∈ S := by
      rw [hS_mem]
      by_contra hle
      have hxle : f u - Function.leftLim f u ≤ ε := le_of_not_gt hle
      have habs : |(f u - Function.leftLim f u) - ε| =
          ε - (f u - Function.leftLim f u) := by
        rw [abs_of_nonpos (by linarith)]
        ring
      have hleδ : f u - Function.leftLim f u ≤ ε - δ := by
        rw [habs] at hgapu
        linarith
      linarith
    exact ⟨⟨u, huS⟩, hru⟩
  have hsumG : ∀ᶠ n in atTop,
      (∑' r : I, termG n r) = ∑ r : S, termG n (τ n (r : I)) := by
    filter_upwards [hsupp] with n hn
    have hinj : Function.Injective (fun r : S => τ n (r : I)) :=
      fun a b h => Subtype.ext ((τ n).injective h)
    have heq := hinj.tsum_eq hn
    rw [tsum_fintype] at heq
    exact heq.symm
  have hpoint : ∀ r : S, Tendsto (fun n => termG n (τ n (r : I))) atTop
      (𝓝 (termF (r : I))) := by
    intro r
    let ri : I := (r : I)
    have hrS : ri ∈ S := r.2
    have hgt : ε < pathJump f ri := (hS_mem ri).mp hrS
    rcases hmatch_tendsto ri hrS with ⟨hτtend, -, hltend, hjtend⟩
    have hne_s : ri ≠ s := by
      intro hEq
      have hgt' : ε < f s - Function.leftLim f s := by
        have h := hgt
        rw [hEq] at h
        simpa only [pathJump] using h
      rw [hs.continuousWithinAt.leftLim_eq, sub_self] at hgt'
      exact (not_lt_of_ge hε.le) hgt'
    have hne_t : ri ≠ t := by
      intro hEq
      have hgt' : ε < f t - Function.leftLim f t := by
        have h := hgt
        rw [hEq] at h
        simpa only [pathJump] using h
      rw [ht.continuousWithinAt.leftLim_eq, sub_self] at hgt'
      exact (not_lt_of_ge hε.le) hgt'
    have hres_s := tendsto_residual_at hτ hs hτtend hltend hne_s
    have hres_t := tendsto_residual_at hτ ht hτtend hltend hne_t
    have hFtend : Tendsto (fun n =>
        F (residual (g n) (τ n ri) s, residual (g n) (τ n ri) t,
          pathJump (g n) (τ n ri))) atTop
        (𝓝 (F (residual f ri s, residual f ri t, pathJump f ri))) :=
      (hF.continuousAt (x := (residual f ri s, residual f ri t, pathJump f ri))).tendsto.comp
        (hres_s.prodMk_nhds (hres_t.prodMk_nhds hjtend))
    have hgtU : ε < f ri - Function.leftLim f ri := by
      simpa only [pathJump] using hgt
    have hjtendU : Tendsto (fun n => g n (τ n ri) - Function.leftLim (g n) (τ n ri))
        atTop (𝓝 (f ri - Function.leftLim f ri)) := by
      simpa only [pathJump] using hjtend
    have hev : (fun n => termG n (τ n ri)) =ᶠ[atTop]
        (fun n => F (residual (g n) (τ n ri) s, residual (g n) (τ n ri) t,
          pathJump (g n) (τ n ri))) := by
      filter_upwards [hjtendU.eventually (Ioi_mem_nhds hgtU)] with n hn
      dsimp only [termG]
      rw [ite_eq_left hn]
      rfl
    rw [htermF r]
    exact hFtend.congr' hev.symm
  have hsum_tend : Tendsto (fun n => ∑ r : S, termG n (τ n (r : I))) atTop
      (𝓝 (∑ r : S, termF (r : I))) := by
    apply tendsto_finsetSum Finset.univ
    intro r _
    exact hpoint r
  have hfinal : Tendsto (fun n => ∑' r : I, termG n r) atTop
      (𝓝 (∑' r : I, termF r)) := by
    rw [hsumF]
    refine hsum_tend.congr' ?_
    filter_upwards [hsumG] with n hn
    exact hn.symm
  exact hfinal

end LevyMaps
