module

public import LevyMaps.Proofs.Theorem12.BridgeLocal

/-!
# Regular bridges and regular excursions
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod
open Filter Topology Set
open scoped NNReal ENNReal unitInterval

/-- The bridge time corresponding to an excursion time: the point of the circle obtained by rotating the
path at `vervaatTime f`. The seam `1 = 0` is represented by `0`. -/
private noncomputable def bridgeTime (f : D 1 ℝ) (t : unitInterval) : unitInterval :=
  if h : (vervaatTime f : ℝ) + (t : ℝ) < 1 then
    ⟨(vervaatTime f : ℝ) + (t : ℝ),
      by linarith [(vervaatTime f).2.1, t.2.1], by linarith [h]⟩
  else if heq : (vervaatTime f : ℝ) + (t : ℝ) = 1 then 0
  else
    have hgt : 1 < (vervaatTime f : ℝ) + (t : ℝ) :=
      lt_of_le_of_ne (le_of_not_gt h) (Ne.symm heq)
    ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
      by linarith [hgt], by linarith [(vervaatTime f).2.2, t.2.2]⟩

private lemma bridgeTime_coe_of_lt {f : D 1 ℝ} {t : unitInterval}
    (h : (vervaatTime f : ℝ) + (t : ℝ) < 1) :
    (bridgeTime f t : ℝ) = (vervaatTime f : ℝ) + (t : ℝ) := by
  unfold bridgeTime
  rw [dite_eq_left h]

private lemma bridgeTime_coe_of_eq {f : D 1 ℝ} {t : unitInterval}
    (h : (vervaatTime f : ℝ) + (t : ℝ) = 1) :
    (bridgeTime f t : ℝ) = 0 := by
  unfold bridgeTime
  rw [dite_eq_right (by linarith), dite_eq_left h]
  simp

private lemma bridgeTime_coe_of_gt {f : D 1 ℝ} {t : unitInterval}
    (h : 1 < (vervaatTime f : ℝ) + (t : ℝ)) :
    (bridgeTime f t : ℝ) = (vervaatTime f : ℝ) + (t : ℝ) - 1 := by
  unfold bridgeTime
  rw [dite_eq_right (by linarith), dite_eq_right (by linarith)]

private lemma bridgeTime_coe_of_ge {f : D 1 ℝ} {t : unitInterval}
    (h : 1 ≤ (vervaatTime f : ℝ) + (t : ℝ)) :
    (bridgeTime f t : ℝ) = (vervaatTime f : ℝ) + (t : ℝ) - 1 := by
  by_cases heq : (vervaatTime f : ℝ) + (t : ℝ) = 1
  · rw [bridgeTime_coe_of_eq heq, heq]; norm_num
  · exact bridgeTime_coe_of_gt (lt_of_le_of_ne h (Ne.symm heq))

private lemma bridgeTime_eq_zero_of_eq {f : D 1 ℝ} {t : unitInterval}
    (h : (vervaatTime f : ℝ) + (t : ℝ) = 1) : bridgeTime f t = 0 :=
  Subtype.ext (bridgeTime_coe_of_eq h)

private lemma bridgeTime_coe_lt_one {f : D 1 ℝ} (hm1 : (vervaatTime f : ℝ) < 1)
    (t : unitInterval) : (bridgeTime f t : ℝ) < 1 := by
  by_cases h : (vervaatTime f : ℝ) + (t : ℝ) < 1
  · rw [bridgeTime_coe_of_lt h]; exact h
  · by_cases heq : (vervaatTime f : ℝ) + (t : ℝ) = 1
    · rw [bridgeTime_coe_of_eq heq]; norm_num
    · have hgt : 1 < (vervaatTime f : ℝ) + (t : ℝ) :=
        lt_of_le_of_ne (le_of_not_gt h) (Ne.symm heq)
      rw [bridgeTime_coe_of_gt hgt]; linarith [hm1, t.2.2]

private lemma bridgeTime_ne_vervaatTime {f : D 1 ℝ}
    (hm0 : 0 < (vervaatTime f : ℝ))
    {t : unitInterval} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    bridgeTime f t ≠ vervaatTime f := by
  intro h
  have hv : (bridgeTime f t : ℝ) = (vervaatTime f : ℝ) := congrArg Subtype.val h
  rcases lt_trichotomy ((vervaatTime f : ℝ) + (t : ℝ)) 1 with hlt | heq | hgt
  · rw [bridgeTime_coe_of_lt hlt] at hv; linarith
  · rw [bridgeTime_coe_of_eq heq] at hv; linarith
  · rw [bridgeTime_coe_of_gt hgt] at hv; linarith

private lemma bridgeTime_inj_on_Ioo {f : D 1 ℝ}
    (hm0 : 0 < (vervaatTime f : ℝ))
    {s t : unitInterval} (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (h : bridgeTime f s = bridgeTime f t) : s = t := by
  have hv : (bridgeTime f s : ℝ) = (bridgeTime f t : ℝ) := congrArg Subtype.val h
  rcases lt_trichotomy ((vervaatTime f : ℝ) + (s : ℝ)) 1 with hls | hes | hgs
  · rw [bridgeTime_coe_of_lt hls] at hv
    rcases lt_trichotomy ((vervaatTime f : ℝ) + (t : ℝ)) 1 with hlt | het | hgt
    · rw [bridgeTime_coe_of_lt hlt] at hv; exact Subtype.ext (by linarith)
    · rw [bridgeTime_coe_of_eq het] at hv; linarith
    · rw [bridgeTime_coe_of_gt hgt] at hv; linarith
  · rw [bridgeTime_coe_of_eq hes] at hv
    rcases lt_trichotomy ((vervaatTime f : ℝ) + (t : ℝ)) 1 with hlt | het | hgt
    · rw [bridgeTime_coe_of_lt hlt] at hv; linarith
    · rw [bridgeTime_coe_of_eq het] at hv; exact Subtype.ext (by linarith)
    · rw [bridgeTime_coe_of_gt hgt] at hv; linarith
  · rw [bridgeTime_coe_of_gt hgs] at hv
    rcases lt_trichotomy ((vervaatTime f : ℝ) + (t : ℝ)) 1 with hlt | het | hgt
    · rw [bridgeTime_coe_of_lt hlt] at hv; linarith
    · rw [bridgeTime_coe_of_eq het] at hv; linarith
    · rw [bridgeTime_coe_of_gt hgt] at hv; exact Subtype.ext (by linarith)

private lemma vervaatD_eq_bridgeTime_sub {f : D 1 ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0)
    (t : unitInterval) :
    vervaatD f t = f (bridgeTime f t) - ⨅ s, f s := by
  by_cases hlt : (vervaatTime f : ℝ) + (t : ℝ) < 1
  · have hmem : (vervaatTime f : ℝ) + (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(vervaatTime f).2.1, t.2.1], hlt.le⟩
    have hbt : bridgeTime f t = ⟨(vervaatTime f : ℝ) + (t : ℝ), hmem⟩ :=
      Subtype.ext (bridgeTime_coe_of_lt hlt)
    rw [BridgeLocal.vervaatD_apply, ite_eq_left hlt.le, hbt, Set.projIcc_of_mem zero_le_one hmem]
  · by_cases heq : (vervaatTime f : ℝ) + (t : ℝ) = 1
    · have hmem : (vervaatTime f : ℝ) + (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [(vervaatTime f).2.1, t.2.1], heq.le⟩
      have hbt : bridgeTime f t = 0 := bridgeTime_eq_zero_of_eq heq
      have hone : (⟨(vervaatTime f : ℝ) + (t : ℝ), hmem⟩ : unitInterval) = 1 := Subtype.ext heq
      rw [BridgeLocal.vervaatD_apply, ite_eq_left heq.le, hbt, Set.projIcc_of_mem zero_le_one hmem,
        hone, h1, h0]
    · have hgt : 1 < (vervaatTime f : ℝ) + (t : ℝ) :=
        lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have hmem : (vervaatTime f : ℝ) + (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩
      have hbt : bridgeTime f t = ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1, hmem⟩ :=
        Subtype.ext (bridgeTime_coe_of_gt hgt)
      rw [BridgeLocal.vervaatD_apply, ite_eq_right (not_le.mpr hgt), hbt,
        Set.projIcc_of_mem zero_le_one hmem, h0, h1]
      ring

private lemma leftLim_vervaatD_eq_bridgeTime {f : D 1 ℝ} (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hl1 : Function.leftLim f 1 = 0) {t : unitInterval} (ht : 0 < (t : ℝ)) :
    Function.leftLim (vervaatD f) t =
      Function.leftLim f (bridgeTime f t) - ⨅ s, f s := by
  have hleft0 : Function.leftLim f (0 : unitInterval) = f 0 := by
    have h := leftLim_eq_of_isBot (f := (f : unitInterval → ℝ)) (a := (0 : unitInterval))
      (fun b : unitInterval => b.2.1)
    simpa using h
  by_cases hlt : (vervaatTime f : ℝ) + (t : ℝ) < 1
  · rw [BridgeLocal.leftLim_vervaatD_lt f ht hlt]
    simpa using congrArg (fun x => Function.leftLim f x - ⨅ s, f s)
      (Subtype.ext (by simpa using (bridgeTime_coe_of_lt hlt).symm))
  · by_cases heq : (vervaatTime f : ℝ) + (t : ℝ) = 1
    · rw [BridgeLocal.leftLim_vervaatD_eq_one f ht heq, bridgeTime_eq_zero_of_eq heq,
        hleft0, h0, hl1]
    · have hgt : 1 < (vervaatTime f : ℝ) + (t : ℝ) :=
        lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      rw [BridgeLocal.leftLim_vervaatD_gt_one f ht hgt, h0, h1]
      simpa using congrArg (fun x => Function.leftLim f x - ⨅ s, f s)
        (Subtype.ext (by simpa using (bridgeTime_coe_of_gt hgt).symm))

private lemma bridgeTime_local_inverse {f : D 1 ℝ}
    (hm0 : 0 < (vervaatTime f : ℝ)) (hm1 : (vervaatTime f : ℝ) < 1)
    {t : unitInterval} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    ∃ δ > 0, ∀ x : unitInterval, dist x (bridgeTime f t) < δ →
      ∃ v : unitInterval, bridgeTime f v = x ∧
        dist v t = dist x (bridgeTime f t) := by
  by_cases hlt : (vervaatTime f : ℝ) + (t : ℝ) < 1
  · let b : ℝ := (vervaatTime f : ℝ) + (t : ℝ)
    let δ : ℝ := min (t : ℝ) (min (1 - (t : ℝ)) (min b (1 - b)))
    have hδpos : 0 < δ :=
      lt_min ht0 (lt_min (by linarith) (lt_min (by linarith [hm0, t.2.1]) (by linarith)))
    refine ⟨δ, hδpos, ?_⟩
    intro x hx
    have hbval : (bridgeTime f t : ℝ) = b := bridgeTime_coe_of_lt hlt
    have hxabs : |(x : ℝ) - b| < δ := by
      have hdist : |(x : ℝ) - b| = dist x (bridgeTime f t) := by
        rw [Subtype.dist_eq, Real.dist_eq, hbval]
      rw [hdist]; exact hx
    have hxlow : -δ < (x : ℝ) - b := (abs_lt.mp hxabs).1
    have hxhigh : (x : ℝ) - b < δ := (abs_lt.mp hxabs).2
    have hδt : δ ≤ (t : ℝ) := min_le_left _ _
    have hδ1t : δ ≤ 1 - (t : ℝ) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ1b : δ ≤ 1 - b :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    let v : unitInterval :=
      ⟨(t : ℝ) + (x : ℝ) - b,
        by linarith [hxlow, hδt],
        by linarith [hxhigh, hδ1t]⟩
    refine ⟨v, ?_, ?_⟩
    · apply Subtype.ext
      have hxlt1 : (x : ℝ) < 1 := by linarith [hxhigh, hδ1b]
      have hmv : (vervaatTime f : ℝ) + (v : ℝ) = (x : ℝ) := by
        simp only [v, b]; ring
      have hlt_v : (vervaatTime f : ℝ) + (v : ℝ) < 1 := by linarith
      rw [bridgeTime_coe_of_lt hlt_v]
      exact hmv
    · have hdist : dist v t = |(v : ℝ) - (t : ℝ)| := by
        rw [Subtype.dist_eq, Real.dist_eq]
      have hdistx : dist x (bridgeTime f t) = |(x : ℝ) - b| := by
        rw [Subtype.dist_eq, Real.dist_eq, hbval]
      rw [hdist, hdistx]
      have hvsub : (v : ℝ) - (t : ℝ) = (x : ℝ) - b := by simp only [v, b]; ring
      rw [hvsub]
  · by_cases heq : (vervaatTime f : ℝ) + (t : ℝ) = 1
    · let δ : ℝ := min (t : ℝ) (1 - (t : ℝ))
      have hδpos : 0 < δ := lt_min ht0 (by linarith)
      refine ⟨δ, hδpos, ?_⟩
      intro x hx
      have hxlt : (x : ℝ) < δ := by
        have hd : dist x (bridgeTime f t) = (x : ℝ) := by
          simp only [Subtype.dist_eq, Real.dist_eq, bridgeTime_coe_of_eq heq, sub_zero]
          exact abs_of_nonneg x.2.1
        rw [hd] at hx
        exact hx
      have hδ1t : δ ≤ 1 - (t : ℝ) := min_le_right _ _
      let v : unitInterval :=
        ⟨(t : ℝ) + (x : ℝ), by linarith [t.2.1, x.2.1], by linarith [hxlt, hδ1t]⟩
      refine ⟨v, ?_, ?_⟩
      · by_cases hx0 : (x : ℝ) = 0
        · have hxsub : x = 0 := Subtype.ext hx0
          have hvt : v = t := Subtype.ext (by simp only [v]; linarith)
          rw [hxsub, hvt]
          exact bridgeTime_eq_zero_of_eq heq
        · have hxpos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx0)
          have hgt_v : 1 < (vervaatTime f : ℝ) + (v : ℝ) := by
            have hv : (v : ℝ) = (t : ℝ) + (x : ℝ) := rfl
            linarith
          apply Subtype.ext
          rw [bridgeTime_coe_of_gt hgt_v]
          simp only [v]
          linarith [heq]
      · simp only [Subtype.dist_eq, Real.dist_eq, bridgeTime_coe_of_eq heq]
        have hvsub : (v : ℝ) - (t : ℝ) = (x : ℝ) := by simp only [v]; ring
        rw [hvsub, sub_zero]
    · have hgt : 1 < (vervaatTime f : ℝ) + (t : ℝ) :=
        lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      let b : ℝ := (vervaatTime f : ℝ) + (t : ℝ) - 1
      let δ : ℝ := min (t : ℝ) (min (1 - (t : ℝ)) (min b (1 - b)))
      have hδpos : 0 < δ :=
        lt_min ht0 (lt_min (by linarith)
          (lt_min (by linarith [hgt]) (by linarith [hm1, t.2.2])))
      refine ⟨δ, hδpos, ?_⟩
      intro x hx
      have hbval : (bridgeTime f t : ℝ) = b := bridgeTime_coe_of_gt hgt
      have hxabs : |(x : ℝ) - b| < δ := by
        have hdist : |(x : ℝ) - b| = dist x (bridgeTime f t) := by
          rw [Subtype.dist_eq, Real.dist_eq, hbval]
        rw [hdist]; exact hx
      have hxlow : -δ < (x : ℝ) - b := (abs_lt.mp hxabs).1
      have hxhigh : (x : ℝ) - b < δ := (abs_lt.mp hxabs).2
      have hδt : δ ≤ (t : ℝ) := min_le_left _ _
      have hδ1t : δ ≤ 1 - (t : ℝ) := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδb : δ ≤ b :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      let v : unitInterval :=
        ⟨(t : ℝ) + (x : ℝ) - b,
          by linarith [hxlow, hδt],
          by linarith [hxhigh, hδ1t]⟩
      refine ⟨v, ?_, ?_⟩
      · apply Subtype.ext
        have hxpos : 0 < (x : ℝ) := by linarith [hxlow, hδb]
        have hgt_v : 1 < (vervaatTime f : ℝ) + (v : ℝ) := by
          have hmv : (vervaatTime f : ℝ) + (v : ℝ) = 1 + (x : ℝ) := by
            simp only [v, b]; ring
          linarith
        rw [bridgeTime_coe_of_gt hgt_v]
        have hmv : (vervaatTime f : ℝ) + (v : ℝ) - 1 = (x : ℝ) := by
          simp only [v, b]; ring
        exact hmv
      · have hdist : dist v t = |(v : ℝ) - (t : ℝ)| := by
          rw [Subtype.dist_eq, Real.dist_eq]
        have hdistx : dist x (bridgeTime f t) = |(x : ℝ) - b| := by
          rw [Subtype.dist_eq, Real.dist_eq, hbval]
        rw [hdist, hdistx]
        have hvsub : (v : ℝ) - (t : ℝ) = (x : ℝ) - b := by simp only [v, b]; ring
        rw [hvsub]

private lemma infIntervalD_eq_of_isLocalMin {f : D 1 ℝ} {b : unitInterval}
    (hmin : IsLocalMin f b) :
    ∃ δ > 0, ∀ p q : ℚ, (p : ℝ) ≤ (b : ℝ) → (b : ℝ) < (q : ℝ) →
      (b : ℝ) - δ < (p : ℝ) → (q : ℝ) < (b : ℝ) + δ → 0 ≤ (p : ℝ) →
      ((p : ℝ) < (b : ℝ) ∨ (b : ℝ) = 0) →
      BridgeLocal.infIntervalD f p q = f b := by
  have hmin' : ∀ᶠ y : unitInterval in 𝓝 b, f b ≤ f y := hmin
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hmin'
  refine ⟨δ, hδpos, ?_⟩
  intro p q hpb hbq hbp hqb hp0 _
  apply le_antisymm
  · let u : {u : Set.Icc (0 : ℝ) 1 // (p : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ (q : ℝ)} :=
      ⟨b, hpb, hbq.le⟩
    have hle : BridgeLocal.infIntervalD f p q ≤ f b :=
      ciInf_le (BridgeLocal.bddBelow_range_subtype f) u
    simpa [BridgeLocal.infIntervalD, u] using hle
  · have regularBridgeWindowNonempty :
        Nonempty {u : Set.Icc (0 : ℝ) 1 // (p : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ (q : ℝ)} :=
      ⟨⟨b, hpb, hbq.le⟩⟩
    apply le_ciInf
    intro u
    have hdist : dist (u.1 : unitInterval) b < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor
      · have := u.2.1; linarith
      · have := u.2.2; linarith
    simpa using hδ hdist

private lemma exists_rat_window_left (b : unitInterval) {δ ub : ℝ} (hδ : 0 < δ)
    (hub : (b : ℝ) < ub) :
    ∃ p q : ℚ, 0 ≤ (p : ℝ) ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) < ub ∧
      (p : ℝ) ≤ (b : ℝ) ∧ (b : ℝ) < (q : ℝ) ∧ (b : ℝ) - δ < (p : ℝ) ∧
      (q : ℝ) < (b : ℝ) + δ ∧ ((p : ℝ) < (b : ℝ) ∨ (b : ℝ) = 0) := by
  have hq_lt : (b : ℝ) < min ub ((b : ℝ) + δ) := lt_min hub (by linarith)
  obtain ⟨q, hbq, hqmin⟩ := exists_rat_btwn hq_lt
  have hqub : (q : ℝ) < ub := lt_of_lt_of_le hqmin (min_le_left _ _)
  have hqbd : (q : ℝ) < (b : ℝ) + δ := lt_of_lt_of_le hqmin (min_le_right _ _)
  by_cases hb0 : (b : ℝ) = 0
  · refine ⟨0, q, by norm_num, ?_, hqub, by simp [hb0], hbq, ?_, hqbd, Or.inr hb0⟩
    · simpa [hb0] using hbq
    · simp [hb0]; linarith
  · have hbpos : 0 < (b : ℝ) := lt_of_le_of_ne b.2.1 (Ne.symm hb0)
    have hp_lt : max (0 : ℝ) ((b : ℝ) - δ) < (b : ℝ) := max_lt hbpos (by linarith)
    obtain ⟨p, hpmax, hpb⟩ := exists_rat_btwn hp_lt
    have hp0 : 0 ≤ (p : ℝ) :=
      le_of_lt (lt_of_le_of_lt (le_max_left _ _) hpmax)
    have hpbδ : (b : ℝ) - δ < (p : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hpmax
    exact ⟨p, q, hp0, lt_trans hpb hbq, hqub, hpb.le, hbq, hpbδ, hqbd, Or.inl hpb⟩

private lemma exists_rat_window_right (b : unitInterval) {δ lb ub : ℝ} (hδ : 0 < δ)
    (hlb : lb < (b : ℝ)) (hub : (b : ℝ) < ub) :
    ∃ p q : ℚ, lb < (p : ℝ) ∧ 0 ≤ (p : ℝ) ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) < ub ∧
      (p : ℝ) ≤ (b : ℝ) ∧ (b : ℝ) < (q : ℝ) ∧ (b : ℝ) - δ < (p : ℝ) ∧
      (q : ℝ) < (b : ℝ) + δ ∧ ((p : ℝ) < (b : ℝ) ∨ (b : ℝ) = 0) := by
  have hq_lt : (b : ℝ) < min ub ((b : ℝ) + δ) := lt_min hub (by linarith)
  obtain ⟨q, hbq, hqmin⟩ := exists_rat_btwn hq_lt
  have hqub : (q : ℝ) < ub := lt_of_lt_of_le hqmin (min_le_left _ _)
  have hqbd : (q : ℝ) < (b : ℝ) + δ := lt_of_lt_of_le hqmin (min_le_right _ _)
  by_cases hb0 : (b : ℝ) = 0
  · have hl0 : lb < (0 : ℝ) := by linarith [hlb, hb0]
    refine ⟨0, q, by simpa using hl0, by norm_num, ?_, hqub,
      by simp [hb0], hbq, ?_, hqbd, Or.inr hb0⟩
    · simpa [hb0] using hbq
    · simp [hb0]; linarith
  · have hbpos : 0 < (b : ℝ) := lt_of_le_of_ne b.2.1 (Ne.symm hb0)
    have hp_lt : max lb (max (0 : ℝ) ((b : ℝ) - δ)) < (b : ℝ) :=
      max_lt hlb (max_lt hbpos (by linarith))
    obtain ⟨p, hpmax, hpb⟩ := exists_rat_btwn hp_lt
    have hl_p : lb < (p : ℝ) := lt_of_le_of_lt (le_max_left _ _) hpmax
    have hp0 : 0 ≤ (p : ℝ) := by
      have h0 : (0 : ℝ) ≤ max lb (max (0 : ℝ) ((b : ℝ) - δ)) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      exact le_of_lt (lt_of_le_of_lt h0 hpmax)
    have hpbδ : (b : ℝ) - δ < (p : ℝ) := by
      have h0 : (b : ℝ) - δ ≤ max lb (max (0 : ℝ) ((b : ℝ) - δ)) :=
        le_trans (le_max_right (0 : ℝ) ((b : ℝ) - δ))
          (le_max_right lb (max (0 : ℝ) ((b : ℝ) - δ)))
      exact lt_of_le_of_lt h0 hpmax
    exact ⟨p, q, hl_p, hp0, lt_trans hpb hbq, hqub, hpb.le, hbq, hpbδ, hqbd, Or.inl hpb⟩

/-- An excursion without negative jumps, positive inside `(0,1)`, that takes values below `f(t-)` just before each
jump time `t` and values below `f(t)` just after, whose local minima have distinct levels, which are different
from the levels `f(t-)` at the earlier jump times. -/
structure RegularExcursion (f : D 1 ℝ) : Prop where
  zero : f 0 = 0
  one : f 1 = 0
  leftLim_le : ∀ t, Function.leftLim f t ≤ f t
  pos : ∀ t, 0 < t → t < 1 → 0 < Function.leftLim f t
  exists_lt_before : ∀ t, Function.leftLim f t < f t → ∀ s < t, ∃ q, s < q ∧ q < t ∧ f q < Function.leftLim f t
  exists_lt_after : ∀ t, Function.leftLim f t < f t → ∀ s, t < s → ∃ q, t < q ∧ q < s ∧ f q < f t
  localMin_ne : ∀ s t, 0 < s → s < t → t < 1 → IsLocalMin f s → IsLocalMin f t → f s ≠ f t
  leftLim_ne_localMin : ∀ s t, Function.leftLim f s < f s → s < t → t < 1 → IsLocalMin f t →
    f t ≠ Function.leftLim f s

/-- A bridge whose excursion is regular: it takes values below `f(t-)` just before each jump time `t` and values
below `f(t)` just after, its infima over two separated intervals are different, and different from the levels
`f(t-)` at the jump times in the other interval. -/
structure RegularBridge (f : D 1 ℝ) : Prop where
  zero : f 0 = 0
  one : f 1 = 0
  leftLim_one : Function.leftLim f 1 = 0
  excursion : BGW.Looptrees.IsLoopExcursion (vervaatD f)
  minimum : ∀ t : I, min (Function.leftLim f t) (f t) = ⨅ s, f s → t = vervaatTime f
  minimum_pos : 0 < (vervaatTime f : ℝ)
  minimum_lt : (vervaatTime f : ℝ) < 1
  continuousAt : ContinuousAt f (vervaatTime f)
  exists_lt_before : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → Function.leftLim f t < f t → ∀ s < t,
    ∃ q, s < q ∧ q < t ∧ f q < Function.leftLim f t
  exists_lt_after : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 → Function.leftLim f t < f t → ∀ s, t < s →
    ∃ q, t < q ∧ q < s ∧ f q < f t
  inf_ne : ∀ p q p' q' : ℚ, 0 ≤ p → p < q → q < p' → p' < q' → q' < 1 →
    BridgeLocal.infIntervalD f p q ≠ BridgeLocal.infIntervalD f p' q'
  leftLim_ne_inf_right : ∀ p q p' q' : ℚ, 0 ≤ p → p < q → q < p' → p' < q' → q' < 1 →
    ∀ s : I, (p : ℝ) < s → (s : ℝ) < q → Function.leftLim f s < f s →
      Function.leftLim f s ≠ BridgeLocal.infIntervalD f p' q'
  leftLim_ne_inf_left : ∀ p q p' q' : ℚ, 0 ≤ p → p < q → q < p' → p' < q' → q' < 1 →
    ∀ s : I, (p' : ℝ) < s → (s : ℝ) < q' → Function.leftLim f s < f s →
      Function.leftLim f s ≠ BridgeLocal.infIntervalD f p q

private lemma isLocalMin_bridgeTime {f : D 1 ℝ} (hf : RegularBridge f)
    {t : unitInterval} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1)
    (hmin : IsLocalMin (vervaatD f) t) :
    IsLocalMin f (bridgeTime f t) := by
  have hmin' : ∀ᶠ y : unitInterval in 𝓝 t, vervaatD f t ≤ vervaatD f y := hmin
  obtain ⟨η, hηpos, hη⟩ := Metric.eventually_nhds_iff.mp hmin'
  obtain ⟨δ, hδpos, hinv⟩ :=
    bridgeTime_local_inverse hf.minimum_pos hf.minimum_lt ht0 ht1
  refine Metric.eventually_nhds_iff.mpr ⟨min δ η, lt_min hδpos hηpos, ?_⟩
  intro x hx
  have hxδ : dist x (bridgeTime f t) < δ := lt_of_lt_of_le hx (min_le_left _ _)
  have hxη : dist x (bridgeTime f t) < η := lt_of_lt_of_le hx (min_le_right _ _)
  obtain ⟨v, hbv, hdist⟩ := hinv x hxδ
  have hvη : dist v t < η := by rw [hdist]; exact hxη
  have hle := hη hvη
  rw [vervaatD_eq_bridgeTime_sub hf.zero hf.one t,
      vervaatD_eq_bridgeTime_sub hf.zero hf.one v, hbv] at hle
  linarith

private lemma leftLim_lt_eval_bridgeTime {f : D 1 ℝ} (hf : RegularBridge f)
    {t : unitInterval} (ht : Function.leftLim (vervaatD f) t < vervaatD f t) :
    0 < (t : ℝ) ∧ (t : ℝ) < 1 ∧ 0 < (bridgeTime f t : ℝ) ∧
      (bridgeTime f t : ℝ) < 1 ∧
      Function.leftLim f (bridgeTime f t) < f (bridgeTime f t) := by
  have hleft0 : Function.leftLim (vervaatD f) (0 : unitInterval) = vervaatD f 0 := by
    have h := leftLim_eq_of_isBot (f := (vervaatD f : unitInterval → ℝ))
      (a := (0 : unitInterval)) (fun b : unitInterval => b.2.1)
    simpa using h
  have ht0 : 0 < (t : ℝ) := by
    by_contra hle
    have hteq0 : (t : ℝ) = 0 := le_antisymm (not_lt.mp hle) t.2.1
    have htsub : t = 0 := Subtype.ext hteq0
    rw [htsub, hleft0] at ht
    exact lt_irrefl _ ht
  have ht1 : (t : ℝ) < 1 := by
    by_contra hle
    have hteq1 : (t : ℝ) = 1 := le_antisymm t.2.2 (not_lt.mp hle)
    have htsub : t = 1 := Subtype.ext hteq1
    have hleft1 : Function.leftLim (vervaatD f) 1 = 0 :=
      (BGW.Looptrees.excursionJump_nonneg (vervaatD f) hf.excursion).2.2.2
    have he1 : vervaatD f 1 = 0 := hf.excursion.2.1
    rw [htsub, hleft1, he1] at ht
    exact lt_irrefl _ ht
  have hb_lt1 : (bridgeTime f t : ℝ) < 1 := bridgeTime_coe_lt_one hf.minimum_lt t
  have hleft := leftLim_vervaatD_eq_bridgeTime hf.zero hf.one hf.leftLim_one ht0
  have hval := vervaatD_eq_bridgeTime_sub hf.zero hf.one t
  have hleftf : Function.leftLim f (bridgeTime f t) < f (bridgeTime f t) := by
    rw [hleft, hval] at ht
    linarith
  have hbpos : 0 < (bridgeTime f t : ℝ) := by
    by_contra hle
    have hb0 : (bridgeTime f t : ℝ) = 0 :=
      le_antisymm (not_lt.mp hle) (bridgeTime f t).2.1
    have hbt0 : bridgeTime f t = 0 := Subtype.ext hb0
    have hleft0f : Function.leftLim f (0 : unitInterval) = f 0 := by
      have h := leftLim_eq_of_isBot (f := (f : unitInterval → ℝ))
        (a := (0 : unitInterval)) (fun b : unitInterval => b.2.1)
      simpa using h
    rw [hbt0, hleft0f, hf.zero] at hleftf
    exact lt_irrefl _ hleftf
  exact ⟨ht0, ht1, hbpos, hb_lt1, hleftf⟩

private lemma inf_ne_of_rat_windows {f : D 1 ℝ} (hf : RegularBridge f) {p q p' q' : ℚ}
    (hp0 : (0 : ℝ) ≤ (p : ℝ)) (hpq : (p : ℝ) < (q : ℝ)) (hqp' : (q : ℝ) < (p' : ℝ))
    (hp'q' : (p' : ℝ) < (q' : ℝ)) (hq'1 : (q' : ℝ) < 1) :
    BridgeLocal.infIntervalD f p q ≠ BridgeLocal.infIntervalD f p' q' := by
  exact hf.inf_ne p q p' q' (by exact_mod_cast hp0) (by exact_mod_cast hpq)
    (by exact_mod_cast hqp') (by exact_mod_cast hp'q') (by exact_mod_cast hq'1)

private lemma leftLim_ne_inf_right_of_rat_windows {f : D 1 ℝ} (hf : RegularBridge f)
    {p q p' q' : ℚ} (hp0 : (0 : ℝ) ≤ (p : ℝ)) (hpq : (p : ℝ) < (q : ℝ))
    (hqp' : (q : ℝ) < (p' : ℝ)) (hp'q' : (p' : ℝ) < (q' : ℝ)) (hq'1 : (q' : ℝ) < 1)
    (s : unitInterval) (hps : (p : ℝ) < (s : ℝ)) (hsq : (s : ℝ) < (q : ℝ))
    (hjs : Function.leftLim f s < f s) :
    Function.leftLim f s ≠ BridgeLocal.infIntervalD f p' q' := by
  exact hf.leftLim_ne_inf_right p q p' q' (by exact_mod_cast hp0) (by exact_mod_cast hpq)
    (by exact_mod_cast hqp') (by exact_mod_cast hp'q') (by exact_mod_cast hq'1)
    s hps hsq hjs

private lemma leftLim_ne_inf_left_of_rat_windows {f : D 1 ℝ} (hf : RegularBridge f)
    {p q p' q' : ℚ} (hp0 : (0 : ℝ) ≤ (p : ℝ)) (hpq : (p : ℝ) < (q : ℝ))
    (hqp' : (q : ℝ) < (p' : ℝ)) (hp'q' : (p' : ℝ) < (q' : ℝ)) (hq'1 : (q' : ℝ) < 1)
    (s : unitInterval) (hp's : (p' : ℝ) < (s : ℝ)) (hsq' : (s : ℝ) < (q' : ℝ))
    (hjs : Function.leftLim f s < f s) :
    Function.leftLim f s ≠ BridgeLocal.infIntervalD f p q := by
  exact hf.leftLim_ne_inf_left p q p' q' (by exact_mod_cast hp0) (by exact_mod_cast hpq)
    (by exact_mod_cast hqp') (by exact_mod_cast hp'q') (by exact_mod_cast hq'1)
    s hp's hsq' hjs

/-- The excursion of a regular bridge is regular. -/
theorem RegularBridge.regularExcursion {f : D 1 ℝ} (hf : RegularBridge f) : RegularExcursion (vervaatD f) := by
  have he := hf.excursion
  have hval : ∀ t : unitInterval, vervaatD f t = f (bridgeTime f t) - ⨅ s, f s :=
    fun t => vervaatD_eq_bridgeTime_sub hf.zero hf.one t
  have hleftlim : ∀ ⦃t : unitInterval⦄, 0 < (t : ℝ) →
      Function.leftLim (vervaatD f) t = Function.leftLim f (bridgeTime f t) - ⨅ s, f s :=
    fun t ht => leftLim_vervaatD_eq_bridgeTime hf.zero hf.one hf.leftLim_one ht
  refine ⟨he.1, he.2.1, he.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht0 ht1
    have ht0r : 0 < (t : ℝ) := by simpa using (Subtype.coe_lt_coe.mp ht0)
    have ht1r : (t : ℝ) < 1 := by simpa using (Subtype.coe_lt_coe.mp ht1)
    have hneBot : (𝓝[<] t).NeBot :=
      nhdsLT_neBot_of_exists_lt (α := unitInterval) ⟨⟨0, le_rfl, zero_le_one⟩, ht0r⟩
    have hnn : 0 ≤ Function.leftLim (vervaatD f) t :=
      ge_of_tendsto (hx := hneBot) ((isCadlag (vervaatD f)).tendsto_nhdsLT_leftLim t)
        (Eventually.of_forall fun s => he.2.2.1 s)
    have hne : Function.leftLim (vervaatD f) t ≠ 0 := by
      intro hzero
      have hleft := hleftlim ht0r
      rw [hleft] at hzero
      have hleftb : Function.leftLim f (bridgeTime f t) = ⨅ s, f s := by linarith
      have hb_ge : ⨅ s, f s ≤ f (bridgeTime f t) :=
        ciInf_le (isBounded_range f).bddBelow (bridgeTime f t)
      have hmin_eq : min (Function.leftLim f (bridgeTime f t)) (f (bridgeTime f t)) =
          ⨅ s, f s := by
        apply le_antisymm
        · rw [hleftb]; exact min_le_left _ _
        · exact le_min (le_of_eq hleftb.symm) hb_ge
      exact bridgeTime_ne_vervaatTime hf.minimum_pos ht0r ht1r
        (hf.minimum (bridgeTime f t) hmin_eq)
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  · intro t hleftjump s hst
    obtain ⟨ht0r, ht1r, hb0, hb1, hleftf⟩ := leftLim_lt_eval_bridgeTime hf hleftjump
    have hst_r : (s : ℝ) < (t : ℝ) := Subtype.coe_lt_coe.mp hst
    have hleft_t := hleftlim ht0r
    by_cases hlt : (vervaatTime f : ℝ) + (t : ℝ) < 1
    · let c : unitInterval :=
        ⟨(vervaatTime f : ℝ) + (s : ℝ),
          by linarith [hf.minimum_pos, s.2.1],
          by linarith [hlt, hst_r]⟩
      have hc_lt : c < bridgeTime f t := by
        change (c : ℝ) < (bridgeTime f t : ℝ)
        rw [bridgeTime_coe_of_lt hlt]
        dsimp [c]
        linarith
      obtain ⟨p, hcp, hpb, hfp⟩ :=
        hf.exists_lt_before (bridgeTime f t) hb0 hb1 hleftf c hc_lt
      have hcp_r : (c : ℝ) < (p : ℝ) := Subtype.coe_lt_coe.mp hcp
      have hpb_r : (p : ℝ) < (bridgeTime f t : ℝ) := Subtype.coe_lt_coe.mp hpb
      rw [bridgeTime_coe_of_lt hlt] at hpb_r
      let q : unitInterval :=
        ⟨(p : ℝ) - (vervaatTime f : ℝ),
          by dsimp [c] at hcp_r; linarith [s.2.1],
          by linarith [hpb_r, ht1r]⟩
      have hbq : bridgeTime f q = p := by
        apply Subtype.ext
        have hlt_q : (vervaatTime f : ℝ) + (q : ℝ) < 1 := by
          dsimp [q]
          linarith [hpb_r, hlt]
        rw [bridgeTime_coe_of_lt hlt_q]
        dsimp [q]
        ring
      refine ⟨q, ?_, ?_, ?_⟩
      · change (s : ℝ) < (q : ℝ)
        dsimp [q]
        dsimp [c] at hcp_r
        linarith
      · change (q : ℝ) < (t : ℝ)
        dsimp [q]
        linarith
      · rw [hval q, hleft_t, hbq]
        linarith [hfp]
    · have hmt_gt : 1 < (vervaatTime f : ℝ) + (t : ℝ) := by
        have hmt_ne : (vervaatTime f : ℝ) + (t : ℝ) ≠ 1 := by
          intro heq
          have hb0' : (bridgeTime f t : ℝ) = 0 := bridgeTime_coe_of_eq heq
          linarith
        exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hmt_ne)
      let edge : unitInterval :=
        ⟨1 - (vervaatTime f : ℝ),
          by linarith [hf.minimum_lt], by linarith [hf.minimum_pos]⟩
      let s' : unitInterval := max s edge
      have hs'_lt : s' < t :=
        max_lt hst (by change (edge : ℝ) < (t : ℝ); dsimp [edge]; linarith)
      have hs_le : (s : ℝ) ≤ (s' : ℝ) := Subtype.coe_le_coe.mp (le_max_left s edge)
      have hs'_ge : 1 ≤ (vervaatTime f : ℝ) + (s' : ℝ) := by
        have hle : (edge : ℝ) ≤ (s' : ℝ) := Subtype.coe_le_coe.mp (le_max_right s edge)
        dsimp [edge] at hle
        linarith
      have hc_lt : bridgeTime f s' < bridgeTime f t := by
        change (bridgeTime f s' : ℝ) < (bridgeTime f t : ℝ)
        rw [bridgeTime_coe_of_ge hs'_ge, bridgeTime_coe_of_gt hmt_gt]
        have hs'_lt_r : (s' : ℝ) < (t : ℝ) := Subtype.coe_lt_coe.mp hs'_lt
        linarith
      obtain ⟨p, hcp, hpb, hfp⟩ :=
        hf.exists_lt_before (bridgeTime f t) hb0 hb1 hleftf (bridgeTime f s') hc_lt
      have hcp_r : (bridgeTime f s' : ℝ) < (p : ℝ) := Subtype.coe_lt_coe.mp hcp
      have hpb_r : (p : ℝ) < (bridgeTime f t : ℝ) := Subtype.coe_lt_coe.mp hpb
      rw [bridgeTime_coe_of_gt hmt_gt] at hpb_r
      rw [bridgeTime_coe_of_ge hs'_ge] at hcp_r
      let q : unitInterval :=
        ⟨(p : ℝ) - (vervaatTime f : ℝ) + 1,
          by linarith [hs_le, hcp_r, s.2.1],
          by linarith [hpb_r, ht1r]⟩
      have hbq : bridgeTime f q = p := by
        apply Subtype.ext
        have hgt_q : 1 < (vervaatTime f : ℝ) + (q : ℝ) := by
          dsimp [q]
          linarith [hcp_r, hs'_ge]
        rw [bridgeTime_coe_of_gt hgt_q]
        dsimp [q]
        ring
      refine ⟨q, ?_, ?_, ?_⟩
      · change (s : ℝ) < (q : ℝ)
        dsimp [q]
        linarith [hs_le, hcp_r]
      · change (q : ℝ) < (t : ℝ)
        dsimp [q]
        linarith [hpb_r]
      · rw [hval q, hleft_t, hbq]
        linarith [hfp]
  · intro t hleftjump s hst
    obtain ⟨ht0r, ht1r, hb0, hb1, hleftf⟩ := leftLim_lt_eval_bridgeTime hf hleftjump
    have hst_r : (t : ℝ) < (s : ℝ) := Subtype.coe_lt_coe.mp hst
    have hval_t := hval t
    by_cases hlt : (vervaatTime f : ℝ) + (t : ℝ) < 1
    · let edge : ℝ := 1 - (vervaatTime f : ℝ)
      have ht_edge : (t : ℝ) < edge := by dsimp [edge]; linarith
      have hs'_gt : (t : ℝ) < min (s : ℝ) (((t : ℝ) + edge) / 2) :=
        lt_min hst_r (by linarith)
      let s' : unitInterval :=
        ⟨min (s : ℝ) (((t : ℝ) + edge) / 2),
          by linarith [hs'_gt, ht0r],
          le_trans (min_le_left _ _) s.2.2⟩
      have hs'_s : (s' : ℝ) ≤ (s : ℝ) := min_le_left _ _
      have hs'_edge : (s' : ℝ) < edge := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hlt_s' : (vervaatTime f : ℝ) + (s' : ℝ) < 1 := by
        dsimp [edge] at hs'_edge
        linarith
      have hc_gt : bridgeTime f t < bridgeTime f s' := by
        change (bridgeTime f t : ℝ) < (bridgeTime f s' : ℝ)
        rw [bridgeTime_coe_of_lt hlt, bridgeTime_coe_of_lt hlt_s']
        have hts' : (t : ℝ) < (s' : ℝ) := hs'_gt
        linarith
      obtain ⟨p, htp, hpc, hfp⟩ :=
        hf.exists_lt_after (bridgeTime f t) hb0 hb1 hleftf (bridgeTime f s') hc_gt
      have htp_r : (bridgeTime f t : ℝ) < (p : ℝ) := Subtype.coe_lt_coe.mp htp
      have hpc_r : (p : ℝ) < (bridgeTime f s' : ℝ) := Subtype.coe_lt_coe.mp hpc
      rw [bridgeTime_coe_of_lt hlt] at htp_r
      rw [bridgeTime_coe_of_lt hlt_s'] at hpc_r
      let q : unitInterval :=
        ⟨(p : ℝ) - (vervaatTime f : ℝ),
          by linarith [htp_r, ht0r],
          by linarith [hpc_r, hlt_s', hf.minimum_pos]⟩
      have hbq : bridgeTime f q = p := by
        apply Subtype.ext
        have hlt_q : (vervaatTime f : ℝ) + (q : ℝ) < 1 := by
          dsimp [q]
          linarith [hpc_r]
        rw [bridgeTime_coe_of_lt hlt_q]
        dsimp [q]
        ring
      refine ⟨q, ?_, ?_, ?_⟩
      · change (t : ℝ) < (q : ℝ)
        dsimp [q]
        linarith [htp_r]
      · change (q : ℝ) < (s : ℝ)
        dsimp [q]
        linarith [hs'_s, hpc_r]
      · rw [hval q, hval_t, hbq]
        linarith [hfp]
    · have hmt_gt : 1 < (vervaatTime f : ℝ) + (t : ℝ) := by
        have hmt_ne : (vervaatTime f : ℝ) + (t : ℝ) ≠ 1 := by
          intro heq
          have hb0' : (bridgeTime f t : ℝ) = 0 := bridgeTime_coe_of_eq heq
          linarith
        exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hmt_ne)
      have hms_ge : 1 ≤ (vervaatTime f : ℝ) + (s : ℝ) := by linarith [hmt_gt, hst_r]
      have hc_gt : bridgeTime f t < bridgeTime f s := by
        change (bridgeTime f t : ℝ) < (bridgeTime f s : ℝ)
        rw [bridgeTime_coe_of_gt hmt_gt, bridgeTime_coe_of_ge hms_ge]
        linarith [hst_r]
      obtain ⟨p, htp, hpc, hfp⟩ :=
        hf.exists_lt_after (bridgeTime f t) hb0 hb1 hleftf (bridgeTime f s) hc_gt
      have htp_r : (bridgeTime f t : ℝ) < (p : ℝ) := Subtype.coe_lt_coe.mp htp
      have hpc_r : (p : ℝ) < (bridgeTime f s : ℝ) := Subtype.coe_lt_coe.mp hpc
      rw [bridgeTime_coe_of_gt hmt_gt] at htp_r
      rw [bridgeTime_coe_of_ge hms_ge] at hpc_r
      let q : unitInterval :=
        ⟨(p : ℝ) - (vervaatTime f : ℝ) + 1,
          by linarith [htp_r, ht0r],
          by linarith [hpc_r, s.2.2]⟩
      have hbq : bridgeTime f q = p := by
        apply Subtype.ext
        have hge_q : 1 ≤ (vervaatTime f : ℝ) + (q : ℝ) := by
          dsimp [q]
          linarith [htp_r, hmt_gt]
        rw [bridgeTime_coe_of_ge hge_q]
        dsimp [q]
        ring
      refine ⟨q, ?_, ?_, ?_⟩
      · change (t : ℝ) < (q : ℝ)
        dsimp [q]
        linarith [htp_r]
      · change (q : ℝ) < (s : ℝ)
        dsimp [q]
        linarith [hpc_r]
      · rw [hval q, hval_t, hbq]
        linarith [hfp]
  · intro s t hs0 hst ht1 hsm ht
    have hs0r : 0 < (s : ℝ) := by simpa using (Subtype.coe_lt_coe.mp hs0)
    have hst_r : (s : ℝ) < (t : ℝ) := Subtype.coe_lt_coe.mp hst
    have ht1r : (t : ℝ) < 1 := by simpa using (Subtype.coe_lt_coe.mp ht1)
    have ht0r : 0 < (t : ℝ) := by linarith
    have hs1r : (s : ℝ) < 1 := by linarith
    intro heq
    have hsm' : IsLocalMin f (bridgeTime f s) := isLocalMin_bridgeTime hf hs0r hs1r hsm
    have htm' : IsLocalMin f (bridgeTime f t) := isLocalMin_bridgeTime hf ht0r ht1r ht
    have hbs_lt1 : (bridgeTime f s : ℝ) < 1 := bridgeTime_coe_lt_one hf.minimum_lt s
    have hbt_lt1 : (bridgeTime f t : ℝ) < 1 := bridgeTime_coe_lt_one hf.minimum_lt t
    have hne_b : bridgeTime f s ≠ bridgeTime f t := by
      intro hb
      have hst_eq := bridgeTime_inj_on_Ioo hf.minimum_pos hs0r hs1r ht0r ht1r hb
      exact (ne_of_lt hst) hst_eq
    have hne_b_real : (bridgeTime f s : ℝ) ≠ (bridgeTime f t : ℝ) := by
      intro hb
      exact hne_b (Subtype.ext hb)
    have hfeq : f (bridgeTime f s) = f (bridgeTime f t) := by
      have h1 := hval s
      have h2 := hval t
      rw [h1, h2] at heq
      linarith
    obtain ⟨δs, hδspos, hswin⟩ := infIntervalD_eq_of_isLocalMin hsm'
    obtain ⟨δt, hδtpos, htwin⟩ := infIntervalD_eq_of_isLocalMin htm'
    by_cases hltb : (bridgeTime f s : ℝ) < (bridgeTime f t : ℝ)
    · obtain ⟨r, hbsr, hrbt⟩ := exists_rat_btwn hltb
      obtain ⟨p, q, hp0, hpq, hqr, hpbs, hbsq, hbsp, hqbs, hdisjs⟩ :=
        exists_rat_window_left (bridgeTime f s) hδspos hbsr
      obtain ⟨p', q', hrp', hp'0, hp'q', hq'1, hp'bt, hbtq', hbtp', hq'bt, hdisjt⟩ :=
        exists_rat_window_right (bridgeTime f t) hδtpos hrbt hbt_lt1
      have hq_p' : (q : ℝ) < (p' : ℝ) := by linarith [hqr, hrp']
      have hswineq := hswin p q hpbs hbsq hbsp hqbs hp0 hdisjs
      have htwineq := htwin p' q' hp'bt hbtq' hbtp' hq'bt hp'0 hdisjt
      have hne := inf_ne_of_rat_windows hf hp0 hpq hq_p' hp'q' hq'1
      rw [hswineq, htwineq] at hne
      exact hne hfeq
    · have hgtb : (bridgeTime f t : ℝ) < (bridgeTime f s : ℝ) :=
        lt_of_le_of_ne (le_of_not_gt hltb) (Ne.symm hne_b_real)
      obtain ⟨r, hbtr, hrbs⟩ := exists_rat_btwn hgtb
      obtain ⟨p, q, hp0, hpq, hqr, hpbt, hbtq, hbtp, hqbt, hdisjt⟩ :=
        exists_rat_window_left (bridgeTime f t) hδtpos hbtr
      obtain ⟨p', q', hrp', hp'0, hp'q', hq'1, hp'bs, hbsq', hbsp', hqs, hdisjs⟩ :=
        exists_rat_window_right (bridgeTime f s) hδspos hrbs hbs_lt1
      have hq_p' : (q : ℝ) < (p' : ℝ) := by linarith [hqr, hrp']
      have htwineq := htwin p q hpbt hbtq hbtp hqbt hp0 hdisjt
      have hswineq := hswin p' q' hp'bs hbsq' hbsp' hqs hp'0 hdisjs
      have hne := inf_ne_of_rat_windows hf hp0 hpq hq_p' hp'q' hq'1
      rw [htwineq, hswineq] at hne
      exact hne hfeq.symm
  · intro s t hjump hst ht1 htmin heq
    obtain ⟨hs0r, hs1r, hbs0, hbs1, hleftf_bs⟩ := leftLim_lt_eval_bridgeTime hf hjump
    have hst_r : (s : ℝ) < (t : ℝ) := Subtype.coe_lt_coe.mp hst
    have ht1r : (t : ℝ) < 1 := by simpa using (Subtype.coe_lt_coe.mp ht1)
    have ht0r : 0 < (t : ℝ) := by linarith
    have htm' : IsLocalMin f (bridgeTime f t) := isLocalMin_bridgeTime hf ht0r ht1r htmin
    have hbt_lt1 : (bridgeTime f t : ℝ) < 1 := bridgeTime_coe_lt_one hf.minimum_lt t
    have hne_b : bridgeTime f s ≠ bridgeTime f t := by
      intro hb
      have hst_eq := bridgeTime_inj_on_Ioo hf.minimum_pos hs0r hs1r ht0r ht1r hb
      exact (ne_of_lt hst) hst_eq
    have hne_b_real : (bridgeTime f s : ℝ) ≠ (bridgeTime f t : ℝ) := by
      intro hb
      exact hne_b (Subtype.ext hb)
    have hleft_s := hleftlim hs0r
    have hval_t := hval t
    have hfeq : Function.leftLim f (bridgeTime f s) = f (bridgeTime f t) := by
      rw [hval_t] at heq
      rw [hleft_s] at heq
      linarith
    obtain ⟨δt, hδtpos, htwin⟩ := infIntervalD_eq_of_isLocalMin htm'
    by_cases hltb : (bridgeTime f s : ℝ) < (bridgeTime f t : ℝ)
    · obtain ⟨r, hbsr, hrbt⟩ := exists_rat_btwn hltb
      obtain ⟨p, q, hp0, hpq, hqr, hpbs, hbsq, hbsp, hqbs, hdisjs⟩ :=
        exists_rat_window_left (bridgeTime f s) one_pos hbsr
      have hbs_ne0 : (bridgeTime f s : ℝ) ≠ 0 := ne_of_gt hbs0
      have hp_bs : (p : ℝ) < (bridgeTime f s : ℝ) := by
        rcases hdisjs with h | h
        · exact h
        · exact absurd h hbs_ne0
      obtain ⟨p', q', hrp', hp'0, hp'q', hq'1, hp'bt, hbtq', hbtp', hq'bt, hdisjt⟩ :=
        exists_rat_window_right (bridgeTime f t) hδtpos hrbt hbt_lt1
      have hq_p' : (q : ℝ) < (p' : ℝ) := by linarith [hqr, hrp']
      have htwineq := htwin p' q' hp'bt hbtq' hbtp' hq'bt hp'0 hdisjt
      have hne := leftLim_ne_inf_right_of_rat_windows hf hp0 hpq hq_p' hp'q' hq'1
        (bridgeTime f s) hp_bs hbsq hleftf_bs
      rw [htwineq] at hne
      exact hne hfeq
    · have hgtb : (bridgeTime f t : ℝ) < (bridgeTime f s : ℝ) :=
        lt_of_le_of_ne (le_of_not_gt hltb) (Ne.symm hne_b_real)
      obtain ⟨r, hbtr, hrbs⟩ := exists_rat_btwn hgtb
      obtain ⟨p, q, hp0, hpq, hqr, hpbt, hbtq, hbtp, hqbt, hdisjt⟩ :=
        exists_rat_window_left (bridgeTime f t) hδtpos hbtr
      obtain ⟨p', q', hrp', hp'0, hp'q', hq'1, hp'bs, hbsq', hbsp', hqs, hdisjs⟩ :=
        exists_rat_window_right (bridgeTime f s) one_pos hrbs hbs1
      have hp'_bs : (p' : ℝ) < (bridgeTime f s : ℝ) := by
        rcases hdisjs with h | h
        · exact h
        · exact absurd h (ne_of_gt hbs0)
      have hq_p' : (q : ℝ) < (p' : ℝ) := by linarith [hqr, hrp']
      have htwineq := htwin p q hpbt hbtq hbtp hqbt hp0 hdisjt
      have hne := leftLim_ne_inf_left_of_rat_windows hf hp0 hpq hq_p' hp'q' hq'1
        (bridgeTime f s) hp'_bs hbsq' hleftf_bs
      rw [htwineq] at hne
      exact hne hfeq

end LevyMaps
