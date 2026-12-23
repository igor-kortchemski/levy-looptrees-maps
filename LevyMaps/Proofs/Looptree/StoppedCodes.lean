module

public import LevyMaps.Proofs.Looptree.PathVariance
public import LevyMaps.Statements.LabelledLooptree
public import BGW.Skorokhod.Restrict

/-!
# The codes of a stopped path
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology
open BGW.Skorokhod
open scoped unitInterval

variable {f : D 1 ℝ}

private lemma stop_apply_of_le {a : ℝ} {u : I} (hu : (u : ℝ) ≤ a) :
    BGW.Skorokhod.stop a f u = f u := by
  apply congrArg f
  apply Subtype.ext
  change max 0 (min (u : ℝ) a) = (u : ℝ)
  rw [min_eq_left hu, max_eq_right u.property.1]

private lemma stop_apply_of_ge {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) {u : I}
    (hu : a ≤ (u : ℝ)) :
    BGW.Skorokhod.stop a f u = f ⟨a, ha, ha1⟩ := by
  apply congrArg f
  apply Subtype.ext
  change max 0 (min (u : ℝ) a) = a
  rw [min_eq_right hu, max_eq_right ha]

private lemma leftLim_stop_of_le {a : ℝ} {t : I} (ht : (t : ℝ) ≤ a) :
    Function.leftLim (BGW.Skorokhod.stop a f) t = Function.leftLim f t := by
  by_cases ht0 : (t : ℝ) = 0
  · have hbot : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.property.1
    rw [leftLim_eq_of_isBot hbot, leftLim_eq_of_isBot (f := f) hbot,
      stop_apply_of_le ht]
  · have htpos : 0 < (t : ℝ) :=
      lt_of_le_of_ne t.property.1 (fun h0 => ht0 h0.symm)
    let z : I := ⟨0, le_rfl, zero_le_one⟩
    have hzt : z < t := Subtype.coe_lt_coe.mpr htpos
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨z, hzt⟩
    have hEq : (fun s : I => BGW.Skorokhod.stop a f s) =ᶠ[𝓝[<] t] f := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hst : (s : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mp hs.le
      exact stop_apply_of_le (hst.trans ht)
    have htend : Tendsto (fun s : I => BGW.Skorokhod.stop a f s) (𝓝[<] t)
        (𝓝 (Function.leftLim f t)) :=
      (tendsto_congr' hEq).mpr ((isCadlag f).tendsto_nhdsLT_leftLim t)
    exact leftLim_eq_of_tendsto (h := hne) htend

private lemma leftLim_stop_of_gt {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) {t : I}
    (ht : a < (t : ℝ)) :
    Function.leftLim (BGW.Skorokhod.stop a f) t = f ⟨a, ha, ha1⟩ := by
  let a' : I := ⟨a, ha, ha1⟩
  have ha't : a' < t := Subtype.coe_lt_coe.mpr ht
  have hpos : 0 < (t : ℝ) := lt_of_le_of_lt ha ht
  let z : I := ⟨0, le_rfl, zero_le_one⟩
  have hzt : z < t := Subtype.coe_lt_coe.mpr hpos
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨z, hzt⟩
  have hmem : (Set.Iio t ∩ Set.Ioi a') ∈ 𝓝[<] t :=
    inter_mem_nhdsWithin (Set.Iio t) (Ioi_mem_nhds ha't)
  have hEq : (fun s : I => BGW.Skorokhod.stop a f s) =ᶠ[𝓝[<] t] fun _ => f a' := by
    filter_upwards [hmem] with s hs
    have has : a ≤ (s : ℝ) := Subtype.coe_le_coe.mp hs.2.le
    exact stop_apply_of_ge ha ha1 has
  have htend : Tendsto (fun s : I => BGW.Skorokhod.stop a f s) (𝓝[<] t) (𝓝 (f a')) :=
    (tendsto_congr' hEq).mpr tendsto_const_nhds
  exact leftLim_eq_of_tendsto (h := hne) htend

theorem NoNegJump.stop (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    NoNegJump (BGW.Skorokhod.stop a f) := by
  intro t
  by_cases ht : (t : ℝ) ≤ a
  · rw [leftLim_stop_of_le ht, stop_apply_of_le ht]
    exact hf t
  · have hgt : a < (t : ℝ) := lt_of_not_ge ht
    rw [leftLim_stop_of_gt ha ha1 hgt, stop_apply_of_ge ha ha1 hgt.le]

private lemma pathInf_stop_of_le {a : ℝ} {s t : I} (ht : (t : ℝ) ≤ a) :
    pathInf (BGW.Skorokhod.stop a f) s t = pathInf f s t := by
  unfold pathInf
  congr 1
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hut : (u : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mp hu.2
    have hua : (u : ℝ) ≤ a := hut.trans ht
    exact ⟨u, hu, (stop_apply_of_le hua).symm⟩
  · rintro ⟨u, hu, rfl⟩
    have hut : (u : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mp hu.2
    have hua : (u : ℝ) ≤ a := hut.trans ht
    exact ⟨u, hu, stop_apply_of_le hua⟩

private lemma prec_stop_of_le {a : ℝ} {r t : I} (hr : (r : ℝ) ≤ a) (ht : (t : ℝ) ≤ a) :
    Prec (BGW.Skorokhod.stop a f) r t ↔ Prec f r t := by
  unfold Prec
  rw [leftLim_stop_of_le hr, pathInf_stop_of_le ht]

private lemma residual_stop_of_le {a : ℝ} {r t : I} (hr : (r : ℝ) ≤ a) (ht : (t : ℝ) ≤ a) :
    residual (BGW.Skorokhod.stop a f) r t = residual f r t := by
  unfold residual
  rw [prec_stop_of_le hr ht, leftLim_stop_of_le hr, pathInf_stop_of_le ht]

private lemma residual_eq_zero_of_gt (g : D 1 ℝ) {r t : I} (htr : t < r) :
    residual g r t = 0 := by
  unfold residual
  have hnot : ¬ (Prec g r t ∨ r = t) := by
    rintro (hp | heq)
    · exact (not_lt_of_ge htr.le) hp.1
    · exact htr.ne heq.symm
  simp [hnot]

private lemma continuousPart_stop_of_le {a : ℝ} {t : I} (ht : (t : ℝ) ≤ a) :
    continuousPart (BGW.Skorokhod.stop a f) t = continuousPart f t := by
  unfold continuousPart
  congr 1
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, (pathInf_stop_of_le ht).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, pathInf_stop_of_le ht⟩

private lemma continuousPart_image_stop_of_le {a : ℝ} {s t : I}
    (hs : (s : ℝ) ≤ a) (ht : (t : ℝ) ≤ a) :
    continuousPart (BGW.Skorokhod.stop a f) '' uIcc s t =
      continuousPart f '' uIcc s t := by
  have hmem_le : ∀ {q : I}, q ∈ uIcc s t → (q : ℝ) ≤ a := by
    intro q hq
    rcases Set.mem_uIcc.mp hq with ⟨_, hqt⟩ | ⟨_, hqs⟩
    · have hqtR : (q : ℝ) ≤ (t : ℝ) := Subtype.coe_le_coe.mp hqt
      exact hqtR.trans ht
    · have hqsR : (q : ℝ) ≤ (s : ℝ) := Subtype.coe_le_coe.mp hqs
      exact hqsR.trans hs
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, (continuousPart_stop_of_le (hmem_le hq)).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, continuousPart_stop_of_le (hmem_le hq)⟩

private lemma continuousPartDist_stop_of_le {a : ℝ} {s t : I}
    (hs : (s : ℝ) ≤ a) (ht : (t : ℝ) ≤ a) :
    continuousPartDist (BGW.Skorokhod.stop a f) s t = continuousPartDist f s t := by
  have hCs : continuousPart (BGW.Skorokhod.stop a f) s = continuousPart f s :=
    continuousPart_stop_of_le hs
  have hCt : continuousPart (BGW.Skorokhod.stop a f) t = continuousPart f t :=
    continuousPart_stop_of_le ht
  have himg := continuousPart_image_stop_of_le (f := f) hs ht
  unfold continuousPartDist
  rw [hCs, hCt, himg]

private lemma cycleDist_zero_zero_eq_zero (g : D 1 ℝ) (hg : NoNegJump g) (r : I) :
    cycleDist g r 0 0 = 0 := by
  unfold cycleDist
  simp only [sub_self, abs_zero, sub_zero]
  exact min_eq_left (sub_nonneg.mpr (hg r))

private lemma cycleDist_stop_of_le (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {s t : I} (hs : (s : ℝ) ≤ a) (ht : (t : ℝ) ≤ a) (r : I) :
    cycleDist (BGW.Skorokhod.stop a f) r (residual (BGW.Skorokhod.stop a f) r s)
        (residual (BGW.Skorokhod.stop a f) r t) =
      cycleDist f r (residual f r s) (residual f r t) := by
  by_cases hr : (r : ℝ) ≤ a
  · unfold cycleDist
    rw [residual_stop_of_le hr hs, residual_stop_of_le hr ht,
      stop_apply_of_le hr, leftLim_stop_of_le hr]
  · have hra : a < (r : ℝ) := lt_of_not_ge hr
    have hsr : (s : ℝ) < (r : ℝ) := lt_of_le_of_lt hs hra
    have htr : (t : ℝ) < (r : ℝ) := lt_of_le_of_lt ht hra
    have hrs : s < r := Subtype.coe_lt_coe.mpr hsr
    have hrt : t < r := Subtype.coe_lt_coe.mpr htr
    have hg : NoNegJump (BGW.Skorokhod.stop a f) := hf.stop ha ha1
    rw [residual_eq_zero_of_gt (BGW.Skorokhod.stop a f) hrs,
      residual_eq_zero_of_gt (BGW.Skorokhod.stop a f) hrt,
      residual_eq_zero_of_gt f hrs, residual_eq_zero_of_gt f hrt,
      cycleDist_zero_zero_eq_zero (BGW.Skorokhod.stop a f) hg r,
      cycleDist_zero_zero_eq_zero f hf r]

/-- The distance code at times at most `a` only depends on the path stopped at time `a`. -/
theorem NoNegJump.pathLoopDist_stop (hf : NoNegJump f) (b : ℝ) {a : ℝ} (ha1 : a ≤ 1) {s t : I}
    (hs : (s : ℝ) ≤ a) (ht : (t : ℝ) ≤ a) :
    pathLoopDist b (BGW.Skorokhod.stop a f) s t = pathLoopDist b f s t := by
  have ha : 0 ≤ a := s.property.1.trans hs
  unfold pathLoopDist
  have hsum :
      (∑' r : I, cycleDist (BGW.Skorokhod.stop a f) r
        (residual (BGW.Skorokhod.stop a f) r s)
        (residual (BGW.Skorokhod.stop a f) r t)) =
      ∑' r : I, cycleDist f r (residual f r s) (residual f r t) :=
    tsum_congr fun r => cycleDist_stop_of_le hf ha ha1 hs ht r
  rw [hsum, continuousPartDist_stop_of_le hs ht]

private lemma labelTerm_stop_of_le {a : ℝ} {s t : I}
    (hs : (s : ℝ) ≤ a) (ht : (t : ℝ) ≤ a) (r : I) :
    min (residual (BGW.Skorokhod.stop a f) r s)
        (residual (BGW.Skorokhod.stop a f) r t) -
      residual (BGW.Skorokhod.stop a f) r s * residual (BGW.Skorokhod.stop a f) r t /
        ((BGW.Skorokhod.stop a f) r - Function.leftLim (BGW.Skorokhod.stop a f) r) =
    min (residual f r s) (residual f r t) -
      residual f r s * residual f r t / (f r - Function.leftLim f r) := by
  by_cases hr : (r : ℝ) ≤ a
  · rw [residual_stop_of_le hr hs, residual_stop_of_le hr ht,
      stop_apply_of_le hr, leftLim_stop_of_le hr]
  · have hra : a < (r : ℝ) := lt_of_not_ge hr
    have hsr : (s : ℝ) < (r : ℝ) := lt_of_le_of_lt hs hra
    have htr : (t : ℝ) < (r : ℝ) := lt_of_le_of_lt ht hra
    have hrs : s < r := Subtype.coe_lt_coe.mpr hsr
    have hrt : t < r := Subtype.coe_lt_coe.mpr htr
    rw [residual_eq_zero_of_gt (BGW.Skorokhod.stop a f) hrs,
      residual_eq_zero_of_gt (BGW.Skorokhod.stop a f) hrt,
      residual_eq_zero_of_gt f hrs, residual_eq_zero_of_gt f hrt]
    simp

/-- The covariance of the labels at times at most `a` only depends on the path stopped at time `a`. -/
theorem NoNegJump.labelCovariance_stop (hf : NoNegJump f) (b : ℝ) {a : ℝ} (ha1 : a ≤ 1) {s t : I}
    (hs : (s : ℝ) ≤ a) (ht : (t : ℝ) ≤ a) :
    labelCovariance b (BGW.Skorokhod.stop a f) s t = labelCovariance b f s t := by
  have _ : NoNegJump (BGW.Skorokhod.stop a f) := hf.stop (s.property.1.trans hs) ha1
  unfold labelCovariance
  have hsum :
      (∑' r : I, (min (residual (BGW.Skorokhod.stop a f) r s)
          (residual (BGW.Skorokhod.stop a f) r t) -
        residual (BGW.Skorokhod.stop a f) r s * residual (BGW.Skorokhod.stop a f) r t /
          ((BGW.Skorokhod.stop a f) r - Function.leftLim (BGW.Skorokhod.stop a f) r))) =
      ∑' r : I, (min (residual f r s) (residual f r t) -
        residual f r s * residual f r t / (f r - Function.leftLim f r)) :=
    tsum_congr fun r => labelTerm_stop_of_le hs ht r
  rw [hsum, continuousPart_image_stop_of_le (f := f) hs ht]

end LevyMaps
