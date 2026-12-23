module

public import LevyMaps.Proofs.Looptree.PathDistance

/-!
# Agreement of the two looptree distances

For a path that stays above its starting point, the sum over all jumps is the distance of (2.6).
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory BGW.Skorokhod
open scoped unitInterval Classical Topology

variable {f : D 1 ℝ}

private lemma nhdsLT_neBot_of_pos_path {r : I} (hr : (0 : I) < r) : NeBot (𝓝[<] r) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
    (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨(0 : I), hr⟩))]
  exact Set.mem_Iic.mpr le_rfl

private lemma pathImage_nonempty {s t : I} (hst : s ≤ t) :
    (f '' Icc s t).Nonempty :=
  ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩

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

private lemma le_pathInf {s t : I} (hst : s ≤ t) {c : ℝ}
    (hc : ∀ u ∈ Icc s t, c ≤ f u) : c ≤ pathInf f s t := by
  unfold pathInf
  apply le_csInf (pathImage_nonempty hst)
  rintro y ⟨u, hu, rfl⟩
  exact hc u hu

private lemma pathInf_self (t : I) : pathInf f t t = f t := by
  apply le_antisymm
  · exact pathInf_le ⟨le_rfl, le_rfl⟩
  · exact le_pathInf le_rfl fun u hu => by
      have : u = t := le_antisymm hu.2 hu.1
      rw [this]

private lemma pathInf_mono_left {r s t : I} (hrs : r ≤ s) (hst : s ≤ t) :
    pathInf f r t ≤ pathInf f s t := by
  apply le_pathInf hst
  intro u hu
  exact pathInf_le ⟨hrs.trans hu.1, hu.2⟩

private lemma pathInf_antitone_right {r s t : I} (hrs : r ≤ s) (hst : s ≤ t) :
    pathInf f r t ≤ pathInf f r s := by
  apply le_pathInf hrs
  intro u hu
  exact pathInf_le ⟨hu.1, hu.2.trans hst⟩

private lemma pathInf_split {q s t : I} (hqs : q ≤ s) (hst : s ≤ t) :
    pathInf f q t = min (pathInf f q s) (pathInf f s t) := by
  apply le_antisymm
  · apply le_min
    · exact le_pathInf hqs fun u hu => pathInf_le ⟨hu.1, hu.2.trans hst⟩
    · exact le_pathInf hst fun u hu => pathInf_le ⟨hqs.trans hu.1, hu.2⟩
  · apply le_pathInf (hqs.trans hst)
    intro u hu
    by_cases hus : u ≤ s
    · exact (min_le_left _ _).trans (pathInf_le ⟨hu.1, hus⟩)
    · have hsu : s ≤ u := le_of_not_ge hus
      exact (min_le_right _ _).trans (pathInf_le ⟨hsu, hu.2⟩)

private lemma leftLim_zero_path (f : D 1 ℝ) : Function.leftLim f 0 = f 0 :=
  leftLim_eq_of_isBot (fun b : I => b.2.1)

private lemma pathInf_le_leftLim {r s : I} (hrs : r < s) :
    pathInf f r s ≤ Function.leftLim f s := by
  have hs : (0 : I) < s := lt_of_le_of_lt bot_le hrs
  have hnebot : NeBot (𝓝[<] s) := nhdsLT_neBot_of_pos_path hs
  let _ := hnebot
  apply ge_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim s)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrs)]
    with u hus hru
  exact pathInf_le ⟨hru.le, hus.le⟩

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

private lemma residual_eq_zero_of_lt {r t : I} (htr : t < r) : residual f r t = 0 := by
  unfold residual
  have hprec : ¬ Prec f r t := fun h => (not_lt_of_gt htr) h.1
  have hne : r ≠ t := htr.ne'
  rw [ite_eq_right (by simp [hprec, hne])]

private lemma residual_eq_posPart (hf : NoNegJump f) {r t : I} (hrt : r ≤ t) :
    residual f r t = max (pathInf f r t - Function.leftLim f r) 0 := by
  unfold residual
  by_cases hprec : Prec f r t
  · rw [ite_eq_left (Or.inl hprec), max_eq_left (sub_nonneg.mpr hprec.2)]
  · by_cases hreq : r = t
    · subst r
      rw [ite_eq_left (Or.inr rfl), pathInf_self, max_eq_left (sub_nonneg.mpr (hf t))]
    · have hlt : r < t := lt_of_le_of_ne hrt hreq
      rw [ite_eq_right (by simp [hprec, hreq])]
      have hnotle : ¬ Function.leftLim f r ≤ pathInf f r t := fun hle => hprec ⟨hlt, hle⟩
      have hlt' : pathInf f r t < Function.leftLim f r := lt_of_not_ge hnotle
      rw [max_eq_right (sub_nonpos.mpr hlt'.le)]

private lemma residual_self (f : D 1 ℝ) (r : I) :
    residual f r r = f r - Function.leftLim f r := by
  unfold residual
  rw [ite_eq_left (Or.inr rfl), pathInf_self]

private lemma residual_eq_zero_of_not_prec (hf : NoNegJump f) {r t : I} (hrt : r < t)
    (hprec : ¬ Prec f r t) : residual f r t = 0 := by
  rw [residual_eq_posPart hf hrt.le]
  have hnotle : ¬ Function.leftLim f r ≤ pathInf f r t := fun hle => hprec ⟨hrt, hle⟩
  have hlt : pathInf f r t < Function.leftLim f r := lt_of_not_ge hnotle
  rw [max_eq_right (sub_nonpos.mpr hlt.le)]

private lemma residual_eq_zero_or_jump (hf : NoNegJump f) (r t : I) (hprec : ¬ Prec f r t) :
    residual f r t = 0 ∨ residual f r t = f r - Function.leftLim f r := by
  by_cases hrt : r ≤ t
  · rcases eq_or_lt_of_le hrt with h | h
    · rw [h]
      exact Or.inr (residual_self f t)
    · exact Or.inl (residual_eq_zero_of_not_prec hf h hprec)
  · exact Or.inl (residual_eq_zero_of_lt (lt_of_not_ge hrt))

private lemma cycleDist_eq_loopCircleDist (f : D 1 ℝ) (r : I) (a b : ℝ) :
    cycleDist f r a b =
      BGW.Looptrees.loopCircleDist (f r - Function.leftLim f r) a b := rfl

private lemma cycleDist_le_abs (f : D 1 ℝ) (r : I) (a b : ℝ) :
    cycleDist f r a b ≤ |a - b| :=
  min_le_left _ _

private lemma cycleDist_nonneg_of_mem (hf : NoNegJump f) (r : I) {a b : ℝ}
    (ha : a ∈ Icc 0 (f r - Function.leftLim f r))
    (hb : b ∈ Icc 0 (f r - Function.leftLim f r)) :
    0 ≤ cycleDist f r a b := by
  rw [cycleDist_eq_loopCircleDist]
  exact (BGW.Looptrees.loopCircleDist_laws _ (sub_nonneg.mpr (hf r)) _ _ _
    ha hb hb).1

private lemma cycleDist_nonneg (hf : NoNegJump f) (r s t : I) :
    0 ≤ cycleDist f r (residual f r s) (residual f r t) :=
  cycleDist_nonneg_of_mem hf r (residual_mem_Icc hf r s) (residual_mem_Icc hf r t)

private lemma cycleDist_self (hf : NoNegJump f) (r s : I) :
    cycleDist f r (residual f r s) (residual f r s) = 0 := by
  rw [cycleDist_eq_loopCircleDist]
  exact (BGW.Looptrees.loopCircleDist_laws _ (sub_nonneg.mpr (hf r)) _ _ _
    (residual_mem_Icc hf r s) (residual_mem_Icc hf r s)
    (residual_mem_Icc hf r s)).2.1

private lemma cycleDist_comm (hf : NoNegJump f) (r s t : I) :
    cycleDist f r (residual f r s) (residual f r t) =
      cycleDist f r (residual f r t) (residual f r s) := by
  rw [cycleDist_eq_loopCircleDist, cycleDist_eq_loopCircleDist]
  exact (BGW.Looptrees.loopCircleDist_laws _ (sub_nonneg.mpr (hf r)) _ _ _
    (residual_mem_Icc hf r s) (residual_mem_Icc hf r t)
    (residual_mem_Icc hf r s)).2.2.1

private lemma loopCircleDist_eq_zero_left_of_zero_or_L (L x y : ℝ)
    (hx : x ∈ Icc 0 L) (hy : y = 0 ∨ y = L) :
    BGW.Looptrees.loopCircleDist L x y = BGW.Looptrees.loopCircleDist L 0 x := by
  rcases hy with hy0 | hyL
  · rw [hy0]
    simp only [BGW.Looptrees.loopCircleDist, sub_zero, zero_sub, abs_neg]
  · rw [hyL]
    have h1 : |x - L| = L - x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      ring
    have h2 : |0 - x| = x := by
      rw [zero_sub, abs_neg, abs_of_nonneg hx.1]
    simp only [BGW.Looptrees.loopCircleDist, h1, h2]
    have h3 : L - (L - x) = x := by ring
    rw [h3, min_comm]

private lemma cycleDist_eq_zero_left_of_zero_or_L (f : D 1 ℝ) (r : I) (x y : ℝ)
    (hx : x ∈ Icc 0 (f r - Function.leftLim f r))
    (hy : y = 0 ∨ y = f r - Function.leftLim f r) :
    cycleDist f r x y = cycleDist f r 0 x := by
  rw [cycleDist_eq_loopCircleDist, cycleDist_eq_loopCircleDist]
  exact loopCircleDist_eq_zero_left_of_zero_or_L _ x y hx hy

private lemma loopCircleDist_eq_zero_of_zero_or_L (L x y : ℝ) (hL : 0 ≤ L)
    (hx : x = 0 ∨ x = L) (hy : y = 0 ∨ y = L) :
    BGW.Looptrees.loopCircleDist L x y = 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have hLmem : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  rcases hx with hx0 | hxL
  · rw [hx0]
    rcases hy with hy0 | hyL
    · rw [hy0]
      exact (BGW.Looptrees.loopCircleDist_laws L hL 0 0 0 h0 h0 h0).2.1
    · rw [hyL]
      exact (BGW.Looptrees.loopCircleDist_endpoints L hL 0 L h0 hLmem).1
  · rw [hxL]
    rcases hy with hy0 | hyL
    · rw [hy0]
      have hsym : BGW.Looptrees.loopCircleDist L L 0 = BGW.Looptrees.loopCircleDist L 0 L :=
        (BGW.Looptrees.loopCircleDist_laws L hL L 0 L hLmem h0 hLmem).2.2.1
      rw [hsym]
      exact (BGW.Looptrees.loopCircleDist_endpoints L hL 0 L h0 hLmem).1
    · rw [hyL]
      exact (BGW.Looptrees.loopCircleDist_laws L hL L L L hLmem hLmem hLmem).2.1

private lemma cycleDist_eq_zero_of_zero_or_L (hf : NoNegJump f) (r : I) (x y : ℝ)
    (hx : x = 0 ∨ x = f r - Function.leftLim f r)
    (hy : y = 0 ∨ y = f r - Function.leftLim f r) :
    cycleDist f r x y = 0 := by
  rw [cycleDist_eq_loopCircleDist]
  exact loopCircleDist_eq_zero_of_zero_or_L _ x y (sub_nonneg.mpr (hf r)) hx hy

private lemma summable_loopTerm (hf : NoNegJump f) (s t : I) :
    Summable (fun r : I => cycleDist f r (residual f r s) (residual f r t)) := by
  have habs : Summable (fun r : I => |residual f r s - residual f r t|) :=
    ((NoNegJump.summable_residual hf s).sub
      (NoNegJump.summable_residual hf t)).abs
  exact habs.of_nonneg_of_le
    (fun r => cycleDist_nonneg hf r s t)
    (fun r => cycleDist_le_abs f r _ _)

private lemma summable_branch (hf : NoNegJump f) (b t : I) :
    Summable fun r : I =>
      if Prec f b r ∧ Prec f r t then cycleDist f r 0 (residual f r t) else 0 := by
  apply (NoNegJump.summable_residual hf t).of_nonneg_of_le
  · intro r
    split_ifs with h
    · have hL : 0 ≤ f r - Function.leftLim f r := sub_nonneg.mpr (hf r)
      exact cycleDist_nonneg_of_mem hf r ⟨le_rfl, hL⟩ (residual_mem_Icc hf r t)
    · exact le_rfl
  · intro r
    split_ifs with h
    · have hle : cycleDist f r 0 (residual f r t) ≤ |0 - residual f r t| :=
        cycleDist_le_abs f r 0 (residual f r t)
      have hres : 0 ≤ residual f r t := residual_nonneg hf r t
      simpa [zero_sub, abs_neg, abs_of_nonneg hres] using hle
    · exact residual_nonneg hf r t

private lemma lca_le_left (f : D 1 ℝ) (s t : I) : lastCommonAncestor f s t ≤ s := by
  let C : Set I := {r | Prec f r s ∧ Prec f r t}
  have hlca : lastCommonAncestor f s t = sSup C := rfl
  by_cases hne : C.Nonempty
  · rw [hlca]
    exact csSup_le hne fun r hr => hr.1.1.le
  · have hCempty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hc0 : lastCommonAncestor f s t = 0 := by
      rw [hlca, hCempty, csSup_empty]
      exact Subtype.ext rfl
    rw [hc0]
    exact bot_le

private lemma lca_le_right (f : D 1 ℝ) (s t : I) : lastCommonAncestor f s t ≤ t := by
  let C : Set I := {r | Prec f r s ∧ Prec f r t}
  have hlca : lastCommonAncestor f s t = sSup C := rfl
  by_cases hne : C.Nonempty
  · rw [hlca]
    exact csSup_le hne fun r hr => hr.2.1.le
  · have hCempty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hc0 : lastCommonAncestor f s t = 0 := by
      rw [hlca, hCempty, csSup_empty]
      exact Subtype.ext rfl
    rw [hc0]
    exact bot_le

private lemma lca_leftLim_le_pathInf (h0 : ∀ t, f 0 ≤ f t) (s t : I) :
    Function.leftLim f (lastCommonAncestor f s t) ≤ pathInf f (lastCommonAncestor f s t) s ∧
      Function.leftLim f (lastCommonAncestor f s t) ≤ pathInf f (lastCommonAncestor f s t) t := by
  let C : Set I := {r | Prec f r s ∧ Prec f r t}
  have hlca : lastCommonAncestor f s t = sSup C := rfl
  have hCbdd : BddAbove C :=
    ⟨min s t, fun r hr => le_min hr.1.1.le hr.2.1.le⟩
  by_cases hne : C.Nonempty
  · obtain ⟨u, _hu_mono, hu_tend, huC⟩ := exists_seq_tendsto_sSup hne hCbdd
    have huc : ∀ n, u n ≤ sSup C := fun n => le_csSup hCbdd (huC n)
    have hleft_tend : Tendsto (fun n => Function.leftLim f (u n)) atTop
        (𝓝 (Function.leftLim f (sSup C))) := by
      have hwithin : Tendsto u atTop (𝓝[Iic (sSup C)] (sSup C)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hu_tend, Eventually.of_forall fun n => Set.mem_Iic.mpr (huc n)⟩
      exact (continuousWithinAt_leftLim_Iic
        ((isCadlag f).tendsto_nhdsLT_leftLim (sSup C))).tendsto.comp hwithin
    have hcs : sSup C ≤ s := csSup_le hne fun r hr => hr.1.1.le
    have hct : sSup C ≤ t := csSup_le hne fun r hr => hr.2.1.le
    rw [hlca]
    constructor
    · apply le_of_tendsto hleft_tend
      exact Eventually.of_forall fun n =>
        (huC n).1.2.trans (pathInf_mono_left (huc n) hcs)
    · apply le_of_tendsto hleft_tend
      exact Eventually.of_forall fun n =>
        (huC n).2.2.trans (pathInf_mono_left (huc n) hct)
  · have hCempty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hc0 : lastCommonAncestor f s t = 0 := by
      rw [hlca, hCempty, csSup_empty]
      exact Subtype.ext rfl
    rw [hc0]
    constructor
    · rw [leftLim_zero_path f]
      exact le_pathInf bot_le fun u _ => h0 u
    · rw [leftLim_zero_path f]
      exact le_pathInf bot_le fun u _ => h0 u

private lemma pathInf_eq_of_lt_lca (h0 : ∀ t, f 0 ≤ f t) {s t r : I}
    (hrw : r < lastCommonAncestor f s t) :
    pathInf f r s = pathInf f r (lastCommonAncestor f s t) ∧
      pathInf f r t = pathInf f r (lastCommonAncestor f s t) := by
  have hws : lastCommonAncestor f s t ≤ s := lca_le_left f s t
  have hwt : lastCommonAncestor f s t ≤ t := lca_le_right f s t
  have hleft := lca_leftLim_le_pathInf h0 s t
  have hle_lim : pathInf f r (lastCommonAncestor f s t) ≤
      Function.leftLim f (lastCommonAncestor f s t) := pathInf_le_leftLim hrw
  constructor
  · have hsplit : pathInf f r s =
        min (pathInf f r (lastCommonAncestor f s t)) (pathInf f (lastCommonAncestor f s t) s) :=
      pathInf_split hrw.le hws
    rw [hsplit, min_eq_left (hle_lim.trans hleft.1)]
  · have hsplit : pathInf f r t =
        min (pathInf f r (lastCommonAncestor f s t)) (pathInf f (lastCommonAncestor f s t) t) :=
      pathInf_split hrw.le hwt
    rw [hsplit, min_eq_left (hle_lim.trans hleft.2)]

private lemma residual_eq_of_lt_lca (hf : NoNegJump f) (h0 : ∀ t, f 0 ≤ f t) {s t r : I}
    (hrw : r < lastCommonAncestor f s t) :
    residual f r s = residual f r t := by
  have hws : lastCommonAncestor f s t ≤ s := lca_le_left f s t
  have hwt : lastCommonAncestor f s t ≤ t := lca_le_right f s t
  have hEq := pathInf_eq_of_lt_lca h0 hrw
  rw [residual_eq_posPart hf (hrw.le.trans hws), residual_eq_posPart hf (hrw.le.trans hwt),
    hEq.1, hEq.2]

private lemma prec_lca_of_prec {w r u : I} (hwr : w < r) (hprec : Prec f r u)
    (hleft : Function.leftLim f w ≤ pathInf f w u) :
    Prec f w r := by
  have hsplit : pathInf f w u = min (pathInf f w r) (pathInf f r u) :=
    pathInf_split hwr.le hprec.1.le
  refine ⟨hwr, ?_⟩
  rw [hsplit] at hleft
  exact hleft.trans (min_le_left _ _)

private lemma not_prec_both_of_lca_lt (f : D 1 ℝ) {s t r : I}
    (hrc : lastCommonAncestor f s t < r) : ¬ (Prec f r s ∧ Prec f r t) := by
  intro h
  have hbdd : BddAbove {r : I | Prec f r s ∧ Prec f r t} :=
    ⟨min s t, fun x hx => le_min hx.1.1.le hx.2.1.le⟩
  have hle : r ≤ lastCommonAncestor f s t := by
    simpa [lastCommonAncestor] using le_csSup hbdd h
  exact (not_le_of_gt hrc) hle

private lemma loopTerm_eq_decompose (hf : NoNegJump f) (h0 : ∀ t, f 0 ≤ f t) (s t r : I) :
    cycleDist f r (residual f r s) (residual f r t) =
      (if Prec f (lastCommonAncestor f s t) r ∧ Prec f r s then
        cycleDist f r 0 (residual f r s) else 0) +
      (if Prec f (lastCommonAncestor f s t) r ∧ Prec f r t then
        cycleDist f r 0 (residual f r t) else 0) +
      (if r = lastCommonAncestor f s t then
        cycleDist f (lastCommonAncestor f s t)
          (residual f (lastCommonAncestor f s t) s)
          (residual f (lastCommonAncestor f s t) t) else 0) := by
  rcases lt_trichotomy r (lastCommonAncestor f s t) with hrw | hrw | hwr
  · have hres : residual f r s = residual f r t := residual_eq_of_lt_lca hf h0 hrw
    have hnot : ¬ Prec f (lastCommonAncestor f s t) r := fun h => (not_lt_of_gt hrw) h.1
    have hne : r ≠ lastCommonAncestor f s t := hrw.ne
    rw [hres, cycleDist_self hf r t]
    simp [hnot, hne]
  · subst r
    have hnot : ¬ Prec f (lastCommonAncestor f s t) (lastCommonAncestor f s t) :=
      fun h => lt_irrefl _ h.1
    simp [hnot]
  · have hnotboth : ¬ (Prec f r s ∧ Prec f r t) := not_prec_both_of_lca_lt f hwr
    have hne : r ≠ lastCommonAncestor f s t := ne_of_gt hwr
    by_cases hps : Prec f r s
    · have hpt : ¬ Prec f r t := fun h => hnotboth ⟨hps, h⟩
      have hwr_prec : Prec f (lastCommonAncestor f s t) r :=
        prec_lca_of_prec hwr hps (lca_leftLim_le_pathInf h0 s t).1
      have hy : residual f r t = 0 ∨ residual f r t = f r - Function.leftLim f r :=
        residual_eq_zero_or_jump hf r t hpt
      have hloop : cycleDist f r (residual f r s) (residual f r t) =
          cycleDist f r 0 (residual f r s) :=
        cycleDist_eq_zero_left_of_zero_or_L f r (residual f r s) (residual f r t)
          (residual_mem_Icc hf r s) hy
      rw [hloop]
      simp [hwr_prec, hps, hpt, hne]
    · by_cases hpt : Prec f r t
      · have hwr_prec : Prec f (lastCommonAncestor f s t) r :=
          prec_lca_of_prec hwr hpt (lca_leftLim_le_pathInf h0 s t).2
        have hx : residual f r s = 0 ∨ residual f r s = f r - Function.leftLim f r :=
          residual_eq_zero_or_jump hf r s hps
        have hcomm := cycleDist_comm hf r s t
        have hloop : cycleDist f r (residual f r s) (residual f r t) =
            cycleDist f r 0 (residual f r t) := by
          rw [hcomm]
          exact cycleDist_eq_zero_left_of_zero_or_L f r (residual f r t) (residual f r s)
            (residual_mem_Icc hf r t) hx
        rw [hloop]
        simp [hwr_prec, hps, hpt, hne]
      · have hx : residual f r s = 0 ∨ residual f r s = f r - Function.leftLim f r :=
          residual_eq_zero_or_jump hf r s hps
        have hy : residual f r t = 0 ∨ residual f r t = f r - Function.leftLim f r :=
          residual_eq_zero_or_jump hf r t hpt
        have hloop : cycleDist f r (residual f r s) (residual f r t) = 0 :=
          cycleDist_eq_zero_of_zero_or_L hf r (residual f r s) (residual f r t) hx hy
        rw [hloop]
        simp [hps, hpt, hne]

private lemma loopPartDist_eq_looptreeLoop (hf : NoNegJump f) (h0 : ∀ t, f 0 ≤ f t)
    (s t : I) :
    (∑' r : I, cycleDist f r (residual f r s) (residual f r t)) =
      branchLength f (lastCommonAncestor f s t) s +
        branchLength f (lastCommonAncestor f s t) t +
        cycleDist f (lastCommonAncestor f s t)
          (residual f (lastCommonAncestor f s t) s)
          (residual f (lastCommonAncestor f s t) t) := by
  let w := lastCommonAncestor f s t
  let B : I → ℝ := fun r =>
    if Prec f w r ∧ Prec f r s then cycleDist f r 0 (residual f r s) else 0
  let C : I → ℝ := fun r =>
    if Prec f w r ∧ Prec f r t then cycleDist f r 0 (residual f r t) else 0
  let D : I → ℝ := fun r =>
    if r = w then cycleDist f w (residual f w s) (residual f w t) else 0
  have hB : Summable B := summable_branch hf w s
  have hC : Summable C := summable_branch hf w t
  have hD : Summable D :=
    (hasSum_ite_eq w (cycleDist f w (residual f w s) (residual f w t))).summable
  have hpoint : ∀ r : I, cycleDist f r (residual f r s) (residual f r t) =
      (B r + C r) + D r := by
    intro r
    exact loopTerm_eq_decompose hf h0 s t r
  calc
    (∑' r : I, cycleDist f r (residual f r s) (residual f r t)) =
        ∑' r : I, ((B r + C r) + D r) := tsum_congr hpoint
    _ = (∑' r : I, (B r + C r)) + ∑' r : I, D r :=
      (hB.add hC).tsum_add hD
    _ = ((∑' r : I, B r) + ∑' r : I, C r) + ∑' r : I, D r := by
      rw [hB.tsum_add hC]
    _ = branchLength f w s + branchLength f w t +
          cycleDist f w (residual f w s) (residual f w t) := by
      rw [tsum_ite_eq]
      rfl

/-- For a path without negative jumps that stays above its starting point, the looptree distance is the
one of (2.6). -/
theorem NoNegJump.pathLoopDist_eq_looptreeDist (hf : NoNegJump f) (h0 : ∀ t, f 0 ≤ f t) (a : ℝ)
    (s t : I) : pathLoopDist a f s t = looptreeDist a f s t := by
  unfold pathLoopDist looptreeDist
  rw [loopPartDist_eq_looptreeLoop hf h0 s t]

end LevyMaps
