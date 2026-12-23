module

public import LevyMaps.Proofs.Looptree.ZeroDistance
public import LevyMaps.Proofs.Looptree.PathDistanceAgreement
public import LevyMaps.Proofs.Looptree.ContinuousPart
public import LevyMaps.Proofs.Theorem12.RegularBridge

/-!
# The looptree distance along the ancestors of a point
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory BGW.Skorokhod
open scoped ENNReal unitInterval

variable {f : D 1 ℝ}


private lemma stack_pathImage_nonempty {s t : I} (hst : s ≤ t) :
    (f '' Icc s t).Nonempty :=
  ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩

private lemma stack_pathImage_bddBelow (s t : I) :
    BddBelow (f '' Icc s t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨f 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (f u) (f 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma stack_pathInf_le {s t u : I} (hu : u ∈ Icc s t) :
    pathInf f s t ≤ f u := by
  unfold pathInf
  exact csInf_le (stack_pathImage_bddBelow s t) ⟨u, hu, rfl⟩

private lemma stack_le_pathInf {s t : I} (hst : s ≤ t) {c : ℝ}
    (hc : ∀ u ∈ Icc s t, c ≤ f u) : c ≤ pathInf f s t := by
  unfold pathInf
  apply le_csInf (stack_pathImage_nonempty hst)
  rintro y ⟨u, hu, rfl⟩
  exact hc u hu

private lemma stack_pathInf_self (t : I) : pathInf f t t = f t := by
  apply le_antisymm
  · exact stack_pathInf_le ⟨le_rfl, le_rfl⟩
  · exact stack_le_pathInf le_rfl fun u hu => by
      have : u = t := le_antisymm hu.2 hu.1
      rw [this]

private lemma stack_pathInf_mono_left {r s t : I} (hrs : r ≤ s) (hst : s ≤ t) :
    pathInf f r t ≤ pathInf f s t := by
  apply stack_le_pathInf hst
  intro u hu
  exact stack_pathInf_le ⟨hrs.trans hu.1, hu.2⟩

private lemma stack_pathInf_antitone_right {r s t : I} (hrs : r ≤ s) (hst : s ≤ t) :
    pathInf f r t ≤ pathInf f r s := by
  apply stack_le_pathInf hrs
  intro u hu
  exact stack_pathInf_le ⟨hu.1, hu.2.trans hst⟩

private lemma stack_pathInf_split {q s t : I} (hqs : q ≤ s) (hst : s ≤ t) :
    pathInf f q t = min (pathInf f q s) (pathInf f s t) := by
  apply le_antisymm
  · apply le_min
    · exact stack_le_pathInf hqs fun u hu => stack_pathInf_le ⟨hu.1, hu.2.trans hst⟩
    · exact stack_le_pathInf hst fun u hu => stack_pathInf_le ⟨hqs.trans hu.1, hu.2⟩
  · apply stack_le_pathInf (hqs.trans hst)
    intro u hu
    by_cases hus : u ≤ s
    · exact (min_le_left _ _).trans (stack_pathInf_le ⟨hu.1, hus⟩)
    · have hsu : s ≤ u := le_of_not_ge hus
      exact (min_le_right _ _).trans (stack_pathInf_le ⟨hsu, hu.2⟩)

private lemma stack_leftLim_zero_path (f : D 1 ℝ) : Function.leftLim f 0 = f 0 :=
  leftLim_eq_of_isBot (fun b : I => b.2.1)

private lemma stack_pathInf_le_leftLim {r s : I} (hrs : r < s) :
    pathInf f r s ≤ Function.leftLim f s := by
  have hs : (0 : I) < s := lt_of_le_of_lt bot_le hrs
  have hnebot : NeBot (𝓝[<] s) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
      (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨(0 : I), hs⟩))]
    exact Set.mem_Iic.mpr le_rfl
  let _ := hnebot
  apply ge_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim s)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrs)]
    with u hus hru
  exact stack_pathInf_le ⟨hru.le, hus.le⟩

private lemma regular_excursion_isLoopExcursion (hf : RegularExcursion f) :
    BGW.Looptrees.IsLoopExcursion f := by
  refine ⟨hf.zero, hf.one, ?_, hf.leftLim_le⟩
  intro t
  have h := hf.apply_zero_le t
  simpa [hf.zero] using h

private lemma stack_pathInf_zero_of_regular (hf : RegularExcursion f) (t : I) :
    pathInf f 0 t = 0 := by
  apply le_antisymm
  · have h := stack_pathInf_le (f := f) (s := (0 : I)) (t := t) (u := (0 : I))
      ⟨le_rfl, bot_le⟩
    simpa [hf.zero] using h
  · apply stack_le_pathInf bot_le
    intro u _
    have h := hf.apply_zero_le u
    simpa [hf.zero] using h

private lemma stack_pathInf_nonneg_of_regular (hf : RegularExcursion f) {s t : I} (hst : s ≤ t) :
    0 ≤ pathInf f s t := by
  apply stack_le_pathInf hst
  intro u _
  have h := hf.apply_zero_le u
  simpa [hf.zero] using h

private lemma stack_residual_nonneg (hf : NoNegJump f) (r t : I) : 0 ≤ residual f r t := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · exact sub_nonneg.mpr hprec.2
    · subst r
      rw [stack_pathInf_self]
      exact sub_nonneg.mpr (hf t)
  · exact le_rfl

private lemma stack_residual_le_jump (hf : NoNegJump f) (r t : I) :
    residual f r t ≤ f r - Function.leftLim f r := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · have hle : pathInf f r t ≤ f r := stack_pathInf_le ⟨le_rfl, hprec.1.le⟩
      linarith
    · subst r
      rw [stack_pathInf_self]
  · exact sub_nonneg.mpr (hf r)

private lemma stack_residual_mem_Icc (hf : NoNegJump f) (r t : I) :
    residual f r t ∈ Icc 0 (f r - Function.leftLim f r) :=
  ⟨stack_residual_nonneg hf r t, stack_residual_le_jump hf r t⟩

private lemma stack_residual_eq_zero_of_lt {r t : I} (htr : t < r) :
    residual f r t = 0 := by
  unfold residual
  have hprec : ¬ Prec f r t := fun h => (not_lt_of_gt htr) h.1
  have hne : r ≠ t := htr.ne'
  rw [ite_eq_right (by simp [hprec, hne])]

private lemma stack_residual_self (f : D 1 ℝ) (r : I) :
    residual f r r = f r - Function.leftLim f r := by
  unfold residual
  rw [ite_eq_left (Or.inr rfl), stack_pathInf_self]

private lemma stack_residual_eq_posPart (hf : NoNegJump f) {r t : I} (hrt : r ≤ t) :
    residual f r t = max (pathInf f r t - Function.leftLim f r) 0 := by
  unfold residual
  by_cases hprec : Prec f r t
  · rw [ite_eq_left (Or.inl hprec), max_eq_left (sub_nonneg.mpr hprec.2)]
  · by_cases hreq : r = t
    · subst r
      rw [ite_eq_left (Or.inr rfl), stack_pathInf_self, max_eq_left (sub_nonneg.mpr (hf t))]
    · have hlt : r < t := lt_of_le_of_ne hrt hreq
      rw [ite_eq_right (by simp [hprec, hreq])]
      have hnotle : ¬ Function.leftLim f r ≤ pathInf f r t := fun hle => hprec ⟨hlt, hle⟩
      have hlt' : pathInf f r t < Function.leftLim f r := lt_of_not_ge hnotle
      rw [max_eq_right (sub_nonpos.mpr hlt'.le)]

private lemma stack_residual_eq_of_lt_prec (hf : NoNegJump f) {r s u : I}
    (hrs : r < s) (hsu : Prec f s u) : residual f r s = residual f r u := by
  have hsplit := stack_pathInf_split (f := f) (q := r) (s := s) (t := u) hrs.le hsu.1.le
  have hle : pathInf f r s ≤ Function.leftLim f s := stack_pathInf_le_leftLim hrs
  have hmin : pathInf f r u = pathInf f r s := by
    rw [hsplit, min_eq_left (hle.trans hsu.2)]
  rw [stack_residual_eq_posPart hf hrs.le,
    stack_residual_eq_posPart hf (hrs.le.trans hsu.1.le), hmin]

private lemma stack_leftLim_ge_of_prec {s r u : I} (hsu : Prec f s u) (hsr : s < r)
    (hru : r ≤ u) : Function.leftLim f s ≤ Function.leftLim f r := by
  have h1 : pathInf f s u ≤ pathInf f s r :=
    stack_pathInf_antitone_right hsr.le hru
  have h2 : pathInf f s r ≤ Function.leftLim f r := stack_pathInf_le_leftLim hsr
  exact hsu.2.trans (h1.trans h2)

private lemma stack_residual_antitone_of_le (hf : NoNegJump f) {r u v : I} (hru : r ≤ u)
    (huv : u ≤ v) : residual f r v ≤ residual f r u := by
  have hsplit := stack_pathInf_split (f := f) (q := r) (s := u) (t := v) hru huv
  have hmin : pathInf f r v ≤ pathInf f r u := by
    rw [hsplit]
    exact min_le_left _ _
  rw [stack_residual_eq_posPart hf (hru.trans huv), stack_residual_eq_posPart hf hru]
  exact max_le_max_right 0 (sub_le_sub_right hmin _)


private lemma stack_pathInf_attained (hf : RegularExcursion f) {s t : I} (hst : s ≤ t) :
    ∃ v ∈ Icc s t, f v = pathInf f s t := by
  let m := pathInf f s t
  let S := f '' Icc s t
  have hne : S.Nonempty := stack_pathImage_nonempty hst
  have hbdd : BddBelow S := stack_pathImage_bddBelow s t
  have hseq : ∀ n : ℕ, ∃ v ∈ Icc s t, f v < m + 1 / (n + 1 : ℝ) := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hlt : sInf S < m + 1 / (n + 1 : ℝ) := by
      have h1 : sInf S < sInf S + 1 / (n + 1 : ℝ) := lt_add_of_pos_right _ hpos
      have hm : m = sInf S := rfl
      rw [hm]
      exact h1
    obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (s := S) hne hlt
    exact ⟨v, hv, hy⟩
  choose v hvmem hvlt using hseq
  obtain ⟨v0, hv0mem, φ, hφmono, hφtend⟩ :=
    (isCompact_Icc : IsCompact (Icc s t)).tendsto_subseq (fun n => hvmem n)
  have hφatTop : Tendsto φ atTop atTop := hφmono.tendsto_atTop
  have hv_tend : Tendsto (fun n => f (v (φ n))) atTop (𝓝 m) := by
    have hup : Tendsto (fun n => m + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 m) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := h0.comp hφatTop
      simpa using (tendsto_const_nhds (x := m)).add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := m)) hup
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
    · exact csInf_le hbdd ⟨v (φ n), hvmem (φ n), rfl⟩
    · have h := (hvlt (φ n)).le
      simpa [Nat.cast_add, Nat.cast_one] using h
  have hv0_tend : Tendsto (fun n => v (φ n)) atTop (𝓝 v0) := hφtend
  obtain ⟨g, hgcases⟩ := Nat.exists_subseq_of_forall_mem_union (fun n => v (φ n))
    (fun n => by
      rcases lt_or_ge (v (φ n)) v0 with h | h
      · exact Or.inl (Set.mem_Iio.mpr h)
      · exact Or.inr (Set.mem_Ici.mpr h))
  have hgatTop : Tendsto g atTop atTop := g.strictMono.tendsto_atTop
  have hw_tend : Tendsto (fun n => v (φ (g n))) atTop (𝓝 v0) := hv0_tend.comp hgatTop
  have hfw_tend : Tendsto (fun n => f (v (φ (g n)))) atTop (𝓝 m) := hv_tend.comp hgatTop
  have hfv0 : f v0 = m := by
    rcases hgcases with hbelow | habove
    · have hbelow' : ∀ n, v (φ (g n)) < v0 := fun n => Set.mem_Iio.mp (hbelow n)
      have hsv0 : s < v0 := lt_of_le_of_lt (hvmem (φ (g 0))).1 (hbelow' 0)
      have hwithin : Tendsto (fun n => v (φ (g n))) atTop (𝓝[<] v0) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hw_tend, Eventually.of_forall hbelow'⟩
      have hl : Tendsto (fun n => f (v (φ (g n)))) atTop (𝓝 (Function.leftLim f v0)) :=
        ((isCadlag f).tendsto_nhdsLT_leftLim v0).comp hwithin
      have hleft_eq : Function.leftLim f v0 = m := tendsto_nhds_unique hl hfw_tend
      have hle : Function.leftLim f v0 ≤ f v0 := hf.leftLim_le v0
      have heq : Function.leftLim f v0 = f v0 := by
        by_contra hne'
        have hlt : Function.leftLim f v0 < f v0 := lt_of_le_of_ne hle hne'
        obtain ⟨q, hsq, hqv0, hfq⟩ := hf.exists_lt_before v0 hlt s hsv0
        have hle_m : m ≤ f q := by
          have hmem : q ∈ Icc s t := ⟨hsq.le, hqv0.le.trans hv0mem.2⟩
          exact stack_pathInf_le hmem
        linarith
      linarith
    · have habove' : ∀ n, v0 ≤ v (φ (g n)) := fun n => Set.mem_Ici.mp (habove n)
      have hwithin : Tendsto (fun n => v (φ (g n))) atTop (𝓝[Ici v0] v0) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hw_tend, Eventually.of_forall habove'⟩
      have hc : ContinuousWithinAt f (Ici v0) v0 :=
        continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag f).isRightContinuous v0)
      have hr : Tendsto (fun n => f (v (φ (g n)))) atTop (𝓝 (f v0)) := hc.tendsto.comp hwithin
      exact tendsto_nhds_unique hr hfw_tend
  exact ⟨v0, hv0mem, hfv0⟩

private lemma stack_residual_lt_jump_of_pos_after (hf : RegularExcursion f) {r u : I}
    (hru : r < u) (hpos : 0 < residual f r u) :
    residual f r u < f r - Function.leftLim f r := by
  have hno : NoNegJump f := hf.leftLim_le
  have hjump : Function.leftLim f r < f r := by
    have hle := stack_residual_le_jump hno r u
    linarith
  obtain ⟨q, hrq, hqu, hfq⟩ := hf.exists_lt_after r hjump u hru
  have hpath : pathInf f r u ≤ f q := stack_pathInf_le ⟨hrq.le, hqu.le⟩
  rw [stack_residual_eq_posPart hno hru.le]
  apply max_lt
  · linarith
  · exact sub_pos.mpr hjump

private lemma stack_cycleDist_eq_self_of_le_of_lt_jump (_hf : NoNegJump f) (r : I) {a b : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a < f r - Function.leftLim f r)
    (hzero : cycleDist f r a b = 0) : a = b := by
  unfold cycleDist at hzero
  have hdiff : 0 ≤ a - b := sub_nonneg.mpr hba
  have hdiff_abs : |a - b| = a - b := abs_of_nonneg hdiff
  rw [hdiff_abs] at hzero
  by_cases hle : a - b ≤ f r - Function.leftLim f r - (a - b)
  · rw [min_eq_left hle] at hzero
    linarith
  · rw [min_eq_right (le_of_not_ge hle)] at hzero
    have hdelta : a - b = f r - Function.leftLim f r := by linarith
    linarith


private lemma stack_residual_truncate (hf : NoNegJump f) {r x y : I} (hrx : r ≤ x) (hxy : x ≤ y) :
    residual f r y = min (residual f r x) (max (pathInf f x y - Function.leftLim f r) 0) := by
  have hsplit := stack_pathInf_split (f := f) (q := r) (s := x) (t := y) hrx hxy
  rw [stack_residual_eq_posPart hf (hrx.trans hxy), stack_residual_eq_posPart hf hrx, hsplit]
  have hmax : max (min (pathInf f r x) (pathInf f x y) - Function.leftLim f r) 0 =
      min (max (pathInf f r x - Function.leftLim f r) 0)
        (max (pathInf f x y - Function.leftLim f r) 0) := by
    let a := pathInf f r x
    let b := pathInf f x y
    let l := Function.leftLim f r
    have hmin_sub : min a b - l = min (a - l) (b - l) := by
      rw [sub_eq_add_neg a, sub_eq_add_neg b, sub_eq_add_neg (min a b)]
      rw [← min_add_add_right]
    rw [show min (pathInf f r x) (pathInf f x y) - Function.leftLim f r =
      min (pathInf f r x - Function.leftLim f r) (pathInf f x y - Function.leftLim f r) from hmin_sub]
    exact max_min_distrib_right _ _ _
  rw [hmax]


private lemma stack_cycleDist_nonneg (hf : NoNegJump f) (r s t : I) :
    0 ≤ cycleDist f r (residual f r s) (residual f r t) := by
  have hs := stack_residual_mem_Icc hf r s
  have ht := stack_residual_mem_Icc hf r t
  unfold cycleDist
  apply le_min (abs_nonneg _)
  rw [sub_nonneg]
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

private lemma stack_cycleDist_le_abs (f : D 1 ℝ) (r : I) (a b : ℝ) :
    cycleDist f r a b ≤ |a - b| := by
  unfold cycleDist
  exact min_le_left _ _

private lemma stack_cycleDist_comm (f : D 1 ℝ) (r : I) (a b : ℝ) :
    cycleDist f r a b = cycleDist f r b a := by
  unfold cycleDist
  rw [abs_sub_comm]

private lemma stack_cycleDist_self (hf : NoNegJump f) (r s : I) :
    cycleDist f r (residual f r s) (residual f r s) = 0 := by
  unfold cycleDist
  rw [sub_self, abs_zero, sub_zero]
  exact min_eq_left (sub_nonneg.mpr (hf r))

private lemma stack_cycleDist_zero_zero (hf : NoNegJump f) (r : I) :
    cycleDist f r 0 0 = 0 := by
  unfold cycleDist
  rw [sub_self, abs_zero, sub_zero]
  exact min_eq_left (sub_nonneg.mpr (hf r))

private lemma stack_cycleDist_zero_delta (hf : NoNegJump f) (r : I) :
    cycleDist f r 0 (f r - Function.leftLim f r) = 0 := by
  have hΔ : 0 ≤ f r - Function.leftLim f r := sub_nonneg.mpr (hf r)
  unfold cycleDist
  rw [zero_sub, abs_neg, abs_of_nonneg hΔ, sub_self]
  exact min_eq_right hΔ

private lemma stack_cycleDist_delta_eq_zero (hf : NoNegJump f) (r : I) {b : ℝ}
    (hb : b ∈ Icc 0 (f r - Function.leftLim f r)) :
    cycleDist f r (f r - Function.leftLim f r) b = cycleDist f r 0 b := by
  let Δ := f r - Function.leftLim f r
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hf r)
  have h1 : |Δ - b| = Δ - b := abs_of_nonneg (sub_nonneg.mpr hb.2)
  have h2 : |(0 : ℝ) - b| = b := by
    rw [zero_sub, abs_neg, abs_of_nonneg hb.1]
  unfold cycleDist
  change min |Δ - b| (Δ - |Δ - b|) = min |(0 : ℝ) - b| (Δ - |(0 : ℝ) - b|)
  rw [h1, h2]
  have hcomp : Δ - (Δ - b) = b := by ring
  rw [hcomp, min_comm]

private lemma stack_summable_cycle (hf : NoNegJump f) (s t : I) :
    Summable fun r : I => cycleDist f r (residual f r s) (residual f r t) := by
  have habs : Summable (fun r : I => |residual f r s - residual f r t|) :=
    ((NoNegJump.summable_residual hf s).sub (NoNegJump.summable_residual hf t)).abs
  exact habs.of_nonneg_of_le
    (fun r => stack_cycleDist_nonneg hf r s t)
    (fun r => stack_cycleDist_le_abs f r _ _)

private lemma stack_summable_abs (hf : NoNegJump f) (s t : I) :
    Summable fun r : I => |residual f r s - residual f r t| :=
  ((NoNegJump.summable_residual hf s).sub (NoNegJump.summable_residual hf t)).abs

private lemma stack_summable_indicator_le {g : I → ℝ} (hg : Summable g)
    {p : I → Prop} [DecidablePred p] (h0 : ∀ r, 0 ≤ g r) :
    Summable fun r : I => if p r then g r else 0 := by
  apply hg.of_nonneg_of_le
  · intro r
    split_ifs <;> simp [h0]
  · intro r
    split_ifs <;> simp [h0]

private lemma stack_tsum_le_tsum_of_nonneg_le {g h : I → ℝ} (hg : Summable g) (hh : Summable h)
    (hle : ∀ r, g r ≤ h r) : (∑' r : I, g r) ≤ ∑' r : I, h r := by
  have hdiff : Summable fun r : I => h r - g r := hh.sub hg
  have hnonneg : ∀ r : I, 0 ≤ h r - g r := fun r => sub_nonneg.mpr (hle r)
  have hzero : 0 ≤ ∑' r : I, (h r - g r) := tsum_nonneg hnonneg
  have hsub := hh.tsum_sub hg
  linarith

private lemma stack_continuousPartDist_nonneg (f : D 1 ℝ) (s t : I) :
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

private lemma stack_looptreeDist_nonneg (hf : RegularExcursion f) (s t : I) :
    0 ≤ looptreeDist 1 f s t := by
  rw [← NoNegJump.pathLoopDist_eq_looptreeDist hf.leftLim_le hf.apply_zero_le 1 s t]
  unfold pathLoopDist
  have hcyc : 0 ≤ ∑' r : I, cycleDist f r (residual f r s) (residual f r t) :=
    tsum_nonneg fun r => stack_cycleDist_nonneg hf.leftLim_le r s t
  have hcd := stack_continuousPartDist_nonneg f s t
  linarith

private lemma stack_looptreeDist_self (hf : RegularExcursion f) (s : I) :
    looptreeDist 1 f s s = 0 := by
  rw [← NoNegJump.pathLoopDist_eq_looptreeDist hf.leftLim_le hf.apply_zero_le 1 s s]
  unfold pathLoopDist
  have hcyc : ∀ r : I, cycleDist f r (residual f r s) (residual f r s) = 0 :=
    fun r => stack_cycleDist_self hf.leftLim_le r s
  have hsum : (∑' r : I, cycleDist f r (residual f r s) (residual f r s)) = 0 := by
    rw [tsum_congr hcyc]
    simp
  have hcd : continuousPartDist f s s = 0 := by
    unfold continuousPartDist
    have himg : continuousPart f '' uIcc s s = {continuousPart f s} := by
      rw [uIcc_self]
      ext y
      simp
    rw [himg, csInf_singleton]
    ring
  rw [hsum, hcd]
  ring

private lemma stack_pathLoopDist_eq_of_looptreeDist (hf : RegularExcursion f) (s t : I) :
    pathLoopDist 1 f s t = looptreeDist 1 f s t :=
  NoNegJump.pathLoopDist_eq_looptreeDist hf.leftLim_le hf.apply_zero_le 1 s t

private lemma stack_infRange_subset_Icc (hf : RegularExcursion f) (t : I) :
    infRange f t ⊆ Icc 0 (f t) := by
  rintro y ⟨s, hs, rfl⟩
  exact ⟨stack_pathInf_nonneg_of_regular hf hs,
    stack_pathInf_le ⟨hs, le_rfl⟩⟩

private lemma stack_infRange_finite (hf : RegularExcursion f) (t : I) :
    volume (infRange f t) ≠ ∞ := by
  apply measure_ne_top_of_subset (stack_infRange_subset_Icc hf t)
  simp [Real.volume_Icc]

private def stackContBelow (f : D 1 ℝ) (t : I) (x : ℝ) : ℝ :=
  volume.real (infRange f t ∩ Iic x)

private lemma stackContBelow_nonneg (f : D 1 ℝ) (t : I) (x : ℝ) :
    0 ≤ stackContBelow f t x :=
  measureReal_nonneg

private lemma stackContBelow_le_continuousPart (hf : RegularExcursion f) (t : I) (x : ℝ) :
    stackContBelow f t x ≤ continuousPart f t := by
  change volume.real (infRange f t ∩ Iic x) ≤ volume.real (infRange f t)
  exact measureReal_mono inter_subset_left (stack_infRange_finite hf t)

private lemma stack_volume_eq_of_subset_union_null {R S T : Set ℝ}
    (hfin : volume R ≠ ∞) (hSR : S ⊆ R) (hR : R ⊆ S ∪ T) (hT : volume T = 0) :
    volume.real S = volume.real R := by
  apply le_antisymm
  · exact measureReal_mono hSR hfin
  · have hSfin : volume S ≠ ∞ := measure_ne_top_of_subset hSR hfin
    have hTfin : volume T ≠ ∞ := by
      rw [hT]
      simp
    have hUTfin : volume (S ∪ T) ≠ ∞ := by
      have hle := measure_union_le S T (μ := volume)
      have hsum : volume S + volume T ≠ ∞ := by
        simp [hSfin, hTfin]
      exact ne_top_of_le_ne_top hsum hle
    have h1 : volume.real R ≤ volume.real (S ∪ T) := measureReal_mono hR hUTfin
    have h2 : volume.real (S ∪ T) ≤ volume.real S + volume.real T :=
      measureReal_union_le S T
    have hTr : volume.real T = 0 := by
      simp [Measure.real, hT]
    linarith

private lemma stack_volume_inter_Iic_eq_inter_Iio_self {R : Set ℝ} (hfin : volume R ≠ ∞)
    (m : ℝ) : volume.real (R ∩ Iic m) = volume.real (R ∩ Iio m) := by
  let R0 : Set ℝ := R ∩ Iic m
  have hR0fin : volume R0 ≠ ∞ := measure_ne_top_of_subset inter_subset_left hfin
  have hSR : R ∩ Iio m ⊆ R0 := by
    rintro y ⟨hyR, hym⟩
    exact ⟨hyR, hym.le⟩
  have hcover : R0 ⊆ (R ∩ Iio m) ∪ ({m} : Set ℝ) := by
    rintro y ⟨hyR, hym⟩
    rcases lt_or_eq_of_le hym with hlt | heq
    · exact Or.inl ⟨hyR, hlt⟩
    · exact Or.inr heq
  have hT : volume ({m} : Set ℝ) = 0 := by simp
  symm
  exact stack_volume_eq_of_subset_union_null hR0fin hSR hcover hT

private lemma stack_volume_inter_Iic_eq_inter_Iio {R₁ R₂ : Set ℝ} {m : ℝ}
    (hfin : volume R₂ ≠ ∞) (hm : m ∈ R₂) (hEq : R₁ ∩ Iio m = R₂ ∩ Iio m) :
    volume.real (R₂ ∩ Iic m) = volume.real (R₁ ∩ Iio m) := by
  have hIic_eq : R₂ ∩ Iic m = (R₂ ∩ Iio m) ∪ {m} := by
    ext z
    simp only [mem_inter_iff, mem_Iic, mem_union, mem_Iio, mem_singleton_iff]
    constructor
    · rintro ⟨hzR, hzm⟩
      rcases lt_or_eq_of_le hzm with hlt | heq
      · exact Or.inl ⟨hzR, hlt⟩
      · exact Or.inr heq
    · rintro (⟨hzR, hlt⟩ | rfl)
      · exact ⟨hzR, hlt.le⟩
      · exact ⟨hm, le_rfl⟩
  have hdisj : Disjoint (R₂ ∩ Iio m) ({m} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hzm : z = m := hz2
    rw [hzm] at hz1
    exact lt_irrefl m hz1.2
  have h1fin : volume (R₂ ∩ Iio m) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hfin
  have h2fin : volume ({m} : Set ℝ) ≠ ∞ := by simp
  have hadd := measureReal_union hdisj (measurableSet_singleton m) h1fin h2fin
  rw [hIic_eq, hadd]
  have hsing : volume.real ({m} : Set ℝ) = 0 := by
    simp [Measure.real]
  rw [hsing, add_zero, ← hEq]

private lemma stack_infRange_below_eq (hf : RegularExcursion f) {s t : I} (hst : s ≤ t) :
    stackContBelow f t (pathInf f s t) = stackContBelow f s (pathInf f s t) := by
  let m := pathInf f s t
  have hfin_t : volume (infRange f t) ≠ ∞ := stack_infRange_finite hf t
  have hfin_s : volume (infRange f s) ≠ ∞ := stack_infRange_finite hf s
  have hEq : infRange f s ∩ Iio m = infRange f t ∩ Iio m :=
    infRange_inter_Iio_pathInf (regular_excursion_isLoopExcursion hf) hst
  unfold stackContBelow
  calc
    volume.real (infRange f t ∩ Iic m) =
        volume.real (infRange f t ∩ Iio m) :=
      stack_volume_inter_Iic_eq_inter_Iio_self hfin_t m
    _ = volume.real (infRange f s ∩ Iio m) := by rw [hEq]
    _ = volume.real (infRange f s ∩ Iic m) :=
      (stack_volume_inter_Iic_eq_inter_Iio_self hfin_s m).symm

private lemma stack_contBelow_eq_continuousPart_of_prec (hf : RegularExcursion f) {s u : I}
    (hsu : Prec f s u) :
    stackContBelow f u (pathInf f s u) = continuousPart f s := by
  let m := pathInf f s u
  have hfin_u : volume (infRange f u) ≠ ∞ := stack_infRange_finite hf u
  have hm : m ∈ infRange f u := ⟨s, hsu.1.le, rfl⟩
  have hEq : infRange f s ∩ Iio m = infRange f u ∩ Iio m :=
    infRange_inter_Iio_pathInf (regular_excursion_isLoopExcursion hf) hsu.1.le
  have h1 : volume.real (infRange f u ∩ Iic m) = volume.real (infRange f s ∩ Iio m) :=
    stack_volume_inter_Iic_eq_inter_Iio hfin_u hm hEq
  have hfin_s : volume (infRange f s) ≠ ∞ := stack_infRange_finite hf s
  have hSR : infRange f s ∩ Iio m ⊆ infRange f s := inter_subset_left
  have hcover : infRange f s ⊆ (infRange f s ∩ Iio m) ∪ ({m, f s} : Set ℝ) := by
    rintro y ⟨r, hr, rfl⟩
    rcases lt_or_eq_of_le hr with hlt | heq
    · have hle : pathInf f r s ≤ Function.leftLim f s := stack_pathInf_le_leftLim hlt
      have hle' : Function.leftLim f s ≤ m := hsu.2
      have hle'' : pathInf f r s ≤ m := hle.trans hle'
      rcases lt_or_eq_of_le hle'' with hltm | heqm
      · exact Or.inl ⟨⟨r, hr, rfl⟩, hltm⟩
      · exact Or.inr (by simp [heqm])
    · have hrs : r = s := Subtype.ext heq
      subst r
      exact Or.inr (by simp [stack_pathInf_self])
  have hpair : ({m, f s} : Set ℝ) ⊆ ({m} : Set ℝ) ∪ {f s} := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hT : volume ({m, f s} : Set ℝ) = 0 :=
    measure_mono_null hpair (measure_union_null Real.volume_singleton Real.volume_singleton)
  have h2 : volume.real (infRange f s ∩ Iio m) = volume.real (infRange f s) :=
    stack_volume_eq_of_subset_union_null hfin_s hSR hcover hT
  unfold stackContBelow
  change volume.real (infRange f u ∩ Iic m) = continuousPart f s
  rw [h1]
  change volume.real (infRange f s ∩ Iio m) = volume.real (infRange f s)
  exact h2

private lemma stack_continuousPartDist_eq_sub_of_prec (hf : RegularExcursion f) {s u : I}
    (hsu : Prec f s u) :
    continuousPartDist f s u = continuousPart f u - continuousPart f s := by
  unfold continuousPartDist
  rw [uIcc_of_le hsu.1.le]
  have hsinf := sInf_continuousPart (regular_excursion_isLoopExcursion hf) hsu.1.le
  rw [hsinf]
  change continuousPart f s + continuousPart f u -
      2 * stackContBelow f u (pathInf f s u) = continuousPart f u - continuousPart f s
  rw [stack_contBelow_eq_continuousPart_of_prec hf hsu]
  ring


private lemma stack_residual_sum_eq_delta_add_prefix (hf : RegularExcursion f) (s : I) :
    (∑' r : I, residual f r s) = (f s - Function.leftLim f s) +
      ∑' r : I, if r < s then residual f r s else 0 := by
  have hno : NoNegJump f := hf.leftLim_le
  have hR := NoNegJump.summable_residual hno s
  have hRest : Summable fun r : I => if r = s then (0 : ℝ) else residual f r s :=
    hR.of_nonneg_of_le
      (fun r => by split_ifs <;> simp [stack_residual_nonneg hno r s])
      (fun r => by split_ifs <;> simp [stack_residual_nonneg hno r s])
  have hEq : (fun r : I => if r = s then (0 : ℝ) else residual f r s) =
      (fun r : I => if r < s then residual f r s else 0) := by
    funext r
    by_cases hrs : r = s
    · subst r
      simp
    · simp only [hrs, ↓reduceIte]
      rcases lt_or_gt_of_ne hrs with hlt | hgt
      · simp only [hlt, ↓reduceIte]
      · simp only [not_lt.mpr hgt.le, ↓reduceIte, stack_residual_eq_zero_of_lt hgt]
  calc
    (∑' r : I, residual f r s) =
        residual f s s + ∑' r : I, if r = s then (0 : ℝ) else residual f r s :=
      hR.tsum_eq_add_tsum_ite s
    _ = (f s - Function.leftLim f s) +
        ∑' r : I, if r < s then residual f r s else 0 := by
      rw [stack_residual_self, hEq]

private lemma stack_leftLim_eq_continuousPart_add_prefix (hf : RegularExcursion f) (s : I) :
    Function.leftLim f s = continuousPart f s +
      ∑' r : I, if r < s then residual f r s else 0 := by
  have hno : NoNegJump f := hf.leftLim_le
  have hsum := stack_residual_sum_eq_delta_add_prefix hf s
  have hC := NoNegJump.continuousPart_add_tsum_residual hno s
  rw [stack_pathInf_zero_of_regular hf s, sub_zero] at hC
  linarith

private lemma stack_leftLim_eq_continuousPart_add_prefix_prec (hf : RegularExcursion f)
    {s u : I} (hsu : Prec f s u) :
    Function.leftLim f s = continuousPart f s +
      ∑' r : I, if r < s then residual f r u else 0 := by
  rw [stack_leftLim_eq_continuousPart_add_prefix hf s]
  congr 1
  apply tsum_congr
  intro r
  by_cases hrs : r < s
  · simp only [hrs, ↓reduceIte]
    exact stack_residual_eq_of_lt_prec hf.leftLim_le hrs hsu
  · simp only [hrs, ↓reduceIte]

private lemma stack_abs_sum_eq_residual_sums (hf : RegularExcursion f) {s t : I} (hst : s ≤ t) :
    (∑' r : I, |residual f r s - residual f r t|) =
      (∑' r : I, residual f r s) + (∑' r : I, residual f r t) -
        2 * (∑' r : I, if r ≤ s then residual f r t else 0) := by
  have hno : NoNegJump f := hf.leftLim_le
  let Ru : I → ℝ := fun r => residual f r s
  let Rv : I → ℝ := fun r => residual f r t
  let ind : I → ℝ := fun r => if r ≤ s then Rv r else 0
  have hAbs : Summable fun r : I => |Ru r - Rv r| := stack_summable_abs hno s t
  have hSu : Summable Ru := NoNegJump.summable_residual hno s
  have hSv : Summable Rv := NoNegJump.summable_residual hno t
  have hI : Summable ind := stack_summable_indicator_le hSv (p := fun r : I => r ≤ s)
    (fun r => stack_residual_nonneg hno r t)
  have hA1 : Summable fun r : I => |Ru r - Rv r| - Ru r := hAbs.sub hSu
  have hA2 : Summable fun r : I => |Ru r - Rv r| - Ru r - Rv r := hA1.sub hSv
  have hA3 : Summable fun r : I => |Ru r - Rv r| - Ru r - Rv r + 2 * ind r :=
    hA2.add (hI.mul_left 2)
  have hpoint : (fun r : I => |Ru r - Rv r| - Ru r - Rv r + 2 * ind r) = fun _ => 0 := by
    funext r
    by_cases hrs : r ≤ s
    · have hle : Rv r ≤ Ru r := stack_residual_antitone_of_le hno hrs hst
      have habs : |Ru r - Rv r| = Ru r - Rv r := abs_of_nonneg (sub_nonneg.mpr hle)
      have hind : ind r = Rv r := by simp [ind, hrs]
      rw [habs, hind]
      ring
    · have hsr : s < r := lt_of_not_ge hrs
      have hzero : Ru r = 0 := stack_residual_eq_zero_of_lt hsr
      have hind : ind r = 0 := by simp [ind, hrs]
      have habs : |Rv r| = Rv r := abs_of_nonneg (stack_residual_nonneg hno r t)
      rw [hzero, hind, zero_sub, abs_neg, habs]
      ring
  have hG : (∑' r : I, (|Ru r - Rv r| - Ru r - Rv r + 2 * ind r)) = 0 := by
    rw [hpoint]
    simp
  have ht1 := hA1.tsum_sub hSv
  have ht0 := hAbs.tsum_sub hSu
  have ht2 := hA2.tsum_add (hI.mul_left 2)
  have hmul : (∑' r : I, 2 * ind r) = 2 * (∑' r : I, ind r) := tsum_mul_left
  have hsum : (∑' r : I, |Ru r - Rv r|) - (∑' r : I, Ru r) - (∑' r : I, Rv r) + 2 * (∑' r : I, ind r) = 0 := by
    rw [← hmul, ← ht0, ← ht1, ← ht2]
    exact hG
  linarith

private lemma stack_continuousPartDist_add_tsum_formula (hf : RegularExcursion f) {s t : I}
    (hst : s ≤ t) :
    continuousPartDist f s t + ∑' r : I, |residual f r s - residual f r t| =
      f s + f t - 2 * pathInf f s t := by
  have hraw := NoNegJump.continuousPartDist_add_tsum hf.leftLim_le hst
  have h0 := stack_pathInf_zero_of_regular hf s
  have hm := stack_pathInf_nonneg_of_regular hf hst
  rw [h0, max_eq_right hm] at hraw
  rw [hraw]
  ring


private lemma stack_pathInf_eq_contBelow_add_sum_le (hf : RegularExcursion f) {s t : I}
    (hst : s ≤ t) :
    pathInf f s t = stackContBelow f t (pathInf f s t) +
      ∑' r : I, if r ≤ s then residual f r t else 0 := by
  have hno : NoNegJump f := hf.leftLim_le
  let m := pathInf f s t
  let Ss := ∑' r : I, residual f r s
  let St := ∑' r : I, residual f r t
  let X := ∑' r : I, if r ≤ s then residual f r t else 0
  let A := stackContBelow f t m
  have hAbs := stack_abs_sum_eq_residual_sums hf hst
  have hCs : continuousPart f s + Ss = f s := by
    have h := NoNegJump.continuousPart_add_tsum_residual hno s
    rw [stack_pathInf_zero_of_regular hf s, sub_zero] at h
    exact h
  have hCt : continuousPart f t + St = f t := by
    have h := NoNegJump.continuousPart_add_tsum_residual hno t
    rw [stack_pathInf_zero_of_regular hf t, sub_zero] at h
    exact h
  have hcd : continuousPartDist f s t = continuousPart f s + continuousPart f t - 2 * A := by
    unfold continuousPartDist
    rw [uIcc_of_le hst]
    have hsinf := sInf_continuousPart (regular_excursion_isLoopExcursion hf) hst
    rw [hsinf]
    rfl
  have hform := stack_continuousPartDist_add_tsum_formula hf hst
  have hAbs' : (∑' r : I, |residual f r s - residual f r t|) = Ss + St - 2 * X := hAbs
  change m = A + X
  linarith


private lemma stack_continuousPartDist_formula_of_le (hf : RegularExcursion f) {s t : I}
    (hst : s ≤ t) :
    continuousPartDist f s t =
      f s + f t - 2 * pathInf f s t -
        ∑' r : I, |residual f r s - residual f r t| := by
  have h := stack_continuousPartDist_add_tsum_formula hf hst
  linarith

private lemma stack_abs_add_of_lt_prec (hf : RegularExcursion f) {v s u : I} (hvs : v < s)
    (hsu : Prec f s u) :
    (∑' r : I, |residual f r v - residual f r s|) +
        (∑' r : I, |residual f r s - residual f r u|) =
      (∑' r : I, |residual f r v - residual f r u|) +
        2 * ((f s - Function.leftLim f s) - (pathInf f s u - Function.leftLim f s)) := by
  have hno : NoNegJump f := hf.leftLim_le
  let Rv : I → ℝ := fun r => residual f r v
  let Rs : I → ℝ := fun r => residual f r s
  let Ru : I → ℝ := fun r => residual f r u
  have hvs_abs := stack_summable_abs hno v s
  have hsu_abs := stack_summable_abs hno s u
  have hvu_abs := stack_summable_abs hno v u
  let G : I → ℝ := fun r => |Rv r - Rs r| + |Rs r - Ru r| - |Rv r - Ru r|
  have hG : Summable G := (hvs_abs.add hsu_abs).sub hvu_abs
  let q : ℝ := pathInf f s u - Function.leftLim f s
  let Δ : ℝ := f s - Function.leftLim f s
  have hq : q ∈ Icc 0 Δ := by
    constructor
    · dsimp [q, Δ]
      linarith [hsu.2]
    · dsimp [q, Δ]
      have hle : pathInf f s u ≤ f s := stack_pathInf_le ⟨le_rfl, hsu.1.le⟩
      linarith
  have hpoint : G = fun r : I => if r = s then 2 * (Δ - q) else 0 := by
    funext r
    rcases lt_trichotomy r s with hrs | hrs_eq | hsr
    · have hEq : Rs r = Ru r := stack_residual_eq_of_lt_prec hno hrs hsu
      dsimp [G]
      rw [hEq]
      have hzero : |Rv r - Ru r| + |Ru r - Ru r| - |Rv r - Ru r| = 0 := by
        rw [sub_self, abs_zero, add_zero, sub_self]
      rw [hzero, ite_eq_right (ne_of_lt hrs)]
    · have hrs' : r = s := hrs_eq
      subst r
      have hRv : Rv s = 0 := stack_residual_eq_zero_of_lt hvs
      have hRs : Rs s = Δ := by dsimp [Rs, Δ]; exact stack_residual_self f s
      have hRu : Ru s = q := by
        dsimp [Ru, q]
        unfold residual
        rw [ite_eq_left (Or.inl hsu)]
      have hΔ : 0 ≤ Δ := sub_nonneg.mpr (hno s)
      have h1 : |Rv s - Rs s| = Δ := by rw [hRv, hRs, zero_sub, abs_neg, abs_of_nonneg hΔ]
      have h2 : |Rs s - Ru s| = Δ - q := by
        rw [hRs, hRu]
        exact abs_of_nonneg (sub_nonneg.mpr hq.2)
      have h3 : |Rv s - Ru s| = q := by
        rw [hRv, hRu, zero_sub, abs_neg]
        exact abs_of_nonneg hq.1
      dsimp [G]
      rw [h1, h2, h3]
      simp only [↓reduceIte]
      ring
    · have hRv : Rv r = 0 := stack_residual_eq_zero_of_lt (lt_trans hvs hsr)
      have hRs : Rs r = 0 := stack_residual_eq_zero_of_lt hsr
      have h0 : |0 - (0 : ℝ)| = 0 := by simp
      dsimp [G]
      rw [hRv, hRs, h0, zero_add, sub_self,
        ite_eq_right (ne_of_gt hsr)]
  have hGtsum : (∑' r : I, G r) = 2 * (Δ - q) := by
    rw [hpoint, tsum_ite_eq]
  have htsumG : (∑' r : I, G r) =
      (∑' r : I, |Rv r - Rs r|) + (∑' r : I, |Rs r - Ru r|) -
        (∑' r : I, |Rv r - Ru r|) := by
    dsimp [G]
    rw [(hvs_abs.add hsu_abs).tsum_sub hvu_abs, hvs_abs.tsum_add hsu_abs]
  dsimp [Rv, Rs, Ru, Δ, q] at hGtsum htsumG
  linarith


private lemma stackContBelow_mono (hf : RegularExcursion f) (t : I) {x y : ℝ} (hxy : x ≤ y) :
    stackContBelow f t x ≤ stackContBelow f t y := by
  unfold stackContBelow
  apply measureReal_mono
  · exact inter_subset_inter_right _ (Iic_subset_Iic.mpr hxy)
  · exact measure_ne_top_of_subset inter_subset_left (stack_infRange_finite hf t)

private lemma stack_samePoint_of_pathInf_eq_leftLim_end (hf : RegularExcursion f) {s u : I}
    (hsu : Prec f s u) (hP : pathInf f s u = Function.leftLim f s)
    (hfu : f u = Function.leftLim f s) : SamePoint f s u := by
  have hno : NoNegJump f := hf.leftLim_le
  by_cases hsjump : Function.leftLim f s < f s
  · right
    refine ⟨hsjump, hsu.1, hfu, ?_⟩
    intro t hst htu
    have hge : Function.leftLim f s ≤ f t := by
      rw [← hP]
      exact stack_pathInf_le ⟨hst, htu.le⟩
    have hne : f t ≠ Function.leftLim f s := by
      intro hft
      rcases eq_or_lt_of_le hst with rfl | hstlt
      · linarith
      · have hloc : IsLocalMin f t := by
          change ∀ᶠ y : I in 𝓝 t, f t ≤ f y
          refine Metric.eventually_nhds_iff.mpr
            ⟨min ((t : ℝ) - (s : ℝ)) ((u : ℝ) - (t : ℝ)),
              lt_min (sub_pos.mpr hstlt) (sub_pos.mpr htu), ?_⟩
          intro y hy
          have hyabs : |(y : ℝ) - (t : ℝ)| <
              min ((t : ℝ) - (s : ℝ)) ((u : ℝ) - (t : ℝ)) := by
            simpa [Real.dist_eq, Subtype.dist_eq] using hy
          have hy1 := (abs_lt.mp hyabs).1
          have hy2 := (abs_lt.mp hyabs).2
          have hys : (s : ℝ) < y := by
            have := min_le_left ((t : ℝ) - (s : ℝ)) ((u : ℝ) - (t : ℝ))
            linarith
          have hyu : (y : ℝ) < u := by
            have := min_le_right ((t : ℝ) - (s : ℝ)) ((u : ℝ) - (t : ℝ))
            linarith
          have hyge : Function.leftLim f s ≤ f y := by
            rw [← hP]
            exact stack_pathInf_le ⟨hys.le, hyu.le⟩
          linarith
        have ht1 : (t : ℝ) < 1 := lt_of_lt_of_le htu u.2.2
        exact hf.leftLim_ne_localMin s t hsjump hstlt ht1 hloc hft
    exact lt_of_le_of_ne hge (Ne.symm hne)
  · left
    have hse : Function.leftLim f s = f s := le_antisymm (hf.leftLim_le s) (not_lt.mp hsjump)
    refine ⟨?_, ?_⟩
    · rw [← hse, hfu]
    · intro t hst htu
      rw [← hse, ← hP]
      exact stack_pathInf_le ⟨hst, htu⟩

private lemma stack_looptreeDist_eq_zero_of_pathInf_eq_leftLim_end (hf : RegularExcursion f)
    {s u : I} (hsu : Prec f s u) (hP : pathInf f s u = Function.leftLim f s)
    (hfu : f u = Function.leftLim f s) : looptreeDist 1 f s u = 0 := by
  have hsame := stack_samePoint_of_pathInf_eq_leftLim_end hf hsu hP hfu
  exact (hf.looptreeDist_eq_zero_iff (a := 1) zero_lt_one hsu.1).2 hsame

private lemma stack_continuousPartDist_add_of_lt_prec (hf : RegularExcursion f)
    {v s u : I} (hvs : v < s) (hsu : Prec f s u) :
    continuousPartDist f v u = continuousPartDist f v s + continuousPartDist f s u := by
  have hsplit := stack_pathInf_split (f := f) (q := v) (s := s) (t := u) hvs.le hsu.1.le
  have hle : pathInf f v s ≤ Function.leftLim f s := stack_pathInf_le_leftLim hvs
  have hmvu : pathInf f v u = pathInf f v s := by
    rw [hsplit, min_eq_left (hle.trans hsu.2)]
  have hform_vs := stack_continuousPartDist_formula_of_le hf hvs.le
  have hform_su := stack_continuousPartDist_formula_of_le hf hsu.1.le
  have hform_vu := stack_continuousPartDist_formula_of_le hf (hvs.le.trans hsu.1.le)
  have hAbs := stack_abs_add_of_lt_prec hf hvs hsu
  rw [hmvu] at hform_vu
  linarith

/-- An ancestor `s` of `u` is on the geodesics from the times before `s` to `u`. -/
theorem RegularExcursion.looptreeDist_add_of_prec (hf : RegularExcursion f) {v s u : I} (hsu : Prec f s u)
    (hv : v ≤ s) : looptreeDist 1 f v u = looptreeDist 1 f v s + looptreeDist 1 f s u := by
  have hno : NoNegJump f := hf.leftLim_le
  rcases eq_or_lt_of_le hv with hveq | hvs
  · have hvs' : v = s := hveq
    subst v
    rw [stack_looptreeDist_self hf s, zero_add]
  · rw [← stack_pathLoopDist_eq_of_looptreeDist hf v u,
      ← stack_pathLoopDist_eq_of_looptreeDist hf v s,
      ← stack_pathLoopDist_eq_of_looptreeDist hf s u]
    unfold pathLoopDist
    have hcycle : (∑' r : I, cycleDist f r (residual f r v) (residual f r u)) =
        (∑' r : I, cycleDist f r (residual f r v) (residual f r s)) +
          (∑' r : I, cycleDist f r (residual f r s) (residual f r u)) := by
      have hpoint : ∀ r : I,
          cycleDist f r (residual f r v) (residual f r u) =
            cycleDist f r (residual f r v) (residual f r s) +
              cycleDist f r (residual f r s) (residual f r u) := by
        intro r
        rcases lt_trichotomy r s with hrs | hrs_eq | hsr
        · have hEq : residual f r s = residual f r u :=
            stack_residual_eq_of_lt_prec hno hrs hsu
          rw [← hEq, stack_cycleDist_self hno r s, add_zero]
        · have hrs' : r = s := hrs_eq
          subst r
          rw [stack_residual_eq_zero_of_lt hvs, stack_residual_self,
            stack_cycleDist_zero_delta hno s, zero_add]
          exact (stack_cycleDist_delta_eq_zero hno s (stack_residual_mem_Icc hno s u)).symm
        · have hrv : residual f r v = 0 :=
            stack_residual_eq_zero_of_lt (lt_trans hvs hsr)
          have hrs0 : residual f r s = 0 := stack_residual_eq_zero_of_lt hsr
          rw [hrv, hrs0, stack_cycleDist_zero_zero hno r, zero_add]
      rw [tsum_congr hpoint]
      exact (stack_summable_cycle hno v s).tsum_add (stack_summable_cycle hno s u)
    have hcd := stack_continuousPartDist_add_of_lt_prec hf hvs hsu
    rw [hcycle, hcd]
    ring

/-- If the path goes down to `f(s-)` between `v` and `u`, where `s` is an ancestor of `u`, then `v` is at least as far
from `u` as `s`. -/
theorem RegularExcursion.looptreeDist_le_of_pathInf_le (hf : RegularExcursion f) {v s u : I} (hsu : Prec f s u)
    (hv : pathInf f (min v u) (max v u) ≤ Function.leftLim f s) :
    looptreeDist 1 f s u ≤ looptreeDist 1 f v u := by
  have hno : NoNegJump f := hf.leftLim_le
  by_cases hvs : v ≤ s
  · rw [RegularExcursion.looptreeDist_add_of_prec hf hsu hvs]
    have hnonneg : 0 ≤ looptreeDist 1 f v s := stack_looptreeDist_nonneg hf v s
    linarith
  · have hsv : s < v := lt_of_not_ge hvs
    rcases lt_trichotomy v u with hvu | hveq | huv
    · have hcond : pathInf f v u ≤ Function.leftLim f s := by
        simpa [min_eq_left hvu.le, max_eq_right hvu.le] using hv
      have hp_su_le : pathInf f s u ≤ pathInf f v u :=
        stack_pathInf_mono_left hsv.le hvu.le
      have hP : pathInf f s u = Function.leftLim f s :=
        le_antisymm (hp_su_le.trans hcond) hsu.2
      have hP_vu : pathInf f v u = Function.leftLim f s :=
        le_antisymm hcond (hsu.2.trans hp_su_le)
      have hC_su : continuousPartDist f s u = continuousPart f u - continuousPart f s :=
        stack_continuousPartDist_eq_sub_of_prec hf hsu
      have hprec_sv : Prec f s v :=
        ⟨hsv, hsu.2.trans (stack_pathInf_antitone_right hsv.le hvu.le)⟩
      have hC_sv : continuousPartDist f s v = continuousPart f v - continuousPart f s :=
        stack_continuousPartDist_eq_sub_of_prec hf hprec_sv
      have hCvs : continuousPart f s ≤ continuousPart f v := by
        have hnonneg := stack_continuousPartDist_nonneg f s v
        linarith
      have hC_vu : continuousPartDist f v u =
          continuousPart f v + continuousPart f u - 2 * continuousPart f s := by
        unfold continuousPartDist
        rw [uIcc_of_le hvu.le]
        have hsinf := sInf_continuousPart (regular_excursion_isLoopExcursion hf) hvu.le
        rw [hsinf]
        change continuousPart f v + continuousPart f u -
          2 * stackContBelow f u (pathInf f v u) = _
        rw [hP_vu]
        rw [← hP, stack_contBelow_eq_continuousPart_of_prec hf hsu]
      have hcd_le : continuousPartDist f s u ≤ continuousPartDist f v u := by
        rw [hC_su, hC_vu]
        linarith
      have hcyc_le : ∀ r : I,
          cycleDist f r (residual f r s) (residual f r u) ≤
            cycleDist f r (residual f r v) (residual f r u) := by
        intro r
        rcases lt_trichotomy r s with hrs | hrs_eq | hsr
        · have hEq : residual f r s = residual f r u :=
            stack_residual_eq_of_lt_prec hno hrs hsu
          rw [hEq, stack_cycleDist_self hno r u]
          exact stack_cycleDist_nonneg hno r v u
        · have hrs' : r = s := hrs_eq
          subst r
          have htrunc := stack_residual_truncate hno hsv.le hvu.le
          have hmax0 : max (pathInf f v u - Function.leftLim f s) 0 = 0 := by
            apply max_eq_right
            linarith [hP_vu]
          have hRu0 : residual f s u = 0 := by
            rw [htrunc, hmax0]
            exact min_eq_right (stack_residual_nonneg hno s v)
          rw [stack_residual_self, hRu0]
          have hdelta0 : cycleDist f s (f s - Function.leftLim f s) 0 = 0 := by
            rw [stack_cycleDist_comm]
            exact stack_cycleDist_zero_delta hno s
          rw [hdelta0]
          simpa [hRu0] using stack_cycleDist_nonneg hno s v u
        · have hsr_le : s ≤ r := hsr.le
          by_cases hrv : r ≤ v
          · have hru : r ≤ u := hrv.trans hvu.le
            have hLr : Function.leftLim f s ≤ Function.leftLim f r := by
              rcases lt_or_eq_of_le hsr_le with hslt | heq
              · exact stack_leftLim_ge_of_prec hsu hslt hru
              · rw [heq]
            have htrunc := stack_residual_truncate hno hrv hvu.le
            have hmax0 : max (pathInf f v u - Function.leftLim f r) 0 = 0 := by
              apply max_eq_right
              linarith [hP_vu, hLr]
            have hRu0 : residual f r u = 0 := by
              rw [htrunc, hmax0]
              exact min_eq_right (stack_residual_nonneg hno r v)
            have hRs0 : residual f r s = 0 := stack_residual_eq_zero_of_lt hsr
            rw [hRs0, hRu0, stack_cycleDist_zero_zero hno r]
            simpa [hRu0] using stack_cycleDist_nonneg hno r v u
          · have hvr : v < r := lt_of_not_ge hrv
            have hRs0 : residual f r s = 0 := stack_residual_eq_zero_of_lt hsr
            have hRv0 : residual f r v = 0 := stack_residual_eq_zero_of_lt hvr
            rw [hRs0, hRv0]
      have hcyc_sum_le := stack_tsum_le_tsum_of_nonneg_le
        (stack_summable_cycle hno s u) (stack_summable_cycle hno v u) hcyc_le
      rw [← stack_pathLoopDist_eq_of_looptreeDist hf s u,
        ← stack_pathLoopDist_eq_of_looptreeDist hf v u]
      unfold pathLoopDist
      linarith
    · have hvu_eq : v = u := hveq
      subst v
      rw [stack_looptreeDist_self hf u]
      have hfu_le : f u ≤ Function.leftLim f s := by
        simpa [stack_pathInf_self] using hv
      have hle_fu : pathInf f s u ≤ f u := stack_pathInf_le ⟨hsu.1.le, le_rfl⟩
      have hp_le : pathInf f s u ≤ Function.leftLim f s := by
        linarith
      have hP : pathInf f s u = Function.leftLim f s := le_antisymm hp_le hsu.2
      have hfu_eq : f u = Function.leftLim f s := by
        apply le_antisymm hfu_le
        rw [← hP]
        exact hle_fu
      have hzero := stack_looptreeDist_eq_zero_of_pathInf_eq_leftLim_end hf hsu hP hfu_eq
      simp [hzero]
    · have huv_le : u ≤ v := huv.le
      have hcond : pathInf f u v ≤ Function.leftLim f s := by
        simpa [min_eq_right huv.le, max_eq_left huv.le] using hv
      let m0 := pathInf f u v
      let A := stackContBelow f v m0
      have hAeq : A = stackContBelow f u m0 := by
        dsimp [A, m0]
        exact stack_infRange_below_eq hf huv.le
      have hA_le_Cu : A ≤ continuousPart f s := by
        rw [hAeq]
        have hmono : stackContBelow f u m0 ≤ stackContBelow f u (pathInf f s u) :=
          stackContBelow_mono hf u (hcond.trans hsu.2)
        have hC := stack_contBelow_eq_continuousPart_of_prec hf hsu
        linarith
      have hA_le_Cv : A ≤ continuousPart f v := stackContBelow_le_continuousPart hf v m0
      have hC_su : continuousPartDist f s u = continuousPart f u - continuousPart f s :=
        stack_continuousPartDist_eq_sub_of_prec hf hsu
      have hC_uv : continuousPartDist f u v =
          continuousPart f u + continuousPart f v - 2 * A := by
        unfold continuousPartDist
        rw [uIcc_of_le huv_le]
        have hsinf := sInf_continuousPart (regular_excursion_isLoopExcursion hf) huv_le
        rw [hsinf]
        rfl
      have hcd_le : continuousPartDist f s u ≤ continuousPartDist f u v := by
        rw [hC_su, hC_uv]
        linarith
      have hcyc_le : ∀ r : I,
          cycleDist f r (residual f r s) (residual f r u) ≤
            cycleDist f r (residual f r u) (residual f r v) := by
        intro r
        rcases lt_trichotomy r s with hrs | hrs_eq | hsr
        · have hEq : residual f r s = residual f r u :=
            stack_residual_eq_of_lt_prec hno hrs hsu
          rw [hEq, stack_cycleDist_self hno r u]
          exact stack_cycleDist_nonneg hno r u v
        · have hrs' : r = s := hrs_eq
          subst r
          have htrunc := stack_residual_truncate hno hsu.1.le huv_le
          have hmax0 : max (pathInf f u v - Function.leftLim f s) 0 = 0 := by
            apply max_eq_right
            linarith [hcond]
          have hRv0 : residual f s v = 0 := by
            rw [htrunc, hmax0]
            exact min_eq_right (stack_residual_nonneg hno s u)
          rw [stack_residual_self, hRv0]
          rw [stack_cycleDist_delta_eq_zero hno s (stack_residual_mem_Icc hno s u)]
          rw [stack_cycleDist_comm]
        · by_cases hru : r ≤ u
          · have hLr : Function.leftLim f s ≤ Function.leftLim f r :=
              stack_leftLim_ge_of_prec hsu hsr hru
            have htrunc := stack_residual_truncate hno hru huv_le
            have hmax0 : max (pathInf f u v - Function.leftLim f r) 0 = 0 := by
              apply max_eq_right
              linarith [hcond, hLr]
            have hRv0 : residual f r v = 0 := by
              rw [htrunc, hmax0]
              exact min_eq_right (stack_residual_nonneg hno r u)
            have hRs0 : residual f r s = 0 := stack_residual_eq_zero_of_lt hsr
            rw [hRs0, hRv0, stack_cycleDist_comm f r (residual f r u) 0]
          · have hRu0 : residual f r u = 0 := stack_residual_eq_zero_of_lt (lt_of_not_ge hru)
            have hRs0 : residual f r s = 0 := stack_residual_eq_zero_of_lt hsr
            rw [hRs0, hRu0, stack_cycleDist_zero_zero hno r]
            simpa [hRu0] using stack_cycleDist_nonneg hno r u v
      have hcyc_sum_le := stack_tsum_le_tsum_of_nonneg_le
        (stack_summable_cycle hno s u) (stack_summable_cycle hno u v) hcyc_le
      rw [looptreeDist_comm 1 f v u]
      rw [← stack_pathLoopDist_eq_of_looptreeDist hf s u,
        ← stack_pathLoopDist_eq_of_looptreeDist hf u v]
      unfold pathLoopDist
      linarith

private lemma stack_eq_of_tsum_eq_of_le {g h : I → ℝ} (hg : Summable g) (hh : Summable h)
    (hle : ∀ r : I, g r ≤ h r) (heq : (∑' r : I, g r) = ∑' r : I, h r) :
    ∀ r : I, g r = h r := by
  have hdiff : Summable fun r : I => h r - g r := hh.sub hg
  have hnonneg : ∀ r : I, 0 ≤ h r - g r := fun r => sub_nonneg.mpr (hle r)
  have htsum_diff : (∑' r : I, (h r - g r)) = 0 := by
    have hsub := hh.tsum_sub hg
    linarith
  intro r
  have hsplit := hdiff.tsum_eq_add_tsum_ite r
  have hrest_nonneg : 0 ≤ ∑' k : I, (if k = r then (0 : ℝ) else h k - g k) :=
    tsum_nonneg fun k => by
      split_ifs with hk
      · exact le_rfl
      · exact hnonneg k
  have hlezero : h r - g r ≤ 0 := by linarith
  have hgezero : 0 ≤ h r - g r := hnonneg r
  have hzero_r : h r - g r = 0 := le_antisymm hlezero hgezero
  linarith

/-- If the path goes strictly below `f(s-)` between `v` and `u`, where `s` is an ancestor of `u`, then `v` is strictly
farther from `u` than `s`. -/
theorem RegularExcursion.looptreeDist_lt_of_pathInf_lt (hf : RegularExcursion f) {v s u : I} (hsu : Prec f s u)
    (hv : pathInf f (min v u) (max v u) < Function.leftLim f s) :
    looptreeDist 1 f s u < looptreeDist 1 f v u := by
  have hno : NoNegJump f := hf.leftLim_le
  by_cases hvs : v ≤ s
  · rcases eq_or_lt_of_le hvs with hveq | hvslt
    · exfalso
      have hveq' : v = s := hveq
      subst v
      have hcond : pathInf f s u < Function.leftLim f s := by
        simpa [min_eq_left hsu.1.le, max_eq_right hsu.1.le] using hv
      linarith [hsu.2]
    · have hsplit := stack_pathInf_split (f := f) (q := v) (s := s) (t := u) hvslt.le hsu.1.le
      have hle : pathInf f v s ≤ Function.leftLim f s := stack_pathInf_le_leftLim hvslt
      have hPvu : pathInf f v u = pathInf f v s := by
        rw [hsplit, min_eq_left (hle.trans hsu.2)]
      have hcond : pathInf f v s < Function.leftLim f s := by
        rw [← hPvu]
        have hvu' : v ≤ u := (hvslt.trans hsu.1).le
        simpa [min_eq_left hvu', max_eq_right hvu'] using hv
      have hpos : 0 < looptreeDist 1 f v s := by
        refine lt_of_le_of_ne (stack_looptreeDist_nonneg hf v s) (Ne.symm ?_)
        intro hzero
        have hsame := (hf.looptreeDist_eq_zero_iff (a := 1) zero_lt_one hvslt).1 hzero
        rcases hsame with ⟨hfvfs, hmin⟩ | ⟨_hjump, _hvs, hfs, hgt⟩
        · have hpath : pathInf f v s = f v := by
            apply le_antisymm
            · exact stack_pathInf_le ⟨le_rfl, hvslt.le⟩
            · apply stack_le_pathInf hvslt.le
              intro t ht
              exact hmin t ht.1 ht.2
          have hpath_fs : pathInf f v s = f s := by rw [hpath, hfvfs]
          linarith [hf.leftLim_le s, hcond]
        · have hpath : pathInf f v s = Function.leftLim f v := by
            apply le_antisymm
            · rw [← hfs]
              exact stack_pathInf_le ⟨hvslt.le, le_rfl⟩
            · apply stack_le_pathInf hvslt.le
              intro t ht
              rcases lt_or_eq_of_le ht.2 with hts | hteq
              · exact (hgt t ht.1 hts).le
              · have hts : t = s := hteq
                rw [hts, hfs]
          have hLs_le_Lv : Function.leftLim f s ≤ Function.leftLim f v := by
            rw [← hfs]
            exact hf.leftLim_le s
          linarith
      rw [RegularExcursion.looptreeDist_add_of_prec hf hsu hvslt.le]
      linarith
  · have hsv : s < v := lt_of_not_ge hvs
    by_cases hvu : v ≤ u
    · exfalso
      have hcond : pathInf f v u < Function.leftLim f s := by
        simpa [min_eq_left hvu, max_eq_right hvu] using hv
      have hp_su_le : pathInf f s u ≤ pathInf f v u :=
        stack_pathInf_mono_left hsv.le hvu
      linarith [hsu.2]
    · have huv : u < v := lt_of_not_ge hvu
      have huv_le : u ≤ v := huv.le
      have hcond : pathInf f u v < Function.leftLim f s := by
        simpa [min_eq_right huv.le, max_eq_left huv.le] using hv
      have hcond_le : pathInf f (min v u) (max v u) ≤ Function.leftLim f s := by
        rw [min_eq_right huv.le, max_eq_left huv.le]
        exact hcond.le
      have hle := RegularExcursion.looptreeDist_le_of_pathInf_le (f := f) hf
        (v := v) (s := s) (u := u) hsu hcond_le
      refine lt_of_le_of_ne hle ?_
      intro hEq
      have hEq' : looptreeDist 1 f u v = looptreeDist 1 f s u := by
        rw [looptreeDist_comm 1 f u v]
        exact hEq.symm
      let m0 := pathInf f u v
      let A := stackContBelow f v m0
      have hAeq : A = stackContBelow f u m0 := by
        dsimp [A, m0]
        exact stack_infRange_below_eq hf huv.le
      have hA_le_Cs : A ≤ continuousPart f s := by
        rw [hAeq]
        have hmono : stackContBelow f u m0 ≤ stackContBelow f u (pathInf f s u) :=
          stackContBelow_mono hf u (le_of_lt hcond |>.trans hsu.2)
        have hC := stack_contBelow_eq_continuousPart_of_prec hf hsu
        linarith
      have hA_le_Cv : A ≤ continuousPart f v := stackContBelow_le_continuousPart hf v m0
      have hC_su : continuousPartDist f s u = continuousPart f u - continuousPart f s :=
        stack_continuousPartDist_eq_sub_of_prec hf hsu
      have hC_uv : continuousPartDist f u v =
          continuousPart f u + continuousPart f v - 2 * A := by
        unfold continuousPartDist
        rw [uIcc_of_le huv_le]
        have hsinf := sInf_continuousPart (regular_excursion_isLoopExcursion hf) huv_le
        rw [hsinf]
        rfl
      have hcd_le : continuousPartDist f s u ≤ continuousPartDist f u v := by
        rw [hC_su, hC_uv]
        linarith
      have hcyc_le : ∀ r : I,
          cycleDist f r (residual f r s) (residual f r u) ≤
            cycleDist f r (residual f r u) (residual f r v) := by
        intro r
        rcases lt_trichotomy r s with hrs | hrs_eq | hsr
        · have hEqr : residual f r s = residual f r u :=
            stack_residual_eq_of_lt_prec hno hrs hsu
          rw [hEqr, stack_cycleDist_self hno r u]
          exact stack_cycleDist_nonneg hno r u v
        · have hrs' : r = s := hrs_eq
          subst r
          have htrunc := stack_residual_truncate hno hsu.1.le huv_le
          have hmax0 : max (m0 - Function.leftLim f s) 0 = 0 := by
            apply max_eq_right
            linarith [hcond]
          have hRv0 : residual f s v = 0 := by
            rw [htrunc, hmax0]
            exact min_eq_right (stack_residual_nonneg hno s u)
          rw [stack_residual_self, hRv0]
          rw [stack_cycleDist_delta_eq_zero hno s (stack_residual_mem_Icc hno s u)]
          rw [stack_cycleDist_comm]
        · by_cases hru : r ≤ u
          · have hLr : Function.leftLim f s ≤ Function.leftLim f r :=
              stack_leftLim_ge_of_prec hsu hsr hru
            have htrunc := stack_residual_truncate hno hru huv_le
            have hmax0 : max (m0 - Function.leftLim f r) 0 = 0 := by
              apply max_eq_right
              linarith [hcond, hLr]
            have hRv0 : residual f r v = 0 := by
              rw [htrunc, hmax0]
              exact min_eq_right (stack_residual_nonneg hno r u)
            have hRs0 : residual f r s = 0 := stack_residual_eq_zero_of_lt hsr
            rw [hRs0, hRv0, stack_cycleDist_comm f r (residual f r u) 0]
          · have hRu0 : residual f r u = 0 := stack_residual_eq_zero_of_lt (lt_of_not_ge hru)
            have hRs0 : residual f r s = 0 := stack_residual_eq_zero_of_lt hsr
            rw [hRs0, hRu0, stack_cycleDist_zero_zero hno r]
            simpa [hRu0] using stack_cycleDist_nonneg hno r u v
      have hcyc_sum_le := stack_tsum_le_tsum_of_nonneg_le
        (stack_summable_cycle hno s u) (stack_summable_cycle hno u v) hcyc_le
      rw [← stack_pathLoopDist_eq_of_looptreeDist hf s u,
        ← stack_pathLoopDist_eq_of_looptreeDist hf u v] at hEq'
      unfold pathLoopDist at hEq'
      have hcd_eq : continuousPartDist f u v = continuousPartDist f s u := by linarith
      have hcyc_eq : (∑' r : I, cycleDist f r (residual f r u) (residual f r v)) =
          (∑' r : I, cycleDist f r (residual f r s) (residual f r u)) := by linarith
      have hcyc_point := stack_eq_of_tsum_eq_of_le
        (stack_summable_cycle hno s u) (stack_summable_cycle hno u v) hcyc_le hcyc_eq.symm
      have hCs_eq_A : continuousPart f s = A := by
        rw [hC_su, hC_uv] at hcd_eq
        linarith [hA_le_Cs, hA_le_Cv]
      have hmid_zero : ∀ r : I, s ≤ r → r ≤ u → residual f r v = 0 := by
        intro r hsr hru
        have hLr : Function.leftLim f s ≤ Function.leftLim f r := by
          rcases lt_or_eq_of_le hsr with hslt | heq
          · exact stack_leftLim_ge_of_prec hsu hslt hru
          · rw [heq]
        have htrunc := stack_residual_truncate hno hru huv_le
        have hmax0 : max (m0 - Function.leftLim f r) 0 = 0 := by
          apply max_eq_right
          linarith [hcond, hLr]
        rw [htrunc, hmax0]
        exact min_eq_right (stack_residual_nonneg hno r u)
      have hRv_eq_prefix : ∀ r : I, r < s → residual f r v = residual f r u := by
        intro r hrs
        have hru : r ≤ u := (lt_trans hrs hsu.1).le
        have hle_rv : residual f r v ≤ residual f r u := by
          have htrunc := stack_residual_truncate hno hru huv_le
          rw [htrunc]
          exact min_le_left _ _
        by_cases hpos : 0 < residual f r u
        · have hlt_jump := stack_residual_lt_jump_of_pos_after hf (lt_trans hrs hsu.1) hpos
          have hzero_cyc : cycleDist f r (residual f r u) (residual f r v) = 0 := by
            have hEqr : residual f r s = residual f r u :=
              stack_residual_eq_of_lt_prec hno hrs hsu
            have hpoint_eq := hcyc_point r
            rw [hEqr, stack_cycleDist_self hno r u] at hpoint_eq
            exact hpoint_eq.symm
          exact (stack_cycleDist_eq_self_of_le_of_lt_jump hno r
            (stack_residual_nonneg hno r v) hle_rv hlt_jump hzero_cyc).symm
        · have hRu0 : residual f r u = 0 := le_antisymm (le_of_not_gt hpos)
            (stack_residual_nonneg hno r u)
          have hRv0 : residual f r v = 0 :=
            le_antisymm (hRu0 ▸ hle_rv) (stack_residual_nonneg hno r v)
          rw [hRv0, hRu0]
      have hslice := stack_pathInf_eq_contBelow_add_sum_le hf huv_le
      have hsum_eq : (∑' r : I, if r ≤ u then residual f r v else 0) =
          ∑' r : I, if r < s then residual f r u else 0 := by
        apply tsum_congr
        intro r
        by_cases hrs : r < s
        · have hru : r ≤ u := (lt_trans hrs hsu.1).le
          rw [ite_eq_left hru, ite_eq_left hrs]
          exact hRv_eq_prefix r hrs
        · have hsr : s ≤ r := le_of_not_gt hrs
          by_cases hru : r ≤ u
          · rw [ite_eq_left hru, ite_eq_right hrs]
            exact hmid_zero r hsr hru
          · rw [ite_eq_right hru, ite_eq_right hrs]
      have hprefix := stack_leftLim_eq_continuousPart_add_prefix_prec hf hsu
      have hm0 : m0 = A + ∑' r : I, if r < s then residual f r u else 0 := by
        calc
          m0 = stackContBelow f v m0 + ∑' r : I, if r ≤ u then residual f r v else 0 := by
            dsimp [m0]
            exact hslice
          _ = A + ∑' r : I, if r < s then residual f r u else 0 := by
            rw [hsum_eq]
      rw [hCs_eq_A] at hprefix
      linarith


private lemma stack_continuousPart_eq_contBelow_leftLim (hf : RegularExcursion f) (t : I) :
    continuousPart f t = stackContBelow f t (Function.leftLim f t) := by
  let R := infRange f t
  have hfin : volume R ≠ ∞ := stack_infRange_finite hf t
  have hSR : R ∩ Iio (Function.leftLim f t) ⊆ R := inter_subset_left
  have hcover : R ⊆ (R ∩ Iio (Function.leftLim f t)) ∪
      ({Function.leftLim f t, f t} : Set ℝ) := by
    rintro y ⟨r, hr, rfl⟩
    rcases lt_or_eq_of_le hr with hlt | heq
    · have hle : pathInf f r t ≤ Function.leftLim f t := stack_pathInf_le_leftLim hlt
      rcases lt_or_eq_of_le hle with hltP | heqP
      · exact Or.inl ⟨⟨r, hr, rfl⟩, hltP⟩
      · exact Or.inr (by simp [heqP])
    · have hrs : r = t := Subtype.ext heq
      subst r
      exact Or.inr (by simp [stack_pathInf_self])
  have hpair : ({Function.leftLim f t, f t} : Set ℝ) ⊆
      ({Function.leftLim f t} : Set ℝ) ∪ {f t} := by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    rcases hz with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hT : volume ({Function.leftLim f t, f t} : Set ℝ) = 0 :=
    measure_mono_null hpair (measure_union_null Real.volume_singleton Real.volume_singleton)
  have hIio : volume.real (R ∩ Iio (Function.leftLim f t)) = volume.real R :=
    stack_volume_eq_of_subset_union_null hfin hSR hcover hT
  have hIic := stack_volume_inter_Iic_eq_inter_Iio_self hfin (Function.leftLim f t)
  unfold stackContBelow continuousPart
  change volume.real R = volume.real (R ∩ Iic (Function.leftLim f t))
  rw [hIic, hIio]

private lemma stack_tsum_add_le_of_le_at {g h : I → ℝ} (hg : Summable g) (hh : Summable h)
    (hle : ∀ r : I, g r ≤ h r) {s : I} {d : ℝ} (hs : h s = g s + d) :
    (∑' r : I, g r) + d ≤ ∑' r : I, h r := by
  have hdiff : Summable fun r : I => h r - g r := hh.sub hg
  have hnonneg : ∀ r : I, 0 ≤ h r - g r := fun r => sub_nonneg.mpr (hle r)
  have hsd : h s - g s = d := by linarith
  have hterm : d ≤ ∑' r : I, (h r - g r) := by
    have h1 := hdiff.sum_le_tsum ({s} : Finset I) (fun r _ => hnonneg r)
    simpa [hsd] using h1
  have htsum := hh.tsum_sub hg
  linarith

/-- The contribution of the cycle of an earlier ancestor `s` adds to the distance from a later ancestor `t` to `u`. -/
theorem RegularExcursion.looptreeDist_add_cycleDist_le (hf : RegularExcursion f) {v s t u : I} (hsu : Prec f s u)
    (hst : s < t) (htu : Prec f t u ∨ t = u) (hv : pathInf f (min v u) (max v u) ≤ Function.leftLim f t) :
    looptreeDist 1 f t u + cycleDist f s (residual f s v) (residual f s u) ≤ looptreeDist 1 f v u := by
  have _ := hsu
  have hno : NoNegJump f := hf.leftLim_le
  have htu_le : t ≤ u := by
    rcases htu with hp | heq
    · exact hp.1.le
    · exact heq.le
  have hres_st : residual f s t = residual f s u := by
    rcases htu with hprec | heq
    · have hsplit := stack_pathInf_split (f := f) hst.le hprec.1.le
      have hle_lim := stack_pathInf_le_leftLim (f := f) hst
      have hP : pathInf f s u = pathInf f s t := by
        rw [hsplit, min_eq_left (hle_lim.trans hprec.2)]
      rw [stack_residual_eq_posPart hno hst.le,
        stack_residual_eq_posPart hno (hst.le.trans hprec.1.le), hP]
    · rw [heq]
  by_cases hvt : v ≤ t
  · have hdeg : looptreeDist 1 f v u =
        looptreeDist 1 f v t + looptreeDist 1 f t u := by
      rcases htu with hprec | heq
      · exact RegularExcursion.looptreeDist_add_of_prec hf hprec hvt
      · rw [heq, stack_looptreeDist_self hf u, add_zero]
    have hterm_le : cycleDist f s (residual f s v) (residual f s u) ≤
        looptreeDist 1 f v t := by
      rw [← stack_pathLoopDist_eq_of_looptreeDist hf v t]
      unfold pathLoopDist
      have hterm : cycleDist f s (residual f s v) (residual f s t) ≤
          ∑' r : I, cycleDist f r (residual f r v) (residual f r t) := by
        have h1 := (stack_summable_cycle hno v t).sum_le_tsum ({s} : Finset I)
          (fun r _ => stack_cycleDist_nonneg hno r v t)
        simpa using h1
      have hcd := stack_continuousPartDist_nonneg f v t
      rw [← hres_st]
      linarith
    rw [hdeg]
    linarith
  · have htv : t < v := lt_of_not_ge hvt
    by_cases hvu : v < u
    · have htu_lt : t < u := lt_trans htv hvu
      have hprec_tu : Prec f t u := by
        rcases htu with hp | heq
        · exact hp
        · exfalso
          rw [heq] at htu_lt
          exact lt_irrefl u htu_lt
      have hcond : pathInf f v u ≤ Function.leftLim f t := by
        simpa [min_eq_left hvu.le, max_eq_right hvu.le] using hv
      have hp_tu_le : pathInf f t u ≤ pathInf f v u :=
        stack_pathInf_mono_left htv.le hvu.le
      have hP_tu : pathInf f t u = Function.leftLim f t :=
        le_antisymm (hp_tu_le.trans hcond) hprec_tu.2
      have hP_vu : pathInf f v u = Function.leftLim f t :=
        le_antisymm hcond (hprec_tu.2.trans hp_tu_le)
      have hprec_tv : Prec f t v :=
        ⟨htv, hprec_tu.2.trans (stack_pathInf_antitone_right htv.le hvu.le)⟩
      have hC_tu : continuousPartDist f t u = continuousPart f u - continuousPart f t :=
        stack_continuousPartDist_eq_sub_of_prec hf hprec_tu
      have hC_vu : continuousPartDist f v u =
          continuousPart f v + continuousPart f u - 2 * continuousPart f t := by
        unfold continuousPartDist
        rw [uIcc_of_le hvu.le]
        have hsinf := sInf_continuousPart (regular_excursion_isLoopExcursion hf) hvu.le
        rw [hsinf]
        change continuousPart f v + continuousPart f u -
          2 * stackContBelow f u (pathInf f v u) = _
        rw [hP_vu, ← hP_tu, stack_contBelow_eq_continuousPart_of_prec hf hprec_tu]
      have hC_tv : continuousPartDist f t v = continuousPart f v - continuousPart f t :=
        stack_continuousPartDist_eq_sub_of_prec hf hprec_tv
      have hCt_le_Cv : continuousPart f t ≤ continuousPart f v := by
        have hnonneg := stack_continuousPartDist_nonneg f t v
        linarith
      have hcd_le : continuousPartDist f t u ≤ continuousPartDist f v u := by
        rw [hC_tu, hC_vu]
        linarith
      have hcyc_le : ∀ r : I,
          cycleDist f r (residual f r t) (residual f r u) ≤
            cycleDist f r (residual f r v) (residual f r u) := by
        intro r
        rcases lt_trichotomy r t with hrt | hrt_eq | htr
        · have hEqr : residual f r t = residual f r u :=
            stack_residual_eq_of_lt_prec hno hrt hprec_tu
          rw [hEqr, stack_cycleDist_self hno r u]
          exact stack_cycleDist_nonneg hno r v u
        · have hrt' : r = t := hrt_eq
          subst r
          have hRtu0 : residual f t u = 0 := by
            unfold residual
            rw [ite_eq_left (Or.inl hprec_tu), hP_tu, sub_self]
          rw [stack_residual_self, hRtu0]
          have hz : cycleDist f t (f t - Function.leftLim f t) 0 = 0 := by
            rw [stack_cycleDist_comm]
            exact stack_cycleDist_zero_delta hno t
          rw [hz]
          simpa [hRtu0] using stack_cycleDist_nonneg hno t v u
        · by_cases hrv : r ≤ v
          · have hru : r ≤ u := hrv.trans hvu.le
            have hLr : Function.leftLim f t ≤ Function.leftLim f r := by
              rcases lt_or_eq_of_le htr.le with hlt | heq
              · exact stack_leftLim_ge_of_prec hprec_tu hlt hru
              · rw [heq]
            have htrunc := stack_residual_truncate hno hrv hvu.le
            have hmax0 : max (pathInf f v u - Function.leftLim f r) 0 = 0 := by
              apply max_eq_right
              linarith [hP_vu, hLr]
            have hRu0 : residual f r u = 0 := by
              rw [htrunc, hmax0]
              exact min_eq_right (stack_residual_nonneg hno r v)
            have hRt0 : residual f r t = 0 := stack_residual_eq_zero_of_lt htr
            rw [hRt0, hRu0, stack_cycleDist_zero_zero hno r]
            simpa [hRu0] using stack_cycleDist_nonneg hno r v u
          · have hvr : v < r := lt_of_not_ge hrv
            have hRt0 : residual f r t = 0 := stack_residual_eq_zero_of_lt htr
            have hRv0 : residual f r v = 0 := stack_residual_eq_zero_of_lt hvr
            rw [hRt0, hRv0]
      have hcyc_extra := stack_tsum_add_le_of_le_at
        (stack_summable_cycle hno t u) (stack_summable_cycle hno v u) hcyc_le
        (s := s) (d := cycleDist f s (residual f s v) (residual f s u)) (by
          have hgs : cycleDist f s (residual f s t) (residual f s u) = 0 := by
            rw [hres_st, stack_cycleDist_self hno s u]
          rw [hgs, zero_add])
      rw [← stack_pathLoopDist_eq_of_looptreeDist hf t u,
        ← stack_pathLoopDist_eq_of_looptreeDist hf v u]
      unfold pathLoopDist
      linarith
    · have huv_le0 : u ≤ v := le_of_not_gt hvu
      rcases eq_or_lt_of_le huv_le0 with hveq | huv
      · have hveq' : v = u := hveq.symm
        subst v
        have htu_lt : t < u := htv
        have hprec_tu : Prec f t u := by
          rcases htu with hp | heq
          · exact hp
          · exfalso
            rw [heq] at htu_lt
            exact lt_irrefl u htu_lt
        have hfu_le : f u ≤ Function.leftLim f t := by
          simpa [stack_pathInf_self] using hv
        have hle_fu : pathInf f t u ≤ f u := stack_pathInf_le ⟨hprec_tu.1.le, le_rfl⟩
        have hP : pathInf f t u = Function.leftLim f t :=
          le_antisymm (hle_fu.trans hfu_le) hprec_tu.2
        have hfu_eq : f u = Function.leftLim f t := by
          apply le_antisymm hfu_le
          rw [← hP]
          exact hle_fu
        have hzero := stack_looptreeDist_eq_zero_of_pathInf_eq_leftLim_end hf hprec_tu hP hfu_eq
        rw [hzero, stack_looptreeDist_self hf u, stack_cycleDist_self hno s u]
        simp
      · have huv_le : u ≤ v := huv.le
        have hcond : pathInf f u v ≤ Function.leftLim f t := by
          simpa [min_eq_right huv.le, max_eq_left huv.le] using hv
        rcases htu with hprec_tu | heq_tu
        · let m0 := pathInf f u v
          let A := stackContBelow f v m0
          have hAeq : A = stackContBelow f u m0 := by
            dsimp [A, m0]
            exact stack_infRange_below_eq hf huv.le
          have hA_le_Ct : A ≤ continuousPart f t := by
            rw [hAeq]
            have hmono : stackContBelow f u m0 ≤ stackContBelow f u (pathInf f t u) :=
              stackContBelow_mono hf u (hcond.trans hprec_tu.2)
            have hC := stack_contBelow_eq_continuousPart_of_prec hf hprec_tu
            linarith
          have hA_le_Cv : A ≤ continuousPart f v := stackContBelow_le_continuousPart hf v m0
          have hC_tu : continuousPartDist f t u = continuousPart f u - continuousPart f t :=
            stack_continuousPartDist_eq_sub_of_prec hf hprec_tu
          have hC_uv : continuousPartDist f u v = continuousPart f u + continuousPart f v - 2 * A := by
            unfold continuousPartDist
            rw [uIcc_of_le huv_le]
            have hsinf := sInf_continuousPart (regular_excursion_isLoopExcursion hf) huv_le
            rw [hsinf]
            rfl
          have hcd_le : continuousPartDist f t u ≤ continuousPartDist f u v := by
            rw [hC_tu, hC_uv]
            linarith
          have hcyc_le : ∀ r : I,
              cycleDist f r (residual f r t) (residual f r u) ≤
                cycleDist f r (residual f r u) (residual f r v) := by
            intro r
            rcases lt_trichotomy r t with hrt | hrt_eq | htr
            · have hEqr : residual f r t = residual f r u :=
                stack_residual_eq_of_lt_prec hno hrt hprec_tu
              rw [hEqr, stack_cycleDist_self hno r u]
              exact stack_cycleDist_nonneg hno r u v
            · have hrt' : r = t := hrt_eq
              subst r
              have htrunc := stack_residual_truncate hno hprec_tu.1.le huv_le
              have hmax0 : max (m0 - Function.leftLim f t) 0 = 0 := by
                apply max_eq_right
                linarith [hcond]
              have hRtv0 : residual f t v = 0 := by
                rw [htrunc, hmax0]
                exact min_eq_right (stack_residual_nonneg hno t u)
              rw [stack_residual_self, hRtv0]
              rw [stack_cycleDist_delta_eq_zero hno t (stack_residual_mem_Icc hno t u)]
              rw [stack_cycleDist_comm]
            · by_cases hru : r ≤ u
              · have hLr : Function.leftLim f t ≤ Function.leftLim f r :=
                  stack_leftLim_ge_of_prec hprec_tu htr hru
                have htrunc := stack_residual_truncate hno hru huv_le
                have hmax0 : max (m0 - Function.leftLim f r) 0 = 0 := by
                  apply max_eq_right
                  linarith [hcond, hLr]
                have hRv0 : residual f r v = 0 := by
                  rw [htrunc, hmax0]
                  exact min_eq_right (stack_residual_nonneg hno r u)
                have hRt0 : residual f r t = 0 := stack_residual_eq_zero_of_lt htr
                rw [hRt0, hRv0, stack_cycleDist_comm f r (residual f r u) 0]
              · have hRu0 : residual f r u = 0 :=
                  stack_residual_eq_zero_of_lt (lt_of_not_ge hru)
                have hRt0 : residual f r t = 0 := stack_residual_eq_zero_of_lt htr
                rw [hRt0, hRu0, stack_cycleDist_zero_zero hno r]
                simpa [hRu0] using stack_cycleDist_nonneg hno r u v
          have hcyc_extra := stack_tsum_add_le_of_le_at
            (stack_summable_cycle hno t u) (stack_summable_cycle hno u v) hcyc_le
            (s := s) (d := cycleDist f s (residual f s v) (residual f s u)) (by
              have hgs : cycleDist f s (residual f s t) (residual f s u) = 0 := by
                rw [hres_st, stack_cycleDist_self hno s u]
              rw [hgs, zero_add, stack_cycleDist_comm])
          rw [looptreeDist_comm 1 f v u,
            ← stack_pathLoopDist_eq_of_looptreeDist hf t u,
            ← stack_pathLoopDist_eq_of_looptreeDist hf u v]
          unfold pathLoopDist
          linarith
        · have hteq : t = u := heq_tu
          subst t
          have hterm : cycleDist f s (residual f s v) (residual f s u) ≤
              looptreeDist 1 f v u := by
            rw [← stack_pathLoopDist_eq_of_looptreeDist hf v u]
            unfold pathLoopDist
            have h1 := (stack_summable_cycle hno v u).sum_le_tsum ({s} : Finset I)
              (fun r _ => stack_cycleDist_nonneg hno r v u)
            have hcd := stack_continuousPartDist_nonneg f v u
            have h1' : cycleDist f s (residual f s v) (residual f s u) ≤
                ∑' r : I, cycleDist f r (residual f r v) (residual f r u) := by
              simpa using h1
            linarith
          rw [stack_looptreeDist_self hf u, zero_add]
          exact hterm

private lemma stack_prec_trans {a b c : I} (hab : Prec f a b) (hbc : Prec f b c) :
    Prec f a c := by
  have hsplit := stack_pathInf_split (f := f) hab.1.le hbc.1.le
  have hle_b : pathInf f a b ≤ Function.leftLim f b := stack_pathInf_le_leftLim hab.1
  refine ⟨hab.1.trans hbc.1, ?_⟩
  rw [hsplit, le_min_iff]
  constructor
  · exact hab.2
  · exact hab.2.trans (hle_b.trans hbc.2)

/-- Two consecutive ancestors `s < t` of `u` differ by the contribution of the cycle of `s`. -/
theorem RegularExcursion.looptreeDist_eq_of_consecutive (hf : RegularExcursion f) {s t u : I} (hsu : Prec f s u)
    (hst : s < t) (htu : Prec f t u ∨ t = u) (hnext : ∀ w, s < w → w < t → ¬ Prec f w u) :
    Function.leftLim f t = pathInf f s u ∧
      looptreeDist 1 f s u = looptreeDist 1 f t u + cycleDist f s 0 (residual f s u) := by
  have hno : NoNegJump f := hf.leftLim_le
  have htu_le : t ≤ u := by
    rcases htu with hp | heq
    · exact hp.1.le
    · exact heq.le
  have hP_le_Lt : pathInf f s u ≤ Function.leftLim f t := by
    have h1 : pathInf f s u ≤ pathInf f s t :=
      stack_pathInf_antitone_right hst.le htu_le
    exact h1.trans (stack_pathInf_le_leftLim hst)
  have hLt_le_P : Function.leftLim f t ≤ pathInf f s u := by
    by_contra hnot
    have hlt : pathInf f s u < Function.leftLim f t := lt_of_not_ge hnot
    have hne : (f '' Icc s u).Nonempty := stack_pathImage_nonempty hsu.1.le
    have hbdd : BddBelow (f '' Icc s u) := stack_pathImage_bddBelow s u
    have hP_lt : sInf (f '' Icc s u) < Function.leftLim f t := by
      simpa [pathInf] using hlt
    obtain ⟨y, ⟨q, hq, rfl⟩, hfq_lt⟩ := exists_lt_of_csInf_lt (s := f '' Icc s u) hne hP_lt
    have hPvu_lt_exists : ∃ v : I, s < v ∧ v < t ∧ pathInf f v u < Function.leftLim f t := by
      rcases eq_or_lt_of_le hq.1 with hqs | hqs
      · have hqv : q = s := hqs.symm
        subst q
        have hnebot : NeBot (𝓝[>] s) := nhdsGT_neBot_of_exists_gt ⟨t, hst⟩
        let _ := hnebot
        have hev_f : ∀ᶠ v in 𝓝[>] s, f v < Function.leftLim f t :=
          ((isCadlag f).isRightContinuous s).eventually (Iio_mem_nhds hfq_lt)
        have hev_t : ∀ᶠ v in 𝓝[>] s, v < t :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hst)
        have hev_all : ∀ᶠ v in 𝓝[>] s, s < v ∧ f v < Function.leftLim f t ∧ v < t := by
          filter_upwards [self_mem_nhdsWithin, hev_f, hev_t] with v hsv hfv hvt
          exact ⟨hsv, hfv, hvt⟩
        obtain ⟨v, hsv, hfv, hvt⟩ := hev_all.exists
        have hvu : v ≤ u := hvt.le.trans htu_le
        exact ⟨v, hsv, hvt, (stack_pathInf_le ⟨le_rfl, hvu⟩).trans_lt hfv⟩
      · have hmin : s < min q t := lt_min hqs hst
        obtain ⟨v, hsv, hvmin⟩ := exists_between hmin
        have hvq : v < q := lt_of_lt_of_le hvmin (min_le_left q t)
        have hvt : v < t := lt_of_lt_of_le hvmin (min_le_right q t)
        have hqIcc : q ∈ Icc v u := ⟨hvq.le, hq.2⟩
        exact ⟨v, hsv, hvt, (stack_pathInf_le hqIcc).trans_lt hfq_lt⟩
    obtain ⟨v, hsv, hvt, hPvu_lt⟩ := hPvu_lt_exists
    have hvu_le : v ≤ u := hvt.le.trans htu_le
    obtain ⟨r, hrIcc, hfr⟩ := stack_pathInf_attained hf hvu_le
    have hrt : r < t := by
      by_contra hnot
      have htr : t ≤ r := le_of_not_gt hnot
      have hpath_tu_le : pathInf f t u ≤ f r := stack_pathInf_le ⟨htr, hrIcc.2⟩
      have hLt_le_path : Function.leftLim f t ≤ pathInf f t u := by
        rcases htu with hp | heq
        · exact hp.2
        · rw [heq]
          simpa [stack_pathInf_self] using hf.leftLim_le u
      rw [hfr] at hpath_tu_le
      linarith
    have hsr : s < r := lt_of_lt_of_le hsv hrIcc.1
    have hrv : v ≤ r := hrIcc.1
    have hru : r ≤ u := hrIcc.2
    have hpath_r : pathInf f r u = pathInf f v u := by
      apply le_antisymm
      · rw [← hfr]
        exact stack_pathInf_le ⟨le_rfl, hru⟩
      · exact stack_pathInf_mono_left hrv hru
    have hprec_ru : Prec f r u := by
      refine ⟨lt_of_lt_of_le hrt htu_le, ?_⟩
      rw [hpath_r, ← hfr]
      exact hf.leftLim_le r
    exact (hnext r hsr hrt hprec_ru).elim
  have hP : Function.leftLim f t = pathInf f s u := le_antisymm hLt_le_P hP_le_Lt
  have hP_st : pathInf f s t = Function.leftLim f t := by
    apply le_antisymm
    · exact stack_pathInf_le_leftLim hst
    · rw [hP]
      exact stack_pathInf_antitone_right hst.le htu_le
  have hprec_st : Prec f s t := by
    refine ⟨hst, ?_⟩
    rw [hP_st, hP]
    exact hsu.2
  have hCt : continuousPart f t = continuousPart f s := by
    rw [stack_continuousPart_eq_contBelow_leftLim hf t]
    rw [← hP_st]
    exact stack_contBelow_eq_continuousPart_of_prec hf hprec_st
  have hCd_st : continuousPartDist f s t = 0 := by
    rw [stack_continuousPartDist_eq_sub_of_prec hf hprec_st, hCt, sub_self]
  have hres_st : residual f s t = residual f s u := by
    rw [stack_residual_eq_posPart hno hst.le,
      stack_residual_eq_posPart hno (hst.le.trans htu_le), hP_st, hP]
  have hcyc_other : ∀ r : I, r ≠ s →
      cycleDist f r (residual f r s) (residual f r t) = 0 := by
    intro r hrs
    rcases lt_or_gt_of_ne hrs with hlt | hgt
    · have hEqr : residual f r s = residual f r t :=
        stack_residual_eq_of_lt_prec hno hlt hprec_st
      rw [hEqr, stack_cycleDist_self hno r t]
    · by_cases hrt : r < t
      · have hRrt0 : residual f r t = 0 := by
          by_contra hne0
          have hpos : 0 < residual f r t :=
            lt_of_le_of_ne (stack_residual_nonneg hno r t) (Ne.symm hne0)
          have hprec_rt : Prec f r t := by
            refine ⟨hrt, ?_⟩
            have hmax : 0 < max (pathInf f r t - Function.leftLim f r) 0 := by
              rwa [← stack_residual_eq_posPart hno hrt.le]
            have ha : 0 < pathInf f r t - Function.leftLim f r :=
              (lt_max_iff.mp hmax).resolve_right (lt_irrefl 0)
            exact (sub_pos.mp ha).le
          have hprec_ru : Prec f r u := by
            rcases htu with hp | heq
            · exact stack_prec_trans hprec_rt hp
            · simpa [heq] using hprec_rt
          exact hnext r hgt hrt hprec_ru
        have hRs0 : residual f r s = 0 := stack_residual_eq_zero_of_lt hgt
        rw [hRs0, hRrt0, stack_cycleDist_zero_zero hno r]
      · have htr : t ≤ r := le_of_not_gt hrt
        rcases eq_or_lt_of_le htr with hrt_eq | htr_lt
        · have hrt' : r = t := hrt_eq.symm
          subst r
          rw [stack_residual_eq_zero_of_lt hst, stack_residual_self]
          exact stack_cycleDist_zero_delta hno t
        · rw [stack_residual_eq_zero_of_lt hgt,
            stack_residual_eq_zero_of_lt htr_lt, stack_cycleDist_zero_zero hno r]
  have hcyc_eq : (∑' r : I, cycleDist f r (residual f r s) (residual f r t)) =
      cycleDist f s 0 (residual f s u) := by
    have hpoint : ∀ r : I,
        cycleDist f r (residual f r s) (residual f r t) =
          if r = s then cycleDist f s 0 (residual f s u) else 0 := by
      intro r
      by_cases hrs : r = s
      · subst r
        rw [stack_residual_self, hres_st]
        simp only [↓reduceIte]
        exact stack_cycleDist_delta_eq_zero hno s (stack_residual_mem_Icc hno s u)
      · rw [ite_eq_right hrs]
        exact hcyc_other r hrs
    rw [tsum_congr hpoint, tsum_ite_eq]
  have hD_st : looptreeDist 1 f s t = cycleDist f s 0 (residual f s u) := by
    rw [← stack_pathLoopDist_eq_of_looptreeDist hf s t]
    unfold pathLoopDist
    rw [hcyc_eq, hCd_st]
    simp
  have hdeg : looptreeDist 1 f s u = looptreeDist 1 f s t + looptreeDist 1 f t u := by
    rcases htu with hp | heq
    · exact RegularExcursion.looptreeDist_add_of_prec hf hp hst.le
    · rw [heq, stack_looptreeDist_self hf u, add_zero]
  constructor
  · exact hP
  · rw [hdeg, hD_st]
    ring

end LevyMaps
