module

public import LevyMaps.Statements.BallIntervals
public import LevyMaps.Proofs.Theorem12.RegularBridge
public import LevyMaps.Proofs.Looptree.StackDistance
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.OrderIsoNat

/-!
# The balls of a looptree lie in explicit intervals
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory BGW.Skorokhod
open scoped unitInterval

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

private lemma exists_path_lt_of_pathInf_lt (hf : NoNegJump f)
    {r t : I} (hrt : r < t) {b : ℝ} (hb : pathInf f r t < b) :
    ∃ u : I, r ≤ u ∧ u < t ∧ f u < b := by
  by_contra! h
  have hnebot : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_pos_path (lt_of_le_of_lt bot_le hrt)
  let _ := hnebot
  have hbLeft : b ≤ Function.leftLim f t := by
    apply ge_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim t)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrt)]
      with u hut hru
    exact h u hru.le hut
  have hbInf : b ≤ pathInf f r t := by
    apply le_pathInf hrt.le
    intro u hu
    rcases hu.2.eq_or_lt with hut | hut
    · subst u
      exact hbLeft.trans (hf t)
    · exact h u hu.1 hut
  exact (not_le_of_gt hb) hbInf

private lemma continuousWithinAt_pathInf_left (f : D 1 ℝ) {r t : I} (hrt : r < t) :
    ContinuousWithinAt (fun s : I => pathInf f s t) (Ici r) r := by
  have hrightF : ContinuousWithinAt f (Ici r) r :=
    (continuousWithinAt_Ioi_iff_Ici).mp ((isCadlag f).isRightContinuous r)
  rw [ContinuousWithinAt]
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrt)]
      with s hs hst
    exact lt_of_lt_of_le hb (pathInf_mono_left hs hst.le)
  · intro b hb
    obtain ⟨y, hy_mem, hy_lt⟩ :=
      exists_lt_of_csInf_lt (pathImage_nonempty (f := f) hrt.le)
        (s := f '' Icc r t) hb
    obtain ⟨u, hu_mem, rfl⟩ := hy_mem
    rcases lt_or_eq_of_le hu_mem.1 with hru | hru
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hru)] with s hs
      exact lt_of_le_of_lt
        (pathInf_le (s := s) (t := t) (u := u) ⟨hs.le, hu_mem.2⟩) hy_lt
    · have hur : u = r := hru.symm
      subst u
      have hf_ev : ∀ᶠ s in 𝓝[Ici r] r, f s < b :=
        hrightF.eventually (Iio_mem_nhds hy_lt)
      have hst_ev : ∀ᶠ s in 𝓝[Ici r] r, s < t :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrt)
      filter_upwards [hf_ev, hst_ev] with s hs hst
      exact lt_of_le_of_lt
        (pathInf_le (s := s) (t := t) (u := s) ⟨le_rfl, hst.le⟩) hs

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

private lemma pathInf_attained {f : D 1 ℝ} (hf : RegularExcursion f) {s t : I} (hst : s ≤ t) :
    ∃ v ∈ Icc s t, f v = pathInf f s t := by
  let m := pathInf f s t
  let S := f '' Icc s t
  have hne : S.Nonempty := pathImage_nonempty hst
  have hbdd : BddBelow S := pathImage_bddBelow s t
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
          exact pathInf_le hmem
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

private lemma eventually_nhds_of_left_right {α : Type*} [LinearOrder α]
    [TopologicalSpace α] {x : α} {P : α → Prop}
    (hx : P x) (hL : ∀ᶠ y in 𝓝[<] x, P y) (hR : ∀ᶠ y in 𝓝[>] x, P y) :
    ∀ᶠ y in 𝓝 x, P y := by
  rw [eventually_nhdsWithin_iff] at hL hR
  filter_upwards [hL, hR] with y hyL hyR
  rcases lt_trichotomy y x with hlt | heq | hgt
  · exact hyL hlt
  · exact heq ▸ hx
  · exact hyR hgt

private lemma leftLim_tendsto_left (f : D 1 ℝ) (a : I) :
    Tendsto (Function.leftLim f) (𝓝[<] a) (𝓝 (Function.leftLim f a)) := by
  by_cases ha0 : a = 0
  · subst a
    have hbot : 𝓝[<] (0 : I) = ⊥ := nhdsLT_eq_bot_iff.mpr (Or.inl isBot_bot)
    rw [hbot]
    exact tendsto_bot
  · have hapos : (0 : I) < a := bot_lt_iff_ne_bot.mpr ha0
    have hne : NeBot (𝓝[<] a) := nhdsLT_neBot_of_pos_path hapos
    let _ := hne
    have hlim : Tendsto f (𝓝[<] a) (𝓝 (Function.leftLim f a)) :=
      (isCadlag f).tendsto_nhdsLT_leftLim a
    exact (continuousWithinAt_leftLim_Iic hlim).tendsto.mono_left
      (nhdsWithin_mono _ Iio_subset_Iic_self)

private lemma leftLim_tendsto_right {f : D 1 ℝ} (hf : NoNegJump f) (a : I) :
    Tendsto (Function.leftLim f) (𝓝[>] a) (𝓝 (f a)) := by
  by_cases ha1 : a = 1
  · subst a
    have hbot : 𝓝[>] (1 : I) = ⊥ := nhdsGT_eq_bot_iff.mpr (Or.inl isTop_top)
    rw [hbot]
    exact tendsto_bot
  · have ha_lt_one : a < (1 : I) := lt_top_iff_ne_top.mpr ha1
    rw [tendsto_order]
    constructor
    · intro b hb
      let c := (b + f a) / 2
      have hbc : b < c := by dsimp [c]; linarith
      have hcfa : c < f a := by dsimp [c]; linarith
      have hright : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
        ((isCadlag f).isRightContinuous a).tendsto
      have hmem : {y : I | c < f y} ∈ 𝓝[>] a := hright.eventually (Ioi_mem_nhds hcfa)
      obtain ⟨u', hau', hu'sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ha_lt_one).mp hmem
      filter_upwards [Ioo_mem_nhdsGT hau'] with y hy
      have hypos : (0 : I) < y := lt_of_le_of_lt bot_le hy.1
      have hne : NeBot (𝓝[<] y) := nhdsLT_neBot_of_pos_path hypos
      let _ := hne
      have hlim_y : Tendsto f (𝓝[<] y) (𝓝 (Function.leftLim f y)) :=
        (isCadlag f).tendsto_nhdsLT_leftLim y
      have hev_c : ∀ᶠ z in 𝓝[<] y, c ≤ f z := by
        filter_upwards [Ioo_mem_nhdsLT hy.1] with z hz
        exact (hu'sub ⟨hz.1, hz.2.trans hy.2⟩).le
      have hc_le : c ≤ Function.leftLim f y := ge_of_tendsto hlim_y hev_c
      exact lt_of_lt_of_le hbc hc_le
    · intro b hb
      have hright : Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
        ((isCadlag f).isRightContinuous a).tendsto
      have hev_f : ∀ᶠ y in 𝓝[>] a, f y < b := hright.eventually (Iio_mem_nhds hb)
      filter_upwards [hev_f] with y hy
      exact lt_of_le_of_lt (hf y) hy

private lemma Prec_of_tendsto {f : D 1 ℝ} (hf : RegularExcursion f) {u : I} {seq : ℕ → I}
    {a : I} (ha_lt_u : a < u) (hlim : Tendsto seq atTop (𝓝 a))
    (hprec : ∀ᶠ n in atTop, Prec f (seq n) u) : Prec f a u := by
  refine ⟨ha_lt_u, ?_⟩
  by_contra hnot
  have hlt : pathInf f a u < Function.leftLim f a := lt_of_not_ge hnot
  obtain ⟨z, hz_inf, hz_left⟩ := exists_between hlt
  have hL_left : ∀ᶠ y in 𝓝[<] a, z < Function.leftLim f y :=
    (leftLim_tendsto_left f a).eventually (Ioi_mem_nhds hz_left)
  have hL_right : ∀ᶠ y in 𝓝[>] a, z < Function.leftLim f y := by
    have hfa_gt : z < f a := lt_of_lt_of_le hz_left (hf.leftLim_le a)
    exact (leftLim_tendsto_right hf.leftLim_le a).eventually (Ioi_mem_nhds hfa_gt)
  have hL_nhds : ∀ᶠ y in 𝓝 a, z < Function.leftLim f y :=
    eventually_nhds_of_left_right hz_left hL_left hL_right
  have hP_left : ∀ᶠ y in 𝓝[<] a, pathInf f y u < z := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards with y hya
    have hle : pathInf f y u ≤ pathInf f a u := pathInf_mono_left hya.le ha_lt_u.le
    exact lt_of_le_of_lt hle hz_inf
  have hP_right : ∀ᶠ y in 𝓝[>] a, pathInf f y u < z := by
    have hcont : Tendsto (fun y : I => pathInf f y u) (𝓝[>] a) (𝓝 (pathInf f a u)) :=
      (continuousWithinAt_pathInf_left f ha_lt_u).tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
    exact hcont.eventually (Iio_mem_nhds hz_inf)
  have hP_nhds : ∀ᶠ y in 𝓝 a, pathInf f y u < z :=
    eventually_nhds_of_left_right hz_inf hP_left hP_right
  have hL_seq : ∀ᶠ n in atTop, z < Function.leftLim f (seq n) := hlim.eventually hL_nhds
  have hP_seq : ∀ᶠ n in atTop, pathInf f (seq n) u < z := hlim.eventually hP_nhds
  obtain ⟨n, hn, hLt, hPt⟩ := (hprec.and (hL_seq.and hP_seq)).exists
  have hle : Function.leftLim f (seq n) ≤ pathInf f (seq n) u := hn.2
  linarith

private lemma continuous_looptreeDist_left (hf : RegularExcursion f) (u : I) :
    Continuous fun s : I => looptreeDist 1 f s u := by
  have hno : NoNegJump f := hf.leftLim_le
  have h0 : ∀ t, f 0 ≤ f t := hf.apply_zero_le
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist hno (by norm_num : (0 : ℝ) ≤ 1)
  have hpair : Continuous (fun p : I × I => looptreeDist 1 f p.1 p.2) := by
    have hd' : (fun p : I × I => d.distance p.1 p.2) =
        (fun p : I × I => looptreeDist 1 f p.1 p.2) := by
      funext p
      rw [hd]
      exact NoNegJump.pathLoopDist_eq_looptreeDist hno h0 1 p.1 p.2
    rw [← hd']
    exact d.continuous_distance
  simpa [Function.comp_def] using hpair.comp (continuous_id.prodMk continuous_const)

private lemma pathLoopDist_self_eq_zero (hf : RegularExcursion f) (u : I) :
    pathLoopDist 1 f u u = 0 := by
  have hno : NoNegJump f := hf.leftLim_le
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist hno (by norm_num : (0 : ℝ) ≤ 1)
  rw [← hd]
  exact d.self u

private lemma looptreeDist_self (hf : RegularExcursion f) (u : I) :
    looptreeDist 1 f u u = 0 := by
  rw [← NoNegJump.pathLoopDist_eq_looptreeDist hf.leftLim_le hf.apply_zero_le 1 u u]
  exact pathLoopDist_self_eq_zero hf u

private lemma looptreeDist_nonneg (hf : RegularExcursion f) (a b : I) :
    0 ≤ looptreeDist 1 f a b := by
  have hno : NoNegJump f := hf.leftLim_le
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist hno (by norm_num : (0 : ℝ) ≤ 1)
  rw [← NoNegJump.pathLoopDist_eq_looptreeDist hno hf.apply_zero_le 1 a b, ← hd]
  have htri := d.triangle a b a
  have hcomm := d.comm a b
  have hself := d.self a
  linarith

private lemma looptreeDist_zero_one (hf : RegularExcursion f) :
    looptreeDist 1 f 0 1 = 0 := by
  have hsame : SamePoint f 0 1 := by
    left
    constructor
    · rw [hf.zero, hf.one]
    · intro t _ _
      simpa [hf.zero] using hf.apply_zero_le t
  exact (hf.looptreeDist_eq_zero_iff (a := 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : I) < 1)).mpr hsame

private lemma prec_zero_of_pos (hf : RegularExcursion f) {u : I} (h0u : (0 : I) < u) :
    Prec f 0 u := by
  refine ⟨h0u, ?_⟩
  rw [leftLim_zero_path f, hf.zero]
  apply le_pathInf bot_le
  intro t ht
  simpa [hf.zero] using hf.apply_zero_le t

private lemma pathInf_eq_of_between {f : D 1 ℝ} (hf : RegularExcursion f)
    {s t u : I} (hsu : Prec f s u) (_hst : s < t) (htu : Prec f t u ∨ t = u)
    (hnext : ∀ w, s < w → w < t → ¬ Prec f w u) :
    ∀ v, s ≤ v → v < t → pathInf f v u = pathInf f s u := by
  have htu_le : t ≤ u := by
    rcases htu with h | h
    · exact h.1.le
    · exact le_of_eq h
  intro v hsv hvt
  have hvu : v < u := lt_of_lt_of_le hvt htu_le
  have hle : pathInf f s u ≤ pathInf f v u :=
    pathInf_mono_left hsv (le_trans hvt.le htu_le)
  refine le_antisymm ?_ hle
  by_contra hnot
  have hlt : pathInf f s u < pathInf f v u := lt_of_not_ge hnot
  have hsv_lt : s < v := by
    rcases lt_or_eq_of_le hsv with h | h
    · exact h
    · subst v
      exact (lt_irrefl _ hlt).elim
  have hcont_s : ContinuousWithinAt (fun y : I => pathInf f y u) (Ici s) s :=
    continuousWithinAt_pathInf_left f hsu.1
  have hgt_ev : ∀ᶠ y in 𝓝[>] s, pathInf f y u < pathInf f v u := by
    have hbase : ∀ᶠ y in 𝓝[≥] s, pathInf f y u < pathInf f v u :=
      hcont_s.tendsto.eventually (Iio_mem_nhds hlt)
    exact hbase.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hne_gt : NeBot (𝓝[>] s) := nhdsGT_neBot_of_exists_gt ⟨v, hsv_lt⟩
  let _ := hne_gt
  have hex : ∃ w0, s < w0 ∧ w0 < v ∧ pathInf f w0 u < pathInf f v u := by
    have hev : ∀ᶠ w0 in 𝓝[>] s,
        s < w0 ∧ w0 < v ∧ pathInf f w0 u < pathInf f v u := by
      filter_upwards [hgt_ev, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsv_lt),
        self_mem_nhdsWithin] with w0 hw hwv hsw
      exact ⟨hsw, hwv, hw⟩
    exact hev.exists
  obtain ⟨w0, hsw0, hw0v, hinf_w0⟩ := hex
  have hw0u : w0 ≤ u := (lt_trans hw0v hvu).le
  obtain ⟨z, hz_mem, hfz⟩ := pathInf_attained hf hw0u
  have hzv : z < v := by
    by_contra hnotv
    have hvz : v ≤ z := le_of_not_gt hnotv
    have hle_v : pathInf f v u ≤ f z := pathInf_le ⟨hvz, hz_mem.2⟩
    rw [hfz] at hle_v
    linarith
  have hzu : z < u := lt_trans hzv hvu
  have hz_w0 : w0 ≤ z := hz_mem.1
  have hle1 : pathInf f w0 u ≤ pathInf f z u :=
    pathInf_mono_left hz_w0 hzu.le
  have hle2 : pathInf f z u ≤ f z := pathInf_le ⟨le_rfl, hzu.le⟩
  have hinf_z : pathInf f z u = f z := by
    apply le_antisymm hle2
    rw [hfz]
    exact hle1
  have hprec_z : Prec f z u := ⟨hzu, by rw [hinf_z]; exact hf.leftLim_le z⟩
  have hsz : s < z := lt_of_lt_of_le hsw0 hz_w0
  exact hnext z hsz (lt_trans hzv hvt) hprec_z

/-- For a regular excursion each closed ball of the looptree lies in the interval between `ballLeft` and `ballRight`. -/
theorem RegularExcursion.closedBall_subset_Icc {f : D 1 ℝ} (hf : RegularExcursion f) :
    ∀ u : I, ∀ ε : ℝ, 0 < ε →
      {v : I | looptreeDist 1 f u v ≤ ε} ⊆ Icc (ballLeft f u ε) (ballRight f u ε) := by
  intro u ε hε v hv
  have hvu : looptreeDist 1 f v u ≤ ε := by
    rw [← looptreeDist_comm 1 f u v]
    exact hv
  by_cases hsmall : looptreeDist 1 f 0 u < ε
  · have hL : ballLeft f u ε = 0 := by
      unfold ballLeft
      rw [ite_eq_left hsmall]
    have hR : ballRight f u ε = 1 := by
      unfold ballRight
      rw [ite_eq_left hsmall]
    rw [hL, hR]
    exact ⟨bot_le, le_top⟩
  · have h0u_ge : ε ≤ looptreeDist 1 f 0 u := le_of_not_gt hsmall
    have hu_ne0 : u ≠ 0 := by
      intro hu0
      apply hsmall
      rw [hu0, looptreeDist_self hf 0]
      exact hε
    have hu_ne1 : u ≠ 1 := by
      intro hu1
      apply hsmall
      rw [hu1, looptreeDist_zero_one hf]
      exact hε
    have h0u_pos : (0 : I) < u := bot_lt_iff_ne_bot.mpr hu_ne0
    have hprec0 : Prec f 0 u := prec_zero_of_pos hf h0u_pos
    let S : Set I := {s : I | Prec f s u ∧ ε ≤ looptreeDist 1 f s u}
    have hS_nonempty : S.Nonempty := ⟨0, hprec0, h0u_ge⟩
    have hA_closed : IsClosed {s : I | s ≤ u ∧ (s = u ∨ Prec f s u)} := by
      rw [← isSeqClosed_iff_isClosed]
      intro seq a hseq hlim
      have ha_le_u : a ≤ u :=
        le_of_tendsto_of_tendsto' hlim tendsto_const_nhds (fun n => (hseq n).1)
      by_cases hau : a = u
      · exact ⟨ha_le_u, Or.inl hau⟩
      · have ha_lt_u : a < u := lt_of_le_of_ne ha_le_u hau
        have hprec_ev : ∀ᶠ n in atTop, Prec f (seq n) u := by
          filter_upwards [hlim.eventually (Iio_mem_nhds ha_lt_u)] with n hn
          rcases (hseq n).2 with hnu | hp
          · exact (lt_irrefl _ (hnu ▸ hn)).elim
          · exact hp
        exact ⟨ha_le_u, Or.inr (Prec_of_tendsto hf ha_lt_u hlim hprec_ev)⟩
    have hS_closed : IsClosed S := by
      have hC_closed : IsClosed {s : I | ε ≤ looptreeDist 1 f s u} :=
        isClosed_Ici.preimage (continuous_looptreeDist_left hf u)
      have hS_eq : S = {s : I | s ≤ u ∧ (s = u ∨ Prec f s u)} ∩
          {s : I | ε ≤ looptreeDist 1 f s u} := by
        ext s
        constructor
        · rintro ⟨hps, hle⟩
          exact ⟨⟨hps.1.le, Or.inr hps⟩, hle⟩
        · rintro ⟨⟨hleu, hsu | hps⟩, hle⟩
          · subst s
            have hle' : ε ≤ looptreeDist 1 f u u := hle
            rw [looptreeDist_self hf u] at hle'
            linarith
          · exact ⟨hps, hle⟩
      rw [hS_eq]
      exact hA_closed.inter hC_closed
    let s : I := sSup S
    have hs_def : ballAncestor f u ε = s := rfl
    have hs_mem : s ∈ S := hS_closed.sSup_mem hS_nonempty
    have hs_upper : ∀ z ∈ S, z ≤ s := fun z hz => by
      simpa [s] using le_sSup hz
    have hs_prec : Prec f s u := hs_mem.1
    have hs_dist : ε ≤ looptreeDist 1 f s u := hs_mem.2
    by_cases heq : looptreeDist 1 f s u = ε
    · let P_L : Set I := {w : I | Prec f w u ∧ Function.leftLim f w = Function.leftLim f s}
      let P_R : Set I := {w : I | u < w ∧ f w < Function.leftLim f s}
      have hBL : ballLeft f u ε = sInf P_L := by
        unfold ballLeft
        rw [ite_eq_right hsmall]
        dsimp only
        rw [hs_def, ite_eq_left heq]
      have hBR : ballRight f u ε = sInf P_R := by
        unfold ballRight
        rw [ite_eq_right hsmall]
        dsimp only
        rw [hs_def, ite_eq_left heq]
      have hleft_le : sInf P_L ≤ v := by
        by_contra hnot
        have hv_lt : v < sInf P_L := lt_of_not_ge hnot
        have ha_le_s : sInf P_L ≤ s := sInf_le ⟨hs_prec, rfl⟩
        have hvs : v < s := lt_of_lt_of_le hv_lt ha_le_s
        have hvu_le : v ≤ u := (lt_trans hvs hs_prec.1).le
        have hadd : looptreeDist 1 f v u =
            looptreeDist 1 f v s + looptreeDist 1 f s u :=
          hf.looptreeDist_add_of_prec hs_prec hvs.le
        have hDvs_le_zero : looptreeDist 1 f v s ≤ 0 := by linarith [hvu, heq, hadd]
        have hDvs_nonneg : 0 ≤ looptreeDist 1 f v s := looptreeDist_nonneg hf v s
        have hDvs_zero : looptreeDist 1 f v s = 0 := le_antisymm hDvs_le_zero hDvs_nonneg
        have hsame : SamePoint f v s :=
          (hf.looptreeDist_eq_zero_iff (a := 1) (by norm_num) hvs).mp hDvs_zero
        have hminv : min v u = v := min_eq_left hvu_le
        have hmaxu : max v u = u := max_eq_right hvu_le
        have hpath_ge : Function.leftLim f s ≤ pathInf f v u := by
          by_contra hltnot
          have hlt : pathInf f v u < Function.leftLim f s := lt_of_not_ge hltnot
          have hpath_lt : pathInf f (min v u) (max v u) < Function.leftLim f s := by
            simpa [hminv, hmaxu] using hlt
          have hstrict := hf.looptreeDist_lt_of_pathInf_lt hs_prec (v := v) hpath_lt
          linarith
        have hLv_eq : Function.leftLim f v = Function.leftLim f s := by
          rcases hsame with hmin | hjump
          · have hspos : (0 : I) < s := lt_of_le_of_lt bot_le hvs
            have hne : NeBot (𝓝[<] s) := nhdsLT_neBot_of_pos_path hspos
            let _ := hne
            have hlim_s : Tendsto f (𝓝[<] s) (𝓝 (Function.leftLim f s)) :=
              (isCadlag f).tendsto_nhdsLT_leftLim s
            have hfs_le_Ls : f s ≤ Function.leftLim f s := by
              apply ge_of_tendsto hlim_s
              filter_upwards [self_mem_nhdsWithin,
                mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hvs)] with w hws hvw
              have hle_w : f v ≤ f w := hmin.2 w hvw.le hws.le
              simpa [hmin.1] using hle_w
            have hLs_eq : Function.leftLim f s = f s :=
              le_antisymm (hf.leftLim_le s) hfs_le_Ls
            have hLv_eq_fv : Function.leftLim f v = f v := by
              apply le_antisymm (hf.leftLim_le v)
              by_contra hnotle
              have hltv : Function.leftLim f v < f v := lt_of_not_ge hnotle
              obtain ⟨q, hvq, hqs, hfq⟩ := hf.exists_lt_after v hltv s hvs
              have hle_q : f v ≤ f q := hmin.2 q hvq.le hqs.le
              linarith
            calc
              Function.leftLim f v = f v := hLv_eq_fv
              _ = f s := hmin.1
              _ = Function.leftLim f s := hLs_eq.symm
          · rcases hjump with ⟨hLjump, hvs', hfs_eq, hstrict⟩
            have hspos : (0 : I) < s := lt_of_le_of_lt bot_le hvs
            have hne : NeBot (𝓝[<] s) := nhdsLT_neBot_of_pos_path hspos
            let _ := hne
            have hlim_s : Tendsto f (𝓝[<] s) (𝓝 (Function.leftLim f s)) :=
              (isCadlag f).tendsto_nhdsLT_leftLim s
            have hLv_le_Ls : Function.leftLim f v ≤ Function.leftLim f s := by
              apply ge_of_tendsto hlim_s
              filter_upwards [self_mem_nhdsWithin,
                mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hvs)] with w hws hvw
              exact (hstrict w hvw.le hws).le
            have hLs_le_Lv : Function.leftLim f s ≤ Function.leftLim f v := by
              rw [← hfs_eq]
              exact hf.leftLim_le s
            exact le_antisymm hLv_le_Ls hLs_le_Lv
        have hv_prec : Prec f v u := ⟨lt_trans hvs hs_prec.1, by
          rw [hLv_eq]
          exact hpath_ge⟩
        exact hnot (sInf_le ⟨hv_prec, hLv_eq⟩)
      have hright_le : v ≤ sInf P_R := by
        apply le_sInf
        intro w hw
        rcases hw with ⟨huw, hfw⟩
        by_contra hnot
        have hwv : w < v := lt_of_not_ge hnot
        have hv_gt_u : u < v := lt_trans huw hwv
        have hminvu : min v u = u := min_eq_right hv_gt_u.le
        have hmaxvu : max v u = v := max_eq_left hv_gt_u.le
        have hpath_lt : pathInf f (min v u) (max v u) < Function.leftLim f s := by
          have h1 : pathInf f u v ≤ f w := pathInf_le ⟨huw.le, hwv.le⟩
          have h2 : pathInf f u v < Function.leftLim f s := lt_of_le_of_lt h1 hfw
          simpa [hminvu, hmaxvu] using h2
        have hstrict := hf.looptreeDist_lt_of_pathInf_lt hs_prec (v := v) hpath_lt
        linarith [hvu, heq, hstrict]
      exact ⟨by rw [hBL]; exact hleft_le, by rw [hBR]; exact hright_le⟩
    · have hlt_eps : ε < looptreeDist 1 f s u :=
        lt_of_le_of_ne hs_dist (Ne.symm heq)
      let T : Set I := insert u {w : I | s < w ∧ Prec f w u}
      let t : I := sInf T
      have ht_def : ballNextAncestor f u s = t := rfl
      have hT_nonempty : T.Nonempty := ⟨u, Set.mem_insert u _⟩
      have hT_sub : ∀ w ∈ T, s < w ∧ w ≤ u := by
        intro w hw
        rcases hw with hwu | ⟨hsw, hpw⟩
        · subst w
          exact ⟨hs_prec.1, le_rfl⟩
        · exact ⟨hsw, hpw.1.le⟩
      have hg_cont : Continuous (fun w : I => looptreeDist 1 f w u) :=
        continuous_looptreeDist_left hf u
      have hg_s_gt : ε < looptreeDist 1 f s u := hlt_eps
      have hgt_ev_nhds : ∀ᶠ w in 𝓝 s, ε < looptreeDist 1 f w u :=
        hg_cont.continuousAt.eventually (Ioi_mem_nhds hg_s_gt)
      obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff.mp hgt_ev_nhds
      let r : ℝ := min (u : ℝ) ((s : ℝ) + δ / 2)
      have hsr : (s : ℝ) < r := by
        dsimp [r]
        exact lt_min hs_prec.1 (by linarith)
      have hru : r ≤ (u : ℝ) := min_le_left _ _
      let w0 : I := ⟨r, le_trans s.2.1 hsr.le, le_trans hru u.2.2⟩
      have hs_w0 : s < w0 := Subtype.mk_lt_mk.mpr hsr
      have hw0_le_u : w0 ≤ u := Subtype.mk_le_mk.mpr hru
      have hdist_w0 : dist w0 s < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hnonneg : 0 ≤ r - (s : ℝ) := by linarith
        rw [abs_of_nonneg hnonneg]
        have hle : r - (s : ℝ) ≤ δ / 2 := by
          have : r ≤ (s : ℝ) + δ / 2 := min_le_right _ _
          linarith
        linarith
      have hno_anc_before_w0 : ∀ w, s < w → w < w0 → ¬ Prec f w u := by
        intro w hsw hww0 hprec_w
        have hgt : ε < looptreeDist 1 f w u := by
          apply hδball
          rw [Subtype.dist_eq, Real.dist_eq]
          have h1 : (s : ℝ) ≤ (w : ℝ) := hsw.le
          have h2 : (w : ℝ) ≤ (w0 : ℝ) := hww0.le
          have hdist' : dist w0 s < δ := hdist_w0
          rw [Subtype.dist_eq, Real.dist_eq] at hdist'
          rw [abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (w0 : ℝ) from hs_w0.le))] at hdist'
          rw [abs_of_nonneg (sub_nonneg.mpr h1)]
          linarith
        have hmemS : w ∈ S := ⟨hprec_w, hgt.le⟩
        have hwle_s : w ≤ s := hs_upper w hmemS
        exact (not_lt_of_ge hwle_s) hsw
      have hT_ge_w0 : ∀ w ∈ T, w0 ≤ w := by
        intro w hw
        rcases hw with rfl | ⟨hsw, hpw⟩
        · exact hw0_le_u
        · by_contra hnot
          exact hno_anc_before_w0 w hsw (lt_of_not_ge hnot) hpw
      have hw0_le_t : w0 ≤ t := le_sInf hT_ge_w0
      have ht_gt_s : s < t := lt_of_lt_of_le hs_w0 hw0_le_t
      have ht_le_u : t ≤ u := sInf_le (Set.mem_insert u _)
      have hT_closed : IsClosed T := by
        rw [← isSeqClosed_iff_isClosed]
        intro seq a hseq hlim
        by_cases hau : a = u
        · rw [hau]
          exact Set.mem_insert u _
        · have hale_u : a ≤ u :=
            le_of_tendsto_of_tendsto' hlim tendsto_const_nhds (fun n => (hT_sub _ (hseq n)).2)
          have ha_lt_u : a < u := lt_of_le_of_ne hale_u hau
          have hw0_le_a : w0 ≤ a :=
            le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun n => hT_ge_w0 _ (hseq n))
          have hsa : s < a := lt_of_lt_of_le hs_w0 hw0_le_a
          have hprec_ev : ∀ᶠ n in atTop, Prec f (seq n) u := by
            filter_upwards [hlim.eventually (Iio_mem_nhds ha_lt_u)] with n hn
            rcases hseq n with hnu | hprec
            · exact (lt_irrefl _ (hnu ▸ hn)).elim
            · exact hprec.2
          have hprec_a : Prec f a u := Prec_of_tendsto hf ha_lt_u hlim hprec_ev
          rw [Set.mem_insert_iff]
          exact Or.inr ⟨hsa, hprec_a⟩
      have ht_mem : t ∈ T := hT_closed.sInf_mem hT_nonempty
      have ht_prec_or_eq : Prec f t u ∨ t = u := by
        rw [Set.mem_insert_iff] at ht_mem
        rcases ht_mem with h | h
        · exact Or.inr h
        · exact Or.inl h.2
      have hnext : ∀ w, s < w → w < t → ¬ Prec f w u := by
        intro w hsw hwt hpw
        have hmem : w ∈ T := by
          rw [Set.mem_insert_iff]
          exact Or.inr ⟨hsw, hpw⟩
        have hle : t ≤ w := sInf_le hmem
        exact (not_lt_of_ge hle) hwt
      have hconsec := hf.looptreeDist_eq_of_consecutive hs_prec ht_gt_s ht_prec_or_eq hnext
      have hht_eq : Function.leftLim f t = pathInf f s u := hconsec.1
      have hdist_decomp : looptreeDist 1 f s u =
          looptreeDist 1 f t u + cycleDist f s 0 (residual f s u) := hconsec.2
      let L : ℝ := Function.leftLim f s
      let H : ℝ := f s
      let h : ℝ := Function.leftLim f t
      let Dt : ℝ := looptreeDist 1 f t u
      let z : ℝ := ε - Dt
      have hDt_lt : Dt < ε := by
        by_cases htu_eq : t = u
        · have htu' : t = u := htu_eq
          dsimp [Dt]
          rw [htu', looptreeDist_self hf u]
          exact hε
        · have ht_prec : Prec f t u := by
            rcases ht_prec_or_eq with hp | heq_tu
            · exact hp
            · exact absurd heq_tu htu_eq
          by_contra hnot
          have hge : ε ≤ Dt := le_of_not_gt hnot
          have hmemS : t ∈ S := ⟨ht_prec, hge⟩
          have hle : t ≤ s := hs_upper t hmemS
          exact (not_lt_of_ge hle) ht_gt_s
      have hz_pos : 0 < z := sub_pos.mpr hDt_lt
      have hres_u : residual f s u = h - L := by
        unfold residual
        rw [ite_eq_left (Or.inl hs_prec), ← hht_eq]
      have hres_s : residual f s s = H - L := by
        unfold residual
        rw [ite_eq_left (Or.inr rfl), pathInf_self]
      have hL_le_h : L ≤ h := by
        rw [show h = pathInf f s u from hht_eq]
        exact hs_prec.2
      have hR_nonneg : 0 ≤ h - L := sub_nonneg.mpr hL_le_h
      have hh_le_H : h ≤ H := by
        have hres_le := residual_le_jump hf.leftLim_le s u
        rw [hres_u] at hres_le
        dsimp [H, L] at hres_le ⊢
        linarith
      have hcyc_eq : cycleDist f s 0 (residual f s u) = min (h - L) (H - h) := by
        unfold cycleDist
        rw [hres_u]
        rw [show |(0 : ℝ) - (h - L)| = h - L by
          rw [zero_sub, abs_neg, abs_of_nonneg hR_nonneg]]
        congr 1
        dsimp [H, L]
        ring
      have hz_cyc : z < cycleDist f s 0 (residual f s u) := by
        have hsum : Dt + z = ε := by dsimp [z, Dt]; ring
        rw [← hsum, hdist_decomp] at hlt_eps
        linarith
      have hz_lt_hL : z < h - L := by
        rw [hcyc_eq] at hz_cyc
        exact lt_of_lt_of_le hz_cyc (min_le_left _ _)
      have hz_lt_Hh : z < H - h := by
        rw [hcyc_eq] at hz_cyc
        exact lt_of_lt_of_le hz_cyc (min_le_right _ _)
      have hL_lt_h : L < h := by linarith
      let P_L' : Set I := {w : I | s < w ∧ w ≤ u ∧
        f w ≤ Function.leftLim f t + (ε - looptreeDist 1 f t u)}
      let P_R' : Set I := {w : I | u < w ∧
        f w < Function.leftLim f t - (ε - looptreeDist 1 f t u)}
      have hBL' : ballLeft f u ε = sInf P_L' := by
        unfold ballLeft
        rw [ite_eq_right hsmall]
        dsimp only
        rw [hs_def, ite_eq_right heq]
        rw [ht_def]
      have hBR' : ballRight f u ε = sInf P_R' := by
        unfold ballRight
        rw [ite_eq_right hsmall]
        dsimp only
        rw [hs_def, ite_eq_right heq]
        rw [ht_def]
      have hPL_witness : ∃ w, w ∈ P_L' ∧ w < t := by
        have htpos : (0 : I) < t := lt_of_le_of_lt bot_le ht_gt_s
        have hne : NeBot (𝓝[<] t) := nhdsLT_neBot_of_pos_path htpos
        let _ := hne
        have hlim_t : Tendsto f (𝓝[<] t) (𝓝 (Function.leftLim f t)) :=
          (isCadlag f).tendsto_nhdsLT_leftLim t
        have hlt_hz : Function.leftLim f t < Function.leftLim f t + z :=
          lt_add_of_pos_right _ hz_pos
        have hev : ∀ᶠ w in 𝓝[<] t, f w ≤ Function.leftLim f t + z :=
          (hlim_t.eventually (Iio_mem_nhds hlt_hz)).mono fun _ h => h.le
        have hev_s : ∀ᶠ w in 𝓝[<] t, s < w :=
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht_gt_s)
        have hex : ∃ w, s < w ∧ w < t ∧ f w ≤ Function.leftLim f t + z := by
          have hevall := (hev.and (hev_s.and self_mem_nhdsWithin)).exists
          rcases hevall with ⟨w, hw1, hw2, hw3⟩
          exact ⟨w, hw2, hw3, hw1⟩
        obtain ⟨w, hsw, hwt, hfw⟩ := hex
        refine ⟨w, ⟨hsw, (lt_of_lt_of_le hwt ht_le_u).le, ?_⟩, hwt⟩
        have hconv : Function.leftLim f t + z =
            Function.leftLim f t + (ε - looptreeDist 1 f t u) := by
          dsimp [z, Dt]
        rw [← hconv]
        exact hfw
      have ha_le_t : sInf P_L' ≤ t := by
        obtain ⟨w, hwPL, hwt⟩ := hPL_witness
        exact (sInf_le hwPL).trans hwt.le
      have hleft_le' : sInf P_L' ≤ v := by
        by_contra hnot
        have hv_lt_a : v < sInf P_L' := lt_of_not_ge hnot
        by_cases hvs : v < s
        · have hv_le_u : v ≤ u := (lt_trans hvs hs_prec.1).le
          have hminv : min v u = v := min_eq_left hv_le_u
          have hmaxu : max v u = u := max_eq_right hv_le_u
          have hpath_le_L : pathInf f (min v u) (max v u) ≤ L := by
            have h1 : pathInf f v u ≤ pathInf f v s :=
              pathInf_antitone_right hvs.le hs_prec.1.le
            have h2 : pathInf f v s ≤ Function.leftLim f s := pathInf_le_leftLim hvs
            simpa [hminv, hmaxu] using le_trans h1 h2
          have hle := hf.looptreeDist_le_of_pathInf_le hs_prec (v := v) hpath_le_L
          linarith [hvu, hlt_eps, hle]
        · have hsv : s ≤ v := le_of_not_gt hvs
          have hvt : v < t := lt_of_lt_of_le hv_lt_a ha_le_t
          have hpath_v_eq : pathInf f v u = h := by
            rw [pathInf_eq_of_between hf hs_prec ht_gt_s ht_prec_or_eq hnext v hsv hvt,
              ← hht_eq]
          have hm_gt : h + z < pathInf f s v := by
            by_contra hnotle
            have hle_hz : pathInf f s v ≤ h + z := le_of_not_gt hnotle
            obtain ⟨w, hwmem, hfw⟩ := pathInf_attained hf hsv
            have hsw : s < w := by
              by_cases hws_eq : w = s
              · exfalso
                subst w
                have hHs : H ≤ h + z := by
                  dsimp [H]
                  rw [hfw]
                  exact hle_hz
                linarith
              · exact lt_of_le_of_ne hwmem.1 (Ne.symm hws_eq)
            have hwu : w ≤ u := le_trans hwmem.2 (le_of_lt (lt_of_lt_of_le hvt ht_le_u))
            have hw_cond : f w ≤ Function.leftLim f t + (ε - looptreeDist 1 f t u) := by
              have h1 : f w ≤ h + z := by rw [hfw]; exact hle_hz
              have hconv : h + z = Function.leftLim f t + (ε - looptreeDist 1 f t u) := by
                dsimp [h, z, Dt]
              rw [← hconv]
              exact h1
            have hwPL : w ∈ P_L' := ⟨hsw, hwu, hw_cond⟩
            have hle_a : sInf P_L' ≤ v :=
              le_trans (sInf_le hwPL) hwmem.2
            exact (not_lt_of_ge hle_a) hv_lt_a
          have hres_v : residual f s v = pathInf f s v - L := by
            by_cases hsv_eq : s = v
            · subst v
              rw [hres_s, pathInf_self]
            · have hsv_lt : s < v := lt_of_le_of_ne hsv hsv_eq
              have hprec_sv : Prec f s v := ⟨hsv_lt, by
                have hle_inf : pathInf f s u ≤ pathInf f s v :=
                  pathInf_antitone_right hsv_lt.le (le_of_lt (lt_of_lt_of_le hvt ht_le_u))
                have hL_le_h' : L ≤ h := hL_le_h
                rw [show h = pathInf f s u from hht_eq] at hL_le_h'
                exact le_trans hL_le_h' hle_inf⟩
              unfold residual
              rw [ite_eq_left (Or.inl hprec_sv)]
          have hcyc_v_gt : z < cycleDist f s (residual f s v) (residual f s u) := by
            rw [hres_v, hres_u]
            have hm_ge_h : h ≤ pathInf f s v := le_of_lt (lt_trans (by linarith [hz_pos]) hm_gt)
            have hm_le_H : pathInf f s v ≤ H := by
              dsimp [H]
              exact pathInf_le (s := s) (t := v) (u := s) ⟨le_rfl, hsv⟩
            have habs : |(pathInf f s v - L) - (h - L)| = pathInf f s v - h := by
              rw [show (pathInf f s v - L) - (h - L) = pathInf f s v - h by ring]
              exact abs_of_nonneg (sub_nonneg.mpr hm_ge_h)
            unfold cycleDist
            rw [habs]
            have h1 : z < pathInf f s v - h := by linarith
            have h2 : z < f s - Function.leftLim f s - (pathInf f s v - h) := by
              have hcomp : f s - Function.leftLim f s - (pathInf f s v - h) =
                  H - pathInf f s v + (h - L) := by dsimp [H, L]; ring
              rw [hcomp]
              have hHm : 0 ≤ H - pathInf f s v := by linarith
              linarith
            exact lt_min h1 h2
          have hminvu : min v u = v := min_eq_left (le_of_lt (lt_of_lt_of_le hvt ht_le_u))
          have hmaxvu : max v u = u := max_eq_right (le_of_lt (lt_of_lt_of_le hvt ht_le_u))
          have hpath_cond : pathInf f (min v u) (max v u) ≤ Function.leftLim f t := by
            rw [hminvu, hmaxvu, hpath_v_eq]
          have hcyc_le := hf.looptreeDist_add_cycleDist_le (s := s) (t := t) (u := u) (v := v)
            hs_prec ht_gt_s ht_prec_or_eq hpath_cond
          have hDv_gt : ε < looptreeDist 1 f v u := by
            have hsum : looptreeDist 1 f t u + z = ε := by dsimp [z, Dt]; ring
            linarith [hcyc_le, hcyc_v_gt]
          linarith
      have hright_le' : v ≤ sInf P_R' := by
        apply le_sInf
        intro w hw
        rcases hw with ⟨huw, hfw⟩
        by_contra hnot
        have hwv : w < v := lt_of_not_ge hnot
        have huv : u < v := lt_trans huw hwv
        have hfw' : f w < h - z := by
          have hconv : Function.leftLim f t - (ε - looptreeDist 1 f t u) = h - z := by
            dsimp [h, z, Dt]
          rw [← hconv]
          exact hfw
        have hm_lt : pathInf f u v < h - z := by
          have hle : pathInf f u v ≤ f w := pathInf_le ⟨huw.le, hwv.le⟩
          linarith
        have hm_lt_h : pathInf f u v < h := lt_of_lt_of_le hm_lt (by linarith [hz_pos])
        have hminvu : min v u = u := min_eq_right (le_of_lt huv)
        have hmaxvu : max v u = v := max_eq_left (le_of_lt huv)
        have hpath_cond : pathInf f (min v u) (max v u) ≤ Function.leftLim f t := by
          rw [hminvu, hmaxvu]
          exact hm_lt_h.le
        have hcyc_le := hf.looptreeDist_add_cycleDist_le (s := s) (t := t) (u := u) (v := v)
          hs_prec ht_gt_s ht_prec_or_eq hpath_cond
        have hpath_sv : pathInf f s v = pathInf f u v := by
          have hsplit := pathInf_split (f := f) hs_prec.1.le (le_of_lt huv)
          rw [hsplit, ← hht_eq]
          exact min_eq_right hm_lt_h.le
        have hres_v : residual f s v = max (pathInf f u v - L) 0 := by
          rw [residual_eq_posPart hf.leftLim_le (le_of_lt (lt_trans hs_prec.1 huv)), hpath_sv]
        have hRv_le : residual f s v ≤ h - L := by
          rw [hres_v]
          apply max_le
          · linarith [hm_lt_h]
          · linarith [hR_nonneg]
        have hdiff_ge : |residual f s v - residual f s u| = h - L - residual f s v := by
          rw [hres_u]
          rw [show residual f s v - (h - L) = -(h - L - residual f s v) by ring,
            abs_neg, abs_of_nonneg (sub_nonneg.mpr hRv_le)]
        have hdiff_gt : z < h - L - residual f s v := by
          rw [hres_v]
          by_cases hmL : pathInf f u v - L ≤ 0
          · rw [max_eq_right hmL]
            linarith [hz_lt_hL]
          · have hmLpos : 0 < pathInf f u v - L := lt_of_not_ge hmL
            rw [max_eq_left hmLpos.le]
            linarith [hm_lt]
        have hcomp_gt : z < f s - Function.leftLim f s - (h - L - residual f s v) := by
          have hcomp : f s - Function.leftLim f s - (h - L - residual f s v) =
              (H - h) + residual f s v := by dsimp [H, L]; ring
          rw [hcomp]
          have hres_nonneg : 0 ≤ residual f s v := residual_nonneg hf.leftLim_le s v
          linarith [hz_lt_Hh, hres_nonneg]
        have hcyc_v_gt : z < cycleDist f s (residual f s v) (residual f s u) := by
          unfold cycleDist
          rw [hdiff_ge]
          exact lt_min hdiff_gt hcomp_gt
        have hDv_gt : ε < looptreeDist 1 f v u := by
          have hsum : looptreeDist 1 f t u + z = ε := by dsimp [z, Dt]; ring
          linarith [hcyc_le, hcyc_v_gt]
        linarith
      exact ⟨by rw [hBL']; exact hleft_le', by rw [hBR']; exact hright_le'⟩

end LevyMaps
