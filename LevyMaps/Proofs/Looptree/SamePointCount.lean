module

public import LevyMaps.Proofs.Theorem12.RegularBridge
public import LevyMaps.Proofs.Theorem12.SeparatingPair
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.SuccPred.ENat

/-!
# The number of times that code one point of the looptree
-/

set_option autoImplicit false

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
open scoped NNReal ENNReal unitInterval


private lemma samePointCount_leftLim_zero {f : D 1 ℝ} (hf : RegularExcursion f) :
    Function.leftLim f (0 : I) = 0 := by
  rw [leftLim_eq_of_isBot (f := f) (a := (0 : I)) (fun b : I => b.2.1), hf.zero]

private lemma samePointCount_leftLim_one {f : D 1 ℝ} (hf : RegularExcursion f) :
    Function.leftLim f (1 : I) = 0 := by
  have hle : Function.leftLim f 1 ≤ 0 := by
    simpa [hf.one] using hf.leftLim_le 1
  have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨(0 : I), by simp⟩
  have hlim := (isCadlag f).tendsto_nhdsLT_leftLim (1 : I)
  have hev : ∀ᶠ t in 𝓝[<] (1 : I), (0 : ℝ) ≤ f t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    by_cases h0 : (t : ℝ) = 0
    · have ht0 : t = 0 := Subtype.ext h0
      rw [ht0, hf.zero]
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
      have ht1 : (t : ℝ) < 1 := ht
      exact le_trans (hf.pos t htpos ht1).le (hf.leftLim_le t)
  have hge : 0 ≤ Function.leftLim f 1 := ge_of_tendsto hlim hev
  exact le_antisymm hle hge

private lemma samePointCount_leftLim_eq_of_min {f : D 1 ℝ} (hf : RegularExcursion f) {a b : I}
    (hab : a < b) (hmin : f a = f b ∧ ∀ t, a ≤ t → t ≤ b → f a ≤ f t) :
    Function.leftLim f a = f a ∧ Function.leftLim f b = f b := by
  constructor
  · apply le_antisymm (hf.leftLim_le a)
    by_contra hnot
    have hlt : Function.leftLim f a < f a := lt_of_not_ge hnot
    obtain ⟨q, haq, hqb, hfq⟩ := hf.exists_lt_after a hlt b hab
    have hle : f a ≤ f q := hmin.2 q haq.le hqb.le
    linarith
  · apply le_antisymm (hf.leftLim_le b)
    by_contra hnot
    have hlt : Function.leftLim f b < f b := lt_of_not_ge hnot
    obtain ⟨q, haq, hqb, hfq⟩ := hf.exists_lt_before b hlt a hab
    have hle : f a ≤ f q := hmin.2 q haq.le hqb.le
    have hlt' : Function.leftLim f b < f a := by simpa [hmin.1] using hlt
    linarith

private lemma samePointCount_leftLim_eq_of_jump {f : D 1 ℝ} (hf : RegularExcursion f) {a b : I}
    (hab : a < b) (hfb : f b = Function.leftLim f a)
    (hstrict : ∀ t, a ≤ t → t < b → Function.leftLim f a < f t) :
    Function.leftLim f b = f b := by
  apply le_antisymm (hf.leftLim_le b)
  by_contra hnot
  have hlt : Function.leftLim f b < f b := lt_of_not_ge hnot
  obtain ⟨q, haq, hqb, hfq⟩ := hf.exists_lt_before b hlt a hab
  have hlt' : Function.leftLim f b < Function.leftLim f a := by
    rw [hfb] at hlt
    exact hlt
  have := hstrict q haq.le hqb
  linarith

private lemma samePointCount_leftLim_right_eq {f : D 1 ℝ} (hf : RegularExcursion f) {a b : I}
    (hab : a < b) (h : SamePoint f a b) : Function.leftLim f b = f b := by
  rcases h with hmin | hjump
  · exact (samePointCount_leftLim_eq_of_min hf hab hmin).2
  · rcases hjump with ⟨_, _, hfb, hstrict⟩
    exact samePointCount_leftLim_eq_of_jump hf hab hfb hstrict

private lemma samePointCount_value_right_eq_leftLim_left {f : D 1 ℝ} (hf : RegularExcursion f)
    {a b : I} (hab : a < b) (h : SamePoint f a b) : f b = Function.leftLim f a := by
  rcases h with hmin | hjump
  · have hla := (samePointCount_leftLim_eq_of_min hf hab hmin).1
    rw [hla, hmin.1]
  · exact hjump.2.2.1

private lemma samePointCount_jump_right {f : D 1 ℝ} (hf : RegularExcursion f) {a b : I}
    (hab : a < b) (hj : Function.leftLim f a < f a) (h : SamePoint f a b) :
    f b = Function.leftLim f a ∧ ∀ t, a ≤ t → t < b → Function.leftLim f a < f t := by
  rcases h with hmin | hjump
  · exfalso
    obtain ⟨q, haq, hqb, hfq⟩ := hf.exists_lt_after a hj b hab
    have hle := hmin.2 q haq.le hqb.le
    linarith
  · exact ⟨hjump.2.2.1, hjump.2.2.2⟩

private lemma samePointCount_leftLim_le_on {f : D 1 ℝ} (hf : RegularExcursion f) {a b : I}
    (hab : a < b) (h : SamePoint f a b) :
    ∀ t, a ≤ t → t ≤ b → Function.leftLim f a ≤ f t := by
  intro t hat htb
  rcases h with hmin | hjump
  · have hla := (samePointCount_leftLim_eq_of_min hf hab hmin).1
    rw [hla]
    exact hmin.2 t hat htb
  · rcases hjump with ⟨_, _, hfb, hstrict⟩
    rcases eq_or_lt_of_le htb with heq | hlt
    · rw [heq, hfb]
    · exact le_of_lt (hstrict t hat hlt)

private lemma samePointCount_jump_unique_after {f : D 1 ℝ} (hf : RegularExcursion f) {s a b : I}
    (hsj : Function.leftLim f s < f s) (hsa : s < a) (ha : SamePoint f s a)
    (hsb : s < b) (hb : SamePoint f s b) : a = b := by
  have ha' := samePointCount_jump_right hf hsa hsj ha
  have hb' := samePointCount_jump_right hf hsb hsj hb
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have := hb'.2 a (le_of_lt hsa) hlt
    linarith [ha'.1]
  · exact heq
  · have := ha'.2 b (le_of_lt hsb) hgt
    linarith [hb'.1]

private noncomputable def samePointCount_firstPassage (f : D 1 ℝ) (start : I) (y : ℝ) : I :=
  sInf {t : I | start ≤ t ∧ f t ≤ y}

private lemma samePointCount_firstPassage_bddBelow (f : D 1 ℝ) (start : I) (y : ℝ) :
    BddBelow {t : I | start ≤ t ∧ f t ≤ y} :=
  ⟨start, fun _ ht => ht.1⟩

private lemma samePointCount_firstPassage_le_of_mem {f : D 1 ℝ} {start t : I} {y : ℝ}
    (hstart : start ≤ t) (hft : f t ≤ y) :
    samePointCount_firstPassage f start y ≤ t :=
  csInf_le (samePointCount_firstPassage_bddBelow f start y) ⟨hstart, hft⟩

private lemma samePointCount_firstPassage_strict_before {f : D 1 ℝ} {start s : I} {y : ℝ}
    (hsstart : start ≤ s) (hs : s < samePointCount_firstPassage f start y) : y < f s := by
  by_contra hle
  have hmem : s ∈ {t : I | start ≤ t ∧ f t ≤ y} := ⟨hsstart, le_of_not_gt hle⟩
  have hleinf : samePointCount_firstPassage f start y ≤ s :=
    csInf_le (samePointCount_firstPassage_bddBelow f start y) hmem
  exact not_lt_of_ge hleinf hs

private lemma samePointCount_firstPassage_spec {f : D 1 ℝ} {start : I} {y : ℝ}
    (hne : ({t : I | start ≤ t ∧ f t ≤ y}).Nonempty) :
    start ≤ samePointCount_firstPassage f start y ∧
      f (samePointCount_firstPassage f start y) ≤ y := by
  let S := {t : I | start ≤ t ∧ f t ≤ y}
  let t0 := sInf S
  have hbdd : BddBelow S := samePointCount_firstPassage_bddBelow f start y
  have hstart_le : start ≤ t0 := le_csInf hne (fun t ht => ht.1)
  refine ⟨hstart_le, ?_⟩
  by_cases ht1 : t0 = (1 : I)
  · have hmem : (1 : I) ∈ S := by
      by_contra hnot
      obtain ⟨s, hs⟩ := hne
      have hs1 : (1 : I) ≤ s := by
        rw [← ht1]
        exact csInf_le hbdd hs
      have hseq : s = 1 := le_antisymm s.2.2 hs1
      exact hnot (hseq ▸ hs)
    change f t0 ≤ y
    rw [ht1]
    exact hmem.2
  · obtain ⟨u, _hu_anti, hu_tend, hu_mem⟩ := exists_seq_tendsto_sInf hne hbdd
    have hft_le : f t0 ≤ y := by
      by_cases hsome : ∃ n, u n = t0
      · obtain ⟨n, hn⟩ := hsome
        rw [← hn]
        exact (hu_mem n).2
      · have hgt : ∀ n, t0 < u n := by
          intro n
          exact lt_of_le_of_ne (csInf_le hbdd (hu_mem n))
            (fun h => hsome ⟨n, h.symm⟩)
        have hwithin : Tendsto u atTop (𝓝[>] t0) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨hu_tend, Eventually.of_forall hgt⟩
        have hcont : ContinuousWithinAt f (Ioi t0) t0 := (isCadlag f).isRightContinuous t0
        have hftend : Tendsto (fun n => f (u n)) atTop (𝓝 (f t0)) :=
          hcont.tendsto.comp hwithin
        exact le_of_tendsto hftend (Eventually.of_forall fun n => (hu_mem n).2)
    change f t0 ≤ y at hft_le
    exact hft_le

private lemma samePointCount_firstPassage_value_of_regular {f : D 1 ℝ} (hf : RegularExcursion f)
    {start : I} {y : ℝ} (hne : ({t : I | start ≤ t ∧ f t ≤ y}).Nonempty)
    (hstrict : start < samePointCount_firstPassage f start y) :
    f (samePointCount_firstPassage f start y) = y := by
  let t := samePointCount_firstPassage f start y
  have hspec := samePointCount_firstPassage_spec (f := f) (start := start) (y := y) hne
  have hle : f t ≤ y := hspec.2
  apply le_antisymm hle
  by_contra hle_y
  have hfty : f t < y := lt_of_not_ge hle_y
  by_cases hjump : Function.leftLim f t < f t
  · have hleft_lt : Function.leftLim f t < y := lt_trans hjump hfty
    obtain ⟨q, hstartq, hqt, hfq⟩ := hf.exists_lt_before t hjump start hstrict
    have hq : q ∈ {t : I | start ≤ t ∧ f t ≤ y} :=
      ⟨hstartq.le, le_of_lt (lt_trans hfq hleft_lt)⟩
    have hleinf : t ≤ q := csInf_le (samePointCount_firstPassage_bddBelow f start y) hq
    exact not_lt_of_ge hleinf hqt
  · have hcont : Function.leftLim f t = f t := le_antisymm (hf.leftLim_le t) (le_of_not_gt hjump)
    have htpos : (0 : I) < t := lt_of_le_of_lt bot_le hstrict
    have hnebot : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨(0 : I), htpos⟩
    let _ := hnebot
    have hev : ∀ᶠ s in 𝓝[<] t, f s < y :=
      ((isCadlag f).tendsto_nhdsLT_leftLim t).eventually
        (Iio_mem_nhds (by simpa [hcont] using hfty))
    have hev2 : ∀ᶠ s in 𝓝[<] t, start < s :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hstrict)
    obtain ⟨q, hfq, hstartq, hqt⟩ := (hev.and (hev2.and self_mem_nhdsWithin)).exists
    have hq : q ∈ {t : I | start ≤ t ∧ f t ≤ y} := ⟨hstartq.le, le_of_lt hfq⟩
    have hleinf : t ≤ q := csInf_le (samePointCount_firstPassage_bddBelow f start y) hq
    exact not_lt_of_ge hleinf hqt

/-- For a regular excursion, at most two other times code the same point as `s`. -/
theorem RegularExcursion.encard_samePoint_le {f : D 1 ℝ} (hf : RegularExcursion f) (s : I) :
    {t : I | (t < s ∧ SamePoint f t s) ∨ (s < t ∧ SamePoint f s t)}.encard ≤ 2 := by
  let S : Set I := {t : I | (t < s ∧ SamePoint f t s) ∨ (s < t ∧ SamePoint f s t)}
  change S.encard ≤ 2
  by_contra hle
  have hlt : (2 : ℕ∞) < S.encard := lt_of_not_ge hle
  have h3 : (3 : ℕ∞) ≤ S.encard := by
    have := (ENat.natCast_add_one_le_iff (m := 2) (n := S.encard)).mpr hlt
    norm_num at this
    exact this
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_encard_eq h3
  rw [Set.encard_eq_three] at hTcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hTcard
  have ha : a ∈ S := hTS (by simp)
  have hb : b ∈ S := hTS (by simp)
  have hc : c ∈ S := hTS (by simp)
  have hne_s : ∀ t ∈ S, t ≠ s := by
    intro t ht heq
    subst heq
    rcases ht with ⟨h, _⟩ | ⟨h, _⟩
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
  by_cases hsj : Function.leftLim f s < f s
  · have hnot_lt : ∀ t, t ∈ S → ¬ t < s := by
      intro t ht hts
      rcases ht with ⟨_, hsp⟩ | ⟨hst, _⟩
      · have heq := samePointCount_leftLim_right_eq hf hts hsp
        linarith
      · exact (lt_asymm hts hst)
    have hsa : s < a := by
      have hle : s ≤ a := le_of_not_gt (hnot_lt a ha)
      exact lt_of_le_of_ne hle (Ne.symm (hne_s a ha))
    have hsb : s < b := by
      have hle : s ≤ b := le_of_not_gt (hnot_lt b hb)
      exact lt_of_le_of_ne hle (Ne.symm (hne_s b hb))
    have haS : SamePoint f s a := by
      rcases ha with ⟨h, _⟩ | ⟨_, hsp⟩
      · exact (lt_asymm hsa h).elim
      · exact hsp
    have hbS : SamePoint f s b := by
      rcases hb with ⟨h, _⟩ | ⟨_, hsp⟩
      · exact (lt_asymm hsb h).elim
      · exact hsp
    have heqab := samePointCount_jump_unique_after hf hsj hsa haS hsb hbS
    exact hab heqab
  · have hleft_s : Function.leftLim f s = f s :=
      le_antisymm (hf.leftLim_le s) (le_of_not_gt hsj)
    classical
    let F : Finset I := {s, a, b, c}
    have hsa_ne : s ≠ a := (hne_s a ha).symm
    have hsb_ne : s ≠ b := (hne_s b hb).symm
    have hsc_ne : s ≠ c := (hne_s c hc).symm
    have hcard : F.card = 4 := by
      have h1 : s ∉ ({a, b, c} : Finset I) := by simp [hsa_ne, hsb_ne, hsc_ne]
      have h2 : a ∉ ({b, c} : Finset I) := by simp [hab, hac]
      have h3 : b ∉ ({c} : Finset I) := by simp [hbc]
      change ({s, a, b, c} : Finset I).card = 4
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3, Finset.card_singleton]
    let l := F.sort
    have hlen : l.length = 4 := by
      dsimp [l]
      rw [Finset.length_sort]
      exact hcard
    have h0 : 0 < l.length := by omega
    have h1 : 1 < l.length := by omega
    have h2 : 2 < l.length := by omega
    have h3' : 3 < l.length := by omega
    let t1 := l.get ⟨0, h0⟩
    let t2 := l.get ⟨1, h1⟩
    let t3 := l.get ⟨2, h2⟩
    let t4 := l.get ⟨3, h3'⟩
    have hmono : StrictMono l.get := by
      simpa [l] using (Finset.sortedLT_sort F).strictMono_get
    have ht12 : t1 < t2 := hmono (by simp : (⟨0, h0⟩ : Fin l.length) < ⟨1, h1⟩)
    have ht23 : t2 < t3 := hmono (by simp : (⟨1, h1⟩ : Fin l.length) < ⟨2, h2⟩)
    have ht34 : t3 < t4 := hmono (by simp : (⟨2, h2⟩ : Fin l.length) < ⟨3, h3'⟩)
    have memF : ∀ i : Fin l.length, l.get i ∈ F := by
      intro i
      have hmem : l.get i ∈ l := List.get_mem l i
      have hmem' : l.get i ∈ F.sort (· ≤ ·) := by simpa only [l] using hmem
      exact (Finset.mem_sort (s := F) (r := (· ≤ ·))).mp hmem'
    have hprop : ∀ u ∈ F, u = s ∨ u ∈ S := by
      intro u hu
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ha
      · exact Or.inr hb
      · exact Or.inr hc
    have P1 : t1 = s ∨ t1 ∈ S := hprop t1 (memF ⟨0, h0⟩)
    have P2 : t2 = s ∨ t2 ∈ S := hprop t2 (memF ⟨1, h1⟩)
    have P3 : t3 = s ∨ t3 ∈ S := hprop t3 (memF ⟨2, h2⟩)
    have P4 : t4 = s ∨ t4 ∈ S := hprop t4 (memF ⟨3, h3'⟩)
    have hs_mem_l : s ∈ l := by
      have hsF : s ∈ F := by simp [F]
      have hsF' : s ∈ F.sort (· ≤ ·) :=
        (Finset.mem_sort (s := F) (r := (· ≤ ·))).mpr hsF
      simpa [l] using hsF'
    obtain ⟨ks, hks⟩ := List.mem_iff_get.mp hs_mem_l
    have ht1_le_s : t1 ≤ s := by
      rw [← hks]
      exact hmono.monotone (Fin.le_iff_val_le_val.mpr (by simp))
    have hs_le_t4 : s ≤ t4 := by
      rw [← hks]
      have hk3 : (ks : ℕ) ≤ 3 := by
        have := ks.isLt
        omega
      exact hmono.monotone (Fin.le_iff_val_le_val.mpr (by simpa using hk3))
    have left_seg : ∀ u, u ∈ S → u < s →
        Function.leftLim f u = f s ∧ ∀ v, u ≤ v → v ≤ s → f s ≤ f v := by
      intro u hu hus
      have hsp : SamePoint f u s := by
        rcases hu with ⟨_, h⟩ | ⟨hsu, _⟩
        · exact h
        · exact (lt_asymm hus hsu).elim
      have hfsu : f s = Function.leftLim f u :=
        samePointCount_value_right_eq_leftLim_left hf hus hsp
      refine ⟨hfsu.symm, ?_⟩
      intro v huv hvs
      have hle := samePointCount_leftLim_le_on hf hus hsp v huv hvs
      rwa [← hfsu] at hle
    have right_seg : ∀ u, u ∈ S → s < u →
        f u = f s ∧ ∀ v, s ≤ v → v ≤ u → f s ≤ f v := by
      intro u hu hsu
      have hsp : SamePoint f s u := by
        rcases hu with ⟨hus, _⟩ | ⟨_, h⟩
        · exact (lt_asymm hsu hus).elim
        · exact h
      have hfu : f u = Function.leftLim f s :=
        samePointCount_value_right_eq_leftLim_left hf hsu hsp
      refine ⟨?_, ?_⟩
      · rw [hfu, hleft_s]
      · intro v hsv hvu
        have hle := samePointCount_leftLim_le_on hf hsu hsp v hsv hvu
        rwa [hleft_s] at hle
    have hge_interval : ∀ v, t1 ≤ v → v ≤ t4 → f s ≤ f v := by
      intro v ht1v hvt4
      by_cases h1s : t1 = s
      · have ht14 : t1 < t4 := ht12.trans (ht23.trans ht34)
        have hst4 : s < t4 := by rwa [h1s] at ht14
        have hsv : s ≤ v := by rwa [h1s] at ht1v
        have ht4S : t4 ∈ S := by
          rcases P4 with h | h
          · exact (ne_of_gt hst4 h).elim
          · exact h
        exact (right_seg t4 ht4S hst4).2 v hsv hvt4
      · have ht1S : t1 ∈ S := by
          rcases P1 with h | h
          · exact (h1s h).elim
          · exact h
        have ht1_lt_s : t1 < s := lt_of_le_of_ne ht1_le_s h1s
        have hleftseg := (left_seg t1 ht1S ht1_lt_s).2
        by_cases hvs : v ≤ s
        · exact hleftseg v ht1v hvs
        · have hsv : s ≤ v := le_of_not_ge hvs
          by_cases h4s : t4 = s
          · have hle : v ≤ s := by rw [h4s] at hvt4; exact hvt4
            exact (hvs hle).elim
          · have ht4S : t4 ∈ S := by
              rcases P4 with h | h
              · exact (h4s h).elim
              · exact h
            have hst4 : s < t4 := lt_of_le_of_ne hs_le_t4 (by intro h; exact h4s h.symm)
            exact (right_seg t4 ht4S hst4).2 v hsv hvt4
    have nonjump_mid : ∀ u, (u = s ∨ u ∈ S) → t1 < u → u < t4 →
        Function.leftLim f u = f u ∧ f u = f s := by
      intro u hu h1u hu4
      rcases hu with rfl | huS
      · exact ⟨hleft_s, rfl⟩
      · have hu_ne_s : u ≠ s := hne_s u huS
        have hnonj : Function.leftLim f u = f u := by
          by_cases hus : u < s
          · have hlu : Function.leftLim f u = f s := (left_seg u huS hus).1
            by_contra hne
            have hltu : Function.leftLim f u < f u :=
              lt_of_le_of_ne (hf.leftLim_le u) hne
            obtain ⟨q, h1q, hqu, hfq⟩ := hf.exists_lt_before u hltu t1 h1u
            have hle : f s ≤ f q :=
              hge_interval q (le_of_lt h1q) (le_trans (le_of_lt hqu) (le_of_lt hu4))
            rw [hlu] at hfq
            linarith
          · have hsu : s < u :=
              lt_of_le_of_ne (le_of_not_gt hus) (Ne.symm hu_ne_s)
            have hsp : SamePoint f s u := by
              rcases huS with ⟨hus, _⟩ | ⟨_, h⟩
              · exact (lt_asymm hsu hus).elim
              · exact h
            exact samePointCount_leftLim_right_eq hf hsu hsp
        refine ⟨hnonj, ?_⟩
        by_cases hus : u < s
        · have hlu : Function.leftLim f u = f s := (left_seg u huS hus).1
          rw [← hnonj, hlu]
        · have hsu : s < u :=
            lt_of_le_of_ne (le_of_not_gt hus) (Ne.symm hu_ne_s)
          have hsp : SamePoint f s u := by
            rcases huS with ⟨hus, _⟩ | ⟨_, h⟩
            · exact (lt_asymm hsu hus).elim
            · exact h
          have hfu : f u = Function.leftLim f s :=
            samePointCount_value_right_eq_leftLim_left hf hsu hsp
          rw [hfu, hleft_s]
    have hmid2 := nonjump_mid t2 P2 ht12 (ht23.trans ht34)
    have hmid3 := nonjump_mid t3 P3 (ht12.trans ht23) ht34
    have hloc2 : IsLocalMin f t2 := by
      filter_upwards [Icc_mem_nhds ht12 (ht23.trans ht34)] with v hv
      rw [hmid2.2]
      exact hge_interval v hv.1 hv.2
    have hloc3 : IsLocalMin f t3 := by
      filter_upwards [Icc_mem_nhds (ht12.trans ht23) ht34] with v hv
      rw [hmid3.2]
      exact hge_interval v hv.1 hv.2
    have h0t2 : 0 < (t2 : ℝ) :=
      lt_of_le_of_lt t1.2.1 (Subtype.coe_lt_coe.mpr ht12)
    have ht23r : (t2 : ℝ) < (t3 : ℝ) := Subtype.coe_lt_coe.mpr ht23
    have ht31 : (t3 : ℝ) < 1 :=
      lt_of_lt_of_le (Subtype.coe_lt_coe.mpr ht34) t4.2.2
    exact hf.localMin_ne t2 t3 h0t2 ht23r ht31 hloc2 hloc3
      (by rw [hmid2.2, hmid3.2])

/-- For a regular excursion, exactly one time after a jump time codes the same point. -/
theorem RegularExcursion.existsUnique_samePoint {f : D 1 ℝ} (hf : RegularExcursion f) {s : I}
    (hs : Function.leftLim f s < f s) : ∃! t : I, s < t ∧ SamePoint f s t := by
  have hs0 : (0 : I) < s := by
    by_contra hle
    have heq : s = 0 := le_antisymm (le_of_not_gt hle) s.2.1
    rw [heq, samePointCount_leftLim_zero hf, hf.zero] at hs
    exact lt_irrefl _ hs
  have hs1 : s < (1 : I) := by
    by_contra hle
    have heq : s = 1 := le_antisymm s.2.2 (le_of_not_gt hle)
    rw [heq, samePointCount_leftLim_one hf, hf.one] at hs
    exact lt_irrefl _ hs
  have hm_pos : 0 < Function.leftLim f s := hf.pos s hs0 hs1
  let m := Function.leftLim f s
  have hne : ({t : I | s ≤ t ∧ f t ≤ m}).Nonempty :=
    ⟨(1 : I), le_of_lt hs1, by rw [hf.one]; exact le_of_lt hm_pos⟩
  let b := samePointCount_firstPassage f s m
  have hbspec := samePointCount_firstPassage_spec (f := f) (start := s) (y := m) hne
  have hsb : s < b := by
    refine lt_of_le_of_ne hbspec.1 ?_
    intro hb_eq
    have hb' : s = samePointCount_firstPassage f s m := hb_eq
    have hle : f s ≤ m := by
      have h := hbspec.2
      rw [← hb'] at h
      exact h
    linarith
  have hfb : f b = m :=
    samePointCount_firstPassage_value_of_regular hf hne hsb
  have hstrict : ∀ t, s ≤ t → t < b → m < f t := by
    intro t hst htb
    exact samePointCount_firstPassage_strict_before (start := s) (s := t) (y := m) hst
      (by simpa [b] using htb)
  have hsame : SamePoint f s b :=
    Or.inr ⟨hs, hsb, hfb, hstrict⟩
  refine ⟨b, ⟨hsb, hsame⟩, ?_⟩
  intro t ht
  rcases ht with ⟨hst, hSame⟩
  exact samePointCount_jump_unique_after hf hs hst hSame hsb hsame

end LevyMaps
