module

public import LevyMaps.Proofs.Dimension.Symmetrisation
public import LevyMaps.Proofs.Looptree.Pseudometric
public import LevyMaps.Proofs.Looptree.RecordBarrier
public import BGW.Skorokhod.OptionalGaps

/-! # Small balls of the looptree at a typical point -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod BGW.Looptrees
open scoped NNReal ENNReal unitInterval

/-- A càdlàg path is continuous at almost every time. -/
theorem ae_leftLim_eq (f : D 1 ℝ) : ∀ᵐ v : I, Function.leftLim f v = f v := by
  rw [ae_iff]
  exact (countable_setOf_jump_ne f).measure_zero volume

private lemma ae_translation_avoids_null {B : Set ℝ} (hB : volume B = 0) (c : ℝ) :
    ∀ᵐ u : I, c + (u : ℝ) ∉ B := by
  rw [ae_iff, unitInterval.volume_apply]
  simp only [Classical.not_not]
  apply measure_mono_null (t := (fun x : ℝ => c + x) ⁻¹' B)
  · rintro x ⟨u, hu, rfl⟩
    exact hu
  · simpa using hB

/-- A property of almost every time holds at the image of almost every time by a rotation. -/
theorem ae_forall_rotate {p : I → Prop} (h : ∀ᵐ v : I, p v) (m : I) :
    ∀ᵐ u : I, ∀ v : I, ((v : ℝ) = m + u ∨ (v : ℝ) = m + u - 1) → p v := by
  classical
  rw [ae_iff] at h
  let B : Set ℝ := Subtype.val '' {v : I | ¬p v}
  have hB : volume B = 0 := by
    exact (unitInterval.volume_apply (s := {v : I | ¬p v})).symm.trans h
  have h₁ : ∀ᵐ u : I, ∀ v : I, (v : ℝ) = m + u → p v := by
    filter_upwards [ae_translation_avoids_null hB (m : ℝ)] with u hu v hv
    by_contra hp
    apply hu
    refine ⟨v, hp, ?_⟩
    exact hv
  have h₂ : ∀ᵐ u : I, ∀ v : I, (v : ℝ) = m + u - 1 → p v := by
    filter_upwards [ae_translation_avoids_null hB ((m : ℝ) - 1)] with u hu v hv
    by_contra hp
    apply hu
    refine ⟨v, hp, ?_⟩
    rw [hv]
    ring
  filter_upwards [h₁, h₂] with u hu₁ hu₂ v hv
  exact hv.elim (hu₁ v) (hu₂ v)

private lemma vervaatD_apply_of_lt (f : D 1 ℝ) {t q : I}
    (hq : (q : ℝ) = vervaatTime f + t) (ht : (vervaatTime f : ℝ) + t ≤ 1) :
    vervaatD f t = f q - ⨅ s, f s := by
  have hmem : (vervaatTime f : ℝ) + t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hq]
    exact q.2
  have hproj : Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t) = q := by
    apply Subtype.ext
    rw [Set.projIcc_of_mem zero_le_one hmem]
    exact hq.symm
  change (if (vervaatTime f : ℝ) + t ≤ 1 then
    f (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t)) - ⨅ s, f s else _) = _
  rw [ite_eq_left ht, hproj]

private lemma vervaatD_apply_of_gt (f : D 1 ℝ) (h0 : f 0 = 0) (h1 : f 1 = 0)
    {t q : I} (hq : (q : ℝ) = vervaatTime f + t - 1)
    (ht : 1 < (vervaatTime f : ℝ) + t) : vervaatD f t = f q - ⨅ s, f s := by
  have hmem : (vervaatTime f : ℝ) + t - 1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hq]
    exact q.2
  have hproj : Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t - 1) = q := by
    apply Subtype.ext
    rw [Set.projIcc_of_mem zero_le_one hmem]
    exact hq.symm
  change (if (vervaatTime f : ℝ) + t ≤ 1 then _ else
    f (Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t - 1)) +
      f 1 - (⨅ s, f s) - f 0) = _
  rw [ite_eq_right (not_le_of_gt ht), hproj, h0, h1]
  ring

private lemma vervaatD_wrap_val (f : D 1 ℝ) :
    (vervaatWrapTime f : ℝ) = 1 - vervaatTime f := by
  rw [vervaatWrapTime, Set.projIcc_of_mem zero_le_one]
  constructor <;> linarith [(vervaatTime f).2.1, (vervaatTime f).2.2]

private lemma vervaatD_jump_of_lt (f : D 1 ℝ) {t q : I} (ht0 : 0 < (t : ℝ))
    (hq : (q : ℝ) = vervaatTime f + t) (ht : (vervaatTime f : ℝ) + t < 1) :
    vervaatD f t - Function.leftLim (vervaatD f) t = f q - Function.leftLim f q := by
  have htw : t ≠ vervaatWrapTime f := by
    intro h
    have hval := congrArg Subtype.val h
    rw [vervaatD_wrap_val] at hval
    linarith
  rw [vervaatD_jump_of_ne_wrap f t ht0 htw]
  have hmem : (vervaatTime f : ℝ) + t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hq]
    exact q.2
  have hproj : Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t) = q := by
    apply Subtype.ext
    rw [Set.projIcc_of_mem zero_le_one hmem]
    exact hq.symm
  simp only [ite_eq_left ht, hproj]

private lemma vervaatD_jump_of_gt (f : D 1 ℝ) {t q : I} (ht0 : 0 < (t : ℝ))
    (hq : (q : ℝ) = vervaatTime f + t - 1) (ht : 1 < (vervaatTime f : ℝ) + t) :
    vervaatD f t - Function.leftLim (vervaatD f) t = f q - Function.leftLim f q := by
  have htw : t ≠ vervaatWrapTime f := by
    intro h
    have hval := congrArg Subtype.val h
    rw [vervaatD_wrap_val] at hval
    linarith
  rw [vervaatD_jump_of_ne_wrap f t ht0 htw]
  have hmem : (vervaatTime f : ℝ) + t - 1 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hq]
    exact q.2
  have hproj : Set.projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + t - 1) = q := by
    apply Subtype.ext
    rw [Set.projIcc_of_mem zero_le_one hmem]
    exact hq.symm
  simp only [ite_eq_right (not_lt_of_gt ht), hproj]

private lemma leftLim_vervaatTime_eq_of_loop {f : D 1 ℝ}
    (hf : IsLoopExcursion (vervaatD f)) (_h0 : f 0 = 0) (_h1 : f 1 = 0) :
    Function.leftLim f (vervaatTime f) = f (vervaatTime f) := by
  by_cases hm : (vervaatTime f : ℝ) = 0
  · have hm0 : vervaatTime f = 0 := Subtype.ext hm
    rw [hm0]
    exact leftLim_eq_of_isBot (fun b : I => b.2.1)
  · have hmpos : 0 < (vervaatTime f : ℝ) := lt_of_le_of_ne (vervaatTime f).2.1 (Ne.symm hm)
    have hj := vervaatD_jump_of_gt f (t := (1 : I)) (q := vervaatTime f)
      (by norm_num) (by dsimp; ring) (by dsimp; linarith)
    rw [hf.2.1, (excursionJump_nonneg (vervaatD f) hf).2.2.2] at hj
    linarith

/-- Let `v` be the time of `f` that corresponds to the time `u` of its Vervaat transform. If the
records of `f` followed backwards from `v` have width at least `2⁻ⁿ` once above the level `x`, and
if `f` goes below `f v - 2 x` before time `v + s₀`, then the right ball of radius `2⁻ⁿ` around `u`
has volume at most `s₀`. -/
theorem volume_rightBall_le_of_local {f : D 1 ℝ} (hf : IsLoopExcursion (vervaatD f))
    (h0 : f 0 = 0) (h1 : f 1 = 0) {u v : I}
    (huv : (v : ℝ) = vervaatTime f + u ∨ (v : ℝ) = vervaatTime f + u - 1)
    (hcont : Function.leftLim f v = f v) {K : ℝ≥0} (hK : 0 < K) (hKv : (K : ℝ) < v)
    (hvK : (v : ℝ) + K < 1) (hKm : (K : ℝ) < |(v : ℝ) - vervaatTime f|) {Y Y' : DLoc}
    (hY : ∀ r ≤ K, ∀ q : I, (q : ℝ) = v - r → DLoc.eval r Y = f v - Function.leftLim f q)
    (hY' : ∀ r ≤ K, ∀ q : I, (q : ℝ) = v + r → DLoc.eval r Y' = f q - f v)
    {x s₀ : ℝ} {n : ℕ} (hx : 0 < x) (hnx : (2 : ℝ) ^ (-(n : ℝ)) ≤ x) (hsup : x < runSup Y K)
    (hwidth : ∀ r ≤ K, x < runSup Y r → (2 : ℝ) ^ (-(n : ℝ)) ≤ recordWidth Y r)
    (hs₀ : s₀ ≤ K) (hfwd : ∃ s : ℝ≥0, (s : ℝ) ≤ s₀ ∧ DLoc.eval s Y' < -(2 * x)) :
    volume (rightBall (looptreePseudometric 1 (vervaatD f)) n u) ≤ ENNReal.ofReal s₀ := by
  let g := vervaatD f
  let m := vervaatTime f
  obtain ⟨s, hs_s₀, hsY'⟩ := hfwd
  have hsK : s ≤ K := by exact_mod_cast hs_s₀.trans hs₀
  have hsK' : (s : ℝ) ≤ K := by exact_mod_cast hsK
  have hY'0 : DLoc.eval 0 Y' = 0 := by
    rw [hY' 0 bot_le v (by simp)]
    ring
  have hspos : 0 < s := by
    apply bot_lt_iff_ne_bot.mpr
    intro hs
    change s = 0 at hs
    rw [hs, hY'0] at hsY'
    linarith
  have hρpos : 0 < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
  have hfmin : f m = ⨅ z, f z := by
    have hz := hf.1
    change g 0 = 0 at hz
    rw [show g 0 = f m - ⨅ z, f z from
      vervaatD_apply_of_lt f (t := 0) (q := m) (by simp [m]) (by simpa using (vervaatTime f).2.2)] at hz
    linarith
  have hleftmin : Function.leftLim f m = ⨅ z, f z := by
    rw [leftLim_vervaatTime_eq_of_loop hf h0 h1, hfmin]
  have finish
      (huK : (K : ℝ) ≤ u) (hus1 : (u : ℝ) + s ≤ 1)
      (hzero : ∀ q : I, (q : ℝ) = v - u → Function.leftLim f q = ⨅ z, f z)
      (hg : ∀ t : I, |(t : ℝ) - u| ≤ K → ∃ q : I,
        (q : ℝ) = v + ((t : ℝ) - u) ∧ g t = f q - ⨅ z, f z ∧
        (0 < (t : ℝ) → g t - Function.leftLim g t = f q - Function.leftLim f q)) :
      volume (rightBall (looptreePseudometric 1 g) n u) ≤ ENNReal.ofReal s₀ := by
    obtain ⟨q, hq, hgu, -⟩ := hg u (by simp)
    have hqv : q = v := Subtype.ext (by simpa using hq)
    subst q
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hupos : 0 < (u : ℝ) := hK'.trans_le huK
    have hcontg : Function.leftLim g u = g u := by
      obtain ⟨q, hq, hgu', hjump⟩ := hg u (by simp)
      have hqv : q = v := Subtype.ext (by simpa using hq)
      subst q
      have hleft : Function.leftLim g u = Function.leftLim f v - ⨅ z, f z := by
        have hj := hjump hupos
        rw [hgu'] at hj
        linarith
      rw [hleft, hcont, hgu]
    have hYg : ∀ r ≤ K, ∀ q : I, (q : ℝ) = u - r →
        DLoc.eval r Y = g u - Function.leftLim g q := by
      intro r hr q hqr
      have hr' : (r : ℝ) ≤ K := by exact_mod_cast hr
      have hqwin : |(q : ℝ) - u| ≤ K := by
        rw [hqr]
        simpa [abs_sub_comm, abs_of_nonneg (show (0 : ℝ) ≤ r from r.coe_nonneg)] using hr'
      obtain ⟨q', hq', hgq, hjump⟩ := hg q hqwin
      have hqorig : (q' : ℝ) = v - r := by rw [hq', hqr]; ring
      by_cases hq0 : q = 0
      · subst q
        have hq'zero : (q' : ℝ) = v - u := by rw [hq']; norm_num [sub_eq_add_neg]
        have hfq' : f q' = ⨅ z, f z := by
          have hz := hf.1
          change g 0 = 0 at hz
          rw [hgq] at hz
          linarith
        rw [leftLim_eq_of_isBot (fun b : I => b.2.1), hgu, hgq,
          hY r hr q' hqorig, hzero q' hq'zero, hfq']
        ring
      · have hqpos : 0 < (q : ℝ) := (bot_lt_iff_ne_bot.mpr hq0)
        have hleft : Function.leftLim g q = Function.leftLim f q' - ⨅ z, f z := by
          have hj := hjump hqpos
          rw [hgq] at hj
          linarith
        rw [hgu, hleft, hY r hr q' hqorig]
        ring
    let us : I := ⟨u + s, add_nonneg u.2.1 s.coe_nonneg, hus1⟩
    have huswin : |(us : ℝ) - u| ≤ K := by
      change |(u : ℝ) + s - u| ≤ K
      rw [show (u : ℝ) + s - u = s by ring, abs_of_nonneg s.coe_nonneg]
      exact hsK'
    obtain ⟨q, hq, hgus, -⟩ := hg us huswin
    have hqorig : (q : ℝ) = v + s := by
      rw [hq]
      change v + ((u : ℝ) + s - u) = v + s
      ring
    have hgdrop : g us < g u - 2 * x := by
      have he := hY' s hsK q hqorig
      rw [he] at hsY'
      rw [hgus, hgu]
      linarith
    have hsub : rightBall (looptreePseudometric 1 g) n u ⊆ Set.Ioc u us := by
      intro t ht
      refine ⟨ht.1, le_of_not_gt ?_⟩
      intro hust
      have hut : u < t := ht.1
      have hu_us : u ≤ us := by
        change (u : ℝ) ≤ (us : ℝ)
        dsimp [us]
        linarith [s.coe_nonneg]
      have hinf : pathInf g u t ≤ g us := by
        exact excursionInf_le_aux g hf ⟨hu_us, hust.le⟩
      have hdrop : x + (2 : ℝ) ^ (-(n : ℝ)) < g u - pathInf g u t := by
        linarith
      have hd := le_looptreeDist_of_recordWidth hf hcontg hut hK huK hYg hx hρpos
        hdrop hsup hwidth
      rw [← looptreePseudometric_distance hf (by norm_num : (0 : ℝ) ≤ 1)] at hd
      exact (not_le_of_gt ht.2) hd
    calc
      volume (rightBall (looptreePseudometric 1 g) n u) ≤ volume (Set.Ioc u us) :=
        measure_mono hsub
      _ = ENNReal.ofReal ((us : ℝ) - u) := unitInterval.volume_Ioc u us
      _ = ENNReal.ofReal (s : ℝ) := by congr 1; dsimp [us]; ring
      _ ≤ ENNReal.ofReal s₀ := ENNReal.ofReal_le_ofReal hs_s₀
  change volume (rightBall (looptreePseudometric 1 g) n u) ≤ ENNReal.ofReal s₀
  rcases huv with huv | huv
  · change (v : ℝ) = m + u at huv
    have habs : |(v : ℝ) - m| = u := by
      rw [huv]
      rw [show (m : ℝ) + u - m = u by ring, abs_of_nonneg u.2.1]
    rw [habs] at hKm
    have huK : (K : ℝ) ≤ u := hKm.le
    have hus1 : (u : ℝ) + s ≤ 1 := by
      have hvm : (u : ℝ) ≤ v := by rw [huv]; linarith [m.2.1]
      linarith
    apply finish huK hus1
    · intro q hq
      have hqm : q = m := Subtype.ext (by rw [hq, huv]; change (m : ℝ) + u - u = m; ring)
      rw [hqm]
      exact hleftmin
    · intro t ht
      have ht' := abs_le.mp ht
      have hmem : (m : ℝ) + t ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · exact add_nonneg m.2.1 t.2.1
        · linarith
      let q : I := ⟨m + t, hmem⟩
      refine ⟨q, ?_, vervaatD_apply_of_lt f (q := q) (by rfl) hmem.2, ?_⟩
      · change (m : ℝ) + t = v + ((t : ℝ) - u)
        rw [huv]
        ring
      · intro ht0
        exact vervaatD_jump_of_lt f ht0 (q := q) (by rfl) (by change (m : ℝ) + t < 1; linarith [hmem.2])
  · change (v : ℝ) = m + u - 1 at huv
    have habs : |(v : ℝ) - m| = 1 - u := by
      rw [huv]
      rw [show (m : ℝ) + u - 1 - m = -(1 - u) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr u.2.2)]
    rw [habs] at hKm
    have huK : (K : ℝ) ≤ u := by
      have hvu : (v : ℝ) ≤ u := by rw [huv]; linarith [m.2.2]
      linarith
    have hus1 : (u : ℝ) + s ≤ 1 := by linarith
    apply finish huK hus1
    · intro q hq
      have hm1 : (m : ℝ) = 1 := by
        have hq0 := q.2.1
        rw [hq, huv] at hq0
        change 0 ≤ (m : ℝ) + u - 1 - u at hq0
        linarith [m.2.2]
      have hq0 : q = 0 := Subtype.ext (by rw [hq, huv, hm1]; norm_num)
      subst q
      rw [leftLim_eq_of_isBot (fun b : I => b.2.1), h0]
      have hm1I : m = 1 := Subtype.ext hm1
      symm
      calc
        (⨅ z, f z) = f m := hfmin.symm
        _ = f 1 := by rw [hm1I]
        _ = 0 := h1
    · intro t ht
      have ht' := abs_le.mp ht
      have hmem : (m : ℝ) + t - 1 ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> linarith
      let q : I := ⟨m + t - 1, hmem⟩
      refine ⟨q, ?_, vervaatD_apply_of_gt f h0 h1 (q := q) (by rfl)
        (by change 1 < (m : ℝ) + t; linarith [hmem.1]), ?_⟩
      · change (m : ℝ) + t - 1 = v + ((t : ℝ) - u)
        rw [huv]
        ring
      · intro ht0
        exact vervaatD_jump_of_gt f ht0 (q := q) (by rfl)
          (by change 1 < (m : ℝ) + t; linarith [hmem.1])

end LevyMaps
