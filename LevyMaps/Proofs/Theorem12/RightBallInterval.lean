module

public import LevyMaps.Proofs.Theorem11.Dimensions
public import LevyMaps.Proofs.Looptree.PathDistanceAgreement

/-!
# Points close to `u` in the looptree and after `u` are close in time
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory Filter BGW.Skorokhod
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}


open BGW.Looptrees

private lemma exists_inv_lt {a : ℝ} (ha : 0 < a) : ∃ j : ℕ, ((j : ℝ) + 2)⁻¹ < a := by
  obtain ⟨j, hj⟩ := exists_nat_gt a⁻¹
  exact ⟨j, inv_lt_of_inv_lt₀ ha (by linarith)⟩

private lemma tendsto_psi_two_rpow (hT : T.Admissible) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * b)) atTop atTop ∧
      Tendsto (fun n : ℕ => T.psi ((2 : ℝ) ^ (n * b))) atTop atTop := by
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n * b)) atTop atTop := by
    have h := tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hb)
    refine h.congr fun n => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  refine ⟨h2, Tendsto.comp (g := T.psi) ?_ h2⟩
  refine ((tendsto_psi_div_atTop hT).atTop_mul_atTop₀ tendsto_id).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact div_mul_cancel₀ _ hl.ne'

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

private lemma mem_rightBall_of_pathLoopDist_lt {g : D 1 ℝ} (hg : IsLoopExcursion g)
    {n : ℕ} {u t : I} (hut : u < t)
    (hdist : pathLoopDist 1 g u t < (2 : ℝ) ^ (-(n : ℝ))) :
    t ∈ rightBall (looptreePseudometric 1 g) n u := by
  refine ⟨hut, ?_⟩
  have h0 : ∀ z : I, g 0 ≤ g z := by
    intro z
    rw [hg.1]
    exact hg.2.2.1 z
  have hNoNeg : NoNegJump g := hg.2.2.2
  have hagree : pathLoopDist 1 g u t = (looptreePseudometric 1 g).distance u t := by
    rw [NoNegJump.pathLoopDist_eq_looptreeDist hNoNeg h0 1 u t,
      ← looptreePseudometric_distance hg (by norm_num : (0 : ℝ) ≤ 1)]
  rw [← hagree]
  exact hdist

private lemma sub_le_of_pathLoopDist_of_local {f : D 1 ℝ} (hf : IsLoopExcursion (vervaatD f))
    (h0 : f 0 = 0) (h1 : f 1 = 0) {u v : I}
    (huv : (v : ℝ) = vervaatTime f + u ∨ (v : ℝ) = vervaatTime f + u - 1)
    (hcont : Function.leftLim f v = f v) {K : ℝ≥0} (hK : 0 < K) (hKv : (K : ℝ) < v)
    (hvK : (v : ℝ) + K < 1) (hKm : (K : ℝ) < |(v : ℝ) - vervaatTime f|) {Y Y' : DLoc}
    (hY : ∀ r ≤ K, ∀ q : I, (q : ℝ) = v - r → DLoc.eval r Y = f v - Function.leftLim f q)
    (hY' : ∀ r ≤ K, ∀ q : I, (q : ℝ) = v + r → DLoc.eval r Y' = f q - f v)
    {x s₀ : ℝ} {n : ℕ} (hx : 0 < x) (hnx : (2 : ℝ) ^ (-(n : ℝ)) ≤ x) (hsup : x < runSup Y K)
    (hwidth : ∀ r ≤ K, x < runSup Y r → (2 : ℝ) ^ (-(n : ℝ)) ≤ recordWidth Y r)
    (hs₀ : s₀ ≤ K) (hfwd : ∃ s : ℝ≥0, (s : ℝ) ≤ s₀ ∧ DLoc.eval s Y' < -(2 * x)) :
    ∀ t : I, u < t → pathLoopDist 1 (vervaatD f) u t < (2 : ℝ) ^ (-(n : ℝ)) →
      (t : ℝ) - u ≤ s₀ := by
  let g := vervaatD f
  let m := vervaatTime f
  obtain ⟨s, hs_s₀, hsY'⟩ := hfwd
  have hsK : s ≤ K := by exact_mod_cast hs_s₀.trans hs₀
  have hsK' : (s : ℝ) ≤ K := by exact_mod_cast hsK
  have hρpos : 0 < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
  have hfmin : f m = ⨅ z, f z := by
    have hz := hf.1
    change g 0 = 0 at hz
    rw [show g 0 = f m - ⨅ z, f z from
      vervaatD_apply_of_lt f (t := 0) (q := m) (by simp [m])
        (by simpa using (vervaatTime f).2.2)] at hz
    linarith
  have hleftmin : Function.leftLim f m = ⨅ z, f z := by
    rw [leftLim_vervaatTime_eq_of_loop hf h0 h1, hfmin]
  have finish
      (huK : (K : ℝ) ≤ u) (hus1 : (u : ℝ) + s ≤ 1)
      (hzero : ∀ q : I, (q : ℝ) = v - u → Function.leftLim f q = ⨅ z, f z)
      (hg : ∀ t : I, |(t : ℝ) - u| ≤ K → ∃ q : I,
        (q : ℝ) = v + ((t : ℝ) - u) ∧ g t = f q - ⨅ z, f z ∧
        (0 < (t : ℝ) → g t - Function.leftLim g t = f q - Function.leftLim f q)) :
      ∀ t : I, u < t → pathLoopDist 1 (vervaatD f) u t < (2 : ℝ) ^ (-(n : ℝ)) →
        (t : ℝ) - u ≤ s₀ := by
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
    intro t hut hdist
    have hmem : t ∈ rightBall (looptreePseudometric 1 g) n u :=
      mem_rightBall_of_pathLoopDist_lt hf hut hdist
    have hdiff : (t : ℝ) - u ≤ (s : ℝ) := by
      have htu : (t : ℝ) ≤ (us : ℝ) := by exact_mod_cast (hsub hmem).2
      dsimp [us] at htu
      linarith
    exact hdiff.trans hs_s₀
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

/-- Almost surely, for almost every point `u` of the excursion and all `δ`, for all large `n` every later time at
distance less than `2⁻ⁿ` from `u` in the looptree is at most `1/ψ(2^{n(1-δ)})` after `u`. -/
theorem IsBridgeLaw.ae_sub_le_of_pathLoopDist_lt (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂Q, ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᵐ u : I, ∀ᶠ n : ℕ in atTop, ∀ t : I, u < t →
      pathLoopDist 1 (vervaatD f) u t < (2 : ℝ) ^ (-(n : ℝ)) →
        (t : ℝ) - u ≤ (T.psi ((2 : ℝ) ^ (n * (1 - δ))))⁻¹ := by
  have hpos : 0 < transitionDensity X P 1 0 :=
    transitionDensity_one_zero_pos hT hX hint fun t _ hl => laplace_eval hX t hl
  have hloc : ∀ᵐ f : D 1 ℝ ∂Q, ∀ k j : ℕ, ∀ᵐ v : I,
      ((((j : ℝ≥0) + 2)⁻¹ : ℝ≥0) : ℝ) < v → (v : ℝ) + (((j : ℝ≥0) + 2)⁻¹ : ℝ≥0) < 1 →
      (∃ Y ∈ localGoodSet T ((k : ℝ) + 2)⁻¹ ((j : ℝ≥0) + 2)⁻¹,
        ∀ r ≤ ((j : ℝ≥0) + 2)⁻¹, ∀ q : I, (q : ℝ) = v - r →
          DLoc.eval r Y = f v - Function.leftLim f q) ∧
      ∃ Y ∈ localGoodSet T ((k : ℝ) + 2)⁻¹ ((j : ℝ≥0) + 2)⁻¹,
        ∀ r ≤ ((j : ℝ≥0) + 2)⁻¹, ∀ q : I, (q : ℝ) = v + r → DLoc.eval r Y = f q - f v := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun j => ?_
    have hK : (0 : ℝ≥0) < ((j : ℝ≥0) + 2)⁻¹ := by positivity
    exact hQ.ae_ae_exists_local hT hX hint hpos (ae_mem_localGoodSet hT hX (by positivity)
      (inv_lt_one_of_one_lt₀ (by linarith [k.cast_nonneg (α := ℝ)])) hK) hK
  obtain ⟨L, _, hψpos, hmono⟩ := exists_psi_pos_strictMonoOn hT
  filter_upwards [hloc, hQ.ae_isLoopExcursion hT hX hint hpos (ae_runSup_pos hT hX),
    hQ.ae_zero hX, hQ.terminal] with f hf hexc h0 h1 δ hδ hδ1
  set m := vervaatTime f
  have hne (a : I) : ∀ᵐ v : I, v ≠ a := by simp [ae_iff]
  have hv : ∀ᵐ v : I, _ := (ae_all_iff.2 fun k => ae_all_iff.2 (hf k)).and
    ((ae_leftLim_eq f).and ((hne 0).and ((hne 1).and (hne m))))
  filter_upwards [ae_forall_rotate hv m] with u hu
  obtain ⟨v, huv⟩ : ∃ v : I, (v : ℝ) = m + u ∨ (v : ℝ) = m + u - 1 := by
    rcases le_total ((m : ℝ) + u) 1 with h | h
    · exact ⟨⟨m + u, add_nonneg m.2.1 u.2.1, h⟩, .inl rfl⟩
    · exact ⟨⟨m + u - 1, by linarith, by linarith [m.2.2, u.2.2]⟩, .inr rfl⟩
  obtain ⟨hgood, hcont, hv0, hv1, hvm⟩ := hu v huv
  have hv0' : (0 : ℝ) < v := unitInterval.pos_iff_ne_zero.2 hv0
  have hv1' : (v : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 hv1
  have hvm' : 0 < |(v : ℝ) - m| := abs_pos.2 (sub_ne_zero.2 fun h => hvm (Subtype.ext h))
  obtain ⟨j, hj⟩ := exists_inv_lt (lt_min hv0' (lt_min (sub_pos.2 hv1') hvm'))
  obtain ⟨k, hk⟩ := exists_inv_lt hδ
  have hKj : ((((j : ℝ≥0) + 2)⁻¹ : ℝ≥0) : ℝ) = ((j : ℝ) + 2)⁻¹ := by push_cast; rfl
  rw [← hKj, lt_min_iff, lt_min_iff] at hj
  have hK : (0 : ℝ≥0) < ((j : ℝ≥0) + 2)⁻¹ := by positivity
  obtain ⟨⟨Y, hYA, hY⟩, Y', hYA', hY'⟩ := hgood k j hj.1 (by linarith [hj.2.1])
  generalize ((j : ℝ≥0) + 2)⁻¹ = K at hj hK hYA hY hYA' hY'
  have hb : 0 < 1 - ((k : ℝ) + 2)⁻¹ := by linarith
  have hk0 : 0 < ((k : ℝ) + 2)⁻¹ := by positivity
  generalize ((k : ℝ) + 2)⁻¹ = ε at hk hb hk0 hYA hYA'
  have hvK := (tendsto_inv_atTop_zero.comp (tendsto_psi_two_rpow hT hb).2).eventually
    (ge_mem_nhds (show (0 : ℝ) < K from hK))
  filter_upwards [hYA.1, hYA'.2, hvK,
    (tendsto_psi_two_rpow hT (sub_pos.2 hδ1)).1.eventually_ge_atTop L] with n hn hn' hnK hnL
  have hle : (2 : ℝ) ^ (n * (1 - δ)) ≤ (2 : ℝ) ^ (n * (1 - ε)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr)
  have hbound : ∀ t : I, u < t →
      pathLoopDist 1 (vervaatD f) u t < (2 : ℝ) ^ (-(n : ℝ)) →
      (t : ℝ) - u ≤ (T.psi ((2 : ℝ) ^ (n * (1 - ε))))⁻¹ := by
    refine sub_le_of_pathLoopDist_of_local hexc h0 h1 huv hcont hK hj.1
      (by linarith [hj.2.1]) hj.2.2 hY hY' (by positivity) ?_ hn.1 hn.2 hnK hn'
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
    exact mul_le_of_le_one_right n.cast_nonneg (by linarith)
  intro t hut hdist
  exact (hbound t hut hdist).trans
    (inv_anti₀ (hψpos _ hnL) (hmono.monotoneOn hnL (hnL.trans hle) hle))

end LevyMaps
