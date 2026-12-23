module

public import LevyMaps.Statements.LabelledLooptree
public import LevyMaps.Proofs.Looptree.PathDistance
public import BGW.Skorokhod.JumpEnumeration

/-!
# Measurability in the path

On the paths without negative jumps, the looptree distance and the covariance of the labels between two
fixed times are measurable functions of the path.
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod
open Set
open scoped unitInterval

private noncomputable def ratToI (q : ℚ) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ)

private lemma pathRange_bddBelowD (f : D 1 ℝ) : BddBelow (Set.range f) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨f 0 - C, ?_⟩
  rintro y ⟨u, rfl⟩
  have hd : dist (f u) (f 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma pathImage_bddBelowD (f : D 1 ℝ) (s t : I) : BddBelow (f '' Icc s t) := by
  rcases pathRange_bddBelowD f with ⟨m, hm⟩
  exact ⟨m, by
    rintro _ ⟨u, _, rfl⟩
    exact hm ⟨u, rfl⟩⟩

private lemma pathImage_nonemptyD (f : D 1 ℝ) {s t : I} (hst : s ≤ t) :
    (f '' Icc s t).Nonempty :=
  ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩

private lemma pathInf_leD (f : D 1 ℝ) {s t u : I} (hu : u ∈ Icc s t) :
    pathInf f s t ≤ f u := by
  unfold pathInf
  exact csInf_le (pathImage_bddBelowD f s t) ⟨u, hu, rfl⟩

private lemma pathInf_selfD (f : D 1 ℝ) (t : I) : pathInf f t t = f t := by
  apply le_antisymm
  · exact pathInf_leD f ⟨le_rfl, le_rfl⟩
  · unfold pathInf
    refine le_csInf ⟨f t, t, ⟨le_rfl, le_rfl⟩, rfl⟩ ?_
    rintro y ⟨u, hu, rfl⟩
    have hu' : u = t := le_antisymm hu.2 hu.1
    rw [hu']

private noncomputable def pathInfM (u : I) (p : D 1 ℝ × I) : ℝ :=
  if p.2 ≤ u then
    min (p.1 p.2)
      (min (p.1 u)
        (⨅ q : ℚ, if p.2 ≤ ratToI q ∧ ratToI q ≤ u then p.1 (ratToI q) else p.1 u))
  else 0

private lemma measurable_pathInfM (u : I) : Measurable (pathInfM u) := by
  classical
  unfold pathInfM
  have hfr : Measurable (fun p : D 1 ℝ × I => p.1 p.2) :=
    (BGW.Skorokhod.measurable_eval₂ (T := (1 : ℝ)) (E := ℝ)).comp
      (measurable_fst.prodMk measurable_snd)
  have hfu : Measurable (fun p : D 1 ℝ × I => p.1 u) :=
    (BGW.Skorokhod.measurable_eval (T := (1 : ℝ)) (E := ℝ) u).comp measurable_fst
  have hterm (q : ℚ) : Measurable (fun p : D 1 ℝ × I =>
      if p.2 ≤ ratToI q ∧ ratToI q ≤ u then p.1 (ratToI q) else p.1 u) := by
    apply Measurable.ite ?_ ?_ hfu
    · exact (measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_le measurable_const measurable_const)
    · exact (BGW.Skorokhod.measurable_eval (T := (1 : ℝ)) (E := ℝ) (ratToI q)).comp
        measurable_fst
  have hinner : Measurable (fun p : D 1 ℝ × I =>
      ⨅ q : ℚ, if p.2 ≤ ratToI q ∧ ratToI q ≤ u then p.1 (ratToI q) else p.1 u) :=
    Measurable.iInf hterm
  have htrue : Measurable (fun p : D 1 ℝ × I =>
      min (p.1 p.2)
        (min (p.1 u)
          (⨅ q : ℚ, if p.2 ≤ ratToI q ∧ ratToI q ≤ u then p.1 (ratToI q) else p.1 u))) :=
    hfr.min (hfu.min hinner)
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const) htrue measurable_const

private lemma pathInfM_eq_pathInf (u r : I) (f : D 1 ℝ) (hr : r ≤ u) :
    pathInfM u (f, r) = pathInf f r u := by
  classical
  unfold pathInfM
  rw [ite_eq_left hr]
  let I0 : ℝ := ⨅ q : ℚ,
    if r ≤ ratToI q ∧ ratToI q ≤ u then f (ratToI q) else f u
  change min (f r) (min (f u) I0) = pathInf f r u
  apply le_antisymm
  · unfold pathInf
    apply le_csInf (pathImage_nonemptyD f hr)
    rintro y ⟨x, hx, rfl⟩
    rcases eq_or_lt_of_le hx.1 with hxr | hrx
    · rw [← hxr]
      exact min_le_left _ _
    · rcases eq_or_lt_of_le hx.2 with hxu | hxu
      · rw [hxu]
        exact (min_le_right _ _).trans (min_le_left _ _)
      · have hI0_le_fx : I0 ≤ f x := by
          apply le_of_forall_pos_le_add
          intro ε hε
          obtain ⟨δ, hδpos, hosc⟩ := exists_right_oscillation f x hε
          let b : ℝ := min ((x : ℝ) + δ) (u : ℝ)
          have hb : (x : ℝ) < b := lt_min (lt_add_of_pos_right (x : ℝ) hδpos) hxu
          obtain ⟨q0, hq0x, hq0b⟩ := exists_rat_btwn hb
          have hq0u : (q0 : ℝ) < (u : ℝ) := hq0b.trans_le (min_le_right _ _)
          have hq0xδ : (q0 : ℝ) < (x : ℝ) + δ := hq0b.trans_le (min_le_left _ _)
          have hq0mem : (q0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_trans x.2.1 (le_of_lt hq0x), le_trans (le_of_lt hq0u) u.2.2⟩
          let qI : I := ⟨(q0 : ℝ), hq0mem⟩
          have hrat : ratToI q0 = qI := by
            change Set.projIcc (0 : ℝ) 1 zero_le_one (q0 : ℝ) = ⟨(q0 : ℝ), hq0mem⟩
            exact Set.projIcc_of_mem zero_le_one hq0mem
          have hcond : r ≤ ratToI q0 ∧ ratToI q0 ≤ u := by
            rw [hrat]
            exact ⟨le_of_lt (hrx.trans hq0x), le_of_lt hq0u⟩
          have hterm_q0 :
              (if r ≤ ratToI q0 ∧ ratToI q0 ≤ u then f (ratToI q0) else f u) = f qI := by
            rw [ite_eq_left hcond, hrat]
          have hbdd : BddBelow (Set.range fun q : ℚ =>
              if r ≤ ratToI q ∧ ratToI q ≤ u then f (ratToI q) else f u) := by
            rcases pathRange_bddBelowD f with ⟨m, hm⟩
            refine ⟨m, ?_⟩
            rintro _ ⟨q, rfl⟩
            change m ≤ (if r ≤ ratToI q ∧ ratToI q ≤ u then f (ratToI q) else f u)
            by_cases hq : r ≤ ratToI q ∧ ratToI q ≤ u
            · rw [ite_eq_left hq]
              exact hm ⟨ratToI q, rfl⟩
            · rw [ite_eq_right hq]
              exact hm ⟨u, rfl⟩
          have hI0_le : I0 ≤ f qI := by
            calc
              I0 ≤ (if r ≤ ratToI q0 ∧ ratToI q0 ≤ u then f (ratToI q0) else f u) :=
                ciInf_le hbdd q0
              _ = f qI := hterm_q0
          have hdist : dist (f qI) (f x) < ε :=
            hosc qI (le_of_lt hq0x) hq0xδ
          rw [Real.dist_eq] at hdist
          linarith [(abs_lt.mp hdist).2]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans hI0_le_fx)
  · apply le_min
    · exact pathInf_leD f ⟨le_rfl, hr⟩
    · apply le_min
      · exact pathInf_leD f ⟨hr, le_rfl⟩
      · apply le_ciInf
        intro q
        by_cases hq : r ≤ ratToI q ∧ ratToI q ≤ u
        · rw [ite_eq_left hq]
          exact pathInf_leD f ⟨hq.1, hq.2⟩
        · rw [ite_eq_right hq]
          exact pathInf_leD f ⟨hr, le_rfl⟩

private noncomputable def residualM (u : I) (p : D 1 ℝ × I) : ℝ :=
  if (p.2 < u ∧ Function.leftLim p.1 p.2 ≤ pathInfM u p) ∨ p.2 = u then
    pathInfM u p - Function.leftLim p.1 p.2
  else 0

private lemma measurable_residualM (u : I) : Measurable (residualM u) := by
  classical
  unfold residualM
  have hleft : Measurable (fun p : D 1 ℝ × I => Function.leftLim p.1 p.2) :=
    measurable_unitLeftLim
  have hinf : Measurable (fun p : D 1 ℝ × I => pathInfM u p) := measurable_pathInfM u
  have hcond : MeasurableSet
      {p : D 1 ℝ × I | (p.2 < u ∧ Function.leftLim p.1 p.2 ≤ pathInfM u p) ∨ p.2 = u} := by
    have h1 : MeasurableSet {p : D 1 ℝ × I | p.2 < u} :=
      measurableSet_lt measurable_snd measurable_const
    have h2 : MeasurableSet {p : D 1 ℝ × I | Function.leftLim p.1 p.2 ≤ pathInfM u p} :=
      measurableSet_le hleft hinf
    have h3 : MeasurableSet {p : D 1 ℝ × I | p.2 = u} :=
      measurableSet_eq_fun measurable_snd measurable_const
    exact (h1.inter h2).union h3
  exact Measurable.ite hcond (hinf.sub hleft) measurable_const

private lemma residualM_eq_residual (u : I) (f : D 1 ℝ) (r : I) :
    residualM u (f, r) = residual f r u := by
  by_cases hru : r < u
  · have hpath : pathInfM u (f, r) = pathInf f r u := pathInfM_eq_pathInf u r f hru.le
    by_cases hle : Function.leftLim f r ≤ pathInf f r u
    · have hcond : (r < u ∧ Function.leftLim f r ≤ pathInfM u (f, r)) ∨ r = u :=
        Or.inl ⟨hru, by simpa [hpath] using hle⟩
      have hprec : Prec f r u := ⟨hru, hle⟩
      unfold residualM residual
      rw [ite_eq_left hcond, ite_eq_left (Or.inl hprec), hpath]
    · have hcond : ¬ ((r < u ∧ Function.leftLim f r ≤ pathInfM u (f, r)) ∨ r = u) := by
        rintro (⟨_, hle'⟩ | heq)
        · exact hle (by simpa [hpath] using hle')
        · exact (ne_of_lt hru) heq
      have hprec : ¬ Prec f r u := fun hp => hle hp.2
      have hcond2 : ¬ (Prec f r u ∨ r = u) :=
        fun h => h.elim hprec (fun heq => (ne_of_lt hru) heq)
      unfold residualM residual
      rw [ite_eq_right hcond, ite_eq_right hcond2]
  · by_cases heq : r = u
    · subst r
      have hpath : pathInfM u (f, u) = pathInf f u u := pathInfM_eq_pathInf u u f le_rfl
      have hself : pathInf f u u = f u := pathInf_selfD f u
      have hcond : (u < u ∧ Function.leftLim f u ≤ pathInfM u (f, u)) ∨ u = u :=
        Or.inr rfl
      unfold residualM residual
      rw [ite_eq_left hcond, ite_eq_left (Or.inr rfl), hpath, hself]
    · have hlt : u < r := lt_of_le_of_ne (not_lt.mp hru) (Ne.symm heq)
      have hcond : ¬ ((r < u ∧ Function.leftLim f r ≤ pathInfM u (f, r)) ∨ r = u) := by
        rintro (⟨h, _⟩ | h)
        · exact (not_lt_of_gt hlt) h
        · exact heq h
      have hprec : ¬ Prec f r u := fun hp => (not_lt_of_gt hlt) hp.1
      have hcond2 : ¬ (Prec f r u ∨ r = u) := fun h => h.elim hprec heq
      unfold residualM residual
      rw [ite_eq_right hcond, ite_eq_right hcond2]

private lemma residual_eq_zero_of_eq_leftLim (f : D 1 ℝ) {r u : I}
    (hno : f r = Function.leftLim f r) : residual f r u = 0 := by
  unfold residual
  by_cases h : Prec f r u ∨ r = u
  · rw [ite_eq_left h]
    rcases h with hp | heq
    · have hle : pathInf f r u ≤ f r := pathInf_leD f ⟨le_rfl, hp.1.le⟩
      linarith [hp.2]
    · subst r
      rw [pathInf_selfD]
      linarith
  · rw [ite_eq_right h]

private lemma tsum_eq_tsum_unitJumpTimeCover {F : D 1 ℝ → I → ℝ}
    (hF : ∀ (Z : D 1 ℝ) (r : I), Z r = Function.leftLim Z r → F Z r = 0) (Z : D 1 ℝ) :
    (∑' r : I, F Z r) =
      ∑' n : ℕ,
        if (∀ m < n, unitJumpTimeCover m Z ≠ unitJumpTimeCover n Z)
        then F Z (unitJumpTimeCover n Z) else 0 := by
  classical
  let sig : ℕ → I := fun n => unitJumpTimeCover n Z
  let Gseq : ℕ → ℝ := fun n =>
    if h : ∀ m < n, sig m ≠ sig n then F Z (sig n) else 0
  let emb : Function.support Gseq → I := fun n => sig n.val
  have hi : Function.Injective emb := by
    intro a b hab
    have ha_ne : Gseq a.val ≠ 0 := Function.mem_support.mp a.property
    have hb_ne : Gseq b.val ≠ 0 := Function.mem_support.mp b.property
    have ha_new : ∀ m < a.val, sig m ≠ sig a.val := by
      by_contra hnot
      have hzero : Gseq a.val = 0 := by
        dsimp [Gseq]
        rw [ite_eq_right hnot]
      exact ha_ne hzero
    have hb_new : ∀ m < b.val, sig m ≠ sig b.val := by
      by_contra hnot
      have hzero : Gseq b.val = 0 := by
        dsimp [Gseq]
        rw [ite_eq_right hnot]
      exact hb_ne hzero
    rcases lt_trichotomy a.val b.val with hablt | heq | hbalt
    · exact absurd hab (hb_new a.val hablt)
    · exact Subtype.ext heq
    · exact absurd hab.symm (ha_new b.val hbalt)
  have hsupp : Function.support (fun r : I => F Z r) ⊆ Set.range emb := by
    intro r hr
    have hFr : F Z r ≠ 0 := Function.mem_support.mp hr
    have hneq : Z r ≠ Function.leftLim Z r := by
      intro heq
      exact hFr (hF Z r heq)
    obtain ⟨n0, hn0⟩ := unitJumpTimeCover_spec.2 Z r hneq
    let n : ℕ := Nat.find (show ∃ k : ℕ, sig k = r from ⟨n0, hn0⟩)
    have hsign : sig n = r := Nat.find_spec (show ∃ k : ℕ, sig k = r from ⟨n0, hn0⟩)
    have hnew : ∀ m < n, sig m ≠ sig n := by
      intro m hm
      rw [hsign]
      exact Nat.find_min (show ∃ k : ℕ, sig k = r from ⟨n0, hn0⟩) hm
    have hGseq : Gseq n ≠ 0 := by
      dsimp [Gseq]
      rw [ite_eq_left hnew, hsign]
      exact hFr
    exact ⟨⟨n, Function.mem_support.mpr hGseq⟩, hsign⟩
  have hfg : ∀ x : Function.support Gseq, F Z (emb x) = Gseq x.val := by
    intro n
    have hGseqne : Gseq n.val ≠ 0 := Function.mem_support.mp n.property
    have hnew : ∀ m < n.val, sig m ≠ sig n.val := by
      by_contra hnot
      have hzero : Gseq n.val = 0 := by
        dsimp [Gseq]
        rw [ite_eq_right hnot]
      exact hGseqne hzero
    dsimp [Gseq, emb]
    rw [ite_eq_left hnew]
  exact tsum_eq_tsum_of_ne_zero_bij (f := fun r : I => F Z r) (g := Gseq)
    (i := emb) hi hsupp hfg

private lemma measurable_tsum_unitJumpTimeCover
    (F : D 1 ℝ × I → ℝ) (hF : Measurable F) :
    Measurable (fun Z : D 1 ℝ =>
      ∑' n : ℕ,
        if (∀ m < n, unitJumpTimeCover m Z ≠ unitJumpTimeCover n Z)
        then F (Z, unitJumpTimeCover n Z) else 0) := by
  classical
  apply Measurable.tsum
  intro n
  have hset : MeasurableSet {Z : D 1 ℝ |
      ∀ m < n, unitJumpTimeCover m Z ≠ unitJumpTimeCover n Z} := by
    rw [show {Z : D 1 ℝ | ∀ m < n, unitJumpTimeCover m Z ≠ unitJumpTimeCover n Z} =
        ⋂ m : ℕ, {Z | m < n → unitJumpTimeCover m Z ≠ unitJumpTimeCover n Z} by
      ext Z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]]
    apply MeasurableSet.iInter
    intro m
    by_cases hm : m < n
    · simp only [hm, true_implies]
      exact (measurableSet_eq_fun (unitJumpTimeCover_spec.1 m)
        (unitJumpTimeCover_spec.1 n)).compl
    · simp [hm]
  have htrue : Measurable (fun Z : D 1 ℝ =>
      F (Z, unitJumpTimeCover n Z)) :=
    hF.comp (measurable_id.prodMk (unitJumpTimeCover_spec.1 n))
  exact Measurable.ite hset htrue measurable_const

private noncomputable def continuousPartM (t : I) (Z : D 1 ℝ) : ℝ :=
  Z t - pathInfM t (Z, (0 : I)) -
    ∑' n : ℕ,
      if (∀ m < n, unitJumpTimeCover m Z ≠ unitJumpTimeCover n Z)
      then residualM t (Z, unitJumpTimeCover n Z) else 0

private lemma measurable_continuousPartM (t : I) : Measurable (continuousPartM t) := by
  classical
  unfold continuousPartM
  have hZt : Measurable (fun Z : D 1 ℝ => Z t) :=
    BGW.Skorokhod.measurable_eval (T := (1 : ℝ)) (E := ℝ) t
  have hinf : Measurable (fun Z : D 1 ℝ => pathInfM t (Z, (0 : I))) :=
    (measurable_pathInfM t).comp (measurable_id.prodMk measurable_const)
  have hsum := measurable_tsum_unitJumpTimeCover (residualM t) (measurable_residualM t)
  exact (hZt.sub hinf).sub hsum

private lemma continuousPartM_eq (t : I) (Z : D 1 ℝ) (hZ : NoNegJump Z) :
    continuousPartM t Z = continuousPart Z t := by
  classical
  unfold continuousPartM
  have hcover : (∑' r : I, residual Z r t) =
      ∑' n : ℕ,
        if (∀ m < n, unitJumpTimeCover m Z ≠ unitJumpTimeCover n Z)
        then residual Z (unitJumpTimeCover n Z) t else 0 :=
    tsum_eq_tsum_unitJumpTimeCover
      (F := fun W r => residual W r t)
      (fun W r hno => residual_eq_zero_of_eq_leftLim W hno) Z
  have hsum : (∑' n : ℕ,
        if (∀ m < n, unitJumpTimeCover m Z ≠ unitJumpTimeCover n Z)
        then residualM t (Z, unitJumpTimeCover n Z) else 0) =
      ∑' r : I, residual Z r t := by
    rw [hcover]
    apply tsum_congr
    intro n
    by_cases hnew : ∀ m < n, unitJumpTimeCover m Z ≠ unitJumpTimeCover n Z
    · rw [ite_eq_left hnew, ite_eq_left hnew, residualM_eq_residual]
    · rw [ite_eq_right hnew, ite_eq_right hnew]
  have hpath : pathInfM t (Z, (0 : I)) = pathInf Z 0 t :=
    pathInfM_eq_pathInf t (0 : I) Z bot_le
  have hformula := NoNegJump.continuousPart_add_tsum_residual hZ t
  rw [hsum, hpath]
  linarith

/-- On the paths without negative jumps, `C_t` is a measurable function of the path. -/
theorem exists_measurable_continuousPart (t : I) :
    ∃ G : D 1 ℝ → ℝ, Measurable G ∧ ∀ f, NoNegJump f → continuousPart f t = G f := by
  refine ⟨continuousPartM t, measurable_continuousPartM t, ?_⟩
  intro f hf
  exact (continuousPartM_eq t f hf).symm

private lemma exists_measurable_sInf_continuousPart (s t : I) :
    ∃ G : D 1 ℝ → ℝ, Measurable G ∧
      ∀ f, NoNegJump f → G f = sInf (continuousPart f '' uIcc s t) := by
  classical
  let E := uIcc s t
  obtain ⟨K, hKc, hKd⟩ := TopologicalSpace.exists_countable_dense E
  let nodeCountableK : Countable K := hKc
  let G : D 1 ℝ → ℝ := fun f => ⨅ q : K, continuousPartM (q.val : I) f
  have hG : Measurable G := by
    dsimp [G]
    exact Measurable.iInf (fun q : K => measurable_continuousPartM (q.val : I))
  refine ⟨G, hG, ?_⟩
  intro f hf
  dsimp [G]
  have hterm (q : K) : continuousPartM (q.val : I) f = continuousPart f (q.val : I) :=
    continuousPartM_eq (q.val : I) f hf
  simp_rw [hterm]
  have hSne : (continuousPart f '' E).Nonempty :=
    ⟨continuousPart f s, s, left_mem_uIcc, rfl⟩
  have hbddS : BddBelow (continuousPart f '' E) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact measureReal_nonneg
  have nodeNonemptyE : Nonempty E := ⟨⟨s, left_mem_uIcc⟩⟩
  have nodeNonemptyK : Nonempty K := hKd.nonempty.to_subtype
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hm_lt : sInf (continuousPart f '' E) < sInf (continuousPart f '' E) + ε :=
      lt_add_of_pos_right _ hε
    obtain ⟨y, hy_mem, hy_lt⟩ :=
      exists_lt_of_csInf_lt (s := continuousPart f '' E) hSne hm_lt
    rcases hy_mem with ⟨x, hxE, rfl⟩
    let xE : E := ⟨x, hxE⟩
    let V : Set E := {z | continuousPart f (z : I) < sInf (continuousPart f '' E) + ε}
    have hVopen : IsOpen V :=
      isOpen_lt ((NoNegJump.continuous_continuousPart hf).comp continuous_subtype_val)
        continuous_const
    have hxV : xE ∈ V := by
      dsimp [V, xE]
      exact hy_lt
    obtain ⟨qE, hqK, hqV⟩ := hKd.exists_mem_open hVopen ⟨xE, hxV⟩
    have hbdd : BddBelow (Set.range fun q : K => continuousPart f (q.val : I)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact measureReal_nonneg
    have hiInf_le : (⨅ q : K, continuousPart f (q.val : I)) ≤ continuousPart f (qE : I) := by
      simpa using ciInf_le hbdd (⟨qE, hqK⟩ : K)
    exact le_trans hiInf_le (le_of_lt hqV)
  · apply le_ciInf
    intro q
    exact csInf_le hbddS ⟨(q.val : I), q.val.property, rfl⟩

private noncomputable def sInfContPartM (s t : I) : D 1 ℝ → ℝ :=
  (exists_measurable_sInf_continuousPart s t).choose

private lemma measurable_sInfContPartM (s t : I) : Measurable (sInfContPartM s t) :=
  (exists_measurable_sInf_continuousPart s t).choose_spec.1

private lemma sInfContPartM_eq (s t : I) (f : D 1 ℝ) (hf : NoNegJump f) :
    sInfContPartM s t f = sInf (continuousPart f '' uIcc s t) :=
  (exists_measurable_sInf_continuousPart s t).choose_spec.2 f hf

private noncomputable def labelCovTermM (s t : I) (p : D 1 ℝ × I) : ℝ :=
  min (residualM s p) (residualM t p) -
    residualM s p * residualM t p / (p.1 p.2 - Function.leftLim p.1 p.2)

private lemma measurable_labelCovTermM (s t : I) :
    Measurable (labelCovTermM s t) := by
  unfold labelCovTermM
  have hRs : Measurable (fun p : D 1 ℝ × I => residualM s p) := measurable_residualM s
  have hRt : Measurable (fun p : D 1 ℝ × I => residualM t p) := measurable_residualM t
  have hfr : Measurable (fun p : D 1 ℝ × I => p.1 p.2) :=
    (BGW.Skorokhod.measurable_eval₂ (T := (1 : ℝ)) (E := ℝ)).comp
      (measurable_fst.prodMk measurable_snd)
  have hleft : Measurable (fun p : D 1 ℝ × I => Function.leftLim p.1 p.2) :=
    measurable_unitLeftLim
  exact (hRs.min hRt).sub ((hRs.mul hRt).div (hfr.sub hleft))

private lemma labelCovTermM_eq (f : D 1 ℝ) (s t r : I) :
    labelCovTermM s t (f, r) =
      min (residual f r s) (residual f r t) -
        residual f r s * residual f r t / (f r - Function.leftLim f r) := by
  unfold labelCovTermM
  rw [residualM_eq_residual s f r, residualM_eq_residual t f r]

private lemma labelCovTermM_eq_zero (f : D 1 ℝ) (s t r : I)
    (hno : f r = Function.leftLim f r) :
    labelCovTermM s t (f, r) = 0 := by
  rw [labelCovTermM_eq f s t r, residual_eq_zero_of_eq_leftLim f hno,
    residual_eq_zero_of_eq_leftLim f hno]
  simp [hno]

/-- On the paths without negative jumps, the covariance of the labels at `s` and `t` is a measurable
function of the path. -/
theorem exists_measurable_labelCovariance (a : ℝ) (s t : I) :
    ∃ G : D 1 ℝ → ℝ, Measurable G ∧ ∀ f, NoNegJump f → labelCovariance a f s t = G f := by
  classical
  let G : D 1 ℝ → ℝ := fun f =>
    a * sInfContPartM s t f +
      ∑' n : ℕ,
        if (∀ m < n, unitJumpTimeCover m f ≠ unitJumpTimeCover n f)
        then labelCovTermM s t (f, unitJumpTimeCover n f) else 0
  have hG : Measurable G := by
    dsimp [G]
    have hconst : Measurable (fun _ : D 1 ℝ => a) := measurable_const
    exact (hconst.mul (measurable_sInfContPartM s t)).add
      (measurable_tsum_unitJumpTimeCover (labelCovTermM s t) (measurable_labelCovTermM s t))
  refine ⟨G, hG, ?_⟩
  intro f hf
  dsimp [G]
  have hcover : (∑' r : I, labelCovTermM s t (f, r)) =
      ∑' n : ℕ,
        if (∀ m < n, unitJumpTimeCover m f ≠ unitJumpTimeCover n f)
        then labelCovTermM s t (f, unitJumpTimeCover n f) else 0 :=
    tsum_eq_tsum_unitJumpTimeCover
      (F := fun Z r => labelCovTermM s t (Z, r))
      (fun Z r hno => labelCovTermM_eq_zero Z s t r hno) f
  have hsum : (∑' n : ℕ,
        if (∀ m < n, unitJumpTimeCover m f ≠ unitJumpTimeCover n f)
        then labelCovTermM s t (f, unitJumpTimeCover n f) else 0) =
      ∑' r : I, (min (residual f r s) (residual f r t) -
        residual f r s * residual f r t / (f r - Function.leftLim f r)) := by
    rw [← hcover]
    apply tsum_congr
    intro r
    exact labelCovTermM_eq f s t r
  rw [labelCovariance, sInfContPartM_eq s t f hf, hsum]

private noncomputable def cycleTermM (s t : I) (p : D 1 ℝ × I) : ℝ :=
  min |residualM s p - residualM t p|
    ((p.1 p.2 - Function.leftLim p.1 p.2) - |residualM s p - residualM t p|)

private lemma measurable_cycleTermM (s t : I) : Measurable (cycleTermM s t) := by
  unfold cycleTermM
  have hRs : Measurable (fun p : D 1 ℝ × I => residualM s p) := measurable_residualM s
  have hRt : Measurable (fun p : D 1 ℝ × I => residualM t p) := measurable_residualM t
  have hfr : Measurable (fun p : D 1 ℝ × I => p.1 p.2) :=
    (BGW.Skorokhod.measurable_eval₂ (T := (1 : ℝ)) (E := ℝ)).comp
      (measurable_fst.prodMk measurable_snd)
  have hleft : Measurable (fun p : D 1 ℝ × I => Function.leftLim p.1 p.2) :=
    measurable_unitLeftLim
  have habs : Measurable (fun p : D 1 ℝ × I => |residualM s p - residualM t p|) :=
    continuous_abs.measurable.comp (hRs.sub hRt)
  exact habs.min ((hfr.sub hleft).sub habs)

private lemma cycleTermM_eq (f : D 1 ℝ) (s t r : I) :
    cycleTermM s t (f, r) = cycleDist f r (residual f r s) (residual f r t) := by
  unfold cycleTermM cycleDist
  rw [residualM_eq_residual s f r, residualM_eq_residual t f r]

private lemma cycleTermM_eq_zero (f : D 1 ℝ) (s t r : I)
    (hno : f r = Function.leftLim f r) :
    cycleTermM s t (f, r) = 0 := by
  rw [cycleTermM_eq f s t r, residual_eq_zero_of_eq_leftLim f hno,
    residual_eq_zero_of_eq_leftLim f hno]
  simp [cycleDist, hno]

/-- On the paths without negative jumps, the looptree distance between `s` and `t` is a measurable
function of the path. -/
theorem exists_measurable_pathLoopDist (a : ℝ) (s t : I) :
    ∃ G : D 1 ℝ → ℝ, Measurable G ∧ ∀ f, NoNegJump f → pathLoopDist a f s t = G f := by
  classical
  let G : D 1 ℝ → ℝ := fun f =>
    (∑' n : ℕ,
        if (∀ m < n, unitJumpTimeCover m f ≠ unitJumpTimeCover n f)
        then cycleTermM s t (f, unitJumpTimeCover n f) else 0) +
      a * (continuousPartM s f + continuousPartM t f - 2 * sInfContPartM s t f)
  have hG : Measurable G := by
    dsimp [G]
    have hconst : Measurable (fun _ : D 1 ℝ => a) := measurable_const
    have hsum := measurable_tsum_unitJumpTimeCover (cycleTermM s t) (measurable_cycleTermM s t)
    have hdist : Measurable (fun f : D 1 ℝ =>
        continuousPartM s f + continuousPartM t f - 2 * sInfContPartM s t f) :=
      ((measurable_continuousPartM s).add (measurable_continuousPartM t)).sub
        ((measurable_const : Measurable (fun _ : D 1 ℝ => (2 : ℝ))).mul
          (measurable_sInfContPartM s t))
    exact hsum.add (hconst.mul hdist)
  refine ⟨G, hG, ?_⟩
  intro f hf
  dsimp [G]
  have hcover : (∑' r : I, cycleTermM s t (f, r)) =
      ∑' n : ℕ,
        if (∀ m < n, unitJumpTimeCover m f ≠ unitJumpTimeCover n f)
        then cycleTermM s t (f, unitJumpTimeCover n f) else 0 :=
    tsum_eq_tsum_unitJumpTimeCover
      (F := fun Z r => cycleTermM s t (Z, r))
      (fun Z r hno => cycleTermM_eq_zero Z s t r hno) f
  have hsum : (∑' n : ℕ,
        if (∀ m < n, unitJumpTimeCover m f ≠ unitJumpTimeCover n f)
        then cycleTermM s t (f, unitJumpTimeCover n f) else 0) =
      ∑' r : I, cycleDist f r (residual f r s) (residual f r t) := by
    rw [← hcover]
    apply tsum_congr
    intro r
    exact cycleTermM_eq f s t r
  rw [pathLoopDist, continuousPartDist, hsum, continuousPartM_eq s f hf,
    continuousPartM_eq t f hf, sInfContPartM_eq s t f hf]

end LevyMaps
