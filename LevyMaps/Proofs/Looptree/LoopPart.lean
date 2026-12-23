module

public import LevyMaps.Statements.Definitions
public import BGW.Looptrees.ExcursionCoding

/-! # The loop part of the looptree distance -/

@[expose] public section

namespace LevyMaps

open Set BGW.Skorokhod BGW.Looptrees
open scoped unitInterval Classical

variable {f : D 1 ℝ}

private theorem prec_iff_ancestor (f : D 1 ℝ) (s t : I) :
    Prec f s t ↔ s < t ∧ excursionAncestor f s t := by
  constructor
  · intro h
    exact ⟨h.1, ⟨h.1.le, by simpa [pathInf, excursionInf] using h.2⟩⟩
  · rintro ⟨hlt, hanc⟩
    exact ⟨hlt, by simpa [pathInf, excursionInf] using hanc.2⟩

private theorem prec_iff_ancestor_ne (f : D 1 ℝ) (s t : I) :
    Prec f s t ↔ excursionAncestor f s t ∧ s ≠ t := by
  rw [prec_iff_ancestor]
  constructor
  · rintro ⟨hlt, hanc⟩
    exact ⟨hanc, hlt.ne⟩
  · rintro ⟨hanc, hne⟩
    exact ⟨lt_of_le_of_ne hanc.1 hne, hanc⟩

private theorem prec_of_ancestor_lt (f : D 1 ℝ) {s t : I}
    (hanc : excursionAncestor f s t) (hlt : s < t) : Prec f s t :=
  ⟨hlt, by simpa [pathInf, excursionInf] using hanc.2⟩

private theorem residual_eq_totalCoord (hf : IsLoopExcursion f) (r t : I) :
    residual f r t = excursionTotalCoord f r t := by
  rcases lt_trichotomy r t with hlt | rfl | hgt
  · by_cases hprec : Prec f r t
    · have hanc : excursionAncestor f r t := ((prec_iff_ancestor f r t).mp hprec).2
      have hres : residual f r t = pathInf f r t - Function.leftLim f r := by
        simp [residual, hprec]
      have htot : excursionTotalCoord f r t = excursionAncestorCoord f r t :=
        (excursionTotalCoord_spec f hf r t).2.1 hanc
      rw [hres, htot]
      simp [excursionAncestorCoord, pathInf, excursionInf]
    · have hanc : ¬ excursionAncestor f r t := fun ha =>
        hprec ((prec_iff_ancestor f r t).mpr ⟨hlt, ha⟩)
      have hres : residual f r t = 0 := by
        have hne : r ≠ t := hlt.ne
        simp [residual, hprec, hne]
      rw [hres, (excursionTotalCoord_spec f hf r t).2.2.1 hanc]
  · have hself : pathInf f r r = f r := by
      simp [pathInf]
    have hres : residual f r r = f r - Function.leftLim f r := by
      simp [residual, hself]
    rw [hres]
    exact ((excursionTotalCoord_spec f hf r r).2.2.2).symm
  · have hprec : ¬ Prec f r t := fun h => (not_lt_of_gt hgt) h.1
    have hne : r ≠ t := hgt.ne'
    have hres : residual f r t = 0 := by simp [residual, hprec, hne]
    have htot : excursionTotalCoord f r t = 0 := by
      unfold excursionTotalCoord
      rw [ite_eq_right (not_le_of_gt hgt)]
    rw [hres, htot]

private theorem cycleDist_eq_loopCircleDist (f : D 1 ℝ) (r : I) (a b : ℝ) :
    cycleDist f r a b = loopCircleDist (excursionJump f r) a b := rfl

private theorem prec_of_ancestor_chain (hf : IsLoopExcursion f) {c r u : I}
    (hcr : c < r) (hcu : excursionAncestor f c u) (hru : excursionAncestor f r u) :
    Prec f c r := by
  refine ⟨hcr, ?_⟩
  have h1 : excursionInf f c u ≤ excursionInf f c r :=
    excursionInf_antitone_right_aux f hf hcr.le hru.1
  have h2 : Function.leftLim f c ≤ excursionInf f c r := hcu.2.trans h1
  simpa [pathInf, excursionInf] using h2

private theorem excursionAncestor_lastCommonAncestor (hf : IsLoopExcursion f) (s t : I) :
    excursionAncestor f (lastCommonAncestor f s t) s ∧
    excursionAncestor f (lastCommonAncestor f s t) t := by
  let C : Set I := {r | Prec f r s ∧ Prec f r t}
  have hlca : lastCommonAncestor f s t = sSup C := rfl
  have hCbdd : BddAbove C :=
    ⟨min s t, fun r hr => le_min hr.1.1.le hr.2.1.le⟩
  by_cases hne : C.Nonempty
  · obtain ⟨u, _hu_mono, hu_tend, huC⟩ := exists_seq_tendsto_sSup hne hCbdd
    have huc : ∀ n, u n ≤ sSup C := fun n => le_csSup hCbdd (huC n)
    have hleft_tend : Filter.Tendsto (fun n => Function.leftLim f (u n)) Filter.atTop
        (nhds (Function.leftLim f (sSup C))) := by
      have hwithin : Filter.Tendsto u Filter.atTop
          (nhdsWithin (sSup C) (Iic (sSup C))) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hu_tend, Filter.Eventually.of_forall fun n => Set.mem_Iic.mpr (huc n)⟩
      exact (continuousWithinAt_leftLim_Iic
        ((isCadlag f).tendsto_nhdsLT_leftLim (sSup C))).tendsto.comp hwithin
    have hcs : sSup C ≤ s := csSup_le hne fun r hr => hr.1.1.le
    have hct : sSup C ≤ t := csSup_le hne fun r hr => hr.2.1.le
    have hleft_s : Function.leftLim f (sSup C) ≤ excursionInf f (sSup C) s := by
      apply le_of_tendsto hleft_tend
      apply Filter.Eventually.of_forall
      intro n
      have h1 : Function.leftLim f (u n) ≤ excursionInf f (u n) s := (huC n).1.2
      have h2 : excursionInf f (u n) s ≤ excursionInf f (sSup C) s :=
        excursionInf_mono_left_aux f hf (huc n) hcs
      exact h1.trans h2
    have hleft_t : Function.leftLim f (sSup C) ≤ excursionInf f (sSup C) t := by
      apply le_of_tendsto hleft_tend
      apply Filter.Eventually.of_forall
      intro n
      have h1 : Function.leftLim f (u n) ≤ excursionInf f (u n) t := (huC n).2.2
      have h2 : excursionInf f (u n) t ≤ excursionInf f (sSup C) t :=
        excursionInf_mono_left_aux f hf (huc n) hct
      exact h1.trans h2
    rw [hlca]
    exact ⟨⟨hcs, hleft_s⟩, ⟨hct, hleft_t⟩⟩
  · have hCempty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hc0 : lastCommonAncestor f s t = 0 := by
      rw [hlca, hCempty, csSup_empty]
      exact Subtype.ext rfl
    rw [hc0]
    exact ⟨excursionAncestor_zero f hf s, excursionAncestor_zero f hf t⟩

private theorem not_prec_both_of_lca_lt (f : D 1 ℝ) {s t r : I}
    (hrc : lastCommonAncestor f s t < r) :
    ¬ (Prec f r s ∧ Prec f r t) := by
  intro h
  have hbdd : BddAbove {r : I | Prec f r s ∧ Prec f r t} :=
    ⟨min s t, fun x hx => le_min hx.1.1.le hx.2.1.le⟩
  have hle : r ≤ lastCommonAncestor f s t := by
    simpa [lastCommonAncestor] using le_csSup hbdd h
  exact (not_le_of_gt hrc) hle

private theorem ancestor_iff_of_lt_lca (hf : IsLoopExcursion f) {s t r c : I}
    (hrc : r < c) (hcs : excursionAncestor f c s) (hct : excursionAncestor f c t) :
    excursionAncestor f r s ↔ excursionAncestor f r t := by
  have hstep : ∀ u v, excursionAncestor f c u → excursionAncestor f c v →
      excursionAncestor f r u → excursionAncestor f r v := by
    intro u v hcu hcv hru
    have hrc_anc : excursionAncestor f r c := by
      refine ⟨hrc.le, ?_⟩
      have hmono : excursionInf f r u ≤ excursionInf f r c :=
        excursionInf_antitone_right_aux f hf hrc.le hcu.1
      exact hru.2.trans hmono
    exact excursionAncestor_trans f hf r c v hrc_anc hcv
  exact ⟨hstep s t hcs hct, hstep t s hct hcs⟩

private theorem totalCoord_eq_of_lt_lca (hf : IsLoopExcursion f) {s t r : I}
    (hrc : r < lastCommonAncestor f s t) :
    excursionTotalCoord f r s = excursionTotalCoord f r t := by
  obtain ⟨hcs, hct⟩ := excursionAncestor_lastCommonAncestor hf s t
  have hiff := ancestor_iff_of_lt_lca hf hrc hcs hct
  by_cases hrs : excursionAncestor f r s
  · have hrt : excursionAncestor f r t := hiff.mp hrs
    rw [(excursionTotalCoord_spec f hf r s).2.1 hrs,
      (excursionTotalCoord_spec f hf r t).2.1 hrt]
    have h1 : excursionInf f r s = excursionInf f r (lastCommonAncestor f s t) :=
      excursionInf_eq_of_ancestor_chain_aux f hf hrs hcs hrc
    have h2 : excursionInf f r t = excursionInf f r (lastCommonAncestor f s t) :=
      excursionInf_eq_of_ancestor_chain_aux f hf hrt hct hrc
    simp only [excursionAncestorCoord, h1, h2]
  · have hrt : ¬ excursionAncestor f r t := fun h => hrs (hiff.mpr h)
    rw [(excursionTotalCoord_spec f hf r s).2.2.1 hrs,
      (excursionTotalCoord_spec f hf r t).2.2.1 hrt]

private theorem loopCircleDist_eq_zero_left_of_zero_or_L (L x y : ℝ)
    (hx : x ∈ Icc 0 L) (hy : y = 0 ∨ y = L) :
    loopCircleDist L x y = loopCircleDist L 0 x := by
  rcases hy with hy0 | hyL
  · rw [hy0]
    simp only [loopCircleDist, sub_zero, zero_sub, abs_neg]
  · rw [hyL]
    have h1 : |x - L| = L - x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
      ring
    have h2 : |0 - x| = x := by
      rw [zero_sub, abs_neg, abs_of_nonneg hx.1]
    simp only [loopCircleDist, h1, h2]
    have h3 : L - (L - x) = x := by ring
    rw [h3, min_comm]

private theorem loopCircleDist_eq_zero_of_zero_or_L (L x y : ℝ) (hL : 0 ≤ L)
    (hx : x = 0 ∨ x = L) (hy : y = 0 ∨ y = L) :
    loopCircleDist L x y = 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have hLmem : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  rcases hx with hx0 | hxL
  · rw [hx0]
    rcases hy with hy0 | hyL
    · rw [hy0]
      exact (loopCircleDist_laws L hL 0 0 0 h0 h0 h0).2.1
    · rw [hyL]
      exact (loopCircleDist_endpoints L hL 0 L h0 hLmem).1
  · rw [hxL]
    rcases hy with hy0 | hyL
    · rw [hy0]
      have hsym : loopCircleDist L L 0 = loopCircleDist L 0 L :=
        (loopCircleDist_laws L hL L 0 L hLmem h0 hLmem).2.2.1
      rw [hsym]
      exact (loopCircleDist_endpoints L hL 0 L h0 hLmem).1
    · rw [hyL]
      exact (loopCircleDist_laws L hL L L L hLmem hLmem hLmem).2.1

private theorem totalCoord_eq_zero_or_jump (hf : IsLoopExcursion f) (r u : I)
    (h : ¬ Prec f r u) :
    excursionTotalCoord f r u = 0 ∨ excursionTotalCoord f r u = excursionJump f r := by
  by_cases hanc : excursionAncestor f r u
  · right
    have hru : r = u := by
      apply le_antisymm hanc.1
      by_contra hnot
      exact h (prec_of_ancestor_lt f hanc (lt_of_not_ge hnot))
    subst u
    exact (excursionTotalCoord_spec f hf r r).2.2.2
  · exact Or.inl ((excursionTotalCoord_spec f hf r u).2.2.1 hanc)

private theorem loopTerm_eq_decompose (hf : IsLoopExcursion f) (s t r : I) :
    excursionLoopTerm f s t r =
      (if Prec f (lastCommonAncestor f s t) r ∧ Prec f r s then
        cycleDist f r 0 (residual f r s) else 0) +
      (if Prec f (lastCommonAncestor f s t) r ∧ Prec f r t then
        cycleDist f r 0 (residual f r t) else 0) +
      (if r = lastCommonAncestor f s t then
        cycleDist f (lastCommonAncestor f s t)
          (residual f (lastCommonAncestor f s t) s)
          (residual f (lastCommonAncestor f s t) t) else 0) := by
  set c := lastCommonAncestor f s t with hc
  obtain ⟨hcs, hct⟩ := excursionAncestor_lastCommonAncestor hf s t
  rcases lt_trichotomy r c with hrc | hrc | hcr
  · have hnot : ¬ Prec f c r := fun h => (not_lt_of_gt hrc) h.1
    have hrc' : r < lastCommonAncestor f s t := by rwa [← hc]
    have hp : excursionTotalCoord f r s = excursionTotalCoord f r t :=
      totalCoord_eq_of_lt_lca hf hrc'
    have hL : 0 ≤ excursionJump f r := (excursionJump_nonneg f hf).1 r
    have hy : excursionTotalCoord f r t ∈ Icc 0 (excursionJump f r) :=
      (excursionTotalCoord_spec f hf r t).1
    have hloop : loopCircleDist (excursionJump f r)
        (excursionTotalCoord f r s) (excursionTotalCoord f r t) = 0 := by
      rw [hp]
      exact (loopCircleDist_laws (excursionJump f r) hL _ _ _ hy hy hy).2.1
    rw [excursionLoopTerm, hloop]
    simp [hnot, hrc.ne]
  · subst r
    have hnot : ¬ Prec f c c := fun h => lt_irrefl _ h.1
    rw [excursionLoopTerm]
    simp only [hnot, false_and, ite_false, ite_true, zero_add]
    rw [cycleDist_eq_loopCircleDist, residual_eq_totalCoord hf c s,
      residual_eq_totalCoord hf c t]
  · have hne : r ≠ c := ne_of_gt hcr
    have hL : 0 ≤ excursionJump f r := (excursionJump_nonneg f hf).1 r
    have hx : excursionTotalCoord f r s ∈ Icc 0 (excursionJump f r) :=
      (excursionTotalCoord_spec f hf r s).1
    have hy : excursionTotalCoord f r t ∈ Icc 0 (excursionJump f r) :=
      (excursionTotalCoord_spec f hf r t).1
    by_cases hprec_cr : Prec f c r
    · have hcr' : lastCommonAncestor f s t < r := by rwa [← hc]
      have hnotboth : ¬ (Prec f r s ∧ Prec f r t) := not_prec_both_of_lca_lt f hcr'
      by_cases hps : Prec f r s
      · have hpt : ¬ Prec f r t := fun h => hnotboth ⟨hps, h⟩
        have hyL : excursionTotalCoord f r t = 0 ∨
            excursionTotalCoord f r t = excursionJump f r :=
          totalCoord_eq_zero_or_jump hf r t hpt
        have hloop : loopCircleDist (excursionJump f r)
            (excursionTotalCoord f r s) (excursionTotalCoord f r t) =
            loopCircleDist (excursionJump f r) 0 (excursionTotalCoord f r s) :=
          loopCircleDist_eq_zero_left_of_zero_or_L (excursionJump f r)
            (excursionTotalCoord f r s) (excursionTotalCoord f r t) hx hyL
        have hbs : (if Prec f c r ∧ Prec f r s then
            cycleDist f r 0 (residual f r s) else 0) =
            loopCircleDist (excursionJump f r) 0 (excursionTotalCoord f r s) := by
          rw [ite_eq_left ⟨hprec_cr, hps⟩, cycleDist_eq_loopCircleDist,
            residual_eq_totalCoord hf r s]
        have hbt : (if Prec f c r ∧ Prec f r t then
            cycleDist f r 0 (residual f r t) else 0) = 0 := by
          rw [ite_eq_right (by simp [hpt])]
        rw [excursionLoopTerm, hloop, hbs, hbt]
        simp [hne]
      · by_cases hpt : Prec f r t
        · have hxL : excursionTotalCoord f r s = 0 ∨
              excursionTotalCoord f r s = excursionJump f r :=
            totalCoord_eq_zero_or_jump hf r s hps
          have hsym : loopCircleDist (excursionJump f r)
              (excursionTotalCoord f r s) (excursionTotalCoord f r t) =
              loopCircleDist (excursionJump f r)
              (excursionTotalCoord f r t) (excursionTotalCoord f r s) := by
            simp only [loopCircleDist, abs_sub_comm]
          have hloop : loopCircleDist (excursionJump f r)
              (excursionTotalCoord f r s) (excursionTotalCoord f r t) =
              loopCircleDist (excursionJump f r) 0 (excursionTotalCoord f r t) := by
            rw [hsym]
            exact loopCircleDist_eq_zero_left_of_zero_or_L (excursionJump f r)
              (excursionTotalCoord f r t) (excursionTotalCoord f r s) hy hxL
          have hbs : (if Prec f c r ∧ Prec f r s then
              cycleDist f r 0 (residual f r s) else 0) = 0 := by
            rw [ite_eq_right (by simp [hps])]
          have hbt : (if Prec f c r ∧ Prec f r t then
              cycleDist f r 0 (residual f r t) else 0) =
              loopCircleDist (excursionJump f r) 0 (excursionTotalCoord f r t) := by
            rw [ite_eq_left ⟨hprec_cr, hpt⟩, cycleDist_eq_loopCircleDist,
              residual_eq_totalCoord hf r t]
          rw [excursionLoopTerm, hloop, hbs, hbt]
          simp [hne]
        · have hxL : excursionTotalCoord f r s = 0 ∨
              excursionTotalCoord f r s = excursionJump f r :=
            totalCoord_eq_zero_or_jump hf r s hps
          have hyL : excursionTotalCoord f r t = 0 ∨
              excursionTotalCoord f r t = excursionJump f r :=
            totalCoord_eq_zero_or_jump hf r t hpt
          have hloop : loopCircleDist (excursionJump f r)
              (excursionTotalCoord f r s) (excursionTotalCoord f r t) = 0 :=
            loopCircleDist_eq_zero_of_zero_or_L (excursionJump f r)
              (excursionTotalCoord f r s) (excursionTotalCoord f r t) hL hxL hyL
          have hbs : (if Prec f c r ∧ Prec f r s then
              cycleDist f r 0 (residual f r s) else 0) = 0 := by
            rw [ite_eq_right (by simp [hps])]
          have hbt : (if Prec f c r ∧ Prec f r t then
              cycleDist f r 0 (residual f r t) else 0) = 0 := by
            rw [ite_eq_right (by simp [hpt])]
          rw [excursionLoopTerm, hloop, hbs, hbt]
          simp [hne]
    · have hxs0 : excursionTotalCoord f r s = 0 := by
        have hnotanc : ¬ excursionAncestor f r s := fun hanc =>
          hprec_cr (prec_of_ancestor_chain hf hcr hcs hanc)
        exact (excursionTotalCoord_spec f hf r s).2.2.1 hnotanc
      have hyt0 : excursionTotalCoord f r t = 0 := by
        have hnotanc : ¬ excursionAncestor f r t := fun hanc =>
          hprec_cr (prec_of_ancestor_chain hf hcr hct hanc)
        exact (excursionTotalCoord_spec f hf r t).2.2.1 hnotanc
      have hloop : loopCircleDist (excursionJump f r)
          (excursionTotalCoord f r s) (excursionTotalCoord f r t) = 0 := by
        rw [hxs0, hyt0]
        have h0 : (0 : ℝ) ∈ Icc 0 (excursionJump f r) := ⟨le_rfl, hL⟩
        exact (loopCircleDist_laws (excursionJump f r) hL 0 0 0 h0 h0 h0).2.1
      rw [excursionLoopTerm, hloop]
      simp [hprec_cr, hne]

theorem summable_branch (hf : IsLoopExcursion f) (b t : I) :
    Summable fun r : I => if Prec f b r ∧ Prec f r t then cycleDist f r 0 (residual f r t) else 0 := by
  apply (summable_excursionTotalCoord f hf t).of_nonneg_of_le
  · intro r
    split_ifs with h
    · have hL : 0 ≤ excursionJump f r := (excursionJump_nonneg f hf).1 r
      have hres_mem : residual f r t ∈ Icc 0 (excursionJump f r) := by
        rw [residual_eq_totalCoord hf r t]
        exact (excursionTotalCoord_spec f hf r t).1
      have h0_mem : (0 : ℝ) ∈ Icc 0 (excursionJump f r) := ⟨le_rfl, hL⟩
      have hnonneg := (loopCircleDist_laws (excursionJump f r) hL 0 (residual f r t) 0
        h0_mem hres_mem h0_mem).1
      simpa [cycleDist, loopCircleDist, excursionJump] using hnonneg
    · exact le_rfl
  · intro r
    split_ifs with h
    · have htot : residual f r t = excursionTotalCoord f r t := residual_eq_totalCoord hf r t
      have hx : 0 ≤ excursionTotalCoord f r t := (excursionTotalCoord_spec f hf r t).1.1
      rw [htot]
      have hle : cycleDist f r 0 (excursionTotalCoord f r t) ≤
          |0 - excursionTotalCoord f r t| := by
        unfold cycleDist
        exact min_le_left _ _
      simpa [zero_sub, abs_neg, abs_of_nonneg hx] using hle
    · exact (excursionTotalCoord_spec f hf r t).1.1

theorem looptreeDist_eq (hf : IsLoopExcursion f) (a : ℝ) (s t : I) :
    looptreeDist a f s t = excursionLoopDist f s t + a * continuousPartDist f s t := by
  unfold looptreeDist
  set c := lastCommonAncestor f s t with hc
  have hdecomp : excursionLoopDist f s t = branchLength f c s + branchLength f c t +
      cycleDist f c (residual f c s) (residual f c t) := by
    have hsum_s : Summable (fun r : I =>
        if Prec f c r ∧ Prec f r s then cycleDist f r 0 (residual f r s) else 0) :=
      summable_branch hf c s
    have hsum_t : Summable (fun r : I =>
        if Prec f c r ∧ Prec f r t then cycleDist f r 0 (residual f r t) else 0) :=
      summable_branch hf c t
    have hsum_c : Summable (fun r : I =>
        if r = c then cycleDist f c (residual f c s) (residual f c t) else 0) :=
      (hasSum_ite_eq c (cycleDist f c (residual f c s) (residual f c t))).summable
    have hpoint : ∀ r : I, excursionLoopTerm f s t r =
        (if Prec f c r ∧ Prec f r s then cycleDist f r 0 (residual f r s) else 0) +
        (if Prec f c r ∧ Prec f r t then cycleDist f r 0 (residual f r t) else 0) +
        (if r = c then cycleDist f c (residual f c s) (residual f c t) else 0) := by
      intro r
      have h := loopTerm_eq_decompose hf s t r
      simpa [← hc] using h
    calc
      excursionLoopDist f s t = ∑' r : I, excursionLoopTerm f s t r := rfl
      _ = ∑' r : I, ((if Prec f c r ∧ Prec f r s then
            cycleDist f r 0 (residual f r s) else 0) +
          (if Prec f c r ∧ Prec f r t then cycleDist f r 0 (residual f r t) else 0) +
          (if r = c then cycleDist f c (residual f c s) (residual f c t) else 0)) :=
            tsum_congr hpoint
      _ = branchLength f c s + branchLength f c t +
          cycleDist f c (residual f c s) (residual f c t) := by
            rw [(hsum_s.add hsum_t).tsum_add hsum_c, hsum_s.tsum_add hsum_t, tsum_ite_eq]
            simp [branchLength]
  rw [hdecomp]

end LevyMaps
