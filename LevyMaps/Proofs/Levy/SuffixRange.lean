module

public import LevyMaps.Proofs.Levy.BridgeMinimum
public import LevyMaps.Proofs.Levy.BridgePrefix
public import LevyMaps.Proofs.Levy.NoNegJump
public import LevyMaps.Proofs.Levy.Record
public import LevyMaps.Proofs.Levy.Reversal
public import LevyMaps.Proofs.Looptree.PathDistance
public import LevyMaps.Proofs.Theorem12.BridgeLocal
public import LevyMaps.Proofs.Labels.Measurability
public import LevyMaps.Proofs.Levy.ExcursionConvergence
public import BGW.Skorokhod.JumpEnumeration

/-!
# The range of the suffix infima of a Lévy bridge and of its excursion
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}


private lemma bddBelow_rangeD {T : ℝ} (f : D T ℝ) : BddBelow (Set.range f) :=
  (isBounded_range f).bddBelow

private lemma bddAbove_rangeD {T : ℝ} (f : D T ℝ) : BddAbove (Set.range f) :=
  (isBounded_range f).bddAbove

private lemma bddBelow_image_IccD {T : ℝ} (f : D T ℝ) (s t : Set.Icc (0 : ℝ) T) :
    BddBelow (f '' Set.Icc s t) := by
  rcases bddBelow_rangeD f with ⟨m, hm⟩
  exact ⟨m, by rintro _ ⟨u, _, rfl⟩; exact hm ⟨u, rfl⟩⟩

private lemma bddAbove_image_IccD {T : ℝ} (f : D T ℝ) (s t : Set.Icc (0 : ℝ) T) :
    BddAbove (f '' Set.Icc s t) := by
  rcases bddAbove_rangeD f with ⟨m, hm⟩
  exact ⟨m, by rintro _ ⟨u, _, rfl⟩; exact hm ⟨u, rfl⟩⟩

private lemma image_Icc_nonemptyD {T : ℝ} (f : D T ℝ) {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t) :
    (f '' Set.Icc s t).Nonempty :=
  ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩

private noncomputable def pathInfD {T : ℝ} (f : D T ℝ) (s t : Set.Icc (0 : ℝ) T) : ℝ :=
  sInf (f '' Set.Icc s t)

private lemma pathInfD_le {T : ℝ} (f : D T ℝ) {s t u : Set.Icc (0 : ℝ) T}
    (hu : u ∈ Set.Icc s t) : pathInfD f s t ≤ f u :=
  csInf_le (bddBelow_image_IccD f s t) ⟨u, hu, rfl⟩

private lemma le_pathInfD {T : ℝ} (f : D T ℝ) {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t) {c : ℝ}
    (hc : ∀ u ∈ Set.Icc s t, c ≤ f u) : c ≤ pathInfD f s t :=
  le_csInf (image_Icc_nonemptyD f hst) (by rintro _ ⟨u, hu, rfl⟩; exact hc u hu)

private noncomputable def runSupD {T : ℝ} (hT : 0 ≤ T) (f : D T ℝ)
    (t : Set.Icc (0 : ℝ) T) : ℝ :=
  sSup (f '' Set.Icc ⟨0, le_rfl, hT⟩ t)

private lemma runSupD_mono {T : ℝ} (hT : 0 ≤ T) (f : D T ℝ) :
    Monotone (runSupD hT f) := by
  intro s t hst
  unfold runSupD
  apply csSup_le
  · exact ⟨f ⟨0, le_rfl, hT⟩, ⟨⟨0, le_rfl, hT⟩, ⟨le_rfl, s.2.1⟩, rfl⟩⟩
  · rintro y ⟨u, hu, rfl⟩
    exact le_csSup (bddAbove_image_IccD f ⟨0, le_rfl, hT⟩ t)
      ⟨u, ⟨hu.1, hu.2.trans hst⟩, rfl⟩

private lemma eval_le_runSupD {T : ℝ} (hT : 0 ≤ T) (f : D T ℝ) (t : Set.Icc (0 : ℝ) T) :
    f t ≤ runSupD hT f t := by
  unfold runSupD
  exact le_csSup (bddAbove_image_IccD f ⟨0, le_rfl, hT⟩ t)
    ⟨t, ⟨le_rfl.trans t.2.1, le_rfl⟩, rfl⟩

private lemma runSupD_sub_const {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) (c : ℝ) :
    sSup ((fun x : ℝ => x - c) '' S) = sSup S - c := by
  have hne' : ((fun x : ℝ => x - c) '' S).Nonempty := hne.image _
  have hbdd' : BddAbove ((fun x : ℝ => x - c) '' S) := by
    rcases hbdd with ⟨M, hM⟩
    refine ⟨M - c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact sub_le_sub_right (hM hx) c
  apply le_antisymm
  · apply csSup_le hne'
    rintro _ ⟨x, hx, rfl⟩
    exact sub_le_sub_right (le_csSup hbdd hx) c
  · have hle : sSup S ≤ sSup ((fun x : ℝ => x - c) '' S) + c := by
      apply csSup_le hne
      intro x hx
      have hmem : x - c ∈ (fun x : ℝ => x - c) '' S := ⟨x, hx, rfl⟩
      linarith [le_csSup hbdd' hmem]
    linarith

private def NoNegJumpD {T : ℝ} (f : D T ℝ) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) T, Function.leftLim f t ≤ f t

private lemma noNegJumpD_of_noNegJump {f : D 1 ℝ} (hf : NoNegJump f) :
    NoNegJumpD f :=
  fun t => hf t

private lemma noNegJumpD_reverseIncrements {T : ℝ} (hT : 0 ≤ T) {f : D T ℝ}
    (hnj : NoNegJumpD f) : NoNegJumpD (reverseIncrements hT f) := by
  intro u
  by_cases hu : (u : ℝ) = 0
  · have hubot : IsBot u := by
      intro v
      change (u : ℝ) ≤ (v : ℝ)
      rw [hu]
      exact v.2.1
    rw [leftLim_eq_of_isBot hubot]
  · have hupos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu)
    rw [BridgeLocal.leftLim_reverseIncrements hT f hupos, reverseIncrements_apply]
    have hle : Function.leftLim f ⟨T - (u : ℝ), by linarith [u.2.2], by linarith [u.2.1]⟩ ≤
        f ⟨T - (u : ℝ), by linarith [u.2.2], by linarith [u.2.1]⟩ := hnj _
    linarith

private lemma runSupD_reverseIncrements_eq {T : ℝ} (hT : 0 ≤ T) (f : D T ℝ)
    (hnj : NoNegJumpD f) (s : Set.Icc (0 : ℝ) T) :
    runSupD hT (reverseIncrements hT f)
        ⟨T - (s : ℝ), by linarith [s.2.2], by linarith [s.2.1]⟩ =
      f ⟨T, hT, le_rfl⟩ -
        min (Function.leftLim f s) (pathInfD f s ⟨T, hT, le_rfl⟩) := by
  let W : Set.Icc (0 : ℝ) T := ⟨T - (s : ℝ), by linarith [s.2.2], by linarith [s.2.1]⟩
  let top : Set.Icc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
  have hW0 : (0 : ℝ) ≤ (W : ℝ) := W.2.1
  apply le_antisymm
  · unfold runSupD
    apply csSup_le
    · exact ⟨reverseIncrements hT f ⟨0, le_rfl, hT⟩, ⟨⟨0, le_rfl, hT⟩, ⟨le_rfl, W.2.1⟩, rfl⟩⟩
    · rintro y ⟨u, hu, rfl⟩
      rw [reverseIncrements_apply]
      apply sub_le_sub_left
      let v : Set.Icc (0 : ℝ) T :=
        ⟨T - (u : ℝ), by linarith [u.2.2], by linarith [u.2.1]⟩
      have hsv : s ≤ v := by
        apply Subtype.coe_le_coe.mpr
        change (s : ℝ) ≤ T - (u : ℝ)
        have hsl : (s : ℝ) = T - (W : ℝ) := by dsimp [W]; ring
        rw [hsl]
        exact sub_le_sub_left (show (u : ℝ) ≤ (W : ℝ) from hu.2) T
      change min (Function.leftLim f s) (pathInfD f s top) ≤ Function.leftLim f v
      rcases eq_or_lt_of_le hsv with hEq | hlt
      · rw [← hEq]
        exact min_le_left _ _
      · have hle : pathInfD f s top ≤ Function.leftLim f v := by
          have hne : Filter.NeBot (𝓝[<] v) :=
            nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) T) ⟨s, hlt⟩
          apply ge_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim v)
          filter_upwards [Ioo_mem_nhdsLT hlt] with w hw
          exact pathInfD_le f ⟨hw.1.le, hw.2.le.trans v.2.2⟩
        exact (min_le_right _ _).trans hle
  · have hsup_bdd := bddAbove_image_IccD (reverseIncrements hT f)
      (⟨0, le_rfl, hT⟩ : Set.Icc (0 : ℝ) T) W
    let S := runSupD hT (reverseIncrements hT f) W
    have hWle : W ∈ Set.Icc (⟨0, le_rfl, hT⟩ : Set.Icc (0 : ℝ) T) W := ⟨le_rfl.trans W.2.1, le_rfl⟩
    have hrevW : reverseIncrements hT f W ≤ S := by
      unfold S runSupD
      exact le_csSup hsup_bdd ⟨W, hWle, rfl⟩
    rw [reverseIncrements_apply] at hrevW
    have hidx : (⟨T - (W : ℝ), by linarith [W.2.2], by linarith [W.2.1]⟩ : Set.Icc (0 : ℝ) T) = s := by
      apply Subtype.ext
      dsimp [W]
      ring
    rw [hidx] at hrevW
    have hleft : f top - S ≤ Function.leftLim f s := by linarith
    have hinf : f top - S ≤ pathInfD f s top := by
      apply le_pathInfD f (show s ≤ top from s.2.2)
      intro v hv
      let u : Set.Icc (0 : ℝ) T :=
        ⟨T - (v : ℝ), by linarith [v.2.2], by linarith [v.2.1]⟩
      have huW : (u : ℝ) ≤ (W : ℝ) := by
        dsimp [u, W]
        have hsv_real : (s : ℝ) ≤ (v : ℝ) := hv.1
        linarith
      have huv : u ∈ Set.Icc (⟨0, le_rfl, hT⟩ : Set.Icc (0 : ℝ) T) W :=
        ⟨le_rfl.trans u.2.1, huW⟩
      have hrev : reverseIncrements hT f u ≤ S := by
        unfold S runSupD
        exact le_csSup hsup_bdd ⟨u, huv, rfl⟩
      rw [reverseIncrements_apply] at hrev
      have hidx' : (⟨T - (u : ℝ), by linarith [u.2.2], by linarith [u.2.1]⟩ :
          Set.Icc (0 : ℝ) T) = v := by
        apply Subtype.ext
        dsimp [u]
        ring
      rw [hidx'] at hrev
      have hle : Function.leftLim f v ≤ f v := hnj v
      linarith
    have hmin : f top - S ≤ min (Function.leftLim f s) (pathInfD f s top) := le_min hleft hinf
    linarith


private lemma volume_image_add_right_eq_zero_iff (c : ℝ) (s : Set ℝ) :
    volume ((fun x : ℝ => x + c) '' s) = 0 ↔ volume s = 0 := by
  have hforward : ∀ d : ℝ, ∀ t : Set ℝ, volume t = 0 →
      volume ((fun x : ℝ => x + d) '' t) = 0 := by
    intro d t ht
    obtain ⟨u, htu, hum, huvol⟩ := exists_measurable_superset_of_null ht
    have hsub : (fun x : ℝ => x + d) '' t ⊆ (fun x : ℝ => x + d) '' u :=
      Set.image_mono htu
    have hmeas : MeasurableSet ((fun x : ℝ => x + d) '' u) := by
      have heq : (fun x : ℝ => x + d) '' u = (fun x : ℝ => x - d) ⁻¹' u := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
        · intro hy
          exact ⟨y - d, by simpa using hy, by ring⟩
      rw [heq]
      exact hum.preimage (measurable_id.sub_const d)
    have hmap : Measure.map (fun x : ℝ => x + d) volume = volume :=
      map_add_right_eq_self volume d
    have hpre : (fun x : ℝ => x + d) ⁻¹' ((fun x : ℝ => x + d) '' u) = u := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨y, hy, hyx⟩
        have : y = x := by linarith [show y + d = x + d from hyx]
        simpa [this] using hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hvol : volume ((fun x : ℝ => x + d) '' u) = 0 := by
      have hEq : (Measure.map (fun x : ℝ => x + d) volume)
          ((fun x : ℝ => x + d) '' u) = volume ((fun x : ℝ => x + d) '' u) := by rw [hmap]
      have hmf : Measurable (fun x : ℝ => x + d) := measurable_id.add_const d
      have hEq2 : (Measure.map (fun x : ℝ => x + d) volume)
          ((fun x : ℝ => x + d) '' u) = volume u := by
        rw [Measure.map_apply hmf hmeas, hpre]
      have hvu : volume ((fun x : ℝ => x + d) '' u) = volume u := hEq.symm.trans hEq2
      rw [hvu]
      exact huvol
    exact measure_mono_null hsub hvol
  constructor
  · intro h
    have h' := hforward (-c) ((fun x : ℝ => x + c) '' s) h
    have himg : (fun x : ℝ => x + (-c)) '' ((fun x : ℝ => x + c) '' s) = s := by
      ext y
      constructor
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨y + c, ⟨y, hy, rfl⟩, by ring⟩
    rwa [himg] at h'
  · exact hforward c s

private lemma volume_image_neg_eq_zero_iff (s : Set ℝ) :
    volume ((fun x : ℝ => -x) '' s) = 0 ↔ volume s = 0 := by
  have hforward : ∀ t : Set ℝ, volume t = 0 →
      volume ((fun x : ℝ => -x) '' t) = 0 := by
    intro t ht
    obtain ⟨u, htu, hum, huvol⟩ := exists_measurable_superset_of_null ht
    have hsub : (fun x : ℝ => -x) '' t ⊆ (fun x : ℝ => -x) '' u :=
      Set.image_mono htu
    have hmeas : MeasurableSet ((fun x : ℝ => -x) '' u) := by
      have heq : (fun x : ℝ => -x) '' u = (fun x : ℝ => -x) ⁻¹' u := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
        · intro hy
          exact ⟨-y, by simpa using hy, by ring⟩
      rw [heq]
      exact hum.preimage measurable_neg
    have hmap : Measure.map (fun x : ℝ => -x) volume = volume :=
      Measure.map_neg_eq_self volume
    have hpre : (fun x : ℝ => -x) ⁻¹' ((fun x : ℝ => -x) '' u) = u := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨y, hy, hyx⟩
        have : y = x := by linarith [show -y = -x from hyx]
        simpa [this] using hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    have hvol : volume ((fun x : ℝ => -x) '' u) = 0 := by
      have hEq : (Measure.map (fun x : ℝ => -x) volume)
          ((fun x : ℝ => -x) '' u) = volume ((fun x : ℝ => -x) '' u) := by rw [hmap]
      have hmf : Measurable (fun x : ℝ => -x) := measurable_neg
      have hEq2 : (Measure.map (fun x : ℝ => -x) volume)
          ((fun x : ℝ => -x) '' u) = volume u := by
        rw [Measure.map_apply hmf hmeas, hpre]
      have hvu : volume ((fun x : ℝ => -x) '' u) = volume u := hEq.symm.trans hEq2
      rw [hvu]
      exact huvol
    exact measure_mono_null hsub hvol
  constructor
  · intro h
    have h' := hforward ((fun x : ℝ => -x) '' s) h
    have himg : (fun x : ℝ => -x) '' ((fun x : ℝ => -x) '' s) = s := by
      ext y
      constructor
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        simpa using hx
      · intro hy
        exact ⟨-y, ⟨y, hy, rfl⟩, by ring⟩
    rwa [himg] at h'
  · exact hforward s

private lemma volume_image_const_sub_eq_zero_iff (c : ℝ) (s : Set ℝ) :
    volume ((fun x : ℝ => c - x) '' s) = 0 ↔ volume s = 0 := by
  have heq : (fun x : ℝ => c - x) '' s = (fun x : ℝ => x + c) '' ((fun x : ℝ => -x) '' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨-x, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by ring⟩
  rw [heq, volume_image_add_right_eq_zero_iff, volume_image_neg_eq_zero_iff]

private lemma volume_image_add_right_eq_zero {c : ℝ} {s : Set ℝ} (h : volume s = 0) :
    volume ((fun x : ℝ => x + c) '' s) = 0 :=
  (volume_image_add_right_eq_zero_iff c s).2 h

private noncomputable def runSupRangeD {T : ℝ} (hT : 0 ≤ T) (f : D T ℝ) : Set ℝ :=
  (fun u : Set.Icc (0 : ℝ) T => runSupD hT f u) '' Set.univ

private noncomputable def suffixRangeD {T : ℝ} (hT : 0 ≤ T) (f : D T ℝ) : Set ℝ :=
  (fun s : Set.Icc (0 : ℝ) T => pathInfD f s ⟨T, hT, le_rfl⟩) '' Set.univ

private lemma volume_runSupRangeD_reverseIncrements_eq_zero_iff {T : ℝ} (hT : 0 ≤ T)
    {f : D T ℝ} (hnj : NoNegJumpD f) :
    volume (runSupRangeD hT (reverseIncrements hT f)) = 0 ↔
      volume (suffixRangeD hT f) = 0 := by
  let top : Set.Icc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
  let phi : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T := fun s =>
    ⟨T - (s : ℝ), by linarith [s.2.2], by linarith [s.2.1]⟩
  have hphi : Function.Involutive phi := by
    intro s
    apply Subtype.ext
    dsimp [phi]
    ring
  let Dset : Set ℝ := (fun s : Set.Icc (0 : ℝ) T => f top - pathInfD f s top) '' Set.univ
  have hDC : volume Dset = 0 ↔ volume (suffixRangeD hT f) = 0 := by
    have heq : Dset = (fun x : ℝ => f top - x) '' suffixRangeD hT f := by
      ext y
      constructor
      · rintro ⟨s, _, rfl⟩
        exact ⟨pathInfD f s top, ⟨s, Set.mem_univ _, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨s, _, rfl⟩, rfl⟩
        exact ⟨s, Set.mem_univ _, rfl⟩
    rw [heq, volume_image_const_sub_eq_zero_iff]
  let J : Set (Set.Icc (0 : ℝ) T) := {s | Function.leftLim f s ≠ f s}
  have hJ : J.Countable := countable_setOf_jump_ne f
  let UJ : Set (Set.Icc (0 : ℝ) T) := phi '' J
  have hUJ : UJ.Countable := hJ.image phi
  let BadA : Set ℝ := (fun u : Set.Icc (0 : ℝ) T =>
    runSupD hT (reverseIncrements hT f) u) '' UJ
  let BadD : Set ℝ := (fun s : Set.Icc (0 : ℝ) T =>
    f top - pathInfD f s top) '' J
  have hBadA : volume BadA = 0 :=
    (hUJ.image (fun u => runSupD hT (reverseIncrements hT f) u)).measure_zero volume
  have hBadD : volume BadD = 0 :=
    (hJ.image (fun s => f top - pathInfD f s top)).measure_zero volume
  have hA_D : volume (runSupRangeD hT (reverseIncrements hT f)) = 0 ↔ volume Dset = 0 := by
    constructor
    · intro hA
      have hsub : Dset ⊆ runSupRangeD hT (reverseIncrements hT f) ∪ BadD := by
        rintro y ⟨s, _, rfl⟩
        by_cases hs : s ∈ J
        · exact Or.inr ⟨s, hs, rfl⟩
        · have hs_eq : Function.leftLim f s = f s := not_not.mp hs
          left
          refine ⟨phi s, Set.mem_univ _, ?_⟩
          change runSupD hT (reverseIncrements hT f) (phi s) = f top - pathInfD f s top
          have hform := runSupD_reverseIncrements_eq hT f hnj s
          have hmin : min (Function.leftLim f s) (pathInfD f s top) = pathInfD f s top := by
            rw [hs_eq]
            exact min_eq_right (pathInfD_le f ⟨le_rfl, by exact s.2.2⟩)
          have hidx : phi s =
              (⟨T - (s : ℝ), by linarith [s.2.2], by linarith [s.2.1]⟩ :
                Set.Icc (0 : ℝ) T) := rfl
          rw [hidx, hform, hmin]
      exact measure_mono_null hsub (measure_union_null hA hBadD)
    · intro hD
      have hsub : runSupRangeD hT (reverseIncrements hT f) ⊆ Dset ∪ BadA := by
        rintro y ⟨u, _, rfl⟩
        by_cases hu : u ∈ UJ
        · exact Or.inr ⟨u, hu, rfl⟩
        · left
          have hs_not : phi u ∉ J := by
            intro hmem
            exact hu ⟨phi u, hmem, by simp [hphi u]⟩
          have hs_eq : Function.leftLim f (phi u) = f (phi u) := not_not.mp hs_not
          have hform := runSupD_reverseIncrements_eq hT f hnj (phi u)
          have hidx : (⟨T - ((phi u : Set.Icc (0 : ℝ) T) : ℝ),
              by linarith [(phi u).2.2], by linarith [(phi u).2.1]⟩ :
                Set.Icc (0 : ℝ) T) = u := by
            simp [phi]
          have hmin : min (Function.leftLim f (phi u)) (pathInfD f (phi u) top) =
              pathInfD f (phi u) top := by
            rw [hs_eq]
            exact min_eq_right (pathInfD_le f ⟨le_rfl, by exact (phi u).2.2⟩)
          refine ⟨phi u, Set.mem_univ _, ?_⟩
          have hform' := hform
          rw [hidx] at hform'
          have hval : runSupD hT (reverseIncrements hT f) u =
              f top - pathInfD f (phi u) top := by
            rw [hform', hmin]
          exact hval.symm
      exact measure_mono_null hsub (measure_union_null hD hBadA)
  exact hA_D.trans hDC

private lemma reverseIncrements_reverseIncrements_apply_lt {T : ℝ} (hT : 0 ≤ T) (f : D T ℝ)
    {u : Set.Icc (0 : ℝ) T} (hu : (u : ℝ) < T) :
    reverseIncrements hT (reverseIncrements hT f) u = f u - f ⟨0, le_rfl, hT⟩ := by
  let zero : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  let top : Set.Icc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
  have hzero_left : Function.leftLim f zero = f zero := by
    apply leftLim_eq_of_isBot
    intro v
    change (0 : ℝ) ≤ (v : ℝ)
    exact v.2.1
  have htop_rev : reverseIncrements hT f top = f top - f zero := by
    rw [reverseIncrements_apply]
    have hidx : (⟨T - (top : ℝ), by linarith [top.2.2], by linarith [top.2.1]⟩ :
        Set.Icc (0 : ℝ) T) = zero := by
      apply Subtype.ext
      dsimp [zero, top]
      ring
    rw [hidx, hzero_left]
  have hpos : 0 < (T - (u : ℝ)) := sub_pos.mpr hu
  let v : Set.Icc (0 : ℝ) T := ⟨T - (u : ℝ), by linarith [u.2.2], by linarith [u.2.1]⟩
  have hleft : Function.leftLim (reverseIncrements hT f) v = f top - f u := by
    rw [BridgeLocal.leftLim_reverseIncrements hT f (u := v) hpos]
    congr 2
    apply Subtype.ext
    dsimp [v, top]
    ring
  rw [reverseIncrements_apply]
  change reverseIncrements hT f top - Function.leftLim (reverseIncrements hT f) v = _
  rw [htop_rev, hleft]
  ring

private lemma runSupD_reverseIncrements_reverseIncrements_of_lt {T : ℝ} (hT : 0 ≤ T)
    (f : D T ℝ) {u : Set.Icc (0 : ℝ) T} (hu : (u : ℝ) < T) :
    runSupD hT (reverseIncrements hT (reverseIncrements hT f)) u =
      runSupD hT f u - f ⟨0, le_rfl, hT⟩ := by
  let zero : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  have hu0 : zero ≤ u := u.2.1
  have hne : (f '' Set.Icc zero u).Nonempty := image_Icc_nonemptyD f hu0
  have hbdd : BddAbove (f '' Set.Icc zero u) := bddAbove_image_IccD f zero u
  have himg : (reverseIncrements hT (reverseIncrements hT f)) '' Set.Icc zero u =
      (fun x : ℝ => x - f zero) '' (f '' Set.Icc zero u) := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvu : (v : ℝ) ≤ (u : ℝ) := hv.2
      have hvlt : (v : ℝ) < T := lt_of_le_of_lt hvu hu
      refine ⟨f v, ⟨v, hv, rfl⟩, ?_⟩
      rw [reverseIncrements_reverseIncrements_apply_lt hT f hvlt]
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      have hvu : (v : ℝ) ≤ (u : ℝ) := hv.2
      have hvlt : (v : ℝ) < T := lt_of_le_of_lt hvu hu
      exact ⟨v, hv, reverseIncrements_reverseIncrements_apply_lt hT f hvlt⟩
  unfold runSupD
  change sSup ((reverseIncrements hT (reverseIncrements hT f)) '' Set.Icc zero u) = _
  rw [himg]
  exact runSupD_sub_const hne hbdd (f zero)

private lemma volume_runSupRangeD_double_reverse_eq_zero_iff {T : ℝ} (hT : 0 ≤ T)
    (f : D T ℝ) :
    volume (runSupRangeD hT (reverseIncrements hT (reverseIncrements hT f))) = 0 ↔
      volume (runSupRangeD hT f) = 0 := by
  let top : Set.Icc (0 : ℝ) T := ⟨T, hT, le_rfl⟩
  let c0 : ℝ := f ⟨0, le_rfl, hT⟩
  let A := runSupRangeD hT (reverseIncrements hT (reverseIncrements hT f))
  let B := runSupRangeD hT f
  have hA_sub : A ⊆ ((fun x : ℝ => x - c0) '' B) ∪
      Set.singleton (runSupD hT (reverseIncrements hT (reverseIncrements hT f)) top) := by
    rintro y ⟨u, _, rfl⟩
    by_cases h : (u : ℝ) = T
    · right
      have hutop : u = top := Subtype.ext h
      rw [hutop]
      exact Set.mem_singleton _
    · left
      have hu_lt : (u : ℝ) < T := lt_of_le_of_ne u.2.2 h
      refine ⟨runSupD hT f u, ⟨u, Set.mem_univ _, rfl⟩, ?_⟩
      dsimp only
      rw [← runSupD_reverseIncrements_reverseIncrements_of_lt hT f hu_lt]
  have hB_sub : B ⊆ ((fun x : ℝ => x + c0) '' A) ∪ Set.singleton (runSupD hT f top) := by
    rintro y ⟨u, _, rfl⟩
    by_cases h : (u : ℝ) = T
    · right
      have hutop : u = top := Subtype.ext h
      rw [hutop]
      exact Set.mem_singleton _
    · left
      have hu_lt : (u : ℝ) < T := lt_of_le_of_ne u.2.2 h
      refine ⟨runSupD hT (reverseIncrements hT (reverseIncrements hT f)) u,
        ⟨u, Set.mem_univ _, rfl⟩, ?_⟩
      dsimp only
      rw [runSupD_reverseIncrements_reverseIncrements_of_lt hT f hu_lt]
      ring
  constructor
  · intro hA
    have hAsub : A ⊆ ((fun x : ℝ => x - c0) '' B) ∪
        Set.singleton (runSupD hT (reverseIncrements hT (reverseIncrements hT f)) top) := hA_sub
    have htrans : volume ((fun x : ℝ => x - c0) '' B) = 0 := by
      by_contra hne
      have hA' : volume A ≠ 0 := by
        intro hzero
        have htrans0 : volume ((fun x : ℝ => x - c0) '' B) = 0 := by
          have hsub : (fun x : ℝ => x - c0) '' B ⊆
              (fun x : ℝ => x - c0) '' (((fun x : ℝ => x + c0) '' A) ∪
                Set.singleton (runSupD hT f top)) :=
            Set.image_mono hB_sub
          have h0 : volume ((fun x : ℝ => x - c0) '' A) = 0 := by
            have := volume_image_add_right_eq_zero (c := -c0) hzero
            convert this using 1
          have hsingle : volume ((fun x : ℝ => x - c0) '' Set.singleton (runSupD hT f top)) = 0 := by
            have hset : (fun x : ℝ => x - c0) '' Set.singleton (runSupD hT f top) =
                {runSupD hT f top - c0} := by
              ext z
              constructor
              · rintro ⟨x, hx, rfl⟩
                change x ∈ ({runSupD hT f top} : Set ℝ) at hx
                obtain rfl : x = runSupD hT f top := Set.mem_singleton_iff.mp hx
                exact Set.mem_singleton _
              · intro hz
                change z ∈ ({runSupD hT f top - c0} : Set ℝ) at hz
                have hza : z = runSupD hT f top - c0 := Set.mem_singleton_iff.mp hz
                exact ⟨runSupD hT f top, Set.mem_singleton _, hza.symm⟩
            rw [hset]
            exact measure_singleton _
          have hnull : volume ((fun x : ℝ => x - c0) ''
              (((fun x : ℝ => x + c0) '' A) ∪ Set.singleton (runSupD hT f top))) = 0 := by
            rw [Set.image_union]
            have hcomp : (fun x : ℝ => x - c0) '' ((fun x : ℝ => x + c0) '' A) =
                (fun x : ℝ => x - c0) '' ((fun x : ℝ => x + c0) '' A) := rfl
            refine measure_union_null ?_ ?_
            · have heq : (fun x : ℝ => x - c0) '' ((fun x : ℝ => x + c0) '' A) =
                  (fun x : ℝ => x) '' A := by
                ext z
                constructor
                · rintro ⟨z', ⟨a, ha, rfl⟩, rfl⟩
                  simpa using ha
                · intro hz
                  rcases hz with ⟨a, ha, rfl⟩
                  exact ⟨a + c0, ⟨a, ha, rfl⟩, by ring⟩
              rw [heq]; simpa using hzero
            · have hset : (fun x : ℝ => x - c0) '' Set.singleton (runSupD hT f top) =
                  {runSupD hT f top - c0} := by
                ext z
                constructor
                · rintro ⟨x, hx, rfl⟩
                  change x ∈ ({runSupD hT f top} : Set ℝ) at hx
                  obtain rfl : x = runSupD hT f top := Set.mem_singleton_iff.mp hx
                  exact Set.mem_singleton _
                · intro hz
                  change z ∈ ({runSupD hT f top - c0} : Set ℝ) at hz
                  have hza : z = runSupD hT f top - c0 := Set.mem_singleton_iff.mp hz
                  exact ⟨runSupD hT f top, Set.mem_singleton _, hza.symm⟩
              rw [hset]
              exact measure_singleton _
          exact measure_mono_null hsub hnull
        exact hne htrans0
      exact hA' hA
    have hsingle : volume (Set.singleton
        (runSupD hT (reverseIncrements hT (reverseIncrements hT f)) top)) = 0 :=
      measure_singleton _
    have hB0 : volume B = 0 := by
      have hsub : B ⊆ ((fun x : ℝ => x + c0) '' A) ∪ Set.singleton (runSupD hT f top) := hB_sub
      have hAtrans0 : volume ((fun x : ℝ => x + c0) '' A) = 0 :=
        volume_image_add_right_eq_zero hA
      have hsingleB : volume (Set.singleton (runSupD hT f top)) = 0 := measure_singleton _
      exact measure_mono_null hsub (measure_union_null hAtrans0 hsingleB)
    exact hB0
  · intro hB
    have hsub : A ⊆ ((fun x : ℝ => x - c0) '' B) ∪
        Set.singleton (runSupD hT (reverseIncrements hT (reverseIncrements hT f)) top) := hA_sub
    have hBtrans0 : volume ((fun x : ℝ => x - c0) '' B) = 0 := by
      have := volume_image_add_right_eq_zero (c := -c0) hB
      convert this using 1
    have hsingle : volume (Set.singleton
        (runSupD hT (reverseIncrements hT (reverseIncrements hT f)) top)) = 0 := measure_singleton _
    exact measure_mono_null hsub (measure_union_null hBtrans0 hsingle)





private noncomputable def continuousPartTop {T : ℝ} (hT : 0 ≤ T) (f : D T ℝ) : ℝ :=
  volume.real (suffixRangeD hT f)

private lemma pathInf_eq_pathInfD_restrict {f : D 1 ℝ} (a : I) {s : I} (hsa : s ≤ a) :
    pathInf f s a =
      pathInfD (BGW.Skorokhod.restrict a.2.2 f)
        ⟨(s : ℝ), s.2.1, by exact_mod_cast hsa⟩
        ⟨(a : ℝ), a.2.1, le_rfl⟩ := by
  unfold pathInf pathInfD
  congr 1
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hua : (u : ℝ) ≤ (a : ℝ) := hu.2
    refine ⟨⟨(u : ℝ), u.2.1, hua⟩, ⟨?_, ?_⟩, ?_⟩
    · exact hu.1
    · exact hua
    · rfl
  · rintro ⟨v, hv, rfl⟩
    have hsv : (s : ℝ) ≤ (v : ℝ) := hv.1
    have hva : (v : ℝ) ≤ (a : ℝ) := v.2.2
    refine ⟨⟨(v : ℝ), v.2.1, le_trans hva a.2.2⟩, ⟨hsv, hva⟩, rfl⟩

private lemma continuousPart_eq_continuousPartTop_restrict (f : D 1 ℝ) (a : I) :
    continuousPart f a = continuousPartTop a.2.1 (BGW.Skorokhod.restrict a.2.2 f) := by
  unfold continuousPart continuousPartTop suffixRangeD
  congr 1
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hsa : s ≤ a := hs
    refine ⟨⟨(s : ℝ), s.2.1, by exact_mod_cast hsa⟩, Set.mem_univ _, ?_⟩
    exact (pathInf_eq_pathInfD_restrict a hsa).symm
  · rintro ⟨s, _, rfl⟩
    let sI : I := ⟨(s : ℝ), s.2.1, le_trans s.2.2 a.2.2⟩
    have hsI : sI ≤ a := s.2.2
    refine ⟨sI, hsI, ?_⟩
    exact pathInf_eq_pathInfD_restrict (f := f) a hsI

private noncomputable def extendUnitD (a : ℝ≥0) (f : D (a : ℝ) ℝ) : D 1 ℝ :=
  DLoc.restrict 1 (BGW.Skorokhod.extendToDLoc a f)

private lemma measurable_extendUnitD (a : ℝ≥0) : Measurable (extendUnitD a) :=
  (DLoc.measurable_restrict 1).comp (BGW.Skorokhod.measurable_extendToDLoc a)

private lemma extendUnitD_eq_eval {a : ℝ≥0} (_ha1 : (a : ℝ) < 1) (f : D (a : ℝ) ℝ)
    {t : I} (ht : (t : ℝ) ≤ (a : ℝ)) :
    extendUnitD a f t = f ⟨(t : ℝ), t.2.1, ht⟩ := by
  change (BGW.Skorokhod.extendToDLoc a f).1 ⟨(t : ℝ), t.2.1⟩ = _
  dsimp [BGW.Skorokhod.extendToDLoc]
  congr 1
  apply Subtype.ext
  exact min_eq_left ht

private lemma restrict_extendUnitD_eq (a : ℝ≥0) (ha1 : (a : ℝ) < 1) (f : D (a : ℝ) ℝ) :
    BGW.Skorokhod.restrict ha1.le (extendUnitD a f) = f := by
  ext t
  exact extendUnitD_eq_eval ha1 f (by exact t.2.2)

private lemma continuousPart_extendUnitD (a : ℝ≥0) (ha1 : (a : ℝ) < 1)
    (f : D (a : ℝ) ℝ) :
    continuousPart (extendUnitD a f) ⟨(a : ℝ), a.2, ha1.le⟩ =
      continuousPartTop a.2 f := by
  rw [continuousPart_eq_continuousPartTop_restrict]
  congr 1
  exact restrict_extendUnitD_eq a ha1 f

private lemma leftLim_extendUnitD_le {a : ℝ≥0} (ha1 : (a : ℝ) < 1) (f : D (a : ℝ) ℝ)
    {t : I} (ht0 : 0 < (t : ℝ)) (ht : (t : ℝ) ≤ (a : ℝ)) :
    Function.leftLim (extendUnitD a f) t =
      Function.leftLim f ⟨(t : ℝ), t.2.1, ht⟩ := by
  -- ExtendUnitD agrees with f on [0,a], and its left limit at t≤a comes from that interval.
  let tA : Set.Icc (0 : ℝ) (a : ℝ) := ⟨(t : ℝ), t.2.1, ht⟩
  have hne : Filter.NeBot (𝓝[<] tA) :=
    nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) (a : ℝ)) ⟨⟨0, le_rfl, a.2⟩, ht0⟩
  let inc : Set.Icc (0 : ℝ) (a : ℝ) → I :=
    fun u => ⟨u.1, u.2.1, le_trans u.2.2 ha1.le⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hmap : Tendsto inc (𝓝[<] tA) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (hinc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact hu
  have h1 : Tendsto (fun u : Set.Icc (0 : ℝ) (a : ℝ) => extendUnitD a f (inc u))
      (𝓝[<] tA) (𝓝 (Function.leftLim (extendUnitD a f) t)) :=
    ((isCadlag (extendUnitD a f)).tendsto_nhdsLT_leftLim t).comp hmap
  have h2 : Tendsto (fun u : Set.Icc (0 : ℝ) (a : ℝ) => f u)
      (𝓝[<] tA) (𝓝 (Function.leftLim f tA)) :=
    (isCadlag f).tendsto_nhdsLT_leftLim tA
  have heq : (fun u : Set.Icc (0 : ℝ) (a : ℝ) => extendUnitD a f (inc u)) =
      fun u => f u := by
    funext u
    exact extendUnitD_eq_eval ha1 f u.2.2
  have h1' : Tendsto (fun u : Set.Icc (0 : ℝ) (a : ℝ) => f u) (𝓝[<] tA)
      (𝓝 (Function.leftLim (extendUnitD a f) t)) :=
    h1.congr' (Filter.Eventually.of_forall (fun u => congrFun heq u))
  have hres := tendsto_nhds_unique' hne h1' h2
  simpa [tA] using hres




private lemma extendUnitD_eq_top_of_gt {a : ℝ≥0} (f : D (a : ℝ) ℝ) {t : I}
    (ht : (a : ℝ) < (t : ℝ)) :
    extendUnitD a f t = f ⟨(a : ℝ), a.2, le_rfl⟩ := by
  change (BGW.Skorokhod.extendToDLoc a f).1 ⟨(t : ℝ), t.2.1⟩ = _
  dsimp [BGW.Skorokhod.extendToDLoc]
  congr 1
  apply Subtype.ext
  exact min_eq_right ht.le

private lemma leftLim_extendUnitD_gt {a : ℝ≥0} (f : D (a : ℝ) ℝ) {t : I}
    (ht : (a : ℝ) < (t : ℝ)) :
    Function.leftLim (extendUnitD a f) t = f ⟨(a : ℝ), a.2, le_rfl⟩ := by
  have htpos : 0 < (t : ℝ) := lt_of_le_of_lt a.2 ht
  have hne : Filter.NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := I) ⟨⟨0, le_rfl, zero_le_one⟩, htpos⟩
  apply leftLim_eq_of_tendsto (h := hne)
  have hcont : Tendsto (fun s : I => (s : ℝ)) (𝓝[<] t) (𝓝 (t : ℝ)) :=
    (continuous_subtype_val.tendsto t).mono_left nhdsWithin_le_nhds
  have hev_gt : ∀ᶠ s : I in 𝓝[<] t, (a : ℝ) < (s : ℝ) :=
    hcont.eventually (eventually_gt_nhds ht)
  have hev : (fun s : I => extendUnitD a f s) =ᶠ[𝓝[<] t]
      fun _ => f ⟨(a : ℝ), a.2, le_rfl⟩ := by
    filter_upwards [hev_gt] with s hs
    exact extendUnitD_eq_top_of_gt f hs
  exact (tendsto_congr' hev).2 tendsto_const_nhds

private lemma noNegJump_extendUnitD {a : ℝ≥0} (ha1 : (a : ℝ) < 1) {f : D (a : ℝ) ℝ}
    (hnj : NoNegJumpD f) : NoNegJump (extendUnitD a f) := by
  intro t
  by_cases ht0 : (t : ℝ) = 0
  · have hbot : IsBot t := by
      intro s
      change (t : ℝ) ≤ (s : ℝ)
      rw [ht0]
      exact s.2.1
    rw [leftLim_eq_of_isBot hbot]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    by_cases hta : (t : ℝ) ≤ (a : ℝ)
    · rw [leftLim_extendUnitD_le ha1 f htpos hta, extendUnitD_eq_eval ha1 f hta]
      exact hnj ⟨(t : ℝ), t.2.1, hta⟩
    · have hlt : (a : ℝ) < (t : ℝ) := lt_of_not_ge hta
      rw [leftLim_extendUnitD_gt f hlt, extendUnitD_eq_top_of_gt f hlt]

private lemma exists_measurable_continuousPartTop {a : ℝ≥0} (ha1 : (a : ℝ) < 1) :
    ∃ M : D (a : ℝ) ℝ → ℝ, Measurable M ∧
      ∀ f : D (a : ℝ) ℝ, NoNegJumpD f → M f = continuousPartTop a.2 f := by
  let aI : I := ⟨(a : ℝ), a.2, ha1.le⟩
  obtain ⟨G, hGm, hG⟩ := exists_measurable_continuousPart aI
  refine ⟨fun f => G (extendUnitD a f), hGm.comp (measurable_extendUnitD a), ?_⟩
  intro f hf
  change G (extendUnitD a f) = continuousPartTop a.2 f
  have hnj : NoNegJump (extendUnitD a f) := noNegJump_extendUnitD ha1 hf
  rw [← hG (extendUnitD a f) hnj, continuousPart_extendUnitD a ha1 f]



private lemma runSup_eq_runSupD_restrict (a : ℝ≥0) (f : DLoc) (u : ℝ≥0) (hu : u ≤ a) :
    runSup f u = runSupD a.2 (DLoc.restrict a f) ⟨(u : ℝ), u.2, by exact hu⟩ := by
  unfold runSup runSupD
  congr 1
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hsu : (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hs.2
    refine ⟨⟨(s : ℝ), s.2, le_trans hsu (by exact hu)⟩, ⟨?_, ?_⟩, ?_⟩
    · exact s.2
    · exact Subtype.coe_le_coe.mpr hsu
    · congr 1
  · rintro ⟨v, hv, rfl⟩
    have hvu : (v : ℝ) ≤ (u : ℝ) := hv.2
    refine ⟨⟨(v : ℝ), v.2.1⟩, ⟨zero_le, by exact_mod_cast hvu⟩, ?_⟩
    congr 1

private lemma runSup_image_Icc_eq_runSupRangeD (a : ℝ≥0) (f : DLoc) :
    runSup f '' Set.Icc (0 : ℝ≥0) a = runSupRangeD a.2 (DLoc.restrict a f) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hua : u ≤ a := hu.2
    refine ⟨⟨(u : ℝ), u.2, by exact hua⟩, Set.mem_univ _, ?_⟩
    exact (runSup_eq_runSupD_restrict a f u hua).symm
  · rintro ⟨uI, _, rfl⟩
    let u : ℝ≥0 := ⟨(uI : ℝ), uI.2.1⟩
    have hua : u ≤ a := uI.2.2
    refine ⟨u, ⟨zero_le, hua⟩, ?_⟩
    exact runSup_eq_runSupD_restrict a f u hua

private lemma noNegJumpD_restrict_of_noNegJump {f : D 1 ℝ} (hf : NoNegJump f)
    {a : ℝ≥0} (ha1 : (a : ℝ) < 1) :
    NoNegJumpD (BGW.Skorokhod.restrict ha1.le f) := by
  intro t
  by_cases ht0 : (t : ℝ) = 0
  · have hbot : IsBot t := by
      intro s
      change (t : ℝ) ≤ (s : ℝ)
      rw [ht0]
      exact s.2.1
    rw [leftLim_eq_of_isBot hbot]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    rw [BridgeLocal.leftLim_restrict_compact (T := (1 : ℝ)) (a := (a : ℝ)) ha1.le f htpos]
    exact hf ⟨(t : ℝ), t.2.1, by linarith [t.2.2]⟩

private lemma free_continuousPartTop_restrict_eq_zero (hT : T.Admissible)
    (hX : IsLevyProcess T X P)
    (hrange : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, volume (runSup (X ω) '' Icc 0 t) = 0)
    {a : ℝ≥0} (ha0 : 0 < a) (ha1 : (a : ℝ) < 1) :
    ∀ᵐ ω ∂P, continuousPartTop a.2 (DLoc.restrict a (X ω)) = 0 := by
  let res : Ω → D (a : ℝ) ℝ := fun ω => DLoc.restrict a (X ω)
  let rev : Ω → D (a : ℝ) ℝ := fun ω => reverseIncrements a.2 (res ω)
  have hres : Measurable res := (DLoc.measurable_restrict a).comp hX.measurable
  have hrev : Measurable rev := (measurable_reverseIncrements a.2).comp hres
  have hrevlaw : P.map rev = P.map res := hX.map_reverseIncrements hT ha0
  obtain ⟨M, hM, hMval⟩ := exists_measurable_continuousPartTop ha1
  have hleft := ae_leftLim_le hT hX
  have hnjRes : ∀ᵐ ω ∂P, NoNegJumpD (res ω) := by
    filter_upwards [hleft] with ω hω
    intro t
    rw [BridgeLocal.leftLim_DLoc_restrict]
    exact hω ⟨(t : ℝ), t.2.1⟩
  have hrangeD : ∀ᵐ ω ∂P, volume (runSupRangeD a.2 (res ω)) = 0 := by
    filter_upwards [hrange a] with ω hω
    exact (runSup_image_Icc_eq_runSupRangeD a (X ω)) ▸ hω
  have hMrev : ∀ᵐ ω ∂P, M (rev ω) = 0 := by
    filter_upwards [hnjRes, hrangeD] with ω hnj hR
    have hR2 : volume (runSupRangeD a.2
        (reverseIncrements a.2 (reverseIncrements a.2 (res ω)))) = 0 :=
      (volume_runSupRangeD_double_reverse_eq_zero_iff a.2 (res ω)).mpr hR
    have hnjRev : NoNegJumpD (rev ω) := noNegJumpD_reverseIncrements a.2 hnj
    have hsuffix : volume (suffixRangeD a.2 (rev ω)) = 0 :=
      (volume_runSupRangeD_reverseIncrements_eq_zero_iff a.2 hnjRev).mp hR2
    have hcp : continuousPartTop a.2 (rev ω) = 0 := by
      simp only [continuousPartTop, Measure.real, hsuffix, ENNReal.toReal_zero]
    rw [hMval (rev ω) hnjRev, hcp]
  have hMset : MeasurableSet {g : D (a : ℝ) ℝ | M g = 0} :=
    measurableSet_eq_fun hM measurable_const
  have hMmapRev : ∀ᵐ g ∂(P.map rev), M g = 0 :=
    (ae_map_iff hrev.aemeasurable hMset).2 hMrev
  have hMmapRes : ∀ᵐ g ∂(P.map res), M g = 0 := by
    rwa [hrevlaw] at hMmapRev
  have hMres : ∀ᵐ ω ∂P, M (res ω) = 0 :=
    (ae_map_iff hres.aemeasurable hMset).1 hMmapRes
  filter_upwards [hMres, hnjRes] with ω h0 hnj
  rw [← hMval (res ω) hnj]
  exact h0

private lemma IsBridgeLaw.ae_continuousPart_eq_zero_at (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q)
    (hrange : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, volume (runSup (X ω) '' Icc 0 t) = 0)
    {a : ℝ≥0} (ha0 : 0 < a) (ha1 : (a : ℝ) < 1) :
    ∀ᵐ f ∂Q, continuousPart f ⟨(a : ℝ), a.2, ha1.le⟩ = 0 := by
  have hfree := free_continuousPartTop_restrict_eq_zero (P := P) (X := X) hT hX hrange ha0 ha1
  obtain ⟨M, hM, hMval⟩ := exists_measurable_continuousPartTop ha1
  let res : Ω → D (a : ℝ) ℝ := fun ω => DLoc.restrict a (X ω)
  have hres : Measurable res := (DLoc.measurable_restrict a).comp hX.measurable
  have hleft := ae_leftLim_le hT hX
  have hnjRes : ∀ᵐ ω ∂P, NoNegJumpD (res ω) := by
    filter_upwards [hleft] with ω hω
    intro t
    rw [BridgeLocal.leftLim_DLoc_restrict]
    exact hω ⟨(t : ℝ), t.2.1⟩
  have hMres : ∀ᵐ ω ∂P, M (res ω) = 0 := by
    filter_upwards [hfree, hnjRes] with ω h0 hnj
    rw [hMval (res ω) hnj]
    exact h0
  let Bad : Set (D (a : ℝ) ℝ) := {g | ¬ M g = 0}
  have hBad : MeasurableSet Bad :=
    (measurableSet_eq_fun hM measurable_const).compl
  have hPBad : P (res ⁻¹' Bad) = 0 := by
    have hset : res ⁻¹' Bad = {ω : Ω | ¬ M (res ω) = 0} := by
      ext ω
      simp [Bad]
    rw [hset]
    exact ae_iff.mp hMres
  have hDens : (P.withDensity (fun ω => ENNReal.ofReal
      (transitionDensity X P (1 - a) (-DLoc.eval a (X ω)) / transitionDensity X P 1 0)))
      (res ⁻¹' Bad) = 0 :=
    withDensity_absolutelyContinuous P _ hPBad
  have hQmap := hQ.prefix_law a ha1 ha0
  have hmapBad : (Q.map (BGW.Skorokhod.restrict ha1.le)) Bad = 0 := by
    rw [hQmap, Measure.map_apply hres hBad]
    exact hDens
  have hmeasR : Measurable (BGW.Skorokhod.restrict ha1.le) :=
    BGW.Skorokhod.measurable_restrict ha1.le
  have hmapGood : ∀ᵐ g ∂(Q.map (BGW.Skorokhod.restrict ha1.le)), g ∉ Bad := by
    rw [ae_iff]
    simpa [Bad] using hmapBad
  have hQgood : ∀ᵐ f ∂Q, BGW.Skorokhod.restrict ha1.le f ∉ Bad :=
    (ae_map_iff hmeasR.aemeasurable hBad.compl).1 hmapGood
  have hnoNegQ : ∀ᵐ f ∂Q, NoNegJump f :=
    IsBridgeLawTo.ae_noNegJump hT hX hint hQ.isBridgeLawTo
  filter_upwards [hQgood, hnoNegQ] with f hM0 hnj
  have hMf : M (BGW.Skorokhod.restrict ha1.le f) = 0 := by
    exact not_not.mp (by simpa [Bad] using hM0)
  have hnjD : NoNegJumpD (BGW.Skorokhod.restrict ha1.le f) :=
    noNegJumpD_restrict_of_noNegJump hnj ha1
  have hcpTop : continuousPartTop a.2 (BGW.Skorokhod.restrict ha1.le f) = 0 :=
    (hMval (BGW.Skorokhod.restrict ha1.le f) hnjD).symm.trans hMf
  rw [continuousPart_eq_continuousPartTop_restrict f ⟨(a : ℝ), a.2, ha1.le⟩]
  exact hcpTop



private noncomputable def ratI (q : ℚ) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ)

private lemma ratI_val {q : ℚ} (h0 : 0 < (q : ℝ)) (h1 : (q : ℝ) < 1) :
    (ratI q : ℝ) = (q : ℝ) := by
  change (Set.projIcc (0 : ℝ) 1 zero_le_one (q : ℝ) : ℝ) = (q : ℝ)
  rw [Set.projIcc_of_mem zero_le_one ⟨h0.le, h1.le⟩]

private lemma dense_ratI_image :
    Dense (ratI '' {q : ℚ | 0 < (q : ℝ) ∧ (q : ℝ) < 1}) := by
  rw [dense_iff_closure_eq]
  ext t
  simp only [Set.mem_univ, iff_true]
  have hchoice : ∀ n : ℕ, ∃ q : ℚ,
      0 < (q : ℝ) ∧ (q : ℝ) < 1 ∧ |(q : ℝ) - (t : ℝ)| ≤ 1 / ((n : ℝ) + 2) := by
    intro n
    let δ : ℝ := 1 / ((n : ℝ) + 2)
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    have hδlt : δ < 1 := by
      dsimp [δ]
      rw [div_lt_one (by positivity)]
      have : (2 : ℝ) ≤ (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
      linarith
    let y : ℝ := (1 - δ) * (t : ℝ) + δ * (1 / 2)
    have hy0 : 0 < y := by
      have h1 : 0 ≤ (1 - δ) * (t : ℝ) :=
        mul_nonneg (by linarith) t.2.1
      have h2 : 0 < δ * (1 / 2) := by positivity
      dsimp [y]
      linarith
    have hy1 : y < 1 := by
      have h1 : 0 ≤ (1 - δ) * (1 - (t : ℝ)) :=
        mul_nonneg (by linarith) (by linarith [t.2.2])
      have h2 : 0 < δ * (1 / 2) := by positivity
      have heq : 1 - y = (1 - δ) * (1 - (t : ℝ)) + δ * (1 / 2) := by
        dsimp [y]
        ring
      linarith
    obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn (show y - δ / 2 < y + δ / 2 by linarith)
    have hq0 : 0 < (q : ℝ) := by
      have hyle : δ / 2 ≤ y := by
        have h1 : 0 ≤ (1 - δ) * (t : ℝ) := mul_nonneg (by linarith) t.2.1
        dsimp [y]
        linarith
      linarith
    have hq1 : (q : ℝ) < 1 := by
      have hyle : δ / 2 ≤ 1 - y := by
        have h1 : 0 ≤ (1 - δ) * (1 - (t : ℝ)) :=
          mul_nonneg (by linarith) (by linarith [t.2.2])
        have heq : 1 - y = (1 - δ) * (1 - (t : ℝ)) + δ * (1 / 2) := by
          dsimp [y]
          ring
        linarith
      linarith
    have hdist : |(q : ℝ) - (t : ℝ)| < δ := by
      have hqy : |(q : ℝ) - y| < δ / 2 := by
        rw [abs_lt]
        constructor <;> linarith
      have hy_t : y - (t : ℝ) = δ * (1 / 2 - (t : ℝ)) := by
        dsimp [y]
        ring
      have htabs : |(1 / 2 : ℝ) - (t : ℝ)| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith [t.2.1, t.2.2]
      have hyt : |y - (t : ℝ)| ≤ δ / 2 := by
        rw [hy_t, abs_mul, abs_of_pos hδpos]
        have := mul_le_mul_of_nonneg_left htabs hδpos.le
        linarith
      calc
        |(q : ℝ) - (t : ℝ)| ≤ |(q : ℝ) - y| + |y - (t : ℝ)| := abs_sub_le _ _ _
        _ ≤ |(q : ℝ) - y| + δ / 2 := by linarith
        _ < δ := by linarith
    exact ⟨q, hq0, hq1, hdist.le⟩
  let q : ℕ → ℚ := fun n => Classical.choose (hchoice n)
  have hqspec : ∀ n, 0 < (q n : ℝ) ∧ (q n : ℝ) < 1 ∧
      |(q n : ℝ) - (t : ℝ)| ≤ 1 / ((n : ℝ) + 2) :=
    fun n => Classical.choose_spec (hchoice n)
  let s : ℕ → I := fun n => ratI (q n)
  have hs_mem : ∀ n, s n ∈ ratI '' {q : ℚ | 0 < (q : ℝ) ∧ (q : ℝ) < 1} := by
    intro n
    exact ⟨q n, ⟨(hqspec n).1, (hqspec n).2.1⟩, rfl⟩
  have hεlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdistlim : Tendsto (fun n : ℕ => |(q n : ℝ) - (t : ℝ)|) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hεlim
    have hb : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by
      refine one_div_le_one_div_of_le ?_ ?_
      · positivity
      · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
    exact (hqspec n).2.2.trans hb
  have hqtend : Tendsto (fun n : ℕ => (q n : ℝ)) atTop (𝓝 (t : ℝ)) := by
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    simpa only [Real.norm_eq_abs, sub_zero] using hdistlim
  have hstend : Tendsto s atTop (𝓝 t) := by
    apply tendsto_subtype_rng.mpr
    refine hqtend.congr' (Eventually.of_forall fun n => ?_)
    exact (ratI_val (hqspec n).1 (hqspec n).2.1).symm
  exact mem_closure_of_tendsto hstend (Eventually.of_forall hs_mem)

/-- If the running supremum of the process has a range of zero measure, then the range of the
suffix infima of the bridge up to any time has zero measure, simultaneously for all times. -/
theorem IsBridgeLaw.ae_continuousPart_eq_zero (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hrange : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, volume (runSup (X ω) '' Icc 0 t) = 0) :
    ∀ᵐ f ∂Q, ∀ t : I, continuousPart f t = 0 := by
  have hrat_all : ∀ᵐ f ∂Q, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 →
      continuousPart f (ratI q) = 0 := by
    refine ae_all_iff.mpr fun q => ?_
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < 1
    · let a : ℝ≥0 := Real.toNNReal (q : ℝ)
      have haval : (a : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq.1.le
      have ha0 : 0 < a := Real.toNNReal_pos.mpr hq.1
      have ha1 : (a : ℝ) < 1 := by simpa [haval] using hq.2
      have h := IsBridgeLaw.ae_continuousPart_eq_zero_at hT hX hint hQ hrange ha0 ha1
      filter_upwards [h] with f hf hq0 hq1
      have hIeq : (⟨(a : ℝ), a.2, ha1.le⟩ : I) = ratI q := by
        apply Subtype.ext
        change (a : ℝ) = (ratI q : ℝ)
        rw [haval, ratI_val hq0 hq1]
      rwa [hIeq] at hf
    · exact Filter.Eventually.of_forall fun f hq0 hq1 => (hq ⟨hq0, hq1⟩).elim
  have hnoNegQ : ∀ᵐ f ∂Q, NoNegJump f :=
    IsBridgeLawTo.ae_noNegJump hT hX hint hQ.isBridgeLawTo
  filter_upwards [hrat_all, hnoNegQ] with f hrat hnj
  have hcont := NoNegJump.continuous_continuousPart hnj
  let S : Set I := ratI '' {q : ℚ | 0 < (q : ℝ) ∧ (q : ℝ) < 1}
  have hzeroS : ∀ t ∈ S, continuousPart f t = 0 := by
    rintro t ⟨q, hq, rfl⟩
    exact hrat q hq.1 hq.2
  have heq : continuousPart f = fun _ : I => (0 : ℝ) :=
    Continuous.ext_on dense_ratI_image hcont continuous_const hzeroS
  intro t
  exact congrFun heq t



private lemma pathInf_le_1 {f : D 1 ℝ} {s t u : I} (hu : u ∈ Icc s t) :
    pathInf f s t ≤ f u :=
  csInf_le (bddBelow_image_IccD f s t) ⟨u, hu, rfl⟩

private lemma le_pathInf_1 {f : D 1 ℝ} {s t : I} (hst : s ≤ t) {c : ℝ}
    (hc : ∀ u ∈ Icc s t, c ≤ f u) : c ≤ pathInf f s t :=
  le_csInf (image_Icc_nonemptyD f hst) (by rintro _ ⟨u, hu, rfl⟩; exact hc u hu)

private noncomputable def suffixInfSet (f : D 1 ℝ) (a : I) : Set ℝ :=
  (fun s : I => pathInf f s a) '' Set.Iic a

private lemma suffixInfSet_subset_bounds (f : D 1 ℝ) (a : I) :
    ∃ L U : ℝ, suffixInfSet f a ⊆ Icc L U := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨f 0 - C, f 0 + C, ?_⟩
  rintro y ⟨s, hs, rfl⟩
  have hnon : (f '' Icc s a).Nonempty := image_Icc_nonemptyD f hs
  have hbd : BddBelow (f '' Icc s a) := bddBelow_image_IccD f s a
  constructor
  · apply le_csInf hnon
    rintro _ ⟨u, _, rfl⟩
    have hd : dist (f u) (f 0) ≤ C := hC u 0
    rw [Real.dist_eq] at hd
    linarith [(abs_le.mp hd).1]
  · have hmem : f s ∈ f '' Icc s a := ⟨s, ⟨le_rfl, hs⟩, rfl⟩
    have hle : pathInf f s a ≤ f s := csInf_le hbd hmem
    have hd : dist (f s) (f 0) ≤ C := hC s 0
    rw [Real.dist_eq] at hd
    linarith [(abs_le.mp hd).2]

private lemma volume_suffixInfSet_eq_zero {f : D 1 ℝ} {a : I}
    (h : continuousPart f a = 0) : volume (suffixInfSet f a) = 0 := by
  unfold continuousPart at h
  obtain ⟨L, U, hsub⟩ := suffixInfSet_subset_bounds f a
  have hfin : volume (suffixInfSet f a) ≠ ∞ :=
    measure_ne_top_of_subset hsub (by simp [Real.volume_Icc])
  exact (measureReal_eq_zero_iff hfin).1 h

private lemma vervaatD_eq_shift_le {f : D 1 ℝ} {u : I}
    (h : (vervaatTime f : ℝ) + (u : ℝ) ≤ 1) :
    vervaatD f u =
      f ⟨(vervaatTime f : ℝ) + (u : ℝ),
        by linarith [(vervaatTime f).2.1, u.2.1], h⟩ - ⨅ s, f s := by
  rw [BridgeLocal.vervaatD_apply, ite_eq_left h]
  have hmem : (vervaatTime f : ℝ) + (u : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(vervaatTime f).2.1, u.2.1], h⟩
  rw [Set.projIcc_of_mem zero_le_one hmem]

private lemma vervaatD_eq_shift_gt {f : D 1 ℝ} {u : I}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (h : 1 < (vervaatTime f : ℝ) + (u : ℝ)) :
    vervaatD f u =
      f ⟨(vervaatTime f : ℝ) + (u : ℝ) - 1,
        by linarith, by linarith [(vervaatTime f).2.2, u.2.2]⟩ - ⨅ s, f s := by
  rw [BridgeLocal.vervaatD_apply, ite_eq_right (not_le.mpr h)]
  have hmem : (vervaatTime f : ℝ) + (u : ℝ) - 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [(vervaatTime f).2.2, u.2.2]⟩
  rw [Set.projIcc_of_mem zero_le_one hmem, hf1, hf0]
  ring

private lemma pathInf_vervaatD_shift {f : D 1 ℝ} {s t : I} (hst : s ≤ t)
    (hμt : (vervaatTime f : ℝ) + (t : ℝ) ≤ 1) :
    pathInf (vervaatD f) s t =
      pathInf f
        ⟨(vervaatTime f : ℝ) + (s : ℝ),
          by linarith [(vervaatTime f).2.1, s.2.1],
          by
            have hstR : (s : ℝ) ≤ (t : ℝ) := hst
            linarith [s.2.2, hstR, hμt]⟩
        ⟨(vervaatTime f : ℝ) + (t : ℝ),
          by linarith [(vervaatTime f).2.1, t.2.1], hμt⟩ -
      ⨅ x, f x := by
  have hstR : (s : ℝ) ≤ (t : ℝ) := hst
  let a : I := ⟨(vervaatTime f : ℝ) + (s : ℝ),
    by linarith [(vervaatTime f).2.1, s.2.1], by linarith [s.2.2, hstR, hμt]⟩
  let b : I := ⟨(vervaatTime f : ℝ) + (t : ℝ),
    by linarith [(vervaatTime f).2.1, t.2.1], hμt⟩
  have haR : (a : ℝ) = (vervaatTime f : ℝ) + (s : ℝ) := rfl
  have hbR : (b : ℝ) = (vervaatTime f : ℝ) + (t : ℝ) := rfl
  have habR : (a : ℝ) ≤ (b : ℝ) := by rw [haR, hbR]; linarith
  have hab : a ≤ b := Subtype.coe_le_coe.mp habR
  apply le_antisymm
  · have hbound : pathInf (vervaatD f) s t + (⨅ x, f x) ≤ pathInf f a b := by
      apply le_pathInf_1 hab
      intro v hv
      have hvlo : (a : ℝ) ≤ (v : ℝ) := hv.1
      have hvhi : (v : ℝ) ≤ (b : ℝ) := hv.2
      let u : I := ⟨(v : ℝ) - (vervaatTime f : ℝ),
        by linarith [(vervaatTime f).2.1, hvlo, haR, s.2.1],
        by linarith [(vervaatTime f).2.1, hvhi, hbR, t.2.2]⟩
      have hu_mem : u ∈ Icc s t := by
        constructor
        · apply Subtype.coe_le_coe.mp
          dsimp [u]
          linarith [hvlo, haR]
        · apply Subtype.coe_le_coe.mp
          dsimp [u]
          linarith [hvhi, hbR]
      have huv : (vervaatTime f : ℝ) + (u : ℝ) = (v : ℝ) := by dsimp [u]; ring
      have hu_le : (vervaatTime f : ℝ) + (u : ℝ) ≤ 1 := by rw [huv]; exact v.2.2
      have hval : vervaatD f u = f v - ⨅ x, f x := by
        rw [vervaatD_eq_shift_le hu_le]
        have hidx : (⟨(vervaatTime f : ℝ) + (u : ℝ),
            by linarith [(vervaatTime f).2.1, u.2.1], hu_le⟩ : I) = v := by
          apply Subtype.ext
          exact huv
        rw [hidx]
      have hle : pathInf (vervaatD f) s t ≤ vervaatD f u := pathInf_le_1 hu_mem
      linarith
    linarith
  · have hbound : pathInf f a b - (⨅ x, f x) ≤ pathInf (vervaatD f) s t := by
      apply le_pathInf_1 hst
      intro u hu
      have hulo : (s : ℝ) ≤ (u : ℝ) := hu.1
      have huhi : (u : ℝ) ≤ (t : ℝ) := hu.2
      let v : I := ⟨(vervaatTime f : ℝ) + (u : ℝ),
        by linarith [(vervaatTime f).2.1, u.2.1],
        by linarith [huhi, hμt]⟩
      have hv_mem : v ∈ Icc a b := by
        constructor
        · apply Subtype.coe_le_coe.mp
          dsimp [v]
          linarith [hulo, haR]
        · apply Subtype.coe_le_coe.mp
          dsimp [v]
          linarith [huhi, hbR]
      have hval : vervaatD f u = f v - ⨅ x, f x := by
        rw [vervaatD_eq_shift_le (by linarith [huhi, hμt])]
      have hle : pathInf f a b ≤ f v := pathInf_le_1 hv_mem
      linarith
    linarith



private lemma vervaatD_eq_shift_of_ge_one {f : D 1 ℝ} {u : I}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hu : 1 ≤ (vervaatTime f : ℝ) + (u : ℝ)) :
    vervaatD f u =
      f ⟨(vervaatTime f : ℝ) + (u : ℝ) - 1,
        by linarith, by linarith [(vervaatTime f).2.2, u.2.2]⟩ - ⨅ s, f s := by
  rcases eq_or_lt_of_le hu with heq | hgt
  · have heq' : (vervaatTime f : ℝ) + (u : ℝ) = 1 := heq.symm
    have hle : (vervaatTime f : ℝ) + (u : ℝ) ≤ 1 := heq'.le
    rw [vervaatD_eq_shift_le hle]
    have h1 : (⟨(vervaatTime f : ℝ) + (u : ℝ),
        by linarith [(vervaatTime f).2.1, u.2.1], hle⟩ : I) = 1 := by
      apply Subtype.ext
      simpa using heq'
    have h0 : (⟨(vervaatTime f : ℝ) + (u : ℝ) - 1,
        by linarith, by linarith [(vervaatTime f).2.2, u.2.2]⟩ : I) = 0 := by
      apply Subtype.ext
      simp [heq']
    rw [h1, h0, hf1, hf0]
  · exact vervaatD_eq_shift_gt hf0 hf1 hgt

private lemma pathInf_vervaatD_wrap_nonneg {f : D 1 ℝ} {s t : I} (hst : s ≤ t)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hs : 1 ≤ (vervaatTime f : ℝ) + (s : ℝ)) :
    pathInf (vervaatD f) s t =
      pathInf f
        ⟨(vervaatTime f : ℝ) + (s : ℝ) - 1,
          by linarith, by linarith [(vervaatTime f).2.2, s.2.2]⟩
        ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
          by
            have hstR : (s : ℝ) ≤ (t : ℝ) := hst
            linarith [hs, hstR],
          by linarith [(vervaatTime f).2.2, t.2.2]⟩ -
      ⨅ x, f x := by
  have hstR : (s : ℝ) ≤ (t : ℝ) := hst
  let a : I := ⟨(vervaatTime f : ℝ) + (s : ℝ) - 1,
    by linarith, by linarith [(vervaatTime f).2.2, s.2.2]⟩
  let b : I := ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
    by linarith [hs, hstR], by linarith [(vervaatTime f).2.2, t.2.2]⟩
  have haR : (a : ℝ) = (vervaatTime f : ℝ) + (s : ℝ) - 1 := rfl
  have hbR : (b : ℝ) = (vervaatTime f : ℝ) + (t : ℝ) - 1 := rfl
  have habR : (a : ℝ) ≤ (b : ℝ) := by rw [haR, hbR]; linarith
  have hab : a ≤ b := Subtype.coe_le_coe.mp habR
  apply le_antisymm
  · have hbound : pathInf (vervaatD f) s t + (⨅ x, f x) ≤ pathInf f a b := by
      apply le_pathInf_1 hab
      intro v hv
      have hvlo : (a : ℝ) ≤ (v : ℝ) := hv.1
      have hvhi : (v : ℝ) ≤ (b : ℝ) := hv.2
      let u : I := ⟨(v : ℝ) + 1 - (vervaatTime f : ℝ),
        by linarith [(vervaatTime f).2.2, hvlo, haR, s.2.1],
        by linarith [(vervaatTime f).2.2, hvhi, hbR, t.2.2]⟩
      have hu_mem : u ∈ Icc s t := by
        constructor
        · apply Subtype.coe_le_coe.mp
          dsimp [u]
          linarith [hvlo, haR]
        · apply Subtype.coe_le_coe.mp
          dsimp [u]
          linarith [hvhi, hbR]
      have huv : (vervaatTime f : ℝ) + (u : ℝ) - 1 = (v : ℝ) := by
        dsimp [u]
        ring
      have hge : 1 ≤ (vervaatTime f : ℝ) + (u : ℝ) := by
        have hu0 : (s : ℝ) ≤ (u : ℝ) := hu_mem.1
        have : (vervaatTime f : ℝ) + (s : ℝ) ≤ (vervaatTime f : ℝ) + (u : ℝ) := by linarith
        exact hs.trans this
      have hval : vervaatD f u = f v - ⨅ x, f x := by
        rw [vervaatD_eq_shift_of_ge_one hf0 hf1 hge]
        have hidx : (⟨(vervaatTime f : ℝ) + (u : ℝ) - 1,
            by linarith, by linarith [(vervaatTime f).2.2, u.2.2]⟩ : I) = v := by
          apply Subtype.ext
          exact huv
        rw [hidx]
      have hle : pathInf (vervaatD f) s t ≤ vervaatD f u := pathInf_le_1 hu_mem
      linarith
    dsimp [a, b] at hbound
    linarith
  · apply le_pathInf_1 hst
    intro u hu
    have hulo : (s : ℝ) ≤ (u : ℝ) := hu.1
    have huhi : (u : ℝ) ≤ (t : ℝ) := hu.2
    have hge : 1 ≤ (vervaatTime f : ℝ) + (u : ℝ) := by
      have : (vervaatTime f : ℝ) + (s : ℝ) ≤ (vervaatTime f : ℝ) + (u : ℝ) := by linarith
      exact hs.trans this
    let v : I := ⟨(vervaatTime f : ℝ) + (u : ℝ) - 1,
      by linarith, by linarith [(vervaatTime f).2.2, u.2.2]⟩
    have hv_mem : v ∈ Icc a b := by
      constructor
      · apply Subtype.coe_le_coe.mp
        dsimp [v]
        linarith [hulo, haR]
      · apply Subtype.coe_le_coe.mp
        dsimp [v]
        linarith [huhi, hbR]
    have hval : vervaatD f u = f v - ⨅ x, f x :=
      vervaatD_eq_shift_of_ge_one hf0 hf1 hge
    have hle : pathInf f a b ≤ f v := pathInf_le_1 hv_mem
    dsimp [a, b] at hle
    linarith



private lemma pathInf_vervaatD_wrap_split {f : D 1 ℝ} {s t : I} (hst : s ≤ t)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hs : (vervaatTime f : ℝ) + (s : ℝ) < 1)
    (ht : 1 < (vervaatTime f : ℝ) + (t : ℝ)) :
    pathInf (vervaatD f) s t =
      min
        (pathInf f
          ⟨(vervaatTime f : ℝ) + (s : ℝ),
            by linarith [(vervaatTime f).2.1, s.2.1], hs.le⟩ 1)
        (pathInf f 0
          ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
            by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩) -
      ⨅ x, f x := by
  have hstR : (s : ℝ) ≤ (t : ℝ) := hst
  let a : I := ⟨(vervaatTime f : ℝ) + (s : ℝ),
    by linarith [(vervaatTime f).2.1, s.2.1], hs.le⟩
  let uI : I := ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
    by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩
  have haR : (a : ℝ) = (vervaatTime f : ℝ) + (s : ℝ) := rfl
  have huR : (uI : ℝ) = (vervaatTime f : ℝ) + (t : ℝ) - 1 := rfl
  have hs_lt_c0 : (s : ℝ) < 1 - (vervaatTime f : ℝ) := by linarith
  have hc0_lt_t : 1 - (vervaatTime f : ℝ) < (t : ℝ) := by linarith
  let w := pathInf f a 1
  let z := pathInf f 0 uI
  apply le_antisymm
  · have hbound : pathInf (vervaatD f) s t + (⨅ x, f x) ≤ min w z := by
      apply le_min
      · apply le_pathInf_1 (show a ≤ (1 : I) from Subtype.coe_le_coe.mp hs.le)
        intro v hv
        have hvlo : (a : ℝ) ≤ (v : ℝ) := hv.1
        have hvhi : (v : ℝ) ≤ 1 := hv.2
        let u : I := ⟨(v : ℝ) - (vervaatTime f : ℝ),
          by linarith [(vervaatTime f).2.1, hvlo, haR, s.2.1],
          by linarith [(vervaatTime f).2.1, hvhi, hc0_lt_t, t.2.2]⟩
        have hu_mem : u ∈ Icc s t := by
          constructor
          · apply Subtype.coe_le_coe.mp
            dsimp [u]
            linarith [hvlo, haR]
          · apply Subtype.coe_le_coe.mp
            dsimp [u]
            linarith [hvhi, hc0_lt_t]
        have huv : (vervaatTime f : ℝ) + (u : ℝ) = (v : ℝ) := by
          dsimp [u]
          ring
        have hle1 : (vervaatTime f : ℝ) + (u : ℝ) ≤ 1 := by
          rw [huv]
          exact hvhi
        have hval : vervaatD f u = f v - ⨅ x, f x := by
          rw [vervaatD_eq_shift_le hle1]
          have hidx : (⟨(vervaatTime f : ℝ) + (u : ℝ),
              by linarith [(vervaatTime f).2.1, u.2.1], hle1⟩ : I) = v := by
            apply Subtype.ext
            exact huv
          rw [hidx]
        have hle : pathInf (vervaatD f) s t ≤ vervaatD f u := pathInf_le_1 hu_mem
        have hw : w ≤ f v := pathInf_le_1 hv
        linarith
      · apply le_pathInf_1 (show (0 : I) ≤ uI from Subtype.coe_le_coe.mp uI.2.1)
        intro v hv
        have hvlo : (0 : ℝ) ≤ (v : ℝ) := hv.1
        have hvhi : (v : ℝ) ≤ (uI : ℝ) := hv.2
        by_cases hv0 : (v : ℝ) = 0
        · let u : I := ⟨1 - (vervaatTime f : ℝ),
            by linarith [(vervaatTime f).2.2], by linarith [(vervaatTime f).2.1]⟩
          have hu_mem : u ∈ Icc s t := by
            constructor
            · apply Subtype.coe_le_coe.mp
              dsimp [u]
              linarith [hs_lt_c0]
            · apply Subtype.coe_le_coe.mp
              dsimp [u]
              linarith [hc0_lt_t]
          have hsum : (vervaatTime f : ℝ) + (u : ℝ) = 1 := by
            dsimp [u]
            ring
          have hle1 : (vervaatTime f : ℝ) + (u : ℝ) ≤ 1 := hsum.le
          have hval : vervaatD f u = f v - ⨅ x, f x := by
            rw [vervaatD_eq_shift_le hle1]
            have hidx : (⟨(vervaatTime f : ℝ) + (u : ℝ),
                by linarith [(vervaatTime f).2.1, u.2.1], hle1⟩ : I) = 1 := by
              apply Subtype.ext
              simpa using hsum
            have hv_eq : v = 0 := by
              apply Subtype.ext
              simpa using hv0
            rw [hidx, hv_eq, hf1, hf0]
          have hle : pathInf (vervaatD f) s t ≤ vervaatD f u := pathInf_le_1 hu_mem
          linarith
        · have hvpos : 0 < (v : ℝ) := lt_of_le_of_ne hvlo (Ne.symm hv0)
          let u : I := ⟨(v : ℝ) + 1 - (vervaatTime f : ℝ),
            by linarith [(vervaatTime f).2.2, hvlo, hvpos],
            by linarith [(vervaatTime f).2.1, hvhi, huR, t.2.2]⟩
          have hu_mem : u ∈ Icc s t := by
            constructor
            · apply Subtype.coe_le_coe.mp
              dsimp [u]
              linarith [hs_lt_c0, hvpos]
            · apply Subtype.coe_le_coe.mp
              dsimp [u]
              linarith [hvhi, huR]
          have hsum : (vervaatTime f : ℝ) + (u : ℝ) = (v : ℝ) + 1 := by
            dsimp [u]
            ring
          have hgt1 : 1 < (vervaatTime f : ℝ) + (u : ℝ) := by
            rw [hsum]
            linarith
          have hval : vervaatD f u = f v - ⨅ x, f x := by
            rw [vervaatD_eq_shift_gt hf0 hf1 hgt1]
            have hidx : (⟨(vervaatTime f : ℝ) + (u : ℝ) - 1,
                by linarith, by linarith [(vervaatTime f).2.2, u.2.2]⟩ : I) = v := by
              apply Subtype.ext
              change (vervaatTime f : ℝ) + (u : ℝ) - 1 = (v : ℝ)
              linarith [hsum]
            rw [hidx]
          have hle : pathInf (vervaatD f) s t ≤ vervaatD f u := pathInf_le_1 hu_mem
          linarith
    dsimp [w, z, a, uI] at hbound
    linarith
  · apply le_pathInf_1 hst
    intro u hu
    have hulo : (s : ℝ) ≤ (u : ℝ) := hu.1
    have huhi : (u : ℝ) ≤ (t : ℝ) := hu.2
    by_cases hle1 : (vervaatTime f : ℝ) + (u : ℝ) ≤ 1
    · let v : I := ⟨(vervaatTime f : ℝ) + (u : ℝ),
        by linarith [(vervaatTime f).2.1, u.2.1], hle1⟩
      have hv_mem : v ∈ Icc a 1 := by
        constructor
        · apply Subtype.coe_le_coe.mp
          dsimp [v]
          linarith [hulo, haR]
        · apply Subtype.coe_le_coe.mp
          dsimp [v]
          exact hle1
      have hval : vervaatD f u = f v - ⨅ x, f x :=
        vervaatD_eq_shift_le (f := f) (u := u) hle1
      have hle : w ≤ f v := pathInf_le_1 hv_mem
      dsimp [w, v] at hle ⊢
      have hw : min (pathInf f ⟨(vervaatTime f : ℝ) + (s : ℝ),
          by linarith [(vervaatTime f).2.1, s.2.1], hs.le⟩ 1)
          (pathInf f 0 ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
            by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩) ≤
          pathInf f ⟨(vervaatTime f : ℝ) + (s : ℝ),
            by linarith [(vervaatTime f).2.1, s.2.1], hs.le⟩ 1 := min_le_left _ _
      linarith
    · have hgt1 : 1 < (vervaatTime f : ℝ) + (u : ℝ) := lt_of_not_ge hle1
      let v : I := ⟨(vervaatTime f : ℝ) + (u : ℝ) - 1,
        by linarith, by linarith [(vervaatTime f).2.2, u.2.2]⟩
      have hv_mem : v ∈ Icc (0 : I) uI := by
        constructor
        · apply Subtype.coe_le_coe.mp
          dsimp [v]
          linarith
        · apply Subtype.coe_le_coe.mp
          dsimp [v]
          linarith [huhi, huR]
      have hval : vervaatD f u = f v - ⨅ x, f x :=
        vervaatD_eq_shift_gt hf0 hf1 hgt1
      have hle : z ≤ f v := pathInf_le_1 hv_mem
      dsimp [z, v] at hle ⊢
      have hz : min (pathInf f ⟨(vervaatTime f : ℝ) + (s : ℝ),
          by linarith [(vervaatTime f).2.1, s.2.1], hs.le⟩ 1)
          (pathInf f 0 ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
            by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩) ≤
          pathInf f 0 ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
            by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩ := min_le_right _ _
      linarith



private lemma continuousPart_vervaatD_eq_zero {f : D 1 ℝ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hcont : ∀ a : I, continuousPart f a = 0)
    (t : I) : continuousPart (vervaatD f) t = 0 := by
  let m : ℝ := ⨅ x, f x
  let Se : Set ℝ := (fun s : I => pathInf (vervaatD f) s t) '' Set.Iic t
  have hvolSe : volume Se = 0 := by
    by_cases hle : (vervaatTime f : ℝ) + (t : ℝ) ≤ 1
    · let a : I := ⟨(vervaatTime f : ℝ) + (t : ℝ),
        by linarith [(vervaatTime f).2.1, t.2.1], hle⟩
      have haR : (a : ℝ) = (vervaatTime f : ℝ) + (t : ℝ) := rfl
      have hSa : volume (suffixInfSet f a) = 0 :=
        volume_suffixInfSet_eq_zero (hcont a)
      have htrans : volume ((fun x : ℝ => x - m) '' suffixInfSet f a) = 0 := by
        have := volume_image_add_right_eq_zero (c := -m) hSa
        simpa [sub_eq_add_neg] using this
      have hsub : Se ⊆ (fun x : ℝ => x - m) '' suffixInfSet f a := by
        rintro y ⟨s, hs, rfl⟩
        have hsR : (s : ℝ) ≤ (t : ℝ) := hs
        let u : I := ⟨(vervaatTime f : ℝ) + (s : ℝ),
          by linarith [(vervaatTime f).2.1, s.2.1],
          by linarith [hsR, haR, hle]⟩
        have hua : u ≤ a := by
          apply Subtype.coe_le_coe.mp
          dsimp [u, a]
          linarith [hsR]
        have hval : pathInf (vervaatD f) s t = pathInf f u a - m := by
          simpa [u, a, m] using pathInf_vervaatD_shift (f := f) hs hle
        refine ⟨pathInf f u a, ⟨u, hua, rfl⟩, ?_⟩
        change pathInf f u a - m = pathInf (vervaatD f) s t
        exact hval.symm
      exact measure_mono_null hsub htrans
    · have hgt : 1 < (vervaatTime f : ℝ) + (t : ℝ) := lt_of_not_ge hle
      let uI : I := ⟨(vervaatTime f : ℝ) + (t : ℝ) - 1,
        by linarith, by linarith [(vervaatTime f).2.2, t.2.2]⟩
      have huR : (uI : ℝ) = (vervaatTime f : ℝ) + (t : ℝ) - 1 := rfl
      let c : ℝ := pathInf f 0 uI
      have hS1 : volume (suffixInfSet f (1 : I)) = 0 :=
        volume_suffixInfSet_eq_zero (hcont 1)
      have hSu : volume (suffixInfSet f uI) = 0 :=
        volume_suffixInfSet_eq_zero (hcont uI)
      have hTransU : volume ((fun x : ℝ => x - m) '' suffixInfSet f uI) = 0 := by
        have := volume_image_add_right_eq_zero (c := -m) hSu
        simpa [sub_eq_add_neg] using this
      have hTrans1 : volume ((fun x : ℝ => x - m) '' suffixInfSet f (1 : I)) = 0 := by
        have := volume_image_add_right_eq_zero (c := -m) hS1
        simpa [sub_eq_add_neg] using this
      have hMinU : volume ((fun x : ℝ => min x c - m) '' suffixInfSet f (1 : I)) = 0 := by
        have hsub : (fun x : ℝ => min x c - m) '' suffixInfSet f (1 : I) ⊆
            ((fun x : ℝ => x - m) '' suffixInfSet f (1 : I)) ∪ {c - m} := by
          rintro y ⟨x, hx, rfl⟩
          by_cases hxc : x ≤ c
          · left
            refine ⟨x, hx, ?_⟩
            change x - m = min x c - m
            rw [min_eq_left hxc]
          · right
            have hcx : c < x := lt_of_not_ge hxc
            change min x c - m ∈ ({c - m} : Set ℝ)
            rw [min_eq_right hcx.le]
            exact Set.mem_singleton _
        have hsingle : volume ({c - m} : Set ℝ) = 0 := measure_singleton _
        exact measure_mono_null hsub (measure_union_null hTrans1 hsingle)
      have hU : volume (((fun x : ℝ => x - m) '' suffixInfSet f uI) ∪
          ((fun x : ℝ => min x c - m) '' suffixInfSet f (1 : I))) = 0 :=
        measure_union_null hTransU hMinU
      have hsub : Se ⊆ ((fun x : ℝ => x - m) '' suffixInfSet f uI) ∪
          ((fun x : ℝ => min x c - m) '' suffixInfSet f (1 : I)) := by
        rintro y ⟨s, hs, rfl⟩
        have hsR : (s : ℝ) ≤ (t : ℝ) := hs
        by_cases hsge : 1 ≤ (vervaatTime f : ℝ) + (s : ℝ)
        · left
          let w : I := ⟨(vervaatTime f : ℝ) + (s : ℝ) - 1,
            by linarith, by linarith [(vervaatTime f).2.2, s.2.2]⟩
          have hwu : w ≤ uI := by
            apply Subtype.coe_le_coe.mp
            dsimp [w, uI]
            linarith [hsR]
          have hval : pathInf (vervaatD f) s t = pathInf f w uI - m := by
            simpa [w, uI, m] using
              pathInf_vervaatD_wrap_nonneg (f := f) hs hf0 hf1 hsge
          refine ⟨pathInf f w uI, ⟨w, hwu, rfl⟩, ?_⟩
          change pathInf f w uI - m = pathInf (vervaatD f) s t
          exact hval.symm
        · have hslt : (vervaatTime f : ℝ) + (s : ℝ) < 1 := lt_of_not_ge hsge
          right
          let v : I := ⟨(vervaatTime f : ℝ) + (s : ℝ),
            by linarith [(vervaatTime f).2.1, s.2.1], hslt.le⟩
          have hv1 : v ≤ (1 : I) := by
            apply Subtype.coe_le_coe.mp
            dsimp [v]
            exact hslt.le
          have hval : pathInf (vervaatD f) s t =
              min (pathInf f v 1) c - m := by
            simpa [v, uI, c, m] using
              pathInf_vervaatD_wrap_split (f := f) hs hf0 hf1 hslt hgt
          refine ⟨pathInf f v 1, ⟨v, hv1, rfl⟩, ?_⟩
          change min (pathInf f v 1) c - m = pathInf (vervaatD f) s t
          exact hval.symm
      exact measure_mono_null hsub hU
  unfold continuousPart
  change volume.real Se = 0
  simp [Measure.real, hvolSe]

/-- The same property for the excursion obtained by rotating the bridge at its minimum. -/
theorem IsBridgeLaw.ae_continuousPart_vervaatD_eq_zero (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hrange : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, volume (runSup (X ω) '' Icc 0 t) = 0) :
    ∀ᵐ f ∂Q, ∀ t : I, continuousPart (vervaatD f) t = 0 := by
  have hcontAll := hQ.ae_continuousPart_eq_zero hT hX hint hrange
  have hzero := IsBridgeLaw.ae_zero hX hQ
  have hterm := hQ.terminal
  filter_upwards [hcontAll, hzero, hterm] with f hcont hf0 hf1
  intro t
  exact continuousPart_vervaatD_eq_zero hf0 hf1 hcont t

end LevyMaps
