module

public import LevyMaps.Statements.LargeJumps
public import LevyMaps.Proofs.Levy.MaximalInequality
public import LevyMaps.Proofs.Levy.Markov
public import LevyMaps.Analysis.BlumenthalGetoorEstimates
public import LevyMaps.Proofs.Levy.Laplace
public import LevyMaps.Proofs.Theorem11.Indices
public import BGW.Skorokhod.JumpDetection
public import BGW.Skorokhod.TightnessPartitions

/-!
# A maximal inequality without the large jumps
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BlumenthalGetoor
open scoped NNReal ENNReal unitInterval

universe u

/-- At time zero the path has no jump. -/
private lemma tm_pathJump_zero (f : DLoc) : pathJump f 0 = 0 := by
  unfold pathJump
  have hbot : IsBot (0 : ℝ≥0) := fun u => u.2
  rw [leftLim_eq_of_isBot hbot]
  simp

/-- Left limits commute with shifting at positive times. -/
private lemma tm_leftLim_shift (f : DLoc) (p u : ℝ≥0) (hu : 0 < u) :
    Function.leftLim (fun v => DLoc.eval v (DLoc.shift p f)) u =
      Function.leftLim (fun v => DLoc.eval v f) (p + u) - DLoc.eval p f := by
  have hne : NeBot (𝓝[<] u) :=
    nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, hu⟩
  apply leftLim_eq_of_tendsto (a := u) (h := hne)
  have hf : Tendsto (fun v : ℝ≥0 => DLoc.eval v f) (𝓝[<] (p + u))
      (𝓝 (Function.leftLim (fun v => DLoc.eval v f) (p + u))) :=
    f.2.tendsto_nhdsLT_leftLim (p + u)
  let φ : ℝ≥0 → ℝ≥0 := fun v => p + v
  have hφ : Tendsto φ (𝓝[<] u) (𝓝[<] (p + u)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous φ := continuous_const.add continuous_id
      simpa [φ] using hc.tendsto u |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      change v < u at hv
      change p + v < p + u
      rw [add_comm p v, add_comm p u]
      exact add_lt_add_left hv p
  have hcomp := hf.comp hφ
  have hsub := hcomp.sub_const (DLoc.eval p f)
  refine hsub.congr' ?_
  filter_upwards with v
  rfl

/-- Jumps commute with shifting at positive times. -/
private lemma tm_pathJump_shift (f : DLoc) (p u : ℝ≥0) (hu : 0 < u) :
    pathJump (DLoc.shift p f) u = pathJump f (p + u) := by
  unfold pathJump
  rw [tm_leftLim_shift f p u hu]
  have hval : DLoc.eval u (DLoc.shift p f) = DLoc.eval (p + u) f - DLoc.eval p f := rfl
  rw [hval]
  ring

/-- A càdlàg path has only finitely many jumps larger than a fixed positive size before a fixed
time. -/
private lemma tm_bigJumpTimes_finite {x : ℝ} (hx : 0 < x) (f : DLoc) (t : ℝ≥0) :
    (bigJumpTimes x f t).Finite := by
  have hfin := finite_setOf_jump_gt_cadlag f.2 hx t
  refine hfin.subset ?_
  intro s hs
  refine ⟨hs.1, ?_⟩
  have hpos : 0 < pathJump f s := lt_trans hx hs.2
  have hval : pathJump f s = DLoc.eval s f - Function.leftLim (fun u => DLoc.eval u f) s := rfl
  rw [hval] at hpos
  have hs2 : x < DLoc.eval s f - Function.leftLim (fun u => DLoc.eval u f) s := hs.2
  have hpos' : 0 < DLoc.eval s f - Function.leftLim (fun u => DLoc.eval u f) s := lt_trans hx hs2
  change x < |DLoc.eval s f - Function.leftLim (fun u => DLoc.eval u f) s|
  rw [abs_of_pos hpos']
  exact hs2

/-- A finite set of nonnegative times has a positive spacing between distinct points. -/
private lemma tm_exists_spacing {S : Set ℝ≥0} (hS : S.Finite) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ u v : ℝ≥0, u ≤ v → v - u < δ →
      ∀ s ∈ S, ∀ r ∈ S, u < s → s ≤ v → u < r → r ≤ v → s = r := by
  classical
  let F : Finset ℝ≥0 := hS.toFinset
  by_cases hcard : F.card ≤ 1
  · refine ⟨1, by norm_num, ?_⟩
    intro u v huv hδ s hs r hr hsu hsv hru hrv
    exact Finset.card_le_one.mp hcard s (hS.mem_toFinset.mpr hs) r (hS.mem_toFinset.mpr hr)
  · have hcardlt : 1 < F.card := lt_of_not_ge hcard
    obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hcardlt
    let D : Finset ℝ≥0 := (F.product F).filter (fun p => p.1 < p.2) |>.image
      (fun p => p.2 - p.1)
    have hDne : D.Nonempty := by
      by_cases hlt : a < b
      · refine ⟨b - a, ?_⟩
        refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
        simp [hlt, haF, hbF]
      · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)
        refine ⟨a - b, ?_⟩
        refine Finset.mem_image.mpr ⟨(b, a), ?_, rfl⟩
        simp [hba, haF, hbF]
    let δ₀ : ℝ≥0 := D.min' hDne
    have hδ₀pos : 0 < δ₀ := by
      have hmem := Finset.min'_mem D hDne
      rcases Finset.mem_image.mp hmem with ⟨q, hq, hqeq⟩
      rw [Finset.mem_filter] at hq
      change 0 < D.min' hDne
      rw [← hqeq]
      exact tsub_pos_of_lt hq.2
    let δ : ℝ≥0 := δ₀ / 2
    have hδpos : 0 < δ := div_pos hδ₀pos (by norm_num)
    refine ⟨δ, hδpos, ?_⟩
    intro u v huv hδcont s hs r hr hsu hsv hru hrv
    by_contra hsr
    have hsF : s ∈ F := hS.mem_toFinset.mpr hs
    have hrF : r ∈ F := hS.mem_toFinset.mpr hr
    have hδR : (v : ℝ) - (u : ℝ) < (δ₀ : ℝ) / 2 := by
      have hc : ((v - u : ℝ≥0) : ℝ) < ((δ : ℝ≥0) : ℝ) := by exact_mod_cast hδcont
      rw [NNReal.coe_sub huv] at hc
      simpa [δ] using hc
    have hδ₀posR : (0 : ℝ) < (δ₀ : ℝ) := by exact_mod_cast hδ₀pos
    have hcontra : (δ₀ : ℝ) / 2 ≤ (v : ℝ) - (u : ℝ) := by
      rcases lt_or_gt_of_ne hsr with hlt | hgt
      · have hmemD : r - s ∈ D := by
          refine Finset.mem_image.mpr ⟨(s, r), ?_, rfl⟩
          simp [hlt, hsF, hrF]
        have hge : δ₀ ≤ r - s := Finset.min'_le D _ hmemD
        have hgeR : (δ₀ : ℝ) ≤ (r : ℝ) - (s : ℝ) := by
          have hc : ((δ₀ : ℝ≥0) : ℝ) ≤ ((r - s : ℝ≥0) : ℝ) := by exact_mod_cast hge
          rw [NNReal.coe_sub hlt.le] at hc
          exact hc
        have h1 : (u : ℝ) < (s : ℝ) := by exact_mod_cast hsu
        have h2 : (r : ℝ) ≤ (v : ℝ) := by exact_mod_cast hrv
        linarith
      · have hmemD : s - r ∈ D := by
          refine Finset.mem_image.mpr ⟨(r, s), ?_, rfl⟩
          simp [hgt, hsF, hrF]
        have hge : δ₀ ≤ s - r := Finset.min'_le D _ hmemD
        have hgeR : (δ₀ : ℝ) ≤ (s : ℝ) - (r : ℝ) := by
          have hc : ((δ₀ : ℝ≥0) : ℝ) ≤ ((s - r : ℝ≥0) : ℝ) := by exact_mod_cast hge
          rw [NNReal.coe_sub hgt.le] at hc
          exact hc
        have h1 : (u : ℝ) < (r : ℝ) := by exact_mod_cast hru
        have h2 : (s : ℝ) ≤ (v : ℝ) := by exact_mod_cast hsv
        linarith
    linarith

/-- A finite sum over `bigJumpTimes` is an ordinary sum over the corresponding finset. -/
private lemma tm_jumpSum_eq_sum {x : ℝ} (hx : 0 < x) (f : DLoc) (t : ℝ≥0) :
    (∑ᶠ s ∈ bigJumpTimes x f t, pathJump f s) =
      ∑ s ∈ (tm_bigJumpTimes_finite hx f t).toFinset, pathJump f s := by
  classical
  rw [finsum_mem_def]
  rw [finsum_eq_finsetSum_of_support_subset (s := (tm_bigJumpTimes_finite hx f t).toFinset)]
  · apply Finset.sum_congr rfl
    intro s hs
    have hsA : s ∈ bigJumpTimes x f t := (Set.Finite.mem_toFinset _).mp hs
    exact Set.indicator_of_mem hsA _
  · intro s hs
    simp only [Function.mem_support, ne_eq] at hs
    by_contra hnot
    have hnotA : s ∉ bigJumpTimes x f t := by
      intro hA
      exact hnot ((Set.Finite.mem_toFinset _).mpr hA)
    simp [Set.indicator_of_notMem hnotA] at hs

/-- Membership in the large-jump set after shifting. -/
private lemma tm_mem_bigJumpTimes_shift_iff {x : ℝ} (hx : 0 < x) (f : DLoc)
    (p u s : ℝ≥0) :
    s ∈ bigJumpTimes x (DLoc.shift p f) u ↔
      0 < s ∧ s ≤ u ∧ p + s ∈ bigJumpTimes x f (p + u) := by
  constructor
  · intro hs
    have hspos : 0 < s := by
      by_contra hnot
      have hs0 : s = 0 := le_antisymm (le_of_not_gt hnot) bot_le
      subst s
      have h2 : x < pathJump (DLoc.shift p f) 0 := hs.2
      rw [tm_pathJump_zero] at h2
      exact not_lt_of_ge hx.le h2
    refine ⟨hspos, hs.1, ?_⟩
    have hle : p + s ≤ p + u := by
      rw [add_comm p s, add_comm p u]
      exact add_le_add_left hs.1 p
    refine ⟨hle, ?_⟩
    rw [← tm_pathJump_shift f p s hspos]
    exact hs.2
  · rintro ⟨hspos, hsu, hmem⟩
    refine ⟨hsu, ?_⟩
    rw [tm_pathJump_shift f p s hspos]
    exact hmem.2

/-- Removing large jumps is compatible with shifts. -/
private lemma tm_removeJumps_shift {x : ℝ} (hx : 0 < x) (f : DLoc) (p u : ℝ≥0) :
    removeJumps x (DLoc.shift p f) u =
      removeJumps x f (p + u) - removeJumps x f p := by
  classical
  unfold removeJumps
  have hshift : DLoc.eval u (DLoc.shift p f) = DLoc.eval (p + u) f - DLoc.eval p f := rfl
  rw [hshift]
  let A := (tm_bigJumpTimes_finite hx (DLoc.shift p f) u).toFinset
  let B := (tm_bigJumpTimes_finite hx f (p + u)).toFinset
  let C := (tm_bigJumpTimes_finite hx f p).toFinset
  let S1 := ∑ s ∈ A, pathJump (DLoc.shift p f) s
  let S2 := ∑ s ∈ B, pathJump f s
  let S3 := ∑ s ∈ C, pathJump f s
  have hS1 : (∑ᶠ s ∈ bigJumpTimes x (DLoc.shift p f) u,
      pathJump (DLoc.shift p f) s) = S1 := tm_jumpSum_eq_sum hx _ _
  have hS2 : (∑ᶠ s ∈ bigJumpTimes x f (p + u), pathJump f s) = S2 := tm_jumpSum_eq_sum hx _ _
  have hS3 : (∑ᶠ s ∈ bigJumpTimes x f p, pathJump f s) = S3 := tm_jumpSum_eq_sum hx _ _
  rw [hS1, hS2, hS3]
  have hCsubB : C ⊆ B := by
    intro s hs
    rw [Set.Finite.mem_toFinset] at hs ⊢
    exact ⟨le_trans hs.1 (le_self_add), hs.2⟩
  let D := B \ C
  have himg : A.image (fun s => p + s) = D := by
    ext r
    constructor
    · rintro ha
      rcases Finset.mem_image.mp ha with ⟨s, hsA, rfl⟩
      rw [Set.Finite.mem_toFinset] at hsA
      have hmem := (tm_mem_bigJumpTimes_shift_iff hx f p u s).mp hsA
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [Set.Finite.mem_toFinset]
        exact hmem.2.2
      · intro hCmem
        rw [Set.Finite.mem_toFinset] at hCmem
        have hle := hCmem.1
        have hsle : s ≤ 0 := by
          have hle' : p + s ≤ p + 0 := by simpa using hle
          exact (add_le_add_iff_left p).mp hle'
        have hs0 : s = 0 := le_antisymm hsle bot_le
        exact (ne_of_gt hmem.1) hs0
    · intro hr
      rcases Finset.mem_sdiff.mp hr with ⟨hrB, hrC⟩
      rw [Set.Finite.mem_toFinset] at hrB hrC
      have hpr : p < r := by
        by_contra hnot
        have hle : r ≤ p := le_of_not_gt hnot
        exact hrC ⟨hle, hrB.2⟩
      let s : ℝ≥0 := r - p
      have hspos : 0 < s := tsub_pos_of_lt hpr
      have hsum : p + s = r := add_tsub_cancel_of_le hpr.le
      have hsu : s ≤ u := by
        have hrle := hrB.1
        rw [← hsum] at hrle
        have hrle' : p + s ≤ p + u := by simpa [add_comm] using hrle
        exact (add_le_add_iff_left p).mp hrle'
      have hmemA : s ∈ bigJumpTimes x (DLoc.shift p f) u := by
        rw [tm_mem_bigJumpTimes_shift_iff hx f p u s]
        refine ⟨hspos, hsu, ?_⟩
        simpa [hsum] using hrB
      exact Finset.mem_image.mpr ⟨s, (Set.Finite.mem_toFinset _).mpr hmemA, hsum⟩
  have hsumA : S1 = ∑ r ∈ D, pathJump f r := by
    calc
      S1 = ∑ s ∈ A, pathJump f (p + s) := by
        apply Finset.sum_congr rfl
        intro s hs
        have hsA : s ∈ bigJumpTimes x (DLoc.shift p f) u := (Set.Finite.mem_toFinset _).mp hs
        have hspos := ((tm_mem_bigJumpTimes_shift_iff hx f p u s).mp hsA).1
        rw [tm_pathJump_shift f p s hspos]
      _ = ∑ r ∈ A.image (fun s => p + s), pathJump f r := by
        rw [Finset.sum_image (fun s₁ _ s₂ _ h => add_left_cancel h)]
      _ = ∑ r ∈ D, pathJump f r := by rw [himg]
  have hdiff : S2 - S3 = ∑ r ∈ D, pathJump f r := by
    have hsumB := Finset.sum_sdiff (f := fun r => pathJump f r) hCsubB
    change (∑ r ∈ B, pathJump f r) - (∑ r ∈ C, pathJump f r) = ∑ r ∈ B \ C, pathJump f r
    rw [← hsumB]
    ring
  rw [hsumA, ← hdiff]
  ring

/-- Left limits of a restricted path. -/
private lemma tm_leftLim_restrict (T : ℝ≥0) (f : DLoc) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    Function.leftLim (DLoc.restrict T f) t =
      Function.leftLim (fun s => DLoc.eval s f) ⟨(t : ℝ), t.2.1⟩ := by
  by_cases ht0 : (t : ℝ) = 0
  · have hbot : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    have hbot' : IsBot (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2
    have hL : Function.leftLim (DLoc.restrict T f) t = DLoc.restrict T f t :=
      leftLim_eq_of_isBot hbot
    have hR : Function.leftLim (fun s => DLoc.eval s f) ⟨(t : ℝ), t.2.1⟩ =
        DLoc.eval ⟨(t : ℝ), t.2.1⟩ f := leftLim_eq_of_isBot hbot'
    rw [hL, hR]
    rfl
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have hne : NeBot (𝓝[<] t) :=
      nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) (T : ℝ))
        ⟨⟨0, le_rfl, T.2⟩, htpos⟩
    let inc : Set.Icc (0 : ℝ) (T : ℝ) → ℝ≥0 := fun u => ⟨(u : ℝ), u.2.1⟩
    have hinc : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
    have hmap : Tendsto inc (𝓝[<] t) (𝓝[<] (inc t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (hinc.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact hu
    have h1 : Tendsto (DLoc.restrict T f) (𝓝[<] t)
        (𝓝 (Function.leftLim (DLoc.restrict T f) t)) :=
      (isCadlag (DLoc.restrict T f)).tendsto_nhdsLT_leftLim t
    have h2 : Tendsto (fun u => DLoc.eval (inc u) f) (𝓝[<] t)
        (𝓝 (Function.leftLim (fun s => DLoc.eval s f) (inc t))) :=
      f.2.tendsto_nhdsLT_leftLim (inc t) |>.comp hmap
    have heh : (fun u : Set.Icc (0 : ℝ) (T : ℝ) => DLoc.restrict T f u)
        =ᶠ[𝓝[<] t] fun u => DLoc.eval (inc u) f :=
      Eventually.of_forall fun u => rfl
    exact tendsto_nhds_unique' hne (h1.congr' heh) h2

/-- On a short interval on which the path has no large jump, the one-sided increments of a càdlàg
path without negative jumps are bounded above by `x` and below by zero, up to an arbitrarily small
error. -/
private lemma tm_exists_local_increment (T : ℝ≥0) (f : DLoc)
    (hno : ∀ r : ℝ≥0, Function.leftLim (fun s => DLoc.eval s f) r ≤ DLoc.eval r f)
    {x η : ℝ} (hx0 : 0 ≤ x) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ≥0, u ≤ v → v ≤ T → (v : ℝ) - (u : ℝ) < δ →
      (∀ r : ℝ≥0, u < r → r ≤ v → pathJump f r ≤ x) →
      DLoc.eval v f - DLoc.eval u f ≤ x + η ∧
        -η ≤ DLoc.eval v f - DLoc.eval u f := by
  let ε : ℝ := η / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  let g : D (T : ℝ) ℝ := DLoc.restrict T f
  obtain ⟨r, t, ht0, htT, hstrict, hosc⟩ :=
    exists_partition_dist_le g T.coe_nonneg hε
  have htmem : ∀ k : Fin (r + 1), 0 ≤ t k ∧ t k ≤ (T : ℝ) := by
    intro k
    constructor
    · rw [← ht0]
      exact hstrict.monotone (Fin.zero_le k)
    · rw [← htT]
      exact hstrict.monotone (Fin.le_last k)
  let ts : Fin (r + 1) → Set.Icc (0 : ℝ) (T : ℝ) := fun k => ⟨t k, htmem k⟩
  by_cases hr : r = 0
  · subst r
    refine ⟨1, by norm_num, ?_⟩
    intro u v huv hvT hδ hjump
    have hT0 : T = 0 := by
      apply Subtype.ext
      change (T : ℝ) = 0
      have hval : t (Fin.last 0) = 0 := by simp [ht0]
      rw [← htT]
      exact hval
    have hu0 : u = 0 := le_antisymm ((huv.trans hvT).trans (le_of_eq hT0)) bot_le
    have hv0 : v = 0 := le_antisymm (hvT.trans (le_of_eq hT0)) bot_le
    subst u; subst v
    simp only [sub_self]
    constructor <;> linarith
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    let gaps : Finset ℝ := Finset.univ.image (fun i : Fin r => t i.succ - t i.castSucc)
    have hgapsne : gaps.Nonempty := by
      refine ⟨t (⟨0, hrpos⟩ : Fin r).succ - t (⟨0, hrpos⟩ : Fin r).castSucc, ?_⟩
      exact Finset.mem_image.mpr ⟨⟨0, hrpos⟩, Finset.mem_univ _, rfl⟩
    let gapmin : ℝ := gaps.min' hgapsne
    have hgapmin_pos : 0 < gapmin := by
      change 0 < gaps.min' hgapsne
      have hmem := Finset.min'_mem gaps hgapsne
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      rw [← hi]
      exact sub_pos.mpr (hstrict i.castSucc_lt_succ)
    let δ : ℝ := gapmin / 2
    have hδpos : 0 < δ := half_pos hgapmin_pos
    have hδlt : δ < gapmin := by dsimp [δ]; linarith
    have hgap_le : ∀ {i j : Fin (r + 1)}, i.val < j.val → gapmin ≤ t j - t i := by
      intro i j hij
      have hir : i.val < r := lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)
      let i' : Fin r := ⟨i.val, hir⟩
      have hmem : t i'.succ - t i'.castSucc ∈ gaps :=
        Finset.mem_image.mpr ⟨i', Finset.mem_univ _, rfl⟩
      have hle1 : gapmin ≤ t i'.succ - t i'.castSucc := Finset.min'_le gaps _ hmem
      have hleij : t i'.succ ≤ t j := by
        apply hstrict.monotone
        show (i.val + 1 : ℕ) ≤ j.val
        omega
      have hsub : t i'.succ - t i'.castSucc ≤ t j - t i'.castSucc :=
        sub_le_sub_right hleij (t i'.castSucc)
      have hi_eq : t i'.castSucc = t i := by exact congrArg t (Fin.ext rfl)
      rw [hi_eq] at hsub
      exact hle1.trans hsub
    refine ⟨δ, hδpos, ?_⟩
    intro u v huv hvT hδcont hjump
    have huT : u ≤ T := huv.trans hvT
    let uI : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(u : ℝ), u.coe_nonneg, by exact_mod_cast huT⟩
    let vI : Set.Icc (0 : ℝ) (T : ℝ) := ⟨(v : ℝ), v.coe_nonneg, by exact_mod_cast hvT⟩
    have hgu : g uI = DLoc.eval u f := rfl
    have hgv : g vI = DLoc.eval v f := rfl
    have hu_eq_v : u = v → DLoc.eval v f - DLoc.eval u f ≤ x + η ∧
        -η ≤ DLoc.eval v f - DLoc.eval u f := by
      intro h
      subst v
      simp only [sub_self]
      constructor <;> linarith
    by_cases huv_eq : u = v
    · exact hu_eq_v huv_eq
    have huv_lt : u < v := lt_of_le_of_ne huv huv_eq
    have hδ_gap : (v : ℝ) - (u : ℝ) < gapmin := by
      have hδR : (v : ℝ) - (u : ℝ) < δ := by
        have hc : ((v - u : ℝ≥0) : ℝ) < δ := by exact_mod_cast hδcont
        rwa [NNReal.coe_sub huv] at hc
      linarith
    by_cases hcross : ∃ k : Fin (r + 1), (u : ℝ) < t k ∧ t k ≤ (v : ℝ)
    · rcases hcross with ⟨k, huk, hkv⟩
      have hkpos : 0 < k.val := by
        by_contra hnot
        have hk0 : k.val = 0 := Nat.eq_zero_of_not_pos hnot
        have htk0 : t k = 0 := by
          have hk_eq : k = 0 := Fin.ext hk0
          rw [hk_eq, ht0]
        linarith [u.coe_nonneg]
      let i : Fin r := ⟨k.val - 1, by omega⟩
      have hisucc : i.succ = k := Fin.ext (by dsimp [i]; omega)
      have hik_lt : t i.castSucc < t k := by
        rw [← hisucc]
        exact hstrict i.castSucc_lt_succ
      have hu_block : t i.castSucc ≤ (u : ℝ) := by
        by_contra hnot
        have hult : (u : ℝ) < t i.castSucc := lt_of_not_ge hnot
        have hgap := hgap_le (i := i.castSucc) (j := k) (by
          dsimp [i]; show k.val - 1 < k.val; omega)
        have hvu_gt : t k - t i.castSucc < (v : ℝ) - (u : ℝ) := by linarith
        linarith
      have huk_of : t i.castSucc ≤ ts k := by
        change t i.castSucc ≤ t k
        exact hik_lt.le
      have huI_lt_k : uI < ts k := by
        apply Subtype.coe_lt_coe.mpr
        change (u : ℝ) < t k
        exact huk
      have hleft_dist : dist (g uI) (Function.leftLim g (ts k)) ≤ ε := by
        have hne : NeBot (𝓝[<] (ts k)) :=
          nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) (T : ℝ)) ⟨uI, huI_lt_k⟩
        have htend : Tendsto (fun s : Set.Icc (0 : ℝ) (T : ℝ) => dist (g uI) (g s))
            (𝓝[<] (ts k)) (𝓝 (dist (g uI) (Function.leftLim g (ts k)))) :=
          tendsto_const_nhds.dist (g.2.tendsto_nhdsLT_leftLim (ts k))
        refine le_of_tendsto htend ?_
        have hIoi : Set.Ioi (ts (i.castSucc)) ∈ 𝓝 (ts k) :=
          Ioi_mem_nhds (show ts (i.castSucc) < ts k from hik_lt)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hIoi] with s hsk hsi
        have hsucc_eq : ts i.succ = ts k := congrArg ts hisucc
        have hui_mem : ts i.castSucc ≤ uI := by
          apply Subtype.coe_le_coe.mpr
          exact hu_block
        have hs_mem : ts i.castSucc ≤ s := by
          apply Subtype.coe_le_coe.mpr
          exact le_of_lt hsi
        have huI_lt_succ : uI < ts i.succ := by
          rw [hsucc_eq]
          exact huI_lt_k
        have hs_lt_succ : s < ts i.succ := by
          rw [hsucc_eq]
          exact hsk
        exact hosc i uI s hui_mem huI_lt_succ hs_mem hs_lt_succ
      let rk : ℝ≥0 := ⟨(ts k : ℝ), (ts k).2.1⟩
      have htk_pos : 0 < (ts k : ℝ) := by
        have : (0 : ℝ) ≤ (u : ℝ) := u.coe_nonneg
        linarith
      have hleft_restrict : Function.leftLim g (ts k) =
          Function.leftLim (fun s => DLoc.eval s f) rk := by
        simpa [g, ts, rk] using tm_leftLim_restrict T f (ts k)
      have hleft_abs : |Function.leftLim (fun s => DLoc.eval s f) rk - DLoc.eval u f| ≤ ε := by
        have hd := hleft_dist
        rw [hleft_restrict, hgu, Real.dist_eq] at hd
        simpa [abs_sub_comm] using hd
      have hleft_bounds : -ε ≤ Function.leftLim (fun s => DLoc.eval s f) rk - DLoc.eval u f ∧
          Function.leftLim (fun s => DLoc.eval s f) rk - DLoc.eval u f ≤ ε := abs_le.mp hleft_abs
      have htk_le_v : rk ≤ v := by
        apply NNReal.coe_le_coe.mp
        exact hkv
      have huk_rk : u < rk := by
        apply NNReal.coe_lt_coe.mpr
        exact huk
      have hjump_le : pathJump f rk ≤ x := hjump rk huk_rk htk_le_v
      have hleft_le_eval : Function.leftLim (fun s => DLoc.eval s f) rk ≤ DLoc.eval rk f :=
        hno rk
      have htk_diff_bounds :
          DLoc.eval rk f - DLoc.eval u f ≤ x + ε ∧
            -ε ≤ DLoc.eval rk f - DLoc.eval u f := by
        have hval_eq : DLoc.eval rk f = DLoc.eval (⟨(ts k : ℝ), (ts k).2.1⟩ : ℝ≥0) f := rfl
        have hjump_eq : pathJump f rk =
            DLoc.eval rk f - Function.leftLim (fun s => DLoc.eval s f) rk := rfl
        constructor <;> linarith
      have hright_bounds : -ε ≤ DLoc.eval v f - DLoc.eval rk f ∧
          DLoc.eval v f - DLoc.eval rk f ≤ ε := by
        by_cases hveq : (v : ℝ) = t k
        · have hv_eq_rk : DLoc.eval v f = DLoc.eval rk f := by
            apply congrArg (fun z : ℝ≥0 => DLoc.eval z f)
            apply Subtype.ext
            exact hveq
          rw [hv_eq_rk, sub_self]
          constructor <;> linarith
        · have htk_lt_v : t k < (v : ℝ) := lt_of_le_of_ne hkv (Ne.symm hveq)
          have hkr : k.val < r := by
            by_contra hnot
            have hkval : k.val = r := by omega
            have hk_eq : k = Fin.last r := Fin.ext hkval
            have : (v : ℝ) ≤ T := by exact_mod_cast hvT
            have hT_eq : T = t k := by rw [← htT, hk_eq]
            linarith
          let k' : Fin r := ⟨k.val, hkr⟩
          have hk'_cast : k'.castSucc = k := Fin.ext rfl
          have hv_lt_next : (v : ℝ) < t k'.succ := by
            by_contra hnot
            have hvge : t k'.succ ≤ (v : ℝ) := le_of_not_gt hnot
            have hgap := hgap_le (i := k) (j := k'.succ) (by
              dsimp [k']; show k.val < k.val + 1; omega)
            have hgt : t k'.succ - t k < (v : ℝ) - (u : ℝ) := by
              have : (u : ℝ) < t k := huk
              linarith
            linarith
          have htk_le_v_sub : ts k ≤ vI := by
            apply Subtype.coe_le_coe.mpr
            exact hkv
          have hvI_lt_next : vI < ts k'.succ := by
            apply Subtype.coe_lt_coe.mpr
            exact hv_lt_next
          have htkI_lt_next : ts k < ts k'.succ := by
            have : ts k'.castSucc = ts k := by rw [hk'_cast]
            rw [← this]
            exact hstrict k'.castSucc_lt_succ
          have hvI_ge_cast : ts k'.castSucc ≤ vI := by
            rw [hk'_cast]; exact htk_le_v_sub
          have hdist_right : dist (g vI) (g (ts k)) ≤ ε := by
            have htsk_eq : ts k = ts k'.castSucc := by rw [hk'_cast]
            -- apply oscillation on block k' to vI and ts k
            have htsk_coe : (ts k : ℝ) = t k'.castSucc := by
              simpa [ts] using congrArg Subtype.val htsk_eq
            exact hosc k' vI (ts k) hvI_ge_cast hvI_lt_next
              (le_of_eq htsk_coe.symm)
              (by
                have hreal : (ts k : ℝ) < (ts k'.succ : ℝ) := Subtype.coe_lt_coe.mp htkI_lt_next
                simpa [ts] using hreal)
          have hdist_right' : |DLoc.eval v f - DLoc.eval rk f| ≤ ε := by
            have hd := hdist_right
            rw [hgv] at hd
            have htsk_val : g (ts k) = DLoc.eval rk f := rfl
            rw [htsk_val, Real.dist_eq] at hd
            exact hd
          exact abs_le.mp hdist_right'
      have h2eps : 2 * ε ≤ η := by dsimp [ε]; linarith
      constructor <;> linarith [h2eps]
    · -- no partition point lies in `(u, v]`
      have hv_lt_T : (v : ℝ) < (T : ℝ) := by
        by_contra hnot
        have hvT' : (T : ℝ) ≤ (v : ℝ) := le_of_not_gt hnot
        have hvT_eq : (v : ℝ) = (T : ℝ) := le_antisymm (by exact_mod_cast hvT) hvT'
        have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv_lt
        have hmem : (u : ℝ) < t (Fin.last r) ∧ t (Fin.last r) ≤ (v : ℝ) := by
          rw [htT, hvT_eq]
          exact ⟨by linarith, le_rfl⟩
        exact hcross ⟨Fin.last r, hmem⟩
      let S : Finset (Fin (r + 1)) := Finset.univ.filter (fun k => (v : ℝ) < t k)
      have hSne : S.Nonempty := by
        refine ⟨Fin.last r, ?_⟩
        simp [S, htT, hv_lt_T]
      let kmax : Fin (r + 1) := S.min' hSne
      have hkmin : ∀ k : Fin (r + 1), (v : ℝ) < t k → kmax ≤ k := by
        intro k hk
        exact Finset.min'_le S k (by simp [S, hk])
      have hk_gt_v : (v : ℝ) < t kmax := by
        have hmem := Finset.min'_mem S hSne
        simpa [S] using hmem
      have hkpos : 0 < kmax.val := by
        by_contra hnot
        have hk0 : kmax.val = 0 := Nat.eq_zero_of_not_pos hnot
        have hk_eq : kmax = 0 := Fin.ext hk0
        have : t kmax = 0 := by rw [hk_eq, ht0]
        linarith [v.coe_nonneg]
      let i : Fin r := ⟨kmax.val - 1, by omega⟩
      have hisucc : i.succ = kmax := Fin.ext (by dsimp [i]; omega)
      have hle_v_i : t i.castSucc ≤ (v : ℝ) := by
        have hlt : i.castSucc < kmax := by
          rw [← hisucc]; exact i.castSucc_lt_succ
        by_contra hnot
        have hvlt : (v : ℝ) < t i.castSucc := lt_of_not_ge hnot
        have hle := hkmin i.castSucc hvlt
        have hval_le : kmax.val ≤ i.castSucc.val := hle
        dsimp [i] at hval_le
        omega
      have hu_block : t i.castSucc ≤ (u : ℝ) := by
        by_contra hnot
        have hult : (u : ℝ) < t i.castSucc := lt_of_not_ge hnot
        have hmemcross : (u : ℝ) < t i.castSucc ∧ t i.castSucc ≤ (v : ℝ) :=
          ⟨hult, hle_v_i⟩
        exact hcross ⟨i.castSucc, hmemcross⟩
      have huI_mem : ts i.castSucc ≤ uI := by
        apply Subtype.coe_le_coe.mpr; exact hu_block
      have hvI_mem : ts i.castSucc ≤ vI := by
        apply Subtype.coe_le_coe.mpr; exact hle_v_i
      have hv_lt_succ : (v : ℝ) < t i.succ := by
        rw [hisucc]; exact hk_gt_v
      have huI_lt_succ : uI < ts i.succ := by
        change (uI : ℝ) < (ts i.succ : ℝ)
        have huvR : (u : ℝ) < (v : ℝ) := by exact_mod_cast huv_lt
        exact lt_trans huvR (by simpa [ts] using hv_lt_succ)
      have hvI_lt_succ : vI < ts i.succ := by
        change (vI : ℝ) < (ts i.succ : ℝ)
        simpa [ts] using hv_lt_succ
      have hdist := hosc i uI vI huI_mem huI_lt_succ hvI_mem hvI_lt_succ
      have hdist' : |DLoc.eval v f - DLoc.eval u f| ≤ ε := by
        rw [hgu, hgv, Real.dist_eq] at hdist
        simpa [abs_sub_comm] using hdist
      have hb := abs_le.mp hdist'
      have hxeta : ε ≤ x + η := by dsimp [ε]; linarith
      have heta : ε ≤ η := by dsimp [ε]; linarith
      constructor
      · linarith [hb.2, hxeta]
      · linarith [hb.1, heta]

/-- On a short interval containing at most one large jump, the path with its large jumps removed
does not increase by much. -/
private lemma tm_removeJumps_cell_bound {T : ℝ≥0} (f : DLoc)
    {x η : ℝ} (hx : 0 < x) (hη : 0 < η) {δloc : ℝ}
    (hloc : ∀ u v : ℝ≥0, u ≤ v → v ≤ T → (v : ℝ) - (u : ℝ) < δloc →
      (∀ r : ℝ≥0, u < r → r ≤ v → pathJump f r ≤ x) →
      DLoc.eval v f - DLoc.eval u f ≤ x + η / 2 ∧
        -(η / 2) ≤ DLoc.eval v f - DLoc.eval u f)
    {a b : ℝ≥0} (hab : a ≤ b) (hbt : b ≤ T)
    (hlen : (b : ℝ) - (a : ℝ) < δloc)
    (hspace : ∀ s ∈ bigJumpTimes x f T, ∀ r ∈ bigJumpTimes x f T,
      a < s → s ≤ b → a < r → r ≤ b → s = r) :
    removeJumps x f b - removeJumps x f a ≤ 2 * x + η ∧
      -η ≤ removeJumps x f b - removeJumps x f a := by
  classical
  have hdiff_shift : removeJumps x (DLoc.shift a f) (b - a) =
      removeJumps x f b - removeJumps x f a := by
    have hshift := tm_removeJumps_shift hx f a (b - a)
    have hsum : a + (b - a) = b := add_tsub_cancel_of_le hab
    simpa [hsum] using hshift
  rw [← hdiff_shift]
  let S := bigJumpTimes x f T
  let Sb := bigJumpTimes x f b
  let J := (tm_bigJumpTimes_finite hx (DLoc.shift a f) (b - a)).toFinset
  have hmemJ : ∀ s : ℝ≥0, s ∈ J ↔
      0 < s ∧ s ≤ b - a ∧ a + s ∈ Sb := by
    intro s
    rw [Set.Finite.mem_toFinset]
    simpa [Sb, add_tsub_cancel_of_le hab] using
      tm_mem_bigJumpTimes_shift_iff hx f a (b - a) s
  have hJuniq : ∀ s ∈ J, ∀ r ∈ J, s = r := by
    intro s hs r hr
    have hs' := (hmemJ s).mp hs
    have hr' := (hmemJ r).mp hr
    have hsa_le : a + s ≤ b := by
      have h : a + s ≤ a + (b - a) := (add_le_add_iff_left a).mpr hs'.2.1
      simpa [add_tsub_cancel_of_le hab] using h
    have hra_le : a + r ≤ b := by
      have h : a + r ≤ a + (b - a) := (add_le_add_iff_left a).mpr hr'.2.1
      simpa [add_tsub_cancel_of_le hab] using h
    have hsS : a + s ∈ S := ⟨hs'.2.2.1.trans hbt, hs'.2.2.2⟩
    have hrS : a + r ∈ S := ⟨hr'.2.2.1.trans hbt, hr'.2.2.2⟩
    have hsame : a + s = a + r := hspace (a + s) hsS (a + r) hrS
      (by simpa using add_lt_add_left hs'.1 a) hsa_le
      (by simpa using add_lt_add_left hr'.1 a) hra_le
    exact add_left_cancel hsame
  by_cases hJempty : J = ∅
  · have hsum0 : (∑ᶠ s ∈ bigJumpTimes x (DLoc.shift a f) (b - a),
        pathJump (DLoc.shift a f) s) = 0 := by
      rw [tm_jumpSum_eq_sum hx]
      simp [J, hJempty]
    have hYeq : removeJumps x (DLoc.shift a f) (b - a) = DLoc.eval b f - DLoc.eval a f := by
      unfold removeJumps
      rw [hsum0, sub_zero]
      change DLoc.eval (a + (b - a)) f - DLoc.eval a f = DLoc.eval b f - DLoc.eval a f
      rw [add_tsub_cancel_of_le hab]
    rw [hYeq]
    have hno_large : ∀ r : ℝ≥0, a < r → r ≤ b → pathJump f r ≤ x := by
      intro r har hrb
      by_contra hnot
      have hgt : x < pathJump f r := lt_of_not_ge hnot
      have hrS : r ∈ S := ⟨hrb.trans hbt, hgt⟩
      let s : ℝ≥0 := r - a
      have hspos : 0 < s := tsub_pos_of_lt har
      have hsum : a + s = r := add_tsub_cancel_of_le har.le
      have hsle : s ≤ b - a := by
        have hrle : r ≤ a + (b - a) := by
          simpa [add_tsub_cancel_of_le hab] using hrb
        rw [← hsum] at hrle
        exact (add_le_add_iff_left a).mp (by simpa using hrle)
      have hsb : a + s ∈ Sb := by
        refine ⟨?_, ?_⟩
        · rw [hsum]; exact hrb
        · rw [hsum]; exact hgt
      have hsJ : s ∈ J := (hmemJ s).mpr ⟨hspos, hsle, hsb⟩
      simp [hJempty] at hsJ
    have hlocab := hloc a b hab hbt hlen hno_large
    constructor
    · linarith [hlocab.1]
    · linarith [hlocab.2, hη]
  · obtain ⟨s0, hs0⟩ := Finset.nonempty_iff_ne_empty.mpr hJempty
    have hJsing : J = {s0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      exact ⟨hs0, fun s hs => hJuniq s hs s0 hs0⟩
    have hs0' := (hmemJ s0).mp hs0
    let j : ℝ≥0 := a + s0
    have hjbS : j ∈ Sb := hs0'.2.2
    have hjS : j ∈ S := ⟨hjbS.1.trans hbt, hjbS.2⟩
    have hspos : 0 < s0 := hs0'.1
    have hja : a < j := by simpa [j] using add_lt_add_left hspos a
    have hjb : j ≤ b := by
      have h : a + s0 ≤ a + (b - a) := (add_le_add_iff_left a).mpr hs0'.2.1
      simpa [j, add_tsub_cancel_of_le hab] using h
    have hsumJ : (∑ᶠ s ∈ bigJumpTimes x (DLoc.shift a f) (b - a),
        pathJump (DLoc.shift a f) s) = pathJump f j := by
      rw [tm_jumpSum_eq_sum hx]
      change (∑ s ∈ J, pathJump (DLoc.shift a f) s) = pathJump f j
      rw [hJsing, Finset.sum_singleton, tm_pathJump_shift f a s0 hspos]
    have heval : DLoc.eval (b - a) (DLoc.shift a f) =
        DLoc.eval b f - DLoc.eval a f := by
      change DLoc.eval (a + (b - a)) f - DLoc.eval a f = DLoc.eval b f - DLoc.eval a f
      rw [add_tsub_cancel_of_le hab]
    have hYeq : removeJumps x (DLoc.shift a f) (b - a) =
        DLoc.eval b f - DLoc.eval a f - pathJump f j := by
      unfold removeJumps
      rw [hsumJ, heval]
    rw [hYeq]
    have hfirst : -η / 2 ≤ Function.leftLim (fun s => DLoc.eval s f) j - DLoc.eval a f ∧
        Function.leftLim (fun s => DLoc.eval s f) j - DLoc.eval a f ≤ x + η / 2 := by
      have hne : NeBot (𝓝[<] j) :=
        nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨a, hja⟩
      have htend : Tendsto (fun w : ℝ≥0 => DLoc.eval w f - DLoc.eval a f) (𝓝[<] j)
          (𝓝 (Function.leftLim (fun s => DLoc.eval s f) j - DLoc.eval a f)) :=
        (f.2.tendsto_nhdsLT_leftLim j).sub_const (DLoc.eval a f)
      have hev : ∀ᶠ w : ℝ≥0 in 𝓝[<] j,
          -η / 2 ≤ DLoc.eval w f - DLoc.eval a f ∧
            DLoc.eval w f - DLoc.eval a f ≤ x + η / 2 := by
        have hIoi : Set.Ioi a ∈ 𝓝 j := Ioi_mem_nhds hja
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hIoi] with w hwj hwa
        have hw_lt_b : w < b := lt_of_lt_of_le hwj hjb
        have hwleT : w ≤ T := hw_lt_b.le.trans hbt
        have hlenw : (w : ℝ) - (a : ℝ) < δloc := by
          have hwbR : (w : ℝ) < (b : ℝ) := by exact_mod_cast hw_lt_b
          linarith
        have hno_large : ∀ r : ℝ≥0, a < r → r ≤ w → pathJump f r ≤ x := by
          intro r har hrw
          by_contra hnot
          have hgt : x < pathJump f r := lt_of_not_ge hnot
          have hrS : r ∈ S := ⟨hrw.trans (hw_lt_b.le.trans hbt), hgt⟩
          have hsame : r = j := hspace r hrS j hjS har (hrw.trans hw_lt_b.le) hja hjb
          have hrj : r < j := lt_of_le_of_lt hrw hwj
          exact (ne_of_lt hrj) hsame
        have hbnd := hloc a w hwa.le hwleT hlenw hno_large
        refine ⟨by linarith [hbnd.2], hbnd.1⟩
      exact ⟨ge_of_tendsto htend (Eventually.mono hev fun _ h => h.1),
        le_of_tendsto htend (Eventually.mono hev fun _ h => h.2)⟩
    have hsecond : -η / 2 ≤ DLoc.eval b f - DLoc.eval j f ∧
        DLoc.eval b f - DLoc.eval j f ≤ x + η / 2 := by
      have hlen2 : (b : ℝ) - (j : ℝ) < δloc := by
        have hjR : (a : ℝ) ≤ (j : ℝ) := by exact_mod_cast hja.le
        linarith
      have hno_large : ∀ r : ℝ≥0, j < r → r ≤ b → pathJump f r ≤ x := by
        intro r hjr hrb
        by_contra hnot
        have hgt : x < pathJump f r := lt_of_not_ge hnot
        have hrS : r ∈ S := ⟨hrb.trans hbt, hgt⟩
        have hsame : r = j := hspace r hrS j hjS (hja.trans hjr) hrb hja hjb
        exact (ne_of_gt hjr) hsame
      have hbnd := hloc j b hjb hbt hlen2 hno_large
      refine ⟨by linarith [hbnd.2], hbnd.1⟩
    rw [pathJump]
    constructor
    · linarith [hfirst.2, hsecond.2]
    · linarith [hfirst.1, hsecond.1]

/-- The event that the path exceeds `c` in absolute value before time `u`. -/
private def tmBlockBad (c : ℝ) (u : ℝ≥0) : Set DLoc :=
  {f | ∃ v ≤ u, c < |DLoc.eval v f|}

/-- The first grid horizon at which a block is bad. -/
private def tmFirstBad (c : ℝ) (δ : ℝ≥0) (j : ℕ) : Set DLoc :=
  {f | f ∈ tmBlockBad c (j • δ) ∧ ∀ k < j, f ∉ tmBlockBad c (k • δ)}

/-- Greedy decomposition of the grid into bad blocks. -/
private def tmHasBlocks (c : ℝ) (δ : ℝ≥0) : ℕ → ℕ → DLoc → Prop
  | 0, _, _ => True
  | _ + 1, 0, _ => False
  | n + 1, r + 1, f =>
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ r + 1 ∧
        f ∈ tmFirstBad c δ j ∧
        tmHasBlocks c δ n (r + 1 - j) (DLoc.shift (j • δ) f)

private lemma tm_eval_measurable_rawFiltration {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[DLoc.rawFiltration t] (DLoc.eval s) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (DLoc.eval s) inferInstance ≤
    ⨆ r ≤ t, MeasurableSpace.comap (DLoc.eval r) inferInstance
  exact le_iSup_of_le s (le_iSup_of_le hst le_rfl)

/-- The block-bad set is measurable. -/
private lemma tmBlockBad_measurableSet (c : ℝ) (u : ℝ≥0) :
    MeasurableSet (tmBlockBad c u) := by
  classical
  let Q := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < (u : ℝ)}
  let E : Set DLoc :=
    (⋃ q : Q, {f | c < |DLoc.eval (Real.toNNReal q.1) f|}) ∪
      {f | c < |DLoc.eval u f|}
  have hEeq : tmBlockBad c u = E := by
    ext f
    constructor
    · rintro ⟨v, hv, hgt⟩
      rcases hv.eq_or_lt with rfl | hvlt
      · exact Or.inr hgt
      · have hcont : ContinuousWithinAt (fun s : ℝ≥0 => |DLoc.eval s f|) (Set.Ioi v) v :=
          continuous_abs.continuousAt.comp_continuousWithinAt (f.2.isRightContinuous v)
        have hdiff : 0 < |DLoc.eval v f| - c := by linarith
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont (|DLoc.eval v f| - c) hdiff
        have hmin : (v : ℝ) < min (u : ℝ) ((v : ℝ) + δ) := by
          exact lt_min (by exact_mod_cast hvlt) (by linarith)
        obtain ⟨q, hvq, hqmin⟩ := exists_rat_btwn hmin
        have hq_nonneg : 0 ≤ (q : ℝ) := v.coe_nonneg.trans hvq.le
        have hq_lt_u : (q : ℝ) < (u : ℝ) := lt_of_lt_of_le hqmin (min_le_left _ _)
        have hq_lt_vδ : (q : ℝ) < (v : ℝ) + δ :=
          hqmin.trans_le (min_le_right _ _)
        have hdist : dist (Real.toNNReal q) v < δ := by
          rw [NNReal.dist_eq]
          have hqnn : (Real.toNNReal q : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq_nonneg
          have hvq' : (v : ℝ) < (q : ℝ) := hvq
          rw [hqnn, abs_of_nonneg (by linarith)]
          linarith
        have hs_mem : Real.toNNReal q ∈ Set.Ioi v := by
          rw [Set.mem_Ioi, ← NNReal.coe_lt_coe]
          simpa [Real.coe_toNNReal _ hq_nonneg] using hvq
        have hval := hball hs_mem hdist
        rw [Real.dist_eq] at hval
        have hval' := abs_lt.mp hval
        have hgtq : c < |DLoc.eval (Real.toNNReal q) f| := by linarith [hval'.1]
        exact Or.inl (Set.mem_iUnion.mpr ⟨⟨q, ⟨hq_nonneg, hq_lt_u⟩⟩, hgtq⟩)
    · intro hf
      rcases hf with hq | hu
      · rcases Set.mem_iUnion.mp hq with ⟨q, hgt⟩
        refine ⟨Real.toNNReal q.1, ?_, hgt⟩
        have hnonneg : (0 : ℝ) ≤ (q.1 : ℝ) := q.2.1
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnonneg]
        exact q.2.2.le
      · exact ⟨u, le_rfl, hu⟩
  rw [hEeq]
  apply MeasurableSet.union
  · apply MeasurableSet.iUnion
    intro q
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (DLoc.measurable_eval (Real.toNNReal q.1)))
  · exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (DLoc.measurable_eval u))

/-- The block-bad set is measurable with respect to the raw filtration at time `u`. -/
private lemma tmBlockBad_measurable_rawFiltration (c : ℝ) (u : ℝ≥0) :
    MeasurableSet[DLoc.rawFiltration u] (tmBlockBad c u) := by
  classical
  let Q := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < (u : ℝ)}
  let E : Set DLoc :=
    (⋃ q : Q, {f | c < |DLoc.eval (Real.toNNReal q.1) f|}) ∪
      {f | c < |DLoc.eval u f|}
  have hEeq : tmBlockBad c u = E := by
    ext f
    constructor
    · rintro ⟨v, hv, hgt⟩
      rcases hv.eq_or_lt with rfl | hvlt
      · exact Or.inr hgt
      · have hcont : ContinuousWithinAt (fun s : ℝ≥0 => |DLoc.eval s f|) (Set.Ioi v) v :=
          continuous_abs.continuousAt.comp_continuousWithinAt (f.2.isRightContinuous v)
        have hdiff : 0 < |DLoc.eval v f| - c := by linarith
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont (|DLoc.eval v f| - c) hdiff
        have hmin : (v : ℝ) < min (u : ℝ) ((v : ℝ) + δ) := by
          exact lt_min (by exact_mod_cast hvlt) (by linarith)
        obtain ⟨q, hvq, hqmin⟩ := exists_rat_btwn hmin
        have hq_nonneg : 0 ≤ (q : ℝ) := v.coe_nonneg.trans hvq.le
        have hq_lt_u : (q : ℝ) < (u : ℝ) := lt_of_lt_of_le hqmin (min_le_left _ _)
        have hq_lt_vδ : (q : ℝ) < (v : ℝ) + δ :=
          hqmin.trans_le (min_le_right _ _)
        have hdist : dist (Real.toNNReal q) v < δ := by
          rw [NNReal.dist_eq]
          have hqnn : (Real.toNNReal q : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq_nonneg
          rw [hqnn, abs_of_nonneg (by linarith)]
          linarith
        have hs_mem : Real.toNNReal q ∈ Set.Ioi v := by
          rw [Set.mem_Ioi, ← NNReal.coe_lt_coe]
          simpa [Real.coe_toNNReal _ hq_nonneg] using hvq
        have hval := hball hs_mem hdist
        rw [Real.dist_eq] at hval
        have hval' := abs_lt.mp hval
        have hgtq : c < |DLoc.eval (Real.toNNReal q) f| := by linarith [hval'.1]
        exact Or.inl (Set.mem_iUnion.mpr ⟨⟨q, ⟨hq_nonneg, hq_lt_u⟩⟩, hgtq⟩)
    · intro hf
      rcases hf with hq | hu
      · rcases Set.mem_iUnion.mp hq with ⟨q, hgt⟩
        refine ⟨Real.toNNReal q.1, ?_, hgt⟩
        have hnonneg : (0 : ℝ) ≤ (q.1 : ℝ) := q.2.1
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnonneg]
        exact q.2.2.le
      · exact ⟨u, le_rfl, hu⟩
  rw [hEeq]
  apply MeasurableSet.union
  · apply MeasurableSet.iUnion
    intro q
    have hq_le : Real.toNNReal q.1 ≤ u := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ q.2.1]
      exact q.2.2.le
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (tm_eval_measurable_rawFiltration hq_le))
  · exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (tm_eval_measurable_rawFiltration le_rfl))

/-- The first-bad sets are measurable. -/
private lemma tmFirstBad_measurableSet (c : ℝ) (δ : ℝ≥0) (j : ℕ) :
    MeasurableSet (tmFirstBad c δ j) := by
  have hset : tmFirstBad c δ j =
      tmBlockBad c (j • δ) ∩ ⋂ k : ℕ, {f | k < j → f ∉ tmBlockBad c (k • δ)} := by
    ext f
    simp only [tmFirstBad, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hset]
  apply MeasurableSet.inter (tmBlockBad_measurableSet _ _)
  apply MeasurableSet.iInter
  intro k
  by_cases hkj : k < j
  · have hsetk : {f : DLoc | k < j → f ∉ tmBlockBad c (k • δ)} =
        (tmBlockBad c (k • δ))ᶜ := by
      ext f; simp [hkj]
    rw [hsetk]
    exact (tmBlockBad_measurableSet c (k • δ)).compl
  · have : {f : DLoc | k < j → f ∉ tmBlockBad c (k • δ)} = Set.univ := by
      ext f; simp [hkj]
    rw [this]
    exact MeasurableSet.univ

/-- The first-bad sets are measurable with respect to the raw filtration at the stopping index. -/
private lemma tmFirstBad_measurable_rawFiltration (c : ℝ) (δ : ℝ≥0) (j : ℕ) :
    MeasurableSet[DLoc.rawFiltration (j • δ)] (tmFirstBad c δ j) := by
  have hset : tmFirstBad c δ j =
      tmBlockBad c (j • δ) ∩ ⋂ k : ℕ, {f | k < j → f ∉ tmBlockBad c (k • δ)} := by
    ext f
    simp only [tmFirstBad, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hset]
  apply MeasurableSet.inter (tmBlockBad_measurable_rawFiltration _ _)
  apply MeasurableSet.iInter
  intro k
  by_cases hkj : k < j
  · have hle : k • δ ≤ j • δ := nsmul_le_nsmul_left δ.coe_nonneg hkj.le
    have hmeas := (DLoc.rawFiltration.mono hle) _ (tmBlockBad_measurable_rawFiltration c (k • δ))
    have hsetk : {f : DLoc | k < j → f ∉ tmBlockBad c (k • δ)} =
        (tmBlockBad c (k • δ))ᶜ := by
      ext f; simp [hkj]
    rw [hsetk]
    exact hmeas.compl
  · have : {f : DLoc | k < j → f ∉ tmBlockBad c (k • δ)} = Set.univ := by
      ext f; simp [hkj]
    rw [this]
    exact MeasurableSet.univ

/-- `tmHasBlocks` defines measurable sets of paths. -/
private lemma tmHasBlocks_measurableSet (c : ℝ) (δ : ℝ≥0) :
    ∀ n r : ℕ, MeasurableSet {f : DLoc | tmHasBlocks c δ n r f}
  | 0, _ => by simp [tmHasBlocks]
  | n + 1, 0 => by
      have : {f : DLoc | tmHasBlocks c δ (n + 1) 0 f} = ∅ := by
        ext f; simp [tmHasBlocks]
      rw [this]
      exact MeasurableSet.empty
  | n + 1, r + 1 => by
      have hset : {f : DLoc | tmHasBlocks c δ (n + 1) (r + 1) f} =
          ⋃ j ∈ (Finset.Icc 1 (r + 1) : Finset ℕ),
            (tmFirstBad c δ j ∩
              (fun f : DLoc => DLoc.shift (j • δ) f) ⁻¹'
                {f : DLoc | tmHasBlocks c δ n (r + 1 - j) f}) := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          Finset.mem_Icc, tmHasBlocks]
        constructor
        · rintro ⟨j, h1, h2, hfirst, hrest⟩
          exact ⟨j, ⟨h1, h2⟩, hfirst, hrest⟩
        · rintro ⟨j, ⟨h1, h2⟩, hfirst, hrest⟩
          exact ⟨j, h1, h2, hfirst, hrest⟩
      rw [hset]
      refine MeasurableSet.biUnion (Finset.countable_toSet _) ?_
      intro j hj
      refine MeasurableSet.inter (tmFirstBad_measurableSet c δ j) ?_
      have hshift : Measurable (fun f : DLoc => DLoc.shift (j • δ) f) :=
        DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id)
      exact (tmHasBlocks_measurableSet c δ n (r + 1 - j)).preimage hshift

/-- The probability of seeing at least `n` greedy bad blocks is bounded by the `n`-th power of
the one-block bound. -/
private lemma tm_prob_hasBlocks_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple}
    {C0 Hc c : ℝ} (hC0 : 0 ≤ C0) (hHc : 0 ≤ Hc) (_hc : 0 < c)
    (hone : ∀ {Y : Ω → DLoc}, IsLevyProcess T Y P → ∀ u : ℝ≥0,
      P {ω | Y ω ∈ tmBlockBad c u} ≤ ENNReal.ofReal (C0 * (u : ℝ) * Hc))
    (δ : ℝ≥0) :
    ∀ n r : ℕ, ∀ {X : Ω → DLoc}, IsLevyProcess T X P →
      P {ω | tmHasBlocks c δ n r (X ω)} ≤
        (ENNReal.ofReal (C0 * Hc * ((r • δ : ℝ≥0) : ℝ))) ^ n := by
  intro n
  induction n with
  | zero =>
      intro r X hX
      have hset : {ω | tmHasBlocks c δ 0 r (X ω)} = Set.univ := by
        ext ω; simp [tmHasBlocks]
      rw [hset]
      simp
  | succ n ih =>
      intro r X hX
      cases r with
      | zero =>
          have hset : {ω | tmHasBlocks c δ (n + 1) 0 (X ω)} = ∅ := by
            ext ω; simp [tmHasBlocks]
          rw [hset]
          simp
      | succ r =>
          let Jset : Finset ℕ := Finset.Icc 1 (r + 1)
          let FA : ℕ → Set Ω := fun j => {ω | X ω ∈ tmFirstBad c δ j}
          let Fut : ℕ → Set Ω := fun j =>
            {ω | tmHasBlocks c δ n (r + 1 - j) (DLoc.shift (j • δ) (X ω))}
          have hEeq : {ω | tmHasBlocks c δ (n + 1) (r + 1) (X ω)} =
              ⋃ j ∈ Jset, (FA j ∩ Fut j) := by
            ext ω
            simp only [Set.mem_ofPred_eq]
            constructor
            · intro h
              rw [tmHasBlocks] at h
              rcases h with ⟨j, h1, h2, hf, hr⟩
              refine Set.mem_iUnion₂.mpr ⟨j, (Finset.mem_Icc.mpr ⟨h1, h2⟩), ?_⟩
              exact ⟨hf, hr⟩
            · intro h
              rcases Set.mem_iUnion₂.mp h with ⟨j, hj, hE⟩
              have hmem := Finset.mem_Icc.mp hj
              rcases hE with ⟨hf, hr⟩
              rw [tmHasBlocks]
              exact ⟨j, hmem.1, hmem.2, hf, hr⟩
          have hmeasFA : ∀ j : ℕ, MeasurableSet (FA j) := by
            intro j
            exact (tmFirstBad_measurableSet c δ j).preimage hX.measurable
          have hmeasFut : ∀ j : ℕ, MeasurableSet (Fut j) := by
            intro j
            have hshift : Measurable (fun ω : Ω => DLoc.shift (j • δ) (X ω)) :=
              (DLoc.measurable_shift.comp (measurable_const.prodMk measurable_id)).comp
                hX.measurable
            exact (tmHasBlocks_measurableSet c δ n (r + 1 - j)).preimage hshift
          let Atot : ENNReal :=
            ENNReal.ofReal (C0 * Hc * (((r + 1) • δ : ℝ≥0) : ℝ))
          have hstep : ∀ j ∈ Jset, P (FA j ∩ Fut j) ≤ P (FA j) * Atot ^ n := by
            intro j hj
            have hjle : j ≤ r + 1 := (Finset.mem_Icc.mp hj).2
            have hfirst_raw : MeasurableSet[MeasurableSpace.comap X (DLoc.rawFiltration (j • δ))]
                (FA j) := by
              rw [MeasurableSpace.measurableSet_comap]
              refine ⟨tmFirstBad c δ j, tmFirstBad_measurable_rawFiltration c δ j, rfl⟩
            have hfut_comap : MeasurableSet[
                MeasurableSpace.comap (fun ω => DLoc.shift (j • δ) (X ω)) inferInstance]
                (Fut j) := by
              rw [MeasurableSpace.measurableSet_comap]
              exact ⟨{f : DLoc | tmHasBlocks c δ n (r + 1 - j) f},
                tmHasBlocks_measurableSet c δ n (r + 1 - j), rfl⟩
            have hprod : P (FA j ∩ Fut j) = P (FA j) * P (Fut j) :=
              ((hX.indep_rawFiltration_shift (j • δ)).indepSet_of_measurableSet
                hfirst_raw hfut_comap).measure_inter_eq_mul
            rw [hprod]
            gcongr
            have hrem_le_total : r + 1 - j ≤ r + 1 := by omega
            have hrem_nsmul : (r + 1 - j) • δ ≤ (r + 1) • δ :=
              nsmul_le_nsmul_left δ.coe_nonneg hrem_le_total
            have hcoele : (((r + 1 - j) • δ : ℝ≥0) : ℝ) ≤ (((r + 1) • δ : ℝ≥0) : ℝ) := by
              exact_mod_cast hrem_nsmul
            have hreal_le : C0 * Hc * (((r + 1 - j) • δ : ℝ≥0) : ℝ) ≤
                C0 * Hc * (((r + 1) • δ : ℝ≥0) : ℝ) :=
              mul_le_mul_of_nonneg_left hcoele (mul_nonneg hC0 hHc)
            have hbase : ENNReal.ofReal (C0 * Hc * (((r + 1 - j) • δ : ℝ≥0) : ℝ)) ≤ Atot :=
              ENNReal.ofReal_le_ofReal hreal_le
            exact (ih (r + 1 - j) (hX.shift (j • δ))).trans (pow_le_pow_left' hbase n)
          have hle_union : P {ω | tmHasBlocks c δ (n + 1) (r + 1) (X ω)} ≤
              ∑ j ∈ Jset, P (FA j ∩ Fut j) := by
            rw [hEeq]
            exact measure_biUnion_finset_le Jset _
          have hsum_step : (∑ j ∈ Jset, P (FA j ∩ Fut j)) ≤
              (∑ j ∈ Jset, P (FA j)) * Atot ^ n := by
            calc
              ∑ j ∈ Jset, P (FA j ∩ Fut j) ≤ ∑ j ∈ Jset, P (FA j) * Atot ^ n :=
                Finset.sum_le_sum hstep
              _ = (∑ j ∈ Jset, P (FA j)) * Atot ^ n := by rw [Finset.sum_mul]
          have hdisj : Set.Pairwise (Jset : Set ℕ) (fun a b => Disjoint (FA a) (FA b)) := by
            intro a ha b hb hab
            rw [Set.disjoint_left]
            intro ω hωa hωb
            have hωa' : X ω ∈ tmFirstBad c δ a := hωa
            have hωb' : X ω ∈ tmFirstBad c δ b := hωb
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact hωb'.2 a hlt hωa'.1
            · exact hωa'.2 b hgt hωb'.1
          have hsumFA : (∑ j ∈ Jset, P (FA j)) =
              P (⋃ j ∈ Jset, FA j) := by
            symm
            exact measure_biUnion_finset hdisj (fun j _ => hmeasFA j)
          have hunion_subset : (⋃ j ∈ Jset, FA j) ⊆
              {ω | X ω ∈ tmBlockBad c ((r + 1) • δ)} := by
            intro ω hω
            rcases Set.mem_iUnion₂.mp hω with ⟨j, hj, hf⟩
            have hjle : j ≤ r + 1 := (Finset.mem_Icc.mp hj).2
            have hns : j • δ ≤ (r + 1) • δ := nsmul_le_nsmul_left δ.coe_nonneg hjle
            rcases hf.1 with ⟨v, hvj, html⟩
            refine ⟨v, ?_, html⟩
            exact hvj.trans (by exact_mod_cast hns)
          have hsumFA_le : (∑ j ∈ Jset, P (FA j)) ≤ Atot := by
            rw [hsumFA]
            calc
              P (⋃ j ∈ Jset, FA j) ≤ P {ω | X ω ∈ tmBlockBad c ((r + 1) • δ)} :=
                measure_mono hunion_subset
              _ ≤ ENNReal.ofReal (C0 * (((r + 1) • δ : ℝ≥0) : ℝ) * Hc) :=
                hone hX ((r + 1) • δ)
              _ = Atot := by
                dsimp only [Atot]
                congr 1
                ring
          calc
            P {ω | tmHasBlocks c δ (n + 1) (r + 1) (X ω)}
                ≤ (∑ j ∈ Jset, P (FA j)) * Atot ^ n := hle_union.trans hsum_step
            _ ≤ Atot * Atot ^ n := by gcongr
            _ = Atot ^ (n + 1) := by
              rw [pow_succ]
              ring

/-- A jump larger than `x` forces the path to leave the interval `[-c, c]` by time `u` whenever
`2c ≤ x`. -/
private lemma tm_blockBad_of_bigJump {x c : ℝ} (hx : 0 < x) (hc : 2 * c ≤ x)
    (f : DLoc) {r u : ℝ≥0} (hru : r ≤ u) (hjump : x < pathJump f r) :
    f ∈ tmBlockBad c u := by
  by_contra hnot
  have hball : ∀ v ≤ u, |DLoc.eval v f| ≤ c := by
    intro v hv
    by_contra h
    exact hnot ⟨v, hv, lt_of_not_ge h⟩
  have hrpos : 0 < r := by
    by_contra h
    have hr0 : r = 0 := le_antisymm (le_of_not_gt h) bot_le
    subst r
    have h2 : x < pathJump f 0 := hjump
    rw [tm_pathJump_zero] at h2
    exact not_lt_of_ge hx.le h2
  have hleft : |Function.leftLim (fun s => DLoc.eval s f) r| ≤ c := by
    have hne : NeBot (𝓝[<] r) :=
      nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, hrpos⟩
    have htend : Tendsto (fun v : ℝ≥0 => |DLoc.eval v f|) (𝓝[<] r)
        (𝓝 |Function.leftLim (fun s => DLoc.eval s f) r|) :=
      (f.2.tendsto_nhdsLT_leftLim r).abs
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with v hvr
    exact hball v (le_trans hvr.le hru)
  have hfr : |DLoc.eval r f| ≤ c := hball r hru
  have hjump_abs : |pathJump f r| ≤ 2 * c := by
    calc
      |pathJump f r| = |DLoc.eval r f - Function.leftLim (fun s => DLoc.eval s f) r| := rfl
      _ ≤ |DLoc.eval r f| + |Function.leftLim (fun s => DLoc.eval s f) r| := abs_sub _ _
      _ ≤ c + c := add_le_add hfr hleft
      _ = 2 * c := by ring
  have hpos : 0 < pathJump f r := hx.trans hjump
  have hle : pathJump f r ≤ x := by
    simpa [abs_of_pos hpos] using hjump_abs.trans hc
  linarith

/-- If there is no large jump before `u`, removing large jumps does not change the path value. -/
private lemma tm_removeJumps_eq_eval_of_no_bigJump {x : ℝ} (f : DLoc) {u : ℝ≥0}
    (h : bigJumpTimes x f u = ∅) :
    removeJumps x f u = DLoc.eval u f := by
  have hsum : (∑ᶠ s ∈ bigJumpTimes x f u, pathJump f s) = 0 := by
    simp [h]
  unfold removeJumps
  rw [hsum, sub_zero]

/-- A block on which the path stays within `c` has its large jumps removed without changing its
increments, and therefore the truncated path also stays within `c`. -/
private lemma tm_good_block_bound {x c : ℝ} (hx : 0 < x) (hc : 2 * c ≤ x)
    (f : DLoc) {a u : ℝ≥0}
    (hnot : DLoc.shift a f ∉ tmBlockBad c u) :
    ∀ v ≤ u, |removeJumps x f (a + v) - removeJumps x f a| ≤ c := by
  have heval : ∀ v ≤ u, |DLoc.eval v (DLoc.shift a f)| ≤ c := by
    intro v hv
    by_contra h
    exact hnot ⟨v, hv, lt_of_not_ge h⟩
  intro v hv
  have hnoJ : bigJumpTimes x (DLoc.shift a f) v = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hmem := (tm_mem_bigJumpTimes_shift_iff hx f a v s).mp hs
    have hbad : DLoc.shift a f ∈ tmBlockBad c u :=
      tm_blockBad_of_bigJump hx hc (DLoc.shift a f) (hmem.2.1.trans hv) hs.2
    exact hnot hbad
  have hshift := tm_removeJumps_shift hx f a v
  have hrem := tm_removeJumps_eq_eval_of_no_bigJump (DLoc.shift a f) hnoJ
  rw [← hshift, hrem]
  exact heval v hv

/-- On a grid interval shorter than both the oscillation scale and the spacing of large jumps,
the truncated path has bounded one-sided increments. -/
private lemma tm_cell_bound_of_spacing {T : ℝ≥0} (f : DLoc)
    {x η δloc δsp : ℝ} (hx : 0 < x) (hη : 0 < η)
    (hloc : ∀ u v : ℝ≥0, u ≤ v → v ≤ T → (v : ℝ) - (u : ℝ) < δloc →
      (∀ r : ℝ≥0, u < r → r ≤ v → pathJump f r ≤ x) →
      DLoc.eval v f - DLoc.eval u f ≤ x + η / 2 ∧
        -(η / 2) ≤ DLoc.eval v f - DLoc.eval u f)
    (hspacing : ∀ u v : ℝ≥0, u ≤ v → (v : ℝ) - (u : ℝ) < δsp →
      ∀ s ∈ bigJumpTimes x f T, ∀ r ∈ bigJumpTimes x f T,
        u < s → s ≤ v → u < r → r ≤ v → s = r)
    {a b : ℝ≥0} {δgrid : ℝ≥0} (hab : a ≤ b) (hbt : b ≤ T)
    (hwidth : (b : ℝ) - (a : ℝ) ≤ (δgrid : ℝ))
    (hδloc : (δgrid : ℝ) < δloc) (hδsp : (δgrid : ℝ) < δsp) :
    removeJumps x f b - removeJumps x f a ≤ 2 * x + η ∧
      -η ≤ removeJumps x f b - removeJumps x f a := by
  have hlen : (b : ℝ) - (a : ℝ) < δloc := lt_of_le_of_lt hwidth hδloc
  have hspace : ∀ s ∈ bigJumpTimes x f T, ∀ r ∈ bigJumpTimes x f T,
      a < s → s ≤ b → a < r → r ≤ b → s = r := by
    intro s hs r hr has hsb har hrb
    exact hspacing a b hab (lt_of_le_of_lt hwidth hδsp) s hs r hr has hsb har hrb
  exact tm_removeJumps_cell_bound f hx hη hloc hab hbt hlen hspace

/-- If a path starts at zero and is bad at some positive grid horizon, there is a first bad
horizon. -/
private lemma tm_exists_firstBad {c : ℝ} (hc : 0 < c) (δ : ℝ≥0) {r : ℕ} {g : DLoc}
    (hg0 : DLoc.eval 0 g = 0) (hbad : g ∈ tmBlockBad c (r • δ)) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ g ∈ tmFirstBad c δ j := by
  classical
  let P : ℕ → Prop := fun k => g ∈ tmBlockBad c (k • δ)
  have hex : ∃ k, P k := ⟨r, hbad⟩
  let j : ℕ := Nat.find hex
  have hPj : P j := Nat.find_spec hex
  have hmin : ∀ k < j, ¬ P k := fun k hk => Nat.find_min hex hk
  have hjpos : 0 < j := by
    by_contra h
    have hj0 : j = 0 := Nat.eq_zero_of_not_pos h
    change g ∈ tmBlockBad c (j • δ) at hPj
    have hP0 : g ∈ tmBlockBad c 0 := by simpa [hj0] using hPj
    rcases hP0 with ⟨v, hv, hgt⟩
    have hv0 : v = 0 := le_antisymm hv bot_le
    subst v
    simp [hg0] at hgt
    linarith
  have hjle : j ≤ r := Nat.find_min' hex hbad
  refine ⟨j, hjpos, hjle, hPj, ?_⟩
  intro k hk
  exact hmin k hk

/-- The first bad horizon is unique. -/
private lemma tm_firstBad_unique {c : ℝ} {δ : ℝ≥0} {g : DLoc} {j₁ j₂ : ℕ}
    (h₁ : g ∈ tmFirstBad c δ j₁) (h₂ : g ∈ tmFirstBad c δ j₂) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₂.2 j₁ hlt h₁.1
  · exact h₁.2 j₂ hgt h₂.1

/-- If fewer than `n` greedy blocks occur on a grid, the truncated path stays within
`(n - 1) (c + 2x + η) + c` of its starting value. -/
private lemma tm_det_noBlocks_bound {t : ℝ≥0} (f : DLoc)
    {x c η : ℝ} (hx : 0 < x) (hc : 0 < c) (hc2 : 2 * c ≤ x) (hη : 0 < η)
    (_hcell : ∀ a b : ℝ≥0, a ≤ b → b ≤ t → (b : ℝ) - (a : ℝ) ≤ 0 →
      removeJumps x f b - removeJumps x f a ≤ 2 * x + η ∧
        -η ≤ removeJumps x f b - removeJumps x f a)
    {m : ℕ} {δ : ℝ≥0} (hmt : m • δ = t)
    (hcellgrid : ∀ a b : ℝ≥0, a ≤ b → b ≤ t →
      (b : ℝ) - (a : ℝ) ≤ (δ : ℝ) →
      removeJumps x f b - removeJumps x f a ≤ 2 * x + η ∧
        -η ≤ removeJumps x f b - removeJumps x f a)
    (hgood : ∀ a u : ℝ≥0, a + u ≤ t → DLoc.shift a f ∉ tmBlockBad c u →
      ∀ v ≤ u, |removeJumps x f (a + v) - removeJumps x f a| ≤ c) :
    ∀ n : ℕ, 1 ≤ n → ∀ i r : ℕ, i + r ≤ m →
      ¬ tmHasBlocks c δ n r (DLoc.shift (i • δ) f) →
      ∀ v ≤ r • δ,
        |removeJumps x f ((i • δ) + v) - removeJumps x f (i • δ)| ≤
          ((n - 1 : ℕ) : ℝ) * (c + 2 * x + η) + c := by
  have hgridle : ∀ {i r : ℕ}, i + r ≤ m → (i • δ) + r • δ ≤ t := by
    intro i r hir
    rw [← add_nsmul]
    calc
      (i + r) • δ ≤ m • δ := nsmul_le_nsmul_left δ.coe_nonneg hir
      _ = t := hmt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn i r hir hnot v hv
      have hshift0 : DLoc.eval 0 (DLoc.shift (i • δ) f) = 0 := by
        change DLoc.eval ((i • δ) + 0) f - DLoc.eval (i • δ) f = 0
        simp
      by_cases hbad : DLoc.shift (i • δ) f ∈ tmBlockBad c (r • δ)
      · by_cases hr0 : r = 0
        · subst r
          have hv0 : v = 0 := le_antisymm (by simpa using hv) bot_le
          subst v
          simp only [add_zero, sub_self, abs_zero]
          have hcoef : 0 ≤ ((n - 1 : ℕ) : ℝ) * (c + 2 * x + η) + c := by positivity
          exact hcoef
        · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
          obtain ⟨j, hj1, hjr, hfirst⟩ :=
            tm_exists_firstBad hc δ hshift0 hbad
          have hnot1 : n ≠ 1 := by
            intro hn1
            rw [hn1] at hnot
            apply hnot
            cases r with
            | zero => exact absurd hrpos (Nat.not_lt_zero 0)
            | succ r' =>
                rw [tmHasBlocks]
                exact ⟨j, hj1, hjr, hfirst, trivial⟩
          have hn2 : 2 ≤ n := by omega
          let g := DLoc.shift (i • δ) f
          have hgfirst : g ∈ tmFirstBad c δ j := hfirst
          -- the shifted block after `j` is the grid starting at `i + j`
          have hshift_eq : DLoc.shift (j • δ) g = DLoc.shift ((i + j) • δ) f := by
            dsimp [g]
            rw [DLoc.shift_shift, ← add_nsmul]
          have hnotrem : ¬ tmHasBlocks c δ (n - 1) (r - j) (DLoc.shift ((i + j) • δ) f) := by
            intro hrem
            apply hnot
            have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
            cases r with
            | zero => exact (hr0 rfl).elim
            | succ r' =>
                rw [hn_eq]
                change ∃ j₀ : ℕ, 1 ≤ j₀ ∧ j₀ ≤ r' + 1 ∧
                  DLoc.shift (i • δ) f ∈ tmFirstBad c δ j₀ ∧
                  tmHasBlocks c δ (n - 1) (r' + 1 - j₀)
                    (DLoc.shift (j₀ • δ) (DLoc.shift (i • δ) f))
                refine ⟨j, hj1, hjr, hgfirst, ?_⟩
                have hgoal := hshift_eq
                dsimp [g] at hgoal
                rw [hgoal]
                exact hrem
          have hirrem : (i + j) + (r - j) ≤ m := by
            calc (i + j) + (r - j) = i + (j + (r - j)) := by ac_rfl
              _ = i + r := by rw [add_tsub_cancel_of_le hjr]
              _ ≤ m := hir
          -- bound on the first completed block
          have hblock : ∀ w ≤ j • δ,
              |removeJumps x f ((i • δ) + w) - removeJumps x f (i • δ)| ≤ c + 2 * x + η := by
            let prev : ℝ≥0 := (j - 1) • δ
            have hjpred : j - 1 < j := by omega
            have hnotprev : g ∉ tmBlockBad c prev := by
              have := hgfirst.2 (j - 1) hjpred
              simpa [prev, g] using this
            have hiprev : i + (j - 1) ≤ m := by omega
            have hagrid : (i • δ) + prev ≤ t := by
              simpa [prev] using hgridle (i := i) (r := j - 1) hiprev
            have hgoodprev := hgood (i • δ) prev hagrid hnotprev
            intro w hw
            by_cases hwprev : w ≤ prev
            · exact (hgoodprev w hwprev).trans (by linarith [hx, hc])
            · have hprev_lt_w : prev < w := lt_of_not_ge hwprev
              have hj_split : j • δ = prev + δ := by
                dsimp [prev]
                have h := Nat.sub_add_cancel hj1
                conv_lhs => rw [← h]
                rw [add_nsmul, one_nsmul]
              have hw_le : w ≤ prev + δ := by
                simpa [hj_split] using hw
              let a0 : ℝ≥0 := (i • δ) + prev
              let b0 : ℝ≥0 := (i • δ) + w
              have ha0_le_b0 : a0 ≤ b0 := by
                exact (add_le_add_iff_left (i • δ)).mpr hprev_lt_w.le
              have hb0_le_t : b0 ≤ t := by
                have hwj : w ≤ j • δ := by
                  have : prev + δ = j • δ := hj_split.symm
                  exact hw_le.trans (le_of_eq this)
                have : (i • δ) + w ≤ (i • δ) + (j • δ) :=
                  (add_le_add_iff_left (i • δ)).mpr hwj
                have h2 : (i • δ) + (j • δ) = (i + j) • δ := by rw [add_nsmul]
                have h3 : (i + j) • δ ≤ t := by
                  rw [add_nsmul]
                  have hns : j • δ ≤ r • δ := nsmul_le_nsmul_left δ.coe_nonneg hjr
                  calc (i • δ) + (j • δ) ≤ (i • δ) + (r • δ) :=
                        (add_le_add_iff_left (i • δ)).mpr hns
                    _ ≤ t := hgridle hir
                exact le_trans this (le_trans (le_of_eq h2) h3)
              have hb_le_a0d : b0 ≤ a0 + δ := by
                calc b0 = (i • δ) + w := rfl
                  _ ≤ (i • δ) + (prev + δ) := (add_le_add_iff_left (i • δ)).mpr hw_le
                  _ = a0 + δ := by dsimp [a0]; rw [add_assoc]
              have hwidth : (b0 : ℝ) - (a0 : ℝ) ≤ (δ : ℝ) := by
                have hR : (b0 : ℝ) ≤ (a0 : ℝ) + (δ : ℝ) := by exact_mod_cast hb_le_a0d
                linarith
              have hcell0 := hcellgrid a0 b0 ha0_le_b0 hb0_le_t hwidth
              have hgooda0 := hgoodprev prev le_rfl
              have hbd : |removeJumps x f b0 - removeJumps x f (i • δ)| ≤ c + 2 * x + η := by
                have hgoodle := abs_le.mp hgooda0
                have hup : removeJumps x f b0 - removeJumps x f (i • δ) ≤ c + 2 * x + η := by
                  linarith [hcell0.1, hgoodle.2]
                have hlow : -(c + 2 * x + η) ≤
                    removeJumps x f b0 - removeJumps x f (i • δ) := by
                  linarith [hcell0.2, hgoodle.1, hx]
                exact abs_le.mpr ⟨hlow, hup⟩
              simpa [a0, b0] using hbd
          by_cases hwj : v ≤ j • δ
          · refine (hblock v hwj).trans ?_
            have hXpos : 0 ≤ c + 2 * x + η := by linarith [hc, hx, hη]
            have hcoefeq : ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + 1 := by
              have hnat : (n - 2) + 1 = n - 1 := by omega
              rw [← hnat]
              push_cast
              ring
            have hnonneg : 0 ≤ ((n - 2 : ℕ) : ℝ) * (c + 2 * x + η) :=
              mul_nonneg (by positivity) hXpos
            nlinarith [hcoefeq, hnonneg, hc]
          · have hgt : j • δ < v := lt_of_not_ge hwj
            let v' : ℝ≥0 := v - j • δ
            have hsum : j • δ + v' = v := add_tsub_cancel_of_le hgt.le
            have hr_split : r • δ = j • δ + (r - j) • δ := by
              conv_lhs => rw [← Nat.sub_add_cancel hjr]
              rw [add_nsmul, add_comm]
            have hv' : v' ≤ (r - j) • δ := by
              have hvle := hv
              rw [hr_split] at hvle
              rw [← hsum] at hvle
              exact (add_le_add_iff_left (j • δ)).mp hvle
            have hltn : n - 1 < n := by omega
            have hidx : 1 ≤ n - 1 := by omega
            have hrembound := ih (n - 1) hltn hidx (i + j) (r - j)
              hirrem hnotrem v' hv'
            have hrembound' : |removeJumps x f ((i • δ) + v) -
                removeJumps x f ((i • δ) + (j • δ))| ≤
                (((n - 1) - 1 : ℕ) : ℝ) * (c + 2 * x + η) + c := by
              have hmid : (i • δ) + (j • δ) = (i + j) • δ := by rw [add_nsmul]
              have htime : (i • δ) + v = ((i + j) • δ) + v' := by
                rw [← hsum, ← add_assoc, hmid]
              rw [htime, hmid]
              exact hrembound
            have hblockmid := hblock (j • δ) le_rfl
            have htri : |removeJumps x f ((i • δ) + v) -
                removeJumps x f (i • δ)| ≤
                |removeJumps x f ((i • δ) + v) -
                    removeJumps x f ((i • δ) + (j • δ))| +
                  |removeJumps x f ((i • δ) + (j • δ)) -
                    removeJumps x f (i • δ)| := by
              have heq : removeJumps x f ((i • δ) + v) - removeJumps x f (i • δ) =
                  (removeJumps x f ((i • δ) + v) -
                      removeJumps x f ((i • δ) + (j • δ))) +
                    (removeJumps x f ((i • δ) + (j • δ)) -
                      removeJumps x f (i • δ)) := by ring
              rw [heq]
              exact abs_add_le _ _
            have hcoef : (((n - 1) - 1 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by
              have h1 : 1 ≤ n - 1 := by omega
              have hnat : (n - 1 - 1) + 1 = n - 1 := Nat.sub_add_cancel h1
              exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) hnat
            calc
              |removeJumps x f ((i • δ) + v) - removeJumps x f (i • δ)|
                  ≤ |removeJumps x f ((i • δ) + v) -
                      removeJumps x f ((i • δ) + (j • δ))| +
                    |removeJumps x f ((i • δ) + (j • δ)) -
                      removeJumps x f (i • δ)| := htri
              _ ≤ ((((n - 1) - 1 : ℕ) : ℝ) * (c + 2 * x + η) + c) +
                    (c + 2 * x + η) := add_le_add hrembound' hblockmid
              _ = ((n - 1 : ℕ) : ℝ) * (c + 2 * x + η) + c := by
                calc
                  ((((n - 1) - 1 : ℕ) : ℝ) * (c + 2 * x + η) + c) +
                      (c + 2 * x + η)
                      = ((((n - 1) - 1 : ℕ) : ℝ) + 1) * (c + 2 * x + η) + c := by ring
                  _ = ((n - 1 : ℕ) : ℝ) * (c + 2 * x + η) + c := by rw [hcoef]
      · have hgoodbound := hgood (i • δ) (r • δ) (by simpa using hgridle hir) hbad
        have hbound := hgoodbound v hv
        refine hbound.trans ?_
        have : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (c + 2 * x + η) := by
          have hn1 : (0 : ℝ) ≤ (n - 1 : ℕ) := by positivity
          positivity
        linarith [hc]

/-- A finite set of nonnegative times has a positive separation between distinct points. -/
private lemma tm_exists_separation {S : Set ℝ≥0} (hS : S.Finite) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ s ∈ S, ∀ r ∈ S, s ≠ r →
      (δ : ℝ) ≤ |(r : ℝ) - (s : ℝ)| := by
  classical
  let F : Finset ℝ≥0 := hS.toFinset
  by_cases hcard : F.card ≤ 1
  · refine ⟨1, by norm_num, ?_⟩
    intro s hs r hr hne
    exact (hne (Finset.card_le_one.mp hcard s (hS.mem_toFinset.mpr hs)
      r (hS.mem_toFinset.mpr hr))).elim
  · have hcardlt : 1 < F.card := lt_of_not_ge hcard
    obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hcardlt
    let D : Finset ℝ≥0 := (F.product F).filter (fun p => p.1 < p.2) |>.image
      (fun p => p.2 - p.1)
    have hDne : D.Nonempty := by
      by_cases hlt : a < b
      · refine ⟨b - a, ?_⟩
        refine Finset.mem_image.mpr ⟨(a, b), ?_, rfl⟩
        simp [hlt, haF, hbF]
      · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)
        refine ⟨a - b, ?_⟩
        refine Finset.mem_image.mpr ⟨(b, a), ?_, rfl⟩
        simp [hba, haF, hbF]
    let δ₀ : ℝ≥0 := D.min' hDne
    have hδ₀pos : 0 < δ₀ := by
      change 0 < D.min' hDne
      have hmem := Finset.min'_mem D hDne
      rcases Finset.mem_image.mp hmem with ⟨q, hq, hqeq⟩
      rw [Finset.mem_filter] at hq
      rw [← hqeq]
      exact tsub_pos_of_lt hq.2
    refine ⟨δ₀, hδ₀pos, ?_⟩
    intro s hs r hr hne
    have hsF : s ∈ F := hS.mem_toFinset.mpr hs
    have hrF : r ∈ F := hS.mem_toFinset.mpr hr
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : r - s ∈ D := by
        refine Finset.mem_image.mpr ⟨(s, r), ?_, rfl⟩
        simp [hlt, hsF, hrF]
      have hle : δ₀ ≤ r - s := Finset.min'_le D _ hmem
      have hR : (δ₀ : ℝ) ≤ (r : ℝ) - (s : ℝ) := by
        have hc : ((δ₀ : ℝ≥0) : ℝ) ≤ ((r - s : ℝ≥0) : ℝ) := by exact_mod_cast hle
        rw [NNReal.coe_sub hlt.le] at hc
        exact hc
      have hnonneg : 0 ≤ (r : ℝ) - (s : ℝ) := by
        have hleR : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlt.le
        linarith
      rw [abs_of_nonneg hnonneg]
      exact hR
    · have hmem : s - r ∈ D := by
        refine Finset.mem_image.mpr ⟨(r, s), ?_, rfl⟩
        simp [hgt, hsF, hrF]
      have hle : δ₀ ≤ s - r := Finset.min'_le D _ hmem
      have hR : (δ₀ : ℝ) ≤ (s : ℝ) - (r : ℝ) := by
        have hc : ((δ₀ : ℝ≥0) : ℝ) ≤ ((s - r : ℝ≥0) : ℝ) := by exact_mod_cast hle
        rw [NNReal.coe_sub hgt.le] at hc
        exact hc
      have hnonpos : (r : ℝ) - (s : ℝ) ≤ 0 := by
        have hleR : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hgt.le
        linarith
      rw [abs_of_nonpos hnonpos]
      linarith

/-- Shifting preserves a positive separation of large jumps. -/
private lemma tm_spacing_shift {x δsp : ℝ} (hx : 0 < x) {g : DLoc} {Tmax : ℝ≥0}
    (hspace : ∀ s r : ℝ≥0, s < r → s ≤ Tmax → r ≤ Tmax →
      x < pathJump g s → x < pathJump g r → δsp ≤ (r : ℝ) - (s : ℝ))
    (p Tmax' : ℝ≥0) (hT : p + Tmax' ≤ Tmax) :
    ∀ s r : ℝ≥0, s < r → s ≤ Tmax' → r ≤ Tmax' →
      x < pathJump (DLoc.shift p g) s →
      x < pathJump (DLoc.shift p g) r → δsp ≤ (r : ℝ) - (s : ℝ) := by
  intro s r hsr hsT hrT hs hr
  have hs_pos : 0 < s := by
    by_contra h
    have hs0 : s = 0 := le_antisymm (le_of_not_gt h) bot_le
    subst s
    have h2 : x < pathJump (DLoc.shift p g) 0 := hs
    rw [tm_pathJump_zero] at h2
    linarith
  have hr_pos : 0 < r := hs_pos.trans hsr
  have hs' : x < pathJump g (p + s) := by
    rw [← tm_pathJump_shift g p s hs_pos]
    exact hs
  have hr' : x < pathJump g (p + r) := by
    rw [← tm_pathJump_shift g p r hr_pos]
    exact hr
  have hpr : p + s < p + r := (add_lt_add_iff_left p).mpr hsr
  have h := hspace (p + s) (p + r) hpr (by exact (add_le_add_iff_left p).mpr hsT |>.trans hT) (by exact (add_le_add_iff_left p).mpr hrT |>.trans hT) hs' hr'
  have heq : ((p + r : ℝ≥0) : ℝ) - ((p + s : ℝ≥0) : ℝ) = (r : ℝ) - (s : ℝ) := by
    simp [NNReal.coe_add]
  linarith

/-- A sufficiently fine grid containing at least `n` large jumps has at least `n` greedy bad
blocks. -/
private lemma tm_many_jumps_hasBlocks {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (hc2 : 2 * c ≤ x)
    {δ δsp : ℝ≥0} (_hδsp_pos : 0 < δsp) (hδsp_grid : δ < δsp) :
    ∀ (N : ℕ) {g : DLoc} {Tmax : ℝ≥0}, DLoc.eval 0 g = 0 →
      (∀ s r : ℝ≥0, s < r → s ≤ Tmax → r ≤ Tmax →
        x < pathJump g s → x < pathJump g r →
        (δsp : ℝ) ≤ (r : ℝ) - (s : ℝ)) →
      ∀ r : ℕ, r • δ ≤ Tmax →
        (N : ℕ∞) ≤ (bigJumpTimes x g (r • δ)).encard →
        tmHasBlocks c δ N r g := by
  intro N
  induction N with
  | zero =>
      intro g Tmax hg0 hspace r hrT hcard
      trivial
  | succ N ih =>
      intro g Tmax hg0 hspace r hrT hcard
      cases r with
      | zero =>
          have hempty : bigJumpTimes x g (0 • δ) = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro s hs
            have hs0 : s = 0 := le_antisymm (by simpa using hs.1) bot_le
            subst s
            have h2 : x < pathJump g 0 := hs.2
            rw [tm_pathJump_zero] at h2
            linarith
          rw [hempty] at hcard
          simp at hcard
      | succ r' =>
          let S := bigJumpTimes x g ((r' + 1) • δ)
          have hSfin : S.Finite := tm_bigJumpTimes_finite hx g ((r' + 1) • δ)
          let A : Finset ℝ≥0 := hSfin.toFinset
          have hcardA : N + 1 ≤ A.card := by
            have h := hcard
            change ((N + 1 : ℕ) : ℕ∞) ≤ ((r' + 1) • δ |> fun t => bigJumpTimes x g t).encard at h
            rw [hSfin.encard_eq_coe_toFinset_card] at h
            exact_mod_cast h
          have hne : S.encard ≠ 0 := by
            have hpos : (0 : ℕ∞) < (N + 1 : ℕ) := by exact_mod_cast Nat.succ_pos N
            exact ne_of_gt (lt_of_lt_of_le hpos hcard)
          obtain ⟨s0, hs0S⟩ := Set.nonempty_of_encard_ne_zero hne
          have hbad : g ∈ tmBlockBad c ((r' + 1) • δ) :=
            tm_blockBad_of_bigJump hx hc2 g hs0S.1 hs0S.2
          obtain ⟨j, hj1, hjr, hfirst⟩ := tm_exists_firstBad hc δ hg0 hbad
          let B := A.filter (fun s => s ≤ j • δ)
          let C := A.filter (fun s => ¬ s ≤ j • δ)
          have hBcard : B.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro s hsB t htB
            have hsB' := Finset.mem_filter.mp hsB
            have htB' := Finset.mem_filter.mp htB
            have hsA : s ∈ S := hSfin.mem_toFinset.mp hsB'.1
            have htA : t ∈ S := hSfin.mem_toFinset.mp htB'.1
            have hs_gt : (j - 1) • δ < s := by
              by_contra hnot
              have hle : s ≤ (j - 1) • δ := le_of_not_gt hnot
              have hpred : j - 1 < j := by omega
              have hno := hfirst.2 (j - 1) hpred
              exact hno (tm_blockBad_of_bigJump hx hc2 g hle hsA.2)
            have ht_gt : (j - 1) • δ < t := by
              by_contra hnot
              have hle : t ≤ (j - 1) • δ := le_of_not_gt hnot
              have hpred : j - 1 < j := by omega
              have hno := hfirst.2 (j - 1) hpred
              exact hno (tm_blockBad_of_bigJump hx hc2 g hle htA.2)
            by_contra hst
            have hlt : s < t ∨ t < s := lt_or_gt_of_ne hst
            rcases hlt with hlt | hlt
            · have hsep := hspace s t hlt (hsA.1.trans hrT) (htA.1.trans hrT) hsA.2 htA.2
              have hj_split : j • δ = (j - 1) • δ + δ := by
                have h := Nat.sub_add_cancel hj1
                conv_lhs => rw [← h]
                rw [add_nsmul, one_nsmul]
              have ht_le : t ≤ (j - 1) • δ + δ := by
                simpa [hj_split] using htB'.2
              have hs_gtR : ((((j - 1) • δ : ℝ≥0) : ℝ)) < (s : ℝ) := by exact_mod_cast hs_gt
              have ht_leR : (t : ℝ) ≤ ((((j - 1) • δ : ℝ≥0) : ℝ)) + (δ : ℝ) := by
                have hc : ((((j - 1) • δ + δ : ℝ≥0) : ℝ)) =
                    ((((j - 1) • δ : ℝ≥0) : ℝ)) + (δ : ℝ) := by
                  rw [NNReal.coe_add]
                rw [← hc]
                exact_mod_cast ht_le
              have hdist : (t : ℝ) - (s : ℝ) < (δ : ℝ) := by linarith
              have hδspR : (δ : ℝ) < (δsp : ℝ) := by exact_mod_cast hδsp_grid
              linarith
            · have hsep := hspace t s hlt (htA.1.trans hrT) (hsA.1.trans hrT) htA.2 hsA.2
              have hj_split : j • δ = (j - 1) • δ + δ := by
                have h := Nat.sub_add_cancel hj1
                conv_lhs => rw [← h]
                rw [add_nsmul, one_nsmul]
              have hs_le : s ≤ (j - 1) • δ + δ := by
                simpa [hj_split] using hsB'.2
              have ht_gtR : ((((j - 1) • δ : ℝ≥0) : ℝ)) < (t : ℝ) := by exact_mod_cast ht_gt
              have hs_leR : (s : ℝ) ≤ ((((j - 1) • δ : ℝ≥0) : ℝ)) + (δ : ℝ) := by
                have hc : ((((j - 1) • δ + δ : ℝ≥0) : ℝ)) =
                    ((((j - 1) • δ : ℝ≥0) : ℝ)) + (δ : ℝ) := by
                  rw [NNReal.coe_add]
                rw [← hc]
                exact_mod_cast hs_le
              have hdist : (s : ℝ) - (t : ℝ) < (δ : ℝ) := by linarith
              have hδspR : (δ : ℝ) < (δsp : ℝ) := by exact_mod_cast hδsp_grid
              linarith
          have hsplit := Finset.card_filter_add_card_filter_not
            (s := A) (p := fun s : ℝ≥0 => s ≤ j • δ)
          have hCcard : N ≤ C.card := by
            dsimp [B, C] at hBcard ⊢
            omega
          let g' := DLoc.shift (j • δ) g
          have hg'0 : DLoc.eval 0 g' = 0 := by
            change DLoc.eval ((j • δ) + 0) g - DLoc.eval (j • δ) g = 0
            simp
          have hjoin : j • δ + (r' + 1 - j) • δ ≤ Tmax := by
            have h_eq : j • δ + (r' + 1 - j) • δ = (r' + 1) • δ := by
              rw [← add_nsmul]
              congr 1
              omega
            rw [h_eq]
            exact hrT
          have hspace' := tm_spacing_shift (x := x) (δsp := δsp) hx hspace (j • δ)
            ((r' + 1 - j) • δ) hjoin
          let S' := bigJumpTimes x g' ((r' + 1 - j) • δ)
          have hS'fin : S'.Finite := tm_bigJumpTimes_finite hx g' ((r' + 1 - j) • δ)
          let A' : Finset ℝ≥0 := hS'fin.toFinset
          have hC_le_A' : C.card ≤ A'.card := by
            refine Finset.card_le_card_of_injOn (s := C) (t := A')
              (fun s => s - j • δ) ?_ ?_
            · intro s hsC
              have hsC' := Finset.mem_filter.mp hsC
              have hsA : s ∈ S := hSfin.mem_toFinset.mp hsC'.1
              have hgt : j • δ < s := lt_of_not_ge hsC'.2
              let u : ℝ≥0 := s - j • δ
              have hsum : j • δ + u = s := add_tsub_cancel_of_le hgt.le
              have hu_pos : 0 < u := tsub_pos_of_lt hgt
              have hu_le : u ≤ (r' + 1 - j) • δ := by
                have hsle : s ≤ (r' + 1) • δ := hsA.1
                have hsplit_r : (r' + 1) • δ = j • δ + (r' + 1 - j) • δ := by
                  conv_lhs => rw [← Nat.sub_add_cancel hjr]
                  rw [add_nsmul, add_comm]
                rw [hsplit_r] at hsle
                rw [← hsum] at hsle
                exact (add_le_add_iff_left (j • δ)).mp hsle
              have hmemS' : u ∈ S' := by
                change u ∈ bigJumpTimes x g' ((r' + 1 - j) • δ)
                rw [show g' = DLoc.shift (j • δ) g from rfl]
                rw [tm_mem_bigJumpTimes_shift_iff hx g (j • δ) ((r' + 1 - j) • δ) u]
                refine ⟨hu_pos, hu_le, ?_⟩
                have hsum_horizon : j • δ + (r' + 1 - j) • δ = (r' + 1) • δ := by
                  conv_rhs => rw [← Nat.sub_add_cancel hjr]
                  rw [add_nsmul, add_comm]
                rw [hsum_horizon, hsum]
                exact hsA
              exact hS'fin.mem_toFinset.mpr (by simpa [S', g', u] using hmemS')
            · intro s hsC t htC heq
              have hsC' := Finset.mem_filter.mp hsC
              have htC' := Finset.mem_filter.mp htC
              have hgs : j • δ < s := lt_of_not_ge hsC'.2
              have hgt : j • δ < t := lt_of_not_ge htC'.2
              have hsums : j • δ + (s - j • δ) = s := add_tsub_cancel_of_le hgs.le
              have hsumt : j • δ + (t - j • δ) = t := add_tsub_cancel_of_le hgt.le
              change s - j • δ = t - j • δ at heq
              rw [← hsums, heq, hsumt]
          have hS'card : N ≤ A'.card := hCcard.trans hC_le_A'
          have hencard' : (N : ℕ∞) ≤ S'.encard := by
            rw [hS'fin.encard_eq_coe_toFinset_card]
            exact_mod_cast hS'card
          have hremT : (r' + 1 - j) • δ ≤ (r' + 1 - j) • δ := le_rfl
          have hrem : tmHasBlocks c δ N (r' + 1 - j) g' :=
            ih hg'0 hspace' (r' + 1 - j) hremT hencard'
          have hmain : tmHasBlocks c δ (N + 1) (r' + 1) g := by
            rw [tmHasBlocks]
            exact ⟨j, hj1, hjr, hfirst, by simpa [g'] using hrem⟩
          exact hmain

/-- The bound of Corollary 5.3 for the path without its jumps larger than `1 / κ` and for the number of these jumps. -/
theorem exists_truncated_maximal_const {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : LevyTriple, T.Admissible → ∀ δ : ℝ, 0 < δ → ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → DLoc},
        IsLevyProcess T X P → ∀ κ : ℝ, κ₀ ≤ κ → ∀ t : ℝ≥0,
          P {ω | ∃ s ≤ t, 2 * N * κ⁻¹ < |removeJumps κ⁻¹ (X ω) s|} +
              P {ω | (N : ℕ∞) ≤ (bigJumpTimes κ⁻¹ (X ω) t).encard} ≤
            ENNReal.ofReal (C * (t : ℝ) ^ N * κ ^ (N * (upperIndex T.psi + δ))) := by
  classical
  obtain ⟨C0, hC0pos, hC0⟩ := exists_levy_maximal_const
  refine ⟨2 * (2 * C0) ^ N, by positivity, ?_⟩
  intro T hT δ hδ
  let uidx : ℝ := upperIndex T.psi
  let p : ℝ := uidx + δ
  have hbounds := index_bounds_aux hT
  have hu1 : 1 ≤ uidx := hbounds.1.trans hbounds.2.1
  have hp1 : 0 < p - 1 := by dsimp [p]; linarith
  have hpsi_ev : ∀ᶠ lam : ℝ in atTop,
      T.psi lam ≤ lam ^ (uidx + δ / 2) := by
    have h := LevyMaps.BlumenthalGetoorEstimates.triplet_eventually_le_power_upperIndex_add (μ := T.π)
      (hsupport := hT.ae_pos.mono fun _ h => h.le)
      (hint := hT.integrable_min) (d := T.d) (beta := T.β)
      (delta := δ / 2) (half_pos hδ)
    simpa [LevyTriple.psi, uidx] using h
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hpsi_ev
  have hconst1_ev : ∀ᶠ κ : ℝ in atTop,
      (2 * (N : ℝ)) ^ (uidx + δ / 2) ≤ κ ^ (δ / 2) :=
    (tendsto_rpow_atTop (half_pos hδ)).eventually
      (eventually_ge_atTop ((2 * (N : ℝ)) ^ (uidx + δ / 2)))
  have hconst2_ev : ∀ᶠ κ : ℝ in atTop,
      4 * (N : ℝ) * max T.d 0 ≤ κ ^ (p - 1) :=
    (tendsto_rpow_atTop hp1).eventually
      (eventually_ge_atTop (4 * (N : ℝ) * max T.d 0))
  have hall_ev : ∀ᶠ κ : ℝ in atTop,
      1 ≤ κ ∧ (2 * (N : ℝ)) ^ (uidx + δ / 2) ≤ κ ^ (δ / 2) ∧
        4 * (N : ℝ) * max T.d 0 ≤ κ ^ (p - 1) :=
    (eventually_ge_atTop (1 : ℝ)).and (hconst1_ev.and hconst2_ev)
  obtain ⟨κf, hκf⟩ := Filter.eventually_atTop.mp hall_ev
  let K2 : ℝ := K / (2 * (N : ℝ)) + 1
  let κ₀ : ℝ := max κf (max 1 K2)
  have hκ₀pos : 0 < κ₀ := by
    refine lt_of_lt_of_le zero_lt_one ?_
    exact le_trans (le_max_left 1 K2) (le_max_right κf (max 1 K2))
  refine ⟨κ₀, hκ₀pos, ?_⟩
  intro Ω _ P _ X hX κ hκ t
  have hκf_le : κf ≤ κ := le_trans (le_max_left _ _) hκ
  have hκ1K2 : max 1 K2 ≤ κ := le_trans (le_max_right _ _) hκ
  obtain ⟨hκ1, hconst1, hconst2⟩ := hκf κ hκf_le
  have hK2_le : K2 ≤ κ := le_trans (le_max_right 1 K2) hκ1K2
  have hκpos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have h2Npos : 0 < 2 * (N : ℝ) := by positivity
  have hKle : K ≤ 2 * (N : ℝ) * κ := by
    have hle : K / (2 * (N : ℝ)) ≤ κ := by
      have : K / (2 * (N : ℝ)) ≤ K2 := le_add_of_nonneg_right zero_le_one
      exact this.trans hK2_le
    have hmul := mul_le_mul_of_nonneg_left hle h2Npos.le
    have hcancel : (2 * (N : ℝ)) * (K / (2 * (N : ℝ))) = K := by
      field_simp [ne_of_gt h2Npos]
    simpa [hcancel] using hmul
  let x : ℝ := κ⁻¹
  let c : ℝ := x / (2 * (N : ℝ))
  let η : ℝ := x / (4 * (N : ℝ))
  have hxpos : 0 < x := inv_pos.mpr hκpos
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hηpos : 0 < η := by dsimp [η]; positivity
  have hc2 : 2 * c ≤ x := by
    dsimp [c]
    rw [show 2 * (x / (2 * (N : ℝ))) = x / (N : ℝ) by field_simp]
    exact div_le_self hxpos.le (by exact_mod_cast (show 1 ≤ N by omega))
  let lam : ℝ := 2 * (N : ℝ) * κ
  have hlampos : 0 < lam := by dsimp [lam]; positivity
  let Hc : ℝ := 2 * max T.d 0 * lam + T.psi lam
  have hψ_le : T.psi lam ≤ κ ^ p := by
    calc
      T.psi lam ≤ lam ^ (uidx + δ / 2) := hK lam hKle
      _ = (2 * (N : ℝ)) ^ (uidx + δ / 2) * κ ^ (uidx + δ / 2) := by
        dsimp [lam]
        rw [Real.mul_rpow (by positivity) hκpos.le]
      _ ≤ κ ^ (δ / 2) * κ ^ (uidx + δ / 2) :=
        mul_le_mul_of_nonneg_right hconst1 (Real.rpow_nonneg hκpos.le _)
      _ = κ ^ (δ / 2 + (uidx + δ / 2)) := (Real.rpow_add hκpos _ _).symm
      _ = κ ^ p := by
        congr 1
        dsimp [p]
        ring
  have hlin_le : 2 * max T.d 0 * lam ≤ κ ^ p := by
    calc
      2 * max T.d 0 * lam = (4 * (N : ℝ) * max T.d 0) * κ := by
        dsimp [lam]; ring
      _ ≤ κ ^ (p - 1) * κ := mul_le_mul_of_nonneg_right hconst2 hκpos.le
      _ = κ ^ ((p - 1) + 1) := by
        simpa [Real.rpow_one] using (Real.rpow_add hκpos (p - 1) 1).symm
      _ = κ ^ p := by
        congr 1
        ring
  have hHc_le : Hc ≤ 2 * κ ^ p := by
    dsimp [Hc]
    linarith
  have hHc_nonneg : 0 ≤ Hc := by
    have hHc_eq : Hc = |T.d| * lam + T.β * lam ^ 2 +
        LaplaceExponent.jumpPart T.π lam := by
      dsimp [Hc]
      rw [LevyTriple.psi, add_comm, LaplaceExponent.positive_drift_correction]
    rw [hHc_eq]
    have h1 : 0 ≤ |T.d| * lam := mul_nonneg (abs_nonneg T.d) hlampos.le
    have h2 : 0 ≤ T.β * lam ^ 2 := mul_nonneg hT.beta_nonneg (sq_nonneg lam)
    have h3 := LaplaceExponent.jumpPart_nonneg T.π lam
    linarith
  have hc_inv : c⁻¹ = lam := by
    dsimp [c, x, lam]
    field_simp [hκpos.ne', hNne]
  have hHc_eq_max : 2 * max T.d 0 * c⁻¹ + T.psi c⁻¹ = Hc := by
    rw [hc_inv]
  have hone : ∀ {Y : Ω → DLoc}, IsLevyProcess T Y P → ∀ u : ℝ≥0,
      P {ω | Y ω ∈ tmBlockBad c u} ≤ ENNReal.ofReal (C0 * (u : ℝ) * Hc) := by
    intro Y hY u
    have hmax := hC0 hT.beta_nonneg hT.measure_Iic_zero hT.integrable_min hY u hcpos
    rw [hHc_eq_max] at hmax
    have htail : 0 ≤ (u : ℝ≥0∞) * T.π (Set.Ioi c) := bot_le
    have hsub : P {ω | Y ω ∈ tmBlockBad c u} ≤
        P {ω | ∃ s ≤ u, c < |DLoc.eval s (Y ω)|} +
          (u : ℝ≥0∞) * T.π (Set.Ioi c) := le_add_of_nonneg_right htail
    exact hsub.trans hmax
  -- the probability bound on a fixed dyadic grid
  let B : ENNReal := ENNReal.ofReal (2 * C0 * (t : ℝ) * κ ^ p)
  have hB_nonneg : 0 ≤ 2 * C0 * (t : ℝ) * κ ^ p := by
    have ht0 : 0 ≤ (t : ℝ) := t.coe_nonneg
    positivity
  have hB_pow_eq : B ^ N = ENNReal.ofReal ((2 * C0) ^ N * (t : ℝ) ^ N *
      κ ^ (N * p)) := by
    dsimp [B]
    rw [← ENNReal.ofReal_pow hB_nonneg]
    congr 1
    have hκpow : (κ ^ p) ^ N = κ ^ (p * N) := by
      rw [← Real.rpow_mul_natCast hκpos.le p N]
    rw [mul_pow, mul_pow, hκpow]
    rw [mul_comm p (N : ℝ)]
  have hGbound : ∀ k : ℕ,
      P {ω | tmHasBlocks c (t / (2 ^ k : ℝ≥0)) N (2 ^ k) (X ω)} ≤ B ^ N := by
    intro k
    have hmpos_nat : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
    let mNN : ℝ≥0 := (2 : ℝ≥0) ^ k
    have hmpos : 0 < mNN := by dsimp [mNN]; positivity
    let δk : ℝ≥0 := t / mNN
    have hmsum : (2 ^ k) • δk = t := by
      dsimp [δk, mNN]
      rw [nsmul_eq_mul]
      have hcast : ((2 ^ k : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ k := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [hcast, div_eq_mul_inv, mul_comm (t : ℝ≥0)]
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hmpos), one_mul]
    have hprob := tm_prob_hasBlocks_le hC0pos.le hHc_nonneg hcpos hone
      (t / (2 ^ k : ℝ≥0)) N (2 ^ k) hX
    have hbase_eq : C0 * Hc * ((2 ^ k : ℝ) * ((t : ℝ) / (2 ^ k : ℝ))) =
        C0 * (t : ℝ) * Hc := by
      have hk0 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have hdiv : (2 : ℝ) ^ k * ((t : ℝ) / (2 : ℝ) ^ k) = (t : ℝ) := by
        field_simp
      rw [show (2 : ℝ) ^ k * ((t : ℝ) / (2 : ℝ) ^ k) = (t : ℝ) from hdiv]
      ring
    have hprob' : P {ω | tmHasBlocks c (t / (2 ^ k : ℝ≥0)) N (2 ^ k) (X ω)} ≤
        (ENNReal.ofReal (C0 * (t : ℝ) * Hc)) ^ N := by
      simpa [hbase_eq] using hprob
    refine hprob'.trans ?_
    have hbase_le : C0 * (t : ℝ) * Hc ≤ 2 * C0 * (t : ℝ) * κ ^ p := by
      have ht0 : 0 ≤ (t : ℝ) := t.coe_nonneg
      have htmp : C0 * (t : ℝ) * Hc ≤ C0 * (t : ℝ) * (2 * κ ^ p) :=
        mul_le_mul_of_nonneg_left hHc_le (mul_nonneg hC0pos.le ht0)
      linarith
    have hbase_le_enn : ENNReal.ofReal (C0 * (t : ℝ) * Hc) ≤ B := by
      dsimp [B]
      exact ENNReal.ofReal_le_ofReal hbase_le
    exact pow_le_pow_left' hbase_le_enn N
  let G : ℕ → Set Ω := fun k =>
    {ω | tmHasBlocks c (t / (2 ^ k : ℝ≥0)) N (2 ^ k) (X ω)}
  have hGmeas : ∀ k, MeasurableSet (G k) := by
    intro k
    exact (tmHasBlocks_measurableSet c (t / (2 ^ k : ℝ≥0)) N (2 ^ k)).preimage hX.measurable
  let Hset : ℕ → Set Ω := fun n => ⋂ k ∈ Set.Ici n, G k
  have hHmono : Monotone Hset := by
    intro n n' hnn'
    exact Set.biInter_subset_biInter_left fun k hk => hnn'.trans hk
  -- null set excluded from the pathwise argument
  let Nnull : Set Ω := {ω | DLoc.eval 0 (X ω) ≠ 0} ∪
    {ω | ¬ ∀ r : ℝ≥0, Function.leftLim (fun s => DLoc.eval s (X ω)) r ≤
      DLoc.eval r (X ω)}
  have hNnull : P Nnull = 0 := by
    have hstart_null : P {ω | DLoc.eval 0 (X ω) ≠ 0} = 0 := by
      have h := hX.start
      rw [ae_iff] at h
      simpa using h
    have hno_null : P {ω | ¬ ∀ r : ℝ≥0,
        Function.leftLim (fun s => DLoc.eval s (X ω)) r ≤ DLoc.eval r (X ω)} = 0 := by
      have h := ae_leftLim_le hT hX
      rw [ae_iff] at h
      exact h
    exact measure_union_null hstart_null hno_null
  let Bad : Set Ω :=
    {ω | ∃ s ≤ t, 2 * (N : ℝ) * x < |removeJumps x (X ω) s|} ∪
      {ω | (N : ℕ∞) ≤ (bigJumpTimes x (X ω) t).encard}
  have hBad_sub : Bad ⊆ (⋃ n, Hset n) ∪ Nnull := by
    intro ω hω
    by_cases hnull : ω ∈ Nnull
    · exact Or.inr hnull
    · left
      have hf0 : DLoc.eval 0 (X ω) = 0 := by
        by_contra h
        exact hnull (Or.inl h)
      have hno : ∀ r : ℝ≥0, Function.leftLim (fun s => DLoc.eval s (X ω)) r ≤
          DLoc.eval r (X ω) := by
        by_contra h
        exact hnull (Or.inr h)
      let f : DLoc := X ω
      have hxpos' : 0 < x := hxpos
      obtain ⟨δloc, hδlocpos, hloc⟩ :=
        tm_exists_local_increment t f hno hxpos.le (half_pos hηpos)
      have hSfin : (bigJumpTimes x f t).Finite := tm_bigJumpTimes_finite hxpos' f t
      obtain ⟨δsp, hδsp_pos, hsep⟩ := tm_exists_separation hSfin
      have hδsp_real : (0 : ℝ) < (δsp : ℝ) := by exact_mod_cast hδsp_pos
      let δre : ℝ := min δloc (δsp : ℝ)
      have hδre_pos : 0 < δre := lt_min hδlocpos hδsp_real
      have htend : Tendsto (fun k : ℕ => (t : ℝ) / (2 ^ k : ℝ)) atTop (𝓝 0) := by
        have hpow : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
        have h0 : Tendsto (fun k : ℕ => (t : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) :=
          hpow.const_div_atTop (t : ℝ)
        simpa [Nat.cast_pow] using h0
      have hev_small : ∀ᶠ k : ℕ in atTop, (t : ℝ) / (2 ^ k : ℝ) < δre :=
        htend.eventually (Iio_mem_nhds hδre_pos)
      obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hev_small
      refine Set.mem_iUnion.mpr ⟨k0, Set.mem_iInter₂.mpr ?_⟩
      intro k hk
      have hksmall : (t : ℝ) / (2 ^ k : ℝ) < δre := hk0 k hk
      have hmpos_nat : 0 < 2 ^ k := Nat.pow_pos (by norm_num)
      let mNN : ℝ≥0 := (2 : ℝ≥0) ^ k
      have hmpos : 0 < mNN := by dsimp [mNN]; positivity
      let δk : ℝ≥0 := t / mNN
      have hδk_coe : (δk : ℝ) = (t : ℝ) / (2 ^ k : ℝ) := by
        dsimp [δk, mNN]
      have hδk_lt_re : (δk : ℝ) < δre := by rwa [hδk_coe]
      have hδk_lt_loc : (δk : ℝ) < δloc := lt_of_lt_of_le hδk_lt_re (min_le_left _ _)
      have hδk_lt_sp : (δk : ℝ) < (δsp : ℝ) := by
        have := lt_of_lt_of_le hδk_lt_re (min_le_right _ _)
        exact this
      have hδk_lt_sp_nn : δk < δsp := by exact_mod_cast hδk_lt_sp
      have hmsum : (2 ^ k) • δk = t := by
        dsimp [δk, mNN]
        rw [nsmul_eq_mul]
        have hcast : ((2 ^ k : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ k := by
          rw [Nat.cast_pow, Nat.cast_ofNat]
        rw [hcast, div_eq_mul_inv, mul_comm (t : ℝ≥0)]
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hmpos), one_mul]
      have hspacing_int : ∀ u v : ℝ≥0, u ≤ v → (v : ℝ) - (u : ℝ) < (δsp : ℝ) →
          ∀ s ∈ bigJumpTimes x f t, ∀ r ∈ bigJumpTimes x f t,
            u < s → s ≤ v → u < r → r ≤ v → s = r := by
        intro u v huv huvlt s hs r hr hus hsv hur hrv
        by_contra hne
        have hsp := hsep s hs r hr hne
        have huR : (u : ℝ) < (s : ℝ) := by exact_mod_cast hus
        have huR2 : (u : ℝ) < (r : ℝ) := by exact_mod_cast hur
        have hsR : (s : ℝ) ≤ (v : ℝ) := by exact_mod_cast hsv
        have hrR : (r : ℝ) ≤ (v : ℝ) := by exact_mod_cast hrv
        have habs : |(r : ℝ) - (s : ℝ)| ≤ (v : ℝ) - (u : ℝ) := by
          rw [abs_le]
          constructor <;> linarith
        linarith
      have hcellgrid : ∀ a b : ℝ≥0, a ≤ b → b ≤ t → (b : ℝ) - (a : ℝ) ≤ (δk : ℝ) →
          removeJumps x f b - removeJumps x f a ≤ 2 * x + η ∧
            -η ≤ removeJumps x f b - removeJumps x f a := by
        intro a b hab hbt hwidth
        exact tm_cell_bound_of_spacing f hxpos' hηpos hloc hspacing_int hab hbt hwidth
          hδk_lt_loc hδk_lt_sp
      have hgood : ∀ a u : ℝ≥0, a + u ≤ t → DLoc.shift a f ∉ tmBlockBad c u →
          ∀ v ≤ u, |removeJumps x f (a + v) - removeJumps x f a| ≤ c := by
        intro a u hau hnot v hv
        exact tm_good_block_bound hxpos' hc2 f hnot v hv
      have hdummycell : ∀ a b : ℝ≥0, a ≤ b → b ≤ t → (b : ℝ) - (a : ℝ) ≤ 0 →
          removeJumps x f b - removeJumps x f a ≤ 2 * x + η ∧
            -η ≤ removeJumps x f b - removeJumps x f a := by
        intro a b hab hbt hzero
        exact hcellgrid a b hab hbt (le_trans hzero (by exact_mod_cast δk.coe_nonneg))
      have hY0 : removeJumps x f 0 = 0 := by
        have hempty : bigJumpTimes x f 0 = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro s hs
          have hs0 : s = 0 := le_antisymm (by simpa using hs.1) bot_le
          subst s
          have h2 : x < pathJump f 0 := hs.2
          rw [tm_pathJump_zero] at h2
          linarith
        rw [tm_removeJumps_eq_eval_of_no_bigJump f hempty, hf0]
      have hshift_zero : DLoc.shift (0 • δk) f = f := by
        apply Subtype.ext
        funext s
        change DLoc.eval (0 + s) f - DLoc.eval 0 f = DLoc.eval s f
        rw [zero_add, hf0, sub_zero]
      have hNm1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN]
        norm_num
      have hbound_lt : ((N - 1 : ℕ) : ℝ) * (c + 2 * x + η) + c <
          2 * (N : ℝ) * x := by
        rw [hNm1_cast]
        dsimp [c, η]
        field_simp [hNne]
        ring_nf
        nlinarith [hxpos, hNpos]
      have hForE_blocks : tmHasBlocks c δk N (2 ^ k) f := by
        rcases hω with hF | hE
        · rcases hF with ⟨v, hvt, hgt⟩
          by_contra hNB
          have hNB' : ¬ tmHasBlocks c δk N (2 ^ k) (DLoc.shift (0 • δk) f) := by
            rwa [hshift_zero]
          have hbase := tm_det_noBlocks_bound (t := t) f hxpos' hcpos hc2 hηpos
            hdummycell hmsum hcellgrid hgood N (by omega) 0 (2 ^ k) (by omega)
            hNB' v (by rwa [hmsum])
          have hbase' : |removeJumps x f v - removeJumps x f 0| ≤
              ((N - 1 : ℕ) : ℝ) * (c + 2 * x + η) + c := by
            simpa [hmsum] using hbase
          rw [hY0, sub_zero] at hbase'
          linarith
        · have hspace_f : ∀ s r : ℝ≥0, s < r → s ≤ t → r ≤ t →
              x < pathJump f s → x < pathJump f r →
              (δsp : ℝ) ≤ (r : ℝ) - (s : ℝ) := by
            intro s r hsr hst hrt hs hr
            have hsS : s ∈ bigJumpTimes x f t := ⟨hst, hs⟩
            have hrS : r ∈ bigJumpTimes x f t := ⟨hrt, hr⟩
            have hsp := hsep s hsS r hrS (ne_of_lt hsr)
            have hnonneg : 0 ≤ (r : ℝ) - (s : ℝ) := by
              have hleR : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast hsr.le
              linarith
            simpa [abs_of_nonneg hnonneg] using hsp
          have hE' : (N : ℕ∞) ≤
              (bigJumpTimes x (X ω) ((2 ^ k) • δk)).encard := by
            have hE0 : (N : ℕ∞) ≤ (bigJumpTimes x (X ω) t).encard := hE
            rwa [← hmsum] at hE0
          exact tm_many_jumps_hasBlocks hxpos' hcpos hc2 hδsp_pos hδk_lt_sp_nn
            N hf0 hspace_f (2 ^ k) (le_of_eq hmsum) hE'
      exact hForE_blocks
  have hBad_measure : P Bad ≤ B ^ N := by
    calc
      P Bad ≤ P ((⋃ n, Hset n) ∪ Nnull) := measure_mono hBad_sub
      _ ≤ P (⋃ n, Hset n) + P Nnull := measure_union_le _ _
      _ = P (⋃ n, Hset n) := by rw [hNnull, add_zero]
      _ = ⨆ n, P (Hset n) := hHmono.measure_iUnion
      _ ≤ B ^ N := by
        apply iSup_le
        intro n
        calc
          P (Hset n) ≤ P (G n) :=
            measure_mono (Set.biInter_subset_of_mem (Set.mem_Ici.mpr le_rfl))
          _ ≤ B ^ N := hGbound n
  let Fset : Set Ω := {ω | ∃ s ≤ t, 2 * (N : ℝ) * x < |removeJumps x (X ω) s|}
  let Eset : Set Ω := {ω | (N : ℕ∞) ≤ (bigJumpTimes x (X ω) t).encard}
  have hsum_le : P Fset + P Eset ≤ 2 * B ^ N := by
    have hF_le : P Fset ≤ P Bad := measure_mono (fun _ h => Or.inl h)
    have hE_le : P Eset ≤ P Bad := measure_mono (fun _ h => Or.inr h)
    calc
      P Fset + P Eset ≤ P Bad + P Bad := add_le_add hF_le hE_le
      _ = 2 * P Bad := by rw [two_mul]
      _ ≤ 2 * B ^ N := by gcongr
  have hfinal_eq : (2 : ENNReal) * B ^ N =
      ENNReal.ofReal ((2 * (2 * C0) ^ N) * (t : ℝ) ^ N *
        κ ^ (N * (upperIndex T.psi + δ))) := by
    rw [hB_pow_eq]
    have hr : 0 ≤ (2 * C0) ^ N * (t : ℝ) ^ N * κ ^ (N * p) := by
      exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) N)
        (pow_nonneg t.coe_nonneg N)) (Real.rpow_nonneg hκpos.le _)
    have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]
    congr 1
    dsimp [p]
    ring
  have hsum_le' : P Fset + P Eset ≤
      ENNReal.ofReal ((2 * (2 * C0) ^ N) * (t : ℝ) ^ N *
        κ ^ (N * (upperIndex T.psi + δ))) := hsum_le.trans (le_of_eq hfinal_eq)
  simpa [Fset, Eset, x, mul_assoc] using hsum_le'


end LevyMaps
