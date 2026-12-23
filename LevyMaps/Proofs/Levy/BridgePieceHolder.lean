module

public import LevyMaps.Proofs.Levy.LevyPieceHolder
public import LevyMaps.Proofs.Levy.BridgeOscillation
public import LevyMaps.Proofs.Levy.VervaatCover
public import LevyMaps.Proofs.Theorem12.AnalyticMeasurable
public import LevyMaps.Proofs.Theorem11.Indices
public import LevyMaps.Proofs.Levy.BridgeExchange
public import BGW.Skorokhod.PolishTightness

/-!
# Small oscillation of the bridge and of the excursion outside few jumps
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BlumenthalGetoor
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
  {Q : ProbabilityMeasure (D 1 ℝ)}

private abbrev halfT : ℝ := ((1 / 2 : ℝ≥0) : ℝ)

private lemma halfT_nonneg : 0 ≤ halfT := by norm_num [halfT]

private lemma halfT_le_one : halfT ≤ 1 := by norm_num [halfT]

private lemma hasPieces_of_le_bound {α : Type*} [LinearOrder α] {g : α → ℝ} {s t : α} {N : ℕ}
    {x x' : ℝ} (h : HasPieces g s t N x) (hx : x ≤ x') : HasPieces g s t N x' := by
  obtain ⟨J, hJ, hprop⟩ := h
  exact ⟨J, hJ, fun u v hu huv hvt hsep => (hprop u v hu huv hvt hsep).trans hx⟩

private lemma hasPieces_mono_N {α : Type*} [LinearOrder α] {g : α → ℝ} {s t : α} {N N' : ℕ}
    {x : ℝ} (h : HasPieces g s t N x) (hN : N ≤ N') : HasPieces g s t N' x := by
  obtain ⟨J, hJ, hprop⟩ := h
  exact ⟨J, hJ.trans hN, hprop⟩

private def PieceHolderOn {T : ℝ} (f : D T ℝ) (a : ℝ) : Prop :=
  ∃ (N : ℕ) (C : ℝ), ∀ s t : Set.Icc (0 : ℝ) T, s ≤ t →
    HasPieces (fun u : Set.Icc (0 : ℝ) T => f u) s t N (C * ((t : ℝ) - s) ^ a)

private lemma pieceHolderOn_one_iff {f : D 1 ℝ} {a : ℝ} :
    PieceHolderOn f a ↔ PieceHolder f a := Iff.rfl

private lemma pieceHolderOn_nonneg_C {T : ℝ} {f : D T ℝ} {q : ℝ} (h : PieceHolderOn f q) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ s t : Set.Icc (0 : ℝ) T, s ≤ t →
      HasPieces (fun u : Set.Icc (0 : ℝ) T => f u) s t N (C * ((t : ℝ) - s) ^ q) := by
  obtain ⟨N, C, hC⟩ := h
  refine ⟨N, max C 0, le_max_right _ _, ?_⟩
  intro s t hst
  have hbase : 0 ≤ ((t : ℝ) - s) ^ q := Real.rpow_nonneg (sub_nonneg.mpr hst) q
  have hle : C * ((t : ℝ) - s) ^ q ≤ max C 0 * ((t : ℝ) - s) ^ q :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hbase
  exact hasPieces_of_le_bound (hC s t hst) hle

private lemma pieceHolder_mono_exp {f : D 1 ℝ} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (h : PieceHolder f b) : PieceHolder f a := by
  obtain ⟨N, C, hNC⟩ := h
  have hCnonneg : 0 ≤ C := by
    obtain ⟨J, _, hJ⟩ := hNC (0 : I) (1 : I) (by norm_num)
    have h := hJ (0 : I) (0 : I) le_rfl le_rfl (by norm_num) (by
      intro j _ hcon
      have hcon1 : (0 : ℝ) < (j : ℝ) := hcon.1
      have hcon2 : (j : ℝ) ≤ 0 := hcon.2
      linarith)
    simpa using h
  refine ⟨N, C, ?_⟩
  intro s t hst
  have hbase0 : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hst
  have hbase1 : (t : ℝ) - s ≤ 1 := by linarith [t.2.2, s.2.1]
  have hpow : ((t : ℝ) - s) ^ b ≤ ((t : ℝ) - s) ^ a :=
    Real.rpow_le_rpow_of_exponent_ge' hbase0 hbase1 ha0 hab
  have hmul : C * ((t : ℝ) - s) ^ b ≤ C * ((t : ℝ) - s) ^ a :=
    mul_le_mul_of_nonneg_left hpow hCnonneg
  exact hasPieces_of_le_bound (hNC s t hst) hmul

private noncomputable def clampI (U : ℝ) (hU : 0 ≤ U) {T : ℝ}
    (j : Set.Icc (0 : ℝ) T) : Set.Icc (0 : ℝ) U :=
  if h : (j : ℝ) ≤ U then ⟨(j : ℝ), j.2.1, h⟩ else ⟨U, hU, le_rfl⟩

private lemma pieceHolderOn_restrict {T U : ℝ} (hU0 : 0 ≤ U) (hUT : U ≤ T) {f : D T ℝ} {q : ℝ}
    (h : PieceHolderOn f q) :
    PieceHolderOn (BGW.Skorokhod.restrict hUT f) q := by
  obtain ⟨N, C, hNC⟩ := h
  refine ⟨N, C, ?_⟩
  intro s t hst
  let sT : Set.Icc (0 : ℝ) T := ⟨(s : ℝ), s.2.1, s.2.2.trans hUT⟩
  let tT : Set.Icc (0 : ℝ) T := ⟨(t : ℝ), t.2.1, t.2.2.trans hUT⟩
  have hstT : sT ≤ tT := hst
  obtain ⟨J, hJcard, hJprop⟩ := hNC sT tT hstT
  refine ⟨J.image (fun j => clampI U hU0 j), Finset.card_image_le.trans hJcard, ?_⟩
  intro u v hu huv hvt hsep
  let uT : Set.Icc (0 : ℝ) T := ⟨(u : ℝ), u.2.1, u.2.2.trans hUT⟩
  let vT : Set.Icc (0 : ℝ) T := ⟨(v : ℝ), v.2.1, v.2.2.trans hUT⟩
  have huT : sT ≤ uT := hu
  have huvT : uT ≤ vT := huv
  have hvtT : vT ≤ tT := hvt
  have hsepT : ∀ j ∈ J, ¬ (uT < j ∧ j ≤ vT) := by
    intro j hj hcon
    have hcon2 : (j : ℝ) ≤ (vT : ℝ) := hcon.2
    have hjleU : (j : ℝ) ≤ U := hcon2.trans v.2.2
    have hclamp_eq : clampI U hU0 j = ⟨(j : ℝ), j.2.1, hjleU⟩ := by
      simp only [clampI, dite_eq_left hjleU]
    have hmem : clampI U hU0 j ∈ J.image (fun j => clampI U hU0 j) :=
      Finset.mem_image.mpr ⟨j, hj, rfl⟩
    apply hsep (clampI U hU0 j) hmem
    rw [hclamp_eq]
    exact ⟨hcon.1, hcon.2⟩
  have hbound := hJprop uT vT huT huvT hvtT hsepT
  change |f vT - f uT| ≤ C * ((tT : ℝ) - sT) ^ q
  exact hbound

private def castCompactPath {T U : ℝ} (h : T = U) (f : D T ℝ) : D U ℝ := h ▸ f

private lemma measurable_castCompactPath {T U : ℝ} (h : T = U) :
    Measurable (castCompactPath h : D T ℝ → D U ℝ) := by
  cases h
  exact measurable_id

private lemma castCompactPath_apply {T U : ℝ} (h : T = U) (f : D T ℝ)
    (t : Set.Icc (0 : ℝ) U) :
    castCompactPath h f t = f ⟨t, t.2.1, by simpa [h] using t.2.2⟩ := by
  cases h
  rfl

private lemma castCompactPath_restrict {T a b : ℝ} (h : a = b) (ha : a ≤ T) (hb : b ≤ T)
    (f : D T ℝ) :
    castCompactPath h (BGW.Skorokhod.restrict (a := a) ha f) =
      BGW.Skorokhod.restrict (a := b) hb f := by
  cases h
  rfl

private lemma pieceHolderOn_castCompactPath_iff {T U : ℝ} (h : T = U) (f : D T ℝ) {q : ℝ} :
    PieceHolderOn (castCompactPath h f) q ↔ PieceHolderOn f q := by
  cases h
  exact Iff.rfl

private def shiftIncrementHalfRaw (f : D 1 ℝ) : D (1 - (1 / 2 : ℝ)) ℝ :=
  BGW.Skorokhod.shiftIncrement (T := 1) (s := (1 / 2 : ℝ)) (by norm_num) (by norm_num) f

private lemma measurable_shiftIncrementHalfRaw : Measurable shiftIncrementHalfRaw :=
  BGW.Skorokhod.measurable_shiftIncrement (by norm_num) (by norm_num)

private def shiftHalf (f : D 1 ℝ) : D halfT ℝ :=
  castCompactPath (by norm_num [halfT] : (1 - (1 / 2 : ℝ)) = halfT) (shiftIncrementHalfRaw f)

private lemma measurable_shiftHalf : Measurable shiftHalf :=
  (measurable_castCompactPath _).comp measurable_shiftIncrementHalfRaw

private lemma shiftHalf_apply (f : D 1 ℝ) (u : Set.Icc (0 : ℝ) halfT) :
    shiftHalf f u =
      f ⟨(1 / 2 : ℝ) + (u : ℝ), by linarith [u.2.1], by
        have hu : (u : ℝ) ≤ halfT := u.2.2
        norm_num [halfT] at hu ⊢
        linarith⟩ -
      f ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ := by
  unfold shiftHalf shiftIncrementHalfRaw
  rw [castCompactPath_apply]
  rfl

private lemma hasPieces_of_hasPieces_shiftHalf (f : D 1 ℝ) {N : ℕ} {x : ℝ}
    {s t : Set.Icc (0 : ℝ) halfT} (_hst : s ≤ t)
    (h : HasPieces (fun u : Set.Icc (0 : ℝ) halfT => shiftHalf f u) s t N x) :
    HasPieces (fun u : I => f u)
      ⟨(1 / 2 : ℝ) + (s : ℝ), by linarith [s.2.1], by
        have hs : (s : ℝ) ≤ halfT := s.2.2
        norm_num [halfT] at hs ⊢
        linarith⟩
      ⟨(1 / 2 : ℝ) + (t : ℝ), by linarith [t.2.1], by
        have ht : (t : ℝ) ≤ halfT := t.2.2
        norm_num [halfT] at ht ⊢
        linarith⟩ N x := by
  obtain ⟨J', hJ'card, hJ'prop⟩ := h
  let sI : I := ⟨(1 / 2 : ℝ) + (s : ℝ), by linarith [s.2.1], by
    have hs : (s : ℝ) ≤ halfT := s.2.2
    norm_num [halfT] at hs ⊢
    linarith⟩
  let tI : I := ⟨(1 / 2 : ℝ) + (t : ℝ), by linarith [t.2.1], by
    have ht : (t : ℝ) ≤ halfT := t.2.2
    norm_num [halfT] at ht ⊢
    linarith⟩
  let φ : Set.Icc (0 : ℝ) halfT → I := fun j =>
    ⟨(1 / 2 : ℝ) + (j : ℝ), by linarith [j.2.1], by
      have hj : (j : ℝ) ≤ halfT := j.2.2
      norm_num [halfT] at hj ⊢
      linarith⟩
  refine ⟨J'.image φ, Finset.card_image_le.trans hJ'card, ?_⟩
  intro u v hsu huv hvt hsep
  have hsuR : (1 / 2 : ℝ) + (s : ℝ) ≤ (u : ℝ) := hsu
  have huvR : (u : ℝ) ≤ (v : ℝ) := huv
  have hvtR : (v : ℝ) ≤ (1 / 2 : ℝ) + (t : ℝ) := hvt
  have hhalf : halfT = (1 / 2 : ℝ) := by norm_num [halfT]
  let u' : Set.Icc (0 : ℝ) halfT :=
    ⟨(u : ℝ) - (1 / 2 : ℝ), by linarith [u.2.1, s.2.1, hsuR], by
      have hu1 : (u : ℝ) ≤ 1 := u.2.2
      linarith [hhalf]⟩
  let v' : Set.Icc (0 : ℝ) halfT :=
    ⟨(v : ℝ) - (1 / 2 : ℝ), by linarith [v.2.1, s.2.1, hsuR, huvR], by
      have hv1 : (v : ℝ) ≤ 1 := v.2.2
      linarith [hhalf]⟩
  have hs_le' : s ≤ u' := by
    change (s : ℝ) ≤ (u : ℝ) - (1 / 2 : ℝ)
    linarith
  have huv' : u' ≤ v' := by
    change (u : ℝ) - (1 / 2 : ℝ) ≤ (v : ℝ) - (1 / 2 : ℝ)
    linarith
  have hvt' : v' ≤ t := by
    change (v : ℝ) - (1 / 2 : ℝ) ≤ (t : ℝ)
    linarith
  have hsep' : ∀ j' ∈ J', ¬ (u' < j' ∧ j' ≤ v') := by
    intro j' hj' hcon
    apply hsep (φ j') (Finset.mem_image.mpr ⟨j', hj', rfl⟩)
    constructor
    · change (u : ℝ) < (1 / 2 : ℝ) + (j' : ℝ)
      have : (u : ℝ) - (1 / 2 : ℝ) < (j' : ℝ) := hcon.1
      linarith
    · change (1 / 2 : ℝ) + (j' : ℝ) ≤ (v : ℝ)
      have : (j' : ℝ) ≤ (v : ℝ) - (1 / 2 : ℝ) := hcon.2
      linarith
  have hbound := hJ'prop u' v' hs_le' huv' hvt' hsep'
  change |shiftHalf f v' - shiftHalf f u'| ≤ x at hbound
  rw [shiftHalf_apply f v', shiftHalf_apply f u'] at hbound
  have hveq : (⟨(1 / 2 : ℝ) + (v' : ℝ), by linarith [v'.2.1], by
      have hv' : (v' : ℝ) ≤ halfT := v'.2.2
      norm_num [halfT] at hv' ⊢
      linarith⟩ : I) = v := by
    apply Subtype.ext
    dsimp [v']
    ring
  have hueq : (⟨(1 / 2 : ℝ) + (u' : ℝ), by linarith [u'.2.1], by
      have hu' : (u' : ℝ) ≤ halfT := u'.2.2
      norm_num [halfT] at hu' ⊢
      linarith⟩ : I) = u := by
    apply Subtype.ext
    dsimp [u']
    ring
  rw [hveq, hueq] at hbound
  have hsub : (f v - f ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩) -
      (f u - f ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩) = f v - f u := by
    ring
  simpa only [hsub] using hbound

private lemma hasPieces_of_hasPieces_restrictHalf (f : D 1 ℝ) {N : ℕ} {x : ℝ}
    {s t : Set.Icc (0 : ℝ) halfT} (_hst : s ≤ t)
    (h : HasPieces (fun u : Set.Icc (0 : ℝ) halfT =>
      BGW.Skorokhod.restrict (a := halfT) halfT_le_one f u) s t N x) :
    HasPieces (fun u : I => f u)
      ⟨(s : ℝ), s.2.1, s.2.2.trans halfT_le_one⟩
      ⟨(t : ℝ), t.2.1, t.2.2.trans halfT_le_one⟩ N x := by
  obtain ⟨J', hJ'card, hJ'prop⟩ := h
  let φ : Set.Icc (0 : ℝ) halfT → I := fun j =>
    ⟨(j : ℝ), j.2.1, j.2.2.trans halfT_le_one⟩
  refine ⟨J'.image φ, Finset.card_image_le.trans hJ'card, ?_⟩
  intro u v hsu huv hvt hsep
  let u' : Set.Icc (0 : ℝ) halfT :=
    ⟨(u : ℝ), u.2.1, by
      have hu_le_t : (u : ℝ) ≤ (t : ℝ) := huv.trans hvt
      have ht : (t : ℝ) ≤ halfT := t.2.2
      exact hu_le_t.trans ht⟩
  let v' : Set.Icc (0 : ℝ) halfT :=
    ⟨(v : ℝ), v.2.1, by
      have hv_le_t : (v : ℝ) ≤ (t : ℝ) := hvt
      exact hv_le_t.trans t.2.2⟩
  have hs_le' : s ≤ u' := by
    change (s : ℝ) ≤ (u : ℝ)
    exact hsu
  have huv' : u' ≤ v' := by
    change (u : ℝ) ≤ (v : ℝ)
    exact huv
  have hvt' : v' ≤ t := by
    change (v : ℝ) ≤ (t : ℝ)
    exact hvt
  have hsep' : ∀ j' ∈ J', ¬ (u' < j' ∧ j' ≤ v') := by
    intro j' hj' hcon
    apply hsep (φ j') (Finset.mem_image.mpr ⟨j', hj', rfl⟩)
    exact hcon
  have hbound := hJ'prop u' v' hs_le' huv' hvt' hsep'
  change |(BGW.Skorokhod.restrict (a := halfT) halfT_le_one f) v' -
      (BGW.Skorokhod.restrict (a := halfT) halfT_le_one f) u'| ≤ x at hbound
  change |f v - f u| ≤ x
  exact hbound

private lemma hasPieces_glue {α : Type*} [LinearOrder α] {g : α → ℝ} {s m t : α} {N1 N2 : ℕ}
    {x1 x2 : ℝ} (h1 : HasPieces g s m N1 x1) (h2 : HasPieces g m t N2 x2) :
    HasPieces g s t (N1 + N2 + 1) (max x1 x2) := by
  obtain ⟨J1, hJ1, hp1⟩ := h1
  obtain ⟨J2, hJ2, hp2⟩ := h2
  refine ⟨insert m (J1 ∪ J2), ?_, ?_⟩
  · have hc := Finset.card_insert_le m (J1 ∪ J2)
    have hu := Finset.card_union_le J1 J2
    omega
  · intro u v hsu huv hvt hsep
    by_cases hvm : v ≤ m
    · have hsep1 : ∀ j ∈ J1, ¬ (u < j ∧ j ≤ v) := by
        intro j hj hcon
        exact hsep j (Finset.mem_insert_of_mem (Finset.mem_union_left _ hj)) hcon
      exact (hp1 u v hsu huv hvm hsep1).trans (le_max_left _ _)
    · by_cases hum : m ≤ u
      · have hsep2 : ∀ j ∈ J2, ¬ (u < j ∧ j ≤ v) := by
          intro j hj hcon
          exact hsep j (Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)) hcon
        exact (hp2 u v hum huv hvt hsep2).trans (le_max_right _ _)
      · have hum_lt : u < m := lt_of_not_ge hum
        have hmv : m ≤ v := le_of_lt (lt_of_not_ge hvm)
        exact (hsep m (Finset.mem_insert_self m _) ⟨hum_lt, hmv⟩).elim

private lemma pieceHolder_of_halves {f : D 1 ℝ} {q : ℝ} (hq0 : 0 ≤ q)
    (h1 : PieceHolderOn (BGW.Skorokhod.restrict (a := halfT) halfT_le_one f) q)
    (h2 : PieceHolderOn (shiftHalf f) q) : PieceHolder f q := by
  obtain ⟨N1, C1, hC1, h1'⟩ := pieceHolderOn_nonneg_C h1
  obtain ⟨N2, C2, hC2, h2'⟩ := pieceHolderOn_nonneg_C h2
  refine ⟨N1 + N2 + 1, max C1 C2, ?_⟩
  intro s t hst
  have hhalf : halfT = (1 / 2 : ℝ) := by norm_num [halfT]
  let halfI : I := ⟨halfT, halfT_nonneg, halfT_le_one⟩
  by_cases ht : t ≤ halfI
  · let s' : Set.Icc (0 : ℝ) halfT := ⟨(s : ℝ), s.2.1, (show (s : ℝ) ≤ halfT from hst.trans ht)⟩
    let t' : Set.Icc (0 : ℝ) halfT := ⟨(t : ℝ), t.2.1, ht⟩
    have hst' : s' ≤ t' := hst
    have hbase := hasPieces_of_hasPieces_restrictHalf f hst' (h1' s' t' hst')
    have hbase' := hasPieces_mono_N hbase (by omega : N1 ≤ N1 + N2 + 1)
    have hpow : 0 ≤ ((t : ℝ) - s) ^ q := Real.rpow_nonneg (sub_nonneg.mpr hst) q
    have hle : C1 * ((t : ℝ) - s) ^ q ≤ max C1 C2 * ((t : ℝ) - s) ^ q :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hpow
    have hbound := hasPieces_of_le_bound hbase' hle
    convert hbound using 2
  · by_cases hs : halfI ≤ s
    · let s' : Set.Icc (0 : ℝ) halfT :=
        ⟨(s : ℝ) - halfT, by
          have hs0 : (s : ℝ) - halfT ≥ 0 := by
            have hsR : halfT ≤ (s : ℝ) := hs
            linarith
          exact hs0, by
            have hs1 : (s : ℝ) ≤ 1 := s.2.2
            linarith [hhalf]⟩
      let t' : Set.Icc (0 : ℝ) halfT :=
        ⟨(t : ℝ) - halfT, by
          have ht0 : (t : ℝ) - halfT ≥ 0 := by
            have hsR : halfT ≤ (s : ℝ) := hs
            have hstR : (s : ℝ) ≤ (t : ℝ) := hst
            linarith
          exact ht0, by
            have ht1 : (t : ℝ) ≤ 1 := t.2.2
            linarith [hhalf]⟩
      have hst' : s' ≤ t' := by
        change (s : ℝ) - halfT ≤ (t : ℝ) - halfT
        have hstR : (s : ℝ) ≤ (t : ℝ) := hst
        linarith
      have hbase := hasPieces_of_hasPieces_shiftHalf f hst' (h2' s' t' hst')
      have hbase' := hasPieces_mono_N hbase (by omega : N2 ≤ N1 + N2 + 1)
      have hbase'' : HasPieces (fun u : I => f u) s t (N1 + N2 + 1)
          (C2 * ((t : ℝ) - s) ^ q) := by
        have hx : C2 * (((t : ℝ) - s)) ^ q = C2 * (((t' : ℝ) - (s' : ℝ)) ^ q) := by
          congr 2
          dsimp [s', t']
          ring
        have hbase3 := hasPieces_of_le_bound hbase' (le_of_eq hx.symm)
        convert hbase3 using 2
        · apply Subtype.ext; dsimp [s', halfI]; norm_num [halfT]
        · apply Subtype.ext; dsimp [t', halfI]; norm_num [halfT]
      have hpow : 0 ≤ ((t : ℝ) - s) ^ q := Real.rpow_nonneg (sub_nonneg.mpr hst) q
      have hle : C2 * ((t : ℝ) - s) ^ q ≤ max C1 C2 * ((t : ℝ) - s) ^ q :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hpow
      exact hasPieces_of_le_bound hbase'' hle
    · have hs_lt : s < halfI := lt_of_not_ge hs
      have ht_gt : halfI < t := lt_of_not_ge ht
      have hs_ltR : (s : ℝ) < halfT := hs_lt
      have ht_gtR : halfT < (t : ℝ) := ht_gt
      have hstR : (s : ℝ) ≤ (t : ℝ) := hst
      let s' : Set.Icc (0 : ℝ) halfT :=
        ⟨(s : ℝ), s.2.1, le_of_lt hs_ltR⟩
      let half' : Set.Icc (0 : ℝ) halfT := ⟨halfT, halfT_nonneg, le_rfl⟩
      have hs'h : s' ≤ half' := by
        change (s : ℝ) ≤ halfT
        exact le_of_lt hs_ltR
      have hleft0 := hasPieces_of_hasPieces_restrictHalf f hs'h (h1' s' half' hs'h)
      have hleft : HasPieces (fun u : I => f u) s halfI N1 (C1 * ((halfT : ℝ) - (s : ℝ)) ^ q) := by
        have hx : C1 * (((half' : ℝ) - (s' : ℝ)) ^ q) = C1 * ((halfT : ℝ) - (s : ℝ)) ^ q := by
          congr 2
        have hleft1 : HasPieces (fun u : I => f u) s halfI N1
            (C1 * (((half' : ℝ) - (s' : ℝ)) ^ q)) := by
          convert hleft0 using 2
        exact hasPieces_of_le_bound hleft1 (le_of_eq hx)
      let zero' : Set.Icc (0 : ℝ) halfT := ⟨0, le_rfl, halfT_nonneg⟩
      let t' : Set.Icc (0 : ℝ) halfT :=
        ⟨(t : ℝ) - halfT, by
          have ht0 : (t : ℝ) - halfT ≥ 0 := by
            linarith
          exact ht0, by
            have ht1 : (t : ℝ) ≤ 1 := t.2.2
            linarith [hhalf]⟩
      have h0t : zero' ≤ t' := by
        change (0 : ℝ) ≤ (t : ℝ) - halfT
        linarith
      have hright0 := hasPieces_of_hasPieces_shiftHalf f h0t (h2' zero' t' h0t)
      have hright : HasPieces (fun u : I => f u) halfI t N2 (C2 * ((t : ℝ) - (halfT : ℝ)) ^ q) := by
        have hx : C2 * (((t' : ℝ) - (zero' : ℝ)) ^ q) = C2 * ((t : ℝ) - (halfT : ℝ)) ^ q := by
          congr 2; dsimp [t', zero']; ring
        have hright1 : HasPieces (fun u : I => f u) halfI t N2
            (C2 * (((t' : ℝ) - (zero' : ℝ)) ^ q)) := by
          convert hright0 using 2
          · apply Subtype.ext; dsimp [zero', halfI]; norm_num [halfT]
          · apply Subtype.ext; dsimp [t', halfI]; norm_num [halfT]
        exact hasPieces_of_le_bound hright1 (le_of_eq hx)
      have hglue := hasPieces_glue hleft hright
      have hpow1 : ((halfT : ℝ) - (s : ℝ)) ^ q ≤ ((t : ℝ) - (s : ℝ)) ^ q :=
        Real.rpow_le_rpow (by linarith [s.2.1, hs_ltR]) (by linarith [ht_gtR]) hq0
      have hpow2 : ((t : ℝ) - (halfT : ℝ)) ^ q ≤ ((t : ℝ) - (s : ℝ)) ^ q :=
        Real.rpow_le_rpow (by linarith [ht_gtR]) (by linarith [hs_ltR]) hq0
      have hle1 : C1 * ((halfT : ℝ) - (s : ℝ)) ^ q ≤ max C1 C2 * ((t : ℝ) - (s : ℝ)) ^ q := by
        have h1' : C1 * ((halfT : ℝ) - (s : ℝ)) ^ q ≤ C1 * ((t : ℝ) - (s : ℝ)) ^ q :=
          mul_le_mul_of_nonneg_left hpow1 hC1
        have h2' : C1 * ((t : ℝ) - (s : ℝ)) ^ q ≤ max C1 C2 * ((t : ℝ) - (s : ℝ)) ^ q :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (sub_nonneg.mpr hstR) q)
        exact h1'.trans h2'
      have hle2 : C2 * ((t : ℝ) - (halfT : ℝ)) ^ q ≤ max C1 C2 * ((t : ℝ) - (s : ℝ)) ^ q := by
        have h1' : C2 * ((t : ℝ) - (halfT : ℝ)) ^ q ≤ C2 * ((t : ℝ) - (s : ℝ)) ^ q :=
          mul_le_mul_of_nonneg_left hpow2 hC2
        have h2' : C2 * ((t : ℝ) - (s : ℝ)) ^ q ≤ max C1 C2 * ((t : ℝ) - (s : ℝ)) ^ q :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (sub_nonneg.mpr hstR) q)
        exact h1'.trans h2'
      have hmax : max (C1 * ((halfT : ℝ) - (s : ℝ)) ^ q) (C2 * ((t : ℝ) - (halfT : ℝ)) ^ q)
          ≤ max C1 C2 * ((t : ℝ) - (s : ℝ)) ^ q := max_le hle1 hle2
      exact hasPieces_of_le_bound hglue hmax

private lemma vervaatD_apply_formula (f : D 1 ℝ) (t : I) :
    vervaatD f t =
      if (vervaatTime f : ℝ) + (t : ℝ) ≤ 1 then
        f (projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ))) - ⨅ s, f s
      else
        f (projIcc 0 1 zero_le_one ((vervaatTime f : ℝ) + (t : ℝ) - 1)) +
          f ⟨1, zero_le_one, le_rfl⟩ - (⨅ s, f s) - f ⟨0, le_rfl, zero_le_one⟩ := by
  rfl

private lemma vervaatD_eq_pre (f : D 1 ℝ) (t : I)
    (ht : (t : ℝ) ≤ 1 - (vervaatTime f : ℝ)) :
    vervaatD f t =
      f ⟨(vervaatTime f : ℝ) + (t : ℝ), by linarith [t.2.1, (vervaatTime f).2.1], by linarith [ht]⟩ -
        ⨅ s, f s := by
  rw [vervaatD_apply_formula]
  have hle : (vervaatTime f : ℝ) + (t : ℝ) ≤ 1 := by linarith
  rw [ite_eq_left hle]
  have hmem : (vervaatTime f : ℝ) + (t : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [t.2.1, (vervaatTime f).2.1], hle⟩
  rw [projIcc_of_mem zero_le_one hmem]

private lemma vervaatD_eq_post (f : D 1 ℝ) (h0 : f ⟨0, le_rfl, zero_le_one⟩ = 0)
    (h1 : f ⟨1, zero_le_one, le_rfl⟩ = 0) (t : I)
    (ht : 1 - (vervaatTime f : ℝ) ≤ (t : ℝ)) :
    vervaatD f t =
      f ⟨(t : ℝ) - (1 - (vervaatTime f : ℝ)),
        by linarith [ht], by linarith [t.2.2, (vervaatTime f).2.2]⟩ -
        ⨅ s, f s := by
  rw [vervaatD_apply_formula]
  by_cases hle : (vervaatTime f : ℝ) + (t : ℝ) ≤ 1
  · have heq : (vervaatTime f : ℝ) + (t : ℝ) = 1 := by linarith
    rw [ite_eq_left hle]
    have hmem : (vervaatTime f : ℝ) + (t : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [t.2.1, (vervaatTime f).2.1], hle⟩
    rw [projIcc_of_mem zero_le_one hmem]
    have hval1 : (⟨(vervaatTime f : ℝ) + (t : ℝ), hmem⟩ : I) =
        ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext heq
    have hval2 : (⟨(t : ℝ) - (1 - (vervaatTime f : ℝ)),
        by linarith [ht], by linarith [t.2.2, (vervaatTime f).2.2]⟩ : I) =
        ⟨0, le_rfl, zero_le_one⟩ := by
      apply Subtype.ext
      linarith
    rw [hval1, hval2, h0, h1]
  · have hlt : 1 < (vervaatTime f : ℝ) + (t : ℝ) := lt_of_not_ge hle
    rw [ite_eq_right hle]
    have hmem : (vervaatTime f : ℝ) + (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [(vervaatTime f).2.1, (vervaatTime f).2.2, t.2.1, t.2.2]
    rw [projIcc_of_mem zero_le_one hmem]
    have heq2 : (⟨(vervaatTime f : ℝ) + (t : ℝ) - 1, hmem⟩ : I) =
        ⟨(t : ℝ) - (1 - (vervaatTime f : ℝ)),
          by linarith [ht], by linarith [t.2.2, (vervaatTime f).2.2]⟩ := by
      apply Subtype.ext
      ring
    rw [heq2, h0, h1]
    ring

private abbrev RatInterval (T : ℝ) :=
  {p : ℚ × ℚ // 0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) < (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ T}

private lemma nonempty_ratInterval {T : ℝ} (hT : 0 < T) : Nonempty (RatInterval T) := by
  obtain ⟨t, ht0, htT⟩ := exists_rat_btwn hT
  exact ⟨⟨(0, t), by norm_num, by simpa using ht0, le_of_lt htT⟩⟩

private def sepOrBound {T : ℝ} {N : ℕ} (g : D T ℝ) (j : Fin N → Set.Icc (0 : ℝ) T)
    (u v : ℚ) (uI vI : Set.Icc (0 : ℝ) T) (x : ℝ) : Prop :=
  (∃ i : Fin N, (u : ℝ) < (j i : ℝ) ∧ (j i : ℝ) ≤ (v : ℝ)) ∨ |g vI - g uI| ≤ x

private lemma forall_not_or_bound {T : ℝ} {N : ℕ} {j : Fin N → Set.Icc (0 : ℝ) T}
    {u v : ℚ} {uI vI : Set.Icc (0 : ℝ) T} {g : D T ℝ} {x : ℝ} :
    ((∀ i : Fin N, ¬ ((u : ℝ) < (j i : ℝ) ∧ (j i : ℝ) ≤ (v : ℝ))) → |g vI - g uI| ≤ x) ↔
      sepOrBound g j u v uI vI x := by
  unfold sepOrBound
  constructor
  · intro h
    by_cases hex : ∃ i : Fin N, (u : ℝ) < (j i : ℝ) ∧ (j i : ℝ) ≤ (v : ℝ)
    · exact Or.inl hex
    · exact Or.inr (h (fun i hi => hex ⟨i, hi⟩))
  · intro h hsep
    rcases h with ⟨i, hi⟩ | hb
    · exact (hsep i hi).elim
    · exact hb

private lemma measurableSet_sepOrBound {T : ℝ} {N : ℕ} (u v : ℚ)
    (uI vI : Set.Icc (0 : ℝ) T) (x : ℝ) :
    MeasurableSet {p : D T ℝ × (Fin N → Set.Icc (0 : ℝ) T) |
      sepOrBound p.1 p.2 u v uI vI x} := by
  have h1 : MeasurableSet {p : D T ℝ × (Fin N → Set.Icc (0 : ℝ) T) |
      ∃ i : Fin N, (u : ℝ) < (p.2 i : ℝ) ∧ (p.2 i : ℝ) ≤ (v : ℝ)} := by
    have hEq : {p : D T ℝ × (Fin N → Set.Icc (0 : ℝ) T) |
        ∃ i : Fin N, (u : ℝ) < (p.2 i : ℝ) ∧ (p.2 i : ℝ) ≤ (v : ℝ)} =
        ⋃ i : Fin N, {p : D T ℝ × (Fin N → Set.Icc (0 : ℝ) T) |
          (u : ℝ) < (p.2 i : ℝ) ∧ (p.2 i : ℝ) ≤ (v : ℝ)} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [hEq]
    apply MeasurableSet.iUnion
    intro i
    have heval : Measurable (fun p : D T ℝ × (Fin N → Set.Icc (0 : ℝ) T) => (p.2 i : ℝ)) :=
      continuous_subtype_val.measurable.comp
        ((measurable_pi_apply i).comp measurable_snd)
    exact (measurableSet_lt measurable_const heval).inter
      (measurableSet_le heval measurable_const)
  have h2 : MeasurableSet {p : D T ℝ × (Fin N → Set.Icc (0 : ℝ) T) |
      |p.1 vI - p.1 uI| ≤ x} := by
    have heval : Measurable (fun p : D T ℝ × (Fin N → Set.Icc (0 : ℝ) T) => p.1 vI - p.1 uI) :=
      ((BGW.Skorokhod.measurable_eval vI).comp measurable_fst).sub
        ((BGW.Skorokhod.measurable_eval uI).comp measurable_fst)
    have habs : Measurable (fun p : D T ℝ × (Fin N → Set.Icc (0 : ℝ) T) => |p.1 vI - p.1 uI|) :=
      (continuous_abs.measurable).comp heval
    exact measurableSet_le habs measurable_const
  exact h1.union h2

private def R {T : ℝ} (q : ℝ) (N C : ℕ) (g : D T ℝ) : Prop :=
  ∀ p : RatInterval T,
    ∃ j : Fin N → Set.Icc (0 : ℝ) T,
      ∀ (u v : ℚ) (hsu : (p.1.1 : ℝ) ≤ (u : ℝ)) (huv : (u : ℝ) ≤ (v : ℝ))
        (hvt : (v : ℝ) ≤ (p.1.2 : ℝ)),
        (∀ i : Fin N, ¬ ((u : ℝ) < (j i : ℝ) ∧ (j i : ℝ) ≤ (v : ℝ))) →
          |g ⟨(v : ℝ), by linarith [p.2.1, hsu, huv], by linarith [hvt, p.2.2.2]⟩ -
           g ⟨(u : ℝ), by linarith [p.2.1, hsu], by linarith [huv, hvt, p.2.2.2]⟩| ≤
            (C : ℝ) * ((p.1.2 : ℝ) - (p.1.1 : ℝ)) ^ q

private lemma analyticSet_R {T : ℝ} (hTpos : 0 < T) (q : ℝ) (N C : ℕ) :
    AnalyticSet {g : D T ℝ | R q N C g} := by
  classical
  have : Nonempty (RatInterval T) := nonempty_ratInterval hTpos
  have : PolishSpace (D T ℝ) := BGW.Skorokhod.polishSpace_D
  have : StandardBorelSpace (D T ℝ) := BGW.Skorokhod.standardBorelSpace_D
  have : PolishSpace (D T ℝ × (Fin N → Set.Icc (0 : ℝ) T)) := inferInstance
  have : BorelSpace (D T ℝ × (Fin N → Set.Icc (0 : ℝ) T)) := inferInstance
  let B : RatInterval T → Set (D T ℝ × (Fin N → Set.Icc (0 : ℝ) T)) := fun p =>
    ⋂ u : ℚ, ⋂ v : ℚ,
      if h : (p.1.1 : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ (p.1.2 : ℝ) then
        {tup | sepOrBound tup.1 tup.2 u v
          ⟨(u : ℝ), by linarith [p.2.1, h.1], by linarith [h.2.1, h.2.2, p.2.2.2]⟩
          ⟨(v : ℝ), by linarith [p.2.1, h.1, h.2.1], by linarith [h.2.2, p.2.2.2]⟩
          ((C : ℝ) * ((p.1.2 : ℝ) - (p.1.1 : ℝ)) ^ q)}
      else Set.univ
  have hB_meas : ∀ p : RatInterval T, MeasurableSet (B p) := by
    intro p
    apply MeasurableSet.iInter
    intro u
    apply MeasurableSet.iInter
    intro v
    by_cases h : (p.1.1 : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ (p.1.2 : ℝ)
    · rw [dite_eq_left h]
      exact measurableSet_sepOrBound u v _ _ _
    · rw [dite_eq_right h]
      exact MeasurableSet.univ
  have memB : ∀ (p : RatInterval T) (g : D T ℝ) (j : Fin N → Set.Icc (0 : ℝ) T),
      (g, j) ∈ B p ↔
        ∀ (u v : ℚ) (hsu : (p.1.1 : ℝ) ≤ (u : ℝ)) (huv : (u : ℝ) ≤ (v : ℝ))
          (hvt : (v : ℝ) ≤ (p.1.2 : ℝ)),
          sepOrBound g j u v
            ⟨(u : ℝ), by linarith [p.2.1, hsu], by linarith [huv, hvt, p.2.2.2]⟩
            ⟨(v : ℝ), by linarith [p.2.1, hsu, huv], by linarith [hvt, p.2.2.2]⟩
            ((C : ℝ) * ((p.1.2 : ℝ) - (p.1.1 : ℝ)) ^ q) := by
    intro p g j
    simp only [B, Set.mem_iInter]
    constructor
    · intro h u v hsu huv hvt
      have hcond : (p.1.1 : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ (p.1.2 : ℝ) :=
        ⟨hsu, huv, hvt⟩
      have hv : (g, j) ∈ (if h : (p.1.1 : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ (v : ℝ) ∧
          (v : ℝ) ≤ (p.1.2 : ℝ) then
          {tup | sepOrBound tup.1 tup.2 u v
            ⟨(u : ℝ), by linarith [p.2.1, h.1], by linarith [h.2.1, h.2.2, p.2.2.2]⟩
            ⟨(v : ℝ), by linarith [p.2.1, h.1, h.2.1], by linarith [h.2.2, p.2.2.2]⟩
            ((C : ℝ) * ((p.1.2 : ℝ) - (p.1.1 : ℝ)) ^ q)} else Set.univ) := h u v
      rw [dite_eq_left hcond] at hv
      exact hv
    · intro h u v
      by_cases hcond : (p.1.1 : ℝ) ≤ (u : ℝ) ∧ (u : ℝ) ≤ (v : ℝ) ∧ (v : ℝ) ≤ (p.1.2 : ℝ)
      · rw [dite_eq_left hcond]
        exact h u v hcond.1 hcond.2.1 hcond.2.2
      · rw [dite_eq_right hcond]
        exact Set.mem_univ _
  have hA_an : ∀ p : RatInterval T,
      AnalyticSet {g : D T ℝ | ∃ j : Fin N → Set.Icc (0 : ℝ) T, (g, j) ∈ B p} := by
    intro p
    have hB_an : AnalyticSet (B p) := (hB_meas p).analyticSet
    have himg := hB_an.image_of_continuous
      (continuous_fst (X := D T ℝ) (Y := Fin N → Set.Icc (0 : ℝ) T))
    convert himg using 1
    ext g
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨(g, j), hj, rfl⟩
    · rintro ⟨⟨g', j⟩, hj, hg⟩
      cases hg
      exact ⟨j, hj⟩
  have hR_eq : {g : D T ℝ | R q N C g} =
      ⋂ p : RatInterval T, {g : D T ℝ | ∃ j : Fin N → Set.Icc (0 : ℝ) T, (g, j) ∈ B p} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, R]
    constructor
    · intro h p
      obtain ⟨j, hj⟩ := h p
      refine ⟨j, (memB p g j).mpr ?_⟩
      intro u v hsu huv hvt
      exact forall_not_or_bound.mp (hj u v hsu huv hvt)
    · intro h p
      obtain ⟨j, hj⟩ := h p
      exact ⟨j, fun u v hsu huv hvt =>
        forall_not_or_bound.mpr ((memB p g j).mp hj u v hsu huv hvt)⟩
  rw [hR_eq]
  exact AnalyticSet.iInter hA_an

private lemma exists_cover_finset {α : Type*} (default : α) {J : Finset α} {N : ℕ}
    (hJ : J.card ≤ N) : ∃ j : Fin N → α, ∀ x ∈ J, ∃ i, j i = x := by
  classical
  let e := J.equivFin
  refine ⟨fun i => if h : i.val < J.card then (e.symm ⟨i.val, h⟩).val else default, ?_⟩
  intro x hx
  let k : Fin J.card := e ⟨x, hx⟩
  refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hJ⟩, ?_⟩
  simp only [dite_eq_left k.isLt]
  have hsymm : e.symm k = ⟨x, hx⟩ := by
    apply e.injective
    simp [k]
  rw [hsymm]

private lemma exists_rat_enclose {T : ℝ} (hTq : ∃ qT : ℚ, (qT : ℝ) = T)
    {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (htT : t ≤ T) :
    ∃ s' t' : ℚ, 0 ≤ (s' : ℝ) ∧ (s' : ℝ) ≤ s ∧ s - (t - s) / 2 < (s' : ℝ) ∧
      t ≤ (t' : ℝ) ∧ (t' : ℝ) ≤ T ∧ (t' : ℝ) < t + (t - s) / 2 := by
  obtain ⟨qT, hqT⟩ := hTq
  have hs' : ∃ s' : ℚ, (s' : ℝ) ≤ s ∧ 0 ≤ (s' : ℝ) ∧ s - (t - s) / 2 < (s' : ℝ) := by
    by_cases hs : s = 0
    · exact ⟨0, by simp [hs], by norm_num, by linarith⟩
    · have hlt : max 0 (s - (t - s) / 2) < s :=
        max_lt (lt_of_le_of_ne hs0 (Ne.symm hs)) (by linarith)
      obtain ⟨s', hs'_gt, hs'_lt⟩ := exists_rat_btwn hlt
      refine ⟨s', le_of_lt hs'_lt, ?_, ?_⟩
      · exact le_trans (le_max_left _ _) (le_of_lt hs'_gt)
      · exact lt_of_le_of_lt (le_max_right _ _) hs'_gt
  obtain ⟨s', hs'_le_s, hs'_nonneg, hs'_gt⟩ := hs'
  have ht' : ∃ t' : ℚ, t ≤ (t' : ℝ) ∧ (t' : ℝ) ≤ T ∧ (t' : ℝ) < t + (t - s) / 2 := by
    by_cases ht : t = T
    · exact ⟨qT, by linarith [hqT, ht], by linarith [hqT], by linarith [hqT, ht]⟩
    · have hT_gt_t : t < T := lt_of_le_of_ne htT ht
      have hlt : t < min T (t + (t - s) / 2) := lt_min hT_gt_t (by linarith)
      obtain ⟨t', ht'_gt, ht'_lt⟩ := exists_rat_btwn hlt
      refine ⟨t', le_of_lt ht'_gt, ?_, ?_⟩
      · exact le_of_lt (lt_of_lt_of_le ht'_lt (min_le_left _ _))
      · exact lt_of_lt_of_le ht'_lt (min_le_right _ _)
  obtain ⟨t', ht_le_t', ht'_le_T, ht'_lt⟩ := ht'
  refine ⟨s', t', hs'_nonneg, hs'_le_s, hs'_gt, ht_le_t', ht'_le_T, ht'_lt⟩

private lemma bound_enlarge {C : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {d d' : ℝ}
    (hd'0 : 0 ≤ d') (hd0 : 0 ≤ d) (hd : d' ≤ 2 * d) :
    (C : ℝ) * d' ^ q ≤ 2 * (C : ℝ) * d ^ q := by
  have hpow : d' ^ q ≤ (2 * d) ^ q := Real.rpow_le_rpow hd'0 hd hq0
  have hmul : (2 * d) ^ q = (2 : ℝ) ^ q * d ^ q := Real.mul_rpow (by norm_num) hd0
  have h2q : (2 : ℝ) ^ q ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq1
  have h2' : (2 : ℝ) ^ q * d ^ q ≤ 2 * d ^ q :=
    mul_le_mul_of_nonneg_right h2q (Real.rpow_nonneg hd0 q)
  calc
    (C : ℝ) * d' ^ q ≤ (C : ℝ) * ((2 * d) ^ q) :=
      mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C)
    _ = (C : ℝ) * ((2 : ℝ) ^ q * d ^ q) := by rw [hmul]
    _ ≤ (C : ℝ) * (2 * d ^ q) := mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg C)
    _ = 2 * (C : ℝ) * d ^ q := by ring


private lemma tendsto_rightContinuous_of_tendsto_ge {T : ℝ} {g : D T ℝ}
    {a : Set.Icc (0 : ℝ) T} {u : ℕ → Set.Icc (0 : ℝ) T}
    (hu : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (a : ℝ))) (hge : ∀ n, a ≤ u n) :
    Tendsto (fun n => g (u n)) atTop (𝓝 (g a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousWithinAt g (Set.Ioi a) a :=
    (BGW.Skorokhod.isCadlag g).isRightContinuous a
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδpos, hδ⟩ := hcont ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu δ hδpos
  refine ⟨N, fun n hn => ?_⟩
  have hdistR : dist (u n : ℝ) (a : ℝ) < δ := hN n hn
  have hdist : dist (u n) a < δ := by simpa only [Subtype.dist_eq] using hdistR
  by_cases heq : u n = a
  · rw [heq]
    simpa using hε
  · have hlt : a < u n := lt_of_le_of_ne (hge n) (Ne.symm heq)
    exact hδ hlt hdist

private lemma hasPieces_rat_to_real {T : ℝ} {g : D T ℝ} {N : ℕ} {s' t' : ℚ} {x : ℝ}
    (hs'0 : 0 ≤ (s' : ℝ)) (_hst : (s' : ℝ) < (t' : ℝ)) (ht'T : (t' : ℝ) ≤ T)
    (j : Fin N → Set.Icc (0 : ℝ) T) (hx : 0 ≤ x)
    (hrat : ∀ (u v : ℚ) (hsu : (s' : ℝ) ≤ (u : ℝ)) (huv : (u : ℝ) ≤ (v : ℝ))
      (hvt : (v : ℝ) ≤ (t' : ℝ)),
      (∀ i : Fin N, ¬ ((u : ℝ) < (j i : ℝ) ∧ (j i : ℝ) ≤ (v : ℝ))) →
      |g ⟨(v : ℝ), by linarith [hs'0, hsu, huv], by linarith [hvt, ht'T]⟩ -
       g ⟨(u : ℝ), by linarith [hs'0, hsu], by linarith [huv, hvt, ht'T]⟩| ≤ x) :
    ∀ u v : Set.Icc (0 : ℝ) T, (s' : ℝ) ≤ (u : ℝ) → (u : ℝ) ≤ (v : ℝ) → (v : ℝ) ≤ (t' : ℝ) →
      (∀ i : Fin N, ¬ ((u : ℝ) < (j i : ℝ) ∧ (j i : ℝ) ≤ (v : ℝ))) → |g v - g u| ≤ x := by
  classical
  intro u v hsu huv hvt hsep
  rcases lt_or_eq_of_le huv with huv_lt | huv_eq
  · have huv_ltR : (u : ℝ) < (v : ℝ) := huv_lt
    have hδ : ∃ δ : ℝ, 0 < δ ∧
        ∀ i : Fin N, (v : ℝ) < (j i : ℝ) → (v : ℝ) + δ ≤ (j i : ℝ) := by
      by_cases h : ∃ i : Fin N, (v : ℝ) < (j i : ℝ)
      · let S : Finset ℝ :=
          (Finset.univ.filter (fun i : Fin N => (v : ℝ) < (j i : ℝ))).image
            (fun i => (j i : ℝ) - (v : ℝ))
        have hSne : S.Nonempty := by
          obtain ⟨i, hi⟩ := h
          exact ⟨(j i : ℝ) - (v : ℝ), Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
        refine ⟨S.min' hSne, ?_, ?_⟩
        · obtain ⟨i, hi_filter, hi_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
          have hvi : (v : ℝ) < (j i : ℝ) := (Finset.mem_filter.mp hi_filter).2
          rw [← hi_eq]
          linarith
        · intro i hi
          have hmem : (j i : ℝ) - (v : ℝ) ∈ S :=
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
          have hmin := Finset.min'_le S ((j i : ℝ) - (v : ℝ)) hmem
          linarith
      · refine ⟨1, zero_lt_one, ?_⟩
        intro i hi
        exact (h ⟨i, hi⟩).elim
    obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ
    have hε : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun n => by positivity
    have hstep : ∀ n : ℕ, ∃ r w : ℚ,
        (s' : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (w : ℝ) ∧ (w : ℝ) ≤ (t' : ℝ) ∧
        (u : ℝ) < (r : ℝ) ∧ (r : ℝ) < (u : ℝ) + 1 / ((n : ℝ) + 1) ∧
        (v : ℝ) ≤ (w : ℝ) ∧ (w : ℝ) < (v : ℝ) + min δ (1 / ((n : ℝ) + 1)) ∧
        (∀ i : Fin N, ¬ ((r : ℝ) < (j i : ℝ) ∧ (j i : ℝ) ≤ (w : ℝ))) := by
      intro n
      have hub_r : (u : ℝ) < min (v : ℝ) ((u : ℝ) + 1 / ((n : ℝ) + 1)) :=
        lt_min huv_ltR (by linarith [hε n])
      obtain ⟨r, hr_u, hr_lt⟩ := exists_rat_btwn hub_r
      have hr_v : (r : ℝ) < (v : ℝ) := lt_of_lt_of_le hr_lt (min_le_left _ _)
      have hr_step : (r : ℝ) < (u : ℝ) + 1 / ((n : ℝ) + 1) :=
        lt_of_lt_of_le hr_lt (min_le_right _ _)
      have hs'r : (s' : ℝ) ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt hsu hr_u)
      have hno_of : ∀ (w : ℚ), (v : ℝ) ≤ (w : ℝ) →
          (w : ℝ) < (v : ℝ) + min δ (1 / ((n : ℝ) + 1)) →
          (∀ i : Fin N, ¬ ((r : ℝ) < (j i : ℝ) ∧ (j i : ℝ) ≤ (w : ℝ))) := by
        intro w hvw hwmin i hcon
        have h1 : (u : ℝ) < (j i : ℝ) := lt_trans hr_u hcon.1
        have h2 : (v : ℝ) < (j i : ℝ) := by
          by_contra hle
          exact hsep i ⟨h1, le_of_not_gt hle⟩
        have hδi : (v : ℝ) + δ ≤ (j i : ℝ) := hδ_le i h2
        have hwδ : (w : ℝ) < (v : ℝ) + δ :=
          lt_of_lt_of_le hwmin (by linarith [min_le_left δ (1 / ((n : ℝ) + 1))])
        linarith [hcon.2, hδi, hwδ]
      by_cases hvt_eq : (v : ℝ) = (t' : ℝ)
      · let w : ℚ := t'
        have hvw : (v : ℝ) ≤ (w : ℝ) := by change (v : ℝ) ≤ (t' : ℝ); exact le_of_eq hvt_eq
        have hwt : (w : ℝ) ≤ (t' : ℝ) := le_rfl
        have hwmin : (w : ℝ) < (v : ℝ) + min δ (1 / ((n : ℝ) + 1)) := by
          change (t' : ℝ) < (v : ℝ) + min δ (1 / ((n : ℝ) + 1))
          rw [hvt_eq]
          linarith [lt_min hδ_pos (hε n)]
        refine ⟨r, w, hs'r, le_of_lt (hr_v.trans_le hvw), hwt, hr_u, hr_step, hvw, hwmin, ?_⟩
        exact hno_of w hvw hwmin
      · have hvt_lt : (v : ℝ) < (t' : ℝ) := lt_of_le_of_ne hvt hvt_eq
        have hminpos : 0 < min δ (1 / ((n : ℝ) + 1)) := lt_min hδ_pos (hε n)
        have hub_w : (v : ℝ) < min (t' : ℝ) ((v : ℝ) + min δ (1 / ((n : ℝ) + 1))) :=
          lt_min hvt_lt (by linarith)
        obtain ⟨w, hw_v, hw_lt⟩ := exists_rat_btwn hub_w
        have hwt : (w : ℝ) ≤ (t' : ℝ) := le_of_lt (lt_of_lt_of_le hw_lt (min_le_left _ _))
        have hwmin : (w : ℝ) < (v : ℝ) + min δ (1 / ((n : ℝ) + 1)) :=
          lt_of_lt_of_le hw_lt (min_le_right _ _)
        have hvw : (v : ℝ) ≤ (w : ℝ) := le_of_lt hw_v
        refine ⟨r, w, hs'r, le_of_lt (hr_v.trans_le hvw), hwt, hr_u, hr_step, hvw, hwmin, ?_⟩
        exact hno_of w hvw hwmin
    choose r w hr using hstep
    have hr_ge_s' (n : ℕ) : (s' : ℝ) ≤ (r n : ℝ) := (hr n).1
    have hr_le_w (n : ℕ) : (r n : ℝ) ≤ (w n : ℝ) := (hr n).2.1
    have hw_le_t' (n : ℕ) : (w n : ℝ) ≤ (t' : ℝ) := (hr n).2.2.1
    have hu_lt_r (n : ℕ) : (u : ℝ) < (r n : ℝ) := (hr n).2.2.2.1
    have hr_lt_step (n : ℕ) : (r n : ℝ) < (u : ℝ) + 1 / ((n : ℝ) + 1) := (hr n).2.2.2.2.1
    have hv_le_w (n : ℕ) : (v : ℝ) ≤ (w n : ℝ) := (hr n).2.2.2.2.2.1
    have hw_lt_min (n : ℕ) :
        (w n : ℝ) < (v : ℝ) + min δ (1 / ((n : ℝ) + 1)) := (hr n).2.2.2.2.2.2.1
    have hno (n : ℕ) : ∀ i : Fin N,
        ¬ ((r n : ℝ) < (j i : ℝ) ∧ (j i : ℝ) ≤ (w n : ℝ)) := (hr n).2.2.2.2.2.2.2
    let rI : ℕ → Set.Icc (0 : ℝ) T := fun n =>
      ⟨(r n : ℝ), hs'0.trans (hr_ge_s' n),
        (le_trans (hr_le_w n) (hw_le_t' n)).trans ht'T⟩
    let wI : ℕ → Set.Icc (0 : ℝ) T := fun n =>
      ⟨(w n : ℝ), (hs'0.trans (hsu.trans huv)).trans (hv_le_w n),
        (hw_le_t' n).trans ht'T⟩
    have hbound : ∀ n : ℕ, |g (wI n) - g (rI n)| ≤ x := by
      intro n
      exact hrat (r n) (w n) (hr_ge_s' n) (hr_le_w n) (hw_le_t' n) (hno n)
    have hr_tend : Tendsto (fun n : ℕ => (r n : ℝ)) atTop (𝓝 (u : ℝ)) := by
      have hupper : Tendsto (fun n : ℕ => (u : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (u : ℝ)) := by
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
      · intro n; exact le_of_lt (hu_lt_r n)
      · intro n; exact le_of_lt (hr_lt_step n)
    have hw_tend : Tendsto (fun n : ℕ => (w n : ℝ)) atTop (𝓝 (v : ℝ)) := by
      have hupper : Tendsto (fun n : ℕ => (v : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (v : ℝ)) := by
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
      · intro n; exact hv_le_w n
      · intro n
        have h := hw_lt_min n
        have hle : min δ (1 / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
        linarith
    have hrI_tend : Tendsto (fun n => (rI n : ℝ)) atTop (𝓝 (u : ℝ)) := hr_tend
    have hwI_tend : Tendsto (fun n => (wI n : ℝ)) atTop (𝓝 (v : ℝ)) := hw_tend
    have hgr : Tendsto (fun n => g (rI n)) atTop (𝓝 (g u)) :=
      tendsto_rightContinuous_of_tendsto_ge hrI_tend (fun n => le_of_lt (hu_lt_r n))
    have hgw : Tendsto (fun n => g (wI n)) atTop (𝓝 (g v)) :=
      tendsto_rightContinuous_of_tendsto_ge hwI_tend (fun n => hv_le_w n)
    have hsub : Tendsto (fun n => g (wI n) - g (rI n)) atTop (𝓝 (g v - g u)) :=
      hgw.sub hgr
    have hlow : -x ≤ g v - g u :=
      ge_of_tendsto hsub (Eventually.of_forall fun n => (abs_le.mp (hbound n)).1)
    have hhigh : g v - g u ≤ x :=
      le_of_tendsto hsub (Eventually.of_forall fun n => (abs_le.mp (hbound n)).2)
    exact abs_le.mpr ⟨hlow, hhigh⟩
  · have huv_eqR : (u : ℝ) = (v : ℝ) := huv_eq
    have huv_eq' : u = v := Subtype.ext huv_eqR
    subst v
    simpa using hx

private lemma pieceHolderOn_to_R {T : ℝ} {g : D T ℝ} {q : ℝ} (h : PieceHolderOn g q) :
    ∃ N C : ℕ, R q N C g := by
  classical
  obtain ⟨N₀, C₀, hNC⟩ := h
  let C : ℕ := ⌈max C₀ 0⌉₊
  refine ⟨N₀, C, ?_⟩
  intro p
  let sI : Set.Icc (0 : ℝ) T :=
    ⟨(p.1.1 : ℝ), p.2.1, le_trans (le_of_lt p.2.2.1) p.2.2.2⟩
  let tI : Set.Icc (0 : ℝ) T :=
    ⟨(p.1.2 : ℝ), le_trans p.2.1 (le_of_lt p.2.2.1), p.2.2.2⟩
  have hstI : sI ≤ tI := le_of_lt p.2.2.1
  obtain ⟨J, hJcard, hJprop⟩ := hNC sI tI hstI
  obtain ⟨j, hjcover⟩ := exists_cover_finset sI hJcard
  refine ⟨j, ?_⟩
  intro u v hsu huv hvt hsep
  let uI : Set.Icc (0 : ℝ) T :=
    ⟨(u : ℝ), by linarith [p.2.1, hsu], by linarith [huv, hvt, p.2.2.2]⟩
  let vI : Set.Icc (0 : ℝ) T :=
    ⟨(v : ℝ), by linarith [p.2.1, hsu, huv], by linarith [hvt, p.2.2.2]⟩
  have hsepJ : ∀ j' ∈ J, ¬ (uI < j' ∧ j' ≤ vI) := by
    intro j' hj' hcon
    obtain ⟨i, hi⟩ := hjcover j' hj'
    apply hsep i
    rw [hi]
    exact hcon
  have hbound := hJprop uI vI hsu huv hvt hsepJ
  have hbase : 0 ≤ ((p.1.2 : ℝ) - (p.1.1 : ℝ)) ^ q :=
    Real.rpow_nonneg (le_of_lt (sub_pos.mpr p.2.2.1)) q
  have hle : C₀ * ((p.1.2 : ℝ) - (p.1.1 : ℝ)) ^ q ≤
      (C : ℝ) * ((p.1.2 : ℝ) - (p.1.1 : ℝ)) ^ q :=
    mul_le_mul_of_nonneg_right
      (le_trans (le_max_left C₀ 0) (Nat.le_ceil (max C₀ 0))) hbase
  change |g vI - g uI| ≤ (C : ℝ) * ((p.1.2 : ℝ) - (p.1.1 : ℝ)) ^ q
  exact hbound.trans hle

private lemma pieceHolderOn_of_R {T : ℝ} {g : D T ℝ} {q : ℝ} (hTq : ∃ qT : ℚ, (qT : ℝ) = T)
    (hq0 : 0 < q) (hq1 : q ≤ 1) {N C : ℕ} (hR : R q N C g) : PieceHolderOn g q := by
  classical
  refine ⟨N, 2 * (C : ℝ), ?_⟩
  intro s t hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · refine ⟨∅, by simp, ?_⟩
    intro u v hu huv hv _
    have hu_s : u = s := le_antisymm (huv.trans hv) hu
    have hv_s : v = s := le_antisymm hv (hu.trans huv)
    subst u
    subst v
    simp [Real.zero_rpow (ne_of_gt hq0)]
  · have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hstR : (s : ℝ) < (t : ℝ) := hlt
    have htT : (t : ℝ) ≤ T := t.2.2
    obtain ⟨s', t', hs'0, hs's, hs'gt, hst', ht'T, ht'lt⟩ :=
      exists_rat_enclose hTq hs0 hstR htT
    have hs't' : (s' : ℝ) < (t' : ℝ) := lt_of_le_of_lt hs's (hstR.trans_le hst')
    let p : RatInterval T := ⟨(s', t'), hs'0, hs't', ht'T⟩
    obtain ⟨j, hj⟩ := hR p
    let x : ℝ := (C : ℝ) * ((t' : ℝ) - (s' : ℝ)) ^ q
    have hx : 0 ≤ x :=
      mul_nonneg (Nat.cast_nonneg C) (Real.rpow_nonneg (sub_nonneg.mpr hs't'.le) q)
    have hreal := hasPieces_rat_to_real hs'0 hs't' ht'T j hx hj
    let J : Finset (Set.Icc (0 : ℝ) T) := Finset.univ.image j
    refine ⟨J, ?_, ?_⟩
    · have hcard : J.card ≤ N := Finset.card_image_le.trans (by simp)
      exact hcard
    · intro u v hsu huv hvt hsep
      have hsep_j : ∀ i : Fin N,
          ¬ ((u : ℝ) < (j i : ℝ) ∧ (j i : ℝ) ≤ (v : ℝ)) := by
        intro i hcon
        exact hsep (j i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hcon
      have hbound := hreal u v (le_trans hs's hsu) huv (le_trans hvt hst') hsep_j
      have hd'0 : 0 ≤ (t' : ℝ) - (s' : ℝ) := sub_nonneg.mpr hs't'.le
      have hd0 : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr hstR.le
      have hd : (t' : ℝ) - (s' : ℝ) ≤ 2 * ((t : ℝ) - (s : ℝ)) := by
        by_cases hs_zero : (s : ℝ) = 0
        · have hs'_zero : (s' : ℝ) = 0 :=
            le_antisymm (by rwa [hs_zero] at hs's) hs'0
          rw [hs_zero] at ht'lt
          rw [hs'_zero, hs_zero]
          linarith [ht'lt, hstR]
        · linarith [ht'lt, hs'gt]
      exact hbound.trans (bound_enlarge (le_of_lt hq0) hq1 hd'0 hd0 hd)

private lemma pieceHolderOn_iff_exists_R {T : ℝ} {g : D T ℝ} {q : ℝ}
    (hTq : ∃ qT : ℚ, (qT : ℝ) = T) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    PieceHolderOn g q ↔ ∃ N C : ℕ, R q N C g :=
  ⟨pieceHolderOn_to_R, fun ⟨_, _, hR⟩ => pieceHolderOn_of_R hTq hq0 hq1 hR⟩

private lemma analyticSet_pieceHolderOn {T : ℝ} (hTpos : 0 < T)
    (hTq : ∃ qT : ℚ, (qT : ℝ) = T) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    AnalyticSet {g : D T ℝ | PieceHolderOn g q} := by
  have hEq : {g : D T ℝ | PieceHolderOn g q} =
      ⋃ p : ℕ × ℕ, {g : D T ℝ | R q p.1 p.2 g} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Prod.exists]
    exact pieceHolderOn_iff_exists_R hTq hq0 hq1
  rw [hEq]
  exact AnalyticSet.iUnion fun p => analyticSet_R hTpos q p.1 p.2

private lemma nullMeasurableSet_pieceHolderOn {T : ℝ} (hTpos : 0 < T)
    (hTq : ∃ qT : ℚ, (qT : ℝ) = T) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (μ : Measure (D T ℝ)) [IsFiniteMeasure μ] :
    NullMeasurableSet {g : D T ℝ | PieceHolderOn g q} μ :=
  nullMeasurableSet_of_analyticSet (analyticSet_pieceHolderOn hTpos hTq hq0 hq1) μ

private lemma ae_of_ae_map_of_nullMeasurableSet {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {f : α → β} (hf : Measurable f) {s : Set β}
    (hs : NullMeasurableSet s (μ.map f)) (h : ∀ᵐ x ∂μ, f x ∈ s) :
    ∀ᵐ y ∂μ.map f, y ∈ s := by
  obtain ⟨t, hsub, htm, hte⟩ := hs.exists_measurable_superset_ae_eq
  have hνt : ∀ᵐ y ∂μ.map f, y ∈ t := by
    change t ∈ ae (μ.map f)
    rw [mem_ae_map_iff hf.aemeasurable htm]
    filter_upwards [h] with x hx
    exact hsub hx
  filter_upwards [hνt, hte] with y hyt hyiff
  exact hyiff.mp hyt

private lemma ae_of_ae_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {s : Set β}
    (h : ∀ᵐ y ∂μ.map f, y ∈ s) : ∀ᵐ x ∂μ, f x ∈ s := by
  rw [ae_iff] at h ⊢
  have h' := (hf.quasiMeasurePreserving μ).preimage_null h
  simpa only [Set.preimage_ofPred_eq] using h'

private lemma ae_of_le_smul_ae {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {M : ℝ≥0∞} (hle : μ ≤ M • ν) {s : Set α}
    (hs : NullMeasurableSet s ν) (hν : ∀ᵐ x ∂ν, x ∈ s) : ∀ᵐ x ∂μ, x ∈ s := by
  obtain ⟨t, hsub, htm, hte⟩ := hs.exists_measurable_superset_ae_eq
  have hνt : ∀ᵐ x ∂ν, x ∈ t := hν.mono hsub
  have hνtc : ν tᶜ = 0 := ae_iff.mp hνt
  have hνsc : ν sᶜ = 0 := ae_iff.mp hν
  have hμtc : μ tᶜ = 0 := by
    have h := (Measure.le_iff'.mp hle) tᶜ
    rw [Measure.smul_apply, smul_eq_mul, hνtc, mul_zero] at h
    exact le_antisymm h bot_le
  have hμts : μ (t ∩ sᶜ) = 0 := by
    have h := (Measure.le_iff'.mp hle) (t ∩ sᶜ)
    have hνts : ν (t ∩ sᶜ) = 0 :=
      le_antisymm ((measure_mono (fun x hx => hx.2)).trans_eq hνsc) bot_le
    rw [Measure.smul_apply, smul_eq_mul, hνts, mul_zero] at h
    exact le_antisymm h bot_le
  have hμs : μ sᶜ = 0 := by
    have hsub' : sᶜ ⊆ tᶜ ∪ (t ∩ sᶜ) := by
      intro x hx
      by_cases hxt : x ∈ t
      · exact Or.inr ⟨hxt, hx⟩
      · exact Or.inl hxt
    have h1 : μ sᶜ ≤ μ (tᶜ ∪ (t ∩ sᶜ)) := measure_mono hsub'
    have h2 : μ (tᶜ ∪ (t ∩ sᶜ)) ≤ μ tᶜ + μ (t ∩ sᶜ) := measure_union_le _ _
    have h3 : μ tᶜ + μ (t ∩ sᶜ) = 0 := by rw [hμtc, hμts, add_zero]
    exact le_antisymm (h1.trans (h2.trans_eq h3)) bot_le
  rw [ae_iff]
  change μ sᶜ = 0
  exact hμs

private lemma restrictHalf_dloc_restrict (f : DLoc) :
    BGW.Skorokhod.restrict (T := 1) (a := halfT) halfT_le_one (DLoc.restrict 1 f) =
      DLoc.restrict (1 / 2 : ℝ≥0) f := by
  ext t
  rfl

private lemma pieceHolder_vervaatD {f : D 1 ℝ} {q : ℝ}
    (hf0 : f ⟨0, le_rfl, zero_le_one⟩ = 0)
    (hf1 : f ⟨1, zero_le_one, le_rfl⟩ = 0) (hq0 : 0 < q)
    (h : PieceHolder f q) : PieceHolder (vervaatD f) q := by
  classical
  obtain ⟨N, C₀, hNC₀⟩ := h
  let C : ℝ := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hNC : ∀ s t : I, s ≤ t →
      HasPieces (fun u : I => f u) s t N (C * ((t : ℝ) - s) ^ q) := by
    intro s t hst
    have hbase : 0 ≤ ((t : ℝ) - s) ^ q := Real.rpow_nonneg (sub_nonneg.mpr hst) q
    exact hasPieces_of_le_bound (hNC₀ s t hst)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hbase)
  let g : ℝ := (vervaatTime f : ℝ)
  have hg0 : 0 ≤ g := (vervaatTime f).2.1
  have hg1 : g ≤ 1 := (vervaatTime f).2.2
  let t0 : ℝ := 1 - g
  have ht0_nonneg : 0 ≤ t0 := by dsimp [t0]; linarith
  have ht0_le_one : t0 ≤ 1 := by dsimp [t0]; linarith
  have ht0_eq : g + t0 = 1 := by dsimp [t0]; ring
  let t0I : I := ⟨t0, ht0_nonneg, ht0_le_one⟩
  refine ⟨2 * N + 1, C, ?_⟩
  intro s t hst
  rcases eq_or_lt_of_le hst with hst_eq | hst_lt
  · subst t
    refine ⟨∅, by simp, ?_⟩
    intro u v hu huv hv _
    have hu_s : u = s := le_antisymm (huv.trans hv) hu
    have hv_s : v = s := le_antisymm hv (hu.trans huv)
    subst u
    subst v
    have hnn : 0 ≤ C * (((s : ℝ) - (s : ℝ)) ^ q) :=
      mul_nonneg hC (Real.rpow_nonneg (sub_self (s : ℝ) ▸ le_rfl) q)
    simpa using hnn
  · have hstR : (s : ℝ) < (t : ℝ) := hst_lt
    have hstRle : (s : ℝ) ≤ (t : ℝ) := hstR.le
    let sPre : I := ⟨min 1 (g + (s : ℝ)),
      le_min (by norm_num) (by linarith [s.2.1, hg0]), min_le_left _ _⟩
    let tPre : I := ⟨g + min (t : ℝ) t0, by
        have hmin : 0 ≤ min (t : ℝ) t0 := le_min t.2.1 ht0_nonneg
        linarith,
      by
        have hmin : min (t : ℝ) t0 ≤ t0 := min_le_right _ _
        linarith⟩
    let sPost : I := ⟨max 0 ((s : ℝ) - t0), le_max_left _ _,
      max_le zero_le_one (by linarith [s.2.2, ht0_nonneg])⟩
    let tPost : I := ⟨max 0 ((t : ℝ) - t0), le_max_left _ _,
      max_le zero_le_one (by linarith [t.2.2, ht0_nonneg])⟩
    have sPre_le_tPre (h : (s : ℝ) < t0) : sPre ≤ tPre := by
      change min 1 (g + (s : ℝ)) ≤ g + min (t : ℝ) t0
      have hs1 : g + (s : ℝ) < 1 := by linarith [h, ht0_eq]
      rw [min_eq_right hs1.le]
      have hmin : (s : ℝ) < min (t : ℝ) t0 := lt_min hstR h
      linarith
    have sPost_le_tPost (h : t0 < (t : ℝ)) : sPost ≤ tPost := by
      change max 0 ((s : ℝ) - t0) ≤ max 0 ((t : ℝ) - t0)
      exact max_le_max le_rfl (by linarith [hstRle])
    let preData : Finset I :=
      if h : (s : ℝ) < t0 then Classical.choose (hNC sPre tPre (sPre_le_tPre h)) else ∅
    let postData : Finset I :=
      if h : t0 < (t : ℝ) then Classical.choose (hNC sPost tPost (sPost_le_tPost h)) else ∅
    have hpre_spec (h : (s : ℝ) < t0) :
        preData.card ≤ N ∧ ∀ u' v' : I, sPre ≤ u' → u' ≤ v' → v' ≤ tPre →
          (∀ j ∈ preData, ¬ (u' < j ∧ j ≤ v')) →
          |f v' - f u'| ≤ C * ((tPre : ℝ) - (sPre : ℝ)) ^ q := by
      have hJeq : preData = Classical.choose (hNC sPre tPre (sPre_le_tPre h)) := by
        simp only [preData, dite_eq_left h]
      constructor
      · rw [hJeq]
        exact (Classical.choose_spec (hNC sPre tPre (sPre_le_tPre h))).1
      · intro u' v' hu' huv' hv' hsep'
        rw [hJeq] at hsep'
        exact (Classical.choose_spec (hNC sPre tPre (sPre_le_tPre h))).2
          u' v' hu' huv' hv' hsep'
    have hpost_spec (h : t0 < (t : ℝ)) :
        postData.card ≤ N ∧ ∀ u' v' : I, sPost ≤ u' → u' ≤ v' → v' ≤ tPost →
          (∀ j ∈ postData, ¬ (u' < j ∧ j ≤ v')) →
          |f v' - f u'| ≤ C * ((tPost : ℝ) - (sPost : ℝ)) ^ q := by
      have hJeq : postData = Classical.choose (hNC sPost tPost (sPost_le_tPost h)) := by
        simp only [postData, dite_eq_left h]
      constructor
      · rw [hJeq]
        exact (Classical.choose_spec (hNC sPost tPost (sPost_le_tPost h))).1
      · intro u' v' hu' huv' hv' hsep'
        rw [hJeq] at hsep'
        exact (Classical.choose_spec (hNC sPost tPost (sPost_le_tPost h))).2
          u' v' hu' huv' hv' hsep'
    let φ1 : I → I := fun j =>
      ⟨max 0 ((j : ℝ) - g), le_max_left _ _,
        max_le zero_le_one (by linarith [j.2.2, hg0])⟩
    let φ2 : I → I := fun j =>
      ⟨min 1 (t0 + (j : ℝ)), le_min zero_le_one (by linarith [ht0_nonneg, j.2.1]),
        min_le_left _ _⟩
    let J : Finset I := insert t0I ((preData.image φ1) ∪ (postData.image φ2))
    refine ⟨J, ?_, ?_⟩
    · have hpre_card : preData.card ≤ N := by
        by_cases h : (s : ℝ) < t0
        · exact (hpre_spec h).1
        · simp only [preData, dite_eq_right h]
          simp
      have hpost_card : postData.card ≤ N := by
        by_cases h : t0 < (t : ℝ)
        · exact (hpost_spec h).1
        · simp only [postData, dite_eq_right h]
          simp
      have hc := Finset.card_insert_le t0I ((preData.image φ1) ∪ (postData.image φ2))
      have hu := Finset.card_union_le (preData.image φ1) (postData.image φ2)
      have h1 := Finset.card_image_le (s := preData) (f := φ1)
      have h2 := Finset.card_image_le (s := postData) (f := φ2)
      dsimp only [J]
      omega
    · intro u v hsu huv hvt hsep
      rcases eq_or_lt_of_le huv with rfl | huv_lt
      · have hnn : 0 ≤ C * ((t : ℝ) - (s : ℝ)) ^ q :=
          mul_nonneg hC (Real.rpow_nonneg (sub_nonneg.mpr hstRle) q)
        simpa using hnn
      · have huv_ltR : (u : ℝ) < (v : ℝ) := huv_lt
        have hsuR : (s : ℝ) ≤ (u : ℝ) := hsu
        have huvR : (u : ℝ) ≤ (v : ℝ) := huv_ltR.le
        have hvtR : (v : ℝ) ≤ (t : ℝ) := hvt
        by_cases hv_le : (v : ℝ) ≤ t0
        · -- pre-wrap
          have hu_le_t0 : (u : ℝ) ≤ t0 :=
            le_of_lt (lt_of_lt_of_le huv_ltR hv_le)
          have hpre : (s : ℝ) < t0 :=
            lt_of_le_of_lt hsuR (lt_of_lt_of_le huv_ltR hv_le)
          let u' : I := ⟨g + (u : ℝ), by linarith [u.2.1, hg0],
            by linarith [hu_le_t0, ht0_eq]⟩
          let v' : I := ⟨g + (v : ℝ), by linarith [v.2.1, hg0],
            by linarith [hv_le, ht0_eq]⟩
          have hsPre_u' : sPre ≤ u' := by
            change min 1 (g + (s : ℝ)) ≤ g + (u : ℝ)
            have hs1 : g + (s : ℝ) < 1 := by linarith [hpre, ht0_eq]
            rw [min_eq_right hs1.le]
            linarith [hsuR]
          have hu'v' : u' ≤ v' := by
            change g + (u : ℝ) ≤ g + (v : ℝ)
            linarith [huvR]
          have hv'tPre : v' ≤ tPre := by
            change g + (v : ℝ) ≤ g + min (t : ℝ) t0
            have hmin : (v : ℝ) ≤ min (t : ℝ) t0 := le_min hvtR hv_le
            linarith
          have hsepPre : ∀ j ∈ preData, ¬ (u' < j ∧ j ≤ v') := by
            intro j hj hcon
            apply hsep (φ1 j)
              (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))
            have hgt : (u : ℝ) < max 0 ((j : ℝ) - g) := by
              have h1 : g + (u : ℝ) < (j : ℝ) := hcon.1
              have hpos : 0 < (j : ℝ) - g := by linarith [h1, u.2.1]
              rw [max_eq_right hpos.le]
              linarith
            have hle : max 0 ((j : ℝ) - g) ≤ (v : ℝ) := by
              have h2 : (j : ℝ) ≤ g + (v : ℝ) := hcon.2
              have hpos : 0 < (j : ℝ) - g := by
                have h1 : g + (u : ℝ) < (j : ℝ) := hcon.1
                linarith [h1, u.2.1]
              rw [max_eq_right hpos.le]
              linarith
            exact ⟨hgt, hle⟩
          have hbound := (hpre_spec hpre).2 u' v' hsPre_u' hu'v' hv'tPre hsepPre
          have hDu : vervaatD f u = f u' - ⨅ s, f s := by
            simpa only [u', g] using vervaatD_eq_pre f u hu_le_t0
          have hDv : vervaatD f v = f v' - ⨅ s, f s := by
            simpa only [v', g] using vervaatD_eq_pre f v hv_le
          have hdiff : vervaatD f v - vervaatD f u = f v' - f u' := by
            rw [hDv, hDu]
            ring
          rw [hdiff]
          have hbasePre : 0 ≤ (tPre : ℝ) - (sPre : ℝ) :=
            sub_nonneg.mpr (sPre_le_tPre hpre)
          have htPre_le : (tPre : ℝ) - (sPre : ℝ) ≤ (t : ℝ) - (s : ℝ) := by
            change (g + min (t : ℝ) t0) - min 1 (g + (s : ℝ)) ≤ (t : ℝ) - (s : ℝ)
            have hs1 : g + (s : ℝ) < 1 := by linarith [hpre, ht0_eq]
            rw [min_eq_right hs1.le]
            have hmin : min (t : ℝ) t0 ≤ (t : ℝ) := min_le_left _ _
            linarith
          have hpow := Real.rpow_le_rpow hbasePre htPre_le (le_of_lt hq0)
          exact hbound.trans (mul_le_mul_of_nonneg_left hpow hC)
        · by_cases hu_ge : t0 ≤ (u : ℝ)
          · -- post-wrap
            have hpost : t0 < (t : ℝ) :=
              lt_of_le_of_lt hu_ge (lt_of_lt_of_le huv_ltR hvtR)
            let u' : I := ⟨(u : ℝ) - t0, by linarith [hu_ge],
              by linarith [u.2.2, ht0_nonneg]⟩
            let v' : I := ⟨(v : ℝ) - t0, by linarith [hu_ge, huv_ltR],
              by linarith [v.2.2, ht0_nonneg]⟩
            have hsPost_u' : sPost ≤ u' := by
              change max 0 ((s : ℝ) - t0) ≤ (u : ℝ) - t0
              exact max_le (by linarith [hu_ge]) (by linarith [hsuR])
            have hu'v' : u' ≤ v' := by
              change (u : ℝ) - t0 ≤ (v : ℝ) - t0
              linarith [huvR]
            have hv'tPost : v' ≤ tPost := by
              change (v : ℝ) - t0 ≤ max 0 ((t : ℝ) - t0)
              have hpos : 0 < (t : ℝ) - t0 := by linarith [hpost]
              rw [max_eq_right hpos.le]
              linarith [hvtR]
            have hsepPost : ∀ j ∈ postData, ¬ (u' < j ∧ j ≤ v') := by
              intro j hj hcon
              apply hsep (φ2 j)
                (Finset.mem_insert_of_mem
                  (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)))
              have h1 : (u : ℝ) - t0 < (j : ℝ) := hcon.1
              have h2 : (j : ℝ) ≤ (v : ℝ) - t0 := hcon.2
              have hjle : t0 + (j : ℝ) ≤ 1 := by
                have hv1 : (v : ℝ) ≤ 1 := v.2.2
                linarith [h2, hv1, ht0_nonneg]
              have hgt : (u : ℝ) < min 1 (t0 + (j : ℝ)) := by
                rw [min_eq_right hjle]
                linarith [h1]
              have hle : min 1 (t0 + (j : ℝ)) ≤ (v : ℝ) := by
                rw [min_eq_right hjle]
                linarith [h2]
              exact ⟨hgt, hle⟩
            have hbound := (hpost_spec hpost).2 u' v' hsPost_u' hu'v' hv'tPost hsepPost
            have hDu : vervaatD f u = f u' - ⨅ s, f s := by
              simpa only [u', t0, g] using vervaatD_eq_post f hf0 hf1 u hu_ge
            have hDv : vervaatD f v = f v' - ⨅ s, f s := by
              simpa only [v', t0, g] using
                vervaatD_eq_post f hf0 hf1 v (le_trans hu_ge huvR)
            have hdiff : vervaatD f v - vervaatD f u = f v' - f u' := by
              rw [hDv, hDu]
              ring
            rw [hdiff]
            have hbasePost : 0 ≤ (tPost : ℝ) - (sPost : ℝ) :=
              sub_nonneg.mpr (le_trans hsPost_u' (le_trans hu'v' hv'tPost))
            have htPost_le : (tPost : ℝ) - (sPost : ℝ) ≤ (t : ℝ) - (s : ℝ) := by
              change max 0 ((t : ℝ) - t0) - max 0 ((s : ℝ) - t0) ≤ (t : ℝ) - (s : ℝ)
              have htpos : 0 < (t : ℝ) - t0 := by linarith [hpost]
              rw [max_eq_right htpos.le]
              have hsge : (s : ℝ) - t0 ≤ max 0 ((s : ℝ) - t0) := le_max_right _ _
              linarith
            have hpow := Real.rpow_le_rpow hbasePost htPost_le (le_of_lt hq0)
            exact hbound.trans (mul_le_mul_of_nonneg_left hpow hC)
          · -- across the wrap point
            have hu_lt_t0 : (u : ℝ) < t0 := lt_of_not_ge hu_ge
            have ht0_lt_v : t0 < (v : ℝ) := lt_of_not_ge hv_le
            have hmem : t0I ∈ J := Finset.mem_insert_self _ _
            exact (hsep t0I hmem ⟨hu_lt_t0, le_of_lt ht0_lt_v⟩).elim

/-- Almost surely, for every `0 < a < 1 / η`, the excursion varies by at most `C |t - s|^a` on `[s,t]` outside a bounded
number of times. -/
theorem IsBridgeLaw.ae_pieceHolder_vervaatD (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ∀ a : ℝ, 0 < a → a * upperIndex T.psi < 1 → PieceHolder (vervaatD f) a := by
  let Qm : Measure (D 1 ℝ) := (Q : Measure (D 1 ℝ))
  let hQT : IsBridgeLawTo X P 0 Q := {
    isProbabilityMeasure := hQ.isProbabilityMeasure
    terminal := by simpa using hQ.terminal
    prefix_law := by
      intro a ha1 ha0
      simpa only [zero_sub] using hQ.prefix_law a ha1 ha0
  }
  have hEta1 : 1 ≤ upperIndex T.psi := by
    have h := index_bounds_aux hT
    exact le_trans h.1 h.2.1
  have hEtaPos : 0 < upperIndex T.psi := lt_of_lt_of_le zero_lt_one hEta1
  have hpos : 0 < transitionDensity X P 1 0 := transitionDensity_one_pos hT hX hint 0
  obtain ⟨M, hM⟩ := exists_bridgePrefixLaw_le hX hint hpos (s := (1 / 2 : ℝ≥0)) (by norm_num)
  let F : Ω → D halfT ℝ := fun ω =>
    BGW.Skorokhod.restrict (T := 1) (a := halfT) halfT_le_one (DLoc.restrict 1 (X ω))
  have hF_meas : Measurable F :=
    (BGW.Skorokhod.measurable_restrict (T := 1) (a := halfT) halfT_le_one).comp
      ((DLoc.measurable_restrict 1).comp hX.measurable)
  have hν_eq : P.map (fun ω => DLoc.restrict (1 / 2 : ℝ≥0) (X ω)) = P.map F := by
    apply Measure.map_congr
    filter_upwards with ω
    exact (restrictHalf_dloc_restrict (X ω)).symm
  have hDom : bridgePrefixLaw X P (1 / 2 : ℝ≥0) ≤ (M : ℝ≥0∞) • P.map F := by
    rw [← hν_eq]
    exact hM (1 / 2 : ℝ≥0) (by norm_num) (by norm_num)
  have hQ_rat : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) * upperIndex T.psi < 1 →
      ∀ᵐ f ∂Qm, PieceHolder (vervaatD f) (q : ℝ) := by
    intro q hq0 hqeta
    have hq1 : (q : ℝ) ≤ 1 := by
      have hle : (q : ℝ) ≤ (q : ℝ) * upperIndex T.psi := by
        nlinarith [hEta1, hq0]
      linarith
    have hP_q : ∀ᵐ ω ∂P, PieceHolder (DLoc.restrict 1 (X ω)) (q : ℝ) := by
      filter_upwards [IsLevyProcess.ae_pieceHolder hT hX] with ω hω
      exact hω (q : ℝ) hq0 hqeta
    have hP_half : ∀ᵐ ω ∂P, PieceHolderOn (F ω) (q : ℝ) := by
      filter_upwards [hP_q] with ω hω
      exact pieceHolderOn_restrict halfT_nonneg halfT_le_one (pieceHolderOn_one_iff.mpr hω)
    have hE_null : NullMeasurableSet {g : D halfT ℝ | PieceHolderOn g (q : ℝ)} (P.map F) :=
      nullMeasurableSet_pieceHolderOn (T := halfT) (by norm_num [halfT])
        ⟨1 / 2, by norm_num [halfT]⟩ hq0 hq1 (P.map F)
    have hPmap : ∀ᵐ g ∂P.map F, PieceHolderOn g (q : ℝ) :=
      ae_of_ae_map_of_nullMeasurableSet hF_meas hE_null hP_half
    have hPref : ∀ᵐ g ∂bridgePrefixLaw X P (1 / 2 : ℝ≥0), PieceHolderOn g (q : ℝ) :=
      ae_of_le_smul_ae hDom hE_null hPmap
    have hQmap : Qm.map (BGW.Skorokhod.restrict (T := 1) (a := halfT) halfT_le_one) =
        bridgePrefixLaw X P (1 / 2 : ℝ≥0) := by
      have h := hQ.prefix_law (1 / 2 : ℝ≥0) (by norm_num [halfT]) (by norm_num)
      rw [show bridgePrefixLaw X P (1 / 2 : ℝ≥0) =
          (P.withDensity (bridgeWeight X P (1 / 2 : ℝ≥0))).map
            (fun ω => DLoc.restrict (1 / 2 : ℝ≥0) (X ω)) from rfl]
      exact h
    have hQmapAe : ∀ᵐ g ∂Qm.map (BGW.Skorokhod.restrict (T := 1) (a := halfT) halfT_le_one),
        PieceHolderOn g (q : ℝ) := by
      rw [hQmap]
      exact hPref
    have hFirst : ∀ᵐ f ∂Qm,
        PieceHolderOn (BGW.Skorokhod.restrict (T := 1) (a := halfT) halfT_le_one f) (q : ℝ) :=
      ae_of_ae_map (BGW.Skorokhod.measurable_restrict (T := 1) (a := halfT) halfT_le_one) hQmapAe
    have hHalfEq2 : (1 - (1 / 2 : ℝ)) = halfT := by norm_num [halfT]
    have hShiftLaw : Qm.map shiftHalf =
        Qm.map (BGW.Skorokhod.restrict (T := 1) (a := halfT) halfT_le_one) := by
      let si := shiftIncrementHalfRaw
      let res : D 1 ℝ → D (1 - (1 / 2 : ℝ)) ℝ :=
        BGW.Skorokhod.restrict (T := 1) (a := 1 - (1 / 2 : ℝ)) (by norm_num)
      have hRaw : Qm.map si = Qm.map res := by
        dsimp only [si, res, shiftIncrementHalfRaw]
        exact hQT.map_shiftIncrement hT hX hint (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      calc
        Qm.map shiftHalf = Qm.map (castCompactPath hHalfEq2 ∘ si) := rfl
        _ = (Qm.map si).map (castCompactPath hHalfEq2) :=
            (Measure.map_map (measurable_castCompactPath hHalfEq2)
              measurable_shiftIncrementHalfRaw).symm
        _ = (Qm.map res).map (castCompactPath hHalfEq2) := by rw [hRaw]
        _ = Qm.map (castCompactPath hHalfEq2 ∘ res) :=
            (Measure.map_map (measurable_castCompactPath hHalfEq2)
              (BGW.Skorokhod.measurable_restrict (T := 1) (a := 1 - (1 / 2 : ℝ))
                (by norm_num)))
        _ = Qm.map (BGW.Skorokhod.restrict (T := 1) (a := halfT) halfT_le_one) := by
            apply Measure.map_congr
            filter_upwards with f
            exact castCompactPath_restrict hHalfEq2 _ _ f
    have hSecondMapAe : ∀ᵐ g ∂Qm.map shiftHalf, PieceHolderOn g (q : ℝ) := by
      rw [hShiftLaw]
      exact hQmapAe
    have hSecond : ∀ᵐ f ∂Qm, PieceHolderOn (shiftHalf f) (q : ℝ) :=
      ae_of_ae_map measurable_shiftHalf hSecondMapAe
    have hBridge : ∀ᵐ f ∂Qm, PieceHolder f (q : ℝ) := by
      filter_upwards [hFirst, hSecond] with f hf1 hf2
      exact pieceHolder_of_halves (le_of_lt hq0) hf1 hf2
    filter_upwards [hBridge, IsBridgeLaw.ae_zero hX hQ, hQ.terminal] with f hf hf0 hf1
    exact pieceHolder_vervaatD hf0 hf1 hq0 hf
  have hQ_all : ∀ᵐ f ∂Qm, ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) * upperIndex T.psi < 1 →
      PieceHolder (vervaatD f) (q : ℝ) := by
    rw [ae_all_iff]
    intro q
    by_cases hgood : 0 < (q : ℝ) ∧ (q : ℝ) * upperIndex T.psi < 1
    · filter_upwards [hQ_rat q hgood.1 hgood.2] with f hf _ _
      exact hf
    · filter_upwards with f hq0 hqeta
      exact (hgood ⟨hq0, hqeta⟩).elim
  filter_upwards [hQ_all] with f hf a ha0 haeta
  have ha_lt : a < 1 / upperIndex T.psi := by
    rw [lt_div_iff₀ hEtaPos]
    exact haeta
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn ha_lt
  have hq0 : 0 < (q : ℝ) := lt_trans ha0 hq_gt
  have hqeta : (q : ℝ) * upperIndex T.psi < 1 := (lt_div_iff₀ hEtaPos).mp hq_lt
  have hPiece := hf q hq0 hqeta
  exact pieceHolder_mono_exp (le_of_lt ha0) (le_of_lt hq_gt) hPiece


end LevyMaps
