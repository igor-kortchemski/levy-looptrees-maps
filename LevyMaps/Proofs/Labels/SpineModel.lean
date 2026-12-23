module

public import LevyMaps.Proofs.Labels.GapTrace
public import BrownianMotion.Gaussian.BrownianMotion
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The Gaussian model of the labels along a spine with loops

Below a point of a looptree, the depths are split into the depths inside some loops, which are disjoint
intervals, and the other ones. The labels are built from independent Brownian motions: one for the labels outside
the loops, run with a clock, and one for each side of each loop.
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory Filter Topology

/-- The loops met below a point: the loop `i` is met between the depths `c i` and `c i + w i`, and its other side
has length `z i`. -/
structure SpineLoops (ι : Type*) where
  /-- The depth of the top of the loop. -/
  c : ι → ℝ
  /-- The length of the right side of the loop. -/
  w : ι → ℝ
  /-- The length of the left side of the loop. -/
  z : ι → ℝ
  c_nonneg : ∀ i, 0 ≤ c i
  w_pos : ∀ i, 0 < w i
  z_pos : ∀ i, 0 < z i
  disjoint : Pairwise fun i j => Disjoint (Ioo (c i) (c i + w i)) (Ioo (c j) (c j + w j))

namespace SpineLoops

variable {ι : Type*} (S : SpineLoops ι)

/-- The depths inside the loops. -/
def gaps : Set ℝ := ⋃ i, Ioo (S.c i) (S.c i + S.w i)

/-- The points of the spine: `inl h` is the point at depth `h` on the right side, and `inr (i, y)` the point of the
left side of the loop `i` at distance `y` from its top. This is the depth outside the loops. -/
noncomputable def trunk : ℝ ⊕ ι × ℝ → ℝ
  | .inl h => volume.real (Icc 0 h \ S.gaps)
  | .inr (i, _) => volume.real (Icc 0 (S.c i) \ S.gaps)

open scoped Classical in
/-- The position on the loop `r` of a point of the spine, measured from the bottom of this loop along its right
side. -/
noncomputable def position (r : ι) : ℝ ⊕ ι × ℝ → ℝ
  | .inl h => S.w r - volume.real (Icc 0 h ∩ Ioo (S.c r) (S.c r + S.w r))
  | .inr (i, y) => if r = i then S.w r + y else
      S.w r - volume.real (Icc 0 (S.c i) ∩ Ioo (S.c r) (S.c r + S.w r))

/-- The points of the spine up to depth `H`. -/
def Valid (H : ℝ) : ℝ ⊕ ι × ℝ → Prop
  | .inl h => 0 ≤ h ∧ h ≤ H
  | .inr (i, y) => 0 ≤ y ∧ y ≤ S.z i

/-- The variance of the difference of the labels of two points of the spine. -/
noncomputable def labelVar (p q : ℝ ⊕ ι × ℝ) : ℝ :=
  1 / 3 * |S.trunk p - S.trunk q| +
    ∑' r, (|S.position r p - S.position r q| - (S.position r p - S.position r q) ^ 2 / (S.w r + S.z r))


/-! ### The clock -/

lemma gaps_eq_iUnion (S : SpineLoops ι) :
    S.gaps = ⋃ i, Ioo (S.c i) (S.c i + S.w i) := rfl

lemma mem_gaps_iff {S : SpineLoops ι} {h : ℝ} :
    h ∈ S.gaps ↔ ∃ i, h ∈ Ioo (S.c i) (S.c i + S.w i) := by
  simp [gaps]

lemma gaps_open (S : SpineLoops ι) : IsOpen S.gaps := by
  rw [gaps_eq_iUnion]
  exact isOpen_iUnion (fun i => isOpen_Ioo)

lemma gap_unique {S : SpineLoops ι} {h : ℝ} {i j : ι}
    (hi : h ∈ Ioo (S.c i) (S.c i + S.w i))
    (hj : h ∈ Ioo (S.c j) (S.c j + S.w j)) : i = j := by
  by_contra hij
  have hdisj := S.disjoint hij
  exact Set.disjoint_left.mp hdisj hi hj

lemma c_not_mem_gaps (S : SpineLoops ι) (i : ι) : S.c i ∉ S.gaps := by
  rw [mem_gaps_iff]
  rintro ⟨j, hj⟩
  by_cases hji : j = i
  · subst hji
    exact (lt_irrefl _ hj.1)
  · set ε : ℝ := min (S.w i) (S.c j + S.w j - S.c i)
    have hεpos : 0 < ε := lt_min (S.w_pos i) (by linarith [hj.2])
    have hmem_i : S.c i + ε / 2 ∈ Ioo (S.c i) (S.c i + S.w i) := by
      constructor <;> nlinarith [hεpos, min_le_left (S.w i) (S.c j + S.w j - S.c i)]
    have hmem_j : S.c i + ε / 2 ∈ Ioo (S.c j) (S.c j + S.w j) := by
      constructor <;> nlinarith [hεpos, min_le_right (S.w i) (S.c j + S.w j - S.c i), hj.1, hj.2]
    have hij : i ≠ j := fun h => hji h.symm
    exact Set.disjoint_left.mp (S.disjoint hij) hmem_i hmem_j

lemma end_not_mem_gaps (S : SpineLoops ι) (i : ι) :
    S.c i + S.w i ∉ S.gaps := by
  rw [mem_gaps_iff]
  rintro ⟨j, hj⟩
  by_cases hji : j = i
  · subst hji
    exact (lt_irrefl _ hj.2)
  · set a : ℝ := max (S.c i) (S.c j)
    have ha_lt : a < min (S.c i + S.w i) (S.c j + S.w j) := by
      refine max_lt ?_ ?_
      · exact lt_min (by linarith [S.w_pos i]) (by linarith [hj.2, S.w_pos i])
      · exact lt_min hj.1 (by linarith [S.w_pos j])
    have hmem_i : (a + min (S.c i + S.w i) (S.c j + S.w j)) / 2 ∈
        Ioo (S.c i) (S.c i + S.w i) := by
      constructor <;> linarith [ha_lt, le_max_left (S.c i) (S.c j),
        min_le_left (S.c i + S.w i) (S.c j + S.w j)]
    have hmem_j : (a + min (S.c i + S.w i) (S.c j + S.w j)) / 2 ∈
        Ioo (S.c j) (S.c j + S.w j) := by
      constructor <;> linarith [ha_lt, le_max_right (S.c i) (S.c j),
        min_le_right (S.c i + S.w i) (S.c j + S.w j)]
    have hij : i ≠ j := fun h => hji h.symm
    exact Set.disjoint_left.mp (S.disjoint hij) hmem_i hmem_j

lemma volume_Icc_ne_top (a b : ℝ) : volume (Icc a b) ≠ (⊤ : ENNReal) :=
  (isCompact_Icc (a := a) (b := b)).measure_lt_top.ne

lemma summable_w (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) : Summable S.w := by
  refine summable_of_sum_le (c := H) (fun i => (S.w_pos i).le) ?_
  intro s
  let g : ι → Set ℝ := fun i => Ioo (S.c i) (S.c i + S.w i)
  have hmeas : ∀ i ∈ s, MeasurableSet (g i) := fun i _ => measurableSet_Ioo
  have hpair : (s : Set ι).PairwiseDisjoint g := by
    intro i _ j _ hij
    exact S.disjoint hij
  have hsub : (⋃ i ∈ s, g i) ⊆ Icc 0 H := by
    intro x hx
    rw [mem_iUnion₂] at hx
    obtain ⟨i, _, hi⟩ := hx
    exact ⟨le_trans (S.c_nonneg i) (le_of_lt hi.1), le_trans (le_of_lt hi.2) (hS i)⟩
  have hfin : ∀ i ∈ s, volume (g i) ≠ (⊤ : ENNReal) := fun i hi => by
    exact ne_top_of_le_ne_top (volume_Icc_ne_top 0 H)
      (measure_mono fun x hx => hsub (mem_iUnion₂.mpr ⟨i, hi, hx⟩))
  have hunion : volume.real (⋃ i ∈ s, g i) = ∑ i ∈ s, S.w i := by
    rw [measureReal_biUnion_finset hpair hmeas hfin]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : S.c i ≤ S.c i + S.w i := by linarith [S.w_pos i]
    dsimp [g]
    rw [Real.volume_real_Ioo_of_le hle]
    ring
  rw [← hunion]
  calc volume.real (⋃ i ∈ s, g i) ≤ volume.real (Icc 0 H) :=
        measureReal_mono hsub (volume_Icc_ne_top 0 H)
    _ = H := by simpa using Real.volume_real_Icc_of_le hH.le

lemma gapWeight_nonneg (S : SpineLoops ι) (i : ι) :
    0 ≤ S.z i / (S.w i + S.z i) :=
  div_nonneg (S.z_pos i).le (add_nonneg (S.w_pos i).le (S.z_pos i).le)

lemma gapWeight_le_one (S : SpineLoops ι) (i : ι) :
    S.z i / (S.w i + S.z i) ≤ 1 := by
  have hsum : 0 < S.w i + S.z i := add_pos (S.w_pos i) (S.z_pos i)
  rw [div_le_one hsum]
  linarith [S.w_pos i]

noncomputable def delta (S : SpineLoops ι) (i : ι) : ℝ :=
  S.w i * S.z i / (S.w i + S.z i)

lemma delta_nonneg (S : SpineLoops ι) (i : ι) : 0 ≤ S.delta i := by
  dsimp [delta]
  exact div_nonneg (mul_nonneg (S.w_pos i).le (S.z_pos i).le)
    (add_nonneg (S.w_pos i).le (S.z_pos i).le)

lemma delta_eq_weight_mul (S : SpineLoops ι) (i : ι) :
    S.delta i = (S.z i / (S.w i + S.z i)) * S.w i := by
  dsimp [delta]
  ring

lemma continuous_volumeReal_Icc_inter (A : Set ℝ) (hA : MeasurableSet A) :
    Continuous fun h : ℝ => volume.real (Icc 0 h ∩ A) := by
  have hzero_of_nonpos : ∀ x : ℝ, x ≤ 0 → volume.real (Icc 0 x ∩ A) = 0 := by
    intro x hx
    have hsub : Icc 0 x ∩ A ⊆ ({0} : Set ℝ) := by
      intro t ht
      exact le_antisymm (le_trans ht.1.2 hx) ht.1.1
    have hnull : volume ({0} : Set ℝ) = 0 := by simp
    have hne : volume ({0} : Set ℝ) ≠ (⊤ : ENNReal) := by
      rw [hnull]
      simp
    exact measureReal_mono_null hsub (by simp [Measure.real, hnull]) hne
  have hbound_le : ∀ x y : ℝ, x ≤ y →
      |volume.real (Icc 0 y ∩ A) - volume.real (Icc 0 x ∩ A)| ≤ y - x := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · have hy : 0 ≤ y := le_trans hx hxy
      have hdiff : Icc 0 y ∩ A = (Icc 0 x ∩ A) ∪ (Ioc x y ∩ A) := by
        ext t
        simp only [mem_inter_iff, mem_Icc, mem_Ioc, mem_union]
        constructor
        · rintro ⟨⟨h0, hty⟩, htA⟩
          by_cases htx : t ≤ x
          · exact Or.inl ⟨⟨h0, htx⟩, htA⟩
          · exact Or.inr ⟨⟨lt_of_not_ge htx, hty⟩, htA⟩
        · rintro (⟨⟨h0, htx⟩, htA⟩ | ⟨⟨htx, hty⟩, htA⟩)
          · exact ⟨⟨h0, le_trans htx hxy⟩, htA⟩
          · exact ⟨⟨le_trans hx (le_of_lt htx), hty⟩, htA⟩
      have hdisj : Disjoint (Icc 0 x ∩ A) (Ioc x y ∩ A) := by
        rw [Set.disjoint_left]
        intro t ht1 ht2
        exact (not_lt_of_ge ht1.1.2) ht2.1.1
      have hmeas1 : MeasurableSet (Ioc x y ∩ A) := measurableSet_Ioc.inter hA
      have hfin1 : volume (Icc 0 x ∩ A) ≠ (⊤ : ENNReal) :=
        ne_top_of_le_ne_top (volume_Icc_ne_top 0 x) (measure_mono (inter_subset_left))
      have hfin2 : volume (Ioc x y ∩ A) ≠ (⊤ : ENNReal) :=
        ne_top_of_le_ne_top (volume_Icc_ne_top x y)
          (measure_mono (fun t ht => ⟨le_of_lt ht.1.1, ht.1.2⟩))
      rw [hdiff, measureReal_union hdisj hmeas1 hfin1 hfin2]
      have hfinIoc : volume (Ioc x y) ≠ (⊤ : ENNReal) :=
        ne_top_of_le_ne_top (volume_Icc_ne_top x y) (measure_mono Ioc_subset_Icc_self)
      have hle : volume.real (Ioc x y ∩ A) ≤ volume.real (Ioc x y) :=
        measureReal_mono inter_subset_left hfinIoc
      rw [Real.volume_real_Ioc_of_le hxy] at hle
      have hnonneg : 0 ≤ volume.real (Ioc x y ∩ A) := measureReal_nonneg
      rw [add_sub_cancel_left, abs_of_nonneg hnonneg]
      linarith
    · have hxneg : x < 0 := lt_of_not_ge hx
      by_cases hy : 0 ≤ y
      · have hempty : Icc 0 x = ∅ := Icc_eq_empty (not_le.mpr hxneg)
        have hval : volume.real (Icc 0 x ∩ A) = 0 := by simp [hempty]
        have hfinIcc : volume (Icc 0 y) ≠ (⊤ : ENNReal) := volume_Icc_ne_top 0 y
        have hle : volume.real (Icc 0 y ∩ A) ≤ volume.real (Icc 0 y) :=
          measureReal_mono inter_subset_left hfinIcc
        have hvol : volume.real (Icc 0 y) = y := by
          simp [Real.volume_real_Icc, hy]
        have hle' : volume.real (Icc 0 y ∩ A) ≤ y := by simpa [hvol] using hle
        have hnonneg : 0 ≤ volume.real (Icc 0 y ∩ A) := measureReal_nonneg
        rw [hval, sub_zero, abs_of_nonneg hnonneg]
        linarith
      · have hyneg : y < 0 := lt_of_not_ge hy
        rw [hzero_of_nonpos x hxneg.le, hzero_of_nonpos y hyneg.le, sub_self, abs_zero]
        linarith
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total x y with hxy | hxy
  · calc |volume.real (Icc 0 y ∩ A) - volume.real (Icc 0 x ∩ A)| ≤ y - x := hbound_le x y hxy
      _ = |y - x| := by rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      _ < ε := hy
  · calc |volume.real (Icc 0 y ∩ A) - volume.real (Icc 0 x ∩ A)|
        = |volume.real (Icc 0 x ∩ A) - volume.real (Icc 0 y ∩ A)| := abs_sub_comm _ _
      _ ≤ x - y := hbound_le y x hxy
      _ = |y - x| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      _ < ε := hy

noncomputable def clockR (S : SpineLoops ι) (h : ℝ) : ℝ :=
  (1 / 3) * volume.real (Icc 0 h \ S.gaps) +
    ∑' i, (S.z i / (S.w i + S.z i)) *
      volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i))

lemma clockR_nonneg (S : SpineLoops ι) (h : ℝ) : 0 ≤ S.clockR h := by
  unfold clockR
  apply add_nonneg
  · positivity
  · exact tsum_nonneg fun i => mul_nonneg (S.gapWeight_nonneg i) measureReal_nonneg


lemma measureReal_iUnion_eq_tsum [Countable ι] {f : ι → Set ℝ}
    (hdisj : Pairwise fun i j => Disjoint (f i) (f j)) (hmeas : ∀ i, MeasurableSet (f i))
    (hfin : ∀ i, volume (f i) ≠ (⊤ : ENNReal)) :
    volume.real (⋃ i, f i) = ∑' i, volume.real (f i) := by
  calc
    volume.real (⋃ i, f i) = (∑' i, volume (f i)).toReal := by
      rw [Measure.real, measure_iUnion hdisj hmeas]
    _ = ∑' i, (volume (f i)).toReal := ENNReal.tsum_toReal_eq hfin
    _ = ∑' i, volume.real (f i) := rfl

lemma gapTerm_nonneg (S : SpineLoops ι) {h : ℝ} (i : ι) :
    0 ≤ (S.z i / (S.w i + S.z i)) *
      volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i)) :=
  mul_nonneg (S.gapWeight_nonneg i) measureReal_nonneg

lemma gapTerm_le_w (S : SpineLoops ι) {h : ℝ} (i : ι) :
    (S.z i / (S.w i + S.z i)) *
      volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i)) ≤ S.w i := by
  have hvol_nonneg : 0 ≤ volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i)) :=
    measureReal_nonneg
  have hgi_fin : volume (Ioo (S.c i) (S.c i + S.w i)) ≠ (⊤ : ENNReal) :=
    ne_top_of_le_ne_top (volume_Icc_ne_top (S.c i) (S.c i + S.w i))
      (measure_mono Ioo_subset_Icc_self)
  have hle : volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i)) ≤ S.w i := by
    have hle' := measureReal_mono (μ := volume)
      (Set.inter_subset_right : Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i) ⊆ Ioo (S.c i) (S.c i + S.w i))
      hgi_fin
    have hw : S.c i ≤ S.c i + S.w i := by linarith [S.w_pos i]
    rw [Real.volume_real_Ioo_of_le hw] at hle'
    have hsub : S.c i + S.w i - S.c i = S.w i := by ring
    rwa [hsub] at hle'
  calc
    (S.z i / (S.w i + S.z i)) * volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i))
        ≤ 1 * volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i)) :=
          mul_le_mul_of_nonneg_right (S.gapWeight_le_one i) hvol_nonneg
    _ = volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i)) := one_mul _
    _ ≤ S.w i := hle

lemma summable_gapTerm (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) (h : ℝ) :
    Summable fun i => (S.z i / (S.w i + S.z i)) *
      volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i)) := by
  refine Summable.of_nonneg_of_le (f := S.w)
    (g := fun i => (S.z i / (S.w i + S.z i)) *
      volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i)))
    (fun i => mul_nonneg (S.gapWeight_nonneg i) measureReal_nonneg)
    (fun i => ?_) (S.summable_w hH hS)
  have hvol_nonneg : 0 ≤ volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i)) :=
    measureReal_nonneg
  have hgi_fin : volume (Ioo (S.c i) (S.c i + S.w i)) ≠ (⊤ : ENNReal) :=
    ne_top_of_le_ne_top (volume_Icc_ne_top (S.c i) (S.c i + S.w i))
      (measure_mono Ioo_subset_Icc_self)
  have hle : volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i)) ≤ S.w i := by
    have hle' := measureReal_mono (μ := volume)
      (Set.inter_subset_right : Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i) ⊆ Ioo (S.c i) (S.c i + S.w i))
      hgi_fin
    have hw : S.c i ≤ S.c i + S.w i := by linarith [S.w_pos i]
    rw [Real.volume_real_Ioo_of_le hw] at hle'
    have hsub : S.c i + S.w i - S.c i = S.w i := by ring
    rwa [hsub] at hle'
  calc
    (S.z i / (S.w i + S.z i)) * volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i))
        ≤ 1 * volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i)) :=
          mul_le_mul_of_nonneg_right (S.gapWeight_le_one i) hvol_nonneg
    _ = volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i)) := one_mul _
    _ ≤ S.w i := hle

lemma continuous_clockR (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) : Continuous S.clockR := by
  unfold clockR
  apply Continuous.add
  · refine continuous_const.mul ?_
    have hmeas : MeasurableSet S.gapsᶜ := (S.gaps_open).measurableSet.compl
    simpa [Set.sdiff_eq] using continuous_volumeReal_Icc_inter S.gapsᶜ hmeas
  · refine continuous_tsum (u := S.w) (fun i => ?_) (S.summable_w hH hS) (fun i h => ?_)
    · exact continuous_const.mul (continuous_volumeReal_Icc_inter _ measurableSet_Ioo)
    · have hnn := S.gapTerm_nonneg (h := h) i
      have hle := S.gapTerm_le_w (h := h) i
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle

lemma clockR_zero (S : SpineLoops ι) : S.clockR 0 = 0 := by
  have hzero_sub : ∀ A : Set ℝ, volume.real (Icc 0 0 ∩ A) = 0 := by
    intro A
    have hsub : Icc 0 0 ∩ A ⊆ ({0} : Set ℝ) := by
      intro t ht
      exact le_antisymm ht.1.2 ht.1.1
    have hnull : volume ({0} : Set ℝ) = 0 := by simp
    have hne : volume ({0} : Set ℝ) ≠ (⊤ : ENNReal) := by rw [hnull]; simp
    exact measureReal_mono_null hsub (by simp [Measure.real, hnull]) hne
  have htrunk : volume.real (Icc 0 0 \ S.gaps) = 0 := by
    have hsub : Icc 0 0 \ S.gaps ⊆ ({0} : Set ℝ) := by
      intro t ht
      exact le_antisymm ht.1.2 ht.1.1
    have hnull : volume ({0} : Set ℝ) = 0 := by simp
    have hne : volume ({0} : Set ℝ) ≠ (⊤ : ENNReal) := by rw [hnull]; simp
    exact measureReal_mono_null hsub (by simp [Measure.real, hnull]) hne
  have hterms : ∀ i, S.z i / (S.w i + S.z i) *
      volume.real (Icc 0 0 ∩ Ioo (S.c i) (S.c i + S.w i)) = 0 := by
    intro i
    rw [hzero_sub]
    ring
  rw [clockR, htrunk]
  have hsum0 : (∑' i, S.z i / (S.w i + S.z i) *
      volume.real (Icc 0 0 ∩ Ioo (S.c i) (S.c i + S.w i))) = 0 := by
    rw [show (fun i => S.z i / (S.w i + S.z i) *
      volume.real (Icc 0 0 ∩ Ioo (S.c i) (S.c i + S.w i))) = fun _ => 0 from funext hterms]
    simp
  rw [hsum0, mul_zero, add_zero]

lemma volumeReal_Icc_inter_sub_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (A : Set ℝ) (hA : MeasurableSet A) :
    volume.real (Icc 0 b ∩ A) - volume.real (Icc 0 a ∩ A) = volume.real (Ioc a b ∩ A) := by
  have hdiff : Icc 0 b ∩ A = (Icc 0 a ∩ A) ∪ (Ioc a b ∩ A) := by
    ext t
    simp only [mem_inter_iff, mem_Icc, mem_Ioc, mem_union]
    constructor
    · rintro ⟨⟨h0, htb⟩, htA⟩
      by_cases hta : t ≤ a
      · exact Or.inl ⟨⟨h0, hta⟩, htA⟩
      · exact Or.inr ⟨⟨lt_of_not_ge hta, htb⟩, htA⟩
    · rintro (⟨⟨h0, hta⟩, htA⟩ | ⟨⟨hta, htb⟩, htA⟩)
      · exact ⟨⟨h0, le_trans hta hab⟩, htA⟩
      · exact ⟨⟨le_trans ha (le_of_lt hta), htb⟩, htA⟩
  have hdisj : Disjoint (Icc 0 a ∩ A) (Ioc a b ∩ A) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact (not_lt_of_ge ht1.1.2) ht2.1.1
  have hmeas2 : MeasurableSet (Ioc a b ∩ A) := measurableSet_Ioc.inter hA
  have hfin1 : volume (Icc 0 a ∩ A) ≠ (⊤ : ENNReal) :=
    ne_top_of_le_ne_top (volume_Icc_ne_top 0 a) (measure_mono inter_subset_left)
  have hfin2 : volume (Ioc a b ∩ A) ≠ (⊤ : ENNReal) :=
    ne_top_of_le_ne_top (volume_Icc_ne_top a b)
      (measure_mono (fun t ht => ⟨le_of_lt ht.1.1, ht.1.2⟩))
  rw [hdiff, measureReal_union hdisj hmeas2 hfin1 hfin2]
  ring

lemma clockR_sub (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    S.clockR b - S.clockR a =
      (1 / 3) * volume.real (Ioc a b \ S.gaps) +
        ∑' i, (S.z i / (S.w i + S.z i)) *
          volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) := by
  unfold clockR
  have htrunk : volume.real (Icc 0 b \ S.gaps) - volume.real (Icc 0 a \ S.gaps) =
      volume.real (Ioc a b \ S.gaps) := by
    simpa [Set.sdiff_eq] using
      (volumeReal_Icc_inter_sub_eq ha hab S.gapsᶜ (S.gaps_open.measurableSet.compl))
  have hsum_b := S.summable_gapTerm hH hS b
  have hsum_a := S.summable_gapTerm hH hS a
  have htsum : (∑' i, (S.z i / (S.w i + S.z i)) *
        volume.real (Icc 0 b ∩ Ioo (S.c i) (S.c i + S.w i))) -
      (∑' i, (S.z i / (S.w i + S.z i)) *
        volume.real (Icc 0 a ∩ Ioo (S.c i) (S.c i + S.w i))) =
      ∑' i, (S.z i / (S.w i + S.z i)) *
        volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) := by
    rw [← hsum_b.tsum_sub hsum_a]
    refine tsum_congr fun i => ?_
    have hdiffi := volumeReal_Icc_inter_sub_eq ha hab (Ioo (S.c i) (S.c i + S.w i)) measurableSet_Ioo
    rw [← mul_sub, hdiffi]
  calc
    (1 / 3) * volume.real (Icc 0 b \ S.gaps) +
        (∑' i, (S.z i / (S.w i + S.z i)) *
          volume.real (Icc 0 b ∩ Ioo (S.c i) (S.c i + S.w i))) -
        ((1 / 3) * volume.real (Icc 0 a \ S.gaps) +
          ∑' i, (S.z i / (S.w i + S.z i)) *
            volume.real (Icc 0 a ∩ Ioo (S.c i) (S.c i + S.w i))) =
      (1 / 3) * (volume.real (Icc 0 b \ S.gaps) - volume.real (Icc 0 a \ S.gaps)) +
        ((∑' i, (S.z i / (S.w i + S.z i)) *
          volume.real (Icc 0 b ∩ Ioo (S.c i) (S.c i + S.w i))) -
          ∑' i, (S.z i / (S.w i + S.z i)) *
            volume.real (Icc 0 a ∩ Ioo (S.c i) (S.c i + S.w i))) := by ring
    _ = _ := by rw [htrunk, htsum]

lemma volumeReal_Ioc_inter_gaps [Countable ι] (S : SpineLoops ι) {a b : ℝ} :
    volume.real (Ioc a b ∩ S.gaps) =
      ∑' i, volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) := by
  have hset : Ioc a b ∩ S.gaps = ⋃ i, (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) := by
    ext t
    simp [gaps, mem_iUnion, and_left_comm, and_assoc]
  rw [hset]
  refine measureReal_iUnion_eq_tsum ?_ ?_ ?_
  · intro i j hij
    rw [Set.disjoint_left]
    intro t ht1 ht2
    exact Set.disjoint_left.mp (S.disjoint hij) ht1.2 ht2.2
  · intro i
    exact measurableSet_Ioc.inter measurableSet_Ioo
  · intro i
    exact ne_top_of_le_ne_top (volume_Icc_ne_top a b)
      (measure_mono (fun t ht => ⟨le_of_lt ht.1.1, ht.1.2⟩))

lemma clockR_strictMono [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) :
    StrictMonoOn S.clockR (Set.Ici 0) := by
  intro a ha b hb hab
  have hsub := S.clockR_sub hH hS ha hab.le
  have hA_nonneg : 0 ≤ (1 / 3) * volume.real (Ioc a b \ S.gaps) :=
    mul_nonneg (by norm_num) measureReal_nonneg
  have hB_nonneg : 0 ≤ ∑' i, (S.z i / (S.w i + S.z i)) *
      volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) :=
    tsum_nonneg fun i => mul_nonneg (S.gapWeight_nonneg i) measureReal_nonneg
  have hnonneg : 0 ≤ S.clockR b - S.clockR a := by
    rw [hsub]
    linarith
  have hpos : 0 < S.clockR b - S.clockR a := by
    by_contra hnot
    have heq : S.clockR b - S.clockR a = 0 := le_antisymm (le_of_not_gt hnot) hnonneg
    rw [hsub] at heq
    have hA0 : volume.real (Ioc a b \ S.gaps) = 0 := by
      have hAterm : (1 / 3) * volume.real (Ioc a b \ S.gaps) = 0 := by
        linarith [hA_nonneg, hB_nonneg, heq]
      nlinarith
    have hBsum : (∑' i, (S.z i / (S.w i + S.z i)) *
        volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i))) = 0 := by
      linarith [hA_nonneg, hB_nonneg, heq]
    have hsummable : Summable fun i => (S.z i / (S.w i + S.z i)) *
        volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) := by
      refine Summable.of_nonneg_of_le (f := S.w) (g := fun i => _)
        (fun i => mul_nonneg (S.gapWeight_nonneg i) measureReal_nonneg)
        (fun i => ?_) (S.summable_w hH hS)
      have hgi_fin : volume (Ioo (S.c i) (S.c i + S.w i)) ≠ (⊤ : ENNReal) :=
        ne_top_of_le_ne_top (volume_Icc_ne_top (S.c i) (S.c i + S.w i))
          (measure_mono Ioo_subset_Icc_self)
      have hle : volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) ≤ S.w i := by
        have hle' := measureReal_mono (μ := volume)
          (Set.inter_subset_right : Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i) ⊆ Ioo (S.c i) (S.c i + S.w i))
          hgi_fin
        have hw : S.c i ≤ S.c i + S.w i := by linarith [S.w_pos i]
        rw [Real.volume_real_Ioo_of_le hw] at hle'
        have hsubw : S.c i + S.w i - S.c i = S.w i := by ring
        rwa [hsubw] at hle'
      calc
        (S.z i / (S.w i + S.z i)) * volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i))
            ≤ 1 * volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) :=
              mul_le_mul_of_nonneg_right (S.gapWeight_le_one i) measureReal_nonneg
        _ = volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) := one_mul _
        _ ≤ S.w i := hle
    have hzero_each : ∀ i, volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) = 0 := by
      intro i
      have hterm_nonneg : ∀ j, 0 ≤ (S.z j / (S.w j + S.z j)) *
          volume.real (Ioc a b ∩ Ioo (S.c j) (S.c j + S.w j)) :=
        fun j => mul_nonneg (S.gapWeight_nonneg j) measureReal_nonneg
      have hle : (S.z i / (S.w i + S.z i)) *
          volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) ≤
          ∑' j, (S.z j / (S.w j + S.z j)) *
            volume.real (Ioc a b ∩ Ioo (S.c j) (S.c j + S.w j)) := by
        have hle0 := hsummable.sum_le_tsum {i} (fun j _ => hterm_nonneg j)
        simpa using hle0
      rw [hBsum] at hle
      have hterm0 : (S.z i / (S.w i + S.z i)) *
          volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) = 0 :=
        le_antisymm hle (hterm_nonneg i)
      have hwpos : 0 < S.z i / (S.w i + S.z i) :=
        div_pos (S.z_pos i) (add_pos (S.w_pos i) (S.z_pos i))
      exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hwpos)
    have hgaps0 : volume.real (Ioc a b ∩ S.gaps) = 0 := by
      rw [S.volumeReal_Ioc_inter_gaps]
      rw [show (fun i => volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i))) = fun _ => 0
        from funext hzero_each]
      simp
    have hunion : Ioc a b = (Ioc a b \ S.gaps) ∪ (Ioc a b ∩ S.gaps) := by
      ext t
      constructor
      · intro ht
        by_cases hg : t ∈ S.gaps
        · exact Or.inr ⟨ht, hg⟩
        · exact Or.inl ⟨ht, hg⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩)
        · exact ht
        · exact ht
    have hdisj : Disjoint (Ioc a b \ S.gaps) (Ioc a b ∩ S.gaps) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      exact ht1.2 ht2.2
    have hmeas2 : MeasurableSet (Ioc a b ∩ S.gaps) :=
      measurableSet_Ioc.inter S.gaps_open.measurableSet
    have hfin1 : volume (Ioc a b \ S.gaps) ≠ (⊤ : ENNReal) :=
      ne_top_of_le_ne_top (volume_Icc_ne_top a b)
        (measure_mono (fun t ht => ⟨le_of_lt ht.1.1, ht.1.2⟩))
    have hfin2 : volume (Ioc a b ∩ S.gaps) ≠ (⊤ : ENNReal) :=
      ne_top_of_le_ne_top (volume_Icc_ne_top a b)
        (measure_mono (fun t ht => ⟨le_of_lt ht.1.1, ht.1.2⟩))
    have hvol0 : volume.real (Ioc a b) = 0 := by
      rw [hunion, measureReal_union hdisj hmeas2 hfin1 hfin2, hA0, hgaps0, add_zero]
    have hpositive : 0 < volume.real (Ioc a b) := by
      rw [Real.volume_real_Ioc_of_le hab.le]
      linarith
    linarith
  exact sub_pos.mp hpos

lemma clockR_strictMono_iff [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    S.clockR a < S.clockR b ↔ a < b := by
  constructor
  · intro h
    by_contra hnot
    have hba : b ≤ a := le_of_not_gt hnot
    rcases lt_or_eq_of_le hba with hlt | heq
    · exact (not_lt_of_gt h) (S.clockR_strictMono hH hS (a := b) (b := a) hb ha hlt)
    · subst heq
      exact (lt_irrefl _ h)
  · intro h
    exact S.clockR_strictMono hH hS (a := a) (b := b) ha hb h

noncomputable def clock (S : SpineLoops ι) (h : NNReal) : NNReal :=
  ⟨S.clockR h, S.clockR_nonneg h⟩

lemma clock_coe (S : SpineLoops ι) (h : NNReal) : ((S.clock h : NNReal) : ℝ) = S.clockR h := rfl

lemma clock_zero (S : SpineLoops ι) : S.clock 0 = 0 := by
  apply NNReal.eq
  simp [clock_coe, S.clockR_zero]

lemma tsum_w_le (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) : (∑' i, S.w i) ≤ H := by
  refine Real.tsum_le_of_sum_le (fun i => (S.w_pos i).le) ?_
  intro s
  let g : ι → Set ℝ := fun i => Ioo (S.c i) (S.c i + S.w i)
  have hmeas : ∀ i ∈ s, MeasurableSet (g i) := fun i _ => measurableSet_Ioo
  have hpair : (s : Set ι).PairwiseDisjoint g := by
    intro i _ j _ hij
    exact S.disjoint hij
  have hsub : (⋃ i ∈ s, g i) ⊆ Icc 0 H := by
    intro x hx
    rw [mem_iUnion₂] at hx
    obtain ⟨i, _, hi⟩ := hx
    exact ⟨le_trans (S.c_nonneg i) (le_of_lt hi.1), le_trans (le_of_lt hi.2) (hS i)⟩
  have hfin : ∀ i ∈ s, volume (g i) ≠ (⊤ : ENNReal) := fun i hi => by
    exact ne_top_of_le_ne_top (volume_Icc_ne_top 0 H)
      (measure_mono fun x hx => hsub (mem_iUnion₂.mpr ⟨i, hi, hx⟩))
  have hunion : volume.real (⋃ i ∈ s, g i) = ∑ i ∈ s, S.w i := by
    rw [measureReal_biUnion_finset hpair hmeas hfin]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [g]
    have hle : S.c i ≤ S.c i + S.w i := by linarith [S.w_pos i]
    rw [Real.volume_real_Ioo_of_le hle]
    ring
  rw [← hunion]
  calc volume.real (⋃ i ∈ s, g i) ≤ volume.real (Icc 0 H) :=
        measureReal_mono hsub (volume_Icc_ne_top 0 H)
    _ = H := by simpa using Real.volume_real_Icc_of_le hH.le

lemma clockR_ge_of_ge_H [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {h : ℝ} (hHh : H ≤ h) :
    (1 / 3) * (h - ∑' i, S.w i) ≤ S.clockR h := by
  have hsub : S.gaps ⊆ Icc 0 h := by
    intro x hx
    rw [mem_gaps_iff] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨le_trans (S.c_nonneg i) (le_of_lt hi.1),
      le_trans (le_of_lt hi.2) (hS i |>.trans hHh)⟩
  have hgaps_union : S.gaps = ⋃ i, Ioo (S.c i) (S.c i + S.w i) := rfl
  have hgaps_real : volume.real S.gaps = ∑' i, S.w i := by
    rw [hgaps_union]
    rw [measureReal_iUnion_eq_tsum (f := fun i => Ioo (S.c i) (S.c i + S.w i))
      (fun i j hij => S.disjoint hij) (fun i => measurableSet_Ioo)
      (fun i => ne_top_of_le_ne_top (volume_Icc_ne_top 0 h)
        (measure_mono fun x hx => hsub (mem_iUnion.mpr ⟨i, hx⟩)))]
    refine tsum_congr fun i => ?_
    have hle : S.c i ≤ S.c i + S.w i := by linarith [S.w_pos i]
    rw [Real.volume_real_Ioo_of_le hle]
    ring
  have hgaps_fin : volume S.gaps ≠ (⊤ : ENNReal) :=
    ne_top_of_le_ne_top (volume_Icc_ne_top 0 h) (measure_mono hsub)
  have hdiff : volume.real (Icc 0 h \ S.gaps) = h - ∑' i, S.w i := by
    have hunion : Icc 0 h = (Icc 0 h \ S.gaps) ∪ S.gaps := by
      ext t
      constructor
      · intro ht
        by_cases hg : t ∈ S.gaps
        · exact Or.inr hg
        · exact Or.inl ⟨ht, hg⟩
      · rintro (⟨ht, _⟩ | hg)
        · exact ht
        · exact hsub hg
    have hdisj : Disjoint (Icc 0 h \ S.gaps) S.gaps := by
      rw [Set.disjoint_left]; intro t ht1 ht2; exact ht1.2 ht2
    have hfin1 : volume (Icc 0 h \ S.gaps) ≠ (⊤ : ENNReal) :=
      ne_top_of_le_ne_top (volume_Icc_ne_top 0 h) (measure_mono fun t ht => ht.1)
    have hunionr := measureReal_union hdisj S.gaps_open.measurableSet hfin1 hgaps_fin
    have hIcc : volume.real (Icc 0 h) = h := by
      rw [Real.volume_real_Icc_of_le (le_trans hH.le hHh)]
      ring
    have hreal := hunionr
    rw [← hunion, hIcc, hgaps_real] at hreal
    linarith
  have hterm : ∀ i, volume.real (Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i)) = S.w i := by
    intro i
    have hsubi : Ioo (S.c i) (S.c i + S.w i) ⊆ Icc 0 h := fun x hx => hsub (mem_iUnion.mpr ⟨i, hx⟩)
    have heq : Icc 0 h ∩ Ioo (S.c i) (S.c i + S.w i) = Ioo (S.c i) (S.c i + S.w i) :=
      Set.inter_eq_right.mpr hsubi
    rw [heq]
    have hle : S.c i ≤ S.c i + S.w i := by linarith [S.w_pos i]
    rw [Real.volume_real_Ioo_of_le hle]
    ring
  unfold clockR
  rw [hdiff]
  simp_rw [hterm]
  have hnonneg : 0 ≤ ∑' i, (S.z i / (S.w i + S.z i)) * S.w i :=
    tsum_nonneg fun i => mul_nonneg (S.gapWeight_nonneg i) (S.w_pos i).le
  linarith

lemma clockR_surjective [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {t : ℝ} (ht : 0 ≤ t) :
    ∃ h : ℝ, 0 ≤ h ∧ S.clockR h = t := by
  let W : ℝ := ∑' i, S.w i
  have hW : W ≤ H := S.tsum_w_le hH hS
  let M : ℝ := H + W + 3 * t
  have hW0 : 0 ≤ W := tsum_nonneg fun i => (S.w_pos i).le
  have hM0 : 0 ≤ M := by dsimp [M]; linarith [hH.le, hW0, ht]
  have hHM : H ≤ M := by dsimp [M]; linarith [hW0, ht]
  have hlow : t ≤ S.clockR M := by
    have hge := S.clockR_ge_of_ge_H hH hS hHM
    have hM : (1 / 3) * (M - W) = t + H / 3 := by dsimp [M]; ring
    have hnonnegH : 0 ≤ H / 3 := by positivity
    rw [hM] at hge
    linarith
  have hcont : ContinuousOn S.clockR (Icc 0 M) :=
    (S.continuous_clockR hH hS).continuousOn
  have hmem : t ∈ Icc (S.clockR 0) (S.clockR M) := by
    rw [S.clockR_zero]
    exact ⟨ht, hlow⟩
  have himg := intermediate_value_Icc hM0 hcont hmem
  obtain ⟨h, hhM, hheq⟩ := himg
  exact ⟨h, hhM.1, hheq⟩

noncomputable def traceSet (S : SpineLoops ι) : Set NNReal :=
  S.clock '' {h : NNReal | (h : ℝ) ∉ S.gaps}

lemma clock_lt_iff [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) (a b : NNReal) :
    S.clock a < S.clock b ↔ a < b := by
  constructor
  · intro h
    apply NNReal.coe_lt_coe.mp
    have hR : S.clockR (a : ℝ) < S.clockR (b : ℝ) := by
      have hc : (S.clock a : ℝ) < (S.clock b : ℝ) := by exact_mod_cast h
      simpa [clock_coe] using hc
    exact (S.clockR_strictMono_iff hH hS a.2 b.2).mp hR
  · intro h
    apply NNReal.coe_lt_coe.mp
    apply (S.clockR_strictMono_iff hH hS a.2 b.2).mpr
    exact_mod_cast h

lemma isClosed_traceSet [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) : IsClosed S.traceSet := by
  rw [← isOpen_compl_iff]
  have hcomp : S.traceSetᶜ = ⋃ i : ι,
      Ioo (S.clock ⟨S.c i, S.c_nonneg i⟩)
        (S.clock ⟨S.c i + S.w i, by linarith [S.c_nonneg i, S.w_pos i]⟩) := by
    ext t
    simp only [mem_compl_iff, traceSet, mem_image, Set.mem_ofPred_eq, mem_iUnion, mem_Ioo]
    constructor
    · intro ht
      obtain ⟨h, hh0, hheq⟩ := S.clockR_surjective hH hS t.2
      let hN : NNReal := ⟨h, hh0⟩
      have hcl : S.clock hN = t := by
        apply Subtype.ext
        change S.clockR h = (t : ℝ)
        simpa [hN] using hheq
      have hmem : (hN : ℝ) ∈ S.gaps := by
        by_contra hnot
        exact ht ⟨hN, by simpa using hnot, hcl⟩
      rw [mem_gaps_iff] at hmem
      obtain ⟨i, hi⟩ := hmem
      refine ⟨i, ?_, ?_⟩
      · have hlt : S.clock ⟨S.c i, S.c_nonneg i⟩ < S.clock hN :=
          (S.clock_lt_iff hH hS _ _).mpr (by exact_mod_cast hi.1)
        rwa [hcl] at hlt
      · have hlt : S.clock hN < S.clock ⟨S.c i + S.w i, by linarith [S.c_nonneg i, S.w_pos i]⟩ :=
          (S.clock_lt_iff hH hS _ _).mpr (by exact_mod_cast hi.2)
        rwa [hcl] at hlt
    · rintro ⟨i, hgi, hdi⟩
      rintro ⟨h, hhnogap, hcl⟩
      have hlt1 : S.clock ⟨S.c i, S.c_nonneg i⟩ < S.clock h := by
        simpa [hcl] using hgi
      have hlt2 : S.clock h < S.clock ⟨S.c i + S.w i, by linarith [S.c_nonneg i, S.w_pos i]⟩ := by
        simpa [hcl] using hdi
      have hc1 : (⟨S.c i, S.c_nonneg i⟩ : NNReal) < h :=
        (S.clock_lt_iff hH hS _ _).mp hlt1
      have hc2 : h < (⟨S.c i + S.w i, by linarith [S.c_nonneg i, S.w_pos i]⟩ : NNReal) :=
        (S.clock_lt_iff hH hS _ _).mp hlt2
      have hmem : (h : ℝ) ∈ Ioo (S.c i) (S.c i + S.w i) := by
        constructor
        · exact_mod_cast hc1
        · exact_mod_cast hc2
      exact hhnogap (mem_iUnion.mpr ⟨i, hmem⟩)
  rw [hcomp]
  exact isOpen_iUnion fun i => isOpen_Ioo


noncomputable def gapClock (S : SpineLoops ι) (i : ι) : NNReal :=
  S.clock ⟨S.c i, S.c_nonneg i⟩

noncomputable def gapClockEnd (S : SpineLoops ι) (i : ι) : NNReal :=
  S.clock ⟨S.c i + S.w i, by linarith [S.c_nonneg i, S.w_pos i]⟩

lemma gapClock_coe (S : SpineLoops ι) (i : ι) :
    (S.gapClock i : ℝ) = S.clockR (S.c i) := rfl

lemma gapClockEnd_coe (S : SpineLoops ι) (i : ι) :
    (S.gapClockEnd i : ℝ) = S.clockR (S.c i + S.w i) := rfl

lemma zero_not_mem_gaps (S : SpineLoops ι) : (0 : ℝ) ∉ S.gaps := by
  rw [mem_gaps_iff]
  intro h
  obtain ⟨i, hi⟩ := h
  linarith [S.c_nonneg i, hi.1]

lemma zero_mem_traceSet (S : SpineLoops ι) : (0 : NNReal) ∈ S.traceSet := by
  refine ⟨0, ?_, S.clock_zero⟩
  simpa using S.zero_not_mem_gaps

lemma gapClock_mem_traceSet (S : SpineLoops ι) (i : ι) :
    S.gapClock i ∈ S.traceSet := by
  refine ⟨⟨S.c i, S.c_nonneg i⟩, ?_, rfl⟩
  change (S.c i : ℝ) ∉ S.gaps
  exact S.c_not_mem_gaps i

lemma gapClockEnd_mem_traceSet (S : SpineLoops ι) (i : ι) :
    S.gapClockEnd i ∈ S.traceSet := by
  refine ⟨⟨S.c i + S.w i, by linarith [S.c_nonneg i, S.w_pos i]⟩, ?_, rfl⟩
  change (S.c i + S.w i : ℝ) ∉ S.gaps
  exact S.end_not_mem_gaps i

lemma gapClock_lt_gapClockEnd [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) (i : ι) :
    S.gapClock i < S.gapClockEnd i := by
  simp only [gapClock, gapClockEnd]
  exact (S.clock_lt_iff hH hS _ _).mpr
    (by exact_mod_cast (by linarith [S.w_pos i] : S.c i < S.c i + S.w i))

lemma clockR_gap_diff [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) (i : ι) :
    S.clockR (S.c i + S.w i) - S.clockR (S.c i) = S.delta i := by
  have ha : 0 ≤ S.c i := S.c_nonneg i
  have hab : S.c i ≤ S.c i + S.w i := by linarith [S.w_pos i]
  have hsub := S.clockR_sub hH hS ha hab
  have htrunk : volume.real (Ioc (S.c i) (S.c i + S.w i) \ S.gaps) = 0 := by
    have hsub : Ioc (S.c i) (S.c i + S.w i) \ S.gaps ⊆
        ({S.c i + S.w i} : Set ℝ) := by
      intro t ht
      have ht_left : S.c i < t := ht.1.1
      have ht_right : t ≤ S.c i + S.w i := ht.1.2
      by_cases htb : t = S.c i + S.w i
      · exact htb
      · exfalso
        apply ht.2
        refine mem_iUnion.mpr ⟨i, ?_⟩
        constructor
        · exact ht_left
        · exact lt_of_le_of_ne ht_right htb
    have hnull : volume ({S.c i + S.w i} : Set ℝ) = 0 := by simp
    have hne : volume ({S.c i + S.w i} : Set ℝ) ≠ (⊤ : ENNReal) := by rw [hnull]; simp
    exact measureReal_mono_null hsub (by simp [Measure.real, hnull]) hne
  have htsum : (∑' j, (S.z j / (S.w j + S.z j)) *
        volume.real (Ioc (S.c i) (S.c i + S.w i) ∩ Ioo (S.c j) (S.c j + S.w j))) =
      S.delta i := by
    rw [tsum_eq_single (f := fun j => (S.z j / (S.w j + S.z j)) *
        volume.real (Ioc (S.c i) (S.c i + S.w i) ∩ Ioo (S.c j) (S.c j + S.w j))) i]
    · have hset : Ioc (S.c i) (S.c i + S.w i) ∩ Ioo (S.c i) (S.c i + S.w i) =
          Ioo (S.c i) (S.c i + S.w i) := by
        ext t; constructor
        · intro ht; exact ht.2
        · intro ht
          exact ⟨⟨ht.1, le_of_lt ht.2⟩, ht⟩
      rw [hset]
      have hw : S.c i ≤ S.c i + S.w i := by linarith [S.w_pos i]
      rw [Real.volume_real_Ioo_of_le hw, S.delta_eq_weight_mul]
      congr 1
      ring
    · intro j hj
      have hempty : Ioc (S.c i) (S.c i + S.w i) ∩ Ioo (S.c j) (S.c j + S.w j) = ∅ := by
        ext t
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          have ht_mem : t ∈ Ioo (S.c i) (S.c i + S.w i) := by
            constructor
            · exact h1
            · by_cases htb : t = S.c i + S.w i
              · subst htb
                exact False.elim (S.end_not_mem_gaps i (mem_iUnion.mpr ⟨j, h3⟩))
              · exact lt_of_le_of_ne h2 htb
          have hne : i ≠ j := fun h => hj h.symm
          exact False.elim ((Set.disjoint_left.mp (S.disjoint hne) ht_mem) h3)
        · simp
      rw [hempty]
      simp
  rw [hsub, htrunk, htsum]
  simp

lemma gapClock_sub_gapClock [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) (i : ι) :
    S.gapClockEnd i - S.gapClock i = ⟨S.delta i, S.delta_nonneg i⟩ := by
  have hle : S.gapClock i ≤ S.gapClockEnd i := by
    exact le_of_lt (S.gapClock_lt_gapClockEnd hH hS i)
  apply Subtype.ext
  change ((S.gapClockEnd i - S.gapClock i : NNReal) : ℝ) = S.delta i
  rw [NNReal.coe_sub hle]
  have hdiff := S.clockR_gap_diff hH hS i
  simpa [gapClockEnd_coe, gapClock_coe] using hdiff

lemma delta_le_z (S : SpineLoops ι) (i : ι) : S.delta i ≤ S.z i := by
  have hsum : 0 < S.w i + S.z i := add_pos (S.w_pos i) (S.z_pos i)
  dsimp [delta]
  rw [div_le_iff₀ hsum]
  nlinarith [S.w_pos i, S.z_pos i]

lemma delta_le_w (S : SpineLoops ι) (i : ι) : S.delta i ≤ S.w i := by
  have hsum : 0 < S.w i + S.z i := add_pos (S.w_pos i) (S.z_pos i)
  dsimp [delta]
  rw [div_le_iff₀ hsum]
  nlinarith [S.w_pos i, S.z_pos i]

lemma traceSet_compl_eq [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) :
    S.traceSetᶜ = ⋃ i : ι, Ioo (S.gapClock i) (S.gapClockEnd i) := by
  -- reuse the proof of closedness
  ext t
  simp only [mem_compl_iff, traceSet, mem_image, Set.mem_ofPred_eq, mem_iUnion, mem_Ioo]
  constructor
  · intro ht
    obtain ⟨h, hh0, hheq⟩ := S.clockR_surjective hH hS t.2
    let hN : NNReal := ⟨h, hh0⟩
    have hcl : S.clock hN = t := by
      apply Subtype.ext
      change S.clockR h = (t : ℝ)
      simpa [hN] using hheq
    have hmem : (hN : ℝ) ∈ S.gaps := by
      by_contra hnot
      exact ht ⟨hN, by simpa using hnot, hcl⟩
    rw [mem_gaps_iff] at hmem
    obtain ⟨i, hi⟩ := hmem
    refine ⟨i, ?_, ?_⟩
    · have hlt : S.gapClock i < S.clock hN :=
        (S.clock_lt_iff hH hS _ _).mpr (by exact_mod_cast hi.1)
      rwa [hcl] at hlt
    · have hlt : S.clock hN < S.gapClockEnd i :=
        (S.clock_lt_iff hH hS _ _).mpr (by exact_mod_cast hi.2)
      rwa [hcl] at hlt
  · rintro ⟨i, hgi, hdi⟩
    rintro ⟨h, hhnogap, hcl⟩
    have hlt1 : S.gapClock i < S.clock h := by simpa [hcl] using hgi
    have hlt2 : S.clock h < S.gapClockEnd i := by simpa [hcl] using hdi
    have hc1 : (⟨S.c i, S.c_nonneg i⟩ : NNReal) < h :=
      (S.clock_lt_iff hH hS _ _).mp hlt1
    have hc2 : h < (⟨S.c i + S.w i, by linarith [S.c_nonneg i, S.w_pos i]⟩ : NNReal) :=
      (S.clock_lt_iff hH hS _ _).mp hlt2
    have hmem : (h : ℝ) ∈ Ioo (S.c i) (S.c i + S.w i) := by
      constructor
      · exact_mod_cast hc1
      · exact_mod_cast hc2
    exact hhnogap (mem_iUnion.mpr ⟨i, hmem⟩)


/-! ### The independent Brownian motions -/

abbrev ModelSpace (ι : Type*) := Option (ι × Bool) → (NNReal → ℝ)

noncomputable def modelP (ι : Type*) : Measure (ModelSpace ι) :=
  Measure.infinitePi (fun _ : Option (ι × Bool) =>
    (ProbabilityTheory.gaussianLimit : Measure (NNReal → ℝ)))

lemma modelP_isProbability (ι : Type*) : IsProbabilityMeasure (modelP ι) := by
  unfold modelP
  infer_instance

noncomputable def modelB (ω : ModelSpace ι) (k : Option (ι × Bool)) (t : NNReal) : ℝ :=
  ProbabilityTheory.brownian t (ω k)

lemma modelB_preBrownian (k : Option (ι × Bool)) :
    IsPreBrownianReal (fun t ω => modelB ω k t) (modelP ι) := by
  constructor
  intro I
  have hproj : HasLaw (fun ω : ModelSpace ι => ω k) ProbabilityTheory.gaussianLimit (modelP ι) :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hb : HasLaw (fun f : NNReal → ℝ => I.restrict (ProbabilityTheory.brownian · f))
      (BrownianReal.projectiveFamily I) ProbabilityTheory.gaussianLimit :=
    ProbabilityTheory.hasLaw_restrict_brownian
  have hcomp : HasLaw (fun ω : ModelSpace ι => I.restrict (fun t => modelB ω k t))
      (BrownianReal.projectiveFamily I) (modelP ι) := by
    simpa [Function.comp_def, modelB] using hb.comp hproj
  simpa [modelB] using hcomp

lemma modelB_indep :
    iIndepFun (fun (k : Option (ι × Bool)) (ω : ModelSpace ι) (t : NNReal) => modelB ω k t)
      (modelP ι) := by
  have hcoord : iIndepFun (fun (k : Option (ι × Bool)) (ω : ModelSpace ι) => ω k)
      (modelP ι) := by
    unfold modelP
    exact iIndepFun_infinitePi (X := fun (_ : Option (ι × Bool)) (f : NNReal → ℝ) => f)
      (by fun_prop)
  let g : (Option (ι × Bool)) → (NNReal → ℝ) → (NNReal → ℝ) :=
    fun _ f t => ProbabilityTheory.brownian t f
  have hgmeas : ∀ k, Measurable (g k) := by
    intro k
    rw [measurable_pi_iff]
    intro t
    exact ProbabilityTheory.measurable_brownian t
  have hcomp := hcoord.comp g hgmeas
  convert hcomp using 1
  ext k ω t
  rfl

lemma modelJointB_gaussian :
    IsGaussianProcess
      (fun (kt : Option (ι × Bool) × NNReal) (ω : ModelSpace ι) => modelB ω kt.1 kt.2)
      (modelP ι) := by
  classical
  let B : Option (ι × Bool) → NNReal → ModelSpace ι → ℝ := fun k t ω => modelB ω k t
  have hB : ∀ k, IsPreBrownianReal (B k) (modelP ι) := fun k => modelB_preBrownian k
  have hindep : iIndepFun (fun k ω t => B k t ω) (modelP ι) := by
    simpa [B] using modelB_indep
  constructor
  intro I
  let D : Finset (Option (ι × Bool)) := I.image (fun kt : Option (ι × Bool) × NNReal => kt.1)
  let V : (d : {x // x ∈ D}) → ModelSpace ι → (I → ℝ) := fun d ω i =>
    if (i : Option (ι × Bool) × NNReal).1 = d.1 then B d.1 (i : Option (ι × Bool) × NNReal).2 ω else 0
  have hVgauss : ∀ d : {x // x ∈ D}, HasGaussianLaw (V d) (modelP ι) := by
    intro d
    let J : Finset NNReal := I.image (fun kt : Option (ι × Bool) × NNReal => kt.2)
    let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi (R := ℝ) (φ := fun _ : I => ℝ) (fun i =>
        if h : (i : Option (ι × Bool) × NNReal).1 = d.1 then
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ)
            ⟨(i : Option (ι × Bool) × NNReal).2, by
              refine Finset.mem_image.mpr ?_
              exact ⟨i.1, i.2, rfl⟩⟩)
        else 0)
    have hJ : HasGaussianLaw (fun ω => J.restrict (B d.1 · ω)) (modelP ι) :=
      (hB d.1).isGaussianProcess.hasGaussianLaw J
    have h := hJ.map_of_measurable L L.measurable
    convert h using 1
    ext ω i
    by_cases hi : (i : Option (ι × Bool) × NNReal).1 = d.1
    · simp [L, V, hi, Finset.restrict_def]
    · simp [L, V, hi, Finset.restrict_def]
  let Fg : (k : Option (ι × Bool)) → (NNReal → ℝ) → (I → ℝ) :=
    fun k f i => if (i : Option (ι × Bool) × NNReal).1 = k then f i.1.2 else 0
  have hFgmeas : ∀ k, Measurable (Fg k) := by
    intro k
    rw [measurable_pi_iff]
    intro i
    by_cases hi : (i : Option (ι × Bool) × NNReal).1 = k
    · simp only [Fg, hi, ite_true]
      exact measurable_pi_apply _
    · simp only [Fg, hi, ite_false]
      exact measurable_const
  have hVindep : iIndepFun V (modelP ι) := by
    have hcomp : iIndepFun (fun (d : {x // x ∈ D}) (ω : ModelSpace ι) =>
        Fg d.1 (fun t => B d.1 t ω)) (modelP ι) :=
      iIndepFun.precomp (f := fun k ω => Fg k (fun t => B k t ω))
        (g := fun d : {x // x ∈ D} => d.1) Subtype.val_injective
        (hindep.comp Fg hFgmeas)
    exact hcomp
  have hJointD : HasGaussianLaw (fun ω (d : {x // x ∈ D}) => V d ω) (modelP ι) :=
    iIndepFun.hasGaussianLaw hVgauss hVindep
  have hsum := hJointD.fun_sum
  convert hsum using 1
  ext ω i
  simp only [Finset.sum_apply]
  let d0 : {x // x ∈ D} := ⟨(i : Option (ι × Bool) × NNReal).1, by
    refine Finset.mem_image.mpr ?_
    exact ⟨i.1, i.2, rfl⟩⟩
  rw [Finset.sum_eq_single d0]
  · simp [V, d0, B]
  · intro d _ hne
    have hne' : (i : Option (ι × Bool) × NNReal).1 ≠ d.1 := by
      intro h
      apply hne
      apply Subtype.ext
      simpa [d0] using h.symm
    simp [V, hne']
  · intro h
    exact False.elim (h (Finset.mem_univ d0))


noncomputable def bridgeCLM {σ : Type*} [DecidableEq σ] (I : Finset σ)
    (a b c d : σ) (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I) (alpha : ℝ) :
    (I → ℝ) →L[ℝ] ℝ :=
  (1 - alpha) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨a, ha⟩ +
    alpha • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨b, hb⟩ +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨d, hd⟩ -
    alpha • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨c, hc⟩

lemma bridgeCLM_apply {σ : Type*} [DecidableEq σ] (I : Finset σ)
    (a b c d : σ) (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I) (alpha : ℝ) (z : I → ℝ) :
    bridgeCLM I a b c d ha hb hc hd alpha z =
      (1 - alpha) * z ⟨a, ha⟩ + alpha * z ⟨b, hb⟩ + z ⟨d, hd⟩ - alpha * z ⟨c, hc⟩ := by
  simp [bridgeCLM]

open scoped Classical in
noncomputable def modelY (S : SpineLoops ι) (H : ℝ)
    (B : Option (ι × Bool) → NNReal → ModelSpace ι → ℝ) :
    ℝ ⊕ ι × ℝ → ModelSpace ι → ℝ
  | Sum.inl h, ω =>
      if hp : S.Valid H (Sum.inl h) then
        if hg : h ∈ S.gaps then
          let i := Classical.choose (mem_gaps_iff.mp hg)
          let hs := Classical.choose_spec (mem_gaps_iff.mp hg)
          let y' : NNReal := ⟨h - S.c i, le_of_lt (sub_pos.mpr hs.1)⟩
          let wN : NNReal := ⟨S.w i, le_of_lt (S.w_pos i)⟩
          drivenBridge (fun t => B (some (i, false)) t ω) wN
            (B none (S.gapClock i) ω) (B none (S.gapClockEnd i) ω) y'
        else
          B none (S.clock ⟨h, hp.1⟩) ω
      else 0
  | Sum.inr (i, y), ω =>
      if hp : S.Valid H (Sum.inr (i, y)) then
        let yN : NNReal := ⟨y, hp.1⟩
        let zN : NNReal := ⟨S.z i, le_of_lt (S.z_pos i)⟩
        drivenBridge (fun t => B (some (i, true)) t ω) zN
          (B none (S.gapClock i) ω) (B none (S.gapClockEnd i) ω) yN
      else 0

lemma modelY_eq_outside (S : SpineLoops ι) {H : ℝ}
    (B : Option (ι × Bool) → NNReal → ModelSpace ι → ℝ) {h : ℝ}
    (hp : S.Valid H (Sum.inl h)) (hg : h ∉ S.gaps) (ω : ModelSpace ι) :
    modelY S H B (Sum.inl h) ω = B none (S.clock ⟨h, hp.1⟩) ω := by
  simp [modelY, hp, hg]

lemma modelY_eq_right (S : SpineLoops ι) {H : ℝ}
    (B : Option (ι × Bool) → NNReal → ModelSpace ι → ℝ) {h : ℝ}
    (hp : S.Valid H (Sum.inl h)) (hg : h ∈ S.gaps) (ω : ModelSpace ι) :
    let i := Classical.choose (mem_gaps_iff.mp hg)
    let hs := Classical.choose_spec (mem_gaps_iff.mp hg)
    let y' : NNReal := ⟨h - S.c i, le_of_lt (sub_pos.mpr hs.1)⟩
    let wN : NNReal := ⟨S.w i, le_of_lt (S.w_pos i)⟩
    modelY S H B (Sum.inl h) ω =
      drivenBridge (fun t => B (some (i, false)) t ω) wN
        (B none (S.gapClock i) ω) (B none (S.gapClockEnd i) ω) y' := by
  simp [modelY, hp, hg]

lemma modelY_eq_left (S : SpineLoops ι) {H : ℝ}
    (B : Option (ι × Bool) → NNReal → ModelSpace ι → ℝ) {i : ι} {y : ℝ}
    (hp : S.Valid H (Sum.inr (i, y))) (ω : ModelSpace ι) :
    let yN : NNReal := ⟨y, hp.1⟩
    let zN : NNReal := ⟨S.z i, le_of_lt (S.z_pos i)⟩
    modelY S H B (Sum.inr (i, y)) ω =
      drivenBridge (fun t => B (some (i, true)) t ω) zN
        (B none (S.gapClock i) ω) (B none (S.gapClockEnd i) ω) yN := by
  simp [modelY, hp]


lemma clm_pi_apply_eq_sum {σ : Type*} [Fintype σ] [DecidableEq σ]
    (L : (σ → ℝ) →L[ℝ] ℝ) (v : σ → ℝ) :
    L v = ∑ i : σ, L (Pi.single i (1 : ℝ)) * v i := by
  calc
    L v = ∑ i : σ, L.comp (ContinuousLinearMap.single ℝ (fun _ : σ => ℝ) i) (v i) :=
      (ContinuousLinearMap.sum_comp_single ℝ (fun _ : σ => ℝ) L v).symm
    _ = ∑ i : σ, L (Pi.single i (1 : ℝ)) * v i := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [ContinuousLinearMap.comp_apply]
      change L (Pi.single i (v i)) = L (Pi.single i (1 : ℝ)) * v i
      have hsingle : Pi.single i (v i) = v i • Pi.single i (1 : ℝ) := by
        ext j
        by_cases hji : j = i <;> simp [hji]
      rw [hsingle, map_smul, smul_eq_mul, mul_comm]

lemma modelB_integral_zero (k : Option (ι × Bool)) (t : NNReal) :
    ∫ ω, modelB ω k t ∂(modelP ι) = 0 :=
  (modelB_preBrownian k).integral_eval t

lemma modelB_integrable (k : Option (ι × Bool)) (t : NNReal) :
    Integrable (fun ω => modelB ω k t) (modelP ι) :=
  (modelB_preBrownian k).integrable_eval t

lemma modelY_rep (S : SpineLoops ι) {H : ℝ}
    (p : ℝ ⊕ ι × ℝ) :
    ∃ (I : Finset (Option (ι × Bool) × NNReal)) (L : (I → ℝ) →L[ℝ] ℝ),
      ∀ ω, modelY S H (fun k t ω => modelB ω k t) p ω =
        L (I.restrict (fun kt : Option (ι × Bool) × NNReal => modelB ω kt.1 kt.2)) := by
  classical
  by_cases hp : S.Valid H p
  · cases p with
    | inl h =>
        by_cases hg : h ∈ S.gaps
        · let i := Classical.choose (mem_gaps_iff.mp hg)
          let hs := Classical.choose_spec (mem_gaps_iff.mp hg)
          let y' : NNReal := ⟨h - S.c i, le_of_lt (sub_pos.mpr hs.1)⟩
          let wN : NNReal := ⟨S.w i, le_of_lt (S.w_pos i)⟩
          let kg : Option (ι × Bool) × NNReal := (none, S.gapClock i)
          let kd : Option (ι × Bool) × NNReal := (none, S.gapClockEnd i)
          let kt : Option (ι × Bool) × NNReal := (some (i, false), y')
          let kl : Option (ι × Bool) × NNReal := (some (i, false), wN)
          let I : Finset (Option (ι × Bool) × NNReal) := {kg, kd, kt, kl}
          let L : (I → ℝ) →L[ℝ] ℝ :=
            bridgeCLM I kg kd kl kt (by simp [I]) (by simp [I]) (by simp [I]) (by simp [I])
              ((y' : ℝ) / (wN : ℝ))
          refine ⟨I, L, fun ω => ?_⟩
          have hmy : modelY S H (fun k t ω => modelB ω k t) (Sum.inl h) ω =
              drivenBridge (fun t => modelB ω (some (i, false)) t) wN
                (modelB ω none (S.gapClock i)) (modelB ω none (S.gapClockEnd i)) y' := by
            simp [modelY, hp, hg, i, y', wN]
          rw [hmy]
          rw [bridgeCLM_apply]
          simp only [Finset.restrict_def]
          dsimp [L, kg, kd, kl, kt, drivenBridge]
          ring
        · let kt : Option (ι × Bool) × NNReal := (none, S.clock ⟨h, hp.1⟩)
          let I : Finset (Option (ι × Bool) × NNReal) := {kt}
          let L : (I → ℝ) →L[ℝ] ℝ :=
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨kt, by simp [I]⟩
          refine ⟨I, L, fun ω => ?_⟩
          simp [modelY, hp, hg, L, kt, Finset.restrict_def]
    | inr iy =>
        rcases iy with ⟨i, y⟩
        let yN : NNReal := ⟨y, hp.1⟩
        let zN : NNReal := ⟨S.z i, le_of_lt (S.z_pos i)⟩
        let kg : Option (ι × Bool) × NNReal := (none, S.gapClock i)
        let kd : Option (ι × Bool) × NNReal := (none, S.gapClockEnd i)
        let kt : Option (ι × Bool) × NNReal := (some (i, true), yN)
        let kl : Option (ι × Bool) × NNReal := (some (i, true), zN)
        let I : Finset (Option (ι × Bool) × NNReal) := {kg, kd, kt, kl}
        let L : (I → ℝ) →L[ℝ] ℝ :=
          bridgeCLM I kg kd kl kt (by simp [I]) (by simp [I]) (by simp [I]) (by simp [I])
            ((yN : ℝ) / (zN : ℝ))
        refine ⟨I, L, fun ω => ?_⟩
        have hmy : modelY S H (fun k t ω => modelB ω k t) (Sum.inr (i, y)) ω =
            drivenBridge (fun t => modelB ω (some (i, true)) t) zN
              (modelB ω none (S.gapClock i)) (modelB ω none (S.gapClockEnd i)) yN := by
          simp [modelY, hp, yN, zN]
        rw [hmy]
        rw [bridgeCLM_apply]
        simp only [Finset.restrict_def]
        dsimp [L, kg, kd, kl, kt, drivenBridge]
        ring
  · cases p with
    | inl h => exact ⟨∅, 0, fun ω => by simp [modelY, hp]⟩
    | inr iy => rcases iy with ⟨i, y⟩; exact ⟨∅, 0, fun ω => by simp [modelY, hp]⟩

lemma modelY_isGaussianProcess (S : SpineLoops ι) {H : ℝ} :
    IsGaussianProcess (fun p ω => modelY S H (fun k t ω => modelB ω k t) p ω) (modelP ι) := by
  refine modelJointB_gaussian.of_isGaussianProcess ?_
  intro p
  rcases S.modelY_rep (H := H) p with ⟨I, L, hL⟩
  exact ⟨I, L, hL⟩

lemma integral_clm_restrict_modelB_zero
    (I : Finset (Option (ι × Bool) × NNReal)) (L : (I → ℝ) →L[ℝ] ℝ) :
    ∫ ω, L (I.restrict (fun kt : Option (ι × Bool) × NNReal => modelB ω kt.1 kt.2))
      ∂(modelP ι) = 0 := by
  classical
  have hfun : (fun ω => L (I.restrict (fun kt : Option (ι × Bool) × NNReal => modelB ω kt.1 kt.2))) =
      fun ω => ∑ i : I, L (Pi.single i (1 : ℝ)) * modelB ω i.1.1 i.1.2 := by
    ext ω
    rw [clm_pi_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [hfun]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul, modelB_integral_zero]
    ring
  · intro i _
    exact (modelB_integrable i.1.1 i.1.2).const_mul _

lemma modelY_integral_zero (S : SpineLoops ι) {H : ℝ} (p : ℝ ⊕ ι × ℝ) :
    ∫ ω, modelY S H (fun k t ω => modelB ω k t) p ω ∂(modelP ι) = 0 := by
  rcases S.modelY_rep (H := H) p with ⟨I, L, hL⟩
  have hcongr : (fun ω => modelY S H (fun k t ω => modelB ω k t) p ω) =
      fun ω => L (I.restrict (fun kt : Option (ι × Bool) × NNReal => modelB ω kt.1 kt.2)) :=
    funext hL
  rw [hcongr]
  exact integral_clm_restrict_modelB_zero I L


lemma trunk_inl_zero (S : SpineLoops ι) : S.trunk (Sum.inl 0) = 0 := by
  dsimp [trunk]
  have hsub : Icc 0 0 \ S.gaps ⊆ ({0} : Set ℝ) := by
    intro t ht
    exact le_antisymm ht.1.2 ht.1.1
  have hnull : volume ({0} : Set ℝ) = 0 := by simp
  have hne : volume ({0} : Set ℝ) ≠ (⊤ : ENNReal) := by rw [hnull]; simp
  exact measureReal_mono_null hsub (by simp [Measure.real, hnull]) hne

lemma position_inl_zero (S : SpineLoops ι) (r : ι) :
    S.position r (Sum.inl 0) = S.w r := by
  dsimp [position]
  have hzero : volume.real (Icc 0 0 ∩ Ioo (S.c r) (S.c r + S.w r)) = 0 := by
    have hsub : Icc 0 0 ∩ Ioo (S.c r) (S.c r + S.w r) ⊆ ({0} : Set ℝ) := by
      intro t ht; exact le_antisymm ht.1.2 ht.1.1
    have hnull : volume ({0} : Set ℝ) = 0 := by simp
    have hne : volume ({0} : Set ℝ) ≠ (⊤ : ENNReal) := by rw [hnull]; simp
    exact measureReal_mono_null hsub (by simp [Measure.real, hnull]) hne
  rw [hzero]
  ring

lemma labelVar_base_outside [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {h : ℝ} (hh0 : 0 ≤ h) (hng : h ∉ S.gaps) :
    S.labelVar (Sum.inl 0) (Sum.inl h) = S.clockR h := by
  have htrunk0 := S.trunk_inl_zero
  have htrunkh : 0 ≤ S.trunk (Sum.inl h) := by
    dsimp [trunk]; exact measureReal_nonneg
  have hdiff_vol : volume.real (Ioc 0 h \ S.gaps) = volume.real (Icc 0 h \ S.gaps) := by
    have hunion : Icc 0 h = ({0} : Set ℝ) ∪ Ioc 0 h := by
      ext t; constructor
      · intro ht
        by_cases h0 : t = 0
        · exact Or.inl h0
        · exact Or.inr ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), ht.2⟩
      · rintro (rfl | ht)
        · exact ⟨le_rfl, hh0⟩
        · exact ⟨le_of_lt ht.1, ht.2⟩
    have h0not : (0 : ℝ) ∉ S.gaps := S.zero_not_mem_gaps
    have hdiff : Icc 0 h \ S.gaps = (Ioc 0 h \ S.gaps) ∪ ({0} : Set ℝ) := by
      rw [hunion]
      ext t
      simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inr h1
        · exact Or.inl ⟨h1, h2⟩
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨Or.inr h1, h2⟩
        · exact ⟨Or.inl rfl, h0not⟩
    have hdisj : Disjoint (Ioc 0 h \ S.gaps) ({0} : Set ℝ) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      have ht0 : t = 0 := ht2
      have hlt : 0 < t := ht1.1.1
      linarith
    have hmeas2 : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
    have hfin1 : volume (Ioc 0 h \ S.gaps) ≠ (⊤ : ENNReal) :=
      ne_top_of_le_ne_top (volume_Icc_ne_top 0 h)
        (measure_mono (fun t ht => ⟨le_of_lt ht.1.1, ht.1.2⟩))
    have hfin2 : volume ({0} : Set ℝ) ≠ (⊤ : ENNReal) := by simp
    rw [hdiff, measureReal_union hdisj hmeas2 hfin1 hfin2]
    have hsing : volume.real ({0} : Set ℝ) = 0 := by simp [Measure.real]
    rw [hsing, add_zero]
  have hpos (r : ι) : S.position r (Sum.inl h) =
      if S.c r + S.w r ≤ h then 0 else S.w r := by
    dsimp [position]
    by_cases hle : h ≤ S.c r
    · have hempty : Icc 0 h ∩ Ioo (S.c r) (S.c r + S.w r) = ∅ := by
        ext t; simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, ht2⟩, ht1, _⟩
        linarith
      have hnot : ¬ S.c r + S.w r ≤ h := by linarith [S.w_pos r]
      simp [hempty, hnot]
    · have hge : S.c r + S.w r ≤ h := by
        by_contra hnot
        apply hng
        refine mem_iUnion.mpr ⟨r, ?_⟩
        exact ⟨lt_of_not_ge hle, lt_of_not_ge hnot⟩
      have hset : Icc 0 h ∩ Ioo (S.c r) (S.c r + S.w r) = Ioo (S.c r) (S.c r + S.w r) := by
        ext t; simp only [mem_inter_iff, mem_Icc, mem_Ioo]
        constructor
        · intro ht; exact ht.2
        · intro ht
          exact ⟨⟨le_trans (S.c_nonneg r) (le_of_lt ht.1), le_trans (le_of_lt ht.2) hge⟩, ht⟩
      rw [hset]
      have hle' : S.c r ≤ S.c r + S.w r := by linarith [S.w_pos r]
      rw [Real.volume_real_Ioo_of_le hle']
      simp [hge]
  have hsum_eq : (∑' r, (|S.position r (Sum.inl 0) - S.position r (Sum.inl h)| -
        (S.position r (Sum.inl 0) - S.position r (Sum.inl h)) ^ 2 / (S.w r + S.z r))) =
      ∑' r, (S.z r / (S.w r + S.z r)) *
        volume.real (Ioc 0 h ∩ Ioo (S.c r) (S.c r + S.w r)) := by
    refine tsum_congr fun r => ?_
    rw [S.position_inl_zero r, hpos r]
    by_cases hle : S.c r + S.w r ≤ h
    · have hvol : volume.real (Ioc 0 h ∩ Ioo (S.c r) (S.c r + S.w r)) = S.w r := by
        have hset : Ioc 0 h ∩ Ioo (S.c r) (S.c r + S.w r) = Ioo (S.c r) (S.c r + S.w r) := by
          ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
          constructor
          · intro ht; exact ht.2
          · intro ht
            exact ⟨⟨lt_of_le_of_lt (S.c_nonneg r) ht.1, le_trans (le_of_lt ht.2) hle⟩, ht⟩
        rw [hset]
        have hle' : S.c r ≤ S.c r + S.w r := by linarith [S.w_pos r]
        rw [Real.volume_real_Ioo_of_le hle']
        ring
      have hsumpos : 0 < S.w r + S.z r := add_pos (S.w_pos r) (S.z_pos r)
      have hwr : 0 ≤ S.w r := (S.w_pos r).le
      simp only [hle, ite_true, sub_zero, hvol, abs_of_nonneg hwr]
      field_simp [hsumpos.ne']
      ring
    · have hle_c : h ≤ S.c r := by
        by_contra hnot
        apply hng
        refine mem_iUnion.mpr ⟨r, ?_⟩
        exact ⟨lt_of_not_ge hnot, lt_of_not_ge hle⟩
      have hempty : Ioc 0 h ∩ Ioo (S.c r) (S.c r + S.w r) = ∅ := by
        ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, ht2⟩, ht1, _⟩
        linarith
      have hwr : 0 ≤ S.w r := (S.w_pos r).le
      simp only [hle, ite_false]
      rw [hempty]
      simp
  have hclock := S.clockR_sub hH hS (a := 0) (b := h) le_rfl hh0
  rw [S.clockR_zero, sub_zero, hdiff_vol,
    show volume.real (Icc 0 h \ S.gaps) = S.trunk (Sum.inl h) from rfl, ← hsum_eq] at hclock
  dsimp [labelVar]
  rw [htrunk0, zero_sub, abs_neg, abs_of_nonneg htrunkh]
  exact hclock.symm


lemma volumeReal_Ioc_inter_gap [Countable ι] (S : SpineLoops ι) {a b : ℝ} {i : ι}
    (hna : a ∉ S.gaps) (hnb : b ∉ S.gaps) :
    volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) =
      if a ≤ S.c i ∧ S.c i + S.w i ≤ b then S.w i else 0 := by
  have hle : S.c i ≤ S.c i + S.w i := by linarith [S.w_pos i]
  by_cases hcond : a ≤ S.c i ∧ S.c i + S.w i ≤ b
  · have hset : Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i) = Ioo (S.c i) (S.c i + S.w i) := by
      ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
      constructor
      · intro ht; exact ht.2
      · intro ht
        refine ⟨⟨?_, le_trans (le_of_lt ht.2) hcond.2⟩, ht⟩
        exact lt_of_le_of_lt hcond.1 ht.1
    have hvol : volume.real (Ioo (S.c i) (S.c i + S.w i)) = S.w i := by
      rw [Real.volume_real_Ioo_of_le hle]; ring
    rw [hset, hvol]
    simp [hcond]
  · have hdisj : Disjoint (Ioc a b) (Ioo (S.c i) (S.c i + S.w i)) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      by_cases h1 : a ≤ S.c i
      · by_cases h2 : S.c i + S.w i ≤ b
        · exact hcond ⟨h1, h2⟩
        · have hb_lt : b < S.c i + S.w i := lt_of_not_ge h2
          have hc_lt_b : S.c i < b := by linarith [ht1.1, ht1.2, ht2.1]
          exact hnb (mem_iUnion.mpr ⟨i, ⟨hc_lt_b, hb_lt⟩⟩)
      · have hca : S.c i < a := lt_of_not_ge h1
        have ha_lt : a < S.c i + S.w i := by linarith [ht1.1, ht2.2]
        exact hna (mem_iUnion.mpr ⟨i, ⟨hca, ha_lt⟩⟩)
    have hempty : Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i) = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp hdisj
    rw [hempty]
    simp [hcond]

lemma clockR_sub_outside [Countable ι] (S : SpineLoops ι) {H : ℝ} (hH : 0 < H)
    (hS : ∀ i, S.c i + S.w i ≤ H) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hna : a ∉ S.gaps) (hnb : b ∉ S.gaps) :
    S.clockR b - S.clockR a =
      (1 / 3) * (S.trunk (Sum.inl b) - S.trunk (Sum.inl a)) +
        ∑' i, if a ≤ S.c i ∧ S.c i + S.w i ≤ b then S.delta i else 0 := by
  have hsub := S.clockR_sub hH hS ha hab
  have htrunk : volume.real (Ioc a b \ S.gaps) =
      S.trunk (Sum.inl b) - S.trunk (Sum.inl a) := by
    have h := volumeReal_Icc_inter_sub_eq ha hab S.gapsᶜ
      (S.gaps_open.measurableSet.compl)
    simpa [Set.sdiff_eq, trunk] using h.symm
  have hterm : ∀ i, (S.z i / (S.w i + S.z i)) *
        volume.real (Ioc a b ∩ Ioo (S.c i) (S.c i + S.w i)) =
      if a ≤ S.c i ∧ S.c i + S.w i ≤ b then S.delta i else 0 := by
    intro i
    rw [S.volumeReal_Ioc_inter_gap hna hnb]
    by_cases hc : a ≤ S.c i ∧ S.c i + S.w i ≤ b
    · simp [hc, S.delta_eq_weight_mul]
    · simp [hc]
  rw [hsub, htrunk, tsum_congr hterm]

end SpineLoops

end LevyMaps
