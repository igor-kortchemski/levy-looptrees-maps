module

public import LevyMaps.Geometry.CodedMetricMeasure
public import LevyMaps.Statements.MapDefinitions
public import LevyMaps.Proofs.Theorem12.LeafClock

/-!
# The metric measure space coded by a function on the square, and its distance to a finite map
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory Metric BGW.Skorokhod BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval Classical

/-- The functions on the square that are pseudo-distances on `[0,1]`. -/
def pseudometricCodes : Set C(I × I, ℝ) :=
  {c | (∀ s, c (s, s) = 0) ∧ (∀ s t, c (s, t) = c (t, s)) ∧ ∀ s t u, c (s, u) ≤ c (s, t) + c (t, u)}

/-- The continuous pseudo-distance given by a function on the square. -/
def codePseudometric (c : C(I × I, ℝ)) (hc : c ∈ pseudometricCodes) :
    CodedMetricMeasure.ContinuousPseudometric I where
  distance s t := c (s, t)
  self := hc.1
  comm := hc.2.1
  triangle := hc.2.2
  continuous_distance := c.continuous

/-- The quotient of `[0,1]` by a continuous pseudo-distance, with the image of Lebesgue measure. -/
noncomputable def quotientSpace (d : CodedMetricMeasure.ContinuousPseudometric I) : CompactMeasuredSpace.{0} :=
  haveI : Nonempty (CodedMetricMeasure.Space d) := ⟨CodedMetricMeasure.project _ 0⟩
  CompactMeasuredSpace.of (CodedMetricMeasure.Space d) ⟨CodedMetricMeasure.volumeMeasure d, inferInstance⟩

/-- The space coded by a function on the square, by the zero function if it is not a pseudo-distance. -/
noncomputable def codeSpace (c : C(I × I, ℝ)) : MeasuredGHSpace.{0} :=
  if hc : c ∈ pseudometricCodes then toMeasuredGHSpace (quotientSpace (codePseudometric c hc))
  else toMeasuredGHSpace (quotientSpace (codePseudometric 0 ⟨by simp, by simp, by simp⟩))

private lemma zeroCount_mono (k : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    zeroCount k a ≤ zeroCount k b := by
  unfold zeroCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 h, hi.2⟩

private lemma zeroCount_succ_of_zero {k : ℕ → ℕ} {i : ℕ} (hk : k i = 0) :
    zeroCount k (i + 1) = zeroCount k i + 1 := by
  unfold zeroCount
  rw [Finset.range_add_one, Finset.filter_insert]
  simp [hk]

private lemma exists_zeroIndex_of_lt_zeroCount {k : ℕ → ℕ} {n q : ℕ}
    (hq : q < zeroCount k n) :
    ∃ i < n, k i = 0 ∧ zeroCount k i = q := by
  induction n generalizing q with
  | zero => simp [zeroCount] at hq
  | succ m ih =>
    by_cases hk : k m = 0
    · have hz : zeroCount k (m + 1) = zeroCount k m + 1 := zeroCount_succ_of_zero hk
      rw [hz, Nat.lt_succ_iff] at hq
      rcases hq.eq_or_lt with heq | hlt
      · exact ⟨m, Nat.lt_succ_self m, hk, by omega⟩
      · obtain ⟨i, him, hki, hzi⟩ := ih hlt
        exact ⟨i, Nat.lt_succ_of_lt him, hki, hzi⟩
    · have hz : zeroCount k (m + 1) = zeroCount k m := by
        unfold zeroCount
        rw [Finset.range_add_one, Finset.filter_insert]
        simp [hk]
      rw [hz] at hq
      obtain ⟨i, him, hki, hzi⟩ := ih hq
      exact ⟨i, Nat.lt_succ_of_lt him, hki, hzi⟩

private noncomputable def nthZero (k : ℕ → ℕ) (n q : ℕ) (hq : q < zeroCount k n) : ℕ :=
  (exists_zeroIndex_of_lt_zeroCount hq).choose

private lemma nthZero_spec {k : ℕ → ℕ} {n q : ℕ} (hq : q < zeroCount k n) :
    nthZero k n q hq < n ∧ k (nthZero k n q hq) = 0 ∧
      zeroCount k (nthZero k n q hq) = q :=
  (exists_zeroIndex_of_lt_zeroCount hq).choose_spec

private lemma nthZero_lt {k : ℕ → ℕ} {n q : ℕ} (hq : q < zeroCount k n) :
    nthZero k n q hq < n :=
  (nthZero_spec hq).1

private lemma nthZero_zero {k : ℕ → ℕ} {n q : ℕ} (hq : q < zeroCount k n) :
    k (nthZero k n q hq) = 0 :=
  (nthZero_spec hq).2.1

private lemma zeroCount_nthZero {k : ℕ → ℕ} {n q : ℕ} (hq : q < zeroCount k n) :
    zeroCount k (nthZero k n q hq) = q :=
  (nthZero_spec hq).2.2

private lemma eq_of_isZero_zeroCount_eq {k : ℕ → ℕ} {i j : ℕ} (hi : k i = 0) (hj : k j = 0)
    (hc : zeroCount k i = zeroCount k j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have h1 : zeroCount k (i + 1) = zeroCount k i + 1 := zeroCount_succ_of_zero hi
    have h2 : zeroCount k (i + 1) ≤ zeroCount k j := zeroCount_mono k (Nat.succ_le_of_lt hlt)
    omega
  · exact heq
  · have h1 : zeroCount k (j + 1) = zeroCount k j + 1 := zeroCount_succ_of_zero hj
    have h2 : zeroCount k (j + 1) ≤ zeroCount k i := zeroCount_mono k (Nat.succ_le_of_lt hgt)
    omega

private noncomputable def zeroEquivFin {k : ℕ → ℕ} {n : ℕ} :
    {i : ℕ // i ∈ (Finset.range n).filter (fun i => k i = 0)} ≃ Fin (zeroCount k n) where
  toFun i :=
    ⟨zeroCount k i.1, by
      have hmem := i.2
      simp only [Finset.mem_filter, Finset.mem_range] at hmem
      have hle := zeroCount_mono k (Nat.succ_le_of_lt hmem.1)
      rw [zeroCount_succ_of_zero hmem.2] at hle
      exact Nat.lt_of_succ_le hle⟩
  invFun q :=
    ⟨nthZero k n q.1 q.2, by
      have hlt := nthZero_lt q.2
      have hk := nthZero_zero q.2
      simp [hlt, hk]⟩
  left_inv i := by
    apply Subtype.ext
    have hmem := i.2
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    have hq : zeroCount k i.1 < zeroCount k n := by
      have hle := zeroCount_mono k (Nat.succ_le_of_lt hmem.1)
      rw [zeroCount_succ_of_zero hmem.2] at hle
      exact Nat.lt_of_succ_le hle
    change nthZero k n (zeroCount k i.1) hq = i.1
    exact eq_of_isZero_zeroCount_eq (nthZero_zero hq) hmem.2 (zeroCount_nthZero hq)
  right_inv q := by
    apply Fin.ext
    exact zeroCount_nthZero q.2

theorem isClosed_pseudometricCodes : IsClosed pseudometricCodes := by
  have hself : IsClosed {c : C(I × I, ℝ) | ∀ s : I, c (s, s) = 0} := by
    have hset : {c : C(I × I, ℝ) | ∀ s : I, c (s, s) = 0} =
        ⋂ s : I, {c : C(I × I, ℝ) | c (s, s) = 0} := by
      ext c
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    exact isClosed_iInter fun s =>
      isClosed_eq (continuous_eval_const (s, s)) continuous_const
  have hsymm : IsClosed {c : C(I × I, ℝ) | ∀ s t : I, c (s, t) = c (t, s)} := by
    have hset : {c : C(I × I, ℝ) | ∀ s t : I, c (s, t) = c (t, s)} =
        ⋂ s : I, ⋂ t : I, {c : C(I × I, ℝ) | c (s, t) = c (t, s)} := by
      ext c
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_eq (continuous_eval_const (s, t)) (continuous_eval_const (t, s))
  have htri : IsClosed
      {c : C(I × I, ℝ) | ∀ s t u : I, c (s, u) ≤ c (s, t) + c (t, u)} := by
    have hset : {c : C(I × I, ℝ) | ∀ s t u : I, c (s, u) ≤ c (s, t) + c (t, u)} =
        ⋂ s : I, ⋂ t : I, ⋂ u : I,
          {c : C(I × I, ℝ) | c (s, u) ≤ c (s, t) + c (t, u)} := by
      ext c
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun u =>
      isClosed_le (continuous_eval_const (s, u))
        ((continuous_eval_const (s, t)).add (continuous_eval_const (t, u)))
  exact hself.inter (hsymm.inter htri)

theorem continuousOn_codeSpace : ContinuousOn codeSpace pseudometricCodes := by
  rw [Metric.continuousOn_iff]
  intro c hc ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  intro c' hc' hdist
  have hpoint : ∀ s t : I, |c' (s, t) - c (s, t)| ≤ dist c' c := by
    intro s t
    have h := ContinuousMap.dist_apply_le_dist (f := c') (g := c) (s, t)
    simpa [Real.dist_eq, Subtype.dist_eq] using h
  have hdist_eq :
      dist (codeSpace c') (codeSpace c) =
        ghpDistance
          ((volume : Measure I).map
            (CodedMetricMeasure.project (codePseudometric c' hc')))
          ((volume : Measure I).map
            (CodedMetricMeasure.project (codePseudometric c hc))) := by
    simp only [codeSpace]
    rw [dite_eq_left hc', dite_eq_left hc]
    rw [MeasuredGHSpace.dist_toMeasuredGHSpace]
    simp only [quotientSpace, CompactMeasuredSpace.distance, CompactMeasuredSpace.of,
      CodedMetricMeasure.volumeMeasure, CodedMetricMeasure.codingMeasure,
      ProbabilityMeasure.toMeasure]
  have hη : (0 : ℝ) < ε / 4 := by positivity
  have hdis : ∀ s t : I,
      |dist (CodedMetricMeasure.project (codePseudometric c' hc') s)
          (CodedMetricMeasure.project (codePseudometric c' hc') t) -
        dist (CodedMetricMeasure.project (codePseudometric c hc) s)
          (CodedMetricMeasure.project (codePseudometric c hc) t)| ≤
        2 * (ε / 4) := by
    intro s t
    rw [CodedMetricMeasure.dist_project, CodedMetricMeasure.dist_project]
    change |c' (s, t) - c (s, t)| ≤ 2 * (ε / 4)
    have hlt : |c' (s, t) - c (s, t)| < ε / 2 :=
      lt_of_le_of_lt (hpoint s t) hdist
    linarith
  have hghp := BGW.MetricMeasure.ghpDistance_map_le_of_distortion
    (volume : Measure I)
    (CodedMetricMeasure.project (codePseudometric c' hc'))
    (CodedMetricMeasure.project (codePseudometric c hc))
    (CodedMetricMeasure.measurable_project _)
    (CodedMetricMeasure.measurable_project _)
    (CodedMetricMeasure.project_surjective _)
    (CodedMetricMeasure.project_surjective _)
    hη hdis
  rw [hdist_eq]
  linarith

theorem measurable_codeSpace [MeasurableSpace C(I × I, ℝ)] [BorelSpace C(I × I, ℝ)] : Measurable codeSpace := by
  have hs : MeasurableSet pseudometricCodes := isClosed_pseudometricCodes.measurableSet
  have hdom : Continuous (pseudometricCodes.domRestrict codeSpace) := by
    rw [← continuousOn_iff_continuous_domRestrict]
    exact continuousOn_codeSpace
  have hcompl : Continuous ((pseudometricCodesᶜ).domRestrict codeSpace) := by
    have hconst : (pseudometricCodesᶜ).domRestrict codeSpace =
        fun _ => toMeasuredGHSpace (quotientSpace
          (codePseudometric 0 ⟨by simp, by simp, by simp⟩)) := by
      funext c
      simp only [Set.domRestrict]
      dsimp [codeSpace]
      exact dite_eq_right c.2
    rw [hconst]
    exact continuous_const
  exact measurable_of_restrict_of_restrict_compl hs hdom.measurable hcompl.measurable

private noncomputable def unitPos (n : ℕ) (hn : 0 < n) (i : ℕ) (hi : i ≤ n) : I :=
  ⟨(i : ℝ) / n, div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg n),
    (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hi)⟩

private lemma unitPos_coe_of_le {n : ℕ} (hn : 0 < n) {i : ℕ} (hi : i ≤ n) :
    (unitPos n hn i hi : ℝ) = (i : ℝ) / n :=
  rfl

private noncomputable def bin (Z : ℕ) (hZ : 0 < Z) (q : Fin Z) : Set I :=
  Ioc (unitPos Z hZ q.1 (Nat.le_of_lt q.2))
    (unitPos Z hZ (q.1 + 1) (Nat.succ_le_of_lt q.2))

private lemma volume_bin {Z : ℕ} (hZ : 0 < Z) (q : Fin Z) :
    volume (bin Z hZ q) = (Z : ENNReal)⁻¹ := by
  unfold bin
  rw [unitInterval.volume_Ioc]
  have hsub : ((unitPos Z hZ (q.1 + 1) (Nat.succ_le_of_lt q.2) : I) : ℝ) -
      ((unitPos Z hZ q.1 (Nat.le_of_lt q.2) : I) : ℝ) = 1 / (Z : ℝ) := by
    rw [unitPos_coe_of_le hZ (Nat.succ_le_of_lt q.2),
      unitPos_coe_of_le hZ (Nat.le_of_lt q.2), ← sub_div]
    congr 1
    push_cast
    ring
  rw [hsub, one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hZ)]
  simp

private lemma volume_biUnion_bins {Z : ℕ} (hZ : 0 < Z) (s : Finset (Fin Z)) :
    volume (⋃ q ∈ s, bin Z hZ q) = (s.card : ENNReal) / (Z : ENNReal) := by
  have hdisj : PairwiseDisjoint (s : Set (Fin Z)) (bin Z hZ) := by
    intro q _ r _ hqr
    rw [Function.onFun, Set.disjoint_left]
    intro u huq hur
    rcases lt_or_gt_of_ne hqr with hlt | hgt
    · have hle : q.1 + 1 ≤ r.1 := Nat.succ_le_of_lt hlt
      have h1 : (u : ℝ) ≤ (unitPos Z hZ (q.1 + 1) (Nat.succ_le_of_lt q.2) : ℝ) := by
        exact_mod_cast huq.2
      have h2 : (unitPos Z hZ r.1 (Nat.le_of_lt r.2) : ℝ) < (u : ℝ) := by
        exact_mod_cast hur.1
      have hle' : (unitPos Z hZ (q.1 + 1) (Nat.succ_le_of_lt q.2) : ℝ) ≤
          (unitPos Z hZ r.1 (Nat.le_of_lt r.2) : ℝ) := by
        rw [unitPos_coe_of_le hZ (Nat.succ_le_of_lt q.2),
          unitPos_coe_of_le hZ (Nat.le_of_lt r.2)]
        gcongr
      linarith
    · have hle : r.1 + 1 ≤ q.1 := Nat.succ_le_of_lt hgt
      have h1 : (u : ℝ) ≤ (unitPos Z hZ (r.1 + 1) (Nat.succ_le_of_lt r.2) : ℝ) := by
        exact_mod_cast hur.2
      have h2 : (unitPos Z hZ q.1 (Nat.le_of_lt q.2) : ℝ) < (u : ℝ) := by
        exact_mod_cast huq.1
      have hle' : (unitPos Z hZ (r.1 + 1) (Nat.succ_le_of_lt r.2) : ℝ) ≤
          (unitPos Z hZ q.1 (Nat.le_of_lt q.2) : ℝ) := by
        rw [unitPos_coe_of_le hZ (Nat.succ_le_of_lt r.2),
          unitPos_coe_of_le hZ (Nat.le_of_lt q.2)]
        gcongr
      linarith
  rw [measure_biUnion_finset hdisj (fun q _ => measurableSet_Ioc)]
  simp_rw [volume_bin hZ]
  rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private noncomputable def zeroOptionToVertex {l n : ℕ} (R : RawOrientedPointedMap l)
    (k : ℕ → ℕ) (v : ℕ → OrbitClass R.rotation.vertex)
    (o : Option {i : ℕ // i ∈ (Finset.range n).filter (fun i => k i = 0)}) : MapVertex R :=
  match o with
  | none => ⟨R.point⟩
  | some i => ⟨v i.1⟩

private noncomputable def vertexToZeroOption {l n : ℕ} (R : RawOrientedPointedMap l)
    (k : ℕ → ℕ) (v : ℕ → OrbitClass R.rotation.vertex)
    (hsurj : ∀ w, w ≠ R.point → ∃ i < n, k i = 0 ∧ v i = w)
    (w : MapVertex R) : Option {i : ℕ // i ∈ (Finset.range n).filter (fun i => k i = 0)} :=
  if hw : w.orbit = R.point then none
  else
    some ⟨Classical.choose (hsurj w.orbit hw), by
      have hs := Classical.choose_spec (hsurj w.orbit hw)
      simp [hs.1, hs.2.1]⟩

private noncomputable def vertexEquiv {l n : ℕ} (R : RawOrientedPointedMap l) (k : ℕ → ℕ)
    (v : ℕ → OrbitClass R.rotation.vertex)
    (hpoint : ∀ i < n, v i ≠ R.point)
    (hinj : ∀ i < n, ∀ i' < n, k i = 0 → k i' = 0 → v i = v i' → i = i')
    (hsurj : ∀ w, w ≠ R.point → ∃ i < n, k i = 0 ∧ v i = w) :
    Option {i : ℕ // i ∈ (Finset.range n).filter (fun i => k i = 0)} ≃ MapVertex R where
  toFun := zeroOptionToVertex R k v
  invFun := vertexToZeroOption R k v hsurj
  left_inv o := by
    cases o with
    | none => simp [zeroOptionToVertex, vertexToZeroOption]
    | some i =>
      have hmem := i.2
      simp only [Finset.mem_filter, Finset.mem_range] at hmem
      have hne : v i.1 ≠ R.point := hpoint i.1 hmem.1
      have hspec := Classical.choose_spec (hsurj (v i.1) hne)
      have heq : Classical.choose (hsurj (v i.1) hne) = i.1 :=
        hinj (Classical.choose (hsurj (v i.1) hne)) hspec.1 i.1 hmem.1
          hspec.2.1 hmem.2 hspec.2.2
      have h1 : vertexToZeroOption R k v hsurj ⟨v i.1⟩ =
          some ⟨Classical.choose (hsurj (v i.1) hne), by
            have hs := Classical.choose_spec (hsurj (v i.1) hne)
            simp [hs.1, hs.2.1]⟩ := by
        unfold vertexToZeroOption
        simp [hne]
      change vertexToZeroOption R k v hsurj (zeroOptionToVertex R k v (some i)) = some i
      change vertexToZeroOption R k v hsurj (⟨v i.1⟩ : MapVertex R) = some i
      rw [h1]
      exact congrArg Option.some (Subtype.ext heq)
  right_inv w := by
    by_cases hw : w.orbit = R.point
    · cases w with
      | mk orb =>
        simp only at hw
        subst hw
        simp [zeroOptionToVertex, vertexToZeroOption]
    · have h1 : vertexToZeroOption R k v hsurj w =
          some ⟨Classical.choose (hsurj w.orbit hw), by
            have hs := Classical.choose_spec (hsurj w.orbit hw)
            simp [hs.1, hs.2.1]⟩ := by
        unfold vertexToZeroOption
        simp [hw]
      change zeroOptionToVertex R k v (vertexToZeroOption R k v hsurj w) = w
      rw [h1]
      have hspec := Classical.choose_spec (hsurj w.orbit hw)
      change (⟨v (Classical.choose (hsurj w.orbit hw))⟩ : MapVertex R) = w
      cases w with
      | mk orb =>
        simp only at hspec ⊢
        exact congrArg MapVertex.mk hspec.2.2

private lemma card_mapVertex_eq_zeroCount_succ {l n : ℕ} (R : RawOrientedPointedMap l) (k : ℕ → ℕ)
    (v : ℕ → OrbitClass R.rotation.vertex)
    (hpoint : ∀ i < n, v i ≠ R.point)
    (hinj : ∀ i < n, ∀ i' < n, k i = 0 → k i' = 0 → v i = v i' → i = i')
    (hsurj : ∀ w, w ≠ R.point → ∃ i < n, k i = 0 ∧ v i = w) :
    Fintype.card (MapVertex R) = zeroCount k n + 1 := by
  rw [← Fintype.card_congr (vertexEquiv R k v hpoint hinj hsurj), Fintype.card_option]
  simp [zeroCount]

private lemma uniformOfFinset_real_apply {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (t : Set α) :
    (Measure.uniformOfFinset s).real t =
      ((s.filter fun a => a ∈ t).card : ℝ) / (s.card : ℝ) := by
  classical
  rw [Measure.real, Measure.uniformOfFinset_apply, ENNReal.toReal_div]
  simp

/-- A finite map whose vertices, other than the distinguished one, are listed by the zeros of a word of length
`n` is close to the space coded by a pseudo-distance `d` on `[0,1]`, if `d` is close to the distances multiplied by `a`
of the vertices listed, varies little at the scale `κ`, if the zeros are close to uniform among the
positions, and if the distinguished vertex has a neighbour. -/
theorem dist_scale_mapSpace_codeSpace_le {l n : ℕ} (hn : 0 < n) (R : RawOrientedPointedMap l) (k : ℕ → ℕ)
    (v : ℕ → OrbitClass R.rotation.vertex) (hpoint : ∀ i < n, v i ≠ R.point)
    (hinj : ∀ i < n, ∀ i' < n, k i = 0 → k i' = 0 → v i = v i' → i = i')
    (hsurj : ∀ w, w ≠ R.point → ∃ i < n, k i = 0 ∧ v i = w)
    (hnbr : ∃ i < n, (mapSimpleGraph R.rotation).dist (v i) R.point = 1)
    {a δ κ : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hclock : ∀ b ≤ n, |(zeroCount k b : ℝ) / zeroCount k n - b / n| ≤ κ)
    (c : C(I × I, ℝ)) (hc : c ∈ pseudometricCodes)
    (hmod : ∀ s t : I, |(s : ℝ) - t| ≤ 2 * κ + 2 / n → c (s, t) ≤ δ)
    (hdist : ∀ i < n, ∀ i' < n, ∀ s t : I, (s : ℝ) = i / n → (t : ℝ) = i' / n →
      |a * (mapSimpleGraph R.rotation).dist (v i) (v i') - c (s, t)| ≤ δ) :
    dist (MeasuredGHSpace.scale a ha (toMeasuredGHSpace (rawMapSpace R))) (codeSpace c) ≤
      10 * (δ + a + 1 / zeroCount k n) := by
  let Z : ℕ := zeroCount k n
  have hZ : 0 < Z := by
    obtain ⟨i0, hi0, hdist0⟩ := hnbr
    have hne : v i0 ≠ R.point := by
      intro h
      rw [h, SimpleGraph.dist_self] at hdist0
      norm_num at hdist0
    obtain ⟨j, hjn, hkj, _⟩ := hsurj (v i0) hne
    dsimp [Z, zeroCount]
    exact Finset.card_pos.mpr ⟨j, by simp [Finset.mem_range, hjn, hkj]⟩
  have hδ : 0 ≤ δ := by
    have h := hdist 0 hn 0 hn (unitPos n hn 0 (Nat.zero_le n))
      (unitPos n hn 0 (Nat.zero_le n)) rfl rfl
    simpa [hc.1] using h
  let d : CodedMetricMeasure.ContinuousPseudometric I := codePseudometric c hc
  let Y : Type := CodedMetricMeasure.Space d
  let π : I → Y := CodedMetricMeasure.project d
  have hπ_meas : Measurable π := CodedMetricMeasure.measurable_project d
  have hYdist : ∀ s t : I, dist (π s) (π t) = c (s, t) := by
    intro s t
    change dist (CodedMetricMeasure.project d s) (CodedMetricMeasure.project d t) = c (s, t)
    rw [CodedMetricMeasure.dist_project d s t]
    rfl
  let sc : Set.Ioi (0 : ℝ) := ⟨a, ha⟩
  let X : Type := ScaledMetric sc (MapVertex R)
  let μ : Measure X :=
    ((Measure.uniformOfFinset (Finset.univ : Finset (MapVertex R)) : Measure (MapVertex R)).map
      (ScaledMetric.toScaled sc))
  let ν : Measure Y := CodedMetricMeasure.volumeMeasure d
  have hν_eq : ν = (volume : Measure I).map π := rfl
  let pt : MapVertex R := ⟨R.point⟩
  let vert : ℕ → MapVertex R := fun i => ⟨v i⟩
  let i0 : ℕ := Classical.choose hnbr
  have hi0n : i0 < n := (Classical.choose_spec hnbr).1
  have hi0dist : (mapSimpleGraph R.rotation).dist (v i0) R.point = 1 :=
    (Classical.choose_spec hnbr).2
  let f : X → Y := fun x =>
    let w : MapVertex R := ScaledMetric.ofScaled sc x
    if hw : w.orbit = R.point then
      π (unitPos n hn i0 (Nat.le_of_lt hi0n))
    else
      let i := Classical.choose (hsurj w.orbit hw)
      π (unitPos n hn i (Nat.le_of_lt (Classical.choose_spec (hsurj w.orbit hw)).1))
  let hFintypeX : Fintype X := Fintype.ofEquiv (MapVertex R) (ScaledMetric.equiv sc (MapVertex R))
  have hf : Measurable f := measurable_of_finite f
  have f_point : f (ScaledMetric.toScaled sc pt) =
      π (unitPos n hn i0 (Nat.le_of_lt hi0n)) := by
    dsimp [f]
    simp [pt]
  have f_eq_of_zero : ∀ (i : ℕ) (hi : i < n), k i = 0 → ∀ w : MapVertex R, v i = w.orbit →
      f (ScaledMetric.toScaled sc w) = π (unitPos n hn i (Nat.le_of_lt hi)) := by
    intro i hi hki w hv
    have hne : w.orbit ≠ R.point := by
      intro h
      exact hpoint i hi (hv.trans h)
    have hspec := Classical.choose_spec (hsurj w.orbit hne)
    have heq : Classical.choose (hsurj w.orbit hne) = i :=
      hinj (Classical.choose (hsurj w.orbit hne)) hspec.1 i hi hspec.2.1 hki
        (hspec.2.2.trans hv.symm)
    dsimp [f]
    change (if hw : w.orbit = R.point then
        π (unitPos n hn i0 (Nat.le_of_lt hi0n))
      else
        π (unitPos n hn (Classical.choose (hsurj w.orbit hw))
          (Nat.le_of_lt (Classical.choose_spec (hsurj w.orbit hw)).1))) =
      π (unitPos n hn i (Nat.le_of_lt hi))
    split_ifs with hw
    · exact absurd hw hne
    · congr 1
      exact Subtype.ext (by simp [unitPos, heq])
  have hf_vert : ∀ (i : ℕ) (hi : i < n), k i = 0 →
      f (ScaledMetric.toScaled sc (vert i)) = π (unitPos n hn i (Nat.le_of_lt hi)) := by
    intro i hi hki
    exact f_eq_of_zero i hi hki (vert i) rfl
  have hXdist : ∀ x y : X,
      dist x y = a * dist (ScaledMetric.ofScaled sc x) (ScaledMetric.ofScaled sc y) := by
    intro x y
    calc
      dist x y = dist (ScaledMetric.toScaled sc (ScaledMetric.ofScaled sc x))
          (ScaledMetric.toScaled sc (ScaledMetric.ofScaled sc y)) := by
        rw [ScaledMetric.toScaled_ofScaled sc x, ScaledMetric.toScaled_ofScaled sc y]
      _ = a * dist (ScaledMetric.ofScaled sc x) (ScaledMetric.ofScaled sc y) := by
        rw [ScaledMetric.dist_toScaled]
  have hgraphDist : ∀ i j : ℕ,
      dist (vert i) (vert j) = ((mapSimpleGraph R.rotation).dist (v i) (v j) : ℝ) := by
    intro i j
    rfl
  have hdist : ∀ x x' : X,
      |dist x x' - dist (f x) (f x')| ≤ 2 * (δ + a) := by
    have hcase_point : ∀ x x' : X, (ScaledMetric.ofScaled sc x).orbit = R.point →
        |dist x x' - dist (f x) (f x')| ≤ 2 * (δ + a) := by
      intro x x' hw
      let w : MapVertex R := ScaledMetric.ofScaled sc x
      let w' : MapVertex R := ScaledMetric.ofScaled sc x'
      have hwpt : w = pt := congrArg MapVertex.mk hw
      have hxpt : x = ScaledMetric.toScaled sc pt := by
        rw [← ScaledMetric.toScaled_ofScaled sc x]
        change ScaledMetric.toScaled sc w = ScaledMetric.toScaled sc pt
        rw [hwpt]
      by_cases hw' : w'.orbit = R.point
      · have hw'pt : w' = pt := congrArg MapVertex.mk hw'
        have hx'pt : x' = ScaledMetric.toScaled sc pt := by
          rw [← ScaledMetric.toScaled_ofScaled sc x']
          change ScaledMetric.toScaled sc w' = ScaledMetric.toScaled sc pt
          rw [hw'pt]
        rw [hxpt, hx'pt]
        have hx0 : dist (ScaledMetric.toScaled sc pt) (ScaledMetric.toScaled sc pt) = 0 :=
          dist_self _
        have hd0 : dist (f (ScaledMetric.toScaled sc pt)) (f (ScaledMetric.toScaled sc pt)) = 0 :=
          dist_self _
        rw [hx0, hd0, sub_zero, abs_zero]
        linarith
      · obtain ⟨i', hi'n, hki', hvi'⟩ := hsurj w'.orbit hw'
        have hw'vert : w' = vert i' := congrArg MapVertex.mk hvi'.symm
        have hx' : x' = ScaledMetric.toScaled sc (vert i') := by
          rw [← ScaledMetric.toScaled_ofScaled sc x']
          change ScaledMetric.toScaled sc w' = ScaledMetric.toScaled sc (vert i')
          rw [hw'vert]
        have hXval : dist x x' = a * dist pt (vert i') := by
          simpa [hxpt, hx', ScaledMetric.ofScaled_toScaled] using hXdist x x' 
        have hfx : f x = π (unitPos n hn i0 (Nat.le_of_lt hi0n)) := by
          rw [hxpt]
          exact f_point
        have hfx' : f x' = π (unitPos n hn i' (Nat.le_of_lt hi'n)) := by
          rw [hx']
          exact hf_vert i' hi'n hki'
        have hYval : dist (f x) (f x') =
            c (unitPos n hn i0 (Nat.le_of_lt hi0n), unitPos n hn i' (Nat.le_of_lt hi'n)) := by
          rw [hfx, hfx', hYdist]
        have hD := hdist i0 hi0n i' hi'n (unitPos n hn i0 (Nat.le_of_lt hi0n))
          (unitPos n hn i' (Nat.le_of_lt hi'n)) rfl rfl
        have hD' : |a * dist (vert i0) (vert i') -
            c (unitPos n hn i0 (Nat.le_of_lt hi0n), unitPos n hn i' (Nat.le_of_lt hi'n))| ≤ δ := by
          simpa [hgraphDist] using hD
        have hptv0 : dist pt (vert i0) = 1 := by
          change ((mapSimpleGraph R.rotation).dist R.point (v i0) : ℝ) = 1
          rw [SimpleGraph.dist_comm]
          exact_mod_cast hi0dist
        have hgap : |dist pt (vert i') - dist (vert i0) (vert i')| ≤ 1 := by
          rw [abs_le]
          constructor
          · have htri := dist_triangle (vert i0) pt (vert i')
            rw [dist_comm (vert i0) pt, hptv0] at htri
            linarith
          · have htri := dist_triangle pt (vert i0) (vert i')
            rw [hptv0] at htri
            linarith
        have hscaledgap : |a * dist pt (vert i') - a * dist (vert i0) (vert i')| ≤ a := by
          rw [← mul_sub, abs_mul, abs_of_pos ha]
          calc
            a * |dist pt (vert i') - dist (vert i0) (vert i')| ≤ a * 1 :=
              mul_le_mul_of_nonneg_left hgap ha.le
            _ = a := mul_one a
        have hcombine : |a * dist pt (vert i') -
            c (unitPos n hn i0 (Nat.le_of_lt hi0n), unitPos n hn i' (Nat.le_of_lt hi'n))| ≤ a + δ := by
          calc
            |a * dist pt (vert i') -
                c (unitPos n hn i0 (Nat.le_of_lt hi0n), unitPos n hn i' (Nat.le_of_lt hi'n))|
                = |(a * dist pt (vert i') - a * dist (vert i0) (vert i')) +
                    (a * dist (vert i0) (vert i') -
                      c (unitPos n hn i0 (Nat.le_of_lt hi0n),
                        unitPos n hn i' (Nat.le_of_lt hi'n)))| := by ring_nf
            _ ≤ |a * dist pt (vert i') - a * dist (vert i0) (vert i')| +
                |a * dist (vert i0) (vert i') -
                  c (unitPos n hn i0 (Nat.le_of_lt hi0n),
                    unitPos n hn i' (Nat.le_of_lt hi'n))| := abs_add_le _ _
            _ ≤ a + δ := add_le_add hscaledgap hD'
        rw [hXval, hYval]
        linarith
    intro x x'
    let w : MapVertex R := ScaledMetric.ofScaled sc x
    let w' : MapVertex R := ScaledMetric.ofScaled sc x'
    by_cases hw : w.orbit = R.point
    · exact hcase_point x x' hw
    · by_cases hw' : w'.orbit = R.point
      · have h := hcase_point x' x hw'
        rwa [dist_comm x' x, dist_comm (f x') (f x)] at h
      · obtain ⟨i, hi, hki, hvi⟩ := hsurj w.orbit hw
        obtain ⟨i', hi', hki', hvi'⟩ := hsurj w'.orbit hw'
        have hwvert : w = vert i := congrArg MapVertex.mk hvi.symm
        have hw'vert : w' = vert i' := congrArg MapVertex.mk hvi'.symm
        have hxt : x = ScaledMetric.toScaled sc (vert i) := by
          rw [← ScaledMetric.toScaled_ofScaled sc x]
          change ScaledMetric.toScaled sc w = ScaledMetric.toScaled sc (vert i)
          rw [hwvert]
        have hx' : x' = ScaledMetric.toScaled sc (vert i') := by
          rw [← ScaledMetric.toScaled_ofScaled sc x']
          change ScaledMetric.toScaled sc w' = ScaledMetric.toScaled sc (vert i')
          rw [hw'vert]
        have hXval : dist x x' = a * dist (vert i) (vert i') := by
          simpa [hxt, hx', ScaledMetric.ofScaled_toScaled] using hXdist x x' 
        have hfx : f x = π (unitPos n hn i (Nat.le_of_lt hi)) := by
          rw [hxt]
          exact hf_vert i hi hki
        have hfx' : f x' = π (unitPos n hn i' (Nat.le_of_lt hi')) := by
          rw [hx']
          exact hf_vert i' hi' hki'
        have hYval : dist (f x) (f x') =
            c (unitPos n hn i (Nat.le_of_lt hi), unitPos n hn i' (Nat.le_of_lt hi')) := by
          rw [hfx, hfx', hYdist]
        have hD := hdist i hi i' hi' (unitPos n hn i (Nat.le_of_lt hi))
          (unitPos n hn i' (Nat.le_of_lt hi')) rfl rfl
        have hD' : |a * dist (vert i) (vert i') -
            c (unitPos n hn i (Nat.le_of_lt hi), unitPos n hn i' (Nat.le_of_lt hi'))| ≤ δ := by
          simpa [hgraphDist] using hD
        rw [hXval, hYval]
        linarith
  have hclose_bin : ∀ (q : Fin Z) (u : I), u ∈ bin Z hZ q →
      |(u : ℝ) - (unitPos n hn (nthZero k n q.1 q.2)
        (Nat.le_of_lt (nthZero_lt q.2)) : ℝ)| ≤ κ + 1 / n := by
    intro q u hu
    let i := nthZero k n q.1 q.2
    have hlt : i < n := nthZero_lt q.2
    have hkz : k i = 0 := nthZero_zero q.2
    have hzc : zeroCount k i = q.1 := zeroCount_nthZero q.2
    have h1 := hclock i (Nat.le_of_lt hlt)
    have h2 := hclock (i + 1) (Nat.succ_le_of_lt hlt)
    rw [hzc] at h1
    have hzc1 : zeroCount k (i + 1) = q.1 + 1 := by
      rw [zeroCount_succ_of_zero hkz, hzc]
    rw [hzc1] at h2
    have hlow : (q.1 : ℝ) / Z < (u : ℝ) := by
      have h := hu.1
      change (unitPos Z hZ q.1 (Nat.le_of_lt q.2) : I) < u at h
      have h' : (unitPos Z hZ q.1 (Nat.le_of_lt q.2) : ℝ) < (u : ℝ) := by exact_mod_cast h
      rwa [unitPos_coe_of_le hZ (Nat.le_of_lt q.2)] at h'
    have hhigh : (u : ℝ) ≤ ((q.1 + 1 : ℕ) : ℝ) / Z := by
      have h := hu.2
      change u ≤ (unitPos Z hZ (q.1 + 1) (Nat.succ_le_of_lt q.2) : I) at h
      have h' : (u : ℝ) ≤ (unitPos Z hZ (q.1 + 1) (Nat.succ_le_of_lt q.2) : ℝ) := by exact_mod_cast h
      rwa [unitPos_coe_of_le hZ (Nat.succ_le_of_lt q.2)] at h'
    rw [abs_le] at h1 h2
    have h2a : ((q.1 + 1 : ℕ) : ℝ) / Z - (((i + 1 : ℕ) : ℝ) / n) ≤ κ := h2.2
    have h1a : (q.1 : ℝ) / Z - (i : ℝ) / n ≤ κ := h1.2
    have hcasti : (((i + 1 : ℕ) : ℝ) / n) = (i : ℝ) / n + 1 / n := by
      rw [Nat.cast_add, Nat.cast_one, add_div]
    rw [hcasti] at h2a
    change |(u : ℝ) - (i : ℝ) / n| ≤ κ + 1 / n
    rw [abs_le]
    constructor
    · have h1n : (0 : ℝ) < 1 / n := by positivity
      linarith
    · linarith
  have hdense : ∀ y : Y, ∃ x : X, dist y (f x) ≤ δ := by
    intro y
    obtain ⟨s, rfl⟩ := CodedMetricMeasure.project_surjective d y
    by_cases hs0 : (s : ℝ) = 0
    · let i := nthZero k n 0 hZ
      have hi : i < n := nthZero_lt hZ
      have hki : k i = 0 := nthZero_zero hZ
      have hzc : zeroCount k i = 0 := zeroCount_nthZero hZ
      have hcl := hclock i (Nat.le_of_lt hi)
      rw [hzc] at hcl
      simp only [Nat.cast_zero, zero_div, zero_sub] at hcl
      have hin_le : (i : ℝ) / n ≤ κ := by
        rw [abs_le] at hcl
        linarith
      have hmod_cond : |(s : ℝ) - (unitPos n hn i (Nat.le_of_lt hi) : ℝ)| ≤ 2 * κ + 2 / n := by
        rw [unitPos_coe_of_le, hs0]
        have hnonneg : 0 ≤ (i : ℝ) / n := by positivity
        have h2n : (0 : ℝ) < 2 / n := by positivity
        rw [show (0 : ℝ) - (i : ℝ) / n = -((i : ℝ) / n) by ring, abs_neg, abs_of_nonneg hnonneg]
        linarith
      have hc_le : c (s, unitPos n hn i (Nat.le_of_lt hi)) ≤ δ :=
        hmod s (unitPos n hn i (Nat.le_of_lt hi)) hmod_cond
      refine ⟨ScaledMetric.toScaled sc (vert i), ?_⟩
      rw [hf_vert i hi hki, hYdist]
      exact hc_le
    · have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      let qNat : ℕ := ⌈(Z : ℝ) * (s : ℝ)⌉₊
      have hq1 : 1 ≤ qNat := Nat.one_le_ceil_iff.mpr (mul_pos (by exact_mod_cast hZ) hs_pos)
      have hqZ : qNat ≤ Z := by
        rw [Nat.ceil_le]
        simpa using mul_le_mul_of_nonneg_left s.2.2
          (show (0 : ℝ) ≤ Z by positivity)
      let q0 : Fin Z := ⟨qNat - 1, by omega⟩
      have hq0succ : q0.1 + 1 = qNat := by
        dsimp [q0]
        omega
      have hlow_s : ((qNat - 1 : ℕ) : ℝ) / Z < (s : ℝ) := by
        have hceil_lt : ((qNat - 1 : ℕ) : ℝ) < (Z : ℝ) * (s : ℝ) :=
          Nat.add_one_le_ceil_iff.mp (by omega)
        rw [div_lt_iff₀ (show (0 : ℝ) < Z by exact_mod_cast hZ)]
        calc
          ((qNat - 1 : ℕ) : ℝ) < (Z : ℝ) * (s : ℝ) := hceil_lt
          _ = (s : ℝ) * (Z : ℝ) := by ring
      have hhigh_s : (s : ℝ) ≤ (qNat : ℝ) / Z := by
        have hceil_le : (Z : ℝ) * (s : ℝ) ≤ (qNat : ℝ) := Nat.le_ceil _
        rw [le_div_iff₀ (show (0 : ℝ) < Z by exact_mod_cast hZ)]
        calc
          (s : ℝ) * (Z : ℝ) = (Z : ℝ) * (s : ℝ) := by ring
          _ ≤ (qNat : ℝ) := hceil_le
      have hsbin : s ∈ bin Z hZ q0 := by
        rw [bin]
        constructor
        · have hreal : ((q0.1 : ℕ) : ℝ) / Z < (s : ℝ) := by
            simpa [q0] using hlow_s
          have hI : (unitPos Z hZ q0.1 (Nat.le_of_lt q0.2) : I) < s := by
            have h' : (unitPos Z hZ q0.1 (Nat.le_of_lt q0.2) : ℝ) < (s : ℝ) := by
              rwa [unitPos_coe_of_le hZ (Nat.le_of_lt q0.2)]
            exact_mod_cast h'
          exact hI
        · have hreal : (s : ℝ) ≤ ((q0.1 + 1 : ℕ) : ℝ) / Z := by
            rw [hq0succ]
            exact hhigh_s
          have hI : s ≤ (unitPos Z hZ (q0.1 + 1) (Nat.succ_le_of_lt q0.2) : I) := by
            have h' : (s : ℝ) ≤ (unitPos Z hZ (q0.1 + 1) (Nat.succ_le_of_lt q0.2) : ℝ) := by
              rwa [unitPos_coe_of_le hZ (Nat.succ_le_of_lt q0.2)]
            exact_mod_cast h'
          exact hI
      let i := nthZero k n q0.1 q0.2
      have hi : i < n := nthZero_lt q0.2
      have hki : k i = 0 := nthZero_zero q0.2
      have hclose := hclose_bin q0 s hsbin
      have hmod_cond : |(s : ℝ) - (unitPos n hn i (Nat.le_of_lt hi) : ℝ)| ≤ 2 * κ + 2 / n := by
        change |(s : ℝ) - (unitPos n hn (nthZero k n q0.1 q0.2)
          (Nat.le_of_lt (nthZero_lt q0.2)) : ℝ)| ≤ 2 * κ + 2 / n
        have h2n : (1 : ℝ) / n ≤ 2 / n := by gcongr; norm_num
        linarith
      have hc_le : c (s, unitPos n hn i (Nat.le_of_lt hi)) ≤ δ :=
        hmod s (unitPos n hn i (Nat.le_of_lt hi)) hmod_cond
      refine ⟨ScaledMetric.toScaled sc (vert i), ?_⟩
      rw [hf_vert i hi hki, hYdist]
      exact hc_le
  let g : Fin Z → Y := fun q =>
    π (unitPos n hn (nthZero k n q.1 q.2) (Nat.le_of_lt (nthZero_lt q.2)))
  let hFinNonempty : Nonempty (Fin Z) := ⟨⟨0, hZ⟩⟩
  let hUnifFinProb : IsProbabilityMeasure
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin Z))) :=
    isProbabilityMeasure_uniformOfFinset_univ
  let μZ : Measure Y :=
    (Measure.uniformOfFinset (Finset.univ : Finset (Fin Z))).map g
  let hUnifVertexProb : IsProbabilityMeasure
      (Measure.uniformOfFinset (Finset.univ : Finset (MapVertex R))) :=
    isProbabilityMeasure_uniformOfFinset_univ
  have hg : Measurable g := measurable_of_finite g
  have hcardZ1 : Fintype.card (MapVertex R) = Z + 1 :=
    card_mapVertex_eq_zeroCount_succ R k v hpoint hinj hsurj
  have hμ_real : ∀ C : Set Y, MeasurableSet C →
      (μ.map f).real C =
        (((Finset.univ : Finset (MapVertex R)).filter
          (fun w => f (ScaledMetric.toScaled sc w) ∈ C)).card : ℝ) / (Z + 1) := by
    intro C hC
    have hto : Measurable (ScaledMetric.toScaled sc (X := MapVertex R)) :=
      ScaledMetric.measurable_toScaled sc
    have hcomp : Measurable (fun w : MapVertex R => f (ScaledMetric.toScaled sc w)) :=
      hf.comp hto
    have hmap : μ.map f =
        (Measure.uniformOfFinset (Finset.univ : Finset (MapVertex R))).map
          (fun w : MapVertex R => f (ScaledMetric.toScaled sc w)) := by
      dsimp [μ]
      exact Measure.map_map hf hto
    rw [hmap, MeasureTheory.map_measureReal_apply hcomp hC, uniformOfFinset_real_apply]
    have hc_univ : (Finset.univ : Finset (MapVertex R)).card = Z + 1 := by
      rw [Finset.card_univ, hcardZ1]
    rw [hc_univ]
    congr 1
    simp
  have hμZ_real : ∀ C : Set Y, MeasurableSet C →
      μZ.real C =
        (((Finset.univ : Finset (Fin Z)).filter (fun q => g q ∈ C)).card : ℝ) / Z := by
    intro C hC
    dsimp [μZ]
    rw [MeasureTheory.map_measureReal_apply hg hC, uniformOfFinset_real_apply]
    simp
  have hA : levyProkhorovDist (μ.map f) μZ ≤ 1 / (Z + 1) := by
    have hnonneg : (0 : ℝ) ≤ 1 / (Z + 1) := by positivity
    apply levyProkhorovDist_le_of_forall_le _ _ hnonneg
    intro ε B hε hB
    have hεpos : (0 : ℝ) < ε := lt_trans (by positivity) hε
    let S : Finset (MapVertex R) :=
      (Finset.univ : Finset (MapVertex R)).filter
        (fun w => f (ScaledMetric.toScaled sc w) ∈ B)
    let Q : Finset (Fin Z) :=
      (Finset.univ : Finset (Fin Z)).filter (fun q => g q ∈ B)
    let T : Finset (Fin Z) :=
      (Finset.univ : Finset (Fin Z)).filter (fun q => g q ∈ thickening ε B)
    have hSsub : S ⊆ insert pt (Q.image fun q => vert (nthZero k n q.1 q.2)) := by
      intro w hw
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      by_cases hwp : w.orbit = R.point
      · have hwpt : w = pt := congrArg MapVertex.mk hwp
        simp [hwpt]
      · obtain ⟨i, hi, hki, hvi⟩ := hsurj w.orbit hwp
        have hmem : i ∈ (Finset.range n).filter (fun i => k i = 0) := by
          simp [hi, hki]
        let q : Fin Z := zeroEquivFin ⟨i, hmem⟩
        have hnth : nthZero k n q.1 q.2 = i := by
          have hq1 : q.1 = zeroCount k i := rfl
          have hz : zeroCount k (nthZero k n q.1 q.2) = zeroCount k i := by
            rw [zeroCount_nthZero q.2, hq1]
          exact eq_of_isZero_zeroCount_eq (nthZero_zero q.2) hki hz
        have hw_eq : w = vert (nthZero k n q.1 q.2) := by
          rw [hnth]
          exact congrArg MapVertex.mk hvi.symm
        have hfz : f (ScaledMetric.toScaled sc w) =
            π (unitPos n hn i (Nat.le_of_lt hi)) :=
          f_eq_of_zero i hi hki w hvi
        have hgq : g q = π (unitPos n hn i (Nat.le_of_lt hi)) := by
          dsimp [g]
          congr 1
          exact Subtype.ext (by simp [unitPos, hnth])
        have hqB : q ∈ Q := by
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hgq, ← hfz]
          exact hw
        refine Finset.mem_insert_of_mem ?_
        exact Finset.mem_image.mpr ⟨q, hqB, hw_eq.symm⟩
    have hcardS : S.card ≤ 1 + Q.card := by
      have h1 := Finset.card_le_card hSsub
      have h2 : (insert pt (Q.image fun q => vert (nthZero k n q.1 q.2))).card ≤
          (Q.image (fun q => vert (nthZero k n q.1 q.2))).card + 1 := by
        exact Finset.card_insert_le _ _
      have h3 : (Q.image fun q => vert (nthZero k n q.1 q.2)).card ≤ Q.card :=
        Finset.card_image_le
      omega
    have hQT : Q.card ≤ T.card := by
      apply Finset.card_le_card
      intro q hq
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact self_subset_thickening hεpos B hq
    have hμreal := hμ_real B hB
    have hμZreal := hμZ_real (thickening ε B) isOpen_thickening.measurableSet
    have hreal_le : (μ.map f).real B ≤ μZ.real (thickening ε B) + ε := by
      rw [hμreal, hμZreal]
      have hcardR : (S.card : ℝ) ≤ 1 + (T.card : ℝ) := by
        exact_mod_cast (hcardS.trans (Nat.add_le_add_left hQT 1))
      have hZposR : (0 : ℝ) < Z := by exact_mod_cast hZ
      have hfrac1 : (S.card : ℝ) / (Z + 1) ≤ (1 + (T.card : ℝ)) / (Z + 1) :=
        div_le_div_of_nonneg_right hcardR (by positivity)
      have hfrac3 : (T.card : ℝ) / (Z + 1) ≤ (T.card : ℝ) / Z :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg T.card) hZposR (by linarith)
      calc
        (S.card : ℝ) / (Z + 1) ≤ (1 + (T.card : ℝ)) / (Z + 1) := hfrac1
        _ = 1 / (Z + 1) + (T.card : ℝ) / (Z + 1) := by rw [add_div]
        _ ≤ ε + (T.card : ℝ) / Z := add_le_add hε.le hfrac3
        _ = (T.card : ℝ) / Z + ε := by ring
    calc
      (μ.map f) B = ENNReal.ofReal ((μ.map f).real B) :=
        (MeasureTheory.ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal (μZ.real (thickening ε B) + ε) := ENNReal.ofReal_le_ofReal hreal_le
      _ = ENNReal.ofReal (μZ.real (thickening ε B)) + ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_add MeasureTheory.measureReal_nonneg hεpos.le]
      _ = μZ (thickening ε B) + ENNReal.ofReal ε := by rw [MeasureTheory.ofReal_measureReal]
  have hBdist : levyProkhorovDist μZ ν ≤ δ := by
    apply levyProkhorovDist_le_of_forall_le _ _ hδ
    intro ε B hδε hB
    let Q : Finset (Fin Z) :=
      (Finset.univ : Finset (Fin Z)).filter (fun q => g q ∈ B)
    have hUnionsub : (⋃ q ∈ Q, bin Z hZ q) ⊆ π ⁻¹' thickening ε B := by
      intro u hu
      simp only [Set.mem_iUnion] at hu
      obtain ⟨q, hqQ, huBin⟩ := hu
      have hqB : g q ∈ B := by
        simpa [Q] using hqQ
      have hclose := hclose_bin q u huBin
      let i := nthZero k n q.1 q.2
      have hi : i < n := nthZero_lt q.2
      have hmod_cond : |(u : ℝ) - (unitPos n hn i (Nat.le_of_lt hi) : ℝ)| ≤ 2 * κ + 2 / n := by
        change |(u : ℝ) - (unitPos n hn (nthZero k n q.1 q.2)
          (Nat.le_of_lt (nthZero_lt q.2)) : ℝ)| ≤ 2 * κ + 2 / n
        have h2n : (1 : ℝ) / n ≤ 2 / n := by gcongr; norm_num
        linarith
      have hc_le : c (u, unitPos n hn i (Nat.le_of_lt hi)) ≤ δ :=
        hmod u (unitPos n hn i (Nat.le_of_lt hi)) hmod_cond
      have hdist_le : dist (π u) (g q) ≤ δ := by
        have hgq : g q = π (unitPos n hn i (Nat.le_of_lt hi)) := rfl
        rw [hgq, hYdist]
        exact hc_le
      have hlt : dist (π u) (g q) < ε := lt_of_le_of_lt hdist_le hδε
      exact mem_thickening_iff.mpr ⟨g q, hqB, hlt⟩
    have hμZB := hμZ_real B hB
    have hvolunion : volume.real (⋃ q ∈ Q, bin Z hZ q) = (Q.card : ℝ) / Z := by
      rw [Measure.real, volume_biUnion_bins hZ Q, ENNReal.toReal_div]
      simp
    have hmono : volume.real (⋃ q ∈ Q, bin Z hZ q) ≤
        volume.real (π ⁻¹' thickening ε B) :=
      MeasureTheory.measureReal_mono hUnionsub
    have hνreal : volume.real (π ⁻¹' thickening ε B) =
        ν.real (thickening ε B) := by
      rw [hν_eq]
      exact (MeasureTheory.map_measureReal_apply hπ_meas isOpen_thickening.measurableSet).symm
    have hreal_le : μZ.real B ≤ ν.real (thickening ε B) := by
      calc
        μZ.real B = volume.real (⋃ q ∈ Q, bin Z hZ q) := by rw [hμZB, hvolunion]
        _ ≤ volume.real (π ⁻¹' thickening ε B) := hmono
        _ = ν.real (thickening ε B) := hνreal
    calc
      μZ B = ENNReal.ofReal (μZ.real B) := (MeasureTheory.ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal (ν.real (thickening ε B)) := ENNReal.ofReal_le_ofReal hreal_le
      _ = ν (thickening ε B) := MeasureTheory.ofReal_measureReal
      _ ≤ ν (thickening ε B) + ENNReal.ofReal ε := le_add_right le_rfl
  have hprob : levyProkhorovDist (μ.map f) ν ≤ δ + 1 / Z := by
    have htri := levyProkhorovDist_triangle (μ.map f) μZ ν
    have hfrac : (1 : ℝ) / (Z + 1) ≤ 1 / Z := by
      have hZposR : (0 : ℝ) < Z := by exact_mod_cast hZ
      exact div_le_div_of_nonneg_left zero_le_one hZposR (by linarith)
    calc
      levyProkhorovDist (μ.map f) ν ≤
          levyProkhorovDist (μ.map f) μZ + levyProkhorovDist μZ ν := htri
      _ ≤ 1 / (Z + 1) + δ := add_le_add hA hBdist
      _ ≤ δ + 1 / Z := by linarith
  have hYNonempty : Nonempty Y := ⟨π 0⟩
  have hδa : 0 < δ + a := by linarith
  have hghp : ghpDistance μ ν ≤ 10 * (δ + a + 1 / Z) := by
    have h := BGW.MetricMeasure.ghpDistance_le_of_approx μ ν f hf hδa hdist hdense hprob
    have hz : (0 : ℝ) < 1 / Z := by positivity
    linarith
  rw [MeasuredGHSpace.scale_toMeasuredGHSpace, codeSpace, dite_eq_left hc,
    MeasuredGHSpace.dist_toMeasuredGHSpace]
  dsimp only [CompactMeasuredSpace.distance, quotientSpace, CompactMeasuredSpace.scale,
    rawMapSpace, CompactMeasuredSpace.of, CodedMetricMeasure.volumeMeasure,
    CodedMetricMeasure.codingMeasure, ProbabilityMeasure.toMeasure, d]
  change ghpDistance μ ν ≤ 10 * (δ + a + 1 / Z)
  exact hghp

end LevyMaps
