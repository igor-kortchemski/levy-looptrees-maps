module

public import LevyMaps.Proofs.Labels.SpineEvent
public import LevyMaps.Proofs.Labels.SpineVariance

/-!
# Gaussian labels along a spine with loops

Lemma 4.11 of the paper is applied to labels given by their variances.
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory Filter Topology

namespace SpineLoops

variable {ι : Type*} (S : SpineLoops ι)

private lemma valid_zero {H : ℝ} (hH : 0 < H) : S.Valid H (Sum.inl 0) :=
  ⟨le_rfl, hH.le⟩

private lemma integral_increment_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ} (hH : 0 < H)
    {Z : ℝ ⊕ ι × ℝ → Ω → ℝ} (hZ : IsGaussianProcess Z P)
    (hZvar : ∀ p q, S.Valid H p → S.Valid H q →
      ∫ ω, (Z p ω - Z q ω) ^ 2 ∂P = S.labelVar p q)
    {p q : ℝ ⊕ ι × ℝ} (hp : S.Valid H p) (hq : S.Valid H q) :
    ∫ ω, (Z p ω - Z (Sum.inl 0) ω) * (Z q ω - Z (Sum.inl 0) ω) ∂P =
      (S.labelVar p (Sum.inl 0) + S.labelVar q (Sum.inl 0) - S.labelVar p q) / 2 := by
  have hp0 : S.Valid H (Sum.inl 0) := ⟨le_rfl, hH.le⟩
  have hf : Integrable (fun ω => (Z p ω - Z (Sum.inl 0) ω) ^ 2) P :=
    (hZ.hasGaussianLaw_fun_sub (s := p) (t := Sum.inl 0)).memLp_two.integrable_sq
  have hg : Integrable (fun ω => (Z q ω - Z (Sum.inl 0) ω) ^ 2) P :=
    (hZ.hasGaussianLaw_fun_sub (s := q) (t := Sum.inl 0)).memLp_two.integrable_sq
  have hd : Integrable (fun ω => (Z p ω - Z q ω) ^ 2) P :=
    (hZ.hasGaussianLaw_fun_sub (s := p) (t := q)).memLp_two.integrable_sq
  have hfun : (fun ω => (Z p ω - Z (Sum.inl 0) ω) * (Z q ω - Z (Sum.inl 0) ω)) =
      fun ω => ((Z p ω - Z (Sum.inl 0) ω) ^ 2 + (Z q ω - Z (Sum.inl 0) ω) ^ 2 -
        (Z p ω - Z q ω) ^ 2) / 2 := by
    funext ω
    ring
  have hfg : Integrable (fun ω => (Z p ω - Z (Sum.inl 0) ω) ^ 2 +
      (Z q ω - Z (Sum.inl 0) ω) ^ 2) P := hf.add hg
  rw [hfun, integral_div, integral_sub hfg hd, integral_add hf hg]
  rw [hZvar p (Sum.inl 0) hp hp0, hZvar q (Sum.inl 0) hq hp0, hZvar p q hp hq]

private lemma isGaussianProcess_increment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ ⊕ ι × ℝ → Ω → ℝ} (hZ : IsGaussianProcess Z P)
    {J : Set (ℝ ⊕ ι × ℝ)} :
    IsGaussianProcess (fun (p : J) (ω : Ω) => Z p.1 ω - Z (Sum.inl 0) ω) P := by
  classical
  refine hZ.of_isGaussianProcess ?_
  intro p
  let I : Finset (ℝ ⊕ ι × ℝ) := {p.1, Sum.inl 0}
  let L : (I → ℝ) →L[ℝ] ℝ :=
    { toFun := fun x => x ⟨p.1, by simp [I]⟩ - x ⟨Sum.inl 0, by simp [I]⟩
      map_add' := by intro x y; simp; ring
      map_smul' := by intro c x; simp; ring }
  refine ⟨I, L, fun ω => ?_⟩
  simp [L, Finset.restrict_def]

private lemma integral_clm_restrict_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Set (ℝ ⊕ ι × ℝ)} {Z : J → Ω → ℝ}
    (hZ : IsGaussianProcess Z P) (hZmean : ∀ p : J, ∫ ω, Z p ω ∂P = 0)
    (I : Finset J) (L : StrongDual ℝ (I → ℝ)) :
    ∫ ω, L (I.restrict (fun p : J => Z p ω)) ∂P = 0 := by
  classical
  have hfun : (fun ω => L (I.restrict (fun p : J => Z p ω))) =
      fun ω => ∑ p : I, L (Pi.single p (1 : ℝ)) * Z (p : J) ω := by
    funext ω
    rw [clm_pi_apply_eq_sum]
    simp
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_eq_zero fun p _ => ?_
    rw [integral_const_mul, hZmean (p : J), mul_zero]
  · intro p _
    exact (hZ.hasGaussianLaw_eval (p : J)).integrable.const_mul _

private lemma variance_clm_restrict_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Set (ℝ ⊕ ι × ℝ)} [DecidableEq J] {Z : J → Ω → ℝ}
    (hZ : IsGaussianProcess Z P) (hZmean : ∀ p : J, ∫ ω, Z p ω ∂P = 0)
    (I : Finset J) (L : StrongDual ℝ (I → ℝ)) :
    Var[fun ω => L (I.restrict (fun p : J => Z p ω)); P] =
      ∑ p : I, ∑ q : I, L (Pi.single p (1 : ℝ)) * L (Pi.single q (1 : ℝ)) *
        ∫ ω, Z (p : J) ω * Z (q : J) ω ∂P := by
  classical
  let a : I → ℝ := fun p => L (Pi.single p (1 : ℝ))
  have hfun : (fun ω => L (I.restrict (fun p : J => Z p ω))) =
      fun ω => ∑ p : I, a p * Z (p : J) ω := by
    funext ω
    rw [clm_pi_apply_eq_sum]
    simp [a]
  rw [hfun]
  rw [variance_fun_sum (μ := P) (X := fun (p : I) (ω : Ω) => a p * Z (p : J) ω)
    (hX := fun p => (hZ.hasGaussianLaw_eval (p : J)).memLp_two.const_mul (a p))]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]
  have hcov : cov[fun ω => Z (p : J) ω, fun ω => Z (q : J) ω; P] =
      ∫ ω, Z (p : J) ω * Z (q : J) ω ∂P := by
    rw [covariance_eq_sub (hZ.hasGaussianLaw_eval (p : J)).memLp_two
      (hZ.hasGaussianLaw_eval (q : J)).memLp_two]
    simp [hZmean (p : J), hZmean (q : J)]
  rw [hcov]
  ring

private lemma map_restrict_law_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Set (ℝ ⊕ ι × ℝ)} {X' : J → Ω → ℝ}
    {Y' : J → ModelSpace ι → ℝ}
    (hX' : IsGaussianProcess X' P) (hY' : IsGaussianProcess Y' (modelP ι))
    (hXmean : ∀ p : J, ∫ ω, X' p ω ∂P = 0)
    (hYmean : ∀ p : J, ∫ ω, Y' p ω ∂(modelP ι) = 0)
    (hcov : ∀ p q : J, ∫ ω, X' p ω * X' q ω ∂P =
      ∫ ω, Y' p ω * Y' q ω ∂(modelP ι))
    (I : Finset J) :
    P.map (fun ω => I.restrict (fun p : J => X' p ω)) =
      (modelP ι).map (fun ω => I.restrict (fun p : J => Y' p ω)) := by
  classical
  have : IsProbabilityMeasure (modelP ι) := hY'.isProbabilityMeasure
  have hFX : HasGaussianLaw (fun ω => I.restrict (fun p : J => X' p ω)) P :=
    hX'.hasGaussianLaw I
  have hFY : HasGaussianLaw (fun ω => I.restrict (fun p : J => Y' p ω)) (modelP ι) :=
    hY'.hasGaussianLaw I
  refine Measure.ext_of_charFunDual ?_
  funext L
  rw [hFX.charFunDual_map_eq_fun L, hFY.charFunDual_map_eq_fun L]
  have hmeanX := integral_clm_restrict_eq_zero hX' hXmean I L
  have hmeanY := integral_clm_restrict_eq_zero hY' hYmean I L
  have hvarX := variance_clm_restrict_eq hX' hXmean I L
  have hvarY := variance_clm_restrict_eq hY' hYmean I L
  have hvarEq : Var[fun ω => L (I.restrict (fun p : J => X' p ω)); P] =
      Var[fun ω => L (I.restrict (fun p : J => Y' p ω)); (modelP ι)] := by
    rw [hvarX, hvarY]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hcov p q]
  rw [hmeanX, hmeanY, hvarEq]

private lemma process_law_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Set (ℝ ⊕ ι × ℝ)} [Countable J]
    {X' : J → Ω → ℝ} {Y' : J → ModelSpace ι → ℝ}
    (hX' : IsGaussianProcess X' P) (hY' : IsGaussianProcess Y' (modelP ι))
    (hXmean : ∀ p : J, ∫ ω, X' p ω ∂P = 0)
    (hYmean : ∀ p : J, ∫ ω, Y' p ω ∂(modelP ι) = 0)
    (hcov : ∀ p q : J, ∫ ω, X' p ω * X' q ω ∂P =
      ∫ ω, Y' p ω * Y' q ω ∂(modelP ι)) :
    P.map (fun ω => (X' · ω)) = (modelP ι).map (fun ω => (Y' · ω)) := by
  classical
  have hXaemeas : AEMeasurable (fun ω => (X' · ω)) P :=
    AEMeasurable.of_eval fun p => hX'.aemeasurable p
  have hYaemeas : AEMeasurable (fun ω => (Y' · ω)) (modelP ι) :=
    AEMeasurable.of_eval fun p => hY'.aemeasurable p
  let Q : ∀ I : Finset J, Measure (I → ℝ) :=
    fun I => P.map (fun ω => I.restrict (fun p : J => X' p ω))
  have hlimX : IsProjectiveLimit (P.map (fun ω => (X' · ω))) Q := by
    intro I
    rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable hXaemeas]
    rfl
  have hlimY : IsProjectiveLimit ((modelP ι).map (fun ω => (Y' · ω))) Q := by
    intro I
    rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable hYaemeas]
    exact (map_restrict_law_eq hX' hY' hXmean hYmean hcov I).symm
  exact hlimX.unique hlimY

private def SmallLabelsJ {ι : Type*} (S : SpineLoops ι) {J : Set (ℝ ⊕ ι × ℝ)}
    (ε r : ℝ) (f : J → ℝ) : Prop :=
  (∃ h, ∃ (hmem : Sum.inl h ∈ J), h ∉ S.gaps ∧
      S.labelVar (.inl 0) (.inl h) ≤ r ^ (2 * (1 - ε)) ∧
      f ⟨Sum.inl h, hmem⟩ ≤ -r) ∨
    ∃ i, ∃ y ∈ Icc 0 (S.z i), ∃ y' ∈ Icc 0 (S.w i),
      ∃ (hmem1 : Sum.inr (i, y) ∈ J) (hmem2 : Sum.inl (S.c i + y') ∈ J),
      S.labelVar (.inl 0) (.inl (S.c i)) ≤ r ^ (2 * (1 - ε)) ∧
        y ≤ r ^ (2 * (1 - ε)) ∧ y' ≤ r ^ (2 * (1 - ε)) ∧
        f ⟨Sum.inr (i, y), hmem1⟩ ≤ -r ∧ f ⟨Sum.inl (S.c i + y'), hmem2⟩ ≤ -r

private lemma smallLabels_iff {J : Set (ℝ ⊕ ι × ℝ)} (Y : ℝ ⊕ ι × ℝ → ℝ) (ε r : ℝ) :
    S.SmallLabels J ε r Y ↔
      SmallLabelsJ S (J := J) ε r (fun p : J => Y p.1 - Y (Sum.inl 0)) := by
  constructor
  · rintro (⟨h, hmem, hg, hlab, hle⟩ |
      ⟨i, y, hy, y', hy', hm1, hm2, hlab, hyb, hy'b, hle1, hle2⟩)
    · left
      refine ⟨h, hmem, hg, hlab, ?_⟩
      dsimp
      linarith
    · right
      refine ⟨i, y, hy, y', hy', hm1, hm2, hlab, hyb, hy'b, ?_, ?_⟩
      · dsimp
        linarith
      · dsimp
        linarith
  · rintro (⟨h, hmem, hg, hlab, hle⟩ |
      ⟨i, y, hy, y', hy', hm1, hm2, hlab, hyb, hy'b, hle1, hle2⟩)
    · left
      refine ⟨h, hmem, hg, hlab, ?_⟩
      dsimp at hle
      linarith
    · right
      refine ⟨i, y, hy, y', hy', hm1, hm2, hlab, hyb, hy'b, ?_, ?_⟩
      · dsimp at hle1
        linarith
      · dsimp at hle2
        linarith

private def outsideCond {ι : Type*} (S : SpineLoops ι) {J : Set (ℝ ⊕ ι × ℝ)}
    (ε r : ℝ) (p : J) : Prop :=
  ∃ h, p.1 = Sum.inl h ∧ h ∉ S.gaps ∧
    S.labelVar (.inl 0) (.inl h) ≤ r ^ (2 * (1 - ε))

private def insideCond {ι : Type*} (S : SpineLoops ι) {J : Set (ℝ ⊕ ι × ℝ)}
    (ε r : ℝ) (p q : J) : Prop :=
  ∃ i, ∃ y ∈ Icc 0 (S.z i), ∃ y' ∈ Icc 0 (S.w i),
    p.1 = Sum.inr (i, y) ∧ q.1 = Sum.inl (S.c i + y') ∧
      S.labelVar (.inl 0) (.inl (S.c i)) ≤ r ^ (2 * (1 - ε)) ∧
        y ≤ r ^ (2 * (1 - ε)) ∧ y' ≤ r ^ (2 * (1 - ε))

open scoped Classical in
private noncomputable def smallLabelsSet {ι : Type*} (S : SpineLoops ι) {J : Set (ℝ ⊕ ι × ℝ)}
    (ε r : ℝ) : Set (J → ℝ) :=
  (⋃ p : J, if outsideCond S ε r p then {f : J → ℝ | f p ≤ -r} else ∅) ∪
    (⋃ pq : J × J, if insideCond S ε r pq.1 pq.2 then
      {f : J → ℝ | f pq.1 ≤ -r ∧ f pq.2 ≤ -r} else ∅)

private lemma mem_smallLabelsSet_iff {J : Set (ℝ ⊕ ι × ℝ)} (ε r : ℝ) (f : J → ℝ) :
    f ∈ smallLabelsSet S (J := J) ε r ↔ SmallLabelsJ S (J := J) ε r f := by
  classical
  constructor
  · intro hf
    rcases hf with hp | hpq
    · rcases mem_iUnion.mp hp with ⟨p, hp⟩
      by_cases hcond : outsideCond S ε r p
      · rw [ite_eq_left hcond] at hp
        simp only [Set.mem_ofPred_eq] at hp
        rcases hcond with ⟨h, hp1, hg, hlab⟩
        refine Or.inl ⟨h, ?_, hg, hlab, ?_⟩
        · rw [← hp1]
          exact p.2
        · have hpeq : p = (⟨Sum.inl h, by rw [← hp1]; exact p.2⟩ : J) := Subtype.ext hp1
          simpa [hpeq] using hp
      · rw [ite_eq_right hcond] at hp
        simp at hp
    · rcases mem_iUnion.mp hpq with ⟨pq, hpq⟩
      by_cases hcond : insideCond S ε r pq.1 pq.2
      · rw [ite_eq_left hcond] at hpq
        simp only [Set.mem_ofPred_eq] at hpq
        rcases hcond with ⟨i, y, hy, y', hy', hp1, hq1, hlab, hyb, hy'b⟩
        refine Or.inr ⟨i, y, hy, y', hy', ?_, ?_, hlab, hyb, hy'b, ?_, ?_⟩
        · rw [← hp1]
          exact pq.1.2
        · rw [← hq1]
          exact pq.2.2
        · have hpeq : pq.1 = (⟨Sum.inr (i, y), by rw [← hp1]; exact pq.1.2⟩ : J) := Subtype.ext hp1
          simpa [hpeq] using hpq.1
        · have hqeq : pq.2 = (⟨Sum.inl (S.c i + y'), by rw [← hq1]; exact pq.2.2⟩ : J) := Subtype.ext hq1
          simpa [hqeq] using hpq.2
      · rw [ite_eq_right hcond] at hpq
        simp at hpq
  · intro hf
    unfold smallLabelsSet
    rcases hf with ⟨h, hmem, hg, hlab, hle⟩ |
      ⟨i, y, hy, y', hy', hm1, hm2, hlab, hyb, hy'b, hle1, hle2⟩
    · apply mem_union_left
      apply mem_iUnion.mpr
      refine ⟨(⟨Sum.inl h, hmem⟩ : J), ?_⟩
      have hcond : outsideCond S ε r (⟨Sum.inl h, hmem⟩ : J) := ⟨h, rfl, hg, hlab⟩
      rw [ite_eq_left hcond]
      exact hle
    · apply mem_union_right
      apply mem_iUnion.mpr
      refine ⟨((⟨Sum.inr (i, y), hm1⟩ : J), (⟨Sum.inl (S.c i + y'), hm2⟩ : J)), ?_⟩
      have hcond : insideCond S ε r (⟨Sum.inr (i, y), hm1⟩ : J)
          (⟨Sum.inl (S.c i + y'), hm2⟩ : J) :=
        ⟨i, y, hy, y', hy', rfl, rfl, hlab, hyb, hy'b⟩
      rw [ite_eq_left hcond]
      exact ⟨hle1, hle2⟩

private lemma measurableSet_smallLabelsSet {J : Set (ℝ ⊕ ι × ℝ)} [Countable J] (ε r : ℝ) :
    MeasurableSet (smallLabelsSet S (J := J) ε r) := by
  classical
  unfold smallLabelsSet
  refine MeasurableSet.union ?_ ?_
  · exact MeasurableSet.iUnion fun p => by
      by_cases hc : outsideCond S ε r p
      · rw [ite_eq_left hc]
        exact measurableSet_le (measurable_pi_apply p) measurable_const
      · rw [ite_eq_right hc]
        exact MeasurableSet.empty
  · exact MeasurableSet.iUnion fun pq => by
      by_cases hc : insideCond S ε r pq.1 pq.2
      · rw [ite_eq_left hc]
        exact (measurableSet_le (measurable_pi_apply pq.1) measurable_const).inter
          (measurableSet_le (measurable_pi_apply pq.2) measurable_const)
      · rw [ite_eq_right hc]
        exact MeasurableSet.empty

private lemma measurableSet_smallLabelsJ {J : Set (ℝ ⊕ ι × ℝ)} [Countable J] (ε r : ℝ) :
    MeasurableSet {f : J → ℝ | SmallLabelsJ S (J := J) ε r f} := by
  have h : {f : J → ℝ | SmallLabelsJ S (J := J) ε r f} =
      smallLabelsSet S (J := J) ε r := by
    ext f
    exact (mem_smallLabelsSet_iff (S := S) ε r f).symm
  rw [h]
  exact measurableSet_smallLabelsSet S ε r

private lemma eventually_two_mul_rpow_le {A B : ℝ} (hBA : B < A) :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), (2 * r) ^ A ≤ r ^ B := by
  have hAB : 0 < A - B := sub_pos.mpr hBA
  let r₀ : ℝ := 2 ^ (-A / (A - B))
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (by norm_num) _
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hrpos : 0 < r := hr.1
  have hle_r₀ : r ≤ r₀ := hr.2.le
  have hpow : r ^ (A - B) ≤ 2 ^ (-A) := by
    calc
      r ^ (A - B) ≤ r₀ ^ (A - B) := Real.rpow_le_rpow hrpos.le hle_r₀ hAB.le
      _ = 2 ^ ((-A / (A - B)) * (A - B)) := by
        dsimp only [r₀]
        exact (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ = 2 ^ (-A) := by
        rw [show (-A / (A - B)) * (A - B) = -A by field_simp [ne_of_gt hAB]]
  calc
    (2 * r) ^ A = 2 ^ A * r ^ A := Real.mul_rpow (by norm_num) hrpos.le
    _ = 2 ^ A * (r ^ (A - B) * r ^ B) := by
      rw [← Real.rpow_add hrpos, sub_add_cancel]
    _ = (2 ^ A * r ^ (A - B)) * r ^ B := by ring
    _ ≤ 1 * r ^ B := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hrpos.le B)
      calc
        2 ^ A * r ^ (A - B) ≤ 2 ^ A * 2 ^ (-A) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num) A)
        _ = 2 ^ (A + -A) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = 1 := by norm_num
    _ = r ^ B := one_mul _

private lemma eventually_of_dyadic {J : Set (ℝ ⊕ ι × ℝ)} {H : ℝ}
    (hvalid : ∀ p ∈ J, S.Valid H p) {x : ℝ ⊕ ι × ℝ → ℝ}
    (hdyad : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      SmallLabelsJ S (J := J) (1 / (k + 1 : ℝ)) ((1 / 2 : ℝ) ^ n)
        (fun p : J => x p.1 - x (Sum.inl 0))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∃ h, 0 ≤ h ∧ h ≤ H ∧ h ∉ S.gaps ∧
          S.labelVar (.inl 0) (.inl h) ≤ r ^ (2 * (1 - ε)) ∧
          x (.inl h) ≤ x (.inl 0) - r) ∨
        ∃ i, ∃ y ∈ Icc 0 (S.z i), ∃ y' ∈ Icc 0 (S.w i),
          S.labelVar (.inl 0) (.inl (S.c i)) ≤ r ^ (2 * (1 - ε)) ∧
            y ≤ r ^ (2 * (1 - ε)) ∧ y' ≤ r ^ (2 * (1 - ε)) ∧
            x (.inr (i, y)) ≤ x (.inl 0) - r ∧ x (.inl (S.c i + y')) ≤ x (.inl 0) - r := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hε zero_lt_one)
  set ε' : ℝ := 1 / (k + 1 : ℝ) with hε'def
  have hε'lt : ε' < ε := lt_of_lt_of_le hk (min_le_left _ _)
  have hε'lt1 : ε' < 1 := lt_of_lt_of_le hk (min_le_right _ _)
  have hApos : 0 ≤ 2 * (1 - ε') := by linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdyad k)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 1) by positivity),
    eventually_two_mul_rpow_le (A := 2 * (1 - ε')) (B := 2 * (1 - ε)) (by linarith)]
    with r hr hpow
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hr.1
    (le_trans hr.2.le (pow_le_one₀ (by norm_num) (by norm_num)))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hnN : N ≤ n := by
    by_contra hnot
    have hlt : n < N := lt_of_not_ge hnot
    have hle : n + 1 ≤ N := Nat.succ_le_of_lt hlt
    have hpowle : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
    have hlt2 : (1 / 2 : ℝ) ^ (N + 1) < (1 / 2 : ℝ) ^ N := by
      rw [pow_succ]
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ N := by positivity
      nlinarith
    have hr_le : r ≤ (1 / 2 : ℝ) ^ (N + 1) := hr.2.le
    linarith
  have hρ_nonneg : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  have hρ2r : (1 / 2 : ℝ) ^ n < 2 * r := by
    have h := hn1
    rw [pow_succ] at h
    linarith
  have hρ_le : ((1 / 2 : ℝ) ^ n) ^ (2 * (1 - ε')) ≤ r ^ (2 * (1 - ε)) :=
    le_trans (Real.rpow_le_rpow hρ_nonneg hρ2r.le hApos) hpow
  rcases hN n hnN with ⟨h, hmem, hg, hlab, hle⟩ |
    ⟨i, y, hy, y', hy', hm1, hm2, hlab, hyb, hy'b, hle1, hle2⟩
  · left
    dsimp at hle
    rcases hvalid (Sum.inl h) hmem with ⟨hh0, hhH⟩
    exact ⟨h, hh0, hhH, hg, le_trans hlab hρ_le, by linarith⟩
  · right
    dsimp at hle1 hle2
    exact ⟨i, y, hy, y', hy', le_trans hlab hρ_le, le_trans hyb hρ_le,
      le_trans hy'b hρ_le, by linarith, by linarith⟩

/-- Gaussian labels on a spine: almost surely, for every small `r`, there is either a point outside the loops, or
a pair of points on the two sides of one loop, close to the top of the spine, with labels at most `-r` relatively
to the top. -/
theorem ae_eventually_exists_le [Countable ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ} (hH : 0 < H) (hS : ∀ i, S.c i + S.w i ≤ H)
    {X : ℝ ⊕ ι × ℝ → Ω → ℝ} (hX : IsGaussianProcess X P) (hmean : ∀ p, ∫ ω, X p ω ∂P = 0)
    (hvar : ∀ p q, S.Valid H p → S.Valid H q → ∫ ω, (X p ω - X q ω) ^ 2 ∂P = S.labelVar p q) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      (∃ h, 0 ≤ h ∧ h ≤ H ∧ h ∉ S.gaps ∧ S.labelVar (.inl 0) (.inl h) ≤ r ^ (2 * (1 - ε)) ∧
        X (.inl h) ω ≤ X (.inl 0) ω - r) ∨
      ∃ i, ∃ y ∈ Icc 0 (S.z i), ∃ y' ∈ Icc 0 (S.w i),
        S.labelVar (.inl 0) (.inl (S.c i)) ≤ r ^ (2 * (1 - ε)) ∧ y ≤ r ^ (2 * (1 - ε)) ∧
          y' ≤ r ^ (2 * (1 - ε)) ∧ X (.inr (i, y)) ω ≤ X (.inl 0) ω - r ∧
            X (.inl (S.c i + y')) ω ≤ X (.inl 0) ω - r := by
  obtain ⟨J, hJcount, h0mem, hvalid, hmodel⟩ :=
    exists_countable_ae_smallLabels_modelY (S := S) hH hS
  have : IsProbabilityMeasure (modelP ι) := modelP_isProbability ι
  have : Countable J := hJcount.to_subtype
  let Y : ℝ ⊕ ι × ℝ → ModelSpace ι → ℝ :=
    fun p ω => modelY S H (fun k t ω => modelB ω k t) p ω
  let X' : J → Ω → ℝ := fun p ω => X p.1 ω - X (Sum.inl 0) ω
  let Y' : J → ModelSpace ι → ℝ := fun p ω => Y p.1 ω - Y (Sum.inl 0) ω
  have hYproc : IsGaussianProcess Y (modelP ι) :=
    modelY_isGaussianProcess S (H := H)
  have hX' : IsGaussianProcess X' P := isGaussianProcess_increment hX
  have hY' : IsGaussianProcess Y' (modelP ι) := isGaussianProcess_increment hYproc
  have hXmean : ∀ p : J, ∫ ω, X' p ω ∂P = 0 := by
    intro p
    have hp : Integrable (fun ω => X p.1 ω) P := (hX.hasGaussianLaw_eval p.1).integrable
    have h0 : Integrable (fun ω => X (Sum.inl 0) ω) P :=
      (hX.hasGaussianLaw_eval (Sum.inl 0)).integrable
    change ∫ ω, (X p.1 ω - X (Sum.inl 0) ω) ∂P = 0
    rw [integral_sub hp h0, hmean p.1, hmean (Sum.inl 0), sub_zero]
  have hYmean : ∀ p : J, ∫ ω, Y' p ω ∂(modelP ι) = 0 := by
    intro p
    have hp : Integrable (fun ω => Y p.1 ω) (modelP ι) :=
      (hYproc.hasGaussianLaw_eval p.1).integrable
    have h0 : Integrable (fun ω => Y (Sum.inl 0) ω) (modelP ι) :=
      (hYproc.hasGaussianLaw_eval (Sum.inl 0)).integrable
    change ∫ ω, (Y p.1 ω - Y (Sum.inl 0) ω) ∂(modelP ι) = 0
    dsimp only [Y] at hp h0 ⊢
    rw [integral_sub hp h0, modelY_integral_zero S p.1,
      modelY_integral_zero S (Sum.inl 0), sub_zero]
  have hcov : ∀ p q : J, ∫ ω, X' p ω * X' q ω ∂P =
      ∫ ω, Y' p ω * Y' q ω ∂(modelP ι) := by
    intro p q
    have hvX := integral_increment_mul_eq (S := S) hH hX hvar
      (hvalid p.1 p.2) (hvalid q.1 q.2)
    have hvY := integral_increment_mul_eq (S := S) hH hYproc
      (fun a b ha hb => integral_modelY_sub_sq (S := S) hH hS ha hb)
      (hvalid p.1 p.2) (hvalid q.1 q.2)
    change ∫ ω, (X p.1 ω - X (Sum.inl 0) ω) * (X q.1 ω - X (Sum.inl 0) ω) ∂P =
      ∫ ω, (Y p.1 ω - Y (Sum.inl 0) ω) * (Y q.1 ω - Y (Sum.inl 0) ω) ∂(modelP ι)
    exact hvX.trans hvY.symm
  have hlaw : P.map (fun ω => (X' · ω)) = (modelP ι).map (fun ω => (Y' · ω)) :=
    process_law_eq hX' hY' hXmean hYmean hcov
  let fX : Ω → (J → ℝ) := fun ω => (X' · ω)
  let fY : ModelSpace ι → (J → ℝ) := fun ω => (Y' · ω)
  let B : Set (J → ℝ) :=
    {f | ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      SmallLabelsJ S (J := J) (1 / (k + 1 : ℝ)) ((1 / 2 : ℝ) ^ n) f}
  have hBmeas : MeasurableSet B := by
    have hBeq : B = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {f : J → ℝ | SmallLabelsJ S (J := J) (1 / (k + 1 : ℝ)) ((1 / 2 : ℝ) ^ n) f} := by
      ext f
      simp [B, Filter.eventually_atTop]
    rw [hBeq]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        measurableSet_smallLabelsJ S (J := J) _ _
  have hX'aemeas : AEMeasurable fX P :=
    AEMeasurable.of_eval fun p => hX'.aemeasurable p
  have hY'aemeas : AEMeasurable fY (modelP ι) :=
    AEMeasurable.of_eval fun p => hY'.aemeasurable p
  have hBmodel : modelP ι (fY ⁻¹' B) = 1 := by
    have hmem : ∀ᵐ ω ∂modelP ι, fY ω ∈ B := by
      filter_upwards [hmodel] with ω hω
      intro k
      filter_upwards [hω (1 / (k + 1 : ℝ)) (by positivity)] with n hn
      exact (smallLabels_iff (S := S) (J := J)
        (Y := fun p => modelY S H (fun k t ω => modelB ω k t) p ω)
        (1 / (k + 1 : ℝ)) ((1 / 2 : ℝ) ^ n)).mp hn
    exact (mem_ae_iff_prob_eq_one₀
      (hY'aemeas.nullMeasurableSet_preimage hBmeas)).mp hmem
  have hB_P : P.map fX B = 1 := by
    rw [hlaw, Measure.map_apply_of_aemeasurable hY'aemeas hBmeas]
    exact hBmodel
  have hpre : P (fX ⁻¹' B) = 1 := by
    rwa [Measure.map_apply_of_aemeasurable hX'aemeas hBmeas] at hB_P
  have hXae : ∀ᵐ ω ∂P, fX ω ∈ B :=
    (mem_ae_iff_prob_eq_one₀ (hX'aemeas.nullMeasurableSet_preimage hBmeas)).mpr hpre
  filter_upwards [hXae] with ω hω
  intro ε hε
  have hdyad : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      SmallLabelsJ S (J := J) (1 / (k + 1 : ℝ)) ((1 / 2 : ℝ) ^ n)
        (fun p : J => X p.1 ω - X (Sum.inl 0) ω) := fun k => hω k
  exact eventually_of_dyadic (S := S) (J := J) (H := H) (x := fun q => X q ω) hvalid hdyad ε hε

end SpineLoops

end LevyMaps
