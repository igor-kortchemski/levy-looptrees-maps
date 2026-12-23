module

public import LevyMaps.Proofs.Labels.GapTrace
public import LevyMaps.Proofs.Theorem12.AnalyticMeasurable
public import BrownianMotion.Gaussian.BrownianMotion
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Data.Finset.Pi
public import Mathlib.MeasureTheory.Measure.Map

/-!
# Small labels on a random closed set or on one of its gaps
-/

set_option autoImplicit false

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval

private abbrev GapK := Option (ℕ × Bool)

private abbrev PathSpace := GapK → C(ℝ≥0, ℝ)

private abbrev GapData := (ℕ → ℝ≥0 × ℝ≥0) × (ℕ → Bool → ℝ≥0)

private def gapG (γ : GapData) (i : ℕ) : ℝ≥0 := (γ.1 i).1

private def gapD (γ : GapData) (i : ℕ) : ℝ≥0 := (γ.1 i).2

private def gapL (γ : GapData) (i : ℕ) (j : Bool) : ℝ≥0 := γ.2 i j

private noncomputable def scalePow (r : ℝ≥0) (ε : ℝ) : ℝ≥0 := r ^ (2 * (1 - ε))

private lemma continuous_coe_nnreal : Continuous (fun x : ℝ≥0 => (x : ℝ)) :=
  continuous_subtype_val

private lemma continuous_gapG (i : ℕ) : Continuous (fun γ : GapData => gapG γ i) := by
  unfold gapG
  fun_prop

private lemma continuous_gapD (i : ℕ) : Continuous (fun γ : GapData => gapD γ i) := by
  unfold gapD
  fun_prop

private lemma continuous_gapL (i : ℕ) (j : Bool) : Continuous (fun γ : GapData => gapL γ i j) := by
  unfold gapL
  fun_prop

private lemma continuous_pathEval (k : GapK) :
    Continuous (fun p : PathSpace × ℝ≥0 => p.1 k p.2) := by
  have h1 : Continuous (fun p : PathSpace × ℝ≥0 => p.1 k) :=
    (continuous_apply k).comp continuous_fst
  exact continuous_eval.comp (h1.prodMk continuous_snd)

private lemma continuous_eval_comp {α : Type*} [TopologicalSpace α]
    {w : α → PathSpace} (hw : Continuous w) {t : α → ℝ≥0} (ht : Continuous t) (k : GapK) :
    Continuous (fun x : α => w x k (t x)) :=
  (continuous_pathEval k).comp (hw.prodMk ht)

private lemma analyticSet_inter {α : Type*} [TopologicalSpace α] [T2Space α]
    {s t : Set α} (hs : AnalyticSet s) (ht : AnalyticSet t) : AnalyticSet (s ∩ t) := by
  have h : AnalyticSet (⋂ b : Bool, if b then s else t) := by
    refine AnalyticSet.iInter ?_
    intro b
    cases b
    · simpa using ht
    · simpa using hs
  have hEq : (⋂ b : Bool, if b then s else t) = s ∩ t := by
    ext x
    simp [Set.mem_iInter, and_comm]
  rw [hEq] at h
  exact h

private lemma analyticSet_union {α : Type*} [TopologicalSpace α]
    {s t : Set α} (hs : AnalyticSet s) (ht : AnalyticSet t) : AnalyticSet (s ∪ t) := by
  have h : AnalyticSet (⋃ b : Bool, if b then s else t) := by
    refine AnalyticSet.iUnion ?_
    intro b
    cases b
    · simpa using ht
    · simpa using hs
  have hEq : (⋃ b : Bool, if b then s else t) = s ∪ t := by
    ext x
    simp [Set.mem_iUnion, or_comm]
  rw [hEq] at h
  exact h

private lemma analyticSet_exists_time {α : Type*} [TopologicalSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α] {p : α → ℝ≥0 → Prop}
    (hp : MeasurableSet {q : α × ℝ≥0 | p q.1 q.2}) :
    AnalyticSet {x : α | ∃ t : ℝ≥0, p x t} := by
  have hcont : Continuous (fun q : α × ℝ≥0 => q.1) := continuous_fst
  have h := hp.analyticSet.image_of_continuous hcont
  convert h using 1
  ext x
  simp [Set.mem_image, Prod.exists]

private lemma drivenBridge_mul_le_iff {b : ℝ≥0 → ℝ} {l : ℝ≥0} {x y : ℝ} {t : ℝ≥0} {r : ℝ}
    (hl : (0 : ℝ) < (l : ℝ)) :
    drivenBridge b l x y t ≤ -r ↔
      (l : ℝ) * (x + b t) - (t : ℝ) * b l + (t : ℝ) * (y - x) ≤ -(r : ℝ) * (l : ℝ) := by
  have hln : (l : ℝ) ≠ 0 := hl.ne'
  have htl : (l : ℝ) * ((t : ℝ) / (l : ℝ)) = (t : ℝ) := by
    field_simp [hln]
  have hmul : (l : ℝ) * drivenBridge b l x y t
      = (l : ℝ) * (x + b t) - (t : ℝ) * b l + (t : ℝ) * (y - x) := by
    simp only [drivenBridge]
    calc
      (l : ℝ) * (x + b t - (t : ℝ) / (l : ℝ) * b l + (t : ℝ) / (l : ℝ) * (y - x))
          = (l : ℝ) * (x + b t) - ((l : ℝ) * ((t : ℝ) / (l : ℝ))) * b l
              + ((l : ℝ) * ((t : ℝ) / (l : ℝ))) * (y - x) := by ring
      _ = (l : ℝ) * (x + b t) - (t : ℝ) * b l + (t : ℝ) * (y - x) := by rw [htl]
  constructor
  · intro h
    rw [← hmul]
    calc
      (l : ℝ) * drivenBridge b l x y t ≤ (l : ℝ) * (-r) :=
        mul_le_mul_of_nonneg_left h hl.le
      _ = -(r : ℝ) * (l : ℝ) := by ring
  · intro h
    have h' : (l : ℝ) * drivenBridge b l x y t ≤ (l : ℝ) * (-r) := by
      rw [hmul]
      linarith
    exact (mul_le_mul_iff_of_pos_left hl).mp h'

private def GoodData (γ : GapData) : Prop :=
  (∀ i i', i ≠ i' →
    min (gapD γ i) (gapD γ i') ≤ max (gapG γ i) (gapG γ i')) ∧
  ∀ i j, gapD γ i ≤ gapG γ i + gapL γ i j

private lemma pairwise_disjoint_of_goodData {γ : GapData} (hγ : GoodData γ) :
    Pairwise fun i i' => Disjoint (Ioo (gapG γ i) (gapD γ i)) (Ioo (gapG γ i') (gapD γ i')) := by
  intro i i' hne
  rw [Set.Ioo_disjoint_Ioo]
  exact hγ.1 i i' hne

private lemma goodData_of_pairwise_and_len {γ : GapData}
    (h : Pairwise fun i i' => Disjoint (Ioo (gapG γ i) (gapD γ i)) (Ioo (gapG γ i') (gapD γ i')))
    (hlen : ∀ i j, gapD γ i ≤ gapG γ i + gapL γ i j) : GoodData γ := by
  refine ⟨?_, hlen⟩
  intro i i' hne
  rw [← Set.Ioo_disjoint_Ioo]
  exact h hne

private lemma measurableSet_goodData : MeasurableSet {γ : GapData | GoodData γ} := by
  have h1 : MeasurableSet {γ : GapData | ∀ i i' : ℕ, i ≠ i' →
      min (gapD γ i) (gapD γ i') ≤ max (gapG γ i) (gapG γ i')} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i : ℕ => ?_
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i' : ℕ => ?_
    by_cases h : i = i'
    · simp [h]
    · simp only [h, ne_eq, not_false_eq_true, true_implies]
      exact measurableSet_le
        ((continuous_gapD i).min (continuous_gapD i')).measurable
        ((continuous_gapG i).max (continuous_gapG i')).measurable
  have h2 : MeasurableSet {γ : GapData | ∀ i j, gapD γ i ≤ gapG γ i + gapL γ i j} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i : ℕ => ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j : Bool =>
      measurableSet_le (continuous_gapD i).measurable
        ((continuous_gapG i).add (continuous_gapL i j)).measurable
  have hEq : {γ : GapData | GoodData γ} =
      {γ : GapData | ∀ i i' : ℕ, i ≠ i' →
        min (gapD γ i) (gapD γ i') ≤ max (gapG γ i) (gapG γ i')} ∩
      {γ : GapData | ∀ i j, gapD γ i ≤ gapG γ i + gapL γ i j} := by
    ext γ
    simp [GoodData]
  rw [hEq]
  exact h1.inter h2

private lemma gapG_mem_F {γ : GapData} (hγ : GoodData γ) {i : ℕ}
    (hgi : gapG γ i < gapD γ i) :
    gapG γ i ∉ ⋃ k, Ioo (gapG γ k) (gapD γ k) := by
  intro hmem
  rw [Set.mem_iUnion] at hmem
  obtain ⟨j, hj1, hj2⟩ := hmem
  have hji : j ≠ i := by rintro rfl; exact (lt_irrefl _ hj1)
  have hdisj := pairwise_disjoint_of_goodData hγ hji
  have hlt : gapG γ i < min (gapD γ i) (gapD γ j) := lt_min hgi hj2
  obtain ⟨u, hu1, hu2⟩ := exists_between hlt
  have huA : u ∈ Ioo (gapG γ i) (gapD γ i) := ⟨hu1, lt_of_lt_of_le hu2 (min_le_left _ _)⟩
  have huB : u ∈ Ioo (gapG γ j) (gapD γ j) := ⟨hj1.trans hu1, lt_of_lt_of_le hu2 (min_le_right _ _)⟩
  exact Set.disjoint_left.mp hdisj huB huA

private lemma gapD_mem_F {γ : GapData} (hγ : GoodData γ) {i : ℕ}
    (hgi : gapG γ i < gapD γ i) :
    gapD γ i ∉ ⋃ k, Ioo (gapG γ k) (gapD γ k) := by
  intro hmem
  rw [Set.mem_iUnion] at hmem
  obtain ⟨j, hj1, hj2⟩ := hmem
  have hji : j ≠ i := by rintro rfl; exact (lt_irrefl _ hj2)
  have hdisj := pairwise_disjoint_of_goodData hγ hji
  have hlt : max (gapG γ i) (gapG γ j) < gapD γ i := max_lt hgi hj1
  obtain ⟨u, hu1, hu2⟩ := exists_between hlt
  have huA : u ∈ Ioo (gapG γ i) (gapD γ i) := ⟨lt_of_le_of_lt (le_max_left _ _) hu1, hu2⟩
  have huB : u ∈ Ioo (gapG γ j) (gapD γ j) := ⟨lt_of_le_of_lt (le_max_right _ _) hu1, hu2.trans hj2⟩
  exact Set.disjoint_left.mp hdisj huB huA

private lemma zero_not_mem_gaps (γ : GapData) :
    (0 : ℝ≥0) ∉ ⋃ i, Ioo (gapG γ i) (gapD γ i) := by
  intro h
  rw [Set.mem_iUnion] at h
  obtain ⟨i, h1, _⟩ := h
  exact not_lt_of_ge (show (0 : ℝ≥0) ≤ gapG γ i from bot_le) h1

private def GoodEvent (γ : GapData) (w : PathSpace) (r : ℝ≥0) (ε0 : ℝ) : Prop :=
  (∃ t : ℝ≥0, (∀ i : ℕ, ¬ (gapG γ i < t ∧ t < gapD γ i)) ∧
      t ≤ scalePow r ε0 ∧ w none t ≤ -(r : ℝ)) ∨
  ∃ i : ℕ, gapG γ i < gapD γ i ∧ gapG γ i < scalePow r ε0 ∧
    (∀ j : Bool, gapD γ i ≤ gapG γ i + gapL γ i j) ∧
    ∀ j : Bool, ∃ t : ℝ≥0, t ≤ min (gapL γ i j) (scalePow r ε0) ∧
      drivenBridge (fun s => w (some (i, j)) s) (gapL γ i j)
        (w none (gapG γ i)) (w none (gapD γ i)) t ≤ -(r : ℝ)

private lemma analyticSet_goodEvent (r : ℝ≥0) (ε0 : ℝ) :
    AnalyticSet {p : GapData × PathSpace | GoodEvent p.1 p.2 r ε0} := by
  let H : ℝ≥0 := scalePow r ε0
  have hNoGapMeas : MeasurableSet {q : (GapData × PathSpace) × ℝ≥0 |
      ∀ i : ℕ, ¬ (gapG q.1.1 i < q.2 ∧ q.2 < gapD q.1.1 i)} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i : ℕ => ?_
    have hg : Continuous (fun q : (GapData × PathSpace) × ℝ≥0 => gapG q.1.1 i) :=
      (continuous_gapG i).comp (continuous_fst.comp continuous_fst)
    have hd : Continuous (fun q : (GapData × PathSpace) × ℝ≥0 => gapD q.1.1 i) :=
      (continuous_gapD i).comp (continuous_fst.comp continuous_fst)
    exact (measurableSet_lt hg.measurable measurable_snd).inter
      (measurableSet_lt measurable_snd hd.measurable) |>.compl
  have hTraceMeas : MeasurableSet {q : (GapData × PathSpace) × ℝ≥0 |
      (∀ i : ℕ, ¬ (gapG q.1.1 i < q.2 ∧ q.2 < gapD q.1.1 i)) ∧
      q.2 ≤ H ∧ q.1.2 none q.2 ≤ -(r : ℝ)} := by
    have hW : Continuous (fun q : (GapData × PathSpace) × ℝ≥0 => q.1.2 none q.2) :=
      continuous_eval_comp (continuous_snd.comp continuous_fst) continuous_snd none
    exact hNoGapMeas.inter ((measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_le hW.measurable measurable_const))
  have hTrace : AnalyticSet {p : GapData × PathSpace |
      ∃ t : ℝ≥0, (∀ i, ¬ (gapG p.1 i < t ∧ t < gapD p.1 i)) ∧
        t ≤ H ∧ p.2 none t ≤ -(r : ℝ)} :=
    analyticSet_exists_time (p := fun (p : GapData × PathSpace) (t : ℝ≥0) =>
      (∀ i, ¬ (gapG p.1 i < t ∧ t < gapD p.1 i)) ∧ t ≤ H ∧ p.2 none t ≤ -(r : ℝ)) hTraceMeas
  let bridgeSet : ℕ → Bool → Set ((GapData × PathSpace) × ℝ≥0) := fun i j =>
    {q | (0 : ℝ) < (gapL q.1.1 i j : ℝ) ∧
      q.2 ≤ min (gapL q.1.1 i j) H ∧
      (gapL q.1.1 i j : ℝ) * (q.1.2 none (gapG q.1.1 i) + q.1.2 (some (i, j)) q.2)
        - (q.2 : ℝ) * q.1.2 (some (i, j)) (gapL q.1.1 i j)
        + (q.2 : ℝ) * (q.1.2 none (gapD q.1.1 i) - q.1.2 none (gapG q.1.1 i))
        ≤ -(r : ℝ) * (gapL q.1.1 i j : ℝ)}
  have hBridgeMeas : ∀ i j, MeasurableSet (bridgeSet i j) := by
    intro i j
    have hl_nn : Continuous (fun q : (GapData × PathSpace) × ℝ≥0 => gapL q.1.1 i j) :=
      (continuous_gapL i j).comp (continuous_fst.comp continuous_fst)
    have hlR : Continuous (fun q : (GapData × PathSpace) × ℝ≥0 => (gapL q.1.1 i j : ℝ)) :=
      continuous_coe_nnreal.comp hl_nn
    have hx : Continuous (fun q : (GapData × PathSpace) × ℝ≥0 => q.1.2 none (gapG q.1.1 i)) :=
      continuous_eval_comp (continuous_snd.comp continuous_fst)
        ((continuous_gapG i).comp (continuous_fst.comp continuous_fst)) none
    have hy : Continuous (fun q : (GapData × PathSpace) × ℝ≥0 => q.1.2 none (gapD q.1.1 i)) :=
      continuous_eval_comp (continuous_snd.comp continuous_fst)
        ((continuous_gapD i).comp (continuous_fst.comp continuous_fst)) none
    have hbt : Continuous (fun q : (GapData × PathSpace) × ℝ≥0 => q.1.2 (some (i, j)) q.2) :=
      continuous_eval_comp (continuous_snd.comp continuous_fst) continuous_snd (some (i, j))
    have hbl : Continuous (fun q : (GapData × PathSpace) × ℝ≥0 =>
        q.1.2 (some (i, j)) (gapL q.1.1 i j)) :=
      continuous_eval_comp (continuous_snd.comp continuous_fst) hl_nn (some (i, j))
    have htR : Continuous (fun q : (GapData × PathSpace) × ℝ≥0 => (q.2 : ℝ)) :=
      continuous_coe_nnreal.comp continuous_snd
    have hlhs : Continuous (fun q : (GapData × PathSpace) × ℝ≥0 =>
        (gapL q.1.1 i j : ℝ) * (q.1.2 none (gapG q.1.1 i) + q.1.2 (some (i, j)) q.2)
          - (q.2 : ℝ) * q.1.2 (some (i, j)) (gapL q.1.1 i j)
          + (q.2 : ℝ) * (q.1.2 none (gapD q.1.1 i) - q.1.2 none (gapG q.1.1 i))) :=
      ((hlR.mul (hx.add hbt)).sub (htR.mul hbl)).add (htR.mul (hy.sub hx))
    have hrhs : Continuous (fun q : (GapData × PathSpace) × ℝ≥0 =>
        -(r : ℝ) * (gapL q.1.1 i j : ℝ)) := continuous_const.mul hlR
    have hmin : Continuous (fun q : (GapData × PathSpace) × ℝ≥0 => min (gapL q.1.1 i j) H) :=
      hl_nn.min continuous_const
    exact (measurableSet_lt measurable_const hlR.measurable).inter
      ((measurableSet_le measurable_snd hmin.measurable).inter
        (measurableSet_le hlhs.measurable hrhs.measurable))
  have hBridge : ∀ i j, AnalyticSet {p : GapData × PathSpace |
      ∃ t : ℝ≥0, (p, t) ∈ bridgeSet i j} := by
    intro i j
    exact analyticSet_exists_time (p := fun (p : GapData × PathSpace) (t : ℝ≥0) =>
      (p, t) ∈ bridgeSet i j) (hBridgeMeas i j)
  let gapOuter : ℕ → Set (GapData × PathSpace) := fun i =>
    {p | gapG p.1 i < gapD p.1 i ∧ gapG p.1 i < H ∧
      ∀ j : Bool, gapD p.1 i ≤ gapG p.1 i + gapL p.1 i j}
  have hGapOuterMeas : ∀ i, MeasurableSet (gapOuter i) := by
    intro i
    have hg : Continuous (fun p : GapData × PathSpace => gapG p.1 i) :=
      (continuous_gapG i).comp continuous_fst
    have hd : Continuous (fun p : GapData × PathSpace => gapD p.1 i) :=
      (continuous_gapD i).comp continuous_fst
    have h1 : MeasurableSet {p : GapData × PathSpace | gapG p.1 i < gapD p.1 i} :=
      measurableSet_lt hg.measurable hd.measurable
    have h2 : MeasurableSet {p : GapData × PathSpace | gapG p.1 i < H} :=
      measurableSet_lt hg.measurable measurable_const
    have h3 : MeasurableSet {p : GapData × PathSpace |
        ∀ j : Bool, gapD p.1 i ≤ gapG p.1 i + gapL p.1 i j} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun j : Bool => ?_
      have hl : Continuous (fun p : GapData × PathSpace => gapL p.1 i j) :=
        (continuous_gapL i j).comp continuous_fst
      exact measurableSet_le hd.measurable (hg.add hl).measurable
    exact h1.inter (h2.inter h3)
  have hGapI : ∀ i, AnalyticSet (gapOuter i ∩ {p : GapData × PathSpace |
      ∀ j : Bool, ∃ t : ℝ≥0, (p, t) ∈ bridgeSet i j}) := by
    intro i
    refine analyticSet_inter ((hGapOuterMeas i).analyticSet) ?_
    rw [Set.ofPred_forall]
    exact AnalyticSet.iInter (fun j => hBridge i j)
  have hGap : AnalyticSet {p : GapData × PathSpace |
      ∃ i : ℕ, p ∈ gapOuter i ∩ {p : GapData × PathSpace |
        ∀ j : Bool, ∃ t : ℝ≥0, (p, t) ∈ bridgeSet i j}} := by
    rw [Set.ofPred_exists]
    exact AnalyticSet.iUnion (fun i => hGapI i)
  have hSetEq : {p : GapData × PathSpace | GoodEvent p.1 p.2 r ε0} =
      {p : GapData × PathSpace | ∃ t : ℝ≥0,
          (∀ i, ¬ (gapG p.1 i < t ∧ t < gapD p.1 i)) ∧ t ≤ H ∧ p.2 none t ≤ -(r : ℝ)}
      ∪ {p : GapData × PathSpace | ∃ i : ℕ, p ∈ gapOuter i ∩
          {p : GapData × PathSpace | ∀ j : Bool, ∃ t : ℝ≥0, (p, t) ∈ bridgeSet i j}} := by
    ext p
    constructor
    · intro hp
      rcases hp with ⟨t, ht1, ht2, ht3⟩ | ⟨i, hgi, hgm, hleni, hbr⟩
      · left
        exact ⟨t, ht1, ht2, ht3⟩
      · right
        refine ⟨i, ⟨hgi, hgm, hleni⟩, fun j => ?_⟩
        obtain ⟨t, htmin, hbridge⟩ := hbr j
        have hpos : (0 : ℝ) < (gapL p.1 i j : ℝ) := by
          have hposnn : 0 < gapL p.1 i j := by
            have hlt : gapG p.1 i < gapG p.1 i + gapL p.1 i j :=
              lt_of_lt_of_le hgi (hleni j)
            exact (lt_add_iff_pos_right (gapG p.1 i)).mp hlt
          exact_mod_cast hposnn
        refine ⟨t, hpos, htmin, ?_⟩
        exact (drivenBridge_mul_le_iff (b := fun s => p.2 (some (i, j)) s)
          (l := gapL p.1 i j) (x := p.2 none (gapG p.1 i))
          (y := p.2 none (gapD p.1 i)) (t := t) (r := (r : ℝ)) hpos).mp hbridge
    · intro hp
      rcases hp with ⟨t, ht1, ht2, ht3⟩ | ⟨i, houter, hbr⟩
      · left
        exact ⟨t, ht1, ht2, ht3⟩
      · right
        rcases houter with ⟨hgi, hgm, hleni⟩
        refine ⟨i, hgi, hgm, hleni, fun j => ?_⟩
        obtain ⟨t, hpos, htmin, hmul⟩ := hbr j
        exact ⟨t, htmin,
          (drivenBridge_mul_le_iff (b := fun s => p.2 (some (i, j)) s)
            (l := gapL p.1 i j) (x := p.2 none (gapG p.1 i))
            (y := p.2 none (gapD p.1 i)) (t := t) (r := (r : ℝ)) hpos).mpr hmul⟩
  rw [hSetEq]
  exact analyticSet_union hTrace hGap

private lemma measurable_coord_restrict (s : Finset ℝ≥0) (k : GapK) :
    Measurable (fun w : PathSpace => (fun i : s => w k i.1)) :=
  Measurable.of_eval fun t : s =>
    (ContinuousMap.measurable_eval t.1).comp (measurable_pi_apply k)

private lemma isPreBrownianReal_coord_of_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : GapK → ℝ≥0 → Ω → ℝ}
    (hB : ∀ k, IsPreBrownianReal (B k) P)
    {W : Ω → PathSpace} (hW : Measurable W) (hWB : ∀ k t ω, W ω k t = B k t ω) :
    ∀ k, IsPreBrownianReal (fun t (w : PathSpace) => w k t) (P.map W) := by
  intro k
  refine ⟨fun (s : Finset ℝ≥0) => ?_⟩
  have hmeas : Measurable (fun w : PathSpace => (fun i : s => w k i.1)) :=
    measurable_coord_restrict s k
  refine ⟨hmeas.aemeasurable, ?_⟩
  change Measure.map (fun w : PathSpace => (fun i : s => w k i.1)) (Measure.map W P) =
    BrownianReal.projectiveFamily s
  rw [Measure.map_map hmeas hW]
  simp only [Function.comp_def]
  have hfun : (fun ω => (fun i : s => W ω k i.1)) =
      (fun ω => (fun i : s => B k i.1 ω)) := by
    funext ω i
    exact hWB k i.1 ω
  rw [hfun]
  simpa [Finset.restrict_def] using ((hB k).hasLaw s).map_eq

private lemma iIndepFun_coord_of_map {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : GapK → ℝ≥0 → Ω → ℝ}
    (hindep : iIndepFun (fun k ω t => B k t ω) P)
    {W : Ω → PathSpace} (hW : Measurable W) (hWB : ∀ k t ω, W ω k t = B k t ω) :
    iIndepFun (fun k (w : PathSpace) t => w k t) (P.map W) := by
  have hcomp : iIndepFun (fun k ω t => W ω k t) P := by
    refine iIndepFun_congr ?_ |>.1 hindep
    intro k
    filter_upwards with ω
    funext t
    exact (hWB k t ω).symm
  let g : GapK → PathSpace → (ℝ≥0 → ℝ) := fun k w t => w k t
  have hg : ∀ k, Measurable (g k) := by
    intro k
    refine Measurable.of_eval fun t => ?_
    exact (ContinuousMap.measurable_eval t).comp (measurable_pi_apply k)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hcomp ⊢
  intro S sets Hsets
  have hInt : MeasurableSet (⋂ k ∈ S, g k ⁻¹' sets k) :=
    S.measurableSet_biInter fun k hk => (hg k) (Hsets k hk)
  have hcalc : (P.map W) (⋂ k ∈ S, g k ⁻¹' sets k) =
      P (⋂ k ∈ S, (g k ∘ W) ⁻¹' sets k) := by
    rw [Measure.map_apply_of_aemeasurable (μ := P) hW.aemeasurable hInt]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_iInter, Function.comp_def]
  rw [hcalc]
  have hprod_eq : (∏ k ∈ S, (P.map W) (g k ⁻¹' sets k)) =
      ∏ k ∈ S, P ((g k ∘ W) ⁻¹' sets k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have h := Measure.map_apply_of_aemeasurable (μ := P) hW.aemeasurable ((hg k) (Hsets k hk))
    have hpre : (g k ∘ W) ⁻¹' sets k = W ⁻¹' (g k ⁻¹' sets k) := by
      ext x
      rfl
    rw [hpre]
    exact h
  rw [hprod_eq]
  exact hcomp S (sets := sets) Hsets

private lemma comap_pathSpace_eq {Ω : Type*} [MeasurableSpace Ω]
    {T : Ω → GapK → ℝ≥0 → ℝ} {W : Ω → PathSpace}
    (hWT : ∀ ω k t, W ω k t = T ω k t) :
    MeasurableSpace.comap W inferInstance = MeasurableSpace.comap T inferInstance := by
  have hW : MeasurableSpace.comap W inferInstance =
      ⨆ k : GapK, MeasurableSpace.comap (fun ω => W ω k) inferInstance := by
    simpa [Function.comp_def] using
      (MeasurableSpace.comap_process_pi (fun (k : GapK) (ω : Ω) => W ω k))
  have hT : MeasurableSpace.comap T inferInstance =
      ⨆ k : GapK, ⨆ t : ℝ≥0,
        (inferInstance : MeasurableSpace ℝ).comap (fun ω => T ω k t) := by
    rw [MeasurableSpace.comap_process_pi (fun (k : GapK) (ω : Ω) => fun t : ℝ≥0 => T ω k t)]
    refine iSup_congr fun k => ?_
    exact MeasurableSpace.comap_process_pi (fun (t : ℝ≥0) (ω : Ω) => T ω k t)
  calc
    MeasurableSpace.comap W inferInstance
        = ⨆ k : GapK, MeasurableSpace.comap (fun ω => W ω k) inferInstance := hW
    _ = ⨆ k : GapK, ⨆ t : ℝ≥0,
          (inferInstance : MeasurableSpace ℝ).comap (fun ω => W ω k t) := by
      refine iSup_congr fun k => ?_
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
    _ = ⨆ k : GapK, ⨆ t : ℝ≥0,
          (inferInstance : MeasurableSpace ℝ).comap (fun ω => T ω k t) := by
      simp only [hWT]
    _ = MeasurableSpace.comap T inferInstance := hT.symm

private noncomputable def dyadicScale (n : ℕ) : ℝ≥0 := (1 / 2 : ℝ≥0) ^ n

private lemma dyadicScale_pos (n : ℕ) : 0 < dyadicScale n := by
  dsimp [dyadicScale]
  positivity

private lemma dyadicScale_le_one (n : ℕ) : dyadicScale n ≤ 1 := by
  dsimp [dyadicScale]
  exact pow_le_one₀ (by norm_num : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)

private lemma dyadicScale_succ (n : ℕ) : dyadicScale (n + 1) = dyadicScale n / 2 := by
  dsimp [dyadicScale]
  rw [pow_succ]
  apply NNReal.eq
  push_cast
  ring

private lemma dyadicScale_tendsto : Tendsto dyadicScale atTop (𝓝[>] (0 : ℝ≥0)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ≥0) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ≥0) < 1)
  · filter_upwards with n
    exact dyadicScale_pos n

private lemma dyadicScalePow_le_next {ε' ε : ℝ} (_hε'lt : ε' < ε) (_hεle1 : ε ≤ 1)
    {n : ℕ} (hn : 1 - ε ≤ (n : ℝ) * (ε - ε')) :
    dyadicScale n ^ (2 * (1 - ε')) ≤ (dyadicScale (n + 1)) ^ (2 * (1 - ε)) := by
  have hrpos : 0 < dyadicScale n := dyadicScale_pos n
  have hpow : (dyadicScale n) ^ (2 * (ε - ε')) ≤
      (1 / 2 : ℝ≥0) ^ (2 * (1 - ε)) := by
    have hcast : dyadicScale n = (1 / 2 : ℝ≥0) ^ (n : ℝ) := by
      dsimp [dyadicScale]
      exact (NNReal.rpow_natCast (1 / 2 : ℝ≥0) n).symm
    rw [hcast, ← NNReal.rpow_mul]
    apply NNReal.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
    nlinarith
  calc
    dyadicScale n ^ (2 * (1 - ε'))
        = (dyadicScale n) ^ (2 * (1 - ε)) * (dyadicScale n) ^ (2 * (ε - ε')) := by
      rw [← NNReal.rpow_add hrpos.ne']
      congr 1
      ring
    _ ≤ (dyadicScale n) ^ (2 * (1 - ε)) * (1 / 2 : ℝ≥0) ^ (2 * (1 - ε)) :=
      mul_le_mul_right hpow _
    _ = (dyadicScale n / 2) ^ (2 * (1 - ε)) := by
      rw [NNReal.div_rpow (x := dyadicScale n) (y := 2)]
      rw [show (1 / 2 : ℝ≥0) = 1 / 2 by rfl, NNReal.div_rpow]
      simp [div_eq_mul_inv]
    _ = (dyadicScale (n + 1)) ^ (2 * (1 - ε)) := by rw [dyadicScale_succ]

private lemma ae_dyadic_goodEvent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : GapK → ℝ≥0 → Ω → ℝ} {W : Ω → PathSpace}
    (hWB : ∀ k t ω, (W ω k) t = B k t ω)
    (hB : ∀ k, IsPreBrownianReal (B k) P)
    (hindep : iIndepFun (fun k ω t => B k t ω) P)
    {ε0 : ℝ} (hε0 : 0 < ε0)
    {rseq : ℕ → ℝ≥0} (hrseq : Tendsto rseq atTop (𝓝[>] (0 : ℝ≥0))) :
    ∀ γ : GapData, GoodData γ →
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, GoodEvent γ (W ω) (rseq n) ε0 := by
  intro γ hγ
  let Fγ : Set ℝ≥0 := (⋃ i, Ioo (gapG γ i) (gapD γ i))ᶜ
  let ιγ := {i : ℕ // gapG γ i < gapD γ i}
  let gγ : ιγ → ℝ≥0 := fun i => gapG γ i.1
  let dγ : ιγ → ℝ≥0 := fun i => gapD γ i.1
  let lγ : ιγ → Bool → ℝ≥0 := fun i j => gapL γ i.1 j
  have hFclosed : IsClosed Fγ := by
    simp only [Fγ]
    exact isClosed_compl_iff.mpr (isOpen_iUnion fun i => isOpen_Ioo)
  have h0 : (0 : ℝ≥0) ∈ Fγ := by
    simp [Fγ]
  have hgd : ∀ i : ιγ, gγ i < dγ i := fun i => i.2
  have hgmem : ∀ i : ιγ, gγ i ∈ Fγ := by
    intro i
    simpa [Fγ, gγ] using gapG_mem_F hγ i.2
  have hdmem : ∀ i : ιγ, dγ i ∈ Fγ := by
    intro i
    simpa [Fγ, dγ] using gapD_mem_F hγ i.2
  have hcover : ∀ t ∉ Fγ, ∃ i : ιγ, gγ i < t ∧ t < dγ i := by
    intro t ht
    have hmem : t ∈ ⋃ i, Ioo (gapG γ i) (gapD γ i) := by
      simpa [Fγ] using ht
    rw [Set.mem_iUnion] at hmem
    obtain ⟨j, hj1, hj2⟩ := hmem
    exact ⟨⟨j, lt_trans hj1 hj2⟩, hj1, hj2⟩
  have hlγ : ∀ i j, dγ i - gγ i ≤ lγ i j := by
    intro i j
    rw [tsub_le_iff_right]
    simpa [gγ, dγ, lγ, add_comm] using hγ.2 i.1 j
  let φ : Option (ιγ × Bool) → GapK
    | none => none
    | some (i, j) => some (i.1, j)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    cases a with
    | none =>
        cases b with
        | none => rfl
        | some y => cases hab
    | some x =>
        cases b with
        | none => cases hab
        | some y =>
            rcases x with ⟨i, j⟩
            rcases y with ⟨i', j'⟩
            simp only [φ, Option.some.injEq, Prod.mk.injEq] at hab
            rcases hab with ⟨hi, hj⟩
            have hi' : i = i' := Subtype.ext hi
            subst hi'
            subst hj
            rfl
  let B' : Option (ιγ × Bool) → ℝ≥0 → Ω → ℝ := fun l t ω => B (φ l) t ω
  have hB' : ∀ l, IsPreBrownianReal (B' l) P := fun l => hB (φ l)
  have hindep' : iIndepFun (fun l ω t => B' l t ω) P :=
    hindep.precomp hφ_inj
  have hdet := ae_eventually_trace_or_gap (Ω := Ω) (ι := ιγ) (P := P) (F := Fγ)
    (g := gγ) (d := dγ) (l := lγ) (B := B')
    hFclosed h0 hgd hgmem hdmem hcover hlγ hB' hindep' hε0
  filter_upwards [hdet] with ω hω
  have hωn : ∀ᶠ n : ℕ in atTop, _ := hrseq.eventually hω
  filter_upwards [hωn] with n hn
  rcases hn with htrace | hgap
  · left
    rcases htrace with ⟨t, htF, htH, htB⟩
    refine ⟨t, ?_, ?_, ?_⟩
    · intro i hgapi
      have hnot : t ∉ ⋃ k, Ioo (gapG γ k) (gapD γ k) := by
        simpa [Fγ] using htF
      exact hnot (Set.mem_iUnion.2 ⟨i, hgapi⟩)
    · simpa [scalePow] using htH
    · simpa [B', φ, hWB] using htB
  · right
    rcases hgap with ⟨i, hgi, hbr⟩
    refine ⟨i.1, i.2, ?_, ?_, fun j => ?_⟩
    · simpa [gγ, scalePow] using hgi
    · exact hγ.2 i.1
    · rcases hbr j with ⟨t, htmin, hbridge⟩
      refine ⟨t, ?_, ?_⟩
      · simpa [lγ, scalePow] using htmin
      · simpa [B', φ, gγ, dγ, lγ, hWB] using hbridge

private lemma goodEvent_to_target {F : Set ℝ≥0} {γ : GapData} {w : PathSpace}
    {B : GapK → ℝ≥0 → ℝ} {r r' : ℝ≥0} {ε ε' : ℝ}
    (hF : Fᶜ = ⋃ i, Ioo (gapG γ i) (gapD γ i))
    (hB : ∀ k t, w k t = B k t)
    (hgood : GoodEvent γ w r' ε')
    (hscale : scalePow r' ε' ≤ r ^ (2 * (1 - ε)))
    (hr : r ≤ r') :
    (∃ t ∈ F, t ≤ r ^ (2 * (1 - ε)) ∧ B none t ≤ -(r : ℝ)) ∨
      ∃ i, gapG γ i < gapD γ i ∧ gapG γ i < r ^ (2 * (1 - ε)) ∧
        ∀ j, ∃ t ≤ min (gapL γ i j) (r ^ (2 * (1 - ε))),
          drivenBridge (fun s => B (some (i, j)) s) (gapL γ i j)
            (B none (gapG γ i)) (B none (gapD γ i)) t ≤ -(r : ℝ) := by
  rcases hgood with htrace | hgap
  · left
    rcases htrace with ⟨t, htF, htH, htB⟩
    have htF' : t ∈ F := by
      by_contra ht
      have hmem : t ∈ Fᶜ := ht
      rw [hF] at hmem
      rw [Set.mem_iUnion] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact htF i hi
    refine ⟨t, htF', htH.trans hscale, ?_⟩
    have hBval : w none t = B none t := hB none t
    have hr' : (r : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr
    rw [← hBval]
    linarith
  · right
    rcases hgap with ⟨i, hgi, hgiH, hleni, hbr⟩
    refine ⟨i, hgi, lt_of_lt_of_le hgiH hscale, fun j => ?_⟩
    rcases hbr j with ⟨t, htmin, hbridge⟩
    refine ⟨t, htmin.trans (min_le_min le_rfl hscale), ?_⟩
    have hfun : (fun s => w (some (i, j)) s) = (fun s => B (some (i, j)) s) := by
      funext s
      exact hB (some (i, j)) s
    have hx : w none (gapG γ i) = B none (gapG γ i) := hB none (gapG γ i)
    have hy : w none (gapD γ i) = B none (gapD γ i) := hB none (gapD γ i)
    have hbridge' : drivenBridge (fun s => B (some (i, j)) s) (gapL γ i j)
        (B none (gapG γ i)) (B none (gapD γ i)) t ≤ -(r' : ℝ) := by
      simpa [hfun, hx, hy] using hbridge
    have hr' : (r : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr
    linarith

private lemma eventually_of_dyadic {F : Set ℝ≥0} {γ : GapData} {w : PathSpace}
    {B : GapK → ℝ≥0 → ℝ} {ε ε' : ℝ}
    (_hε : 0 < ε) (hε'pos : 0 < ε') (hε'lt : ε' < ε) (hε'le : ε' ≤ 1 / 2)
    (hF : Fᶜ = ⋃ i, Ioo (gapG γ i) (gapD γ i))
    (hB : ∀ k t, w k t = B k t)
    (hdyadic : ∀ᶠ n : ℕ in atTop, GoodEvent γ w (dyadicScale n) ε') :
    ∀ᶠ r : ℝ≥0 in 𝓝[>] 0,
      (∃ t ∈ F, t ≤ r ^ (2 * (1 - ε)) ∧ B none t ≤ -(r : ℝ)) ∨
      ∃ i, gapG γ i < gapD γ i ∧ gapG γ i < r ^ (2 * (1 - ε)) ∧
        ∀ j, ∃ t ≤ min (gapL γ i j) (r ^ (2 * (1 - ε))),
          drivenBridge (fun s => B (some (i, j)) s) (gapL γ i j)
            (B none (gapG γ i)) (B none (gapD γ i)) t ≤ -(r : ℝ) := by
  by_cases hεle1 : ε ≤ 1
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hdyadic
    let arch : ℝ := (1 - ε) / (ε - ε')
    have hdiff : 0 < ε - ε' := sub_pos.mpr hε'lt
    obtain ⟨N2, hN2⟩ := exists_nat_ge arch
    have hN2_le : ∀ n : ℕ, N2 ≤ n → 1 - ε ≤ (n : ℝ) * (ε - ε') := by
      intro n hn
      have hn' : arch ≤ (n : ℝ) := le_trans hN2 (by exact_mod_cast hn)
      have harch : arch * (ε - ε') = 1 - ε := by
        dsimp [arch]
        field_simp [hdiff.ne']
      have hmul := mul_le_mul_of_nonneg_right hn' hdiff.le
      nlinarith [hmul, harch]
    let N1 : ℕ := max N N2
    have hr0_pos : 0 < dyadicScale (N1 + 1) := dyadicScale_pos (N1 + 1)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hr0_pos] with r hr_lt hr_pos
    have hrpos : (0 : ℝ≥0) < r := hr_pos
    have hrle1 : r ≤ 1 := (le_of_lt hr_lt).trans (dyadicScale_le_one (N1 + 1))
    obtain ⟨n, hnlowR, hnhighR⟩ := exists_nat_pow_near_of_lt_one
      (show (0 : ℝ) < (r : ℝ) by exact_mod_cast hrpos)
      (show (r : ℝ) ≤ 1 by exact_mod_cast hrle1)
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num : (1 : ℝ) / 2 < 1)
    have hn_low : dyadicScale (n + 1) < r := by
      rw [← NNReal.coe_lt_coe]
      dsimp [dyadicScale]
      exact hnlowR
    have hn_high : r ≤ dyadicScale n := by
      rw [← NNReal.coe_le_coe]
      dsimp [dyadicScale]
      exact hnhighR
    have hN1n : N1 ≤ n := by
      by_contra h
      have hn1 : n + 1 ≤ N1 + 1 := by omega
      have hdec : dyadicScale (N1 + 1) ≤ dyadicScale (n + 1) := by
        dsimp [dyadicScale]
        exact pow_le_pow_right_of_le_one' (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) hn1
      have hlt : dyadicScale (N1 + 1) < r := hdec.trans_lt hn_low
      exact (lt_irrefl _ (lt_trans hlt hr_lt))
    have hNn : N ≤ n := le_trans (le_max_left _ _) hN1n
    have hN2n : N2 ≤ n := le_trans (le_max_right _ _) hN1n
    have hpowle : scalePow (dyadicScale n) ε' ≤ r ^ (2 * (1 - ε)) := by
      have h1 := dyadicScalePow_le_next hε'lt hεle1 (hN2_le n hN2n)
      have h2 : (dyadicScale (n + 1)) ^ (2 * (1 - ε)) ≤ r ^ (2 * (1 - ε)) :=
        NNReal.rpow_le_rpow (le_of_lt hn_low) (by linarith)
      exact h1.trans h2
    exact goodEvent_to_target hF hB (hN n hNn) hpowle hn_high
  · have hεgt1 : 1 < ε := lt_of_not_ge hεle1
    obtain ⟨N, hN⟩ := eventually_atTop.mp hdyadic
    have hHle1 : scalePow (dyadicScale N) ε' ≤ 1 := by
      dsimp [scalePow]
      apply NNReal.rpow_le_one
      · exact dyadicScale_le_one N
      · linarith
    have hr0_pos : 0 < dyadicScale N := dyadicScale_pos N
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds hr0_pos] with r hr_lt hr_pos
    have hrpos : (0 : ℝ≥0) < r := hr_pos
    have hrle1 : r ≤ 1 := (le_of_lt hr_lt).trans (dyadicScale_le_one N)
    have hrpow_ge1 : (1 : ℝ≥0) ≤ r ^ (2 * (1 - ε)) :=
      NNReal.one_le_rpow_of_pos_of_le_one_of_nonpos hrpos hrle1 (by nlinarith)
    have hscale : scalePow (dyadicScale N) ε' ≤ r ^ (2 * (1 - ε)) := hHle1.trans hrpow_ge1
    exact goodEvent_to_target hF hB (hN N le_rfl) hscale (le_of_lt hr_lt)

/-- The alternative of `ae_eventually_trace_or_gap` for a random closed set and random lengths, independent of the Brownian
motions. -/
theorem ae_eventually_trace_or_gap_random {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → Set ℝ≥0} {g d : ℕ → Ω → ℝ≥0} {l : ℕ → Bool → Ω → ℝ≥0}
    {B : Option (ℕ × Bool) → ℝ≥0 → Ω → ℝ}
    (hg : ∀ i, Measurable (g i)) (hd : ∀ i, Measurable (d i)) (hl : ∀ i j, Measurable (l i j))
    (hF : ∀ᵐ ω ∂P, (F ω)ᶜ = ⋃ i, Ioo (g i ω) (d i ω))
    (hdisj : ∀ᵐ ω ∂P, Pairwise fun i i' => Disjoint (Ioo (g i ω) (d i ω)) (Ioo (g i' ω) (d i' ω)))
    (hlen : ∀ᵐ ω ∂P, ∀ i j, d i ω ≤ g i ω + l i j ω)
    (hB : ∀ k, IsBrownianReal (B k) P) (hindep : iIndepFun (fun k ω t => B k t ω) P)
    (hindep' : IndepFun (fun ω => (fun i => (g i ω, d i ω), fun i j => l i j ω))
      (fun ω k t => B k t ω) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ r : ℝ≥0 in 𝓝[>] 0,
      (∃ t ∈ F ω, t ≤ r ^ (2 * (1 - ε)) ∧ B none t ω ≤ -r) ∨
        ∃ i, g i ω < d i ω ∧ g i ω < r ^ (2 * (1 - ε)) ∧
          ∀ j, ∃ t ≤ min (l i j ω) (r ^ (2 * (1 - ε))),
            drivenBridge (fun s => B (some (i, j)) s ω) (l i j ω) (B none (g i ω) ω) (B none (d i ω) ω) t
              ≤ -r := by
  classical
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'pos : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'lt : ε' < ε := (min_le_left _ _).trans_lt (by linarith)
  have hε'le : ε' ≤ 1 / 2 := min_le_right _ _
  let Bm : Option (ℕ × Bool) → ℝ≥0 → Ω → ℝ := fun k =>
    (hB k).toIsPreBrownianReal.mk (B k)
  have hBm_eq : ∀ᵐ ω ∂P, ∀ k t, Bm k t ω = B k t ω := by
    refine ae_all_iff.2 fun k => ?_
    simpa [Bm] using IsBrownianReal.mk_ae_forall_eq (hB k)
  have hBm_pre : ∀ k, IsPreBrownianReal (Bm k) P := by
    intro k
    simpa [Bm] using
      IsBrownianReal.toIsPreBrownianReal
        (IsPreBrownianReal.isBrownianReal_mk (IsBrownianReal.toIsPreBrownianReal (hB k)))
  have hBm_meas : ∀ k t, Measurable (fun ω => Bm k t ω) := by
    intro k t
    simpa [Bm] using
      IsPreBrownianReal.measurable_mk (IsBrownianReal.toIsPreBrownianReal (hB k)) t
  have hBm_cont : ∀ k ω, Continuous (fun t : ℝ≥0 => Bm k t ω) := by
    intro k ω
    simpa [Bm] using
      IsPreBrownianReal.continuous_mk (IsBrownianReal.toIsPreBrownianReal (hB k)) ω
  have hBm_indep : iIndepFun (fun k ω t => Bm k t ω) P := by
    refine iIndepFun_congr ?_ |>.1 hindep
    intro k
    filter_upwards [IsBrownianReal.mk_ae_forall_eq (hB k)] with ω hω
    funext t
    exact (hω t).symm
  let G : Ω → GapData := fun ω => ((fun i => (g i ω, d i ω)), fun i j => l i j ω)
  have hG_meas : Measurable G := by
    change Measurable (fun ω : Ω =>
      ((fun i => (g i ω, d i ω)), fun i j => l i j ω))
    refine Measurable.prodMk ?_ ?_
    · refine measurable_pi_iff.2 fun i => ?_
      exact (hg i).prodMk (hd i)
    · refine measurable_pi_iff.2 fun i => ?_
      refine measurable_pi_iff.2 fun j => ?_
      exact hl i j
  let Wc : Ω → PathSpace := fun ω k =>
    ⟨fun t => Bm k t ω, hBm_cont k ω⟩
  have hWc_meas : Measurable Wc := by
    refine Measurable.of_eval fun k => ?_
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    exact hBm_meas k t
  have hG_Y : IndepFun G (fun ω k t => Bm k t ω) P := by
    refine hindep'.congr ?_ ?_
    · filter_upwards with ω
      rfl
    · filter_upwards [hBm_eq] with ω hω
      funext k t
      exact (hω k t).symm
  have hG_Wc : IndepFun G Wc P := by
    have hcomap : MeasurableSpace.comap Wc inferInstance =
        MeasurableSpace.comap (fun ω k t => Bm k t ω) inferInstance :=
      comap_pathSpace_eq (Ω := Ω) (T := fun ω k t => Bm k t ω) (W := Wc)
        (fun ω k t => rfl)
    rw [IndepFun_iff_Indep]
    rw [hcomap]
    exact (IndepFun_iff_Indep G (fun ω k t => Bm k t ω) P).mp hG_Y
  let μG : Measure GapData := P.map G
  let μW : Measure PathSpace := P.map Wc
  have hBcoord : ∀ k, IsPreBrownianReal (fun t (w : PathSpace) => w k t) μW :=
    fun k => isPreBrownianReal_coord_of_map (B := Bm) hBm_pre hWc_meas
      (fun k t ω => rfl) k
  have hindepCoord : iIndepFun (fun (k : GapK) (w : PathSpace) t => w k t) μW :=
    iIndepFun_coord_of_map (B := Bm) hBm_indep hWc_meas (fun k t ω => rfl)
  have hdyadic : ∀ γ : GapData, GoodData γ →
      ∀ᵐ w ∂μW, ∀ᶠ n : ℕ in atTop, GoodEvent γ w (dyadicScale n) ε' :=
    ae_dyadic_goodEvent (P := μW) (B := fun k t (w : PathSpace) => w k t)
      (W := fun w : PathSpace => w) (fun k t w => rfl)
      hBcoord hindepCoord hε'pos dyadicScale_tendsto
  let S : Set (GapData × PathSpace) :=
    {p | ∀ᶠ n : ℕ in atTop, GoodEvent p.1 p.2 (dyadicScale n) ε'}
  have hS_n : ∀ n : ℕ, NullMeasurableSet
      {p : GapData × PathSpace | GoodEvent p.1 p.2 (dyadicScale n) ε'} (μG.prod μW) :=
    fun n => nullMeasurableSet_of_analyticSet (analyticSet_goodEvent (dyadicScale n) ε') (μG.prod μW)
  have hS_eq : S = ⋃ N : ℕ, ⋂ n ∈ {n : ℕ | N ≤ n},
      {p : GapData × PathSpace | GoodEvent p.1 p.2 (dyadicScale n) ε'} := by
    ext p
    simp [S, Filter.eventually_atTop, Set.mem_iUnion, Set.mem_iInter]
  have hS_null : NullMeasurableSet S (μG.prod μW) := by
    rw [hS_eq]
    refine NullMeasurableSet.iUnion fun N : ℕ => ?_
    have h : NullMeasurableSet (⋂ n : ℕ,
        if N ≤ n then {p : GapData × PathSpace | GoodEvent p.1 p.2 (dyadicScale n) ε'}
        else Set.univ) (μG.prod μW) := by
      refine NullMeasurableSet.iInter fun n : ℕ => ?_
      by_cases hn : N ≤ n
      · simpa [hn] using hS_n n
      · simp [hn]
    have hEq : (⋂ n ∈ {n : ℕ | N ≤ n},
        {p : GapData × PathSpace | GoodEvent p.1 p.2 (dyadicScale n) ε'}) =
        ⋂ n : ℕ,
        if N ≤ n then {p : GapData × PathSpace | GoodEvent p.1 p.2 (dyadicScale n) ε'}
        else Set.univ := by
      ext p
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hp n
        by_cases hn : N ≤ n
        · simpa [hn] using hp n hn
        · simp [hn]
      · intro hp n hn
        simpa [hn] using hp n
    rw [hEq]
    exact h
  have hG_good : ∀ᵐ ω ∂P, GoodData (G ω) := by
    filter_upwards [hdisj, hlen] with ω hdj hln
    exact goodData_of_pairwise_and_len (γ := G ω)
      (by simpa [G, gapG, gapD] using hdj) (by simpa [G, gapG, gapD, gapL] using hln)
  have hGamma0_map : ∀ᵐ γ ∂μG, GoodData γ := by
    change ∀ᵐ γ ∂P.map G, GoodData γ
    rw [ae_map_iff hG_meas.aemeasurable measurableSet_goodData]
    exact hG_good
  have hfiber : ∀ᵐ γ ∂μG, ∀ᵐ w ∂μW, (γ, w) ∈ S := by
    filter_upwards [hGamma0_map] with γ hγ
    exact hdyadic γ hγ
  have hnull_comp : NullMeasurableSet S (μG ⊗ₘ Kernel.const GapData μW) := by
    simpa [Measure.compProd_const] using hS_null
  have hprod_ae : ∀ᵐ x ∂μG ⊗ₘ Kernel.const GapData μW, x ∈ S :=
    ae_compProd_of_ae_ae_of_nullMeasurableSet hnull_comp hfiber
  have hprod_ae' : ∀ᵐ x ∂μG.prod μW, x ∈ S := by
    simpa [Measure.compProd_const] using hprod_ae
  let Z : Ω → GapData × PathSpace := fun ω => (G ω, Wc ω)
  have hZ_meas : Measurable Z := hG_meas.prodMk hWc_meas
  have hZ_law : P.map Z = μG.prod μW := by
    change P.map (fun ω => (G ω, Wc ω)) = μG.prod μW
    exact hG_Wc.map_prod_eq_prod_map_map hG_meas.aemeasurable hWc_meas.aemeasurable
  have hS_ae : ∀ᵐ ω ∂P, (G ω, Wc ω) ∈ S := by
    have hmap : ∀ᵐ x ∂P.map Z, x ∈ S := by
      rw [hZ_law]
      exact hprod_ae'
    exact ae_of_ae_map hZ_meas.aemeasurable hmap
  filter_upwards [hS_ae, hBm_eq, hF] with ω hSω hBeq hFω
  have hdyadicω : ∀ᶠ n : ℕ in atTop, GoodEvent (G ω) (Wc ω) (dyadicScale n) ε' := hSω
  have hBω : ∀ k t, (Wc ω) k t = B k t ω := fun k t => hBeq k t
  have hfin := eventually_of_dyadic (B := fun k t => B k t ω)
    hε hε'pos hε'lt hε'le (by simpa [G, gapG, gapD] using hFω) hBω hdyadicω
  simpa [G, gapG, gapD, gapL] using hfin

end LevyMaps
