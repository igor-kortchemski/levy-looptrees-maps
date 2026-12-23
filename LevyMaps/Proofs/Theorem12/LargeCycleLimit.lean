module

public import LevyMaps.Proofs.Theorem12.WordCodesLimit
public import LevyMaps.Proofs.Looptree.CutoffMovingTimes
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Real
public import BGW.MetricMeasure.WeakPerturbation

/-!
# Joint limit of the distances and of the contributions of the large cycles
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal unitInterval

/-- The contribution to the rescaled distance of the cycles whose jump in the rescaled path is larger than `ε`. -/
def wordLargeDist (n : ℕ) (r ε : ℝ) (k : ℕ → ℕ) (z : I × I) : ℝ :=
  (∑ i ∈ Finset.range n, if ε < ((k i : ℝ) - 1) / r then
    distCost (residualGap k ⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊ ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊ i) (k i) else 0) / r


private lemma abs_distCost_sub_distCost_succ_le_one (h l : ℝ) :
    |distCost h (l + 1) - distCost h l| ≤ 1 := by
  unfold distCost
  rw [abs_le]
  constructor
  · have h1 : min h (l - h) ≤ min h (l + 1 - h) := by
      by_cases hl : h ≤ l - h
      · have hh : h ≤ l + 1 - h := by linarith
        rw [min_eq_left hl, min_eq_left hh]
      · have hle : l - h ≤ h := le_of_not_ge hl
        rw [min_eq_right hle]
        exact le_min hle (by linarith)
    linarith
  · by_cases hl : h ≤ l + 1 - h
    · have hh : h - 1 ≤ l - h := by linarith
      have hmin : h - 1 ≤ min h (l - h) := le_min (by linarith) hh
      rw [min_eq_left hl]
      linarith
    · have hh : l - h ≤ h := by linarith
      have hlt : l - h ≤ l + 1 - h := by linarith
      rw [min_eq_right (show l + 1 - h ≤ h by linarith), min_eq_right hh]
      linarith

private lemma cutoffCode_wordPath_zero_eq (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) (s t : I) :
    cutoffCode distCost 0 ε (wordPath n r k) s t =
      ∑ i ∈ Finset.range n, if ε < ((k i : ℝ) - 1) / r then
        distCost |(wordResidual k i ⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / r -
            (wordResidual k i ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r| (((k i : ℝ) - 1) / r)
        else 0 := by
  have hcut : cutoffCode distCost 0 ε (wordPath n r k) s t =
      (∑' u : I, if ε < wordPath n r k u - Function.leftLim (wordPath n r k) u then
        distCost |residual (wordPath n r k) u s - residual (wordPath n r k) u t|
          (wordPath n r k u - Function.leftLim (wordPath n r k) u) else 0) := by
    unfold cutoffCode
    simp only [zero_mul, sub_zero, add_zero]
  rw [hcut]
  exact tsum_largeJumps_wordPath n hr k hε
    (fun x : ℝ × ℝ × ℝ => distCost |x.1 - x.2.1| x.2.2) s t

private lemma abs_wordLargeDist_sub_cutoffCode_le (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) (z : I × I) :
    |wordLargeDist n r ε k z -
        cutoffCode distCost 0 ε (wordPath n r k) (min z.1 z.2) (max z.1 z.2)| ≤
      (((Finset.range n).filter (fun i => ε < ((k i : ℝ) - 1) / r)).card : ℝ) / r := by
  classical
  set s : I := min z.1 z.2
  set t : I := max z.1 z.2
  set S : ℕ := ⌊(n : ℝ) * (s : ℝ)⌋₊
  set T : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  let sel : ℕ → Prop := fun i => ε < ((k i : ℝ) - 1) / r
  let wterm : ℕ → ℝ := fun i => if sel i then distCost (residualGap k S T i) (k i) else 0
  let cterm : ℕ → ℝ := fun i => if sel i then
    distCost |(wordResidual k i S : ℝ) / r - (wordResidual k i T : ℝ) / r| (((k i : ℝ) - 1) / r)
    else 0
  have hword : wordLargeDist n r ε k z = (∑ i ∈ Finset.range n, wterm i) / r := by
    unfold wordLargeDist
    simp only [wterm, sel, s, t, S, T]
  have hcut : cutoffCode distCost 0 ε (wordPath n r k) (min z.1 z.2) (max z.1 z.2) =
      ∑ i ∈ Finset.range n, cterm i := by
    rw [show min z.1 z.2 = s from rfl, show max z.1 z.2 = t from rfl]
    have h := cutoffCode_wordPath_zero_eq n hr k hε s t
    simpa [cterm, sel, S, T] using h
  have hpoint : ∀ i ∈ Finset.range n,
      |wterm i / r - cterm i| ≤ if sel i then (1 : ℝ) / r else 0 := by
    intro i _
    by_cases hsi : sel i
    · simp only [hsi, ↓reduceIte]
      have hgap : |(wordResidual k i S : ℝ) / r - (wordResidual k i T : ℝ) / r| =
          residualGap k S T i / r := by
        unfold residualGap
        rw [← sub_div, abs_div, abs_of_pos hr]
      have hdc : distCost |(wordResidual k i S : ℝ) / r - (wordResidual k i T : ℝ) / r|
            (((k i : ℝ) - 1) / r) =
          distCost (residualGap k S T i) ((k i : ℝ) - 1) / r := by
        rw [hgap]
        unfold distCost
        have hsub : ((k i : ℝ) - 1) / r - residualGap k S T i / r =
            (((k i : ℝ) - 1) - residualGap k S T i) / r := by ring
        rw [hsub, min_div_div_right hr.le]
      have hdiff : wterm i / r - cterm i =
          (distCost (residualGap k S T i) (k i) -
            distCost (residualGap k S T i) ((k i : ℝ) - 1)) / r := by
        simp only [wterm, cterm, hsi, ↓reduceIte]
        rw [hdc, ← sub_div]
      rw [hdiff, abs_div, abs_of_pos hr]
      have harg : ((k i : ℝ) - 1) + 1 = (k i : ℝ) := by ring
      have hle := abs_distCost_sub_distCost_succ_le_one (residualGap k S T i) ((k i : ℝ) - 1)
      rw [harg] at hle
      gcongr
    · simp [wterm, cterm, hsi]
  have hsum : |wordLargeDist n r ε k z -
      cutoffCode distCost 0 ε (wordPath n r k) (min z.1 z.2) (max z.1 z.2)| ≤
      ∑ i ∈ Finset.range n, |wterm i / r - cterm i| := by
    rw [hword, hcut, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  calc
    |wordLargeDist n r ε k z -
        cutoffCode distCost 0 ε (wordPath n r k) (min z.1 z.2) (max z.1 z.2)|
        ≤ ∑ i ∈ Finset.range n, |wterm i / r - cterm i| := hsum
    _ ≤ ∑ i ∈ Finset.range n, if sel i then (1 : ℝ) / r else 0 :=
        Finset.sum_le_sum hpoint
    _ = (((Finset.range n).filter sel).card : ℝ) / r := by
        have hsel : (∑ i ∈ Finset.range n, if sel i then (1 : ℝ) else 0) =
            (((Finset.range n).filter sel).card : ℝ) := by
          rw [← Finset.sum_filter]
          simp
        have hterm : ∀ i : ℕ, (if sel i then (1 : ℝ) / r else 0) =
            (if sel i then (1 : ℝ) else 0) / r := by
          intro i
          by_cases h : sel i <;> simp [h]
        simp_rw [hterm]
        rw [← Finset.sum_div, hsel]


private lemma continuousAt_of_leftLim_eq {p : D 1 ℝ} {t : I}
    (hp : Function.leftLim p t = p t) : ContinuousAt p t := by
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · show Tendsto p (𝓝[<] t) (𝓝 (p t))
    simpa [hp] using (isCadlag p).tendsto_nhdsLT_leftLim t
  · exact (isCadlag p).isRightContinuous t

private lemma continuousAt_zero_D1 (f : D 1 ℝ) : ContinuousAt f (0 : I) := by
  apply continuousAt_of_leftLim_eq
  apply leftLim_eq_of_isBot
  intro u
  exact u.2.1

/-- The number of jumps of `f` larger than `ε`. -/
private def largeJumpCount (ε : ℝ) (f : D 1 ℝ) : ℝ :=
  ∑' r : I, if ε < f r - Function.leftLim f r then 1 else 0

private lemma continuousAt_largeJumpCount {f : D 1 ℝ} {ε : ℝ} (hε : 0 < ε)
    (hjump : ∀ r : I, f r - Function.leftLim f r ≠ ε) :
    ContinuousAt (largeJumpCount ε) f := by
  rw [ContinuousAt]
  refine (tendsto_nhds_iff_seq_tendsto).2 ?_
  intro g hg
  have h0 := continuousAt_zero_D1 f
  have hlim := tendsto_tsum_largeJumps hg h0 h0 hε hjump
    (F := fun _ : ℝ × ℝ × ℝ => (1 : ℝ)) continuous_const
  simpa [largeJumpCount, Function.comp_def] using hlim

private lemma largeJumpCount_wordPath (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    largeJumpCount ε (wordPath n r k) =
      ∑ i ∈ Finset.range n, if ε < ((k i : ℝ) - 1) / r then (1 : ℝ) else 0 := by
  unfold largeJumpCount
  simpa using tsum_largeJumps_wordPath n hr k hε
    (fun _ : ℝ × ℝ × ℝ => (1 : ℝ)) (0 : I) (0 : I)

private lemma aemeasurable_of_map_countable_source
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    (μ : Measure α) (g : α → β) (h : β → γ) :
    AEMeasurable h (μ.map g) := by
  classical
  have hgmeas : Measurable g := Measurable.of_discrete
  have hsum : μ = Measure.sum (fun a : α => μ {a} • Measure.dirac a) :=
    (Measure.sum_smul_dirac μ).symm
  have hmap : μ.map g = Measure.sum (fun a : α => μ {a} • Measure.dirac (g a)) := by
    calc
      μ.map g = (Measure.sum (fun a : α => μ {a} • Measure.dirac a)).map g := by
        rw [Measure.sum_smul_dirac]
      _ = Measure.sum (fun a : α => (μ {a} • Measure.dirac a).map g) := by
        rw [Measure.map_sum (hgmeas.aemeasurable (μ := Measure.sum _))]
      _ = Measure.sum (fun a : α => μ {a} • Measure.dirac (g a)) := by
        congr 1
        funext a
        rw [Measure.map_smul (μ {a}) hgmeas.aemeasurable, Measure.map_dirac]
  rw [hmap, aemeasurable_sum_measure_iff]
  intro a
  exact (aemeasurable_dirac (a := g a) (f := h)).smul_measure (μ {a})

private lemma exists_eventually_measure_ge_le
    {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
    {X : ∀ j, Ω j → ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hX : TendstoInDistribution X atTop (fun x : ℝ => x) μ Q) :
    ∀ η > 0, ∃ B : ℝ, ∀ᶠ j in atTop, μ j {ω | B ≤ X j ω} ≤ ENNReal.ofReal η := by
  classical
  intro η hη
  have hmono : Monotone (fun n : ℕ => Set.Iio (n : ℝ)) :=
    fun a b hab => Set.Iio_subset_Iio (by exact_mod_cast hab)
  have hunion : (⋃ n : ℕ, Set.Iio (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hn⟩
  have hlim_enn := tendsto_measure_iUnion_atTop (μ := Q) hmono
  rw [hunion, measure_univ] at hlim_enn
  have hlim_real : Tendsto (fun n : ℕ => Q.real (Set.Iio (n : ℝ))) atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).comp hlim_enn
    simpa [Measure.real, Function.comp_def] using h
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 - Q.real (Set.Iio (n : ℝ)) < η / 2 := by
    have h0 : Tendsto (fun n : ℕ => 1 - Q.real (Set.Iio (n : ℝ))) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hsub := hconst.sub hlim_real
      rw [show (1 : ℝ) - 1 = 0 by norm_num] at hsub
      exact hsub
    exact h0.eventually (Iio_mem_nhds (half_pos hη))
  obtain ⟨n, hn⟩ := hsmall.exists
  let B : ℝ := n
  have hQge_real : Q.real (Set.Ici B) ≤ η / 2 := by
    have hcompl : Set.Ici B = (Set.Iio B)ᶜ := by ext x; simp
    rw [hcompl, measureReal_compl measurableSet_Iio, probReal_univ]
    linarith
  have hQge : Q (Set.Ici B) ≤ ENNReal.ofReal (η / 2) := by
    have hfin : Q (Set.Ici B) ≠ ⊤ := measure_ne_top Q _
    calc
      Q (Set.Ici B) = ENNReal.ofReal (Q.real (Set.Ici B)) := by
        rw [Measure.real, ENNReal.ofReal_toReal hfin]
      _ ≤ ENNReal.ofReal (η / 2) := ENNReal.ofReal_le_ofReal hQge_real
  let Qp : ProbabilityMeasure ℝ := ⟨Q, inferInstance⟩
  have hT : Tendsto (fun j => (⟨(μ j).map (X j), inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop (@nhds (ProbabilityMeasure ℝ) ProbabilityMeasure.instTopologicalSpace Qp) := by
    have hX' := hX.tendsto
    have hQt : (⟨Measure.map (fun x : ℝ => x) Q, inferInstance⟩ : ProbabilityMeasure ℝ) = Qp := by
      apply Subtype.ext
      simp [Qp]
    rw [hQt] at hX'
    exact hX'
  have hT' : Tendsto (fun j => (⟨(μ j).map (X j), inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop (@nhds (ProbabilityMeasure ℝ) ProbabilityMeasure.instTopologicalSpace
        (⟨Q, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    simpa [Qp] using hT
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hT'
    (isClosed_Ici (a := B))
  have hQp : ((⟨Q, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Ici B) ≤
      ENNReal.ofReal (η / 2) := hQge
  have hmap : ∀ j : ℕ,
      ((⟨(μ j).map (X j), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Ici B) =
        μ j {ω | B ≤ X j ω} := by
    intro j
    change ((μ j).map (X j)) (Set.Ici B) = μ j {ω | B ≤ X j ω}
    rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable j) measurableSet_Ici]
    rfl
  have hlim_le : atTop.limsup (fun j => μ j {ω | B ≤ X j ω}) ≤ ENNReal.ofReal (η / 2) := by
    calc
      atTop.limsup (fun j => μ j {ω | B ≤ X j ω})
          = atTop.limsup (fun j =>
              ((⟨(μ j).map (X j), inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ)
                (Set.Ici B)) := by
            congr 1
            funext j
            exact (hmap j).symm
      _ ≤ ((⟨Q, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ) (Set.Ici B) := hport
      _ ≤ ENNReal.ofReal (η / 2) := hQp
  have hlim_lt : atTop.limsup (fun j => μ j {ω | B ≤ X j ω}) < ENNReal.ofReal η := by
    have h2 : ENNReal.ofReal (η / 2) < ENNReal.ofReal η := by
      rw [ENNReal.ofReal_lt_ofReal_iff hη]
      linarith
    exact lt_of_le_of_lt hlim_le h2
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun j => μ j {ω | B ≤ X j ω}) :=
    isBoundedUnder_of ⟨1, fun j => by
      rw [← measure_univ (μ := μ j)]
      exact measure_mono (Set.subset_univ _)⟩
  exact ⟨B, (eventually_lt_of_limsup_lt hlim_lt hbdd).mono fun j hj => hj.le⟩


private abbrev largeCycleTimeLaw (q : ℕ) : Measure (Fin q → I × I) :=
  Measure.pi fun _ => (volume : Measure (I × I))

private instance largeCycleTimeLawProbability (q : ℕ) :
    IsProbabilityMeasure (largeCycleTimeLaw q) := by
  unfold largeCycleTimeLaw
  infer_instance

private abbrev largeCycleInput (q : ℕ) : Type :=
  D 1 ℝ × (Fin q → I × I) × (Fin 2 → Fin q → ℝ)

private abbrev largeCycleOutput (q : ℕ) : Type :=
  (Fin q → I × I) × (Fin q → ℝ) × (Fin q → ℝ)

private noncomputable def largeCyclePhi (q : ℕ) (ε : ℝ) :
    largeCycleInput q → largeCycleOutput q := fun x =>
  (x.2.1, (fun i : Fin q => x.2.2 0 i,
    fun i : Fin q => cutoffCode distCost 0 ε x.1
      (min (x.2.1 i).1 (x.2.1 i).2) (max (x.2.1 i).1 (x.2.1 i).2)))

private lemma continuousAt_largeCyclePhi {q : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : largeCycleInput q}
    (hNoEq : ∀ u : I, x.1 u - Function.leftLim x.1 u ≠ ε)
    (hc : ∀ i : Fin q, ContinuousAt x.1 (x.2.1 i).1 ∧ ContinuousAt x.1 (x.2.1 i).2) :
    ContinuousAt (largeCyclePhi q ε) x := by
  have hz : ContinuousAt (fun y : largeCycleInput q => y.2.1) x :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hc0 : ContinuousAt (fun y : largeCycleInput q => fun i : Fin q => y.2.2 0 i) x := by
    apply Continuous.continuousAt
    apply continuous_pi
    intro i
    exact (continuous_apply i).comp
      ((continuous_apply (0 : Fin 2)).comp (continuous_snd.comp continuous_snd))
  have hcut : ContinuousAt (fun y : largeCycleInput q => fun i : Fin q =>
      cutoffCode distCost 0 ε y.1 (min (y.2.1 i).1 (y.2.1 i).2)
        (max (y.2.1 i).1 (y.2.1 i).2)) x := by
    rw [continuousAt_pi]
    intro i
    have hmap : ContinuousAt (fun y : largeCycleInput q =>
        (y.1, (y.2.1 i).1, (y.2.1 i).2)) x := by
      have hcont : Continuous (fun y : largeCycleInput q =>
          (y.1, (y.2.1 i).1, (y.2.1 i).2)) := by fun_prop
      exact hcont.continuousAt
    have hcc := continuousAt_cutoffCode_dist (f := x.1) (s := (x.2.1 i).1)
      (t := (x.2.1 i).2) (hc i).1 (hc i).2 hε hNoEq (0 : ℝ)
    have hcomp := hcc.comp (f := fun y : largeCycleInput q =>
      (y.1, (y.2.1 i).1, (y.2.1 i).2)) (x := x) hmap
    simpa [Function.comp_def] using hcomp
  have hpair : ContinuousAt (fun y : largeCycleInput q =>
      (fun i : Fin q => y.2.2 0 i,
        fun i : Fin q => cutoffCode distCost 0 ε y.1
          (min (y.2.1 i).1 (y.2.1 i).2) (max (y.2.1 i).1 (y.2.1 i).2))) x :=
    hc0.prodMk hcut
  unfold largeCyclePhi
  exact hz.prodMk hpair

private lemma measurable_wordCode_fixed (n : ℕ) (r : ℝ) (k : ℕ → ℕ) (b : Fin 2) :
    Measurable (fun z : I × I => wordCode n r k b z) := by
  classical
  let Φ : ℕ × ℕ → ℝ := fun p =>
    (if b = 0 then wordLoopDist k p.1 p.2 else wordLabelVar k p.1 p.2) / r
  have hΦ : Measurable Φ := measurable_of_countable Φ
  let ψ : I × I → ℕ × ℕ := fun z =>
    (⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊, ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊)
  have hmin : Continuous (fun z : I × I => (min z.1 z.2 : I)) :=
    continuous_fst.min continuous_snd
  have hmax : Continuous (fun z : I × I => (max z.1 z.2 : I)) :=
    continuous_fst.max continuous_snd
  have hψ : Measurable ψ := by
    refine Measurable.prodMk ?_ ?_
    · exact Nat.measurable_floor.comp
        (continuous_const.mul (continuous_subtype_val.comp hmin)).measurable
    · exact Nat.measurable_floor.comp
        (continuous_const.mul (continuous_subtype_val.comp hmax)).measurable
  have hEq : (fun z : I × I => wordCode n r k b z) = Φ ∘ ψ := by
    funext z
    simp [wordCode, ψ, Φ]
  rw [hEq]
  exact hΦ.comp hψ

private lemma measurable_ite_of_countable_set
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [Zero γ]
    {S : Set α} [DecidablePred (· ∈ S)] (hS : S.Countable) (f : α → β → γ)
    (hf : ∀ a ∈ S, Measurable (fun b => f a b)) :
    Measurable (fun x : α × β => if x.1 ∈ S then f x.1 x.2 else 0) := by
  classical
  intro U hU
  let A : Set (α × β) := ⋃ a ∈ S, ({a} ×ˢ ((fun b => f a b) ⁻¹' U))
  have hA : MeasurableSet A := by
    apply MeasurableSet.biUnion hS
    intro a ha
    exact (MeasurableSet.singleton a).prod (hf a ha hU)
  let B : Set (α × β) := (if (0 : γ) ∈ U then Sᶜ else ∅) ×ˢ (univ : Set β)
  have hB : MeasurableSet B := by
    by_cases h0 : (0 : γ) ∈ U
    · simp only [B, ite_eq_left h0]
      exact hS.measurableSet.compl.prod MeasurableSet.univ
    · simp [B, h0]
  have heq : (fun x : α × β => if x.1 ∈ S then f x.1 x.2 else 0) ⁻¹' U = A ∪ B := by
    ext x
    have hmemA : x ∈ A ↔ x.1 ∈ S ∧ f x.1 x.2 ∈ U := by
      simp only [A, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, ha, hxa, hfa⟩
        subst hxa
        exact ⟨ha, hfa⟩
      · rintro ⟨ha, hfa⟩
        exact ⟨x.1, ha, rfl, hfa⟩
    by_cases hx : x.1 ∈ S <;> by_cases h0 : (0 : γ) ∈ U <;>
      simp [B, hmemA, hx, h0]
  rw [heq]
  exact hA.union hB

private lemma measurable_wordPath_and_codes (N : ℕ → ℕ) (r : ℕ → ℝ)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) (q : ℕ) (j : ℕ) :
    Measurable (fun w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I × I) =>
      (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2,
        fun (b : Fin 2) (i : Fin q) => wordCode (N j) (r j) (rotatedWord (m j) w.1) b (w.2 i))) := by
  classical
  have hpath : Measurable (fun w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I × I) =>
      wordPath (N j) (r j) (rotatedWord (m j) w.1)) :=
    (measurable_of_countable (fun ω : (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j)) =>
      wordPath (N j) (r j) (rotatedWord (m j) ω))).comp measurable_fst
  have htimes : Measurable (fun w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I × I) =>
      w.2) := measurable_snd
  have hcode : Measurable (fun w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I × I) =>
      fun (b : Fin 2) (i : Fin q) => wordCode (N j) (r j) (rotatedWord (m j) w.1) b (w.2 i)) := by
    rw [measurable_pi_iff]
    intro b
    rw [measurable_pi_iff]
    intro i
    apply measurable_from_prod_countable_right
    intro x
    exact (measurable_wordCode_fixed (N j) (r j) (rotatedWord (m j) x) b).comp
      ((continuous_apply i).measurable)
  exact hpath.prodMk (htimes.prodMk hcode)

private lemma measurable_cutoffCode_wordPath_zero (n : ℕ) {r : ℝ} (hr : 0 < r)
    (k : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) :
    Measurable (fun z : I × I =>
      cutoffCode distCost 0 ε (wordPath n r k) (min z.1 z.2) (max z.1 z.2)) := by
  classical
  let ψ : I × I → ℕ × ℕ := fun z =>
    (⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊, ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊)
  have hmin : Continuous (fun z : I × I => (min z.1 z.2 : I)) :=
    continuous_fst.min continuous_snd
  have hmax : Continuous (fun z : I × I => (max z.1 z.2 : I)) :=
    continuous_fst.max continuous_snd
  have hψ : Measurable ψ := by
    refine Measurable.prodMk ?_ ?_
    · exact Nat.measurable_floor.comp
        (continuous_const.mul (continuous_subtype_val.comp hmin)).measurable
    · exact Nat.measurable_floor.comp
        (continuous_const.mul (continuous_subtype_val.comp hmax)).measurable
  let Φ : ℕ × ℕ → ℝ := fun p =>
    ∑ i ∈ Finset.range n, if ε < ((k i : ℝ) - 1) / r then
      distCost |(wordResidual k i p.1 : ℝ) / r - (wordResidual k i p.2 : ℝ) / r|
        (((k i : ℝ) - 1) / r) else 0
  have hΦ : Measurable Φ := measurable_of_countable Φ
  have hEq : (fun z : I × I => cutoffCode distCost 0 ε (wordPath n r k)
      (min z.1 z.2) (max z.1 z.2)) = Φ ∘ ψ := by
    funext z
    simp only [Function.comp_apply, Φ, ψ]
    exact cutoffCode_wordPath_zero_eq n hr k hε (min z.1 z.2) (max z.1 z.2)
  rw [hEq]
  exact hΦ.comp hψ

private lemma measurable_wordLargeDist_fixed (n : ℕ) (r ε : ℝ) (k : ℕ → ℕ) :
    Measurable (fun z : I × I => wordLargeDist n r ε k z) := by
  classical
  let ψ : I × I → ℕ × ℕ := fun z =>
    (⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊, ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊)
  have hmin : Continuous (fun z : I × I => (min z.1 z.2 : I)) :=
    continuous_fst.min continuous_snd
  have hmax : Continuous (fun z : I × I => (max z.1 z.2 : I)) :=
    continuous_fst.max continuous_snd
  have hψ : Measurable ψ := by
    refine Measurable.prodMk ?_ ?_
    · exact Nat.measurable_floor.comp
        (continuous_const.mul (continuous_subtype_val.comp hmin)).measurable
    · exact Nat.measurable_floor.comp
        (continuous_const.mul (continuous_subtype_val.comp hmax)).measurable
  let Φ : ℕ × ℕ → ℝ := fun p =>
    (∑ i ∈ Finset.range n, if ε < ((k i : ℝ) - 1) / r then
      distCost (residualGap k p.1 p.2 i) (k i) else 0) / r
  have hΦ : Measurable Φ := measurable_of_countable Φ
  have hEq : (fun z : I × I => wordLargeDist n r ε k z) = Φ ∘ ψ := by
    funext z
    unfold wordLargeDist
    rfl
  rw [hEq]
  exact hΦ.comp hψ

private lemma ae_continuousAt_sampled_times {q : ℕ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q] :
    ∀ᵐ f ∂(Q.prod (largeCycleTimeLaw q)),
      ∀ i : Fin q, ContinuousAt f.1 (f.2 i).1 ∧ ContinuousAt f.1 (f.2 i).2 := by
  classical
  let Big : ℕ → Fin q → Set (D 1 ℝ × (Fin q → I × I)) := fun n i =>
    {f | 1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 i).1) (f.1 (f.2 i).1) ∨
         1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 i).2) (f.1 (f.2 i).2)}
  have hBig_meas : ∀ n i, MeasurableSet (Big n i) := by
    intro n i
    have hzi : Measurable (fun f : D 1 ℝ × (Fin q → I × I) => f.2 i) :=
      ((continuous_apply i : Continuous (fun z : Fin q → I × I => z i)).measurable).comp measurable_snd
    have hleft1 : Measurable (fun f : D 1 ℝ × (Fin q → I × I) =>
        Function.leftLim f.1 (f.2 i).1) :=
      measurable_unitLeftLim.comp (measurable_fst.prodMk hzi.fst)
    have hleft2 : Measurable (fun f : D 1 ℝ × (Fin q → I × I) =>
        Function.leftLim f.1 (f.2 i).2) :=
      measurable_unitLeftLim.comp (measurable_fst.prodMk hzi.snd)
    have heval1 : Measurable (fun f : D 1 ℝ × (Fin q → I × I) => f.1 (f.2 i).1) :=
      measurable_eval₂.comp (measurable_fst.prodMk hzi.fst)
    have heval2 : Measurable (fun f : D 1 ℝ × (Fin q → I × I) => f.1 (f.2 i).2) :=
      measurable_eval₂.comp (measurable_fst.prodMk hzi.snd)
    exact (measurableSet_lt measurable_const (hleft1.dist heval1)).union
      (measurableSet_lt measurable_const (hleft2.dist heval2))
  have hBig_ae : ∀ n i, ∀ᵐ f ∂(Q.prod (largeCycleTimeLaw q)), f ∉ Big n i := by
    intro n i
    apply (Measure.ae_prod_iff_ae_ae (hBig_meas n i).compl).mpr
    refine Eventually.of_forall fun p => ?_
    let J : Set I := {t : I | 1 / ((n : ℝ) + 1) < dist (Function.leftLim p t) (p t)}
    have hJfin : J.Finite := finite_setOf_jump_gt p (by positivity)
    have hJzero : (volume : Measure I) J = 0 := hJfin.measure_zero volume
    have hfstAE : ∀ᵐ z : I × I ∂(volume : Measure (I × I)), z.1 ∉ J := by
      have hmp : MeasurePreserving Prod.fst (volume : Measure (I × I)) (volume : Measure I) :=
        measurePreserving_fst
      exact hmp.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hJzero)
    have hsndAE : ∀ᵐ z : I × I ∂(volume : Measure (I × I)), z.2 ∉ J := by
      have hmp : MeasurePreserving Prod.snd (volume : Measure (I × I)) (volume : Measure I) :=
        measurePreserving_snd
      exact hmp.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hJzero)
    have hzAE : ∀ᵐ z : I × I ∂(volume : Measure (I × I)), z.1 ∉ J ∧ z.2 ∉ J :=
      hfstAE.and hsndAE
    have hqAE := (measurePreserving_eval
      (fun _ : Fin q => (volume : Measure (I × I))) i).quasiMeasurePreserving.ae hzAE
    filter_upwards [hqAE] with z hz
    simpa [Big, J] using hz
  have hBig : ∀ᵐ f ∂(Q.prod (largeCycleTimeLaw q)), ∀ n i, f ∉ Big n i := by
    have hAll := ae_all_iff.mpr (fun ni : ℕ × Fin q => hBig_ae ni.1 ni.2)
    filter_upwards [hAll] with f hf n i
    exact hf (n, i)
  filter_upwards [hBig] with f hBig
  intro i
  constructor
  · apply continuousAt_of_leftLim_eq
    by_contra hne
    have hpos : 0 < dist (Function.leftLim f.1 (f.2 i).1) (f.1 (f.2 i).1) :=
      dist_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt ((dist (Function.leftLim f.1 (f.2 i).1) (f.1 (f.2 i).1))⁻¹)
    have hden : (dist (Function.leftLim f.1 (f.2 i).1) (f.1 (f.2 i).1))⁻¹ < (n + 1 : ℝ) :=
      hn.trans (by norm_num)
    have hlt : 1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 i).1) (f.1 (f.2 i).1) := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hden hpos
      field_simp at hmul ⊢
      nlinarith
    exact hBig n i (Or.inl hlt)
  · apply continuousAt_of_leftLim_eq
    by_contra hne
    have hpos : 0 < dist (Function.leftLim f.1 (f.2 i).2) (f.1 (f.2 i).2) :=
      dist_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt ((dist (Function.leftLim f.1 (f.2 i).2) (f.1 (f.2 i).2))⁻¹)
    have hden : (dist (Function.leftLim f.1 (f.2 i).2) (f.1 (f.2 i).2))⁻¹ < (n + 1 : ℝ) :=
      hn.trans (by norm_num)
    have hlt : 1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 i).2) (f.1 (f.2 i).2) := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hden hpos
      field_simp at hmul ⊢
      nlinarith
    exact hBig n i (Or.inr hlt)


private abbrev largeCycleWord (N : ℕ → ℕ) (j : ℕ) :=
  (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))

private abbrev largeCycleSource (N : ℕ → ℕ) (q : ℕ) (j : ℕ) :=
  largeCycleWord N j × (Fin q → I × I)

private lemma largeJumpCount_wordPath_eq_card (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    largeJumpCount ε (wordPath n r k) =
      (((Finset.range n).filter (fun i => ε < ((k i : ℝ) - 1) / r)).card : ℝ) := by
  rw [largeJumpCount_wordPath n hr k hε]
  have hsel : (∑ i ∈ Finset.range n, if (ε < ((k i : ℝ) - 1) / r) then (1 : ℝ) else 0) =
      (((Finset.range n).filter (fun i => ε < ((k i : ℝ) - 1) / r)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  exact hsel

private lemma measurable_largeCycleReference (N : ℕ → ℕ) (r : ℕ → ℝ)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {q : ℕ} {ε : ℝ}
    (hrpos : ∀ j, 0 < r j) (hε : 0 < ε) (j : ℕ) :
    Measurable (fun w : largeCycleSource N q j =>
      (w.2, (fun i : Fin q => wordCode (N j) (r j) (rotatedWord (m j) w.1) 0 (w.2 i),
        fun i : Fin q => cutoffCode distCost 0 ε (wordPath (N j) (r j) (rotatedWord (m j) w.1))
          (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2)))) := by
  classical
  have htimes : Measurable (fun w : largeCycleSource N q j => w.2) := measurable_snd
  have hcode : Measurable (fun w : largeCycleSource N q j =>
      fun i : Fin q => wordCode (N j) (r j) (rotatedWord (m j) w.1) 0 (w.2 i)) := by
    rw [measurable_pi_iff]
    intro i
    apply measurable_from_prod_countable_right
    intro x
    exact (measurable_wordCode_fixed (N j) (r j) (rotatedWord (m j) x) 0).comp
      ((continuous_apply i).measurable)
  have hcut : Measurable (fun w : largeCycleSource N q j =>
      fun i : Fin q => cutoffCode distCost 0 ε (wordPath (N j) (r j) (rotatedWord (m j) w.1))
        (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2)) := by
    rw [measurable_pi_iff]
    intro i
    apply measurable_from_prod_countable_right
    intro x
    exact (measurable_cutoffCode_wordPath_zero (N j) (hrpos j) (rotatedWord (m j) x) hε).comp
      ((continuous_apply i).measurable)
  exact htimes.prodMk (hcode.prodMk hcut)

private lemma measurable_largeCycleWordDist (N : ℕ → ℕ) (r : ℕ → ℝ)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {q : ℕ} (ε : ℝ) (j : ℕ) :
    Measurable (fun w : largeCycleSource N q j =>
      (w.2, (fun i : Fin q => wordCode (N j) (r j) (rotatedWord (m j) w.1) 0 (w.2 i),
        fun i : Fin q => wordLargeDist (N j) (r j) ε (rotatedWord (m j) w.1) (w.2 i)))) := by
  classical
  have htimes : Measurable (fun w : largeCycleSource N q j => w.2) := measurable_snd
  have hcode : Measurable (fun w : largeCycleSource N q j =>
      fun i : Fin q => wordCode (N j) (r j) (rotatedWord (m j) w.1) 0 (w.2 i)) := by
    rw [measurable_pi_iff]
    intro i
    apply measurable_from_prod_countable_right
    intro x
    exact (measurable_wordCode_fixed (N j) (r j) (rotatedWord (m j) x) 0).comp
      ((continuous_apply i).measurable)
  have hdist : Measurable (fun w : largeCycleSource N q j =>
      fun i : Fin q => wordLargeDist (N j) (r j) ε (rotatedWord (m j) w.1) (w.2 i)) := by
    rw [measurable_pi_iff]
    intro i
    apply measurable_from_prod_countable_right
    intro x
    exact (measurable_wordLargeDist_fixed (N j) (r j) ε (rotatedWord (m j) x)).comp
      ((continuous_apply i).measurable)
  exact htimes.prodMk (hcode.prodMk hdist)

private lemma dist_largeCycleReference_wordDist_le (N : ℕ → ℕ) (r : ℕ → ℝ)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {q : ℕ} {ε : ℝ}
    (j : ℕ) (hr : 0 < r j) (hε : 0 < ε) (w : largeCycleSource N q j) :
    dist
      (w.2, (fun i : Fin q => wordCode (N j) (r j) (rotatedWord (m j) w.1) 0 (w.2 i),
        fun i : Fin q => wordLargeDist (N j) (r j) ε (rotatedWord (m j) w.1) (w.2 i)))
      (w.2, (fun i : Fin q => wordCode (N j) (r j) (rotatedWord (m j) w.1) 0 (w.2 i),
        fun i : Fin q => cutoffCode distCost 0 ε (wordPath (N j) (r j) (rotatedWord (m j) w.1))
          (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2))) ≤
      largeJumpCount ε (wordPath (N j) (r j) (rotatedWord (m j) w.1)) / r j := by
  classical
  let b : Fin q → ℝ := fun i => wordLargeDist (N j) (r j) ε (rotatedWord (m j) w.1) (w.2 i)
  let c : Fin q → ℝ := fun i => cutoffCode distCost 0 ε (wordPath (N j) (r j) (rotatedWord (m j) w.1))
      (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2)
  let a : Fin q → ℝ := fun i => wordCode (N j) (r j) (rotatedWord (m j) w.1) 0 (w.2 i)
  have hdist : dist (w.2, (a, b)) (w.2, (a, c)) = dist b c := by
    simp only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  have hcard := largeJumpCount_wordPath_eq_card (N j) hr (rotatedWord (m j) w.1) hε
  have hnonneg : 0 ≤ largeJumpCount ε (wordPath (N j) (r j) (rotatedWord (m j) w.1)) / r j := by
    rw [hcard]
    positivity
  change dist (w.2, (a, b)) (w.2, (a, c)) ≤ _
  rw [hdist]
  apply (dist_pi_le_iff hnonneg).2
  intro i
  rw [Real.dist_eq]
  have hle := abs_wordLargeDist_sub_cutoffCode_le (N j) hr (rotatedWord (m j) w.1) hε (w.2 i)
  rw [hcard]
  simpa [b, c] using hle

variable {N : ℕ → ℕ} {r : ℕ → ℝ} {ν : ∀ j, Measure (Fin (N j) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)]

/-- In the setting of `tendstoInDistribution_wordCode`, the distances at independent uniform times converge jointly with
the contributions of the cycles larger than a level `ε` that is not the size of a jump of the limit. -/
theorem tendstoInDistribution_wordLargeDist (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hdeg : ∀ j, ∀ᵐ x ∂ν j, ∀ i, x i ≤ 1 ∨ d j ≤ x i)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q)
    {ε : ℝ} (hε : 0 < ε) (hεQ : ∀ᵐ f : D 1 ℝ ∂Q, ∀ u : I, f u - Function.leftLim f u ≠ ε) (q : ℕ) :
    TendstoInDistribution
      (fun j (w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I × I)) =>
        (w.2, (fun i : Fin q => wordCode (N j) (r j) (rotatedWord (m j) w.1) 0 (w.2 i)),
          fun i : Fin q => wordLargeDist (N j) (r j) ε (rotatedWord (m j) w.1) (w.2 i))) atTop
      (fun w : D 1 ℝ × (Fin q → I × I) =>
        (w.2, (fun i : Fin q => pathCode w.1 0 (w.2 i)),
          fun i : Fin q => cutoffCode distCost 0 ε w.1 (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2)))
      (fun j => (arrangedLaw (ν j)).prod (Measure.pi fun _ => volume)) (Q.prod (Measure.pi fun _ => volume)) := by
  classical
  let r' : ℕ → ℝ := fun j => max (r j) 1
  have hr'tend : Tendsto r' atTop atTop :=
    tendsto_atTop_mono (fun j => le_max_left _ _) hr
  have hr'pos : ∀ j, 0 < r' j := fun j =>
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have heqr : ∀ᶠ j in atTop, r' j = r j := by
    filter_upwards [hr.eventually (eventually_ge_atTop (1 : ℝ))] with j hj
    exact max_eq_left hj
  have hbdd' : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r' j) ω u|} ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨A, hA⟩ := hbdd η hη
    refine ⟨A, ?_⟩
    filter_upwards [hA, heqr] with j hj hjr
    rwa [hjr]
  have hpath' : TendstoInDistribution
      (fun j ω => wordPath (N j) (r' j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q := by
    refine ⟨fun j => (measurable_of_countable _).aemeasurable, hpath.aemeasurable_limit, ?_⟩
    refine hpath.tendsto.congr' ?_
    filter_upwards [heqr] with j hj
    apply Subtype.ext
    simp [hj]
  let μ : ∀ j, Measure (largeCycleSource N q j) := fun j =>
    (arrangedLaw (ν j)).prod (largeCycleTimeLaw q)
  let Q' : Measure (D 1 ℝ × (Fin q → I × I)) := Q.prod (largeCycleTimeLaw q)
  let C : ∀ j, largeCycleWord N j → ℝ := fun j ω =>
    largeJumpCount ε (wordPath (N j) (r' j) (rotatedWord (m j) ω))
  have hHcont : ∀ᵐ f ∂Q, ContinuousAt (largeJumpCount ε) f := by
    filter_upwards [hεQ] with f hf
    exact continuousAt_largeJumpCount hε hf
  have hCdist : TendstoInDistribution C atTop (fun f => largeJumpCount ε f)
      (fun j => arrangedLaw (ν j)) Q := by
    refine ⟨fun j => (measurable_of_countable (C j)).aemeasurable,
      BGW.Probability.aemeasurable_of_ae_continuousAt hHcont, ?_⟩
    let Xj : ∀ j, largeCycleWord N j → D 1 ℝ := fun j ω =>
      wordPath (N j) (r' j) (rotatedWord (m j) ω)
    let P : ℕ → ProbabilityMeasure (D 1 ℝ) := fun j =>
      ⟨(arrangedLaw (ν j)).map (Xj j), inferInstance⟩
    let Qp : ProbabilityMeasure (D 1 ℝ) := ⟨Q, inferInstance⟩
    have hP : Tendsto P atTop
        (@nhds (ProbabilityMeasure (D 1 ℝ)) ProbabilityMeasure.instTopologicalSpace Qp) := by
      have hX := hpath'.tendsto
      have hQt : (⟨Measure.map (fun f : D 1 ℝ => f) Q, inferInstance⟩ :
          ProbabilityMeasure (D 1 ℝ)) = Qp := by
        apply Subtype.ext
        simp [Qp]
      rw [hQt] at hX
      exact hX
    have hCmeasUnderP : ∀ j, AEMeasurable (largeJumpCount ε) (P j) := fun j =>
      aemeasurable_of_map_countable_source (arrangedLaw (ν j)) (Xj j) (largeJumpCount ε)
    have hmapC := BGW.Probability.tendsto_map_of_ae_continuousAt hP hCmeasUnderP hHcont
    have hdom : ∀ j, (P j).map (largeJumpCount ε) =
        (⟨(arrangedLaw (ν j)).map (C j), inferInstance⟩ : ProbabilityMeasure ℝ) := by
      intro j
      apply Subtype.ext
      change ((arrangedLaw (ν j)).map (Xj j)).map (largeJumpCount ε) =
        (arrangedLaw (ν j)).map (C j)
      rw [AEMeasurable.map_map_of_aemeasurable
        (μ := arrangedLaw (ν j)) (f := Xj j) (g := largeJumpCount ε)
        (hCmeasUnderP j) (measurable_of_countable (Xj j)).aemeasurable]
      rfl
    have htgt : Qp.map (largeJumpCount ε) =
        (⟨Q.map (fun f => largeJumpCount ε f), inferInstance⟩ : ProbabilityMeasure ℝ) := by
      apply Subtype.ext
      rfl
    have hmapC' := hmapC.congr' (Eventually.of_forall fun j => hdom j)
    rw [htgt] at hmapC'
    exact hmapC'
  have hCdist' : TendstoInDistribution C atTop (fun x : ℝ => x)
      (fun j => arrangedLaw (ν j)) (Q.map (largeJumpCount ε)) := by
    refine ⟨hCdist.forall_aemeasurable, aemeasurable_id, ?_⟩
    simpa [Measure.map_id] using hCdist.tendsto
  have hcount_div : ∀ δ > 0, ∀ η > 0, ∀ᶠ j in atTop,
      (μ j).real {w : largeCycleSource N q j |
        δ < C j w.1 / r' j} ≤ η := by
    intro δ hδ η hη
    have hη2 : 0 < η / 2 := half_pos hη
    obtain ⟨B, hB⟩ := exists_eventually_measure_ge_le hCdist' (η / 2) hη2
    let B' : ℝ := max B 1
    have hB'pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hB'bound : ∀ᶠ j in atTop,
        arrangedLaw (ν j) {ω | B' ≤ C j ω} ≤ ENNReal.ofReal (η / 2) := by
      filter_upwards [hB] with j hj
      calc
        arrangedLaw (ν j) {ω | B' ≤ C j ω}
            ≤ arrangedLaw (ν j) {ω | B ≤ C j ω} :=
              measure_mono fun ω hω => by
                show B ≤ C j ω
                exact le_trans (le_max_left B 1) hω
        _ ≤ ENNReal.ofReal (η / 2) := hj
    filter_upwards [hr'tend.eventually (eventually_gt_atTop (B' / δ)), hB'bound]
      with j hrj hbj
    have hrposj : 0 < r' j := lt_trans (div_pos hB'pos hδ) hrj
    let S : Set (largeCycleWord N j) := {ω | B' ≤ C j ω}
    have hSmeas : MeasurableSet S :=
      measurableSet_le measurable_const ((measurable_of_countable (C j)))
    have hsub : {w : largeCycleSource N q j | δ < C j w.1 / r' j} ⊆
        Prod.fst ⁻¹' S := by
      intro w hw
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S] at hw ⊢
      by_contra hlt
      have hClt : C j w.1 < B' := lt_of_not_ge hlt
      have h1 : C j w.1 / r' j < B' / r' j := div_lt_div_of_pos_right hClt hrposj
      have h2 : B' / r' j < δ := by
        rw [div_lt_iff₀ hrposj]
        have htmp := (div_lt_iff₀ hδ).mp hrj
        nlinarith
      linarith
    have hprod : (μ j) (Prod.fst ⁻¹' S) = (arrangedLaw (ν j)) S := by
      calc
        (μ j) (Prod.fst ⁻¹' S) = (Measure.map Prod.fst (μ j)) S :=
          (Measure.map_apply measurable_fst hSmeas).symm
        _ = (arrangedLaw (ν j)) S := by
          simp [μ, Measure.map_fst_prod]
    calc
      (μ j).real {w : largeCycleSource N q j | δ < C j w.1 / r' j}
          ≤ (μ j).real (Prod.fst ⁻¹' S) := measureReal_mono hsub
      _ = (arrangedLaw (ν j)).real S := by
            rw [Measure.real, Measure.real, hprod]
      _ ≤ η / 2 := by
            have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbj
            simpa [Measure.real, ENNReal.toReal_ofReal hη2.le] using hto
      _ ≤ η := by linarith
  let X : ∀ j, largeCycleSource N q j → largeCycleInput q := fun j w =>
    (wordPath (N j) (r' j) (rotatedWord (m j) w.1), w.2,
      fun (b : Fin 2) (i : Fin q) => wordCode (N j) (r' j) (rotatedWord (m j) w.1) b (w.2 i))
  let Xlim : D 1 ℝ × (Fin q → I × I) → largeCycleInput q := fun y =>
    (y.1, y.2, fun (b : Fin 2) (i : Fin q) => pathCode y.1 b (y.2 i))
  have hword : TendstoInDistribution X atTop Xlim μ Q' := by
    simpa [μ, Q', X, Xlim, largeCycleTimeLaw, largeCycleSource, largeCycleWord,
      largeCycleInput] using
      (tendstoInDistribution_wordCode (N := N) (r := r') (ν := ν)
        hr'tend hsum hbdd' hd hdeg m hjump hpath' q)
  let Plim : ProbabilityMeasure (largeCycleInput q) := ⟨Q'.map Xlim, inferInstance⟩
  have hXlim_ae : AEMeasurable Xlim Q' := hword.aemeasurable_limit
  have hNoEq : ∀ᵐ y ∂Q', ∀ u : I, y.1 u - Function.leftLim y.1 u ≠ ε := by
    have hmp := measurePreserving_fst (μ := Q) (ν := largeCycleTimeLaw q)
    exact hmp.quasiMeasurePreserving.ae hεQ
  have hTimes := ae_continuousAt_sampled_times (q := q) (Q := Q)
  have hPhi_cont_pull : ∀ᵐ y ∂Q', ContinuousAt (largeCyclePhi q ε) (Xlim y) := by
    filter_upwards [hNoEq, hTimes] with y hy hyt
    exact continuousAt_largeCyclePhi hε hy hyt
  have hPhi_cont_Pl : ∀ᵐ x ∂(Plim : Measure (largeCycleInput q)),
      ContinuousAt (largeCyclePhi q ε) x := by
    have hcontSet : MeasurableSet
        {x : largeCycleInput q | ContinuousAt (largeCyclePhi q ε) x} :=
      (IsGδ.setOfPred_continuousAt (largeCyclePhi q ε)).measurableSet
    have h := (ae_map_iff hXlim_ae hcontSet).mpr hPhi_cont_pull
    simpa [Plim] using h
  have hPhi_meas_push : ∀ j, AEMeasurable (largeCyclePhi q ε) ((μ j).map (X j)) := by
    intro j
    let Xj_word : largeCycleWord N j → D 1 ℝ := fun ω =>
      wordPath (N j) (r' j) (rotatedWord (m j) ω)
    let Srange : Set (D 1 ℝ) := Set.range Xj_word
    have hSrange_count : Srange.Countable := Set.countable_range Xj_word
    have hfib : ∀ p ∈ Srange,
        Measurable (fun r0 : (Fin q → I × I) × (Fin 2 → Fin q → ℝ) =>
          largeCyclePhi q ε (p, r0)) := by
      rintro p ⟨ω, rfl⟩
      have hz : Measurable (fun r0 : (Fin q → I × I) × (Fin 2 → Fin q → ℝ) => r0.1) :=
        measurable_fst
      have hc0 : Measurable (fun r0 : (Fin q → I × I) × (Fin 2 → Fin q → ℝ) =>
          fun i : Fin q => r0.2 0 i) := by
        apply Continuous.measurable
        apply continuous_pi
        intro i
        exact (continuous_apply i).comp
          ((continuous_apply (0 : Fin 2)).comp continuous_snd)
      have hcut : Measurable (fun r0 : (Fin q → I × I) × (Fin 2 → Fin q → ℝ) =>
          fun i : Fin q => cutoffCode distCost 0 ε (Xj_word ω)
            (min (r0.1 i).1 (r0.1 i).2) (max (r0.1 i).1 (r0.1 i).2)) := by
        rw [measurable_pi_iff]
        intro i
        exact (measurable_cutoffCode_wordPath_zero (N j) (hr'pos j) (rotatedWord (m j) ω) hε).comp
          ((continuous_apply i : Continuous (fun z : Fin q → I × I => z i)).measurable.comp measurable_fst)
      have hpair := hz.prodMk (hc0.prodMk hcut)
      unfold largeCyclePhi
      simpa [Xj_word] using hpair
    let Gext : largeCycleInput q → largeCycleOutput q := fun y =>
      if y.1 ∈ Srange then largeCyclePhi q ε y else 0
    have hGext_meas : Measurable Gext := by
      have h := measurable_ite_of_countable_set (S := Srange) hSrange_count
        (f := fun (p : D 1 ℝ) (r0 : (Fin q → I × I) × (Fin 2 → Fin q → ℝ)) =>
          largeCyclePhi q ε (p, r0))
        (by intro p hp; simpa using hfib p hp)
      simpa [Gext] using h
    have hXj_meas : Measurable (X j) := by
      simpa [X, largeCycleSource, largeCycleWord] using measurable_wordPath_and_codes N r' m q j
    have hSprod_meas : MeasurableSet
        (Srange ×ˢ (Set.univ : Set ((Fin q → I × I) × (Fin 2 → Fin q → ℝ)))) :=
      hSrange_count.measurableSet.prod MeasurableSet.univ
    have hnull : ((μ j).map (X j))
        (Srange ×ˢ (Set.univ : Set ((Fin q → I × I) × (Fin 2 → Fin q → ℝ))))ᶜ = 0 := by
      rw [Measure.map_apply hXj_meas hSprod_meas.compl]
      have hempty : (X j) ⁻¹' (Srange ×ˢ
          (Set.univ : Set ((Fin q → I × I) × (Fin 2 → Fin q → ℝ))))ᶜ = ∅ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true,
          Set.mem_empty_iff_false]
        constructor
        · intro h
          exact h ⟨w.1, rfl⟩
        · intro h
          exact False.elim h
      rw [hempty, measure_empty]
    have hGext_ae : largeCyclePhi q ε =ᵐ[(μ j).map (X j)] Gext := by
      have hTae : (Srange ×ˢ (Set.univ : Set ((Fin q → I × I) × (Fin 2 → Fin q → ℝ))))
          ∈ ae ((μ j).map (X j)) := mem_ae_iff.mpr hnull
      filter_upwards [hTae] with y hy
      have hy1 : y.1 ∈ Srange := hy.1
      simp [Gext, hy1]
    exact (hGext_meas.aemeasurable).congr hGext_ae.symm
  have hHmap := BGW.Probability.tendsto_map_of_ae_continuousAt
    (P := fun j => (⟨(μ j).map (X j), inferInstance⟩ : ProbabilityMeasure (largeCycleInput q)))
    (Q := Plim) (hword.tendsto) hPhi_meas_push hPhi_cont_Pl
  let H : ∀ j, largeCycleSource N q j → largeCycleOutput q := fun j w =>
    largeCyclePhi q ε (X j w)
  let Hlim : D 1 ℝ × (Fin q → I × I) → largeCycleOutput q := fun y =>
    largeCyclePhi q ε (Xlim y)
  have hHdom : ∀ j, ProbabilityMeasure.map
      (⟨(μ j).map (X j), inferInstance⟩ : ProbabilityMeasure (largeCycleInput q))
      (largeCyclePhi q ε) =
      (⟨(μ j).map (H j), inferInstance⟩ : ProbabilityMeasure (largeCycleOutput q)) := by
    intro j
    apply Subtype.ext
    change ((μ j).map (X j)).map (largeCyclePhi q ε) = (μ j).map (H j)
    rw [AEMeasurable.map_map_of_aemeasurable
      (μ := μ j) (f := X j) (g := largeCyclePhi q ε)
      (hPhi_meas_push j) (hword.forall_aemeasurable j)]
    rfl
  have hHtgt : ProbabilityMeasure.map Plim (largeCyclePhi q ε) =
      (⟨Q'.map Hlim, inferInstance⟩ : ProbabilityMeasure (largeCycleOutput q)) := by
    apply Subtype.ext
    change (Q'.map Xlim).map (largeCyclePhi q ε) = Q'.map Hlim
    rw [AEMeasurable.map_map_of_aemeasurable
      (μ := Q') (f := Xlim) (g := largeCyclePhi q ε)
      (BGW.Probability.aemeasurable_of_ae_continuousAt hPhi_cont_Pl) hXlim_ae]
    rfl
  have H_j_meas : ∀ j, Measurable (H j) := by
    intro j
    simpa [H, X, largeCyclePhi, largeCycleSource, largeCycleWord] using
      measurable_largeCycleReference N r' m hr'pos hε j
  have hHdist : TendstoInDistribution H atTop Hlim μ Q' := by
    refine ⟨fun j => (H_j_meas j).aemeasurable, ?_, ?_⟩
    · have hPhi_ae : AEMeasurable (largeCyclePhi q ε) (Q'.map Xlim) :=
        BGW.Probability.aemeasurable_of_ae_continuousAt hPhi_cont_Pl
      simpa [Hlim, Function.comp_def] using hPhi_ae.comp_aemeasurable hXlim_ae
    · have hmapH := hHmap.congr' (Eventually.of_forall fun j => hHdom j)
      rw [hHtgt] at hmapH
      exact hmapH
  let F : ∀ j, largeCycleSource N q j → largeCycleOutput q := fun j w =>
    (w.2, (fun i : Fin q => wordCode (N j) (r' j) (rotatedWord (m j) w.1) 0 (w.2 i),
      fun i : Fin q => wordLargeDist (N j) (r' j) ε (rotatedWord (m j) w.1) (w.2 i)))
  have F_j_meas : ∀ j, Measurable (F j) := by
    intro j
    simpa [F, largeCycleSource, largeCycleWord] using
      measurable_largeCycleWordDist N r' m (q := q) ε j
  have hF_closeness : ∀ δ > 0, Tendsto
      (fun j => (μ j).real {w : largeCycleSource N q j | δ < dist (F j w) (H j w)})
      atTop (𝓝 0) := by
    intro δ hδ
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hcount_div δ hδ (η / 2) (half_pos hη)] with j hj
    have hsub : {w : largeCycleSource N q j | δ < dist (F j w) (H j w)} ⊆
        {w : largeCycleSource N q j | δ < C j w.1 / r' j} := by
      intro w hw
      have hFH : dist (F j w) (H j w) = dist
          (w.2, (fun i : Fin q => wordCode (N j) (r' j) (rotatedWord (m j) w.1) 0 (w.2 i),
            fun i : Fin q => wordLargeDist (N j) (r' j) ε (rotatedWord (m j) w.1) (w.2 i)))
          (w.2, (fun i : Fin q => wordCode (N j) (r' j) (rotatedWord (m j) w.1) 0 (w.2 i),
            fun i : Fin q => cutoffCode distCost 0 ε
              (wordPath (N j) (r' j) (rotatedWord (m j) w.1))
              (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2))) := by
        simp [F, H, X, largeCyclePhi]
      have hle := dist_largeCycleReference_wordDist_le N r' m j (hr'pos j) hε w
      rw [← hFH] at hle
      exact lt_of_lt_of_le hw hle
    have hmono : (μ j).real {w : largeCycleSource N q j | δ < dist (F j w) (H j w)} ≤
        (μ j).real {w : largeCycleSource N q j | δ < C j w.1 / r' j} :=
      measureReal_mono (μ := μ j) hsub (measure_ne_top (μ j) _)
    have hnonneg : 0 ≤ (μ j).real {w : largeCycleSource N q j | δ < dist (F j w) (H j w)} :=
      measureReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact lt_of_le_of_lt (hmono.trans hj) (by linarith)
  let νout : ProbabilityMeasure (largeCycleOutput q) := ⟨Q'.map Hlim, inferInstance⟩
  have hF_law := BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (μ := fun j => (⟨μ j, inferInstance⟩ : ProbabilityMeasure (largeCycleSource N q j)))
    (F := F) (G := H) (ν := νout)
    (fun j => F_j_meas j) (fun j => H_j_meas j)
    (by intro δ hδ; exact hF_closeness δ hδ)
    (by simpa [νout, ProbabilityMeasure.map] using hHdist.tendsto)
  have hFdist : TendstoInDistribution F atTop Hlim μ Q' := by
    refine ⟨fun j => (F_j_meas j).aemeasurable, hHdist.aemeasurable_limit, ?_⟩
    simpa [νout, ProbabilityMeasure.map] using hF_law
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact (measurable_largeCycleWordDist N r m (q := q) ε j).aemeasurable
  · simpa [Hlim, largeCyclePhi, Xlim] using hHdist.aemeasurable_limit
  · refine hFdist.tendsto.congr' ?_
    filter_upwards [heqr] with j hj
    apply Subtype.ext
    have hfun : F j = (fun w : largeCycleSource N q j =>
        (w.2, (fun i : Fin q => wordCode (N j) (r j) (rotatedWord (m j) w.1) 0 (w.2 i),
          fun i : Fin q => wordLargeDist (N j) (r j) ε (rotatedWord (m j) w.1) (w.2 i)))) := by
      funext w
      simp [F, hj]
    rw [hfun]

end LevyMaps
