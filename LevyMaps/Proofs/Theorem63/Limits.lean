module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Proofs.Theorem63.Diagonal
public import LevyMaps.Proofs.Theorem63.MapAndLooptree
public import LevyMaps.Proofs.Theorem23.JointLimits
public import LevyMaps.Proofs.Theorem23.ChainDistance
public import LevyMaps.Statements.LooptreeGeometry
public import LevyMaps.Proofs.Theorem11.Excursion
public import BGW.Looptrees.ExcursionGH
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Limits of Lévy maps when the process varies
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

/-! ### Auxiliary facts for uniqueness -/

private instance uniqueness_volumeOpenPos : Measure.IsOpenPosMeasure (volume : Measure I) := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨x, hxU⟩ := hne
  rw [Metric.isOpen_iff] at hU
  obtain ⟨r, hr, hball⟩ := hU x hxU
  let a : I := ⟨max 0 ((x : ℝ) - r / 2),
    le_max_left _ _,
    max_le (by norm_num) (by linarith [(x : I).2.2, hr])⟩
  let b : I := ⟨min 1 ((x : ℝ) + r / 2),
    by
      rw [min_def]
      split_ifs with h
      · norm_num
      · linarith [(x : I).2.1, hr],
    min_le_left _ _⟩
  have hab : a < b := by
    change max 0 ((x : ℝ) - r / 2) < min 1 ((x : ℝ) + r / 2)
    apply lt_min
    · apply max_lt
      · norm_num
      · linarith [(x : I).2.2, hr]
    · apply max_lt
      · linarith [(x : I).2.1, hr]
      · linarith
  have hsub : Set.Ico a b ⊆ U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor
    · have hy1 : (a : ℝ) ≤ (y : ℝ) := hy.1
      have ha1 : (x : ℝ) - r / 2 ≤ (a : ℝ) := le_max_right _ _
      linarith
    · have hy2 : (y : ℝ) < (b : ℝ) := hy.2
      have hb2 : (b : ℝ) ≤ (x : ℝ) + r / 2 := min_le_right _ _
      linarith
  have hpos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (by exact_mod_cast hab)
  have hvol : volume (Set.Ico a b) = ENNReal.ofReal ((b : ℝ) - (a : ℝ)) :=
    unitInterval.volume_Ico a b
  have hle : volume (Set.Ico a b) ≤ volume U := measure_mono hsub
  rw [hvol] at hle
  exact ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos) hle)

private lemma uniqueness_continuousMap_measurableSpace_eq_iSup_comap_eval_of_dense
    {K : Type*} [MetricSpace K] [SecondCountableTopology K] [LocallyCompactSpace K]
    (S : Set K) (hS : Dense S) :
    (inferInstance : MeasurableSpace C(K, ℝ)) =
      ⨆ y : S, (borel ℝ).comap (fun f : C(K, ℝ) => f (y : K)) := by
  apply le_antisymm
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun x => ?_
    change (borel ℝ).comap (fun f : C(K, ℝ) => f x) ≤
      ⨆ y : S, (borel ℝ).comap (fun f : C(K, ℝ) => f (y : K))
    have hseq : ∃ y : ℕ → S, Tendsto (fun n : ℕ => (y n : K)) atTop (𝓝 x) := by
      have hx : x ∈ closure S := hS x
      have hex : ∀ n : ℕ, ∃ y ∈ S, dist y x < (1 : ℝ) / ((n : ℝ) + 1) := by
        intro n
        obtain ⟨y, hyS, hdist⟩ :=
          Metric.mem_closure_iff.mp hx ((1 : ℝ) / ((n : ℝ) + 1))
            (one_div_pos.mpr (by positivity))
        exact ⟨y, hyS, by rwa [dist_comm]⟩
      choose y hy hdist using hex
      refine ⟨fun n => ⟨y n, hy n⟩, ?_⟩
      have hbound : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hzero : Tendsto (fun n : ℕ => dist (y n) x) atTop (𝓝 0) :=
        squeeze_zero (fun n => dist_nonneg) (fun n => (hdist n).le) hbound
      exact tendsto_iff_dist_tendsto_zero.mpr hzero
    obtain ⟨y, hy⟩ := hseq
    let fn : ℕ → C(K, ℝ) → ℝ := fun n f => f ((y n : S) : K)
    let gg : C(K, ℝ) → ℝ := fun f => f x
    have hmeas_n : ∀ n, Measurable[⨆ z : S, (borel ℝ).comap (fun f : C(K, ℝ) => f (z : K)),
        borel ℝ] (fn n) := by
      intro n
      rw [measurable_iff_comap_le]
      exact le_iSup (fun z : S => (borel ℝ).comap (fun f : C(K, ℝ) => f (z : K))) (y n)
    have hlim : Tendsto fn atTop (𝓝 gg) := by
      rw [tendsto_pi_nhds]
      intro f
      exact (f.continuous.tendsto x).comp hy
    have hmeas_gg : Measurable[⨆ z : S, (borel ℝ).comap (fun f : C(K, ℝ) => f (z : K)),
        borel ℝ] gg :=
      @measurable_of_tendsto_metrizable (C(K, ℝ)) ℝ
        (⨆ z : S, (borel ℝ).comap (fun f : C(K, ℝ) => f (z : K)))
        _ _ _ _ fn gg hmeas_n hlim
    exact hmeas_gg.comap_le
  · refine iSup_le fun y => ?_
    exact (continuous_eval_const (y : K)).measurable.comap_le

private abbrev uniquenessCyl (S : Set (I × I)) : Set (Set MapCode) :=
  { s | ∃ (F : Finset (I × I)), (F : Set (I × I)) ⊆ S ∧
      ∃ (A : Set (D 1 ℝ × C(I, ℝ))) (B : I × I → Set ℝ),
        MeasurableSet A ∧ (∀ y ∈ F, MeasurableSet (B y)) ∧
        s = { p : MapCode | p.1 ∈ A ∧ ∀ y ∈ F, p.2 y ∈ B y } }

private lemma uniqueness_isPiSystem_cyl (S : Set (I × I)) :
    IsPiSystem (uniquenessCyl S) := by
  classical
  rintro s1 ⟨F1, hF1, A1, B1, hA1, hB1, rfl⟩ s2 ⟨F2, hF2, A2, B2, hA2, hB2, rfl⟩ _
  let F := F1 ∪ F2
  let B : I × I → Set ℝ := fun y =>
    (if y ∈ F1 then B1 y else Set.univ) ∩ (if y ∈ F2 then B2 y else Set.univ)
  have hF : (F : Set (I × I)) ⊆ S := by
    intro y hy
    rcases Finset.mem_union.mp (by simpa [F] using hy) with h1 | h2
    · exact hF1 h1
    · exact hF2 h2
  have hB : ∀ y ∈ F, MeasurableSet (B y) := by
    intro y hy
    have hy' : y ∈ F1 ∨ y ∈ F2 := Finset.mem_union.mp (by simpa [F] using hy)
    rcases hy' with h1 | h2
    · by_cases h2' : y ∈ F2
      · simp [B, h1, h2', hB1 y h1, hB2 y h2']
      · simp [B, h1, h2', hB1 y h1]
    · by_cases h1' : y ∈ F1
      · simp [B, h1', h2, hB1 y h1', hB2 y h2]
      · simp [B, h1', h2, hB2 y h2]
  refine ⟨F, hF, A1 ∩ A2, B, hA1.inter hA2, hB, ?_⟩
  ext p
  have hBmem : ∀ y ∈ F,
      (p.2 y ∈ B y ↔ (y ∈ F1 → p.2 y ∈ B1 y) ∧ (y ∈ F2 → p.2 y ∈ B2 y)) := by
    intro y hy
    have hy' : y ∈ F1 ∨ y ∈ F2 := Finset.mem_union.mp (by simpa [F] using hy)
    rcases hy' with h1 | h2
    · by_cases h2' : y ∈ F2
      · simp [B, h1, h2']
      · simp [B, h1, h2']
    · by_cases h1' : y ∈ F1
      · simp [B, h1', h2]
      · simp [B, h1', h2]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hpA1, hpB1⟩, ⟨hpA2, hpB2⟩⟩
    refine ⟨⟨hpA1, hpA2⟩, fun y hy => ?_⟩
    rw [hBmem y hy]
    constructor
    · intro hy1
      exact hpB1 y hy1
    · intro hy2
      exact hpB2 y hy2
  · rintro ⟨⟨hpA1, hpA2⟩, hpB⟩
    refine ⟨⟨hpA1, fun y hy1 => ?_⟩, ⟨hpA2, fun y hy2 => ?_⟩⟩
    · exact ((hBmem y (Finset.mem_union.mpr (Or.inl hy1))).mp
        (hpB y (Finset.mem_union.mpr (Or.inl hy1)))).1 hy1
    · exact ((hBmem y (Finset.mem_union.mpr (Or.inr hy2))).mp
        (hpB y (Finset.mem_union.mpr (Or.inr hy2)))).2 hy2

private lemma uniqueness_measurableSpace_eq_generateFrom_cyl
    (S : Set (I × I)) (hS : Dense S) :
    (inferInstance : MeasurableSpace MapCode) =
      MeasurableSpace.generateFrom (uniquenessCyl S) := by
  classical
  have hgen_le : MeasurableSpace.generateFrom (uniquenessCyl S) ≤
      (inferInstance : MeasurableSpace MapCode) := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨F, -, A, B, hA, hB, rfl⟩
    have hset : { p : MapCode | p.1 ∈ A ∧ ∀ y ∈ F, p.2 y ∈ B y } =
        (Prod.fst ⁻¹' A : Set MapCode) ∩
          ⋂ y ∈ (F : Set (I × I)), (fun p : MapCode => p.2 y) ⁻¹' B y := by
      ext p
      simp
    rw [hset]
    have hfst_meas : MeasurableSet (Prod.fst ⁻¹' A : Set MapCode) := measurable_fst hA
    refine hfst_meas.inter ?_
    exact MeasurableSet.biInter F.countable_toSet fun y hy =>
      ((ContinuousMap.measurable_eval y).comp measurable_snd) (hB y hy)
  have hFst : Measurable[MeasurableSpace.generateFrom (uniquenessCyl S)]
      (Prod.fst : MapCode → D 1 ℝ × C(I, ℝ)) := by
    rw [measurable_iff_comap_le]
    rw [MeasurableSpace.comap_eq_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨A, hA, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨∅, by simp, A, fun _ => Set.univ, hA, by simp, by ext p; simp⟩
  have hSnd : Measurable[MeasurableSpace.generateFrom (uniquenessCyl S)]
      (Prod.snd : MapCode → C(I × I, ℝ)) := by
    rw [measurable_iff_comap_le]
    have hC : (ContinuousMap.measurableSpace : MeasurableSpace C(I × I, ℝ)) =
        ⨆ y : S, (borel ℝ).comap (fun f : C(I × I, ℝ) => f (y : I × I)) :=
      uniqueness_continuousMap_measurableSpace_eq_iSup_comap_eval_of_dense S hS
    rw [hC, MeasurableSpace.comap_iSup]
    refine iSup_le fun y : S => ?_
    rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_eq_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro s ⟨B, hB, rfl⟩
    let B' : I × I → Set ℝ := fun z => if z = (y : I × I) then B else Set.univ
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨{(y : I × I)},
        by
          intro z hz
          have hzy : z = (y : I × I) := by simpa using hz
          exact hzy ▸ y.2,
        Set.univ, B', MeasurableSet.univ, ?_, ?_⟩
    · intro z hz
      have hzy : z = (y : I × I) := by simpa using hz
      simp [B', hzy, hB]
    · ext p
      simp [B']
  have hprod : (inferInstance : MeasurableSpace MapCode) ≤
      MeasurableSpace.generateFrom (uniquenessCyl S) := by
    change (Prod.instMeasurableSpace : MeasurableSpace
      ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))) ≤ MeasurableSpace.generateFrom (uniquenessCyl S)
    have hid : Measurable[MeasurableSpace.generateFrom (uniquenessCyl S)]
        (fun p : MapCode => (p.1, p.2)) := hFst.prodMk hSnd
    have hfun : (fun p : MapCode => (p.1, p.2)) = (id : MapCode → MapCode) := by
      funext p
      rfl
    have hcomap := hid.comap_le
    rw [hfun, MeasurableSpace.comap_id] at hcomap
    exact hcomap
  exact le_antisymm hprod hgen_le

private lemma ae_looptreeDist_eq_loopCode
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂((Q : Measure (D 1 ℝ)).map vervaatD), ∀ s t : I,
      looptreeDist 1 f s t = loopCode 1 f (s, t) := by
  let Q' : Measure (D 1 ℝ) := (Q : Measure (D 1 ℝ)).map vervaatD
  have hspec : ∀ᵐ f ∂Q', NoNegJump f ∧
      ∀ a : ℝ, 0 ≤ a → (pathLoopPseudometric a f).distance = pathLoopDist a f := by
    have h := labelledLooptree_spec hT hX hint (Q := Q')
      (Or.inr (Or.inr ⟨(Q : Measure (D 1 ℝ)), hQ, rfl⟩))
    exact h.1
  have hExcQ : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), BGW.Looptrees.IsLoopExcursion (vervaatD f) :=
    hQ.ae_isLoopExcursion hT hX hint (transitionDensity_one_pos hT hX hint 0) (ae_runSup_pos hT hX)
  have hExcQ' : ∀ᵐ f ∂Q', BGW.Looptrees.IsLoopExcursion f := by
    rw [show Q' = Measure.map vervaatD (Q : Measure (D 1 ℝ)) from rfl]
    rw [ae_map_iff measurable_vervaatD.aemeasurable BGW.Looptrees.measurableSet_isLoopExcursion]
    exact hExcQ
  filter_upwards [hspec, hExcQ'] with f hf hfexc s t
  have hloopPath : loopCode 1 f (s, t) = pathLoopDist 1 f s t := by
    change (pathLoopPseudometric 1 f).distance s t = pathLoopDist 1 f s t
    rw [hf.2 1 (by norm_num)]
  have hloopLoop : looptreeDist 1 f s t = pathLoopDist 1 f s t := by
    rw [← pathLoopDist_eq_looptreeDist hf.1 ?_ 1 s t]
    intro u
    rw [hfexc.1]
    exact hfexc.2.2.1 u
  rw [hloopLoop, hloopPath]

private lemma IsLabelledLaw.map_fst_eq {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw a Q L) :
    L.map Prod.fst = Q := by
  obtain ⟨κ, hκ, hLeq, -⟩ := hL
  subst hLeq
  simpa [Measure.fst] using Measure.fst_compProd Q κ

private theorem isMapStarLaw_unique_of_twoPoint
    {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
    {Λ₁ Λ₂ : ProbabilityMeasure MapCode}
    (hStar : MapStarTwoPointIdentity L)
    (h₁ : IsMapStarLaw L Λ₁) (h₂ : IsMapStarLaw L Λ₂) : Λ₁ = Λ₂ := by
  classical
  let Q : Measure (D 1 ℝ × C(I, ℝ)) := (L : Measure (D 1 ℝ × C(I, ℝ)))
  let ρ : Measure (I × I) := (volume : Measure I).prod volume
  let G : ((D 1 ℝ × C(I, ℝ)) × (I × I)) → ℝ :=
    fun x => mapDistStar x.1.1 x.1.2 x.2.1 x.2.2
  have hStar' : IdentDistrib G
      (fun p : (D 1 ℝ × C(I, ℝ)) × (I × I) => labelsAboveMin p.1.2 p.2.1)
      (Q.prod ρ) (Q.prod ρ) := by
    simpa [Q, ρ, G, MapStarTwoPointIdentity] using hStar
  let Ghat := hStar'.aemeasurable_fst.mk G
  have hGhat_meas : Measurable Ghat := hStar'.aemeasurable_fst.measurable_mk
  have hG_ae : G =ᵐ[Q.prod ρ] Ghat := hStar'.aemeasurable_fst.ae_eq_mk
  let T0 : Set ((D 1 ℝ × C(I, ℝ)) × (I × I)) := {x | G x ≠ Ghat x}
  have hT0 : (Q.prod ρ) T0 = 0 := by
    have hcomp : (Q.prod ρ) {x | G x = Ghat x}ᶜ = 0 := by
      rw [← mem_ae_iff]
      exact hG_ae
    simpa [T0, Set.compl_ofPred] using hcomp
  obtain ⟨T, hTsup, hTmeas, hTzero⟩ :=
    exists_measurable_superset_of_null (μ := Q.prod ρ) (s := T0) hT0
  have hTnot : ∀ᵐ z ∂(Q.prod ρ), z ∉ T := measure_eq_zero_iff_ae_notMem.mp hTzero
  have hpred_meas : MeasurableSet {z : (D 1 ℝ × C(I, ℝ)) × (I × I) | z ∉ T} := by
    change MeasurableSet Tᶜ
    exact hTmeas.compl
  have h1 : ∀ᵐ q ∂Q, ∀ᵐ y ∂ρ, (q, y) ∉ T :=
    (Measure.ae_prod_iff_ae_ae (μ := Q) (ν := ρ) (p := fun z => z ∉ T) hpred_meas).1 hTnot
  have hswap : ∀ᵐ y ∂ρ, ∀ᵐ q ∂Q, (q, y) ∉ T :=
    (Measure.ae_ae_comm (μ := Q) (ν := ρ) (p := fun q y => (q, y) ∉ T) hpred_meas).1 h1
  let Y : Set (I × I) := {y | ∀ᵐ q ∂Q, Ghat (q, y) = G (q, y)}
  have hY_ae : ∀ᵐ y ∂ρ, y ∈ Y := by
    filter_upwards [hswap] with y hy
    filter_upwards [hy] with q hq
    have hq0 : (q, y) ∉ T0 := fun h => hq (hTsup h)
    by_contra hne
    exact hq0 (Ne.symm hne)
  have hY_dense : Dense Y := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    by_contra hno
    have hsub : U ⊆ Yᶜ := by
      intro x hx hxY
      exact hno ⟨x, hx, hxY⟩
    have hnot : ∀ᵐ y ∂ρ, y ∉ U := by
      filter_upwards [hY_ae] with y hy hyU
      exact hsub hyU hy
    have hUzero : ρ U = 0 := measure_eq_zero_iff_ae_notMem.mpr hnot
    have : Measure.IsOpenPosMeasure ρ := inferInstance
    exact (hU.measure_ne_zero ρ hUne) hUzero
  obtain ⟨Dsub, hDsubY, hDsubcount, hDsubdense⟩ := hY_dense.exists_countable_dense_subset
  have hcyl_eq : ∀ s ∈ uniquenessCyl Dsub, (Λ₁ : Measure MapCode) s = (Λ₂ : Measure MapCode) s := by
    intro s hs
    rcases hs with ⟨F, hFD, A, B, hA, hB, rfl⟩
    let U : Set (F → ℝ) := {v | ∀ y : F, v y ∈ B (y : I × I)}
    have hU_meas : MeasurableSet U := by
      rw [show U = ⋂ y : F, (fun v : F → ℝ => v y) ⁻¹' B (y : I × I) from by
        ext v
        simp [U]]
      exact MeasurableSet.iInter fun y =>
        (measurable_pi_apply y) (hB (y : I × I) y.2)
    let EvalF : MapCode → (D 1 ℝ × C(I, ℝ)) × (F → ℝ) :=
      fun p => (p.1, fun y => p.2 (y : I × I))
    let GraphF : (D 1 ℝ × C(I, ℝ)) → (D 1 ℝ × C(I, ℝ)) × (F → ℝ) :=
      fun q => (q, fun y => Ghat (q, (y : I × I)))
    have hEval_meas : Measurable EvalF := by
      refine Measurable.prodMk measurable_fst ?_
      rw [measurable_pi_iff]
      intro y
      exact (ContinuousMap.measurable_eval (y : I × I)).comp measurable_snd
    have hGraph_meas : Measurable GraphF := by
      refine Measurable.prodMk measurable_id ?_
      rw [measurable_pi_iff]
      intro y
      exact hGhat_meas.comp (measurable_id.prodMk measurable_const)
    have hmap_for : ∀ {Λ : ProbabilityMeasure MapCode}, IsMapStarLaw L Λ →
        Measure.map EvalF (Λ : Measure MapCode) = Measure.map GraphF Q := by
      intro Λ hΛ
      have hpoint_D : ∀ y ∈ Dsub, ∀ᵐ p ∂(Λ : Measure MapCode),
          p.2 y = Ghat (p.1, y) := by
        intro y hyD
        have hyY : y ∈ Y := hDsubY hyD
        have hyQ : ∀ᵐ q ∂Q, Ghat (q, y) = G (q, y) := hyY
        have hyΛ : ∀ᵐ p ∂(Λ : Measure MapCode), Ghat (p.1, y) = G (p.1, y) := by
          have hmap_eq : (Λ : Measure MapCode).map Prod.fst = Q := by
            simpa [Q] using hΛ.1
          have h' : ∀ᵐ q ∂(Λ : Measure MapCode).map Prod.fst,
              Ghat (q, y) = G (q, y) := by
            rw [hmap_eq]
            exact hyQ
          exact ae_of_ae_map measurable_fst.aemeasurable h'
        filter_upwards [hΛ.2, hyΛ] with p hpD hpY
        have hDval : p.2 y = G (p.1, y) := by
          have := hpD y.1 y.2
          simpa [G] using this
        exact hDval.trans hpY.symm
      have hfin_aux : ∀ (Gset : Finset (I × I)), (Gset : Set (I × I)) ⊆ Dsub →
          ∀ᵐ p ∂(Λ : Measure MapCode), ∀ y ∈ Gset, p.2 y = Ghat (p.1, y) := by
        intro Gset hGset
        induction Gset using Finset.induction_on with
        | empty => simp
        | insert a Gset ha ih =>
            have ha_ae : ∀ᵐ p ∂(Λ : Measure MapCode), p.2 a = Ghat (p.1, a) :=
              hpoint_D a (hGset (by simp))
            have hs_ae : ∀ᵐ p ∂(Λ : Measure MapCode), ∀ y ∈ Gset, p.2 y = Ghat (p.1, y) :=
              ih (fun y hy => hGset (Finset.mem_insert_of_mem hy))
            filter_upwards [ha_ae, hs_ae] with p hPa hps y hy
            rcases Finset.mem_insert.mp hy with rfl | hys
            · exact hPa
            · exact hps y hys
      have hfin : ∀ᵐ p ∂(Λ : Measure MapCode), ∀ y ∈ F, p.2 y = Ghat (p.1, y) :=
        hfin_aux F hFD
      have hae_pt : ∀ᵐ p ∂(Λ : Measure MapCode), EvalF p = GraphF p.1 := by
        filter_upwards [hfin] with p hp
        apply Prod.ext
        · rfl
        · funext y
          exact hp (y : I × I) y.2
      have hcomp : Measure.map (fun p : MapCode => GraphF p.1) (Λ : Measure MapCode) =
          Measure.map GraphF (Measure.map Prod.fst (Λ : Measure MapCode)) :=
        (Measure.map_map hGraph_meas measurable_fst).symm
      calc
        Measure.map EvalF (Λ : Measure MapCode)
            = Measure.map (fun p : MapCode => GraphF p.1) (Λ : Measure MapCode) :=
              Measure.map_congr hae_pt
        _ = Measure.map GraphF (Measure.map Prod.fst (Λ : Measure MapCode)) := hcomp
        _ = Measure.map GraphF Q := by rw [hΛ.1]
    have hmap1 := hmap_for h₁
    have hmap2 := hmap_for h₂
    have hpre : { p : MapCode | p.1 ∈ A ∧ ∀ y ∈ F, p.2 y ∈ B y } =
        EvalF ⁻¹' (A ×ˢ U) := by
      ext p
      simp [EvalF, U]
    have hpre_meas : MeasurableSet (A ×ˢ U) := hA.prod hU_meas
    calc
      (Λ₁ : Measure MapCode) { p : MapCode | p.1 ∈ A ∧ ∀ y ∈ F, p.2 y ∈ B y }
          = (Measure.map EvalF (Λ₁ : Measure MapCode)) (A ×ˢ U) := by
            rw [Measure.map_apply hEval_meas hpre_meas, ← hpre]
      _ = (Measure.map EvalF (Λ₂ : Measure MapCode)) (A ×ˢ U) := by rw [hmap1, hmap2]
      _ = (Λ₂ : Measure MapCode) { p : MapCode | p.1 ∈ A ∧ ∀ y ∈ F, p.2 y ∈ B y } := by
            rw [Measure.map_apply hEval_meas hpre_meas, ← hpre]
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite (uniquenessCyl Dsub)
    (uniqueness_measurableSpace_eq_generateFrom_cyl Dsub hDsubdense)
    (uniqueness_isPiSystem_cyl Dsub) hcyl_eq (by simp)

section VaryingMaps

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {T : ι → LevyTriple} {X : ∀ i, Ω i → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {T' : LevyTriple} {X' : Ω' → DLoc}
  {Q : ι → ProbabilityMeasure (D 1 ℝ)} {Q' : ProbabilityMeasure (D 1 ℝ)}


private lemma tendstoInDistribution_comp_measurable
    {ι' : Type*} {l' : Filter ι'}
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    {ν : ι' → Measure α} [∀ j, IsProbabilityMeasure (ν j)]
    {ν' : Measure α} [IsProbabilityMeasure ν']
    {π : α → β} (hπ : Measurable π) {f : β → E}
    (h : TendstoInDistribution (fun _ q => f q) l' f
      (fun j => (ν j).map π) (ν'.map π)) :
    TendstoInDistribution (fun _ p => f (π p)) l' (fun p => f (π p)) ν ν' := by
  refine ⟨fun j => (h.forall_aemeasurable j).comp_measurable hπ,
    h.aemeasurable_limit.comp_measurable hπ, ?_⟩
  have heq_j : ∀ j,
      (⟨(ν j).map (fun p => f (π p)), inferInstance⟩ : ProbabilityMeasure E) =
      (⟨((ν j).map π).map f, inferInstance⟩ : ProbabilityMeasure E) := by
    intro j
    apply Subtype.ext
    exact (AEMeasurable.map_map_of_aemeasurable (h.forall_aemeasurable j)
      hπ.aemeasurable).symm
  have heq_lim :
      (⟨ν'.map (fun p => f (π p)), inferInstance⟩ : ProbabilityMeasure E) =
      (⟨(ν'.map π).map f, inferInstance⟩ : ProbabilityMeasure E) := by
    apply Subtype.ext
    exact (AEMeasurable.map_map_of_aemeasurable h.aemeasurable_limit
      hπ.aemeasurable).symm
  simpa only [heq_j, heq_lim] using h.tendsto

private lemma isBridgeLawTo_zero_of_isBridgeLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}
    (hQ : IsBridgeLaw X P Q) : IsBridgeLawTo X P 0 Q where
  isProbabilityMeasure := hQ.isProbabilityMeasure
  terminal := hQ.terminal
  prefix_law a ha h0 := by simpa only [zero_sub] using hQ.prefix_law a ha h0

omit [l.IsCountablyGenerated] [l.NeBot] in
private lemma diagonal_of_seq
    (hT : ∀ i, (T i).Admissible)
    (hX : ∀ i, IsLevyProcess (T i) (X i) (P i)) (hint : ∀ i, HasIntegrableCharFun (X i) (P i))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun i => transitionDensity (X i) (P i) t)
      (transitionDensity X' P' t) l)
    (hQ : ∀ i, IsBridgeLaw (X i) (P i) (Q i)) (hQ' : IsBridgeLaw X' P' Q')
    (Λ : ι → ProbabilityMeasure MapCode) (hΛ : ∀ i, HasJointMapApproximation (Q i) (Λ i))
    (seq : ℕ → ι) (hseq : Tendsto seq atTop l) :
    ∃ (N : ℕ → ℕ) (μ : ∀ k, Measure (PointedMap (N k)))
      (hprob : ∀ k, IsProbabilityMeasure (μ k)) (r : ℕ → ℝ),
      letI _limitsDiagonalProbability := hprob
      StrictMono N ∧ (∀ k, DependsOnFaceDegrees (μ k)) ∧ (∀ k, 0 < r k) ∧
      Tendsto r atTop atTop ∧ Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q') ∧
      ∀ (φ : ℕ → ℕ) (Λ' : ProbabilityMeasure MapCode), StrictMono φ →
        (IsJointMapLimit μ r φ Λ' ↔ Tendsto (Λ ∘ seq ∘ φ) atTop (𝓝 Λ')) := by
  have hconvSeq : ∀ t : ℝ≥0, 0 < t →
      TendstoUniformly (fun j => transitionDensity (X (seq j)) (P (seq j)) t)
        (transitionDensity X' P' t) atTop := by
    intro t ht u hu
    exact hseq.eventually ((hconv t ht) u hu)
  have hQseq : Tendsto (Q ∘ seq) atTop (𝓝 Q') := by
    have hlev := levyProcesses_converge
      (fun j => hT (seq j)) (fun j => hX (seq j)) (fun j => hint (seq j))
      hT' hX' hint' hconvSeq
    exact hlev.2.1 0 (fun j => Q (seq j)) Q'
      (fun j => isBridgeLawTo_zero_of_isBridgeLaw (hQ (seq j)))
      (isBridgeLawTo_zero_of_isBridgeLaw hQ')
  exact exists_mapApproximation_diagonal (Q ∘ seq) Q' (Λ ∘ seq) hQseq (fun j => hΛ (seq j))

private lemma approx_isLabelled_and_pseudometric
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) {Λ : ProbabilityMeasure MapCode}
    (hΛ : HasJointMapApproximation Q Λ) :
    IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD)
      ((Λ : Measure MapCode).map Prod.fst) ∧
    ∀ᵐ p ∂(Λ : Measure MapCode), p.2 ∈ pseudometricCodes := by
  classical
  rcases hΛ with ⟨N, μ, hprob, r, hbody⟩
  have hbody' : StrictMono N ∧ (∀ k, DependsOnFaceDegrees (μ k)) ∧ (∀ k, 0 < r k) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => @bridgePathLaw (N k) (μ k) (hprob k) (r k)) atTop (𝓝 Q) ∧
      @IsJointMapLimit N μ hprob r id Λ := by
    simpa using hbody
  rcases hbody' with ⟨hN, hdep, hrpos, hrtend, hB, hJ⟩
  let _limitsApproxProbability := hprob
  obtain ⟨hLab, hBound, -, -, -⟩ :=
    (reduction_jointMapLimit_theorem23 hT hX hint hQ hN hdep hrpos hrtend hB).2 id Λ hJ
  exact ⟨hLab, hBound.mono fun p hp => hp.1⟩

private lemma approx_target_properties
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) {Λ : ProbabilityMeasure MapCode}
    (hΛ : HasJointMapApproximation Q Λ) :
    IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD)
        ((Λ : Measure MapCode).map Prod.fst) ∧
      (∀ᵐ p ∂(Λ : Measure MapCode), p.2 ∈ pseudometricCodes ∧
        ∀ s t : I, looptreeDist 1 p.1.1 s t = 0 → p.2 (s, t) = 0) ∧
      MapTwoPointIdentity Λ := by
  classical
  rcases hΛ with ⟨N, μ, hprob, r, hbody⟩
  have hbody' : StrictMono N ∧ (∀ k, DependsOnFaceDegrees (μ k)) ∧ (∀ k, 0 < r k) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => @bridgePathLaw (N k) (μ k) (hprob k) (r k)) atTop (𝓝 Q) ∧
      @IsJointMapLimit N μ hprob r id Λ := by
    simpa using hbody
  rcases hbody' with ⟨hN, hdep, hrpos, hrtend, hB, hJ⟩
  let _limitsTargetProbability := hprob
  obtain ⟨hLab, hBound, -, -, hPair⟩ :=
    (reduction_jointMapLimit_theorem23 hT hX hint hQ hN hdep hrpos hrtend hB).2 id Λ hJ
  have hZero := jointMapLimit_ae_dist_eq_zero_of_looptreeDist_eq_zero
    hT hX hint hQ hN μ hdep hrpos hrtend hB hJ
  refine ⟨hLab, ?_, hPair⟩
  filter_upwards [hBound, hZero] with p hp hz
  exact ⟨hp.1, hz⟩

private lemma mapStarLaw_of_approx
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
    {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hStar : MapStarTwoPointIdentity L)
    {Λ : ProbabilityMeasure MapCode} (hΛ : HasJointMapApproximation Q Λ) :
    IsMapStarLaw L Λ := by
  classical
  rcases hΛ with ⟨N, μ, hprob, r, hbody⟩
  have hbody' : StrictMono N ∧ (∀ k, DependsOnFaceDegrees (μ k)) ∧ (∀ k, 0 < r k) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => @bridgePathLaw (N k) (μ k) (hprob k) (r k)) atTop (𝓝 Q) ∧
      @IsJointMapLimit N μ hprob r id Λ := by
    simpa using hbody
  rcases hbody' with ⟨hN, hdep, hrpos, hrtend, hB, hJ⟩
  let _limitsMapStarProbability := hprob
  obtain ⟨hLab, hBound, -, -, hPair⟩ :=
    (reduction_jointMapLimit_theorem23 hT hX hint hQ hN hdep hrpos hrtend hB).2 id Λ hJ
  have hLfst : (Λ : Measure MapCode).map Prod.fst =
      (L : Measure (D 1 ℝ × C(I, ℝ))) := IsLabelledLaw.unique hLab hL
  have hZero := jointMapLimit_ae_dist_eq_zero_of_looptreeDist_eq_zero
    hT hX hint hQ hN μ hdep hrpos hrtend hB hJ
  have hD : ∀ᵐ p ∂(Λ : Measure MapCode), p.2 ∈ pseudometricCodes ∧
      (∀ s t : I, p.2 (s, t) ≤ mapDistCirc p.1.2 s t) ∧
      (∀ s t : I, looptreeDist 1 p.1.1 s t = 0 → p.2 (s, t) = 0) := by
    filter_upwards [hBound, hZero] with p hp hz
    exact ⟨hp.1, hp.2, hz⟩
  have hLoop : ∀ᵐ f ∂((L : Measure (D 1 ℝ × C(I, ℝ))).map Prod.fst),
      ∀ s t : I, looptreeDist 1 f s t = loopCode 1 f (s, t) := by
    rw [IsLabelledLaw.map_fst_eq hL]
    exact ae_looptreeDist_eq_loopCode hT hX hint hQ
  exact isMapStarLaw_of_twoPoint hLfst hLoop hD hPair hStar

omit [l.IsCountablyGenerated] [l.NeBot] in
private lemma limit_properties_of_seq
    (hT : ∀ i, (T i).Admissible)
    (hX : ∀ i, IsLevyProcess (T i) (X i) (P i)) (hint : ∀ i, HasIntegrableCharFun (X i) (P i))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun i => transitionDensity (X i) (P i) t)
      (transitionDensity X' P' t) l)
    (hQ : ∀ i, IsBridgeLaw (X i) (P i) (Q i)) (hQ' : IsBridgeLaw X' P' Q')
    (Λ : ι → ProbabilityMeasure MapCode) (hΛ : ∀ i, HasJointMapApproximation (Q i) (Λ i))
    (seq : ℕ → ι) (hseq : Tendsto seq atTop l)
    (Λ' : ProbabilityMeasure MapCode) (hΛseq : Tendsto (Λ ∘ seq) atTop (𝓝 Λ')) :
    HasJointMapApproximation Q' Λ' ∧
    IsLabelledLaw (1 / 3) ((Q' : Measure (D 1 ℝ)).map vervaatD)
      ((Λ' : Measure MapCode).map Prod.fst) ∧
    (∀ᵐ p ∂(Λ' : Measure MapCode), p.2 ∈ pseudometricCodes ∧
      ∀ s t : I, looptreeDist 1 p.1.1 s t = 0 → p.2 (s, t) = 0) ∧
    MapTwoPointIdentity Λ' ∧
    TendstoInDistribution (fun _ => mapAndLooptree) atTop mapAndLooptree
      (fun j => ((Λ ∘ seq) j : Measure MapCode)) (Λ' : Measure MapCode) := by
  classical
  obtain ⟨N, μ, hprob, r, hbody⟩ :=
    diagonal_of_seq hT hX hint hT' hX' hint' hconv hQ hQ' Λ hΛ seq hseq
  have hbody' : StrictMono N ∧ (∀ k, DependsOnFaceDegrees (μ k)) ∧ (∀ k, 0 < r k) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => @bridgePathLaw (N k) (μ k) (hprob k) (r k)) atTop (𝓝 Q') ∧
      ∀ (φ : ℕ → ℕ) (Λ' : ProbabilityMeasure MapCode), StrictMono φ →
        (@IsJointMapLimit N μ hprob r φ Λ' ↔
          Tendsto (Λ ∘ seq ∘ φ) atTop (𝓝 Λ')) := by
    simpa using hbody
  rcases hbody' with ⟨hN, hdep, hrpos, hrtend, hB, hiff⟩
  let _limitsSeqProbability := hprob
  have hJ : IsJointMapLimit μ r id Λ' :=
    (hiff id Λ' strictMono_id).mpr (by simpa [Function.comp_def] using hΛseq)
  have hApprox : HasJointMapApproximation Q' Λ' := by
    refine ⟨N, μ, hprob, r, ?_⟩
    exact ⟨hN, hdep, hrpos, hrtend, hB, hJ⟩
  obtain ⟨hLab, hAe, hPair⟩ :=
    approx_target_properties hT' hX' hint' hQ' hApprox
  have hd' : ∀ᵐ p ∂(Λ' : Measure MapCode), p.2 ∈ pseudometricCodes :=
    hAe.mono fun p hp => hp.1
  have hd : ∀ j, ∀ᵐ p ∂(((Λ ∘ seq) j : ProbabilityMeasure MapCode) : Measure MapCode),
      p.2 ∈ pseudometricCodes := by
    intro j
    exact (approx_isLabelled_and_pseudometric (hT (seq j)) (hX (seq j)) (hint (seq j))
      (hQ (seq j)) (hΛ (seq j))).2
  have hconvSeq : ∀ t : ℝ≥0, 0 < t →
      TendstoUniformly (fun j => transitionDensity (X (seq j)) (P (seq j)) t)
        (transitionDensity X' P' t) atTop := by
    intro t ht u hu
    exact hseq.eventually ((hconv t ht) u hu)
  have hLC := (labelledLooptrees_converge
    (fun j => hT (seq j)) (fun j => hX (seq j)) (fun j => hint (seq j))
    hT' hX' hint' hconvSeq).2.2
  have hLab_j : ∀ j, IsLabelledLaw (1 / 3)
      (((Q (seq j) : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)).map vervaatD)
      ((((Λ ∘ seq) j : ProbabilityMeasure MapCode) : Measure MapCode).map Prod.fst) := by
    intro j
    exact (approx_isLabelled_and_pseudometric (hT (seq j)) (hX (seq j)) (hint (seq j))
      (hQ (seq j)) (hΛ (seq j))).1
  have hLoop : TendstoInDistribution (fun _ q => labelledLooptree q) atTop labelledLooptree
      (fun j => (((Λ ∘ seq) j : ProbabilityMeasure MapCode) : Measure MapCode).map Prod.fst)
      (((Λ' : ProbabilityMeasure MapCode) : Measure MapCode).map Prod.fst) := by
    exact (hLC (fun j => ((Q (seq j) : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)))
      ((Q' : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ))
      (fun j => hQ (seq j)) hQ')
      (fun j => (((Λ ∘ seq) j : ProbabilityMeasure MapCode) : Measure MapCode).map Prod.fst)
      (((Λ' : ProbabilityMeasure MapCode) : Measure MapCode).map Prod.fst) hLab_j hLab
  have hLoopMap := tendstoInDistribution_comp_measurable
    (ι' := ℕ) (l' := atTop)
    (ν := fun j => (((Λ ∘ seq) j : ProbabilityMeasure MapCode) : Measure MapCode))
    (ν' := ((Λ' : ProbabilityMeasure MapCode) : Measure MapCode))
    measurable_fst (f := labelledLooptree) hLoop
  have hMapLoop := tendstoInDistribution_mapAndLooptree (Λ ∘ seq) Λ' hΛseq hd hd' hLoopMap
  exact ⟨hApprox, hLab, hAe, hPair, hMapLoop⟩


private lemma tendsto_of_forall_subseq_tendsto
    {X : Type*} [TopologicalSpace X] {a : ℕ → X} {x : X}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ Tendsto (a ∘ φ ∘ χ) atTop (𝓝 x)) :
    Tendsto a atTop (𝓝 x) := by
  by_contra hnot
  rw [not_tendsto_iff_exists_frequently_notMem] at hnot
  obtain ⟨U, hU, hfreq⟩ := hnot
  obtain ⟨φ, hφ_tendsto, hφ_not⟩ :=
    Filter.exists_seq_forall_of_frequently (l := atTop) hfreq
  obtain ⟨ψ, hψ_mono, hφψ_mono⟩ := strictMono_subseq_of_tendsto_atTop hφ_tendsto
  have hnotmem : ∀ n, a (φ (ψ n)) ∉ U := fun n => hφ_not (ψ n)
  obtain ⟨χ, hχ, hlim⟩ := h (φ ∘ ψ) hφψ_mono
  have hev : ∀ᶠ n in atTop, a (φ (ψ (χ n))) ∈ U := hlim.eventually_mem hU
  obtain ⟨n, hn⟩ := hev.exists
  exact hnotmem (χ n) hn

private lemma exists_limit_of_twoPoint
    (hT : ∀ i, (T i).Admissible)
    (hX : ∀ i, IsLevyProcess (T i) (X i) (P i)) (hint : ∀ i, HasIntegrableCharFun (X i) (P i))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun i => transitionDensity (X i) (P i) t)
      (transitionDensity X' P' t) l)
    (hQ : ∀ i, IsBridgeLaw (X i) (P i) (Q i)) (hQ' : IsBridgeLaw X' P' Q')
    (Λ : ι → ProbabilityMeasure MapCode) (hΛ : ∀ i, HasJointMapApproximation (Q i) (Λ i))
    {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
    (hL : IsLabelledLaw (1 / 3) ((Q' : Measure (D 1 ℝ)).map vervaatD) L)
    (hStar : MapStarTwoPointIdentity L) :
    ∃ Λ₀ : ProbabilityMeasure MapCode, IsMapStarLaw L Λ₀ ∧ Tendsto Λ l (𝓝 Λ₀) ∧
      TendstoInDistribution (fun _ => mapAndLooptree) l mapAndLooptree
        (fun i => (Λ i : Measure MapCode)) (Λ₀ : Measure MapCode) := by
  classical
  obtain ⟨seq0, hseq0⟩ := Filter.exists_seq_tendsto l
  obtain ⟨N, μ, hprob, r, hbody⟩ :=
    diagonal_of_seq hT hX hint hT' hX' hint' hconv hQ hQ' Λ hΛ seq0 hseq0
  have hbody' : StrictMono N ∧ (∀ k, DependsOnFaceDegrees (μ k)) ∧ (∀ k, 0 < r k) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => @bridgePathLaw (N k) (μ k) (hprob k) (r k)) atTop (𝓝 Q') ∧
      ∀ (φ : ℕ → ℕ) (Λ' : ProbabilityMeasure MapCode), StrictMono φ →
        (@IsJointMapLimit N μ hprob r φ Λ' ↔
          Tendsto (Λ ∘ seq0 ∘ φ) atTop (𝓝 Λ')) := by
    simpa using hbody
  rcases hbody' with ⟨hN, hdep, hrpos, hrtend, hB, hiff⟩
  let _limitsBaseProbability := hprob
  obtain ⟨χ, Λ₀, hχ, hJ⟩ :=
    (reduction_jointMapLimit_theorem23 hT' hX' hint' hQ' hN hdep hrpos hrtend hB).1
      id strictMono_id
  have hJ' : IsJointMapLimit μ r χ Λ₀ := by simpa using hJ
  have hΛseq0 : Tendsto (Λ ∘ seq0 ∘ χ) atTop (𝓝 Λ₀) :=
    (hiff χ Λ₀ hχ).mp hJ'
  let seq1 : ℕ → ι := seq0 ∘ χ
  have hseq1 : Tendsto seq1 atTop l := hseq0.comp hχ.tendsto_atTop
  have hProps0 := limit_properties_of_seq hT hX hint hT' hX' hint' hconv hQ hQ' Λ hΛ
    seq1 hseq1 Λ₀ hΛseq0
  obtain ⟨hApprox0, hLab0, hAe0, -, -⟩ := hProps0
  have hStarΛ₀ : IsMapStarLaw L Λ₀ :=
    mapStarLaw_of_approx hT' hX' hint' hQ' hL hStar hApprox0
  have hConvSeq : ∀ seq : ℕ → ι, Tendsto seq atTop l →
      Tendsto (Λ ∘ seq) atTop (𝓝 Λ₀) := by
    intro seq hseq
    apply tendsto_of_forall_subseq_tendsto
    intro φ hφ
    let seqφ : ℕ → ι := seq ∘ φ
    have hseqφ : Tendsto seqφ atTop l := hseq.comp hφ.tendsto_atTop
    obtain ⟨N', μ', hprob', r', hbody2⟩ :=
      diagonal_of_seq hT hX hint hT' hX' hint' hconv hQ hQ' Λ hΛ seqφ hseqφ
    have hbody3 : StrictMono N' ∧ (∀ k, DependsOnFaceDegrees (μ' k)) ∧
        (∀ k, 0 < r' k) ∧ Tendsto r' atTop atTop ∧
        Tendsto (fun k => @bridgePathLaw (N' k) (μ' k) (hprob' k) (r' k)) atTop (𝓝 Q') ∧
        ∀ (φ' : ℕ → ℕ) (Λ'' : ProbabilityMeasure MapCode), StrictMono φ' →
          (@IsJointMapLimit N' μ' hprob' r' φ' Λ'' ↔
            Tendsto (Λ ∘ seqφ ∘ φ') atTop (𝓝 Λ'')) := by
      simpa using hbody2
    rcases hbody3 with ⟨hN', hdep', hrpos', hrtend', hB', hiff'⟩
    let _limitsSubseqProbability := hprob'
    obtain ⟨χ', Λ'', hχ', hJ''⟩ :=
      (reduction_jointMapLimit_theorem23 hT' hX' hint' hQ' hN' hdep' hrpos' hrtend' hB').1
        id strictMono_id
    have hJ''χ : IsJointMapLimit μ' r' χ' Λ'' := by simpa using hJ''
    have hlim'' : Tendsto (Λ ∘ seqφ ∘ χ') atTop (𝓝 Λ'') :=
      (hiff' χ' Λ'' hχ').mp hJ''χ
    let seq'' : ℕ → ι := seqφ ∘ χ'
    have hseq'' : Tendsto seq'' atTop l := hseqφ.comp hχ'.tendsto_atTop
    have hProps'' := limit_properties_of_seq hT hX hint hT' hX' hint' hconv hQ hQ' Λ hΛ
      seq'' hseq'' Λ'' hlim''
    obtain ⟨hApprox'', -, -, -, -⟩ := hProps''
    have hStarΛ'' : IsMapStarLaw L Λ'' :=
      mapStarLaw_of_approx hT' hX' hint' hQ' hL hStar hApprox''
    have hEq : Λ₀ = Λ'' := isMapStarLaw_unique_of_twoPoint hStar hStarΛ₀ hStarΛ''
    refine ⟨χ', hχ', ?_⟩
    simpa [Function.comp_def, seqφ, hEq] using hlim''
  have hTendsto : Tendsto Λ l (𝓝 Λ₀) := Filter.tendsto_of_seq_tendsto hConvSeq
  have hd₀ : ∀ᵐ p ∂(Λ₀ : Measure MapCode), p.2 ∈ pseudometricCodes :=
    hAe0.mono fun p hp => hp.1
  have hLab_i : ∀ i, IsLabelledLaw (1 / 3)
      (((Q i : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)).map vervaatD)
      (((Λ i : ProbabilityMeasure MapCode) : Measure MapCode).map Prod.fst) := by
    intro i
    exact (approx_isLabelled_and_pseudometric (hT i) (hX i) (hint i) (hQ i) (hΛ i)).1
  have hLC := (labelledLooptrees_converge hT hX hint hT' hX' hint' hconv).2.2
  have hLoop_l : TendstoInDistribution (fun _ q => labelledLooptree q) l labelledLooptree
      (fun i => (((Λ i : ProbabilityMeasure MapCode) : Measure MapCode).map Prod.fst))
      (((Λ₀ : ProbabilityMeasure MapCode) : Measure MapCode).map Prod.fst) := by
    exact (hLC (fun i => ((Q i : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)))
      ((Q' : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ))
      (fun i => hQ i) hQ')
      (fun i => (((Λ i : ProbabilityMeasure MapCode) : Measure MapCode).map Prod.fst))
      (((Λ₀ : ProbabilityMeasure MapCode) : Measure MapCode).map Prod.fst) hLab_i hLab0
  have hLoopMap_l := tendstoInDistribution_comp_measurable
    (ι' := ι) (l' := l)
    (ν := fun i => ((Λ i : ProbabilityMeasure MapCode) : Measure MapCode))
    (ν' := ((Λ₀ : ProbabilityMeasure MapCode) : Measure MapCode))
    measurable_fst (f := labelledLooptree) hLoop_l
  have hMapLoop_l : TendstoInDistribution (fun _ => mapAndLooptree) l mapAndLooptree
      (fun i => (Λ i : Measure MapCode)) (Λ₀ : Measure MapCode) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hLi := hLoopMap_l.forall_aemeasurable i
      have hp2 : AEMeasurable (fun p : MapCode => p.2)
          ((Λ i : ProbabilityMeasure MapCode) : Measure MapCode) := measurable_snd.aemeasurable
      have hcode : AEMeasurable (fun p : MapCode => codeSpace p.2)
          ((Λ i : ProbabilityMeasure MapCode) : Measure MapCode) :=
        measurable_codeSpace.comp_aemeasurable hp2
      change AEMeasurable (fun p : MapCode => (labelledLooptree p.1, p.2, codeSpace p.2))
        ((Λ i : ProbabilityMeasure MapCode) : Measure MapCode)
      exact hLi.prodMk (hp2.prodMk hcode)
    · have hLlim := hLoopMap_l.aemeasurable_limit
      have hp2 : AEMeasurable (fun p : MapCode => p.2)
          ((Λ₀ : ProbabilityMeasure MapCode) : Measure MapCode) := measurable_snd.aemeasurable
      have hcode : AEMeasurable (fun p : MapCode => codeSpace p.2)
          ((Λ₀ : ProbabilityMeasure MapCode) : Measure MapCode) :=
        measurable_codeSpace.comp_aemeasurable hp2
      change AEMeasurable (fun p : MapCode => (labelledLooptree p.1, p.2, codeSpace p.2))
        ((Λ₀ : ProbabilityMeasure MapCode) : Measure MapCode)
      exact hLlim.prodMk (hp2.prodMk hcode)
    · refine Filter.tendsto_iff_seq_tendsto.mpr ?_
      intro seq hseq
      have hΛseq : Tendsto (Λ ∘ seq) atTop (𝓝 Λ₀) := hConvSeq seq hseq
      have hMapSeq := (limit_properties_of_seq hT hX hint hT' hX' hint' hconv hQ hQ' Λ hΛ
        seq hseq Λ₀ hΛseq).2.2.2.2
      exact hMapSeq.tendsto
  exact ⟨Λ₀, hStarΛ₀, hTendsto, hMapLoop_l⟩

/-- Theorem 6.3. -/
theorem reduction_jointMapLimits_converge (hT : ∀ i, (T i).Admissible)
    (hX : ∀ i, IsLevyProcess (T i) (X i) (P i)) (hint : ∀ i, HasIntegrableCharFun (X i) (P i))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun i => transitionDensity (X i) (P i) t)
      (transitionDensity X' P' t) l)
    (hQ : ∀ i, IsBridgeLaw (X i) (P i) (Q i)) (hQ' : IsBridgeLaw X' P' Q')
    (Λ : ι → ProbabilityMeasure MapCode) (hΛ : ∀ i, HasJointMapApproximation (Q i) (Λ i)) :
    (∀ seq : ℕ → ι, Tendsto seq atTop l →
      ∃ (χ : ℕ → ℕ) (Λ' : ProbabilityMeasure MapCode),
        StrictMono χ ∧ Tendsto (Λ ∘ seq ∘ χ) atTop (𝓝 Λ')) ∧
    (∀ (seq : ℕ → ι) (Λ' : ProbabilityMeasure MapCode), Tendsto seq atTop l →
      Tendsto (Λ ∘ seq) atTop (𝓝 Λ') →
      HasJointMapApproximation Q' Λ' ∧
      IsLabelledLaw (1 / 3) ((Q' : Measure (D 1 ℝ)).map vervaatD) ((Λ' : Measure MapCode).map Prod.fst) ∧
      (∀ᵐ p ∂(Λ' : Measure MapCode), p.2 ∈ pseudometricCodes ∧
        ∀ s t : I, looptreeDist 1 p.1.1 s t = 0 → p.2 (s, t) = 0) ∧
      MapTwoPointIdentity Λ' ∧
      TendstoInDistribution (fun _ => mapAndLooptree) atTop mapAndLooptree
        (fun j => (Λ (seq j) : Measure MapCode)) (Λ' : Measure MapCode)) ∧
    ∀ (L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))),
      IsLabelledLaw (1 / 3) ((Q' : Measure (D 1 ℝ)).map vervaatD) L →
      ((T'.π = 0 → BrownianTwoPointIdentity L →
        ∃ Λ' : ProbabilityMeasure MapCode, IsMapStarLaw L Λ' ∧ Tendsto Λ l (𝓝 Λ') ∧
          TendstoInDistribution (fun _ => mapAndLooptree) l mapAndLooptree
            (fun i => (Λ i : Measure MapCode)) (Λ' : Measure MapCode)) ∧
      ∀ (α c : ℝ), 1 < α → α < 2 → 0 < c →
        IsStableExcursionLaw α c ((Q' : Measure (D 1 ℝ)).map vervaatD) → StableTwoPointIdentity L →
        ∃ Λ' : ProbabilityMeasure MapCode, IsMapStarLaw L Λ' ∧ Tendsto Λ l (𝓝 Λ') ∧
          TendstoInDistribution (fun _ => mapAndLooptree) l mapAndLooptree
            (fun i => (Λ i : Measure MapCode)) (Λ' : Measure MapCode)) := by
  classical
  constructor
  · intro seq hseq
    obtain ⟨N, μ, hprob, r, hbody⟩ :=
      diagonal_of_seq hT hX hint hT' hX' hint' hconv hQ hQ' Λ hΛ seq hseq
    have hbody' : StrictMono N ∧ (∀ k, DependsOnFaceDegrees (μ k)) ∧ (∀ k, 0 < r k) ∧
        Tendsto r atTop atTop ∧
        Tendsto (fun k => @bridgePathLaw (N k) (μ k) (hprob k) (r k)) atTop (𝓝 Q') ∧
        ∀ (φ : ℕ → ℕ) (Λ' : ProbabilityMeasure MapCode), StrictMono φ →
          (@IsJointMapLimit N μ hprob r φ Λ' ↔
            Tendsto (Λ ∘ seq ∘ φ) atTop (𝓝 Λ')) := by
      simpa using hbody
    rcases hbody' with ⟨hN, hdep, hrpos, hrtend, hB, hiff⟩
    let _limitsMainProbability := hprob
    obtain ⟨χ, Λ', hχ, hJ⟩ :=
      (reduction_jointMapLimit_theorem23 hT' hX' hint' hQ' hN hdep hrpos hrtend hB).1
        id strictMono_id
    have hJ' : IsJointMapLimit μ r χ Λ' := by simpa using hJ
    refine ⟨χ, Λ', hχ, (hiff χ Λ' hχ).mp hJ'⟩
  · constructor
    · intro seq Λ' hseq hΛseq
      exact limit_properties_of_seq hT hX hint hT' hX' hint' hconv hQ hQ' Λ hΛ
        seq hseq Λ' hΛseq
    · intro L hL
      constructor
      · intro _hBrownian hBrownianTwoPoint
        exact exists_limit_of_twoPoint hT hX hint hT' hX' hint' hconv hQ hQ' Λ hΛ
          hL hBrownianTwoPoint
      · intro α c _hα _hα' _hc _hStable hStableTwoPoint
        exact exists_limit_of_twoPoint hT hX hint hT' hX' hint' hconv hQ hQ' Λ hΛ
          hL hStableTwoPoint

end VaryingMaps

end LevyMaps
