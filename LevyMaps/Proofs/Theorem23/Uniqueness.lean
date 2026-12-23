module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Statements.LooptreeGeometry
public import LevyMaps.Proofs.Theorem23.JointLimits
public import LevyMaps.Proofs.Theorem23.ChainDistance
public import LevyMaps.Proofs.Theorem11.Excursion
public import BGW.Looptrees.ExcursionGH
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Uniqueness of the limit from a two-point identity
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

private theorem reduction_mapCodes_converge_of_twoPoint
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
    {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
    {N : ℕ → ℕ} {μ : ∀ k, Measure (PointedMap (N k))} [∀ k, IsProbabilityMeasure (μ k)]
    {r : ℕ → ℝ}
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hStar : MapStarTwoPointIdentity L)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    ∃ Λ : ProbabilityMeasure MapCode, IsMapStarLaw L Λ ∧
      IsJointMapLimit μ r id Λ ∧
      Tendsto (fun k => rescaledMapLaw (μ k) (r k) (hr k)) atTop (𝓝 (Λ.map fun p => codeSpace p.2)) := by
  classical
  obtain ⟨hsubseq, hprops⟩ :=
    reduction_jointMapLimit_theorem23 hT hX hint hQ hN hμ hr hr' hB
  have hstar_of_limit : ∀ (φ : ℕ → ℕ) (Λ : ProbabilityMeasure MapCode),
      IsJointMapLimit μ r φ Λ → IsMapStarLaw L Λ := by
    intro φ Λ hΛ
    obtain ⟨hLab, hBound, -, -, hPair⟩ := hprops φ Λ hΛ
    have hLfst : (Λ : Measure MapCode).map Prod.fst =
        (L : Measure (D 1 ℝ × C(I, ℝ))) :=
      IsLabelledLaw.unique hLab hL
    have hZero := jointMapLimit_ae_dist_eq_zero_of_looptreeDist_eq_zero
      hT hX hint hQ hN μ hμ hr hr' hB hΛ
    have hD : ∀ᵐ p ∂(Λ : Measure MapCode), p.2 ∈ pseudometricCodes ∧
        (∀ s t : I, p.2 (s, t) ≤ mapDistCirc p.1.2 s t) ∧
        (∀ s t : I, looptreeDist 1 p.1.1 s t = 0 → p.2 (s, t) = 0) := by
      filter_upwards [hBound, hZero] with p hp hz
      exact ⟨hp.1, hp.2, hz⟩
    have hLoop : ∀ᵐ f ∂((L : Measure (D 1 ℝ × C(I, ℝ))).map Prod.fst),
        ∀ s t : I, looptreeDist 1 f s t = loopCode 1 f (s, t) := by
      rw [hL.map_fst_eq]
      exact ae_looptreeDist_eq_loopCode hT hX hint hQ
    exact isMapStarLaw_of_twoPoint hLfst hLoop hD hPair hStar
  obtain ⟨χ, Λ₀, hχ, hΛ₀⟩ := hsubseq id strictMono_id
  have hStarΛ₀ : IsMapStarLaw L Λ₀ := hstar_of_limit (id ∘ χ) Λ₀ hΛ₀
  have hfull : Tendsto (fun k => mapCodeLaw (μ k) (r k)) atTop (𝓝 Λ₀) := by
    by_contra hnot
    rw [not_tendsto_iff_exists_frequently_notMem] at hnot
    obtain ⟨U, hU, hfreq⟩ := hnot
    obtain ⟨φ, hφ_tendsto, hφ_not⟩ :=
      Filter.exists_seq_forall_of_frequently (l := atTop) hfreq
    obtain ⟨ψ, hψ_mono, hφψ_mono⟩ := strictMono_subseq_of_tendsto_atTop hφ_tendsto
    let η : ℕ → ℕ := φ ∘ ψ
    have hη_mono : StrictMono η := hφψ_mono
    have hη_not : ∀ n : ℕ, mapCodeLaw (μ (η n)) (r (η n)) ∉ U := fun n => hφ_not (ψ n)
    obtain ⟨χ', Λ', hχ'_mono, hΛ'⟩ := hsubseq η hη_mono
    have hStarΛ' : IsMapStarLaw L Λ' := hstar_of_limit (η ∘ χ') Λ' hΛ'
    have hEq : Λ₀ = Λ' := isMapStarLaw_unique_of_twoPoint hStar hStarΛ₀ hStarΛ'
    have hlim : Tendsto (fun j => mapCodeLaw (μ (η (χ' j))) (r (η (χ' j)))) atTop (𝓝 Λ₀) := by
      have h' := hΛ'.2
      rw [← hEq] at h'
      simpa [η] using h'
    have hev : ∀ᶠ j in atTop, mapCodeLaw (μ (η (χ' j))) (r (η (χ' j))) ∈ U :=
      hlim.eventually_mem hU
    obtain ⟨j, hj⟩ := hev.exists
    exact hη_not (χ' j) hj
  have hJoint : IsJointMapLimit μ r id Λ₀ := ⟨strictMono_id, by simpa using hfull⟩
  have hres : Tendsto (fun k => rescaledMapLaw (μ k) (r k) (hr k)) atTop
      (𝓝 (Λ₀.map fun p => codeSpace p.2)) := by
    obtain ⟨-, -, -, hresTend, -⟩ := hprops id Λ₀ hJoint
    simpa using hresTend
  exact ⟨Λ₀, hStarΛ₀, hJoint, hres⟩


section DiscreteMaps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
  {N : ℕ → ℕ} {μ : ∀ k, Measure (PointedMap (N k))} [∀ k, IsProbabilityMeasure (μ k)]
  {r : ℕ → ℝ}

/-- Theorem 2.3(5), Brownian case. -/
theorem reduction_mapCodes_converge_brownian (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (hBrownian : T.π = 0)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hBrownianTwoPoint : BrownianTwoPointIdentity L)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    ∃ Λ : ProbabilityMeasure MapCode, IsMapStarLaw L Λ ∧
      IsJointMapLimit μ r id Λ ∧
      Tendsto (fun k => rescaledMapLaw (μ k) (r k) (hr k)) atTop (𝓝 (Λ.map fun p => codeSpace p.2)) := by
  have _ := hBrownian
  exact reduction_mapCodes_converge_of_twoPoint hT hX hint hQ hL hBrownianTwoPoint
    hN hμ hr hr' hB

/-- Theorem 2.3(5), stable case. -/
theorem reduction_mapCodes_converge_stable (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {α c : ℝ} (hα : 1 < α ∧ α < 2) (hc : 0 < c)
    (hStable : ∀ q : ℝ, 0 ≤ q → T.psi q = c * q ^ α)
    (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    (hStableTwoPoint : StableTwoPointIdentity L)
    (hN : StrictMono N) (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q)) :
    ∃ Λ : ProbabilityMeasure MapCode, IsMapStarLaw L Λ ∧
      IsJointMapLimit μ r id Λ ∧
      Tendsto (fun k => rescaledMapLaw (μ k) (r k) (hr k)) atTop (𝓝 (Λ.map fun p => codeSpace p.2)) := by
  have _ := hα
  have _ := hc
  have _ := hStable
  exact reduction_mapCodes_converge_of_twoPoint hT hX hint hQ hL hStableTwoPoint
    hN hμ hr hr' hB

end DiscreteMaps

end LevyMaps
