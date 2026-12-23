module

public import LevyMaps.Proofs.Theorem12.LabelEstimates
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.CompactOpen

/-!
# Tightness of the interpolated labels of random words
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval BoundedContinuousFunction

variable {N : ℕ → ℕ} {r : ℕ → ℝ} {ν : ∀ j, Measure (Fin (N j) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)]

private lemma exists_pos_real_ofReal_le {b : ENNReal} (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ b := by
  by_cases htop : b = ⊤
  · exact ⟨1, one_pos, by simp [htop]⟩
  · have hpos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' htop
    refine ⟨b.toReal / 2, half_pos hpos, ?_⟩
    calc
      ENNReal.ofReal (b.toReal / 2) ≤ ENNReal.ofReal b.toReal :=
        ENNReal.ofReal_le_ofReal (by linarith)
      _ = b := ENNReal.ofReal_toReal htop

private lemma exists_bound_of_isCompact_continuousMap
    {K : Set C(I, ℝ)} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ f ∈ K, ∀ t : I, |f t| ≤ B := by
  have hKc : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous fun p : K × I => p.1.1 p.2 := by
    have h1 : Continuous fun p : K × I => p.1.1 := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : K × I => p.2 := continuous_snd
    exact (ContinuousEval.continuous_eval (F := C(I, ℝ)) (X := I) (Y := ℝ)).comp
      (h1.prodMk h2)
  have himg : IsCompact (Set.range fun p : K × I => p.1.1 p.2) := by
    simpa [Set.image_univ] using (isCompact_univ (X := K × I)).image hcont
  rcases himg.isBounded.subset_closedBall (0 : ℝ) with ⟨r, hr⟩
  refine ⟨|r| + 1, by positivity, ?_⟩
  intro f hf t
  have hmem : f t ∈ Set.range fun p : K × I => p.1.1 p.2 := ⟨(⟨f, hf⟩, t), rfl⟩
  have hd : dist (f t) (0 : ℝ) ≤ r := hr hmem
  have habs : |f t| ≤ r := by simpa [Real.dist_eq] using hd
  linarith [le_abs_self r]

private lemma exists_modulus_of_isCompact_continuousMap
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {K : Set C(X, ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f ∈ K, ∀ x y : X, dist x y ≤ δ → |f x - f y| ≤ ε := by
  have hKc : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous fun p : K × X => p.1.1 p.2 := by
    have h1 : Continuous fun p : K × X => p.1.1 := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : K × X => p.2 := continuous_snd
    exact (ContinuousEval.continuous_eval (F := C(X, ℝ)) (X := X) (Y := ℝ)).comp
      (h1.prodMk h2)
  have hunif : UniformContinuous fun p : K × X => p.1.1 p.2 :=
    CompactSpace.uniformContinuous_of_continuous hcont
  rw [Metric.uniformContinuous_iff_le] at hunif
  obtain ⟨δ, hδ, hmod⟩ := hunif ε hε
  refine ⟨δ, hδ, fun f hf x y hxy => ?_⟩
  have h : dist ((⟨f, hf⟩ : K), x) ((⟨f, hf⟩ : K), y) ≤ δ := by
    rw [Prod.dist_eq]
    simpa using hxy
  simpa [Real.dist_eq] using hmod h

private lemma exists_isCompact_moduli (δ : ℕ → ℝ) (hδ : ∀ p, 0 < δ p) (B : ℝ) :
    ∃ K : Set C(I, ℝ), IsCompact K ∧
      ∀ f : C(I, ℝ), (∀ t : I, |f t| ≤ B) →
        (∀ p : ℕ, ∀ x y : I, dist x y ≤ δ p → |f x - f y| ≤ 1 / (p + 1 : ℝ)) →
        f ∈ K := by
  let A : Set (BoundedContinuousFunction I ℝ) := {f | (∀ x : I, |f x| ≤ B) ∧
    ∀ p : ℕ, ∀ x y : I, dist x y ≤ δ p → |f x - f y| ≤ 1 / (p + 1 : ℝ)}
  have heval (x : I) : Continuous fun f : BoundedContinuousFunction I ℝ => f x :=
    (continuous_apply x).comp BoundedContinuousFunction.continuous_coe
  have hbound_closed : IsClosed {f : BoundedContinuousFunction I ℝ | ∀ x : I, |f x| ≤ B} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (heval x).abs continuous_const
  have hcond : IsClosed {f : BoundedContinuousFunction I ℝ | ∀ p : ℕ, ∀ x y : I,
      dist x y ≤ δ p → |f x - f y| ≤ 1 / (p + 1 : ℝ)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le ((heval x).sub (heval y)).abs continuous_const
  have hclosed : IsClosed A := hbound_closed.inter hcond
  have hbound (f : BoundedContinuousFunction I ℝ) (x : I) (hf : f ∈ A) :
      f x ∈ Set.Icc (-B) B := by
    exact abs_le.mp (hf.1 x)
  have heq : Equicontinuous ((↑) : A → I → ℝ) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt hε
    refine ⟨δ p, hδ p, ?_⟩
    intro y hy f
    change |f.1 x - f.1 y| < ε
    have hd : dist x y ≤ δ p := by
      rw [dist_comm]
      exact hy.le
    exact (f.2.2 p x y hd).trans_lt hp
  have hA : IsCompact A := BoundedContinuousFunction.arzela_ascoli₂
    (Set.Icc (-B) B) isCompact_Icc A hclosed hbound heq
  let e := ContinuousMap.isometryEquivBoundedOfCompact I ℝ
  refine ⟨e.symm '' A, hA.image e.symm.continuous, ?_⟩
  intro f hfb hfm
  refine ⟨e f, ⟨?_, ?_⟩, e.symm_apply_apply f⟩
  · intro x
    simpa [e] using hfb x
  · intro p x y hxy
    simpa [e] using hfm p x y hxy

private lemma isOpen_badBound (B : ℝ) :
    IsOpen {f : C(I, ℝ) | ∃ t : I, B < |f t|} := by
  have hset : {f : C(I, ℝ) | ∃ t : I, B < |f t|} =
      ⋃ t : I, {f : C(I, ℝ) | B < |f t|} := by
    ext f
    simp
  rw [hset]
  apply isOpen_iUnion
  intro t
  have hcont : Continuous fun f : C(I, ℝ) => |f t| :=
    (continuous_eval_const (F := C(I, ℝ)) t).abs
  exact isOpen_lt continuous_const hcont

private lemma isOpen_badModulus (δ B : ℝ) :
    IsOpen {f : C(I, ℝ) | ∃ x y : I, dist x y ≤ δ ∧ B < |f x - f y|} := by
  have hset : {f : C(I, ℝ) | ∃ x y : I, dist x y ≤ δ ∧ B < |f x - f y|} =
      ⋃ q : {q : I × I // dist q.1 q.2 ≤ δ},
        {f : C(I, ℝ) | B < |f q.1.1 - f q.1.2|} := by
    ext f
    constructor
    · rintro ⟨x, y, hxy, hB⟩
      exact Set.mem_iUnion.mpr ⟨⟨(x, y), hxy⟩, hB⟩
    · intro hf
      rcases Set.mem_iUnion.mp hf with ⟨q, hq⟩
      exact ⟨q.1.1, q.1.2, q.2, hq⟩
  rw [hset]
  apply isOpen_iUnion
  intro q
  have h1 : Continuous fun f : C(I, ℝ) => f q.1.1 :=
    continuous_eval_const (F := C(I, ℝ)) q.1.1
  have h2 : Continuous fun f : C(I, ℝ) => f q.1.2 :=
    continuous_eval_const (F := C(I, ℝ)) q.1.2
  have hcont : Continuous fun f : C(I, ℝ) => |f q.1.1 - f q.1.2| := (h1.sub h2).abs
  exact isOpen_lt continuous_const hcont

/-- The laws of the interpolated labels of random words, divided by `√(2 r)`, are tight. -/
theorem isTightMeasureSet_gridPath_labels (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q) :
    IsTightMeasureSet (range fun j => (labelledWordLaw (ν j) (m j)).map
      fun w => gridPath (N j) fun i => (w.2 i : ℝ) / √(2 * r j)) := by
  classical
  let Z : ∀ j, ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ) → C(I, ℝ) :=
    fun j w => gridPath (N j) fun i => (w.2 i : ℝ) / √(2 * r j)
  let P : ℕ → Measure C(I, ℝ) := fun j => (labelledWordLaw (ν j) (m j)).map (Z j)
  change IsTightMeasureSet (range P)
  have hZmeas (j : ℕ) : Measurable (Z j) := by
    have hlabels : Measurable (fun w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ) =>
        fun i : ℕ => (w.2 i : ℝ) / √(2 * r j)) := by
      rw [measurable_pi_iff]
      intro i
      have hcast : Measurable (fun x : ℤ => (x : ℝ)) := measurable_of_countable _
      exact (hcast.comp ((measurable_pi_apply i).comp measurable_snd)).div_const _
    exact (measurable_gridPath (N j)).comp hlabels
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro μ ⟨j, rfl⟩
    rw [Set.compl_empty, measure_univ]
    exact hε1
  · have hhalf_pos : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    have hhalf_ne : ε / 2 ≠ 0 := hhalf_pos.ne'
    obtain ⟨b, hb_pos, hbsum⟩ := ENNReal.exists_pos_sum_of_countable' hhalf_ne ℕ
    obtain ⟨ηB, hηB_pos, hηB_le⟩ := exists_pos_real_ofReal_le (b := ε / 2) hhalf_pos
    obtain ⟨B0, hB0_pos, hB0_ev⟩ :=
      exists_eventually_measure_gridPath_bound
        (N := N) (r := r) (ν := ν) hN hr hsum hbdd m hpath (η := ηB) hηB_pos
    obtain ⟨JB, hJB⟩ := eventually_atTop.mp hB0_ev
    have hsmall (j : ℕ) :
        ∃ Bj : ℝ, j < JB → 0 < Bj ∧
          P j {f : C(I, ℝ) | ∃ t : I, Bj < |f t|} ≤ ε / 2 := by
      by_cases hj : j < JB
      · have htight : IsTightMeasureSet ({P j} : Set (Measure C(I, ℝ))) :=
          isTightMeasureSet_singleton
        obtain ⟨K, hK, hKμ⟩ :=
          isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight (ε / 2) hhalf_pos
        have hKP : P j Kᶜ ≤ ε / 2 := by simpa using hKμ (P j) (Set.mem_singleton _)
        obtain ⟨Bj, hBj_pos, hBj_bdd⟩ := exists_bound_of_isCompact_continuousMap hK
        refine ⟨Bj, fun _ => ⟨hBj_pos, ?_⟩⟩
        have hsub : {f : C(I, ℝ) | ∃ t : I, Bj < |f t|} ⊆ Kᶜ := by
          intro f hf hfK
          obtain ⟨t, ht⟩ := hf
          have hle := hBj_bdd f hfK t
          linarith
        exact (measure_mono hsub).trans hKP
      · exact ⟨1, fun h => absurd h hj⟩
    choose Bsmall hBsmall using hsmall
    let B : ℝ := B0 + ∑ j ∈ Finset.range JB, |Bsmall j|
    have hB_pos : 0 < B := by
      have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range JB, |Bsmall j| :=
        Finset.sum_nonneg fun j _ => abs_nonneg _
      dsimp [B]
      linarith
    have hB_ge_B0 : B0 ≤ B := by
      have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range JB, |Bsmall j| :=
        Finset.sum_nonneg fun j _ => abs_nonneg _
      dsimp [B]
      linarith
    have hB_ge_small (j : ℕ) (hj : j < JB) : Bsmall j ≤ B := by
      have hle : |Bsmall j| ≤ ∑ l ∈ Finset.range JB, |Bsmall l| :=
        Finset.single_le_sum (fun l _ => abs_nonneg (Bsmall l)) (Finset.mem_range.mpr hj)
      have hpos : 0 < Bsmall j := (hBsmall j hj).1
      have habs : Bsmall j = |Bsmall j| := (abs_of_pos hpos).symm
      dsimp [B]
      linarith
    let badBound : Set C(I, ℝ) := {f | ∃ t : I, B < |f t|}
    have hbound_all (j : ℕ) : P j badBound ≤ ε / 2 := by
      by_cases hj : j < JB
      · have hsub : badBound ⊆ {f : C(I, ℝ) | ∃ t : I, Bsmall j < |f t|} := by
          intro f hf
          obtain ⟨t, ht⟩ := hf
          have hle := hB_ge_small j hj
          exact ⟨t, by linarith⟩
        exact (measure_mono hsub).trans (hBsmall j hj).2
      · have hjge : JB ≤ j := le_of_not_gt hj
        have hB0 : labelledWordLaw (ν j) (m j)
            {w | ∃ t : I, B0 < |gridPath (N j)
              (fun i => (w.2 i : ℝ) / √(2 * r j)) t|} ≤ ENNReal.ofReal ηB := hJB j hjge
        have hmap : P j {f : C(I, ℝ) | ∃ t : I, B0 < |f t|} =
            labelledWordLaw (ν j) (m j)
              {w | ∃ t : I, B0 < |gridPath (N j)
                (fun i => (w.2 i : ℝ) / √(2 * r j)) t|} := by
          rw [Measure.map_apply (hZmeas j) (isOpen_badBound B0).measurableSet]
          rfl
        have hsub : badBound ⊆ {f : C(I, ℝ) | ∃ t : I, B0 < |f t|} := by
          intro f hf
          obtain ⟨t, ht⟩ := hf
          exact ⟨t, by linarith [hB_ge_B0]⟩
        exact (measure_mono hsub).trans (hmap.trans_le (hB0.trans hηB_le))
    have hprob (p : ℕ) :
        ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∀ j ≥ J,
          labelledWordLaw (ν j) (m j)
            {w | ∃ s t : I, dist s t ≤ δ ∧
              1 / (p + 1 : ℝ) < |Z j w s - Z j w t|} ≤ b p := by
      obtain ⟨ηp, hηp_pos, hηp_le⟩ := exists_pos_real_ofReal_le (b := b p) (hb_pos p)
      obtain ⟨δ, hδ_pos, hδ_ev⟩ :=
        exists_eventually_measure_gridPath_modulus
          (N := N) (r := r) (ν := ν) hN hr hsum hbdd m hpath
          (ε := 1 / (p + 1 : ℝ)) (by positivity) (η := ηp) hηp_pos
      obtain ⟨J, hJ⟩ := eventually_atTop.mp hδ_ev
      refine ⟨δ, hδ_pos, J, fun j hj => ?_⟩
      have h := hJ j hj
      simpa [Z] using h.trans hηp_le
    choose δprob hδprob_pos Jprob hJprob using hprob
    have hsmallmod (p j : ℕ) (hj : j < Jprob p) :
        ∃ δ > 0, labelledWordLaw (ν j) (m j)
          {w | ∃ s t : I, dist s t ≤ δ ∧
            1 / (p + 1 : ℝ) < |Z j w s - Z j w t|} ≤ b p := by
      have htight : IsTightMeasureSet ({P j} : Set (Measure C(I, ℝ))) :=
        isTightMeasureSet_singleton
      obtain ⟨K, hK, hKμ⟩ :=
        isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight (b p) (hb_pos p)
      have hKP : P j Kᶜ ≤ b p := by simpa using hKμ (P j) (Set.mem_singleton _)
      obtain ⟨δ, hδ_pos, hδ_mod⟩ :=
        exists_modulus_of_isCompact_continuousMap hK
          (show 0 < (1 : ℝ) / (p + 1 : ℝ) by positivity)
      refine ⟨δ, hδ_pos, ?_⟩
      let bad : Set C(I, ℝ) := {f | ∃ s t : I, dist s t ≤ δ ∧
        1 / (p + 1 : ℝ) < |f s - f t|}
      have hsub : (Z j ⁻¹' bad) ⊆ Z j ⁻¹' Kᶜ := by
        intro w hw
        rw [Set.mem_preimage, Set.mem_compl_iff]
        intro hKmem
        obtain ⟨s, t, hst, hgt⟩ := hw
        have hle := hδ_mod (Z j w) hKmem s t hst
        linarith
      have hpre : P j Kᶜ = labelledWordLaw (ν j) (m j) (Z j ⁻¹' Kᶜ) := by
        rw [Measure.map_apply (hZmeas j) hK.isClosed.measurableSet.compl]
      have hle : labelledWordLaw (ν j) (m j) (Z j ⁻¹' bad) ≤ b p := by
        calc
          labelledWordLaw (ν j) (m j) (Z j ⁻¹' bad)
              ≤ labelledWordLaw (ν j) (m j) (Z j ⁻¹' Kᶜ) := measure_mono hsub
          _ = P j Kᶜ := hpre.symm
          _ ≤ b p := hKP
      simpa [bad, Set.preimage] using hle
    have hsmallmod' (p j : ℕ) :
        ∃ δ : ℝ, j < Jprob p → 0 < δ ∧
          labelledWordLaw (ν j) (m j)
            {w | ∃ s t : I, dist s t ≤ δ ∧
              1 / (p + 1 : ℝ) < |Z j w s - Z j w t|} ≤ b p := by
      by_cases hj : j < Jprob p
      · obtain ⟨δ, hδ_pos, hδ_le⟩ := hsmallmod p j hj
        exact ⟨δ, fun _ => ⟨hδ_pos, hδ_le⟩⟩
      · exact ⟨1, fun h => absurd h hj⟩
    choose δsingle hδsingle using hsmallmod'
    let scale : ℕ → ℕ → ℝ := fun p j => if j < Jprob p then δsingle p j else δprob p
    have hscale_pos (p j : ℕ) : 0 < scale p j := by
      unfold scale
      split_ifs with h
      · exact (hδsingle p j h).1
      · exact hδprob_pos p
    let δ' : ℕ → ℝ := fun p =>
      (Finset.range (Jprob p + 1)).inf'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (Jprob p))) (scale p)
    have hδ'_pos (p : ℕ) : 0 < δ' p := by
      dsimp only [δ']
      rw [Finset.lt_inf'_iff]
      intro j _
      exact hscale_pos p j
    have hδ'_le_prob (p : ℕ) : δ' p ≤ δprob p := by
      have hmem : Jprob p ∈ Finset.range (Jprob p + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_self _)
      have hle := Finset.inf'_le (scale p) hmem
      simpa [scale] using hle
    have hδ'_le_small (p j : ℕ) (hj : j < Jprob p) : δ' p ≤ δsingle p j := by
      have hmem : j ∈ Finset.range (Jprob p + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_lt hj)
      have hle := Finset.inf'_le (scale p) hmem
      simpa [scale, hj] using hle
    have hmod_bound (p j : ℕ) :
        labelledWordLaw (ν j) (m j)
          {w | ∃ s t : I, dist s t ≤ δ' p ∧
            1 / (p + 1 : ℝ) < |Z j w s - Z j w t|} ≤ b p := by
      by_cases hj : j < Jprob p
      · have hsub : {w | ∃ s t : I, dist s t ≤ δ' p ∧
            1 / (p + 1 : ℝ) < |Z j w s - Z j w t|} ⊆
            {w | ∃ s t : I, dist s t ≤ δsingle p j ∧
              1 / (p + 1 : ℝ) < |Z j w s - Z j w t|} := by
          intro w hw
          obtain ⟨s, t, hst, hgt⟩ := hw
          exact ⟨s, t, hst.trans (hδ'_le_small p j hj), hgt⟩
        exact (measure_mono hsub).trans (hδsingle p j hj).2
      · have hjge : Jprob p ≤ j := le_of_not_gt hj
        have hbase : labelledWordLaw (ν j) (m j)
            {w | ∃ s t : I, dist s t ≤ δprob p ∧
              1 / (p + 1 : ℝ) < |Z j w s - Z j w t|} ≤ b p := by
          simpa [Z] using hJprob p j hjge
        have hsub : {w | ∃ s t : I, dist s t ≤ δ' p ∧
            1 / (p + 1 : ℝ) < |Z j w s - Z j w t|} ⊆
            {w | ∃ s t : I, dist s t ≤ δprob p ∧
              1 / (p + 1 : ℝ) < |Z j w s - Z j w t|} := by
          intro w hw
          obtain ⟨s, t, hst, hgt⟩ := hw
          exact ⟨s, t, hst.trans (hδ'_le_prob p), hgt⟩
        exact (measure_mono hsub).trans hbase
    obtain ⟨Kbig, hKbig_compact, hKbig_contains⟩ :=
      exists_isCompact_moduli δ' hδ'_pos B
    refine ⟨Kbig, hKbig_compact, ?_⟩
    rintro μ ⟨j, rfl⟩
    have hKmeas : MeasurableSet Kbigᶜ := hKbig_compact.isClosed.measurableSet.compl
    have hpre : P j Kbigᶜ = labelledWordLaw (ν j) (m j) (Z j ⁻¹' Kbigᶜ) := by
      rw [Measure.map_apply (hZmeas j) hKmeas]
    let badMod : ℕ → Set C(I, ℝ) := fun p =>
      {f : C(I, ℝ) | ∃ s t : I, dist s t ≤ δ' p ∧ 1 / (p + 1 : ℝ) < |f s - f t|}
    have hsub : (Z j ⁻¹' Kbigᶜ) ⊆
        (Z j ⁻¹' badBound) ∪ ⋃ p : ℕ, Z j ⁻¹' badMod p := by
      intro w hw
      by_contra hnot
      have hnotBound : Z j w ∉ badBound := by
        intro hmem
        exact hnot (Set.mem_union_left _ (Set.mem_preimage.mpr hmem))
      have hnotMod : ∀ p, Z j w ∉ badMod p := by
        intro p hmem
        apply hnot
        apply Set.mem_union_right
        rw [Set.mem_iUnion]
        exact ⟨p, Set.mem_preimage.mpr hmem⟩
      have hbound : ∀ t : I, |Z j w t| ≤ B := by
        intro t
        by_contra hgt
        exact hnotBound ⟨t, lt_of_not_ge hgt⟩
      have hmod : ∀ p : ℕ, ∀ s t : I, dist s t ≤ δ' p →
          |Z j w s - Z j w t| ≤ 1 / (p + 1 : ℝ) := by
        intro p s t hst
        by_contra hgt
        exact hnotMod p ⟨s, t, hst, lt_of_not_ge hgt⟩
      exact hw (hKbig_contains (Z j w) hbound hmod)
    have hbound_map : labelledWordLaw (ν j) (m j) (Z j ⁻¹' badBound) ≤ ε / 2 := by
      have hmap : P j badBound = labelledWordLaw (ν j) (m j) (Z j ⁻¹' badBound) := by
        rw [Measure.map_apply (hZmeas j) (isOpen_badBound B).measurableSet]
      rw [← hmap]
      exact hbound_all j
    have hunion : labelledWordLaw (ν j) (m j) (⋃ p : ℕ, Z j ⁻¹' badMod p) ≤
        ∑' p, b p := by
      calc
        labelledWordLaw (ν j) (m j) (⋃ p : ℕ, Z j ⁻¹' badMod p)
            ≤ ∑' p, labelledWordLaw (ν j) (m j) (Z j ⁻¹' badMod p) :=
              measure_iUnion_le _
        _ ≤ ∑' p, b p := ENNReal.tsum_le_tsum fun p => by
              simpa [badMod] using hmod_bound p j
    calc
      P j Kbigᶜ = labelledWordLaw (ν j) (m j) (Z j ⁻¹' Kbigᶜ) := hpre
      _ ≤ labelledWordLaw (ν j) (m j)
          (Z j ⁻¹' badBound ∪ ⋃ p : ℕ, Z j ⁻¹' badMod p) := measure_mono hsub
      _ ≤ labelledWordLaw (ν j) (m j) (Z j ⁻¹' badBound) +
          labelledWordLaw (ν j) (m j) (⋃ p : ℕ, Z j ⁻¹' badMod p) :=
            measure_union_le _ _
      _ ≤ ε / 2 + ∑' p, b p := add_le_add hbound_map hunion
      _ ≤ ε / 2 + ε / 2 := add_le_add le_rfl (le_of_lt hbsum)
      _ = ε := ENNReal.add_halves ε

end LevyMaps
