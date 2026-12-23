module

public import LevyMaps.Statements.MapLimitDefinitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The chain distance
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

private instance chainDistance_volumeOpenPos : Measure.IsOpenPosMeasure (volume : Measure I) := by
  constructor
  intro U hU hUne
  rw [unitInterval.volume_apply]
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  rcases lt_or_eq_of_le x.2.2 with hxlt | hxeq
  · let δ : ℝ := min (ε / 2) ((1 - (x : ℝ)) / 2)
    have hδpos : 0 < δ := by
      dsimp [δ]
      exact lt_min (by positivity) (by linarith [hxlt])
    have hδeps : δ ≤ ε / 2 := min_le_left _ _
    have hδright : δ ≤ (1 - (x : ℝ)) / 2 := min_le_right _ _
    let yval : ℝ := (x : ℝ) + δ
    have hy_mem : yval ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · linarith [x.2.1, hδpos]
      · linarith [hδright]
    let y : I := ⟨yval, hy_mem⟩
    have hydist : dist y x < ε := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hyx : yval - (x : ℝ) = δ := by ring
      rw [hyx, abs_of_pos hδpos]
      linarith
    have hsub : Set.Ioo (x : ℝ) yval ⊆ ((↑) : I → ℝ) '' U := by
      intro z hz
      have hz0 : 0 ≤ z := le_of_lt (lt_of_le_of_lt x.2.1 hz.1)
      have hz1 : z ≤ 1 := le_of_lt (lt_of_lt_of_le hz.2 hy_mem.2)
      let zI : I := ⟨z, ⟨hz0, hz1⟩⟩
      have hzdist : dist zI x < ε := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hzpos : 0 < z - (x : ℝ) := by linarith [hz.1]
        rw [abs_of_pos hzpos]
        linarith [hz.2, hδeps]
      exact ⟨zI, hball hzdist, rfl⟩
    have hne : (Set.Ioo (x : ℝ) yval).Nonempty := by
      refine ⟨((x : ℝ) + yval) / 2, ?_⟩
      constructor <;> linarith [hδpos]
    have hpos : 0 < volume (Set.Ioo (x : ℝ) yval) :=
      isOpen_Ioo.measure_pos (volume : Measure ℝ) hne
    intro hzero
    exact (ne_of_gt hpos) (measure_mono_null hsub hzero)
  · let δ : ℝ := min (ε / 2) ((x : ℝ) / 2)
    have hδpos : 0 < δ := by
      dsimp [δ]
      have hxpos : 0 < (x : ℝ) := by linarith [hxeq]
      exact lt_min (by positivity) (by positivity)
    have hδeps : δ ≤ ε / 2 := min_le_left _ _
    have hδleft : δ ≤ (x : ℝ) / 2 := min_le_right _ _
    let yval : ℝ := (x : ℝ) - δ
    have hy_mem : yval ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · linarith [hδleft, hxeq]
      · linarith [hδpos, hxeq]
    let y : I := ⟨yval, hy_mem⟩
    have hydist : dist y x < ε := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hyx : yval - (x : ℝ) = -δ := by ring
      rw [hyx, abs_neg, abs_of_pos hδpos]
      linarith
    have hsub : Set.Ioo yval (x : ℝ) ⊆ ((↑) : I → ℝ) '' U := by
      intro z hz
      have hz0 : 0 ≤ z := le_of_lt (lt_of_le_of_lt hy_mem.1 hz.1)
      have hz1 : z ≤ 1 := le_of_lt (lt_of_lt_of_le hz.2 (by linarith [hxeq]))
      let zI : I := ⟨z, ⟨hz0, hz1⟩⟩
      have hzdist : dist zI x < ε := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hzlt : z - (x : ℝ) < 0 := by linarith [hz.2]
        rw [abs_of_neg hzlt]
        linarith [hz.1, hδeps]
      exact ⟨zI, hball hzdist, rfl⟩
    have hne : (Set.Ioo yval (x : ℝ)).Nonempty := by
      refine ⟨(yval + (x : ℝ)) / 2, ?_⟩
      constructor <;> linarith [hδpos]
    have hpos : 0 < volume (Set.Ioo yval (x : ℝ)) :=
      isOpen_Ioo.measure_pos (volume : Measure ℝ) hne
    intro hzero
    exact (ne_of_gt hpos) (measure_mono_null hsub hzero)

private lemma ae_eq_of_le_of_identDistrib {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f g : α → ℝ}
    (hdist : IdentDistrib f g μ μ) (hle : f ≤ᵐ[μ] g) : f =ᵐ[μ] g := by
  have hcomp : IdentDistrib (Real.arctan ∘ f) (Real.arctan ∘ g) μ μ :=
    hdist.comp Real.continuous_arctan.measurable
  have hmeasf : AEStronglyMeasurable (Real.arctan ∘ f) μ :=
    (Real.continuous_arctan.measurable.comp_aemeasurable
      hdist.aemeasurable_fst).aestronglyMeasurable
  have hmeasg : AEStronglyMeasurable (Real.arctan ∘ g) μ :=
    (Real.continuous_arctan.measurable.comp_aemeasurable
      hdist.aemeasurable_snd).aestronglyMeasurable
  have hintf : Integrable (Real.arctan ∘ f) μ := by
    refine Integrable.of_bound hmeasf (Real.pi / 2) ?_
    filter_upwards with x
    have hmem := Real.arctan_mem_Ioo (f x)
    rw [Real.norm_eq_abs]
    change |Real.arctan (f x)| ≤ Real.pi / 2
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2]
  have hintg : Integrable (Real.arctan ∘ g) μ := by
    refine Integrable.of_bound hmeasg (Real.pi / 2) ?_
    filter_upwards with x
    have hmem := Real.arctan_mem_Ioo (g x)
    rw [Real.norm_eq_abs]
    change |Real.arctan (g x)| ≤ Real.pi / 2
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2]
  have hle' : (Real.arctan ∘ f) ≤ᵐ[μ] (Real.arctan ∘ g) := by
    filter_upwards [hle] with x hx
    exact Real.arctan_mono hx
  have heq : Real.arctan ∘ f =ᵐ[μ] Real.arctan ∘ g :=
    (integral_eq_iff_of_ae_le hintf hintg hle').mp hcomp.integral_eq
  filter_upwards [heq] with x hx
  exact Real.arctan_injective hx

private lemma identDistrib_comp_of_map_eq {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {q : α → β} (hqm : Measurable q)
    (hq : Measure.map q μ = ν) {f g : β → γ}
    (h : IdentDistrib f g ν ν) : IdentDistrib (f ∘ q) (g ∘ q) μ μ := by
  have hf' : AEMeasurable f (Measure.map q μ) := by
    simpa [hq] using h.aemeasurable_fst
  have hg' : AEMeasurable g (Measure.map q μ) := by
    simpa [hq] using h.aemeasurable_snd
  have hfμ : AEMeasurable (f ∘ q) μ := hf'.comp_aemeasurable hqm.aemeasurable
  have hgμ : AEMeasurable (g ∘ q) μ := hg'.comp_aemeasurable hqm.aemeasurable
  have hmapf : Measure.map (f ∘ q) μ = Measure.map f ν := by
    have hm := AEMeasurable.map_map_of_aemeasurable hf' hqm.aemeasurable
    rw [hq] at hm
    exact hm.symm
  have hmapg : Measure.map (g ∘ q) μ = Measure.map g ν := by
    have hm := AEMeasurable.map_map_of_aemeasurable hg' hqm.aemeasurable
    rw [hq] at hm
    exact hm.symm
  refine ⟨hfμ, hgμ, ?_⟩
  rw [hmapf, hmapg, h.map_eq]

private lemma mapDistCirc_nonneg (z : C(I, ℝ)) (s t : I) : 0 ≤ mapDistCirc z s t := by
  have hbdAll : BddBelow (z '' (Set.univ : Set I)) :=
    isCompact_univ.bddBelow_image z.continuous.continuousOn
  have hbdA : BddBelow (z '' uIcc s t) :=
    hbdAll.mono (Set.image_mono (Set.subset_univ _))
  have hbdB : BddBelow (z '' (Iic (min s t) ∪ Ici (max s t))) :=
    hbdAll.mono (Set.image_mono (Set.subset_univ _))
  have hA_s : sInf (z '' uIcc s t) ≤ z s :=
    csInf_le hbdA ⟨s, by simp, rfl⟩
  have hA_t : sInf (z '' uIcc s t) ≤ z t :=
    csInf_le hbdA ⟨t, by simp, rfl⟩
  have hs_mem : s ∈ Iic (min s t) ∪ Ici (max s t) := by
    rcases le_total s t with hst | hts
    · left
      simp [min_eq_left hst]
    · right
      simp [max_eq_left hts]
  have ht_mem : t ∈ Iic (min s t) ∪ Ici (max s t) := by
    rcases le_total s t with hst | hts
    · right
      simp [max_eq_right hst]
    · left
      simp [min_eq_right hts]
  have hB_s : sInf (z '' (Iic (min s t) ∪ Ici (max s t))) ≤ z s :=
    csInf_le hbdB ⟨s, hs_mem, rfl⟩
  have hB_t : sInf (z '' (Iic (min s t) ∪ Ici (max s t))) ≤ z t :=
    csInf_le hbdB ⟨t, ht_mem, rfl⟩
  have hmax_s : max (sInf (z '' uIcc s t))
      (sInf (z '' (Iic (min s t) ∪ Ici (max s t)))) ≤ z s :=
    max_le hA_s hB_s
  have hmax_t : max (sInf (z '' uIcc s t))
      (sInf (z '' (Iic (min s t) ∪ Ici (max s t)))) ≤ z t :=
    max_le hA_t hB_t
  unfold mapDistCirc
  linarith

private lemma mapDistCirc_comm (z : C(I, ℝ)) (s t : I) :
    mapDistCirc z s t = mapDistCirc z t s := by
  simp [mapDistCirc, uIcc_comm, min_comm, max_comm, add_comm]

private lemma tendsto_mapDistCirc_diag (z : C(I, ℝ)) (s : I) :
    Tendsto (fun t : I => mapDistCirc z s t) (𝓝 s) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  have huc : UniformContinuous z :=
    CompactSpace.uniformContinuous_of_continuous z.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hz⟩ := huc (ε / 4) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  have hnonneg := mapDistCirc_nonneg z s t
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hzt : z t - z s < ε / 4 := by
    have hdist := hz (a := t) (b := s) ht
    rw [Real.dist_eq] at hdist
    linarith [abs_lt.mp hdist]
  have hInf : z s - ε / 4 ≤ sInf (z '' uIcc s t) := by
    apply le_csInf
    · refine ⟨z s, ?_⟩
      exact ⟨s, by simp, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      have hu_real : (u : ℝ) ∈ uIcc (s : ℝ) (t : ℝ) := by
        simpa [Set.mem_uIcc] using hu
      have hdu : dist (s : ℝ) u ≤ dist (s : ℝ) t :=
        Real.dist_left_le_of_mem_uIcc hu_real
      have hduI : dist u s ≤ dist t s := by
        simpa [Subtype.dist_eq, dist_comm] using hdu
      have hzu := hz (a := u) (b := s) (lt_of_le_of_lt hduI ht)
      rw [Real.dist_eq] at hzu
      linarith [abs_lt.mp hzu]
  unfold mapDistCirc
  have hmax : sInf (z '' uIcc s t) ≤
      max (sInf (z '' uIcc s t))
        (sInf (z '' (Iic (min s t) ∪ Ici (max s t)))) :=
    le_max_left _ _
  linarith

private lemma mapDistStar_extension_bound {f : D 1 ℝ} {z : C(I, ℝ)}
    (hdiag : ∀ x : I, looptreeDist 1 f x x = 0) (s s' t t' : I) :
    mapDistStar f z s' t' ≤
      mapDistStar f z s t + mapDistCirc z s' s + mapDistCirc z t t' := by
  let S : Set ℝ := {c : ℝ | ∃ (n : ℕ) (u v : Fin (n + 1) → I),
    u 0 = s ∧ v (Fin.last n) = t ∧
    (∀ i : Fin n, looptreeDist 1 f (v i.castSucc) (u i.succ) = 0) ∧
    c = ∑ i, mapDistCirc z (u i) (v i)}
  let S' : Set ℝ := {c : ℝ | ∃ (n : ℕ) (u v : Fin (n + 1) → I),
    u 0 = s' ∧ v (Fin.last n) = t' ∧
    (∀ i : Fin n, looptreeDist 1 f (v i.castSucc) (u i.succ) = 0) ∧
    c = ∑ i, mapDistCirc z (u i) (v i)}
  change sInf S' ≤ sInf S + mapDistCirc z s' s + mapDistCirc z t t'
  have hneS : S.Nonempty := by
    refine ⟨mapDistCirc z s t, 0, fun _ => s, fun _ => t, rfl, rfl, ?_, by simp⟩
    intro i
    exact Fin.elim0 i
  have hbddS' : BddBelow S' := by
    refine ⟨0, ?_⟩
    rintro c ⟨n, u, v, -, -, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => mapDistCirc_nonneg z (u i) (v i)
  have hlow : sInf S' - mapDistCirc z s' s - mapDistCirc z t t' ≤ sInf S := by
    apply le_csInf hneS
    rintro c ⟨n, u, v, hu, hv, hfree, rfl⟩
    let u'' : Fin (n + 3) → I := Fin.cons s' (Fin.snoc u t)
    let v'' : Fin (n + 3) → I := Fin.cons s (Fin.snoc v t')
    have hv'' : ∀ j : Fin (n + 1), v'' ((Fin.succ j).castSucc) = v j := by
      intro j
      rw [← Fin.succ_castSucc j]
      simp only [v'', Fin.cons_succ, Fin.snoc_castSucc]
    have hfree'' : ∀ i : Fin (n + 2),
        looptreeDist 1 f (v'' i.castSucc) (u'' i.succ) = 0 := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [u'', v'', hu] using hdiag s
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · have huj : u'' (Fin.succ (Fin.succ (Fin.last n))) = t := by
            dsimp only [u'']
            rw [Fin.cons_succ]
            rw [show (Fin.last n).succ = Fin.last (n + 1) from Fin.succ_last n,
              Fin.snoc_last]
          rw [hv'' (Fin.last n), huj, hv]
          exact hdiag t
        · intro k
          have huk : u'' (Fin.succ (Fin.succ (Fin.castSucc k))) = u k.succ := by
            dsimp only [u'']
            rw [Fin.cons_succ, Fin.succ_castSucc k, Fin.snoc_castSucc]
          rw [hv'' (Fin.castSucc k), huk]
          exact hfree k
    have hsum :
        (∑ i : Fin (n + 3), mapDistCirc z (u'' i) (v'' i)) =
          mapDistCirc z s' s + (∑ i : Fin (n + 1), mapDistCirc z (u i) (v i)) +
            mapDistCirc z t t' := by
      let F : Fin (n + 3) → ℝ := fun i => mapDistCirc z (u'' i) (v'' i)
      calc
        (∑ i : Fin (n + 3), mapDistCirc z (u'' i) (v'' i))
            = F 0 + ∑ i : Fin (n + 2), F (Fin.succ i) :=
              Fin.sum_univ_succ (f := F)
        _ = F 0 + ((∑ j : Fin (n + 1), F (Fin.succ (Fin.castSucc j))) +
              F (Fin.succ (Fin.last (n + 1)))) := by
              rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 2) => F (Fin.succ i))]
        _ = mapDistCirc z s' s +
              (∑ i : Fin (n + 1), mapDistCirc z (u i) (v i)) +
                mapDistCirc z t t' := by
              simp [F, u'', v'', add_assoc]
    have hmem : mapDistCirc z s' s +
        (∑ i : Fin (n + 1), mapDistCirc z (u i) (v i)) +
          mapDistCirc z t t' ∈ S' := by
      refine ⟨n + 2, u'', v'', ?_, ?_, hfree'', ?_⟩
      · simp [u'']
      · simp [v'']
      · rw [hsum]
    have hle : sInf S' ≤ mapDistCirc z s' s +
        (∑ i : Fin (n + 1), mapDistCirc z (u i) (v i)) +
          mapDistCirc z t t' :=
      csInf_le hbddS' hmem
    linarith
  linarith

private lemma continuous_mapDistStar {f : D 1 ℝ} {z : C(I, ℝ)}
    (hdiag : ∀ x : I, looptreeDist 1 f x x = 0) :
    Continuous (fun p : I × I => mapDistStar f z p.1 p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨s, t⟩ ε hε
  have hst : Tendsto (fun x : I => mapDistCirc z s x) (𝓝 s) (𝓝 0) :=
    tendsto_mapDistCirc_diag z s
  have htt : Tendsto (fun x : I => mapDistCirc z t x) (𝓝 t) (𝓝 0) :=
    tendsto_mapDistCirc_diag z t
  rw [Metric.tendsto_nhds_nhds] at hst htt
  obtain ⟨δs, hδs, hs⟩ := hst (ε / 4) (by positivity)
  obtain ⟨δt, hδt, ht⟩ := htt (ε / 4) (by positivity)
  refine ⟨min δs δt, lt_min hδs hδt, ?_⟩
  rintro ⟨s', t'⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hs' : dist s' s < δs := lt_of_lt_of_le hdist.1 (min_le_left _ _)
  have ht' : dist t' t < δt := lt_of_lt_of_le hdist.2 (min_le_right _ _)
  have hcs_abs := hs hs'
  have hct_abs := ht ht'
  have hcs : mapDistCirc z s s' < ε / 4 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mapDistCirc_nonneg z s s')] at hcs_abs
    exact hcs_abs
  have hct : mapDistCirc z t t' < ε / 4 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mapDistCirc_nonneg z t t')] at hct_abs
    exact hct_abs
  have hcs' : mapDistCirc z s' s < ε / 4 := by
    rwa [mapDistCirc_comm z s' s]
  have hct' : mapDistCirc z t' t < ε / 4 := by
    rwa [mapDistCirc_comm z t' t]
  have hfwd := mapDistStar_extension_bound (z := z) hdiag s s' t t'
  have hrev := mapDistStar_extension_bound (z := z) hdiag s' s t' t
  have hsub1 : mapDistStar f z s' t' - mapDistStar f z s t < ε := by
    linarith
  have hsub2 : mapDistStar f z s t - mapDistStar f z s' t' < ε := by
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma chain_cost_bound {f : D 1 ℝ} {z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hD : D ∈ pseudometricCodes)
    (hbound : ∀ s t : I, D (s, t) ≤ mapDistCirc z s t)
    (hzero : ∀ s t : I, looptreeDist 1 f s t = 0 → D (s, t) = 0)
    (n : ℕ) (u v : Fin (n + 1) → I)
    (hfree : ∀ i : Fin n, looptreeDist 1 f (v i.castSucc) (u i.succ) = 0) :
    D (u 0, v (Fin.last n)) ≤ ∑ i : Fin (n + 1), mapDistCirc z (u i) (v i) := by
  induction n with
  | zero =>
      simpa using hbound (u 0) (v (Fin.last 0))
  | succ n ih =>
      have hprefix :
          D (u 0, v (Fin.castSucc (Fin.last n))) ≤
            ∑ i : Fin (n + 1), mapDistCirc z (u i.castSucc) (v i.castSucc) := by
        refine ih (fun i => u i.castSucc) (fun i => v i.castSucc) ?_
        intro i
        simpa using hfree (i.castSucc : Fin (n + 1))
      have hlastfree :
          looptreeDist 1 f (v (Fin.castSucc (Fin.last n)))
            (u (Fin.succ (Fin.last n))) = 0 :=
        hfree (Fin.last n)
      have hlastzero :
          D (v (Fin.castSucc (Fin.last n)), u (Fin.last (n + 1))) = 0 := by
        apply hzero
        simpa using hlastfree
      have hstep :
          D (u 0, v (Fin.last (n + 1))) ≤
            D (u 0, v (Fin.castSucc (Fin.last n))) +
              mapDistCirc z (u (Fin.last (n + 1))) (v (Fin.last (n + 1))) := by
        calc
          D (u 0, v (Fin.last (n + 1)))
              ≤ D (u 0, u (Fin.last (n + 1))) +
                  D (u (Fin.last (n + 1)), v (Fin.last (n + 1))) :=
                hD.2.2 _ _ _
          _ ≤ (D (u 0, v (Fin.castSucc (Fin.last n))) +
                D (v (Fin.castSucc (Fin.last n)), u (Fin.last (n + 1)))) +
                D (u (Fin.last (n + 1)), v (Fin.last (n + 1))) := by
                gcongr
                exact hD.2.2 _ _ _
          _ = D (u 0, v (Fin.castSucc (Fin.last n))) +
                D (u (Fin.last (n + 1)), v (Fin.last (n + 1))) := by
                rw [hlastzero, add_zero]
          _ ≤ D (u 0, v (Fin.castSucc (Fin.last n))) +
                mapDistCirc z (u (Fin.last (n + 1))) (v (Fin.last (n + 1))) := by
                gcongr
                exact hbound _ _
      calc
        D (u 0, v (Fin.last (n + 1)))
            ≤ D (u 0, v (Fin.castSucc (Fin.last n))) +
                mapDistCirc z (u (Fin.last (n + 1))) (v (Fin.last (n + 1))) := hstep
        _ ≤ (∑ i : Fin (n + 1), mapDistCirc z (u i.castSucc) (v i.castSucc)) +
                mapDistCirc z (u (Fin.last (n + 1))) (v (Fin.last (n + 1))) := by
                gcongr
        _ = ∑ i : Fin (n + 2), mapDistCirc z (u i) (v i) := by
                exact (Fin.sum_univ_castSucc (f := fun i : Fin (n + 2) =>
                  mapDistCirc z (u i) (v i))).symm

/-- The chain distance is the largest pseudo-distance below the two-arc bound that vanishes on the pairs identified by the looptree. -/
theorem chainCode_maximal {f : D 1 ℝ} {z : C(I, ℝ)} {D : C(I × I, ℝ)}
    (hD : D ∈ pseudometricCodes)
    (hbound : ∀ s t : I, D (s, t) ≤ mapDistCirc z s t)
    (hzero : ∀ s t : I, looptreeDist 1 f s t = 0 → D (s, t) = 0) :
    ∀ s t : I, D (s, t) ≤ mapDistStar f z s t := by
  intro s t
  apply le_csInf
  · refine ⟨mapDistCirc z s t, 0, fun _ => s, fun _ => t, rfl, rfl, ?_, by simp⟩
    intro i
    exact Fin.elim0 i
  · rintro c ⟨n, u, v, hu, hv, hfree, rfl⟩
    subst hu
    subst hv
    exact chain_cost_bound hD hbound hzero n u v hfree

/-- A limit below the chain distance with the same law at two uniform times is the chain distance. -/
theorem isMapStarLaw_of_twoPoint {L : ProbabilityMeasure (D 1 ℝ × C(I, ℝ))}
    {Λ : ProbabilityMeasure MapCode}
    (hL : (Λ : Measure MapCode).map Prod.fst = (L : Measure (D 1 ℝ × C(I, ℝ))))
    (hLoop : ∀ᵐ f ∂((L : Measure (D 1 ℝ × C(I, ℝ))).map Prod.fst),
      ∀ s t : I, looptreeDist 1 f s t = loopCode 1 f (s, t))
    (hD : ∀ᵐ p ∂(Λ : Measure MapCode), p.2 ∈ pseudometricCodes ∧
      (∀ s t : I, p.2 (s,t) ≤ mapDistCirc p.1.2 s t) ∧
      (∀ s t : I, looptreeDist 1 p.1.1 s t = 0 → p.2 (s,t) = 0))
    (hPair : MapTwoPointIdentity Λ) (hStarPair : MapStarTwoPointIdentity L) :
    IsMapStarLaw L Λ := by
  let ρ : Measure (I × I) := (volume : Measure I).prod volume
  let μΛ : Measure (MapCode × (I × I)) := (Λ : Measure MapCode).prod ρ
  let μL : Measure ((D 1 ℝ × C(I, ℝ)) × (I × I)) :=
    (L : Measure (D 1 ℝ × C(I, ℝ))).prod ρ
  let q : MapCode × (I × I) → (D 1 ℝ × C(I, ℝ)) × (I × I) :=
    Prod.map Prod.fst id
  have hq_meas : Measurable q := by
    exact measurable_fst.prodMap measurable_id
  have hq_map : Measure.map q μΛ = μL := by
    have hmp := Measure.map_prod_map (μa := (Λ : Measure MapCode)) (μc := ρ)
      measurable_fst measurable_id
    rw [hL] at hmp
    simpa [q, μL] using hmp.symm
  have hprojmap : Measure.map (fun p : MapCode => p.1.1) (Λ : Measure MapCode) =
      Measure.map Prod.fst (L : Measure (D 1 ℝ × C(I, ℝ))) := by
    rw [← hL]
    exact (Measure.map_map (μ := (Λ : Measure MapCode)) (f := Prod.fst) (g := Prod.fst)
      measurable_fst measurable_fst).symm
  have hLoopΛ : ∀ᵐ p ∂(Λ : Measure MapCode),
      ∀ s t : I, looptreeDist 1 p.1.1 s t = loopCode 1 p.1.1 (s, t) := by
    have hmap : ∀ᵐ f ∂Measure.map (fun p : MapCode => p.1.1) (Λ : Measure MapCode),
        ∀ s t : I, looptreeDist 1 f s t = loopCode 1 f (s, t) := by
      simpa [hprojmap] using hLoop
    exact ae_of_ae_map (μ := (Λ : Measure MapCode)) (f := fun p : MapCode => p.1.1)
      (p := fun f => ∀ s t : I, looptreeDist 1 f s t = loopCode 1 f (s, t))
      (measurable_fst.comp measurable_fst).aemeasurable hmap
  have hleΛ : ∀ᵐ p ∂(Λ : Measure MapCode),
      ∀ s t : I, p.2 (s, t) ≤ mapDistStar p.1.1 p.1.2 s t := by
    filter_upwards [hD] with p hp
    exact chainCode_maximal hp.1 hp.2.1 hp.2.2
  have hleμ : ∀ᵐ x ∂μΛ,
      (fun z : MapCode × (I × I) => z.1.2 z.2) x ≤
        (fun z : MapCode × (I × I) =>
          mapDistStar z.1.1.1 z.1.1.2 z.2.1 z.2.2) x := by
    have hall : ∀ᵐ x ∂((Λ : Measure MapCode).prod ρ), ∀ s t : I,
        x.1.2 (s, t) ≤ mapDistStar x.1.1.1 x.1.1.2 s t :=
      (Measure.quasiMeasurePreserving_fst (μ := (Λ : Measure MapCode))
        (ν := ρ)).ae hleΛ
    filter_upwards [show ∀ᵐ x ∂μΛ, ∀ s t : I,
        x.1.2 (s, t) ≤ mapDistStar x.1.1.1 x.1.1.2 s t from hall] with x hx
    exact hx x.2.1 x.2.2
  have hStarμ : IdentDistrib
      (fun p : MapCode × (I × I) =>
        mapDistStar p.1.1.1 p.1.1.2 p.2.1 p.2.2)
      (fun p : MapCode × (I × I) => labelsAboveMin p.1.1.2 p.2.1) μΛ μΛ := by
    have h := identDistrib_comp_of_map_eq hq_meas hq_map hStarPair
    simpa [Function.comp_def, q] using h
  have hSame : IdentDistrib
      (fun p : MapCode × (I × I) => p.1.2 p.2)
      (fun p : MapCode × (I × I) =>
        mapDistStar p.1.1.1 p.1.1.2 p.2.1 p.2.2) μΛ μΛ :=
    hPair.trans hStarμ.symm
  have hEqμ : ∀ᵐ x ∂μΛ,
      (fun z : MapCode × (I × I) => z.1.2 z.2) x =
        (fun z : MapCode × (I × I) =>
          mapDistStar z.1.1.1 z.1.1.2 z.2.1 z.2.2) x :=
    ae_eq_of_le_of_identDistrib hSame hleμ
  have hEqProd : ∀ᵐ p ∂(Λ : Measure MapCode),
      ∀ᵐ y ∂ρ, p.2 (y.1, y.2) =
        mapDistStar p.1.1 p.1.2 y.1 y.2 :=
    Measure.ae_ae_of_ae_prod hEqμ
  unfold IsMapStarLaw
  refine ⟨hL, ?_⟩
  filter_upwards [hD, hLoopΛ, hEqProd] with p hp hloop heq
  intro s t
  have hdiag : ∀ x : I, looptreeDist 1 p.1.1 x x = 0 := by
    intro x
    rw [hloop x x]
    exact (pathLoopPseudometric 1 p.1.1).self x
  have hcontD : Continuous (fun y : I × I => p.2 y) := p.2.continuous
  have hcontStar : Continuous (fun y : I × I =>
      mapDistStar p.1.1 p.1.2 y.1 y.2) :=
    continuous_mapDistStar hdiag
  have hfun : (fun y : I × I => p.2 y) =
      (fun y : I × I => mapDistStar p.1.1 p.1.2 y.1 y.2) :=
    Measure.eq_of_ae_eq heq hcontD hcontStar
  exact congrFun hfun (s, t)

end LevyMaps
