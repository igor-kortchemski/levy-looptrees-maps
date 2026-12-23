module

public import LevyMaps.Proofs.Levy.UniformExponent
public import LevyMaps.Proofs.Levy.UniformMaximal
public import LevyMaps.Proofs.Levy.Markov
public import LevyMaps.Proofs.Theorem11.Density
public import BGW.Skorokhod.AldousCriterion
public import BGW.Skorokhod.PolishTightness
public import BGW.Probability.Feller.PathLawConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Convergence in law of Lévy processes whose densities converge uniformly
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory Filter BGW.Skorokhod
open scoped NNReal Topology

section General

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}

private def timeOfIcc {U : ℝ≥0} (t : Set.Icc (0 : ℝ) (U : ℝ)) : ℝ≥0 :=
  ⟨t, t.property.1⟩

private lemma measurable_eval_rawFiltration_copy {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[DLoc.rawFiltration t] (DLoc.eval s) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (DLoc.eval s) inferInstance ≤
    ⨆ r ≤ t, MeasurableSpace.comap (DLoc.eval r) inferInstance
  exact le_iSup_of_le s (le_iSup_of_le hst le_rfl)

private noncomputable def resFiltration (U : ℝ≥0) (X : Ω → DLoc) (hXm : Measurable X) :
    Filtration (Set.Icc (0 : ℝ) (U : ℝ)) m where
  seq t := MeasurableSpace.comap X (DLoc.rawFiltration (timeOfIcc t))
  mono' s t hst := MeasurableSpace.comap_mono
    (DLoc.rawFiltration.mono (by exact_mod_cast hst))
  le' t := (MeasurableSpace.comap_mono (DLoc.rawFiltration.le (timeOfIcc t))).trans
    (measurable_iff_comap_le.mp hXm)

private lemma measurable_resFiltration_eval (U : ℝ≥0) (hXm : Measurable X)
    (t : Set.Icc (0 : ℝ) (U : ℝ)) :
    Measurable[resFiltration U X hXm t] (fun ω => DLoc.restrict U (X ω) t) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap ((DLoc.eval (timeOfIcc t)) ∘ X) inferInstance ≤
    MeasurableSpace.comap X (DLoc.rawFiltration (timeOfIcc t))
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (measurable_iff_comap_le.mp (measurable_eval_rawFiltration_copy (s := timeOfIcc t) le_rfl))

private noncomputable def dyadicTime (U : ℝ≥0) (k : ℕ) (t : Set.Icc (0 : ℝ) (U : ℝ)) :
    Set.Icc (0 : ℝ) (U : ℝ) :=
  ⟨min (U : ℝ) (Nat.ceil ((2 : ℝ) ^ k * t.1) / (2 : ℝ) ^ k),
    le_min U.coe_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)),
    min_le_left _ _⟩

private lemma le_dyadicTime (U : ℝ≥0) (k : ℕ) (t : Set.Icc (0 : ℝ) (U : ℝ)) :
    t ≤ dyadicTime U k t := by
  apply Subtype.mk_le_mk.mpr
  have hk : 0 < (2 : ℝ) ^ k := by positivity
  apply le_min
  · exact t.2.2
  · rw [le_div_iff₀ hk, mul_comm]
    exact Nat.le_ceil _

private lemma tendsto_dyadicTime (U : ℝ≥0) (t : Set.Icc (0 : ℝ) (U : ℝ)) :
    Tendsto (fun k => dyadicTime U k t) atTop (𝓝 t) := by
  rw [tendsto_subtype_rng, Metric.tendsto_nhds]
  intro ε hε
  have hpow : Tendsto (fun k : ℕ => (1 : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have h3 : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp h2
    simpa only [one_div] using h3
  by_cases htu : t.1 = (U : ℝ)
  · filter_upwards with k
    have hdy_le : (dyadicTime U k t).1 ≤ (U : ℝ) := (dyadicTime U k t).2.2
    have hdy_ge : t.1 ≤ (dyadicTime U k t).1 := le_dyadicTime U k t
    rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ (dyadicTime U k t).1 - t.1)]
    linarith
  · have hltU : t.1 < (U : ℝ) := lt_of_le_of_ne t.2.2 htu
    have hpos : 0 < min ε ((U : ℝ) - t.1) := lt_min hε (by linarith)
    have hev := hpow.eventually (gt_mem_nhds hpos)
    filter_upwards [hev] with k hk
    have hkpos : 0 < (2 : ℝ) ^ k := by positivity
    have hceil_lt : (Nat.ceil ((2 : ℝ) ^ k * t.1) : ℝ) < (2 : ℝ) ^ k * t.1 + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hkpos.le t.2.1)
    have hdiv_lt : (Nat.ceil ((2 : ℝ) ^ k * t.1) : ℝ) / (2 : ℝ) ^ k <
        t.1 + 1 / (2 : ℝ) ^ k := by
      rw [div_lt_iff₀ hkpos]
      have h2 : (t.1 + 1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k = t.1 * (2 : ℝ) ^ k + 1 := by
        field_simp [hkpos.ne']
      rw [h2]
      linarith
    have hinvU : 1 / (2 : ℝ) ^ k < (U : ℝ) - t.1 := lt_of_lt_of_le hk (min_le_right _ _)
    have hinvε : 1 / (2 : ℝ) ^ k < ε := lt_of_lt_of_le hk (min_le_left _ _)
    have hgrid_lt_U : (Nat.ceil ((2 : ℝ) ^ k * t.1) : ℝ) / (2 : ℝ) ^ k < (U : ℝ) := by
      linarith
    have hdy_eq : (dyadicTime U k t).1 =
        (Nat.ceil ((2 : ℝ) ^ k * t.1) : ℝ) / (2 : ℝ) ^ k := by
      change min (U : ℝ) ((Nat.ceil ((2 : ℝ) ^ k * t.1) : ℝ) / (2 : ℝ) ^ k) = _
      exact min_eq_right hgrid_lt_U.le
    have hdy_ge : t.1 ≤ (dyadicTime U k t).1 := le_dyadicTime U k t
    have hdy_le : (dyadicTime U k t).1 ≤ t.1 + 1 / (2 : ℝ) ^ k := by
      rw [hdy_eq]; exact hdiv_lt.le
    rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ (dyadicTime U k t).1 - t.1)]
    linarith

private lemma isStopTime_dyadicTime (U : ℝ≥0) (X : Ω → DLoc) (hXm : Measurable X)
    {τ : Ω → Set.Icc (0 : ℝ) (U : ℝ)}
    (hτ : IsStopTime (resFiltration U X hXm) τ) (k : ℕ) :
    IsStopTime (resFiltration U X hXm) (fun ω => dyadicTime U k (τ ω)) := by
  intro s
  by_cases hs : s.1 = (U : ℝ)
  · have hset : {ω | dyadicTime U k (τ ω) ≤ s} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      apply Subtype.mk_le_mk.mpr
      have hle : (dyadicTime U k (τ ω)).1 ≤ (U : ℝ) := (dyadicTime U k (τ ω)).2.2
      rw [hs]
      exact hle
    rw [hset]
    exact MeasurableSet.univ
  · have hslt : s.1 < (U : ℝ) := lt_of_le_of_ne s.2.2 hs
    have hkpos : 0 < (2 : ℝ) ^ k := by positivity
    let r : Set.Icc (0 : ℝ) (U : ℝ) :=
      ⟨Nat.floor ((2 : ℝ) ^ k * s.1) / (2 : ℝ) ^ k,
        ⟨div_nonneg (Nat.cast_nonneg _) hkpos.le, by
          rw [div_le_iff₀ hkpos]
          have hfloor : (Nat.floor ((2 : ℝ) ^ k * s.1) : ℝ) ≤ (2 : ℝ) ^ k * s.1 :=
            Nat.floor_le (mul_nonneg hkpos.le s.2.1)
          have hsU : s.1 ≤ (U : ℝ) := s.2.2
          rw [mul_comm (U : ℝ)]
          nlinarith⟩⟩
    have hrs : r ≤ s := by
      apply Subtype.mk_le_mk.mpr
      rw [div_le_iff₀ hkpos]
      simpa [mul_comm] using Nat.floor_le (mul_nonneg hkpos.le s.2.1)
    have heq : {ω | dyadicTime U k (τ ω) ≤ s} = {ω | τ ω ≤ r} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        have h1 : (dyadicTime U k (τ ω)).1 ≤ s.1 := h
        change min (U : ℝ) (Nat.ceil ((2 : ℝ) ^ k * (τ ω).1) / (2 : ℝ) ^ k) ≤ s.1 at h1
        have h2 : Nat.ceil ((2 : ℝ) ^ k * (τ ω).1) / (2 : ℝ) ^ k ≤ s.1 := by
          rw [min_le_iff] at h1
          rcases h1 with hU | hg
          · exact absurd hU (not_le.mpr hslt)
          · exact hg
        have h3 : (Nat.ceil ((2 : ℝ) ^ k * (τ ω).1) : ℝ) ≤ (2 : ℝ) ^ k * s.1 := by
          rw [div_le_iff₀ hkpos] at h2
          simpa [mul_comm] using h2
        have h4 : Nat.ceil ((2 : ℝ) ^ k * (τ ω).1) ≤ Nat.floor ((2 : ℝ) ^ k * s.1) :=
          Nat.le_floor h3
        have h5 : (2 : ℝ) ^ k * (τ ω).1 ≤ (Nat.floor ((2 : ℝ) ^ k * s.1) : ℝ) := by
          simpa [mul_comm] using Nat.ceil_le.mp h4
        show (τ ω).1 ≤ Nat.floor ((2 : ℝ) ^ k * s.1) / (2 : ℝ) ^ k
        rw [le_div_iff₀ hkpos]
        linarith
      · intro h
        have h1 : (2 : ℝ) ^ k * (τ ω).1 ≤ (Nat.floor ((2 : ℝ) ^ k * s.1) : ℝ) := by
          have hτr : (τ ω).1 ≤ Nat.floor ((2 : ℝ) ^ k * s.1) / (2 : ℝ) ^ k := h
          rw [le_div_iff₀ hkpos] at hτr
          linarith
        have h2 : Nat.ceil ((2 : ℝ) ^ k * (τ ω).1) ≤ Nat.floor ((2 : ℝ) ^ k * s.1) :=
          Nat.ceil_le.mpr h1
        have h3 : (Nat.ceil ((2 : ℝ) ^ k * (τ ω).1) : ℝ) ≤
            (Nat.floor ((2 : ℝ) ^ k * s.1) : ℝ) := by exact_mod_cast h2
        have h4 : (Nat.floor ((2 : ℝ) ^ k * s.1) : ℝ) ≤ (2 : ℝ) ^ k * s.1 :=
          Nat.floor_le (mul_nonneg hkpos.le s.2.1)
        have h5 : Nat.ceil ((2 : ℝ) ^ k * (τ ω).1) / (2 : ℝ) ^ k ≤ s.1 := by
          rw [div_le_iff₀ hkpos]
          linarith
        have h6 : (dyadicTime U k (τ ω)).1 ≤ s.1 := by
          change min (U : ℝ) (Nat.ceil ((2 : ℝ) ^ k * (τ ω).1) / (2 : ℝ) ^ k) ≤ s.1
          exact le_trans (min_le_right _ _) h5
        exact h6
    rw [heq]
    exact (resFiltration U X hXm).mono hrs _ (hτ r)

private lemma measurable_comp_comap {α β γ : Type*}
    {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ} {f : α → β} {g : β → γ}
    (hg : Measurable[mβ] g) :
    Measurable[MeasurableSpace.comap f mβ] (g ∘ f) := by
  rw [measurable_iff_comap_le]
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hg)

private lemma finite_stop_bound (U : ℝ≥0) {K : ℝ} (hK : 0 ≤ K)
    (hX : IsLevyProcess T X P)
    (hsup : ∀ {Y : Ω → DLoc}, IsLevyProcess T Y P → ∀ (t : ℝ≥0) {h : ℝ},
      0 < h → h ≤ 1 → P {ω | ∃ s ≤ t, h < |DLoc.eval s (Y ω)|} ≤
        ENNReal.ofReal (K * t / h ^ 2))
    {τ : Ω → Set.Icc (0 : ℝ) (U : ℝ)}
    (hτ : IsStopTime (resFiltration U X hX.measurable) τ)
    (hfin : (Set.range τ).Finite)
    {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 < ε) :
    P {ω | ε ≤ |DLoc.restrict U (X ω) (Set.projIcc 0 (U : ℝ) U.coe_nonneg (τ ω + h))
        - DLoc.restrict U (X ω) (τ ω)|} ≤
      ENNReal.ofReal (K / (min (ε / 2) 1) ^ 2 * h) := by
  classical
  let h0 : ℝ := min (ε / 2) 1
  have h0pos : 0 < h0 := lt_min (by linarith) zero_lt_one
  have h0le1 : h0 ≤ 1 := min_le_right _ _
  have h0lt : h0 < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h0sq : 0 < h0 ^ 2 := sq_pos_of_ne_zero h0pos.ne'
  let I : Finset (Set.Icc (0 : ℝ) (U : ℝ)) := hfin.toFinset
  let A : Set.Icc (0 : ℝ) (U : ℝ) → Set Ω := fun s => {ω | τ ω = s}
  let B : Set.Icc (0 : ℝ) (U : ℝ) → Set Ω := fun s =>
    {ω | ε ≤ |DLoc.restrict U (X ω) (Set.projIcc 0 (U : ℝ) U.coe_nonneg (s.1 + h))
      - DLoc.restrict U (X ω) s|}
  let E : Set Ω := {ω | ε ≤ |DLoc.restrict U (X ω)
    (Set.projIcc 0 (U : ℝ) U.coe_nonneg (τ ω + h)) - DLoc.restrict U (X ω) (τ ω)|}
  have hE_eq : E = ⋃ s ∈ I, A s ∩ B s := by
    ext ω
    simp only [E, A, B, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨τ ω, hfin.mem_toFinset.mpr ⟨ω, rfl⟩, rfl, h⟩
    · rintro ⟨s, _, hs, hB⟩
      rw [← hs] at hB
      exact hB
  have hA_meas (s : Set.Icc (0 : ℝ) (U : ℝ)) :
      MeasurableSet[resFiltration U X hX.measurable s] (A s) := by
    have hτ_st : IsStoppingTime (resFiltration U X hX.measurable)
        (fun ω => (τ ω : WithTop (Set.Icc (0 : ℝ) (U : ℝ)))) :=
      (isStopTime_iff_isStoppingTime _ τ).mp hτ
    have hc : (Set.range fun ω => (τ ω : WithTop (Set.Icc (0 : ℝ) (U : ℝ)))).Countable := by
      rw [Set.range_comp' (fun t : Set.Icc (0 : ℝ) (U : ℝ) =>
        (t : WithTop (Set.Icc (0 : ℝ) (U : ℝ)))) τ]
      exact (hfin.image _).countable
    simpa only [WithTop.coe_eq_coe] using hτ_st.measurableSet_eq_of_countable_range hc s
  have hB_eq_val (s : Set.Icc (0 : ℝ) (U : ℝ)) :
      let t0 : ℝ≥0 := timeOfIcc s
      let tproj : Set.Icc (0 : ℝ) (U : ℝ) := Set.projIcc 0 (U : ℝ) U.coe_nonneg (s.1 + h)
      let t1 : ℝ≥0 := timeOfIcc tproj
      t0 ≤ t1 ∧
      (∀ ω, DLoc.restrict U (X ω) tproj - DLoc.restrict U (X ω) s =
        DLoc.eval (t1 - t0) (DLoc.shift t0 (X ω))) := by
    intro t0 tproj t1
    have ht0_le : t0 ≤ t1 := by
      change s.1 ≤ max 0 (min (U : ℝ) (s.1 + h))
      have hsh : s.1 ≤ s.1 + h := by linarith
      exact le_trans (le_min s.2.2 hsh) (le_max_right _ _)
    refine ⟨ht0_le, fun ω => ?_⟩
    change DLoc.eval t1 (X ω) - DLoc.eval t0 (X ω) =
      DLoc.eval (t1 - t0) (DLoc.shift t0 (X ω))
    rw [show DLoc.eval (t1 - t0) (DLoc.shift t0 (X ω)) =
        DLoc.eval (t0 + (t1 - t0)) (X ω) - DLoc.eval t0 (X ω) from rfl]
    rw [add_tsub_cancel_of_le ht0_le]
  have hB_meas (s : Set.Icc (0 : ℝ) (U : ℝ)) :
      MeasurableSet[MeasurableSpace.comap (fun ω => DLoc.shift (timeOfIcc s) (X ω)) inferInstance]
        (B s) := by
    let t0 : ℝ≥0 := timeOfIcc s
    let tproj : Set.Icc (0 : ℝ) (U : ℝ) := Set.projIcc 0 (U : ℝ) U.coe_nonneg (s.1 + h)
    let t1 : ℝ≥0 := timeOfIcc tproj
    obtain ⟨ht0_le, hval⟩ := hB_eq_val s
    have hBeq : B s = {ω | ε ≤ |DLoc.eval (t1 - t0) (DLoc.shift t0 (X ω))|} := by
      ext ω
      simp only [B, Set.mem_ofPred_eq]
      rw [hval ω]
    rw [hBeq]
    have hg : Measurable (fun f : DLoc => |DLoc.eval (t1 - t0) f|) :=
      continuous_abs.measurable.comp (DLoc.measurable_eval _)
    have hcomp := measurable_comp_comap (f := fun ω => DLoc.shift t0 (X ω)) hg
    exact measurableSet_le measurable_const hcomp
  have hB_bound (s : Set.Icc (0 : ℝ) (U : ℝ)) :
      P (B s) ≤ ENNReal.ofReal (K / h0 ^ 2 * h) := by
    let t0 : ℝ≥0 := timeOfIcc s
    let tproj : Set.Icc (0 : ℝ) (U : ℝ) := Set.projIcc 0 (U : ℝ) U.coe_nonneg (s.1 + h)
    let t1 : ℝ≥0 := timeOfIcc tproj
    obtain ⟨ht0_le, hval⟩ := hB_eq_val s
    let d : ℝ≥0 := t1 - t0
    have hBeq : B s = {ω | ε ≤ |DLoc.eval d (DLoc.shift t0 (X ω))|} := by
      ext ω
      simp only [B, Set.mem_ofPred_eq]
      rw [hval ω]
    have hd_le : (d : ℝ) ≤ h := by
      have ht1_le : (t1 : ℝ) ≤ s.1 + h := by
        change max 0 (min (U : ℝ) (s.1 + h)) ≤ s.1 + h
        have hsh : 0 ≤ s.1 + h := by linarith [s.2.1]
        exact max_le hsh (min_le_right _ _)
      have hdval : (d : ℝ) = (t1 : ℝ) - (t0 : ℝ) := by
        dsimp only [d]
        rw [NNReal.coe_sub ht0_le]
      have ht0val : (t0 : ℝ) = s.1 := rfl
      linarith
    have hsub : B s ⊆ {ω | ∃ u ≤ d, h0 < |DLoc.eval u (DLoc.shift t0 (X ω))|} := by
      intro ω hω
      rw [hBeq] at hω
      exact ⟨d, le_rfl, lt_of_lt_of_le h0lt hω⟩
    have hY : IsLevyProcess T (fun ω => DLoc.shift t0 (X ω)) P := hX.shift t0
    calc
      P (B s) ≤ P {ω | ∃ u ≤ d, h0 < |DLoc.eval u (DLoc.shift t0 (X ω))|} :=
        measure_mono hsub
      _ ≤ ENNReal.ofReal (K * d / h0 ^ 2) := hsup hY d h0pos h0le1
      _ ≤ ENNReal.ofReal (K / h0 ^ 2 * h) := by
        apply ENNReal.ofReal_le_ofReal
        have hKdiv : 0 ≤ K / h0 ^ 2 := div_nonneg hK h0sq.le
        calc K * (d : ℝ) / h0 ^ 2 = K / h0 ^ 2 * (d : ℝ) := by ring
          _ ≤ K / h0 ^ 2 * h := mul_le_mul_of_nonneg_left hd_le hKdiv
  have hInter (s : Set.Icc (0 : ℝ) (U : ℝ)) (hs : s ∈ I) :
      P (A s ∩ B s) = P (A s) * P (B s) := by
    let t0 : ℝ≥0 := timeOfIcc s
    have hA' : MeasurableSet[MeasurableSpace.comap X (DLoc.rawFiltration t0)] (A s) := hA_meas s
    have hB' : MeasurableSet[MeasurableSpace.comap (fun ω => DLoc.shift t0 (X ω)) inferInstance]
        (B s) := hB_meas s
    exact ((hX.indep_rawFiltration_shift t0).indepSet_of_measurableSet hA' hB').measure_inter_eq_mul
  have hdisj : Set.Pairwise (↑I) (fun s t => Disjoint (A s) (A t)) := by
    intro s _ t _ hst
    exact Set.disjoint_left.mpr fun _ hs ht => hst (hs.symm.trans ht)
  have hsumA : ∑ s ∈ I, P (A s) = 1 := by
    have hcover : (⋃ s ∈ I, A s) = Set.univ := by
      ext ω
      simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨τ ω, hfin.mem_toFinset.mpr ⟨ω, rfl⟩, rfl⟩
    rw [← measure_biUnion_finset hdisj (fun s _ =>
      (resFiltration U X hX.measurable).le s _ (hA_meas s)), hcover, measure_univ]
  calc
    P E = P (⋃ s ∈ I, A s ∩ B s) := by rw [hE_eq]
    _ ≤ ∑ s ∈ I, P (A s ∩ B s) := measure_biUnion_finset_le I _
    _ = ∑ s ∈ I, P (A s) * P (B s) := by
        apply Finset.sum_congr rfl
        intro s hs
        exact hInter s hs
    _ ≤ ∑ s ∈ I, P (A s) * ENNReal.ofReal (K / h0 ^ 2 * h) := by
        apply Finset.sum_le_sum
        intro s _
        exact mul_le_mul_of_nonneg_left (hB_bound s) (by positivity)
    _ = (∑ s ∈ I, P (A s)) * ENNReal.ofReal (K / h0 ^ 2 * h) := by
        rw [Finset.sum_mul]
    _ = ENNReal.ofReal (K / h0 ^ 2 * h) := by
        rw [hsumA, one_mul]

private lemma tendsto_eval_from_right_D {T : ℝ} {p : D T ℝ} {v : ℕ → Set.Icc (0 : ℝ) T}
    {s : Set.Icc (0 : ℝ) T} (hv : Tendsto v atTop (𝓝 s)) (hs : ∀ m, s ≤ v m) :
    Tendsto (fun m => p (v m)) atTop (𝓝 (p s)) :=
  (continuousWithinAt_Ioi_iff_Ici.mp ((isCadlag p).isRightContinuous s)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hv, Eventually.of_forall hs⟩)

omit m in
private lemma finite_range_comp_dyadicTime (U : ℝ≥0) (m : ℕ)
    (τ : Ω → Set.Icc (0 : ℝ) (U : ℝ)) :
    (Set.range fun ω => dyadicTime U m (τ ω)).Finite := by
  let k : ℝ := (2 : ℝ) ^ m
  have hk : 0 < k := by positivity
  let M : ℕ := Nat.ceil (k * (U : ℝ))
  let f : ℕ → Set.Icc (0 : ℝ) (U : ℝ) := fun j =>
    ⟨min (U : ℝ) ((j : ℝ) / k), le_min U.coe_nonneg (div_nonneg (Nat.cast_nonneg _) hk.le),
      min_le_left _ _⟩
  have hsub : Set.range (fun ω => dyadicTime U m (τ ω)) ⊆
      ↑((Finset.range (M + 1)).image f) := by
    rintro _ ⟨ω, rfl⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨Nat.ceil (k * (τ ω).1), ?_, ?_⟩
    · rw [Finset.mem_range]
      have hle : Nat.ceil (k * (τ ω).1) ≤ M := by
        apply Nat.ceil_mono
        have hτU : (τ ω).1 ≤ (U : ℝ) := (τ ω).2.2
        nlinarith
      omega
    · apply Subtype.ext
      rfl
  exact (Finset.finite_toSet _).subset hsub

private lemma aldous_stop_bound (U : ℝ≥0) {K : ℝ} (hK : 0 ≤ K)
    (hX : IsLevyProcess T X P)
    (hsup : ∀ {Y : Ω → DLoc}, IsLevyProcess T Y P → ∀ (t : ℝ≥0) {h : ℝ},
      0 < h → h ≤ 1 → P {ω | ∃ s ≤ t, h < |DLoc.eval s (Y ω)|} ≤
        ENNReal.ofReal (K * t / h ^ 2))
    {τ : Ω → Set.Icc (0 : ℝ) (U : ℝ)}
    (hτ : IsStopTime (resFiltration U X hX.measurable) τ)
    {h ε : ℝ} (hh : 0 ≤ h) (hε : 0 < ε) :
    P {ω | ε ≤ |DLoc.restrict U (X ω) (Set.projIcc 0 (U : ℝ) U.coe_nonneg (τ ω + h))
        - DLoc.restrict U (X ω) (τ ω)|} ≤
      ENNReal.ofReal (K / (min (ε / 4) 1) ^ 2 * h) := by
  classical
  let Eε : Set Ω := {ω | ε ≤ |DLoc.restrict U (X ω)
    (Set.projIcc 0 (U : ℝ) U.coe_nonneg (τ ω + h)) - DLoc.restrict U (X ω) (τ ω)|}
  let Em : ℕ → Set Ω := fun m => {ω | ε / 2 ≤ |DLoc.restrict U (X ω)
    (Set.projIcc 0 (U : ℝ) U.coe_nonneg
      ((dyadicTime U m (τ ω) : Set.Icc (0 : ℝ) (U : ℝ)) + h)) -
      DLoc.restrict U (X ω) (dyadicTime U m (τ ω))|}
  have hfin_m (m : ℕ) : (Set.range fun ω => dyadicTime U m (τ ω)).Finite :=
    finite_range_comp_dyadicTime U m τ
  have hbound (m : ℕ) : P (Em m) ≤ ENNReal.ofReal (K / (min (ε / 4) 1) ^ 2 * h) := by
    have hτm : IsStopTime (resFiltration U X hX.measurable)
        (fun ω => dyadicTime U m (τ ω)) :=
      isStopTime_dyadicTime U X hX.measurable hτ m
    have hres := finite_stop_bound U hK hX hsup hτm (hfin_m m) hh (by linarith : 0 < ε / 2)
    rw [show ε / 2 / 2 = ε / 4 by ring] at hres
    simpa only [Em] using hres
  have hsub : Eε ⊆ ⋃ N : ℕ, ⋂ m ∈ Set.Ici N, Em m := by
    intro ω hω
    dsimp only [Eε] at hω
    let Y : D (U : ℝ) ℝ := DLoc.restrict U (X ω)
    let s : Set.Icc (0 : ℝ) (U : ℝ) := τ ω
    let sm : ℕ → Set.Icc (0 : ℝ) (U : ℝ) := fun m => dyadicTime U m (τ ω)
    have hsm_tendsto : Tendsto sm atTop (𝓝 s) := tendsto_dyadicTime U (τ ω)
    have hsm_ge : ∀ m, s ≤ sm m := fun m => le_dyadicTime U m (τ ω)
    have hsm_real : Tendsto (fun m => (sm m : ℝ)) atTop (𝓝 (s : ℝ)) :=
      tendsto_subtype_rng.mp hsm_tendsto
    have harg : Tendsto (fun m => (sm m : ℝ) + h) atTop (𝓝 ((s : ℝ) + h)) :=
      hsm_real.add tendsto_const_nhds
    have hcont_proj : Continuous (Set.projIcc (0 : ℝ) (U : ℝ) U.coe_nonneg) :=
      continuous_projIcc
    have hproj_tendsto : Tendsto
        (fun m => Set.projIcc 0 (U : ℝ) U.coe_nonneg ((sm m : ℝ) + h)) atTop
        (𝓝 (Set.projIcc 0 (U : ℝ) U.coe_nonneg ((s : ℝ) + h))) :=
      (hcont_proj.tendsto ((s : ℝ) + h)).comp harg
    have hproj_ge : ∀ m, Set.projIcc 0 (U : ℝ) U.coe_nonneg ((s : ℝ) + h) ≤
        Set.projIcc 0 (U : ℝ) U.coe_nonneg ((sm m : ℝ) + h) := by
      intro m
      apply Set.monotone_projIcc U.coe_nonneg
      have hle : (s : ℝ) ≤ (sm m : ℝ) := hsm_ge m
      linarith
    have hYs : Tendsto (fun m => Y (sm m)) atTop (𝓝 (Y s)) :=
      tendsto_eval_from_right_D hsm_tendsto hsm_ge
    have hYp : Tendsto
        (fun m => Y (Set.projIcc 0 (U : ℝ) U.coe_nonneg ((sm m : ℝ) + h))) atTop
        (𝓝 (Y (Set.projIcc 0 (U : ℝ) U.coe_nonneg ((s : ℝ) + h)))) :=
      tendsto_eval_from_right_D hproj_tendsto hproj_ge
    have hdiff : Tendsto (fun m => Y (Set.projIcc 0 (U : ℝ) U.coe_nonneg ((sm m : ℝ) + h)) -
        Y (sm m)) atTop
        (𝓝 (Y (Set.projIcc 0 (U : ℝ) U.coe_nonneg ((s : ℝ) + h)) - Y s)) :=
      hYp.sub hYs
    have habs : Tendsto (fun m => |Y (Set.projIcc 0 (U : ℝ) U.coe_nonneg ((sm m : ℝ) + h)) -
        Y (sm m)|) atTop
        (𝓝 |Y (Set.projIcc 0 (U : ℝ) U.coe_nonneg ((s : ℝ) + h)) - Y s|) :=
      hdiff.abs
    have hω_abs : ε ≤ |Y (Set.projIcc 0 (U : ℝ) U.coe_nonneg ((s : ℝ) + h)) - Y s| := hω
    have hgt : ∀ᶠ m : ℕ in atTop,
        ε / 2 < |Y (Set.projIcc 0 (U : ℝ) U.coe_nonneg ((sm m : ℝ) + h)) - Y (sm m)| :=
      habs.eventually (lt_mem_nhds (lt_of_lt_of_le (by linarith : ε / 2 < ε) hω_abs))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hgt
    refine Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr ?_⟩
    intro m hm
    dsimp only [Em]
    exact le_of_lt (hN m hm)
  have hmono : Monotone (fun N : ℕ => ⋂ m ∈ Set.Ici N, Em m) := by
    intro N N' hNN'
    exact Set.biInter_subset_biInter_left (fun m hm => le_trans hNN' hm)
  calc
    P Eε ≤ P (⋃ N : ℕ, ⋂ m ∈ Set.Ici N, Em m) := measure_mono hsub
    _ = ⨆ N : ℕ, P (⋂ m ∈ Set.Ici N, Em m) := hmono.measure_iUnion
    _ ≤ ENNReal.ofReal (K / (min (ε / 4) 1) ^ 2 * h) := by
      apply iSup_le
      intro N
      calc
        P (⋂ m ∈ Set.Ici N, Em m) ≤ P (Em N) :=
          measure_mono (Set.biInter_subset_of_mem (Set.mem_Ici.mpr le_rfl))
        _ ≤ _ := hbound N

private lemma exists_abs_tail_measure_le (μ : ProbabilityMeasure ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, (μ : Measure ℝ) {x : ℝ | c ≤ |x|} ≤ ENNReal.ofReal η := by
  let A : ℕ → Set ℝ := fun k => {x : ℝ | (k : ℝ) ≤ |x|}
  have hAmeas (k : ℕ) : NullMeasurableSet (A k) (μ : Measure ℝ) :=
    (measurableSet_le measurable_const continuous_abs.measurable).nullMeasurableSet
  have hanti : Antitone A := by
    intro k l hkl x hx
    simp only [A, Set.mem_ofPred_eq] at hx ⊢
    have hklR : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
    exact le_trans hklR hx
  have hinter : (⋂ k, A k) = ∅ := by
    ext x
    simp only [Set.mem_iInter, A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨k, hk⟩ := exists_nat_gt |x|
    exact not_le_of_gt hk (h k)
  have hfin : ∃ k, (μ : Measure ℝ) (A k) ≠ ⊤ := ⟨0, measure_ne_top _ _⟩
  have ht := tendsto_measure_iInter_atTop (μ := (μ : Measure ℝ)) hAmeas hanti hfin
  rw [hinter, measure_empty] at ht
  have hηpos : 0 < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hηpos)).exists
  exact ⟨k, le_of_lt hk⟩



omit [IsProbabilityMeasure P] in
private lemma proc_map_increments_restrict (hX : IsLevyProcess T X P) {U : ℝ≥0}
    {k : ℕ} (v : Fin (k + 1) → Set.Icc (0 : ℝ) (U : ℝ)) (hv : StrictMono v) :
    let inc : D (U : ℝ) ℝ → (Fin k → ℝ) := fun f i => f (v i.succ) - f (v i.castSucc)
    Measure.map inc ((P.map X).map (DLoc.restrict U)) =
      Measure.pi (fun i : Fin k => (P.map X).map
        (fun p => DLoc.eval (timeOfIcc (v i.succ)) p -
          DLoc.eval (timeOfIcc (v i.castSucc)) p)) := by
  dsimp only
  let t : Fin (k + 1) → ℝ≥0 := fun i => timeOfIcc (v i)
  let inc : D (U : ℝ) ℝ → (Fin k → ℝ) := fun f i => f (v i.succ) - f (v i.castSucc)
  have hinc : Measurable inc := Measurable.of_eval fun i =>
    (measurable_eval (v i.succ)).sub (measurable_eval (v i.castSucc))
  have hmeas (i : Fin k) : AEMeasurable
      (fun ω => DLoc.eval (t i.succ) (X ω) - DLoc.eval (t i.castSucc) (X ω)) P :=
    (((DLoc.measurable_eval _).comp hX.measurable).sub
      ((DLoc.measurable_eval _).comp hX.measurable)).aemeasurable
  have ht : Monotone t := fun i j hij =>
    (hv.monotone hij : v i ≤ v j)
  rw [Measure.map_map (DLoc.measurable_restrict U) hX.measurable,
    Measure.map_map hinc ((DLoc.measurable_restrict U).comp hX.measurable)]
  have hcomp : inc ∘ DLoc.restrict U ∘ X = fun ω i =>
      DLoc.eval (t i.succ) (X ω) - DLoc.eval (t i.castSucc) (X ω) := by
    funext ω i
    rfl
  rw [hcomp, (hX.indep k t ht).map_fun_eq_pi_map hmeas]
  congr 1
  funext i
  have hm : Measurable (fun p : DLoc => DLoc.eval (t i.succ) p - DLoc.eval (t i.castSucc) p) :=
    (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
  change P.map (fun ω => DLoc.eval (t i.succ) (X ω) - DLoc.eval (t i.castSucc) (X ω)) =
    (P.map X).map (fun p => DLoc.eval (t i.succ) p - DLoc.eval (t i.castSucc) p)
  rw [Measure.map_map hm hX.measurable]
  rfl

omit [IsProbabilityMeasure P] in
private lemma proc_factor_law_eq (hX : IsLevyProcess T X P) {U : ℝ≥0}
    {k : ℕ} (v : Fin (k + 1) → Set.Icc (0 : ℝ) (U : ℝ)) (hv : StrictMono v) (i : Fin k) :
    (P.map X).map (fun p : DLoc => DLoc.eval (timeOfIcc (v i.succ)) p -
        DLoc.eval (timeOfIcc (v i.castSucc)) p) =
      P.map (fun ω => DLoc.eval (timeOfIcc (v i.succ) - timeOfIcc (v i.castSucc)) (X ω)) := by
  have hle : timeOfIcc (v i.castSucc) ≤ timeOfIcc (v i.succ) := by
    exact_mod_cast (hv.monotone (Fin.castSucc_le_succ i))
  let a := timeOfIcc (v i.castSucc)
  let d := timeOfIcc (v i.succ) - a
  have had : a + d = timeOfIcc (v i.succ) := add_tsub_cancel_of_le hle
  have hm : Measurable (fun p : DLoc => DLoc.eval (timeOfIcc (v i.succ)) p -
      DLoc.eval (timeOfIcc (v i.castSucc)) p) :=
    (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
  rw [Measure.map_map hm hX.measurable]
  calc
    P.map (fun ω => DLoc.eval (timeOfIcc (v i.succ)) (X ω) -
        DLoc.eval (timeOfIcc (v i.castSucc)) (X ω)) =
        P.map (fun ω => DLoc.eval (a + d) (X ω) - DLoc.eval a (X ω)) := by
      simp [a, d, had]
    _ = P.map (fun ω => DLoc.eval d (X ω)) := by
      simpa only [a, d, had] using (hX.stationary a d).map_eq
    _ = P.map (fun ω => DLoc.eval (timeOfIcc (v i.succ) - timeOfIcc (v i.castSucc)) (X ω)) := rfl

end General

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
  {X' : Ω' → DLoc}


section Sequence

private lemma tendsto_charFun_eval
    (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    (t : ℝ≥0) (u : ℝ) :
    Tendsto (fun n => charFun ((P n).map fun ω => DLoc.eval t (X n ω)) u) atTop
      (𝓝 (charFun (P'.map fun ω => DLoc.eval t (X' ω)) u)) := by
  simp only [charFun_eval (hT _) (hX _), charFun_eval hT' hX']
  have hpoint : Tendsto (fun n => (T n).charExponent u) atTop (𝓝 (T'.charExponent u)) := by
    have hunif := tendstoUniformlyOn_charExponent hT hX hint hT' hX' hint' hconv |u|
    exact hunif.tendsto_at ⟨neg_abs_le u, le_abs_self u⟩
  have hmul : Tendsto (fun n => (t : ℂ) * (T n).charExponent u) atTop
      (𝓝 ((t : ℂ) * T'.charExponent u)) := hpoint.const_mul (t : ℂ)
  exact ((Complex.continuous_exp.tendsto ((t : ℂ) * T'.charExponent u)).comp hmul)

private lemma tendsto_eval_law
    (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    (t : ℝ≥0) :
    Tendsto (fun n => ((P n).map fun ω => DLoc.eval t (X n ω)).toProbabilityMeasure)
      atTop (𝓝 (P'.map fun ω => DLoc.eval t (X' ω)).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro u
  exact tendsto_charFun_eval hT hX hint hT' hX' hint' hconv t u

private noncomputable def procCumulative {k : ℕ} (x : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  ∑ j : Fin i.val, x ⟨j.val, by omega⟩

private lemma proc_sum_range_sub_seq (g : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (g (j + 1) - g j)) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private lemma proc_eval_eq_initial_add_cumulative {U : ℝ≥0} {k : ℕ}
    (v : Fin (k + 1) → Set.Icc (0 : ℝ) (U : ℝ)) (f : D (U : ℝ) ℝ) (i : Fin (k + 1)) :
    f (v i) = f (v 0) + procCumulative (fun j => f (v j.succ) - f (v j.castSucc)) i := by
  have hin : i.val ≤ k := by omega
  let g : ℕ → ℝ := fun j => f (v ⟨min j k, by omega⟩)
  let d : Fin k → ℝ := fun j => f (v j.succ) - f (v j.castSucc)
  have hsum :
      (∑ j ∈ Finset.range i.val, (g (j + 1) - g j)) = procCumulative d i := by
    rw [← Fin.sum_univ_eq_sum_range]
    dsimp [procCumulative, d]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j.val < k := by omega
    have hj1k : j.val + 1 ≤ k := by omega
    simp only [g, min_eq_left hjk.le, min_eq_left hj1k]
  have htel := proc_sum_range_sub_seq g i.val
  have hg_i : g i.val = f (v i) := by
    change f (v ⟨min i.val k, by omega⟩) = f (v i)
    apply congrArg (fun j : Fin (k + 1) => f (v j))
    exact Fin.ext (min_eq_left hin)
  have hg_0 : g 0 = f (v 0) := by
    change f (v ⟨min 0 k, by omega⟩) = f (v 0)
    apply congrArg (fun j : Fin (k + 1) => f (v j))
    exact Fin.ext (min_eq_left (Nat.zero_le k))
  rw [hsum] at htel
  rw [hg_i, hg_0] at htel
  linarith

private lemma tendsto_finset_eval_law
    (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    (U : ℝ≥0) (s : Finset (Set.Icc (0 : ℝ) (U : ℝ))) :
    Tendsto (fun n => (Measure.map (fun f : D (U : ℝ) ℝ => fun q : s => f q)
        ((P n).map (fun ω => DLoc.restrict U (X n ω)))).toProbabilityMeasure)
      atTop (𝓝 (Measure.map (fun f : D (U : ℝ) ℝ => fun q : s => f q)
        (P'.map (fun ω => DLoc.restrict U (X' ω)))).toProbabilityMeasure) := by
  classical
  let z : Set.Icc (0 : ℝ) (U : ℝ) := ⟨0, le_rfl, U.coe_nonneg⟩
  let r := insert z s
  have hrpos : 0 < r.card := Finset.card_pos.mpr ⟨z, Finset.mem_insert_self _ _⟩
  let k := r.card - 1
  have hk : k + 1 = r.card := by dsimp [k]; omega
  let e : Fin (k + 1) ≃o r := (Fin.castOrderIso hk).trans (r.orderIsoOfFin rfl)
  let v : Fin (k + 1) → Set.Icc (0 : ℝ) (U : ℝ) := fun i => (e i).val
  let zr : r := ⟨z, Finset.mem_insert_self _ _⟩
  have hmin : e 0 ≤ zr := by
    have hle := e.monotone (Fin.zero_le (e.symm zr))
    simpa using hle
  have hv0 : v 0 = z := by
    apply Subtype.ext
    apply le_antisymm
    · change ((e 0).val : ℝ) ≤ (z : ℝ)
      exact_mod_cast hmin
    · exact (e 0).val.property.1
  have hv : StrictMono v := by
    intro i j hij
    change e i < e j
    exact e.strictMono hij
  let μn : ℕ → Measure (D (U : ℝ) ℝ) := fun n =>
    (Measure.map (X n) (P n)).map (DLoc.restrict U)
  let μ' : Measure (D (U : ℝ) ℝ) :=
    (Measure.map X' P').map (DLoc.restrict U)
  let inc : D (U : ℝ) ℝ → (Fin k → ℝ) := fun f i => f (v i.succ) - f (v i.castSucc)
  let dtime : Fin k → ℝ≥0 := fun i => timeOfIcc (v i.succ) - timeOfIcc (v i.castSucc)
  let factorPM : ℕ → Fin k → ProbabilityMeasure ℝ := fun n i =>
    ((P n).map fun ω => DLoc.eval (dtime i) (X n ω)).toProbabilityMeasure
  let factorPM' : Fin k → ProbabilityMeasure ℝ := fun i =>
    (P'.map fun ω => DLoc.eval (dtime i) (X' ω)).toProbabilityMeasure
  have hfactors : Tendsto factorPM atTop (𝓝 factorPM') := by
    rw [tendsto_pi_nhds]
    intro i
    exact tendsto_eval_law hT hX hint hT' hX' hint' hconv (dtime i)
  have hpi : Tendsto (fun n => ProbabilityMeasure.pi (factorPM n)) atTop
      (𝓝 (ProbabilityMeasure.pi factorPM')) :=
    (ProbabilityMeasure.continuous_pi (α := fun _ : Fin k => ℝ)).tendsto _ |>.comp hfactors
  have hsource : ∀ n, Measure.map inc (μn n) =
      Measure.pi (fun i : Fin k => ((P n).map fun ω => DLoc.eval (dtime i) (X n ω))) := by
    intro n
    have h1 := proc_map_increments_restrict (hX n) v hv
    rw [h1]
    congr 1
    funext i
    exact proc_factor_law_eq (hX n) v hv i
  have hsource' : Measure.map inc μ' =
      Measure.pi (fun i : Fin k => (P'.map fun ω => DLoc.eval (dtime i) (X' ω))) := by
    have h1 := proc_map_increments_restrict (hX') v hv
    rw [h1]
    congr 1
    funext i
    exact proc_factor_law_eq (hX') v hv i
  have hincPM : Tendsto (fun n => (Measure.map inc (μn n)).toProbabilityMeasure) atTop
      (𝓝 (Measure.map inc μ').toProbabilityMeasure) := by
    have hEq : (fun n => (Measure.map inc (μn n)).toProbabilityMeasure) =
        fun n => ProbabilityMeasure.pi (factorPM n) := by
      funext n
      apply ProbabilityMeasure.toMeasure_injective
      simp only [Measure.coe_toProbabilityMeasure, ProbabilityMeasure.toMeasure_pi]
      exact hsource n
    have hEq' : (Measure.map inc μ').toProbabilityMeasure = ProbabilityMeasure.pi factorPM' := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [Measure.coe_toProbabilityMeasure, ProbabilityMeasure.toMeasure_pi]
      exact hsource'
    rw [hEq, hEq']
    exact hpi
  let evalS : D (U : ℝ) ℝ → (s → ℝ) := fun f q => f q.val
  let recon : (Fin k → ℝ) → (s → ℝ) := fun y q =>
    procCumulative y (e.symm ⟨q.val, Finset.mem_insert_of_mem q.property⟩)
  have hrec : Continuous recon := by
    apply continuous_pi
    intro q
    dsimp [recon, procCumulative]
    exact continuous_finsetSum _ (fun i _ => continuous_apply _)
  have hstart (n : ℕ) : ∀ᵐ f ∂(μn n), f z = 0 := by
    apply (ae_map_iff (DLoc.measurable_restrict U).aemeasurable
      (measurableSet_eq_fun (measurable_eval z) measurable_const)).2
    apply (ae_map_iff (hX n).measurable.aemeasurable
      (measurableSet_eq_fun (DLoc.measurable_eval 0) measurable_const)).2
    simpa [z] using (hX n).start
  have hstart' : ∀ᵐ f ∂μ', f z = 0 := by
    apply (ae_map_iff (DLoc.measurable_restrict U).aemeasurable
      (measurableSet_eq_fun (measurable_eval z) measurable_const)).2
    apply (ae_map_iff hX'.measurable.aemeasurable
      (measurableSet_eq_fun (DLoc.measurable_eval 0) measurable_const)).2
    simpa [z] using hX'.start
  have hEval : ∀ (Q : Measure (D (U : ℝ) ℝ)), ∀ (Ystart : ∀ᵐ f ∂Q, f z = 0),
      Measure.map evalS Q = Measure.map recon (Measure.map inc Q) := by
    intro Q Ystart
    have hae : evalS =ᵐ[Q] recon ∘ inc := by
      filter_upwards [Ystart] with f hf
      funext q
      have htime : v (e.symm ⟨q.val, Finset.mem_insert_of_mem q.property⟩) = q.val := by
        change (e (e.symm _)).val = q.val
        rw [e.apply_symm_apply]
      have heval := proc_eval_eq_initial_add_cumulative v f
        (e.symm ⟨q.val, Finset.mem_insert_of_mem q.property⟩)
      have hzero : f (v 0) = 0 := by rw [hv0]; exact hf
      rw [htime, hzero, zero_add] at heval
      simpa [recon, inc] using heval
    calc
      Measure.map evalS Q = Measure.map (recon ∘ inc) Q := Measure.map_congr hae
      _ = Measure.map recon (Measure.map inc Q) :=
        (Measure.map_map hrec.measurable (by
          exact Measurable.of_eval fun i =>
            (measurable_eval (v i.succ)).sub (measurable_eval (v i.castSucc)))).symm
  have hmap (n : ℕ) : Measure.map evalS (μn n) =
      (Measure.map inc (μn n)).map recon := hEval (μn n) (hstart n)
  have hmap' : Measure.map evalS μ' = (Measure.map inc μ').map recon := hEval μ' hstart'
  have hEqn (n : ℕ) : ProbabilityMeasure.map ((Measure.map inc (μn n)).toProbabilityMeasure) recon
      = (Measure.map evalS (μn n)).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    simp only [Measure.coe_toProbabilityMeasure, hmap n]
  have hEq : ProbabilityMeasure.map ((Measure.map inc μ').toProbabilityMeasure) recon
      = (Measure.map evalS μ').toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    simp only [Measure.coe_toProbabilityMeasure, hmap']
  have hfinal : Tendsto (fun n => (Measure.map evalS (μn n)).toProbabilityMeasure) atTop
      (𝓝 (Measure.map evalS μ').toProbabilityMeasure) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n => (Measure.map inc (μn n)).toProbabilityMeasure)
      ((Measure.map inc μ').toProbabilityMeasure) hincPM hrec
    simpa only [← hEqn, ← hEq] using h
  have hμn : ∀ n, μn n = Measure.map (fun ω => DLoc.restrict U (X n ω)) (P n) := by
    intro n
    dsimp only [μn]
    exact Measure.map_map (DLoc.measurable_restrict U) (hX n).measurable
  have hμ' : μ' = Measure.map (fun ω => DLoc.restrict U (X' ω)) P' := by
    dsimp only [μ']
    exact Measure.map_map (DLoc.measurable_restrict U) hX'.measurable
  simpa only [evalS, hμn, hμ'] using hfinal




private lemma fixed_time_tight
    (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    (b : ℝ≥0) :
    ∀ t : Set.Icc (0 : ℝ) (b : ℝ), ∀ η > 0, ∃ c : ℝ,
      limsup (fun n => P n {ω | c ≤ |DLoc.restrict b (X n ω) t|}) atTop ≤ ENNReal.ofReal η := by
  intro t η hη
  let t' : ℝ≥0 := timeOfIcc t
  have hlaw := tendsto_eval_law hT hX hint hT' hX' hint' hconv t'
  obtain ⟨c, hc⟩ := exists_abs_tail_measure_le
    ((P'.map fun ω => DLoc.eval t' (X' ω)).toProbabilityMeasure) hη
  refine ⟨c, ?_⟩
  have hμ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlaw
    (F := {x : ℝ | c ≤ |x|}) (isClosed_le continuous_const continuous_abs)
  have hμ' : limsup (fun n => ((P n).map fun ω => DLoc.eval t' (X n ω)) {x : ℝ | c ≤ |x|})
      atTop ≤ ((P'.map fun ω => DLoc.eval t' (X' ω)) {x : ℝ | c ≤ |x|}) := by
    simpa only [Measure.coe_toProbabilityMeasure] using hμ
  have hc' : (P'.map fun ω => DLoc.eval t' (X' ω)) {x : ℝ | c ≤ |x|} ≤ ENNReal.ofReal η := by
    simpa only [Measure.coe_toProbabilityMeasure] using hc
  have hseq : (fun n => P n {ω | c ≤ |DLoc.restrict b (X n ω) t|}) =
      fun n => ((P n).map fun ω => DLoc.eval t' (X n ω)) {x : ℝ | c ≤ |x|} := by
    funext n
    have hmeas : Measurable (fun ω => DLoc.eval t' (X n ω)) :=
      (DLoc.measurable_eval t').comp (hX n).measurable
    exact (Measure.map_apply hmeas
      (measurableSet_le measurable_const continuous_abs.measurable)).symm
  rw [hseq]
  exact hμ'.trans hc'

end Sequence

/-- If the transition densities converge uniformly at every positive time, the processes on `[0,b]`
converge in law for the Skorokhod topology. -/
theorem tendstoInDistribution_restrict (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop) (b : ℝ≥0) (hb : 0 < b) :
    TendstoInDistribution (fun n ω => DLoc.restrict b (X n ω)) atTop
      (fun ω => DLoc.restrict b (X' ω)) P P' := by
  have hTpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨C, hCpos, hC⟩ := exists_forall_norm_charExponent_le hT hX hint hT' hX' hint' hconv
  obtain ⟨K, hKpos, hKbound⟩ := exists_measure_sup_le_of_charExponent_le C
  have hsup : ∀ (n : ℕ) {Y : Ω n → DLoc}, IsLevyProcess (T n) Y (P n) →
      ∀ (t : ℝ≥0) {h : ℝ}, 0 < h → h ≤ 1 →
        P n {ω | ∃ s ≤ t, h < |DLoc.eval s (Y ω)|} ≤ ENNReal.ofReal (K * t / h ^ 2) := by
    intro n Y hY t h hh hh1
    exact hKbound (P n) (hT n) hY (fun v => hC n v) t hh hh1
  have hfixed := fixed_time_tight hT hX hint hT' hX' hint' hconv b
  let 𝓕 : ∀ n, Filtration (Set.Icc (0 : ℝ) (b : ℝ)) (inferInstance : MeasurableSpace (Ω n)) :=
    fun n => resFiltration b (X n) (hX n).measurable
  have htight : IsTightMeasureSet (Set.range fun n => (P n).map (fun ω => DLoc.restrict b (X n ω))) := by
    refine isTightMeasureSet_of_aldous_fixedTimes hTpos P 𝓕
      (fun n ω => DLoc.restrict b (X n ω))
      (fun n => (DLoc.measurable_restrict b).comp (hX n).measurable)
      (fun n t => measurable_resFiltration_eval b (hX n).measurable t)
      (fun t => hfixed t) ?_
    intro τ hτ h hh hhlim ε hε
    let Kε : ℝ := K / (min (ε / 4) 1) ^ 2
    have hbound : ∀ n, P n {ω | ε ≤ |DLoc.restrict b (X n ω)
        (Set.projIcc 0 (b : ℝ) b.coe_nonneg (τ n ω + h n)) - DLoc.restrict b (X n ω) (τ n ω)|} ≤
        ENNReal.ofReal (Kε * h n) := by
      intro n
      exact aldous_stop_bound b hKpos.le (hX n) (hsup n) (hτ n) (hh n) hε
    have hlimR : Tendsto (fun n => Kε * h n) atTop (𝓝 0) := by
      have := hhlim.const_mul Kε
      simpa using this
    have hlimENN : Tendsto (fun n => ENNReal.ofReal (Kε * h n)) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hlimR
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimENN
      (fun n => zero_le) (fun n => hbound n)
  let ν : ℕ → ProbabilityMeasure (D (b : ℝ) ℝ) := fun n =>
    ((P n).map (fun ω => DLoc.restrict b (X n ω))).toProbabilityMeasure
  let μlim : ProbabilityMeasure (D (b : ℝ) ℝ) :=
    (P'.map (fun ω => DLoc.restrict b (X' ω))).toProbabilityMeasure
  have htight' : IsTightMeasureSet
      {((μ : ProbabilityMeasure (D (b : ℝ) ℝ)) : Measure (D (b : ℝ) ℝ)) | μ ∈ Set.range ν} := by
    have hset : {((μ : ProbabilityMeasure (D (b : ℝ) ℝ)) : Measure (D (b : ℝ) ℝ)) | μ ∈ Set.range ν}
        = Set.range fun n => (P n).map (fun ω => DLoc.restrict b (X n ω)) := by
      ext μ
      constructor
      · rintro ⟨ν0, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨ν n, ⟨n, rfl⟩, rfl⟩
    rw [hset]
    exact htight
  have hKcompact : IsCompact (closure (Set.range ν)) :=
    isCompact_closure_of_isTightMeasureSet htight'
  have hνlim : Tendsto ν atTop (𝓝 μlim) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro φ hφ
    obtain ⟨Q, hQmem, ψ, hψ, hQ⟩ := hKcompact.tendsto_subseq
      (x := fun n => ν (φ n)) (fun n => subset_closure ⟨φ n, rfl⟩)
    obtain ⟨continuityTimes, hdense, hterminal, hcontinuity⟩ :=
      BGW.Probability.Feller.exists_dense_terminal_times_without_fixed_jumps hTpos.le Q
    have hmarginals : ∀ s : Finset (Set.Icc (0 : ℝ) (b : ℝ)), ↑s ⊆ continuityTimes →
        Tendsto (fun k => (ν (φ (ψ k))).map (fun p : D (b : ℝ) ℝ => fun t : s => p t)) atTop
          (𝓝 (μlim.map (fun p : D (b : ℝ) ℝ => fun t : s => p t))) := by
      intro s hs
      let g : D (b : ℝ) ℝ → (s → ℝ) := fun p t => p t
      have hmap (n : ℕ) : (ν n).map g =
          (Measure.map g ((P n).map (fun ω => DLoc.restrict b (X n ω)))).toProbabilityMeasure := by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [ν, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
      have hmap' : μlim.map g =
          (Measure.map g (P'.map (fun ω => DLoc.restrict b (X' ω)))).toProbabilityMeasure := by
        apply ProbabilityMeasure.toMeasure_injective
        simp only [μlim, ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
      have hconv_s := tendsto_finset_eval_law hT hX hint hT' hX' hint' hconv b s
      have hcomp := hconv_s.comp (hφ.comp hψ.tendsto_atTop)
      have hfun : (fun k => (Measure.map g
          ((P (φ (ψ k))).map (fun ω => DLoc.restrict b (X (φ (ψ k)) ω)))).toProbabilityMeasure)
          = fun k => (ν (φ (ψ k))).map g := by
        funext k
        exact (hmap (φ (ψ k))).symm
      have hlimEq : (Measure.map g (P'.map (fun ω => DLoc.restrict b (X' ω)))).toProbabilityMeasure
          = μlim.map g := hmap'.symm
      have hcomp' := hcomp
      simp only [Function.comp_def] at hcomp'
      rw [hfun, hlimEq] at hcomp'
      exact hcomp'
    have heq : Q = μlim :=
      BGW.Probability.Feller.eq_pathLaw_of_tendsto_finiteDimensional_on_dense hTpos.le
        (fun k => ν (φ (ψ k))) Q μlim hQ continuityTimes hdense hterminal hcontinuity hmarginals
    exact ⟨ψ, heq ▸ hQ⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact ((DLoc.measurable_restrict b).comp (hX n).measurable).aemeasurable
  · exact ((DLoc.measurable_restrict b).comp hX'.measurable).aemeasurable
  · simpa only [ν, μlim, Measure.toProbabilityMeasure] using hνlim

end LevyMaps
